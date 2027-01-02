#include <algorithm>
#include <array>
#include <atomic>
#include <chrono>
#include <cmath>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <random>
#include <sstream>
#include <string>
#include <tuple>
#include <vector>
#include <omp.h>

using namespace std;

// Selective-Schinzel Active-Band Simulated Annealing for Narrow Admissible k-Tuples.
// Self-contained, data-race-free OpenMP implementation using MIT baseline thresholds.
// Build: g++ -O3 -march=native -fopenmp selective_schinzel_sa.cpp -o selective_schinzel_sa
// Run:   ./selective_schinzel_sa [--time 5.0] [--threads 2] [--outdir .]

vector<int> get_odd_primes(int n) {
    vector<bool> is_p(n + 1, true);
    is_p[0] = is_p[1] = false;
    vector<int> ps;
    for (int i = 2; i <= n; ++i) {
        if (is_p[i]) {
            if (i > 2) ps.push_back(i);
            for (long long j = 1LL * i * i; j <= n; j += i) is_p[j] = false;
        }
    }
    return ps;
}

bool verify_admissible_even(const vector<int>& mtup) {
    int k = (int)mtup.size();
    for (int i = 1; i < k; ++i) if (mtup[i] <= mtup[i - 1]) return false;
    auto ps = get_odd_primes(k);
    for (int p : ps) {
        vector<char> seen(p, 0);
        int cnt = 0;
        for (int x : mtup) {
            int r = ((x % p) + p) % p;
            if (!seen[r]) { seen[r] = 1; cnt++; }
        }
        if (cnt == p) return false;
    }
    return true;
}

constexpr int MAX_K = 5000;
array<atomic<int>, MAX_K + 1> g_best_h;
array<string, MAX_K + 1> g_mit_auth;
int g_total_broken = 0;
string g_outdir = ".";

void check_and_harvest(const vector<int>& mtup, int src_K, int y, int a0) {
    int M = (int)mtup.size();
    int kp_lo = max(343, M - 300);
    int kp_hi = min(MAX_K, M);
    vector<tuple<int, int, int>> cands;
    for (int kp = kp_lo; kp <= kp_hi; ++kp) {
        int rec = g_best_h[kp].load(memory_order_relaxed);
        if (rec <= 0) continue;
        int best_d = 1e9, best_j = 0;
        for (int j = 0; j + kp - 1 < M; ++j) {
            int d = 2 * (mtup[j + kp - 1] - mtup[j]);
            if (d < best_d) { best_d = d; best_j = j; }
        }
        if (best_d < rec) cands.push_back({kp, best_d, best_j});
    }
    if (cands.empty()) return;

    #pragma omp critical
    {
        for (auto [kp, best_d, best_j] : cands) {
            int cur_h = g_best_h[kp].load(memory_order_relaxed);
            if (best_d < cur_h) {
                vector<int> sub(mtup.begin() + best_j, mtup.begin() + best_j + kp);
                if (verify_admissible_even(sub)) {
                    g_best_h[kp].store(best_d, memory_order_relaxed);
                    g_total_broken++;
                    cout << "*** IMPROVED MIT BASELINE #" << g_total_broken
                         << ": k=" << kp << " NEW_H=" << best_d << " < OLD_H=" << cur_h
                         << " (diff=-" << (cur_h - best_d) << ", baseline=" << g_mit_auth[kp]
                         << ", src K=" << src_K << " y=" << y << " a0=" << a0
                         << " first_m=" << sub[0] << ") ***\n" << flush;
                    string outf = g_outdir + "/improved_" + to_string(kp) + "_" + to_string(best_d) + ".txt";
                    ofstream fout(outf);
                    int b = sub[0];
                    for (int v : sub) fout << 2 * (v - b) << "\n";
                }
            }
        }
    }
}

void run_sa_job(int K, int rec_H, int a0, int y, double tlim, uint64_t seed, const vector<int>& ps) {
    int L = rec_H / 2; // search half-coordinate window [a0, a0 + L)
    vector<int> surv;
    for (int m = a0; m < a0 + L; ++m) {
        bool ok = true;
        for (int p : ps) {
            if (p > y) break;
            if (m % p == 0) { ok = false; break; }
        }
        if (ok) surv.push_back(m);
    }
    int N = (int)surv.size();

    struct PrimeVar {
        int p;
        vector<vector<int>> buckets;
    };
    vector<PrimeVar> vars;
    for (int p : ps) {
        if (p <= y || p > K + 10) continue;
        vector<vector<int>> b(p);
        for (int i = 0; i < N; ++i) b[surv[i] % p].push_back(i);
        int mn = 1e9;
        for (int r = 0; r < p; ++r) mn = min(mn, (int)b[r].size());
        if (mn == 0) continue;
        PrimeVar pv;
        pv.p = p;
        int cap = mn + 6;
        for (int r = 0; r < p; ++r) {
            if ((int)b[r].size() <= cap || r == 0) pv.buckets.push_back(move(b[r]));
        }
        vars.push_back(move(pv));
    }
    int V = (int)vars.size();
    if (V == 0) return;

    mt19937_64 rng(seed);
    vector<int> hit(N, 0);
    vector<int> choice(V, 0);
    int kills = 0;

    for (int i = 0; i < V; ++i) {
        int best_c = 0, best_add = 1e9;
        for (int c = 0; c < (int)vars[i].buckets.size(); ++c) {
            int add = 0;
            for (int x : vars[i].buckets[c]) if (hit[x] == 0) add++;
            if (add < best_add) { best_add = add; best_c = c; }
        }
        choice[i] = best_c;
        for (int x : vars[i].buckets[best_c]) if (hit[x]++ == 0) kills++;
    }

    int best_kills = kills;
    vector<int> best_choice = choice;

    auto t0 = chrono::steady_clock::now();
    int restarts = 0;
    while (chrono::duration<double>(chrono::steady_clock::now() - t0).count() < tlim) {
        restarts++;
        double T_start = 1.0, T_end = 0.02;
        int steps = 4000000;
        double decay = pow(T_end / T_start, 1.0 / steps);
        double T = T_start;

        if (restarts > 1) {
            fill(hit.begin(), hit.end(), 0);
            kills = 0;
            choice = best_choice;
            int kdiv = (restarts % 3 == 0) ? 3 : 5;
            for (int i = 0; i < V; ++i) {
                if ((int)(rng() % kdiv) == 0) choice[i] = rng() % vars[i].buckets.size();
                for (int x : vars[i].buckets[choice[i]]) if (hit[x]++ == 0) kills++;
            }
        }
        double exp_tbl[16];
        int local_best_k = kills;
        vector<int> local_best_c = choice;

        for (int s = 0; s < steps; ++s) {
            if ((s & 4095) == 0) {
                for (int d = 1; d < 16; ++d) exp_tbl[d] = exp(-d / T);
                if ((s & 65535) == 0 && chrono::duration<double>(chrono::steady_clock::now() - t0).count() >= tlim) break;
            }
            int i = rng() % V;
            int nb = (int)vars[i].buckets.size();
            if (nb <= 1) { T *= decay; continue; }
            int oc = choice[i];
            int nc = rng() % (nb - 1); if (nc >= oc) nc++;
            int delta = 0;
            for (int x : vars[i].buckets[oc]) if (--hit[x] == 0) delta--;
            for (int x : vars[i].buckets[nc]) if (hit[x]++ == 0) delta++;
            bool accept = (delta <= 0) || (delta < 16 && (double)(rng() & 0xFFFFFF) / 16777216.0 < exp_tbl[delta]);
            if (accept) {
                choice[i] = nc; kills += delta;
                if (kills < local_best_k) { local_best_k = kills; local_best_c = choice; }
                if (kills < best_kills) { best_kills = kills; best_choice = choice; }
            } else {
                for (int x : vars[i].buckets[nc]) hit[x]--;
                for (int x : vars[i].buckets[oc]) hit[x]++;
            }
            T *= decay;
        }
        if (local_best_k <= best_kills + 1) {
            vector<int> htmp(N, 0);
            for (int i = 0; i < V; ++i) for (int x : vars[i].buckets[local_best_c[i]]) htmp[x]++;
            vector<int> mtup;
            mtup.reserve(N - local_best_k);
            for (int i = 0; i < N; ++i) if (htmp[i] == 0) mtup.push_back(surv[i]);
            check_and_harvest(mtup, K, y, a0);
        }
    }
    #pragma omp critical
    {
        cout << "  Done K=" << K << " a0=" << a0 << " y=" << y << " -> best_surv=" << (N - best_kills) << "/" << K << "\n" << flush;
    }
}

int main(int argc, char** argv) {
    string mit_file = "";
    string jobs_file = "";
    double tlim = 5.0;
    int threads = 2;

    for (int i = 1; i + 1 < argc; i += 2) {
        string flag = argv[i];
        string val = argv[i + 1];
        if (flag == "--mit") mit_file = val;
        else if (flag == "--jobs") jobs_file = val;
        else if (flag == "--outdir") g_outdir = val;
        else if (flag == "--time") tlim = stod(val);
        else if (flag == "--threads") threads = stoi(val);
    }

    for (int k = 0; k <= MAX_K; ++k) g_best_h[k].store(0, memory_order_relaxed);

    // Built-in MIT Polymath8 baseline records (2013-06-27 Engelsma entries)
    g_best_h[1473].store(12066, memory_order_relaxed); g_mit_auth[1473] = "Engelsma";
    g_best_h[3096].store(27566, memory_order_relaxed); g_mit_auth[3096] = "Engelsma";
    g_best_h[3097].store(27574, memory_order_relaxed); g_mit_auth[3097] = "Engelsma";
    g_best_h[3098].store(27580, memory_order_relaxed); g_mit_auth[3098] = "Engelsma";

    if (!mit_file.empty()) {
        ifstream fin(mit_file);
        if (!fin) {
            cerr << "Error: cannot open --mit file: " << mit_file << "\n";
            return 1;
        }
        string line;
        int loaded = 0;
        while (getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            istringstream iss(line);
            int k, h; string auth;
            if (iss >> k >> h >> auth) {
                if (k >= 1 && k <= MAX_K) {
                    g_best_h[k].store(h, memory_order_relaxed);
                    g_mit_auth[k] = auth;
                    loaded++;
                }
            }
        }
        if (loaded == 0) {
            cerr << "Error: no valid `k H author` entries loaded from " << mit_file << "\n";
            return 1;
        }
    }

    auto ps = get_odd_primes(5100);

    struct Job { int K, rec_H, a0, y; };
    vector<Job> jobs;
    if (!jobs_file.empty()) {
        ifstream fin(jobs_file);
        if (!fin) {
            cerr << "Error: cannot open --jobs file: " << jobs_file << "\n";
            return 1;
        }
        string line;
        while (getline(fin, line)) {
            if (line.empty() || line[0] == '#') continue;
            istringstream iss(line);
            int k, h, a0;
            if (iss >> k >> h >> a0) {
                jobs.push_back({k, h, a0, max(50, k / 14)});
            }
        }
        if (jobs.empty()) {
            cerr << "Error: no valid `k H a0` jobs loaded from " << jobs_file << "\n";
            return 1;
        }
    } else {
        // Default self-contained reconstruction jobs for the two base constructions:
        // Base 1: [346, 6379), y = 105; Base 2: [1423, 15213), y = 221
        jobs.push_back({1473, 12066, 346, 105});
        jobs.push_back({3098, 27580, 1423, 221});
    }

    cout << "Launching " << jobs.size() << " Selective-Schinzel SA job(s) ("
         << tlim << "s each, " << threads << " thread(s))...\n" << flush;

    #pragma omp parallel for schedule(dynamic) num_threads(threads)
    for (int ji = 0; ji < (int)jobs.size(); ++ji) {
        auto [K, rec_H, a0, y] = jobs[ji];
        run_sa_job(K, rec_H, a0, y, tlim, 20270102ULL + ji * 19997ULL + K * 73ULL, ps);
    }
    cout << "\nTOTAL MIT BASELINE IMPROVEMENTS FOUND: " << g_total_broken << "\n";
    return 0;
}
