# AI Mathematics Results

The results in this repository were produced with DeepSeek V4.1 Flash 1214, Gemini Carbon, ChatGPT, and Gemini Neon (each paper and result directory lists the exact models used). The results and proofs are AI-generated; the author has read and understood the proof ideas and has checked that the Lean 4 formalizations match the problem statements given in each result's README. The repository is an archive for independent checking, not a peer-reviewed publication.

## Results

* [Maximum number of distinct palindromic subsequences of a binary word](results/2026-12-17-binary-palindromic-subsequences/) — closed form `M(n) = A238374(n-1)`, classification of the extremal words; a pointwise refinement bounds the palindromic subsequences anchored at position `k` by the `(n-1,k)`-entry `F_{min(k,n-1-k)+2}` of OEIS A204026; proved in a short paper ([paper.pdf](results/2026-12-17-binary-palindromic-subsequences/paper.pdf)) and formalized in Lean 4; corrects OEIS A306473. The closed form was stated earlier in an AI note (isitsolved iis:2611.00422, 2026-11-29); the extremal-word classification is new.
* [Exact De Morgan formula sizes of composed three-variable majority functions](results/2026-12-28-maj3-formula-size/) — purely combinatorial proofs of $L(\mathrm{MAJ}_3 \diamond \mathrm{XOR}_2 \diamond h_m) = 20m$, $L(\mathrm{MAJ}_3 \diamond \mathrm{IP}_4) = 40$ (depth $6$), and $L(\mathrm{MAJ}_3 \diamond \mathrm{MAJ}_3 \diamond h_m) = 25m$ (amplifying the $5/4$ super-spectral gap over $\mathrm{Adv}^{\pm}{}^2$ to $25/16$); full paper ([paper.pdf](results/2026-12-28-maj3-formula-size/paper.pdf)) and zero-dependency standalone Lean 4 formalization.

## Provenance

Each result directory states its own provenance. In this repository the mathematical content of the result above (theorem, proof text, verification script, Lean formalization, OEIS correction note) was produced by the AI agent; the human owner has understood the proof idea and checked that the Lean formalization matches the problem statement.
