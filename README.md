# A093682: a machine-checked proof of the closed form
DOI: [10.5281/zenodo.25027969](https://doi.org/10.5281/zenodo.25027969)

Lean 4 proof of the closed form for OEIS A093682 (greedy 3-AP-free sequences
starting 1, 1+3^j or 1, 1+2·3^j), which the OEIS entry lists as unproved.

## Result
For m ≥ 0 let T(m,·) be the greedy sequence with T(m,1)=1 and
T(m,2)=1+(1+[m odd])·3^⌊m/2⌋, each next term the least k > previous term
creating no 3-term arithmetic progression. Then T(m,n) = F(m,n), where
F(m,n) = b(n-1) + z + (1-z)(d - (t-1)/2 + u(t+1)/2), with
b(N) = Σ_{k=1..N} (3^ν₂(k)+1)/2, P = 2^⌊(m+3)/2⌋, j = (n-1) mod P,
t = 3^ν₂(j), z = [j=0], u = [j > J], J = 3P/4 (m odd) or P/2 (m even).
This gives the period P conjectured in OEIS, with explicit correction terms.

## Files
- `A093682.lean`: the proof (core Lean only, no Mathlib, no `sorry`)
- `proof_lean.pdf`: human-readable write-up of the same argument
- `proof_lean.tex`: LaTeX source of the write-up

## Verify
Install Lean via elan, then run this inside the repo folder:

```
lean A093682.lean
```

The `lean-toolchain` file pins the Lean version (4.27.0) used for checking.
The main theorem is `A093682_closed_form`; it depends only on the standard
axioms propext, Classical.choice, Quot.sound.
To check the statement, read the definitions `Greedy`, `dm'`, `Pm`, `Jm`, `Fp`.

## Provenance
This proof was produced with the AI assistant Claude (Anthropic). I am not a
domain expert and rely on the Lean kernel for correctness. Reviews of the
formal statement are welcome (issues/PRs).

## Related work
Odlyzko–Stanley (1978) described S(0,3^n) and S(0,2·3^n); see also Rolnick,
"On the classification of Stanley sequences" (arXiv:1408.1940) and Moy–Rolnick,
"Novel structures in Stanley sequences" (arXiv:1502.06013, Thm 2.4).
I make no claim of priority for the underlying structure.

## License
MIT (code and write-up).
