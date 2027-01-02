# Erdős Problem #1111 — Standalone Zero-Mathlib Lean 4.35.0 Graph-Level Formalization

Complete, end-to-end, standalone zero-Mathlib Lean `v4.35.0` formalization of the author's unconditional fractional chromatic bounds for **Erdős Problem #1111** (El-Zahar–Erdős 1985; companion Zenodo v10 archive [doi:10.5281/zenodo.25700373](https://doi.org/10.5281/zenodo.25700373)).

Let $\mathcal{F}$ denote the class of finite triangle-free graphs containing no two vertex-disjoint anticomplete simple odd cycles (`InClassF`). The integer chromatic conjecture $\chi(\mathcal{F}) \le 6$ remains open and is not claimed resolved here.

- **Author:** Reid Ryo Kawane (ORCID: [0009-0001-5616-7112](https://orcid.org/0009-0001-5616-7112))
- **Companion Zenodo Preprint & Verification Archive (v10):** [doi:10.5281/zenodo.25700373](https://doi.org/10.5281/zenodo.25700373)
- **Erdős Problem a Day Review Record:** [erdosproblemaday.com/submission/fsuszs](https://erdosproblemaday.com/submission/fsuszs)
- **License:** Apache-2.0

## Formalized Target Theorems (6 Targets in `lean/PalomarChallenge.lean`, Zero Mathlib, Zero `sorry` in `PalomarSolution.lean`, Zero `native_decide`)

All public graph definitions (`Graph`, `TriangleFree`, `IsOddCycle`, `Anticomplete`, `InClassF`, `IsC5`, `OnCycle`, `ColorableOn`, `sumFinNat`, `cardProp`, `AlphaWLe`, `AlphaLe`, `IsRegular`, `IsC5Covered`, `GraphAut`, `IsVertexTransitive`) live cleanly in ~100 lines at the top of `lean/PalomarChallenge.lean`:

1. **`Erdos1111Palomar.erdos1111_fractional_le_133_20` (Theorem 16):**
   For every finite graph `G : Graph (Fin n)` with `InClassF G` and every vertex weighting `w : Fin n → Nat` with `AlphaWLe G w a`,
   $$20 \sum_{v} w(v) \;\le\; 133\,a \qquad\bigl(\chi_f(\mathcal{F}) \le \tfrac{133}{20} = 6.65\bigr).$$
2. **`Erdos1111Palomar.erdos1111_theorem16B_regular_c5_covered` (Theorem 16B(a)):**
   For every finite $d$-regular $C_5$-covered graph `G ∈ F` with `AlphaLe G a`,
   $$100\,n \;\le\; 623\,a \qquad\bigl(|V(G)|/\alpha(G) \le \tfrac{623}{100} = 6.23 < 4 + \sqrt{5}\bigr).$$
3. **`Erdos1111Palomar.erdos1111_theorem16B_vertex_transitive` (Theorem 16B(b), unweighted):**
   For every finite vertex-transitive graph `G ∈ F` (either $C_5$-covered or $C_5$-free) with `AlphaLe G a`,
   $$100\,n \;\le\; 623\,a.$$
4. **`Erdos1111Palomar.erdos1111_theorem16B_vt_fractional` (Theorem 16B(b), full weighted fractional):**
   For every finite vertex-transitive graph `G ∈ F` and every vertex weighting `w : Fin n → Nat` with `AlphaWLe G w a`,
   $$100 \sum_{v} w(v) \;\le\; 623\,a \qquad\bigl(\chi_f(G) \le \tfrac{623}{100} < 4 + \sqrt{5}\bigr),$$
   proved inside Lean 4 via finite automorphism-group orbit-stabilizer averaging over `Aut(G)`.
5. **`Erdos1111Palomar.inClassF_noC5_subset_four_colorable`:**
   Every $C_5$-free induced subgraph `G[S]` of `G ∈ F` admits a proper 4-coloring.
6. **`Erdos1111Palomar.control_623_100_lt_four_plus_sqrt5`:**
   Exact integer verification `(623 - 400)^2 = 49729 < 50000 = 5 * 100^2` (confirming $623/100 < 4 + \sqrt{5}$, zero axioms `[]`).

## Local Verification

```bash
cd lean
lake build PalomarChallenge PalomarSolution
lake comparator --config=comparator.json
```
