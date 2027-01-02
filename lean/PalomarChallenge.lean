module

/-
  PalomarChallenge.lean
  Standalone zero-Mathlib Lean 4.35.0 formal challenge specifying the object-level
  graph-theoretic theorems for Erdős Problem #1111 (El-Zahar–Erdős 1985):

    Let F be the class of finite triangle-free graphs containing no two
    vertex-disjoint anticomplete simple odd cycles (`InClassF`).

    1. Theorem 16 (`erdos1111_fractional_le_133_20`):
         For every finite graph `G : Graph (Fin n)` in `F` and every vertex weighting
         `w : Fin n → Nat` with weighted independence number `α_w(G) ≤ a`,
           `20 * sumFinNat w ≤ 133 * a`   (i.e. χ_f(F) ≤ 133/20 = 6.65 unconditionally).

    2. Theorem 16B(a) (`erdos1111_theorem16B_regular_c5_covered`):
         For every finite `d`-regular `C_5`-covered (under `InClassF`) graph `G ∈ F`
         with `α(G) ≤ a`, `100 * n ≤ 623 * a`
         (for nonempty `G`, equivalently `|V(G)| / α(G) ≤ 623/100 < 4 + √5`).

    3. Theorem 16B(b), for every finite vertex-transitive graph `G ∈ F` (automatically either
         `C_5`-covered or `C_5`-free):
         (i) unweighted (`erdos1111_theorem16B_vertex_transitive`): if `α(G) ≤ a`, then
         `100 * n ≤ 623 * a`;
         (ii) weighted (`erdos1111_theorem16B_vt_fractional`): for every vertex weighting
         `w : Fin n → Nat` with `α_w(G) ≤ a`, `100 * sumFinNat w ≤ 623 * a`
         (integer-weight dual form; implies `χ_f(G) ≤ 623/100 < 4 + √5` via rational scaling).

    4. Four-colorability of C_5-free induced subgraphs (`inClassF_noC5_subset_four_colorable`):
         Every induced subgraph `G[S]` of `G ∈ F` containing no 5-cycle is 4-colorable.

    5. Exact barrier check (`control_623_100_lt_four_plus_sqrt5`):
         `(623 - 400)^2 < 5 * 100^2` (confirming `623/100 < 4 + √5`).

  Scope note: The integer chromatic conjecture χ(F) ≤ 6 remains open and is not
  claimed resolved here. This file declares the challenge statements (with `sorry`
  placeholders); all six target theorems are proved end-to-end directly over finite
  graphs in `PalomarSolution.lean` (zero Mathlib, zero `sorry`, zero `native_decide`,
  standard Lean 4 core axioms only).

  Companion Zenodo archive (v10): https://doi.org/10.5281/zenodo.25700373
-/

@[expose] public section

namespace Erdos1111Palomar

open Classical

/-- A simple graph on vertex type `V`: symmetric, loopless adjacency relation. -/
structure Graph (V : Type) where
  Adj : V → V → Prop
  symm : ∀ {a b : V}, Adj a b → Adj b a
  loopless : ∀ a : V, ¬ Adj a a

/-- `G` is triangle-free: no three pairwise adjacent vertices. -/
def TriangleFree {V : Type} (G : Graph V) : Prop :=
  ∀ a b c : V, G.Adj a b → G.Adj b c → G.Adj a c → False

/-- Closed walk of length `L > 0` in `G`. -/
def IsClosedWalk {V : Type} (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L > 0 ∧ ∀ i : Fin L,
    G.Adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

/-- Simple cycle of length `L ≥ 3` (injective closed walk). -/
def IsSimpleCycle {V : Type} (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L ≥ 3 ∧ IsClosedWalk G L w ∧ ∀ i j : Fin L, w i = w j → i = j

/-- Simple odd cycle of length `L`. -/
def IsOddCycle {V : Type} (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L % 2 = 1 ∧ IsSimpleCycle G L w

/-- Vertex set visited by a walk `w`. -/
def WalkSet {V : Type} {L : Nat} (w : Fin L → V) (u : V) : Prop :=
  ∃ i : Fin L, u = w i

/-- Two vertex sets are anticomplete: disjoint with no edges between them. -/
def Anticomplete {V : Type} (G : Graph V) (A B : V → Prop) : Prop :=
  (∀ u, A u → ¬ B u) ∧ (∀ u v, A u → B v → ¬ G.Adj u v)

/-- Erdős #1111 class `F`: triangle-free graphs with no two anticomplete simple odd cycles. -/
def InClassF {V : Type} (G : Graph V) : Prop :=
  TriangleFree G ∧
  ∀ L1 L2 (c1 : Fin L1 → V) (c2 : Fin L2 → V),
    IsOddCycle G L1 c1 → IsOddCycle G L2 c2 →
    ¬ Anticomplete G (WalkSet c1) (WalkSet c2)

/-- Length-5 closed walk predicate `c 0 ~ c 1 ~ c 2 ~ c 3 ~ c 4 ~ c 0`.
    Note: in isolation this does not require injectivity or chordlessness; under
    `TriangleFree G` (hence under `InClassF G`), every `IsC5` is automatically an
    injective induced 5-cycle (any repeat or chord forces a loop or triangle). -/
def IsC5 {V : Type} (G : Graph V) (c : Fin 5 → V) : Prop :=
  ∀ i : Fin 5, G.Adj (c i) (c (i + 1))

/-- Membership of vertex `u` on a 5-cycle `c`. -/
def OnCycle {V : Type} (c : Fin 5 → V) (u : V) : Prop :=
  ∃ j : Fin 5, u = c j

/-- Proper `k`-coloring of the induced subgraph `G[S]`. -/
def ColorableOn {V : Type} (G : Graph V) (S : V → Prop) (k : Nat) : Prop :=
  ∃ f : V → Nat, (∀ u, S u → f u < k) ∧
    ∀ u w, S u → S w → G.Adj u w → f u ≠ f w

/-- Exact natural-number sum over `Fin n`. -/
def sumFinNat : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _     => 0
  | _ + 1, f => f ⟨0, Nat.zero_lt_succ _⟩ + sumFinNat (fun i => f i.succ)

/-- Cardinality of a predicate `P : Fin n → Prop`. -/
noncomputable def cardProp {n : Nat} (P : Fin n → Prop) : Nat :=
  sumFinNat (fun v => if P v then 1 else 0)

/-- Weighted independence bound `α_w(G) ≤ a`: every independent set has `w`-weight `≤ a`. -/
def AlphaWLe {n : Nat} (G : Graph (Fin n)) (w : Fin n → Nat) (a : Nat) : Prop :=
  ∀ I : Fin n → Bool,
    (∀ u v : Fin n, I u = true → I v = true → ¬ G.Adj u v) →
    sumFinNat (fun v => if I v then w v else 0) ≤ a

/-- Unweighted independence bound `α(G) ≤ a`. -/
def AlphaLe {n : Nat} (G : Graph (Fin n)) (a : Nat) : Prop :=
  AlphaWLe G (fun _ => 1) a

/-- `G` is `d`-regular: every vertex has degree exactly `d`. -/
def IsRegular {n : Nat} (G : Graph (Fin n)) (d : Nat) : Prop :=
  ∀ v : Fin n, cardProp (fun u => G.Adj v u) = d

/-- `G` is `IsC5`-covered: every vertex lies on at least one `IsC5` closed 5-walk
    (equivalent to standard `C_5`-covered under `InClassF G`). -/
def IsC5Covered {n : Nat} (G : Graph (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ c : Fin 5 → Fin n, IsC5 G c ∧ OnCycle c v

/-- Automorphism of a finite graph `G` on `Fin n`. -/
structure GraphAut {n : Nat} (G : Graph (Fin n)) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, G.Adj (toFun u) (toFun v) ↔ G.Adj u v

/-- `G` is vertex-transitive: `Aut(G)` acts transitively on `Fin n`. -/
def IsVertexTransitive {n : Nat} (G : Graph (Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ φ : GraphAut G, φ.toFun u = v

/-- **Theorem 16 (Integer-Weight Dual Fractional Bound `χ_f(F) ≤ 133/20 = 6.65`):**
    For every finite graph `G ∈ F` and every integer vertex weighting `w : Fin n → Nat`
    with `α_w(G) ≤ a`, `20 * sumFinNat w ≤ 133 * a` (implies `χ_f(G) ≤ 133/20` by rational
    polyhedral scaling of the fractional chromatic LP dual). -/
theorem erdos1111_fractional_le_133_20 {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (w : Fin n → Nat) (a : Nat)
    (ha : AlphaWLe G w a) :
    20 * sumFinNat w ≤ 133 * a := by
  sorry

/-- **Theorem 16B(a) (Regular `C_5`-Covered Bound `100 * n ≤ 623 * a`):**
    For every finite `d`-regular `C_5`-covered (under `InClassF`) graph `G ∈ F` with
    `α(G) ≤ a`, `100 * n ≤ 623 * a` (for nonempty `G`, `|V(G)| / α(G) ≤ 623/100 < 4 + √5`;
    for `n = 0`, holds trivially as `0 ≤ 623 * a`). -/
theorem erdos1111_theorem16B_regular_c5_covered {n d a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hreg : IsRegular G d) (hC5 : IsC5Covered G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a := by
  sorry

/-- **Theorem 16B(b) (Vertex-Transitive Unweighted Bound `100 * n ≤ 623 * a`):**
    For every finite vertex-transitive graph `G ∈ F` with `α(G) ≤ a`,
    `100 * n ≤ 623 * a` (for nonempty `G`, `|V(G)| / α(G) ≤ 623/100`). -/
theorem erdos1111_theorem16B_vertex_transitive {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a := by
  sorry

/-- **Theorem 16B(b) (Vertex-Transitive Integer-Weight Fractional Dual `100 * ∑ w ≤ 623 * a`):**
    For every finite vertex-transitive graph `G ∈ F` and every integer vertex weighting
    `w : Fin n → Nat` with `α_w(G) ≤ a`, `100 * sumFinNat w ≤ 623 * a`
    (implies `χ_f(G) ≤ 623/100` by rational polyhedral scaling). -/
theorem erdos1111_theorem16B_vt_fractional {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (w : Fin n → Nat) (ha : AlphaWLe G w a) :
    100 * sumFinNat w ≤ 623 * a := by
  sorry

/-- **C_5-Free Induced Subgraphs of Class `F` Are 4-Colorable:**
    Every induced subgraph `G[S]` of `G ∈ F` containing no 5-cycle admits a proper 4-coloring. -/
theorem inClassF_noC5_subset_four_colorable {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (S : Fin n → Prop)
    (hnoC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → ¬ (∀ i, S (c i))) :
    ColorableOn G S 4 := by
  sorry

/-- **Exact Integer Barrier Verification (`623/100 < 4 + √5`):**
    `(623 - 400)^2 = 49729 < 50000 = 5 * 100^2`. -/
theorem control_623_100_lt_four_plus_sqrt5 :
    (623 - 400) * (623 - 400) < 5 * 100 * 100 := by
  sorry

end Erdos1111Palomar

end
