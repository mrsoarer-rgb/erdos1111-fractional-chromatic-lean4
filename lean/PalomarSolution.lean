module
import R4Erdos1111.Theorem16BGraph

/-
  PalomarSolution.lean
  Complete standalone zero-Mathlib Lean 4.35.0 proof of all 6 target theorems in
  `PalomarChallenge.lean` for Erdős Problem #1111 (El-Zahar–Erdős 1985), bridging
  the public object-level interface directly into `R4Erdos1111.Theorem16Graph` and
  `R4Erdos1111.Theorem16BGraph`.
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

/-- Induced 5-cycle predicate `c 0 ~ c 1 ~ c 2 ~ c 3 ~ c 4 ~ c 0`. -/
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

/-- `G` is `C_5`-covered: every vertex lies on at least one 5-cycle. -/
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

end Erdos1111Palomar

/-! ### Private Bridge Into `R4Erdos1111` Library -/

namespace Erdos1111Palomar

private def toIntG {V : Type} (G : Graph V) : R4Erdos1111.Graph V where
  Adj := G.Adj
  symm := G.symm
  loopless := G.loopless

private theorem sumFinNat_eq_internal : ∀ {n : Nat} (f : Fin n → Nat),
    sumFinNat f = R4Erdos1111.sumFinNat f
  | 0, _ => rfl
  | _ + 1, f => by
    simp only [sumFinNat, R4Erdos1111.sumFinNat]
    rw [sumFinNat_eq_internal (fun i => f i.succ)]

private theorem cardProp_eq_internal {n : Nat} (P : Fin n → Prop) :
    cardProp P = R4Erdos1111.cardProp P :=
  sumFinNat_eq_internal _

private theorem toIntF {V : Type} {G : Graph V} (hF : InClassF G) :
    R4Erdos1111.InClassF (toIntG G) :=
  hF

private theorem toIntAlphaW {n : Nat} {G : Graph (Fin n)} {w : Fin n → Nat} {a : Nat}
    (ha : AlphaWLe G w a) : R4Erdos1111.AlphaWLe (toIntG G) w a := by
  intro I hI
  rw [← sumFinNat_eq_internal]
  exact ha I hI

private theorem toIntAlpha {n : Nat} {G : Graph (Fin n)} {a : Nat}
    (ha : AlphaLe G a) : R4Erdos1111.AlphaLe (toIntG G) a :=
  toIntAlphaW ha

private theorem toIntReg {n d : Nat} {G : Graph (Fin n)} (hreg : IsRegular G d) :
    R4Erdos1111.IsRegular (toIntG G) d := by
  intro v
  rw [← cardProp_eq_internal]
  exact hreg v

private theorem toIntC5Cov {n : Nat} {G : Graph (Fin n)} (hC5 : IsC5Covered G) :
    R4Erdos1111.IsC5Covered (toIntG G) :=
  hC5

private theorem toIntVT {n : Nat} {G : Graph (Fin n)} (hVT : IsVertexTransitive G) :
    R4Erdos1111.IsVertexTransitive (toIntG G) := by
  intro u v
  obtain ⟨φ, hφ⟩ := hVT u v
  exact ⟨⟨φ.toFun, φ.invFun, φ.left_inv, φ.right_inv, φ.map_adj⟩, hφ⟩

/-- **Theorem 16 (Unconditional Fractional Chromatic Bound `χ_f(F) ≤ 133/20 = 6.65`):** -/
theorem erdos1111_fractional_le_133_20 {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (w : Fin n → Nat) (a : Nat)
    (ha : AlphaWLe G w a) :
    20 * sumFinNat w ≤ 133 * a := by
  rw [sumFinNat_eq_internal]
  exact R4Erdos1111.erdos1111_fractional_le_133_20 (toIntG G) (toIntF hF) w a (toIntAlphaW ha)

/-- **Theorem 16B(a) (Regular `C_5`-Covered Bound `|V(G)| / α(G) ≤ 623/100 < 4 + √5`):** -/
theorem erdos1111_theorem16B_regular_c5_covered {n d a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hreg : IsRegular G d) (hC5 : IsC5Covered G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a :=
  R4Erdos1111.erdos1111_theorem16B_regular_c5_covered (toIntG G) (toIntF hF)
    (toIntReg hreg) (toIntC5Cov hC5) (toIntAlpha ha)

/-- **Theorem 16B(b) (Vertex-Transitive Unweighted Bound `|V(G)| / α(G) ≤ 623/100`):** -/
theorem erdos1111_theorem16B_vertex_transitive {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a :=
  R4Erdos1111.erdos1111_theorem16B_vertex_transitive (toIntG G) (toIntF hF)
    (toIntVT hVT) (toIntAlpha ha)

/-- **Theorem 16B(b) (Vertex-Transitive Full Weighted Fractional Bound `χ_f(G) ≤ 623/100`):** -/
theorem erdos1111_theorem16B_vt_fractional {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (w : Fin n → Nat) (ha : AlphaWLe G w a) :
    100 * sumFinNat w ≤ 623 * a := by
  rw [sumFinNat_eq_internal]
  exact R4Erdos1111.erdos1111_theorem16B_vt_fractional (toIntG G) (toIntF hF)
    (toIntVT hVT) w (toIntAlphaW ha)

/-- **C_5-Free Induced Subgraphs of Class `F` Are 4-Colorable:** -/
theorem inClassF_noC5_subset_four_colorable {n : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (S : Fin n → Prop)
    (hnoC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → ¬ (∀ i, S (c i))) :
    ColorableOn G S 4 :=
  R4Erdos1111.inClassF_noC5_subset_four_colorable (toIntG G) (toIntF hF) S hnoC5

/-- **Exact Integer Barrier Verification (`623/100 < 4 + √5`):** -/
theorem control_623_100_lt_four_plus_sqrt5 :
    (623 - 400) * (623 - 400) < 5 * 100 * 100 := by
  decide

end Erdos1111Palomar

end
