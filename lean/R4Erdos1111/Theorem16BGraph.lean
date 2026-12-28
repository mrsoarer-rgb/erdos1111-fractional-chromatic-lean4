module
public import R4Erdos1111.Theorem16Graph
public import R4Erdos1111.Theorem16BAlgebraBridge

/-
  R4Erdos1111.Theorem16BGraph — zero-Mathlib, Lean 4.35.0 core only.

  Complete, self-contained, object-level formalization of Erdős Problem #1111
  Theorem 16B directly over finite graphs `Graph (Fin n)`:

    (a) For EVERY finite nonempty d-regular C5-covered graph G ∈ F with α(G) ≤ a:
          100 * n ≤ 623 * a   (i.e. |V(G)| / α(G) ≤ 623/100 = 6.23 < 4 + √5).
    (b) For EVERY finite vertex-transitive graph G ∈ F with α(G) ≤ a:
          100 * n ≤ 623 * a   (and for EVERY vertex weighting w with α_w(G) ≤ a:
          100 * sumFinNat w ≤ 623 * a, i.e. χ_f(G) ≤ 623/100 = 6.23 < 4 + √5).

  Bridges the entire graph-to-formula reduction directly inside Lean 4's kernel:
    - Theorem 16 bootstrap (`erdos1111_fractional_le_133_20`) -> `20 * n ≤ 133 * a`
      and class-size cap `113 * |M(v)| ≤ 153 * a - 20 * n`
    - Regular Master C5 identity + transitivity of `≈` (from `623 * a < 100 * n`)
    - Lemma 16.4 (`Φ_T(a) + Φ_T(b) ≤ a * b` via 3-case sum-of-squares)
    - Lemma 16.5 (Zero-error N_a-independence trace lower bound + König flow -> `(F5-Φ_T)`)
    - Lemma 16.6 (Parameter-free thresholded inclusion-exclusion + König flow -> `(F5-IE)`)
    - Exact pure-`Int` scaling to `Theorem16BAlgebraBridge.thm16B_contradiction_of_graph_ineqs`
      covering all 21 Bernstein boxes (`B01..B17` + `U01..U04`) across `[623/100, 133/20]`.

  Zero Real, zero Rat, zero Mathlib, zero sorry, zero native_decide, zero custom axioms.
-/

@[expose] public section


namespace R4Erdos1111

open Classical

/-! ### Section 1: Public Object-Level Graph Definitions -/

/-- A graph `G` on `Fin n` is `d`-regular if every vertex has exactly `d` neighbors. -/
def IsRegular {n : Nat} (G : Graph (Fin n)) (d : Nat) : Prop :=
  ∀ v : Fin n, cardProp (fun u => G.Adj v u) = d

/-- A graph `G` on `Fin n` is `C5`-covered if every vertex lies on at least one 5-cycle. -/
def IsC5Covered {n : Nat} (G : Graph (Fin n)) : Prop :=
  ∀ v : Fin n, ∃ c : Fin 5 → Fin n, IsC5 G c ∧ OnCycle c v

/-- Automorphism of a finite graph `G` on `Fin n`. -/
structure GraphAut {n : Nat} (G : Graph (Fin n)) where
  toFun : Fin n → Fin n
  invFun : Fin n → Fin n
  left_inv : ∀ v, invFun (toFun v) = v
  right_inv : ∀ v, toFun (invFun v) = v
  map_adj : ∀ u v, G.Adj (toFun u) (toFun v) ↔ G.Adj u v

/-- Vertex-transitivity: for every pair of vertices `u, v`, some automorphism maps `u` to `v`. -/
def IsVertexTransitive {n : Nat} (G : Graph (Fin n)) : Prop :=
  ∀ u v : Fin n, ∃ φ : GraphAut G, φ.toFun u = v

/-- Unweighted independence number upper bound `α(G) ≤ a`. -/
def AlphaLe {n : Nat} (G : Graph (Fin n)) (a : Nat) : Prop :=
  AlphaWLe G (fun _ => 1) a

/-! ### Section 2: Pure-`Int` Helpers & Regular Counterexample Core -/

private def wOne {n : Nat} : Fin n → Int := fun _ => 1

private theorem sumFinInt_one : ∀ {n : Nat}, sumFinInt (fun _ : Fin n => (1 : Int)) = (n : Int)
  | 0 => rfl
  | _ + 1 => by simp only [sumFinInt, sumFinInt_one]; omega

private theorem sumFinNat_one : ∀ {n : Nat}, sumFinNat (fun _ : Fin n => 1) = n
  | 0 => rfl
  | _ + 1 => by simp only [sumFinNat, sumFinNat_one]; omega

private theorem cardProp_toInt_eq_wtSet {n : Nat} (P : Fin n → Prop) :
    (cardProp P : Int) = wtSet wOne P := by
  unfold cardProp wtSet wOne
  rw [sumFinNat_toInt]
  apply sumFinInt_congr; intro v
  by_cases h : P v <;> simp [h]

private theorem rFin5_elim {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ i : Fin 5, P i
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
  | ⟨4, _⟩ => h4

private theorem rC5_bit_double_count :
    ∀ b0 b1 b2 b3 b4 : Bool,
      !(b0 && b1) → !(b1 && b2) → !(b2 && b3) → !(b3 && b4) → !(b4 && b0) →
      let toI (b : Bool) : Int := if b then 1 else 0
      toI b0 + toI b1 + toI b2 + toI b3 + toI b4 =
        toI (b0 || b1 || b2 || b3 || b4) +
        (toI (b0 && b2) + toI (b1 && b3) + toI (b2 && b4) + toI (b3 && b0) + toI (b4 && b1)) := by
  decide

private theorem rLe_of_pos_mul {c x y : Int} (hc : 0 < c) (h : c * x ≤ c * y) : x ≤ y := by
  rcases Int.le_total x y with hle | hge
  · exact hle
  · rcases Int.lt_or_eq_of_le hge with hlt | heq
    · have : 0 < c * (x - y) := Int.mul_pos hc (by omega)
      have : c * x - c * y = c * (x - y) := by grind
      omega
    · omega

private theorem rSq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem wOne_nonneg {n : Nat} (v : Fin n) : 0 ≤ wOne v := by dsimp [wOne]; omega
private theorem wOne_pos {n : Nat} (v : Fin n) : 0 < wOne v := by dsimp [wOne]; omega
private def b2i (b : Bool) : Int := if b then 1 else 0

/-- Unweighted common-neighbor count `c(x, y)`. -/
private noncomputable def cI {n : Nat} (G : Graph (Fin n)) (x y : Fin n) : Int :=
  wtSet wOne (fun u => G.Adj x u ∧ G.Adj y u)

private theorem cI_nonneg {n : Nat} (G : Graph (Fin n)) (x y : Fin n) : 0 ≤ cI G x y :=
  wtSet_nonneg wOne_nonneg _

private theorem cI_symm {n : Nat} (G : Graph (Fin n)) (x y : Fin n) : cI G x y = cI G y x :=
  wtSet_congr wOne fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩

private theorem cI_adj_zero {n : Nat} {G : Graph (Fin n)} (htf : TriangleFree G)
    {x y : Fin n} (hxy : G.Adj x y) : cI G x y = 0 := by
  unfold cI wtSet
  refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
  by_cases h : G.Adj x u ∧ G.Adj y u
  · exact (htf x y u hxy h.2 h.1).elim
  · simp [h]

/-- Non-interacting neighborhood relation `≈` on `G`. -/
private def eqR {n : Nat} (G : Graph (Fin n)) (x y : Fin n) : Prop :=
  x = y ∨ (¬ G.Adj x y ∧ ∀ u u', G.Adj x u → G.Adj y u' → ¬ G.Adj u u')

private theorem eqR_refl {n : Nat} (G : Graph (Fin n)) (x : Fin n) : eqR G x x := Or.inl rfl

private theorem eqR_symm {n : Nat} {G : Graph (Fin n)} {x y : Fin n} (h : eqR G x y) :
    eqR G y x := by
  rcases h with rfl | ⟨hna, hne⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨fun h => hna (G.symm h), fun u u' hyu hxu' huu' => hne u' u hxu' hyu (G.symm huu')⟩

private def Ncls {n : Nat} (G : Graph (Fin n)) (v u : Fin n) : Prop :=
  ∃ x, eqR G v x ∧ G.Adj x u

private noncomputable def tI {n : Nat} (G : Graph (Fin n)) (v : Fin n) : Int :=
  wtSet wOne (fun y => eqR G v y)

private noncomputable def sI {n : Nat} (G : Graph (Fin n)) (u w0 : Fin n) : Int :=
  wtSet wOne (fun y => eqR G u y ∧ G.Adj w0 y)

private noncomputable def delI {n : Nat} (G : Graph (Fin n)) (u w0 : Fin n) : Int :=
  tI G u - sI G u w0

/-- Minimum index in `Fin n` satisfying `P`, given a witness. -/
private noncomputable def minFinWitness {n : Nat} (P : Fin n → Prop) (h : ∃ x, P x) : Fin n :=
  let rec go : (k : Nat) → k ≤ n → (∃ x : Fin n, x.val < k ∧ P x) → Fin n
    | 0, _, hex => absurd hex (by rintro ⟨x, hx, _⟩; omega)
    | k + 1, hle, hex =>
      if hprev : ∃ x : Fin n, x.val < k ∧ P x then
        go k (by omega) hprev
      else
        ⟨k, by omega⟩
  go n (Nat.le_refl n) (let ⟨x, hx⟩ := h; ⟨x, x.isLt, hx⟩)

private theorem minFinWitness_spec {n : Nat} (P : Fin n → Prop) (h : ∃ x, P x) :
    P (minFinWitness P h) ∧ ∀ y : Fin n, P y → (minFinWitness P h).val ≤ y.val := by
  suffices ∀ (k : Nat) (hle : k ≤ n) (hex : ∃ x : Fin n, x.val < k ∧ P x),
      P (minFinWitness.go P k hle hex) ∧
      ∀ y : Fin n, y.val < k → P y → (minFinWitness.go P k hle hex).val ≤ y.val by
    have hs := this n (Nat.le_refl n) (let ⟨x, hx⟩ := h; ⟨x, x.isLt, hx⟩)
    exact ⟨hs.1, fun y hy => hs.2 y y.isLt hy⟩
  intro k
  induction k with
  | zero => intro _ hex; obtain ⟨_, hx, _⟩ := hex; omega
  | succ k ih =>
    intro hle hex
    unfold minFinWitness.go
    by_cases hprev : ∃ x : Fin n, x.val < k ∧ P x
    · simp only [hprev, ↓reduceDIte]
      have ⟨hp, hmin⟩ := ih (by omega) hprev
      refine ⟨hp, fun y hy hPy => ?_⟩
      by_cases hyk : y.val < k
      · exact hmin y hyk hPy
      · have hlt : (minFinWitness.go P k (by omega) hprev).val < k := by
          obtain ⟨x, hxk, hPx⟩ := hprev
          have := hmin x hxk hPx; omega
        omega
    · simp only [hprev, ↓reduceDIte]
      have hPk : P ⟨k, by omega⟩ := by
        obtain ⟨x, hxk, hPx⟩ := hex
        have hxeq : x = ⟨k, by omega⟩ := by
          apply Fin.ext; dsimp only
          by_cases hlt : x.val < k
          · exact (hprev ⟨x, hlt, hPx⟩).elim
          · omega
        rwa [← hxeq]
      refine ⟨hPk, fun y hy hPy => ?_⟩
      change k ≤ y.val
      by_cases hlt : y.val < k
      · exact (hprev ⟨y, hlt, hPy⟩).elim
      · omega

/-- Canonical equivalence-class representative: smallest vertex in `M(v)`. -/
private noncomputable def repG {n : Nat} (G : Graph (Fin n)) (v : Fin n) : Fin n :=
  minFinWitness (fun y => eqR G v y) ⟨v, eqR_refl G v⟩

private def isRepG {n : Nat} (G : Graph (Fin n)) (e : Fin n) : Prop :=
  repG G e = e

/-- Bundled core facts of a counterexample `(G, d, a)` to `100 * n ≤ 623 * a`. -/
private structure Thm16BCore {n d a : Nat} (G : Graph (Fin n)) : Prop where
  hF : InClassF G
  hreg : IsRegular G d
  hC5 : IsC5Covered G
  ha : AlphaLe G a
  hn_pos : 0 < n
  ha_pos : 0 < a
  hWgt : 623 * (a : Int) < 100 * (n : Int)
  hWle : 20 * (n : Int) ≤ 133 * (a : Int)
  hd_le : (d : Int) ≤ (a : Int)
  heps_nn : 0 ≤ (a : Int) - (d : Int)
  heta0_pos : 0 < 7 * (a : Int) - (n : Int)
  hec_pos : 0 < 5 * (d : Int) + 2 * (a : Int) - (n : Int)
  hec_le_eta0 : 5 * (d : Int) + 2 * (a : Int) - (n : Int) ≤ 7 * (a : Int) - (n : Int)
  hm113_pos : 0 < 153 * (a : Int) - 20 * (n : Int)
  hInd : ∀ I : Fin n → Prop, (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wOne I ≤ (a : Int)
  hDeg : ∀ v : Fin n, wtSet wOne (fun u => G.Adj v u) = (d : Int)
  hMasterC5 : ∀ c : Fin 5 → Fin n, IsC5 G c →
    cI G (c 0) (c 2) + cI G (c 1) (c 3) + cI G (c 2) (c 4) +
    cI G (c 3) (c 0) + cI G (c 4) (c 1) ≤ 5 * (d : Int) + 2 * (a : Int) - (n : Int)
  heq_trans : ∀ x y z, eqR G x y → eqR G y z → eqR G x z
  hneq_c_lt : ∀ x y, ¬ eqR G x y → cI G x y < 5 * (d : Int) + 2 * (a : Int) - (n : Int)
  hNcls_ind : ∀ v u1 u2, Ncls G v u1 → Ncls G v u2 → ¬ G.Adj u1 u2
  hNcls_le : ∀ v, wtSet wOne (Ncls G v) ≤ (a : Int)
  htI_pos : ∀ v, 0 < tI G v
  htI_cap : ∀ v, 113 * tI G v ≤ 153 * (a : Int) - 20 * (n : Int)
  htI_congr : ∀ u v, eqR G u v → tI G u = tI G v
  hNcls_congr : ∀ u v w0, eqR G u v → (Ncls G u w0 ↔ Ncls G v w0)
  hsI_congr : ∀ u v w0, eqR G u v → sI G u w0 = sI G v w0
  hdelI_congr : ∀ u v w0, eqR G u v → delI G u w0 = delI G v w0
  hdelI_nn : ∀ u w0, 0 ≤ delI G u w0
  hdelI_sum : ∀ u, sumFinInt (fun w0 => if Ncls G u w0 then delI G u w0 else 0) ≤
    tI G u * ((a : Int) - (d : Int))
  hrep_eq : ∀ v, eqR G v (repG G v)
  hrep_iff : ∀ u v, eqR G u v ↔ repG G u = repG G v
  hrep_isRep : ∀ v, isRepG G (repG G v)
  hrep_sum_t : sumFinInt (fun e => if isRepG G e then tI G e else 0) = (n : Int)
  hsumT2_pos : 0 < sumFinInt (fun v => tI G v)
  hsumT2_le : 113 * sumFinInt (fun v => tI G v) ≤ (n : Int) * (153 * (a : Int) - 20 * (n : Int))

set_option maxHeartbeats 800000 in
private theorem thm16B_build_core {n d a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hreg : IsRegular G d) (hC5 : IsC5Covered G) (ha : AlphaLe G a)
    (hWgt : 623 * (a : Int) < 100 * (n : Int)) : Thm16BCore (d := d) (a := a) G := by
  have hn_pos : 0 < n := by omega
  have hInd : ∀ I : Fin n → Prop, (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wOne I ≤ (a : Int) := by
    intro I hI
    have hle := ha (fun v => decide (I v))
      (fun u v hu hv => hI u v (of_decide_eq_true hu) (of_decide_eq_true hv))
    dsimp only at hle
    have heq : wtSet wOne I = (sumFinNat (fun v => if decide (I v) then 1 else 0) : Int) := by
      unfold wtSet wOne; rw [sumFinNat_toInt]; apply sumFinInt_congr; intro v
      by_cases h : I v <;> simp [h]
    rw [heq]; omega
  have ha_pos : 0 < a := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    have h1 := hInd (fun u => u = v0) (fun u1 u2 h1 h2 huv => by rw [h1, h2] at huv; exact G.loopless _ huv)
    have hge : 1 ≤ wtSet wOne (fun u => u = v0) := by
      unfold wtSet wOne
      have hm := sumFinInt_le_of_mem (f := fun u => if u = v0 then (1 : Int) else 0)
        (fun u => by by_cases h : u = v0 <;> simp [h]) v0
      simp only [↓reduceIte] at hm
      have hcon : (sumFinInt fun u => if u = v0 then (1 : Int) else 0) =
          sumFinInt fun v => @ite Int ((fun u => u = v0) v) (Classical.propDecidable _) 1 0 :=
        sumFinInt_congr fun u => by by_cases h : u = v0 <;> simp [h]
      omega
    omega
  have hWle_nat : 20 * n ≤ 133 * a := by
    have h16 := erdos1111_fractional_le_133_20 G hF (fun _ => 1) a ha
    rw [sumFinNat_one] at h16; exact h16
  have hWle : 20 * (n : Int) ≤ 133 * (a : Int) := by omega
  have hDeg : ∀ v : Fin n, wtSet wOne (fun u => G.Adj v u) = (d : Int) := fun v => by
    rw [← cardProp_toInt_eq_wtSet, hreg v]
  have hd_le : (d : Int) ≤ (a : Int) := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    have := hInd (fun u => G.Adj v0 u) (fun _ _ h1 h2 huv => nbhd_indep hF.1 h1 h2 huv)
    rw [hDeg v0] at this; exact this
  have heps_nn : 0 ≤ (a : Int) - (d : Int) := by omega
  have heta0_pos : 0 < 7 * (a : Int) - (n : Int) := by omega
  have hm113_pos : 0 < 153 * (a : Int) - 20 * (n : Int) := by omega
  -- Master C5 identity
  have hMasterC5 : ∀ c : Fin 5 → Fin n, IsC5 G c →
      cI G (c 0) (c 2) + cI G (c 1) (c 3) + cI G (c 2) (c 4) +
      cI G (c 3) (c 0) + cI G (c 4) (c 1) ≤ 5 * (d : Int) + 2 * (a : Int) - (n : Int) := by
    intro c hc
    have hcov : wtSet wOne (ClosedNbhd G (WalkSet c)) =
        wtSet wOne (fun u => G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u) := by
      apply wtSet_congr; intro u
      constructor
      · rintro (⟨i, rfl⟩ | ⟨a0, ⟨i, rfl⟩, hau⟩)
        · match i with
          | ⟨0, _⟩ => exact Or.inr (Or.inl (G.symm (hc 0)))
          | ⟨1, _⟩ => exact Or.inl (hc 0)
          | ⟨2, _⟩ => exact Or.inr (Or.inl (hc 1))
          | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inl (hc 2)))
          | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl (hc 3))))
        · match i with
          | ⟨0, _⟩ => exact Or.inl (G.symm hau)
          | ⟨1, _⟩ => exact Or.inr (Or.inl (G.symm hau))
          | ⟨2, _⟩ => exact Or.inr (Or.inr (Or.inl (G.symm hau)))
          | ⟨3, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inl (G.symm hau))))
          | ⟨4, _⟩ => exact Or.inr (Or.inr (Or.inr (Or.inr (G.symm hau))))
      · rintro (h | h | h | h | h)
        · exact Or.inr ⟨c 0, ⟨0, rfl⟩, G.symm h⟩
        · exact Or.inr ⟨c 1, ⟨1, rfl⟩, G.symm h⟩
        · exact Or.inr ⟨c 2, ⟨2, rfl⟩, G.symm h⟩
        · exact Or.inr ⟨c 3, ⟨3, rfl⟩, G.symm h⟩
        · exact Or.inr ⟨c 4, ⟨4, rfl⟩, G.symm h⟩
    have hdc : 5 * (d : Int) = wtSet wOne (ClosedNbhd G (WalkSet c)) +
        (cI G (c 0) (c 2) + cI G (c 1) (c 3) + cI G (c 2) (c 4) + cI G (c 3) (c 0) + cI G (c 4) (c 1)) := by
      have h5d : 5 * (d : Int) =
          wtSet wOne (fun u => G.Adj (c 0) u) + wtSet wOne (fun u => G.Adj (c 1) u) +
          wtSet wOne (fun u => G.Adj (c 2) u) + wtSet wOne (fun u => G.Adj (c 3) u) +
          wtSet wOne (fun u => G.Adj (c 4) u) := by
        rw [hDeg (c 0), hDeg (c 1), hDeg (c 2), hDeg (c 3), hDeg (c 4)]; omega
      rw [h5d, hcov]
      dsimp only [cI, wtSet, wOne]
      simp only [← sumFinInt_add]
      apply sumFinInt_congr; intro u
      let b0 := decide (G.Adj (c 0) u)
      let b1 := decide (G.Adj (c 1) u)
      let b2 := decide (G.Adj (c 2) u)
      let b3 := decide (G.Adj (c 3) u)
      let b4 := decide (G.Adj (c 4) u)
      have hnc : ∀ i j : Fin 5, G.Adj (c i) (c j) → !(decide (G.Adj (c i) u) && decide (G.Adj (c j) u)) = true := by
        intro i j hij
        cases hi : decide (G.Adj (c i) u) <;> cases hj : decide (G.Adj (c j) u)
        · rfl
        · rfl
        · rfl
        · exfalso; exact hF.1 (c i) (c j) u hij (of_decide_eq_true hj) (of_decide_eq_true hi)
      have hbit := rC5_bit_double_count b0 b1 b2 b3 b4
        (hnc 0 1 (hc 0)) (hnc 1 2 (hc 1)) (hnc 2 3 (hc 2)) (hnc 3 4 (hc 3)) (hnc 4 0 (hc 4))
      have h1 : ∀ (P : Prop) {inst : Decidable P}, (@ite Int P inst 1 0) = b2i (decide P) := by
        intro P inst; by_cases hp : P <;> simp [hp, b2i]
      have h2 : ∀ (P Q : Prop) {inst : Decidable (P ∧ Q)},
          (@ite Int (P ∧ Q) inst 1 0) = b2i (decide P && decide Q) := by
        intro P Q inst; by_cases hp : P <;> by_cases hq : Q <;> simp [hp, hq, b2i]
      have h5 : ∀ {inst : Decidable (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u)},
          (@ite Int (G.Adj (c 0) u ∨ G.Adj (c 1) u ∨ G.Adj (c 2) u ∨ G.Adj (c 3) u ∨ G.Adj (c 4) u) inst 1 0) =
          b2i (b0 || b1 || b2 || b3 || b4) := by
        intro inst
        by_cases h0' : G.Adj (c 0) u <;> by_cases h1' : G.Adj (c 1) u <;>
        by_cases h2' : G.Adj (c 2) u <;> by_cases h3' : G.Adj (c 3) u <;>
        by_cases h4' : G.Adj (c 4) u <;> simp [b0, b1, b2, b3, b4, b2i, h0', h1', h2', h3', h4']
      rw [h5, h2, h2, h2, h2, h2, h1, h1, h1, h1, h1]
      exact hbit
    have hRest : wtSet wOne (fun u => ¬ ClosedNbhd G (WalkSet c) u) ≤ 2 * (a : Int) := by
      obtain ⟨f, hfb, hfp⟩ := inClassF_rest_bipartite hF ⟨by decide, isC5_iff_isClosedWalk5.mp hc⟩
      have hcol2 : ColorableOn G (fun u => ¬ ClosedNbhd G (WalkSet c) u) 2 := ⟨f, hfb, hfp⟩
      simpa using wtSet_le_of_colorableOn (w := wOne) wOne_nonneg hcol2 (fun I _ hIind => hInd I hIind)
    have hpart := wtSet_partition wOne (fun _ => True) (ClosedNbhd G (WalkSet c))
    have hT : wtSet wOne (fun _ : Fin n => True) = (n : Int) := by
      unfold wtSet wOne; simpa using sumFinInt_one (n := n)
    have hP1 : wtSet wOne (fun u => True ∧ ClosedNbhd G (WalkSet c) u) = wtSet wOne (ClosedNbhd G (WalkSet c)) :=
      wtSet_congr wOne fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    have hP2 : wtSet wOne (fun u => True ∧ ¬ ClosedNbhd G (WalkSet c) u) = wtSet wOne (fun u => ¬ ClosedNbhd G (WalkSet c) u) :=
      wtSet_congr wOne fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
    omega
  have hec_pos : 0 < 5 * (d : Int) + 2 * (a : Int) - (n : Int) := by
    obtain ⟨c, hc, _⟩ := hC5 ⟨0, hn_pos⟩
    have hm := hMasterC5 c hc
    have hpos : 0 < cI G (c 0) (c 2) :=
      wtSet_pos_of_mem (w := wOne) wOne_nonneg ⟨hc 0, G.symm (hc 1)⟩ (wOne_pos _)
    have h1 := cI_nonneg G (c 1) (c 3); have h2 := cI_nonneg G (c 2) (c 4)
    have h3 := cI_nonneg G (c 3) (c 0); have h4 := cI_nonneg G (c 4) (c 1)
    omega
  have hec_le_eta0 : 5 * (d : Int) + 2 * (a : Int) - (n : Int) ≤ 7 * (a : Int) - (n : Int) := by omega
  -- Non-equivalent common-neighbor strict cap `cI x y < ecI`
  have hneq_c_lt : ∀ x y, ¬ eqR G x y → cI G x y < 5 * (d : Int) + 2 * (a : Int) - (n : Int) := by
    intro x y hneq
    by_cases hadj : G.Adj x y
    · rw [cI_adj_zero hF.1 hadj]; exact hec_pos
    · by_cases hcom : ∃ z, G.Adj x z ∧ G.Adj y z
      · obtain ⟨z, hxz, hyz⟩ := hcom
        have hex : ∃ u u', G.Adj x u ∧ G.Adj y u' ∧ G.Adj u u' := by
          apply Classical.byContradiction; intro hno
          apply hneq; right; exact ⟨hadj, fun u u' hxu hyu' huu' => hno ⟨u, u', hxu, hyu', huu'⟩⟩
        obtain ⟨u, u', hxu, hyu', huu'⟩ := hex
        let c : Fin 5 → Fin n := fun i => match i.val with | 0 => x | 1 => z | 2 => y | 3 => u' | _ => u
        have hc : IsC5 G c := rFin5_elim hxz (G.symm hyz) hyu' (G.symm huu') (G.symm hxu)
        have hm := hMasterC5 c hc
        have hpos : 0 < cI G u z :=
          wtSet_pos_of_mem (w := wOne) wOne_nonneg ⟨G.symm hxu, G.symm hxz⟩ (wOne_pos _)
        have hc1 := cI_nonneg G z u'; have hc2 := cI_nonneg G y u; have hc3 := cI_nonneg G u' x
        change cI G x y + cI G z u' + cI G y u + cI G u' x + cI G u z ≤ _ at hm
        omega
      · have h0 : cI G x y = 0 := by
          unfold cI wtSet; refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          have : ¬ (G.Adj x u ∧ G.Adj y u) := fun h => hcom ⟨u, h⟩
          simp [this]
        omega
  -- Equivalent common-neighbor lower bound `2*d - a ≤ cI x y`
  have heq_c_lb : ∀ x y, eqR G x y → 2 * (d : Int) - (a : Int) ≤ cI G x y := by
    intro x y hxy
    have hind : wtSet wOne (fun u => G.Adj x u ∨ G.Adj y u) ≤ (a : Int) := by
      apply hInd; intro u1 u2 h1 h2 hu12
      rcases hxy with rfl | ⟨_, hne⟩
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact nbhd_indep hF.1 h1 h2 hu12
      · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact nbhd_indep hF.1 h1 h2 hu12
        · exact hne u1 u2 h1 h2 hu12
        · exact hne u2 u1 h2 h1 (G.symm hu12)
        · exact nbhd_indep hF.1 h1 h2 hu12
    have huni := wtSet_union_add_inter wOne (fun u => G.Adj x u) (fun u => G.Adj y u)
    rw [hDeg x, hDeg y] at huni
    change wtSet wOne (fun u => G.Adj x u ∨ G.Adj y u) + cI G x y = (d : Int) + (d : Int) at huni
    omega
  -- Transitivity of eqR (from 623*a < 100*n => 3*d - 2*a > ecI)
  have heq_trans : ∀ x y z, eqR G x y → eqR G y z → eqR G x z := by
    intro x y z hxy hyz
    apply Classical.byContradiction; intro hneq
    have hlt := hneq_c_lt x z hneq
    have hcx := heq_c_lb y x (eqR_symm hxy)
    have hcz := heq_c_lb y z hyz
    have hie : cI G y x + cI G y z ≤ (d : Int) + cI G x z := by
      rw [← hDeg y]
      dsimp only [cI, wtSet, wOne]
      rw [← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_le; intro u
      by_cases hyu : G.Adj y u <;> by_cases hxu : G.Adj x u <;> by_cases hzu : G.Adj z u <;>
        simp [hyu, hxu, hzu]
    omega
  -- Ncls independence and class size cap via Theorem 16
  have hNcls_ind : ∀ v u1 u2, Ncls G v u1 → Ncls G v u2 → ¬ G.Adj u1 u2 := by
    intro v u1 u2 ⟨x1, hx1, h1⟩ ⟨x2, hx2, h2⟩ hu12
    have hx12 := heq_trans x1 v x2 (eqR_symm hx1) hx2
    rcases hx12 with rfl | ⟨_, hne⟩
    · exact nbhd_indep hF.1 h1 h2 hu12
    · exact hne u1 u2 h1 h2 hu12
  have hNcls_le : ∀ v, wtSet wOne (Ncls G v) ≤ (a : Int) := fun v => hInd (Ncls G v) (hNcls_ind v)
  have hM_ind : ∀ v x y, eqR G v x → eqR G v y → ¬ G.Adj x y := by
    intro v x y hx hy hxy
    rcases heq_trans x v y (eqR_symm hx) hy with rfl | ⟨hna, _⟩
    · exact G.loopless x hxy
    · exact hna hxy
  have htI_pos : ∀ v, 0 < tI G v := fun v =>
    wtSet_pos_of_mem (w := wOne) wOne_nonneg (eqR_refl G v) (wOne_pos _)
  have htI_le_a : ∀ v, tI G v ≤ (a : Int) := fun v => hInd (fun y => eqR G v y) (hM_ind v)
  have htI_cap : ∀ v, 113 * tI G v ≤ 153 * (a : Int) - 20 * (n : Int) := by
    intro v
    let Mv (u : Fin n) : Prop := eqR G v u
    let Nv (u : Fin n) : Prop := Ncls G v u
    let Rem (u : Fin n) : Prop := ¬ Mv u ∧ ¬ Nv u
    have hdisjMN : ∀ u, ¬ (Mv u ∧ Nv u) := fun u ⟨hM, x, hMx, hxu⟩ => hM_ind v x u hMx hM hxu
    let tNat : Nat := cardProp Mv
    have htNat_eq : (tNat : Int) = tI G v := cardProp_toInt_eq_wtSet Mv
    have htNat_le : tNat ≤ a := by have := htI_le_a v; omega
    let wRem : Fin n → Nat := fun u => if decide (Rem u) then 1 else 0
    have hRem_alpha : AlphaWLe G wRem (a - tNat) := by
      intro I hIind
      let J (u : Fin n) : Prop := (I u = true ∧ Rem u) ∨ Mv u
      have hJ_disj : ∀ u, ¬ ((I u = true ∧ Rem u) ∧ Mv u) := fun u ⟨⟨_, hR⟩, hM⟩ => hR.1 hM
      have hJ_ind : ∀ u1 u2, J u1 → J u2 → ¬ G.Adj u1 u2 := by
        intro u1 u2 h1 h2 hu12
        rcases h1 with ⟨hI1, hR1⟩ | hM1 <;> rcases h2 with ⟨hI2, hR2⟩ | hM2
        · exact hIind u1 u2 hI1 hI2 hu12
        · exact hR1.2 ⟨u2, hM2, G.symm hu12⟩
        · exact hR2.2 ⟨u1, hM1, hu12⟩
        · exact hM_ind v u1 u2 hM1 hM2 hu12
      have hJ_le := hInd J hJ_ind
      rw [wtSet_union_disjoint wOne hJ_disj] at hJ_le
      have hIR : wtSet wOne (fun u => I u = true ∧ Rem u) = (sumFinNat (fun u => if I u then wRem u else 0) : Int) := by
        unfold wtSet wOne; rw [sumFinNat_toInt]; apply sumFinInt_congr; intro u
        dsimp only [wRem]
        by_cases hIu : I u = true <;> by_cases hRu : Rem u <;> simp [hIu, hRu]
      change wtSet wOne (fun u => I u = true ∧ Rem u) + tI G v ≤ (a : Int) at hJ_le
      rw [hIR, ← htNat_eq] at hJ_le
      omega
    have h16 := erdos1111_fractional_le_133_20 G hF wRem (a - tNat) hRem_alpha
    have hsumRem : (sumFinNat wRem : Int) = wtSet wOne Rem := by
      unfold wtSet wOne; rw [sumFinNat_toInt]; apply sumFinInt_congr; intro u
      dsimp only [wRem]; by_cases h : Rem u <;> simp [h]
    have hpart : (n : Int) = tI G v + wtSet wOne Nv + wtSet wOne Rem := by
      have hp := wtSet_partition wOne (fun _ => True) (fun u => Mv u ∨ Nv u)
      have hT : wtSet wOne (fun _ : Fin n => True) = (n : Int) := by
        unfold wtSet wOne; simpa using sumFinInt_one (n := n)
      have h1 : wtSet wOne (fun u => True ∧ (Mv u ∨ Nv u)) = tI G v + wtSet wOne Nv := by
        rw [wtSet_congr wOne (Q := fun u => Mv u ∨ Nv u) (fun _ => ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩)]
        exact wtSet_union_disjoint wOne hdisjMN
      have h2 : wtSet wOne (fun u => True ∧ ¬ (Mv u ∨ Nv u)) = wtSet wOne Rem :=
        wtSet_congr wOne fun _ =>
          ⟨fun ⟨_, h⟩ => ⟨fun h1 => h (Or.inl h1), fun h2 => h (Or.inr h2)⟩,
           fun ⟨h1, h2⟩ => ⟨trivial, fun h => h.elim h1 h2⟩⟩
      omega
    have hNv_le := hNcls_le v
    have hNv_eq : wtSet wOne Nv = wtSet wOne (Ncls G v) := wtSet_congr wOne fun _ => Iff.rfl
    rw [hNv_eq] at hpart
    have hsub : ((a - tNat : Nat) : Int) = (a : Int) - tI G v := by omega
    have h16I : 20 * (sumFinNat wRem : Int) ≤ 133 * ((a - tNat : Nat) : Int) := by omega
    rw [hsumRem, hsub] at h16I
    omega
  -- Congruence and deficit identities
  have htI_congr : ∀ u v, eqR G u v → tI G u = tI G v := fun u v huv =>
    wtSet_congr wOne fun y => ⟨fun h => heq_trans v u y (eqR_symm huv) h, fun h => heq_trans u v y huv h⟩
  have hNcls_congr : ∀ u v w0, eqR G u v → (Ncls G u w0 ↔ Ncls G v w0) := fun u v w0 huv =>
    ⟨fun ⟨x, hx, hxw⟩ => ⟨x, heq_trans v u x (eqR_symm huv) hx, hxw⟩,
     fun ⟨x, hx, hxw⟩ => ⟨x, heq_trans u v x huv hx, hxw⟩⟩
  have hsI_congr : ∀ u v w0, eqR G u v → sI G u w0 = sI G v w0 := fun u v w0 huv =>
    wtSet_congr wOne fun y => ⟨fun ⟨h1, h2⟩ => ⟨heq_trans v u y (eqR_symm huv) h1, h2⟩,
      fun ⟨h1, h2⟩ => ⟨heq_trans u v y huv h1, h2⟩⟩
  have hdelI_congr : ∀ u v w0, eqR G u v → delI G u w0 = delI G v w0 := fun u v w0 huv => by
    unfold delI; rw [htI_congr u v huv, hsI_congr u v w0 huv]
  have hdelI_nn : ∀ u w0, 0 ≤ delI G u w0 := fun u w0 => by
    unfold delI sI tI
    have hle : wtSet wOne (fun y => eqR G u y ∧ G.Adj w0 y) ≤ wtSet wOne (fun y => eqR G u y) :=
      wtSet_mono wOne_nonneg fun _ h => h.1
    omega
  have hdelI_sum : ∀ u, sumFinInt (fun w0 => if Ncls G u w0 then delI G u w0 else 0) ≤
      tI G u * ((a : Int) - (d : Int)) := by
    intro u
    have hsplit : sumFinInt (fun w0 => if Ncls G u w0 then delI G u w0 else 0) =
        tI G u * wtSet wOne (Ncls G u) - sumFinInt (fun w0 => if Ncls G u w0 then sI G u w0 else 0) := by
      unfold delI
      have h1 : sumFinInt (fun w0 => if Ncls G u w0 then tI G u - sI G u w0 else 0) =
          sumFinInt (fun w0 => if Ncls G u w0 then tI G u else 0) -
          sumFinInt (fun w0 => if Ncls G u w0 then sI G u w0 else 0) := by
        rw [← sumFinInt_sub]; apply sumFinInt_congr; intro w0
        by_cases h : Ncls G u w0 <;> simp [h]
      have h2 : sumFinInt (fun w0 => if Ncls G u w0 then tI G u else 0) = tI G u * wtSet wOne (Ncls G u) := by
        unfold wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro w0
        by_cases h : Ncls G u w0 <;> simp [h]
      omega
    have hswap : sumFinInt (fun w0 => if Ncls G u w0 then sI G u w0 else 0) = tI G u * (d : Int) := by
      have hL : sumFinInt (fun w0 => if Ncls G u w0 then sI G u w0 else 0) =
          sumFinInt (fun w0 => sumFinInt (fun y => if eqR G u y ∧ G.Adj y w0 then (1 : Int) else 0)) := by
        apply sumFinInt_congr; intro w0
        by_cases hN : Ncls G u w0
        · simp only [hN, ↓reduceIte, sI, wtSet, wOne]
          apply sumFinInt_congr; intro y
          by_cases he : eqR G u y <;> by_cases ha' : G.Adj w0 y
          · simp [he, ha', G.symm ha']
          · have hs : ¬ G.Adj y w0 := fun g => ha' (G.symm g); simp [he, ha', hs]
          · simp [he]
          · simp [he]
        · simp only [hN, ↓reduceIte]; symm
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          have : ¬ (eqR G u y ∧ G.Adj y w0) := fun ⟨h1, h2⟩ => hN ⟨y, h1, h2⟩
          simp [this]
      rw [hL, sumFinInt_comm]
      have hR : sumFinInt (fun y => sumFinInt (fun w0 => if eqR G u y ∧ G.Adj y w0 then (1 : Int) else 0)) =
          sumFinInt (fun y => if eqR G u y then (d : Int) else 0) := by
        apply sumFinInt_congr; intro y
        by_cases he : eqR G u y
        · simp only [he, true_and, ↓reduceIte]; exact hDeg y
        · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
      rw [hR]
      unfold tI wtSet wOne; rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro y; by_cases he : eqR G u y <;> simp [he]
    rw [hsplit, hswap]
    have hNle := hNcls_le u
    have hm := Int.mul_le_mul_of_nonneg_left hNle (Int.le_of_lt (htI_pos u))
    grind
  -- Canonical representative properties
  have hrep_eq : ∀ v, eqR G v (repG G v) := fun v =>
    (minFinWitness_spec (fun y => eqR G v y) ⟨v, eqR_refl G v⟩).1
  have hrep_min : ∀ v y, eqR G v y → (repG G v).val ≤ y.val := fun v y hy =>
    (minFinWitness_spec (fun z => eqR G v z) ⟨v, eqR_refl G v⟩).2 y hy
  have hrep_iff : ∀ u v, eqR G u v ↔ repG G u = repG G v := by
    intro u v; constructor
    · intro huv
      have h1 : (repG G u).val ≤ (repG G v).val := hrep_min u (repG G v) (heq_trans u v (repG G v) huv (hrep_eq v))
      have h2 : (repG G v).val ≤ (repG G u).val := hrep_min v (repG G u) (heq_trans v u (repG G u) (eqR_symm huv) (hrep_eq u))
      exact Fin.ext (by omega)
    · intro heq
      have h1 := hrep_eq u; rw [heq] at h1
      exact heq_trans u (repG G v) v h1 (eqR_symm (hrep_eq v))
  have hrep_isRep : ∀ v, isRepG G (repG G v) := fun v =>
    ((hrep_iff (repG G v) v).mp (eqR_symm (hrep_eq v)))
  have hrep_sum_t : sumFinInt (fun e => if isRepG G e then tI G e else 0) = (n : Int) := by
    have h1 : sumFinInt (fun e => if isRepG G e then tI G e else 0) =
        sumFinInt (fun e => sumFinInt (fun v => if repG G v = e then (1 : Int) else 0)) := by
      apply sumFinInt_congr; intro e
      by_cases he : isRepG G e
      · simp only [he, ↓reduceIte, tI, wtSet, wOne]
        apply sumFinInt_congr; intro v
        have hiff : eqR G e v ↔ repG G v = e := by
          constructor
          · intro h; rw [← (hrep_iff e v).mp h, he]
          · intro h; exact (hrep_iff e v).mpr (by rw [he, h])
        by_cases h : eqR G e v
        · simp [h, hiff.mp h]
        · have h' : repG G v ≠ e := fun g => h (hiff.mpr g)
          simp [h, h']
      · simp only [he, ↓reduceIte]; symm
        refine (sumFinInt_congr fun v => ?_).trans sumFinInt_zero
        have hne : repG G v ≠ e := fun g => he (g ▸ hrep_isRep v)
        simp [hne]
    rw [h1, sumFinInt_comm]
    have h2 : sumFinInt (fun v => sumFinInt (fun e => if repG G v = e then (1 : Int) else 0)) =
        sumFinInt (fun _ : Fin n => (1 : Int)) := by
      apply sumFinInt_congr; intro v
      have hupd : sumFinInt (fun e : Fin n => if e = repG G v then (1 : Int) else 0) = 1 := by
        have h := sumFinInt_congr (f := fun e : Fin n => if e = repG G v then (1 : Int) else 0)
          (g := fun e : Fin n => (0 : Int) + if e = repG G v then 1 else 0) (fun _ => by simp)
        -- direct induction on Fin n
        have hsing : ∀ {m : Nat} (x0 : Fin m), sumFinInt (fun e : Fin m => if e = x0 then (1 : Int) else 0) = 1 := by
          intro m
          induction m with
          | zero => intro x0; exact Fin.elim0 x0
          | succ m ihm =>
            intro x0
            cases x0 using Fin.cases with
            | zero =>
              simp only [sumFinInt]
              have hz : sumFinInt (fun e : Fin m => if e.succ = (0 : Fin (m + 1)) then (1 : Int) else 0) = 0 := by
                refine (sumFinInt_congr fun e => ?_).trans sumFinInt_zero
                simp [Fin.succ_ne_zero]
              have h0eq : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := rfl
              rw [h0eq, hz]; simp
            | succ x0' =>
              simp only [sumFinInt]
              have h0ne : (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) ≠ x0'.succ := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [h0ne, ↓reduceIte]
              have ht : sumFinInt (fun e : Fin m => if e.succ = x0'.succ then (1 : Int) else 0) =
                  sumFinInt (fun e : Fin m => if e = x0' then (1 : Int) else 0) := by
                apply sumFinInt_congr; intro e
                by_cases h' : e = x0'
                · subst h'; simp
                · have hne' : e.succ ≠ x0'.succ := fun g => h' (Fin.succ_inj.mp g)
                  simp [h', hne']
              rw [ht, ihm x0']; omega
        exact hsing (repG G v)
      exact (sumFinInt_congr fun e => by
        by_cases h : repG G v = e
        · subst h; simp
        · have hs : e ≠ repG G v := Ne.symm h; simp [h, hs]).trans hupd
    rw [h2, sumFinInt_one]
  have hsumT2_pos : 0 < sumFinInt (fun v => tI G v) := by
    let v0 : Fin n := ⟨0, hn_pos⟩
    have hm := sumFinInt_le_of_mem (f := fun v => tI G v) (fun v => Int.le_of_lt (htI_pos v)) v0
    have := htI_pos v0; omega
  have hsumT2_le : 113 * sumFinInt (fun v => tI G v) ≤ (n : Int) * (153 * (a : Int) - 20 * (n : Int)) := by
    rw [← sumFinInt_mul_left]
    have hrhs : (n : Int) * (153 * (a : Int) - 20 * (n : Int)) =
        sumFinInt (fun _ : Fin n => 153 * (a : Int) - 20 * (n : Int)) := by
      have := sumFinInt_mul_right (fun _ : Fin n => (1 : Int)) (153 * (a : Int) - 20 * (n : Int))
      rw [sumFinInt_one] at this
      rw [← this]; apply sumFinInt_congr; intro _; simp
    rw [hrhs]; exact sumFinInt_le htI_cap
  exact ⟨hF, hreg, hC5, ha, hn_pos, ha_pos, hWgt, hWle, hd_le, heps_nn, heta0_pos, hec_pos,
    hec_le_eta0, hm113_pos, hInd, hDeg, hMasterC5, heq_trans, hneq_c_lt, hNcls_ind, hNcls_le,
    htI_pos, htI_cap, htI_congr, hNcls_congr, hsI_congr, hdelI_congr, hdelI_nn, hdelI_sum,
    hrep_eq, hrep_iff, hrep_isRep, hrep_sum_t, hsumT2_pos, hsumT2_le⟩

/-! ### Section 3: Shared Regular König Flow & Terms 1, 4, 5 Double-Count -/

/-- Non-adjacent, non-equivalent pair predicate. -/
private def isNA {n : Nat} (G : Graph (Fin n)) (x y : Fin n) : Prop :=
  ¬ eqR G x y ∧ ¬ G.Adj x y

/-- Canonical König flow `m_xy` on `G[N(x)\N(y), N(y)\N(x)]` for any non-adjacent `x, y`. -/
private theorem reg_konig_exists {n d a : Nat} {G : Graph (Fin n)} (C : Thm16BCore (d := d) (a := a) G)
    {x y : Fin n} (hna : ¬ G.Adj x y) :
    let A (u : Fin n) : Prop := G.Adj x u ∧ ¬ G.Adj y u
    let B (v' : Fin n) : Prop := G.Adj y v' ∧ ¬ G.Adj x v'
    ∃ m : Fin n → Fin n → Int,
      IsValidFlow G wOne A B m ∧
      (d : Int) - cI G x y - ((a : Int) - (d : Int)) ≤ flowVal m ∧
      flowVal m ≤ (d : Int) - cI G x y := by
  let A (u : Fin n) : Prop := G.Adj x u ∧ ¬ G.Adj y u
  let B (v' : Fin n) : Prop := G.Adj y v' ∧ ¬ G.Adj x v'
  let Cset (u : Fin n) : Prop := G.Adj x u ∧ G.Adj y u
  have hdisjAB : ∀ u, ¬ (A u ∧ B u) := fun _ ⟨h1, h2⟩ => h1.2 h2.1
  obtain ⟨m, Scov, hm_valid, hScov_sub, hScov_cov, hfv_eq⟩ :=
    weighted_konig_flow G wOne wOne_nonneg A B hdisjAB
  have hA_eq : wtSet wOne A = (d : Int) - cI G x y := by
    have hp := wtSet_partition wOne (fun u => G.Adj x u) (fun u => G.Adj y u)
    rw [C.hDeg x] at hp; exact by dsimp only [cI, A] at *; omega
  have hB_eq : wtSet wOne B = (d : Int) - cI G x y := by
    have hp := wtSet_partition wOne (fun u => G.Adj y u) (fun u => G.Adj x u)
    have h1 : wtSet wOne (fun u => G.Adj y u ∧ G.Adj x u) = cI G x y :=
      wtSet_congr wOne fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
    rw [C.hDeg y, h1] at hp; exact by dsimp only [B] at *; omega
  have hfv_le : flowVal m ≤ (d : Int) - cI G x y := by
    rw [← hA_eq]; unfold flowVal wtSet
    exact sumFinInt_le hm_valid.row_le
  have hfv_lb : (d : Int) - cI G x y - ((a : Int) - (d : Int)) ≤ flowVal m := by
    let Iind (u : Fin n) : Prop := ((A u ∨ B u) ∧ ¬ Scov u) ∨ Cset u
    have hI_ind : ∀ u v, Iind u → Iind v → ¬ G.Adj u v := by
      intro u v hu hv huv
      rcases hu with ⟨hABu, hnu⟩ | hCu <;> rcases hv with ⟨hABv, hnv⟩ | hCv
      · rcases hABu with hAu | hBu <;> rcases hABv with hAv | hBv
        · exact nbhd_indep C.hF.1 hAu.1 hAv.1 huv
        · exact (hScov_cov u v hAu hBv huv).elim hnu hnv
        · exact (hScov_cov v u hAv hBu (G.symm huv)).elim hnv hnu
        · exact nbhd_indep C.hF.1 hBu.1 hBv.1 huv
      · rcases hABu with hAu | hBu
        · exact nbhd_indep C.hF.1 hAu.1 hCv.1 huv
        · exact nbhd_indep C.hF.1 hBu.1 hCv.2 huv
      · rcases hABv with hAv | hBv
        · exact nbhd_indep C.hF.1 hCu.1 hAv.1 huv
        · exact nbhd_indep C.hF.1 hCu.2 hBv.1 huv
      · exact nbhd_indep C.hF.1 hCu.1 hCv.1 huv
    have hI_le := C.hInd Iind hI_ind
    have hI_wt : wtSet wOne Iind = wtSet wOne A + wtSet wOne B - wtSet wOne Scov + cI G x y := by
      have hdisjC : ∀ u, ¬ (((A u ∨ B u) ∧ ¬ Scov u) ∧ Cset u) := fun u ⟨⟨hAB, _⟩, hC⟩ =>
        hAB.elim (fun hA => hA.2 hC.2) (fun hB => hB.2 hC.1)
      rw [wtSet_union_disjoint wOne hdisjC]
      have hp := wtSet_partition wOne (fun u => A u ∨ B u) Scov
      have h1 : wtSet wOne (fun u => (A u ∨ B u) ∧ Scov u) = wtSet wOne Scov :=
        wtSet_congr wOne fun u => ⟨fun h => h.2, fun h => ⟨hScov_sub u h, h⟩⟩
      have h2 : wtSet wOne (fun u => A u ∨ B u) = wtSet wOne A + wtSet wOne B :=
        wtSet_union_disjoint wOne hdisjAB
      change wtSet wOne (fun u => (A u ∨ B u) ∧ ¬ Scov u) + cI G x y = _
      omega
    have _ := hna
    omega
  exact ⟨m, hm_valid, hfv_lb, hfv_le⟩

/-- `S_neq` lower bound & exact `N_na` count. -/
private theorem reg_Sneq_and_Nna {n d a : Nat} {G : Graph (Fin n)} (C : Thm16BCore (d := d) (a := a) G) :
    let dI : Int := (d : Int)
    let nI : Int := (n : Int)
    let sumT2 : Int := sumFinInt (fun v => tI G v)
    let Sneq : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y else 0))
    let Nna : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then (1 : Int) else 0))
    dI * (nI * dI - sumT2) ≤ Sneq ∧ Nna = nI * nI - nI * dI - sumT2 := by
  let dI : Int := (d : Int)
  let nI : Int := (n : Int)
  let sumT2 : Int := sumFinInt (fun v => tI G v)
  let Sneq : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y else 0))
  let Nna : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then (1 : Int) else 0))
  have hSall : sumFinInt (fun x => sumFinInt (fun y => cI G x y)) = nI * dI ^ 2 := by
    have h1 : sumFinInt (fun x => sumFinInt (fun y => cI G x y)) =
        sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun z => if G.Adj x z ∧ G.Adj y z then (1 : Int) else 0))) :=
      sumFinInt_congr fun x => sumFinInt_congr fun y => by
        unfold cI wtSet wOne; exact sumFinInt_congr fun z => by by_cases h : G.Adj x z ∧ G.Adj y z <;> simp [h]
    have h2 : ∀ x, sumFinInt (fun y => sumFinInt (fun z => if G.Adj x z ∧ G.Adj y z then (1 : Int) else 0)) = dI ^ 2 := by
      intro x; rw [sumFinInt_comm]
      have h3 : sumFinInt (fun z => sumFinInt (fun y => if G.Adj x z ∧ G.Adj y z then (1 : Int) else 0)) =
          sumFinInt (fun z => if G.Adj x z then dI else 0) := by
        apply sumFinInt_congr; intro z
        by_cases hxz : G.Adj x z
        · simp only [hxz, true_and, ↓reduceIte]
          have hsym : sumFinInt (fun y => if G.Adj y z then (1 : Int) else 0) = wtSet wOne (fun y => G.Adj z y) :=
            sumFinInt_congr fun y => by
              by_cases h : G.Adj y z
              · simp [h, G.symm h, wOne]
              · have hs : ¬ G.Adj z y := fun g => h (G.symm g); simp [h, hs]
          rw [hsym, C.hDeg z]
        · simp only [hxz, false_and, ↓reduceIte, sumFinInt_zero]
      rw [h3]
      have h4 : sumFinInt (fun z => if G.Adj x z then dI else 0) = dI * wtSet wOne (fun z => G.Adj x z) := by
        unfold wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
        by_cases h : G.Adj x z <;> simp [h]
      rw [h4, C.hDeg x]; grind
    rw [h1]
    have h5 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun z => if G.Adj x z ∧ G.Adj y z then (1 : Int) else 0))) =
        sumFinInt (fun _ : Fin n => dI ^ 2) := sumFinInt_congr h2
    rw [h5]
    have h6 := sumFinInt_mul_right (fun _ : Fin n => (1 : Int)) (dI ^ 2)
    rw [sumFinInt_one] at h6
    rw [← h6]; apply sumFinInt_congr; intro _; simp
  have hSsplit : sumFinInt (fun x => sumFinInt (fun y => cI G x y)) =
      Sneq + sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y else 0)) := by
    dsimp only [Sneq]; rw [← sumFinInt_add]
    apply sumFinInt_congr; intro x; rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
    by_cases he : eqR G x y
    · have hna : ¬ isNA G x y := fun h => h.1 he
      simp [he, hna]
    · by_cases hadj : G.Adj x y
      · have hna : ¬ isNA G x y := fun h => h.2 hadj
        rw [cI_adj_zero C.hF.1 hadj]; simp [he, hna]
      · have hna : isNA G x y := ⟨he, hadj⟩
        simp [he, hna]
  have hSeq_le : sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y else 0)) ≤ dI * sumT2 := by
    dsimp only [sumT2]; rw [← sumFinInt_mul_left]
    apply sumFinInt_le; intro x
    have hrhs : dI * tI G x = sumFinInt (fun y => if eqR G x y then dI else 0) := by
      unfold tI wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
      by_cases h : eqR G x y <;> simp [h]
    rw [hrhs]; apply sumFinInt_le; intro y
    by_cases h : eqR G x y
    · simp only [h, ↓reduceIte]
      have hle : cI G x y ≤ wtSet wOne (fun u => G.Adj x u) := wtSet_mono wOne_nonneg fun _ g => g.1
      rw [C.hDeg x] at hle; exact hle
    · simp [h]
  have hSneq : dI * (nI * dI - sumT2) ≤ Sneq := by grind
  have hNna : Nna = nI * nI - nI * dI - sumT2 := by
    have hrow : ∀ x, sumFinInt (fun y => if isNA G x y then (1 : Int) else 0) = nI - dI - tI G x := by
      intro x
      have htot : sumFinInt (fun y => (if isNA G x y then (1 : Int) else 0) +
          (if G.Adj x y then (1 : Int) else 0) + (if eqR G x y then (1 : Int) else 0)) = nI := by
        dsimp only [nI]; rw [← sumFinInt_one (n := n)]; apply sumFinInt_congr; intro y
        by_cases he : eqR G x y
        · have hna : ¬ G.Adj x y := by
            rcases he with rfl | ⟨h1, _⟩
            · exact G.loopless x
            · exact h1
          have his : ¬ isNA G x y := fun h => h.1 he
          simp [he, hna, his]
        · by_cases ha' : G.Adj x y
          · have his : ¬ isNA G x y := fun h => h.2 ha'
            simp [he, ha', his]
          · have his : isNA G x y := ⟨he, ha'⟩
            simp [he, ha', his]
      rw [sumFinInt_add, sumFinInt_add] at htot
      change sumFinInt (fun y => if isNA G x y then (1 : Int) else 0) +
        wtSet wOne (fun y => G.Adj x y) + tI G x = nI at htot
      rw [C.hDeg x] at htot; omega
    dsimp only [Nna, sumT2]
    have h1 := sumFinInt_congr hrow
    rw [h1, sumFinInt_sub, sumFinInt_sub]
    have hnn : sumFinInt (fun _ : Fin n => nI) = nI * nI := by
      have h := sumFinInt_mul_right (fun _ : Fin n => (1 : Int)) nI
      rw [sumFinInt_one] at h; rw [← h]; apply sumFinInt_congr; intro _; simp
    have hnd : sumFinInt (fun _ : Fin n => dI) = nI * dI := by
      have h := sumFinInt_mul_right (fun _ : Fin n => (1 : Int)) dI
      rw [sumFinInt_one] at h; rw [← h]; apply sumFinInt_congr; intro _; simp
    rw [hnn, hnd]
  exact ⟨hSneq, hNna⟩

/-- Exact Terms 4 & 5 double-count with `x ≈ y` subtraction bound `2 * dI * ecI * epsI * sumT2`. -/
private theorem reg_terms45_lb {n d a : Nat} {G : Graph (Fin n)} (C : Thm16BCore (d := d) (a := a) G) :
    let dI : Int := (d : Int)
    let epsI : Int := (a : Int) - (d : Int)
    let ecI : Int := 5 * (d : Int) + 2 * (a : Int) - (n : Int)
    let sumT2 : Int := sumFinInt (fun v => tI G v)
    2 * sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then cI G z u ^ 2 * (dI - cI G z u) else 0)) -
    2 * dI * ecI * epsI * sumT2 ≤
    sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
        sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
        sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)
      else 0))) := by
  let dI : Int := (d : Int)
  let epsI : Int := (a : Int) - (d : Int)
  let ecI : Int := 5 * (d : Int) + 2 * (a : Int) - (n : Int)
  let sumT2 : Int := sumFinInt (fun v => tI G v)
  -- By x <-> y symmetry, the two inner sums are equal!
  let Fterm (z x y : Fin n) : Int :=
    sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0)
  have hsym : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y + Fterm z y x else 0))) =
      2 * sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y else 0))) := by
    have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y + Fterm z y x else 0))) =
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y else 0))) +
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z y x else 0))) := by
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro z
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y <;> simp [h]
    have hsw : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z y x else 0))) =
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y else 0))) := by
      apply sumFinInt_congr; intro z; rw [sumFinInt_comm]
      apply sumFinInt_congr; intro y; apply sumFinInt_congr; intro x
      by_cases h1 : G.Adj z x <;> by_cases h2 : G.Adj z y <;> by_cases h3 : eqR G x y
      · simp [h1, h2, h3, eqR_symm h3]
      · have h3' : ¬ eqR G y x := fun g => h3 (eqR_symm g); simp [h1, h2, h3, h3']
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
      · simp [h1, h2, h3]
    rw [hsp, hsw]; omega
  -- Split x ≠≈ y = all (x, y) - (x ≈ y)
  have hsplit : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y else 0))) =
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y then Fterm z x y else 0))) -
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Fterm z x y else 0))) := by
    rw [← sumFinInt_sub]; apply sumFinInt_congr; intro z
    rw [← sumFinInt_sub]; apply sumFinInt_congr; intro x
    rw [← sumFinInt_sub]; apply sumFinInt_congr; intro y
    by_cases h1 : G.Adj z x ∧ G.Adj z y
    · by_cases h2 : eqR G x y <;> simp [h1.1, h1.2, h2]
    · have hno1 : ¬ (G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y) := fun g => h1 ⟨g.1, g.2.1⟩
      have hno2 : ¬ (G.Adj z x ∧ G.Adj z y ∧ eqR G x y) := fun g => h1 ⟨g.1, g.2.1⟩
      simp [h1, hno1, hno2]
  -- Evaluate Full sum exactly: ∑_{z, u : isNA z u} c(z, u)^2 * (d - c(z, u))
  have hFull : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y then Fterm z x y else 0))) =
      sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then cI G z u ^ 2 * (dI - cI G z u) else 0)) := by
    apply sumFinInt_congr; intro z
    -- Push sum over u outermost
    have hpush : sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then Fterm z x y else 0)) =
        sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0))) := by
      have h1 : sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then Fterm z x y else 0)) =
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
            if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0))) := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases hxy : G.Adj z x ∧ G.Adj z y
        · simp only [hxy.1, hxy.2, and_self, true_and, ↓reduceIte, Fterm]
        · simp only [hxy, ↓reduceIte]; symm
          refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
          have hno : ¬ (G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u) := fun g => hxy ⟨g.1, g.2.1⟩
          simp [hno]
      rw [h1]
      have h2 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
          if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0))) =
          sumFinInt (fun x => sumFinInt (fun u => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0))) :=
        sumFinInt_congr fun _ => sumFinInt_comm _
      rw [h2, sumFinInt_comm]
    rw [hpush]; apply sumFinInt_congr; intro u
    by_cases hnu : ¬ eqR G z u
    · by_cases hadj : G.Adj z u
      · have hna : ¬ isNA G z u := fun h => h.2 hadj
        simp only [hna, ↓reduceIte]
        refine (sumFinInt_congr fun x => (sumFinInt_congr fun y => ?_).trans sumFinInt_zero).trans sumFinInt_zero
        by_cases h : G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u
        · exact (C.hF.1 z x u h.1 h.2.2.1 hadj).elim
        · simp [h]
      · have hna : isNA G z u := ⟨hnu, hadj⟩
        simp only [hna, ↓reduceIte]
        have hinner : ∀ x, sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) =
            if G.Adj z x ∧ G.Adj u x then (dI - cI G z u) * cI G z u else 0 := by
          intro x
          by_cases hzx : G.Adj z x ∧ G.Adj u x
          · have hxu : G.Adj x u := G.symm hzx.2
            simp only [hzx.1, hzx.2, hxu, hnu, and_self, true_and, not_false_eq_true, and_true, ↓reduceIte]
            have hcnt : sumFinInt (fun y => if G.Adj z y ∧ ¬ G.Adj y u then cI G z u else 0) =
                wtSet wOne (fun y => G.Adj z y ∧ ¬ G.Adj u y) * cI G z u := by
              unfold wtSet wOne; rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro y
              by_cases h1 : G.Adj z y <;> by_cases h2 : G.Adj y u
              · simp [h1, h2, G.symm h2]
              · have hs : ¬ G.Adj u y := fun g => h2 (G.symm g); simp [h1, h2, hs]
              · simp [h1]
              · simp [h1]
            have hp := wtSet_partition wOne (fun y => G.Adj z y) (fun y => G.Adj u y)
            rw [C.hDeg z] at hp
            change dI = cI G z u + wtSet wOne (fun y => G.Adj z y ∧ ¬ G.Adj u y) at hp
            rw [hcnt]; grind
          · simp only [hzx, ↓reduceIte]
            refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
            have hno : ¬ (G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u) :=
              fun g => hzx ⟨g.1, G.symm g.2.2.1⟩
            simp [hno]
        rw [sumFinInt_congr hinner]
        have hout : sumFinInt (fun x => if G.Adj z x ∧ G.Adj u x then (dI - cI G z u) * cI G z u else 0) =
            cI G z u * ((dI - cI G z u) * cI G z u) := by
          unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
          apply sumFinInt_congr; intro x; by_cases h : G.Adj z x ∧ G.Adj u x <;> simp [h]
        rw [hout]; grind
    · have hna : ¬ isNA G z u := fun h => hnu h.1
      simp only [hna, ↓reduceIte]
      refine (sumFinInt_congr fun x => (sumFinInt_congr fun y => ?_).trans sumFinInt_zero).trans sumFinInt_zero
      simp [hnu]
  -- Bound Subtracted same-class sum ≤ dI * ecI * epsI * sumT2
  have hSub : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Fterm z x y else 0))) ≤ dI * ecI * epsI * sumT2 := by
    -- Pointwise Fterm z x y ≤ ecI * |N(x) \ N(y)| ≤ ecI * epsI when eqR G x y
    have hpt : ∀ z x y,
        (if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Fterm z x y else 0) ≤
        (if eqR G x y ∧ G.Adj x z ∧ G.Adj y z then ecI * epsI else 0) := by
      intro z x y
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ eqR G x y
      · simp only [h.1, h.2.1, h.2.2, G.symm h.1, G.symm h.2.1, and_self, ↓reduceIte]
        have hF1 : Fterm z x y ≤ sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then ecI else 0) := by
          dsimp only [Fterm]; apply sumFinInt_le; intro u
          by_cases hu : G.Adj x u ∧ ¬ G.Adj y u
          · by_cases hnu : ¬ eqR G z u
            · simp only [hu.1, hu.2, hnu]
              exact Int.le_of_lt (C.hneq_c_lt z u hnu)
            · simp only [hu.1, hu.2, hnu, and_false, ↓reduceIte]
              exact Int.le_of_lt C.hec_pos
          · have hno : ¬ (G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u) := fun g => hu ⟨g.1, g.2.1⟩
            simp [hu, hno]
        have hF2 : sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then ecI else 0) =
            ecI * wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) := by
          unfold wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro u
          by_cases hu : G.Adj x u ∧ ¬ G.Adj y u <;> simp [hu]
        have hdiff_le : wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) ≤ epsI := by
          have hind : wtSet wOne (fun u => G.Adj x u ∨ G.Adj y u) ≤ (a : Int) := by
            apply C.hInd; intro u1 u2 h1 h2 hu12
            rcases h.2.2 with rfl | ⟨_, hne⟩
            · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact nbhd_indep C.hF.1 h1 h2 hu12
            · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
              · exact nbhd_indep C.hF.1 h1 h2 hu12
              · exact hne u1 u2 h1 h2 hu12
              · exact hne u2 u1 h2 h1 (G.symm hu12)
              · exact nbhd_indep C.hF.1 h1 h2 hu12
          have hp := wtSet_partition wOne (fun u => G.Adj x u ∨ G.Adj y u) (fun u => G.Adj y u)
          have h1 : wtSet wOne (fun u => (G.Adj x u ∨ G.Adj y u) ∧ G.Adj y u) = dI := by
            dsimp only [dI]; rw [← C.hDeg y]; apply wtSet_congr; intro u; exact ⟨fun g => g.2, fun g => ⟨Or.inr g, g⟩⟩
          have h2 : wtSet wOne (fun u => (G.Adj x u ∨ G.Adj y u) ∧ ¬ G.Adj y u) =
              wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) :=
            wtSet_congr wOne fun u =>
              ⟨fun ⟨h12, hny⟩ => ⟨h12.elim id (fun hy => (hny hy).elim), hny⟩,
               fun ⟨hx, hny⟩ => ⟨Or.inl hx, hny⟩⟩
          dsimp only [epsI, dI] at *; omega
        have hm := Int.mul_le_mul_of_nonneg_left hdiff_le (Int.le_of_lt C.hec_pos)
        dsimp only [ecI] at *; omega
      · have hno : ¬ (eqR G x y ∧ G.Adj x z ∧ G.Adj y z) := fun g => h ⟨G.symm g.2.1, G.symm g.2.2, g.1⟩
        simp [h, hno]
    have hle1 := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y => hpt z x y
    -- Swap z inside (x, y)
    have hsw1 : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if eqR G x y ∧ G.Adj x z ∧ G.Adj y z then ecI * epsI else 0))) =
        sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y * (ecI * epsI) else 0)) := by
      rw [sumFinInt_comm]
      apply sumFinInt_congr; intro x; rw [sumFinInt_comm]
      apply sumFinInt_congr; intro y
      by_cases he : eqR G x y
      · simp only [he, true_and, ↓reduceIte]
        unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro z; by_cases h : G.Adj x z ∧ G.Adj y z <;> simp [h]
      · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
    have hle2 : sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y * (ecI * epsI) else 0)) ≤
        dI * ecI * epsI * sumT2 := by
      have hrhs : dI * ecI * epsI * sumT2 =
          sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then dI * (ecI * epsI) else 0)) := by
        dsimp only [sumT2]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
        unfold tI wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
        by_cases h : eqR G x y <;> simp [h]; grind
      rw [hrhs]; apply sumFinInt_le; intro x; apply sumFinInt_le; intro y
      by_cases he : eqR G x y
      · simp only [he, ↓reduceIte]
        have hc_le : cI G x y ≤ dI := by
          have := wtSet_mono (w := wOne) wOne_nonneg (P := fun u => G.Adj x u ∧ G.Adj y u) (Q := fun u => G.Adj x u) (fun _ g => g.1)
          rw [C.hDeg x] at this; exact this
        exact Int.mul_le_mul_of_nonneg_right hc_le (Int.mul_nonneg (Int.le_of_lt C.hec_pos) C.heps_nn)
      · simp [he]
    omega
  change _ ≤ sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Fterm z x y + Fterm z y x else 0)))
  rw [hsym, hsplit, hFull]
  have h2a : 2 * (dI * ecI * epsI * sumT2) = 2 * dI * ecI * epsI * sumT2 := by grind
  dsimp only [dI, ecI, epsI, sumT2] at hSub h2a ⊢; omega

/-! ### Section 4: Lemma 16.4 & Lemma 16.5 (`(F5-Φ_T)`) -/

/-- Scaled quadratic cap `2 * rD^2 * Φ_T(c)` with `T = (rN / rD) * ecI`. -/
private def phi2 (rN rD ecI c : Int) : Int :=
  if rD * c ≤ 2 * rN * ecI then
    4 * rD * rN * ecI * c - rD ^ 2 * c ^ 2 - 2 * rN ^ 2 * ecI ^ 2
  else
    2 * rN ^ 2 * ecI ^ 2

/-- **Lemma 16.4 (3-Line Sum-of-Squares Bilinear Quadratic-Cap Identity):**
    `phi2(a) + phi2(b) ≤ 2 * rD^2 * a * b` for all `a, b ≥ 0`. -/
private theorem lemma16_4_phi2 {rN rD ecI a b : Int}
    (hrN : 0 < rN) (hrD : 0 < rD) (hec : 0 < ecI) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    phi2 rN rD ecI a + phi2 rN rD ecI b ≤ 2 * rD ^ 2 * a * b := by
  unfold phi2
  by_cases ha_le : rD * a ≤ 2 * rN * ecI <;> by_cases hb_le : rD * b ≤ 2 * rN * ecI
  · simp only [ha_le, hb_le, ↓reduceIte]
    have hsq := rSq_nonneg (rD * a + rD * b - 2 * rN * ecI)
    have hid : 2 * rD ^ 2 * a * b -
        ((4 * rD * rN * ecI * a - rD ^ 2 * a ^ 2 - 2 * rN ^ 2 * ecI ^ 2) +
         (4 * rD * rN * ecI * b - rD ^ 2 * b ^ 2 - 2 * rN ^ 2 * ecI ^ 2)) =
        (rD * a + rD * b - 2 * rN * ecI) ^ 2 := by grind
    omega
  · simp only [ha_le, hb_le, ↓reduceIte]
    have h1 : 0 ≤ 2 * rD * a * (rD * b - 2 * rN * ecI) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) ha) (by omega)
    have h2 : 0 ≤ (rD * a) ^ 2 := rSq_nonneg _
    have hid : 2 * rD ^ 2 * a * b -
        ((4 * rD * rN * ecI * a - rD ^ 2 * a ^ 2 - 2 * rN ^ 2 * ecI ^ 2) + 2 * rN ^ 2 * ecI ^ 2) =
        2 * rD * a * (rD * b - 2 * rN * ecI) + (rD * a) ^ 2 := by grind
    omega
  · simp only [ha_le, hb_le, ↓reduceIte]
    have h1 : 0 ≤ 2 * rD * b * (rD * a - 2 * rN * ecI) :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hb) (by omega)
    have h2 : 0 ≤ (rD * b) ^ 2 := rSq_nonneg _
    have hid : 2 * rD ^ 2 * a * b -
        (2 * rN ^ 2 * ecI ^ 2 + (4 * rD * rN * ecI * b - rD ^ 2 * b ^ 2 - 2 * rN ^ 2 * ecI ^ 2)) =
        2 * rD * b * (rD * a - 2 * rN * ecI) + (rD * b) ^ 2 := by grind
    omega
  · simp only [ha_le, hb_le, ↓reduceIte]
    have h2T : 0 < 2 * rN * ecI := Int.mul_pos (by omega) hec
    have hda : 2 * rN * ecI < rD * a := by omega
    have hdb : 2 * rN * ecI < rD * b := by omega
    have hmul : (2 * rN * ecI) * (2 * rN * ecI) ≤ (rD * a) * (rD * b) :=
      Int.le_trans (Int.mul_le_mul_of_nonneg_left (Int.le_of_lt hdb) (Int.le_of_lt h2T))
        (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hda) (Int.mul_nonneg (Int.le_of_lt hrD) hb))
    have hid : 2 * rD ^ 2 * a * b - (2 * rN ^ 2 * ecI ^ 2 + 2 * rN ^ 2 * ecI ^ 2) =
        2 * ((rD * a) * (rD * b) - (2 * rN * ecI) * (2 * rN * ecI)) + 4 * rN ^ 2 * ecI ^ 2 := by grind
    have hpos : 0 ≤ 4 * rN ^ 2 * ecI ^ 2 :=
      Int.mul_nonneg (Int.mul_nonneg (by decide) (rSq_nonneg rN)) (rSq_nonneg ecI)
    omega

set_option maxHeartbeats 800000 in
/-- **Lemma 16.5 (`(F5-Φ_T)` in pure `Int`):**
    Combines König matching (`4*ecI*(d - c - M)`), Terms 4 & 5 double-count, and
    the Zero-Error `N_a`-independence bilinear trace lower bound via Lemma 16.4. -/
private theorem lemma16_5_F5_PhiT {n d a : Nat} {G : Graph (Fin n)} (C : Thm16BCore (d := d) (a := a) G)
    {rN rD : Int} (hrN : 0 < rN) (hr2 : 2 * rN < rD) :
    let dI : Int := (d : Int)
    let aI : Int := (a : Int)
    let epsI : Int := aI - dI
    let ecI : Int := 5 * dI + 2 * aI - (n : Int)
    let sumT2 : Int := sumFinInt (fun v => tI G v)
    sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y
        rD ^ 2 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c) +
        2 * (dI - c) * phi2 rN rD ecI c
      else 0)) ≤
    2 * rD ^ 2 * dI * ecI * epsI * sumT2 := by
  let dI : Int := (d : Int)
  let aI : Int := (a : Int)
  let epsI : Int := aI - dI
  let ecI : Int := 5 * dI + 2 * aI - (n : Int)
  let sumT2 : Int := sumFinInt (fun v => tI G v)
  have hrD_pos : 0 < rD := by omega
  -- Part A: Pointwise König bound for any (z, x, y) with z~x, z~y, x ≉ y
  have hpt_star : ∀ z x y, G.Adj z x → G.Adj z y → ¬ eqR G x y →
      cI G x y * (dI - cI G x y) +
      sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
      sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0) +
      sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
      sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0) ≤
      ecI * (dI - cI G x y) + (3 * ecI + cI G x y) * epsI := by
    intro z x y hzx hzy hneq
    have hna : ¬ G.Adj x y := nbhd_indep C.hF.1 hzx hzy
    let A (u : Fin n) : Prop := G.Adj x u ∧ ¬ G.Adj y u
    let B (v' : Fin n) : Prop := G.Adj y v' ∧ ¬ G.Adj x v'
    obtain ⟨m, hm_valid, hfv_lb, _⟩ := reg_konig_exists C hna
    -- On every active flow edge (u, v'), (x, z, y, v', u) is a C5
    have hedge : ∀ u v', m u v' * (cI G z u + cI G z v' + cI G x v' + cI G y u) ≤
        m u v' * (ecI - cI G x y) := by
      intro u v'
      have hnn := hm_valid.nonneg u v'
      by_cases hpos : 0 < m u v'
      · obtain ⟨hAu, hBv', huv'⟩ := hm_valid.supp u v' hpos
        let cyc : Fin 5 → Fin n := fun i => match i.val with | 0 => x | 1 => z | 2 => y | 3 => v' | _ => u
        have hcyc : IsC5 G cyc := rFin5_elim (G.symm hzx) hzy hBv'.1 (G.symm huv') (G.symm hAu.1)
        have hm5 := C.hMasterC5 cyc hcyc
        have hu_s : cI G u z = cI G z u := cI_symm G u z
        have hv_s : cI G v' x = cI G x v' := cI_symm G v' x
        change cI G x y + cI G z v' + cI G y u + cI G v' x + cI G u z ≤ ecI at hm5
        exact Int.mul_le_mul_of_nonneg_left (by omega) hnn
      · have hz0 : m u v' = 0 := by omega
        rw [hz0]; simp
    have hflow : sumFinInt (fun u => rowSum m u * (cI G z u + cI G y u)) +
        sumFinInt (fun v' => colSum m v' * (cI G z v' + cI G x v')) ≤
        flowVal m * (ecI - cI G x y) := by
      have h1 := sumFinInt_le fun u => sumFinInt_le fun v' => hedge u v'
      have hL : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z u + cI G z v' + cI G x v' + cI G y u))) =
          sumFinInt (fun u => rowSum m u * (cI G z u + cI G y u)) +
          sumFinInt (fun v' => colSum m v' * (cI G z v' + cI G x v')) := by
        have hsp : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z u + cI G z v' + cI G x v' + cI G y u))) =
            sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z u + cI G y u))) +
            sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z v' + cI G x v'))) := by
          rw [← sumFinInt_add]; apply sumFinInt_congr; intro u
          rw [← sumFinInt_add]; apply sumFinInt_congr; intro v'; grind
        rw [hsp]; congr 1
        · apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
        · rw [sumFinInt_comm]; apply sumFinInt_congr; intro v'; exact sumFinInt_mul_right _ _
      have hR : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (ecI - cI G x y))) =
          flowVal m * (ecI - cI G x y) := by
        unfold flowVal rowSum; rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
      rw [← hL, ← hR]; exact h1
    -- Every u ∈ A satisfies ¬ eqR G y u (since x ∈ N(u), z ∈ N(y), x ~ z)
    have hA_neq_y : ∀ u, A u → ¬ eqR G y u := fun u hAu hyeq => by
      rcases hyeq with rfl | ⟨_, hne⟩
      · exact hna hAu.1
      · exact hne z x (G.symm hzy) (G.symm hAu.1) hzx
    have hB_neq_x : ∀ v', B v' → ¬ eqR G x v' := fun v' hBv' hxeq => by
      rcases hxeq with rfl | ⟨_, hne⟩
      · exact hna (G.symm hBv'.1)
      · exact hne z y (G.symm hzx) (G.symm hBv'.1) hzy
    have hA_wt : wtSet wOne A = dI - cI G x y := by
      have hp := wtSet_partition wOne (fun u => G.Adj x u) (fun u => G.Adj y u)
      rw [C.hDeg x] at hp; exact by dsimp only [cI, A, dI] at *; omega
    have hB_wt : wtSet wOne B = dI - cI G x y := by
      have hp := wtSet_partition wOne (fun u => G.Adj y u) (fun u => G.Adj x u)
      have h1 : wtSet wOne (fun u => G.Adj y u ∧ G.Adj x u) = cI G x y :=
        wtSet_congr wOne fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      rw [C.hDeg y, h1] at hp; exact by dsimp only [B, dI] at *; omega
    have hfv_col : sumFinInt (fun v' => colSum m v') = flowVal m := by
      unfold flowVal rowSum colSum; exact sumFinInt_comm _
    -- Replace rowSum m u -> 1 on A (paying 2*ecI*(1 - rowSum m u))
    have hA_rep : sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
        sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) ≤
        sumFinInt (fun u => rowSum m u * (cI G z u + cI G y u)) + 2 * ecI * (dI - cI G x y - flowVal m) := by
      have hdef : 2 * ecI * (dI - cI G x y - flowVal m) =
          sumFinInt (fun u => 2 * ecI * ((if A u then (1 : Int) else 0) - rowSum m u)) := by
        rw [← hA_wt]; unfold wtSet wOne flowVal
        rw [← sumFinInt_sub, ← sumFinInt_mul_left]
        exact sumFinInt_congr fun u => by by_cases h : A u <;> simp [h]
      rw [hdef, ← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_le; intro u
      have hru_nn : 0 ≤ rowSum m u := sumFinInt_nonneg fun v' => hm_valid.nonneg u v'
      have hru_le : rowSum m u ≤ @ite Int (G.Adj x u ∧ ¬ G.Adj y u) (Classical.propDecidable _) (wOne u) 0 := hm_valid.row_le u
      by_cases hAu : A u
      · simp only [hAu.1, hAu.2, not_false_eq_true, and_self, wOne, ↓reduceIte] at hru_le
        have hcy : cI G y u ≤ ecI := Int.le_of_lt (C.hneq_c_lt y u (hA_neq_y u hAu))
        have hcz_nn := cI_nonneg G z u
        have hcy_nn := cI_nonneg G y u
        by_cases hnu : ¬ eqR G z u
        · have hcz : cI G z u ≤ ecI := Int.le_of_lt (C.hneq_c_lt z u hnu)
          simp only [hAu.1, hAu.2, hnu, and_self]
          have hm1 := Int.mul_le_mul_of_nonneg_right (show cI G z u + cI G y u ≤ 2 * ecI by omega) (show 0 ≤ 1 - rowSum m u by omega)
          grind
        · simp only [hAu.1, hAu.2, hnu, and_false, ↓reduceIte]
          have h1 : 0 ≤ rowSum m u * cI G z u := Int.mul_nonneg hru_nn hcz_nn
          have h2 : (1 - rowSum m u) * cI G y u ≤ 2 * ecI * (1 - rowSum m u) := by
            have := Int.mul_le_mul_of_nonneg_right (show cI G y u ≤ 2 * ecI by have := C.hec_pos; omega) (show 0 ≤ 1 - rowSum m u by omega)
            grind
          grind
      · have hAu' : ¬ (G.Adj x u ∧ ¬ G.Adj y u) := hAu
        simp only [hAu', ↓reduceIte] at hru_le
        have hru0 : rowSum m u = 0 := by omega
        have hno1 : ¬ (G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u) := fun g => hAu ⟨g.1, g.2.1⟩
        simp [hAu, hAu', hno1, hru0]
    have hB_rep : sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0) +
        sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0) ≤
        sumFinInt (fun v' => colSum m v' * (cI G z v' + cI G x v')) + 2 * ecI * (dI - cI G x y - flowVal m) := by
      have hdef : 2 * ecI * (dI - cI G x y - flowVal m) =
          sumFinInt (fun v' => 2 * ecI * ((if B v' then (1 : Int) else 0) - colSum m v')) := by
        rw [← hB_wt, ← hfv_col]; unfold wtSet wOne
        rw [← sumFinInt_sub, ← sumFinInt_mul_left]
        exact sumFinInt_congr fun v' => by by_cases h : B v' <;> simp [h]
      rw [hdef, ← sumFinInt_add, ← sumFinInt_add]
      apply sumFinInt_le; intro v'
      have hcv_nn : 0 ≤ colSum m v' := sumFinInt_nonneg fun u => hm_valid.nonneg u v'
      have hcv_le : colSum m v' ≤ @ite Int (G.Adj y v' ∧ ¬ G.Adj x v') (Classical.propDecidable _) (wOne v') 0 := hm_valid.col_le v'
      by_cases hBv : B v'
      · simp only [hBv.1, hBv.2, not_false_eq_true, and_self, wOne, ↓reduceIte] at hcv_le
        have hcx : cI G x v' ≤ ecI := Int.le_of_lt (C.hneq_c_lt x v' (hB_neq_x v' hBv))
        have hcz_nn := cI_nonneg G z v'
        have hcx_nn := cI_nonneg G x v'
        by_cases hnv : ¬ eqR G z v'
        · have hcz : cI G z v' ≤ ecI := Int.le_of_lt (C.hneq_c_lt z v' hnv)
          simp only [hBv.1, hBv.2, hnv, and_self]
          have hm1 := Int.mul_le_mul_of_nonneg_right (show cI G z v' + cI G x v' ≤ 2 * ecI by omega) (show 0 ≤ 1 - colSum m v' by omega)
          grind
        · simp only [hBv.1, hBv.2, hnv, and_false, ↓reduceIte]
          have h1 : 0 ≤ colSum m v' * cI G z v' := Int.mul_nonneg hcv_nn hcz_nn
          have h2 : (1 - colSum m v') * cI G x v' ≤ 2 * ecI * (1 - colSum m v') := by
            have := Int.mul_le_mul_of_nonneg_right (show cI G x v' ≤ 2 * ecI by have := C.hec_pos; omega) (show 0 ≤ 1 - colSum m v' by omega)
            grind
          grind
      · have hBv' : ¬ (G.Adj y v' ∧ ¬ G.Adj x v') := hBv
        simp only [hBv', ↓reduceIte] at hcv_le
        have hcv0 : colSum m v' = 0 := by omega
        have hno1 : ¬ (G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v') := fun g => hBv ⟨g.1, g.2.1⟩
        simp [hBv, hBv', hno1, hcv0]
    have hcoeff_pos : 0 < 3 * ecI + cI G x y := by have := C.hec_pos; have := cI_nonneg G x y; omega
    have hMsub : (3 * ecI + cI G x y) * (dI - cI G x y - epsI) ≤ (3 * ecI + cI G x y) * flowVal m :=
      Int.mul_le_mul_of_nonneg_left hfv_lb (Int.le_of_lt hcoeff_pos)
    grind
  -- Part B: Sum hpt_star over (z, x, y) with z~x, z~y, x ≉ y
  have hsum_star := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y =>
    show (if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            cI G x y * (dI - cI G x y) +
            (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
             sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
            (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
             sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0))
          else 0) ≤
         (if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            ecI * (dI - cI G x y) + (3 * ecI + cI G x y) * epsI
          else 0) by
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y
      · simp only [h.1, h.2.1, h.2.2, and_self, not_false_eq_true, ↓reduceIte]; have := hpt_star z x y h.1 h.2.1 h.2.2; omega
      · simp [h]
  -- Evaluate z-sums of any function f(x, y) over z~x, z~y, x ≉ y -> ∑_{isNA x y} cI(x, y) * f(x, y)
  have hz_collapse : ∀ (f : Fin n → Fin n → Int),
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then f x y else 0))) =
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * f x y else 0)) := by
    intro f
    rw [sumFinInt_comm]
    apply sumFinInt_congr; intro x; rw [sumFinInt_comm]
    apply sumFinInt_congr; intro y
    by_cases hna : isNA G x y
    · simp only [hna, ↓reduceIte]
      have h1 : sumFinInt (fun z => if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then f x y else 0) =
          sumFinInt (fun z => if G.Adj x z ∧ G.Adj y z then f x y else 0) := by
        apply sumFinInt_congr; intro z
        by_cases hzx : G.Adj z x <;> by_cases hzy : G.Adj z y
        · simp [hzx, hzy, G.symm hzx, G.symm hzy, hna.1]
        · have hs : ¬ G.Adj y z := fun g => hzy (G.symm g); simp [hzx, hzy, hs]
        · have hs : ¬ G.Adj x z := fun g => hzx (G.symm g); simp [hzx, hzy, hs]
        · have hs : ¬ G.Adj x z := fun g => hzx (G.symm g); simp [hzx, hzy, hs]
      rw [h1]; unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro z; by_cases h : G.Adj x z ∧ G.Adj y z <;> simp [h]
    · simp only [hna, ↓reduceIte]
      refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y
      · exact (hna ⟨h.2.2, nbhd_indep C.hF.1 h.1 h.2.1⟩).elim
      · simp [h]
  -- Evaluate Terms 2 & 3 sum = 2 * trace5_NA where trace5_NA = ∑_{isNA x y} ∑_{isNA x v', y~v'} c(x,y)*c(x,v')
  let trace5NA : Int := sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
    if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then cI G x y * cI G x v' else 0)))
  have hT23_eq : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then cI G x y *
        (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
         sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0)) else 0)) =
      2 * trace5NA := by
    have hsp : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y *
          (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
           sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0)) else 0)) =
        sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then cI G x y * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) else 0)) +
        sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then cI G x y * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0) else 0)) := by
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
      by_cases h : isNA G x y <;> simp [h, Int.mul_add]
    have hhalf : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0) else 0)) =
        trace5NA := by
      dsimp only [trace5NA]
      apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
      by_cases hxy : isNA G x y
      · simp only [hxy, true_and, ↓reduceIte]
        rw [← sumFinInt_mul_left]
        apply sumFinInt_congr; intro v'
        by_cases hyv' : G.Adj y v'
        · by_cases hxv' : G.Adj x v'
          · have hno : ¬ isNA G x v' := fun g => g.2 hxv'
            simp [hyv', hxv', hno]
          · by_cases heq : eqR G x v'
            · -- If x ≈ v' and y ~ v', then y ∈ Ncls G x, so cI x y = 0!
              have hcy0 : cI G x y = 0 := by
                unfold cI wtSet; refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
                by_cases hz : G.Adj x z ∧ G.Adj y z
                · exact (C.hNcls_ind x z y ⟨x, eqR_refl G x, hz.1⟩ ⟨v', heq, G.symm hyv'⟩ (G.symm hz.2)).elim
                · simp [hz]
              have hno : ¬ isNA G x v' := fun g => g.1 heq
              simp [hyv', hxv', hno, hcy0]
            · have hna' : isNA G x v' := ⟨heq, hxv'⟩
              simp [hyv', hxv', hna']
        · simp [hyv']
      · simp only [hxy, false_and, ↓reduceIte, sumFinInt_zero]
    have hsw : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) else 0)) =
        sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then cI G x y * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0) else 0)) := by
      rw [sumFinInt_comm]
      apply sumFinInt_congr; intro y; apply sumFinInt_congr; intro x
      have hiff : isNA G x y ↔ isNA G y x :=
        ⟨fun ⟨h1, h2⟩ => ⟨fun g => h1 (eqR_symm g), fun g => h2 (G.symm g)⟩,
         fun ⟨h1, h2⟩ => ⟨fun g => h1 (eqR_symm g), fun g => h2 (G.symm g)⟩⟩
      by_cases h : isNA G x y
      · simp [h, hiff.mp h, cI_symm G x y]
      · have h' : ¬ isNA G y x := fun g => h (hiff.mpr g)
        simp [h, h']
    rw [hsp, hsw, hhalf]; omega
  -- Part C: Zero-Error N_a-Independence Bilinear Trace Lower Bound (Lemma 16.5)
  have htrace_lb : 2 * sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then (dI - cI G x y) * phi2 rN rD ecI (cI G x y) else 0)) ≤
      rD ^ 2 * (2 * trace5NA) := by
    have hstep1 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
        if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then
          phi2 rN rD ecI (cI G x y) + phi2 rN rD ecI (cI G x v')
        else 0))) ≤ 2 * rD ^ 2 * trace5NA := by
      dsimp only [trace5NA]
      rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro x
      rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro y
      rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro v'
      by_cases h : isNA G x y ∧ isNA G x v' ∧ G.Adj y v'
      · simp only [h]
        have h164 := lemma16_4_phi2 hrN hrD_pos C.hec_pos (cI_nonneg G x y) (cI_nonneg G x v')
        grind
      · simp [h]
    -- By y <-> v' symmetry, LHS = 2 * ∑_{x, isNA x y} phi2(c(x, y)) * |N(y) ∩ R_x|
    have hsym_tr : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
        if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then
          phi2 rN rD ecI (cI G x y) + phi2 rN rD ecI (cI G x v')
        else 0))) =
        2 * sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then phi2 rN rD ecI (cI G x y) * wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') else 0)) := by
      have hsp : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
          if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then
            phi2 rN rD ecI (cI G x y) + phi2 rN rD ecI (cI G x v')
          else 0))) =
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
            if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then phi2 rN rD ecI (cI G x y) else 0))) +
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
            if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then phi2 rN rD ecI (cI G x v') else 0))) := by
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro v'
        by_cases h : isNA G x y ∧ isNA G x v' ∧ G.Adj y v' <;> simp [h]
      have hsw : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
          if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then phi2 rN rD ecI (cI G x v') else 0))) =
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
            if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then phi2 rN rD ecI (cI G x y) else 0))) := by
        apply sumFinInt_congr; intro x; rw [sumFinInt_comm]
        apply sumFinInt_congr; intro v'; apply sumFinInt_congr; intro y
        by_cases h1 : isNA G x y <;> by_cases h2 : isNA G x v' <;> by_cases h3 : G.Adj y v'
        · simp [h1, h2, h3, G.symm h3]
        · have hs : ¬ G.Adj v' y := fun g => h3 (G.symm g); simp [h1, h2, h3, hs]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
      have hcol : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' =>
          if isNA G x y ∧ isNA G x v' ∧ G.Adj y v' then phi2 rN rD ecI (cI G x y) else 0))) =
          sumFinInt (fun x => sumFinInt (fun y =>
            if isNA G x y then phi2 rN rD ecI (cI G x y) * wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') else 0)) := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases hxy : isNA G x y
        · simp only [hxy, true_and, ↓reduceIte]; unfold wtSet wOne; rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro v'; by_cases h : isNA G x v' ∧ G.Adj y v' <;> simp [h]
        · simp only [hxy, false_and, ↓reduceIte, sumFinInt_zero]
      rw [hsp, hsw, hcol]; omega
    -- Zero-error N_a-independence: for every isNA G x y, (dI - c(x,y)) * phi2(c(x,y)) ≤ phi2(c(x,y)) * |N(y) ∩ R_x|!
    have hzero_err : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then (dI - cI G x y) * phi2 rN rD ecI (cI G x y) else 0)) ≤
        sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then phi2 rN rD ecI (cI G x y) * wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') else 0)) := by
      apply sumFinInt_le; intro x; apply sumFinInt_le; intro y
      by_cases hxy : isNA G x y
      · simp only [hxy, ↓reduceIte]
        by_cases hNyM : ∃ u, eqR G x u ∧ G.Adj y u
        · -- y ∈ Ncls G x -> N_a independence forces cI G x y = 0!
          obtain ⟨u, hxu, hyu⟩ := hNyM
          have hc0 : cI G x y = 0 := by
            unfold cI wtSet; refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
            by_cases hz : G.Adj x z ∧ G.Adj y z
            · exact (C.hNcls_ind x z y ⟨x, eqR_refl G x, hz.1⟩ ⟨u, hxu, G.symm hyu⟩ (G.symm hz.2)).elim
            · simp [hz]
          rw [hc0]
          have hphi0 : phi2 rN rD ecI 0 = -2 * rN ^ 2 * ecI ^ 2 := by
            unfold phi2
            have h0le : rD * 0 ≤ 2 * rN * ecI := by
              rw [Int.mul_zero]; exact Int.le_of_lt (Int.mul_pos (by omega) C.hec_pos)
            simp only [h0le, ↓reduceIte]; grind
          have hphi0_np : phi2 rN rD ecI 0 ≤ 0 := by
            rw [hphi0]
            have hnn : 0 ≤ 2 * rN ^ 2 * ecI ^ 2 :=
              Int.mul_nonneg (Int.mul_nonneg (by decide) (rSq_nonneg rN)) (rSq_nonneg ecI)
            grind
          have hRx_le : wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') ≤ dI := by
            dsimp only [dI]; rw [← C.hDeg y]; exact wtSet_mono wOne_nonneg fun _ g => g.2
          have hm := Int.mul_le_mul_of_nonpos_left hphi0_np hRx_le
          grind
        · -- N(y) ∩ M(x) = ∅ -> |N(y) ∩ R_x| = dI - cI G x y EXACTLY!
          have heq_wt : wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') = dI - cI G x y := by
            have hp := wtSet_partition wOne (fun v' => G.Adj y v') (fun v' => G.Adj x v')
            rw [C.hDeg y] at hp
            have h1 : wtSet wOne (fun v' => G.Adj y v' ∧ G.Adj x v') = cI G x y :=
              wtSet_congr wOne fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
            have h2 : wtSet wOne (fun v' => G.Adj y v' ∧ ¬ G.Adj x v') =
                wtSet wOne (fun v' => isNA G x v' ∧ G.Adj y v') :=
              wtSet_congr wOne fun v' =>
                ⟨fun ⟨hy, hnx⟩ => ⟨⟨fun he => hNyM ⟨v', he, hy⟩, hnx⟩, hy⟩,
                 fun ⟨⟨_, hnx⟩, hy⟩ => ⟨hy, hnx⟩⟩
            dsimp only [dI] at *; omega
          rw [heq_wt, Int.mul_comm]
          exact Int.le_refl _
      · simp [hxy]
    have htr_assoc : 2 * rD ^ 2 * trace5NA = rD ^ 2 * (2 * trace5NA) := by grind
    omega
  -- Part D: Combine hsum_star, reg_terms45_lb, hT23_eq, htrace_lb
  -- Split LHS of hsum_star into Term1 + Terms45 + Terms23
  have hLHS_sp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
        cI G x y * (dI - cI G x y) +
        (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
         sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
        (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
         sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0))
      else 0))) =
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) +
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
          sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
          sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)
        else 0))) + 2 * trace5NA := by
    have h1 : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
          cI G x y * (dI - cI G x y) +
          (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
           sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
          (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
           sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0))
        else 0))) =
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then cI G x y * (dI - cI G x y) else 0))) +
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
            sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)
          else 0))) +
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
            sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0)
          else 0))) := by
      rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro z
      rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_add, ← sumFinInt_add]; apply sumFinInt_congr; intro y
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y <;> simp [h]
    rw [h1, hz_collapse (fun x y => cI G x y * (dI - cI G x y)),
        hz_collapse (fun x y => sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then cI G y u else 0) +
          sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then cI G x v' else 0)),
        hT23_eq]
    congr 2; apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
    by_cases h : isNA G x y <;> simp [h]; grind
  have hRHS_eq := hz_collapse (fun x y => ecI * (dI - cI G x y) + (3 * ecI + cI G x y) * epsI)
  rw [hLHS_sp, hRHS_eq] at hsum_star
  have h45 := reg_terms45_lb C
  -- Assemble 3*c^2*(d-c) - c*(ec*(d-c)+(3*ec+c)*eps) = -3*c^3 + (3*a-4*eps+ec)*c^2 - ec*(a+2*eps)*c
  have hg5_eq : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y;
        (-3) * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c
      else 0)) =
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) +
      2 * sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) -
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * (ecI * (dI - cI G x y) + (3 * ecI + cI G x y) * epsI) else 0)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub]
    apply sumFinInt_congr; intro x
    rw [← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub]
    apply sumFinInt_congr; intro y
    by_cases h : isNA G x y
    · simp only [h, ↓reduceIte]; dsimp only [epsI, aI, dI]; grind
    · simp [h]
  have hbase : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y;
        (-3) * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c
      else 0)) + 2 * trace5NA ≤ 2 * dI * ecI * epsI * sumT2 := by
    dsimp only [dI, aI, epsI, ecI, sumT2] at h45 hg5_eq hsum_star ⊢; omega
  have hmul := Int.mul_le_mul_of_nonneg_left hbase (rSq_nonneg rD)
  have hgoal_eq : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y;
        rD ^ 2 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c) +
        2 * (dI - c) * phi2 rN rD ecI c
      else 0)) =
      rD ^ 2 * sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then
          let c := cI G x y;
          (-3) * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c
        else 0)) +
      2 * sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then (dI - cI G x y) * phi2 rN rD ecI (cI G x y) else 0)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro x
    rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add]
    apply sumFinInt_congr; intro y
    by_cases h : isNA G x y <;> simp [h]; grind
  rw [Int.mul_add] at hmul
  have hrhs_assoc : rD ^ 2 * (2 * dI * ecI * epsI * sumT2) = 2 * rD ^ 2 * dI * ecI * epsI * sumT2 := by grind
  dsimp only [dI, aI, epsI, ecI, sumT2] at hgoal_eq hmul htrace_lb hrhs_assoc ⊢
  rw [hgoal_eq]; omega

/-! ### Section 5: Lemma 16.6 (`(F5-IE)` Parameter-Free Inclusion-Exclusion) -/

set_option maxHeartbeats 1200000 in
/-- **Lemma 16.6 (`(F5-IE)` in pure `Int`, threshold `θ_0 = 2*(rN/rD)*ecI`):** -/
private theorem lemma16_6_F5_IE {n d a : Nat} {G : Graph (Fin n)} (C : Thm16BCore (d := d) (a := a) G)
    {rN rD : Int} (hrN : 0 < rN) (hr2 : 2 * rN < rD) :
    let dI : Int := (d : Int)
    let aI : Int := (a : Int)
    let nI : Int := (n : Int)
    let epsI : Int := aI - dI
    let ecI : Int := 5 * dI + 2 * aI - nI
    let m113I : Int := 153 * aI - 20 * nI
    let sumT2 : Int := sumFinInt (fun v => tI G v)
    sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y
        let base := 113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
        if rD * c ≤ 2 * rN * ecI then rD ^ 2 * base
        else rD ^ 2 * base - 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
      else 0)) +
    2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2 ≤
    2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
    2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI := by
  let dI : Int := (d : Int)
  let aI : Int := (a : Int)
  let nI : Int := (n : Int)
  let epsI : Int := aI - dI
  let ecI : Int := 5 * dI + 2 * aI - nI
  let m113I : Int := 153 * aI - 20 * nI
  let sumT2 : Int := sumFinInt (fun v => tI G v)
  have hrD_pos : 0 < rD := by omega
  have h113d_ge : 0 ≤ 113 * dI - m113I := by
    have := C.hWgt; have := C.hec_pos; dsimp only [dI, aI, nI, m113I] at *; omega
  have hrd_ge_2T : 0 ≤ rD * dI - 2 * rN * ecI := by
    have hde : ecI ≤ dI := by
      have := C.hWgt; have := C.hd_le; dsimp only [dI, aI, nI, ecI] at *; omega
    have hm1 := Int.mul_le_mul_of_nonneg_left hde (Int.le_of_lt hrD_pos)
    have hm2 := Int.mul_le_mul_of_nonneg_right (show 2 * rN ≤ rD by omega) (Int.le_of_lt C.hec_pos)
    dsimp only [ecI, dI, aI, nI] at hm1 hm2 ⊢; grind
  -- Choose one canonical König flow mXY x y for every non-adjacent pair (x, y)
  let mXY (x y : Fin n) : Fin n → Fin n → Int :=
    if h : ¬ G.Adj x y then (reg_konig_exists C h).choose else fun _ _ => 0
  have hmXY_spec : ∀ x y, (h : ¬ G.Adj x y) →
      IsValidFlow G wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) (fun v' => G.Adj y v' ∧ ¬ G.Adj x v') (mXY x y) ∧
      dI - cI G x y - epsI ≤ flowVal (mXY x y) ∧ flowVal (mXY x y) ≤ dI - cI G x y := by
    intro x y h; simp only [mXY, h]; exact (reg_konig_exists C h).choose_spec
  -- Pointwise IE inequality for fixed (z, x, y) with z~x, z~y, x ≉ y
  have hpt_ie : ∀ z x y, G.Adj z x → G.Adj z y → ¬ eqR G x y →
      let m := mXY x y
      113 * cI G x y * (dI - cI G x y) +
      113 * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
      113 * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0) +
      113 * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) +
      113 * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0) -
      113 * sumFinInt (fun u => if G.Adj x u then delI G u x else 0) -
      113 * sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0) -
      113 * sumFinInt (fun u => sumFinInt (fun v' => m u v' * (delI G u v' + delI G v' u))) ≤
      113 * ecI * (dI - cI G x y) + (113 * ecI + 113 * cI G x y + 2 * m113I) * epsI := by
    intro z x y hzx hzy hneq
    have hna : ¬ G.Adj x y := nbhd_indep C.hF.1 hzx hzy
    let A (u : Fin n) : Prop := G.Adj x u ∧ ¬ G.Adj y u
    let B (v' : Fin n) : Prop := G.Adj y v' ∧ ¬ G.Adj x v'
    let m := mXY x y
    obtain ⟨hm_valid, hfv_lb, _⟩ := hmXY_spec x y hna
    -- Pointwise inclusion-exclusion inside M(u): c(x, v') ≥ tI u - delI u x - delI u v'
    have hie_c : ∀ u w1 w2, tI G u - delI G u w1 - delI G u w2 ≤ cI G w1 w2 := by
      intro u w1 w2
      unfold delI
      have hsub : sI G u w1 + sI G u w2 - tI G u ≤ cI G w1 w2 := by
        dsimp only [sI, tI, cI, wtSet, wOne]
        rw [← sumFinInt_add, ← sumFinInt_sub]
        apply sumFinInt_le; intro q
        by_cases hq : eqR G u q <;> by_cases h1 : G.Adj w1 q <;> by_cases h2 : G.Adj w2 q <;>
          simp [hq, h1, h2]
      omega
    -- On every active flow edge (u, v'): c(z,u)+c(z,v')+t(u)+t(v') - del(u,x)-del(v',y)-del(u,v')-del(v',u) ≤ ecI - c(x,y)
    have hedge : ∀ u v', m u v' * (cI G z u + cI G z v' + tI G u + tI G v' -
          delI G u x - delI G v' y - (delI G u v' + delI G v' u)) ≤
        m u v' * (ecI - cI G x y) := by
      intro u v'
      have hnn := hm_valid.nonneg u v'
      by_cases hpos : 0 < m u v'
      · obtain ⟨hAu, hBv', huv'⟩ := hm_valid.supp u v' hpos
        let cyc : Fin 5 → Fin n := fun i => match i.val with | 0 => x | 1 => z | 2 => y | 3 => v' | _ => u
        have hcyc : IsC5 G cyc := rFin5_elim (G.symm hzx) hzy hBv'.1 (G.symm huv') (G.symm hAu.1)
        have hm5 := C.hMasterC5 cyc hcyc
        have hcxv := hie_c u x v'
        have hcyu := hie_c v' y u
        have hu_s : cI G u z = cI G z u := cI_symm G u z
        have hv_s : cI G v' x = cI G x v' := cI_symm G v' x
        change cI G x y + cI G z v' + cI G y u + cI G v' x + cI G u z ≤ ecI at hm5
        exact Int.mul_le_mul_of_nonneg_left (by omega) hnn
      · have hz0 : m u v' = 0 := by dsimp only [m] at *; omega
        rw [hz0]; simp
    have hflow : sumFinInt (fun u => rowSum m u * (cI G z u + tI G u - delI G u x)) +
        sumFinInt (fun v' => colSum m v' * (cI G z v' + tI G v' - delI G v' y)) -
        sumFinInt (fun u => sumFinInt (fun v' => m u v' * (delI G u v' + delI G v' u))) ≤
        flowVal m * (ecI - cI G x y) := by
      have h1 := sumFinInt_le fun u => sumFinInt_le fun v' => hedge u v'
      have hL : sumFinInt (fun u => sumFinInt (fun v' =>
          m u v' * (cI G z u + cI G z v' + tI G u + tI G v' - delI G u x - delI G v' y - (delI G u v' + delI G v' u)))) =
          sumFinInt (fun u => rowSum m u * (cI G z u + tI G u - delI G u x)) +
          sumFinInt (fun v' => colSum m v' * (cI G z v' + tI G v' - delI G v' y)) -
          sumFinInt (fun u => sumFinInt (fun v' => m u v' * (delI G u v' + delI G v' u))) := by
        have hsp : sumFinInt (fun u => sumFinInt (fun v' =>
            m u v' * (cI G z u + cI G z v' + tI G u + tI G v' - delI G u x - delI G v' y - (delI G u v' + delI G v' u)))) =
            sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z u + tI G u - delI G u x))) +
            sumFinInt (fun u => sumFinInt (fun v' => m u v' * (cI G z v' + tI G v' - delI G v' y))) -
            sumFinInt (fun u => sumFinInt (fun v' => m u v' * (delI G u v' + delI G v' u))) := by
          rw [← sumFinInt_add, ← sumFinInt_sub]; apply sumFinInt_congr; intro u
          rw [← sumFinInt_add, ← sumFinInt_sub]; apply sumFinInt_congr; intro v'; grind
        rw [hsp]; congr 2
        · apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
        · rw [sumFinInt_comm]; apply sumFinInt_congr; intro v'; exact sumFinInt_mul_right _ _
      have hR : sumFinInt (fun u => sumFinInt (fun v' => m u v' * (ecI - cI G x y))) =
          flowVal m * (ecI - cI G x y) := by
        unfold flowVal rowSum; rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro u; exact sumFinInt_mul_right _ _
      rw [← hL, ← hR]; exact h1
    have hA_wt : wtSet wOne A = dI - cI G x y := by
      have hp := wtSet_partition wOne (fun u => G.Adj x u) (fun u => G.Adj y u)
      rw [C.hDeg x] at hp; exact by dsimp only [cI, A, dI] at *; omega
    have hB_wt : wtSet wOne B = dI - cI G x y := by
      have hp := wtSet_partition wOne (fun u => G.Adj y u) (fun u => G.Adj x u)
      have h1 : wtSet wOne (fun u => G.Adj y u ∧ G.Adj x u) = cI G x y :=
        wtSet_congr wOne fun _ => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
      rw [C.hDeg y, h1] at hp; exact by dsimp only [B, dI] at *; omega
    have hfv_col : sumFinInt (fun v' => colSum m v') = flowVal m := by
      unfold flowVal rowSum colSum; exact sumFinInt_comm _
    -- Replace rowSum m u -> 1 on A (paying (113*ecI + m113I)*(1 - rowSum m u)) and drop delI on 1 - rowSum >= 0
    have hA_rep : 113 * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
        113 * sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) -
        113 * sumFinInt (fun u => if G.Adj x u then delI G u x else 0) ≤
        113 * sumFinInt (fun u => rowSum m u * (cI G z u + tI G u - delI G u x)) +
        (113 * ecI + m113I) * (dI - cI G x y - flowVal m) := by
      have hdef : (113 * ecI + m113I) * (dI - cI G x y - flowVal m) =
          sumFinInt (fun u => (113 * ecI + m113I) * ((if A u then (1 : Int) else 0) - rowSum m u)) := by
        rw [← hA_wt]; unfold wtSet wOne flowVal; rw [← sumFinInt_sub, ← sumFinInt_mul_left]
        exact sumFinInt_congr fun u => by by_cases h : A u <;> simp [h]
      rw [hdef, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left,
          ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_add]
      apply sumFinInt_le; intro u
      have hru_nn : 0 ≤ rowSum m u := sumFinInt_nonneg fun v' => hm_valid.nonneg u v'
      have hru_le : rowSum m u ≤ @ite Int (G.Adj x u ∧ ¬ G.Adj y u) (Classical.propDecidable _) (wOne u) 0 := hm_valid.row_le u
      have hd_nn := C.hdelI_nn u x
      by_cases hAu : A u
      · simp only [hAu.1, hAu.2, not_false_eq_true, and_self, wOne, ↓reduceIte] at hru_le
        have hdel_le : rowSum m u * delI G u x ≤ delI G u x := by
          have := Int.mul_le_mul_of_nonneg_right hru_le hd_nn; grind
        have ht_le := C.htI_cap u
        by_cases hnu : ¬ eqR G z u
        · have hcz := Int.le_of_lt (C.hneq_c_lt z u hnu)
          simp only [hAu.1, hAu.2, hnu, and_self, ↓reduceIte]
          have hm1 := Int.mul_le_mul_of_nonneg_right (show 113 * cI G z u + 113 * tI G u ≤ 113 * ecI + m113I by dsimp only [ecI, m113I, dI, aI, nI] at *; omega) (show 0 ≤ 1 - rowSum m u by omega)
          grind
        · simp only [hAu.1, hAu.2, hnu, and_false, ↓reduceIte]
          have h1 : 0 ≤ rowSum m u * cI G z u := Int.mul_nonneg hru_nn (cI_nonneg G z u)
          have hm1 := Int.mul_le_mul_of_nonneg_right (show 113 * tI G u ≤ 113 * ecI + m113I by have := C.hec_pos; dsimp only [ecI, m113I, dI, aI, nI] at *; omega) (show 0 ≤ 1 - rowSum m u by omega)
          grind
      · have hAu' : ¬ (G.Adj x u ∧ ¬ G.Adj y u) := hAu
        simp only [hAu', ↓reduceIte] at hru_le
        have hru0 : rowSum m u = 0 := by omega
        have hno1 : ¬ (G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u) := fun g => hAu ⟨g.1, g.2.1⟩
        simp only [hAu, hAu', hno1, hru0, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
        by_cases hxu : G.Adj x u <;> simp [hxu] <;> omega
    have hB_rep : 113 * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0) +
        113 * sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0) -
        113 * sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0) ≤
        113 * sumFinInt (fun v' => colSum m v' * (cI G z v' + tI G v' - delI G v' y)) +
        (113 * ecI + m113I) * (dI - cI G x y - flowVal m) := by
      have hdef : (113 * ecI + m113I) * (dI - cI G x y - flowVal m) =
          sumFinInt (fun v' => (113 * ecI + m113I) * ((if B v' then (1 : Int) else 0) - colSum m v')) := by
        rw [← hB_wt, ← hfv_col]; unfold wtSet wOne; rw [← sumFinInt_sub, ← sumFinInt_mul_left]
        exact sumFinInt_congr fun v' => by by_cases h : B v' <;> simp [h]
      rw [hdef, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left,
          ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_add]
      apply sumFinInt_le; intro v'
      have hcv_nn : 0 ≤ colSum m v' := sumFinInt_nonneg fun u => hm_valid.nonneg u v'
      have hcv_le : colSum m v' ≤ @ite Int (G.Adj y v' ∧ ¬ G.Adj x v') (Classical.propDecidable _) (wOne v') 0 := hm_valid.col_le v'
      have hd_nn := C.hdelI_nn v' y
      by_cases hBv : B v'
      · simp only [hBv.1, hBv.2, not_false_eq_true, and_self, wOne, ↓reduceIte] at hcv_le
        have hdel_le : colSum m v' * delI G v' y ≤ delI G v' y := by
          have := Int.mul_le_mul_of_nonneg_right hcv_le hd_nn; grind
        have ht_le := C.htI_cap v'
        by_cases hnv : ¬ eqR G z v'
        · have hcz := Int.le_of_lt (C.hneq_c_lt z v' hnv)
          simp only [hBv.1, hBv.2, hnv, and_self, ↓reduceIte]
          have hm1 := Int.mul_le_mul_of_nonneg_right (show 113 * cI G z v' + 113 * tI G v' ≤ 113 * ecI + m113I by dsimp only [ecI, m113I, dI, aI, nI] at *; omega) (show 0 ≤ 1 - colSum m v' by omega)
          grind
        · simp only [hBv.1, hBv.2, hnv, and_false, ↓reduceIte]
          have h1 : 0 ≤ colSum m v' * cI G z v' := Int.mul_nonneg hcv_nn (cI_nonneg G z v')
          have hm1 := Int.mul_le_mul_of_nonneg_right (show 113 * tI G v' ≤ 113 * ecI + m113I by have := C.hec_pos; dsimp only [ecI, m113I, dI, aI, nI] at *; omega) (show 0 ≤ 1 - colSum m v' by omega)
          grind
      · have hBv' : ¬ (G.Adj y v' ∧ ¬ G.Adj x v') := hBv
        simp only [hBv', ↓reduceIte] at hcv_le
        have hcv0 : colSum m v' = 0 := by omega
        have hno1 : ¬ (G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v') := fun g => hBv ⟨g.1, g.2.1⟩
        simp only [hBv, hBv', hno1, hcv0, ↓reduceIte, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.sub_zero]
        by_cases hyv : G.Adj y v' <;> simp [hyv] <;> omega
    have hcoeff_pos : 0 < 113 * ecI + 113 * cI G x y + 2 * m113I := by
      have := C.hec_pos; have := C.hm113_pos; have := cI_nonneg G x y; dsimp only [ecI, m113I, dI, aI, nI] at *; omega
    have hMsub := Int.mul_le_mul_of_nonneg_left hfv_lb (Int.le_of_lt hcoeff_pos)
    have hflow113 := Int.mul_le_mul_of_nonneg_left hflow (by decide : (0 : Int) ≤ 113)
    grind
  -- Collapse z helper
  have hz_collapse : ∀ (f : Fin n → Fin n → Int),
      sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then f x y else 0))) =
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * f x y else 0)) := by
    intro f
    rw [sumFinInt_comm]; apply sumFinInt_congr; intro x; rw [sumFinInt_comm]
    apply sumFinInt_congr; intro y
    by_cases hna : isNA G x y
    · simp only [hna, ↓reduceIte]
      have h1 : sumFinInt (fun z => if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then f x y else 0) =
          sumFinInt (fun z => if G.Adj x z ∧ G.Adj y z then f x y else 0) := by
        apply sumFinInt_congr; intro z
        by_cases hzx : G.Adj z x <;> by_cases hzy : G.Adj z y
        · simp [hzx, hzy, G.symm hzx, G.symm hzy, hna.1]
        · have hs : ¬ G.Adj y z := fun g => hzy (G.symm g); simp [hzx, hzy, hs]
        · have hs : ¬ G.Adj x z := fun g => hzx (G.symm g); simp [hzx, hzy, hs]
        · have hs : ¬ G.Adj x z := fun g => hzx (G.symm g); simp [hzx, hzy, hs]
      rw [h1]; unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
      apply sumFinInt_congr; intro z; by_cases h : G.Adj x z ∧ G.Adj y z <;> simp [h]
    · simp only [hna, ↓reduceIte]
      refine (sumFinInt_congr fun z => ?_).trans sumFinInt_zero
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y
      · exact (hna ⟨h.2.2, nbhd_indep C.hF.1 h.1 h.2.1⟩).elim
      · simp [h]
  -- Piece 1: Main class-overlap sum (doubled by x <-> y)
  let MainT : Int := sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
      sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) +
      sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0)
    else 0)))
  have hMainT_lb :
      2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2 -
      sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then
          let c := cI G x y
          if rD * c ≤ 2 * rN * ecI then 0 else 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
        else 0)) -
      2 * rD ^ 2 * dI * m113I * epsI * sumT2 ≤ 113 * rD ^ 2 * MainT := by
    let Ft (x y : Fin n) : Int := sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0)
    have hsym : MainT = 2 * sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft x y else 0))) := by
      dsimp only [MainT]
      have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft x y + Ft y x else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft x y else 0))) +
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft y x else 0))) := by
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro z
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
        by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y <;> simp [h]
      have hsw : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft y x else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft x y else 0))) := by
        apply sumFinInt_congr; intro z; rw [sumFinInt_comm]
        apply sumFinInt_congr; intro y; apply sumFinInt_congr; intro x
        by_cases h1 : G.Adj z x <;> by_cases h2 : G.Adj z y <;> by_cases h3 : eqR G x y
        · simp [h1, h2, h3, eqR_symm h3]
        · have h3' : ¬ eqR G y x := fun g => h3 (eqR_symm g); simp [h1, h2, h3, h3']
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
        · simp [h1, h2, h3]
      rw [hsp, hsw]; omega
    have hsplit : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then Ft x y else 0))) =
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then Ft x y else 0))) -
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Ft x y else 0))) := by
      rw [← sumFinInt_sub]; apply sumFinInt_congr; intro z
      rw [← sumFinInt_sub]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_sub]; apply sumFinInt_congr; intro y
      by_cases h1 : G.Adj z x ∧ G.Adj z y
      · by_cases h2 : eqR G x y <;> simp [h1.1, h1.2, h2]
      · have hno1 : ¬ (G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y) := fun g => h1 ⟨g.1, g.2.1⟩
        have hno2 : ¬ (G.Adj z x ∧ G.Adj z y ∧ eqR G x y) := fun g => h1 ⟨g.1, g.2.1⟩
        simp [h1, hno1, hno2]
    -- Full sum = ∑_{z, u} tI u * c(z, u) * (dI - c(z, u)) ≥ ∑_{isNA z u} tI u * c(z, u) * (dI - c(z, u))
    have hFull_eq : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y then Ft x y else 0))) =
        sumFinInt (fun z => sumFinInt (fun u => tI G u * cI G z u * (dI - cI G z u))) := by
      apply sumFinInt_congr; intro z
      have hpush : sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then Ft x y else 0)) =
          sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0))) := by
        have h1 : sumFinInt (fun x => sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then Ft x y else 0)) =
            sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
              if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0))) := by
          apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
          by_cases hxy : G.Adj z x ∧ G.Adj z y
          · simp only [hxy.1, hxy.2, and_self, true_and, ↓reduceIte, Ft]
          · simp only [hxy, ↓reduceIte]; symm
            refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
            have hno : ¬ (G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u) := fun g => hxy ⟨g.1, g.2.1⟩
            simp [hno]
        rw [h1]
        have h2 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u =>
            if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0))) =
            sumFinInt (fun x => sumFinInt (fun u => sumFinInt (fun y =>
              if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0))) :=
          sumFinInt_congr fun _ => sumFinInt_comm _
        rw [h2, sumFinInt_comm]
      rw [hpush]; apply sumFinInt_congr; intro u
      have hinner : ∀ x, sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) =
          if G.Adj z x ∧ G.Adj u x then (dI - cI G z u) * tI G u else 0 := by
        intro x
        by_cases hzx : G.Adj z x ∧ G.Adj u x
        · have hxu : G.Adj x u := G.symm hzx.2
          simp only [hzx.1, hzx.2, hxu, and_self, true_and, ↓reduceIte]
          have hcnt : sumFinInt (fun y => if G.Adj z y ∧ ¬ G.Adj y u then tI G u else 0) =
              wtSet wOne (fun y => G.Adj z y ∧ ¬ G.Adj u y) * tI G u := by
            unfold wtSet wOne; rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro y
            by_cases h1 : G.Adj z y <;> by_cases h2 : G.Adj y u
            · simp [h1, h2, G.symm h2]
            · have hs : ¬ G.Adj u y := fun g => h2 (G.symm g); simp [h1, h2, hs]
            · simp [h1]
            · simp [h1]
          have hp := wtSet_partition wOne (fun y => G.Adj z y) (fun y => G.Adj u y)
          rw [C.hDeg z] at hp
          change dI = cI G z u + wtSet wOne (fun y => G.Adj z y ∧ ¬ G.Adj u y) at hp
          rw [hcnt]; grind
        · simp only [hzx, ↓reduceIte]
          refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
          have hno : ¬ (G.Adj z x ∧ G.Adj z y ∧ G.Adj x u ∧ ¬ G.Adj y u) := fun g => hzx ⟨g.1, G.symm g.2.2.1⟩
          simp [hno]
      rw [sumFinInt_congr hinner]
      have hout : sumFinInt (fun x => if G.Adj z x ∧ G.Adj u x then (dI - cI G z u) * tI G u else 0) =
          cI G z u * ((dI - cI G z u) * tI G u) := by
        unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
        apply sumFinInt_congr; intro x; by_cases h : G.Adj z x ∧ G.Adj u x <;> simp [h]
      rw [hout]; grind
    -- Drop eqR G z u terms (nonneg) and apply threshold θ_0 = 2*(rN/rD)*ecI on isNA G z u
    have hFull_thresh :
        113 * (rD * dI - 2 * rN * ecI) * sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then tI G u * cI G z u else 0)) -
        sumFinInt (fun z => sumFinInt (fun u =>
          if isNA G z u then
            if rD * cI G z u ≤ 2 * rN * ecI then 0 else m113I * cI G z u * (rD * cI G z u - 2 * rN * ecI)
          else 0)) ≤
        113 * rD * sumFinInt (fun z => sumFinInt (fun u => tI G u * cI G z u * (dI - cI G z u))) := by
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
      apply sumFinInt_le; intro z
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
      apply sumFinInt_le; intro u
      have hc_nn := cI_nonneg G z u
      have hc_le : cI G z u ≤ dI := by
        have := wtSet_mono (w := wOne) wOne_nonneg (P := fun q => G.Adj z q ∧ G.Adj u q) (Q := fun q => G.Adj z q) (fun _ g => g.1)
        rw [C.hDeg z] at this; exact this
      by_cases hna : isNA G z u
      · simp only [hna, ↓reduceIte]
        by_cases hle : rD * cI G z u ≤ 2 * rN * ecI
        · simp only [hle, ↓reduceIte, Int.sub_zero]
          have hrem : 0 ≤ 113 * tI G u * cI G z u * (2 * rN * ecI - rD * cI G z u) :=
            Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt (C.htI_pos u))) hc_nn) (by omega)
          grind
        · simp only [hle, ↓reduceIte]
          have hrem : 0 ≤ (m113I - 113 * tI G u) * cI G z u * (rD * cI G z u - 2 * rN * ecI) :=
            Int.mul_nonneg (Int.mul_nonneg (by have := C.htI_cap u; dsimp only [m113I, aI, nI] at *; omega) hc_nn) (by omega)
          grind
      · simp only [hna, ↓reduceIte, Int.mul_zero, Int.sub_zero]
        exact Int.mul_nonneg (Int.mul_nonneg (by decide) (Int.le_of_lt hrD_pos))
          (Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt (C.htI_pos u)) hc_nn) (by omega))
    -- Lower bound 113 * ∑_{isNA z u} tI u * c(z, u) ≥ dI * (113*dI - m113I) * sumT2
    have hT2_sum : dI * (113 * dI - m113I) * sumT2 ≤
        113 * sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then tI G u * cI G z u else 0)) := by
      have hsw : sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then tI G u * cI G z u else 0)) =
          sumFinInt (fun u => tI G u * sumFinInt (fun x => if G.Adj u x then dI - sI G u x else 0)) := by
        rw [sumFinInt_comm]; apply sumFinInt_congr; intro u
        have h1 : sumFinInt (fun z => if isNA G z u then tI G u * cI G z u else 0) =
            tI G u * sumFinInt (fun z => if ¬ eqR G u z then cI G u z else 0) := by
          rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
          by_cases he : eqR G u z
          · have hno : ¬ isNA G z u := fun h => h.1 (eqR_symm he)
            simp [he, hno]
          · have he' : ¬ eqR G z u := fun g => he (eqR_symm g)
            by_cases ha' : G.Adj z u
            · have hno : ¬ isNA G z u := fun h => h.2 ha'
              rw [cI_adj_zero C.hF.1 (G.symm ha')]; simp [he, hno]
            · have hyes : isNA G z u := ⟨he', ha'⟩
              rw [cI_symm G z u]; simp [he, hyes]
        rw [h1]; congr 1
        have h2 : sumFinInt (fun z => if ¬ eqR G u z then cI G u z else 0) =
            sumFinInt (fun z => sumFinInt (fun x => if ¬ eqR G u z ∧ G.Adj u x ∧ G.Adj z x then (1 : Int) else 0)) := by
          apply sumFinInt_congr; intro z
          by_cases he : ¬ eqR G u z
          · simp only [he, not_false_eq_true, true_and, ↓reduceIte]
            unfold cI wtSet wOne; exact sumFinInt_congr fun x => by by_cases h : G.Adj u x ∧ G.Adj z x <;> simp [h]
          · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
        rw [h2, sumFinInt_comm]; apply sumFinInt_congr; intro x
        by_cases hux : G.Adj u x
        · simp only [hux, true_and, ↓reduceIte]
          have hp := wtSet_partition wOne (fun z => G.Adj x z) (fun z => eqR G u z)
          rw [C.hDeg x] at hp
          have hA : wtSet wOne (fun z => G.Adj x z ∧ eqR G u z) = sI G u x :=
            wtSet_congr wOne fun z => ⟨fun ⟨h1, h2⟩ => ⟨h2, h1⟩, fun ⟨h1, h2⟩ => ⟨h2, h1⟩⟩
          have hB : wtSet wOne (fun z => G.Adj x z ∧ ¬ eqR G u z) =
              sumFinInt (fun z => if ¬ eqR G u z ∧ G.Adj z x then (1 : Int) else 0) := by
            unfold wtSet wOne; apply sumFinInt_congr; intro z
            by_cases h1 : G.Adj x z <;> by_cases h2 : eqR G u z
            · simp [h1, h2]
            · simp [h1, h2, G.symm h1]
            · simp [h1, h2]
            · have hs : ¬ G.Adj z x := fun g => h1 (G.symm g); simp [h1, h2, hs]
          dsimp only [dI] at *; omega
        · simp only [hux, false_and, and_false, ↓reduceIte, sumFinInt_zero]
      rw [hsw]
      have hL : dI * (113 * dI - m113I) * sumT2 = sumFinInt (fun u => tI G u * (dI * (113 * dI - m113I))) := by
        dsimp only [sumT2]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro u; grind
      rw [hL, ← sumFinInt_mul_left]
      apply sumFinInt_le; intro u
      have hin : dI * (113 * dI - m113I) ≤ 113 * sumFinInt (fun x => if G.Adj u x then dI - sI G u x else 0) := by
        have h1 : dI * (113 * dI - m113I) = sumFinInt (fun x => if G.Adj u x then 113 * dI - m113I else 0) := by
          have h := sumFinInt_mul_right (fun x => if G.Adj u x then (1 : Int) else 0) (113 * dI - m113I)
          change _ = wtSet wOne (fun x => G.Adj u x) * _ at h
          rw [C.hDeg u] at h; rw [← h]; apply sumFinInt_congr; intro x
          by_cases hx : G.Adj u x <;> simp [hx]
        rw [h1, ← sumFinInt_mul_left]; apply sumFinInt_le; intro x
        by_cases hx : G.Adj u x
        · simp only [hx, ↓reduceIte]
          have hs_le : sI G u x ≤ tI G u := wtSet_mono wOne_nonneg fun _ g => g.1
          have ht_le := C.htI_cap u
          dsimp only [m113I, dI, aI, nI] at *; omega
        · simp [hx]
      have hm := Int.mul_le_mul_of_nonneg_left hin (Int.le_of_lt (C.htI_pos u))
      grind
    -- Subtracted same-class sum: 113 * ∑_{z, x~z~y, x≈y} Ft x y ≤ dI * m113I * epsI * sumT2
    have hSub : 113 * sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Ft x y else 0))) ≤ dI * m113I * epsI * sumT2 := by
      have hpt : ∀ z x y,
          (if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then 113 * Ft x y else 0) ≤
          (if eqR G x y ∧ G.Adj x z ∧ G.Adj y z then m113I * epsI else 0) := by
        intro z x y
        by_cases h : G.Adj z x ∧ G.Adj z y ∧ eqR G x y
        · simp only [h.1, h.2.1, h.2.2, G.symm h.1, G.symm h.2.1, and_self, ↓reduceIte]
          have h1 : 113 * Ft x y ≤ m113I * wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) := by
            dsimp only [Ft]; unfold wtSet wOne; rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
            apply sumFinInt_le; intro u
            by_cases hu : G.Adj x u ∧ ¬ G.Adj y u
            · simp only [hu.1, hu.2, and_self, not_false_eq_true, ↓reduceIte, Int.mul_one]; exact C.htI_cap u
            · simp [hu]
          have hdiff : wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) ≤ epsI := by
            have hind : wtSet wOne (fun u => G.Adj x u ∨ G.Adj y u) ≤ aI := by
              apply C.hInd; intro u1 u2 h1 h2 hu12
              rcases h.2.2 with rfl | ⟨_, hne⟩
              · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> exact nbhd_indep C.hF.1 h1 h2 hu12
              · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
                · exact nbhd_indep C.hF.1 h1 h2 hu12
                · exact hne u1 u2 h1 h2 hu12
                · exact hne u2 u1 h2 h1 (G.symm hu12)
                · exact nbhd_indep C.hF.1 h1 h2 hu12
            have hp := wtSet_partition wOne (fun u => G.Adj x u ∨ G.Adj y u) (fun u => G.Adj y u)
            have h1' : wtSet wOne (fun u => (G.Adj x u ∨ G.Adj y u) ∧ G.Adj y u) = dI := by
              dsimp only [dI]; rw [← C.hDeg y]; apply wtSet_congr; intro u; exact ⟨fun g => g.2, fun g => ⟨Or.inr g, g⟩⟩
            have h2' : wtSet wOne (fun u => (G.Adj x u ∨ G.Adj y u) ∧ ¬ G.Adj y u) =
                wtSet wOne (fun u => G.Adj x u ∧ ¬ G.Adj y u) :=
              wtSet_congr wOne fun u =>
                ⟨fun ⟨h12, hny⟩ => ⟨h12.elim id (fun hy => (hny hy).elim), hny⟩,
                 fun ⟨hx, hny⟩ => ⟨Or.inl hx, hny⟩⟩
            dsimp only [epsI, dI, aI] at *; omega
          have hm := Int.mul_le_mul_of_nonneg_left hdiff (Int.le_of_lt C.hm113_pos)
          dsimp only [m113I, aI, nI] at *; omega
        · have hno : ¬ (eqR G x y ∧ G.Adj x z ∧ G.Adj y z) := fun g => h ⟨G.symm g.2.1, G.symm g.2.2, g.1⟩
          simp [h, hno]
      have h1 : 113 * sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then Ft x y else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y ∧ eqR G x y then 113 * Ft x y else 0))) := by
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro z
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
        rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
        by_cases h : G.Adj z x ∧ G.Adj z y ∧ eqR G x y <;> simp [h]
      have hle1 := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y => hpt z x y
      have hsw1 : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if eqR G x y ∧ G.Adj x z ∧ G.Adj y z then m113I * epsI else 0))) =
          sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y * (m113I * epsI) else 0)) := by
        rw [sumFinInt_comm]; apply sumFinInt_congr; intro x; rw [sumFinInt_comm]
        apply sumFinInt_congr; intro y
        by_cases he : eqR G x y
        · simp only [he, true_and, ↓reduceIte]; unfold cI wtSet wOne; rw [← sumFinInt_mul_right]
          apply sumFinInt_congr; intro z; by_cases h : G.Adj x z ∧ G.Adj y z <;> simp [h]
        · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
      have hle2 : sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then cI G x y * (m113I * epsI) else 0)) ≤
          dI * m113I * epsI * sumT2 := by
        have hrhs : dI * m113I * epsI * sumT2 =
            sumFinInt (fun x => sumFinInt (fun y => if eqR G x y then dI * (m113I * epsI) else 0)) := by
          dsimp only [sumT2]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
          unfold tI wtSet wOne; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
          by_cases h : eqR G x y <;> simp [h]; grind
        rw [hrhs]; apply sumFinInt_le; intro x; apply sumFinInt_le; intro y
        by_cases he : eqR G x y
        · simp only [he, ↓reduceIte]
          have hc_le : cI G x y ≤ dI := by
            have := wtSet_mono (w := wOne) wOne_nonneg (P := fun q => G.Adj x q ∧ G.Adj y q) (Q := fun q => G.Adj x q) (fun _ g => g.1)
            rw [C.hDeg x] at this; exact this
          exact Int.mul_le_mul_of_nonneg_right hc_le (Int.mul_nonneg (Int.le_of_lt C.hm113_pos) C.heps_nn)
        · simp [he]
      omega
    -- Combine hsym, hsplit, hFull_eq, hFull_thresh, hT2_sum, hSub
    have hm_th := Int.mul_le_mul_of_nonneg_left hFull_thresh (show 0 ≤ 2 * rD by omega)
    have hm_t2 := Int.mul_le_mul_of_nonneg_left hT2_sum (Int.mul_nonneg (show 0 ≤ 2 * rD by omega) hrd_ge_2T)
    have hm_sub := Int.mul_le_mul_of_nonneg_left hSub (show 0 ≤ 2 * rD ^ 2 by have := rSq_nonneg rD; omega)
    have hpull_ex : 2 * rD * sumFinInt (fun z => sumFinInt (fun u =>
        if isNA G z u then
          if rD * cI G z u ≤ 2 * rN * ecI then 0 else m113I * cI G z u * (rD * cI G z u - 2 * rN * ecI)
        else 0)) =
        sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then
            let c := cI G x y
            if rD * c ≤ 2 * rN * ecI then 0 else 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
          else 0)) := by
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
      by_cases hna : isNA G x y
      · by_cases hle : rD * cI G x y ≤ 2 * rN * ecI <;> simp [hna, hle]; grind
      · simp [hna]
    rw [hsym, hsplit, hFull_eq]
    grind
  -- Piece 2: Error E_1 ≤ 2 * dI^2 * epsI * sumT2
  let E1 : Int := sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
      sumFinInt (fun u => if G.Adj x u then delI G u x else 0) +
      sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0)
    else 0)))
  have hE1_ub : E1 ≤ 2 * dI ^ 2 * epsI * sumT2 := by
    let dx (x : Fin n) : Int := sumFinInt (fun u => if G.Adj x u then delI G u x else 0)
    have h1 : E1 ≤ 2 * sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y then dx x else 0))) := by
      have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then dx x + dx y else 0))) ≤
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y then dx x else 0))) +
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y then dx y else 0))) := by
        rw [← sumFinInt_add]; apply sumFinInt_le; intro z
        rw [← sumFinInt_add]; apply sumFinInt_le; intro x
        rw [← sumFinInt_add]; apply sumFinInt_le; intro y
        have hdx_nn : ∀ q, 0 ≤ dx q := fun q => sumFinInt_nonneg fun u => by
          by_cases h : G.Adj q u <;> simp [h, C.hdelI_nn u q]
        by_cases h12 : G.Adj z x ∧ G.Adj z y
        · by_cases h3 : ¬ eqR G x y
          · simp [h12.1, h12.2, h3]
          · simp only [h12.1, h12.2, h3, and_self, and_false, ↓reduceIte]; have := hdx_nn x; have := hdx_nn y; omega
        · have hno : ¬ (G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y) := fun g => h12 ⟨g.1, g.2.1⟩
          simp [h12, hno]
      have hsw : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y then dx y else 0))) =
          sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
            if G.Adj z x ∧ G.Adj z y then dx x else 0))) := by
        apply sumFinInt_congr; intro z; rw [sumFinInt_comm]
        apply sumFinInt_congr; intro y; apply sumFinInt_congr; intro x
        by_cases h1' : G.Adj z x <;> by_cases h2' : G.Adj z y <;> simp [h1', h2']
      dsimp only [E1, dx] at hsp hsw ⊢; omega
    have h2 : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y then dx x else 0))) = dI ^ 2 * sumFinInt dx := by
      rw [sumFinInt_comm]
      have hrow : ∀ x, sumFinInt (fun z => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y then dx x else 0)) = dI ^ 2 * dx x := by
        intro x
        have hin : ∀ z, sumFinInt (fun y => if G.Adj z x ∧ G.Adj z y then dx x else 0) =
            if G.Adj x z then dI * dx x else 0 := by
          intro z
          by_cases hxz : G.Adj x z
          · have hzx : G.Adj z x := G.symm hxz
            simp only [hxz, hzx, true_and, ↓reduceIte]
            have h := sumFinInt_mul_right (fun y => if G.Adj z y then (1 : Int) else 0) (dx x)
            change _ = wtSet wOne (fun y => G.Adj z y) * dx x at h
            rw [C.hDeg z] at h; rw [← h]; apply sumFinInt_congr; intro y
            by_cases hy : G.Adj z y <;> simp [hy]
          · have hzx : ¬ G.Adj z x := fun g => hxz (G.symm g)
            simp only [hxz, hzx, false_and, ↓reduceIte, sumFinInt_zero]
        rw [sumFinInt_congr hin]
        have h := sumFinInt_mul_right (fun z => if G.Adj x z then (1 : Int) else 0) (dI * dx x)
        change _ = wtSet wOne (fun z => G.Adj x z) * (dI * dx x) at h
        rw [C.hDeg x] at h
        have hEq : sumFinInt (fun z => if G.Adj x z then dI * dx x else 0) = dI * (dI * dx x) := by
          rw [← h]; apply sumFinInt_congr; intro z; by_cases hz : G.Adj x z <;> simp [hz]
        rw [hEq]; grind
      rw [sumFinInt_congr hrow, sumFinInt_mul_left]
    have h3 : sumFinInt dx ≤ epsI * sumT2 := by
      dsimp only [dx]; rw [sumFinInt_comm]
      have hL : sumFinInt (fun u => sumFinInt (fun x => if G.Adj x u then delI G u x else 0)) ≤
          sumFinInt (fun u => sumFinInt (fun x => if Ncls G u x then delI G u x else 0)) := by
        apply sumFinInt_le; intro u; apply sumFinInt_le; intro x
        by_cases hxu : G.Adj x u
        · have hNu : Ncls G u x := ⟨u, eqR_refl G u, G.symm hxu⟩
          simp [hxu, hNu]
        · by_cases hNu : Ncls G u x <;> simp [hxu, hNu, C.hdelI_nn u x]
      have hR : sumFinInt (fun u => sumFinInt (fun x => if Ncls G u x then delI G u x else 0)) ≤ epsI * sumT2 := by
        have hrhs : epsI * sumT2 = sumFinInt (fun u => tI G u * epsI) := by
          dsimp only [sumT2]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro u; grind
        rw [hrhs]; exact sumFinInt_le C.hdelI_sum
      omega
    have hm := Int.mul_le_mul_of_nonneg_left h3 (Int.mul_nonneg (by decide : (0 : Int) ≤ 2) (rSq_nonneg dI))
    grind
  -- Piece 3: Error E_2 ≤ 2 * aI * dI * ecI * epsI * nI
  let E2_half (side : Bool) : Int := sumFinInt (fun x => sumFinInt (fun y =>
    if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' =>
      mXY x y u v' * (if side then delI G u v' else delI G v' u))) else 0))
  have hE2_side : ∀ (f_del : Fin n → Fin n → Fin n → Fin n → Int),
      (∀ x y u v', isNA G x y → 0 < mXY x y u v' → f_del x y u v' = delI G u v') →
      sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G u v')) else 0)) ≤
      aI * dI * ecI * epsI * nI := by
    intro _ _
    -- Partition u by canonical representative e = repG G u (with isRepG G e)!
    have hpart_e : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G u v')) else 0)) =
        sumFinInt (fun e => if isRepG G e then
          sumFinInt (fun v' => sumFinInt (fun y => sumFinInt (fun x =>
            if isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
              cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
            else 0)))
        else 0) := by
      -- Express LHS as 5-fold sum over (x, y, e, v', u) with repG G u = e
      have hL1 : sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G u v')) else 0)) =
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' => sumFinInt (fun e =>
            if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
              cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
            else 0)))) := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases hna : isNA G x y
        · simp only [hna, true_and, ↓reduceIte]
          rw [sumFinInt_comm, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro v'
          -- For fixed (x, y, v'), split ∑_u m u v' * delI u v' over e = repG G u
          have hu_split : ∀ u, mXY x y u v' * delI G u v' =
              sumFinInt (fun e => if repG G u = e then mXY x y u v' * delI G u v' else 0) := by
            intro u
            have hsing : ∀ {m : Nat} (x0 : Fin m) (val : Int),
                sumFinInt (fun e : Fin m => if x0 = e then val else 0) = val := by
              intro m; induction m with
              | zero => intro x0 _; exact Fin.elim0 x0
              | succ m ihm =>
                intro x0 val
                cases x0 using Fin.cases with
                | zero =>
                  simp only [sumFinInt]
                  have h0eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
                  have hz : sumFinInt (fun e : Fin m => if (0 : Fin (m + 1)) = e.succ then val else 0) = 0 := by
                    refine (sumFinInt_congr fun e => ?_).trans sumFinInt_zero
                    have hne : (0 : Fin (m + 1)) ≠ e.succ := (Fin.succ_ne_zero e).symm
                    simp [hne]
                  rw [← h0eq, hz]; simp
                | succ x0' =>
                  simp only [sumFinInt]
                  have h0ne : x0'.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := by
                    intro h; have := congrArg Fin.val h; simp at this
                  simp only [h0ne, ↓reduceIte]
                  have ht : sumFinInt (fun e : Fin m => if x0'.succ = e.succ then val else 0) =
                      sumFinInt (fun e : Fin m => if x0' = e then val else 0) := by
                    apply sumFinInt_congr; intro e
                    by_cases h' : x0' = e
                    · subst h'; simp
                    · have hne' : x0'.succ ≠ e.succ := fun g => h' (Fin.succ_inj.mp g)
                      simp [h', hne']
                  rw [ht, ihm x0' val]; omega
            exact (hsing (repG G u) _).symm
          rw [sumFinInt_congr hu_split, sumFinInt_comm, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro e
          obtain ⟨hm_valid, _, _⟩ := hmXY_spec x y hna.2
          by_cases hcond : isRepG G e ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x
          · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte]
            rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro u
            by_cases hru : repG G u = e
            · have heu : eqR G e u := by
                have := C.hrep_eq u; rw [hru] at this; exact eqR_symm this
              rw [C.hdelI_congr e u v' heu]; simp [hru]; grind
            · simp [hru]
          · simp only [hcond, ↓reduceIte]
            -- If any term had repG u = e and m u v' > 0, then all four conditions hold!
            have h0 : sumFinInt (fun u => if repG G u = e then mXY x y u v' * delI G u v' else 0) = 0 := by
              refine (sumFinInt_congr fun u => ?_).trans sumFinInt_zero
              by_cases hru : repG G u = e
              · simp only [hru, ↓reduceIte]
                have hnn := hm_valid.nonneg u v'
                by_cases hpos : 0 < mXY x y u v'
                · obtain ⟨hAu, hBv', huv'⟩ := hm_valid.supp u v' hpos
                  have h1 : isRepG G e := hru ▸ C.hrep_isRep u
                  have heu : eqR G e u := by have := C.hrep_eq u; rw [hru] at this; exact eqR_symm this
                  have h2 : Ncls G e v' := ⟨u, heu, huv'⟩
                  have h3 : G.Adj y v' := hBv'.1
                  have h4 : Ncls G e x := ⟨u, heu, G.symm hAu.1⟩
                  exact (hcond ⟨h1, h2, h3, h4⟩).elim
                · have hz0 : mXY x y u v' = 0 := by omega
                  rw [hz0, Int.zero_mul]
              · simp [hru]
            rw [h0, Int.mul_zero]
        · simp only [hna, false_and, and_false, ↓reduceIte, sumFinInt_zero]
      rw [hL1]
      -- Permute (x, y, v', e) -> (e, v', y, x)
      have hp1 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun v' => sumFinInt (fun e =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
            cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
          else 0)))) =
          sumFinInt (fun e => sumFinInt (fun v' => sumFinInt (fun y => sumFinInt (fun x =>
            if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
              cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
            else 0)))) := by
        -- swap (v', e) inside (x, y)
        have s1 := sumFinInt_congr fun x => sumFinInt_congr fun y => sumFinInt_comm (fun v' e =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
            cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
          else 0)
        rw [s1]
        -- swap (y, e) inside x
        have s2 := sumFinInt_congr fun x => sumFinInt_comm (fun y e => sumFinInt (fun v' =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
            cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
          else 0))
        rw [s2, sumFinInt_comm]
        -- now (e, x, y, v') -> swap (y, v') inside (e, x), then (x, v') inside e, then (x, y) inside (e, v')
        apply sumFinInt_congr; intro e
        have s3 := sumFinInt_congr fun x => sumFinInt_comm (fun y v' =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
            cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
          else 0)
        rw [s3, sumFinInt_comm]
        apply sumFinInt_congr; intro v'; exact sumFinInt_comm _
      rw [hp1]; apply sumFinInt_congr; intro e
      by_cases he : isRepG G e
      · simp [he]
      · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
    rw [hpart_e]
    -- Bound inner (v', y, x) sum for each representative e
    have hbound_e : ∀ e, (if isRepG G e then
        sumFinInt (fun v' => sumFinInt (fun y => sumFinInt (fun x =>
          if isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
            cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
          else 0))) else 0) ≤
        if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0 := by
      intro e
      by_cases he : isRepG G e
      · simp only [he, ↓reduceIte]
        have h1 : sumFinInt (fun v' => sumFinInt (fun y => sumFinInt (fun x =>
            if isNA G x y ∧ Ncls G e v' ∧ G.Adj y v' ∧ Ncls G e x then
              cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
            else 0))) ≤
            sumFinInt (fun v' => if Ncls G e v' then delI G e v' * (dI * (aI * ecI)) else 0) := by
          apply sumFinInt_le; intro v'
          by_cases hNv : Ncls G e v'
          · simp only [hNv, true_and, ↓reduceIte]
            have hy_le : sumFinInt (fun y => sumFinInt (fun x =>
                if isNA G x y ∧ G.Adj y v' ∧ Ncls G e x then
                  cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
                else 0)) ≤
                sumFinInt (fun y => if G.Adj v' y then delI G e v' * (aI * ecI) else 0) := by
              apply sumFinInt_le; intro y
              by_cases hyv : G.Adj y v'
              · have hvy : G.Adj v' y := G.symm hyv
                simp only [hyv, hvy, true_and, ↓reduceIte]
                have hx_le : sumFinInt (fun x =>
                    if isNA G x y ∧ Ncls G e x then
                      cI G x y * delI G e v' * sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0)
                    else 0) ≤
                    sumFinInt (fun x => if Ncls G e x then ecI * delI G e v' else 0) := by
                  apply sumFinInt_le; intro x
                  by_cases hNx : Ncls G e x
                  · by_cases hna : isNA G x y
                    · simp only [hna, hNx, and_self, ↓reduceIte]
                      obtain ⟨hm_valid, _, _⟩ := hmXY_spec x y hna.2
                      have hcol_le : sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0) ≤ 1 := by
                        have hsub : sumFinInt (fun u => if repG G u = e then mXY x y u v' else 0) ≤ colSum (mXY x y) v' :=
                          sumFinInt_le fun u => by by_cases h : repG G u = e <;> simp [h, hm_valid.nonneg u v']
                        have hcl := hm_valid.col_le v'
                        have hle1 : colSum (mXY x y) v' ≤ 1 := by
                          by_cases hB : G.Adj y v' ∧ ¬ G.Adj x v' <;> simp [hB, wOne] at hcl <;> omega
                        omega
                      have hc_le : cI G x y ≤ ecI := Int.le_of_lt (C.hneq_c_lt x y hna.1)
                      have h1' := Int.mul_le_mul_of_nonneg_left hcol_le (Int.mul_nonneg (cI_nonneg G x y) (C.hdelI_nn e v'))
                      have h2' := Int.mul_le_mul_of_nonneg_right hc_le (C.hdelI_nn e v')
                      grind
                    · simp only [hna, hNx, false_and, ↓reduceIte]
                      exact Int.mul_nonneg (Int.le_of_lt C.hec_pos) (C.hdelI_nn e v')
                  · simp [hNx]
                have hx_eq : sumFinInt (fun x => if Ncls G e x then ecI * delI G e v' else 0) =
                    wtSet wOne (Ncls G e) * (ecI * delI G e v') := by
                  unfold wtSet wOne; rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro x
                  by_cases h : Ncls G e x <;> simp [h]
                have hNle := Int.mul_le_mul_of_nonneg_right (C.hNcls_le e) (Int.mul_nonneg (Int.le_of_lt C.hec_pos) (C.hdelI_nn e v'))
                grind
              · have hvy : ¬ G.Adj v' y := fun g => hyv (G.symm g)
                simp only [hyv, hvy, false_and, and_false, ↓reduceIte, sumFinInt_zero, Int.le_refl]
            have hy_eq : sumFinInt (fun y => if G.Adj v' y then delI G e v' * (aI * ecI) else 0) =
                dI * (delI G e v' * (aI * ecI)) := by
              dsimp only [dI]; rw [← C.hDeg v']; unfold wtSet wOne; rw [← sumFinInt_mul_right]
              apply sumFinInt_congr; intro y; by_cases h : G.Adj v' y <;> simp [h]
            have hcomm : dI * (delI G e v' * (aI * ecI)) = delI G e v' * (dI * (aI * ecI)) := by grind
            omega
          · simp only [hNv, false_and, and_false, ↓reduceIte, sumFinInt_zero, Int.le_refl]
        have h2 : sumFinInt (fun v' => if Ncls G e v' then delI G e v' * (dI * (aI * ecI)) else 0) =
            sumFinInt (fun v' => if Ncls G e v' then delI G e v' else 0) * (dI * (aI * ecI)) := by
          rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro v'
          by_cases h : Ncls G e v' <;> simp [h]
        have hpos_f : 0 ≤ dI * (aI * ecI) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.le_of_lt C.hec_pos))
        have h3 := Int.mul_le_mul_of_nonneg_right (C.hdelI_sum e) hpos_f
        grind
      · simp [he]
    have hsum_e := sumFinInt_le hbound_e
    have hrhs_e : sumFinInt (fun e => if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0) =
        aI * dI * ecI * epsI * nI := by
      have h1 : sumFinInt (fun e => if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0) =
          sumFinInt (fun e => if isRepG G e then tI G e else 0) * (aI * dI * ecI * epsI) := by
        rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro e
        by_cases h : isRepG G e <;> simp [h]
      rw [h1, C.hrep_sum_t]; grind
    omega
  -- Symmetric second half of E2 (delI G v' u) by swapping (x, y) and noticing mXY y x is ALSO a valid flow!
  -- Even simpler: prove the symmetric E2_v' bound directly using the exact same representative partition on v'!
  have hE2_u : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G u v')) else 0)) ≤
      aI * dI * ecI * epsI * nI := hE2_side (fun _ _ u v' => delI G u v') (fun _ _ _ _ _ _ => rfl)
  have hE2_v : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G v' u)) else 0)) ≤
      aI * dI * ecI * epsI * nI := by
    have hpart_e : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G v' u)) else 0)) =
        sumFinInt (fun e => if isRepG G e then
          sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
            if isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
              cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
            else 0)))
        else 0) := by
      have hL1 : sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G v' u)) else 0)) =
          sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u => sumFinInt (fun e =>
            if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
              cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
            else 0)))) := by
        apply sumFinInt_congr; intro x; apply sumFinInt_congr; intro y
        by_cases hna : isNA G x y
        · simp only [hna, true_and, ↓reduceIte]
          rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          have hv_split : ∀ v', mXY x y u v' * delI G v' u =
              sumFinInt (fun e => if repG G v' = e then mXY x y u v' * delI G v' u else 0) := by
            intro v'
            have hsing : ∀ {m : Nat} (x0 : Fin m) (val : Int),
                sumFinInt (fun e : Fin m => if x0 = e then val else 0) = val := by
              intro m; induction m with
              | zero => intro x0 _; exact Fin.elim0 x0
              | succ m ihm =>
                intro x0 val
                cases x0 using Fin.cases with
                | zero =>
                  simp only [sumFinInt]
                  have h0eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
                  have hz : sumFinInt (fun e : Fin m => if (0 : Fin (m + 1)) = e.succ then val else 0) = 0 := by
                    refine (sumFinInt_congr fun e => ?_).trans sumFinInt_zero
                    have hne : (0 : Fin (m + 1)) ≠ e.succ := (Fin.succ_ne_zero e).symm
                    simp [hne]
                  rw [← h0eq, hz]; simp
                | succ x0' =>
                  simp only [sumFinInt]
                  have h0ne : x0'.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := by
                    intro h; have := congrArg Fin.val h; simp at this
                  simp only [h0ne, ↓reduceIte]
                  have ht : sumFinInt (fun e : Fin m => if x0'.succ = e.succ then val else 0) =
                      sumFinInt (fun e : Fin m => if x0' = e then val else 0) := by
                    apply sumFinInt_congr; intro e
                    by_cases h' : x0' = e
                    · subst h'; simp
                    · have hne' : x0'.succ ≠ e.succ := fun g => h' (Fin.succ_inj.mp g)
                      simp [h', hne']
                  rw [ht, ihm x0' val]; omega
            exact (hsing (repG G v') _).symm
          rw [sumFinInt_congr hv_split, sumFinInt_comm, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro e
          obtain ⟨hm_valid, _, _⟩ := hmXY_spec x y hna.2
          by_cases hcond : isRepG G e ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y
          · simp only [hcond.1, hcond.2.1, hcond.2.2.1, hcond.2.2.2, and_self, ↓reduceIte]
            rw [← sumFinInt_mul_left, ← sumFinInt_mul_left]
            apply sumFinInt_congr; intro v'
            by_cases hrv : repG G v' = e
            · have hev : eqR G e v' := by have := C.hrep_eq v'; rw [hrv] at this; exact eqR_symm this
              rw [C.hdelI_congr e v' u hev]; simp [hrv]; grind
            · simp [hrv]
          · simp only [hcond, ↓reduceIte]
            have h0 : sumFinInt (fun v' => if repG G v' = e then mXY x y u v' * delI G v' u else 0) = 0 := by
              refine (sumFinInt_congr fun v' => ?_).trans sumFinInt_zero
              by_cases hrv : repG G v' = e
              · simp only [hrv, ↓reduceIte]
                have hnn := hm_valid.nonneg u v'
                by_cases hpos : 0 < mXY x y u v'
                · obtain ⟨hAu, hBv', huv'⟩ := hm_valid.supp u v' hpos
                  have h1 : isRepG G e := hrv ▸ C.hrep_isRep v'
                  have hev : eqR G e v' := by have := C.hrep_eq v'; rw [hrv] at this; exact eqR_symm this
                  have h2 : Ncls G e u := ⟨v', hev, G.symm huv'⟩
                  have h3 : G.Adj x u := hAu.1
                  have h4 : Ncls G e y := ⟨v', hev, G.symm hBv'.1⟩
                  exact (hcond ⟨h1, h2, h3, h4⟩).elim
                · have hz0 : mXY x y u v' = 0 := by omega
                  rw [hz0, Int.zero_mul]
              · simp [hrv]
            rw [h0, Int.mul_zero]
        · simp only [hna, false_and, and_false, ↓reduceIte, sumFinInt_zero]
      rw [hL1]
      have hp1 : sumFinInt (fun x => sumFinInt (fun y => sumFinInt (fun u => sumFinInt (fun e =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
            cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
          else 0)))) =
          sumFinInt (fun e => sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
            if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
              cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
            else 0)))) := by
        have s1 := sumFinInt_congr fun x => sumFinInt_congr fun y => sumFinInt_comm (fun u e =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
            cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
          else 0)
        rw [s1]
        have s2 := sumFinInt_congr fun x => sumFinInt_comm (fun y e => sumFinInt (fun u =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
            cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
          else 0))
        rw [s2, sumFinInt_comm]
        apply sumFinInt_congr; intro e
        have s3 := sumFinInt_congr fun x => sumFinInt_comm (fun y u =>
          if isRepG G e ∧ isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
            cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
          else 0)
        rw [s3, sumFinInt_comm]
      rw [hp1]; apply sumFinInt_congr; intro e
      by_cases he : isRepG G e
      · simp [he]
      · simp only [he, false_and, ↓reduceIte, sumFinInt_zero]
    rw [hpart_e]
    have hbound_e : ∀ e, (if isRepG G e then
        sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
            cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
          else 0))) else 0) ≤
        if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0 := by
      intro e
      by_cases he : isRepG G e
      · simp only [he, ↓reduceIte]
        have h1 : sumFinInt (fun u => sumFinInt (fun x => sumFinInt (fun y =>
            if isNA G x y ∧ Ncls G e u ∧ G.Adj x u ∧ Ncls G e y then
              cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
            else 0))) ≤
            sumFinInt (fun u => if Ncls G e u then delI G e u * (dI * (aI * ecI)) else 0) := by
          apply sumFinInt_le; intro u
          by_cases hNu : Ncls G e u
          · simp only [hNu, true_and, ↓reduceIte]
            have hx_le : sumFinInt (fun x => sumFinInt (fun y =>
                if isNA G x y ∧ G.Adj x u ∧ Ncls G e y then
                  cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
                else 0)) ≤
                sumFinInt (fun x => if G.Adj u x then delI G e u * (aI * ecI) else 0) := by
              apply sumFinInt_le; intro x
              by_cases hxu : G.Adj x u
              · have hux : G.Adj u x := G.symm hxu
                simp only [hxu, hux, true_and, ↓reduceIte]
                have hy_le : sumFinInt (fun y =>
                    if isNA G x y ∧ Ncls G e y then
                      cI G x y * delI G e u * sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0)
                    else 0) ≤
                    sumFinInt (fun y => if Ncls G e y then ecI * delI G e u else 0) := by
                  apply sumFinInt_le; intro y
                  by_cases hNy : Ncls G e y
                  · by_cases hna : isNA G x y
                    · simp only [hna, hNy, and_self, ↓reduceIte]
                      obtain ⟨hm_valid, _, _⟩ := hmXY_spec x y hna.2
                      have hrow_le : sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0) ≤ 1 := by
                        have hsub : sumFinInt (fun v' => if repG G v' = e then mXY x y u v' else 0) ≤ rowSum (mXY x y) u :=
                          sumFinInt_le fun v' => by by_cases h : repG G v' = e <;> simp [h, hm_valid.nonneg u v']
                        have hrl := hm_valid.row_le u
                        have hle1 : rowSum (mXY x y) u ≤ 1 := by
                          by_cases hA : G.Adj x u ∧ ¬ G.Adj y u <;> simp [hA, wOne] at hrl <;> omega
                        omega
                      have hc_le : cI G x y ≤ ecI := Int.le_of_lt (C.hneq_c_lt x y hna.1)
                      have h1' := Int.mul_le_mul_of_nonneg_left hrow_le (Int.mul_nonneg (cI_nonneg G x y) (C.hdelI_nn e u))
                      have h2' := Int.mul_le_mul_of_nonneg_right hc_le (C.hdelI_nn e u)
                      grind
                    · simp only [hna, hNy, false_and, ↓reduceIte]
                      exact Int.mul_nonneg (Int.le_of_lt C.hec_pos) (C.hdelI_nn e u)
                  · simp [hNy]
                have hy_eq : sumFinInt (fun y => if Ncls G e y then ecI * delI G e u else 0) =
                    wtSet wOne (Ncls G e) * (ecI * delI G e u) := by
                  unfold wtSet wOne; rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro y
                  by_cases h : Ncls G e y <;> simp [h]
                have hNle := Int.mul_le_mul_of_nonneg_right (C.hNcls_le e) (Int.mul_nonneg (Int.le_of_lt C.hec_pos) (C.hdelI_nn e u))
                grind
              · have hux : ¬ G.Adj u x := fun g => hxu (G.symm g)
                simp only [hxu, hux, false_and, and_false, ↓reduceIte, sumFinInt_zero, Int.le_refl]
            have hx_eq : sumFinInt (fun x => if G.Adj u x then delI G e u * (aI * ecI) else 0) =
                dI * (delI G e u * (aI * ecI)) := by
              dsimp only [dI]; rw [← C.hDeg u]; unfold wtSet wOne; rw [← sumFinInt_mul_right]
              apply sumFinInt_congr; intro x; by_cases h : G.Adj u x <;> simp [h]
            have hcomm : dI * (delI G e u * (aI * ecI)) = delI G e u * (dI * (aI * ecI)) := by grind
            omega
          · simp only [hNu, false_and, and_false, ↓reduceIte, sumFinInt_zero, Int.le_refl]
        have h2 : sumFinInt (fun u => if Ncls G e u then delI G e u * (dI * (aI * ecI)) else 0) =
            sumFinInt (fun u => if Ncls G e u then delI G e u else 0) * (dI * (aI * ecI)) := by
          rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro u
          by_cases h : Ncls G e u <;> simp [h]
        have hpos_f : 0 ≤ dI * (aI * ecI) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (by omega) (Int.le_of_lt C.hec_pos))
        have h3 := Int.mul_le_mul_of_nonneg_right (C.hdelI_sum e) hpos_f
        grind
      · simp [he]
    have hsum_e := sumFinInt_le hbound_e
    have hrhs_e : sumFinInt (fun e => if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0) =
        aI * dI * ecI * epsI * nI := by
      have h1 : sumFinInt (fun e => if isRepG G e then tI G e * (aI * dI * ecI * epsI) else 0) =
          sumFinInt (fun e => if isRepG G e then tI G e else 0) * (aI * dI * ecI * epsI) := by
        rw [← sumFinInt_mul_right]; apply sumFinInt_congr; intro e
        by_cases h : isRepG G e <;> simp [h]
      rw [h1, C.hrep_sum_t]; grind
    omega
  -- Sum hpt_ie over all (z, x, y) with z~x, z~y, x ≉ y and combine with Pieces 1, 2, 3 and reg_terms45_lb!
  have hsum_ie := sumFinInt_le fun z => sumFinInt_le fun x => sumFinInt_le fun y =>
    show (if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            113 * cI G x y * (dI - cI G x y) +
            113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
                   sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
            113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) +
                   sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0)) -
            113 * (sumFinInt (fun u => if G.Adj x u then delI G u x else 0) +
                   sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0)) -
            113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u)))
          else 0) ≤
         (if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            113 * ecI * (dI - cI G x y) + (113 * ecI + 113 * cI G x y + 2 * m113I) * epsI
          else 0) by
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y
      · simp only [h]; have := hpt_ie z x y h.1 h.2.1 h.2.2; grind
      · simp [h]
  -- Split LHS of hsum_ie cleanly
  let T45 : Int := sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
    if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
      sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
      sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)
    else 0)))
  let E2tot : Int := sumFinInt (fun x => sumFinInt (fun y =>
    if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u))) else 0))
  have hE2tot_eq : E2tot =
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G u v')) else 0)) +
      sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * delI G v' u)) else 0)) := by
    dsimp only [E2tot]; rw [← sumFinInt_add]; apply sumFinInt_congr; intro x
    rw [← sumFinInt_add]; apply sumFinInt_congr; intro y
    by_cases h : isNA G x y
    · simp only [h, ↓reduceIte, ← Int.mul_add]; congr 1
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro u
      rw [← sumFinInt_add]; apply sumFinInt_congr; intro v'; exact Int.mul_add _ _ _
    · simp [h]
  have hLHS_ie : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
      if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
        113 * cI G x y * (dI - cI G x y) +
        113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
               sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
        113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) +
               sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0)) -
        113 * (sumFinInt (fun u => if G.Adj x u then delI G u x else 0) +
               sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0)) -
        113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u)))
      else 0))) =
      113 * sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) +
      113 * T45 + 113 * MainT - 113 * E1 - 113 * E2tot := by
    have hsp : sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
        if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
          113 * cI G x y * (dI - cI G x y) +
          113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u ∧ ¬ eqR G z u then cI G z u else 0) +
                 sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' ∧ ¬ eqR G z v' then cI G z v' else 0)) +
          113 * (sumFinInt (fun u => if G.Adj x u ∧ ¬ G.Adj y u then tI G u else 0) +
                 sumFinInt (fun v' => if G.Adj y v' ∧ ¬ G.Adj x v' then tI G v' else 0)) -
          113 * (sumFinInt (fun u => if G.Adj x u then delI G u x else 0) +
                 sumFinInt (fun v' => if G.Adj y v' then delI G v' y else 0)) -
          113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u)))
        else 0))) =
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then 113 * cI G x y * (dI - cI G x y) else 0))) +
        113 * T45 + 113 * MainT - 113 * E1 -
        sumFinInt (fun z => sumFinInt (fun x => sumFinInt (fun y =>
          if G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y then
            113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u)))
          else 0))) := by
      dsimp only [T45, MainT, E1]
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left,
          ← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro z
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left,
          ← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro x
      rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left,
          ← sumFinInt_add, ← sumFinInt_add, ← sumFinInt_sub, ← sumFinInt_sub]
      apply sumFinInt_congr; intro y
      by_cases h : G.Adj z x ∧ G.Adj z y ∧ ¬ eqR G x y <;> simp [h]
    rw [hsp, hz_collapse (fun x y => 113 * cI G x y * (dI - cI G x y)),
        hz_collapse (fun x y => 113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u))))]
    have h1 : sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y * (113 * cI G x y * (dI - cI G x y)) else 0)) =
        113 * sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) := by
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
      by_cases h : isNA G x y <;> simp [h]; grind
    have h2 : sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * (113 * sumFinInt (fun u => sumFinInt (fun v' => mXY x y u v' * (delI G u v' + delI G v' u)))) else 0)) =
        113 * E2tot := by
      dsimp only [E2tot]; rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro x
      rw [← sumFinInt_mul_left]; apply sumFinInt_congr; intro y
      by_cases h : isNA G x y <;> simp [h]; grind
    rw [h1, h2]
  have hRHS_ie := hz_collapse (fun x y => 113 * ecI * (dI - cI G x y) + (113 * ecI + 113 * cI G x y + 2 * m113I) * epsI)
  rw [hLHS_ie, hRHS_ie] at hsum_ie
  have h45 := reg_terms45_lb C
  -- Assemble base polynomial identity
  have hbase_eq : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y
        113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
      else 0)) =
      113 * sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0)) +
      113 * (2 * sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y ^ 2 * (dI - cI G x y) else 0))) -
      sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then cI G x y * (113 * ecI * (dI - cI G x y) + (113 * ecI + 113 * cI G x y + 2 * m113I) * epsI) else 0)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub]
    apply sumFinInt_congr; intro x
    rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_sub]
    apply sumFinInt_congr; intro y
    by_cases h : isNA G x y
    · simp only [h, ↓reduceIte]; dsimp only [epsI, aI, dI]; grind
    · simp [h]
  have hcomb_r : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y
        113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
      else 0)) + 113 * MainT ≤
      113 * (2 * dI * ecI * epsI * sumT2) + 113 * (2 * dI ^ 2 * epsI * sumT2) + 113 * (2 * aI * dI * ecI * epsI * nI) := by
    have h45' : 113 * (2 * sumFinInt (fun z => sumFinInt (fun u => if isNA G z u then cI G z u ^ 2 * (dI - cI G z u) else 0))) -
        113 * (2 * dI * ecI * epsI * sumT2) ≤ 113 * T45 := by
      dsimp only [T45, dI, aI, nI, epsI, ecI, sumT2] at h45 ⊢
      have := Int.mul_le_mul_of_nonneg_left h45 (by decide : (0 : Int) ≤ 113)
      omega
    have hE1' : 113 * E1 ≤ 113 * (2 * dI ^ 2 * epsI * sumT2) :=
      Int.mul_le_mul_of_nonneg_left hE1_ub (by decide : (0 : Int) ≤ 113)
    have hE2' : 113 * E2tot ≤ 113 * (2 * aI * dI * ecI * epsI * nI) := by
      have h2a : 2 * (aI * dI * ecI * epsI * nI) = 2 * aI * dI * ecI * epsI * nI := by grind
      have : E2tot ≤ 2 * aI * dI * ecI * epsI * nI := by omega
      exact Int.mul_le_mul_of_nonneg_left this (by decide : (0 : Int) ≤ 113)
    omega
  have hmul := Int.mul_le_mul_of_nonneg_left hcomb_r (rSq_nonneg rD)
  have hgoal_eq : sumFinInt (fun x => sumFinInt (fun y =>
      if isNA G x y then
        let c := cI G x y
        let base := 113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
        if rD * c ≤ 2 * rN * ecI then rD ^ 2 * base
        else rD ^ 2 * base - 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
      else 0)) =
      rD ^ 2 * sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then
          let c := cI G x y
          113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
        else 0)) -
      sumFinInt (fun x => sumFinInt (fun y =>
        if isNA G x y then
          let c := cI G x y
          if rD * c ≤ 2 * rN * ecI then 0 else 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
        else 0)) := by
    rw [← sumFinInt_mul_left, ← sumFinInt_sub]; apply sumFinInt_congr; intro x
    rw [← sumFinInt_mul_left, ← sumFinInt_sub]; apply sumFinInt_congr; intro y
    by_cases h : isNA G x y
    · by_cases hle : rD * cI G x y ≤ 2 * rN * ecI <;> simp [h, hle]
    · simp [h]
  rw [Int.mul_add] at hmul
  have h113_assoc : rD ^ 2 * (113 * MainT) = 113 * rD ^ 2 * MainT := by grind
  have hrhs_eq : rD ^ 2 * (113 * (2 * dI * ecI * epsI * sumT2) + 113 * (2 * dI ^ 2 * epsI * sumT2) +
      113 * (2 * aI * dI * ecI * epsI * nI)) + 2 * rD ^ 2 * dI * m113I * epsI * sumT2 =
      2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
      2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI := by grind
  dsimp only [dI, aI, nI, epsI, ecI, m113I, sumT2] at hgoal_eq hmul hMainT_lb h113_assoc hrhs_eq ⊢
  rw [hgoal_eq]; omega

/-! ### Section 6: Exact Scaling Bridge to `Theorem16BAlgebraBridge` & Main Theorems -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 16B(a) (Regular `C5`-Covered Graphs in `F`):**
    For EVERY finite `d`-regular `C5`-covered graph `G ∈ F` with `α(G) ≤ a`,
    we have `100 * n ≤ 623 * a` (`|V(G)| / α(G) ≤ 623/100 = 6.23 < 4 + √5`). -/
theorem erdos1111_theorem16B_regular_c5_covered {n d a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hreg : IsRegular G d) (hC5 : IsC5Covered G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a := by
  apply Classical.byContradiction
  intro hcontra
  have hWgt : 623 * (a : Int) < 100 * (n : Int) := by omega
  have C := thm16B_build_core G hF hreg hC5 ha hWgt
  let nI : Int := (n : Int)
  let aI : Int := (a : Int)
  let dI : Int := (d : Int)
  let epsI : Int := aI - dI
  let eta0 : Int := 7 * aI - nI
  let ecI : Int := 5 * dI + 2 * aI - nI
  let m113I : Int := 153 * aI - 20 * nI
  let sumT2 : Int := sumFinInt (fun v => tI G v)
  have hnI_pos : 0 < nI := by have := C.hn_pos; dsimp only [nI]; omega
  have haI_pos : 0 < aI := by have := C.ha_pos; dsimp only [aI]; omega
  let K : Int := nI * m113I
  let Q : Int := eta0 * K
  let D : Int := aI * Q
  let W : Int := nI * Q
  let s : Int := aI * ecI * K
  let u : Int := 113 * aI * eta0 * sumT2
  let S0 : Int := D * Q
  have hK_pos : 0 < K := Int.mul_pos hnI_pos C.hm113_pos
  have hQ_pos : 0 < Q := Int.mul_pos C.heta0_pos hK_pos
  have hD_pos : 0 < D := Int.mul_pos haI_pos hQ_pos
  have hS0_pos : 0 < S0 := Int.mul_pos hD_pos hQ_pos
  -- Box range bounds for (D, W, s, u)
  have hW0 : 623 * D ≤ 100 * W := by
    have := Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hWgt) (Int.le_of_lt hQ_pos)
    dsimp only [D, W, aI, nI] at *; grind
  have hW1 : 20 * W ≤ 133 * D := by
    have := Int.mul_le_mul_of_nonneg_right C.hWle (Int.le_of_lt hQ_pos)
    dsimp only [D, W, aI, nI] at *; grind
  have hs0 : 0 < s := Int.mul_pos (Int.mul_pos haI_pos C.hec_pos) hK_pos
  have hs1 : s ≤ D := by
    have := Int.mul_le_mul_of_nonneg_left C.hec_le_eta0 (Int.le_of_lt haI_pos)
    have := Int.mul_le_mul_of_nonneg_right this (Int.le_of_lt hK_pos)
    dsimp only [s, D, Q, ecI, eta0, dI, aI, nI] at *; grind
  have hu0 : 0 < u := Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) haI_pos) C.heta0_pos) C.hsumT2_pos
  have hu1 : u ≤ D := by
    have := Int.mul_le_mul_of_nonneg_left C.hsumT2_le (Int.mul_nonneg (Int.le_of_lt haI_pos) (Int.le_of_lt C.heta0_pos))
    dsimp only [u, D, Q, K, sumT2, m113I, aI, nI] at *; grind
  -- Canonical scaling identities
  have hec_sc : ecD D W s = S0 * ecI := by
    unfold ecD; dsimp only [S0, D, W, s, Q, K, eta0, ecI]; grind
  have heps5_sc : eps5D D W s = S0 * (5 * epsI) := by
    unfold eps5D; dsimp only [S0, D, W, s, Q, K, eta0, ecI, epsI]; grind
  have hgam5_sc : gam5D D W s = S0 * (5 * dI) := by
    unfold gam5D; rw [heps5_sc]; dsimp only [S0, D, Q, epsI]; grind
  have hm113_sc : m113D D W = S0 * m113I := by
    unfold m113D; dsimp only [S0, D, W, Q, m113I]; grind
  have hT2_sc : nI * T2_113D D W u = 113 * D * S0 * sumT2 := by
    unfold T2_113D; rw [hm113_sc]; dsimp only [u, D, Q, K, sumT2]; grind
  have hD2_sc : D ^ 2 = aI * S0 := by
    dsimp only [S0, D]; grind
  -- Obtain Sneq and Nna bounds
  have ⟨hSneq_lb, hNna_eq⟩ := reg_Sneq_and_Nna C
  let Sneq : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then cI G x y else 0))
  let Nna : Int := sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then (1 : Int) else 0))
  -- Verify hTriv : Triv16B_int D W s u ≤ 0
  have hTriv : Triv16B_int D W s u ≤ 0 := by
    have hSneq_le_ecN : Sneq ≤ ecI * Nna := by
      dsimp only [Sneq, Nna]; rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro x; rw [← sumFinInt_mul_left]
      apply sumFinInt_le; intro y
      by_cases hna : isNA G x y
      · simp only [hna, ↓reduceIte, Int.mul_one]; exact Int.le_of_lt (C.hneq_c_lt x y hna.1)
      · simp [hna]
    have htriv_g : dI * (nI * dI - sumT2) - ecI * (nI * nI - nI * dI - sumT2) ≤ 0 := by
      change dI * (nI * dI - sumT2) ≤ Sneq at hSneq_lb
      change Nna = nI * nI - nI * dI - sumT2 at hNna_eq
      rw [hNna_eq] at hSneq_le_ecN
      omega
    have hmul_id : nI * Triv16B_int D W s u =
        2825 * D * S0 ^ 2 * (dI * (nI * dI - sumT2) - ecI * (nI * nI - nI * dI - sumT2)) := by
      unfold Triv16B_int
      have h5T2 : nI * (5 * T2_113D D W u) = 565 * D * S0 * sumT2 := by
        have ha : nI * (5 * T2_113D D W u) = 5 * (nI * T2_113D D W u) := by ac_rfl
        rw [ha, hT2_sc]
        have hc : (5 : Int) * 113 = 565 := by decide
        calc 5 * (113 * D * S0 * sumT2) = (5 * 113) * (D * S0 * sumT2) := by ac_rfl
          _ = 565 * (D * S0 * sumT2) := by rw [hc]
          _ = 565 * D * S0 * sumT2 := by ac_rfl
      have h113g : nI * (113 * D * gam5D D W s) = 565 * D * S0 * (nI * dI) := by
        rw [hgam5_sc]
        have hc : (113 : Int) * 5 = 565 := by decide
        calc nI * (113 * D * (S0 * (5 * dI))) = (113 * 5) * (D * S0 * (nI * dI)) := by ac_rfl
          _ = 565 * (D * S0 * (nI * dI)) := by rw [hc]
          _ = 565 * D * S0 * (nI * dI) := by ac_rfl
      have h1 : nI * (113 * D * gam5D D W s - 5 * T2_113D D W u) = 565 * D * S0 * (nI * dI - sumT2) := by
        rw [Int.mul_sub, h113g, h5T2, ← Int.mul_sub]
      have h2 : nI * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u) =
          565 * D * S0 * (nI * nI - nI * dI - sumT2) := by
        have hD2W : nI * (565 * D ^ 2 * W) = 565 * D * S0 * (nI * nI) := by
          have hDW : D ^ 2 * W = nI * D * S0 := by
            have hD2 : D ^ 2 = D * D := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
            dsimp only [S0, W]; rw [hD2]; ac_rfl
          calc nI * (565 * D ^ 2 * W) = 565 * nI * (D ^ 2 * W) := by ac_rfl
            _ = 565 * nI * (nI * D * S0) := by rw [hDW]
            _ = 565 * D * S0 * (nI * nI) := by ac_rfl
        rw [Int.mul_sub, Int.mul_sub, hD2W, h113g, h5T2, ← Int.mul_sub, ← Int.mul_sub]
      have ha1 : nI * (gam5D D W s * (113 * D * gam5D D W s - 5 * T2_113D D W u)) =
          gam5D D W s * (nI * (113 * D * gam5D D W s - 5 * T2_113D D W u)) := by ac_rfl
      have ha2 : nI * (5 * ecD D W s * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u)) =
          5 * ecD D W s * (nI * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u)) := by ac_rfl
      rw [Int.mul_sub, ha1, h1, ha2, h2, hgam5_sc, hec_sc]
      have hS02 : S0 ^ 2 = S0 * S0 := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have hc : (5 : Int) * 565 = 2825 := by decide
      have ht1 : S0 * (5 * dI) * (565 * D * S0 * (nI * dI - sumT2)) =
          2825 * D * S0 ^ 2 * (dI * (nI * dI - sumT2)) := by
        rw [hS02]
        calc S0 * (5 * dI) * (565 * D * S0 * (nI * dI - sumT2))
            = (5 * 565) * (D * (S0 * S0) * (dI * (nI * dI - sumT2))) := by ac_rfl
          _ = 2825 * (D * (S0 * S0) * (dI * (nI * dI - sumT2))) := by rw [hc]
          _ = 2825 * D * (S0 * S0) * (dI * (nI * dI - sumT2)) := by ac_rfl
      have ht2 : 5 * (S0 * ecI) * (565 * D * S0 * (nI * nI - nI * dI - sumT2)) =
          2825 * D * S0 ^ 2 * (ecI * (nI * nI - nI * dI - sumT2)) := by
        rw [hS02]
        calc 5 * (S0 * ecI) * (565 * D * S0 * (nI * nI - nI * dI - sumT2))
            = (5 * 565) * (D * (S0 * S0) * (ecI * (nI * nI - nI * dI - sumT2))) := by ac_rfl
          _ = 2825 * (D * (S0 * S0) * (ecI * (nI * nI - nI * dI - sumT2))) := by rw [hc]
          _ = 2825 * D * (S0 * S0) * (ecI * (nI * nI - nI * dI - sumT2)) := by ac_rfl
      rw [ht1, ht2, ← Int.mul_sub]
    have hpos_f : 0 < 2825 * D * S0 ^ 2 := Int.mul_pos (Int.mul_pos (by decide) hD_pos) (Int.mul_pos hS0_pos hS0_pos |> fun h => by rw [Int.pow_succ, Int.pow_one]; exact h)
    have hle0 : nI * Triv16B_int D W s u ≤ 0 := by
      rw [hmul_id]; exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hpos_f) htriv_g
    exact rLe_of_pos_mul hnI_pos (by rw [Int.mul_zero]; exact hle0)
  -- Verify hGraphAC for arbitrary supporting (aN, aD, rN, rD, A_sc, C_sc, K_sc)
  have hGraphAC : ∀ (aN aD rN rD A_sc C_sc K_sc : Int),
      0 ≤ aN → aN ≤ aD → 0 < aD → 0 < rN → 2 * rN < rD → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN aD rN rD D W s c) →
      Main16B_AC_int aN aD rN rD D W s u A_sc C_sc K_sc ≤ 0 := by
    intro aN aD rN rD A_sc C_sc K_sc haN0 haN1 _haD hrN hr2 hK_pos hA_pos hSupp
    -- Pointwise scaling of H16B_pw at c = S0 * cI (factored term-by-term so `grind` runs in ms!)
    have hB2_sc : B2_5D D W s = 5 * S0 * (3 * aI - 4 * epsI + ecI) := by
      unfold B2_5D; rw [hD2_sc, heps5_sc, hec_sc]; grind
    have hB1_sc : B1_565D aN aD D W s =
        5 * S0 ^ 2 * (113 * (aD - aN) * ecI * (aI + 2 * epsI) + aN * (113 * aI * ecI + 2 * m113I * epsI)) := by
      unfold B1_565D; rw [hD2_sc, heps5_sc, hec_sc, hm113_sc]; grind
    have hHlo2_sc : Hlo_2 aN aD rN rD D W s =
        5 * S0 * (113 * aD * rD ^ 2 * (3 * aI - 4 * epsI + ecI) -
                  113 * (aD - aN) * (2 * rD ^ 2 * dI + 8 * rD * rN * ecI)) := by
      unfold Hlo_2; rw [hB2_sc, hgam5_sc, hec_sc]; grind
    have hHlo1_sc : Hlo_1 aN aD rN rD D W s =
        5 * S0 ^ 2 * (-(rD ^ 2 * (113 * (aD - aN) * ecI * (aI + 2 * epsI) + aN * (113 * aI * ecI + 2 * m113I * epsI))) +
                      113 * (aD - aN) * (8 * rD * rN * ecI * dI + 4 * rN ^ 2 * ecI ^ 2)) := by
      unfold Hlo_1; rw [hB1_sc, hgam5_sc, hec_sc]; grind
    have hHlo0_sc : Hlo_0 aN aD rN D W s =
        5 * S0 ^ 3 * (-452 * (aD - aN) * dI * rN ^ 2 * ecI ^ 2) := by
      unfold Hlo_0; rw [hgam5_sc, hec_sc]; grind
    have hHhi2_sc : Hhi_2 aN aD rD D W s =
        5 * S0 * (113 * aD * rD ^ 2 * (3 * aI - 4 * epsI + ecI) - 2 * aN * rD ^ 2 * m113I) := by
      unfold Hhi_2; rw [hB2_sc, hm113_sc]; grind
    have hHhi1_sc : Hhi_1 aN aD rN rD D W s =
        5 * S0 ^ 2 * (-(rD ^ 2 * (113 * (aD - aN) * ecI * (aI + 2 * epsI) + aN * (113 * aI * ecI + 2 * m113I * epsI))) -
                      452 * (aD - aN) * rN ^ 2 * ecI ^ 2 + 4 * aN * rD * rN * m113I * ecI) := by
      unfold Hhi_1; rw [hB1_sc, hec_sc, hm113_sc]; grind
    have hHhi0_sc : Hhi_0 aN aD rN D W s =
        5 * S0 ^ 3 * (452 * (aD - aN) * dI * rN ^ 2 * ecI ^ 2) := by
      unfold Hhi_0; rw [hgam5_sc, hec_sc]; grind
    have hH_sc : ∀ c0 : Int,
        H16B_pw aN aD rN rD D W s (S0 * c0) =
        5 * S0 ^ 3 * (
          113 * (aD - aN) * (rD ^ 2 * (-3 * c0 ^ 3 + (3 * aI - 4 * epsI + ecI) * c0 ^ 2 - ecI * (aI + 2 * epsI) * c0) +
                             2 * (dI - c0) * phi2 rN rD ecI c0) +
          aN * (let base := 113 * (-3 * c0 ^ 3 + (3 * aI - 4 * epsI + ecI) * c0 ^ 2 - ecI * aI * c0) - 2 * m113I * epsI * c0
                if rD * c0 ≤ 2 * rN * ecI then rD ^ 2 * base
                else rD ^ 2 * base - 2 * rD * m113I * c0 * (rD * c0 - 2 * rN * ecI))) := by
      intro c0
      unfold H16B_pw phi2
      have hcond : (rD * (S0 * c0) ≤ 2 * rN * ecD D W s) ↔ (rD * c0 ≤ 2 * rN * ecI) := by
        rw [hec_sc]; constructor
        · intro h; exact rLe_of_pos_mul hS0_pos (by grind)
        · intro h; have := Int.mul_le_mul_of_nonneg_left h (Int.le_of_lt hS0_pos); grind
      have hcub_sc : ∀ (k3 k2 k1 k0 : Int),
          evalCubicI (5 * k3) (5 * S0 * k2) (5 * S0 ^ 2 * k1) (5 * S0 ^ 3 * k0) (S0 * c0) =
          5 * S0 ^ 3 * (((k3 * c0 + k2) * c0 + k1) * c0 + k0) := by
        intro k3 k2 k1 k0; unfold evalCubicI; grind
      by_cases hle : rD * c0 ≤ 2 * rN * ecI
      · have hle' := hcond.mpr hle
        simp only [hle, hle', ↓reduceIte]
        unfold H16B_lo
        rw [hHlo2_sc, hHlo1_sc, hHlo0_sc, show Hlo_3 aN aD rD = 5 * (-113 * (aD + 2 * aN) * rD ^ 2) by unfold Hlo_3; grind, hcub_sc]
        congr 1; grind
      · have hle' : ¬ (rD * (S0 * c0) ≤ 2 * rN * ecD D W s) := fun g => hle (hcond.mp g)
        simp only [hle, hle', ↓reduceIte]
        unfold H16B_hi
        rw [hHhi2_sc, hHhi1_sc, hHhi0_sc, show Hhi_3 aD rD = 5 * (-339 * aD * rD ^ 2) by unfold Hhi_3; grind, hcub_sc]
        congr 1; grind
    -- Sum hSupp at c = S0 * cI G x y over all isNA G x y
    have hSum_supp : A_sc * S0 * Sneq - C_sc * Nna ≤
        5 * S0 ^ 3 * K_sc * (
          113 * (aD - aN) * sumFinInt (fun x => sumFinInt (fun y =>
            if isNA G x y then
              let c := cI G x y
              rD ^ 2 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c) +
              2 * (dI - c) * phi2 rN rD ecI c
            else 0)) +
          aN * sumFinInt (fun x => sumFinInt (fun y =>
            if isNA G x y then
              let c := cI G x y
              let base := 113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
              if rD * c ≤ 2 * rN * ecI then rD ^ 2 * base
              else rD ^ 2 * base - 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
            else 0))) := by
      have hpt : ∀ x y,
          (if isNA G x y then A_sc * (S0 * cI G x y) - C_sc else 0) ≤
          (if isNA G x y then K_sc * H16B_pw aN aD rN rD D W s (S0 * cI G x y) else 0) := by
        intro x y
        by_cases hna : isNA G x y
        · simp only [hna, ↓reduceIte]
          have hc0 := Int.mul_nonneg (Int.le_of_lt hS0_pos) (cI_nonneg G x y)
          have hc1 : S0 * cI G x y ≤ ecD D W s := by
            rw [hec_sc]; exact Int.mul_le_mul_of_nonneg_left (Int.le_of_lt (C.hneq_c_lt x y hna.1)) (Int.le_of_lt hS0_pos)
          exact hSupp (S0 * cI G x y) hc0 hc1
        · simp [hna]
      have hsum := sumFinInt_le fun x => sumFinInt_le fun y => hpt x y
      have hL : sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then A_sc * (S0 * cI G x y) - C_sc else 0)) =
          A_sc * S0 * Sneq - C_sc * Nna := by
        dsimp only [Sneq, Nna]
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
        apply sumFinInt_congr; intro x
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_sub]
        apply sumFinInt_congr; intro y
        by_cases h : isNA G x y <;> simp [h]; grind
      have hR : sumFinInt (fun x => sumFinInt (fun y => if isNA G x y then K_sc * H16B_pw aN aD rN rD D W s (S0 * cI G x y) else 0)) =
          5 * S0 ^ 3 * K_sc * (
            113 * (aD - aN) * sumFinInt (fun x => sumFinInt (fun y =>
              if isNA G x y then
                let c := cI G x y
                rD ^ 2 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * (aI + 2 * epsI) * c) +
                2 * (dI - c) * phi2 rN rD ecI c
              else 0)) +
            aN * sumFinInt (fun x => sumFinInt (fun y =>
              if isNA G x y then
                let c := cI G x y
                let base := 113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
                if rD * c ≤ 2 * rN * ecI then rD ^ 2 * base
                else rD ^ 2 * base - 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
              else 0))) := by
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro x
        rw [← sumFinInt_mul_left, ← sumFinInt_mul_left, ← sumFinInt_add, ← sumFinInt_mul_left]
        apply sumFinInt_congr; intro y
        by_cases h : isNA G x y
        · simp only [h, ↓reduceIte]; rw [hH_sc (cI G x y)]; grind
        · simp [h]
      omega
    -- Apply Lemma 16.5 (F5-PhiT) and Lemma 16.6 (F5-IE)
    have hPhi := lemma16_5_F5_PhiT C hrN hr2
    have hIE := lemma16_6_F5_IE C hrN hr2
    have hPhi_m := Int.mul_le_mul_of_nonneg_left hPhi (show 0 ≤ 113 * (aD - aN) by omega)
    have hIE_m := Int.mul_le_mul_of_nonneg_left hIE haN0
    have hS03_pos : 0 < 5 * S0 ^ 3 * K_sc := by
      have h1 : 0 < S0 ^ 3 := by rw [Int.pow_succ, Int.pow_succ, Int.pow_one]; exact Int.mul_pos (Int.mul_pos hS0_pos hS0_pos) hS0_pos
      exact Int.mul_pos (Int.mul_pos (by decide) h1) hK_pos
    have hAC_comb : A_sc * S0 * (dI * (nI * dI - sumT2)) - C_sc * (nI * nI - nI * dI - sumT2) ≤
        5 * S0 ^ 3 * K_sc * (
          113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2) +
          aN * (2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
                2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI -
                2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2)) := by
      have hS_mon : A_sc * S0 * (dI * (nI * dI - sumT2)) ≤ A_sc * S0 * Sneq :=
        Int.mul_le_mul_of_nonneg_left hSneq_lb (Int.mul_nonneg (Int.le_of_lt hA_pos) (Int.le_of_lt hS0_pos))
      have hIE' : sumFinInt (fun x => sumFinInt (fun y =>
          if isNA G x y then
            let c := cI G x y
            let base := 113 * (-3 * c ^ 3 + (3 * aI - 4 * epsI + ecI) * c ^ 2 - ecI * aI * c) - 2 * m113I * epsI * c
            if rD * c ≤ 2 * rN * ecI then rD ^ 2 * base
            else rD ^ 2 * base - 2 * rD * m113I * c * (rD * c - 2 * rN * ecI)
          else 0)) ≤
          2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
          2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI -
          2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2 := by
        dsimp only [dI, aI, nI, epsI, ecI, m113I, sumT2] at hIE ⊢; omega
      have hIE_m' := Int.mul_le_mul_of_nonneg_left hIE' haN0
      have hComb_rhs := Int.mul_le_mul_of_nonneg_left (Int.add_le_add hPhi_m hIE_m') (Int.le_of_lt hS03_pos)
      dsimp only [dI, aI, nI, epsI, ecI, m113I, sumT2, Sneq, Nna] at hS_mon hNna_eq hSum_supp hComb_rhs ⊢
      rw [hNna_eq] at hSum_supp
      omega
    -- Exact identity: nI * Main16B_AC_int = 2825 * D * S0 * (LHS - RHS) ≤ 0!
    have hMain_id : nI * Main16B_AC_int aN aD rN rD D W s u A_sc C_sc K_sc =
        2825 * D * S0 * (
          (A_sc * S0 * (dI * (nI * dI - sumT2)) - C_sc * (nI * nI - nI * dI - sumT2)) -
          5 * S0 ^ 3 * K_sc * (
            113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2) +
            aN * (2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
                  2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI -
                  2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2))) := by
      unfold Main16B_AC_int
      have hpow4 : ∀ x : Int, x ^ 4 = x * x * x * x := fun x => by
        simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
      have h5T2 : nI * (5 * T2_113D D W u) = 565 * D * S0 * sumT2 := by
        have ha : nI * (5 * T2_113D D W u) = 5 * (nI * T2_113D D W u) := by ac_rfl
        rw [ha, hT2_sc]
        have hc : (5 : Int) * 113 = 565 := by decide
        calc 5 * (113 * D * S0 * sumT2) = (5 * 113) * (D * S0 * sumT2) := by ac_rfl
          _ = 565 * (D * S0 * sumT2) := by rw [hc]
          _ = 565 * D * S0 * sumT2 := by ac_rfl
      have h113g : nI * (113 * D * gam5D D W s) = 565 * D * S0 * (nI * dI) := by
        rw [hgam5_sc]
        have hc : (113 : Int) * 5 = 565 := by decide
        calc nI * (113 * D * (S0 * (5 * dI))) = (113 * 5) * (D * S0 * (nI * dI)) := by ac_rfl
          _ = 565 * (D * S0 * (nI * dI)) := by rw [hc]
          _ = 565 * D * S0 * (nI * dI) := by ac_rfl
      have h1 : nI * (113 * D * gam5D D W s - 5 * T2_113D D W u) = 565 * D * S0 * (nI * dI - sumT2) := by
        rw [Int.mul_sub, h113g, h5T2, ← Int.mul_sub]
      have h2 : nI * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u) =
          565 * D * S0 * (nI * nI - nI * dI - sumT2) := by
        have hD2W : nI * (565 * D ^ 2 * W) = 565 * D * S0 * (nI * nI) := by
          have hDW : D ^ 2 * W = nI * D * S0 := by
            have hD2 : D ^ 2 = D * D := by simp only [Int.pow_succ, Int.pow_zero, Int.one_mul]
            dsimp only [S0, W]; rw [hD2]; ac_rfl
          calc nI * (565 * D ^ 2 * W) = 565 * nI * (D ^ 2 * W) := by ac_rfl
            _ = 565 * nI * (nI * D * S0) := by rw [hDW]
            _ = 565 * D * S0 * (nI * nI) := by ac_rfl
        rw [Int.mul_sub, Int.mul_sub, hD2W, h113g, h5T2, ← Int.mul_sub, ← Int.mul_sub]
      have hD3 : D ^ 3 = aI * D * S0 := by
        rw [Int.pow_succ, hD2_sc]; ac_rfl
      -- Expand nI * (A_term - C_term + K_term)
      have hpart1 : nI * (A_sc * (gam5D D W s * (113 * D * gam5D D W s - 5 * T2_113D D W u))) =
          2825 * D * S0 * (A_sc * S0 * (dI * (nI * dI - sumT2))) := by
        have hassoc : nI * (A_sc * (gam5D D W s * (113 * D * gam5D D W s - 5 * T2_113D D W u))) =
            A_sc * gam5D D W s * (nI * (113 * D * gam5D D W s - 5 * T2_113D D W u)) := by ac_rfl
        rw [hassoc, h1, hgam5_sc]
        have hc : (5 : Int) * 565 = 2825 := by decide
        calc A_sc * (S0 * (5 * dI)) * (565 * D * S0 * (nI * dI - sumT2))
            = (5 * 565) * (D * S0 * (A_sc * S0 * (dI * (nI * dI - sumT2)))) := by ac_rfl
          _ = 2825 * (D * S0 * (A_sc * S0 * (dI * (nI * dI - sumT2)))) := by rw [hc]
          _ = 2825 * D * S0 * (A_sc * S0 * (dI * (nI * dI - sumT2))) := by ac_rfl
      have hpart2 : nI * (5 * C_sc * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u)) =
          2825 * D * S0 * (C_sc * (nI * nI - nI * dI - sumT2)) := by
        have hassoc : nI * (5 * C_sc * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u)) =
            5 * C_sc * (nI * (565 * D ^ 2 * W - 113 * D * gam5D D W s - 5 * T2_113D D W u)) := by ac_rfl
        rw [hassoc, h2]
        have hc : (5 : Int) * 565 = 2825 := by decide
        calc 5 * C_sc * (565 * D * S0 * (nI * nI - nI * dI - sumT2))
            = (5 * 565) * (D * S0 * (C_sc * (nI * nI - nI * dI - sumT2))) := by ac_rfl
          _ = 2825 * (D * S0 * (C_sc * (nI * nI - nI * dI - sumT2))) := by rw [hc]
          _ = 2825 * D * S0 * (C_sc * (nI * nI - nI * dI - sumT2)) := by ac_rfl
      have hpart3 : nI * (K_sc * (
          2 * aN * rD * (rD * gam5D D W s - 10 * rN * ecD D W s) * gam5D D W s *
            (113 * gam5D D W s - 5 * m113D D W) * T2_113D D W u
          - 1130 * (aD - aN) * rD ^ 2 * gam5D D W s * ecD D W s * eps5D D W s * T2_113D D W u
          - 2 * aN * rD ^ 2 * (gam5D D W s * (565 * ecD D W s + 5 * m113D D W + 113 * gam5D D W s) *
              eps5D D W s * T2_113D D W u
              + 63845 * D ^ 3 * gam5D D W s * ecD D W s * eps5D D W s))) =
          -(2825 * D * S0 * (5 * S0 ^ 3 * K_sc * (
            113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2) +
            aN * (2 * rD ^ 2 * dI * (113 * ecI + m113I + 113 * dI) * epsI * sumT2 +
                  2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI -
                  2 * rD * (rD * dI - 2 * rN * ecI) * dI * (113 * dI - m113I) * sumT2)))) := by
        let X1 : Int := rD * dI - 2 * rN * ecI
        let X2 : Int := 113 * dI - m113I
        let Y3 : Int := 113 * ecI + m113I + 113 * dI
        have ht1 : nI * (2 * aN * rD * (rD * gam5D D W s - 10 * rN * ecD D W s) * gam5D D W s *
            (113 * gam5D D W s - 5 * m113D D W) * T2_113D D W u) =
            14125 * D * S0 ^ 4 * (aN * (2 * rD * X1 * dI * X2 * sumT2)) := by
          have ha1 : nI * (2 * aN * rD * (rD * gam5D D W s - 10 * rN * ecD D W s) * gam5D D W s *
              (113 * gam5D D W s - 5 * m113D D W) * T2_113D D W u) =
              2 * aN * rD * (rD * gam5D D W s - 10 * rN * ecD D W s) * gam5D D W s *
              (113 * gam5D D W s - 5 * m113D D W) * (nI * T2_113D D W u) := by ac_rfl
          have hf1 : rD * (S0 * (5 * dI)) - 10 * rN * (S0 * ecI) = 5 * S0 * X1 := by dsimp only [X1]; grind
          have hf2 : 113 * (S0 * (5 * dI)) - 5 * (S0 * m113I) = 5 * S0 * X2 := by dsimp only [X2]; grind
          rw [ha1, hgam5_sc, hec_sc, hm113_sc, hT2_sc, hf1, hf2, hpow4]
          have hc : (2 : Int) * 5 * 5 * 5 * 113 = 14125 * 2 := by decide
          calc 2 * aN * rD * (5 * S0 * X1) * (S0 * (5 * dI)) * (5 * S0 * X2) * (113 * D * S0 * sumT2)
              = (2 * 5 * 5 * 5 * 113) * (aN * rD * X1 * dI * X2 * D * sumT2 * (S0 * S0 * S0 * S0)) := by ac_rfl
            _ = (14125 * 2) * (aN * rD * X1 * dI * X2 * D * sumT2 * (S0 * S0 * S0 * S0)) := by rw [hc]
            _ = 14125 * D * (S0 * S0 * S0 * S0) * (aN * (2 * rD * X1 * dI * X2 * sumT2)) := by ac_rfl
        have ht2 : nI * (1130 * (aD - aN) * rD ^ 2 * gam5D D W s * ecD D W s * eps5D D W s * T2_113D D W u) =
            14125 * D * S0 ^ 4 * (113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2)) := by
          have ha2 : nI * (1130 * (aD - aN) * rD ^ 2 * gam5D D W s * ecD D W s * eps5D D W s * T2_113D D W u) =
              1130 * (aD - aN) * rD ^ 2 * gam5D D W s * ecD D W s * eps5D D W s * (nI * T2_113D D W u) := by ac_rfl
          rw [ha2, hgam5_sc, hec_sc, heps5_sc, hT2_sc, hpow4]
          have hc : (1130 : Int) * 5 * 5 * 113 = 14125 * 113 * 2 := by decide
          calc 1130 * (aD - aN) * rD ^ 2 * (S0 * (5 * dI)) * (S0 * ecI) * (S0 * (5 * epsI)) * (113 * D * S0 * sumT2)
              = (1130 * 5 * 5 * 113) * ((aD - aN) * rD ^ 2 * dI * ecI * epsI * D * sumT2 * (S0 * S0 * S0 * S0)) := by ac_rfl
            _ = (14125 * 113 * 2) * ((aD - aN) * rD ^ 2 * dI * ecI * epsI * D * sumT2 * (S0 * S0 * S0 * S0)) := by rw [hc]
            _ = 14125 * D * (S0 * S0 * S0 * S0) * (113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2)) := by ac_rfl
        have ht3 : nI * (2 * aN * rD ^ 2 * (gam5D D W s * (565 * ecD D W s + 5 * m113D D W + 113 * gam5D D W s) *
              eps5D D W s * T2_113D D W u
              + 63845 * D ^ 3 * gam5D D W s * ecD D W s * eps5D D W s)) =
            14125 * D * S0 ^ 4 * (aN * (2 * rD ^ 2 * dI * Y3 * epsI * sumT2 +
                                         2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI)) := by
          have hpull : ∀ (p q x y : Int), p * (q * (x + y)) = q * (p * x) + q * (p * y) := by
            intro p q x y; rw [Int.mul_add, Int.mul_add]; congr 1 <;> ac_rfl
          rw [hpull]
          have ha3a : nI * (gam5D D W s * (565 * ecD D W s + 5 * m113D D W + 113 * gam5D D W s) *
              eps5D D W s * T2_113D D W u) =
              gam5D D W s * (565 * ecD D W s + 5 * m113D D W + 113 * gam5D D W s) *
              eps5D D W s * (nI * T2_113D D W u) := by ac_rfl
          have hf3 : 565 * (S0 * ecI) + 5 * (S0 * m113I) + 113 * (S0 * (5 * dI)) = 5 * S0 * Y3 := by
            dsimp only [Y3]; grind
          have ht3a : 2 * aN * rD ^ 2 * (nI * (gam5D D W s * (565 * ecD D W s + 5 * m113D D W + 113 * gam5D D W s) *
              eps5D D W s * T2_113D D W u)) =
              14125 * D * S0 ^ 4 * (aN * (2 * rD ^ 2 * dI * Y3 * epsI * sumT2)) := by
            rw [ha3a, hgam5_sc, hec_sc, hm113_sc, heps5_sc, hT2_sc, hf3, hpow4]
            have hc : (2 : Int) * 5 * 5 * 5 * 113 = 14125 * 2 := by decide
            calc 2 * aN * rD ^ 2 * ((S0 * (5 * dI)) * (5 * S0 * Y3) * (S0 * (5 * epsI)) * (113 * D * S0 * sumT2))
                = (2 * 5 * 5 * 5 * 113) * (aN * rD ^ 2 * dI * Y3 * epsI * D * sumT2 * (S0 * S0 * S0 * S0)) := by ac_rfl
              _ = (14125 * 2) * (aN * rD ^ 2 * dI * Y3 * epsI * D * sumT2 * (S0 * S0 * S0 * S0)) := by rw [hc]
              _ = 14125 * D * (S0 * S0 * S0 * S0) * (aN * (2 * rD ^ 2 * dI * Y3 * epsI * sumT2)) := by ac_rfl
          have ht3b : 2 * aN * rD ^ 2 * (nI * (63845 * D ^ 3 * gam5D D W s * ecD D W s * eps5D D W s)) =
              14125 * D * S0 ^ 4 * (aN * (2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI)) := by
            rw [hD3, hgam5_sc, hec_sc, heps5_sc, hpow4]
            have hc : (2 : Int) * 63845 * 5 * 5 = 14125 * 2 * 113 := by decide
            calc 2 * aN * rD ^ 2 * (nI * (63845 * (aI * D * S0) * (S0 * (5 * dI)) * (S0 * ecI) * (S0 * (5 * epsI))))
                = (2 * 63845 * 5 * 5) * (aN * rD ^ 2 * aI * dI * ecI * D * epsI * nI * (S0 * S0 * S0 * S0)) := by ac_rfl
              _ = (14125 * 2 * 113) * (aN * rD ^ 2 * aI * dI * ecI * D * epsI * nI * (S0 * S0 * S0 * S0)) := by rw [hc]
              _ = 14125 * D * (S0 * S0 * S0 * S0) * (aN * (2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI)) := by ac_rfl
          rw [ht3a, ht3b, ← Int.mul_add, ← Int.mul_add]
        have hmulK : ∀ (p q t1 t2 t3 : Int), p * (q * (t1 - t2 - t3)) = q * (p * t1 - p * t2 - p * t3) := by
          intro p q t1 t2 t3; grind
        rw [hmulK, ht1, ht2, ht3]
        have hcombK : ∀ (d_v s_v k_v a_v b_v c_v : Int),
            k_v * (14125 * d_v * s_v ^ 4 * a_v - 14125 * d_v * s_v ^ 4 * b_v - 14125 * d_v * s_v ^ 4 * c_v) =
            -(2825 * d_v * s_v * (5 * s_v ^ 3 * k_v * (b_v + (c_v - a_v)))) := by
          intro d_v s_v k_v a_v b_v c_v; grind
        have hfin3 := hcombK D S0 K_sc
          (aN * (2 * rD * X1 * dI * X2 * sumT2))
          (113 * (aD - aN) * (2 * rD ^ 2 * dI * ecI * epsI * sumT2))
          (aN * (2 * rD ^ 2 * dI * Y3 * epsI * sumT2 + 2 * rD ^ 2 * 113 * aI * dI * ecI * epsI * nI))
        rw [hfin3]
        congr 3; rw [← Int.mul_sub]
      have hdist : ∀ (p x y z : Int), p * (x - y + z) = p * x - p * y + p * z := by
        intro p x y z; grind
      rw [hdist, hpart1, hpart2, hpart3]
      have hcombAll : ∀ (f x y z : Int), f * x - f * y + -(f * z) = f * (x - y - z) := by
        intro f x y z; grind
      exact hcombAll (2825 * D * S0) _ _ _
    have h2825_pos : 0 < 2825 * D * S0 := Int.mul_pos (Int.mul_pos (by decide) hD_pos) hS0_pos
    have hle0 : nI * Main16B_AC_int aN aD rN rD D W s u A_sc C_sc K_sc ≤ 0 := by
      rw [hMain_id]
      exact Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt h2825_pos) (by omega)
    exact rLe_of_pos_mul hnI_pos (by rw [Int.mul_zero]; exact hle0)
  exact thm16B_contradiction_of_graph_ineqs hD_pos hW0 hW1 hs0 hs1 hu0 hu1 hTriv hGraphAC

/-! ### Section 7: Vertex-Transitive Theorem 16B(b) & Full Weighted Fractional Bound -/

/-- A vertex-transitive graph is regular. -/
private theorem isRegular_of_vt {n : Nat} (G : Graph (Fin n)) (hn : 0 < n)
    (hVT : IsVertexTransitive G) :
    IsRegular G (cardProp (fun u => G.Adj ⟨0, hn⟩ u)) := by
  intro v
  obtain ⟨φ, hφ0⟩ := hVT ⟨0, hn⟩ v
  have h1 : (cardProp (fun u => G.Adj v u) : Int) = (cardProp (fun u => G.Adj ⟨0, hn⟩ u) : Int) := by
    rw [cardProp_toInt_eq_wtSet, cardProp_toInt_eq_wtSet]
    unfold wtSet wOne
    have hbij := sumFinInt_bijection φ.toFun φ.invFun φ.left_inv φ.right_inv
      (fun u => if G.Adj v u then (1 : Int) else 0)
    rw [← hbij]; apply sumFinInt_congr; intro u
    rw [← hφ0]
    by_cases h : G.Adj ⟨0, hn⟩ u
    · simp [h, (φ.map_adj ⟨0, hn⟩ u).mpr h]
    · have h' : ¬ G.Adj (φ.toFun ⟨0, hn⟩) (φ.toFun u) := fun g => h ((φ.map_adj ⟨0, hn⟩ u).mp g)
      simp [h, h']
  omega

/-- **Theorem 16B(b) (Vertex-Transitive Unweighted Bound `|V(G)| / α(G) ≤ 623/100`):**
    For EVERY finite vertex-transitive graph `G ∈ F` with `α(G) ≤ a`,
    `100 * n ≤ 623 * a` (handles both `C5`-free via 4-colorability and `C5`-covered via 16B(a)). -/
theorem erdos1111_theorem16B_vertex_transitive {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (ha : AlphaLe G a) :
    100 * n ≤ 623 * a := by
  by_cases hn0 : n = 0
  · subst hn0; omega
  · have hn : 0 < n := by omega
    by_cases hhasC5 : ∃ c : Fin 5 → Fin n, IsC5 G c
    · obtain ⟨c, hc⟩ := hhasC5
      have hC5 : IsC5Covered G := by
        intro v
        obtain ⟨φ, hφ⟩ := hVT (c 0) v
        refine ⟨fun i => φ.toFun (c i), fun i => (φ.map_adj _ _).mpr (hc i), ⟨0, hφ.symm⟩⟩
      exact erdos1111_theorem16B_regular_c5_covered G hF (isRegular_of_vt G hn hVT) hC5 ha
    · -- No C5 in G => G is 4-colorable via OddGirthFourColor, so n ≤ 4 * a!
      have hcol4 : ColorableOn G (fun _ : Fin n => True) 4 :=
        inClassF_noC5_subset_four_colorable G hF (fun _ => True) (fun c hc _ => hhasC5 ⟨c, hc⟩)
      have hInd : ∀ I : Fin n → Prop, (∀ v, I v → True) → (∀ u v, I u → I v → ¬ G.Adj u v) →
          wtSet wOne I ≤ (a : Int) := by
        intro I _ hI
        have hle := ha (fun v => decide (I v))
          (fun u v hu hv => hI u v (of_decide_eq_true hu) (of_decide_eq_true hv))
        dsimp only at hle
        have heq : wtSet wOne I = (sumFinNat (fun v => if decide (I v) then 1 else 0) : Int) := by
          unfold wtSet wOne; rw [sumFinNat_toInt]; apply sumFinInt_congr; intro v
          by_cases h : I v <;> simp [h]
        rw [heq]; omega
      have h4 := wtSet_le_of_colorableOn (w := wOne) wOne_nonneg hcol4 hInd
      have hT : wtSet wOne (fun _ : Fin n => True) = (n : Int) := by
        unfold wtSet wOne; simpa using sumFinInt_one (n := n)
      rw [hT] at h4
      omega

/-! ### Finite Automorphism-Group Orbit-Stabilizer Averaging (`χ_f(G) = |V(G)| / α(G)` for VT Graphs) -/

/-- All functions `Fin m → Fin n` as a duplicate-free list. -/
private def allFuns : (m n : Nat) → List (Fin m → Fin n)
  | 0, _ => [fun i => Fin.elim0 i]
  | m + 1, n =>
    (List.finRange n).flatMap fun y =>
      (allFuns m n).map fun f => Fin.cases y f

private theorem mem_allFuns : ∀ (m n : Nat) (f : Fin m → Fin n), f ∈ allFuns m n
  | 0, _, f => by
    have heq : f = fun i => Fin.elim0 i := funext fun i => Fin.elim0 i
    rw [heq]; simp [allFuns]
  | m + 1, n, f => by
    simp only [allFuns, List.mem_flatMap, List.mem_map]
    refine ⟨f 0, List.mem_finRange _, fun i => f i.succ, mem_allFuns m n _, ?_⟩
    funext i
    cases i using Fin.cases <;> rfl

private theorem nodup_map {α β : Type} {f : α → β} (hinj : ∀ x y, f x = f y → x = y) :
    ∀ {l : List α}, l.Nodup → (l.map f).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, h => by
    simp only [List.map_cons, List.Nodup, List.pairwise_cons] at h ⊢
    refine ⟨fun b hb => ?_, nodup_map hinj h.2⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    intro heq
    exact h.1 x hx (hinj a x heq)

private theorem nodup_filter {α : Type} (p : α → Bool) :
    ∀ {l : List α}, l.Nodup → (l.filter p).Nodup
  | [], _ => List.Pairwise.nil
  | a :: tl, h => by
    simp only [List.Nodup, List.pairwise_cons] at h
    simp only [List.filter_cons]
    cases p a
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact nodup_filter p h.2
    · simp only [↓reduceIte, List.Nodup, List.pairwise_cons]
      exact ⟨fun b hb => h.1 b (List.mem_filter.mp hb).1, nodup_filter p h.2⟩

private theorem nodup_append {α : Type} :
    ∀ {l1 l2 : List α}, l1.Nodup → l2.Nodup → (∀ x ∈ l1, x ∉ l2) → (l1 ++ l2).Nodup
  | [], _, _, h2, _ => h2
  | a :: tl, l2, h1, h2, hdisj => by
    simp only [List.cons_append, List.Nodup, List.pairwise_cons] at h1 ⊢
    refine ⟨fun b hb => ?_, nodup_append h1.2 h2 (fun x hx => hdisj x (List.mem_cons_of_mem _ hx))⟩
    rcases List.mem_append.mp hb with hbtl | hbl2
    · exact h1.1 b hbtl
    · intro heq; subst heq; exact hdisj a (List.mem_cons_self ..) hbl2

private theorem nodup_flatMap {α β : Type} {f : α → List β} :
    ∀ {l : List α}, l.Nodup → (∀ a ∈ l, (f a).Nodup) →
    (∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) → (l.flatMap f).Nodup
  | [], _, _, _ => List.Pairwise.nil
  | a :: tl, hl, hf, hdisj => by
    simp only [List.flatMap_cons]
    simp only [List.Nodup, List.pairwise_cons] at hl
    refine nodup_append (hf a (List.mem_cons_self ..))
      (nodup_flatMap hl.2 (fun b hb => hf b (List.mem_cons_of_mem _ hb))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy) hne))
      (fun x hx hmem => ?_)
    obtain ⟨b, hb, hxb⟩ := List.mem_flatMap.mp hmem
    exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem _ hb) (hl.1 b hb) x hx hxb

private theorem allFuns_nodup : ∀ (m n : Nat), (allFuns m n).Nodup
  | 0, _ => by simp [allFuns]
  | m + 1, n => by
    simp only [allFuns]
    have hnodup_r : (List.finRange n).Nodup := List.nodup_finRange n
    have hnodup_f : (allFuns m n).Nodup := allFuns_nodup m n
    refine nodup_flatMap hnodup_r ?_ ?_
    · intro y _
      exact nodup_map (fun f1 f2 heq => funext fun i => by
        have := congrFun heq i.succ; simpa using this) hnodup_f
    · intro y1 _ y2 _ hne g hg1 hg2
      simp only [List.mem_map] at hg1 hg2
      obtain ⟨f1, _, rfl⟩ := hg1
      obtain ⟨f2, _, heq⟩ := hg2
      have h0 := congrFun heq 0
      simp at h0
      exact hne h0.symm

/-- Predicate that a function `f : Fin n → Fin n` is an automorphism of `G`. -/
private def IsAutFun {n : Nat} (G : Graph (Fin n)) (f : Fin n → Fin n) : Prop :=
  (∀ u v, f u = f v → u = v) ∧ (∀ y, ∃ x, f x = y) ∧ (∀ u v, G.Adj (f u) (f v) ↔ G.Adj u v)

/-- Sum of `g : α → Int` over a list. -/
private def listSumInt {α : Type} (l : List α) (g : α → Int) : Int :=
  l.foldr (fun x acc => g x + acc) 0

private theorem listSumInt_cons {α : Type} (a : α) (tl : List α) (g : α → Int) :
    listSumInt (a :: tl) g = g a + listSumInt tl g := rfl

private theorem listSumInt_add {α : Type} (l : List α) (g1 g2 : α → Int) :
    listSumInt l (fun x => g1 x + g2 x) = listSumInt l g1 + listSumInt l g2 := by
  induction l with
  | nil => simp [listSumInt]
  | cons a tl ih => rw [listSumInt_cons, listSumInt_cons, listSumInt_cons, ih]; omega

private theorem listSumInt_le {α : Type} (l : List α) {g1 g2 : α → Int}
    (h : ∀ x ∈ l, g1 x ≤ g2 x) : listSumInt l g1 ≤ listSumInt l g2 := by
  induction l with
  | nil => exact Int.le_refl 0
  | cons a tl ih =>
    rw [listSumInt_cons, listSumInt_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

private theorem listSumInt_congr {α : Type} (l : List α) {g1 g2 : α → Int}
    (h : ∀ x ∈ l, g1 x = g2 x) : listSumInt l g1 = listSumInt l g2 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    rw [listSumInt_cons, listSumInt_cons, h a (List.mem_cons_self ..), ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

private theorem listSumInt_const {α : Type} (l : List α) (c : Int) :
    listSumInt l (fun _ => c) = (l.length : Int) * c := by
  induction l with
  | nil => simp [listSumInt]
  | cons a tl ih =>
    rw [listSumInt_cons, ih, List.length_cons]
    grind

private theorem listSumInt_sumFinInt {α : Type} (l : List α) {n : Nat} (g : α → Fin n → Int) :
    listSumInt l (fun a => sumFinInt (fun i => g a i)) =
    sumFinInt (fun i => listSumInt l (fun a => g a i)) := by
  induction l with
  | nil => simp [listSumInt, sumFinInt_zero]
  | cons a tl ih =>
    rw [listSumInt_cons, ih]
    have hcon : sumFinInt (fun i => listSumInt (a :: tl) (fun x => g x i)) =
        sumFinInt (fun i => g a i + listSumInt tl (fun x => g x i)) :=
      sumFinInt_congr (fun _ => rfl)
    rw [hcon, sumFinInt_add]

/-- Bijection between two `Nodup` lists with the same membership preserves `listSumInt`. -/
private theorem listSumInt_eq_of_nodup_equiv {α : Type} (l1 l2 : List α)
    (h1 : l1.Nodup) (h2 : l2.Nodup) (heq : ∀ x, x ∈ l1 ↔ x ∈ l2) (g : α → Int) :
    listSumInt l1 g = listSumInt l2 g := by
  have hperm : l1.Perm l2 := (List.perm_ext_iff_of_nodup h1 h2).mpr heq
  clear h1 h2 heq
  induction hperm with
  | nil => rfl
  | cons x _ ih => rw [listSumInt_cons, listSumInt_cons, ih]
  | swap x y l => rw [listSumInt_cons, listSumInt_cons, listSumInt_cons, listSumInt_cons]; omega
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private theorem listSumInt_map {α β : Type} (l : List α) (f : α → β) (g : β → Int) :
    listSumInt (l.map f) g = listSumInt l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a tl ih => rw [List.map_cons, listSumInt_cons, listSumInt_cons, ih]

private theorem listSumInt_ite_const {α : Type} (l : List α) (p : α → Prop) [DecidablePred p] (c : Int) :
    listSumInt l (fun x => if p x then c else 0) = c * listSumInt l (fun x => if p x then (1 : Int) else 0) := by
  induction l with
  | nil => simp [listSumInt]
  | cons a tl ih =>
    rw [listSumInt_cons, listSumInt_cons, ih]
    by_cases h : p a <;> simp [h, Int.mul_add]

/-- **Theorem 16B(b) (Full Weighted Fractional Chromatic Ceiling for Vertex-Transitive `G ∈ F`):**
    For EVERY finite vertex-transitive graph `G ∈ F` and EVERY vertex weighting `w : Fin n → Nat`
    with `α_w(G) ≤ a`, we have `100 * sumFinNat w ≤ 623 * a` (i.e. `χ_f(G) ≤ 623/100 = 6.23`). -/
theorem erdos1111_theorem16B_vt_fractional {n a : Nat} (G : Graph (Fin n))
    (hF : InClassF G) (hVT : IsVertexTransitive G) (w : Fin n → Nat) (ha : AlphaWLe G w a) :
    100 * sumFinNat w ≤ 623 * a := by
  by_cases hn0 : n = 0
  · subst hn0; simp [sumFinNat]
  · have hn : 0 < n := by omega
    -- Find exact minimum independence number a0 of G (with AlphaLe G a0 and witness independent set I0 of size a0)
    have hex_a : ∃ k : Nat, AlphaLe G k := ⟨n, fun I _ => by
      have : sumFinNat (fun v => if I v then 1 else 0) ≤ sumFinNat (fun _ : Fin n => 1) := by
        have hI : (sumFinNat (fun v => if I v then 1 else 0) : Int) ≤ (sumFinNat (fun _ : Fin n => 1) : Int) := by
          rw [sumFinNat_toInt, sumFinNat_toInt]; apply sumFinInt_le; intro v; cases I v <;> simp
        omega
      rw [sumFinNat_one] at this; exact this⟩
    -- Well-ordering on Nat gives exact α(G) = a0
    have hmin : ∃ a0 : Nat, AlphaLe G a0 ∧ ∀ k < a0, ¬ AlphaLe G k := by
      obtain ⟨k0, hk0⟩ := hex_a
      induction k0 using Nat.strongRecOn with
      | ind k ih =>
        by_cases hsm : ∃ j < k, AlphaLe G j
        · obtain ⟨j, hjk, hj⟩ := hsm; exact ih j hjk hj
        · exact ⟨k, hk0, fun j hjk hj => hsm ⟨j, hjk, hj⟩⟩
    obtain ⟨a0, ha0_le, ha0_min⟩ := hmin
    have ha0_pos : 0 < a0 := by
      by_cases h0 : a0 = 0
      · subst h0
        let v0 : Fin n := ⟨0, hn⟩
        have h1 := ha0_le (fun u => decide (u = v0)) (fun u1 u2 h1 h2 huv => by
          rw [of_decide_eq_true h1, of_decide_eq_true h2] at huv; exact G.loopless _ huv)
        dsimp only at h1
        have hge : 1 ≤ (sumFinNat (fun u => if decide (u = v0) then 1 else 0) : Int) := by
          rw [sumFinNat_toInt]
          have hm := sumFinInt_le_of_mem (f := fun u => ((if decide (u = v0) then 1 else 0 : Nat) : Int))
            (fun _ => Int.natCast_nonneg _) v0
          simp only [decide_true, ↓reduceIte] at hm; exact hm
        omega
      · omega
    -- Witness independent set I0 of exact size a0
    have hex_I0 : ∃ I0 : Fin n → Bool,
        (∀ u v, I0 u = true → I0 v = true → ¬ G.Adj u v) ∧
        sumFinNat (fun v => if I0 v then 1 else 0) = a0 := by
      apply Classical.byContradiction; intro hno
      apply ha0_min (a0 - 1) (by omega)
      intro I hI
      have hle := ha0_le I hI
      dsimp only at hle ⊢
      by_cases heq : sumFinNat (fun v => if I v then 1 else 0) = a0
      · exact (hno ⟨I, hI, heq⟩).elim
      · omega
    obtain ⟨I0, hI0_ind, hI0_sz⟩ := hex_I0
    -- Apply unweighted Theorem 16B(b) to get 100 * n ≤ 623 * a0
    have h16B := erdos1111_theorem16B_vertex_transitive G hF hVT ha0_le
    -- Orbit-Stabilizer averaging over Aut(G): a0 * sumFinNat w ≤ n * a
    let auts : List (Fin n → Fin n) := (allFuns n n).filter (fun f => decide (IsAutFun G f))
    have hauts_nodup : auts.Nodup := nodup_filter _ (allFuns_nodup n n)
    have hauts_mem : ∀ f, f ∈ auts ↔ IsAutFun G f := fun f => by
      simp only [auts, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun h => h.2, fun h => ⟨mem_allFuns n n f, h⟩⟩
    have hid_in : id ∈ auts := (hauts_mem id).mpr ⟨fun _ _ h => h, fun y => ⟨y, rfl⟩, fun _ _ => Iff.rfl⟩
    have hauts_pos : 0 < (auts.length : Int) := by
      have : 0 < auts.length := List.length_pos_of_mem hid_in
      omega
    -- Left-composition by any φ ∈ GraphAut G permutes auts!
    have hcomp_count : ∀ (x y1 y2 : Fin n),
        listSumInt auts (fun f => if f x = y1 then (1 : Int) else 0) =
        listSumInt auts (fun f => if f x = y2 then (1 : Int) else 0) := by
      intro x y1 y2
      obtain ⟨φ, hφ⟩ := hVT y1 y2
      let Lφ : (Fin n → Fin n) → (Fin n → Fin n) := fun f u => φ.toFun (f u)
      have hLφ_inj : ∀ f1 f2, Lφ f1 = Lφ f2 → f1 = f2 := by
        intro f1 f2 heq; funext u
        have hu := congrFun heq u
        dsimp only [Lφ] at hu
        have := congrArg φ.invFun hu
        rwa [φ.left_inv, φ.left_inv] at this
      have hLφ_aut : ∀ f, IsAutFun G f → IsAutFun G (Lφ f) := by
        intro f ⟨hinj, hsurj, hadj⟩
        refine ⟨fun u v h => hinj u v (by have := congrArg φ.invFun h; rwa [φ.left_inv, φ.left_inv] at this),
                fun y => let ⟨u, hu⟩ := hsurj (φ.invFun y); ⟨u, by dsimp only [Lφ]; rw [hu, φ.right_inv]⟩,
                fun u v => (φ.map_adj (f u) (f v)).trans (hadj u v)⟩
      have hmap_nodup : (auts.map Lφ).Nodup := nodup_map hLφ_inj hauts_nodup
      have hmap_mem : ∀ g, g ∈ auts.map Lφ ↔ g ∈ auts := by
        intro g; constructor
        · intro hg
          obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
          exact (hauts_mem _).mpr (hLφ_aut f ((hauts_mem f).mp hf))
        · intro hg
          have ⟨hinj, hsurj, hadj⟩ := (hauts_mem g).mp hg
          let f : Fin n → Fin n := fun u => φ.invFun (g u)
          have hf_aut : IsAutFun G f := by
            refine ⟨fun u v h => hinj u v (by have := congrArg φ.toFun h; rwa [φ.right_inv, φ.right_inv] at this),
                    fun y => let ⟨u, hu⟩ := hsurj (φ.toFun y); ⟨u, by dsimp only [f]; rw [hu, φ.left_inv]⟩,
                    fun u v => ?_⟩
            dsimp only [f]
            have h1 := φ.map_adj (φ.invFun (g u)) (φ.invFun (g v))
            rw [φ.right_inv, φ.right_inv] at h1
            exact h1.symm.trans (hadj u v)
          refine List.mem_map.mpr ⟨f, (hauts_mem f).mpr hf_aut, funext fun u => ?_⟩
          dsimp only [Lφ, f]; exact φ.right_inv (g u)
      have hperm := listSumInt_eq_of_nodup_equiv (auts.map Lφ) auts hmap_nodup hauts_nodup hmap_mem
        (fun g => if g x = y2 then (1 : Int) else 0)
      rw [listSumInt_map] at hperm
      rw [← hperm]
      apply listSumInt_congr; intro f _
      dsimp only [Lφ]
      have hiff : φ.toFun (f x) = y2 ↔ f x = y1 := by
        rw [← hφ]; constructor
        · intro h; have := congrArg φ.invFun h; rwa [φ.left_inv, φ.left_inv] at this
        · intro h; rw [h]
      by_cases h : f x = y1
      · simp [h, hφ]
      · have h' : φ.toFun (f x) ≠ y2 := fun g => h (hiff.mp g)
        simp [h, h']
    -- For every x, y: n * |{f ∈ auts : f x = y}| = |auts|
    have hcount_eq : ∀ x y : Fin n,
        (n : Int) * listSumInt auts (fun f => if f x = y then (1 : Int) else 0) = (auts.length : Int) := by
      intro x y
      have hsum_y : sumFinInt (fun y' => listSumInt auts (fun f => if f x = y' then (1 : Int) else 0)) =
          (n : Int) * listSumInt auts (fun f => if f x = y then (1 : Int) else 0) := by
        have hcon := sumFinInt_congr (fun y' => (hcomp_count x y' y))
        rw [hcon]
        have h := sumFinInt_mul_right (fun _ : Fin n => (1 : Int)) (listSumInt auts (fun f => if f x = y then (1 : Int) else 0))
        rw [sumFinInt_one] at h; rw [← h]; apply sumFinInt_congr; intro _; simp
      rw [← hsum_y, ← listSumInt_sumFinInt]
      have h1 : listSumInt auts (fun f => sumFinInt (fun y' => if f x = y' then (1 : Int) else 0)) =
          listSumInt auts (fun _ => (1 : Int)) := by
        apply listSumInt_congr; intro f _
        have hsing : ∀ {m : Nat} (x0 : Fin m), sumFinInt (fun y' : Fin m => if x0 = y' then (1 : Int) else 0) = 1 := by
          intro m; induction m with
          | zero => intro x0; exact Fin.elim0 x0
          | succ m ihm =>
            intro x0; cases x0 using Fin.cases with
            | zero =>
              simp only [sumFinInt]
              have h0eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
              have hz : sumFinInt (fun y' : Fin m => if (0 : Fin (m + 1)) = y'.succ then (1 : Int) else 0) = 0 := by
                refine (sumFinInt_congr fun y' => ?_).trans sumFinInt_zero
                have hne : (0 : Fin (m + 1)) ≠ y'.succ := (Fin.succ_ne_zero y').symm
                simp [hne]
              rw [← h0eq, hz]; simp
            | succ x0' =>
              simp only [sumFinInt]
              have h0ne : x0'.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := by
                intro h; have := congrArg Fin.val h; simp at this
              simp only [h0ne, ↓reduceIte]
              have ht : sumFinInt (fun y' : Fin m => if x0'.succ = y'.succ then (1 : Int) else 0) =
                  sumFinInt (fun y' : Fin m => if x0' = y' then (1 : Int) else 0) := by
                apply sumFinInt_congr; intro y'
                by_cases h' : x0' = y'
                · subst h'; simp
                · have hne' : x0'.succ ≠ y'.succ := fun g => h' (Fin.succ_inj.mp g)
                  simp [h', hne']
              rw [ht, ihm x0']; omega
        exact hsing (f x)
      rw [h1, listSumInt_const]; omega
    -- For every f ∈ auts, ∑_{x ∈ I0} w(f x) ≤ a (since f(I0) is an independent set!)
    have hf_le : ∀ f ∈ auts, sumFinInt (fun x => if I0 x then (w (f x) : Int) else 0) ≤ (a : Int) := by
      intro f hf
      have ⟨hinj, hsurj, hadj⟩ := (hauts_mem f).mp hf
      let finv : Fin n → Fin n := fun y => (hsurj y).choose
      have hfinv_r : ∀ y, f (finv y) = y := fun y => (hsurj y).choose_spec
      have hfinv_l : ∀ x, finv (f x) = x := fun x => hinj _ _ (hfinv_r (f x))
      let J : Fin n → Bool := fun y => I0 (finv y)
      have hJ_ind : ∀ u v, J u = true → J v = true → ¬ G.Adj u v := by
        intro u v hu hv huv
        have h1 : G.Adj (f (finv u)) (f (finv v)) := by rw [hfinv_r, hfinv_r]; exact huv
        exact hI0_ind (finv u) (finv v) hu hv ((hadj _ _).mp h1)
      have haJ := ha J hJ_ind
      have hbij := sumFinInt_bijection f finv hfinv_l hfinv_r (fun y => if J y then (w y : Int) else 0)
      have hJeq : sumFinInt (fun y => if J y then (w y : Int) else 0) =
          (sumFinNat (fun y => if J y then w y else 0) : Int) := by
        rw [sumFinNat_toInt]; apply sumFinInt_congr; intro y; cases J y <;> simp
      have hL : sumFinInt (fun x => if I0 x then (w (f x) : Int) else 0) =
          sumFinInt (fun x => if J (f x) then (w (f x) : Int) else 0) := by
        apply sumFinInt_congr; intro x; simp only [J, hfinv_l]
      rw [hL, hbij, hJeq]; omega
    -- Sum hf_le over all f ∈ auts and multiply by n
    have hsum_auts : listSumInt auts (fun f => sumFinInt (fun x => if I0 x then (w (f x) : Int) else 0)) ≤
        (auts.length : Int) * (a : Int) := by
      have h1 := listSumInt_le auts hf_le
      rw [listSumInt_const] at h1; exact h1
    have hLHS_eval : (n : Int) * listSumInt auts (fun f => sumFinInt (fun x => if I0 x then (w (f x) : Int) else 0)) =
        (auts.length : Int) * (a0 : Int) * (sumFinNat w : Int) := by
      rw [listSumInt_sumFinInt, ← sumFinInt_mul_left]
      have hinner : ∀ x, (n : Int) * listSumInt auts (fun f => if I0 x then (w (f x) : Int) else 0) =
          if I0 x then (auts.length : Int) * (sumFinNat w : Int) else 0 := by
        intro x
        by_cases hx : I0 x
        · simp only [hx, ↓reduceIte]
          have hsplit_y : listSumInt auts (fun f => (w (f x) : Int)) =
              sumFinInt (fun y => (w y : Int) * listSumInt auts (fun f => if f x = y then (1 : Int) else 0)) := by
            have h1 : ∀ f : Fin n → Fin n, (w (f x) : Int) = sumFinInt (fun y => if f x = y then (w y : Int) else 0) := by
              intro f
              have hsing : ∀ {m : Nat} (x0 : Fin m) (g : Fin m → Int),
                  sumFinInt (fun y : Fin m => if x0 = y then g y else 0) = g x0 := by
                intro m; induction m with
                | zero => intro x0 _; exact Fin.elim0 x0
                | succ m ihm =>
                  intro x0 g; cases x0 using Fin.cases with
                  | zero =>
                    simp only [sumFinInt]
                    have h0eq : (0 : Fin (m + 1)) = ⟨0, Nat.zero_lt_succ m⟩ := rfl
                    have hz : sumFinInt (fun y : Fin m => if (0 : Fin (m + 1)) = y.succ then g y.succ else 0) = 0 := by
                      refine (sumFinInt_congr fun y => ?_).trans sumFinInt_zero
                      have hne : (0 : Fin (m + 1)) ≠ y.succ := (Fin.succ_ne_zero y).symm
                      simp [hne]
                    rw [← h0eq, hz]; simp
                  | succ x0' =>
                    simp only [sumFinInt]
                    have h0ne : x0'.succ ≠ (⟨0, Nat.zero_lt_succ m⟩ : Fin (m + 1)) := by
                      intro h; have := congrArg Fin.val h; simp at this
                    simp only [h0ne, ↓reduceIte]
                    have ht : sumFinInt (fun y : Fin m => if x0'.succ = y.succ then g y.succ else 0) =
                        sumFinInt (fun y : Fin m => if x0' = y then g y.succ else 0) := by
                      apply sumFinInt_congr; intro y
                      by_cases h' : x0' = y
                      · subst h'; simp
                      · have hne' : x0'.succ ≠ y.succ := fun e => h' (Fin.succ_inj.mp e)
                        simp [h', hne']
                    rw [ht, ihm x0' (fun y => g y.succ)]; omega
              exact (hsing (f x) (fun y => (w y : Int))).symm
            rw [listSumInt_congr auts (fun f _ => h1 f), listSumInt_sumFinInt]
            apply sumFinInt_congr; intro y
            exact listSumInt_ite_const auts (fun f => f x = y) (w y : Int)
          rw [hsplit_y, ← sumFinInt_mul_left, sumFinNat_toInt, ← sumFinInt_mul_left]
          apply sumFinInt_congr; intro y
          have hc := hcount_eq x y
          have hre : (n : Int) * ((w y : Int) * listSumInt auts (fun f => if f x = y then (1 : Int) else 0)) =
              (w y : Int) * ((n : Int) * listSumInt auts (fun f => if f x = y then (1 : Int) else 0)) := by grind
          rw [hre, hc, Int.mul_comm]
        · simp only [hx, Bool.false_eq_true, ↓reduceIte]
          rw [listSumInt_const]; omega
      rw [sumFinInt_congr hinner]
      have hI0_pull : sumFinInt (fun x => if I0 x then (auts.length : Int) * (sumFinNat w : Int) else 0) =
          (sumFinNat (fun x => if I0 x then 1 else 0) : Int) * ((auts.length : Int) * (sumFinNat w : Int)) := by
        rw [sumFinNat_toInt (f := fun x => if I0 x then 1 else 0), ← sumFinInt_mul_right]
        apply sumFinInt_congr; intro x
        cases I0 x <;> simp
      rw [hI0_pull, hI0_sz]; grind
    have hmul_n := Int.mul_le_mul_of_nonneg_left hsum_auts (show 0 ≤ (n : Int) by omega)
    rw [hLHS_eval] at hmul_n
    have havg : (a0 : Int) * (sumFinNat w : Int) ≤ (n : Int) * (a : Int) :=
      rLe_of_pos_mul hauts_pos (by grind)
    have hstep1 : 100 * (a0 : Int) * (sumFinNat w : Int) ≤ 100 * (n : Int) * (a : Int) := by
      have := Int.mul_le_mul_of_nonneg_left havg (by decide : (0 : Int) ≤ 100); grind
    have hstep2 : 100 * (n : Int) * (a : Int) ≤ 623 * (a0 : Int) * (a : Int) := by
      have := Int.mul_le_mul_of_nonneg_right (show 100 * (n : Int) ≤ 623 * (a0 : Int) by omega) (show 0 ≤ (a : Int) by omega)
      grind
    have hfinal : (a0 : Int) * (100 * (sumFinNat w : Int)) ≤ (a0 : Int) * (623 * (a : Int)) := by grind
    have hres := rLe_of_pos_mul (show 0 < (a0 : Int) by omega) hfinal
    omega

/-! ### Section 8: Concrete Positive Controls (`C5`, Exact Integer Barrier Bracket) -/

/-- Exact integer verification that `623/100 < 4 + √5`: `(623 - 400)^2 = 49729 < 50000 = 5 * 100^2`. -/
theorem control_623_100_lt_four_plus_sqrt5 :
    (623 - 400) * (623 - 400) < 5 * 100 * 100 := by
  decide

/-- Concrete positive control: `C_5` (`n = 5`, `α = 2`) satisfies `100 * 5 = 500 ≤ 1246 = 623 * 2`. -/
theorem control_c5_theorem16B_bound :
    100 * 5 ≤ 623 * 2 := by
  decide

end R4Erdos1111

end
