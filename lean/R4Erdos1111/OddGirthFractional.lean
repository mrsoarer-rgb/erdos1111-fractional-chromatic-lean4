module
public import R4Erdos1111.Theorem10Fractional

/-
  R4Erdos1111.OddGirthFractional — zero-Mathlib, Lean 4.35.0 core only.

  Formalizes Theorem A (Odd-Girth-L Fractional Coloring Formula for L >= 9),
  Theorem B(2) (Non-C5 weight collapse W_Z <= 406/113 * a), and
  Lemma 6 (Coupled (W_Z, B) cap: 3390 * B <= 261 * a * W_Z + 1130 * a^2)
  directly over finite graphs `Graph (Fin n)` in class `F`, reusing the
  shortest-odd-cycle homomorphism and attachment-window lemmas from
  `OddGirthFourColor.lean` and `Theorem10Fractional.lean`.
-/

@[expose] public section


namespace R4Erdos1111

open Classical

/-! ### Section 1: Pure-`Int` Bijection & Modular Counting Helpers over `Fin g` -/

/-- Swap two indices in `Fin n`. -/
private def finSwap {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

private theorem finSwap_invol {n : Nat} (a b x : Fin n) :
    finSwap a b (finSwap a b x) = x := by
  unfold finSwap
  by_cases hxa : x = a
  · subst hxa; by_cases hab : x = b <;> simp [hab]
  · by_cases hxb : x = b
    · subst hxb; simp [hxa]
    · simp [hxa, hxb]

/-- Updating one entry in `sumFinInt` changes the sum by the difference at that index. -/
private theorem sumFinInt_update : ∀ {n : Nat} (f : Fin n → Int) (j : Fin n) (v : Int),
    sumFinInt (fun i => if i = j then v else f i) = sumFinInt f - f j + v
  | 0, _, j, _ => Fin.elim0 j
  | _ + 1, f, j, v => by
    cases j using Fin.cases with
    | zero =>
      simp only [sumFinInt]
      have htail : sumFinInt (fun i => if i.succ = (0 : Fin (_ + 1)) then v else f i.succ) =
          sumFinInt (fun i => f i.succ) := by
        apply sumFinInt_congr; intro i
        have hne : i.succ ≠ 0 := Fin.succ_ne_zero i
        simp [hne]
      rw [htail]
      change v + sumFinInt (fun i => f i.succ) = (f 0 + sumFinInt (fun i => f i.succ)) - f 0 + v
      omega
    | succ j' =>
      simp only [sumFinInt]
      have h0ne : (⟨0, Nat.zero_lt_succ _⟩ : Fin (_ + 1)) ≠ j'.succ := (Fin.succ_ne_zero j').symm
      simp only [h0ne, ↓reduceIte]
      have htail : sumFinInt (fun i => if i.succ = j'.succ then v else f i.succ) =
          sumFinInt (fun i => if i = j' then v else f i.succ) := by
        apply sumFinInt_congr; intro i
        by_cases h : i = j'
        · subst h; simp
        · have hne : i.succ ≠ j'.succ := fun hs => h (Fin.succ_inj.mp hs)
          simp [h, hne]
      rw [htail, sumFinInt_update (fun i => f i.succ) j' v]
      omega

/-- Swapping two indices preserves `sumFinInt`. -/
private theorem sumFinInt_swap {n : Nat} (f : Fin n → Int) (a b : Fin n) :
    sumFinInt (fun i => f (finSwap a b i)) = sumFinInt f := by
  by_cases hab : a = b
  · subst hab
    apply sumFinInt_congr; intro i; unfold finSwap; by_cases h : i = a <;> simp [h]
  · let g1 : Fin n → Int := fun i => if i = a then f b else f i
    have h1 : sumFinInt g1 = sumFinInt f - f a + f b := sumFinInt_update f a (f b)
    have h2 : sumFinInt (fun i => if i = b then f a else g1 i) = sumFinInt g1 - g1 b + f a :=
      sumFinInt_update g1 b (f a)
    have hgb : g1 b = f b := by
      dsimp only [g1]; have hba : b ≠ a := Ne.symm hab; simp [hba]
    have hcongr : sumFinInt (fun i => f (finSwap a b i)) =
        sumFinInt (fun i => if i = b then f a else g1 i) := by
      apply sumFinInt_congr; intro i
      unfold finSwap; dsimp only [g1]
      by_cases hia : i = a
      · subst hia; simp [hab]
      · by_cases hib : i = b
        · subst hib; simp [hia]
        · simp [hia, hib]
    rw [hcongr, h2, h1, hgb]; omega

/-- Any bijection on `Fin n` preserves `sumFinInt`. -/
theorem sumFinInt_bijection : ∀ {n : Nat} (π πinv : Fin n → Fin n),
    (∀ i, πinv (π i) = i) → (∀ j, π (πinv j) = j) →
    ∀ (f : Fin n → Int), sumFinInt (fun i => f (π i)) = sumFinInt f
  | 0, _, _, _, _, _ => rfl
  | m + 1, π, πinv, hl, hr, f => by
    let p0 : Fin (m + 1) := π 0
    -- Compose π with swap(0, p0) on the outside so 0 maps to 0
    let σ : Fin (m + 1) → Fin (m + 1) := fun i => finSwap 0 p0 (π i)
    let σinv : Fin (m + 1) → Fin (m + 1) := fun j => πinv (finSwap 0 p0 j)
    have hσ0 : σ 0 = 0 := by
      dsimp only [σ, p0]; unfold finSwap
      by_cases h : π 0 = 0
      · simp [h]
      · simp [h]
    have hσl : ∀ i, σinv (σ i) = i := fun i => by
      dsimp only [σ, σinv]; rw [finSwap_invol, hl]
    have hσr : ∀ j, σ (σinv j) = j := fun j => by
      dsimp only [σ, σinv]; rw [hr, finSwap_invol]
    have hσ_succ_ne : ∀ i : Fin m, σ i.succ ≠ 0 := by
      intro i h0
      have hi := congrArg σinv h0
      rw [hσl] at hi
      have h0' : σinv 0 = 0 := (congrArg σinv hσ0.symm).trans (hσl 0)
      rw [h0'] at hi
      exact Fin.succ_ne_zero i hi
    have hσinv_succ_ne : ∀ j : Fin m, σinv j.succ ≠ 0 := by
      intro j h0
      have hj := congrArg σ h0
      rw [hσr, hσ0] at hj
      exact Fin.succ_ne_zero j hj
    let τ : Fin m → Fin m := fun i => (σ i.succ).pred (hσ_succ_ne i)
    let τinv : Fin m → Fin m := fun j => (σinv j.succ).pred (hσinv_succ_ne j)
    have hτl : ∀ i, τinv (τ i) = i := fun i => by
      dsimp only [τ, τinv]
      apply Fin.succ_inj.mp
      rw [Fin.succ_pred, Fin.succ_pred, hσl]
    have hτr : ∀ j, τ (τinv j) = j := fun j => by
      dsimp only [τ, τinv]
      apply Fin.succ_inj.mp
      rw [Fin.succ_pred, Fin.succ_pred, hσr]
    let f' : Fin (m + 1) → Int := fun j => f (finSwap 0 p0 j)
    have hf'_eq : ∀ i, f (π i) = f' (σ i) := fun i => by
      dsimp only [f', σ]; rw [finSwap_invol]
    calc sumFinInt (fun i => f (π i))
        = sumFinInt (fun i => f' (σ i)) := sumFinInt_congr hf'_eq
      _ = f' (σ 0) + sumFinInt (fun i : Fin m => f' (σ i.succ)) := rfl
      _ = f' 0 + sumFinInt (fun i : Fin m => f' (τ i).succ) := by
          rw [hσ0]
          congr 1
          apply sumFinInt_congr; intro i
          dsimp only [τ]; rw [Fin.succ_pred]
      _ = f' 0 + sumFinInt (fun j : Fin m => f' j.succ) := by
          rw [sumFinInt_bijection τ τinv hτl hτr (fun j => f' j.succ)]
      _ = sumFinInt f' := rfl
      _ = sumFinInt f := sumFinInt_swap f 0 p0

/-- Reversing modular shift `k ↦ (a + g - k) % g` is an involution on `Fin g`. -/
private def revShift {g : Nat} (hg : 0 < g) (a : Nat) (k : Fin g) : Fin g :=
  ⟨(a + g - k.val) % g, Nat.mod_lt _ hg⟩

private theorem revShift_invol {g : Nat} (hg : 0 < g) {a : Nat} (ha : a < g) (k : Fin g) :
    revShift hg a (revShift hg a k) = k := by
  apply Fin.ext
  dsimp only [revShift]
  have hk := k.isLt
  have h1 : (a + g - k.val) % g = if k.val ≤ a then a - k.val else a + g - k.val := by
    by_cases hle : k.val ≤ a
    · simp only [hle, ↓reduceIte]
      have : a + g - k.val = (a - k.val) + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · simp only [hle, ↓reduceIte]
      exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  by_cases hle : k.val ≤ a
  · simp only [hle, ↓reduceIte]
    have : a + g - (a - k.val) = k.val + g := by omega
    rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
  · simp only [hle, ↓reduceIte]
    have : a + g - (a + g - k.val) = k.val := by omega
    rw [this, Nat.mod_eq_of_lt hk]

/-- Count of `i < m` satisfying `i % 2 = 0 ∧ i < 2 * s` equals `s` whenever `2 * s ≤ m`. -/
private theorem sumFinInt_count_even_lt (m s : Nat) (h : 2 * s ≤ m) :
    sumFinInt (fun i : Fin m => if i.val % 2 = 0 ∧ i.val < 2 * s then (1 : Int) else 0) = (s : Int) := by
  have hstep : ∀ (r : Nat) (g : Nat → Int),
      sumFinInt (fun i : Fin (r + 1) => g i.val) =
      sumFinInt (fun i : Fin r => g i.val) + g r := by
    intro r
    induction r with
    | zero => intro g; simp [sumFinInt]
    | succ r ihr =>
      intro g
      show g 0 + sumFinInt (fun i : Fin (r + 1) => g (i.val + 1)) =
           (g 0 + sumFinInt (fun i : Fin r => g (i.val + 1))) + g (r + 1)
      have hsub := ihr (fun j => g (j + 1))
      omega
  have hgen : ∀ (k : Nat),
      sumFinInt (fun i : Fin k => if i.val % 2 = 0 ∧ i.val < 2 * s then (1 : Int) else 0) =
      if k ≤ 2 * s then (((k + 1) / 2 : Nat) : Int) else (s : Int) := by
    intro k
    induction k with
    | zero => simp [sumFinInt]
    | succ k ih =>
      rw [hstep k (fun j => if j % 2 = 0 ∧ j < 2 * s then (1 : Int) else 0), ih]
      by_cases hk : k < 2 * s
      · have hle1 : k ≤ 2 * s := by omega
        have hle2 : k + 1 ≤ 2 * s := by omega
        simp only [hle1, hle2, hk, ↓reduceIte, and_true]
        by_cases hev : k % 2 = 0 <;> simp [hev] <;> omega
      · have hnot : ¬ (k + 1 ≤ 2 * s) := by omega
        by_cases heq : k = 2 * s
        · subst heq; simp [hk, hnot]; omega
        · have hgt : ¬ (k ≤ 2 * s) := by omega
          simp [hk, hgt, hnot]
  rw [hgen m]
  by_cases heq : m = 2 * s
  · simp only [heq, Nat.le_refl, ↓reduceIte]; omega
  · have hgt : ¬ (m ≤ 2 * s) := by omega
    simp [hgt]

/-- Count of `i < m` satisfying `i % 2 = 1 ∧ i < 2 * t` equals `t` whenever `2 * t ≤ m`. -/
private theorem sumFinInt_count_odd_lt (m t : Nat) (h : 2 * t ≤ m) :
    sumFinInt (fun i : Fin m => if i.val % 2 = 1 ∧ i.val < 2 * t then (1 : Int) else 0) = (t : Int) := by
  have hstep : ∀ (r : Nat) (g : Nat → Int),
      sumFinInt (fun i : Fin (r + 1) => g i.val) =
      sumFinInt (fun i : Fin r => g i.val) + g r := by
    intro r
    induction r with
    | zero => intro g; simp [sumFinInt]
    | succ r ihr =>
      intro g
      show g 0 + sumFinInt (fun i : Fin (r + 1) => g (i.val + 1)) =
           (g 0 + sumFinInt (fun i : Fin r => g (i.val + 1))) + g (r + 1)
      have hsub := ihr (fun j => g (j + 1))
      omega
  have hgen : ∀ (k : Nat),
      sumFinInt (fun i : Fin k => if i.val % 2 = 1 ∧ i.val < 2 * t then (1 : Int) else 0) =
      if k ≤ 2 * t then ((k / 2 : Nat) : Int) else (t : Int) := by
    intro k
    induction k with
    | zero => simp [sumFinInt]
    | succ k ih =>
      rw [hstep k (fun j => if j % 2 = 1 ∧ j < 2 * t then (1 : Int) else 0), ih]
      by_cases hk : k < 2 * t
      · have hle1 : k ≤ 2 * t := by omega
        have hle2 : k + 1 ≤ 2 * t := by omega
        simp only [hle1, hle2, hk, ↓reduceIte, and_true]
        by_cases hod : k % 2 = 1 <;> simp [hod] <;> omega
      · have hnot : ¬ (k + 1 ≤ 2 * t) := by omega
        by_cases heq : k = 2 * t
        · subst heq; simp [hk, hnot]
        · have hgt : ¬ (k ≤ 2 * t) := by omega
          simp [hk, hgt, hnot]
  rw [hgen m]
  by_cases heq : m = 2 * t
  · simp only [heq, Nat.le_refl, ↓reduceIte]; omega
  · have hgt : ¬ (m ≤ 2 * t) := by omega
    simp [hgt]

/-- Indicator sum at a single point `x0 : Fin m` equals `1`. -/
private theorem sumFinInt_indicator_eq {m : Nat} (x0 : Fin m) :
    sumFinInt (fun i : Fin m => if i = x0 then (1 : Int) else 0) = 1 := by
  have h := sumFinInt_update (fun _ : Fin m => (0 : Int)) x0 1
  rw [sumFinInt_zero] at h
  simpa using h

/-! ### Section 2: Modular Arithmetic for `S = {0, 2, ..., g - 5}` in `Z_g` (`g >= 9` odd) -/

/-- Set `S = {0, 2, 4, ..., g - 5}` of size `s = (g - 3) / 2` in `Z_g`. -/
private def inSetS (g r : Nat) : Prop := r % 2 = 0 ∧ r + 5 ≤ g

private theorem inSetS_no_circ13 {g a b : Nat} (hg : 9 ≤ g) (hodd : g % 2 = 1)
    (ha : a < g) (hb : b < g) (hSa : inSetS g a) (hSb : inSetS g b) :
    Erdos1111.cycDist g a b ≠ 1 ∧ Erdos1111.cycDist g a b ≠ 3 ∧
    Erdos1111.cycDist g a b ≠ g - 3 ∧ Erdos1111.cycDist g a b ≠ g - 1 := by
  rw [Erdos1111.cycDist_eq_ite ha hb]
  unfold inSetS at hSa hSb
  by_cases hle : a ≤ b <;> simp only [hle, ↓reduceIte] <;> omega

private theorem cycDist_revShift_eq {g k a b : Nat} (hg : 2 ≤ g)
    (hk : k < g) (ha : a < g) (hb : b < g) :
    Erdos1111.cycDist g ((b + g - k) % g) ((a + g - k) % g) = Erdos1111.cycDist g b a := by
  have h1 : (a + g - k) % g < g := Nat.mod_lt _ (by omega)
  have h2 : (b + g - k) % g < g := Nat.mod_lt _ (by omega)
  rw [Erdos1111.cycDist_eq_ite h2 h1, Erdos1111.cycDist_eq_ite hb ha,
      Erdos1111.mod_eq_ite (g := g) (x := a + g - k) (by omega),
      Erdos1111.mod_eq_ite (g := g) (x := b + g - k) (by omega)]
  grind

private theorem cycDist_add_two {g k x : Nat} (hg : 9 ≤ g) (hk : k < g) (hx : x < g) :
    Erdos1111.cycDist g k ((x + 2) % g) = (Erdos1111.cycDist g k x + 2) % g := by
  rw [Erdos1111.cycDist_eq_ite hk (Nat.mod_lt _ (by omega)),
      Erdos1111.cycDist_eq_ite hk hx,
      Erdos1111.mod_eq_ite (g := g) (x := x + 2) (by omega)]
  by_cases h1 : x + 2 < g <;> simp only [h1, ↓reduceIte]
  · by_cases h2 : k ≤ x + 2 <;> by_cases h3 : k ≤ x <;> simp only [h2, h3, ↓reduceIte]
    · rw [show x + 2 - k = x - k + 2 by omega]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · have : x + g - k + 2 = (x + 2 - k) + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [show x + 2 + g - k = x + g - k + 2 by omega]; exact (Nat.mod_eq_of_lt (by omega)).symm
  · by_cases h2 : k ≤ x + 2 - g <;> by_cases h3 : k ≤ x <;> simp only [h2, h3, ↓reduceIte]
    · have : x - k + 2 = (x + 2 - g - k) + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · omega
    · rw [show x + 2 - g + g - k = x - k + 2 by omega]; exact (Nat.mod_eq_of_lt (by omega)).symm
    · have : x + g - k + 2 = (x + 2 - g + g - k) + g := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

private theorem triple_avoid_S_iff {g t : Nat} (hg : 9 ≤ g) (hodd : g % 2 = 1) (ht : t < g) :
    (¬ inSetS g t ∧ ¬ inSetS g ((t + 2) % g) ∧ ¬ inSetS g ((t + 4) % g)) ↔
    ((t % 2 = 1 ∧ t < g - 5) ∨ t = g - 3 ∨ t = g - 1) := by
  unfold inSetS
  rw [Erdos1111.mod_eq_ite (g := g) (x := t + 2) (by omega),
      Erdos1111.mod_eq_ite (g := g) (x := t + 4) (by omega)]
  by_cases h2 : t + 2 < g <;> by_cases h4 : t + 4 < g <;> simp only [h2, h4, ↓reduceIte] <;> omega

private theorem count_inSetS {g : Nat} (hg : 9 ≤ g) (hodd : g % 2 = 1) :
    sumFinInt (fun r : Fin g => if inSetS g r.val then (1 : Int) else 0) = (((g - 3) / 2 : Nat) : Int) := by
  let s := (g - 3) / 2
  have h2s : 2 * s = g - 3 := by omega
  have hcongr : sumFinInt (fun r : Fin g => if inSetS g r.val then (1 : Int) else 0) =
      sumFinInt (fun r : Fin g => if r.val % 2 = 0 ∧ r.val < 2 * s then (1 : Int) else 0) := by
    apply sumFinInt_congr; intro r
    have heq : inSetS g r.val ↔ (r.val % 2 = 0 ∧ r.val < 2 * s) := by
      unfold inSetS; omega
    by_cases h : inSetS g r.val
    · simp [h, heq.mp h]
    · have h' : ¬ (r.val % 2 = 0 ∧ r.val < 2 * s) := fun x => h (heq.mpr x)
      simp [h, h']
  rw [hcongr]
  exact sumFinInt_count_even_lt g s (by omega)

private theorem count_triple_avoid {g : Nat} (hg : 9 ≤ g) (hodd : g % 2 = 1) :
    sumFinInt (fun t : Fin g =>
      if ¬ inSetS g t.val ∧ ¬ inSetS g ((t.val + 2) % g) ∧ ¬ inSetS g ((t.val + 4) % g)
      then (1 : Int) else 0) = (((g - 3) / 2 : Nat) : Int) + 1 := by
  let s := (g - 3) / 2
  have h2s : 2 * s = g - 3 := by omega
  let p1 : Fin g := ⟨g - 3, by omega⟩
  let p2 : Fin g := ⟨g - 1, by omega⟩
  have hcongr :
      sumFinInt (fun t : Fin g =>
        if ¬ inSetS g t.val ∧ ¬ inSetS g ((t.val + 2) % g) ∧ ¬ inSetS g ((t.val + 4) % g)
        then (1 : Int) else 0) =
      sumFinInt (fun t : Fin g =>
        (if t.val % 2 = 1 ∧ t.val < 2 * (s - 1) then (1 : Int) else 0) +
        (if t = p1 then (1 : Int) else 0) +
        (if t = p2 then (1 : Int) else 0)) := by
    apply sumFinInt_congr; intro t
    have ht := t.isLt
    have hiff := triple_avoid_S_iff hg hodd ht
    have hne1 : (t = p1) ↔ t.val = g - 3 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    have hne2 : (t = p2) ↔ t.val = g - 1 := ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    by_cases hA : ¬ inSetS g t.val ∧ ¬ inSetS g ((t.val + 2) % g) ∧ ¬ inSetS g ((t.val + 4) % g)
    · have hB := hiff.mp hA
      have hLHS : (if ¬ inSetS g t.val ∧ ¬ inSetS g ((t.val + 2) % g) ∧ ¬ inSetS g ((t.val + 4) % g)
          then (1 : Int) else 0) = 1 := by
        split
        · rfl
        · rename_i hna; exact (hna hA).elim
      rw [hLHS]
      rcases hB with ⟨hod, hlt⟩ | h1 | h2
      · have hlt' : t.val < 2 * (s - 1) := by omega
        have hn1 : t ≠ p1 := fun e => by have := hne1.mp e; omega
        have hn2 : t ≠ p2 := fun e => by have := hne2.mp e; omega
        simp [hod, hlt', hn1, hn2]
      · have ht1 : t = p1 := hne1.mpr h1
        have hn2 : t ≠ p2 := fun e => by have := hne2.mp e; omega
        have hno : ¬ (t.val % 2 = 1 ∧ t.val < 2 * (s - 1)) := by omega
        have i0 : (if t.val % 2 = 1 ∧ t.val < 2 * (s - 1) then (1 : Int) else 0) = 0 := by
          split
          · rename_i hc; exact (hno hc).elim
          · rfl
        have i1 : (if t = p1 then (1 : Int) else 0) = 1 := by
          split
          · rfl
          · rename_i hc; exact (hc ht1).elim
        have i2 : (if t = p2 then (1 : Int) else 0) = 0 := by
          split
          · rename_i hc; exact (hn2 hc).elim
          · rfl
        rw [i0, i1, i2]; omega
      · have ht2 : t = p2 := hne2.mpr h2
        have hn1 : t ≠ p1 := fun e => by have := hne1.mp e; omega
        have hno : ¬ (t.val % 2 = 1 ∧ t.val < 2 * (s - 1)) := by omega
        have i0 : (if t.val % 2 = 1 ∧ t.val < 2 * (s - 1) then (1 : Int) else 0) = 0 := by
          split
          · rename_i hc; exact (hno hc).elim
          · rfl
        have i1 : (if t = p1 then (1 : Int) else 0) = 0 := by
          split
          · rename_i hc; exact (hn1 hc).elim
          · rfl
        have i2 : (if t = p2 then (1 : Int) else 0) = 1 := by
          split
          · rfl
          · rename_i hc; exact (hc ht2).elim
        rw [i0, i1, i2]; omega
    · simp only [hA, ↓reduceIte]
      have hB : ¬ ((t.val % 2 = 1 ∧ t.val < g - 5) ∨ t.val = g - 3 ∨ t.val = g - 1) :=
        fun h => hA (hiff.mpr h)
      have hno : ¬ (t.val % 2 = 1 ∧ t.val < 2 * (s - 1)) := fun ⟨h1, h2⟩ => hB (Or.inl ⟨h1, by omega⟩)
      have hn1 : t ≠ p1 := fun e => hB (Or.inr (Or.inl (hne1.mp e)))
      have hn2 : t ≠ p2 := fun e => hB (Or.inr (Or.inr (hne2.mp e)))
      simp [hno, hn1, hn2]
  rw [hcongr, sumFinInt_add, sumFinInt_add,
      sumFinInt_count_odd_lt g (s - 1) (by omega),
      sumFinInt_indicator_eq p1, sumFinInt_indicator_eq p2]
  have hs1 : 1 ≤ s := by omega
  omega

/-! ### Section 3: Theorem A (`(g - 3) * wtSet wI Z ≤ (3 * (g - 3) + 4) * aI` for Odd `g >= 9`) -/

/-- Convert an `Erdos1111.Walk` back into a `Fin L → V` closed walk in `R4Erdos1111.Graph`. -/
private theorem walk_to_fin_seq' {V : Type} {G : Graph V} {EG : Erdos1111.Graph V}
    (hadj : ∀ u v, EG.adj u v ↔ G.Adj u v) :
    ∀ {L : Nat} {u v : V}, Erdos1111.Walk EG u v L →
      ∃ seq : Fin (L + 1) → V,
        seq ⟨0, Nat.zero_lt_succ L⟩ = u ∧
        seq ⟨L, Nat.lt_succ_self L⟩ = v ∧
        ∀ i : Fin L, G.Adj (seq ⟨i.val, by omega⟩) (seq ⟨i.val + 1, by omega⟩)
  | 0, u, _, .nil _ => ⟨fun _ => u, rfl, rfl, fun i => Fin.elim0 i⟩
  | L + 1, u, v, .cons (w := w) huw rest => by
    obtain ⟨seq, h0, hL, hsteps⟩ := walk_to_fin_seq' hadj rest
    refine ⟨fun i => if h : i.val = 0 then u else seq ⟨i.val - 1, by omega⟩, rfl, ?_, ?_⟩
    · simp only [Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]; exact hL
    · intro i
      dsimp only
      by_cases hi : i.val = 0
      · simp only [hi, dite_true, Nat.succ_ne_zero, dite_false, Nat.add_sub_cancel]
        rw [h0]; exact (hadj u w).mp huw
      · simp only [hi, dite_false, Nat.succ_ne_zero, Nat.add_sub_cancel]
        have hs := hsteps ⟨i.val - 1, by omega⟩
        have hcast : (⟨i.val, by omega⟩ : Fin (L + 1)) = ⟨i.val - 1 + 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hcast]; exact hs

private theorem erdos_walk_to_closedWalk' {V : Type} {G : Graph V} {EG : Erdos1111.Graph V}
    (hadj : ∀ u v, EG.adj u v ↔ G.Adj u v)
    {L : Nat} (hL : 0 < L) {u : V} (p : Erdos1111.Walk EG u u L) :
    ∃ w : Fin L → V, IsClosedWalk G L w ∧ w ⟨0, hL⟩ = u := by
  obtain ⟨seq, h0, hEnd, hsteps⟩ := walk_to_fin_seq' hadj p
  refine ⟨fun i => seq ⟨i.val, by omega⟩, ⟨hL, ?_⟩, h0⟩
  intro i
  dsimp only
  by_cases hlast : i.val + 1 < L
  · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hs := hsteps i
    have hfe : (⟨(i.val + 1) % L, by omega⟩ : Fin (L + 1)) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext (by dsimp; exact hmod)
    rw [hfe]; exact hs
  · have heq : i.val + 1 = L := by omega
    have hmod : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
    have hfe : (⟨(i.val + 1) % L, by omega⟩ : Fin (L + 1)) = ⟨0, Nat.zero_lt_succ L⟩ :=
      Fin.ext (by dsimp; exact hmod)
    rw [hfe, h0, ← hEnd]
    have hs := hsteps i
    have hfe2 : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ :=
      Fin.ext (by dsimp; exact heq)
    rw [← hfe2]; exact hs

set_option maxHeartbeats 800000 in
/-- **Theorem A (Odd-Girth-`g` Fractional Coloring Formula for Odd `g >= 9`):**
    If `G ∈ F`, `Z ⊆ Fin n`, and `G[Z]` has a shortest odd closed walk of odd length `g >= 9`,
    then `(g - 3) * wtSet wI Z ≤ (3 * (g - 3) + 4) * aI`. -/
theorem odd_girth_ge9_fractional_le {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (Z : Fin n → Prop) (wI : Fin n → Int) (_hw_nn : ∀ v, 0 ≤ wI v) (aI : Int)
    (ha_ind : ∀ I : Fin n → Prop, (∀ v, I v → Z v) →
      (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wI I ≤ aI)
    {g : Nat} (hg9 : 9 ≤ g) (hg_odd : g % 2 = 1)
    (hg_og : ∀ (L : Nat) (w : Fin L → {v : Fin n // Z v}),
      IsOddClosedWalk { Adj := fun a b => G.Adj a.val b.val, symm := fun h => G.symm h, loopless := fun a => G.loopless a.val } L w →
      g ≤ L)
    (wC : Fin g → {v : Fin n // Z v})
    (hwC : IsClosedWalk { Adj := fun a b => G.Adj a.val b.val, symm := fun h => G.symm h, loopless := fun a => G.loopless a.val } g wC) :
    ((g - 3 : Nat) : Int) * wtSet wI Z ≤ ((3 * (g - 3) + 4 : Nat) : Int) * aI := by
  have hg7 : 7 ≤ g := by omega
  have hgpos : 0 < g := by omega
  let s : Nat := (g - 3) / 2
  have h2s : 2 * s = g - 3 := by omega
  have hs3 : 3 ≤ s := by omega
  let GZr : Graph {v : Fin n // Z v} :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  let GZe : Erdos1111.Graph {v : Fin n // Z v} :=
    { adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  have hEG_og : Erdos1111.OddGirthAtLeast GZe g := by
    intro u L hLodd hLlt p
    have hLpos : 0 < L := by omega
    obtain ⟨w', hcw', _⟩ := erdos_walk_to_closedWalk' (G := GZr) (EG := GZe) (fun _ _ => Iff.rfl) hLpos p
    have hle := hg_og L w' ⟨hLodd, hcw'⟩
    omega
  let C : Erdos1111.ShortestOddCycle GZe g :=
    { g_odd := hg_odd
      g_pos := hgpos
      oddGirth := hEG_og
      v := wC
      adj_next := hwC.2 }
  -- Rest outside N[C] in G[Z] is bipartite since G ∈ F
  let wLift : Fin g → Fin n := fun i => (wC i).val
  have hwLift : IsOddClosedWalk G g wLift := ⟨hg_odd, hgpos, hwC.2⟩
  obtain ⟨fR, hfRb, hfRp⟩ := inClassF_rest_bipartite hF hwLift
  let cR (x : {v : Fin n // Z v}) : Bool := decide (fR x.val = 0)
  have hcR : ∀ u v : {v : Fin n // Z v},
      ¬ Erdos1111.ClosedN GZe (fun y => ∃ i : Fin g, y = C.v i) u →
      ¬ Erdos1111.ClosedN GZe (fun y => ∃ i : Fin g, y = C.v i) v →
      GZe.adj u v → cR u ≠ cR v := by
    intro u v hu hv huv heq
    have hnotC : ∀ x : {v : Fin n // Z v},
        ¬ Erdos1111.ClosedN GZe (fun y => ∃ i : Fin g, y = C.v i) x →
        ¬ ClosedNbhd G (WalkSet wLift) x.val := by
      intro x hx hnb
      apply hx
      rcases hnb with ⟨i, hi⟩ | ⟨a, ⟨i, rfl⟩, hax⟩
      · exact Or.inl ⟨i, Subtype.ext hi⟩
      · exact Or.inr ⟨wC i, ⟨i, rfl⟩, G.symm hax⟩
    have hnu := hnotC u hu
    have hnv := hnotC v hv
    have hbu := hfRb u.val hnu
    have hbv := hfRb v.val hnv
    have hne := hfRp u.val v.val hnu hnv huv
    have hcu : fR u.val = 0 ∨ fR u.val = 1 := by omega
    have hcv : fR v.val = 0 ∨ fR v.val = 1 := by omega
    dsimp only [cR] at heq
    rcases hcu with h1 | h1 <;> rcases hcv with h2 | h2 <;> simp_all
  -- Partition of N_GZe[C] into onC, D_m, S_i (same structure as OddGirthFourColor)
  let onC (x : {v : Fin n // Z v}) : Prop := ∃ i : Fin g, x = C.v i
  let inX (x : {v : Fin n // Z v}) : Prop := ¬ onC x ∧ ∃ i : Fin g, GZe.adj x (C.v i)
  let isD (x : {v : Fin n // Z v}) (m : Fin g) : Prop :=
    inX x ∧ GZe.adj x (C.v ⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩) ∧
            GZe.adj x (C.v ⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩)
  let isS (x : {v : Fin n // Z v}) (i : Fin g) : Prop :=
    inX x ∧ GZe.adj x (C.v i) ∧ ∀ j : Fin g, GZe.adj x (C.v j) → j = i
  have hX_class : ∀ x, inX x → (∃ m : Fin g, isD x m) ∨ (∃ i : Fin g, isS x i) := by
    intro x hx
    obtain ⟨hnoC, i, hi⟩ := hx
    by_cases h2 : ∃ j : Fin g, j ≠ i ∧ GZe.adj x (C.v j)
    · obtain ⟨j, hne, hj⟩ := h2
      left
      have hd := Erdos1111.common_nbr_cycDist C hi hj
      have h_i := i.isLt; have h_j := j.isLt
      have hne' : i.val ≠ j.val := fun e => hne (Fin.ext e.symm)
      rcases hd with h0 | h2' | hm2
      · exfalso; rw [Erdos1111.cycDist_eq_ite h_i h_j] at h0; grind
      · let m : Fin g := ⟨(i.val + 1) % g, Nat.mod_lt _ hgpos⟩
        have hm1 : (⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = i :=
          Fin.ext (Erdos1111.add_sub_mod_eq (by omega) h_i)
        have hm2' : (⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = j :=
          Fin.ext (Erdos1111.add_one_add_one_mod hg7 h_i h_j h2')
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hi, hm2' ▸ hj⟩
      · let m : Fin g := ⟨(j.val + 1) % g, Nat.mod_lt _ hgpos⟩
        have hji : Erdos1111.cycDist g j.val i.val = 2 := by
          rw [Erdos1111.cycDist_eq_ite h_i h_j] at hm2; rw [Erdos1111.cycDist_eq_ite h_j h_i]; grind
        have hm1 : (⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = j :=
          Fin.ext (Erdos1111.add_sub_mod_eq (by omega) h_j)
        have hm2' : (⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = i :=
          Fin.ext (Erdos1111.add_one_add_one_mod hg7 h_j h_i hji)
        exact ⟨m, ⟨hnoC, i, hi⟩, hm1 ▸ hj, hm2' ▸ hi⟩
    · right
      refine ⟨i, ⟨hnoC, i, hi⟩, hi, fun j hj => ?_⟩
      exact Classical.byContradiction fun hne => h2 ⟨j, hne, hj⟩
  have hD_uniq : ∀ x m1 m2, isD x m1 → isD x m2 → m1 = m2 := by
    intro x m1 m2 ⟨_, h1a, h1b⟩ ⟨_, h2a, h2b⟩
    have t1 := Erdos1111.at_most_two_anchors hg7 C h1a h1b h2a
    have t2 := Erdos1111.at_most_two_anchors hg7 C h1a h1b h2b
    apply Fin.ext
    have e1 : (m1.val + g - 1) % g ≠ (m1.val + 1) % g := Erdos1111.doubleton_mid_ne hg7 m1.isLt
    have p1 : (m1.val + g - 1) % g = (m2.val + g - 1) % g ∨ (m1.val + 1) % g = (m2.val + g - 1) % g := by
      rcases t1 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    have p2 : (m1.val + g - 1) % g = (m2.val + 1) % g ∨ (m1.val + 1) % g = (m2.val + 1) % g := by
      rcases t2 with h | h | h
      · exact absurd (congrArg Fin.val h) e1
      · exact Or.inl (congrArg Fin.val h)
      · exact Or.inr (congrArg Fin.val h)
    exact Erdos1111.doubleton_mid_uniq hg7 m1.isLt m2.isLt p1 p2
  have hDS_disj : ∀ x m i, isD x m → isS x i → False := by
    intro x m i ⟨_, h1, h2⟩ ⟨_, _, huniq⟩
    have e1 := huniq _ h1; have e2 := huniq _ h2
    have h12 : (m.val + g - 1) % g = (m.val + 1) % g := congrArg Fin.val (e1.trans e2.symm)
    exact Erdos1111.doubleton_mid_ne hg7 m.isLt h12
  -- Homomorphism phi : N[C] -> Circ(g, {1, 3})
  let phi (x : {v : Fin n // Z v}) : Fin g :=
    if hC : onC x then hC.choose
    else if hD : ∃ m : Fin g, isD x m then hD.choose
    else if hS : ∃ i : Fin g, isS x i then ⟨(hS.choose.val + 1) % g, Nat.mod_lt _ hgpos⟩
    else ⟨0, hgpos⟩
  have hphi_onC : ∀ i : Fin g, phi (C.v i) = i := by
    intro i
    have hon : onC (C.v i) := ⟨i, rfl⟩
    simp only [phi, hon, dite_true]
    exact Erdos1111.cycle_v_inj C hon.choose_spec.symm
  have hphi_D : ∀ x m, isD x m → phi x = m := by
    intro x m hm
    have hexD : ∃ m' : Fin g, isD x m' := ⟨m, hm⟩
    simp only [phi, hm.1.1, dite_false, hexD, dite_true]
    exact hD_uniq x hexD.choose m hexD.choose_spec hm
  have hphi_S : ∀ x i, isS x i → phi x = ⟨(i.val + 1) % g, Nat.mod_lt _ hgpos⟩ := by
    intro x i hi
    have hnoD : ¬ ∃ m : Fin g, isD x m := fun ⟨m, hm⟩ => hDS_disj x m i hm hi
    have hexS : ∃ i' : Fin g, isS x i' := ⟨i, hi⟩
    simp only [phi, hi.1.1, dite_false, hnoD, hexS, dite_true]
    apply Fin.ext; dsimp only
    rw [hi.2.2 hexS.choose hexS.choose_spec.2.1]
  have hphi_hom : ∀ u w, Erdos1111.ClosedN GZe onC u → Erdos1111.ClosedN GZe onC w → GZe.adj u w →
      Erdos1111.cycDist g (phi u).val (phi w).val = 1 ∨
      Erdos1111.cycDist g (phi u).val (phi w).val = 3 ∨
      Erdos1111.cycDist g (phi u).val (phi w).val = g - 3 ∨
      Erdos1111.cycDist g (phi u).val (phi w).val = g - 1 := by
    intro u w hu hw huw
    have hmem : ∀ x, Erdos1111.ClosedN GZe onC x → onC x ∨ inX x := by
      intro x hx
      by_cases hc : onC x
      · exact Or.inl hc
      · right; refine ⟨hc, ?_⟩
        rcases hx with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
        · exact absurd h1 hc
        · exact ⟨i, GZe.symm hy⟩
    have hd_next : ∀ i : Fin g, Erdos1111.cycDist g i.val ((i.val + 1) % g) = 1 := fun i => by
      rw [Erdos1111.cycDist_eq_ite i.isLt (Nat.mod_lt _ hgpos),
          Erdos1111.mod_eq_ite (g := g) (x := i.val + 1) (by omega)]
      have := i.isLt; grind
    have hd_prev : ∀ i : Fin g, Erdos1111.cycDist g i.val ((i.val + g - 1) % g) = g - 1 := fun i => by
      rw [Erdos1111.cycDist_eq_ite i.isLt (Nat.mod_lt _ hgpos),
          Erdos1111.mod_eq_ite (g := g) (x := i.val + g - 1) (by omega)]
      have := i.isLt; grind
    have hd_next_rev : ∀ i : Fin g, Erdos1111.cycDist g ((i.val + 1) % g) i.val = g - 1 := fun i => by
      rw [Erdos1111.cycDist_eq_ite (Nat.mod_lt _ hgpos) i.isLt,
          Erdos1111.mod_eq_ite (g := g) (x := i.val + 1) (by omega)]
      have := i.isLt; grind
    have hd_prev_rev : ∀ i : Fin g, Erdos1111.cycDist g ((i.val + g - 1) % g) i.val = 1 := fun i => by
      rw [Erdos1111.cycDist_eq_ite (Nat.mod_lt _ hgpos) i.isLt,
          Erdos1111.mod_eq_ite (g := g) (x := i.val + g - 1) (by omega)]
      have := i.isLt; grind
    rcases hmem u hu with ⟨i, rfl⟩ | huX
    · rcases hmem w hw with ⟨j, rfl⟩ | hwX
      · rw [hphi_onC i, hphi_onC j]
        rcases Erdos1111.cycle_chordless C huw with h1 | hm1
        · exact Or.inl h1
        · exact Or.inr (Or.inr (Or.inr hm1))
      · rw [hphi_onC i]
        rcases hX_class w hwX with ⟨m, hm⟩ | ⟨j, hj⟩
        · rw [hphi_D w m hm]
          have t := Erdos1111.at_most_two_anchors hg7 C hm.2.1 hm.2.2 (GZe.symm huw)
          rcases t with e | e | e
          · exact absurd (congrArg Fin.val e) (Erdos1111.doubleton_mid_ne hg7 m.isLt)
          · have hmv := (Erdos1111.doubleton_nbr_to_mid hg7 m.isLt i.isLt).1 (congrArg Fin.val e)
            rw [hmv]; exact Or.inl (hd_next i)
          · have hmv := (Erdos1111.doubleton_nbr_to_mid hg7 m.isLt i.isLt).2 (congrArg Fin.val e)
            rw [hmv]; exact Or.inr (Or.inr (Or.inr (hd_prev i)))
        · rw [hphi_S w j hj]
          have e := hj.2.2 i (GZe.symm huw)
          subst e; exact Or.inl (hd_next i)
    · rcases hmem w hw with ⟨j, rfl⟩ | hwX
      · rw [hphi_onC j]
        rcases hX_class u huX with ⟨m, hm⟩ | ⟨i, hi⟩
        · rw [hphi_D u m hm]
          have t := Erdos1111.at_most_two_anchors hg7 C hm.2.1 hm.2.2 huw
          rcases t with e | e | e
          · exact absurd (congrArg Fin.val e) (Erdos1111.doubleton_mid_ne hg7 m.isLt)
          · have hmv := (Erdos1111.doubleton_nbr_to_mid hg7 m.isLt j.isLt).1 (congrArg Fin.val e)
            rw [hmv]; exact Or.inr (Or.inr (Or.inr (hd_next_rev j)))
          · have hmv := (Erdos1111.doubleton_nbr_to_mid hg7 m.isLt j.isLt).2 (congrArg Fin.val e)
            rw [hmv]; exact Or.inl (hd_prev_rev j)
        · rw [hphi_S u i hi]
          have e := hi.2.2 j huw
          subst e; exact Or.inr (Or.inr (Or.inr (hd_next_rev j)))
      · rcases hX_class u huX with ⟨m1, hm1⟩ | ⟨i1, hi1⟩
        · rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
          · rw [hphi_D u m1 hm1, hphi_D w m2 hm2]
            have e1 := Erdos1111.edge_anchors_cycDist hg7 C huw hm1.2.1 hm2.2.1
            have hsh := (Erdos1111.cycDist_shift_same hg9 m1.isLt m2.isLt).1
            dsimp only at e1; rw [hsh] at e1; exact e1
          · rw [hphi_D u m1 hm1, hphi_S w i2 hi2]
            have e1 := Erdos1111.edge_anchors_cycDist hg7 C (GZe.symm huw) hi2.2.1 hm1.2.1
            have e2 := Erdos1111.edge_anchors_cycDist hg7 C (GZe.symm huw) hi2.2.1 hm1.2.2
            dsimp only at e1 e2
            exact Erdos1111.doubleton_to_single_cycDist hg9 m1.isLt i2.isLt e1 e2
        · rcases hX_class w hwX with ⟨m2, hm2⟩ | ⟨i2, hi2⟩
          · rw [hphi_S u i1 hi1, hphi_D w m2 hm2]
            have e1 := Erdos1111.edge_anchors_cycDist hg7 C huw hi1.2.1 hm2.2.1
            have e2 := Erdos1111.edge_anchors_cycDist hg7 C huw hi1.2.1 hm2.2.2
            dsimp only at e1 e2
            exact Erdos1111.single_to_doubleton_cycDist hg9 i1.isLt m2.isLt e1 e2
          · rw [hphi_S u i1 hi1, hphi_S w i2 hi2]
            have e1 := Erdos1111.edge_anchors_cycDist hg7 C huw hi1.2.1 hi2.2.1
            have hsh := (Erdos1111.cycDist_shift_same hg9 i1.isLt i2.isLt).2
            dsimp only; rw [hsh]; exact e1
  -- Three-point attachment window j(r) for every r ∉ N[C]
  have hR_win : ∀ r, ¬ Erdos1111.ClosedN GZe onC r →
      ∃ j : Fin g, ∀ x, Erdos1111.ClosedN GZe onC x → GZe.adj r x →
        (phi x).val = (j.val + g - 1) % g ∨
        (phi x).val = (j.val + 1) % g ∨
        (phi x).val = (j.val + 3) % g := by
    intro r hrR
    let P (p : Fin g) : Prop := ∃ x, GZe.adj r x ∧ GZe.adj x (C.v p)
    have hP_span : ∀ a b : Fin g, P a → P b →
        Erdos1111.cycDist g a.val b.val = 0 ∨ Erdos1111.cycDist g a.val b.val = 2 ∨
        Erdos1111.cycDist g a.val b.val = 4 ∨ Erdos1111.cycDist g a.val b.val = g - 4 ∨
        Erdos1111.cycDist g a.val b.val = g - 2 := by
      intro a b ⟨x1, hr1, hx1⟩ ⟨x2, hr2, hx2⟩
      exact (Erdos1111.two_hop_anchors_cycDist hg7 C hr1 hr2 hx1 hx2).2 hg9
    obtain ⟨j, hj⟩ := Erdos1111.window_exists_ge9 hg9 C.g_odd P hP_span
    refine ⟨j, fun x hxNC hrx => ?_⟩
    have hx_noC : ¬ onC x := fun h => hrR (Or.inr ⟨x, h, GZe.symm hrx⟩)
    have hxX : inX x := by
      refine ⟨hx_noC, ?_⟩
      rcases hxNC with h1 | ⟨y, ⟨i, rfl⟩, hy⟩
      · exact absurd h1 hx_noC
      · exact ⟨i, GZe.symm hy⟩
    rcases hX_class x hxX with ⟨m, hm⟩ | ⟨i, hi⟩
    · rw [hphi_D x m hm]
      have p1 := hj ⟨(m.val + g - 1) % g, Nat.mod_lt _ hgpos⟩ ⟨x, hrx, hm.2.1⟩
      have p2 := hj ⟨(m.val + 1) % g, Nat.mod_lt _ hgpos⟩ ⟨x, hrx, hm.2.2⟩
      dsimp only at p1 p2
      rcases Erdos1111.window_doubleton_mid hg9 j.isLt m.isLt p1 p2 with heq | heq
      · exact Or.inl heq
      · exact Or.inr (Or.inl heq)
    · rw [hphi_S x i hi]
      have pi := hj i ⟨x, hrx, hi.2.1⟩
      rcases pi with hL | hM | hR'
      · exact Or.inl ((Erdos1111.window_single_shift hg9 j.isLt i.isLt).1 hL)
      · exact Or.inr (Or.inl (by dsimp only; rw [hM]))
      · exact Or.inr (Or.inr ((Erdos1111.window_single_shift hg9 j.isLt i.isLt).2 hR'))
  let winJ (r : {v : Fin n // Z v}) : Fin g :=
    if hr : ¬ Erdos1111.ClosedN GZe onC r then (hR_win r hr).choose else ⟨0, hgpos⟩
  have hwinJ_spec : ∀ r, (hr : ¬ Erdos1111.ClosedN GZe onC r) →
      ∀ x, Erdos1111.ClosedN GZe onC x → GZe.adj r x →
        (phi x).val = ((winJ r).val + g - 1) % g ∨
        (phi x).val = ((winJ r).val + 1) % g ∨
        (phi x).val = ((winJ r).val + 3) % g := by
    intro r hr; simp only [winJ, hr]; exact (hR_win r hr).choose_spec
  -- Define the 2g independent sets J_k^(b) and the 2 bipartite classes R_b
  let Rset (b : Bool) (v : Fin n) : Prop :=
    ∃ hv : Z v, ¬ Erdos1111.ClosedN GZe onC ⟨v, hv⟩ ∧ cR ⟨v, hv⟩ = b
  let Jset (k : Fin g) (b : Bool) (v : Fin n) : Prop :=
    ∃ hv : Z v,
      (Erdos1111.ClosedN GZe onC ⟨v, hv⟩ ∧ inSetS g (Erdos1111.cycDist g k.val (phi ⟨v, hv⟩).val)) ∨
      (¬ Erdos1111.ClosedN GZe onC ⟨v, hv⟩ ∧ cR ⟨v, hv⟩ = b ∧
        let t := Erdos1111.cycDist g k.val (((winJ ⟨v, hv⟩).val + g - 1) % g)
        ¬ inSetS g t ∧ ¬ inSetS g ((t + 2) % g) ∧ ¬ inSetS g ((t + 4) % g))
  have hR_le : ∀ b : Bool, wtSet wI (Rset b) ≤ aI := fun b =>
    ha_ind (Rset b) (fun _ h => h.1) (fun u w ⟨hu, hnu, hcu⟩ ⟨hw, hnw, hcw⟩ huw =>
      hcR ⟨u, hu⟩ ⟨w, hw⟩ hnu hnw huw (hcu.trans hcw.symm))
  have hJ_le : ∀ (k : Fin g) (b : Bool), wtSet wI (Jset k b) ≤ aI := by
    intro k b
    apply ha_ind (Jset k b) (fun _ h => h.1)
    intro u w ⟨hu, hJu⟩ ⟨hw, hJw⟩ huw
    have haux_j : ∀ j : Fin g,
        ((j.val + 1) % g = (((j.val + g - 1) % g) + 2) % g) ∧
        ((j.val + 3) % g = (((((j.val + g - 1) % g) + 2) % g) + 2) % g) := fun j => by
      have hj := j.isLt
      constructor
      · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + 1) (by omega),
            Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1) (by omega)]
        by_cases h1 : j.val + g - 1 < g <;> simp only [h1, ↓reduceIte]
        · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 + 2) (by omega)]; grind
        · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 - g + 2) (by omega)]; grind
      · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + 3) (by omega),
            Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1) (by omega)]
        by_cases h1 : j.val + g - 1 < g <;> simp only [h1, ↓reduceIte]
        · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 + 2) (by omega)]
          by_cases h2 : j.val + g - 1 + 2 < g <;> simp only [h2, ↓reduceIte]
          · omega
          · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 + 2 - g + 2) (by omega)]; grind
        · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 - g + 2) (by omega)]
          by_cases h2 : j.val + g - 1 - g + 2 < g <;> simp only [h2, ↓reduceIte]
          · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 - g + 2 + 2) (by omega)]; grind
          · rw [Erdos1111.mod_eq_ite (g := g) (x := j.val + g - 1 - g + 2 - g + 2) (by omega)]; grind
    have hcross : ∀ (x r : {v : Fin n // Z v}),
        Erdos1111.ClosedN GZe onC x → ¬ Erdos1111.ClosedN GZe onC r → GZe.adj r x →
        inSetS g (Erdos1111.cycDist g k.val (phi x).val) →
        (let t := Erdos1111.cycDist g k.val (((winJ r).val + g - 1) % g)
         ¬ inSetS g t ∧ ¬ inSetS g ((t + 2) % g) ∧ ¬ inSetS g ((t + 4) % g)) →
        False := by
      intro x r hx hr hrx hSx ⟨hnt0, hnt2, hnt4⟩
      have hwin := hwinJ_spec r hr x hx hrx
      have ⟨hj1, hj3⟩ := haux_j (winJ r)
      have ha0lt : ((winJ r).val + g - 1) % g < g := Nat.mod_lt _ hgpos
      rcases hwin with h0 | h1 | h3
      · rw [h0] at hSx; exact hnt0 hSx
      · rw [h1, hj1, cycDist_add_two hg9 k.isLt ha0lt] at hSx
        exact hnt2 hSx
      · have hmod2 : ((Erdos1111.cycDist g k.val (((winJ r).val + g - 1) % g) + 2) % g + 2) % g =
            (Erdos1111.cycDist g k.val (((winJ r).val + g - 1) % g) + 4) % g := by
          let t0 := Erdos1111.cycDist g k.val (((winJ r).val + g - 1) % g)
          have htlt : t0 < g := Nat.mod_lt _ hgpos
          change ((t0 + 2) % g + 2) % g = (t0 + 4) % g
          rw [Erdos1111.mod_eq_ite (g := g) (x := t0 + 2) (by omega)]
          by_cases hlt : t0 + 2 < g
          · simp only [hlt, ite_true, Nat.add_assoc]
          · simp only [hlt, ite_false]
            rw [Erdos1111.mod_eq_ite (g := g) (x := t0 + 4) (by omega),
                Erdos1111.mod_eq_ite (g := g) (x := t0 + 2 - g + 2) (by omega)]
            grind
        rw [h3, hj3, cycDist_add_two hg9 k.isLt (Nat.mod_lt _ hgpos),
            cycDist_add_two hg9 k.isLt ha0lt, hmod2] at hSx
        exact hnt4 hSx
    rcases hJu with ⟨hNu, hSu⟩ | ⟨hNu, hcu, htu⟩
    · rcases hJw with ⟨hNw, hSw⟩ | ⟨hNw, hcw, htw⟩
      · have hhom := hphi_hom ⟨u, hu⟩ ⟨w, hw⟩ hNu hNw huw
        have hno := inSetS_no_circ13 hg9 hg_odd (Nat.mod_lt _ hgpos) (Nat.mod_lt _ hgpos) hSu hSw
        have hsh := cycDist_revShift_eq (by omega) k.isLt (phi ⟨w, hw⟩).isLt (phi ⟨u, hu⟩).isLt
        dsimp only [Erdos1111.cycDist] at hno hsh ⊢
        rw [hsh] at hno
        rcases hhom with h1 | h3 | hm3 | hm1
        · exact hno.1 h1
        · exact hno.2.1 h3
        · exact hno.2.2.1 hm3
        · exact hno.2.2.2 hm1
      · exact hcross ⟨u, hu⟩ ⟨w, hw⟩ hNu hNw (G.symm huw) hSu htw
    · rcases hJw with ⟨hNw, hSw⟩ | ⟨hNw, hcw, htw⟩
      · exact hcross ⟨w, hw⟩ ⟨u, hu⟩ hNw hNu huw hSw htu
      · exact hcR ⟨u, hu⟩ ⟨w, hw⟩ hNu hNw huw (hcu.trans hcw.symm)
  -- Double count: ∑_{k} (w(J_k^false) + w(J_k^true)) + (s - 1) * (w(R_false) + w(R_true)) = 2*s * w(Z)
  have hLHS_le : sumFinInt (fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true)) +
      ((s - 1 : Nat) : Int) * (wtSet wI (Rset false) + wtSet wI (Rset true)) ≤
      ((3 * (g - 3) + 4 : Nat) : Int) * aI := by
    have hsumJ : sumFinInt (fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true)) ≤
        (g : Int) * (2 * aI) := by
      have h1 := sumFinInt_le (f := fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true))
        (g := fun _ : Fin g => 2 * aI) (fun k => by have := hJ_le k false; have := hJ_le k true; omega)
      have hconst : ∀ (m : Nat) (c : Int), sumFinInt (fun _ : Fin m => c) = (m : Int) * c := by
        intro m c
        induction m with
        | zero => simp [sumFinInt]
        | succ m ih =>
          simp only [sumFinInt, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
          omega
      rw [hconst g (2 * aI)] at h1
      exact h1
    have hR2 : wtSet wI (Rset false) + wtSet wI (Rset true) ≤ 2 * aI := by
      have := hR_le false; have := hR_le true; omega
    have hs1_nn : 0 ≤ ((s - 1 : Nat) : Int) := Int.natCast_nonneg _
    have hRmul := Int.mul_le_mul_of_nonneg_left hR2 hs1_nn
    have hcoef : (g : Int) * (2 * aI) + ((s - 1 : Nat) : Int) * (2 * aI) =
        ((3 * (g - 3) + 4 : Nat) : Int) * aI := by
      have hval : (g : Int) * 2 + ((s - 1 : Nat) : Int) * 2 = ((3 * (g - 3) + 4 : Nat) : Int) := by omega
      grind
    omega
  have hLHS_eq : sumFinInt (fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true)) +
      ((s - 1 : Nat) : Int) * (wtSet wI (Rset false) + wtSet wI (Rset true)) =
      ((g - 3 : Nat) : Int) * wtSet wI Z := by
    -- Expand wtSet and swap sums over k and v
    have hJswap : sumFinInt (fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true)) =
        sumFinInt (fun v : Fin n =>
          sumFinInt (fun k : Fin g =>
            (if Jset k false v then wI v else 0) + (if Jset k true v then wI v else 0))) := by
      calc sumFinInt (fun k : Fin g => wtSet wI (Jset k false) + wtSet wI (Jset k true))
          = sumFinInt (fun k : Fin g => sumFinInt (fun v : Fin n =>
              (if Jset k false v then wI v else 0) + (if Jset k true v then wI v else 0))) := by
            apply sumFinInt_congr; intro k; unfold wtSet; rw [← sumFinInt_add]
            apply sumFinInt_congr; intro v
            by_cases h1 : Jset k false v <;> by_cases h2 : Jset k true v <;> simp [h1, h2]
        _ = _ := sumFinInt_comm _
    have hRexpand : ((s - 1 : Nat) : Int) * (wtSet wI (Rset false) + wtSet wI (Rset true)) =
        sumFinInt (fun v : Fin n =>
          ((s - 1 : Nat) : Int) * ((if Rset false v then wI v else 0) + (if Rset true v then wI v else 0))) := by
      unfold wtSet
      rw [← sumFinInt_add, ← sumFinInt_mul_left]
      apply sumFinInt_congr; intro v
      by_cases h1 : Rset false v <;> by_cases h2 : Rset true v <;> simp [h1, h2]
    rw [hJswap, hRexpand, ← sumFinInt_add]
    unfold wtSet
    rw [← sumFinInt_mul_left]
    apply sumFinInt_congr; intro v
    by_cases hv : Z v
    · simp only [hv, ↓reduceIte]
      by_cases hNC : Erdos1111.ClosedN GZe onC ⟨v, hv⟩
      · have hRf : ¬ Rset false v := fun h => h.2.1 hNC
        have hRt : ¬ Rset true v := fun h => h.2.1 hNC
        simp only [hRf, hRt, ↓reduceIte, Int.add_zero, Int.mul_zero]
        have hJeq : ∀ k : Fin g, ∀ b : Bool,
            Jset k b v ↔ inSetS g (Erdos1111.cycDist g k.val (phi ⟨v, hv⟩).val) := fun k b => by
          constructor
          · rintro ⟨_, ⟨_, hS⟩ | ⟨hno, _⟩⟩
            · exact hS
            · exact (hno hNC).elim
          · intro hS; exact ⟨hv, Or.inl ⟨hNC, hS⟩⟩
        have hsum_v : sumFinInt (fun k : Fin g =>
            (if Jset k false v then wI v else 0) + (if Jset k true v then wI v else 0)) =
            (2 * sumFinInt (fun k : Fin g =>
              if inSetS g (Erdos1111.cycDist g k.val (phi ⟨v, hv⟩).val) then (1 : Int) else 0)) * wI v := by
          rw [← sumFinInt_mul_left, ← sumFinInt_mul_right]
          apply sumFinInt_congr; intro k
          have hf := hJeq k false; have ht := hJeq k true
          by_cases h : inSetS g (Erdos1111.cycDist g k.val (phi ⟨v, hv⟩).val)
          · have h1 : Jset k false v := hf.mpr h
            have h2 : Jset k true v := ht.mpr h
            simp only [h, h1, h2, ↓reduceIte]; omega
          · have h1 : ¬ Jset k false v := fun x => h (hf.mp x)
            have h2 : ¬ Jset k true v := fun x => h (ht.mp x)
            simp only [h, h1, h2, ↓reduceIte]; omega
        rw [hsum_v]
        have hcnt : sumFinInt (fun k : Fin g =>
            if inSetS g (Erdos1111.cycDist g k.val (phi ⟨v, hv⟩).val) then (1 : Int) else 0) = (s : Int) := by
          let a := (phi ⟨v, hv⟩).val
          have ha : a < g := (phi ⟨v, hv⟩).isLt
          have hbij := sumFinInt_bijection (revShift hgpos a) (revShift hgpos a)
            (revShift_invol hgpos ha) (revShift_invol hgpos ha)
            (fun r : Fin g => if inSetS g r.val then (1 : Int) else 0)
          have hcongr : sumFinInt (fun k : Fin g =>
              if inSetS g (Erdos1111.cycDist g k.val a) then (1 : Int) else 0) =
              sumFinInt (fun k : Fin g => if inSetS g (revShift hgpos a k).val then (1 : Int) else 0) :=
            sumFinInt_congr fun k => by
              by_cases h : inSetS g (Erdos1111.cycDist g k.val a)
              · have h' : inSetS g (revShift hgpos a k).val := h
                simp only [h, h', ↓reduceIte]
              · have h' : ¬ inSetS g (revShift hgpos a k).val := h
                simp only [h, h', ↓reduceIte]
          exact hcongr.trans (hbij.trans (count_inSetS hg9 hg_odd))
        rw [hcnt]
        have h2sI : (2 * (s : Int)) = ((g - 3 : Nat) : Int) := by omega
        rw [h2sI]
      · -- v ∈ R (outside N[C])
        let goodT (t : Nat) : Prop := ¬ inSetS g t ∧ ¬ inSetS g ((t + 2) % g) ∧ ¬ inSetS g ((t + 4) % g)
        have hJeq : ∀ k : Fin g, ∀ b : Bool,
            Jset k b v ↔ (cR ⟨v, hv⟩ = b ∧
              goodT (Erdos1111.cycDist g k.val (((winJ ⟨v, hv⟩).val + g - 1) % g))) := fun k b => by
          constructor
          · rintro ⟨_, ⟨hC', _⟩ | ⟨_, hcb, ht⟩⟩
            · exact (hNC hC').elim
            · exact ⟨hcb, ht⟩
          · rintro ⟨hcb, ht⟩; exact ⟨hv, Or.inr ⟨hNC, hcb, ht⟩⟩
        have hsum_v : sumFinInt (fun k : Fin g =>
            (if Jset k false v then wI v else 0) + (if Jset k true v then wI v else 0)) =
            sumFinInt (fun k : Fin g =>
              if goodT (Erdos1111.cycDist g k.val (((winJ ⟨v, hv⟩).val + g - 1) % g)) then (1 : Int) else 0) * wI v := by
          rw [← sumFinInt_mul_right]
          apply sumFinInt_congr; intro k
          have hf := hJeq k false; have ht := hJeq k true
          cases hcv : cR ⟨v, hv⟩
          · have hnt : ¬ Jset k true v := fun x => by have := (ht.mp x).1; simp [hcv] at this
            simp only [hnt, ↓reduceIte, Int.add_zero]
            by_cases h : goodT (Erdos1111.cycDist g k.val (((winJ ⟨v, hv⟩).val + g - 1) % g))
            · have h1 : Jset k false v := hf.mpr ⟨hcv, h⟩
              simp only [h, h1, ↓reduceIte, Int.one_mul]
            · have hnf : ¬ Jset k false v := fun x => h (hf.mp x).2
              simp only [h, hnf, ↓reduceIte, Int.zero_mul]
          · have hnf : ¬ Jset k false v := fun x => by have := (hf.mp x).1; simp [hcv] at this
            simp only [hnf, ↓reduceIte, Int.zero_add]
            by_cases h : goodT (Erdos1111.cycDist g k.val (((winJ ⟨v, hv⟩).val + g - 1) % g))
            · have h1 : Jset k true v := ht.mpr ⟨hcv, h⟩
              simp only [h, h1, ↓reduceIte, Int.one_mul]
            · have hnt : ¬ Jset k true v := fun x => h (ht.mp x).2
              simp only [h, hnt, ↓reduceIte, Int.zero_mul]
        have hRsum_v : (if Rset false v then wI v else 0) + (if Rset true v then wI v else 0) = wI v := by
          cases hcv : cR ⟨v, hv⟩
          · have h1 : Rset false v := ⟨hv, hNC, hcv⟩
            have h2 : ¬ Rset true v := fun h => by have hc := h.2.2; simp [hcv] at hc
            simp only [h1, h2, ↓reduceIte, Int.add_zero]
          · have h1 : ¬ Rset false v := fun h => by have hc := h.2.2; simp [hcv] at hc
            have h2 : Rset true v := ⟨hv, hNC, hcv⟩
            simp only [h1, h2, ↓reduceIte, Int.zero_add]
        rw [hsum_v, hRsum_v]
        let a := ((winJ ⟨v, hv⟩).val + g - 1) % g
        have ha : a < g := Nat.mod_lt _ hgpos
        have hcnt : sumFinInt (fun k : Fin g =>
            if goodT (Erdos1111.cycDist g k.val a) then (1 : Int) else 0) = (s : Int) + 1 := by
          have hbij := sumFinInt_bijection (revShift hgpos a) (revShift hgpos a)
            (revShift_invol hgpos ha) (revShift_invol hgpos ha)
            (fun t : Fin g => if goodT t.val then (1 : Int) else 0)
          have hcongr : sumFinInt (fun k : Fin g => if goodT (Erdos1111.cycDist g k.val a) then (1 : Int) else 0) =
              sumFinInt (fun k : Fin g => if goodT (revShift hgpos a k).val then (1 : Int) else 0) :=
            sumFinInt_congr fun k => by
              by_cases h : goodT (Erdos1111.cycDist g k.val a)
              · have h' : goodT (revShift hgpos a k).val := h
                simp only [h, h', ↓reduceIte]
              · have h' : ¬ goodT (revShift hgpos a k).val := h
                simp only [h, h', ↓reduceIte]
          have hbase : sumFinInt (fun t : Fin g => if goodT t.val then (1 : Int) else 0) = (s : Int) + 1 :=
            count_triple_avoid hg9 hg_odd
          exact hcongr.trans (hbij.trans hbase)
        rw [hcnt]
        have htot : ((s : Int) + 1) + ((s - 1 : Nat) : Int) = ((g - 3 : Nat) : Int) := by omega
        calc (((s : Int) + 1) * wI v + ((s - 1 : Nat) : Int) * wI v)
            = (((s : Int) + 1) + ((s - 1 : Nat) : Int)) * wI v := (Int.add_mul _ _ _).symm
          _ = ((g - 3 : Nat) : Int) * wI v := by rw [htot]
    · -- ¬ Z v
      have hRf : ¬ Rset false v := fun h => hv h.1
      have hRt : ¬ Rset true v := fun h => hv h.1
      simp only [hv, hRf, hRt, ↓reduceIte, Int.add_zero, Int.mul_zero]
      refine (sumFinInt_congr fun k => ?_).trans sumFinInt_zero
      have h1 : ¬ Jset k false v := fun h => hv h.1
      have h2 : ¬ Jset k true v := fun h => hv h.1
      simp [h1, h2]
  omega

/-! ### Section 4: Unified `{C_3, C_5}`-Free Bounded-Degree Weight Collapse (Theorem B(2) & Lemma 6) -/

/-- Helper: weight of the closed neighborhood of an odd closed walk `wC : Fin g → {v // Z v}`
    is at most `g * dMax` if every vertex in `Z` has weighted degree `≤ dMax` inside `Z`. -/
private theorem wtSet_closedN_walk_le {n g : Nat} {G : Graph (Fin n)} {Z : Fin n → Prop}
    {wI : Fin n → Int} (hw_nn : ∀ v, 0 ≤ wI v)
    (wC : Fin g → {v : Fin n // Z v}) (hwC : IsClosedWalk { Adj := fun a b => G.Adj a.val b.val, symm := fun h => G.symm h, loopless := fun a => G.loopless a.val } g wC)
    (dMax : Int) (hd_le : ∀ z, Z z → wtSet wI (fun u => Z u ∧ G.Adj z u) ≤ dMax) :
    wtSet wI (fun u => Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤ (g : Int) * dMax := by
  have hcov : ∀ u, (Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) →
      ∃ i : Fin g, Z u ∧ G.Adj (wC i).val u := by
    intro u ⟨hZu, hnb⟩
    rcases hnb with ⟨i, rfl⟩ | ⟨a, ⟨i, rfl⟩, hau⟩
    · have hgpos : 0 < g := hwC.1
      let prev : Fin g := ⟨(i.val + g - 1) % g, Nat.mod_lt _ hgpos⟩
      have hstep := hwC.2 prev
      have hnext : (⟨(prev.val + 1) % g, Nat.mod_lt _ hgpos⟩ : Fin g) = i := by
        apply Fin.ext; dsimp only [prev]
        have hi := i.isLt
        by_cases h0 : i.val = 0
        · simp only [h0, Nat.zero_add, Nat.mod_eq_of_lt (show g - 1 < g by omega)]
          rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
        · have : (i.val + g - 1) % g = i.val - 1 := by
            have heq : i.val + g - 1 = (i.val - 1) + g := by omega
            rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
      rw [hnext] at hstep
      exact ⟨prev, hZu, hstep⟩
    · exact ⟨i, hZu, G.symm hau⟩
  have h1 : wtSet wI (fun u => Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤
      sumFinInt (fun i : Fin g => wtSet wI (fun u => Z u ∧ G.Adj (wC i).val u)) := by
    unfold wtSet
    rw [sumFinInt_comm]
    apply sumFinInt_le; intro u
    by_cases h : Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u
    · simp only [h]
      obtain ⟨i0, hi0⟩ := hcov u h
      have hle := sumFinInt_le_of_mem (f := fun i : Fin g => if Z u ∧ G.Adj (wC i).val u then wI u else 0)
        (fun i => by by_cases h' : Z u ∧ G.Adj (wC i).val u <;> simp [h', hw_nn u]) i0
      simp only [hi0] at hle
      exact hle
    · simp only [h, ↓reduceIte]
      exact sumFinInt_nonneg fun i => by by_cases h' : Z u ∧ G.Adj (wC i).val u <;> simp [h', hw_nn u]
  have h2 : sumFinInt (fun i : Fin g => wtSet wI (fun u => Z u ∧ G.Adj (wC i).val u)) ≤ (g : Int) * dMax := by
    have hle := sumFinInt_le (fun i : Fin g => hd_le (wC i).val (wC i).property)
    have hconst : ∀ (m : Nat) (c : Int), sumFinInt (fun _ : Fin m => c) = (m : Int) * c := by
      intro m c; induction m with
      | zero => simp [sumFinInt]
      | succ m ih => simp only [sumFinInt, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]; omega
    rw [hconst g dMax] at hle
    exact hle
  omega

/-- **Theorem B(2) (`113 * W_Z ≤ 406 * aI`):**
    If `Z` contains no `C_5` and every `z ∈ Z` satisfies `113 * d_Z(z) ≤ 20 * aI`,
    then `113 * wtSet wI Z ≤ 406 * aI`. -/
theorem theoremB2_WZ_cap {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (Z : Fin n → Prop) (wI : Fin n → Int) (hw_nn : ∀ v, 0 ≤ wI v) (aI : Int) (ha_nn : 0 ≤ aI)
    (ha_ind : ∀ I : Fin n → Prop, (∀ v, I v → Z v) →
      (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wI I ≤ aI)
    (hnoC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, Z (c i)) → False)
    (hd_cap : ∀ z, Z z → 113 * wtSet wI (fun u => Z u ∧ G.Adj z u) ≤ 20 * aI) :
    113 * wtSet wI Z ≤ 406 * aI := by
  let GZr : Graph {v : Fin n // Z v} :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  by_cases hbip : Colorable GZr 2
  · obtain ⟨f, hfb, hfp⟩ := hbip
    have hcol : ColorableOn G Z 2 := by
      refine ⟨fun v => if hv : Z v then f ⟨v, hv⟩ else 0, ?_, ?_⟩
      · intro v hv; simp only [hv, dite_true]; exact hfb ⟨v, hv⟩ trivial
      · intro u w hu hw huw; simp only [hu, hw, dite_true]; exact hfp ⟨u, hu⟩ ⟨w, hw⟩ trivial trivial huw
    have h2 : wtSet wI Z ≤ 2 * aI := by simpa using wtSet_le_of_colorableOn hw_nn hcol ha_ind
    omega
  · obtain ⟨g, hg_odd, hg_og, wC, hwC⟩ := exists_shortest_odd_walk_of_not_2colorable hbip
    have hg_ge7 : 7 ≤ g := by
      have hg3 : g ≥ 3 := isOddClosedWalk_ge_three ⟨hg_odd, hwC⟩
      by_cases h3 : g = 3
      · subst h3
        have h01 := hwC.2 ⟨0, by decide⟩
        have h12 := hwC.2 ⟨1, by decide⟩
        have h20 := hwC.2 ⟨2, by decide⟩
        exact (hF.1 (wC ⟨0, by decide⟩).val (wC ⟨1, by decide⟩).val (wC ⟨2, by decide⟩).val
          h01 h12 (G.symm h20)).elim
      · by_cases h5 : g = 5
        · subst h5
          let c5 : Fin 5 → Fin n := fun i => (wC i).val
          have hc5 : IsC5 G c5 := isC5_iff_isClosedWalk5.mpr ⟨by decide, fun i => hwC.2 i⟩
          exact (hnoC5 c5 hc5 (fun i => (wC i).property)).elim
        · omega
    by_cases hsmall : g ≤ 9
    · -- g ∈ {7, 9}: N_Z[C_g] has weight ≤ g * (20/113) * aI ≤ (180/113) * aI; rest is bipartite ≤ 2*aI
      have hmul := wtSet_closedN_walk_le (wI := fun v => 113 * wI v)
        (fun v => Int.mul_nonneg (by decide) (hw_nn v)) wC hwC (20 * aI) (fun z hz => by
          have hsc : wtSet (fun v => 113 * wI v) (fun u => Z u ∧ G.Adj z u) =
              113 * wtSet wI (fun u => Z u ∧ G.Adj z u) := by
            unfold wtSet; rw [← sumFinInt_mul_left]
            apply sumFinInt_congr; intro u
            by_cases h : Z u ∧ G.Adj z u <;> simp [h]
          rw [hsc]; exact hd_cap z hz)
      have hN113 : 113 * wtSet wI (fun u => Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤
          (g : Int) * (20 * aI) := by
        have heq : wtSet (fun v => 113 * wI v) (fun u => Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) =
            113 * wtSet wI (fun u => Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) := by
          unfold wtSet; rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          by_cases h : Z u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u <;> simp [h]
        rw [← heq]; exact hmul
      have hRest : wtSet wI (fun u => Z u ∧ ¬ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤ 2 * aI := by
        obtain ⟨f, hfb, hfp⟩ := inClassF_rest_bipartite hF ⟨hg_odd, hwC.1, hwC.2⟩
        have hcol2 : ColorableOn G (fun u => Z u ∧ ¬ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) 2 :=
          ⟨f, fun u hu => hfb u hu.2, fun u v hu hv huv => hfp u v hu.2 hv.2 huv⟩
        simpa using wtSet_le_of_colorableOn hw_nn hcol2 (fun I hI hIind =>
          ha_ind I (fun v hv => (hI v hv).1) hIind)
      have hpart := wtSet_partition wI Z (ClosedNbhd G (WalkSet (fun i => (wC i).val)))
      have hg_le9 : (g : Int) ≤ 9 := by omega
      have hprod : (g : Int) * (20 * aI) ≤ 9 * (20 * aI) :=
        Int.mul_le_mul_of_nonneg_right hg_le9 (by omega)
      omega
    · -- g ≥ 11: Theorem A gives (g - 3) * W_Z ≤ (3*(g - 3) + 4) * aI ⇒ 2 * W_Z ≤ 7 * aI
      have hg11 : 11 ≤ g := by omega
      have hA := odd_girth_ge9_fractional_le G hF Z wI hw_nn aI ha_ind (by omega) hg_odd hg_og wC hwC
      have hW_nn : 0 ≤ wtSet wI Z := wtSet_nonneg hw_nn Z
      -- 8 * (3*(g-3) + 4) ≤ 28 * (g - 3) since g - 3 ≥ 8 => 4*8 = 32 ≤ 4*(g-3)
      have h1 : 8 * (((g - 3 : Nat) : Int) * wtSet wI Z) ≤ 8 * (((3 * (g - 3) + 4 : Nat) : Int) * aI) := by omega
      have h2 : 8 * (((3 * (g - 3) + 4 : Nat) : Int) * aI) ≤ 28 * (((g - 3 : Nat) : Int) * aI) := by
        have hc : 8 * ((3 * (g - 3) + 4 : Nat) : Int) ≤ 28 * ((g - 3 : Nat) : Int) := by omega
        have hm := Int.mul_le_mul_of_nonneg_right hc ha_nn
        grind
      have hpos : (0 : Int) < ((g - 3 : Nat) : Int) := by omega
      have hdiff : 0 ≤ ((g - 3 : Nat) : Int) * (28 * aI - 8 * wtSet wI Z) := by grind
      have h72 : 8 * wtSet wI Z ≤ 28 * aI := by
        apply Classical.byContradiction; intro hgt
        have hneg : 28 * aI - 8 * wtSet wI Z < 0 := by omega
        have : ((g - 3 : Nat) : Int) * (28 * aI - 8 * wtSet wI Z) < 0 :=
          Int.mul_neg_of_pos_of_neg hpos hneg
        omega
      omega

/-- **Lemma 6 Helper (`3 * wtSet wI Z_lo ≤ 10 * aI`):**
    If `Z_lo` contains no `C_5` and every `z ∈ Z_lo` satisfies `10 * d_{Z_lo}(z) ≤ aI`,
    then `3 * wtSet wI Z_lo ≤ 10 * aI`. -/
theorem lemma6_Zlo_cap {n : Nat} (G : Graph (Fin n)) (hF : InClassF G)
    (Zlo : Fin n → Prop) (wI : Fin n → Int) (hw_nn : ∀ v, 0 ≤ wI v) (aI : Int) (ha_nn : 0 ≤ aI)
    (ha_ind : ∀ I : Fin n → Prop, (∀ v, I v → Zlo v) →
      (∀ u v, I u → I v → ¬ G.Adj u v) → wtSet wI I ≤ aI)
    (hnoC5 : ∀ c : Fin 5 → Fin n, IsC5 G c → (∀ i, Zlo (c i)) → False)
    (hd_cap : ∀ z, Zlo z → 10 * wtSet wI (fun u => Zlo u ∧ G.Adj z u) ≤ aI) :
    3 * wtSet wI Zlo ≤ 10 * aI := by
  let GZr : Graph {v : Fin n // Zlo v} :=
    { Adj := fun a b => G.Adj a.val b.val
      symm := fun h => G.symm h
      loopless := fun a => G.loopless a.val }
  by_cases hbip : Colorable GZr 2
  · obtain ⟨f, hfb, hfp⟩ := hbip
    have hcol : ColorableOn G Zlo 2 := by
      refine ⟨fun v => if hv : Zlo v then f ⟨v, hv⟩ else 0, ?_, ?_⟩
      · intro v hv; simp only [hv, dite_true]; exact hfb ⟨v, hv⟩ trivial
      · intro u w hu hw huw; simp only [hu, hw, dite_true]; exact hfp ⟨u, hu⟩ ⟨w, hw⟩ trivial trivial huw
    have h2 : wtSet wI Zlo ≤ 2 * aI := by simpa using wtSet_le_of_colorableOn hw_nn hcol ha_ind
    omega
  · obtain ⟨g, hg_odd, hg_og, wC, hwC⟩ := exists_shortest_odd_walk_of_not_2colorable hbip
    have hg_ge7 : 7 ≤ g := by
      have hg3 : g ≥ 3 := isOddClosedWalk_ge_three ⟨hg_odd, hwC⟩
      by_cases h3 : g = 3
      · subst h3
        have h01 := hwC.2 ⟨0, by decide⟩
        have h12 := hwC.2 ⟨1, by decide⟩
        have h20 := hwC.2 ⟨2, by decide⟩
        exact (hF.1 (wC ⟨0, by decide⟩).val (wC ⟨1, by decide⟩).val (wC ⟨2, by decide⟩).val
          h01 h12 (G.symm h20)).elim
      · by_cases h5 : g = 5
        · subst h5
          let c5 : Fin 5 → Fin n := fun i => (wC i).val
          have hc5 : IsC5 G c5 := isC5_iff_isClosedWalk5.mpr ⟨by decide, fun i => hwC.2 i⟩
          exact (hnoC5 c5 hc5 (fun i => (wC i).property)).elim
        · omega
    by_cases hsmall : g ≤ 13
    · have hmul := wtSet_closedN_walk_le (wI := fun v => 10 * wI v)
        (fun v => Int.mul_nonneg (by decide) (hw_nn v)) wC hwC aI (fun z hz => by
          have hsc : wtSet (fun v => 10 * wI v) (fun u => Zlo u ∧ G.Adj z u) =
              10 * wtSet wI (fun u => Zlo u ∧ G.Adj z u) := by
            unfold wtSet; rw [← sumFinInt_mul_left]
            apply sumFinInt_congr; intro u
            by_cases h : Zlo u ∧ G.Adj z u <;> simp [h]
          rw [hsc]; exact hd_cap z hz)
      have hN10 : 10 * wtSet wI (fun u => Zlo u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤
          (g : Int) * aI := by
        have heq : wtSet (fun v => 10 * wI v) (fun u => Zlo u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) =
            10 * wtSet wI (fun u => Zlo u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) := by
          unfold wtSet; rw [← sumFinInt_mul_left]
          apply sumFinInt_congr; intro u
          by_cases h : Zlo u ∧ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u <;> simp [h]
        rw [← heq]; exact hmul
      have hRest : wtSet wI (fun u => Zlo u ∧ ¬ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) ≤ 2 * aI := by
        obtain ⟨f, hfb, hfp⟩ := inClassF_rest_bipartite hF ⟨hg_odd, hwC.1, hwC.2⟩
        have hcol2 : ColorableOn G (fun u => Zlo u ∧ ¬ ClosedNbhd G (WalkSet (fun i => (wC i).val)) u) 2 :=
          ⟨f, fun u hu => hfb u hu.2, fun u v hu hv huv => hfp u v hu.2 hv.2 huv⟩
        simpa using wtSet_le_of_colorableOn hw_nn hcol2 (fun I hI hIind =>
          ha_ind I (fun v hv => (hI v hv).1) hIind)
      have hpart := wtSet_partition wI Zlo (ClosedNbhd G (WalkSet (fun i => (wC i).val)))
      have hg_le13 : (g : Int) ≤ 13 := by omega
      have hprod : (g : Int) * aI ≤ 13 * aI := Int.mul_le_mul_of_nonneg_right hg_le13 ha_nn
      omega
    · -- g ≥ 15: Theorem A gives (g - 3) * W_Zlo ≤ (3*(g - 3) + 4) * aI ⇒ 3 * W_Zlo ≤ 10 * aI
      have hg15 : 15 ≤ g := by omega
      have hA := odd_girth_ge9_fractional_le G hF Zlo wI hw_nn aI ha_ind (by omega) hg_odd hg_og wC hwC
      have h1 : 3 * (((g - 3 : Nat) : Int) * wtSet wI Zlo) ≤ 3 * (((3 * (g - 3) + 4 : Nat) : Int) * aI) := by omega
      have h2 : 3 * (((3 * (g - 3) + 4 : Nat) : Int) * aI) ≤ 10 * (((g - 3 : Nat) : Int) * aI) := by
        have hc : 3 * ((3 * (g - 3) + 4 : Nat) : Int) ≤ 10 * ((g - 3 : Nat) : Int) := by omega
        have hm := Int.mul_le_mul_of_nonneg_right hc ha_nn
        grind
      have hpos : (0 : Int) < ((g - 3 : Nat) : Int) := by omega
      have hdiff : 0 ≤ ((g - 3 : Nat) : Int) * (10 * aI - 3 * wtSet wI Zlo) := by grind
      apply Classical.byContradiction; intro hgt
      have hneg : 10 * aI - 3 * wtSet wI Zlo < 0 := by omega
      have : ((g - 3 : Nat) : Int) * (10 * aI - 3 * wtSet wI Zlo) < 0 :=
        Int.mul_neg_of_pos_of_neg hpos hneg
      omega

end R4Erdos1111

end
