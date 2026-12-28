module
public import R4Erdos1111.C5Reduction

/-
  R4Erdos1111.WalksAndBipartite — zero-Mathlib, Lean 4.35.0 core only.

  Foundational odd-walk, simple-odd-cycle, class F / class S definitions,
  cycle extraction from odd closed walks, universe-polymorphic König's
  bipartite theorem, and shortest odd cycle existence.

  All results work for arbitrary (not necessarily finite) vertex types `V`.
-/

@[expose] public section


universe u

namespace R4Erdos1111

variable {V : Type u}

/-- Closed walk of length `L > 0` in `G`: `w 0 ~ w 1 ~ ... ~ w (L-1) ~ w 0`. -/
def IsClosedWalk (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L > 0 ∧ ∀ i : Fin L,
    G.Adj (w i) (w ⟨(i.val + 1) % L, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩)

/-- Closed walk of odd length. -/
def IsOddClosedWalk (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L % 2 = 1 ∧ IsClosedWalk G L w

/-- Simple cycle of length `L ≥ 3` (injective closed walk). -/
def IsSimpleCycle (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L ≥ 3 ∧ IsClosedWalk G L w ∧ ∀ i j : Fin L, w i = w j → i = j

/-- Simple odd cycle of length `L`. -/
def IsOddCycle (G : Graph V) (L : Nat) (w : Fin L → V) : Prop :=
  L % 2 = 1 ∧ IsSimpleCycle G L w

/-- Vertex set visited by a walk `w`. -/
def WalkSet {L : Nat} (w : Fin L → V) (u : V) : Prop :=
  ∃ i : Fin L, u = w i

/-- Closed neighbourhood `N_G[A] = A ∪ N_G(A)`. -/
def ClosedNbhd (G : Graph V) (A : V → Prop) (u : V) : Prop :=
  A u ∨ ∃ a : V, A a ∧ G.Adj u a

/-- Two vertex sets are anticomplete: disjoint and with no edges between them. -/
def Anticomplete (G : Graph V) (A B : V → Prop) : Prop :=
  (∀ u, A u → ¬ B u) ∧ (∀ u v, A u → B v → ¬ G.Adj u v)

/-- Erdős #1111 class `F`: triangle-free graphs with no two anticomplete simple odd cycles. -/
def InClassF (G : Graph V) : Prop :=
  TriangleFree G ∧
  ∀ L1 L2 (c1 : Fin L1 → V) (c2 : Fin L2 → V),
    IsOddCycle G L1 c1 → IsOddCycle G L2 c2 →
    ¬ Anticomplete G (WalkSet c1) (WalkSet c2)

/-- Mycielski-lift class `S`: triangle-free graphs where `H - N_H[C]` is edgeless for every
simple odd cycle `C`. -/
def InClassS (H : Graph V) : Prop :=
  TriangleFree H ∧
  ∀ L (c : Fin L → V), IsOddCycle H L c →
    ∀ u v, ¬ ClosedNbhd H (WalkSet c) u → ¬ ClosedNbhd H (WalkSet c) v → ¬ H.Adj u v

/-- `G` has odd girth at least `L`: no odd closed walk of length `< L`. -/
def OddGirthAtLeast (G : Graph V) (L : Nat) : Prop :=
  ∀ L' (w : Fin L' → V), IsOddClosedWalk G L' w → L ≤ L'

/-! ## Basic equivalences -/

theorem isC5_iff_isClosedWalk5 {G : Graph V} {c : Fin 5 → V} :
    IsC5 G c ↔ IsClosedWalk G 5 c := by
  constructor
  · intro h
    refine ⟨by omega, fun i => ?_⟩
    have heq : (⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) = i + 1 := by
      apply Fin.ext; rfl
    rw [heq]; exact h i
  · intro ⟨_, h⟩ i
    have heq : i + 1 = (⟨(i.val + 1) % 5, Nat.mod_lt _ (by omega)⟩ : Fin 5) := by
      apply Fin.ext; rfl
    rw [heq]; exact h i

theorem anticomplete_iff_disjoint_closedNbhd {G : Graph V} {A B : V → Prop} :
    Anticomplete G A B ↔ ∀ v, B v → ¬ ClosedNbhd G A v := by
  constructor
  · intro ⟨hd, he⟩ v hv hnb
    rcases hnb with hA | ⟨a, ha, huv⟩
    · exact hd v hA hv
    · exact he a v ha hv (G.symm huv)
  · intro h
    exact ⟨fun u hu hv => h u hv (Or.inl hu),
           fun u v hu hv huv => h v hv (Or.inr ⟨u, hu, G.symm huv⟩)⟩

theorem anticomplete_symm {G : Graph V} {A B : V → Prop}
    (h : Anticomplete G A B) : Anticomplete G B A :=
  ⟨fun u hu hv => h.1 u hv hu, fun u v hu hv huv => h.2 v u hv hu (G.symm huv)⟩

theorem closedNbhd_mono {G : Graph V} {A B : V → Prop} (hsub : ∀ u, A u → B u) {u : V} :
    ClosedNbhd G A u → ClosedNbhd G B u := by
  rintro (hA | ⟨a, ha, hadj⟩)
  · exact Or.inl (hsub u hA)
  · exact Or.inr ⟨a, hsub a ha, hadj⟩

theorem isClosedWalk_ge_two {G : Graph V} {L : Nat} {w : Fin L → V} (hw : IsClosedWalk G L w) :
    L ≥ 2 := by
  obtain ⟨hpos, hadj⟩ := hw
  by_cases h1 : L = 1
  · subst h1
    have h0 := hadj ⟨0, hpos⟩
    have hfin : (⟨(0 + 1) % 1, Nat.mod_lt _ (by omega)⟩ : Fin 1) = ⟨0, hpos⟩ := by
      apply Fin.ext; rfl
    rw [hfin] at h0
    exact absurd h0 (G.loopless _)
  · omega

theorem isOddClosedWalk_ge_three {G : Graph V} {L : Nat} {w : Fin L → V}
    (hw : IsOddClosedWalk G L w) : L ≥ 3 := by
  have h2 := isClosedWalk_ge_two hw.2
  have hodd := hw.1
  omega

/-- Every odd closed walk contains a simple odd cycle on a subset of its vertices. -/
theorem oddClosedWalk_has_simple_cycle {G : Graph V} :
    ∀ L (w : Fin L → V), IsOddClosedWalk G L w →
      ∃ L', L' ≤ L ∧ ∃ c : Fin L' → V, IsOddCycle G L' c ∧
        ∀ j : Fin L', ∃ i : Fin L, c j = w i := by
  intro L
  induction L using Nat.strongRecOn with
  | ind L ih =>
    intro w hw
    have hL3 : L ≥ 3 := isOddClosedWalk_ge_three hw
    obtain ⟨hodd, hpos, hadj⟩ := hw
    by_cases hinj : ∀ i j : Fin L, w i = w j → i = j
    · exact ⟨L, Nat.le_refl L, w, ⟨hodd, hL3, ⟨hpos, hadj⟩, hinj⟩, fun j => ⟨j, rfl⟩⟩
    · have hex : ∃ i j : Fin L, i.val < j.val ∧ w i = w j := by
        apply Classical.byContradiction
        intro hno
        apply hinj
        intro i j hij
        by_cases hlt : i.val < j.val
        · exact (hno ⟨i, j, hlt, hij⟩).elim
        · by_cases hgt : j.val < i.val
          · exact (hno ⟨j, i, hgt, hij.symm⟩).elim
          · exact Fin.ext (by omega)
      obtain ⟨i, j, hiltj, hwij⟩ := hex
      let d := j.val - i.val
      have hd_pos : 0 < d := by omega
      have hd_lt : d < L := by omega
      -- First shorter closed walk: indices i, i+1, ..., j-1 (length d)
      let w1 : Fin d → V := fun t => w ⟨i.val + t.val, by omega⟩
      have hw1 : IsClosedWalk G d w1 := by
        refine ⟨hd_pos, fun t => ?_⟩
        by_cases hlast : t.val + 1 < d
        · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlast
          have hstep := hadj ⟨i.val + t.val, by omega⟩
          have hmodL : (i.val + t.val + 1) % L = i.val + t.val + 1 := Nat.mod_eq_of_lt (by omega)
          have heq1 : (⟨(i.val + t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                      ⟨i.val + (t.val + 1) % d, by omega⟩ := by
            apply Fin.ext; simp only [hmodL, hmod]; omega
          simpa only [w1, heq1] using hstep
        · have htlast : t.val + 1 = d := by omega
          have hmod : (t.val + 1) % d = 0 := by rw [htlast]; exact Nat.mod_self d
          have hstep := hadj ⟨i.val + t.val, by omega⟩
          have hmodL : (i.val + t.val + 1) % L = j.val := by
            have : i.val + t.val + 1 = j.val := by omega
            rw [this]; exact Nat.mod_eq_of_lt j.isLt
          have hfin1 : (⟨(i.val + t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j := by
            apply Fin.ext; exact hmodL
          rw [hfin1, ← hwij] at hstep
          have hfin2 : (⟨i.val + (t.val + 1) % d, by omega⟩ : Fin L) = i := by
            apply Fin.ext; simp only [hmod]; omega
          simpa only [w1, hfin2] using hstep
      -- Second shorter closed walk: indices j, j+1, ..., L-1, 0, ..., i-1 (length L - d)
      let d2 := L - d
      have hd2_pos : 0 < d2 := by omega
      have hd2_lt : d2 < L := by omega
      let w2 : Fin d2 → V := fun t => w ⟨(j.val + t.val) % L, Nat.mod_lt _ hpos⟩
      have hw2 : IsClosedWalk G d2 w2 := by
        refine ⟨hd2_pos, fun t => ?_⟩
        by_cases hlast : t.val + 1 < d2
        · have hmod : (t.val + 1) % d2 = t.val + 1 := Nat.mod_eq_of_lt hlast
          have hstep := hadj ⟨(j.val + t.val) % L, Nat.mod_lt _ hpos⟩
          have hmodL : ((j.val + t.val) % L + 1) % L = (j.val + (t.val + 1) % d2) % L := by
            rw [hmod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
          have hfin : (⟨((j.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) =
                      ⟨(j.val + (t.val + 1) % d2) % L, Nat.mod_lt _ hpos⟩ := by
            apply Fin.ext; exact hmodL
          simpa only [w2, hfin] using hstep
        · have htlast : t.val + 1 = d2 := by omega
          have hmod : (t.val + 1) % d2 = 0 := by rw [htlast]; exact Nat.mod_self d2
          have hstep := hadj ⟨(j.val + t.val) % L, Nat.mod_lt _ hpos⟩
          have hsum : j.val + t.val + 1 = i.val + L := by omega
          have hmodL : ((j.val + t.val) % L + 1) % L = i.val := by
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, hsum, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt i.isLt
          have hfin1 : (⟨((j.val + t.val) % L + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = i := by
            apply Fin.ext; exact hmodL
          rw [hfin1, hwij] at hstep
          have hfin2 : (⟨(j.val + (t.val + 1) % d2) % L, Nat.mod_lt _ hpos⟩ : Fin L) = j := by
            apply Fin.ext; simp only [hmod, Nat.add_zero]; exact Nat.mod_eq_of_lt j.isLt
          simpa only [w2, hfin2] using hstep
      -- One of d, d2 is odd
      by_cases hdodd : d % 2 = 1
      · obtain ⟨L', hL'le, c, hc, hsub⟩ := ih d hd_lt w1 ⟨hdodd, hw1⟩
        exact ⟨L', by omega, c, hc, fun t =>
          let ⟨k, hk⟩ := hsub t
          ⟨⟨i.val + k.val, by omega⟩, hk⟩⟩
      · have hd2odd : d2 % 2 = 1 := by omega
        obtain ⟨L', hL'le, c, hc, hsub⟩ := ih d2 hd2_lt w2 ⟨hd2odd, hw2⟩
        exact ⟨L', by omega, c, hc, fun t =>
          let ⟨k, hk⟩ := hsub t
          ⟨⟨(j.val + k.val) % L, Nat.mod_lt _ hpos⟩, hk⟩⟩

/-- Every odd closed walk contradicts a proper 2-colouring on its vertices. -/
theorem not_colorableOn_two_of_oddClosedWalk {G : Graph V} {S : V → Prop} {L : Nat}
    {w : Fin L → V} (hw : IsOddClosedWalk G L w) (hS : ∀ i, S (w i)) :
    ¬ ColorableOn G S 2 := by
  intro ⟨f, hfb, hfp⟩
  obtain ⟨hodd, hpos, hadj⟩ := hw
  have hpar : ∀ t (ht : t < L), f (w ⟨t, ht⟩) = (f (w ⟨0, hpos⟩) + t) % 2 := by
    intro t
    induction t with
    | zero =>
      intro ht
      have h0 := hfb (w ⟨0, hpos⟩) (hS ⟨0, hpos⟩)
      omega
    | succ t ih =>
      intro ht
      have hprev := ih (by omega)
      have hstep := hadj ⟨t, by omega⟩
      have hmod : (t + 1) % L = t + 1 := Nat.mod_eq_of_lt ht
      have hfin : (⟨(t + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨t + 1, ht⟩ := by
        apply Fin.ext; exact hmod
      rw [hfin] at hstep
      have hne := hfp _ _ (hS ⟨t, by omega⟩) (hS ⟨t + 1, ht⟩) hstep
      have hb1 := hfb _ (hS ⟨t, by omega⟩)
      have hb2 := hfb _ (hS ⟨t + 1, ht⟩)
      omega
  have hlast := hpar (L - 1) (by omega)
  have hwrap := hadj ⟨L - 1, by omega⟩
  have hmod : (L - 1 + 1) % L = 0 := by
    have : L - 1 + 1 = L := by omega
    rw [this]; exact Nat.mod_self L
  have hfin : (⟨(L - 1 + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, hpos⟩ := by
    apply Fin.ext; exact hmod
  rw [hfin] at hwrap
  have hne := hfp _ _ (hS ⟨L - 1, by omega⟩) (hS ⟨0, hpos⟩) hwrap
  have hb0 := hfb _ (hS ⟨0, hpos⟩)
  omega

/-! ## Inductive walks and universe-polymorphic König's bipartite theorem -/

/-- A walk of exact length `n` from `u` to `v` staying inside `S`. -/
inductive WalkIn (G : Graph V) (S : V → Prop) : Nat → V → V → Prop where
  | zero {u : V} : S u → WalkIn G S 0 u u
  | step {n : Nat} {u v w : V} : WalkIn G S n u v → S w → G.Adj v w → WalkIn G S (n + 1) u w

theorem WalkIn.start_mem {G : Graph V} {S : V → Prop} {n : Nat} {u v : V}
    (h : WalkIn G S n u v) : S u := by
  induction h with
  | zero hu => exact hu
  | step _ _ _ ih => exact ih

theorem WalkIn.end_mem {G : Graph V} {S : V → Prop} {n : Nat} {u v : V}
    (h : WalkIn G S n u v) : S v := by
  induction h with
  | zero hu => exact hu
  | step _ hw _ _ => exact hw

theorem WalkIn.trans {G : Graph V} {S : V → Prop} {n m : Nat} {u v w : V}
    (h1 : WalkIn G S n u v) (h2 : WalkIn G S m v w) : WalkIn G S (n + m) u w := by
  induction h2 with
  | zero _ => exact h1
  | step _ hz hadj ih => exact WalkIn.step (ih h1) hz hadj

theorem WalkIn.symm {G : Graph V} {S : V → Prop} {n : Nat} {u v : V}
    (h : WalkIn G S n u v) : WalkIn G S n v u := by
  induction h with
  | zero hu => exact WalkIn.zero hu
  | step hprev hw hadj ih =>
    have h1 : WalkIn G S 1 _ _ := WalkIn.step (WalkIn.zero hw) hprev.end_mem (G.symm hadj)
    have h2 := WalkIn.trans h1 ih
    simpa [Nat.add_comm] using h2

theorem WalkIn.to_path {G : Graph V} {S : V → Prop} {n : Nat} {u v : V}
    (h : WalkIn G S n u v) :
    ∃ p : Fin (n + 1) → V, p ⟨0, Nat.zero_lt_succ n⟩ = u ∧ p ⟨n, Nat.lt_succ_self n⟩ = v ∧
      (∀ i, S (p i)) ∧
      (∀ t (ht : t + 1 ≤ n), G.Adj (p ⟨t, by omega⟩) (p ⟨t + 1, by omega⟩)) := by
  induction h with
  | zero hu =>
    exact ⟨fun _ => _, rfl, rfl, fun _ => hu, fun t ht => by omega⟩
  | @step n u a b hprev hb hadj ih =>
    obtain ⟨p, hp0, hpn, hpS, hpadj⟩ := ih
    let q : Fin (n + 2) → V := fun i =>
      if hi : i.val ≤ n then p ⟨i.val, by omega⟩ else b
    refine ⟨q, ?_, ?_, ?_, ?_⟩
    · simp only [q, Nat.zero_le, dite_true]; exact hp0
    · simp only [q, show ¬ (n + 1 ≤ n) by omega, dite_false]
    · intro i
      by_cases hi : i.val ≤ n
      · simp only [q, hi, dite_true]; exact hpS _
      · simp only [q, hi, dite_false]; exact hb
    · intro t ht
      by_cases htn : t + 1 ≤ n
      · have ht0 : t ≤ n := by omega
        simp only [q, ht0, htn, dite_true]
        exact hpadj t htn
      · have hteq : t = n := by omega
        subst hteq
        simp only [q, Nat.le_refl, show ¬ (t + 1 ≤ t) by omega, dite_true, dite_false]
        rw [hpn]; exact hadj

theorem WalkIn.to_closed_walk {G : Graph V} {S : V → Prop} {L : Nat} {u : V}
    (hL : L > 0) (h : WalkIn G S L u u) :
    ∃ w : Fin L → V, IsClosedWalk G L w ∧ ∀ i, S (w i) := by
  obtain ⟨p, hp0, hpL, hpS, hpadj⟩ := h.to_path
  let w : Fin L → V := fun i => p ⟨i.val, by omega⟩
  refine ⟨w, ⟨hL, fun i => ?_⟩, fun i => hpS _⟩
  by_cases hlast : i.val + 1 < L
  · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
    have hfin : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨i.val + 1, hlast⟩ := by
      apply Fin.ext; exact hmod
    rw [hfin]
    exact hpadj i.val (by omega)
  · have hilast : i.val + 1 = L := by omega
    have hmod : (i.val + 1) % L = 0 := by rw [hilast]; exact Nat.mod_self L
    have hfin : (⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = ⟨0, hL⟩ := by
      apply Fin.ext; exact hmod
    rw [hfin]
    have hstep := hpadj i.val (by omega)
    have hfinL : (⟨i.val + 1, by omega⟩ : Fin (L + 1)) = ⟨L, Nat.lt_succ_self L⟩ := by
      apply Fin.ext; exact hilast
    rw [hfinL, hpL, ← hp0] at hstep
    exact hstep

/-- **König's Bipartite Theorem (zero-Mathlib, any type `V`).**
If `G[S]` contains no simple odd cycle, then `G[S]` is 2-colourable. -/
theorem colorableOn_two_of_no_odd_cycle {G : Graph V} {S : V → Prop}
    (hno : ∀ L (c : Fin L → V), IsOddCycle G L c → ¬ (∀ i, S (c i))) :
    ColorableOn G S 2 := by
  -- No vertex has an odd closed WalkIn
  have hno_walk : ∀ u k, ¬ WalkIn G S (2 * k + 1) u u := by
    intro u k hw
    obtain ⟨w, hcw, hwS⟩ := hw.to_closed_walk (by omega)
    obtain ⟨L', _, c, hc, hsub⟩ := oddClosedWalk_has_simple_cycle (2 * k + 1) w ⟨by omega, hcw⟩
    exact hno L' c hc (fun j => let ⟨i, hi⟩ := hsub j; hi ▸ hwS i)
  let R : {u : V // S u} → {u : V // S u} → Prop :=
    fun a b => ∃ n, WalkIn G S n a.1 b.1
  have hR_refl : ∀ a, R a a := fun a => ⟨0, WalkIn.zero a.2⟩
  have hR_symm : ∀ {a b}, R a b → R b a := fun ⟨n, h⟩ => ⟨n, h.symm⟩
  have hR_trans : ∀ {a b c}, R a b → R b c → R a c :=
    fun ⟨n, h1⟩ ⟨m, h2⟩ => ⟨n + m, h1.trans h2⟩
  let instS : Setoid {u : V // S u} :=
    ⟨R, ⟨hR_refl, fun h => hR_symm h, fun h1 h2 => hR_trans h1 h2⟩⟩
  let rootQ : Quotient instS → {u : V // S u} := fun q => Classical.choose (Quotient.exists_rep q)
  have hrootQ_spec : ∀ q, Quotient.mk instS (rootQ q) = q :=
    fun q => Classical.choose_spec (Quotient.exists_rep q)
  let root : {u : V // S u} → {u : V // S u} := fun a => rootQ (Quotient.mk instS a)
  have hroot_conn : ∀ a, R (root a) a := fun a =>
    Quotient.exact (hrootQ_spec (Quotient.mk instS a))
  have hroot_eq : ∀ {a b}, R a b → root a = root b := by
    intro a b hab
    exact congrArg rootQ (Quotient.sound hab)
  let col : V → Nat := fun u =>
    @dite _ (S u) (Classical.propDecidable _)
      (fun hu => @ite _ (∃ k, WalkIn G S (2 * k) (root ⟨u, hu⟩).1 u) (Classical.propDecidable _) 0 1)
      (fun _ => 0)
  refine ⟨col, ?_, ?_⟩
  · intro u hu
    simp only [col, hu, dite_true]
    split <;> omega
  · intro u v hu hv huv
    have hconn_uv : R ⟨u, hu⟩ ⟨v, hv⟩ := ⟨1, WalkIn.step (WalkIn.zero hu) hv huv⟩
    have hr : root ⟨u, hu⟩ = root ⟨v, hv⟩ := hroot_eq hconn_uv
    obtain ⟨n, hru⟩ := hroot_conn ⟨u, hu⟩
    have hcol_u : col u = @ite _ (∃ k, WalkIn G S (2 * k) (root ⟨u, hu⟩).1 u)
        (Classical.propDecidable _) 0 1 := by simp only [col, hu, dite_true]
    have hcol_v : col v = @ite _ (∃ k, WalkIn G S (2 * k) (root ⟨u, hu⟩).1 v)
        (Classical.propDecidable _) 0 1 := by
      simp only [col, hv, dite_true]
      rw [← hr]
    rw [hcol_u, hcol_v]
    by_cases heven : ∃ k, WalkIn G S (2 * k) (root ⟨u, hu⟩).1 u
    · obtain ⟨k, hk⟩ := heven
      have hnotv : ¬ ∃ m, WalkIn G S (2 * m) (root ⟨u, hu⟩).1 v := by
        rintro ⟨m, hm⟩
        have hodd : WalkIn G S (2 * (k + m) + 1) (root ⟨u, hu⟩).1 (root ⟨u, hu⟩).1 := by
          have h1 := WalkIn.step hk hv huv
          have h2 := h1.trans hm.symm
          have hlen : 2 * k + 1 + 2 * m = 2 * (k + m) + 1 := by omega
          exact hlen ▸ h2
        exact hno_walk _ _ hodd
      rw [ite_eq_left ⟨k, hk⟩, ite_eq_right hnotv]
      omega
    · have hv_even : ∃ m, WalkIn G S (2 * m) (root ⟨u, hu⟩).1 v := by
        by_cases hn : n % 2 = 0
        · exfalso; apply heven
          refine ⟨n / 2, ?_⟩
          have hEq : n = 2 * (n / 2) := by omega
          exact hEq ▸ hru
        · refine ⟨n / 2 + 1, ?_⟩
          have hstep := WalkIn.step hru hv huv
          have hEq : n + 1 = 2 * (n / 2 + 1) := by omega
          exact hEq ▸ hstep
      rw [ite_eq_right heven, ite_eq_left hv_even]
      omega

/-- Converse: `G[S]` is 2-colourable iff it contains no simple odd cycle. -/
theorem colorableOn_two_iff_no_odd_cycle {G : Graph V} {S : V → Prop} :
    ColorableOn G S 2 ↔ ∀ L (c : Fin L → V), IsOddCycle G L c → ¬ (∀ i, S (c i)) := by
  constructor
  · intro hcol L c hc hS
    exact not_colorableOn_two_of_oddClosedWalk ⟨hc.1, hc.2.2.1⟩ hS hcol
  · exact colorableOn_two_of_no_odd_cycle

/-! ## Equivalent characterisations of `InClassF` and `InClassS` -/

/-- `InClassF` is equivalent to forbidding two anticomplete odd CLOSED WALKS. -/
theorem inClassF_iff_no_anticomplete_walks {G : Graph V} :
    InClassF G ↔ TriangleFree G ∧
      ∀ L1 L2 (w1 : Fin L1 → V) (w2 : Fin L2 → V),
        IsOddClosedWalk G L1 w1 → IsOddClosedWalk G L2 w2 →
        ¬ Anticomplete G (WalkSet w1) (WalkSet w2) := by
  constructor
  · intro ⟨htf, hF⟩
    refine ⟨htf, fun L1 L2 w1 w2 hw1 hw2 hanti => ?_⟩
    obtain ⟨L1', _, c1, hc1, hsub1⟩ := oddClosedWalk_has_simple_cycle L1 w1 hw1
    obtain ⟨L2', _, c2, hc2, hsub2⟩ := oddClosedWalk_has_simple_cycle L2 w2 hw2
    refine hF L1' L2' c1 c2 hc1 hc2 ⟨?_, ?_⟩
    · intro u ⟨j1, hj1⟩ ⟨j2, hj2⟩
      obtain ⟨i1, hi1⟩ := hsub1 j1
      obtain ⟨i2, hi2⟩ := hsub2 j2
      exact hanti.1 u ⟨i1, hj1.trans hi1⟩ ⟨i2, hj2.trans hi2⟩
    · intro u v ⟨j1, hj1⟩ ⟨j2, hj2⟩
      obtain ⟨i1, hi1⟩ := hsub1 j1
      obtain ⟨i2, hi2⟩ := hsub2 j2
      exact hanti.2 u v ⟨i1, hj1.trans hi1⟩ ⟨i2, hj2.trans hi2⟩
  · intro ⟨htf, hW⟩
    exact ⟨htf, fun L1 L2 c1 c2 hc1 hc2 => hW L1 L2 c1 c2 ⟨hc1.1, hc1.2.2.1⟩ ⟨hc2.1, hc2.2.2.1⟩⟩

/-- In `F`, removing the closed neighbourhood of ANY odd closed walk leaves a 2-colourable graph. -/
theorem inClassF_rest_bipartite {G : Graph V} (hF : InClassF G) {L : Nat} {w : Fin L → V}
    (hw : IsOddClosedWalk G L w) :
    ColorableOn G (fun u => ¬ ClosedNbhd G (WalkSet w) u) 2 := by
  apply colorableOn_two_of_no_odd_cycle
  intro L2 c2 hc2 hsub
  have hW := (inClassF_iff_no_anticomplete_walks.1 hF).2
  apply hW L L2 w c2 hw ⟨hc2.1, hc2.2.2.1⟩
  rw [anticomplete_iff_disjoint_closedNbhd]
  intro v ⟨j, hj⟩
  exact hj ▸ hsub j

/-- `InClassS` is equivalent to forbidding an edge outside `N_H[w]` for every odd CLOSED WALK `w`. -/
theorem inClassS_iff_walks {H : Graph V} :
    InClassS H ↔ TriangleFree H ∧
      ∀ L (w : Fin L → V), IsOddClosedWalk H L w →
        ∀ u v, ¬ ClosedNbhd H (WalkSet w) u → ¬ ClosedNbhd H (WalkSet w) v → ¬ H.Adj u v := by
  constructor
  · intro ⟨htf, hS⟩
    refine ⟨htf, fun L w hw u v hu hv => ?_⟩
    obtain ⟨L', _, c, hc, hsub⟩ := oddClosedWalk_has_simple_cycle L w hw
    have hsubSet : ∀ x, WalkSet c x → WalkSet w x := fun x ⟨j, hj⟩ =>
      let ⟨i, hi⟩ := hsub j; ⟨i, hj.trans hi⟩
    exact hS L' c hc u v
      (fun h => hu (closedNbhd_mono hsubSet h))
      (fun h => hv (closedNbhd_mono hsubSet h))
  · intro ⟨htf, hW⟩
    exact ⟨htf, fun L c hc => hW L c ⟨hc.1, hc.2.2.1⟩⟩

/-- `InClassS` is equivalent to: for every edge `uv`, `H - (N(u) ∪ N(v))` is 2-colourable!
(Key bridge both for `χ(S) ≤ 4` and for fast finite sharpness certificates.) -/
theorem inClassS_iff_edge_rest_bipartite {H : Graph V} :
    InClassS H ↔ TriangleFree H ∧
      ∀ u v : V, H.Adj u v → ColorableOn H (fun x => ¬ H.Adj x u ∧ ¬ H.Adj x v) 2 := by
  constructor
  · intro ⟨htf, hS⟩
    refine ⟨htf, fun u v huv => colorableOn_two_of_no_odd_cycle fun L c hc hsub => ?_⟩
    apply hS L c hc u v
    · rintro (⟨i, rfl⟩ | ⟨a, ⟨i, rfl⟩, hau⟩)
      · exact (hsub i).2 huv
      · exact (hsub i).1 (H.symm hau)
    · rintro (⟨i, rfl⟩ | ⟨a, ⟨i, rfl⟩, hav⟩)
      · exact (hsub i).1 (H.symm huv)
      · exact (hsub i).2 (H.symm hav)
    · exact huv
  · intro ⟨htf, hb⟩
    refine ⟨htf, fun L c hc u v hu hv huv => ?_⟩
    have hcol := hb u v huv
    apply not_colorableOn_two_of_oddClosedWalk ⟨hc.1, hc.2.2.1⟩ _ hcol
    intro i
    exact ⟨fun hi => hu (Or.inr ⟨c i, ⟨i, rfl⟩, H.symm hi⟩),
           fun hi => hv (Or.inr ⟨c i, ⟨i, rfl⟩, H.symm hi⟩)⟩

/-! ## Shortest odd cycle via well-ordering of `Nat` -/

/-- Well-ordering helper on `Nat` (zero-Mathlib). -/
theorem nat_exists_min {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k, k < m → ¬ P k := by
  obtain ⟨n, hn⟩ := h
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hlt : ∃ k, k < n ∧ P k
    · obtain ⟨k, hkn, hk⟩ := hlt
      exact ih k hkn hk
    · exact ⟨n, hn, fun k hkn hk => hlt ⟨k, hkn, hk⟩⟩

/-- Every non-2-colourable graph has a shortest odd closed walk (defining its odd girth). -/
theorem exists_shortest_odd_walk_of_not_2colorable {G : Graph V}
    (h : ¬ Colorable G 2) :
    ∃ L, L % 2 = 1 ∧ OddGirthAtLeast G L ∧ ∃ w : Fin L → V, IsClosedWalk G L w := by
  have hex : ∃ L, ∃ w : Fin L → V, IsOddClosedWalk G L w := by
    apply Classical.byContradiction
    intro hno
    apply h
    apply colorableOn_two_of_no_odd_cycle
    intro L c hc _
    exact hno ⟨L, c, hc.1, hc.2.2.1⟩
  obtain ⟨L, ⟨w, hodd, hcw⟩, hmin⟩ := nat_exists_min hex
  refine ⟨L, hodd, ?_, w, hcw⟩
  intro L' w' hw'
  apply Classical.byContradiction
  intro hlt
  exact hmin L' (by omega) ⟨w', hw'⟩

end R4Erdos1111

end
