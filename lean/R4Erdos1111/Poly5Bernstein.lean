module

/-
  R4Erdos1111.Poly5Bernstein — zero-Mathlib, Lean 4.35.0 core only.

  Kernel-verified 5-variable integer polynomial reflection engine + 4D Bernstein
  strict-positivity soundness theorem (0 sorry, 0 native_decide, 0 axioms).
-/

@[expose] public section

namespace R4Erdos1111

abbrev Mono5 := Nat × Nat × Nat × Nat × Nat
abbrev Term5 := Mono5 × Int
abbrev Poly5 := List Term5

def monoLt (a b : Mono5) : Bool :=
  let (a0, a1, a2, a3, a4) := a
  let (b0, b1, b2, b3, b4) := b
  if a0 != b0 then a0 < b0
  else if a1 != b1 then a1 < b1
  else if a2 != b2 then a2 < b2
  else if a3 != b3 then a3 < b3
  else a4 < b4

def monoMul (a b : Mono5) : Mono5 :=
  (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2.1 + b.2.2.2.1, a.2.2.2.2 + b.2.2.2.2)

def evalMono5 (m : Mono5) (x0 x1 x2 x3 x4 : Int) : Int :=
  x0 ^ m.1 * (x1 ^ m.2.1 * (x2 ^ m.2.2.1 * (x3 ^ m.2.2.2.1 * x4 ^ m.2.2.2.2)))

def eval5 : Poly5 → Int → Int → Int → Int → Int → Int
  | [], _, _, _, _, _ => 0
  | (m, c) :: rest, x0, x1, x2, x3, x4 =>
    c * evalMono5 m x0 x1 x2 x3 x4 + eval5 rest x0 x1 x2 x3 x4

def p5Const (c : Int) : Poly5 :=
  if c == 0 then [] else [((0, 0, 0, 0, 0), c)]

def p5Var0 : Poly5 := [((1, 0, 0, 0, 0), 1)]
def p5Var1 : Poly5 := [((0, 1, 0, 0, 0), 1)]
def p5Var2 : Poly5 := [((0, 0, 1, 0, 0), 1)]
def p5Var3 : Poly5 := [((0, 0, 0, 1, 0), 1)]
def p5Var4 : Poly5 := [((0, 0, 0, 0, 1), 1)]

def p5Neg (p : Poly5) : Poly5 :=
  p.map (fun (m, c) => (m, -c))

def p5Insert (m1 : Mono5) (c1 : Int) : Poly5 → Poly5
  | [] => if c1 == 0 then [] else [(m1, c1)]
  | (m2, c2) :: t2 =>
    if m1 == m2 then
      let c := c1 + c2
      if c == 0 then t2 else (m1, c) :: t2
    else if monoLt m1 m2 then
      if c1 == 0 then (m2, c2) :: t2 else (m1, c1) :: (m2, c2) :: t2
    else
      (m2, c2) :: p5Insert m1 c1 t2

def p5Add : Poly5 → Poly5 → Poly5
  | [], q => q
  | (m1, c1) :: t1, q => p5Insert m1 c1 (p5Add t1 q)

def p5Sub (p q : Poly5) : Poly5 := p5Add p (p5Neg q)

def p5ScaleTerm (m : Mono5) (c : Int) : Poly5 → Poly5
  | [] => []
  | (m2, c2) :: rest =>
    let prod := c * c2
    if prod == 0 then p5ScaleTerm m c rest
    else (monoMul m m2, prod) :: p5ScaleTerm m c rest

def p5Mul : Poly5 → Poly5 → Poly5
  | [], _ => []
  | (m, c) :: t, q => p5Add (p5ScaleTerm m c q) (p5Mul t q)

def p5Pow (p : Poly5) : Nat → Poly5
  | 0 => p5Const 1
  | n + 1 => p5Mul p (p5Pow p n)

/-! ### Soundness of Poly5 operations (0 axioms) -/

theorem evalMono5_zero (x0 x1 x2 x3 x4 : Int) :
    evalMono5 (0, 0, 0, 0, 0) x0 x1 x2 x3 x4 = 1 := by
  unfold evalMono5
  simp [Int.pow_zero]

theorem evalMono5_mul (a b : Mono5) (x0 x1 x2 x3 x4 : Int) :
    evalMono5 (monoMul a b) x0 x1 x2 x3 x4 =
    evalMono5 a x0 x1 x2 x3 x4 * evalMono5 b x0 x1 x2 x3 x4 := by
  unfold monoMul evalMono5
  simp only [Int.pow_add]
  grind

theorem eval5_const (c x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Const c) x0 x1 x2 x3 x4 = c := by
  unfold p5Const
  by_cases h : c = 0
  · subst h; rfl
  · have hb : (c == 0) = false := beq_false_of_ne h
    rw [hb]; simp [eval5, evalMono5_zero]

theorem eval5_var0 (x0 x1 x2 x3 x4 : Int) : eval5 p5Var0 x0 x1 x2 x3 x4 = x0 := by
  simp [p5Var0, eval5, evalMono5, Int.pow_one]
theorem eval5_var1 (x0 x1 x2 x3 x4 : Int) : eval5 p5Var1 x0 x1 x2 x3 x4 = x1 := by
  simp [p5Var1, eval5, evalMono5, Int.pow_one]
theorem eval5_var2 (x0 x1 x2 x3 x4 : Int) : eval5 p5Var2 x0 x1 x2 x3 x4 = x2 := by
  simp [p5Var2, eval5, evalMono5, Int.pow_one]
theorem eval5_var3 (x0 x1 x2 x3 x4 : Int) : eval5 p5Var3 x0 x1 x2 x3 x4 = x3 := by
  simp [p5Var3, eval5, evalMono5, Int.pow_one]
theorem eval5_var4 (x0 x1 x2 x3 x4 : Int) : eval5 p5Var4 x0 x1 x2 x3 x4 = x4 := by
  simp [p5Var4, eval5, evalMono5, Int.pow_one]

theorem eval5_neg (p : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Neg p) x0 x1 x2 x3 x4 = -eval5 p x0 x1 x2 x3 x4 := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [p5Neg, List.map, eval5] at ih ⊢
    rw [ih]; grind

theorem eval5_insert (m1 : Mono5) (c1 : Int) (q : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Insert m1 c1 q) x0 x1 x2 x3 x4 =
    c1 * evalMono5 m1 x0 x1 x2 x3 x4 + eval5 q x0 x1 x2 x3 x4 := by
  induction q with
  | nil =>
    unfold p5Insert
    by_cases hz : (c1 == 0) = true
    · simp only [hz, ↓reduceIte, eval5]
      have h0 : c1 = 0 := eq_of_beq hz
      subst h0; simp
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, eval5]
  | cons h2 t2 ih2 =>
    rcases h2 with ⟨m2, c2⟩
    unfold p5Insert
    by_cases heq : (m1 == m2) = true
    · simp only [heq, ↓reduceIte]
      have hm : m1 = m2 := eq_of_beq heq
      subst hm
      by_cases hc : (c1 + c2 == 0) = true
      · simp only [hc, ↓reduceIte, eval5]
        have hcz : c1 + c2 = 0 := eq_of_beq hc
        grind
      · simp only [hc, Bool.false_eq_true, ↓reduceIte, eval5]; grind
    · simp only [heq, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : monoLt m1 m2 = true
      · simp only [hlt, ↓reduceIte]
        by_cases hz : (c1 == 0) = true
        · simp only [hz, ↓reduceIte, eval5]
          have h0 : c1 = 0 := eq_of_beq hz
          subst h0; simp
        · simp only [hz, Bool.false_eq_true, ↓reduceIte, eval5]
      · simp only [hlt, Bool.false_eq_true, ↓reduceIte, eval5]
        rw [ih2]; grind

theorem eval5_add (p q : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Add p q) x0 x1 x2 x3 x4 = eval5 p x0 x1 x2 x3 x4 + eval5 q x0 x1 x2 x3 x4 := by
  induction p with
  | nil => simp [p5Add, eval5]
  | cons h1 t1 ih1 =>
    rcases h1 with ⟨m1, c1⟩
    simp only [p5Add, eval5]
    rw [eval5_insert, ih1]; grind

theorem eval5_sub (p q : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Sub p q) x0 x1 x2 x3 x4 = eval5 p x0 x1 x2 x3 x4 - eval5 q x0 x1 x2 x3 x4 := by
  unfold p5Sub
  rw [eval5_add, eval5_neg]; grind

theorem eval5_scaleTerm (m : Mono5) (c : Int) (q : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5ScaleTerm m c q) x0 x1 x2 x3 x4 =
    (c * evalMono5 m x0 x1 x2 x3 x4) * eval5 q x0 x1 x2 x3 x4 := by
  induction q with
  | nil => simp [p5ScaleTerm, eval5]
  | cons hd tl ih =>
    rcases hd with ⟨m2, c2⟩
    unfold p5ScaleTerm
    by_cases hz : (c * c2 == 0) = true
    · simp only [hz, ↓reduceIte]
      have h0 : c * c2 = 0 := eq_of_beq hz
      rw [ih]; simp only [eval5]; grind
    · simp only [hz, Bool.false_eq_true, ↓reduceIte, eval5]
      rw [ih, evalMono5_mul]; grind

theorem eval5_mul (p q : Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Mul p q) x0 x1 x2 x3 x4 = eval5 p x0 x1 x2 x3 x4 * eval5 q x0 x1 x2 x3 x4 := by
  induction p with
  | nil => simp [p5Mul, eval5]
  | cons hd tl ih =>
    rcases hd with ⟨m, c⟩
    simp only [p5Mul, eval5]
    rw [eval5_add, eval5_scaleTerm, ih]; grind

theorem eval5_pow (p : Poly5) (n : Nat) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Pow p n) x0 x1 x2 x3 x4 = (eval5 p x0 x1 x2 x3 x4) ^ n := by
  induction n with
  | zero => simp [p5Pow, eval5_const]
  | succ k ih =>
    simp only [p5Pow, Int.pow_succ]
    rw [eval5_mul, ih, Int.mul_comm]

/-! ### 4D Bernstein expansion & strict positivity soundness (0 axioms) -/

/-- A 4D Bernstein table of shape `(d0+1) × (d1+1) × (d2+1) × (d3+1)` stored as
    nested lists `List (List (List (List Int)))` indexed `[i][j][k][l]`. -/
def bern1ToP5 (u v : Poly5) (d : Nat) (row : List Poly5) : Poly5 :=
  let rec go (i : Nat) : List Poly5 → Poly5
    | [] => []
    | p :: rest =>
      p5Add (p5Mul p (p5Mul (p5Pow u i) (p5Pow v (d - i)))) (go (i + 1) rest)
  go 0 row

def evalBern1 (u v : Int) (d : Nat) (row : List Int) : Int :=
  let rec go (i : Nat) : List Int → Int
    | [] => 0
    | c :: rest => c * (u ^ i * v ^ (d - i)) + go (i + 1) rest
  go 0 row

theorem eval5_bern1ToP5 (u v : Poly5) (d : Nat) (row : List Poly5) (x0 x1 x2 x3 x4 : Int) :
    eval5 (bern1ToP5 u v d row) x0 x1 x2 x3 x4 =
    evalBern1 (eval5 u x0 x1 x2 x3 x4) (eval5 v x0 x1 x2 x3 x4) d
      (row.map (fun p => eval5 p x0 x1 x2 x3 x4)) := by
  unfold bern1ToP5 evalBern1
  suffices ∀ (i : Nat) (l : List Poly5),
      eval5 (bern1ToP5.go u v d i l) x0 x1 x2 x3 x4 =
      evalBern1.go (eval5 u x0 x1 x2 x3 x4) (eval5 v x0 x1 x2 x3 x4) d i
        (l.map (fun p => eval5 p x0 x1 x2 x3 x4)) from this 0 row
  intro i l
  induction l generalizing i with
  | nil => rfl
  | cons p rest ih =>
    simp only [bern1ToP5.go, evalBern1.go, List.map]
    rw [eval5_add, eval5_mul, eval5_mul, eval5_pow, eval5_pow, ih (i + 1)]

private theorem int_pow_nonneg' {x : Int} (hx : 0 ≤ x) : ∀ k : Nat, 0 ≤ x ^ k
  | 0 => by simp [Int.pow_zero]
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_nonneg (int_pow_nonneg' hx k) hx

private theorem int_pow_pos' {x : Int} (hx : 0 < x) : ∀ k : Nat, 0 < x ^ k
  | 0 => by simp [Int.pow_zero]
  | k + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos' hx k) hx

private theorem evalBern1_go_nonneg {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (d : Nat) :
    ∀ (i : Nat) (l : List Int), (∀ c ∈ l, 0 < c) → 0 ≤ evalBern1.go u v d i l
  | _, [], _ => Int.le_refl 0
  | i, c :: rest, hpos => by
    simp only [evalBern1.go]
    have hc : 0 ≤ c := Int.le_of_lt (hpos c (List.mem_cons_self ..))
    have ht : 0 ≤ c * (u ^ i * v ^ (d - i)) :=
      Int.mul_nonneg hc (Int.mul_nonneg (int_pow_nonneg' hu i) (int_pow_nonneg' hv (d - i)))
    have hr : 0 ≤ evalBern1.go u v d (i + 1) rest :=
      evalBern1_go_nonneg hu hv d (i + 1) rest (fun x hx => hpos x (List.mem_cons_of_mem c hx))
    exact Int.add_nonneg ht hr

private theorem evalBern1_go_pos_of_u_pos {u v : Int} (hu : 0 < u) (hv : 0 ≤ v) (d : Nat) :
    ∀ (i : Nat) (l : List Int), i + l.length = d + 1 → l ≠ [] → (∀ c ∈ l, 0 < c) →
      0 < evalBern1.go u v d i l
  | _, [], _, hne, _ => absurd rfl hne
  | i, [c], hlen, _, hpos => by
    have hi : i = d := by simp at hlen; omega
    subst hi
    rw [evalBern1.go, evalBern1.go]
    simp only [Nat.sub_self, Int.pow_zero, Int.mul_one, Int.add_zero]
    exact Int.mul_pos (hpos c (List.mem_cons_self ..)) (int_pow_pos' hu i)
  | i, c :: c2 :: rest, hlen, _, hpos => by
    rw [evalBern1.go]
    have hc : 0 ≤ c := Int.le_of_lt (hpos c (List.mem_cons_self ..))
    have ht : 0 ≤ c * (u ^ i * v ^ (d - i)) :=
      Int.mul_nonneg hc (Int.mul_nonneg (int_pow_nonneg' (Int.le_of_lt hu) i) (int_pow_nonneg' hv (d - i)))
    have hlen' : (i + 1) + (c2 :: rest).length = d + 1 := by simp at hlen ⊢; omega
    have hr : 0 < evalBern1.go u v d (i + 1) (c2 :: rest) :=
      evalBern1_go_pos_of_u_pos hu hv d (i + 1) (c2 :: rest) hlen' (List.cons_ne_nil _ _)
        (fun x hx => hpos x (List.mem_cons_of_mem c hx))
    omega

theorem evalBern1_pos {u v : Int} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : 0 < u + v)
    (d : Nat) (row : List Int) (hlen : row.length = d + 1) (hpos : ∀ c ∈ row, 0 < c) :
    0 < evalBern1 u v d row := by
  unfold evalBern1
  rcases Int.lt_or_eq_of_le hu with hup | hu0
  · have hne : row ≠ [] := by intro h; subst h; simp at hlen
    exact evalBern1_go_pos_of_u_pos hup hv d 0 row (by omega) hne hpos
  · have hvp : 0 < v := by omega
    cases row with
    | nil => simp at hlen
    | cons c rest =>
      rw [evalBern1.go]
      simp only [Int.pow_zero, Int.one_mul, Nat.sub_zero, Nat.zero_add]
      have h1 : 0 < c * v ^ d := Int.mul_pos (hpos c (List.mem_cons_self ..)) (int_pow_pos' hvp d)
      have h2 : 0 ≤ evalBern1.go u v d 1 rest :=
        evalBern1_go_nonneg hu hv d 1 rest (fun x hx => hpos x (List.mem_cons_of_mem c hx))
      omega

/-- 4D Bernstein polynomial construction and evaluation. -/
def bern4ToP5 (u0 v0 u1 v1 u2 v2 u3 v3 : Poly5) (d0 d1 d2 d3 : Nat)
    (t : List (List (List (List Int)))) : Poly5 :=
  bern1ToP5 u0 v0 d0 (t.map fun t1 =>
    bern1ToP5 u1 v1 d1 (t1.map fun t2 =>
      bern1ToP5 u2 v2 d2 (t2.map fun t3 =>
        bern1ToP5 u3 v3 d3 (t3.map p5Const))))

def evalBern4 (u0 v0 u1 v1 u2 v2 u3 v3 : Int) (d0 d1 d2 d3 : Nat)
    (t : List (List (List (List Int)))) : Int :=
  evalBern1 u0 v0 d0 (t.map fun t1 =>
    evalBern1 u1 v1 d1 (t1.map fun t2 =>
      evalBern1 u2 v2 d2 (t2.map fun t3 =>
        evalBern1 u3 v3 d3 t3)))

def checkBern4ShapeAndPos (d0 d1 d2 d3 : Nat) (t : List (List (List (List Int)))) : Bool :=
  (t.length == d0 + 1) && t.all fun t1 =>
    (t1.length == d1 + 1) && t1.all fun t2 =>
      (t2.length == d2 + 1) && t2.all fun t3 =>
        (t3.length == d3 + 1) && t3.all fun c => c > 0

theorem eval5_bern4ToP5 (u0 v0 u1 v1 u2 v2 u3 v3 : Poly5) (d0 d1 d2 d3 : Nat)
    (t : List (List (List (List Int)))) (x0 x1 x2 x3 x4 : Int) :
    eval5 (bern4ToP5 u0 v0 u1 v1 u2 v2 u3 v3 d0 d1 d2 d3 t) x0 x1 x2 x3 x4 =
    evalBern4 (eval5 u0 x0 x1 x2 x3 x4) (eval5 v0 x0 x1 x2 x3 x4)
              (eval5 u1 x0 x1 x2 x3 x4) (eval5 v1 x0 x1 x2 x3 x4)
              (eval5 u2 x0 x1 x2 x3 x4) (eval5 v2 x0 x1 x2 x3 x4)
              (eval5 u3 x0 x1 x2 x3 x4) (eval5 v3 x0 x1 x2 x3 x4)
              d0 d1 d2 d3 t := by
  unfold bern4ToP5 evalBern4
  rw [eval5_bern1ToP5]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t1 _
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t2 _
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t3 ht3
  clear ht3
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]
  congr 1
  rw [List.map_map]
  induction t3 with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map, Function.comp_apply, eval5_const]
    rw [ih]

theorem evalBern4_pos {u0 v0 u1 v1 u2 v2 u3 v3 : Int}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (h0 : 0 < u0 + v0)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (h1 : 0 < u1 + v1)
    (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2) (h2 : 0 < u2 + v2)
    (hu3 : 0 ≤ u3) (hv3 : 0 ≤ v3) (h3 : 0 < u3 + v3)
    {d0 d1 d2 d3 : Nat} {t : List (List (List (List Int)))}
    (hcheck : checkBern4ShapeAndPos d0 d1 d2 d3 t = true) :
    0 < evalBern4 u0 v0 u1 v1 u2 v2 u3 v3 d0 d1 d2 d3 t := by
  unfold checkBern4ShapeAndPos at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hl0, hall0⟩
  unfold evalBern4
  apply evalBern1_pos hu0 hv0 h0 d0 _ (by rw [List.length_map]; exact hl0)
  intro y0 hy0
  rcases List.mem_map.mp hy0 with ⟨t1, ht1, rfl⟩
  rcases hall0 t1 ht1 with ⟨hl1, hall1⟩
  apply evalBern1_pos hu1 hv1 h1 d1 _ (by rw [List.length_map]; exact hl1)
  intro y1 hy1
  rcases List.mem_map.mp hy1 with ⟨t2, ht2, rfl⟩
  rcases hall1 t2 ht2 with ⟨hl2, hall2⟩
  apply evalBern1_pos hu2 hv2 h2 d2 _ (by rw [List.length_map]; exact hl2)
  intro y2 hy2
  rcases List.mem_map.mp hy2 with ⟨t3, ht3, rfl⟩
  rcases hall2 t3 ht3 with ⟨hl3, hall3⟩
  apply evalBern1_pos hu3 hv3 h3 d3 t3 hl3
  intro c hc
  exact hall3 c hc

/-- 2D Bernstein polynomial construction and evaluation (for Theorem 16B aux checks). -/
def bern2ToP5 (u0 v0 u1 v1 : Poly5) (d0 d1 : Nat) (t : List (List Int)) : Poly5 :=
  bern1ToP5 u0 v0 d0 (t.map fun t1 => bern1ToP5 u1 v1 d1 (t1.map p5Const))

def evalBern2 (u0 v0 u1 v1 : Int) (d0 d1 : Nat) (t : List (List Int)) : Int :=
  evalBern1 u0 v0 d0 (t.map fun t1 => evalBern1 u1 v1 d1 t1)

def checkBern2ShapeAndPos (d0 d1 : Nat) (t : List (List Int)) : Bool :=
  (t.length == d0 + 1) && t.all fun t1 => (t1.length == d1 + 1) && t1.all fun c => c > 0

theorem eval5_bern2ToP5 (u0 v0 u1 v1 : Poly5) (d0 d1 : Nat)
    (t : List (List Int)) (x0 x1 x2 x3 x4 : Int) :
    eval5 (bern2ToP5 u0 v0 u1 v1 d0 d1 t) x0 x1 x2 x3 x4 =
    evalBern2 (eval5 u0 x0 x1 x2 x3 x4) (eval5 v0 x0 x1 x2 x3 x4)
              (eval5 u1 x0 x1 x2 x3 x4) (eval5 v1 x0 x1 x2 x3 x4) d0 d1 t := by
  unfold bern2ToP5 evalBern2
  rw [eval5_bern1ToP5]
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro t1 ht1; clear ht1
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]; congr 1; rw [List.map_map]
  induction t1 with
  | nil => rfl
  | cons c cs ih => simp only [List.map, Function.comp_apply, eval5_const]; rw [ih]

theorem evalBern2_pos {u0 v0 u1 v1 : Int}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (h0 : 0 < u0 + v0)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (h1 : 0 < u1 + v1)
    {d0 d1 : Nat} {t : List (List Int)}
    (hcheck : checkBern2ShapeAndPos d0 d1 t = true) :
    0 < evalBern2 u0 v0 u1 v1 d0 d1 t := by
  unfold checkBern2ShapeAndPos at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hl0, hall0⟩
  unfold evalBern2
  apply evalBern1_pos hu0 hv0 h0 d0 _ (by rw [List.length_map]; exact hl0)
  intro y0 hy0
  rcases List.mem_map.mp hy0 with ⟨t1, ht1, rfl⟩
  rcases hall0 t1 ht1 with ⟨hl1, hall1⟩
  exact evalBern1_pos hu1 hv1 h1 d1 t1 hl1 hall1

/-- 3D Bernstein polynomial construction and evaluation (for Theorem 16B). -/
def bern3ToP5 (u0 v0 u1 v1 u2 v2 : Poly5) (d0 d1 d2 : Nat)
    (t : List (List (List Int))) : Poly5 :=
  bern1ToP5 u0 v0 d0 (t.map fun t1 =>
    bern1ToP5 u1 v1 d1 (t1.map fun t2 =>
      bern1ToP5 u2 v2 d2 (t2.map p5Const)))

def evalBern3 (u0 v0 u1 v1 u2 v2 : Int) (d0 d1 d2 : Nat)
    (t : List (List (List Int))) : Int :=
  evalBern1 u0 v0 d0 (t.map fun t1 =>
    evalBern1 u1 v1 d1 (t1.map fun t2 =>
      evalBern1 u2 v2 d2 t2))

def checkBern3ShapeAndPos (d0 d1 d2 : Nat) (t : List (List (List Int))) : Bool :=
  (t.length == d0 + 1) && t.all fun t1 =>
    (t1.length == d1 + 1) && t1.all fun t2 =>
      (t2.length == d2 + 1) && t2.all fun c => c > 0

theorem eval5_bern3ToP5 (u0 v0 u1 v1 u2 v2 : Poly5) (d0 d1 d2 : Nat)
    (t : List (List (List Int))) (x0 x1 x2 x3 x4 : Int) :
    eval5 (bern3ToP5 u0 v0 u1 v1 u2 v2 d0 d1 d2 t) x0 x1 x2 x3 x4 =
    evalBern3 (eval5 u0 x0 x1 x2 x3 x4) (eval5 v0 x0 x1 x2 x3 x4)
              (eval5 u1 x0 x1 x2 x3 x4) (eval5 v1 x0 x1 x2 x3 x4)
              (eval5 u2 x0 x1 x2 x3 x4) (eval5 v2 x0 x1 x2 x3 x4) d0 d1 d2 t := by
  unfold bern3ToP5 evalBern3
  rw [eval5_bern1ToP5]; congr 1; rw [List.map_map]
  apply List.map_congr_left; intro t1 _
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]; congr 1; rw [List.map_map]
  apply List.map_congr_left; intro t2 ht2; clear ht2
  simp only [Function.comp_apply]
  rw [eval5_bern1ToP5]; congr 1; rw [List.map_map]
  induction t2 with
  | nil => rfl
  | cons c cs ih => simp only [List.map, Function.comp_apply, eval5_const]; rw [ih]

theorem evalBern3_pos {u0 v0 u1 v1 u2 v2 : Int}
    (hu0 : 0 ≤ u0) (hv0 : 0 ≤ v0) (h0 : 0 < u0 + v0)
    (hu1 : 0 ≤ u1) (hv1 : 0 ≤ v1) (h1 : 0 < u1 + v1)
    (hu2 : 0 ≤ u2) (hv2 : 0 ≤ v2) (h2 : 0 < u2 + v2)
    {d0 d1 d2 : Nat} {t : List (List (List Int))}
    (hcheck : checkBern3ShapeAndPos d0 d1 d2 t = true) :
    0 < evalBern3 u0 v0 u1 v1 u2 v2 d0 d1 d2 t := by
  unfold checkBern3ShapeAndPos at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcheck
  rcases hcheck with ⟨hl0, hall0⟩
  unfold evalBern3
  apply evalBern1_pos hu0 hv0 h0 d0 _ (by rw [List.length_map]; exact hl0)
  intro y0 hy0
  rcases List.mem_map.mp hy0 with ⟨t1, ht1, rfl⟩
  rcases hall0 t1 ht1 with ⟨hl1, hall1⟩
  apply evalBern1_pos hu1 hv1 h1 d1 _ (by rw [List.length_map]; exact hl1)
  intro y1 hy1
  rcases List.mem_map.mp hy1 with ⟨t2, ht2, rfl⟩
  rcases hall1 t2 ht2 with ⟨hl2, hall2⟩
  exact evalBern1_pos hu2 hv2 h2 d2 t2 hl2 hall2

end R4Erdos1111

end
