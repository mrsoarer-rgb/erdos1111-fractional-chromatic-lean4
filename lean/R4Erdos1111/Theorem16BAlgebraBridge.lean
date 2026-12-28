module
public import R4Erdos1111.Theorem16BBernstein
public import R4Erdos1111.Theorem16BUpperStrip

/-
  R4Erdos1111.Theorem16BAlgebraBridge — zero-Mathlib, Lean 4.35.0 core only.

  Pure-`Int` algebraic bridge linking the graph-level inequalities (`hTriv`, `hComb`)
  of Theorem 16B directly to all 17 boxes in `Theorem16BBernstein.lean`
  (`[623/100, 323/50]`) and all 4 upper-strip boxes in `Theorem16BUpperStrip.lean`
  (`[323/50, 133/20]`).

  Zero Real, zero Rat, zero sorry, zero native_decide, zero custom axioms.
-/

@[expose] public section


namespace R4Erdos1111

/-! ### Part 1: Poly5 Substitution Engine (`p5Comp4`, 0 axioms) -/

def p5Comp4 (p q0 q1 q2 q3 : Poly5) : Poly5 :=
  p.foldl (fun acc (m, c) =>
    let t := p5Mul (p5Const c)
      (p5Mul (p5Pow q0 m.1)
        (p5Mul (p5Pow q1 m.2.1)
          (p5Mul (p5Pow q2 m.2.2.1) (p5Pow q3 m.2.2.2.1))))
    p5Add acc t) []

private theorem eval5_foldl_comp (q0 q1 q2 q3 : Poly5) (x0 x1 x2 x3 x4 : Int) :
    ∀ (p : Poly5) (acc : Poly5),
      (∀ (m : Mono5) (c : Int), (m, c) ∈ p → m.2.2.2.2 = 0) →
      eval5 (p.foldl (fun a (m, c) =>
        p5Add a (p5Mul (p5Const c)
          (p5Mul (p5Pow q0 m.1)
            (p5Mul (p5Pow q1 m.2.1)
              (p5Mul (p5Pow q2 m.2.2.1) (p5Pow q3 m.2.2.2.1)))))) acc) x0 x1 x2 x3 x4 =
      eval5 acc x0 x1 x2 x3 x4 +
      eval5 p (eval5 q0 x0 x1 x2 x3 x4) (eval5 q1 x0 x1 x2 x3 x4)
              (eval5 q2 x0 x1 x2 x3 x4) (eval5 q3 x0 x1 x2 x3 x4) 0
  | [], acc, _ => by simp [eval5]
  | (m, c) :: rest, acc, hz => by
    simp only [List.foldl_cons]
    have hm0 : m.2.2.2.2 = 0 := hz m c (List.mem_cons_self ..)
    have hrest : ∀ (m' : Mono5) (c' : Int), (m', c') ∈ rest → m'.2.2.2.2 = 0 :=
      fun m' c' h => hz m' c' (List.mem_cons_of_mem _ h)
    rw [eval5_foldl_comp q0 q1 q2 q3 x0 x1 x2 x3 x4 rest _ hrest]
    simp only [eval5_add, eval5_mul, eval5_const, eval5_pow, eval5, evalMono5, hm0, Int.pow_zero, Int.mul_one]
    grind

def p5Var4Zero (p : Poly5) : Bool :=
  p.all (fun (m, _) => m.2.2.2.2 == 0)

theorem eval5_p5Comp4 (p q0 q1 q2 q3 : Poly5) (h4 : p5Var4Zero p = true) (x0 x1 x2 x3 x4 : Int) :
    eval5 (p5Comp4 p q0 q1 q2 q3) x0 x1 x2 x3 x4 =
    eval5 p (eval5 q0 x0 x1 x2 x3 x4) (eval5 q1 x0 x1 x2 x3 x4)
            (eval5 q2 x0 x1 x2 x3 x4) (eval5 q3 x0 x1 x2 x3 x4) 0 := by
  unfold p5Comp4
  have hz : ∀ (m : Mono5) (c : Int), (m, c) ∈ p → m.2.2.2.2 = 0 := by
    intro m c hmem
    unfold p5Var4Zero at h4
    rw [List.all_eq_true] at h4
    exact eq_of_beq (h4 (m, c) hmem)
  rw [eval5_foldl_comp q0 q1 q2 q3 x0 x1 x2 x3 x4 p [] hz]
  simp [eval5]

/-! ### Part 2: Canonical Pure-`Int` Theorem 16B Formulas & Poly5 Mirrors -/

def ecD (D W s : Int) : Int := (7 * D - W) * s
def eps5D (D W s : Int) : Int := (7 * D - W) * (D - s)
def gam5D (D W s : Int) : Int := 5 * D ^ 2 - eps5D D W s
def m113D (D W : Int) : Int := (153 * D - 20 * W) * D
def T2_113D (D W u : Int) : Int := u * m113D D W
def B2_5D (D W s : Int) : Int := 15 * D ^ 2 - 4 * eps5D D W s + 5 * ecD D W s
def B1_565D (aN aD D W s : Int) : Int :=
  113 * (aD - aN) * ecD D W s * (5 * D ^ 2 + 2 * eps5D D W s) +
  aN * (565 * D ^ 2 * ecD D W s + 2 * m113D D W * eps5D D W s)

def Hlo_3 (aN aD rD : Int) : Int := -565 * (aD + 2 * aN) * rD ^ 2
def Hlo_2 (aN aD rN rD D W s : Int) : Int :=
  113 * aD * rD ^ 2 * B2_5D D W s -
  113 * (aD - aN) * (2 * rD ^ 2 * gam5D D W s + 40 * rD * rN * ecD D W s)
def Hlo_1 (aN aD rN rD D W s : Int) : Int :=
  -(rD ^ 2 * B1_565D aN aD D W s) +
  113 * (aD - aN) * (8 * rD * rN * ecD D W s * gam5D D W s + 20 * rN ^ 2 * ecD D W s ^ 2)
def Hlo_0 (aN aD rN D W s : Int) : Int :=
  -452 * (aD - aN) * gam5D D W s * rN ^ 2 * ecD D W s ^ 2

def Hhi_3 (aD rD : Int) : Int := -1695 * aD * rD ^ 2
def Hhi_2 (aN aD rD D W s : Int) : Int :=
  113 * aD * rD ^ 2 * B2_5D D W s - 10 * aN * rD ^ 2 * m113D D W
def Hhi_1 (aN aD rN rD D W s : Int) : Int :=
  -(rD ^ 2 * B1_565D aN aD D W s) -
  2260 * (aD - aN) * rN ^ 2 * ecD D W s ^ 2 +
  20 * aN * rD * rN * m113D D W * ecD D W s
def Hhi_0 (aN aD rN D W s : Int) : Int :=
  452 * (aD - aN) * gam5D D W s * rN ^ 2 * ecD D W s ^ 2

def evalCubicI (a3 a2 a1 a0 c : Int) : Int :=
  ((a3 * c + a2) * c + a1) * c + a0

def H16B_lo (aN aD rN rD D W s c : Int) : Int :=
  evalCubicI (Hlo_3 aN aD rD) (Hlo_2 aN aD rN rD D W s) (Hlo_1 aN aD rN rD D W s) (Hlo_0 aN aD rN D W s) c

def H16B_hi (aN aD rN rD D W s c : Int) : Int :=
  evalCubicI (Hhi_3 aD rD) (Hhi_2 aN aD rD D W s) (Hhi_1 aN aD rN rD D W s) (Hhi_0 aN aD rN D W s) c

def H16B_pw (aN aD rN rD D W s c : Int) : Int :=
  if rD * c ≤ 2 * rN * ecD D W s then H16B_lo aN aD rN rD D W s c else H16B_hi aN aD rN rD D W s c

/-- Denominator-cleared `(TRIV)` LHS - RHS (graph satisfies `≤ 0`). -/
def Triv16B_int (D W s u : Int) : Int :=
  let ec := ecD D W s
  let gam5 := gam5D D W s
  let T2 := T2_113D D W u
  gam5 * (113 * D * gam5 - 5 * T2) - 5 * ec * (565 * D ^ 2 * W - 113 * D * gam5 - 5 * T2)

/-- Denominator-cleared `(16B-AC)` LHS - RHS for any supporting `(A_sc, C_sc, K_sc)` (graph satisfies `≤ 0`). -/
def Main16B_AC_int (aN aD rN rD D W s u A_sc C_sc K_sc : Int) : Int :=
  let ec := ecD D W s
  let eps5 := eps5D D W s
  let gam5 := gam5D D W s
  let m113 := m113D D W
  let T2 := T2_113D D W u
  A_sc * (gam5 * (113 * D * gam5 - 5 * T2))
  - 5 * C_sc * (565 * D ^ 2 * W - 113 * D * gam5 - 5 * T2)
  + K_sc * (
      2 * aN * rD * (rD * gam5 - 10 * rN * ec) * gam5 * (113 * gam5 - 5 * m113) * T2
      - 1130 * (aD - aN) * rD ^ 2 * gam5 * ec * eps5 * T2
      - 2 * aN * rD ^ 2 * (gam5 * (565 * ec + 5 * m113 + 113 * gam5) * eps5 * T2
                           + 63845 * D ^ 3 * gam5 * ec * eps5)
    )

/-! ### Exact Poly5 Mirrors of the Canonical Expressions (`D=var0, W=var1, s=var2, u/c=var3`) -/

private def pD : Poly5 := p5Var0
private def pW : Poly5 := p5Var1
private def pS : Poly5 := p5Var2
private def pU : Poly5 := p5Var3

private def pEc : Poly5 := p5Mul (p5Sub (p5Mul (p5Const 7) pD) pW) pS
private def pEps5 : Poly5 := p5Mul (p5Sub (p5Mul (p5Const 7) pD) pW) (p5Sub pD pS)
private def pGam5 : Poly5 := p5Sub (p5Mul (p5Const 5) (p5Pow pD 2)) pEps5
private def pM113 : Poly5 := p5Mul (p5Sub (p5Mul (p5Const 153) pD) (p5Mul (p5Const 20) pW)) pD
private def pT2 : Poly5 := p5Mul pU pM113
private def pB2_5 : Poly5 :=
  p5Add (p5Sub (p5Mul (p5Const 15) (p5Pow pD 2)) (p5Mul (p5Const 4) pEps5)) (p5Mul (p5Const 5) pEc)
private def pB1_565 (aN aD : Int) : Poly5 :=
  p5Add
    (p5Mul (p5Mul (p5Const (113 * (aD - aN))) pEc) (p5Add (p5Mul (p5Const 5) (p5Pow pD 2)) (p5Mul (p5Const 2) pEps5)))
    (p5Mul (p5Const aN) (p5Add (p5Mul (p5Mul (p5Const 565) (p5Pow pD 2)) pEc) (p5Mul (p5Mul (p5Const 2) pM113) pEps5)))

private def pHlo_3 (aN aD rD : Int) : Poly5 := p5Const (Hlo_3 aN aD rD)
private def pHlo_2 (aN aD rN rD : Int) : Poly5 :=
  p5Sub
    (p5Mul (p5Const (113 * aD * rD ^ 2)) pB2_5)
    (p5Mul (p5Const (113 * (aD - aN)))
      (p5Add (p5Mul (p5Const (2 * rD ^ 2)) pGam5) (p5Mul (p5Const (40 * rD * rN)) pEc)))
private def pHlo_1 (aN aD rN rD : Int) : Poly5 :=
  p5Add
    (p5Neg (p5Mul (p5Const (rD ^ 2)) (pB1_565 aN aD)))
    (p5Mul (p5Const (113 * (aD - aN)))
      (p5Add (p5Mul (p5Mul (p5Const (8 * rD * rN)) pEc) pGam5) (p5Mul (p5Const (20 * rN ^ 2)) (p5Pow pEc 2))))
private def pHlo_0 (aN aD rN : Int) : Poly5 :=
  p5Mul (p5Mul (p5Const (-452 * (aD - aN) * rN ^ 2)) pGam5) (p5Pow pEc 2)

private def pHhi_3 (aD rD : Int) : Poly5 := p5Const (Hhi_3 aD rD)
private def pHhi_2 (aN aD rD : Int) : Poly5 :=
  p5Sub (p5Mul (p5Const (113 * aD * rD ^ 2)) pB2_5) (p5Mul (p5Const (10 * aN * rD ^ 2)) pM113)
private def pHhi_1 (aN aD rN rD : Int) : Poly5 :=
  p5Add
    (p5Sub (p5Neg (p5Mul (p5Const (rD ^ 2)) (pB1_565 aN aD)))
           (p5Mul (p5Const (2260 * (aD - aN) * rN ^ 2)) (p5Pow pEc 2)))
    (p5Mul (p5Mul (p5Const (20 * aN * rD * rN)) pM113) pEc)
private def pHhi_0 (aN aD rN : Int) : Poly5 :=
  p5Mul (p5Mul (p5Const (452 * (aD - aN) * rN ^ 2)) pGam5) (p5Pow pEc 2)

private def pEvalCubic (p3 p2 p1 p0 pc : Poly5) : Poly5 :=
  p5Add (p5Mul (p5Add (p5Mul (p5Add (p5Mul p3 pc) p2) pc) p1) pc) p0

private def pTriv16B : Poly5 :=
  p5Sub
    (p5Mul pGam5 (p5Sub (p5Mul (p5Mul (p5Const 113) pD) pGam5) (p5Mul (p5Const 5) pT2)))
    (p5Mul (p5Mul (p5Const 5) pEc)
      (p5Sub (p5Sub (p5Mul (p5Mul (p5Const 565) (p5Pow pD 2)) pW) (p5Mul (p5Mul (p5Const 113) pD) pGam5)) (p5Mul (p5Const 5) pT2)))

private def pMain16B_AC (aN aD rN rD : Int) (pA pC pK : Poly5) : Poly5 :=
  p5Add
    (p5Sub
      (p5Mul pA (p5Mul pGam5 (p5Sub (p5Mul (p5Mul (p5Const 113) pD) pGam5) (p5Mul (p5Const 5) pT2))))
      (p5Mul (p5Mul (p5Const 5) pC)
        (p5Sub (p5Sub (p5Mul (p5Mul (p5Const 565) (p5Pow pD 2)) pW) (p5Mul (p5Mul (p5Const 113) pD) pGam5)) (p5Mul (p5Const 5) pT2))))
    (p5Mul pK
      (p5Sub
        (p5Sub
          (p5Mul (p5Mul (p5Mul (p5Mul (p5Const (2 * aN * rD))
            (p5Sub (p5Mul (p5Const rD) pGam5) (p5Mul (p5Const (10 * rN)) pEc))) pGam5)
            (p5Sub (p5Mul (p5Const 113) pGam5) (p5Mul (p5Const 5) pM113))) pT2)
          (p5Mul (p5Mul (p5Mul (p5Mul (p5Const (1130 * (aD - aN) * rD ^ 2)) pGam5) pEc) pEps5) pT2))
        (p5Mul (p5Const (2 * aN * rD ^ 2))
          (p5Add
            (p5Mul (p5Mul (p5Mul pGam5 (p5Add (p5Add (p5Mul (p5Const 565) pEc) (p5Mul (p5Const 5) pM113)) (p5Mul (p5Const 113) pGam5))) pEps5) pT2)
            (p5Mul (p5Mul (p5Mul (p5Mul (p5Const 63845) (p5Pow pD 3)) pGam5) pEc) pEps5)))))

private theorem eval5_pEc (D W s u : Int) : eval5 pEc D W s u 0 = ecD D W s := by
  simp [pEc, pD, pW, pS, ecD, eval5_mul, eval5_sub, eval5_const, eval5_var0, eval5_var1, eval5_var2]
private theorem eval5_pEps5 (D W s u : Int) : eval5 pEps5 D W s u 0 = eps5D D W s := by
  simp [pEps5, pD, pW, pS, eps5D, eval5_mul, eval5_sub, eval5_const, eval5_var0, eval5_var1, eval5_var2]
private theorem eval5_pGam5 (D W s u : Int) : eval5 pGam5 D W s u 0 = gam5D D W s := by
  simp [pGam5, pD, gam5D, eval5_sub, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pEps5]
private theorem eval5_pM113 (D W s u : Int) : eval5 pM113 D W s u 0 = m113D D W := by
  simp [pM113, pD, pW, m113D, eval5_mul, eval5_sub, eval5_const, eval5_var0, eval5_var1]
private theorem eval5_pT2 (D W s u : Int) : eval5 pT2 D W s u 0 = T2_113D D W u := by
  simp [pT2, pU, T2_113D, eval5_mul, eval5_var3, eval5_pM113]
private theorem eval5_pB2_5 (D W s u : Int) : eval5 pB2_5 D W s u 0 = B2_5D D W s := by
  simp [pB2_5, pD, B2_5D, eval5_add, eval5_sub, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pEps5, eval5_pEc]
private theorem eval5_pB1_565 (aN aD D W s u : Int) : eval5 (pB1_565 aN aD) D W s u 0 = B1_565D aN aD D W s := by
  simp [pB1_565, pD, B1_565D, eval5_add, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pEc, eval5_pEps5, eval5_pM113]
private theorem eval5_pHlo_3 (aN aD rD D W s u : Int) : eval5 (pHlo_3 aN aD rD) D W s u 0 = Hlo_3 aN aD rD := by
  simp [pHlo_3, eval5_const]
private theorem eval5_pHlo_2 (aN aD rN rD D W s u : Int) : eval5 (pHlo_2 aN aD rN rD) D W s u 0 = Hlo_2 aN aD rN rD D W s := by
  simp [pHlo_2, Hlo_2, eval5_sub, eval5_add, eval5_mul, eval5_const, eval5_pB2_5, eval5_pGam5, eval5_pEc]
private theorem eval5_pHlo_1 (aN aD rN rD D W s u : Int) : eval5 (pHlo_1 aN aD rN rD) D W s u 0 = Hlo_1 aN aD rN rD D W s := by
  simp [pHlo_1, Hlo_1, eval5_add, eval5_neg, eval5_mul, eval5_const, eval5_pow, eval5_pB1_565, eval5_pEc, eval5_pGam5]
private theorem eval5_pHlo_0 (aN aD rN D W s u : Int) : eval5 (pHlo_0 aN aD rN) D W s u 0 = Hlo_0 aN aD rN D W s := by
  simp [pHlo_0, Hlo_0, eval5_mul, eval5_const, eval5_pow, eval5_pGam5, eval5_pEc]; grind
private theorem eval5_pHhi_3 (aD rD D W s u : Int) : eval5 (pHhi_3 aD rD) D W s u 0 = Hhi_3 aD rD := by
  simp [pHhi_3, eval5_const]
private theorem eval5_pHhi_2 (aN aD rD D W s u : Int) : eval5 (pHhi_2 aN aD rD) D W s u 0 = Hhi_2 aN aD rD D W s := by
  simp [pHhi_2, Hhi_2, eval5_sub, eval5_mul, eval5_const, eval5_pB2_5, eval5_pM113]
private theorem eval5_pHhi_1 (aN aD rN rD D W s u : Int) : eval5 (pHhi_1 aN aD rN rD) D W s u 0 = Hhi_1 aN aD rN rD D W s := by
  simp [pHhi_1, Hhi_1, eval5_add, eval5_sub, eval5_neg, eval5_mul, eval5_const, eval5_pow, eval5_pB1_565, eval5_pEc, eval5_pM113]
private theorem eval5_pHhi_0 (aN aD rN D W s u : Int) : eval5 (pHhi_0 aN aD rN) D W s u 0 = Hhi_0 aN aD rN D W s := by
  simp [pHhi_0, Hhi_0, eval5_mul, eval5_const, eval5_pow, eval5_pGam5, eval5_pEc]; grind
private theorem eval5_pEvalCubic (p3 p2 p1 p0 pc : Poly5) (D W s u : Int) :
    eval5 (pEvalCubic p3 p2 p1 p0 pc) D W s u 0 =
    evalCubicI (eval5 p3 D W s u 0) (eval5 p2 D W s u 0) (eval5 p1 D W s u 0) (eval5 p0 D W s u 0) (eval5 pc D W s u 0) := by
  simp [pEvalCubic, evalCubicI, eval5_add, eval5_mul]
private theorem eval5_pTriv16B (D W s u : Int) : eval5 pTriv16B D W s u 0 = Triv16B_int D W s u := by
  simp [pTriv16B, pD, pW, Triv16B_int, eval5_sub, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_var1, eval5_pGam5, eval5_pT2, eval5_pEc]
private theorem eval5_pMain16B_AC (aN aD rN rD : Int) (pA pC pK : Poly5) (D W s u : Int) :
    eval5 (pMain16B_AC aN aD rN rD pA pC pK) D W s u 0 =
    Main16B_AC_int aN aD rN rD D W s u (eval5 pA D W s u 0) (eval5 pC D W s u 0) (eval5 pK D W s u 0) := by
  simp [pMain16B_AC, pD, pW, Main16B_AC_int, eval5_add, eval5_sub, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_var1, eval5_pGam5, eval5_pT2, eval5_pEc, eval5_pM113, eval5_pEps5]

/-! ### Part 3: Core Arithmetic & Cubic-Tangent Soundness Helpers -/

private theorem int_pow_pos' {x : Int} (hx : 0 < x) : ∀ m : Nat, 0 < x ^ m
  | 0 => by simp [Int.pow_zero]
  | m + 1 => by rw [Int.pow_succ]; exact Int.mul_pos (int_pow_pos' hx m) hx

private theorem int_sq_nonneg' (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    simpa [Int.neg_mul_neg] using Int.mul_nonneg hn hn

private theorem nonneg_of_pos_mul' {k x : Int} (hk : 0 < k) (h : 0 ≤ k * x) : 0 ≤ x := by
  rcases Int.le_total 0 x with hnn | hnp
  · exact hnn
  · rcases Int.lt_or_eq_of_le hnp with hlt | _
    · have := Int.mul_neg_of_pos_of_neg hk hlt; omega
    · omega

private theorem pos_of_pos_mul' {k x : Int} (hk : 0 < k) (h : 0 < k * x) : 0 < x := by
  rcases Int.le_total x 0 with hle | hge
  · have : k * x ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk) hle
    omega
  · rcases Int.lt_or_eq_of_le hge with hpos | rfl
    · exact hpos
    · simp at h

/-- Exact cubic tangent identity for `c0 = (tN / tD) * ec` with optional downward relaxation `dC ≥ 0`. -/
private theorem cubic_tan_ge {a3 a2 a1 a0 tN tD ec c dC : Int}
    (_htD : 0 < tD) (hdC : 0 ≤ dC) (_ha3 : a3 ≤ 0)
    (hL : 0 ≤ a2 * tD + 2 * a3 * tN * ec + a3 * tD * c) :
    let A := tD * (3 * a3 * tN ^ 2 * ec ^ 2 + 2 * a2 * tD * tN * ec + a1 * tD ^ 2)
    let C := (2 * a3 * tN ^ 3 * ec ^ 3 + a2 * tD * tN ^ 2 * ec ^ 2 - a0 * tD ^ 3) + dC
    A * c - C ≤ tD ^ 3 * evalCubicI a3 a2 a1 a0 c := by
  have hid :
      tD ^ 3 * evalCubicI a3 a2 a1 a0 c -
      (tD * (3 * a3 * tN ^ 2 * ec ^ 2 + 2 * a2 * tD * tN * ec + a1 * tD ^ 2) * c -
       ((2 * a3 * tN ^ 3 * ec ^ 3 + a2 * tD * tN ^ 2 * ec ^ 2 - a0 * tD ^ 3) + dC)) =
      (tD * c - tN * ec) ^ 2 * (a2 * tD + 2 * a3 * tN * ec + a3 * tD * c) + dC := by
    unfold evalCubicI; grind
  have hterm : 0 ≤ (tD * c - tN * ec) ^ 2 * (a2 * tD + 2 * a3 * tN * ec + a3 * tD * c) :=
    Int.mul_nonneg (int_sq_nonneg' _) hL
  omega

/-- Reusable TAN-mode builder on `D, W, s` for `side = lo` (tangent on `[0, 2T]`, other piece `[2T, ec]`). -/
private def tanA_p5 (p3 p2 p1 : Poly5) (tN tD dD : Int) : Poly5 :=
  p5Mul (p5Const (dD * tD))
    (p5Add (p5Add (p5Mul (p5Mul (p5Const (3 * tN ^ 2)) p3) (p5Pow pEc 2))
                  (p5Mul (p5Mul (p5Const (2 * tD * tN)) p2) pEc))
           (p5Mul (p5Const (tD ^ 2)) p1))

private def tanC_p5 (p3 p2 p0 : Poly5) (aD rD tN tD dN dD : Int) : Poly5 :=
  p5Add
    (p5Mul (p5Const dD)
      (p5Sub (p5Add (p5Mul (p5Mul (p5Const (2 * tN ^ 3)) p3) (p5Pow pEc 3))
                    (p5Mul (p5Mul (p5Const (tD * tN ^ 2)) p2) (p5Pow pEc 2)))
             (p5Mul (p5Const (tD ^ 3)) p0)))
    (p5Mul (p5Mul (p5Const (dN * tD ^ 3 * 565 * aD * rD ^ 2)) (p5Pow pD 2)) (p5Pow pEc 2))

private def tanL_lo_p5 (p3 p2 : Poly5) (rN rD tN tD : Int) : Poly5 :=
  p5Add (p5Mul (p5Const (rD * tD)) p2)
        (p5Mul (p5Mul (p5Const (2 * rD * tN + 2 * rN * tD)) p3) pEc)

private def tanL_hi_p5 (p3 p2 : Poly5) (tN tD : Int) : Poly5 :=
  p5Add (p5Mul (p5Const tD) p2)
        (p5Mul (p5Mul (p5Const (2 * tN + tD)) p3) pEc)

private theorem eval5_tanA_p5 (p3 p2 p1 : Poly5) (tN tD dD D W s u : Int) :
    eval5 (tanA_p5 p3 p2 p1 tN tD dD) D W s u 0 =
    dD * tD * (3 * eval5 p3 D W s u 0 * tN ^ 2 * ecD D W s ^ 2 +
               2 * eval5 p2 D W s u 0 * tD * tN * ecD D W s +
               eval5 p1 D W s u 0 * tD ^ 2) := by
  simp [tanA_p5, eval5_add, eval5_mul, eval5_const, eval5_pow, eval5_pEc]; grind

private theorem eval5_tanC_p5 (p3 p2 p0 : Poly5) (aD rD tN tD dN dD D W s u : Int) :
    eval5 (tanC_p5 p3 p2 p0 aD rD tN tD dN dD) D W s u 0 =
    dD * (2 * eval5 p3 D W s u 0 * tN ^ 3 * ecD D W s ^ 3 +
          eval5 p2 D W s u 0 * tD * tN ^ 2 * ecD D W s ^ 2 -
          eval5 p0 D W s u 0 * tD ^ 3) +
    dN * tD ^ 3 * 565 * aD * rD ^ 2 * D ^ 2 * ecD D W s ^ 2 := by
  simp [tanC_p5, pD, eval5_add, eval5_sub, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pEc]; grind

private theorem eval5_tanL_lo_p5 (p3 p2 : Poly5) (rN rD tN tD D W s u : Int) :
    eval5 (tanL_lo_p5 p3 p2 rN rD tN tD) D W s u 0 =
    rD * (eval5 p2 D W s u 0 * tD + 2 * eval5 p3 D W s u 0 * tN * ecD D W s) +
    eval5 p3 D W s u 0 * tD * (2 * rN * ecD D W s) := by
  simp [tanL_lo_p5, eval5_add, eval5_mul, eval5_const, eval5_pEc]; grind

private theorem eval5_tanL_hi_p5 (p3 p2 : Poly5) (tN tD D W s u : Int) :
    eval5 (tanL_hi_p5 p3 p2 tN tD) D W s u 0 =
    eval5 p2 D W s u 0 * tD + 2 * eval5 p3 D W s u 0 * tN * ecD D W s +
    eval5 p3 D W s u 0 * tD * ecD D W s := by
  simp [tanL_hi_p5, eval5_add, eval5_mul, eval5_const, eval5_pEc]; grind

/-! ### Part 4: Four Generic Box-Refutation Lemmas (`TRIV`, `TAN_lo`, `TAN_hi`, `LINC`) -/

private theorem refute_16B_TRIV {D W s u : Int} (hD : 0 < D)
    (pMain : Poly5) (k1 k2 : Int) (eD : Nat) (hk1 : 0 < k1) (hk2 : 0 < k2)
    (heq : p5Mul (p5Const k1) (p5Mul (p5Pow pD eD) pTriv16B) == p5Mul (p5Const k2) pMain)
    (hpos : 0 < eval5 pMain D W s u 0)
    (hTriv : Triv16B_int D W s u ≤ 0) : False := by
  have hev := congrArg (fun p => eval5 p D W s u 0) (eq_of_beq heq)
  simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pTriv16B] at hev
  have hL : k1 * (D ^ eD * Triv16B_int D W s u) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hk1)
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (int_pow_pos' hD eD)) hTriv)
  have hR : 0 < k2 * eval5 pMain D W s u 0 := Int.mul_pos hk2 hpos
  omega

/-- Generic `TAN` box refutation (`side = lo`, tangent on `[0, 2T]`, other piece `[2T, ec]`). -/
private theorem refute_16B_TAN_lo {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (aN aD rN rD tN tD dN dD : Int)
    (haN0 : 0 ≤ aN) (haN1 : aN ≤ aD) (haD : 0 < aD)
    (hrN : 0 < rN) (hr2 : 2 * rN < rD) (htD : 0 < tD) (hdN : 0 ≤ dN) (hdD : 0 < dD)
    (pA_b pL_b pO_b pM_b : Poly5)
    (kA1 kA2 kL1 kL2 kO1 kO2 kM1 kM2 : Int)
    (eDA eDL eDO_D eDO_S eDM : Nat)
    (hkA1 : 0 < kA1) (hkA2 : 0 < kA2)
    (hkL1 : 0 < kL1) (hkL2 : 0 < kL2)
    (hkO1 : 0 < kO1) (hkO2 : 0 < kO2)
    (hkM1 : 0 < kM1) (hkM2 : 0 < kM2)
    (hO_v4 : p5Var4Zero pO_b = true)
    (hA_eq : p5Mul (p5Const kA1) (p5Mul (p5Pow pD eDA) (tanA_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) tN tD dD)) == p5Mul (p5Const kA2) pA_b)
    (hL_eq : p5Mul (p5Const kL1) (p5Mul (p5Pow pD eDL) (tanL_lo_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) rN rD tN tD)) == p5Mul (p5Const kL2) pL_b)
    (hO_eq :
      let pA := tanA_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) tN tD dD
      let pC := tanC_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_0 aN aD rN) aD rD tN tD dN dD
      let pSpan := p5Mul (p5Const (rD - 2 * rN)) pEc
      let pDiff := p5Sub (p5Mul (p5Const (dD * tD ^ 3)) (pEvalCubic (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) (pHhi_0 aN aD rN) pU))
                         (p5Sub (p5Mul pA pU) pC)
      let pComp := p5Comp4 pO_b (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const rD) pU) (p5Mul (p5Const (2 * rN)) pEc)))
      p5Mul (p5Const kO1) (p5Mul (p5Pow pD eDO_D) (p5Mul (p5Pow pSpan eDO_S) pDiff)) == p5Mul (p5Const kO2) pComp)
    (hM_eq :
      let pA := tanA_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) tN tD dD
      let pC := tanC_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_0 aN aD rN) aD rD tN tD dN dD
      p5Mul (p5Const kM1) (p5Mul (p5Pow pD eDM) (pMain16B_AC aN aD rN rD pA pC (p5Const (dD * tD ^ 3)))) == p5Mul (p5Const kM2) pM_b)
    (hA_pos : 0 < eval5 pA_b D W s 0 0)
    (hL_pos : 0 < eval5 pL_b D W s 0 0)
    (hO_pos : ∀ (D' W' s' u' : Int),
      D' = D * ((rD - 2 * rN) * ecD D W s) → W' = W * ((rD - 2 * rN) * ecD D W s) → s' = s * ((rD - 2 * rN) * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 pO_b D' W' s' u' 0)
    (hM_pos : 0 < eval5 pM_b D W s u 0)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  let pA := tanA_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) tN tD dD
  let pC := tanC_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_0 aN aD rN) aD rD tN tD dN dD
  let A_v := eval5 pA D W s 0 0
  let C_v := eval5 pC D W s 0 0
  let K_v := dD * tD ^ 3
  have hK_pos : 0 < K_v := Int.mul_pos hdD (int_pow_pos' htD 3)
  have hA_v_pos : 0 < A_v := by
    have hev := congrArg (fun p => eval5 p D W s 0 0) (eq_of_beq hA_eq)
    simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0] at hev
    exact pos_of_pos_mul' (Int.mul_pos hkA1 (int_pow_pos' hD eDA)) (by rw [Int.mul_assoc, hev]; exact Int.mul_pos hkA2 hA_pos)
  have hL_v_pos : 0 < eval5 (tanL_lo_p5 (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) rN rD tN tD) D W s 0 0 := by
    have hev := congrArg (fun p => eval5 p D W s 0 0) (eq_of_beq hL_eq)
    simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0] at hev
    exact pos_of_pos_mul' (Int.mul_pos hkL1 (int_pow_pos' hD eDL)) (by rw [Int.mul_assoc, hev]; exact Int.mul_pos hkL2 hL_pos)
  -- Check linear support A_v * c - C_v ≤ K_v * H16B_pw c for all c ∈ [0, ec]
  have hSupp : ∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_v * c - C_v ≤ K_v * H16B_pw aN aD rN rD D W s c := by
    intro c hc0 hc1
    unfold H16B_pw
    by_cases hle : rD * c ≤ 2 * rN * ecD D W s
    · simp only [hle, ↓reduceIte]
      have ha3_neg : Hlo_3 aN aD rD ≤ 0 := by
        have hrD2 : 0 ≤ rD ^ 2 := int_sq_nonneg' rD
        have hpos : 0 ≤ 565 * (aD + 2 * aN) * rD ^ 2 := Int.mul_nonneg (by omega) hrD2
        have hneg : Hlo_3 aN aD rD = -(565 * (aD + 2 * aN) * rD ^ 2) := by unfold Hlo_3; grind
        omega
      have hL_c : 0 ≤ Hlo_2 aN aD rN rD D W s * tD + 2 * Hlo_3 aN aD rD * tN * ecD D W s + Hlo_3 aN aD rD * tD * c := by
        rw [eval5_tanL_lo_p5, eval5_pHlo_3, eval5_pHlo_2] at hL_v_pos
        have hrD_pos : 0 < rD := by omega
        have hstep : Hlo_3 aN aD rD * tD * (2 * rN * ecD D W s) ≤ Hlo_3 aN aD rD * tD * (rD * c) :=
          Int.mul_le_mul_of_nonpos_left (Int.mul_nonpos_of_nonpos_of_nonneg ha3_neg (Int.le_of_lt htD)) hle
        have hmul : 0 ≤ rD * (Hlo_2 aN aD rN rD D W s * tD + 2 * Hlo_3 aN aD rD * tN * ecD D W s + Hlo_3 aN aD rD * tD * c) := by
          grind
        exact nonneg_of_pos_mul' hrD_pos hmul
      have hdC_nn : 0 ≤ dN * tD ^ 3 * 565 * aD * rD ^ 2 * D ^ 2 * ecD D W s ^ 2 := by
        have h1 : 0 ≤ dN * tD ^ 3 := Int.mul_nonneg hdN (Int.le_of_lt (int_pow_pos' htD 3))
        have h2 : 0 ≤ rD ^ 2 := int_sq_nonneg' rD
        have h3 : 0 ≤ D ^ 2 := int_sq_nonneg' D
        have h4 : 0 ≤ ecD D W s ^ 2 := int_sq_nonneg' _
        have h5 : 0 ≤ 565 * aD := by omega
        have h6 := Int.mul_nonneg (Int.mul_nonneg h1 h5) (Int.mul_nonneg h2 (Int.mul_nonneg h3 h4))
        grind
      have htan0 := cubic_tan_ge (a3 := Hlo_3 aN aD rD) (a2 := Hlo_2 aN aD rN rD D W s)
        (a1 := Hlo_1 aN aD rN rD D W s) (a0 := Hlo_0 aN aD rN D W s)
        (tN := tN) (tD := tD) (ec := ecD D W s) (c := c) (dC := 0) htD (Int.le_refl 0) ha3_neg hL_c
      have htanD := Int.mul_le_mul_of_nonneg_left htan0 (Int.le_of_lt hdD)
      have hAv : A_v = dD * tD * (3 * Hlo_3 aN aD rD * tN ^ 2 * ecD D W s ^ 2 +
                                  2 * Hlo_2 aN aD rN rD D W s * tD * tN * ecD D W s +
                                  Hlo_1 aN aD rN rD D W s * tD ^ 2) := by
        dsimp only [A_v, pA]; rw [eval5_tanA_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_1]
      have hCv : C_v = dD * (2 * Hlo_3 aN aD rD * tN ^ 3 * ecD D W s ^ 3 +
                             Hlo_2 aN aD rN rD D W s * tD * tN ^ 2 * ecD D W s ^ 2 -
                             Hlo_0 aN aD rN D W s * tD ^ 3) +
                       dN * tD ^ 3 * 565 * aD * rD ^ 2 * D ^ 2 * ecD D W s ^ 2 := by
        dsimp only [C_v, pC]; rw [eval5_tanC_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_0]
      unfold H16B_lo
      dsimp only [K_v] at *
      rw [hAv, hCv]; grind
    · simp only [hle, ↓reduceIte]
      have hspan_pos : 0 < (rD - 2 * rN) * ecD D W s := Int.mul_pos (by omega) hec
      let span := (rD - 2 * rN) * ecD D W s
      have hu0' : 0 ≤ D * (rD * c - 2 * rN * ecD D W s) := Int.mul_nonneg (Int.le_of_lt hD) (by omega)
      have hu1' : D * (rD * c - 2 * rN * ecD D W s) ≤ D * span := by
        have hrD_pos : 0 < rD := by omega
        have hrc : rD * c ≤ rD * ecD D W s := Int.mul_le_mul_of_nonneg_left hc1 (Int.le_of_lt hrD_pos)
        exact Int.mul_le_mul_of_nonneg_left (by dsimp only [span]; grind) (Int.le_of_lt hD)
      have hposO := hO_pos (D * span) (W * span) (s * span) (D * (rD * c - 2 * rN * ecD D W s)) rfl rfl rfl hu0' hu1'
      have hev := congrArg (fun p => eval5 p D W s c 0) (eq_of_beq hO_eq)
      simp only [pD, pW, pS, pU, eval5_mul, eval5_sub, eval5_const, eval5_pow, eval5_var0, eval5_var3, eval5_pEc, eval5_pEvalCubic, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_1, eval5_pHhi_0] at hev
      rw [eval5_p5Comp4 pO_b _ _ _ _ hO_v4] at hev
      simp only [eval5_mul, eval5_sub, eval5_const, eval5_var0, eval5_var1, eval5_var2, eval5_var3, eval5_pEc] at hev
      have hAv_c : eval5 pA D W s c 0 = A_v := by
        dsimp only [A_v, pA]; simp [eval5_tanA_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_1]
      have hCv_c : eval5 pC D W s c 0 = C_v := by
        dsimp only [C_v, pC]; simp [eval5_tanC_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_0]
      rw [hAv_c, hCv_c] at hev
      have hsc_pos : 0 < kO1 * (D ^ eDO_D * span ^ eDO_S) :=
        Int.mul_pos hkO1 (Int.mul_pos (int_pow_pos' hD eDO_D) (int_pow_pos' hspan_pos eDO_S))
      have hdiff_pos : 0 < K_v * H16B_hi aN aD rN rD D W s c - (A_v * c - C_v) := by
        apply pos_of_pos_mul' hsc_pos
        dsimp only [K_v, H16B_hi, span] at hev ⊢
        rw [show kO1 * (D ^ eDO_D * ((rD - 2 * rN) * ecD D W s) ^ eDO_S) *
            (dD * tD ^ 3 * evalCubicI (Hhi_3 aD rD) (Hhi_2 aN aD rD D W s) (Hhi_1 aN aD rN rD D W s) (Hhi_0 aN aD rN D W s) c - (A_v * c - C_v)) =
            kO1 * (D ^ eDO_D * (((rD - 2 * rN) * ecD D W s) ^ eDO_S *
            (dD * tD ^ 3 * evalCubicI (Hhi_3 aD rD) (Hhi_2 aN aD rD D W s) (Hhi_1 aN aD rN rD D W s) (Hhi_0 aN aD rN D W s) c - (A_v * c - C_v)))) by grind]
        rw [hev]
        exact Int.mul_pos hkO2 hposO
      omega
  have hMain_le : Main16B_AC_int aN aD rN rD D W s u A_v C_v K_v ≤ 0 :=
    hGraphAC aN aD rN rD A_v C_v K_v haN0 haN1 haD hrN hr2 hK_pos hA_v_pos hSupp
  have hevM := congrArg (fun p => eval5 p D W s u 0) (eq_of_beq hM_eq)
  simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pMain16B_AC] at hevM
  have hAv_u : eval5 pA D W s u 0 = A_v := by
    dsimp only [A_v, pA]; simp [eval5_tanA_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_1]
  have hCv_u : eval5 pC D W s u 0 = C_v := by
    dsimp only [C_v, pC]; simp [eval5_tanC_p5, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_0]
  rw [hAv_u, hCv_u] at hevM
  have hL : kM1 * (D ^ eDM * Main16B_AC_int aN aD rN rD D W s u A_v C_v K_v) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hkM1)
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (int_pow_pos' hD eDM)) hMain_le)
  have hR : 0 < kM2 * eval5 pM_b D W s u 0 := Int.mul_pos hkM2 hM_pos
  dsimp only [K_v] at hL; omega

/-- Generic `TAN` box refutation (`side = hi`, tangent on `[2T, ec]`, other piece `[0, 2T]`). -/
private theorem refute_16B_TAN_hi {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (aN aD rN rD tN tD dN dD : Int)
    (haN0 : 0 ≤ aN) (haN1 : aN ≤ aD) (haD : 0 < aD)
    (hrN : 0 < rN) (hr2 : 2 * rN < rD) (htD : 0 < tD) (hdN : 0 ≤ dN) (hdD : 0 < dD)
    (pA_b pL_b pO_b pM_b : Poly5)
    (kA1 kA2 kL1 kL2 kO1 kO2 kM1 kM2 : Int)
    (eDA eDL eDO_D eDO_S eDM : Nat)
    (hkA1 : 0 < kA1) (hkA2 : 0 < kA2)
    (hkL1 : 0 < kL1) (hkL2 : 0 < kL2)
    (hkO1 : 0 < kO1) (hkO2 : 0 < kO2)
    (hkM1 : 0 < kM1) (hkM2 : 0 < kM2)
    (hO_v4 : p5Var4Zero pO_b = true)
    (hA_eq : p5Mul (p5Const kA1) (p5Mul (p5Pow pD eDA) (tanA_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) tN tD dD)) == p5Mul (p5Const kA2) pA_b)
    (hL_eq : p5Mul (p5Const kL1) (p5Mul (p5Pow pD eDL) (tanL_hi_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) tN tD)) == p5Mul (p5Const kL2) pL_b)
    (hO_eq :
      let pA := tanA_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) tN tD dD
      let pC := tanC_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_0 aN aD rN) aD rD tN tD dN dD
      let pSpan := p5Mul (p5Const (2 * rN)) pEc
      let pDiff := p5Sub (p5Mul (p5Const (dD * tD ^ 3)) (pEvalCubic (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) (pHlo_0 aN aD rN) pU))
                         (p5Sub (p5Mul pA pU) pC)
      let pComp := p5Comp4 pO_b (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const rD) pU))
      p5Mul (p5Const kO1) (p5Mul (p5Pow pD eDO_D) (p5Mul (p5Pow pSpan eDO_S) pDiff)) == p5Mul (p5Const kO2) pComp)
    (hM_eq :
      let pA := tanA_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) tN tD dD
      let pC := tanC_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_0 aN aD rN) aD rD tN tD dN dD
      p5Mul (p5Const kM1) (p5Mul (p5Pow pD eDM) (pMain16B_AC aN aD rN rD pA pC (p5Const (dD * tD ^ 3)))) == p5Mul (p5Const kM2) pM_b)
    (hA_pos : 0 < eval5 pA_b D W s 0 0)
    (hL_pos : 0 < eval5 pL_b D W s 0 0)
    (hO_pos : ∀ (D' W' s' u' : Int),
      D' = D * (2 * rN * ecD D W s) → W' = W * (2 * rN * ecD D W s) → s' = s * (2 * rN * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 pO_b D' W' s' u' 0)
    (hM_pos : 0 < eval5 pM_b D W s u 0)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  let pA := tanA_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) tN tD dD
  let pC := tanC_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_0 aN aD rN) aD rD tN tD dN dD
  let A_v := eval5 pA D W s 0 0
  let C_v := eval5 pC D W s 0 0
  let K_v := dD * tD ^ 3
  have hK_pos : 0 < K_v := Int.mul_pos hdD (int_pow_pos' htD 3)
  have hA_v_pos : 0 < A_v := by
    have hev := congrArg (fun p => eval5 p D W s 0 0) (eq_of_beq hA_eq)
    simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0] at hev
    exact pos_of_pos_mul' (Int.mul_pos hkA1 (int_pow_pos' hD eDA)) (by rw [Int.mul_assoc, hev]; exact Int.mul_pos hkA2 hA_pos)
  have hL_v_pos : 0 < eval5 (tanL_hi_p5 (pHhi_3 aD rD) (pHhi_2 aN aD rD) tN tD) D W s 0 0 := by
    have hev := congrArg (fun p => eval5 p D W s 0 0) (eq_of_beq hL_eq)
    simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0] at hev
    exact pos_of_pos_mul' (Int.mul_pos hkL1 (int_pow_pos' hD eDL)) (by rw [Int.mul_assoc, hev]; exact Int.mul_pos hkL2 hL_pos)
  have hSupp : ∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_v * c - C_v ≤ K_v * H16B_pw aN aD rN rD D W s c := by
    intro c hc0 hc1
    unfold H16B_pw
    by_cases hle : rD * c ≤ 2 * rN * ecD D W s
    · simp only [hle, ↓reduceIte]
      have hspan_pos : 0 < 2 * rN * ecD D W s := Int.mul_pos (by omega) hec
      let span := 2 * rN * ecD D W s
      have hrD_pos : 0 < rD := by omega
      have hu0' : 0 ≤ D * (rD * c) := Int.mul_nonneg (Int.le_of_lt hD) (Int.mul_nonneg (Int.le_of_lt hrD_pos) hc0)
      have hu1' : D * (rD * c) ≤ D * span := Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hD)
      have hposO := hO_pos (D * span) (W * span) (s * span) (D * (rD * c)) rfl rfl rfl hu0' hu1'
      have hev := congrArg (fun p => eval5 p D W s c 0) (eq_of_beq hO_eq)
      simp only [pD, pW, pS, pU, eval5_mul, eval5_sub, eval5_const, eval5_pow, eval5_var0, eval5_var3, eval5_pEc, eval5_pEvalCubic, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_1, eval5_pHlo_0] at hev
      rw [eval5_p5Comp4 pO_b _ _ _ _ hO_v4] at hev
      simp only [eval5_mul, eval5_const, eval5_var0, eval5_var1, eval5_var2, eval5_var3, eval5_pEc] at hev
      have hAv_c : eval5 pA D W s c 0 = A_v := by
        dsimp only [A_v, pA]; simp [eval5_tanA_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_1]
      have hCv_c : eval5 pC D W s c 0 = C_v := by
        dsimp only [C_v, pC]; simp [eval5_tanC_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_0]
      rw [hAv_c, hCv_c] at hev
      have hsc_pos : 0 < kO1 * (D ^ eDO_D * span ^ eDO_S) :=
        Int.mul_pos hkO1 (Int.mul_pos (int_pow_pos' hD eDO_D) (int_pow_pos' hspan_pos eDO_S))
      have hdiff_pos : 0 < K_v * H16B_lo aN aD rN rD D W s c - (A_v * c - C_v) := by
        apply pos_of_pos_mul' hsc_pos
        dsimp only [K_v, H16B_lo, span] at hev ⊢
        rw [show kO1 * (D ^ eDO_D * (2 * rN * ecD D W s) ^ eDO_S) *
            (dD * tD ^ 3 * evalCubicI (Hlo_3 aN aD rD) (Hlo_2 aN aD rN rD D W s) (Hlo_1 aN aD rN rD D W s) (Hlo_0 aN aD rN D W s) c - (A_v * c - C_v)) =
            kO1 * (D ^ eDO_D * ((2 * rN * ecD D W s) ^ eDO_S *
            (dD * tD ^ 3 * evalCubicI (Hlo_3 aN aD rD) (Hlo_2 aN aD rN rD D W s) (Hlo_1 aN aD rN rD D W s) (Hlo_0 aN aD rN D W s) c - (A_v * c - C_v)))) by grind]
        rw [hev]
        exact Int.mul_pos hkO2 hposO
      omega
    · simp only [hle, ↓reduceIte]
      have ha3_neg : Hhi_3 aD rD ≤ 0 := by
        have hrD2 : 0 ≤ rD ^ 2 := int_sq_nonneg' rD
        have hpos : 0 ≤ 1695 * aD * rD ^ 2 := Int.mul_nonneg (by omega) hrD2
        have hneg : Hhi_3 aD rD = -(1695 * aD * rD ^ 2) := by unfold Hhi_3; grind
        omega
      have hL_c : 0 ≤ Hhi_2 aN aD rD D W s * tD + 2 * Hhi_3 aD rD * tN * ecD D W s + Hhi_3 aD rD * tD * c := by
        rw [eval5_tanL_hi_p5, eval5_pHhi_3, eval5_pHhi_2] at hL_v_pos
        have hstep : Hhi_3 aD rD * tD * ecD D W s ≤ Hhi_3 aD rD * tD * c :=
          Int.mul_le_mul_of_nonpos_left (Int.mul_nonpos_of_nonpos_of_nonneg ha3_neg (Int.le_of_lt htD)) hc1
        omega
      have hdC_nn : 0 ≤ dN * tD ^ 3 * 565 * aD * rD ^ 2 * D ^ 2 * ecD D W s ^ 2 := by
        have h1 : 0 ≤ dN * tD ^ 3 := Int.mul_nonneg hdN (Int.le_of_lt (int_pow_pos' htD 3))
        have h2 : 0 ≤ rD ^ 2 := int_sq_nonneg' rD
        have h3 : 0 ≤ D ^ 2 := int_sq_nonneg' D
        have h4 : 0 ≤ ecD D W s ^ 2 := int_sq_nonneg' _
        have h5 : 0 ≤ 565 * aD := by omega
        have h6 := Int.mul_nonneg (Int.mul_nonneg h1 h5) (Int.mul_nonneg h2 (Int.mul_nonneg h3 h4))
        grind
      have htan0 := cubic_tan_ge (a3 := Hhi_3 aD rD) (a2 := Hhi_2 aN aD rD D W s)
        (a1 := Hhi_1 aN aD rN rD D W s) (a0 := Hhi_0 aN aD rN D W s)
        (tN := tN) (tD := tD) (ec := ecD D W s) (c := c) (dC := 0) htD (Int.le_refl 0) ha3_neg hL_c
      have htanD := Int.mul_le_mul_of_nonneg_left htan0 (Int.le_of_lt hdD)
      have hAv : A_v = dD * tD * (3 * Hhi_3 aD rD * tN ^ 2 * ecD D W s ^ 2 +
                                  2 * Hhi_2 aN aD rD D W s * tD * tN * ecD D W s +
                                  Hhi_1 aN aD rN rD D W s * tD ^ 2) := by
        dsimp only [A_v, pA]; rw [eval5_tanA_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_1]
      have hCv : C_v = dD * (2 * Hhi_3 aD rD * tN ^ 3 * ecD D W s ^ 3 +
                             Hhi_2 aN aD rD D W s * tD * tN ^ 2 * ecD D W s ^ 2 -
                             Hhi_0 aN aD rN D W s * tD ^ 3) +
                       dN * tD ^ 3 * 565 * aD * rD ^ 2 * D ^ 2 * ecD D W s ^ 2 := by
        dsimp only [C_v, pC]; rw [eval5_tanC_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_0]
      unfold H16B_hi
      dsimp only [K_v] at *
      rw [hAv, hCv]; grind
  have hMain_le : Main16B_AC_int aN aD rN rD D W s u A_v C_v K_v ≤ 0 :=
    hGraphAC aN aD rN rD A_v C_v K_v haN0 haN1 haD hrN hr2 hK_pos hA_v_pos hSupp
  have hevM := congrArg (fun p => eval5 p D W s u 0) (eq_of_beq hM_eq)
  simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pMain16B_AC] at hevM
  have hAv_u : eval5 pA D W s u 0 = A_v := by
    dsimp only [A_v, pA]; simp [eval5_tanA_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_1]
  have hCv_u : eval5 pC D W s u 0 = C_v := by
    dsimp only [C_v, pC]; simp [eval5_tanC_p5, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_0]
  rw [hAv_u, hCv_u] at hevM
  have hL : kM1 * (D ^ eDM * Main16B_AC_int aN aD rN rD D W s u A_v C_v K_v) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hkM1)
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (int_pow_pos' hD eDM)) hMain_le)
  have hR : 0 < kM2 * eval5 pM_b D W s u 0 := Int.mul_pos hkM2 hM_pos
  dsimp only [K_v] at hL; omega

/-- Generic `LINC` box refutation (`B16`, `B17`): constant `A = AN/AD`, affine `C(W, s)`. -/
private theorem refute_16B_LINC {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (aN aD rN rD : Int) (haN0 : 0 ≤ aN) (haN1 : aN ≤ aD) (haD : 0 < aD)
    (hrN : 0 < rN) (hr2 : 2 * rN < rD)
    (K_sc A_c : Int) (hK_pos : 0 < K_sc) (hAc_pos : 0 < A_c)
    (pC : Poly5) (pLo_b pHi_b pM_b : Poly5)
    (kLo1 kLo2 kHi1 kHi2 kM1 kM2 : Int)
    (eDLo_D eDLo_S eDHi_D eDHi_S eDM_L eDM_R : Nat)
    (hkLo1 : 0 < kLo1) (hkLo2 : 0 < kLo2)
    (hkHi1 : 0 < kHi1) (hkHi2 : 0 < kHi2)
    (hkM1 : 0 < kM1) (hkM2 : 0 < kM2)
    (hLo_v4 : p5Var4Zero pLo_b = true) (hHi_v4 : p5Var4Zero pHi_b = true)
    (hC_indep : ∀ c1 c2 : Int, eval5 pC D W s c1 0 = eval5 pC D W s c2 0)
    (hLo_eq :
      let pA := p5Mul (p5Const A_c) (p5Pow pD 4)
      let pSpan := p5Mul (p5Const (2 * rN)) pEc
      let pDiff := p5Sub (p5Mul (p5Const K_sc) (pEvalCubic (pHlo_3 aN aD rD) (pHlo_2 aN aD rN rD) (pHlo_1 aN aD rN rD) (pHlo_0 aN aD rN) pU))
                         (p5Sub (p5Mul pA pU) pC)
      let pComp := p5Comp4 pLo_b (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const rD) pU))
      p5Mul (p5Const kLo1) (p5Mul (p5Pow pD eDLo_D) (p5Mul (p5Pow pSpan eDLo_S) pDiff)) == p5Mul (p5Const kLo2) pComp)
    (hHi_eq :
      let pA := p5Mul (p5Const A_c) (p5Pow pD 4)
      let pSpan := p5Mul (p5Const (rD - 2 * rN)) pEc
      let pDiff := p5Sub (p5Mul (p5Const K_sc) (pEvalCubic (pHhi_3 aD rD) (pHhi_2 aN aD rD) (pHhi_1 aN aD rN rD) (pHhi_0 aN aD rN) pU))
                         (p5Sub (p5Mul pA pU) pC)
      let pComp := p5Comp4 pHi_b (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const rD) pU) (p5Mul (p5Const (2 * rN)) pEc)))
      p5Mul (p5Const kHi1) (p5Mul (p5Pow pD eDHi_D) (p5Mul (p5Pow pSpan eDHi_S) pDiff)) == p5Mul (p5Const kHi2) pComp)
    (hM_eq :
      let pA := p5Mul (p5Const A_c) (p5Pow pD 4)
      p5Mul (p5Const kM1) (p5Mul (p5Pow pD eDM_L) (pMain16B_AC aN aD rN rD pA pC (p5Const K_sc))) == p5Mul (p5Const kM2) (p5Mul (p5Pow pD eDM_R) pM_b))
    (hLo_pos : ∀ (D' W' s' u' : Int),
      D' = D * (2 * rN * ecD D W s) → W' = W * (2 * rN * ecD D W s) → s' = s * (2 * rN * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 pLo_b D' W' s' u' 0)
    (hHi_pos : ∀ (D' W' s' u' : Int),
      D' = D * ((rD - 2 * rN) * ecD D W s) → W' = W * ((rD - 2 * rN) * ecD D W s) → s' = s * ((rD - 2 * rN) * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 pHi_b D' W' s' u' 0)
    (hM_pos : 0 < eval5 pM_b D W s u 0)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc' : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc' → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc' * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc' ≤ 0) : False := by
  let A_v := A_c * D ^ 4
  let C_v := eval5 pC D W s 0 0
  have hA_v_pos : 0 < A_v := Int.mul_pos hAc_pos (int_pow_pos' hD 4)
  have hSupp : ∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_v * c - C_v ≤ K_sc * H16B_pw aN aD rN rD D W s c := by
    intro c hc0 hc1
    unfold H16B_pw
    by_cases hle : rD * c ≤ 2 * rN * ecD D W s
    · simp only [hle, ↓reduceIte]
      have hspan_pos : 0 < 2 * rN * ecD D W s := Int.mul_pos (by omega) hec
      let span := 2 * rN * ecD D W s
      have hrD_pos : 0 < rD := by omega
      have hposL := hLo_pos (D * span) (W * span) (s * span) (D * (rD * c)) rfl rfl rfl
        (Int.mul_nonneg (Int.le_of_lt hD) (Int.mul_nonneg (Int.le_of_lt hrD_pos) hc0))
        (Int.mul_le_mul_of_nonneg_left hle (Int.le_of_lt hD))
      have hev := congrArg (fun p => eval5 p D W s c 0) (eq_of_beq hLo_eq)
      simp only [pD, pW, pS, pU, eval5_mul, eval5_sub, eval5_const, eval5_pow, eval5_var0, eval5_var3, eval5_pEc, eval5_pEvalCubic, eval5_pHlo_3, eval5_pHlo_2, eval5_pHlo_1, eval5_pHlo_0] at hev
      rw [eval5_p5Comp4 pLo_b _ _ _ _ hLo_v4] at hev
      simp only [eval5_mul, eval5_const, eval5_var0, eval5_var1, eval5_var2, eval5_var3, eval5_pEc] at hev
      rw [hC_indep c 0] at hev
      have hsc_pos : 0 < kLo1 * (D ^ eDLo_D * span ^ eDLo_S) :=
        Int.mul_pos hkLo1 (Int.mul_pos (int_pow_pos' hD eDLo_D) (int_pow_pos' hspan_pos eDLo_S))
      have hdiff_pos : 0 < K_sc * H16B_lo aN aD rN rD D W s c - (A_v * c - C_v) := by
        apply pos_of_pos_mul' hsc_pos
        dsimp only [A_v, C_v, H16B_lo, span] at hev ⊢
        rw [show kLo1 * (D ^ eDLo_D * (2 * rN * ecD D W s) ^ eDLo_S) *
            (K_sc * evalCubicI (Hlo_3 aN aD rD) (Hlo_2 aN aD rN rD D W s) (Hlo_1 aN aD rN rD D W s) (Hlo_0 aN aD rN D W s) c - (A_c * D ^ 4 * c - eval5 pC D W s 0 0)) =
            kLo1 * (D ^ eDLo_D * ((2 * rN * ecD D W s) ^ eDLo_S *
            (K_sc * evalCubicI (Hlo_3 aN aD rD) (Hlo_2 aN aD rN rD D W s) (Hlo_1 aN aD rN rD D W s) (Hlo_0 aN aD rN D W s) c - (A_c * D ^ 4 * c - eval5 pC D W s 0 0)))) by grind]
        rw [hev]
        exact Int.mul_pos hkLo2 hposL
      omega
    · simp only [hle, ↓reduceIte]
      have hspan_pos : 0 < (rD - 2 * rN) * ecD D W s := Int.mul_pos (by omega) hec
      let span := (rD - 2 * rN) * ecD D W s
      have hrD_pos : 0 < rD := by omega
      have hrc : rD * c ≤ rD * ecD D W s := Int.mul_le_mul_of_nonneg_left hc1 (Int.le_of_lt hrD_pos)
      have hposH := hHi_pos (D * span) (W * span) (s * span) (D * (rD * c - 2 * rN * ecD D W s)) rfl rfl rfl
        (Int.mul_nonneg (Int.le_of_lt hD) (by omega))
        (Int.mul_le_mul_of_nonneg_left (by dsimp only [span]; grind) (Int.le_of_lt hD))
      have hev := congrArg (fun p => eval5 p D W s c 0) (eq_of_beq hHi_eq)
      simp only [pD, pW, pS, pU, eval5_mul, eval5_sub, eval5_const, eval5_pow, eval5_var0, eval5_var3, eval5_pEc, eval5_pEvalCubic, eval5_pHhi_3, eval5_pHhi_2, eval5_pHhi_1, eval5_pHhi_0] at hev
      rw [eval5_p5Comp4 pHi_b _ _ _ _ hHi_v4] at hev
      simp only [eval5_mul, eval5_sub, eval5_const, eval5_var0, eval5_var1, eval5_var2, eval5_var3, eval5_pEc] at hev
      rw [hC_indep c 0] at hev
      have hsc_pos : 0 < kHi1 * (D ^ eDHi_D * span ^ eDHi_S) :=
        Int.mul_pos hkHi1 (Int.mul_pos (int_pow_pos' hD eDHi_D) (int_pow_pos' hspan_pos eDHi_S))
      have hdiff_pos : 0 < K_sc * H16B_hi aN aD rN rD D W s c - (A_v * c - C_v) := by
        apply pos_of_pos_mul' hsc_pos
        dsimp only [A_v, C_v, H16B_hi, span] at hev ⊢
        rw [show kHi1 * (D ^ eDHi_D * ((rD - 2 * rN) * ecD D W s) ^ eDHi_S) *
            (K_sc * evalCubicI (Hhi_3 aD rD) (Hhi_2 aN aD rD D W s) (Hhi_1 aN aD rN rD D W s) (Hhi_0 aN aD rN D W s) c - (A_c * D ^ 4 * c - eval5 pC D W s 0 0)) =
            kHi1 * (D ^ eDHi_D * (((rD - 2 * rN) * ecD D W s) ^ eDHi_S *
            (K_sc * evalCubicI (Hhi_3 aD rD) (Hhi_2 aN aD rD D W s) (Hhi_1 aN aD rN rD D W s) (Hhi_0 aN aD rN D W s) c - (A_c * D ^ 4 * c - eval5 pC D W s 0 0)))) by grind]
        rw [hev]
        exact Int.mul_pos hkHi2 hposH
      omega
  have hMain_le : Main16B_AC_int aN aD rN rD D W s u A_v C_v K_sc ≤ 0 :=
    hGraphAC aN aD rN rD A_v C_v K_sc haN0 haN1 haD hrN hr2 hK_pos hA_v_pos hSupp
  have hevM := congrArg (fun p => eval5 p D W s u 0) (eq_of_beq hM_eq)
  simp only [pD, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_pMain16B_AC] at hevM
  rw [hC_indep u 0] at hevM
  have hL : kM1 * (D ^ eDM_L * Main16B_AC_int aN aD rN rD D W s u A_v C_v K_sc) ≤ 0 :=
    Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hkM1)
      (Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt (int_pow_pos' hD eDM_L)) hMain_le)
  have hR : 0 < kM2 * (D ^ eDM_R * eval5 pM_b D W s u 0) :=
    Int.mul_pos hkM2 (Int.mul_pos (int_pow_pos' hD eDM_R) hM_pos)
  dsimp only [A_v, C_v] at hL; omega

/-! ### Part 5: Per-Box Kernel Reflection Checks & Proofs (All 21 Boxes) -/

private theorem bridge_chk_B01_triv :
    (p5Mul (p5Const 264500000) (p5Mul (p5Pow pD 0) pTriv16B) == p5Mul (p5Const 1) p16b_B01_triv_main) = true := by decide +kernel

private theorem bridge_B01_triv {D W s u : Int} (hD : 0 < D)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 0 * D ≤ 10 * s) (hs1 : 10 * s ≤ 1 * D)
    (hu0 : 0 * D ≤ 1 * u) (hu1 : 1 * u ≤ 1 * D)
    (hTriv : Triv16B_int D W s u ≤ 0) : False :=
  refute_16B_TRIV hD p16b_B01_triv_main 264500000 1 0 (by decide) (by decide) bridge_chk_B01_triv
    (pos16b_B01_triv_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hTriv


private theorem bridge_chk_B02_loS_lo_A :
    (p5Mul (p5Const 26450) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_1 0 1 9 40) 19 40 1)) == p5Mul (p5Const 113) p16b_B02_loS_lo_A) = true := by decide +kernel
private theorem bridge_chk_B02_loS_lo_L :
    (p5Mul (p5Const 23) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) 19 40)) == p5Mul (p5Const 452) p16b_B02_loS_lo_L) = true := by decide +kernel
private theorem bridge_chk_B02_loS_lo_O :
    (let pA := tanA_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_1 0 1 9 40) 19 40 1
     let pC := tanC_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_0 0 1 9) 1 40 19 40 0 1
     let pSpan := (p5Mul (p5Const 18) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 64000) (pEvalCubic (pHlo_3 0 1 40) (pHlo_2 0 1 9 40) (pHlo_1 0 1 9 40) (pHlo_0 0 1 9) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B02_loS_lo_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 40) pU))
     p5Mul (p5Const 97336000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B02_loS_lo_O2 : (p16b_B02_loS_lo_oth1 == p16b_B02_loS_lo_oth2) = true := by decide +kernel
private theorem bridge_chk_B02_loS_lo_Ov4 : p5Var4Zero p16b_B02_loS_lo_oth1 = true := by decide +kernel
private theorem bridge_chk_B02_loS_lo_M :
    (let pA := tanA_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_1 0 1 9 40) 19 40 1
     let pC := tanC_p5 (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_0 0 1 9) 1 40 19 40 0 1
     p5Mul (p5Const 1253687680000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 9 40 pA pC (p5Const 64000))) == p5Mul (p5Const 113) p16b_B02_loS_lo_main) = true := by decide +kernel

private theorem bridge_B02_loS_lo {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 1 * D ≤ 10 * s) (hs1 : 10 * s ≤ 5 * D)
    (hu0 : 0 * D ≤ 10 * u) (hu1 : 10 * u ≤ 7 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (18 * ecD D W s) →
      W' = W * (18 * ecD D W s) →
      s' = s * (18 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B02_loS_lo_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 18 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 1 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B02_loS_lo_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B02_loS_lo_O2]
      exact pos16b_B02_loS_lo_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 0 1 9 40 19 40 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B02_loS_lo_A p16b_B02_loS_lo_L p16b_B02_loS_lo_oth1 p16b_B02_loS_lo_main
    26450 113 23 452 97336000000 113 1253687680000000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B02_loS_lo_Ov4 bridge_chk_B02_loS_lo_A bridge_chk_B02_loS_lo_L bridge_chk_B02_loS_lo_O bridge_chk_B02_loS_lo_M
    (pos16b_B02_loS_lo_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B02_loS_lo_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B02_loS_lo_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B03_loS_hi_A :
    (p5Mul (p5Const 13225) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) (pHlo_1 2 5 9 40) 7 20 1)) == p5Mul (p5Const 2) p16b_B03_loS_hi_A) = true := by decide +kernel
private theorem bridge_chk_B03_loS_hi_L :
    (p5Mul (p5Const 23) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) 9 40 7 20)) == p5Mul (p5Const 9040) p16b_B03_loS_hi_L) = true := by decide +kernel
private theorem bridge_chk_B03_loS_hi_O :
    (let pA := tanA_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) (pHlo_1 2 5 9 40) 7 20 1
     let pC := tanC_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) (pHlo_0 2 5 9) 5 40 7 20 0 1
     let pSpan := (p5Mul (p5Const 22) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 8000) (pEvalCubic (pHhi_3 5 40) (pHhi_2 2 5 40) (pHhi_1 2 5 9 40) (pHhi_0 2 5 9) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B03_loS_hi_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 40) pU) (p5Mul (p5Const 18) pEc)))
     p5Mul (p5Const 778688000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B03_loS_hi_O2 : (p16b_B03_loS_hi_oth1 == p16b_B03_loS_hi_oth2) = true := by decide +kernel
private theorem bridge_chk_B03_loS_hi_Ov4 : p5Var4Zero p16b_B03_loS_hi_oth1 = true := by decide +kernel
private theorem bridge_chk_B03_loS_hi_M :
    (let pA := tanA_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) (pHlo_1 2 5 9 40) 7 20 1
     let pC := tanC_p5 (pHlo_3 2 5 40) (pHlo_2 2 5 9 40) (pHlo_0 2 5 9) 5 40 7 20 0 1
     p5Mul (p5Const 2686473600000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 2 5 9 40 pA pC (p5Const 8000))) == p5Mul (p5Const 1) p16b_B03_loS_hi_main) = true := by decide +kernel

private theorem bridge_B03_loS_hi {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 1 * D ≤ 10 * s) (hs1 : 10 * s ≤ 5 * D)
    (hu0 : 7 * D ≤ 10 * u) (hu1 : 10 * u ≤ 10 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (22 * ecD D W s) →
      W' = W * (22 * ecD D W s) →
      s' = s * (22 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B03_loS_hi_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 22 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 1 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B03_loS_hi_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B03_loS_hi_O2]
      exact pos16b_B03_loS_hi_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 2 5 9 40 7 20 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B03_loS_hi_A p16b_B03_loS_hi_L p16b_B03_loS_hi_oth1 p16b_B03_loS_hi_main
    13225 2 23 9040 778688000000 1 2686473600000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B03_loS_hi_Ov4 bridge_chk_B03_loS_hi_A bridge_chk_B03_loS_hi_L bridge_chk_B03_loS_hi_O bridge_chk_B03_loS_hi_M
    (pos16b_B03_loS_hi_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B03_loS_hi_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B03_loS_hi_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B04_mS_lo_A :
    (p5Mul (p5Const 19044) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200)) == p5Mul (p5Const 113) p16b_B04_mS_lo_A) = true := by decide +kernel
private theorem bridge_chk_B04_mS_lo_L :
    (p5Mul (p5Const 276) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) 2 5)) == p5Mul (p5Const 113) p16b_B04_mS_lo_L) = true := by decide +kernel
private theorem bridge_chk_B04_mS_lo_O :
    (let pA := tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200
     let pC := tanC_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_0 0 1 1) 1 5 2 5 1 200
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 25000) (pEvalCubic (pHlo_3 0 1 5) (pHlo_2 0 1 1 5) (pHlo_1 0 1 1 5) (pHlo_0 0 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B04_mS_lo_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 5) pU))
     p5Mul (p5Const 13140360000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B04_mS_lo_O2 : (p16b_B04_mS_lo_oth1 == p16b_B04_mS_lo_oth2) = true := by decide +kernel
private theorem bridge_chk_B04_mS_lo_Ov4 : p5Var4Zero p16b_B04_mS_lo_oth1 = true := by decide +kernel
private theorem bridge_chk_B04_mS_lo_M :
    (let pA := tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200
     let pC := tanC_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_0 0 1 1) 1 5 2 5 1 200
     p5Mul (p5Const 108802180800000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 1 5 pA pC (p5Const 25000))) == p5Mul (p5Const 113) p16b_B04_mS_lo_main) = true := by decide +kernel

private theorem bridge_B04_mS_lo {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 5 * D ≤ 10 * s) (hs1 : 10 * s ≤ 8 * D)
    (hu0 : 0 * D ≤ 5 * u) (hu1 : 5 * u ≤ 3 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B04_mS_lo_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 5 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 8 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B04_mS_lo_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B04_mS_lo_O2]
      exact pos16b_B04_mS_lo_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 0 1 1 5 2 5 1 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B04_mS_lo_A p16b_B04_mS_lo_L p16b_B04_mS_lo_oth1 p16b_B04_mS_lo_main
    19044 113 276 113 13140360000 113 108802180800000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B04_mS_lo_Ov4 bridge_chk_B04_mS_lo_A bridge_chk_B04_mS_lo_L bridge_chk_B04_mS_lo_O bridge_chk_B04_mS_lo_M
    (pos16b_B04_mS_lo_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B04_mS_lo_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B04_mS_lo_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B05_mS_mid_A :
    (p5Mul (p5Const 476100) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) (pHlo_1 1 5 9 40) 1 5 1)) == p5Mul (p5Const 1) p16b_B05_mS_mid_A) = true := by decide +kernel
private theorem bridge_chk_B05_mS_mid_L :
    (p5Mul (p5Const 3) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) 9 40 1 5)) == p5Mul (p5Const 45200) p16b_B05_mS_mid_L) = true := by decide +kernel
private theorem bridge_chk_B05_mS_mid_O :
    (let pA := tanA_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) (pHlo_1 1 5 9 40) 1 5 1
     let pC := tanC_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) (pHlo_0 1 5 9) 5 40 1 5 0 1
     let pSpan := (p5Mul (p5Const 22) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 125) (pEvalCubic (pHhi_3 5 40) (pHhi_2 1 5 40) (pHhi_1 1 5 9 40) (pHhi_0 1 5 9) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B05_mS_mid_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 40) pU) (p5Mul (p5Const 18) pEc)))
     p5Mul (p5Const 4204915200000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B05_mS_mid_O2 : (p16b_B05_mS_mid_oth1 == p16b_B05_mS_mid_oth2) = true := by decide +kernel
private theorem bridge_chk_B05_mS_mid_Ov4 : p5Var4Zero p16b_B05_mS_mid_oth1 = true := by decide +kernel
private theorem bridge_chk_B05_mS_mid_M :
    (let pA := tanA_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) (pHlo_1 1 5 9 40) 1 5 1
     let pC := tanC_p5 (pHlo_3 1 5 40) (pHlo_2 1 5 9 40) (pHlo_0 1 5 9) 5 40 1 5 0 1
     p5Mul (p5Const 3400068150000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 5 9 40 pA pC (p5Const 125))) == p5Mul (p5Const 1) p16b_B05_mS_mid_main) = true := by decide +kernel

private theorem bridge_B05_mS_mid {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 5 * D ≤ 10 * s) (hs1 : 10 * s ≤ 8 * D)
    (hu0 : 12 * D ≤ 20 * u) (hu1 : 20 * u ≤ 15 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (22 * ecD D W s) →
      W' = W * (22 * ecD D W s) →
      s' = s * (22 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B05_mS_mid_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 22 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 5 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 8 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B05_mS_mid_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B05_mS_mid_O2]
      exact pos16b_B05_mS_mid_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 1 5 9 40 1 5 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B05_mS_mid_A p16b_B05_mS_mid_L p16b_B05_mS_mid_oth1 p16b_B05_mS_mid_main
    476100 1 3 45200 4204915200000 1 3400068150000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B05_mS_mid_Ov4 bridge_chk_B05_mS_mid_A bridge_chk_B05_mS_mid_L bridge_chk_B05_mS_mid_O bridge_chk_B05_mS_mid_M
    (pos16b_B05_mS_mid_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B05_mS_mid_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B05_mS_mid_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B06_mS_hi_A :
    (p5Mul (p5Const 47610) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 11 40 1)) == p5Mul (p5Const 1) p16b_B06_mS_hi_A) = true := by decide +kernel
private theorem bridge_chk_B06_mS_hi_L :
    (p5Mul (p5Const 69) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) 11 40)) == p5Mul (p5Const 1) p16b_B06_mS_hi_L) = true := by decide +kernel
private theorem bridge_chk_B06_mS_hi_O :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 11 40 1
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 11 40 0 1
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 64000) (pEvalCubic (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) (pHlo_0 1 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B06_mS_hi_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 10) pU))
     p5Mul (p5Const 328509000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B06_mS_hi_O2 : (p16b_B06_mS_hi_oth1 == p16b_B06_mS_hi_oth2) = true := by decide +kernel
private theorem bridge_chk_B06_mS_hi_Ov4 : p5Var4Zero p16b_B06_mS_hi_oth1 = true := by decide +kernel
private theorem bridge_chk_B06_mS_hi_M :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 11 40 1
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 11 40 0 1
     p5Mul (p5Const 4533424200000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 1 1 10 pA pC (p5Const 64000))) == p5Mul (p5Const 1) p16b_B06_mS_hi_main) = true := by decide +kernel

private theorem bridge_B06_mS_hi {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 5 * D ≤ 10 * s) (hs1 : 10 * s ≤ 8 * D)
    (hu0 : 3 * D ≤ 4 * u) (hu1 : 4 * u ≤ 4 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B06_mS_hi_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 5 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 8 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B06_mS_hi_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B06_mS_hi_O2]
      exact pos16b_B06_mS_hi_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 1 1 1 10 11 40 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B06_mS_hi_A p16b_B06_mS_hi_L p16b_B06_mS_hi_oth1 p16b_B06_mS_hi_main
    47610 1 69 1 328509000000 1 4533424200000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B06_mS_hi_Ov4 bridge_chk_B06_mS_hi_A bridge_chk_B06_mS_hi_L bridge_chk_B06_mS_hi_O bridge_chk_B06_mS_hi_M
    (pos16b_B06_mS_hi_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B06_mS_hi_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B06_mS_hi_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B07_hW2_lo_A :
    (p5Mul (p5Const 105625) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200)) == p5Mul (p5Const 12204) p16b_B07_hW2_lo_A) = true := by decide +kernel
private theorem bridge_chk_B07_hW2_lo_L :
    (p5Mul (p5Const 1625) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) 1 3)) == p5Mul (p5Const 12204) p16b_B07_hW2_lo_L) = true := by decide +kernel
private theorem bridge_chk_B07_hW2_lo_O :
    (let pA := tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200
     let pC := tanC_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_0 0 1 1) 1 6 1 3 1 200
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 5400) (pEvalCubic (pHlo_3 0 1 6) (pHlo_2 0 1 1 6) (pHlo_1 0 1 1 6) (pHlo_0 0 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B07_hW2_lo_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 6) pU))
     p5Mul (p5Const 2746250000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1017) pComp) = true := by decide +kernel
private theorem bridge_chk_B07_hW2_lo_O2 : (p16b_B07_hW2_lo_oth1 == p16b_B07_hW2_lo_oth2) = true := by decide +kernel
private theorem bridge_chk_B07_hW2_lo_Ov4 : p5Var4Zero p16b_B07_hW2_lo_oth1 = true := by decide +kernel
private theorem bridge_chk_B07_hW2_lo_M :
    (let pA := tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200
     let pC := tanC_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_0 0 1 1) 1 6 1 3 1 200
     p5Mul (p5Const 4462656250000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 1 6 pA pC (p5Const 5400))) == p5Mul (p5Const 3051) p16b_B07_hW2_lo_main) = true := by decide +kernel

private theorem bridge_B07_hW2_lo {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 633 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 0 * D ≤ 2 * u) (hu1 : 2 * u ≤ 1 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B07_hW2_lo_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 633 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B07_hW2_lo_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B07_hW2_lo_O2]
      exact pos16b_B07_hW2_lo_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 0 1 1 6 1 3 1 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B07_hW2_lo_A p16b_B07_hW2_lo_L p16b_B07_hW2_lo_oth1 p16b_B07_hW2_lo_main
    105625 12204 1625 12204 2746250000 1017 4462656250000 3051 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B07_hW2_lo_Ov4 bridge_chk_B07_hW2_lo_A bridge_chk_B07_hW2_lo_L bridge_chk_B07_hW2_lo_O bridge_chk_B07_hW2_lo_M
    (pos16b_B07_hW2_lo_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B07_hW2_lo_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B07_hW2_lo_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B08_hW2_mid_A :
    (p5Mul (p5Const 1690) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) (pHlo_1 1 3 9 40) 1 5 1)) == p5Mul (p5Const 1) p16b_B08_hW2_mid_A) = true := by decide +kernel
private theorem bridge_chk_B08_hW2_mid_L :
    (p5Mul (p5Const 13) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) 9 40 1 5)) == p5Mul (p5Const 90400) p16b_B08_hW2_mid_L) = true := by decide +kernel
private theorem bridge_chk_B08_hW2_mid_O :
    (let pA := tanA_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) (pHlo_1 1 3 9 40) 1 5 1
     let pC := tanC_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) (pHlo_0 1 3 9) 3 40 1 5 0 1
     let pSpan := (p5Mul (p5Const 22) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 125) (pEvalCubic (pHhi_3 3 40) (pHhi_2 1 3 40) (pHhi_1 1 3 9 40) (pHhi_0 1 3 9) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B08_hW2_mid_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 40) pU) (p5Mul (p5Const 18) pEc)))
     p5Mul (p5Const 17576000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B08_hW2_mid_O2 : (p16b_B08_hW2_mid_oth1 == p16b_B08_hW2_mid_oth2) = true := by decide +kernel
private theorem bridge_chk_B08_hW2_mid_Ov4 : p5Var4Zero p16b_B08_hW2_mid_oth1 = true := by decide +kernel
private theorem bridge_chk_B08_hW2_mid_M :
    (let pA := tanA_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) (pHlo_1 1 3 9 40) 1 5 1
     let pC := tanC_p5 (pHlo_3 1 3 40) (pHlo_2 1 3 9 40) (pHlo_0 1 3 9) 3 40 1 5 0 1
     p5Mul (p5Const 357012500000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 3 9 40 pA pC (p5Const 125))) == p5Mul (p5Const 1) p16b_B08_hW2_mid_main) = true := by decide +kernel

private theorem bridge_B08_hW2_mid {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 633 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 2 * D ≤ 4 * u) (hu1 : 4 * u ≤ 3 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (22 * ecD D W s) →
      W' = W * (22 * ecD D W s) →
      s' = s * (22 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B08_hW2_mid_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 22 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 633 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B08_hW2_mid_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B08_hW2_mid_O2]
      exact pos16b_B08_hW2_mid_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 1 3 9 40 1 5 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B08_hW2_mid_A p16b_B08_hW2_mid_L p16b_B08_hW2_mid_oth1 p16b_B08_hW2_mid_main
    1690 1 13 90400 17576000000 1 357012500000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B08_hW2_mid_Ov4 bridge_chk_B08_hW2_mid_A bridge_chk_B08_hW2_mid_L bridge_chk_B08_hW2_mid_O bridge_chk_B08_hW2_mid_M
    (pos16b_B08_hW2_mid_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B08_hW2_mid_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B08_hW2_mid_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B09_hW2_hi_A :
    (p5Mul (p5Const 169) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 200)) == p5Mul (p5Const 2) p16b_B09_hW2_hi_A) = true := by decide +kernel
private theorem bridge_chk_B09_hW2_hi_L :
    (p5Mul (p5Const 13) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) 1 5)) == p5Mul (p5Const 4) p16b_B09_hW2_hi_L) = true := by decide +kernel
private theorem bridge_chk_B09_hW2_hi_O :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 200
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 5 1 200
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 25000) (pEvalCubic (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) (pHlo_0 1 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B09_hW2_hi_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 10) pU))
     p5Mul (p5Const 21970000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B09_hW2_hi_O2 : (p16b_B09_hW2_hi_oth1 == p16b_B09_hW2_hi_oth2) = true := by decide +kernel
private theorem bridge_chk_B09_hW2_hi_Ov4 : p5Var4Zero p16b_B09_hW2_hi_oth1 = true := by decide +kernel
private theorem bridge_chk_B09_hW2_hi_M :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 200
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 5 1 200
     p5Mul (p5Const 7140250000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 1 1 10 pA pC (p5Const 25000))) == p5Mul (p5Const 1) p16b_B09_hW2_hi_main) = true := by decide +kernel

private theorem bridge_B09_hW2_hi {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 633 * D ≤ 100 * W) (hW1 : 100 * W ≤ 646 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 3 * D ≤ 4 * u) (hu1 : 4 * u ≤ 4 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B09_hW2_hi_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 633 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 646 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B09_hW2_hi_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B09_hW2_hi_O2]
      exact pos16b_B09_hW2_hi_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 1 1 1 10 1 5 1 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B09_hW2_hi_A p16b_B09_hW2_hi_L p16b_B09_hW2_hi_oth1 p16b_B09_hW2_hi_main
    169 2 13 4 21970000 1 7140250000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B09_hW2_hi_Ov4 bridge_chk_B09_hW2_hi_A bridge_chk_B09_hW2_hi_L bridge_chk_B09_hW2_hi_O bridge_chk_B09_hW2_hi_M
    (pos16b_B09_hW2_hi_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B09_hW2_hi_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B09_hW2_hi_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B10_hW1_lo_A :
    (p5Mul (p5Const 1250) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1)) == p5Mul (p5Const 113) p16b_B10_hW1_lo_A) = true := by decide +kernel
private theorem bridge_chk_B10_hW1_lo_L :
    (p5Mul (p5Const 1) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) 7 40 1 10)) == p5Mul (p5Const 3616) p16b_B10_hW1_lo_L) = true := by decide +kernel
private theorem bridge_chk_B10_hW1_lo_O :
    (let pA := tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1
     let pC := tanC_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_0 0 1 7) 1 40 1 10 0 1
     let pSpan := (p5Mul (p5Const 26) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 1000) (pEvalCubic (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_1 0 1 7 40) (pHhi_0 0 1 7) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B10_hW1_lo_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 40) pU) (p5Mul (p5Const 14) pEc)))
     p5Mul (p5Const 1000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B10_hW1_lo_O2 : (p16b_B10_hW1_lo_oth1 == p16b_B10_hW1_lo_oth2) = true := by decide +kernel
private theorem bridge_chk_B10_hW1_lo_Ov4 : p5Var4Zero p16b_B10_hW1_lo_oth1 = true := by decide +kernel
private theorem bridge_chk_B10_hW1_lo_M :
    (let pA := tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1
     let pC := tanC_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_0 0 1 7) 1 40 1 10 0 1
     p5Mul (p5Const 281250000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 7 40 pA pC (p5Const 1000))) == p5Mul (p5Const 113) p16b_B10_hW1_lo_main) = true := by decide +kernel

private theorem bridge_B10_hW1_lo {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 633 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 0 * D ≤ 20 * u) (hu1 : 20 * u ≤ 9 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (26 * ecD D W s) →
      W' = W * (26 * ecD D W s) →
      s' = s * (26 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B10_hW1_lo_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 26 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 633 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B10_hW1_lo_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B10_hW1_lo_O2]
      exact pos16b_B10_hW1_lo_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 0 1 7 40 1 10 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B10_hW1_lo_A p16b_B10_hW1_lo_L p16b_B10_hW1_lo_oth1 p16b_B10_hW1_lo_main
    1250 113 1 3616 1000000000 113 281250000000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B10_hW1_lo_Ov4 bridge_chk_B10_hW1_lo_A bridge_chk_B10_hW1_lo_L bridge_chk_B10_hW1_lo_O bridge_chk_B10_hW1_lo_M
    (pos16b_B10_hW1_lo_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B10_hW1_lo_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B10_hW1_lo_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B11_hW1_m1_A :
    (p5Mul (p5Const 20000) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) (pHlo_1 1 5 1 5) 7 40 1)) == p5Mul (p5Const 1) p16b_B11_hW1_m1_A) = true := by decide +kernel
private theorem bridge_chk_B11_hW1_m1_L :
    (p5Mul (p5Const 8) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) 1 5 7 40)) == p5Mul (p5Const 565) p16b_B11_hW1_m1_L) = true := by decide +kernel
private theorem bridge_chk_B11_hW1_m1_O :
    (let pA := tanA_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) (pHlo_1 1 5 1 5) 7 40 1
     let pC := tanC_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) (pHlo_0 1 5 1) 5 5 7 40 0 1
     let pSpan := (p5Mul (p5Const 3) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 64000) (pEvalCubic (pHhi_3 5 5) (pHhi_2 1 5 5) (pHhi_1 1 5 1 5) (pHhi_0 1 5 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B11_hW1_m1_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 5) pU) (p5Mul (p5Const 2) pEc)))
     p5Mul (p5Const 4000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B11_hW1_m1_O2 : (p16b_B11_hW1_m1_oth1 == p16b_B11_hW1_m1_oth2) = true := by decide +kernel
private theorem bridge_chk_B11_hW1_m1_Ov4 : p5Var4Zero p16b_B11_hW1_m1_oth1 = true := by decide +kernel
private theorem bridge_chk_B11_hW1_m1_M :
    (let pA := tanA_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) (pHlo_1 1 5 1 5) 7 40 1
     let pC := tanC_p5 (pHlo_3 1 5 5) (pHlo_2 1 5 1 5) (pHlo_0 1 5 1) 5 5 7 40 0 1
     p5Mul (p5Const 40000000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 5 1 5 pA pC (p5Const 64000))) == p5Mul (p5Const 1) p16b_B11_hW1_m1_main) = true := by decide +kernel

private theorem bridge_B11_hW1_m1 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 633 * D)
    (hs0 : 8 * D ≤ 10 * s) (hs1 : 10 * s ≤ 9 * D)
    (hu0 : 9 * D ≤ 20 * u) (hu1 : 20 * u ≤ 14 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (3 * ecD D W s) →
      W' = W * (3 * ecD D W s) →
      s' = s * (3 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B11_hW1_m1_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 3 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 633 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 8 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 9 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B11_hW1_m1_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B11_hW1_m1_O2]
      exact pos16b_B11_hW1_m1_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 1 5 1 5 7 40 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B11_hW1_m1_A p16b_B11_hW1_m1_L p16b_B11_hW1_m1_oth1 p16b_B11_hW1_m1_main
    20000 1 8 565 4000000000 1 40000000000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B11_hW1_m1_Ov4 bridge_chk_B11_hW1_m1_A bridge_chk_B11_hW1_m1_L bridge_chk_B11_hW1_m1_O bridge_chk_B11_hW1_m1_M
    (pos16b_B11_hW1_m1_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B11_hW1_m1_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B11_hW1_m1_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B12_hW1_h1_A :
    (p5Mul (p5Const 250000) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 4 1)) == p5Mul (p5Const 1) p16b_B12_hW1_h1_A) = true := by decide +kernel
private theorem bridge_chk_B12_hW1_h1_L :
    (p5Mul (p5Const 50) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) 1 4)) == p5Mul (p5Const 1) p16b_B12_hW1_h1_L) = true := by decide +kernel
private theorem bridge_chk_B12_hW1_h1_O :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 4 1
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 4 0 1
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 64) (pEvalCubic (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) (pHlo_0 1 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B12_hW1_h1_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 10) pU))
     p5Mul (p5Const 125000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B12_hW1_h1_O2 : (p16b_B12_hW1_h1_oth1 == p16b_B12_hW1_h1_oth2) = true := by decide +kernel
private theorem bridge_chk_B12_hW1_h1_Ov4 : p5Var4Zero p16b_B12_hW1_h1_oth1 = true := by decide +kernel
private theorem bridge_chk_B12_hW1_h1_M :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 4 1
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 4 0 1
     p5Mul (p5Const 150000000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 1 1 10 pA pC (p5Const 64))) == p5Mul (p5Const 1) p16b_B12_hW1_h1_main) = true := by decide +kernel

private theorem bridge_B12_hW1_h1 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 633 * D)
    (hs0 : 8 * D ≤ 10 * s) (hs1 : 10 * s ≤ 9 * D)
    (hu0 : 7 * D ≤ 10 * u) (hu1 : 10 * u ≤ 10 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B12_hW1_h1_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 633 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 8 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 9 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B12_hW1_h1_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B12_hW1_h1_O2]
      exact pos16b_B12_hW1_h1_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 1 1 1 10 1 4 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B12_hW1_h1_A p16b_B12_hW1_h1_L p16b_B12_hW1_h1_oth1 p16b_B12_hW1_h1_main
    250000 1 50 1 125000000000 1 150000000000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B12_hW1_h1_Ov4 bridge_chk_B12_hW1_h1_A bridge_chk_B12_hW1_h1_L bridge_chk_B12_hW1_h1_O bridge_chk_B12_hW1_h1_M
    (pos16b_B12_hW1_h1_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B12_hW1_h1_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B12_hW1_h1_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B13_hW1_m2_A :
    (p5Mul (p5Const 5000) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1)) == p5Mul (p5Const 113) p16b_B13_hW1_m2_A) = true := by decide +kernel
private theorem bridge_chk_B13_hW1_m2_L :
    (p5Mul (p5Const 1) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) 7 40 1 10)) == p5Mul (p5Const 1808) p16b_B13_hW1_m2_L) = true := by decide +kernel
private theorem bridge_chk_B13_hW1_m2_O :
    (let pA := tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1
     let pC := tanC_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_0 0 1 7) 1 40 1 10 0 1
     let pSpan := (p5Mul (p5Const 26) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 1000) (pEvalCubic (pHhi_3 1 40) (pHhi_2 0 1 40) (pHhi_1 0 1 7 40) (pHhi_0 0 1 7) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B13_hW1_m2_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 40) pU) (p5Mul (p5Const 14) pEc)))
     p5Mul (p5Const 8000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B13_hW1_m2_O2 : (p16b_B13_hW1_m2_oth1 == p16b_B13_hW1_m2_oth2) = true := by decide +kernel
private theorem bridge_chk_B13_hW1_m2_Ov4 : p5Var4Zero p16b_B13_hW1_m2_oth1 = true := by decide +kernel
private theorem bridge_chk_B13_hW1_m2_M :
    (let pA := tanA_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_1 0 1 7 40) 1 10 1
     let pC := tanC_p5 (pHlo_3 0 1 40) (pHlo_2 0 1 7 40) (pHlo_0 0 1 7) 1 40 1 10 0 1
     p5Mul (p5Const 750000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 7 40 pA pC (p5Const 1000))) == p5Mul (p5Const 113) p16b_B13_hW1_m2_main) = true := by decide +kernel

private theorem bridge_B13_hW1_m2 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 633 * D)
    (hs0 : 9 * D ≤ 10 * s) (hs1 : 10 * s ≤ 10 * D)
    (hu0 : 9 * D ≤ 20 * u) (hu1 : 20 * u ≤ 12 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (26 * ecD D W s) →
      W' = W * (26 * ecD D W s) →
      s' = s * (26 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B13_hW1_m2_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 26 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 633 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 9 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 10 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B13_hW1_m2_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B13_hW1_m2_O2]
      exact pos16b_B13_hW1_m2_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 0 1 7 40 1 10 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B13_hW1_m2_A p16b_B13_hW1_m2_L p16b_B13_hW1_m2_oth1 p16b_B13_hW1_m2_main
    5000 113 1 1808 8000000000 113 750000000000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B13_hW1_m2_Ov4 bridge_chk_B13_hW1_m2_A bridge_chk_B13_hW1_m2_L bridge_chk_B13_hW1_m2_O bridge_chk_B13_hW1_m2_M
    (pos16b_B13_hW1_m2_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B13_hW1_m2_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B13_hW1_m2_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B14_hW1b_h2_A :
    (p5Mul (p5Const 40000) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) (pHlo_1 2 5 1 5) 1 5 1)) == p5Mul (p5Const 1) p16b_B14_hW1b_h2_A) = true := by decide +kernel
private theorem bridge_chk_B14_hW1b_h2_L :
    (p5Mul (p5Const 8) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) 1 5 1 5)) == p5Mul (p5Const 113) p16b_B14_hW1b_h2_L) = true := by decide +kernel
private theorem bridge_chk_B14_hW1b_h2_O :
    (let pA := tanA_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) (pHlo_1 2 5 1 5) 1 5 1
     let pC := tanC_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) (pHlo_0 2 5 1) 5 5 1 5 0 1
     let pSpan := (p5Mul (p5Const 3) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 125) (pEvalCubic (pHhi_3 5 5) (pHhi_2 2 5 5) (pHhi_1 2 5 1 5) (pHhi_0 2 5 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B14_hW1b_h2_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 5) pU) (p5Mul (p5Const 2) pEc)))
     p5Mul (p5Const 8000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B14_hW1b_h2_O2 : (p16b_B14_hW1b_h2_oth1 == p16b_B14_hW1b_h2_oth2) = true := by decide +kernel
private theorem bridge_chk_B14_hW1b_h2_Ov4 : p5Var4Zero p16b_B14_hW1b_h2_oth1 = true := by decide +kernel
private theorem bridge_chk_B14_hW1b_h2_M :
    (let pA := tanA_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) (pHlo_1 2 5 1 5) 1 5 1
     let pC := tanC_p5 (pHlo_3 2 5 5) (pHlo_2 2 5 1 5) (pHlo_0 2 5 1) 5 5 1 5 0 1
     p5Mul (p5Const 1000000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 2 5 1 5 pA pC (p5Const 125))) == p5Mul (p5Const 1) p16b_B14_hW1b_h2_main) = true := by decide +kernel

private theorem bridge_B14_hW1b_h2 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 628 * D ≤ 100 * W) (hW1 : 100 * W ≤ 633 * D)
    (hs0 : 9 * D ≤ 10 * s) (hs1 : 10 * s ≤ 10 * D)
    (hu0 : 3 * D ≤ 5 * u) (hu1 : 5 * u ≤ 5 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (3 * ecD D W s) →
      W' = W * (3 * ecD D W s) →
      s' = s * (3 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B14_hW1b_h2_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 3 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 628 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 633 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 9 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 10 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B14_hW1b_h2_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B14_hW1b_h2_O2]
      exact pos16b_B14_hW1b_h2_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 2 5 1 5 1 5 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B14_hW1b_h2_A p16b_B14_hW1b_h2_L p16b_B14_hW1b_h2_oth1 p16b_B14_hW1b_h2_main
    40000 1 8 113 8000000000 1 1000000000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B14_hW1b_h2_Ov4 bridge_chk_B14_hW1b_h2_A bridge_chk_B14_hW1b_h2_L bridge_chk_B14_hW1b_h2_O bridge_chk_B14_hW1b_h2_M
    (pos16b_B14_hW1b_h2_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B14_hW1b_h2_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B14_hW1b_h2_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_B15_hW1a_h2_A :
    (p5Mul (p5Const 1250) (p5Mul (p5Pow pD 0) (tanA_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) 7 40 1)) == p5Mul (p5Const 1) p16b_B15_hW1a_h2_A) = true := by decide +kernel
private theorem bridge_chk_B15_hW1a_h2_L :
    (p5Mul (p5Const 1) (p5Mul (p5Pow pD 0) (tanL_lo_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) 1 10 7 40)) == p5Mul (p5Const 226) p16b_B15_hW1a_h2_L) = true := by decide +kernel
private theorem bridge_chk_B15_hW1a_h2_O :
    (let pA := tanA_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) 7 40 1
     let pC := tanC_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_0 1 1 1) 1 10 7 40 0 1
     let pSpan := (p5Mul (p5Const 8) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 64000) (pEvalCubic (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) (pHhi_0 1 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_B15_hW1a_h2_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 10) pU) (p5Mul (p5Const 2) pEc)))
     p5Mul (p5Const 125000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B15_hW1a_h2_O2 : (p16b_B15_hW1a_h2_oth1 == p16b_B15_hW1a_h2_oth2) = true := by decide +kernel
private theorem bridge_chk_B15_hW1a_h2_Ov4 : p5Var4Zero p16b_B15_hW1a_h2_oth1 = true := by decide +kernel
private theorem bridge_chk_B15_hW1a_h2_M :
    (let pA := tanA_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) 7 40 1
     let pC := tanC_p5 (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_0 1 1 1) 1 10 7 40 0 1
     p5Mul (p5Const 375000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 1 1 10 pA pC (p5Const 64000))) == p5Mul (p5Const 1) p16b_B15_hW1a_h2_main) = true := by decide +kernel

private theorem bridge_B15_hW1a_h2 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 628 * D)
    (hs0 : 9 * D ≤ 10 * s) (hs1 : 10 * s ≤ 10 * D)
    (hu0 : 7 * D ≤ 10 * u) (hu1 : 10 * u ≤ 10 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (8 * ecD D W s) →
      W' = W * (8 * ecD D W s) →
      s' = s * (8 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B15_hW1a_h2_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 8 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 628 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 9 * D' ≤ 10 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 10 * s' ≤ 10 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_B15_hW1a_h2_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_B15_hW1a_h2_O2]
      exact pos16b_B15_hW1a_h2_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_lo hD hec 1 1 1 10 7 40 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_B15_hW1a_h2_A p16b_B15_hW1a_h2_L p16b_B15_hW1a_h2_oth1 p16b_B15_hW1a_h2_main
    1250 1 1 226 125000000 1 375000000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_B15_hW1a_h2_Ov4 bridge_chk_B15_hW1a_h2_A bridge_chk_B15_hW1a_h2_L bridge_chk_B15_hW1a_h2_O bridge_chk_B15_hW1a_h2_M
    (pos16b_B15_hW1a_h2_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_B15_hW1a_h2_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_B15_hW1a_h2_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private def pC_B16_hW1a_s1 : Poly5 := p5Add (p5Add (p5Mul (p5Const 426575) (p5Pow pD 6)) (p5Mul (p5Const 0) (p5Mul (p5Pow pD 5) pW))) (p5Mul (p5Const 0) (p5Mul (p5Pow pD 5) pS))
private theorem pC_B16_hW1a_s1_indep (D W s c1 c2 : Int) : eval5 pC_B16_hW1a_s1 D W s c1 0 = eval5 pC_B16_hW1a_s1 D W s c2 0 := by
  simp [pC_B16_hW1a_s1, pD, pW, pS, eval5_add, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_var1, eval5_var2]
private theorem bridge_chk_B16_hW1a_s1_Lo :
    (let pA := p5Mul (p5Const 2745900) (p5Pow pD 4)
     let pSpan := p5Mul (p5Const 18) pEc
     let pDiff := p5Sub (p5Mul (p5Const 4) (pEvalCubic (pHlo_3 0 1 50) (pHlo_2 0 1 9 50) (pHlo_1 0 1 9 50) (pHlo_0 0 1 9) pU))
                        (p5Sub (p5Mul pA pU) pC_B16_hW1a_s1)
     let pComp := p5Comp4 p16b_B16_hW1a_s1_lo1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 50) pU))
     p5Mul (p5Const 20000000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B16_hW1a_s1_Hi :
    (let pA := p5Mul (p5Const 2745900) (p5Pow pD 4)
     let pSpan := p5Mul (p5Const 32) pEc
     let pDiff := p5Sub (p5Mul (p5Const 4) (pEvalCubic (pHhi_3 1 50) (pHhi_2 0 1 50) (pHhi_1 0 1 9 50) (pHhi_0 0 1 9) pU))
                        (p5Sub (p5Mul pA pU) pC_B16_hW1a_s1)
     let pComp := p5Comp4 p16b_B16_hW1a_s1_hi1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 50) pU) (p5Mul (p5Const 18) pEc)))
     p5Mul (p5Const 78125000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_B16_hW1a_s1_lo_eq : ((p16b_B16_hW1a_s1_lo1 == p16b_B16_hW1a_s1_lo2) && (p16b_B16_hW1a_s1_lo1 == p16b_B16_hW1a_s1_lo3) && (p16b_B16_hW1a_s1_lo1 == p16b_B16_hW1a_s1_lo4)) = true := by decide +kernel
private theorem bridge_chk_B16_hW1a_s1_hi_eq : ((p16b_B16_hW1a_s1_hi1 == p16b_B16_hW1a_s1_hi2) && (p16b_B16_hW1a_s1_hi1 == p16b_B16_hW1a_s1_hi3) && (p16b_B16_hW1a_s1_hi1 == p16b_B16_hW1a_s1_hi4)) = true := by decide +kernel
private theorem bridge_chk_B16_hW1a_s1_v4 : (p5Var4Zero p16b_B16_hW1a_s1_lo1 && p5Var4Zero p16b_B16_hW1a_s1_hi1) = true := by decide +kernel
private theorem bridge_chk_B16_hW1a_s1_M :
    (let pA := p5Mul (p5Const 2745900) (p5Pow pD 4)
     p5Mul (p5Const 2500000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 9 50 pA pC_B16_hW1a_s1 (p5Const 4))) ==
     p5Mul (p5Const 113) (p5Mul (p5Pow pD 1) p16b_B16_hW1a_s1_main)) = true := by decide +kernel

private theorem bridge_B16_hW1a_s1 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 628 * D)
    (hs0 : 18 * D ≤ 20 * s) (hs1 : 20 * s ≤ 19 * D)
    (hu0 : 6 * D ≤ 10 * u) (hu1 : 10 * u ≤ 7 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hv4 := bridge_chk_B16_hW1a_s1_v4; simp only [Bool.and_eq_true] at hv4
  have hloq := bridge_chk_B16_hW1a_s1_lo_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hloq
  have hhiq := bridge_chk_B16_hW1a_s1_hi_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hhiq
  have hLo : ∀ (D' W' s' u' : Int),
      D' = D * (18 * ecD D W s) → W' = W * (18 * ecD D W s) → s' = s * (18 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B16_hW1a_s1_lo1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 18 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 628 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 18 * D' ≤ 20 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 20 * s' ≤ 19 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (4 * u') D' with h1 | h1
    · exact pos16b_B16_hW1a_s1_lo1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases Int.le_total (4 * u') (2 * D') with h2 | h2
      · rw [hloq.1.1]; exact pos16b_B16_hW1a_s1_lo2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases Int.le_total (4 * u') (3 * D') with h3 | h3
        · rw [hloq.1.2]; exact pos16b_B16_hW1a_s1_lo3 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hloq.2]; exact pos16b_B16_hW1a_s1_lo4 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hHi : ∀ (D' W' s' u' : Int),
      D' = D * (32 * ecD D W s) → W' = W * (32 * ecD D W s) → s' = s * (32 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B16_hW1a_s1_hi1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 32 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 628 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 18 * D' ≤ 20 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 20 * s' ≤ 19 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (4 * u') D' with h1 | h1
    · exact pos16b_B16_hW1a_s1_hi1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases Int.le_total (4 * u') (2 * D') with h2 | h2
      · rw [hhiq.1.1]; exact pos16b_B16_hW1a_s1_hi2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases Int.le_total (4 * u') (3 * D') with h3 | h3
        · rw [hhiq.1.2]; exact pos16b_B16_hW1a_s1_hi3 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hhiq.2]; exact pos16b_B16_hW1a_s1_hi4 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_LINC hD hec 0 1 9 50 (by decide) (by decide) (by decide) (by decide) (by decide)
    4 2745900 (by decide) (by decide) pC_B16_hW1a_s1 p16b_B16_hW1a_s1_lo1 p16b_B16_hW1a_s1_hi1 p16b_B16_hW1a_s1_main
    20000000000000 113 78125000000 113 2500000000 113 3 9 3 9 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hv4.1 hv4.2 (pC_B16_hW1a_s1_indep D W s) bridge_chk_B16_hW1a_s1_Lo bridge_chk_B16_hW1a_s1_Hi bridge_chk_B16_hW1a_s1_M
    hLo hHi (pos16b_B16_hW1a_s1_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hGraphAC


private def pC_B17_hW1a_s2 : Poly5 := p5Add (p5Add (p5Mul (p5Const 5020025) (p5Pow pD 6)) (p5Mul (p5Const (-776875)) (p5Mul (p5Pow pD 5) pW))) (p5Mul (p5Const 353125) (p5Mul (p5Pow pD 5) pS))
private theorem pC_B17_hW1a_s2_indep (D W s c1 c2 : Int) : eval5 pC_B17_hW1a_s2 D W s c1 0 = eval5 pC_B17_hW1a_s2 D W s c2 0 := by
  simp [pC_B17_hW1a_s2, pD, pW, pS, eval5_add, eval5_mul, eval5_const, eval5_pow, eval5_var0, eval5_var1, eval5_var2]
private theorem bridge_chk_B17_hW1a_s2_Lo :
    (let pA := p5Mul (p5Const 2966250) (p5Pow pD 4)
     let pSpan := p5Mul (p5Const 18) pEc
     let pDiff := p5Sub (p5Mul (p5Const 1) (pEvalCubic (pHlo_3 1 5 50) (pHlo_2 1 5 9 50) (pHlo_1 1 5 9 50) (pHlo_0 1 5 9) pU))
                        (p5Sub (p5Mul pA pU) pC_B17_hW1a_s2)
     let pComp := p5Comp4 p16b_B17_hW1a_s2_lo1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 50) pU))
     p5Mul (p5Const 80000000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B17_hW1a_s2_Hi :
    (let pA := p5Mul (p5Const 2966250) (p5Pow pD 4)
     let pSpan := p5Mul (p5Const 32) pEc
     let pDiff := p5Sub (p5Mul (p5Const 1) (pEvalCubic (pHhi_3 5 50) (pHhi_2 1 5 50) (pHhi_1 1 5 9 50) (pHhi_0 1 5 9) pU))
                        (p5Sub (p5Mul pA pU) pC_B17_hW1a_s2)
     let pComp := p5Comp4 p16b_B17_hW1a_s2_hi1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Sub (p5Mul (p5Const 50) pU) (p5Mul (p5Const 18) pEc)))
     p5Mul (p5Const 625000000000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_B17_hW1a_s2_lo_eq : ((p16b_B17_hW1a_s2_lo1 == p16b_B17_hW1a_s2_lo2) && (p16b_B17_hW1a_s2_lo1 == p16b_B17_hW1a_s2_lo3) && (p16b_B17_hW1a_s2_lo1 == p16b_B17_hW1a_s2_lo4)) = true := by decide +kernel
private theorem bridge_chk_B17_hW1a_s2_hi_eq : ((p16b_B17_hW1a_s2_hi1 == p16b_B17_hW1a_s2_hi2) && (p16b_B17_hW1a_s2_hi1 == p16b_B17_hW1a_s2_hi3) && (p16b_B17_hW1a_s2_hi1 == p16b_B17_hW1a_s2_hi4)) = true := by decide +kernel
private theorem bridge_chk_B17_hW1a_s2_v4 : (p5Var4Zero p16b_B17_hW1a_s2_lo1 && p5Var4Zero p16b_B17_hW1a_s2_hi1) = true := by decide +kernel
private theorem bridge_chk_B17_hW1a_s2_M :
    (let pA := p5Mul (p5Const 2966250) (p5Pow pD 4)
     p5Mul (p5Const 125000000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 5 9 50 pA pC_B17_hW1a_s2 (p5Const 1))) ==
     p5Mul (p5Const 1) (p5Mul (p5Pow pD 1) p16b_B17_hW1a_s2_main)) = true := by decide +kernel

private theorem bridge_B17_hW1a_s2 {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 623 * D ≤ 100 * W) (hW1 : 100 * W ≤ 628 * D)
    (hs0 : 19 * D ≤ 20 * s) (hs1 : 20 * s ≤ 20 * D)
    (hu0 : 6 * D ≤ 10 * u) (hu1 : 10 * u ≤ 7 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hv4 := bridge_chk_B17_hW1a_s2_v4; simp only [Bool.and_eq_true] at hv4
  have hloq := bridge_chk_B17_hW1a_s2_lo_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hloq
  have hhiq := bridge_chk_B17_hW1a_s2_hi_eq; simp only [Bool.and_eq_true, beq_iff_eq] at hhiq
  have hLo : ∀ (D' W' s' u' : Int),
      D' = D * (18 * ecD D W s) → W' = W * (18 * ecD D W s) → s' = s * (18 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B17_hW1a_s2_lo1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 18 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 628 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 19 * D' ≤ 20 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 20 * s' ≤ 20 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (4 * u') D' with h1 | h1
    · exact pos16b_B17_hW1a_s2_lo1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases Int.le_total (4 * u') (2 * D') with h2 | h2
      · rw [hloq.1.1]; exact pos16b_B17_hW1a_s2_lo2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases Int.le_total (4 * u') (3 * D') with h3 | h3
        · rw [hloq.1.2]; exact pos16b_B17_hW1a_s2_lo3 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hloq.2]; exact pos16b_B17_hW1a_s2_lo4 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hHi : ∀ (D' W' s' u' : Int),
      D' = D * (32 * ecD D W s) → W' = W * (32 * ecD D W s) → s' = s * (32 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_B17_hW1a_s2_hi1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 32 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 623 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 628 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 19 * D' ≤ 20 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 20 * s' ≤ 20 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (4 * u') D' with h1 | h1
    · exact pos16b_B17_hW1a_s2_hi1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rcases Int.le_total (4 * u') (2 * D') with h2 | h2
      · rw [hhiq.1.1]; exact pos16b_B17_hW1a_s2_hi2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      · rcases Int.le_total (4 * u') (3 * D') with h3 | h3
        · rw [hhiq.1.2]; exact pos16b_B17_hW1a_s2_hi3 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        · rw [hhiq.2]; exact pos16b_B17_hW1a_s2_hi4 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_LINC hD hec 1 5 9 50 (by decide) (by decide) (by decide) (by decide) (by decide)
    1 2966250 (by decide) (by decide) pC_B17_hW1a_s2 p16b_B17_hW1a_s2_lo1 p16b_B17_hW1a_s2_hi1 p16b_B17_hW1a_s2_main
    80000000000000 1 625000000000 1 125000000000 1 3 9 3 9 0 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    hv4.1 hv4.2 (pC_B17_hW1a_s2_indep D W s) bridge_chk_B17_hW1a_s2_Lo bridge_chk_B17_hW1a_s2_Hi bridge_chk_B17_hW1a_s2_M
    hLo hHi (pos16b_B17_hW1a_s2_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hGraphAC


private theorem bridge_chk_U01_triv :
    (p5Mul (p5Const 90250000) (p5Mul (p5Pow pD 0) pTriv16B) == p5Mul (p5Const 1) p16b_U01_triv_main) = true := by decide +kernel

private theorem bridge_U01_triv {D W s u : Int} (hD : 0 < D)
    (hW0 : 646 * D ≤ 100 * W) (hW1 : 100 * W ≤ 665 * D)
    (hs0 : 0 * D ≤ 5 * s) (hs1 : 5 * s ≤ 1 * D)
    (hu0 : 0 * D ≤ 1 * u) (hu1 : 1 * u ≤ 1 * D)
    (hTriv : Triv16B_int D W s u ≤ 0) : False :=
  refute_16B_TRIV hD p16b_U01_triv_main 90250000 1 0 (by decide) (by decide) bridge_chk_U01_triv
    (pos16b_U01_triv_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)) hTriv


private theorem bridge_chk_U02_mid_A :
    (p5Mul (p5Const 6498) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200)) == p5Mul (p5Const 113) p16b_U02_mid_A) = true := by decide +kernel
private theorem bridge_chk_U02_mid_L :
    (p5Mul (p5Const 114) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) 2 5)) == p5Mul (p5Const 113) p16b_U02_mid_L) = true := by decide +kernel
private theorem bridge_chk_U02_mid_O :
    (let pA := tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200
     let pC := tanC_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_0 0 1 1) 1 5 2 5 1 200
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 25000) (pEvalCubic (pHlo_3 0 1 5) (pHlo_2 0 1 1 5) (pHlo_1 0 1 1 5) (pHlo_0 0 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_U02_mid_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 5) pU))
     p5Mul (p5Const 16667370000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_U02_mid_O2 : (p16b_U02_mid_oth1 == p16b_U02_mid_oth2) = true := by decide +kernel
private theorem bridge_chk_U02_mid_Ov4 : p5Var4Zero p16b_U02_mid_oth1 = true := by decide +kernel
private theorem bridge_chk_U02_mid_M :
    (let pA := tanA_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_1 0 1 1 5) 2 5 200
     let pC := tanC_p5 (pHhi_3 1 5) (pHhi_2 0 1 5) (pHhi_0 0 1 1) 1 5 2 5 1 200
     p5Mul (p5Const 33779203200000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 1 5 pA pC (p5Const 25000))) == p5Mul (p5Const 113) p16b_U02_mid_main) = true := by decide +kernel

private theorem bridge_U02_mid {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 646 * D ≤ 100 * W) (hW1 : 100 * W ≤ 665 * D)
    (hs0 : 1 * D ≤ 5 * s) (hs1 : 5 * s ≤ 4 * D)
    (hu0 : 0 * D ≤ 1 * u) (hu1 : 1 * u ≤ 1 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_U02_mid_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 646 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 665 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 1 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 4 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_U02_mid_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_U02_mid_O2]
      exact pos16b_U02_mid_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 0 1 1 5 2 5 1 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_U02_mid_A p16b_U02_mid_L p16b_U02_mid_oth1 p16b_U02_mid_main
    6498 113 114 113 16667370000 113 33779203200000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_U02_mid_Ov4 bridge_chk_U02_mid_A bridge_chk_U02_mid_L bridge_chk_U02_mid_O bridge_chk_U02_mid_M
    (pos16b_U02_mid_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_U02_mid_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_U02_mid_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_U03_hi_loU_A :
    (p5Mul (p5Const 225625) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200)) == p5Mul (p5Const 6102) p16b_U03_hi_loU_A) = true := by decide +kernel
private theorem bridge_chk_U03_hi_loU_L :
    (p5Mul (p5Const 2375) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) 1 3)) == p5Mul (p5Const 12204) p16b_U03_hi_loU_L) = true := by decide +kernel
private theorem bridge_chk_U03_hi_loU_O :
    (let pA := tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200
     let pC := tanC_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_0 0 1 1) 1 6 1 3 1 200
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 5400) (pEvalCubic (pHlo_3 0 1 6) (pHlo_2 0 1 1 6) (pHlo_1 0 1 1 6) (pHlo_0 0 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_U03_hi_loU_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 6) pU))
     p5Mul (p5Const 8573750000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 113) pComp) = true := by decide +kernel
private theorem bridge_chk_U03_hi_loU_O2 : (p16b_U03_hi_loU_oth1 == p16b_U03_hi_loU_oth2) = true := by decide +kernel
private theorem bridge_chk_U03_hi_loU_Ov4 : p5Var4Zero p16b_U03_hi_loU_oth1 = true := by decide +kernel
private theorem bridge_chk_U03_hi_loU_M :
    (let pA := tanA_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_1 0 1 1 6) 1 3 200
     let pC := tanC_p5 (pHhi_3 1 6) (pHhi_2 0 1 6) (pHhi_0 0 1 1) 1 6 1 3 1 200
     p5Mul (p5Const 325802500000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 0 1 1 6 pA pC (p5Const 5400))) == p5Mul (p5Const 113) p16b_U03_hi_loU_main) = true := by decide +kernel

private theorem bridge_U03_hi_loU {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 646 * D ≤ 100 * W) (hW1 : 100 * W ≤ 665 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 0 * D ≤ 5 * u) (hu1 : 5 * u ≤ 3 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_U03_hi_loU_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 646 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 665 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_U03_hi_loU_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_U03_hi_loU_O2]
      exact pos16b_U03_hi_loU_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 0 1 1 6 1 3 1 200
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_U03_hi_loU_A p16b_U03_hi_loU_L p16b_U03_hi_loU_oth1 p16b_U03_hi_loU_main
    225625 6102 2375 12204 8573750000 113 325802500000000 113 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_U03_hi_loU_Ov4 bridge_chk_U03_hi_loU_A bridge_chk_U03_hi_loU_L bridge_chk_U03_hi_loU_O bridge_chk_U03_hi_loU_M
    (pos16b_U03_hi_loU_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_U03_hi_loU_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_U03_hi_loU_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC


private theorem bridge_chk_U04_hi_hiU_A :
    (p5Mul (p5Const 361) (p5Mul (p5Pow pD 0) (tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 100)) == p5Mul (p5Const 1) p16b_U04_hi_hiU_A) = true := by decide +kernel
private theorem bridge_chk_U04_hi_hiU_L :
    (p5Mul (p5Const 19) (p5Mul (p5Pow pD 0) (tanL_hi_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) 1 5)) == p5Mul (p5Const 4) p16b_U04_hi_hiU_L) = true := by decide +kernel
private theorem bridge_chk_U04_hi_hiU_O :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 100
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 5 1 100
     let pSpan := (p5Mul (p5Const 2) pEc)
     let pDiff := p5Sub (p5Mul (p5Const 12500) (pEvalCubic (pHlo_3 1 1 10) (pHlo_2 1 1 1 10) (pHlo_1 1 1 1 10) (pHlo_0 1 1 1) pU)) (p5Sub (p5Mul pA pU) pC)
     let pComp := p5Comp4 p16b_U04_hi_hiU_oth1 (p5Mul pD pSpan) (p5Mul pW pSpan) (p5Mul pS pSpan) (p5Mul pD (p5Mul (p5Const 10) pU))
     p5Mul (p5Const 3703860000) (p5Mul (p5Pow pD 3) (p5Mul (p5Pow pSpan 9) pDiff)) == p5Mul (p5Const 1) pComp) = true := by decide +kernel
private theorem bridge_chk_U04_hi_hiU_O2 : (p16b_U04_hi_hiU_oth1 == p16b_U04_hi_hiU_oth2) = true := by decide +kernel
private theorem bridge_chk_U04_hi_hiU_Ov4 : p5Var4Zero p16b_U04_hi_hiU_oth1 = true := by decide +kernel
private theorem bridge_chk_U04_hi_hiU_M :
    (let pA := tanA_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_1 1 1 1 10) 1 5 100
     let pC := tanC_p5 (pHhi_3 1 10) (pHhi_2 1 1 10) (pHhi_0 1 1 1) 1 10 1 5 1 100
     p5Mul (p5Const 9383112000000) (p5Mul (p5Pow pD 0) (pMain16B_AC 1 1 1 10 pA pC (p5Const 12500))) == p5Mul (p5Const 1) p16b_U04_hi_hiU_main) = true := by decide +kernel

private theorem bridge_U04_hi_hiU {D W s u : Int} (hD : 0 < D) (hec : 0 < ecD D W s)
    (hW0 : 646 * D ≤ 100 * W) (hW1 : 100 * W ≤ 665 * D)
    (hs0 : 4 * D ≤ 5 * s) (hs1 : 5 * s ≤ 5 * D)
    (hu0 : 3 * D ≤ 5 * u) (hu1 : 5 * u ≤ 5 * D)
    (hGraphAC : ∀ (aN' aD' rN' rD' A_sc C_sc K_sc : Int),
      0 ≤ aN' → aN' ≤ aD' → 0 < aD' → 0 < rN' → 2 * rN' < rD' → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN' aD' rN' rD' D W s c) →
      Main16B_AC_int aN' aD' rN' rD' D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hO : ∀ (D' W' s' u' : Int),
      D' = D * (2 * ecD D W s) →
      W' = W * (2 * ecD D W s) →
      s' = s * (2 * ecD D W s) →
      0 ≤ u' → u' ≤ D' → 0 < eval5 p16b_U04_hi_hiU_oth1 D' W' s' u' 0 := by
    intro D' W' s' u' hD' hW' hs' hu0' hu1'
    have hsp : 0 < 2 * ecD D W s := Int.mul_pos (by decide) hec
    have hD'p : 0 < D' := hD' ▸ Int.mul_pos hD hsp
    have hW0' : 646 * D' ≤ 100 * W' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW0 (Int.le_of_lt hsp); grind
    have hW1' : 100 * W' ≤ 665 * D' := by rw [hD', hW']; have := Int.mul_le_mul_of_nonneg_right hW1 (Int.le_of_lt hsp); grind
    have hs0' : 4 * D' ≤ 5 * s' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs0 (Int.le_of_lt hsp); grind
    have hs1' : 5 * s' ≤ 5 * D' := by rw [hD', hs']; have := Int.mul_le_mul_of_nonneg_right hs1 (Int.le_of_lt hsp); grind
    rcases Int.le_total (2 * u') D' with hlo | hhi
    · exact pos16b_U04_hi_hiU_oth1 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · rw [eq_of_beq bridge_chk_U04_hi_hiU_O2]
      exact pos16b_U04_hi_hiU_oth2 hD'p (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  exact refute_16B_TAN_hi hD hec 1 1 1 10 1 5 1 100
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    p16b_U04_hi_hiU_A p16b_U04_hi_hiU_L p16b_U04_hi_hiU_oth1 p16b_U04_hi_hiU_main
    361 1 19 4 3703860000 1 9383112000000 1 0 0 3 9 0
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    bridge_chk_U04_hi_hiU_Ov4 bridge_chk_U04_hi_hiU_A bridge_chk_U04_hi_hiU_L bridge_chk_U04_hi_hiU_O bridge_chk_U04_hi_hiU_M
    (pos16b_U04_hi_hiU_A hD (by omega) (by omega) (by omega) (by omega))
    (pos16b_U04_hi_hiU_L hD (by omega) (by omega) (by omega) (by omega))
    hO
    (pos16b_U04_hi_hiU_main hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    hGraphAC

/-! ### Part 6: Master 21-Box Contradiction Over `[623/100, 133/20] × (0, 1] × (0, 1]` -/

/-- **Master Algebraic Contradiction for Theorem 16B:**
    If `(D, W, s, u)` lies in `[623/100, 133/20] × (0, 1] × (0, 1]` and satisfies
    the graph-level inequalities `hTriv` and `hGraphAC`, then `False`. -/
theorem thm16B_contradiction_of_graph_ineqs {D W s u : Int}
    (hD : 0 < D) (hW0 : 623 * D ≤ 100 * W) (hW1 : 20 * W ≤ 133 * D)
    (hs0 : 0 < s) (hs1 : s ≤ D) (hu0 : 0 < u) (hu1 : u ≤ D)
    (hTriv : Triv16B_int D W s u ≤ 0)
    (hGraphAC : ∀ (aN aD rN rD A_sc C_sc K_sc : Int),
      0 ≤ aN → aN ≤ aD → 0 < aD → 0 < rN → 2 * rN < rD → 0 < K_sc → 0 < A_sc →
      (∀ c : Int, 0 ≤ c → c ≤ ecD D W s → A_sc * c - C_sc ≤ K_sc * H16B_pw aN aD rN rD D W s c) →
      Main16B_AC_int aN aD rN rD D W s u A_sc C_sc K_sc ≤ 0) : False := by
  have hec : 0 < ecD D W s := Int.mul_pos (by omega) hs0
  rcases Int.le_total (50 * W) (323 * D) with hW_lo | hW_hi
  · -- Lower range [623/100, 323/50]: 17 boxes in Theorem16BBernstein
    rcases Int.le_total (10 * s) D with hs_01 | hs_ge01
    · exact bridge_B01_triv hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hTriv
    · rcases Int.le_total (2 * s) D with hs_15 | hs_ge05
      · rcases Int.le_total (10 * u) (7 * D) with hu_07 | hu_71
        · exact bridge_B02_loS_lo hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
        · exact bridge_B03_loS_hi hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
      · rcases Int.le_total (5 * s) (4 * D) with hs_58 | hs_ge08
        · rcases Int.le_total (5 * u) (3 * D) with hu_06 | hu_ge06
          · exact bridge_B04_mS_lo hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
          · rcases Int.le_total (4 * u) (3 * D) with hu_675 | hu_751
            · exact bridge_B05_mS_mid hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
            · exact bridge_B06_mS_hi hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
        · rcases Int.le_total (633 * D) (100 * W) with hW_h2 | hW_h1
          · rcases Int.le_total (2 * u) D with hu_05 | hu_ge05
            · exact bridge_B07_hW2_lo hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
            · rcases Int.le_total (4 * u) (3 * D) with hu_575 | hu_751
              · exact bridge_B08_hW2_mid hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
              · exact bridge_B09_hW2_hi hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
          · rcases Int.le_total (20 * u) (9 * D) with hu_045 | hu_ge045
            · exact bridge_B10_hW1_lo hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
            · rcases Int.le_total (10 * s) (9 * D) with hs_89 | hs_91
              · rcases Int.le_total (10 * u) (7 * D) with hu_457 | hu_71
                · exact bridge_B11_hW1_m1 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
                · exact bridge_B12_hW1_h1 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
              · rcases Int.le_total (5 * u) (3 * D) with hu_456 | hu_ge06
                · exact bridge_B13_hW1_m2 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
                · rcases Int.le_total (628 * D) (100 * W) with hW_b | hW_a
                  · exact bridge_B14_hW1b_h2 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
                  · rcases Int.le_total (10 * u) (7 * D) with hu_67 | hu_71
                    · rcases Int.le_total (20 * s) (19 * D) with hs_9095 | hs_951
                      · exact bridge_B16_hW1a_s1 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
                      · exact bridge_B17_hW1a_s2 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
                    · exact bridge_B15_hW1a_h2 hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
  · -- Upper strip [323/50, 133/20]: 4 boxes in Theorem16BUpperStrip
    rcases Int.le_total (5 * s) D with hs_02 | hs_ge02
    · exact bridge_U01_triv hD (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hTriv
    · rcases Int.le_total (5 * s) (4 * D) with hs_28 | hs_ge08
      · exact bridge_U02_mid hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
      · rcases Int.le_total (5 * u) (3 * D) with hu_06 | hu_ge06
        · exact bridge_U03_hi_loU hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC
        · exact bridge_U04_hi_hiU hD hec (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hGraphAC

end R4Erdos1111

end
