import OMAStatements.S_mo_286813
import Mathlib

-- Disproof: the cone x0 ^ 3 = x1 x2 ^ 2 over a cuspidal cubic is irreducible (Eisenstein at x1),
-- and the word ((u0 u1)(u2 u3))((u0 u2)(u1 u3)) is undefined at every tuple of its points:
-- projecting from the vertex turns the chord law into t, s -> -(t + s) on the cuspidal cubic, so
-- both halves lie on one ruling. The same word is defined at four explicit points of the cubic
-- surface x3 (x0 x1 + x1 ^ 2 - x0 x2) = 0.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_286813
open OMA.S_mo_286813 MvPolynomial

variable {K : Type*} [Field K] {m : ℕ}

lemma chord_spec {F : MvPolynomial (Fin m) K} {x y z : Fin m → K}
    (h : chord F (some x) (some y) = some z) :
    z = lineCoeff F x y 2 • x - lineCoeff F x y 1 • y := by
  simp only [chord] at h
  split_ifs at h
  exact (Option.some.inj h).symm

lemma chord_none_of {F : MvPolynomial (Fin m) K} {x y : Fin m → K}
    (h : lineCoeff F x y 1 = 0 ∧ lineCoeff F x y 2 = 0) : chord F (some x) (some y) = none := by
  simp only [chord]
  rw [if_pos (Or.inr h)]

lemma chord_some_of {F : MvPolynomial (Fin m) K} {x y : Fin m → K}
    (h1 : ¬ ∀ i j, x i * y j = x j * y i)
    (h2 : ¬ (lineCoeff F x y 1 = 0 ∧ lineCoeff F x y 2 = 0)) :
    chord F (some x) (some y) = some (lineCoeff F x y 2 • x - lineCoeff F x y 1 • y) := by
  simp only [chord]
  rw [if_neg (not_or.mpr ⟨h1, h2⟩)]

lemma coeff_cubic (c0 c1 c2 c3 : K) :
    (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
      + Polynomial.C c3 * Polynomial.X ^ 3).coeff 1 = c1 ∧
    (Polynomial.C c0 + Polynomial.C c1 * Polynomial.X + Polynomial.C c2 * Polynomial.X ^ 2
      + Polynomial.C c3 * Polynomial.X ^ 3).coeff 2 = c2 := by
  constructor <;> simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]

lemma chord_none_left {F : MvPolynomial (Fin m) K} (y : Option (Fin m → K)) :
    chord F none y = none := by
  cases y <;> rfl

lemma chord_none_right {F : MvPolynomial (Fin m) K} (x : Option (Fin m → K)) :
    chord F x none = none := by
  cases x <;> rfl

/-- The cone over a cuspidal cubic. -/
noncomputable def Fc (K : Type*) [Field K] : MvPolynomial (Fin 4) K := X 0 ^ 3 - X 1 * X 2 ^ 2

lemma lineCoeff_Fc (x y : Fin 4 → K) :
    lineCoeff (Fc K) x y 1 = 3 * x 0 ^ 2 * y 0 - y 1 * x 2 ^ 2 - 2 * x 1 * x 2 * y 2 ∧
    lineCoeff (Fc K) x y 2 = 3 * x 0 * y 0 ^ 2 - x 1 * y 2 ^ 2 - 2 * y 1 * x 2 * y 2 := by
  have e : aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) (Fc K) =
      Polynomial.C (x 0 ^ 3 - x 1 * x 2 ^ 2)
      + Polynomial.C (3 * x 0 ^ 2 * y 0 - y 1 * x 2 ^ 2 - 2 * x 1 * x 2 * y 2) * Polynomial.X
      + Polynomial.C (3 * x 0 * y 0 ^ 2 - x 1 * y 2 ^ 2 - 2 * y 1 * x 2 * y 2) * Polynomial.X ^ 2
      + Polynomial.C (y 0 ^ 3 - y 1 * y 2 ^ 2) * Polynomial.X ^ 3 := by
    simp only [Fc, map_sub, map_mul, map_pow, aeval_X, map_ofNat]
    ring
  unfold lineCoeff
  rw [e]
  exact coeff_cubic _ _ _ _

lemma Fc_param (x : Fin 4 → K) (hx : eval x (Fc K) = 0) :
    ∃ l a b : K, x 0 = l * a * b ^ 2 ∧ x 1 = l * a ^ 3 ∧ x 2 = l * b ^ 3 := by
  have h : x 0 ^ 3 = x 1 * x 2 ^ 2 := by
    simp [Fc] at hx; linear_combination hx
  by_cases h2 : x 2 = 0
  · have h0 : x 0 = 0 := by
      rw [h2] at h; simpa using h
    exact ⟨x 1, 1, 0, by simp [h0], by ring, by simp [h2]⟩
  · refine ⟨x 2, x 0 / x 2, 1, ?_, ?_, ?_⟩
    · field_simp
    · have h3 : x 2 ^ 3 ≠ 0 := pow_ne_zero 3 h2
      rw [div_pow, h, ← mul_div_assoc, eq_div_iff h3]
      ring
    · ring

lemma Fc_chord {x y z : Fin 4 → K} {l a b l2 c d : K}
    (hx : x 0 = l * a * b ^ 2 ∧ x 1 = l * a ^ 3 ∧ x 2 = l * b ^ 3)
    (hy : y 0 = l2 * c * d ^ 2 ∧ y 1 = l2 * c ^ 3 ∧ y 2 = l2 * d ^ 3)
    (h : chord (Fc K) (some x) (some y) = some z) :
    z 0 = (l ^ 2 * l2 ^ 2 * (a * d - b * c) ^ 3) * (-(a * d + b * c)) * (b * d) ^ 2 ∧
    z 1 = (l ^ 2 * l2 ^ 2 * (a * d - b * c) ^ 3) * (-(a * d + b * c)) ^ 3 ∧
    z 2 = (l ^ 2 * l2 ^ 2 * (a * d - b * c) ^ 3) * (b * d) ^ 3 := by
  have hz := chord_spec h
  obtain ⟨h1, h2⟩ := lineCoeff_Fc x y
  obtain ⟨x0, x1, x2⟩ := hx
  obtain ⟨y0, y1, y2⟩ := hy
  subst hz
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, x0, x1, x2, y0, y1, y2]
  refine ⟨by ring, by ring, by ring⟩

lemma Fc_last {x y : Fin 4 → K} {l a b l2 c d : K}
    (hx : x 0 = l * a * b ^ 2 ∧ x 1 = l * a ^ 3 ∧ x 2 = l * b ^ 3)
    (hy : y 0 = l2 * c * d ^ 2 ∧ y 1 = l2 * c ^ 3 ∧ y 2 = l2 * d ^ 3) (had : a * d = b * c) :
    chord (Fc K) (some x) (some y) = none := by
  apply chord_none_of
  obtain ⟨h1, h2⟩ := lineCoeff_Fc x y
  obtain ⟨x0, x1, x2⟩ := hx
  obtain ⟨y0, y1, y2⟩ := hy
  rw [h1, h2, x0, x1, x2, y0, y1, y2]
  constructor
  · linear_combination (-(l ^ 2 * l2 * b ^ 3 * (a * d - b * c) * (2 * a * d + b * c))) * had
  · linear_combination (-(l * l2 ^ 2 * d ^ 3 * (a * d - b * c) * (a * d + 2 * b * c))) * had

lemma eis : Irreducible (Polynomial.X ^ 3 - Polynomial.C (X 0 * X 1 ^ 2) :
    Polynomial (MvPolynomial (Fin 3) K)) := by
  have hP : (Ideal.span {(X 0 : MvPolynomial (Fin 3) K)}).IsPrime :=
    (Ideal.span_singleton_prime (X_ne_zero 0)).mpr X_prime
  have hmon : (Polynomial.X ^ 3 - Polynomial.C (X 0 * X 1 ^ 2) :
      Polynomial (MvPolynomial (Fin 3) K)).Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hdeg : (Polynomial.X ^ 3 - Polynomial.C (X 0 * X 1 ^ 2) :
      Polynomial (MvPolynomial (Fin 3) K)).degree = 3 :=
    Polynomial.degree_X_pow_sub_C (by norm_num) _
  have hc0 : (Polynomial.X ^ 3 - Polynomial.C (X 0 * X 1 ^ 2) :
      Polynomial (MvPolynomial (Fin 3) K)).coeff 0 = -(X 0 * X 1 ^ 2) := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
    simp
  apply Polynomial.irreducible_of_eisenstein_criterion hP
  · rw [hmon.leadingCoeff]
    exact (Ideal.ne_top_iff_one _).mp hP.ne_top
  · intro n hn
    rw [hdeg] at hn
    have hn3 : n < 3 := by exact_mod_cast hn
    interval_cases n
    · rw [hc0]
      exact Ideal.mem_span_singleton.mpr ⟨-(X 1 ^ 2), by ring⟩
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp
    · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
      simp
  · exact Polynomial.natDegree_pos_iff_degree_pos.mp
      (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num)
  · rw [hc0, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    rintro ⟨g, hg⟩
    have h1 : (X 0 : MvPolynomial (Fin 3) K) * (X 0 * g + X 1 ^ 2) = 0 := by
      linear_combination -hg
    rcases mul_eq_zero.mp h1 with h | h
    · exact X_ne_zero 0 h
    · have := congrArg (eval (fun i : Fin 3 => if i = 0 then (0 : K) else 1)) h
      simp at this
  · exact hmon.isPrimitive

lemma Fc_irred : Irreducible (Fc K) := by
  have e : finSuccEquiv K 3 (Fc K) = Polynomial.X ^ 3 - Polynomial.C (X 0 * X 1 ^ 2) := by
    have h1 : (X 1 : MvPolynomial (Fin 4) K) = X (Fin.succ 0) := rfl
    have h2 : (X 2 : MvPolynomial (Fin 4) K) = X (Fin.succ 1) := rfl
    rw [Fc, h1, h2, map_sub, map_mul, map_pow, map_pow, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      finSuccEquiv_X_succ, map_mul, map_pow]
  rw [← MulEquiv.irreducible_iff (finSuccEquiv K 3), e]
  exact eis

lemma Fc_hom : (Fc K).IsHomogeneous 3 :=
  (isHomogeneous_X_pow 0 3).sub ((isHomogeneous_X K 1).mul (isHomogeneous_X_pow 2 2))

/-- The word ((u0 u1)(u2 u3))((u0 u2)(u1 u3)). -/
def W : FreeMagma (Fin 4) :=
  FreeMagma.mul (FreeMagma.mul (FreeMagma.mul (FreeMagma.of 0) (FreeMagma.of 1))
      (FreeMagma.mul (FreeMagma.of 2) (FreeMagma.of 3)))
    (FreeMagma.mul (FreeMagma.mul (FreeMagma.of 0) (FreeMagma.of 2))
      (FreeMagma.mul (FreeMagma.of 1) (FreeMagma.of 3)))

lemma Fc_undef (pts : Fin 4 → Fin 4 → K) (hp : ∀ i, eval (pts i) (Fc K) = 0) :
    evalWord (Fc K) pts W = none := by
  obtain ⟨l0, a0, b0, h0⟩ := Fc_param _ (hp 0)
  obtain ⟨l1, a1, b1, h1⟩ := Fc_param _ (hp 1)
  obtain ⟨l2, a2, b2, h2⟩ := Fc_param _ (hp 2)
  obtain ⟨l3, a3, b3, h3⟩ := Fc_param _ (hp 3)
  simp only [W, evalWord]
  rcases hab : chord (Fc K) (some (pts 0)) (some (pts 1)) with _ | zab
  · simp [chord_none_left, chord_none_right]
  rcases hcd : chord (Fc K) (some (pts 2)) (some (pts 3)) with _ | zcd
  · simp [chord_none_left, chord_none_right]
  rcases hac : chord (Fc K) (some (pts 0)) (some (pts 2)) with _ | zac
  · simp [chord_none_left, chord_none_right]
  rcases hbd : chord (Fc K) (some (pts 1)) (some (pts 3)) with _ | zbd
  · simp [chord_none_left, chord_none_right]
  have pab := Fc_chord h0 h1 hab
  have pcd := Fc_chord h2 h3 hcd
  have pac := Fc_chord h0 h2 hac
  have pbd := Fc_chord h1 h3 hbd
  rcases hP : chord (Fc K) (some zab) (some zcd) with _ | zP
  · simp [chord_none_left, chord_none_right]
  rcases hQ : chord (Fc K) (some zac) (some zbd) with _ | zQ
  · simp [chord_none_left, chord_none_right]
  exact Fc_last (Fc_chord pab pcd hP) (Fc_chord pac pbd hQ) (by ring)

/-- A cubic surface carrying four points where the word `W` is defined. -/
noncomputable def Gw : MvPolynomial (Fin 4) ℂ := X 0 * X 1 * X 3 + X 1 ^ 2 * X 3 - X 0 * X 2 * X 3

lemma lineCoeff_Gw (x y : Fin 4 → ℂ) :
    lineCoeff Gw x y 1 = y 0 * x 1 * x 3 + x 0 * y 1 * x 3 + x 0 * x 1 * y 3 + 2 * x 1 * y 1 * x 3
      + x 1 ^ 2 * y 3 - y 0 * x 2 * x 3 - x 0 * y 2 * x 3 - x 0 * x 2 * y 3 ∧
    lineCoeff Gw x y 2 = x 0 * y 1 * y 3 + y 0 * x 1 * y 3 + y 0 * y 1 * x 3 + y 1 ^ 2 * x 3
      + 2 * x 1 * y 1 * y 3 - x 0 * y 2 * y 3 - y 0 * x 2 * y 3 - y 0 * y 2 * x 3 := by
  have e : aeval (fun i => Polynomial.C (x i) + Polynomial.X * Polynomial.C (y i)) Gw =
      Polynomial.C (x 0 * x 1 * x 3 + x 1 ^ 2 * x 3 - x 0 * x 2 * x 3)
      + Polynomial.C (y 0 * x 1 * x 3 + x 0 * y 1 * x 3 + x 0 * x 1 * y 3 + 2 * x 1 * y 1 * x 3
          + x 1 ^ 2 * y 3 - y 0 * x 2 * x 3 - x 0 * y 2 * x 3 - x 0 * x 2 * y 3) * Polynomial.X
      + Polynomial.C (x 0 * y 1 * y 3 + y 0 * x 1 * y 3 + y 0 * y 1 * x 3 + y 1 ^ 2 * x 3
          + 2 * x 1 * y 1 * y 3 - x 0 * y 2 * y 3 - y 0 * x 2 * y 3 - y 0 * y 2 * x 3)
          * Polynomial.X ^ 2
      + Polynomial.C (y 0 * y 1 * y 3 + y 1 ^ 2 * y 3 - y 0 * y 2 * y 3) * Polynomial.X ^ 3 := by
    simp only [Gw, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat]
    ring
  unfold lineCoeff
  rw [e]
  exact coeff_cubic _ _ _ _

lemma wstep {x y z : Fin 4 → ℂ} (i j : Fin 4) (hij : x i * y j ≠ x j * y i)
    (h2 : ¬ (lineCoeff Gw x y 1 = 0 ∧ lineCoeff Gw x y 2 = 0))
    (hz : lineCoeff Gw x y 2 • x - lineCoeff Gw x y 1 • y = z) :
    chord Gw (some x) (some y) = some z := by
  rw [chord_some_of (fun h => hij (h i j)) h2, hz]

lemma s_ab : chord Gw (some ![0, 0, 1, -1]) (some ![0, 1, -1, 0]) = some ![0, 0, -1, 1] := by
  apply wstep 1 2
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_cd : chord Gw (some ![-1, 0, 0, -1]) (some ![1, -1, 0, 1]) = some ![0, -1, 0, 0] := by
  apply wstep 0 1
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_ac : chord Gw (some ![0, 0, 1, -1]) (some ![-1, 0, 0, -1]) = some ![-1, 0, -1, 0] := by
  apply wstep 0 2
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_bd : chord Gw (some ![0, 1, -1, 0]) (some ![1, -1, 0, 1]) = some ![-1, 1, 0, -1] := by
  apply wstep 0 1
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_P : chord Gw (some ![0, 0, -1, 1]) (some ![0, -1, 0, 0]) = some ![0, 0, -1, 1] := by
  apply wstep 1 2
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_Q : chord Gw (some ![-1, 0, -1, 0]) (some ![-1, 1, 0, -1]) = some ![-1, -1, -2, 1] := by
  apply wstep 0 1
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

lemma s_W : chord Gw (some ![0, 0, -1, 1]) (some ![-1, -1, -2, 1]) = some ![-1, -1, -1, 0] := by
  apply wstep 0 2
  · norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]
    norm_num [Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero, Matrix.cons_val_one]
  · rw [(lineCoeff_Gw _ _).1, (lineCoeff_Gw _ _).2]; funext k; fin_cases k <;> simp <;> norm_num

/-- The four witness points. -/
noncomputable def wpts : Fin 4 → Fin 4 → ℂ :=
  ![![0, 0, 1, -1], ![0, 1, -1, 0], ![-1, 0, 0, -1], ![1, -1, 0, 1]]

lemma wit_eval : evalWord Gw wpts W = some ![-1, -1, -1, 0] := by
  have e0 : wpts 0 = ![0, 0, 1, -1] := rfl
  have e1 : wpts 1 = ![0, 1, -1, 0] := rfl
  have e2 : wpts 2 = ![-1, 0, 0, -1] := rfl
  have e3 : wpts 3 = ![1, -1, 0, 1] := rfl
  simp only [W, evalWord]
  rw [e0, e1, e2, e3, s_ab, s_cd, s_ac, s_bd, s_P, s_Q, s_W]

lemma wpts_ok : ∀ i, wpts i ≠ 0 ∧ eval (wpts i) Gw = 0 := by
  intro i
  fin_cases i
  · refine ⟨fun h => ?_, ?_⟩
    · have := congr_fun h 3
      norm_num [wpts, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
    · norm_num [wpts, Gw, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  · refine ⟨fun h => ?_, ?_⟩
    · have := congr_fun h 1
      norm_num [wpts, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
    · norm_num [wpts, Gw, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  · refine ⟨fun h => ?_, ?_⟩
    · have := congr_fun h 0
      norm_num [wpts, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
    · norm_num [wpts, Gw, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one]
  · refine ⟨fun h => ?_, ?_⟩
    · have := congr_fun h 0
      norm_num [wpts, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one] at this
    · norm_num [wpts, Gw, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
        Matrix.cons_val_one]

lemma Gw_ne : Gw ≠ 0 := by
  intro h
  have := congrArg (eval ![1, 1, 0, 1]) h
  norm_num [Gw, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Matrix.cons_val_succ, Matrix.cons_val_zero,
    Matrix.cons_val_one] at this

lemma Gw_hom : Gw.IsHomogeneous 3 :=
  ((((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 1)).mul (isHomogeneous_X ℂ 3)).add
    ((isHomogeneous_X_pow 1 2).mul (isHomogeneous_X ℂ 3))).sub
    (((isHomogeneous_X ℂ 0).mul (isHomogeneous_X ℂ 2)).mul (isHomogeneous_X ℂ 3))

theorem solution : ¬ (∀ (r : ℕ) (w : FreeMagma (Fin r)),
    (∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (n : ℕ) (G : MvPolynomial (Fin n) L)
      (pts : Fin r → Fin n → L), G ≠ 0 ∧ G.IsHomogeneous 3 ∧
      (∀ i, pts i ≠ 0 ∧ eval (pts i) G = 0) ∧ evalWord G pts w ≠ none) →
    ∀ (K : Type) [Field K] [IsAlgClosed K] (n : ℕ) (F : MvPolynomial (Fin n) K),
      F.IsHomogeneous 3 → Irreducible F →
      ∃ pts : Fin r → Fin n → K, (∀ i, pts i ≠ 0 ∧ eval (pts i) F = 0) ∧
        evalWord F pts w ≠ none) := by
  intro h
  obtain ⟨pts, hpts, hdef⟩ := h 4 W
    ⟨ℂ, inferInstance, inferInstance, 4, Gw, wpts, Gw_ne, Gw_hom, wpts_ok,
      by rw [wit_eval]; simp⟩
    ℂ 4 (Fc ℂ) Fc_hom Fc_irred
  exact hdef (Fc_undef pts (fun i => (hpts i).2))

end OMA.P_mo_286813

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_286813.main) := OMA.P_mo_286813.solution
