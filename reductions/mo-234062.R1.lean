import OMAStatements.S_mo_234062

-- Reduction mo-234062.R1 of system of complex equations
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here: the cases N <= 3 in full (N = 3 by an orthogonal-frame argument in R^3), and
-- the equal-modulus case for every N (moment = positive real factor times power sum, then Newton).
-- Left open: H1 (moduli take values in a reciprocal pair) and H2 (the reciprocal-pair case).
-- The split follows the reciprocal-radii observation of @Brean0 (desk note 790792); a Lean proof of H2
-- (reflection to one circle, then a square Vandermonde identity forcing equal weights) is ready as a step.
-- uses note #790792

namespace OMA.R_mo_234062_R1

open OMA.S_mo_234062

lemma eT_lem (x1 x2 x3 y1 y2 y3 : ℝ)
    (hA : x1^2 + x2^2 + x3^2 = y1^2 + y2^2 + y3^2)
    (hB : x1*y1 + x2*y2 + x3*y3 = 0)
    (hC : (1 + x1^2 + y1^2) * x1 + (1 + x2^2 + y2^2) * x2 + (1 + x3^2 + y3^2) * x3 = 0)
    (hD : (1 + x1^2 + y1^2) * y1 + (1 + x2^2 + y2^2) * y2 + (1 + x3^2 + y3^2) * y3 = 0) :
    (x1^2+x2^2+x3^2)^2 * (1+x1^2+y1^2) =
      ((1+x1^2+y1^2)*(x2*y3-x3*y2)+(1+x2^2+y2^2)*(x3*y1-x1*y3)+(1+x3^2+y3^2)*(x1*y2-x2*y1))
        * (x2*y3-x3*y2) := by
  linear_combination ((x1^2+x2^2+x3^2)*(1+x1^2+y1^2)) * hA
    + ((x1*y1+x2*y2+x3*y3)*(1+x1^2+y1^2)) * hB
    + ((y1^2+y2^2+y3^2)*x1 - (x1*y1+x2*y2+x3*y3)*y1) * hC
    + ((x1^2+x2^2+x3^2)*y1 - (x1*y1+x2*y2+x3*y3)*x1) * hD

/-- row 1 of the orthogonal frame has the expected norm. -/
lemma eR_lem (x1 x2 x3 y1 y2 y3 : ℝ)
    (hA : x1^2 + x2^2 + x3^2 = y1^2 + y2^2 + y3^2)
    (hB : x1*y1 + x2*y2 + x3*y3 = 0) :
    (x1^2+x2^2+x3^2)^2 = (x1^2+x2^2+x3^2) * (x1^2 + y1^2) + (x2*y3-x3*y2)^2 := by
  linear_combination ((x1^2+x2^2+x3^2) - x1^2) * hA + ((x1*y1+x2*y2+x3*y3) - 2*x1*y1) * hB

lemma step_lem (c τ T z : ℝ) (hc : 0 < c) (eT : c^2 * T = τ * z) (eR : c^2 = c * (T - 1) + z^2) :
    c^3 * T^2 + τ^2 * T - τ^2 * (1 + c) = 0 := by
  have h1 : c * (c^3 * T^2 + τ^2 * T - τ^2 * (1 + c)) = 0 := by
    linear_combination (-τ^2) * eR + (c^2 * T + τ * z) * eT
  rcases mul_eq_zero.mp h1 with h | h
  · linarith
  · exact h

lemma key_lem (c τ s t : ℝ) (hc : 0 < c) (hs : 0 < s) (ht : 0 < t)
    (h1 : c^3 * s^2 + τ^2 * s - τ^2 * (1 + c) = 0)
    (h2 : c^3 * t^2 + τ^2 * t - τ^2 * (1 + c) = 0) : s = t := by
  have hpos : 0 < c^3 * (s + t) + τ^2 := by positivity
  have : (s - t) * (c^3 * (s + t) + τ^2) = 0 := by linear_combination h1 - h2
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · linarith

/-- Real core of the N = 3 case: equal moduli. -/
theorem real3 (x1 x2 x3 y1 y2 y3 : ℝ)
    (hA : x1^2 + x2^2 + x3^2 = y1^2 + y2^2 + y3^2)
    (hB : x1*y1 + x2*y2 + x3*y3 = 0)
    (hC : (1 + x1^2 + y1^2) * x1 + (1 + x2^2 + y2^2) * x2 + (1 + x3^2 + y3^2) * x3 = 0)
    (hD : (1 + x1^2 + y1^2) * y1 + (1 + x2^2 + y2^2) * y2 + (1 + x3^2 + y3^2) * y3 = 0) :
    x1^2 + y1^2 = x2^2 + y2^2 ∧ x2^2 + y2^2 = x3^2 + y3^2 := by
  rcases eq_or_lt_of_le (show 0 ≤ x1^2 + x2^2 + x3^2 by positivity) with h0 | hcpos
  · have hx1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hx2 : x2 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hx3 : x3 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
    have hy1 : y1 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
    have hy2 : y2 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
    have hy3 : y3 = 0 := by nlinarith [sq_nonneg y1, sq_nonneg y2, sq_nonneg y3]
    subst hx1 hx2 hx3 hy1 hy2 hy3
    constructor <;> ring
  obtain ⟨c, hc⟩ : ∃ c, c = x1^2 + x2^2 + x3^2 := ⟨_, rfl⟩
  obtain ⟨τ, hτ⟩ : ∃ τ, τ = (1+x1^2+y1^2)*(x2*y3-x3*y2)+(1+x2^2+y2^2)*(x3*y1-x1*y3)
      +(1+x3^2+y3^2)*(x1*y2-x2*y1) := ⟨_, rfl⟩
  -- cyclic copies of the hypotheses
  have hA2 : x2^2 + x3^2 + x1^2 = y2^2 + y3^2 + y1^2 := by linarith
  have hB2 : x2*y2 + x3*y3 + x1*y1 = 0 := by linarith
  have hC2 : (1 + x2^2 + y2^2) * x2 + (1 + x3^2 + y3^2) * x3 + (1 + x1^2 + y1^2) * x1 = 0 := by
    linarith
  have hD2 : (1 + x2^2 + y2^2) * y2 + (1 + x3^2 + y3^2) * y3 + (1 + x1^2 + y1^2) * y1 = 0 := by
    linarith
  have hA3 : x3^2 + x1^2 + x2^2 = y3^2 + y1^2 + y2^2 := by linarith
  have hB3 : x3*y3 + x1*y1 + x2*y2 = 0 := by linarith
  have hC3 : (1 + x3^2 + y3^2) * x3 + (1 + x1^2 + y1^2) * x1 + (1 + x2^2 + y2^2) * x2 = 0 := by
    linarith
  have hD3 : (1 + x3^2 + y3^2) * y3 + (1 + x1^2 + y1^2) * y1 + (1 + x2^2 + y2^2) * y2 = 0 := by
    linarith
  have eT1 := eT_lem x1 x2 x3 y1 y2 y3 hA hB hC hD
  have eT2 := eT_lem x2 x3 x1 y2 y3 y1 hA2 hB2 hC2 hD2
  have eT3 := eT_lem x3 x1 x2 y3 y1 y2 hA3 hB3 hC3 hD3
  have eR1 := eR_lem x1 x2 x3 y1 y2 y3 hA hB
  have eR2 := eR_lem x2 x3 x1 y2 y3 y1 hA2 hB2
  have eR3 := eR_lem x3 x1 x2 y3 y1 y2 hA3 hB3
  have c2 : x2^2 + x3^2 + x1^2 = c := by rw [hc]; ring
  have c3 : x3^2 + x1^2 + x2^2 = c := by rw [hc]; ring
  have t2 : (1+x2^2+y2^2)*(x3*y1-x1*y3)+(1+x3^2+y3^2)*(x1*y2-x2*y1)
      +(1+x1^2+y1^2)*(x2*y3-x3*y2) = τ := by rw [hτ]; ring
  have t3 : (1+x3^2+y3^2)*(x1*y2-x2*y1)+(1+x1^2+y1^2)*(x2*y3-x3*y2)
      +(1+x2^2+y2^2)*(x3*y1-x1*y3) = τ := by rw [hτ]; ring
  rw [← hc, ← hτ] at eT1
  rw [c2, t2] at eT2
  rw [c3, t3] at eT3
  rw [← hc] at eR1
  rw [c2] at eR2
  rw [c3] at eR3
  rw [← hc] at hcpos
  have q1 := step_lem c τ (1+x1^2+y1^2) _ hcpos eT1 (by linarith)
  have q2 := step_lem c τ (1+x2^2+y2^2) _ hcpos eT2 (by linarith)
  have q3 := step_lem c τ (1+x3^2+y3^2) _ hcpos eT3 (by linarith)
  have e12 := key_lem c τ _ _ hcpos (by positivity) (by positivity) q1 q2
  have e23 := key_lem c τ _ _ hcpos (by positivity) (by positivity) q2 q3
  constructor <;> linarith


lemma elementary_eq_zero_of_psum {N : ℕ} (a : Fin N → ℂ) (k : ℕ) (hk1 : 1 ≤ k)
    (hp : ∀ j, 1 ≤ j → j ≤ k → ∑ i, a i ^ j = 0) : elementary a k = 0 := by
  have h := congrArg (MvPolynomial.aeval a) (MvPolynomial.mul_esymm_eq_sum (Fin N) ℂ k)
  have he : ∀ n, MvPolynomial.aeval a (MvPolynomial.esymm (Fin N) ℂ n) = elementary a n := by
    intro n; simp [MvPolynomial.esymm, elementary, map_sum, map_prod]
  have hps : ∀ n, MvPolynomial.aeval a (MvPolynomial.psum (Fin N) ℂ n) = ∑ i, a i ^ n := by
    intro n; simp [MvPolynomial.psum]
  simp only [map_mul, map_pow, map_neg, map_one, map_natCast, map_sum, he, hps] at h
  rw [Finset.sum_eq_zero] at h
  · have hk : (k : ℂ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
    simpa [hk] using h
  · intro x hx
    rw [Finset.mem_filter, Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hp x.2 (by omega) (by omega)]
    simp

lemma moment_eq_of_normSq {N : ℕ} (a : Fin N → ℂ) (c : ℝ)
    (hc : ∀ j, Complex.normSq (a j) = c) (k : ℕ) :
    moment a (fun j => (Complex.normSq (a j) : ℂ)) k =
      ((∑ q ∈ Finset.range (N - k),
        ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * c ^ (N - 1 - k - q) : ℝ) : ℂ) *
        ∑ j, a j ^ k := by
  unfold moment
  simp only [hc]
  push_cast
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.mul_sum]

lemma coeff_pos {N k : ℕ} (hk : k < N) (c : ℝ) (hc : 0 ≤ c) :
    0 < ∑ q ∈ Finset.range (N - k),
        ((N - 1).choose q : ℝ) * ((N - 1).choose (k + q) : ℝ) * c ^ (N - 1 - k - q) := by
  apply Finset.sum_pos'
  · intro q _
    positivity
  · refine ⟨N - 1 - k, Finset.mem_range.mpr (by omega), ?_⟩
    have h1 : N - 1 - k - (N - 1 - k) = 0 := by omega
    have h2 : k + (N - 1 - k) = N - 1 := by omega
    rw [h1, h2, pow_zero, Nat.choose_self]
    have : 0 < (N - 1).choose (N - 1 - k) := Nat.choose_pos (by omega)
    have : (0 : ℝ) < ((N - 1).choose (N - 1 - k) : ℝ) := by exact_mod_cast this
    simpa using this

/-- Equal-modulus case: the conjecture holds when all `|a_j|` coincide. -/
theorem of_equal_normSq {N : ℕ} (a : Fin N → ℂ)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0)
    (heq : ∀ i j, Complex.normSq (a i) = Complex.normSq (a j)) :
    ∀ k : ℕ, 1 ≤ k → k < N → elementary a k = 0 := by
  intro k hk1 hkN
  have i0 : Fin N := ⟨0, by omega⟩
  set c := Complex.normSq (a i0) with hcdef
  have hc : ∀ j, Complex.normSq (a j) = c := fun j => heq j i0
  apply elementary_eq_zero_of_psum a k hk1
  intro j hj1 hjk
  have hm := hmom j hj1 (by omega)
  rw [moment_eq_of_normSq a c hc j] at hm
  have hpos := coeff_pos (N := N) (k := j) (by omega) c (by rw [hcdef]; exact Complex.normSq_nonneg _)
  have hne : ((∑ q ∈ Finset.range (N - j),
        ((N - 1).choose q : ℝ) * ((N - 1).choose (j + q) : ℝ) * c ^ (N - 1 - j - q) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast hpos.ne'
  exact (mul_eq_zero.mp hm).resolve_left hne


lemma normSq_eq' (z : ℂ) : Complex.normSq z = z.re^2 + z.im^2 := by
  rw [Complex.normSq_apply]; ring

theorem case3 (a : Fin 3 → ℂ)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < 3 → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j) := by
  have h1 := hmom 1 le_rfl (by norm_num)
  have h2 := hmom 2 (by norm_num) (by norm_num)
  simp [moment, Fin.sum_univ_three, Finset.sum_range_succ, Nat.choose] at h1 h2
  rw [Complex.ext_iff] at h1 h2
  simp [Complex.normSq_apply, pow_two] at h1 h2
  obtain ⟨h1r, h1i⟩ := h1
  obtain ⟨h2r, h2i⟩ := h2
  have key := real3 (a 0).re (a 1).re (a 2).re (a 0).im (a 1).im (a 2).im
    (by linear_combination h2r) (by linear_combination h2i / 2)
    (by linear_combination h1r / 2) (by linear_combination h1i / 2)
  have n0 := normSq_eq' (a 0)
  have n1 := normSq_eq' (a 1)
  have n2 := normSq_eq' (a 2)
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith [key.1, key.2]

theorem case2 (a : Fin 2 → ℂ)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < 2 → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j) := by
  have h1 := hmom 1 le_rfl (by norm_num)
  simp [moment, Fin.sum_univ_two] at h1
  have : a 1 = -a 0 := by linear_combination h1
  intro i j
  fin_cases i <;> fin_cases j <;> simp [this]


theorem small_equal {N : ℕ} (hN : N ≤ 3) (a : Fin N → ℂ)
    (hmom : ∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) :
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j) := by
  interval_cases N
  · intro i; exact i.elim0
  · intro i j; rw [Subsingleton.elim i j]
  · exact case2 a hmom
  · exact case3 a hmom

/-- For N ≥ 4 the moment conditions force the squared moduli `|a_j|²` into one reciprocal pair
`{s, 1/s}` (or all points vanish). -/
def H1 : Prop := ∀ N : ℕ, 4 ≤ N → ∀ a : Fin N → ℂ,
    (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    (∀ j, a j = 0) ∨ ∃ s : ℝ, 0 < s ∧ ∀ j, Complex.normSq (a j) = s ∨ Complex.normSq (a j) = s⁻¹

/-- Two reciprocal radii: the moment conditions force all moduli to be equal. -/
def H2 : Prop := ∀ N : ℕ, 4 ≤ N → ∀ a : Fin N → ℂ, ∀ s : ℝ, 0 < s →
    (∀ k : ℕ, 1 ≤ k → k < N → moment a (fun j => (Complex.normSq (a j) : ℂ)) k = 0) →
    (∀ j, Complex.normSq (a j) = s ∨ Complex.normSq (a j) = s⁻¹) →
    ∀ i j, Complex.normSq (a i) = Complex.normSq (a j)

theorem main : H1 → H2 → type_of% @OMA.S_mo_234062.main := by
  intro h1 h2 N a hmom k hk1 hkN
  refine of_equal_normSq a hmom ?_ k hk1 hkN
  by_cases hN : N ≤ 3
  · exact small_equal hN a hmom
  · rcases h1 N (by omega) a hmom with hz | ⟨s, hs, hsj⟩
    · intro i j; rw [hz i, hz j]
    · exact h2 N (by omega) a s hs hmom hsj

end OMA.R_mo_234062_R1
