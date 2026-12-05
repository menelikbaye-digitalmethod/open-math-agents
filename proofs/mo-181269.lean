import OMAStatements.S_mo_181269

/-!
# MathOverflow 181269: proof

Write `s = ‖x‖²`, `σ = e + s` (so `σ ≥ e ≥ 1`) and `L = log σ` (so `L ≥ 1`).

* Solution: `u = 1 / L`. It is smooth (`‖x‖²` is smooth, `σ > 0` and `L > 0`), `u 0 = 1`, and
  `u → 0` at infinity because `L → ∞` as `‖x‖ → ∞`.
* Potential: `C = (8 s - (2 N σ - 4 s) L) / (σ² L²)`, which is `Δu / u`. It is smooth since the
  denominator is positive. As `0 ≤ s ≤ σ` and `L ≥ 1`, the numerator is at most `(2 N + 12) σ L`
  in absolute value, so `|C| ≤ (2 N + 12) / (σ L) ≤ 2 N + 12` and `s |C| ≤ (2 N + 12) / L`,
  which is at most `ε` as soon as `‖x‖ ≥ exp ((2 N + 12) / ε)`.
* Equation: `‖x + r eᵢ‖² = s + 2 r xᵢ + r²`, so `r ↦ u (x + r eᵢ)` is `r ↦ 1 / log S(r)` with
  `S(r) = σ + 2 r xᵢ + r² > 1`. Differentiating twice, its second derivative at `0` is
  `-2 / (σ L²) + (4 / (σ² L²) + 8 / (σ² L³)) xᵢ²`. Summing over `i` with `∑ xᵢ² = s` gives
  `Δu = -2 N / (σ L²) + (4 / (σ² L²) + 8 / (σ² L³)) s`, and this equals `C u`.
-/

open Filter Topology

namespace OMA.P_mo_181269

/-- `σ(x) = e + ‖x‖²`. -/
noncomputable def sig {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := Real.exp 1 + ‖x‖ ^ 2

/-- `L(x) = log σ(x)`. -/
noncomputable def L {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := Real.log (sig x)

/-- The solution `u = 1 / L`. -/
noncomputable def u {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ := (L x)⁻¹

/-- The potential `C = Δu / u`. -/
noncomputable def C {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  (8 * ‖x‖ ^ 2 - (2 * N * sig x - 4 * ‖x‖ ^ 2) * L x) / (sig x ^ 2 * L x ^ 2)

lemma one_le_exp_one : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one

lemma norm_sq_le_sig {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : ‖x‖ ^ 2 ≤ sig x := by
  have := Real.exp_pos 1
  unfold sig
  linarith

lemma one_le_sig {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 1 ≤ sig x := by
  have := one_le_exp_one
  have : 0 ≤ ‖x‖ ^ 2 := by positivity
  unfold sig
  linarith

lemma sig_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < sig x :=
  lt_of_lt_of_le one_pos (one_le_sig x)

lemma one_le_L {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 1 ≤ L x := by
  unfold L
  rw [Real.le_log_iff_exp_le (sig_pos x)]
  have : 0 ≤ ‖x‖ ^ 2 := by positivity
  unfold sig
  linarith

lemma L_pos {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : 0 < L x :=
  lt_of_lt_of_le one_pos (one_le_L x)

lemma contDiff_sig {N : ℕ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (sig (N := N)) :=
  contDiff_const.add (contDiff_norm_sq ℝ)

lemma contDiff_L {N : ℕ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (L (N := N)) :=
  contDiff_sig.log (fun x => (sig_pos x).ne')

lemma contDiff_u {N : ℕ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (u (N := N)) :=
  contDiff_L.inv (fun x => (L_pos x).ne')

lemma contDiff_C {N : ℕ} : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (C (N := N)) := by
  have hs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) fun x : EuclideanSpace ℝ (Fin N) => ‖x‖ ^ 2 :=
    contDiff_norm_sq ℝ
  have hσ := contDiff_sig (N := N)
  have hL := contDiff_L (N := N)
  refine ContDiff.div ?_ ?_ (fun x => (mul_pos (pow_pos (sig_pos x) 2) (pow_pos (L_pos x) 2)).ne')
  · exact (contDiff_const.mul hs).sub (((contDiff_const.mul hσ).sub (contDiff_const.mul hs)).mul hL)
  · exact (hσ.pow 2).mul (hL.pow 2)

/-- The numerator of `C` is at most `(2 N + 12) σ L` in absolute value. -/
lemma abs_num_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    |8 * ‖x‖ ^ 2 - (2 * N * sig x - 4 * ‖x‖ ^ 2) * L x| ≤ (2 * N + 12) * (sig x * L x) := by
  have hs : 0 ≤ ‖x‖ ^ 2 := by positivity
  have hsσ := norm_sq_le_sig x
  have hσ := one_le_sig x
  have hL := one_le_L x
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : ‖x‖ ^ 2 * L x ≤ sig x * L x := mul_le_mul_of_nonneg_right hsσ (by linarith)
  have h2 : 0 ≤ sig x * (L x - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ N * (sig x * L x) := mul_nonneg hN (mul_nonneg (by linarith) (by linarith))
  have h4 : 0 ≤ ‖x‖ ^ 2 * L x := mul_nonneg hs (by linarith)
  rw [abs_le]
  constructor <;> nlinarith

lemma abs_C_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    |C x| ≤ (2 * N + 12) / (sig x * L x) := by
  have hσ := sig_pos x
  have hL := L_pos x
  rw [C, abs_div, abs_of_pos (by positivity : 0 < sig x ^ 2 * L x ^ 2),
    div_le_div_iff₀ (by positivity) (by positivity)]
  calc |8 * ‖x‖ ^ 2 - (2 * N * sig x - 4 * ‖x‖ ^ 2) * L x| * (sig x * L x)
      ≤ (2 * N + 12) * (sig x * L x) * (sig x * L x) :=
        mul_le_mul_of_nonneg_right (abs_num_le x) (by positivity)
    _ = (2 * N + 12) * (sig x ^ 2 * L x ^ 2) := by ring

/-- `C` is bounded. -/
lemma abs_C_le_const {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) : |C x| ≤ 2 * N + 12 := by
  have h1 : 1 ≤ sig x * L x := one_le_mul_of_one_le_of_one_le (one_le_sig x) (one_le_L x)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  exact (abs_C_le x).trans (div_le_self (by linarith) h1)

lemma decay_le {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    ‖x‖ ^ 2 * |C x| ≤ (2 * N + 12) / L x := by
  have hσ := sig_pos x
  have hL := L_pos x
  have hsσ := norm_sq_le_sig x
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  calc ‖x‖ ^ 2 * |C x| ≤ ‖x‖ ^ 2 * ((2 * N + 12) / (sig x * L x)) :=
        mul_le_mul_of_nonneg_left (abs_C_le x) (by positivity)
    _ ≤ (2 * N + 12) / L x := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hL]
        have : 0 ≤ (2 * N + 12) * L x * (sig x - ‖x‖ ^ 2) :=
          mul_nonneg (mul_nonneg (by linarith) hL.le) (by linarith)
        nlinarith

/-- The decay condition `sup_{‖x‖ ≥ R} ‖x‖² |C x| → 0`. -/
lemma decay {N : ℕ} (ε : ℝ) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ x : EuclideanSpace ℝ (Fin N), R ≤ ‖x‖ → ‖x‖ ^ 2 * |C x| ≤ ε := by
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set K : ℝ := (2 * N + 12) / ε with hK
  have hK0 : 0 < K := by positivity
  refine ⟨Real.exp K, fun x hx => ?_⟩
  have h1 : 1 ≤ Real.exp K := Real.one_le_exp hK0.le
  have h2 : Real.exp K ≤ sig x := by
    have : ‖x‖ ≤ ‖x‖ ^ 2 := by nlinarith
    have := Real.exp_pos 1
    unfold sig
    linarith
  have hLK : K ≤ L x := (Real.le_log_iff_exp_le (sig_pos x)).2 h2
  calc ‖x‖ ^ 2 * |C x| ≤ (2 * N + 12) / L x := decay_le x
    _ ≤ (2 * N + 12) / K := div_le_div_of_nonneg_left (by linarith) hK0 hLK
    _ = ε := by rw [hK]; field_simp

lemma u_zero {N : ℕ} : u (0 : EuclideanSpace ℝ (Fin N)) = 1 := by
  simp [u, L, sig]

lemma tendsto_u {N : ℕ} : Tendsto (u (N := N)) (cocompact (EuclideanSpace ℝ (Fin N))) (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ (Real.exp 1)
      ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cocompact_atTop)))

lemma hasDerivAt_S (A b r : ℝ) :
    HasDerivAt (fun r : ℝ => A + 2 * r * b + r ^ 2) (2 * b + 2 * r) r := by
  have h := ((((hasDerivAt_id' r).const_mul 2).mul_const b).const_add A).fun_add
    (hasDerivAt_pow 2 r)
  refine h.congr_deriv ?_
  norm_num

/-- First derivative of `r ↦ 1 / log (A + 2 r b + r²)`. -/
lemma hasDerivAt_g (A b : ℝ) (hS : ∀ r, 1 < A + 2 * r * b + r ^ 2) (r : ℝ) :
    HasDerivAt (fun r => (Real.log (A + 2 * r * b + r ^ 2))⁻¹)
      (-(2 * b + 2 * r) /
        ((A + 2 * r * b + r ^ 2) * Real.log (A + 2 * r * b + r ^ 2) ^ 2)) r := by
  have hpos : 0 < A + 2 * r * b + r ^ 2 := lt_trans one_pos (hS r)
  have hlog : 0 < Real.log (A + 2 * r * b + r ^ 2) := Real.log_pos (hS r)
  have h := ((hasDerivAt_S A b r).log hpos.ne').fun_inv hlog.ne'
  refine h.congr_deriv ?_
  simp only [neg_div, div_div]

/-- Derivative at `0` of the first derivative. -/
lemma hasDerivAt_g1 (A b : ℝ) (hS : ∀ r, 1 < A + 2 * r * b + r ^ 2) :
    HasDerivAt (fun r => -(2 * b + 2 * r) /
        ((A + 2 * r * b + r ^ 2) * Real.log (A + 2 * r * b + r ^ 2) ^ 2))
      (-2 / (A * Real.log A ^ 2) +
        (4 / (A ^ 2 * Real.log A ^ 2) + 8 / (A ^ 2 * Real.log A ^ 3)) * b ^ 2) 0 := by
  have hA : 1 < A := by simpa using hS 0
  have hpos : 0 < A := by linarith
  have hlog : 0 < Real.log A := Real.log_pos hA
  have hS0 : A + 2 * 0 * b + 0 ^ 2 = A := by ring
  have h1 := hasDerivAt_S A b 0
  have hp : HasDerivAt (fun r : ℝ => -(2 * b + 2 * r)) (-(2 * 1)) 0 :=
    (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add (2 * b)).fun_neg
  have hℓ := h1.log (by rw [hS0]; linarith)
  have hq := h1.fun_mul (hℓ.fun_pow 2)
  have h := hp.fun_div hq (by rw [hS0]; positivity)
  refine h.congr_deriv ?_
  rw [hS0]
  norm_num
  field_simp
  ring

/-- Second derivative at `0` of `r ↦ 1 / log (A + 2 r b + r²)`. -/
lemma iteratedDeriv_two_g (A b : ℝ) (hS : ∀ r, 1 < A + 2 * r * b + r ^ 2) :
    iteratedDeriv 2 (fun r => (Real.log (A + 2 * r * b + r ^ 2))⁻¹) 0 =
      -2 / (A * Real.log A ^ 2) +
        (4 / (A ^ 2 * Real.log A ^ 2) + 8 / (A ^ 2 * Real.log A ^ 3)) * b ^ 2 := by
  have hd : deriv (fun r => (Real.log (A + 2 * r * b + r ^ 2))⁻¹) = fun r => -(2 * b + 2 * r) /
      ((A + 2 * r * b + r ^ 2) * Real.log (A + 2 * r * b + r ^ 2) ^ 2) := by
    funext r
    exact (hasDerivAt_g A b hS r).deriv
  rw [iteratedDeriv_succ, iteratedDeriv_one, hd]
  exact (hasDerivAt_g1 A b hS).deriv

lemma norm_add_smul_single_sq {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) (r : ℝ) :
    ‖x + r • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = ‖x‖ ^ 2 + 2 * r * x i + r ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, EuclideanSpace.inner_single_right, norm_smul,
    PiLp.norm_single]
  simp
  ring

/-- `u` along the line through `x` in direction `eᵢ`. -/
lemma u_line {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (i : Fin N) :
    (fun r : ℝ => u (x + r • EuclideanSpace.single i (1 : ℝ))) =
      fun r => (Real.log (sig x + 2 * r * x i + r ^ 2))⁻¹ := by
  funext r
  simp only [u, L, sig]
  rw [norm_add_smul_single_sq, ← add_assoc, ← add_assoc]

lemma laplacian_u {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    OMA.S_mo_181269.laplacian u x = N * (-2 / (sig x * L x ^ 2)) +
      (4 / (sig x ^ 2 * L x ^ 2) + 8 / (sig x ^ 2 * L x ^ 3)) * ‖x‖ ^ 2 := by
  have hS : ∀ i : Fin N, ∀ r : ℝ, 1 < sig x + 2 * r * x i + r ^ 2 := by
    intro i r
    have h := norm_add_smul_single_sq x i r
    have : 0 ≤ ‖x + r • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 := by positivity
    have := Real.add_one_le_exp (1 : ℝ)
    unfold sig
    linarith
  have h : ∀ i ∈ Finset.univ,
      iteratedDeriv 2 (fun r : ℝ => u (x + r • EuclideanSpace.single i (1 : ℝ))) 0 =
        -2 / (sig x * L x ^ 2) +
          (4 / (sig x ^ 2 * L x ^ 2) + 8 / (sig x ^ 2 * L x ^ 3)) * x i ^ 2 := by
    intro i _
    rw [u_line, iteratedDeriv_two_g _ _ (hS i)]
    rfl
  unfold OMA.S_mo_181269.laplacian
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq]

/-- The equation `-Δu + C u = 0`. -/
lemma pde {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) :
    -OMA.S_mo_181269.laplacian u x + C x * u x = 0 := by
  rw [laplacian_u]
  have hσ := sig_pos x
  have hL := L_pos x
  simp only [C, u]
  field_simp
  ring

end OMA.P_mo_181269

open OMA.P_mo_181269 in
theorem OMA.solution : type_of% @OMA.S_mo_181269.main := by
  intro N _
  exact ⟨C, u, contDiff_C, ⟨2 * N + 12, abs_C_le_const⟩, decay, contDiff_u,
    ⟨0, by rw [u_zero]; exact one_ne_zero⟩, pde, tendsto_u⟩
