import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1
import Mathlib
-- Small-modulus case of the cyclic inverse theorem in every degree. Own proof: Fourier inversion on ZMod n and a
-- periodised tent function. The statement corresponds to exists_native_cyclic_small_modulus_correlation in
-- openai/math (Apache-2.0), lean/OAI/Combinatorics/Progressions/Estimates/AxisCompression.lean; no code was copied.
namespace OMA.S21Small
open Real

/-- The tent function of width one quarter. -/
noncomputable def tent (t : ℝ) : ℝ := max (1 - 4 * |t|) 0

theorem tent_nonneg (t : ℝ) : 0 ≤ tent t := le_max_right _ _

theorem tent_le_one (t : ℝ) : tent t ≤ 1 :=
  max_le (by linarith [abs_nonneg t]) (by norm_num)

theorem tent_eq_zero {t : ℝ} (h : 1 / 4 < |t|) : tent t = 0 :=
  max_eq_right (by linarith)

theorem tent_ge (t : ℝ) : 1 - 4 * |t| ≤ tent t := le_max_left _ _

theorem tent_lip (a b : ℝ) : |tent a - tent b| ≤ 4 * |a - b| := by
  unfold tent
  have h := abs_max_sub_max_le_abs (1 - 4 * |a|) (1 - 4 * |b|) (0 : ℝ)
  have h2 : |(1 - 4 * |a|) - (1 - 4 * |b|)| = 4 * |(|b| - |a|)| := by
    rw [show (1 - 4 * |a|) - (1 - 4 * |b|) = 4 * (|b| - |a|) by ring, abs_mul]
    norm_num
  have h3 := abs_abs_sub_abs_le b a
  rw [abs_sub_comm b a] at h3
  linarith

/-- The periodised tent. -/
noncomputable def per (θ : ℝ) : ℝ := ∑' k : ℤ, tent ((k : ℝ) - θ)

theorem per_summable (θ : ℝ) : Summable (fun k : ℤ => tent ((k : ℝ) - θ)) := by
  apply summable_of_ne_finset_zero (s := Finset.Icc ⌊θ⌋ (⌊θ⌋ + 1))
  intro k hk
  apply tent_eq_zero
  rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
  have h1 := Int.floor_le θ
  have h2 := Int.lt_floor_add_one θ
  rcases hk with hk | hk
  · have : (k : ℝ) ≤ (⌊θ⌋ : ℝ) - 1 := by exact_mod_cast Int.le_sub_one_of_lt hk
    rw [abs_of_nonpos (by linarith)]
    linarith
  · have : ((⌊θ⌋ : ℝ) + 1) + 1 ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hk
    rw [abs_of_nonneg (by linarith)]
    linarith

theorem per_nonneg (θ : ℝ) : 0 ≤ per θ := tsum_nonneg (fun _ => tent_nonneg _)

theorem per_ge (θ : ℝ) (k : ℤ) : tent ((k : ℝ) - θ) ≤ per θ :=
  (per_summable θ).le_tsum k (fun _ _ => tent_nonneg _)

theorem per_add_int (θ : ℝ) (j : ℤ) : per (θ + j) = per θ := by
  unfold per
  rw [← (Equiv.addRight j).tsum_eq]
  apply tsum_congr
  intro k
  congr 1
  simp only [Equiv.coe_addRight]
  push_cast
  ring

theorem per_ne_zero {θ : ℝ} (h : per θ ≠ 0) : ∃ k : ℤ, |(k : ℝ) - θ| ≤ 1 / 4 := by
  by_contra hc
  push Not at hc
  apply h
  unfold per
  rw [tsum_congr (fun k => tent_eq_zero (hc k))]
  exact tsum_zero

theorem cos_nonneg_of_per {θ : ℝ} (h : per θ ≠ 0) : 0 ≤ cos (2 * π * θ) := by
  obtain ⟨k, hk⟩ := per_ne_zero h
  have h1 : cos (2 * π * θ) = cos (2 * π * (θ - k)) := by
    rw [show 2 * π * (θ - k) = 2 * π * θ - k * (2 * π) by ring, cos_sub_int_mul_two_pi]
  rw [h1]
  rw [abs_le] at hk
  apply cos_nonneg_of_neg_pi_div_two_le_of_le <;> nlinarith [pi_pos]

theorem term_lower {θ : ℝ} (h0 : 0 ≤ θ) (h8 : θ ≤ 1 / 8) : 7 / 20 ≤ cos (2 * π * θ) * per θ := by
  have hp : 1 / 2 ≤ per θ := by
    have := per_ge θ 0
    have h2 := tent_ge (((0 : ℤ) : ℝ) - θ)
    rw [Int.cast_zero, zero_sub, abs_neg, abs_of_nonneg h0] at h2
    simp only [Int.cast_zero] at this
    rw [zero_sub] at this
    linarith
  have hc : 7 / 10 ≤ cos (2 * π * θ) := by
    have h1 : cos (π / 4) ≤ cos (2 * π * θ) :=
      cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith [pi_pos]) (by nlinarith [pi_pos])
    rw [cos_pi_div_four] at h1
    have h2 : (7 / 5 : ℝ) ≤ √2 := by
      apply Real.le_sqrt_of_sq_le
      norm_num
    linarith
  nlinarith

end OMA.S21Small
namespace OMA.S21Small
open Real
open scoped BigOperators

variable {n : ℕ} [NeZero n]

theorem sum_zmod_val (F : ℕ → ℝ) : ∑ u : ZMod n, F u.val = ∑ i ∈ Finset.range n, F i := by
  refine Finset.sum_bij' (fun (u : ZMod n) _ => u.val) (fun (i : ℕ) _ => (i : ZMod n)) ?_ ?_ ?_ ?_ ?_
  · intro u _
    exact Finset.mem_range.mpr (ZMod.val_lt u)
  · intro i _
    exact Finset.mem_univ _
  · intro u _
    exact ZMod.natCast_zmod_val u
  · intro i hi
    exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
  · intro u _
    rfl

theorem cec_apply (ψ : AddChar (ZMod n) Circle) (y : ZMod n) :
    AddChar.circleEquivComplex ψ y = ((ψ y : Circle) : ℂ) := rfl

/-- The character of frequency one. -/
noncomputable def chi : AddChar (ZMod n) ℂ := AddChar.zmodAddEquiv (1 : ZMod n)

theorem zmod_mul (a b : ZMod n) : AddChar.zmod n a b = AddChar.zmod n 1 (a * b) := by
  obtain ⟨x, rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨y, rfl⟩ := ZMod.intCast_surjective b
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
  have h2 : ((x : ZMod n) * (y : ZMod n)) = ((x * y : ℤ) : ZMod n) := by simp
  rw [h1, h2, AddChar.zmod_intCast, AddChar.zmod_intCast]
  congr 2
  push_cast
  ring

theorem char_eq (ψ : AddChar (ZMod n) ℂ) : ∃ ξ : ZMod n, ∀ y, ψ y = chi (ξ * y) := by
  obtain ⟨ξ, rfl⟩ := (AddChar.zmodAddEquiv (n := n)).surjective ψ
  refine ⟨ξ, fun y => ?_⟩
  unfold chi
  rw [AddChar.zmodAddEquiv_apply, AddChar.zmodAddEquiv_apply, cec_apply, cec_apply, zmod_mul ξ y]

theorem chi_re (u : ZMod n) : (chi u).re = cos (2 * π * ((u.val : ℝ) / n)) := by
  unfold chi
  rw [AddChar.zmodAddEquiv_apply, cec_apply]
  have h1 : (1 : ZMod n) = ((1 : ℤ) : ZMod n) := by simp
  have h2 : u = (((u.val : ℤ)) : ZMod n) := by simp
  have h3 : AddChar.zmod n 1 u = Circle.exp (2 * π * ((u.val : ℝ) / n)) := by
    conv_lhs => rw [h1, h2]
    rw [AddChar.zmod_intCast]
    congr 2
    push_cast
    ring
  rw [h3, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]

end OMA.S21Small
namespace OMA.S21Small
open Real
open scoped BigOperators

variable {n : ℕ} [NeZero n]

theorem term_nonneg (θ : ℝ) : 0 ≤ cos (2 * π * θ) * per θ := by
  by_cases h : per θ = 0
  · rw [h, mul_zero]
  · exact mul_nonneg (cos_nonneg_of_per h) (per_nonneg θ)

theorem coef_lower :
    (n : ℝ) / 32 ≤ ‖∑ u : ZMod n, chi u * ((per ((u.val : ℝ) / n) : ℝ) : ℂ)‖ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hre : (∑ u : ZMod n, chi u * ((per ((u.val : ℝ) / n) : ℝ) : ℂ)).re =
      ∑ i ∈ Finset.range n, cos (2 * π * ((i : ℝ) / n)) * per ((i : ℝ) / n) := by
    rw [Complex.re_sum, ← sum_zmod_val (fun i => cos (2 * π * ((i : ℝ) / n)) * per ((i : ℝ) / n))]
    apply Finset.sum_congr rfl
    intro u _
    rw [Complex.re_mul_ofReal, chi_re]
  have hsub : Finset.range (n / 8 + 1) ⊆ Finset.range n := by
    apply Finset.range_subset_range.mpr
    have := Nat.div_lt_self hn (by norm_num : 1 < 8)
    omega
  have h1 : ∑ i ∈ Finset.range (n / 8 + 1), cos (2 * π * ((i : ℝ) / n)) * per ((i : ℝ) / n) ≤
      ∑ i ∈ Finset.range n, cos (2 * π * ((i : ℝ) / n)) * per ((i : ℝ) / n) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => term_nonneg _)
  have h2 : ∑ _i ∈ Finset.range (n / 8 + 1), (7 / 20 : ℝ) ≤
      ∑ i ∈ Finset.range (n / 8 + 1), cos (2 * π * ((i : ℝ) / n)) * per ((i : ℝ) / n) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ n / 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have h8 : 8 * i ≤ n := by
      have := Nat.div_mul_le_self n 8
      omega
    have h8r : (8 : ℝ) * i ≤ n := by exact_mod_cast h8
    apply term_lower (by positivity)
    rw [div_le_iff₀ hnr]
    linarith
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
  have h3 : (n : ℝ) / 8 ≤ ((n / 8 + 1 : ℕ) : ℝ) := by
    have : n < 8 * (n / 8 + 1) := Nat.lt_mul_div_succ n (by norm_num)
    have hr : (n : ℝ) < 8 * ((n / 8 + 1 : ℕ) : ℝ) := by exact_mod_cast this
    linarith
  calc (n : ℝ) / 32 ≤ ((n / 8 + 1 : ℕ) : ℝ) * (7 / 20) := by nlinarith
    _ ≤ (∑ u : ZMod n, chi u * ((per ((u.val : ℝ) / n) : ℝ) : ℂ)).re := by rw [hre]; linarith
    _ ≤ _ := Complex.re_le_norm _

theorem conv_id (G : ZMod n → ℂ) (χ : AddChar (ZMod n) ℂ) (a : ZMod n) :
    ∑ j, χ j * G (a + j) = χ (-a) * ∑ u, χ u * G u := by
  rw [Finset.mul_sum, ← Equiv.sum_comp (Equiv.addLeft a) (fun u => χ (-a) * (χ u * G u))]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Equiv.coe_addLeft]
  rw [← mul_assoc, ← AddChar.map_add_eq_mul]
  congr 2
  ring

theorem exists_char (f : ZMod n → ℂ) (x0 : ZMod n) :
    ∃ ψ : AddChar (ZMod n) ℂ, ‖f x0‖ ≤ ‖∑ x, f x * ψ (-x)‖ := by
  classical
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hkey : ∑ ψ : AddChar (ZMod n) ℂ, ψ x0 * ∑ x, f x * ψ (-x) = (n : ℂ) * f x0 := by
    calc ∑ ψ : AddChar (ZMod n) ℂ, ψ x0 * ∑ x, f x * ψ (-x)
        = ∑ ψ : AddChar (ZMod n) ℂ, ∑ x, f x * ψ (x0 - x) := by
          apply Finset.sum_congr rfl
          intro ψ _
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [sub_eq_add_neg, AddChar.map_add_eq_mul]
          ring
      _ = ∑ x, f x * ∑ ψ : AddChar (ZMod n) ℂ, ψ (x0 - x) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
      _ = ∑ x, f x * (if x0 - x = 0 then (Fintype.card (ZMod n) : ℂ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [AddChar.sum_apply_eq_ite]
      _ = (n : ℂ) * f x0 := by
          rw [Finset.sum_eq_single x0]
          · simp [ZMod.card, mul_comm]
          · intro x _ hx
            have : x0 - x ≠ 0 := fun h => hx (sub_eq_zero.mp h).symm
            simp [this]
          · intro h
            exact absurd (Finset.mem_univ x0) h
  obtain ⟨ψ, _, hψ⟩ := Finset.exists_max_image (Finset.univ : Finset (AddChar (ZMod n) ℂ))
    (fun ψ => ‖∑ x, f x * ψ (-x)‖) ⟨0, Finset.mem_univ _⟩
  refine ⟨ψ, ?_⟩
  have h1 : (n : ℝ) * ‖f x0‖ ≤ ∑ φ : AddChar (ZMod n) ℂ, ‖∑ x, f x * φ (-x)‖ := by
    have := congrArg norm hkey
    rw [norm_mul, Complex.norm_natCast] at this
    rw [← this]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro φ _
    rw [norm_mul, AddChar.norm_apply, one_mul]
  have h2 : ∑ φ : AddChar (ZMod n) ℂ, ‖∑ x, f x * φ (-x)‖ ≤ (n : ℝ) * ‖∑ x, f x * ψ (-x)‖ := by
    calc _ ≤ ∑ _φ : AddChar (ZMod n) ℂ, ‖∑ x, f x * ψ (-x)‖ :=
          Finset.sum_le_sum (fun φ hφ => hψ φ hφ)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, AddChar.card_eq, ZMod.card, nsmul_eq_mul]
  exact le_of_mul_le_mul_left (h1.trans h2) hnr

theorem exists_tent (f : ZMod n → ℂ) (x0 : ZMod n) :
    ∃ ξ j : ZMod n, ‖f x0‖ ≤
      32 * ‖∑ x, f x * ((per (((ξ * x + j).val : ℝ) / n) : ℝ) : ℂ)‖ := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  obtain ⟨ψ, hψ⟩ := exists_char f x0
  obtain ⟨ξ, hξ⟩ := char_eq ψ
  let G : ZMod n → ℂ := fun u => ((per ((u.val : ℝ) / n) : ℝ) : ℂ)
  let c : ℂ := ∑ u : ZMod n, chi u * G u
  have hc : (n : ℝ) / 32 ≤ ‖c‖ := coef_lower
  have hid : c * ∑ x, f x * ψ (-x) = ∑ j, chi j * ∑ x, f x * G (ξ * x + j) := by
    calc c * ∑ x, f x * ψ (-x) = ∑ x, f x * (chi (-(ξ * x)) * c) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro x _
          rw [hξ, mul_neg]
          ring
      _ = ∑ x, f x * ∑ j, chi j * G (ξ * x + j) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [conv_id]
      _ = ∑ j, chi j * ∑ x, f x * G (ξ * x + j) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro j _
          apply Finset.sum_congr rfl
          intro x _
          ring
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun j => ‖∑ x, f x * G (ξ * x + j)‖) ⟨0, Finset.mem_univ _⟩
  refine ⟨ξ, j, ?_⟩
  have h1 : ‖c‖ * ‖∑ x, f x * ψ (-x)‖ ≤ (n : ℝ) * ‖∑ x, f x * G (ξ * x + j)‖ := by
    rw [← norm_mul, hid]
    apply (norm_sum_le _ _).trans
    calc _ ≤ ∑ _i : ZMod n, ‖∑ x, f x * G (ξ * x + j)‖ := by
          apply Finset.sum_le_sum
          intro i hi
          rw [norm_mul, AddChar.norm_apply, one_mul]
          exact hj i hi
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have h2 : (n : ℝ) / 32 * ‖∑ x, f x * ψ (-x)‖ ≤ (n : ℝ) * ‖∑ x, f x * G (ξ * x + j)‖ :=
    (mul_le_mul_of_nonneg_right hc (norm_nonneg _)).trans h1
  have h3 : ‖∑ x, f x * ψ (-x)‖ ≤ 32 * ‖∑ x, f x * G (ξ * x + j)‖ := by
    have : (n : ℝ) * (‖∑ x, f x * ψ (-x)‖) ≤ (n : ℝ) * (32 * ‖∑ x, f x * G (ξ * x + j)‖) := by
      linarith
    exact le_of_mul_le_mul_left this hnr
  exact hψ.trans h3

end OMA.S21Small
namespace OMA.S21Small
open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

variable {n : ℕ} [NeZero n]

/-- The bump of the chart. -/
noncomputable def bump (z : Fin 1 → ℝ) : ℝ := tent (z 0)

theorem bump_lip : LipschitzWith 4 bump := by
  apply LipschitzWith.of_dist_le_mul
  intro z z'
  rw [Real.dist_eq]
  unfold bump
  have h1 := tent_lip (z 0) (z' 0)
  have h2 : |z 0 - z' 0| ≤ dist z z' := by
    rw [← Real.dist_eq]
    exact dist_le_pi_dist z z' 0
  have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
  rw [h4]
  linarith

theorem tsum_fin_one (F : ℝ → ℝ) (θ : ℝ) :
    (∑' z : Fin 1 → ℤ, F ((z 0 : ℝ) - θ)) = ∑' k : ℤ, F ((k : ℝ) - θ) := by
  rw [← (Equiv.funUnique (Fin 1) ℤ).symm.tsum_eq]
  rfl

theorem per_val (ξ x j : ZMod n) :
    per ((j.val : ℝ) / n + (ξ.val : ℝ) / n * (x.val : ℝ)) = per (((ξ * x + j).val : ℝ) / n) := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hv : (ξ * x + j).val = (ξ.val * x.val + j.val) % n := by
    rw [← ZMod.val_natCast]
    congr 1
    push_cast
    simp
  have hdm := Nat.div_add_mod (ξ.val * x.val + j.val) n
  rw [hv]
  generalize (ξ.val * x.val + j.val) / n = q at hdm
  generalize (ξ.val * x.val + j.val) % n = r at hdm
  have hr : (n : ℝ) * (q : ℝ) + (r : ℝ) = (ξ.val : ℝ) * (x.val : ℝ) + (j.val : ℝ) := by
    exact_mod_cast hdm
  have h1 : (j.val : ℝ) / n + (ξ.val : ℝ) / n * (x.val : ℝ) = ((r : ℝ) / n) + ((q : ℤ) : ℝ) := by
    rw [Int.cast_natCast]
    field_simp
    linarith
  rw [h1, per_add_int]

end OMA.S21Small


open Real Set MvPolynomial Module
open scoped BigOperators NNReal Pointwise Finset Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1.H1
  intro A s n p hs hp f hunit d m mass
  have hn : 0 < (n : ℕ) := n.pos
  have hnr : (0 : ℝ) < ((n : ℕ) : ℝ) := by exact_mod_cast hn
  obtain ⟨x0, _, hx0⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod n))
    (fun x => ‖f x‖) ⟨0, Finset.mem_univ _⟩
  have hprod : ∀ (h : Fin d → ZMod n) (x : ZMod n),
      ‖∏ v : Fin d → Bool,
        (let z := f (x+∑ i, if v i then h i else 0)
         if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z)‖ ≤ ‖f x0‖ := by
    intro h x
    rw [norm_prod]
    have hfac : ∀ v : Fin d → Bool,
        ‖(let z := f (x+∑ i, if v i then h i else 0)
          if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z)‖ =
        ‖f (x+∑ i, if v i then h i else 0)‖ := by
      intro v
      dsimp only
      split_ifs
      · rfl
      · exact norm_star _
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (fun _ : Fin d => false))]
    have h1 : ∏ v ∈ Finset.univ.erase (fun _ : Fin d => false),
        ‖(let z := f (x+∑ i, if v i then h i else 0)
          if (∑ i, if v i then 1 else 0 : ℕ)%2=0 then z else star z)‖ ≤ 1 := by
      apply Finset.prod_le_one
      · intro v _
        exact norm_nonneg _
      · intro v _
        rw [hfac]
        exact hunit _
    have h2 : ‖(let z := f (x+∑ i, if (fun _ : Fin d => false) i then h i else 0)
          if (∑ i, if (fun _ : Fin d => false) i then 1 else 0 : ℕ)%2=0 then z else star z)‖ ≤ ‖f x0‖ := by
      rw [hfac]
      exact hx0 _ (Finset.mem_univ _)
    calc _ ≤ ‖f x0‖ * 1 := mul_le_mul h2 h1 (Finset.prod_nonneg (fun v _ => norm_nonneg _)) (norm_nonneg _)
      _ = _ := mul_one _
  have hm : m.re ≤ ‖f x0‖ := by
    apply (Complex.re_le_norm m).trans
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro h _
    apply (RCLike.norm_expect_le (K := ℂ)).trans
    apply Finset.expect_le Finset.univ_nonempty
    intro x _
    exact hprod h x
  obtain ⟨ξ, j, hξ⟩ := OMA.S21Small.exists_tent f x0
  let P : (i : Fin 1) → MvPolynomial (Unit ⊕ Fin i) ℝ :=
    fun _ => C ((j.val : ℝ) / (n : ℕ)) + C ((ξ.val : ℝ) / (n : ℕ)) * X (Sum.inl ())
  let g : ZMod n → ℂ := fun u =>
    ((∑' z : Fin 1 → ℤ, OMA.S21Small.bump (fun i => (z i:ℝ)-aeval (Sum.elim (fun _ => (u.val:ℝ))
      (fun j => (z (j.castLE i.isLt.le):ℝ))) (P i)) : ℝ) : ℂ)
  have hg : ∀ u, g u = ((OMA.S21Small.per (((ξ * u + j).val : ℝ) / (n : ℕ)) : ℝ) : ℂ) := by
    intro u
    dsimp only [g]
    congr 1
    rw [← OMA.S21Small.per_val]
    unfold OMA.S21Small.per
    rw [← OMA.S21Small.tsum_fin_one OMA.S21Small.tent]
    apply tsum_congr
    intro z
    unfold OMA.S21Small.bump
    simp [P]
  refine ⟨g, ⟨1, fun _ => 1, P, OMA.S21Small.bump, 4, monotone_const, fun _ => ⟨le_rfl, hs⟩, ?_,
    fun z => ⟨OMA.S21Small.tent_nonneg _, OMA.S21Small.tent_le_one _⟩, ?_, OMA.S21Small.bump_lip, ?_, fun u => rfl⟩, ?_⟩
  · intro i
    apply Submodule.add_mem
    · rw [← monomial_zero', monomial_mem_restrictSupport]
      left
      simp
    · rw [C_mul_X_eq_monomial, monomial_mem_restrictSupport]
      left
      simp [Finsupp.weight_single]
  · intro z hz i
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    by_contra hc
    exact hz (OMA.S21Small.tent_eq_zero (not_le.mp hc))
  · have h6 : Real.log (2 + 4) ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 + 4)
      linarith
    have h4 : ((4 : ℝ≥0) : ℝ) = 4 := by norm_num
    rw [h4]
    push_cast
    linarith
  · have hsum : (𝔼 x, f x * star (g x)) =
        (∑ x, f x * ((OMA.S21Small.per (((ξ * x + j).val : ℝ) / (n : ℕ)) : ℝ) : ℂ)) / ((n : ℕ) : ℂ) := by
      rw [Fintype.expect_eq_sum_div_card, ZMod.card]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      rw [hg, Complex.star_def, Complex.conj_ofReal]
    rw [hsum, norm_div, Complex.norm_natCast]
    calc exp (-p)^(2^d:ℕ) ≤ ‖f x0‖ := mass.trans hm
      _ ≤ 32 * ‖∑ x, f x * ((OMA.S21Small.per (((ξ * x + j).val : ℝ) / (n : ℕ)) : ℝ) : ℂ)‖ := hξ
      _ = _ := by field_simp

