import OMAStatements.S_mo_83311
import Mathlib

noncomputable section

def term (z : ℂ) (n : ℕ) : ℂ := z ^ (n ^ 2) / (n : ℂ) ^ 2

lemma summ (z : ℂ) (hz : ‖z‖ ≤ 1) : Summable (term z) := by
  apply Summable.of_norm_bounded (g := fun n : ℕ => 1 / (n : ℝ) ^ 2)
  · exact Real.summable_one_div_nat_pow.mpr (by decide)
  · intro n
    unfold term
    rw [norm_div, norm_pow, norm_pow, Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (pow_le_one₀ (norm_nonneg _) hz) (by positivity)

lemma even_term (z : ℂ) (n : ℕ) : term z (2*n) = (1/4 : ℂ) * term (z^4) n := by
  unfold term
  have he : (2*n)^2 = 4 * n^2 := by ring
  rw [he, pow_mul, Nat.cast_mul]
  push_cast
  rw [mul_pow, div_mul_eq_div_div]
  ring

lemma split (z : ℂ) (hz : ‖z‖ ≤ 1) :
    (∑' n, term z n) = (∑' n, term z (2*n)) + (∑' n, term z (2*n+1)) := by
  have he : Summable (fun n : ℕ => term z (2*n)) := by
    simpa [Function.comp_def] using
      (summ z hz).comp_injective (by
        intro x y h
        change 2*x = 2*y at h
        omega)
  have ho : Summable (fun n : ℕ => term z (2*n+1)) := by
    simpa [Function.comp_def] using
      (summ z hz).comp_injective (by
        intro x y h
        change 2*x+1 = 2*y+1 at h
        omega)
  exact (tsum_even_add_odd he ho).symm

lemma rotated (z : ℂ) (a : ℂ) (ha : a^4 = 1) (hz : ‖z‖ ≤ 1) (haz : ‖a*z‖ ≤ 1) :
    (∑' n, term (a*z) n) = a * (∑' n, term z n) + (1-a)/4 * (∑' n, term (z^4) n) := by
  have h4 : ‖z^4‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hz
  have E (n : ℕ) : term (a*z) (2*n) = term z (2*n) := by
    unfold term
    rw [mul_pow, show (2*n)^2 = 4*n^2 by ring, pow_mul a, ha, one_pow, one_mul]
  have O (n : ℕ) : term (a*z) (2*n+1) = a * term z (2*n+1) := by
    unfold term
    rw [mul_pow, show a^((2*n+1)^2) = a by
      rw [show (2*n+1)^2 = 4*(n^2+n)+1 by ring, pow_succ, pow_mul, ha, one_pow, one_mul], mul_div_assoc]
  have se : (∑' n, term z (2*n)) = (1/4:ℂ) * (∑' n, term (z^4) n) := by
    simp_rw [even_term]
    exact (summ _ h4).tsum_mul_left _
  have so : Summable (fun n : ℕ => term z (2*n+1)) := by
    simpa [Function.comp_def] using
      (summ z hz).comp_injective (by
        intro x y h
        change 2*x+1 = 2*y+1 at h
        omega)
  rw [split _ haz, split _ hz]
  simp_rw [E, O]
  rw [so.tsum_mul_left, se]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_83311.main := by
  change ∀ z : ℂ, ‖z‖ ≤ 1 → _
  intro z hz
  let f : ℂ → ℂ := fun w => ∑' n, term w n
  change f (-z) + f z = (1/2:ℂ) * f (z^4) ∧ f (Complex.I*z) = Complex.I*f z + (1-Complex.I)/4*f (z^4) ∧ _
  have h (w : ℂ) (hw : ‖w‖ ≤ 1) : f (-w) + f w = (1/2:ℂ) * f (w^4) := by
    have hh : f (-w) = (-1:ℂ)*f w + (1-(-1:ℂ))/4*f (w^4) := by
      simpa using rotated w (-1) (by norm_num) hw (by simpa using hw)
    rw [hh]
    ring
  refine ⟨h z hz, ?_, ?_⟩
  · exact rotated z Complex.I (by rw [show (4:ℕ) = 2*2 by decide, pow_mul, Complex.I_sq]; norm_num) hz (by simpa [norm_mul] using hz)
  · have h1 := h 1 (by simp)
    rw [one_pow] at h1
    change (f z - f 1) + (f (-z) - f (-1)) = (1/2:ℂ) * (f (z^4) - f 1)
    linear_combination h z hz - h1
