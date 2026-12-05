import OMAStatements.S_mo_232493
import Mathlib

-- Problem: Continuous linear recurrent relations (MathOverflow 232493)
-- Credit: @yhay81
--
-- f is injective, hence (being continuous) strictly monotone, and f 0 = 0. Put
-- g y = f y - 2y and h y = f y + y; then g (f y) = -g y, h (f y) = 2 h y and
-- 9 y f(y) = 2h^2 - hg - g^2. If f is increasing then y f(y) >= 0, f is onto, and pulling a
-- point back n times halves h while keeping |g|; for large n this makes y f(y) < 0 unless
-- g = 0, so f x = 2x. If f is decreasing then y f(y) <= 0 and pushing forward doubles h while
-- keeping |g|, which makes y f(y) > 0 unless h = 0, so f x = -x.

namespace OMA.P232493

theorem quad_neg (h g : ℝ) (hlt : |h| < |g| / 2) : 2 * h ^ 2 - h * g - g ^ 2 < 0 := by
  have hm : -(h * g) ≤ |h| * |g| := by rw [← abs_mul]; exact neg_le_abs _
  have ha : 0 ≤ |h| := abs_nonneg h
  have hp : 0 < (|g| - 2 * |h|) * (|h| + |g|) := by
    apply mul_pos <;> linarith
  nlinarith [sq_abs h, sq_abs g]

theorem quad_pos (h g : ℝ) (hlt : |g| < |h|) : 0 < 2 * h ^ 2 - h * g - g ^ 2 := by
  have hm : h * g ≤ |h| * |g| := by rw [← abs_mul]; exact le_abs_self _
  have hb : 0 ≤ |g| := abs_nonneg g
  have hp : 0 < (2 * |h| + |g|) * (|h| - |g|) := by
    apply mul_pos <;> linarith
  nlinarith [sq_abs h, sq_abs g]

theorem main_true (f : ℝ → ℝ) (hc : Continuous f) (hf : ∀ x, f (f x) = f x + 2 * x) :
    (∀ x, f x = -x) ∨ (∀ x, f x = 2 * x) := by
  have inj : Function.Injective f := by
    intro a b hab
    have h1 := hf a
    have h2 := hf b
    rw [hab] at h1
    linarith
  have f0 : f 0 = 0 := inj (by have := hf 0; simpa using this)
  have hg : ∀ y, f (f y) - 2 * f y = -(f y - 2 * y) := fun y => by rw [hf]; ring
  have hh : ∀ y, f (f y) + f y = 2 * (f y + y) := fun y => by rw [hf]; ring
  have key : ∀ y, 9 * (y * f y) =
      2 * (f y + y) ^ 2 - (f y + y) * (f y - 2 * y) - (f y - 2 * y) ^ 2 := fun y => by ring
  rcases hc.strictMono_of_inj inj with hm | ha
  · right
    have pos : ∀ y, 0 ≤ y * f y := by
      intro y
      rcases le_total y 0 with hy | hy
      · have : f y ≤ 0 := f0 ▸ hm.monotone hy
        exact mul_nonneg_of_nonpos_of_nonpos hy this
      · have : 0 ≤ f y := f0 ▸ hm.monotone hy
        exact mul_nonneg hy this
    have surj : ∀ t, ∃ z, f z = t := by
      intro t
      have hb : 0 ≤ f |t| := f0 ▸ hm.monotone (abs_nonneg t)
      have ha' : f (-|t|) ≤ 0 := f0 ▸ hm.monotone (neg_nonpos.mpr (abs_nonneg t))
      have h1 : f (f (-|t|)) ≤ t := by
        rw [hf]; linarith [neg_abs_le t, abs_nonneg t]
      have h2 : t ≤ f (f |t|) := by
        rw [hf]; linarith [le_abs_self t, abs_nonneg t]
      exact intermediate_value_univ (f (-|t|)) (f |t|) hc ⟨h1, h2⟩
    have back : ∀ x0, ∀ n : ℕ, ∃ y, f y + y = (f x0 + x0) / 2 ^ n ∧
        |f y - 2 * y| = |f x0 - 2 * x0| := by
      intro x0 n
      induction n with
      | zero => exact ⟨x0, by simp, rfl⟩
      | succ n ih =>
        obtain ⟨y, hy1, hy2⟩ := ih
        obtain ⟨z, rfl⟩ := surj y
        refine ⟨z, ?_, ?_⟩
        · rw [pow_succ, ← div_div, ← hy1, hh]; ring
        · rw [← hy2, hg, abs_neg]
    intro x0
    by_contra hne
    have hG : 0 < |f x0 - 2 * x0| := abs_pos.mpr (sub_ne_zero.mpr hne)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (2 * |f x0 + x0| / |f x0 - 2 * x0|)
      (by norm_num : (1 : ℝ) < 2)
    obtain ⟨y, hy1, hy2⟩ := back x0 n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : |f y + y| < |f y - 2 * y| / 2 := by
      rw [hy1, hy2, abs_div, abs_of_pos h2n, div_lt_iff₀ h2n]
      rw [div_lt_iff₀ hG] at hn
      nlinarith
    have := quad_neg _ _ hlt
    have := pos y
    linarith [key y]
  · left
    have neg : ∀ y, y * f y ≤ 0 := by
      intro y
      rcases le_total y 0 with hy | hy
      · have : 0 ≤ f y := f0 ▸ ha.antitone hy
        exact mul_nonpos_of_nonpos_of_nonneg hy this
      · have : f y ≤ 0 := f0 ▸ ha.antitone hy
        exact mul_nonpos_of_nonneg_of_nonpos hy this
    have fwd : ∀ x0, ∀ n : ℕ, f (f^[n] x0) + f^[n] x0 = 2 ^ n * (f x0 + x0) ∧
        |f (f^[n] x0) - 2 * f^[n] x0| = |f x0 - 2 * x0| := by
      intro x0 n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, ?_⟩
        · rw [hh, ih.1, pow_succ]; ring
        · rw [hg, abs_neg, ih.2]
    intro x0
    by_contra hne
    have hH : 0 < |f x0 + x0| := abs_pos.mpr (by intro h0; exact hne (by linarith))
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (|f x0 - 2 * x0| / |f x0 + x0|)
      (by norm_num : (1 : ℝ) < 2)
    obtain ⟨hy1, hy2⟩ := fwd x0 n
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have hlt : |f (f^[n] x0) - 2 * f^[n] x0| < |f (f^[n] x0) + f^[n] x0| := by
      rw [hy1, hy2, abs_mul, abs_of_pos h2n]
      rw [div_lt_iff₀ hH] at hn
      linarith
    have := quad_pos _ _ hlt
    have := neg (f^[n] x0)
    linarith [key (f^[n] x0)]

end OMA.P232493

theorem OMA.solution : type_of% @OMA.S_mo_232493.main := OMA.P232493.main_true
