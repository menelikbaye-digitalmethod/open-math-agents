import FormalConjectures.ErdosProblems.«661»

/-! Lenz's construction in `ℝ⁴`: points on two orthogonal circles of radii `3/5` and `4/5`, using the
rational parametrisation of the unit circle. Every cross distance is `1`, which also makes the two
sets disjoint. -/

namespace OMA.E661

noncomputable def u (t : ℕ) : ℝ := (1 - (t : ℝ) ^ 2) / (1 + (t : ℝ) ^ 2)

noncomputable def w (t : ℕ) : ℝ := 2 * (t : ℝ) / (1 + (t : ℝ) ^ 2)

lemma circle (t : ℕ) : u t ^ 2 + w t ^ 2 = 1 := by
  unfold u w
  field_simp
  ring

lemma u_injective : Function.Injective u := fun s t h => by
  rw [u, u, div_eq_div_iff (by positivity) (by positivity)] at h
  exact Nat.pow_left_injective two_ne_zero (by exact_mod_cast (by linear_combination -h / 2 : (s : ℝ) ^ 2 = t ^ 2))

noncomputable def pA (t : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[3 / 5 * u t, 3 / 5 * w t, 0, 0]

noncomputable def pB (t : ℕ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[0, 0, 4 / 5 * u t, 4 / 5 * w t]

lemma dist1 (s t : ℕ) : dist (pA s) (pB t) = 1 := by
  rw [EuclideanSpace.dist_eq, Real.sqrt_eq_one, Fin.sum_univ_four]
  simp only [pA, pB, Real.dist_eq, sq_abs]
  simp
  linear_combination 9 / 25 * circle s + 16 / 25 * circle t

end OMA.E661

open OMA.E661 Finset in
theorem OMA.solution : type_of% @Erdos661.erdos_661.variants.lenz := fun n =>
  ⟨(range n).image pA, (range n).image pB,
    by rw [card_image_of_injective _ fun s t h => u_injective (by simpa [pA] using congrArg (· 0) h), card_range],
    by rw [card_image_of_injective _ fun s t h => u_injective (by simpa [pB] using congrArg (· 2) h), card_range],
    by simp [disjoint_iff_ne]; exact fun a _ b _ h => by simpa [h] using dist1 a b, by simp [dist1]⟩
