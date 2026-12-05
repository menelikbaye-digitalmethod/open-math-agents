import OMAStatements.S_mo_322254
import Mathlib
open OMA.S_mo_322254
noncomputable def spike {n : ℕ} (A : ℝ) (x : V n) : ℝ := if x = 0 then A else 0
lemma spike_cube {n : ℕ} (A : ℝ) (x a b c : V n) :
    spike A x * spike A (x+a) * spike A (x+b) * spike A (x+c) *
    spike A (x+a+b) * spike A (x+a+c) * spike A (x+b+c) * spike A (x+a+b+c) =
    if x = 0 then if a = 0 then if b = 0 then if c = 0 then A^8 else 0 else 0 else 0 else 0 := by
  by_cases hx : x = 0
  · subst x
    by_cases ha : a = 0
    · subst a
      by_cases hb : b = 0
      · subst b
        by_cases hc : c = 0
        · subst c; simp [spike]; ring
        · simp [spike, hc]
      · simp [spike, hb]
    · simp [spike, ha]
  · simp [spike, hx]
theorem OMA.solution : type_of% @OMA.S_mo_322254.main := by
  intro ε hε
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / ε) (by norm_num : (1:ℝ) < 2)
  let A : ℝ := 2^k
  have hA : 0 < A := by dsimp [A]; positivity
  have hcard : (Fintype.card (V (2*k)) : ℝ) = A^2 := by
    simp [V, A, ← pow_mul, Nat.mul_comm k 2]
  refine ⟨2*k, spike A, ?_, ?_, ?_, ?_⟩
  · intro x; unfold spike; split <;> positivity
  · rw [moment, hcard]
    simp [spike, ite_pow, ne_of_gt hA]
  · rw [cube, hcard]
    simp only [spike_cube]
    simp [Finset.sum_ite_irrel]
    field_simp
  · intro p hp
    have hs : (∑ x : V (2*k), (spike A x : ℂ) * star (p x)) = (A : ℂ) * star (p 0) := by
      rw [Finset.sum_eq_single (0 : V (2*k))]
      · simp [spike]
      · intro b _ hb; simp [spike, hb]
      · simp
    have hc : correlation (spike A) p = 1 / A := by
      unfold correlation
      rw [hs, norm_div, norm_mul, Complex.norm_natCast, hcard]
      simp [Complex.norm_real, abs_of_pos hA, hp]
      field_simp
    rw [hc]
    have hh : 1 / ε < A := hk
    have hprod : 1 < A * ε := (div_lt_iff₀ hε).1 hh
    exact (div_lt_iff₀ hA).2 (by simpa [mul_comm] using hprod)
