import OMAStatements.S_oeis_a176126
import Mathlib

open OMA.S_oeis_a176126 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176126.main := by
  have R (N D u v : ℤ) (hD : 0 < D) (hc : u*N + v*D = 1) (x : ℚ) (hx : x = N / D) :
      x.num = N := by
    rw [hx, Rat.num_div_eq_of_coprime hD (Int.isCoprime_iff_gcd_eq_one.1 ⟨u, v, hc⟩)]
  have v0 (q : ℕ) : a (4*q) = q*(4*q+1) - 1 := by
    rcases q with _ | q
    · simp [a]
    rw [a, if_neg (by omega)]
    exact R _ (((q+1:ℕ):ℤ)*(4*(q+1:ℕ)+1)) (-1) 1 (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp)
  have v1 (q : ℕ) : a (4*q+1) = (4*q+1)*(2*q+1) - 2 := by
    rw [a, if_neg (by omega)]
    exact R _ ((4*q+1)*(2*q+1)) (q*(4*q+3)) (-(q*(4*q+3)-1)) (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp
      ring)
  have v2 (q : ℕ) : a (4*q+2) = (2*q+1)*(4*q+3) - 2 := by
    rw [a, if_neg (by omega)]
    exact R _ ((2*q+1)*(4*q+3)) ((q+1)*(4*q+1)) (-((q+1)*(4*q+1)-1)) (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp
      ring)
  have v3 (q : ℕ) : a (4*q+3) = (4*q+3)*(q+1) - 1 := by
    rw [a, if_neg (by omega)]
    exact R _ ((4*q+3)*(q+1)) (-1) 1 (by positivity) (by ring) _ (by
      simp [A127276, A001788]
      field_simp
      ring)
  intro n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 4 ∧ k = 4*q+r := ⟨k/4, k%4, by omega⟩
  have e0 := v0 q
  have e1 := v1 q
  have e2 := v2 q
  have e3 := v3 q
  have e4 := v0 (q+1)
  have e5 := v1 (q+1)
  have e6 := v2 (q+1)
  have e7 := v3 (q+1)
  have e8 := v0 (q+2)
  have e9 := v1 (q+2)
  have e10 := v2 (q+2)
  have e11 := v3 (q+2)
  have e12 := v0 (q+3)
  interval_cases r <;> simp [mul_add, add_assoc] at * <;> linarith
