import OMAStatements.S_oeis_a262258
import Mathlib

open PowerSeries
namespace OMA.S_oeis_a262258

lemma ev (k : ℕ) : a (2*k+4) = 2^k * (k+4) := by
  simp [a, show ∀ k j, (2*k+j)/2 = k+j/2 by omega, show 2*k+4 ≠ 1 by omega, show 2*k+4 ≠ 2 by omega, pow_succ]; ring
lemma od (k : ℕ) : a (2*k+3) = 2^k * (k+2) := by
  simp [a, show ∀ k j, (2*k+j)/2 = k+j/2 by omega, show 2*k+3 ≠ 1 by omega, show 2*k+3 ≠ 2 by omega, pow_succ]; ring
lemma rec (k : ℕ) : a (k+7) = 4*a (k+5)-4*a (k+3) := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, k = 2*j ∨ k = 2*j+1 := ⟨k/2, by omega⟩
  · rw [show 2*j+7 = 2*(j+2)+3 by ring, show 2*j+5 = 2*(j+1)+3 by ring, od, od, od]; push_cast; ring
  · rw [show 2*j+1+7 = 2*(j+2)+4 by ring, show 2*j+1+5 = 2*(j+1)+4 by ring, show 2*j+1+3 = 2*j+4 by ring, ev, ev, ev]; push_cast; ring
lemma evR (k : ℕ) : ((a (2*k+4) : ℚ) : ℝ) =
    (2 : ℝ)^(((2*k+4 : ℕ) : ℝ)/2-3)*(((2*k+4 : ℕ) : ℝ)+4) := by
  rw [ev]
  push_cast
  have h : ((2:ℝ)*k+4)/2-3 = (k:ℝ)-1 := by ring
  rw [h, Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_one]
  ring
lemma odR (k : ℕ) : ((a (2*k+3) : ℚ) : ℝ) =
    (2 : ℝ)^((((2*k+3 : ℕ) : ℝ)-9)/2)*(4*((2*k+3 : ℕ) : ℝ)+4) := by
  rw [od]
  push_cast
  have h : ((2:ℝ)*k+3-9)/2 = (k:ℝ)-3 := by ring
  rw [h, Real.rpow_sub (by norm_num), Real.rpow_natCast]
  norm_num
  ring
def F : PowerSeries ℚ := PowerSeries.mk (fun n => if n=0 then 0 else a n)
lemma gf : F * (1 - 2 * X ^ 2) ^ 2 = X * (1+2*X-2*X^2-4*X^3+2*X^4+2*X^5) := by
  have h4 : PowerSeries.C (4 : ℚ) = 4 := map_ofNat _ 4
  have h2 : PowerSeries.C (2 : ℚ) = 2 := map_ofNat _ 2
  have hl : F*(1-2*X^2)^2 = F - PowerSeries.C 4*(F*X^2) + PowerSeries.C 4*(F*X^4) := by
    rw [h4]; ring
  have hr : (X*(1+2*X-2*X^2-4*X^3+2*X^4+2*X^5) : PowerSeries ℚ) =
    X^1 + PowerSeries.C 2*X^2 - PowerSeries.C 2*X^3 - PowerSeries.C 4*X^4 + PowerSeries.C 2*X^5 + PowerSeries.C 2*X^6 := by
    rw [h2,h4]; ring
  rw [hl,hr]
  ext n
  simp only [map_sub,map_add,PowerSeries.coeff_C_mul,PowerSeries.coeff_mul_X_pow',PowerSeries.coeff_X_pow,F,PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | _ | _ | _ | _ | n
  all_goals try (solve | norm_num [a])
  have h := rec n
  simp
  linarith

end OMA.S_oeis_a262258

open OMA.S_oeis_a262258 in
theorem OMA.solution : type_of% @OMA.S_oeis_a262258.main := by
  refine ⟨?_, ?_, ?_, gf⟩
  · intro n hn ⟨j,hj⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+4 := ⟨j-2, by omega⟩
    exact evR k
  · intro n hn ⟨j,hj⟩
    obtain ⟨k,rfl⟩ : ∃ k, n = 2*k+3 := ⟨j-1, by omega⟩
    exact odR k
  · intro n hn
    obtain ⟨k,rfl⟩ : ∃ k, n=k+7 := ⟨n-7, by omega⟩
    simpa using rec k
