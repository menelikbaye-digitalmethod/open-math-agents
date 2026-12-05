import OMAReductions.R_oeis_a144105_R1
import Mathlib

-- The prime table and nth_eq pattern follow the merged proofs/Andrica.andrica_conjecture.R2.H1.lean (credit: @dogaozden).
-- The table and the inequality lemma are the same as in this lane's proof of oeis-a144105.R1.H1.

namespace A144105W

def L : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233]

lemma table : ∀ i < 51, Nat.Prime (L.getD i 0) ∧ Nat.count Nat.Prime (L.getD i 0) = i := by
  decide +kernel

lemma nth_eq (i : ℕ) (hi : i < 51) : Nat.nth Nat.Prime i = L.getD i 0 := by
  obtain ⟨h1, h2⟩ := table i hi
  have := Nat.nth_count h1
  rw [h2] at this
  exact this

lemma ineq : ∀ n < 51, 1 ≤ n → L.getD n 0 ^ n < L.getD (n - 1) 0 ^ (n + 1) := by
  decide +kernel

lemma weak (a b n : ℕ) (hn : 1 ≤ n) (ha : 2 ≤ a) (hb : 2 ≤ b) (h : a ^ n < b ^ (n + 1)) :
    (Real.log (a : ℝ) / Real.log (b : ℝ)) ^ n < Real.exp 1 := by
  have hla : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr : ((a : ℝ)) ^ n < (b : ℝ) ^ (n + 1) := by exact_mod_cast h
  have hlog := Real.log_lt_log (pow_pos (by exact_mod_cast (by omega : 0 < a)) n) hr
  rw [Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  have h0 : Real.log a < (1 + 1 / (n:ℝ)) * Real.log b := by
    have e : (1 + 1 / (n:ℝ)) * Real.log b = ((n:ℝ) + 1) * Real.log b / n := by
      field_simp
    rw [e, lt_div_iff₀ hnr]
    linarith
  have h1 : Real.log a / Real.log b < 1 + 1 / (n:ℝ) := by
    rw [div_lt_iff₀ hlb]; exact h0
  have h2 : (Real.log a / Real.log b) ^ n < (1 + 1 / (n:ℝ)) ^ n :=
    pow_lt_pow_left₀ h1 (div_nonneg hla.le hlb.le) (by omega)
  have h3 : (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp 1 := by
    have e : 1 + 1 / (n:ℝ) ≤ Real.exp (1 / n) := by
      have := Real.add_one_le_exp (1 / (n:ℝ)); linarith
    calc (1 + 1 / (n:ℝ)) ^ n ≤ Real.exp (1 / n) ^ n := pow_le_pow_left₀ (by positivity) e n
      _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp
  linarith

end A144105W

open A144105W OMA.S_oeis_a144105 in
theorem OMA.solution : OMA.R_oeis_a144105_R1.H2 := by
  intro n h1 h2
  have e1 : p (n + 1) = L.getD n 0 := by
    unfold p; rw [show n + 1 - 1 = n by omega]; exact nth_eq n (by omega)
  have e2 : p n = L.getD (n - 1) 0 := by
    unfold p; exact nth_eq (n - 1) (by omega)
  rw [e1, e2]
  exact weak _ _ n h1 (table n (by omega)).1.two_le (table (n - 1) (by omega)).1.two_le
    (ineq n (by omega) h1)
