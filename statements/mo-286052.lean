import Mathlib

/-!
# Permanent sumsets: how much of R₂[n] lies in R[n+1]?

Source: https://mathoverflow.net/questions/286052
Credit: @MBMMurad

R[n] is the set of values of permanents of n × n matrices with 0/1 entries, R₂[n] = R[n] + R[n]
is its sumset, and R₂'[n] = {i ∈ R₂[n] : i ∈ R[n+1]}. An answer shows that R₂[n] ⊆ R[n+1] fails
(27 and 35 lie in R₂[4] but not in R[5]), which the asker added to the question. The first
numbered question then asks: is there ε > 0 such that (2 - ε)|R₂'[n]| > |R₂[n]| for all n bigger
than some n₀? We state this positive answer, with the strict inequality and n > n₀ as written.
The second numbered question (the slowest f(n) if no such ε exists) is not formalized.

Matrices are `Fin n → Fin n → Bool`, read as 0/1 matrices over ℕ; all sets are sets of distinct
values. For n = 0 the empty matrix has permanent 1; this does not affect the eventual claim.
-/

namespace OMA.S_mo_286052

/-- The permanent of the 0/1 matrix encoded by `A`. -/
def perm01 {n : ℕ} (A : Fin n → Fin n → Bool) : ℕ :=
  Matrix.permanent (fun i j => if A i j then 1 else 0 : Matrix (Fin n) (Fin n) ℕ)

/-- `R[n]`: all values of permanents of n × n 0/1 matrices. -/
def R (n : ℕ) : Finset ℕ :=
  (Finset.univ : Finset (Fin n → Fin n → Bool)).image perm01

/-- `R₂[n] = R[n] + R[n]`. -/
def R2 (n : ℕ) : Finset ℕ :=
  ((R n) ×ˢ (R n)).image (fun p => p.1 + p.2)

/-- `R₂'[n]`: the elements of `R₂[n]` that also lie in `R[n+1]`. -/
def R2' (n : ℕ) : Finset ℕ :=
  R2 n ∩ R (n + 1)

/-- There is ε > 0 with (2 - ε)|R₂'[n]| > |R₂[n]| for all n > n₀. -/
theorem main :
    ∃ ε : ℝ, 0 < ε ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ < n →
      (2 - ε) * ((R2' n).card : ℝ) > ((R2 n).card : ℝ) := by
  sorry

end OMA.S_mo_286052
