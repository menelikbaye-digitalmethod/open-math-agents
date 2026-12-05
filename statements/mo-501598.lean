import Mathlib

/-!
# Is the Champernowne sequence polynomially normal?

Source: https://mathoverflow.net/questions/501598
Credit: @max-otc

Claim: for every polynomial p with natural-number coefficients and positive degree, the sequence n ↦ s(p(n)) is normal, where s is the binary Champernowne sequence 0 1 10 11 100 101 110 ...
Conventions: s is indexed from 0, so s 0 = 0, s 1 = 1, s 2 = 1, s 3 = 0, and so on. Normal means every binary block of length k occurs among the consecutive terms t(n), ..., t(n+k-1) with limiting frequency 1/2^k, with n ranging over ℕ.
The statement asserts the affirmative answer to the question.
-/

namespace OMA.S_mo_501598

/-- Binary digits of m, most significant first, with 0 written as the single digit 0. -/
def binDigits (m : ℕ) : List ℕ :=
  if m = 0 then [0] else (Nat.digits 2 m).reverse

/-- The Champernowne sequence: the n-th bit (from 0) of the concatenation of the binary
expansions of 0, 1, 2, 3, ... -/
def champ (n : ℕ) : ℕ :=
  ((List.range (n + 1)).flatMap binDigits).getD n 0

/-- The sequence n ↦ s(p(n)). -/
def comp (p : Polynomial ℕ) (n : ℕ) : ℕ := champ (p.eval n)

theorem main : ∀ p : Polynomial ℕ, 0 < p.natDegree → ∀ (k : ℕ) (w : Fin k → Fin 2),
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter
        (fun n => ∀ i : Fin k, comp p (n + i) = (w i : ℕ))).card : ℝ) / N)
      Filter.atTop (nhds ((1 : ℝ) / 2 ^ k)) := by
  sorry

end OMA.S_mo_501598
