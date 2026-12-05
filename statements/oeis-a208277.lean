import Mathlib

/-!
# Multiplicative persistence in factorial base (OEIS A208277)

The digits are obtained by division with successive radices 2, 3, 4, and so on.
Following the entry, the iteration stops at 0 or 1 and the sequence has offset zero.
Diamond and Reidpath, A counterexample to conjectures by Sloane and Erdos concerning
the persistence of numbers, J. Recreational Mathematics 29(2) (1998), 89–92,
give a construction in Lemma 4 and ask on the final page whether its upper bound
for the smallest number of prescribed persistence can be improved.
OEIS A208277 states the resulting bound using the preceding minimum.
An improved bound below is a function of that same minimum. It holds for every
index covered by the classical bound and is strictly smaller at every sufficiently
large index. This allows equality at the first indices, where the construction is sharp.
Source: https://oeis.org/A208277
-/

namespace OMA.S_oeis_a208277

/-- Product of the factorial-base digits of `n`, starting with the remainder for base `b + 2`. -/
def prFrom (b n : ℕ) : ℕ :=
  if h : n = 0 then 1 else (n % (b + 2)) * prFrom (b + 1) (n / (b + 2))
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega)

/-- Product of the digits of `n` in factorial base (`pr` in the PARI program of the entry). -/
def pr (n : ℕ) : ℕ := prFrom 0 n

/-- Multiplicative persistence of `n` in factorial base: the least number of applications of
`pr` after which the value is at most `1`. -/
noncomputable def persistence (n : ℕ) : ℕ := sInf {t : ℕ | pr^[t] n ≤ 1}

/-- A208277: the smallest number of multiplicative persistence `n` in factorial base. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | persistence m = n}

/-- The explicit upper bound in A208277, from the construction of Diamond and Reidpath. -/
def classicalBound (k : ℕ) : ℕ :=
  k * k.factorial + ∑ j ∈ Finset.Ico 1 k, j.factorial

/-- Every persistence occurs. The classical bound holds, and there is a uniform
improvement as a function of the preceding minimum. -/
theorem main :
    (∀ n : ℕ, ∃ m : ℕ, persistence m = n) ∧
    (∀ n : ℕ, 1 < n → a n ≤ classicalBound (a (n - 1)) ∧
      classicalBound (a (n - 1)) < (a (n - 1) + 1).factorial) ∧
    ∃ U : ℕ → ℕ, (∀ n : ℕ, 1 < n →
        a n ≤ U (a (n - 1)) ∧ U (a (n - 1)) ≤ classicalBound (a (n - 1))) ∧
      ∃ n₀ : ℕ, ∀ n ≥ n₀, U (a (n - 1)) < classicalBound (a (n - 1)) := by
  sorry

end OMA.S_oeis_a208277
