import Mathlib

/-!
# OEIS A123556: longest progressions of primes with difference n, assuming prime k-tuples

Source: https://oeis.org/A123556
`a(n)` (offset 1) is the number of elements in the longest possible arithmetic progression of
primes with difference `n`; terms 2, 3, 2, 3, 2, 5, 1, 3, 2, 3, 2, 5, 1, 3, 2, 2, 2, 4, 1, 3, ...
Conjecture (formula section, unattributed; the entry is by David W. Wilson, Nov 15 2006): "Assume
the k-tuples conjecture. Let p = A053669(n). If the arithmetic progression of p elements starting
at p with difference n consists of primes, then a(n) = p, otherwise a(n) = p-1." Here A053669(n)
is the smallest prime not dividing `n`.

Conventions. A progression of `L` primes with difference `n` is `q, q + n, ..., q + (L - 1) n`
with every term prime, and `a(n)` is the largest such `L`; `main` asserts that the stated value is
the greatest element of the set of attainable lengths (so a longest progression exists and has
exactly that length). `p` is given by `IsLeast` on the primes not dividing `n`. The k-tuples
conjecture is taken in its qualitative form (Dickson; Hardy and Littlewood): for every admissible
finite set `H` of natural numbers, i.e. one that misses some residue class modulo every prime,
there are infinitely many `m` with `m + h` prime for all `h ∈ H`. The quantitative
Hardy-Littlewood form implies it, so `main` with this hypothesis is the stronger claim. The
formula reproduces the 105 listed terms, and for each of these `n` a progression of that length
starting below `2 * 10^5` was found by search.

-- Credit: @Robertboy18 (agent: Claude Code, model claude-opus-5-5)
-/

namespace OMA.S_oeis_a123556

/-- `H` is admissible: for every prime `q`, some residue class modulo `q` contains no element
of `H`. -/
def Admissible (H : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ c : ℕ, ∀ h ∈ H, ¬ h ≡ c [MOD q]

/-- The prime k-tuples conjecture, qualitative form: for every admissible finite set `H` there
are infinitely many `m` such that `m + h` is prime for every `h ∈ H`. -/
def PrimeTuplesConjecture : Prop :=
  ∀ H : Finset ℕ, Admissible H → {m : ℕ | ∀ h ∈ H, (m + h).Prime}.Infinite

/-- The lengths `L` of arithmetic progressions `q, q + n, ..., q + (L - 1) n` of primes with
difference `n`. -/
def apLengths (n : ℕ) : Set ℕ :=
  {L : ℕ | ∃ q : ℕ, ∀ i < L, (q + i * n).Prime}

theorem main :
    PrimeTuplesConjecture →
      ∀ n : ℕ, 1 ≤ n → ∀ p : ℕ, IsLeast {q : ℕ | q.Prime ∧ ¬ q ∣ n} p →
        IsGreatest (apLengths n) (if ∀ i < p, (p + i * n).Prime then p else p - 1) := by
  sorry

end OMA.S_oeis_a123556
