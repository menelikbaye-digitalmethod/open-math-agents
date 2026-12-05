import Mathlib

/-!
# OEIS A376201: Fixed points in A376198

Source: https://oeis.org/A376201
Credit: Sudharsan Rajendiran

A376201 lists the fixed points `n` (`A376198(n) = n`) of A376198, which is defined by
`a(1) = 1`, `a(2) = 2`, and thereafter, with `smc` and `smp` the smallest missing composite and the
smallest missing prime: if `a(n)` is composite, then `a(n+1) = smp` if `a(n) = 2 * smp` and
`a(n+1) = smc` otherwise; if `a(n)` is prime, then `a(n+1) = smp` if `smp < smc` and `smc` otherwise.

N. J. A. Sloane (Oct 07 2024) conjectures that the terms consist of runs of an even number (> 1) of
successive integers, that A376758(n) is one half of the length of the n-th run, and that the run
ends at A376751(n) - 1, where A376751 lists the primes that begin a run of primes in A376198.

We state: (1) every maximal run of consecutive fixed points has even (hence `≥ 2`) length; and
(2) the set of last elements of these runs equals the set of numbers `p - 1` with `p > 2` a prime
beginning a run of primes in A376198. The second clause of the conjecture is the definition of
A376758 and adds nothing. For (2): both the run ends and the run-starting primes are increasing,
and numerically the n-th run ends at `A376751(n+1) - 1` (e.g. runs end at 4, 12, 28, 60, while
A376751 = 2, 5, 13, 29, 61), so the claim is stated as an equality of sets, which is insensitive to
this index shift.

Conventions: `terms k` is the list `[a(k+2), ..., a(2), a(1)]` (newest first), and
`a n = (terms n).reverse.getD (n - 1) 0` for `n ≥ 1`. Composite means `1 < c ∧ ¬ c.Prime`.
-/

namespace OMA.S_oeis_a376201

/-- Smallest prime not in `l`. -/
noncomputable def smp (l : List ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ p ∉ l}

/-- Smallest composite number not in `l`. -/
noncomputable def smc (l : List ℕ) : ℕ := sInf {c : ℕ | 1 < c ∧ ¬ c.Prime ∧ c ∉ l}

/-- The next term of A376198 after the terms `l` (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  if (l.headD 0).Prime then (if smp l < smc l then smp l else smc l)
  else (if l.headD 0 = 2 * smp l then smp l else smc l)

/-- `terms k = [a(k+2), ..., a(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A376198(n) for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

theorem main :
    (∀ i j : ℕ, 1 ≤ i → i ≤ j → (∀ t ∈ Finset.Icc i j, a t = t) →
      (i = 1 ∨ a (i - 1) ≠ i - 1) → a (j + 1) ≠ j + 1 → Even (j - i + 1)) ∧
    {e : ℕ | 1 ≤ e ∧ a e = e ∧ a (e + 1) ≠ e + 1} =
      {q : ℕ | ∃ n, 2 ≤ n ∧ (a n).Prime ∧ ¬ (a (n - 1)).Prime ∧ 3 ≤ a n ∧ q = a n - 1} := by
  sorry

end OMA.S_oeis_a376201
