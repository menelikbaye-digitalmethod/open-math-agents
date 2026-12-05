import Mathlib

/-!
# A365400: a(n) = 64 + A000720(n) - A365339(n).

Source: https://oeis.org/A365400
Credit: @Mingjaam

A365339(n) is the length of the longest subsequence of 1, ..., n on which the Euler totient
function phi (A000010) is nondecreasing. Pollack et al. conjectured that
A365339(n) = PrimePi(n) + 64 for all n >= 31957, where PrimePi (A000720) is the
prime-counting function (here Nat.primeCounting); the conjecture has been verified up to
n = 10^7.

Reading used here: a subsequence of 1, ..., n is a subset of the positions, read in
increasing order; "phi is nondecreasing" means phi(i) <= phi(j) whenever i < j are
positions in the subsequence; A365339(n) is the maximum size of such a subsequence.
Data check: A365339(1..25) = 1, 2, 3, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 11, 12,
12, 13, 13, 13, 13, 14, 14, 14 (all reproduced from the phi values).
-/

namespace OMA.S_oeis_a365400

/-- phi is nondecreasing on the subsequence s (positions read in increasing order). -/
def phiNondec (s : Finset ℕ) : Prop :=
  ∀ i j, i ∈ s → j ∈ s → i < j → Nat.totient (i + 1) ≤ Nat.totient (j + 1)

/-- The length of the longest subsequence of 1, ..., n on which phi is nondecreasing. -/
noncomputable def phiLNDS (n : ℕ) : ℕ := by
  classical
  exact (Finset.image (fun s : Finset ℕ => s.card)
    (Finset.filter phiNondec (Finset.powerset (Finset.range n)))).max'
    (Finset.image_nonempty.mpr
      ⟨∅, by
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨by simp, by intro i j hi; cases hi⟩⟩)

theorem main : ∀ n : ℕ, 31957 ≤ n → phiLNDS n = Nat.primeCounting n + 64 := by
  sorry

end OMA.S_oeis_a365400
