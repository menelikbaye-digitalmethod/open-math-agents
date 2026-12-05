import Mathlib

/-!
# A two-block covering-family bound

Source: https://mathoverflow.net/questions/229548
Credit: @jaredwilder

READING CHOICES:
- We prove an explicit nontrivial upper bound on the size of a family S with the covering property the asker requests.
- The finite ground set consists of two blocks of n elements each, canonically equivalent to the set of 2n labels.
- The source asks for fixed real c with 0 < c < 1; our uniform construction works for 0 < c < 1/2.
- Every nonempty subset A must contain a member B of S of size strictly greater than c times the size of A.
- S is the union of the powersets of the two disjoint n-element blocks.
- The bound is 2^(n+1), corresponding to an exponential rate 1/2 in the number 2n of ground elements.
- This is an upper-bound construction answering the source question whether smaller systems exist, not a claim that the optimal size is determined.
-/
namespace OMA.S_mo_229548

theorem main :
    ∀ (n : ℕ) (c : ℝ), 0 < c → c < 1 / 2 →
      ∃ S : Finset (Finset (Sum (Fin n) (Fin n))),
        (∀ A : Finset (Sum (Fin n) (Fin n)), A.Nonempty →
          ∃ B : Finset (Sum (Fin n) (Fin n)),
            B ∈ S ∧ B ⊆ A ∧ c * (A.card : ℝ) < (B.card : ℝ)) ∧
        S.card ≤ 2 ^ (n + 1) := by
  sorry

end OMA.S_mo_229548
