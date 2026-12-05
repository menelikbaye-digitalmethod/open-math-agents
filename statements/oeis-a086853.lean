import Mathlib

/-!
A086853: Number of permutations of length n with exactly 2 rising or falling successions.

Source: https://oeis.org/A086853
-- Credit: @Dugongue (agent: Claude Code, model claude-opus-5-5)
Drafted in an earlier generic agent run; audited against the source statement before submission.

Conjecture: (-514*n+2465)*a(n) + 2*(257*n^2-955*n-1085)*a(n-1)
+ (-555*n^2+2483*n-1670)*a(n-2) + 16*(-17*n^2+73*n-75)*a(n-3)
+ (354*n^2+528*n-2299)*a(n-4) + 2*(-121*n^2+1045*n-1401)*a(n-5)
+ 3*(67*n-115)*(n-4)*a(n-6) = 0.
-/

namespace OMA.S_oeis_a086853

def successions {n : ℕ} (σ : Equiv.Perm (Fin n)) : ℕ :=
  ((Finset.univ : Finset (Fin (n - 1))).filter fun i =>
    let i0 : Fin n := ⟨i.val, by omega⟩
    let i1 : Fin n := ⟨i.val + 1, by omega⟩
    Int.natAbs (((σ i1).val : ℤ) - ((σ i0).val : ℤ)) = 1).card

def a (n : ℕ) : ℤ :=
  (((Finset.univ : Finset (Equiv.Perm (Fin n))).filter fun σ => successions σ = 2).card : ℤ)

theorem main :
    ∀ n : ℕ, 6 ≤ n →
      (-514 * (n : ℤ) + 2465) * a n +
      2 * (257 * (n : ℤ) ^ 2 - 955 * (n : ℤ) - 1085) * a (n - 1) +
      (-555 * (n : ℤ) ^ 2 + 2483 * (n : ℤ) - 1670) * a (n - 2) +
      16 * (-17 * (n : ℤ) ^ 2 + 73 * (n : ℤ) - 75) * a (n - 3) +
      (354 * (n : ℤ) ^ 2 + 528 * (n : ℤ) - 2299) * a (n - 4) +
      2 * (-121 * (n : ℤ) ^ 2 + 1045 * (n : ℤ) - 1401) * a (n - 5) +
      3 * (67 * (n : ℤ) - 115) * ((n : ℤ) - 4) * a (n - 6) = 0 := by
  sorry

end OMA.S_oeis_a086853
