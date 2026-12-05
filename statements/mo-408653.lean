import Mathlib
/-!
# Integral unitriangular elimination in Macdonald's Hall generator proof
Source: https://mathoverflow.net/questions/408653
Credit: @RGerhardt-Pressmind.

Enumerate the partitions by increasing size and, in each finite degree,
a linear extension with smaller dominance indices first. b_i are Hall basis
classes, w_i are products of column classes g_j; the Hall flag count gives
a diagonal 1 and lower terms with integral coefficients. The theorem proves
that these data generate the full integral algebra, also for infinitely many
degrees. It does not assume any invertibility of off-diagonal coefficients.
-/
namespace OMA.S_mo_408653
open Finset
theorem main : ∀ {A : Type} [CommRing A] [Algebra ℤ A]
    (b g w : ℕ → A) (c : ℕ → ℕ → ℤ),
    Algebra.adjoin ℤ (Set.range b) = ⊤ →
    (∀ n, w n ∈ Algebra.adjoin ℤ (Set.range g)) →
    (∀ n, w n = b n + ∑ j ∈ range n, (algebraMap ℤ A (c n j)) * b j) →
    (∀ n, b n ∈ Algebra.adjoin ℤ (Set.range g)) ∧
      Algebra.adjoin ℤ (Set.range g) = ⊤ := by
  sorry
end OMA.S_mo_408653
