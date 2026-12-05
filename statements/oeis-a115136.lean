import Mathlib

/-!
Wolfdieter Lang's triangle A113647 is indexed here by the distance j from
the last column and the zero-based column k. Thus the row is j+k.
Lang's main diagonal has generating series (2 C(2x)-1)/(1+x), with C the
Catalan series. Leftmost entries equal one; interior successive differences
are twice the entry immediately above. These are the defining data of A113647.
-/
namespace OMA.S_oeis_a115136
open PowerSeries Finset
noncomputable def cat : PowerSeries ℚ :=
  rescale (2:ℚ) (PowerSeries.map (Nat.castRingHom ℚ) catalanSeries)
noncomputable def diagonal : PowerSeries ℚ := (2*cat-1)*(1+X)⁻¹
noncomputable def t : ℕ → ℕ → ℚ
  | 0,k => coeff k diagonal
  | _j+1,0 => 1
  | j+1,k+1 => t (j+2) k + 2*t j (k+1)
termination_by j k => (k,j)
noncomputable def a (n : ℕ) := ∑ k ∈ range (n+1), t (n-k) k

def Statement : Prop := ∀ n : ℕ, 5 ≤ n →
  ((n:ℚ)+2)*a n+(-11*(n:ℚ)-4)*a (n-1)+(25*(n:ℚ)-42)*a (n-2)
  +5*(-(n:ℚ)+12)*a (n-3)+2*(-13*(n:ℚ)+20)*a (n-4)+8*(2*(n:ℚ)-7)*a (n-5)=0

theorem main : Statement := by sorry
end OMA.S_oeis_a115136
