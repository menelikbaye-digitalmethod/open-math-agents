import Mathlib
/-! # Finding the (1,1) component of the superconnection exponential
https://mathoverflow.net/questions/417881

Pointwise computation in the associative algebra of endomorphism-valued forms
(with its signed product). Use four degree slots for bidegrees 00,10,01,11;
terms outside this rectangle cannot contribute. The inputs a,b,c,d are
respectively -V², the two components of -[∇,V], and -∇².
-/
namespace OMA.S_mo_417881
structure Slots (R : Type*) where
  z : R
  p : R
  q : R
  t : R

def mul {R : Type*} [Ring R] (x y : Slots R) : Slots R :=
  ⟨x.z*y.z, x.z*y.p+x.p*y.z, x.z*y.q+x.q*y.z,
   x.z*y.t+x.p*y.q+x.q*y.p+x.t*y.z⟩

def power {R : Type*} [Ring R] (x : Slots R) : ℕ → Slots R
  | 0 => ⟨1,0,0,0⟩
  | n+1 => mul (power x n) x

/-- Sum over the position of one insertion among n factors. -/
def oneIns {R : Type*} [Ring R] (a b : R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, a^i*b*a^(n-1-i)

/-- Sum over two strictly ordered insertion positions. -/
def twoIns {R : Type*} [Ring R] (a b c : R) (n : ℕ) : R :=
  ∑ j ∈ Finset.range n, oneIns a b j*c*a^(n-1-j)

/-- The (1,1) projection of the exponential series, as an explicit ordered
insertion series. No commutations of form factors are made. -/
theorem main : ∀ {R : Type*} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (a b c d : R),
    (∑' n : ℕ, ((n.factorial : ℝ)⁻¹) • (power ⟨a,b,c,d⟩ n).t) =
    ∑' n : ℕ, ((n.factorial : ℝ)⁻¹) •
      (oneIns a d n + twoIns a b c n + twoIns a c b n) := by sorry
end OMA.S_mo_417881
