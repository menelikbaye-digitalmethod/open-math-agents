import Mathlib

/-! # Anything similar to cone product formula (for convex polytopes)?
Source: https://mathoverflow.net/questions/346306

An analogous family in sequence algebras is given by affine shifts of the partial-sum (Rota–Baxter) operator. The two correction coefficients here are scalars; they need not be the simplex coefficients of the polytope ring. -/
namespace OMA.S_mo_346306

def C {R : Type*} [CommRing R] (a : R) (f : ℕ → R) (n : ℕ) : R :=
  ∑ i ∈ Finset.range n, f i + a * f n

theorem main : ∀ (R : Type*) [CommRing R] (a : R) (f g : ℕ → R) (n : ℕ),
  C a f n * C a g n = C a (fun i => f i * C a g i + C a f i * g i - (2*a-1)*f i*g i) n + (a^2-a)*f n*g n := by sorry

end OMA.S_mo_346306
