import Mathlib
/-! # Tensor product of Brauer algebra modules
https://mathoverflow.net/questions/473827
The standard generators-and-relations presentation is used. The diagonal factors through the symmetric group quotient, and need not be counital.
-/
namespace OMA.S_mo_473827
open scoped TensorProduct
variable (R : Type*) [CommRing R] (n : ℕ)
abbrev F := FreeAlgebra R (Bool × Fin (n-1))
def s (i : Fin (n-1)) : F R n := FreeAlgebra.ι R (true,i)
def e (i : Fin (n-1)) : F R n := FreeAlgebra.ι R (false,i)
variable (d : R)
inductive Rel : F R n → F R n → Prop where
| inv i : Rel (s R n i * s R n i) 1
| sq i : Rel (e R n i * e R n i) (d • e R n i)
| se i : Rel (s R n i * e R n i) (e R n i)
| es i : Rel (e R n i * s R n i) (e R n i)
| far (a b : Bool) (i j : Fin (n-1)) (h : i.val+1 < j.val) : Rel (FreeAlgebra.ι R (a,i) * FreeAlgebra.ι R (b,j)) (FreeAlgebra.ι R (b,j) * FreeAlgebra.ι R (a,i))
| braid i j (h : Nat.dist i.val j.val = 1) : Rel (s R n i * s R n j * s R n i) (s R n j * s R n i * s R n j)
| sandwich i j (h : Nat.dist i.val j.val = 1) : Rel (e R n i * e R n j * e R n i) (e R n i)
| mix i j (h : Nat.dist i.val j.val = 1) : Rel (s R n i * e R n j * e R n i) (s R n j * e R n i)
| xim i j (h : Nat.dist i.val j.val = 1) : Rel (e R n i * e R n j * s R n i) (e R n i * s R n j)
abbrev B := RingQuot (Rel R n d)
abbrev q := RingQuot.mkAlgHom R (Rel R n d)
theorem main : ∃ Δ : B R n d →ₐ[R] (B R n d ⊗[R] B R n d),
 (∀ i, Δ (q R n d (s R n i)) = q R n d (s R n i) ⊗ₜ[R] q R n d (s R n i)) ∧
 (∀ i, Δ (q R n d (e R n i)) = 0) := by sorry
end OMA.S_mo_473827
