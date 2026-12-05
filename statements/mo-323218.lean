import Mathlib
/-! # Subalgebras and ideals of algebra of Vassiliev invariants
https://mathoverflow.net/questions/323218

K is the connected-sum monoid; S n denotes singular knots with n ordered
marked double points. Attachment is connected sum away from the marked
balls. Its compatibility with resolution is recorded explicitly below.
-/
noncomputable section
namespace OMA.S_mo_323218
structure Skein (K : Type*) [CommMonoid K] where
  S : ℕ → Type
  ordinary : S 0 → K
  pos : ∀ {n}, S (n+1) → S n
  neg : ∀ {n}, S (n+1) → S n
  attach : ∀ {n}, K → S n → S n
  base : ∀ k s, ordinary (attach k s) = k * ordinary s
  plus : ∀ {n} k (s : S (n+1)), pos (attach k s) = attach k (pos s)
  minus : ∀ {n} k (s : S (n+1)), neg (attach k s) = attach k (neg s)
variable {K : Type*} [CommMonoid K]
def value (D : Skein K) : (n : ℕ) → D.S n → MonoidAlgebra ℤ K
  | 0,s => MonoidAlgebra.single (D.ordinary s) 1
  | n+1,s => value D n (D.pos s) - value D n (D.neg s)
def layer (D : Skein K) (n : ℕ) := Submodule.span ℤ (Set.range (value D n))
/-- Subalgebra means not necessarily unital; the second law is the ideal property. -/
theorem main : ∀ (D : Skein K) (n : ℕ), (∀ x ∈ layer D n, ∀ y ∈ layer D n, x*y ∈ layer D n) ∧ (∀ (a : MonoidAlgebra ℤ K) x, x ∈ layer D n → a*x ∈ layer D n) := by sorry
end OMA.S_mo_323218
