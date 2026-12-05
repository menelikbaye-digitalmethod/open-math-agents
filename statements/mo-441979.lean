import Mathlib

/-! # Is there an ordered algebra analogue of the HSP theorem?
https://mathoverflow.net/questions/441979 -/
namespace OMA.S_mo_441979
universe u v
structure ChainAlgebra {Sig : Type u} (ar : Sig → ℕ) where
  Carrier : Type v
  inhabited : Nonempty Carrier
  order : LinearOrder Carrier
  op : (f : Sig) → (Fin (ar f) → Carrier) → Carrier
instance {Sig : Type u} {ar : Sig → ℕ} (A : ChainAlgebra ar) : LinearOrder A.Carrier := A.order
inductive Term {Sig : Type u} (ar : Sig → ℕ) (X : Type v) where
  | var : X → Term ar X
  | app (f : Sig) : (Fin (ar f) → Term ar X) → Term ar X
  | meet : Term ar X → Term ar X → Term ar X
  | join : Term ar X → Term ar X → Term ar X
variable {Sig : Type u} {ar : Sig → ℕ}
def eval {X : Type v} (A : ChainAlgebra.{u,v} ar) (ρ : X → A.Carrier) : Term ar X → A.Carrier
  | .var x => ρ x
  | .app f t => A.op f (fun i => eval A ρ (t i))
  | .meet s t => min (eval A ρ s) (eval A ρ t)
  | .join s t => max (eval A ρ s) (eval A ρ t)
def Models (A : ChainAlgebra.{u,v} ar) (inequality : Bool) {X : Type v} (s t : Term ar X) : Prop :=
  ∀ ρ : X → A.Carrier, if inequality then eval A ρ s ≤ eval A ρ t else eval A ρ s = eval A ρ t
/-- Homomorphic image of a subalgebra of a product in the signature expanded by min and max.
Surjectivity onto the nonempty target forces the subalgebra to be nonempty. -/
def ProductImage (K : Set (ChainAlgebra.{u,v} ar)) (A : ChainAlgebra.{u,v} ar) : Prop :=
  ∃ (I : Type (max u (v+1))) (B : I → ChainAlgebra.{u,v} ar),
    (∀ i, B i ∈ K) ∧
    ∃ S : Set (∀ i, (B i).Carrier),
      ∃ (hop : ∀ (f : Sig) (x : Fin (ar f) → S), (fun i => (B i).op f (fun j => (x j).val i)) ∈ S)
        (hmin : ∀ x y : S, (fun i => min (x.val i) (y.val i)) ∈ S)
        (hmax : ∀ x y : S, (fun i => max (x.val i) (y.val i)) ∈ S)
        (h : S → A.Carrier),
        Function.Surjective h ∧
        (∀ f x, h ⟨_, hop f x⟩ = A.op f (fun j => h (x j))) ∧
        (∀ x y, h ⟨_, hmin x y⟩ = min (h x) (h y)) ∧
        (∀ x y, h ⟨_, hmax x y⟩ = max (h x) (h y))
theorem main : ∀ {Sig : Type u} (ar : Sig → ℕ)
    (K : Set (ChainAlgebra.{u,v} ar)) (A : ChainAlgebra.{u,v} ar),
    (∀ (X : Type v) (b : Bool) (s t : Term ar X),
      (∀ B ∈ K, Models B b s t) → Models A b s t) ↔ ProductImage K A := by
  sorry
end OMA.S_mo_441979
