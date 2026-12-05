import Mathlib

/-!
# Does the tropical semiring admit a universal property?

Source: https://mathoverflow.net/questions/403809
Credit: @marcusbuffett

For the versions with positive infinity we use min-plus, so infinity is
the additive identity. Negating the ordered additive monoid identifies
this with max-plus on its reflected copy with negative infinity.
The ordered additive monoid below specializes to the naturals and reals.
-/

namespace OMA.S_mo_403809

open Tropical Filter Topology

/-- A multiplicative image of the finite elements that respects their order
under the idempotent addition on its image. -/
def Admissible {A S : Type*} [LinearOrder A] [AddMonoid A] [Semiring S]
    (f : A → S) : Prop :=
  f 0 = 1 ∧ (∀ a b, f (a + b) = f a * f b) ∧
    ∀ a b, a ≤ b → f a + f b = f a

theorem main :
    ∀ {A S : Type*} [LinearOrder A] [AddCancelCommMonoid A] [IsOrderedAddMonoid A]
      [TopologicalSpace A] [OrderTopology A] [NoMaxOrder A]
      [Semiring S] [TopologicalSpace S] (f : A → S),
      (Admissible f ↔
        ∃! F : Tropical (WithTop A) →+* S, ∀ a : A, F (trop (a : WithTop A)) = f a) ∧
      (Admissible f ∧ Continuous f ∧ Tendsto f atTop (𝓝 0) ↔
        ∃! F : Tropical (WithTop A) →+* S,
          (∀ a : A, F (trop (a : WithTop A)) = f a) ∧
            Continuous (fun x : WithTop A => F (trop x))) := by
  sorry

end OMA.S_mo_403809
