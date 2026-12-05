import Mathlib

namespace OMA.S_mo_441268

/-!
Source: https://mathoverflow.net/questions/441268

We encode a partial function by a function to Option, with none for an
undefined value. A same-constants differential extension is an injective
field map that commutes with differentiation and is surjective on constants.
-/

class Derivative (K : Type) [Field K] where
  apply : K → K
  map_add : ∀ a b, apply (a + b) = apply a + apply b
  leibniz : ∀ a b, apply (a * b) = a * apply b + b * apply a

abbrev Constants (K : Type) [Field K] [Derivative K] :=
  {x : K // Derivative.apply x = 0}

def Agree {C : Type} (f g : C → Option C) : Prop :=
  ∀ x a b, f x = some a → g x = some b → a = b

def FullyConcrete (K : Type) [Field K] [Derivative K] : Prop :=
  ∃ p : K → Constants K → Option (Constants K),
    (∀ c : Constants K, ∀ x, p c.val x = some c) ∧
    (∀ a b, Agree (p a) (p b) → a = b) ∧
    (∃ compose : K → K → K,
      (∀ a b, ∃! c, Agree (p c) (fun x => (p b x).bind (p a))) ∧
      (∀ a b, Agree (p (compose a b)) (fun x => (p b x).bind (p a))) ∧
      (∀ a b, Derivative.apply (compose a b) =
        compose (Derivative.apply a) b * Derivative.apply b)) ∧
    (∀ a b, Agree (p (a + b))
      (fun x => (p a x).bind (fun y => (p b x).map
        (fun z => ⟨y.val + z.val, by simp [Derivative.map_add, y.property, z.property]⟩)))) ∧
    (∀ a b, Agree (p (a * b))
      (fun x => (p a x).bind (fun y => (p b x).map
        (fun z => ⟨y.val * z.val, by simp [Derivative.leibniz, y.property, z.property]⟩))))

def Concrete (K : Type) [Field K] [Derivative K] : Prop :=
  ∃ (L : Type) (_ : Field L) (_ : Derivative L) (i : K →+* L),
    FullyConcrete L ∧
    (∀ x, Derivative.apply (i x) = i (Derivative.apply x)) ∧
    (∀ c : Constants L, ∃ b : Constants K, i b.val = c.val)

theorem main :
    ∀ (K : Type) (_ : Field K) (_ : Derivative K),
      Nonempty (K ≃ Constants K) → Concrete K := by
  sorry

end OMA.S_mo_441268
