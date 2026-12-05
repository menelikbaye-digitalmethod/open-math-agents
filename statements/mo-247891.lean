import Mathlib
/-! # The category of sets and stateful functions
Source: https://mathoverflow.net/questions/247891
Natural transformations of word presheaves are exactly causal stream maps.
Naturality is expressed explicitly as commutation with every initial-word restriction.
-/
namespace OMA.S_mo_247891
abbrev Word (X : Type) (n : ℕ) := Fin n → X
def restrict {X : Type} {m n : ℕ} (h : m ≤ n) (w : Word X n) : Word X m :=
  fun i => w ⟨i.val, lt_of_lt_of_le i.isLt h⟩
def Natural (X Y : Type) := {f : ∀ n, Word X n → Word Y n //
  ∀ m n (h : m ≤ n) w, f m (restrict h w) = restrict h (f n w)}
def Causal (X Y : Type) := {f : (ℕ → X) → (ℕ → Y) //
  ∀ n s t, (∀ i, i < n → s i = t i) → ∀ i, i < n → f s i = f t i}
theorem main : ∀ X Y : Type, Nonempty (Natural X Y ≃ Causal X Y) := by sorry
end OMA.S_mo_247891
