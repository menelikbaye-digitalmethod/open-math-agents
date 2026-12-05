import Mathlib

/-!
# Growth of the free implicative semilattice

Source: https://oeis.org/A393669.
Terms use meet and relative pseudocomplementation, with the top element
included for the empty alphabet. We quotient by agreement of all
evaluations. Heyting algebras suffice for testing agreement, since any
implicative semilattice embeds in the Heyting algebra of its downsets
by sending elements to their principal downsets.
-/

namespace OMA.S_oeis_a393669

open Filter
open scoped Heyting

inductive Term (n : ℕ) where
  | generator : Fin n → Term n
  | top : Term n
  | meet : Term n → Term n → Term n
  | implies : Term n → Term n → Term n

def evaluate {n : ℕ} {H : Type} [HeytingAlgebra H] (v : Fin n → H) : Term n → H
  | .generator i => v i
  | .top => ⊤
  | .meet s t => evaluate v s ⊓ evaluate v t
  | .implies s t => evaluate v s ⇨ evaluate v t

def termSetoid (n : ℕ) : Setoid (Term n) where
  r s t := ∀ (H : Type) [HeytingAlgebra H] (v : Fin n → H), evaluate v s = evaluate v t
  iseqv := ⟨fun _ _ _ _ => rfl, fun h H _ v => (h H v).symm,
    fun h₁ h₂ H _ v => (h₁ H v).trans (h₂ H v)⟩

noncomputable def count (n : ℕ) : ℕ :=
  Nat.card (Quotient (termSetoid n))

theorem main :
    Tendsto (fun n : ℕ => Real.log (count (n + 1) : ℝ) / (count n : ℝ)) atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a393669
