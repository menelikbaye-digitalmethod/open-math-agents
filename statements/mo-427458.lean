import Mathlib

/-! # Dependence of completion on the base ring
Source: https://mathoverflow.net/questions/427458

A test of base-ring independence under restriction of scalars. Take the
Eilenberg–Mac Lane rings of `𝔽₂` and `B = 𝔽₂ × 𝔽₂`, with the diagonal
map, and take `I = M = B` with multiplication action (forget the unit on I).
All tensor products in this example are derived tensor products of free
modules, hence concentrated in degree zero. The first projection `B → 𝔽₂`
is a summand of the module `M`, and we test the tower on that summand.
Over `B` each iterated action on it is the identity. Over `𝔽₂`, in the
tensor basis of the two orthogonal idempotents of `B`, its domain has
basis the binary words of length n. The transition keeps the coefficients
of words ending in 0, and the map into the degree-zero module takes the
coefficient of the all-zero word. The cofiber has degree-one homotopy
these kernels, and degree-zero homotopy the cokernels (zero). Its limit
has degree-one homotopy the inverse limit of the kernels.
-/

namespace OMA.S_mo_427458

abbrev Word (n : ℕ) := Fin n → Fin 2
abbrev Coeff (n : ℕ) := Word n → ZMod 2

def transition (n : ℕ) (v : Coeff (n+1)) : Coeff n :=
  fun w => v (Fin.snoc w 0)

def action (n : ℕ) (v : Coeff n) : ZMod 2 := v (fun _ => 0)

def smallCompletion := {v : (n : ℕ) → Coeff n //
  (∀ n, action n (v n) = 0) ∧ (∀ n, transition n (v (n+1)) = v n)}

def largeCompletion := {v : ℕ → ZMod 2 //
  (∀ n, v n = 0) ∧ (∀ n, v (n+1) = v n)}

/-- Even the first homotopy groups of the underlying spaces need not agree. -/
theorem main : IsEmpty (smallCompletion ≃ largeCompletion) := by sorry

end OMA.S_mo_427458
