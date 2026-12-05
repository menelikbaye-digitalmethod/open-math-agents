import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.CharP.Defs
import Mathlib.RingTheory.Nilpotent.Defs
import Mathlib.Algebra.Module.LinearMap.End

namespace OMA.S_arxiv_2112_10140

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

def step (A : Module.End k V) (α : k) (n : ℕ) : Module.End k V :=
  ((n : k) * α) • LinearMap.id - A

def transition (A : Module.End k V) (α : k) : ℕ → Module.End k V
  | 0 => 1
  | n + 1 => step A α n * transition A α n

def eventuallyZero (a : ℕ → V) : Prop :=
  ∃ N, ∀ n ≥ N, a n = 0

/-- Lemma 5.4 in divided-power coordinates over the residue field.
The inhomogeneous coefficient is normalized by the unit λ′. -/
theorem main : ∀ {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (p : ℕ) [CharP k p], 0 < p →
    ∀ (A : Module.End k V) (α : k), IsNilpotent (transition A α p) →
    ∀ b : ℕ → V, eventuallyZero b →
    ∀ v : V, ∃! a : ℕ → V,
      eventuallyZero a ∧ a 0 = v ∧ ∀ n, a (n + 1) = step A α n (a n) + b n := by
  sorry

end OMA.S_arxiv_2112_10140
