import Mathlib

/-! Source: https://mathoverflow.net/questions/420637 -/

namespace OMA.S_mo_420637

abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

def orbit (v : Mat) : Set Mat :=
  Set.range fun g : GL (Fin 2) ℂ => (g : Mat) * v

def zariskiClosure (S : Set Mat) : Set Mat :=
  {v | ∀ f : MvPolynomial (Fin 2 × Fin 2) ℂ,
    (∀ w ∈ S, MvPolynomial.eval (fun ij => w ij.1 ij.2) f = 0) →
    MvPolynomial.eval (fun ij => v ij.1 ij.2) f = 0}

/-- For the reductive group GL₂ acting on two copies of its standard
representation, the closure of the identity matrix orbit contains zero
and contains infinitely many distinct orbits. -/
theorem main : (0 : Mat) ∈ zariskiClosure (orbit 1) ∧
    ∃ v : ℂ → Mat, (∀ t, v t ∈ zariskiClosure (orbit 1)) ∧
      ∀ s t, v t ∈ orbit (v s) → s = t := by sorry

end OMA.S_mo_420637
