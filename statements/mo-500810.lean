import Mathlib

/-!
# Find a ring R such that Spec R is homeomorphic to Spa(Z,Z)

Source: https://mathoverflow.net/questions/500810 (wxhan, 24 September 2025)
Credit: @sobrien032

Question (MathOverflow 500810). “In Example 2.3.6 they listed points in Spa($\mathbb{Z}$,$\mathbb{Z}$), so I'm wondering whether it is known which ring R would give $\mathrm{Spec}(R) \cong \mathrm{Spa}(\mathbb{Z},\mathbb{Z})$.”

`main` states that a commutative ring with this homeomorphism exists. A witness gives
the ring requested in the title.

Conventions:
* The Huber pair is the discrete integer ring with the whole ring as its plus part.
  All valuations on a discrete ring satisfy the continuity condition. Mathlib's
  `ValuativeRel ℤ` represents valuations up to equivalence by their comparisons
  on integers. The plus part imposes the bound `v(n) ≤ 1` for every integer.
  Valuations with nonzero support are included.
* A rational open with denominator `g` and a finite set of numerators `fs`
  requires `v(g) ≠ 0` and `v(f) ≤ v(g)` for every `f ∈ fs`. The open-ideal
  condition on the denominator and numerators is automatic for the discrete
  topology. These opens generate the topology of the adic spectrum.
* `PrimeSpectrum` carries Mathlib's Zariski topology. The title specifies a
  homeomorphism of spaces. The question asks for one ring, with no uniqueness
  or extra conditions on that ring.
* The wording “whether it is known” concerns the status of the literature.
  The mathematical statement asks for the ring and homeomorphism.
-/

namespace OMA.S_mo_500810

abbrev SpaZ := {v : ValuativeRel ℤ // ∀ n : ℤ, v.vle n 1}

def rational (g : ℤ) (fs : Finset ℤ) : Set SpaZ :=
  {v | ¬ v.1.vle g 0 ∧ ∀ f ∈ fs, v.1.vle f g}

abbrev spaTopology : TopologicalSpace SpaZ :=
  TopologicalSpace.generateFrom {U | ∃ (g : ℤ) (fs : Finset ℤ), U = rational g fs}

/-- A commutative ring whose Zariski spectrum is the specified adic spectrum exists. -/
theorem main :
    ∃ (R : Type) (hR : CommRing R),
      letI := hR
      letI := spaTopology
      Nonempty (PrimeSpectrum R ≃ₜ SpaZ) := by
  sorry

end OMA.S_mo_500810
