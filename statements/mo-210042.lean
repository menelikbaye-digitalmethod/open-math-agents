import Mathlib

/-!
# Surjectivity locus of a morphism of families of sheaves

Source: https://mathoverflow.net/questions/210042
Credit: @marcusbuffett
-/

open Polynomial Set

namespace OMA.S_mo_210042

/-- On the product of the affine x-line with the affine t-line, multiplication
by tx − 1 is a map between two trivial line bundles, hence between coherent
sheaves flat over the t-line. Its fiber over a prime p is multiplication
by the polynomial displayed below, obtained by sending t to the residue
field of p. The surjectivity locus is precisely the nonempty closed point
t = 0, which is not open. -/
theorem main :
    ∀ (k : Type*) [Field k],
      let t : k[X] := X
      let locus : Set (PrimeSpectrum k[X]) :=
        {p | Function.Surjective
          (fun f : p.asIdeal.ResidueField[X] =>
            (C (algebraMap k[X] p.asIdeal.ResidueField t) * X - 1) * f)}
      locus = {p | t ∈ p.asIdeal} ∧ locus.Nonempty ∧ ¬ IsOpen locus := by
  sorry

end OMA.S_mo_210042
