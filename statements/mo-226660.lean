import Mathlib

/-!
# Is $k(\!(x,y)\!)$ a topological field?

Source: https://mathoverflow.net/questions/226660
Credit: @alecsadl3r-eng

The question, as displayed in the source: let `(R, m)` be a Noetherian local domain with
fraction field `K`; the `m`-adic topology makes `R` a topological ring. Is there a field topology
on `K` inducing the `m`-adic topology on `R`? (For a discrete valuation ring the valuation
topology on `K` does this; the title asks about `R = k[[x, y]]`, `K = k((x, y))`.)

Formalization notes:
* `main` states the displayed question for every Noetherian local domain `R : Type`:
  there is a topology on `K = FractionRing R` that makes `K` a topological field
  (`IsTopologicalDivisionRing`: addition, negation and multiplication are continuous, and
  inversion is continuous at every nonzero point) and whose subspace topology on `R`, pulled back
  along the embedding `algebraMap R K`, is the `m`-adic topology
  `(IsLocalRing.maximalIdeal R).adicTopology`.
* No separation axiom is imposed on the topology of `K`, as in the source. (The `m`-adic topology
  of a Noetherian local ring is Hausdorff by the Krull intersection theorem, so the indiscrete
  topology on `K` never qualifies. When `R` is a field, `m = 0`, the `m`-adic topology is discrete,
  and the discrete topology on `K` qualifies.)
* The source also asks whether one specific ring topology on `K` (the colimit topology on
  `K = ⋃ f⁻¹R`) is a field topology; that second question is answered negatively for
  `R = k[[x, y]]` in the comments of the source and is not stated here.
-/

namespace OMA.S_mo_226660

/-- For every Noetherian local domain `R`, some field topology on its fraction field induces the
`m`-adic topology on `R`. -/
theorem main : ∀ (R : Type) [CommRing R] [IsDomain R] [IsNoetherianRing R] [IsLocalRing R],
    ∃ t : TopologicalSpace (FractionRing R),
      @IsTopologicalDivisionRing (FractionRing R) _ t ∧
        TopologicalSpace.induced (algebraMap R (FractionRing R)) t =
          (IsLocalRing.maximalIdeal R).adicTopology := by
  sorry

end OMA.S_mo_226660
