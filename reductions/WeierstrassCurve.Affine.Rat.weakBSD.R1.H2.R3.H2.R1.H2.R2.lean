import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1
import Mathlib

/-!
# Restriction-Corestriction on Ш via Global Continuous Cohomology and Local Compatibility

Reduces `WeierstrassCurve.Affine.Rat.weakBSD.R1.H2.R3.H2.R1.H2` (existence of
`res : Ш(E/ℚ) →+ Ш(E/K)` and `cor : Ш(E/K) →+ Ш(E/ℚ)` with `cor ∘ res = [K : ℚ] • id`
for `[K : ℚ] ∈ {1, 3}`) to:
- `H1` (Global `H¹` restriction-corestriction and `res`-compatibility): existence of
  `resH` and `corH` on `continuousCohomology 1` satisfying `corH (resH x) = [K : ℚ] • x`
  and `resH (Ш(E/ℚ)) ⊆ Ш(E/K)`.
- `H2` (Local-global compatibility for corestriction): `corH (Ш(E/K)) ⊆ Ш(E/ℚ)`.

In `main`, we restrict `resH` and `corH` to the Tate-Shafarevich subgroups and verify
`cor (res x) = Module.finrank ℚ K • x` on subtypes.
-/

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2

open ContinuousCohomology

/-- Global `H¹` restriction-corestriction pair with `corH ∘ resH = [K : ℚ] • id` and
`resH` preserving locally trivial classes (`Ш`). -/
def H1 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic],
      ∃ (resH : continuousCohomology 1 E.galoisRepresentation →+
          continuousCohomology 1 (E.baseChange K).galoisRepresentation)
        (corH : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
          continuousCohomology 1 E.galoisRepresentation),
        (∀ x, corH (resH x) = Module.finrank ℚ K • x) ∧
        (∀ x ∈ E.tateShafarevich, resH x ∈ (E.baseChange K).tateShafarevich)

/-- Corestriction compatibility with local triviality: for any global `H¹` pair
`(resH, corH)` as in `H1`, `corH` maps `(E.baseChange K).tateShafarevich` into
`E.tateShafarevich`. -/
def H2 : Prop :=
  ∀ (K : IntermediateField ℚ (AlgebraicClosure ℚ)) [NumberField K],
    (Module.finrank ℚ K = 1 ∨ Module.finrank ℚ K = 3) →
    ∀ (E : WeierstrassCurve.Affine ℚ) [E.IsElliptic]
      (resH : continuousCohomology 1 E.galoisRepresentation →+
        continuousCohomology 1 (E.baseChange K).galoisRepresentation)
      (corH : continuousCohomology 1 (E.baseChange K).galoisRepresentation →+
        continuousCohomology 1 E.galoisRepresentation),
      (∀ x, corH (resH x) = Module.finrank ℚ K • x) →
      (∀ x ∈ E.tateShafarevich, resH x ∈ (E.baseChange K).tateShafarevich) →
      ∀ y ∈ (E.baseChange K).tateShafarevich, corH y ∈ E.tateShafarevich

theorem main :
    H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 K _ hdeg E hE
  obtain ⟨resH, corH, hcomp, hres_mem⟩ := h1 K hdeg E
  have hcor_mem : ∀ y ∈ (E.baseChange K).tateShafarevich, corH y ∈ E.tateShafarevich :=
    h2 K hdeg E resH corH hcomp hres_mem
  let res : E.tateShafarevich →+ (E.baseChange K).tateShafarevich :=
    { toFun := fun x ↦ ⟨resH x.1, hres_mem x.1 x.2⟩
      map_zero' := Subtype.ext (map_zero resH)
      map_add' := fun a b ↦ Subtype.ext (map_add resH a.1 b.1) }
  let cor : (E.baseChange K).tateShafarevich →+ E.tateShafarevich :=
    { toFun := fun y ↦ ⟨corH y.1, hcor_mem y.1 y.2⟩
      map_zero' := Subtype.ext (map_zero corH)
      map_add' := fun a b ↦ Subtype.ext (map_add corH a.1 b.1) }
  refine ⟨res, cor, fun x ↦ Subtype.ext ?_⟩
  exact hcomp x.1

end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R3_H2_R1_H2_R2
