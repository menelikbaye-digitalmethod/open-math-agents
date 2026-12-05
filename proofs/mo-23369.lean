import OMAStatements.S_mo_23369
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_23369.main := by
  intro X Y _ _ q hc hs ho I
  have hq : IsOpenQuotientMap q := ⟨hs, hc, ho⟩
  have hcont : Continuous (fun x : I → X => q ∘ x) := continuous_pi fun i => hc.comp (continuous_apply i)
  have hsurj : Function.Surjective (fun x : I → X => q ∘ x) := fun y =>
    ⟨fun i => (hs (y i)).choose, funext fun i => (hs (y i)).choose_spec⟩
  have hopen : IsOpenMap (fun x : I → X => q ∘ x) := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    have h1 : (fun x : I → X => q ∘ x) = Pi.map (fun _ : I => q) := rfl
    rw [h1, nhds_pi, nhds_pi, map_piMap_pi (Eventually.of_forall fun _ => hs)]
    exact le_of_eq (by congr 1; funext i; exact (hq.map_nhds_eq (x i)).symm)
  exact (IsOpenQuotientMap.isQuotientMap ⟨hsurj, hcont, hopen⟩)
