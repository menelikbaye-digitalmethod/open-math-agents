import OMAStatements.S_mo_19726
import Mathlib

open OMA.S_mo_19726

private lemma iff_fin {R M : Type} [Ring R] [AddCommGroup M] [Module R M] :
    HomComparisonInjective R M ↔ Module.Finite R M := by
  classical
  refine ⟨fun hM => ?_, fun ⟨⟨s, hs⟩⟩ ι _ dir N _ _ tr _ comp i f pt => ?_⟩
  · let K (s : Finset M) := Submodule.span R (s : Set M)
    obtain ⟨s, _, hz⟩ := hM (Finset M) (fun s t => ⟨s ∪ t, Finset.subset_union_left, Finset.subset_union_right⟩)
      (fun s => M ⧸ K s) (fun s t h => Submodule.factor (Submodule.span_mono (show (s : Set M) ⊆ t from h)))
      (fun s x => by obtain ⟨y, rfl⟩ := (K s).mkQ_surjective x; rfl)
      (fun _ _ _ _ _ x => (Submodule.factor_comp_apply _ _ x).symm) ∅ (K ∅).mkQ fun x =>
        ⟨{x}, Finset.empty_subset _, by
          change (K {x}).mkQ x = 0
          exact LinearMap.mem_ker.1 (by rw [Submodule.ker_mkQ]; exact Submodule.subset_span (by simp))⟩
    change (K s).mkQ = 0 at hz
    exact ⟨⟨s, by simpa [Submodule.ker_mkQ] using LinearMap.ker_eq_top.2 hz⟩⟩
  · have fs (t : Finset M) : ∃ (j : ι) (h : i ≤ j), ∀ x ∈ t, tr i j h (f x) = 0 := by
      induction t using Finset.induction_on with
      | empty => exact ⟨i, le_rfl, by simp⟩
      | insert x t _ ih =>
        obtain ⟨j, hij, hj⟩ := ih; obtain ⟨k, hik, hk⟩ := pt x; obtain ⟨l, hjl, hkl⟩ := dir j k
        refine ⟨l, hij.trans hjl, fun y hy => ?_⟩
        rcases Finset.mem_insert.1 hy with rfl | hyt
        · rw [comp i k l hik hkl, hk, map_zero]
        · rw [comp i j l hij hjl, hj y hyt, map_zero]
    obtain ⟨j, hij, hj⟩ := fs s
    exact ⟨j, hij, LinearMap.ker_eq_top.1 (top_unique <| hs ▸ Submodule.span_le.2 hj)⟩

theorem OMA.solution : type_of% @OMA.S_mo_19726.main :=
  ⟨fun _ _ _ _ _ => iff_fin, fun R _ => by
    rw [isNoetherianRing_iff_ideal_fg]
    exact ⟨fun h I => Module.Finite.iff_fg.1 (iff_fin.1 (h I)),
      fun h I => iff_fin.2 (Module.Finite.iff_fg.2 (h I))⟩⟩
