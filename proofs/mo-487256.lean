import OMAStatements.S_mo_487256
import Mathlib
open scoped Manifold ContDiff Topology
open OMA.S_mo_487256
theorem OMA.solution : type_of% @OMA.S_mo_487256.main := by
  intro E F _ _ _ _ H J _ _ I L P K _ _ _ _ _ _ π r D B hr hsur hπ hD hmap hinj k
  obtain ⟨p, rfl⟩ := hsur k
  obtain ⟨u,f,hu,h0,hf,hs,hd⟩ := hD p
  refine ⟨u, π ∘ f, hu, h0, by simp [hf], hπ.comp_contMDiffOn hs, ?_⟩
  intro t ht
  have hft := (hs.contMDiffAt (hu.mem_nhds ht)).mdifferentiableAt (by simp)
  rw [mfderiv_comp t (hπ.contMDiffAt.mdifferentiableAt (by simp)) hft]
  obtain ⟨hi,hrange⟩ := hd t ht
  constructor
  · intro a b hab
    apply hi
    apply hinj (f t) _ _ hab
    · rw [← hrange]; exact ⟨a,rfl⟩
    · rw [← hrange]; exact ⟨b,rfl⟩
  · change LinearMap.range ((mfderiv I L π (f t)).toLinearMap.comp _) = B (π (f t))
    rw [LinearMap.range_comp, hrange, hmap]
