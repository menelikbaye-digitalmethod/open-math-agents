import OMAStatements.S_mo_420726
import Mathlib

open OMA.S_mo_420726 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_420726.main := by
  intro J hJ hn hc hs g hg havoid
  let G : C(ℂ, B) := ⟨fun z => ⟨g z, havoid z⟩, hg.continuous.subtype_mk _⟩
  obtain ⟨e, he⟩ := hs (G 0)
  obtain ⟨H, ⟨_, hcomp⟩, _⟩ := hc.existsUnique_continuousMap_lifts G 0 e he
  let h : ℂ → ℂ := fun z => (H z).val
  have hcont : Continuous h := continuous_subtype_val.comp H.continuous
  have eqn (z : ℂ) : J (h z) = g z := congrArg (fun x : B => x.val) (congrFun hcomp z)
  refine ⟨h, ?_, fun z => ⟨(H z).property.1, eqn z⟩⟩
  intro z
  have hop : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have hd := (hJ.analyticAt (hop.mem_nhds (show 0 < (h z).im from (H z).property.1))).hasStrictDerivAt
  have nz : deriv J (h z) ≠ 0 := hn (H z)
  have hi := (hd.to_localInverse nz).hasDerivAt.differentiableAt
  rw [eqn z] at hi
  apply (hi.comp z (hg z)).congr_of_eventuallyEq
  filter_upwards [hcont.continuousAt.tendsto.eventually (hd.eventually_left_inverse nz)] with w hw
  simpa only [Function.comp_apply, ← eqn] using hw.symm
