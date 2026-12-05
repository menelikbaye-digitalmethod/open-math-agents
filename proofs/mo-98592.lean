import OMAStatements.S_mo_98592
import Mathlib
open OMA.S_mo_98592 Topology
 theorem OMA.solution : type_of% @OMA.S_mo_98592.main := by
  classical
  let z : P := ((0 : ℂ) : P)
  let o : P := ((1 : ℂ) : P)
  have hzo : z ≠ o := by simpa [z,o] using (zero_ne_one : (0:ℂ) ≠ 1)
  let A : Set Y := {y | y.val.2 = z}
  have hc : Continuous (fun y : Y => y.val.2) := continuous_snd.comp continuous_subtype_val
  have ha : IsClosed A := isClosed_singleton.preimage hc
  have he : Aᶜ = {y : Y | y.val.2 = o} := by
    ext y
    change (¬ y.val.2 = z) ↔ y.val.2 = o
    exact ⟨fun h => y.property.resolve_left h, fun h e => hzo (e.symm.trans h)⟩
  have hao : IsOpen A := isClosed_compl_iff.mp (he ▸ isClosed_singleton.preimage hc)
  have hg : Continuous (fun y : Y => if y ∈ A then (0 : ℤ) else 1) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    by_cases hy : y ∈ A
    · apply (show ContinuousAt (fun _ : Y => (0 : ℤ)) y from continuousAt_const).congr
      filter_upwards [hao.mem_nhds hy] with t ht
      simp [ht]
    · apply (show ContinuousAt (fun _ : Y => (1 : ℤ)) y from continuousAt_const).congr
      filter_upwards [ha.isOpen_compl.mem_nhds hy] with t ht
      have ht' : t ∉ A := ht
      simp [ht']
  let g : C(Y, ℤ) := ⟨_, hg⟩
  intro hs
  obtain ⟨f,h⟩ := hs g
  let u : Y := ⟨(z,z), Or.inl rfl⟩
  let v : Y := ⟨(z,o), Or.inr rfl⟩
  have hu := DFunLike.congr_fun h u
  have hv := DFunLike.congr_fun h v
  have eq : f u.val = f v.val := IsPreconnected.constant isPreconnected_univ f.continuous.continuousOn (Set.mem_univ _) (Set.mem_univ _)
  change f u.val = g u at hu
  change f v.val = g v at hv
  rw [hu,hv] at eq
  simpa [g,A,u,v,hzo.symm] using eq
