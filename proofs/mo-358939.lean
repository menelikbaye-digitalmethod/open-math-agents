import OMAStatements.S_mo_358939
import Mathlib

open Filter Topology
open OMA.S_mo_358939

private def liftPerm (p : Equiv.Perm ℕ) : Symp where
  map := Homeomorph.prodCongr p.toHomeomorphOfDiscrete (Homeomorph.refl Plane)
  smooth := fun _ => contDiff_id
  smooth_inv := fun _ => contDiff_id
  preserve := by intro n x u v; change area (fderiv ℝ id x u) (fderiv ℝ id x v) = _; simp

private def e : Symp := liftPerm (Equiv.refl ℕ)
private def swaps (k : ℕ) : Symp := liftPerm (Equiv.swap k (k+1))

private theorem seq_lim : Tendsto swaps atTop (𝓝 e) := by
  rw [nhds_induced, tendsto_comap_iff, tendsto_pi_nhds]
  intro n
  apply Tendsto.congr' _ tendsto_const_nhds
  filter_upwards [eventually_gt_atTop n] with k hk
  have a : Equiv.swap k (k+1) n = n := Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  apply Prod.ext
  · apply ContinuousMap.ext
    intro x
    change (n, x) = (Equiv.swap k (k+1) n, x)
    rw [a]
  · rfl

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_358939.main) := by
  intro h
  obtain ⟨V, hV, _, H, h0, c, h1⟩ := h e Set.univ Filter.univ_mem
  have ev : ∀ᶠ k in atTop, swaps k ∈ V := seq_lim hV
  obtain ⟨k, hk⟩ := ev.exists
  have he : e ∈ V := mem_of_mem_nhds hV
  let f : Symp → ℕ := fun s => (s.map (k, 0)).1
  have hj : Continuous jet := continuous_induced_dom
  have hjk : Continuous (fun s : Symp => (jet s k).1) :=
    continuous_fst.comp ((continuous_apply k).comp hj)
  have hf : Continuous f := continuous_fst.comp (hjk.eval_const (0 : Plane))
  have same (x : V) : f x = f c := by
    have hh : Continuous (fun t : unitInterval => f (H (t,x) : Symp)) :=
      hf.comp (continuous_subtype_val.comp (H.continuous.comp (continuous_id.prodMk continuous_const)))
    have hconst := isPreconnected_univ.image _ hh.continuousOn
    have hz : f (H (0,x) : Symp) ∈ (fun t : unitInterval => f (H (t,x) : Symp)) '' Set.univ := ⟨0, trivial, rfl⟩
    have ho : f (H (1,x) : Symp) ∈ (fun t : unitInterval => f (H (t,x) : Symp)) '' Set.univ := ⟨1, trivial, rfl⟩
    have eq := hconst.subsingleton hz ho
    simpa [h0, h1] using eq
  have bad := (same ⟨e, he⟩).trans (same ⟨swaps k, hk⟩).symm
  change k = Equiv.swap k (k+1) k at bad
  simp at bad
