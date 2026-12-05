import OMAStatements.S_mo_476604

namespace OMA.P_mo_476604

open OMA.S_mo_476604

theorem main :
    ¬ ∀ (U I J : Type) [TopologicalSpace U] [TopologicalSpace I] [TopologicalSpace J]
      [DiscreteTopology I] [DiscreteTopology J] (f : U × I → U × J),
      Continuous f → (∀ p, (f p).1 = p.1) → IsCoveringMap f := by
  intro h
  let f : (ℕ → Bool) × ℕ → (ℕ → Bool) × Bool := fun p => (p.1, p.1 p.2)
  have hc : Continuous f := continuous_prod_of_discrete_right.mpr fun i =>
    continuous_id.prodMk (continuous_apply i)
  let zeroSeq : ℕ → Bool := fun _ => false
  let spike (n i : ℕ) := decide (i = n)
  have hlim : Filter.Tendsto spike Filter.atTop (nhds zeroSeq) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x := false))
    filter_upwards [Filter.eventually_gt_atTop i] with n hn
    simp [spike, ne_of_lt hn]
  have hpair : Filter.Tendsto (fun n => (spike n, true)) Filter.atTop
      (nhds (zeroSeq, true)) := hlim.prodMk_nhds tendsto_const_nhds
  obtain ⟨_, V, hbV, hV, _, H, _⟩ := h _ _ _ f hc (fun _ => rfl) (zeroSeq, true)
  have hev : ∀ᶠ n in Filter.atTop, (spike n, true) ∈ V := hpair (hV.mem_nhds hbV)
  obtain ⟨n, hn⟩ := hev.exists
  have hmem : f (spike n, n) ∈ V := by simpa [f, spike] using hn
  obtain ⟨⟨u,i⟩, he⟩ := (H ⟨(spike n,n), hmem⟩).2
  change (u, u i) = (zeroSeq, true) at he
  have hu := congrArg Prod.fst he
  have hi := congrArg Prod.snd he
  change u = zeroSeq at hu
  change u i = true at hi
  simp [hu, zeroSeq] at hi

end OMA.P_mo_476604

theorem OMA.solution : type_of% @OMA.S_mo_476604.main := OMA.P_mo_476604.main
