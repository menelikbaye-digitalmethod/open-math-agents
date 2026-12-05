import OMAStatements.S_mo_492250
import Mathlib

open OMA.S_mo_492250

theorem OMA.solution : type_of% @OMA.S_mo_492250.main := by
  classical
  intro X A _ R hnoeth hsc a
  have hTh : ∀ S : Set (Set X), (∀ s ∈ S, Thomason s) → Thomason (⋃₀ S) := by
    intro S hS x hx
    obtain ⟨s, hs, hxs⟩ := Set.mem_sUnion.mp hx
    obtain ⟨c, hcl, hco, hxc, hcs⟩ := hS s hs x hxs
    exact ⟨c, hcl, hco, hxc, fun y hy => Set.mem_sUnion.mpr ⟨s, hs, hcs hy⟩⟩
  have hUnion : ∀ u v : Set X, Thomason u → Thomason v → Thomason (u ∪ v) := by
    intro u v hu hv y hy
    rcases hy with hy | hy
    · obtain ⟨c, hc, hk, hyc, hcu⟩ := hu y hy
      exact ⟨c, hc, hk, hyc, hcu.trans Set.subset_union_left⟩
    · obtain ⟨c, hc, hk, hyc, hcv⟩ := hv y hy
      exact ⟨c, hc, hk, hyc, hcv.trans Set.subset_union_right⟩
  have hInter : ∀ u v : Set X, Thomason u → Thomason v → Thomason (u ∩ v) := by
    intro u v hu hv y hy
    obtain ⟨c, hc, hk, hyc, hcu⟩ := hu y hy.1
    obtain ⟨d, hd, hkd, hyd, hdv⟩ := hv y hy.2
    refine ⟨c ∩ d, hc.inter hd, ?_, ⟨hyc, hyd⟩, fun _ h => ⟨hcu h.1, hdv h.2⟩⟩
    rw [Set.compl_inter]
    exact hk.union hkd
  have ha : a ∈ generated R (pointPieces R a) := by
    intro I hI hpieces
    let F : Set (Set X) := {s | Thomason s ∧ R.tensor (R.e s) a ∈ I}
    let U := ⋃₀ F
    have ht : Thomason U := hTh F (fun s hs => hs.1)
    have heU : R.tensor (R.e U) a ∈ I :=
      R.union I hI F (fun s hs => hs.1) a (fun s hs => hs.2)
    have hall : U = Set.univ := by
      by_contra hn
      obtain ⟨t, ht', x, hx, hnear⟩ := hsc U ht hn
      obtain ⟨p, q, hp, hq, hd⟩ := hnoeth x
      have hx' : x ∈ p \ q := by rw [hd]; exact Set.mem_singleton x
      let V := U ∪ (t ∩ p)
      have hv : Thomason V := hUnion U _ ht (hInter t p ht' hp)
      have hsub : U ⊆ V := Set.subset_union_left
      have hd' : V \ U = {x} := by
        apply Set.Subset.antisymm
        · intro y hy
          have hyt := hy.1.resolve_left hy.2
          rw [← hd]
          exact ⟨hyt.2, fun hyq => hx'.2 (hnear y ⟨hyt.1, hy.2⟩ q hq hyq)⟩
        · intro y hy
          have eq : y = x := hy
          subst y
          exact ⟨Or.inr ⟨hx.1, hx'.1⟩, hx.2⟩
      have hm : R.tensor (R.f U) (R.tensor (R.e V) a) ∈ I := by
        by_cases hz : R.tensor (R.f U) (R.tensor (R.e V) a) = R.zero
        · rw [hz]
          exact R.zero_mem I hI
        · exact hpieces ⟨hz, x, V, U, hv, ht, hd', rfl⟩
      have hVV : R.tensor (R.e V) a ∈ I := by
        apply R.triangle I hI U ht
        · rwa [R.meet U V ht hv, Set.inter_eq_left.mpr hsub]
        · exact hm
      exact hx.2 (Set.mem_sUnion.mpr ⟨V, ⟨hv, hVV⟩, Or.inr ⟨hx.1, hx'.1⟩⟩)
    rw [hall, R.whole] at heU
    exact heU
  apply Set.Subset.antisymm
  · intro b hb I hI hpieces
    exact hb I hI (Set.singleton_subset_iff.mpr (ha I hI hpieces))
  · intro b hb I hI haI
    apply hb I hI
    intro p hp
    obtain ⟨_, x, s, t, hs, ht, hd, rfl⟩ := hp
    exact R.tensor_mem I hI _ _ (R.tensor_mem I hI _ _ (haI (Set.mem_singleton a)))
