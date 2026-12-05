import OMAReductions.R_opg_forcing_a_k_6_minor_R1

/-!
A smallest counterexample has independent vertices of degree more than seven,
and every edge belongs to a triangle with a degree-seven third vertex.
The two residual hypotheses cover regular and irregular graphs in that class.
-/

namespace OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1

open SimpleGraph Finset OMA.S_opg_forcing_a_k_6_minor
open scoped Classical

/-- The regular core, with every edge in a triangle. -/
def H1 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
    (∀ w, J.degree w = 7) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w) →
    HasCompleteMinor J 6

/-- The irregular core with independent higher-degree vertices. -/
def H2 : Prop :=
  ∀ (T : Type) [Fintype T] [Nonempty T] (J : SimpleGraph T) [DecidableRel J.Adj],
    (∀ w, 7 ≤ J.degree w) → (∃ w, 7 < J.degree w) →
    (∀ u v, J.Adj u v → 7 < J.degree u → 7 < J.degree v → False) →
    (∀ u v, J.Adj u v → ∃ w, J.Adj u w ∧ J.Adj v w ∧ J.degree w = 7) →
    HasCompleteMinor J 6

set_option maxHeartbeats 8000000 in
theorem main : H1 → H2 → OMA.R_opg_forcing_a_k_6_minor_R1.H1 := by
  intro regular irregular
  let collapse {V : Type} (u v : V) (hne : u ≠ v) (x : V) : {x : V // x ≠ v} :=
    if h : x = v then ⟨u,hne⟩ else ⟨x,h⟩

  let SmallerForce (V : Type) [Fintype V] (d k : ℕ) : Prop :=
    ∀ (W : Type) [Fintype W] [Nonempty W] (H : SimpleGraph W) [DecidableRel H.Adj],
      Fintype.card W < Fintype.card V → (∀ w, d ≤ H.degree w) → HasCompleteMinor H k

  have preimage_connected {V W : Type} {G : SimpleGraph V} {f : V → W}
      (hsurj : Function.Surjective f)
      (hfib : ∀ w : W, (G.induce {x | f x = w}).Preconnected)
      {B : Set W} (hB : ((G.map f).induce B).Connected) :
      (G.induce (f ⁻¹' B)).Connected := by
    have fiber {u : B} {x y : f ⁻¹' B} (hx : f x.val = u.val) (hy : f y.val = u.val) :
        (G.induce (f ⁻¹' B)).Reachable x y := by
      have hsub : {a | f a = u.val} ⊆ f ⁻¹' B := fun a ha => by
        change f a ∈ B
        exact ha.symm ▸ u.property
      exact (hfib u.val ⟨x.val,hx⟩ ⟨y.val,hy⟩).map (G.induceHomOfLE hsub).toHom
    have transport {u v : B} (w : ((G.map f).induce B).Walk u v)
        {x y : f ⁻¹' B} (hx : f x.val = u.val) (hy : f y.val = v.val) :
        (G.induce (f ⁻¹' B)).Reachable x y := by
      induction w generalizing x y with
      | nil => exact fiber hx hy
      | @cons a b c hab w ih =>
        obtain ⟨_, s,t,hst,hs,ht⟩ := (SimpleGraph.map_adj' f G a.val b.val).mp hab
        let s' : f ⁻¹' B := ⟨s,by change f s ∈ B; rw [hs]; exact a.property⟩
        let t' : f ⁻¹' B := ⟨t,by change f t ∈ B; rw [ht]; exact b.property⟩
        have he : (G.induce (f ⁻¹' B)).Adj s' t' := hst
        exact (fiber hx hs).trans (he.reachable.trans (ih ht hy))
    rw [SimpleGraph.connected_iff]
    constructor
    · intro x y
      obtain ⟨w⟩ := hB ⟨f x.val,x.property⟩ ⟨f y.val,y.property⟩
      exact transport w rfl rfl
    · obtain ⟨u⟩ := hB.nonempty
      obtain ⟨x,hx⟩ := hsurj u.val
      exact ⟨⟨x,by change f x ∈ B; rw [hx]; exact u.property⟩⟩

  have minor_of_connected_fibers {V W : Type} {G : SimpleGraph V} {f : V → W} {k : ℕ}
      (hsurj : Function.Surjective f)
      (hfib : ∀ w : W, (G.induce {x | f x = w}).Preconnected)
      (h : HasCompleteMinor (G.map f) k) : HasCompleteMinor G k := by
    obtain ⟨B,hconn,hdis,hcross⟩ := h
    refine ⟨fun i => f ⁻¹' B i, fun i => preimage_connected hsurj hfib (hconn i), ?_, ?_⟩
    · intro i j hij
      exact Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp (hdis hij) hx hy)
    · intro i j hij
      obtain ⟨x,hx,y,hy,hxy⟩ := hcross i j hij
      obtain ⟨_,a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj' f G x y).mp hxy
      exact ⟨a,by change f a ∈ B i; rwa [ha],b,by change f b ∈ B j; rwa [hb],hab⟩

  have minor_of_injective {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W} {k : ℕ}
      (f : V → W) (hinj : Function.Injective f)
      (hmap : ∀ ⦃x y⦄, G.Adj x y → H.Adj (f x) (f y))
      (h : HasCompleteMinor G k) : HasCompleteMinor H k := by
    obtain ⟨B,hconn,hdis,hcross⟩ := h
    refine ⟨fun i => f '' B i, ?_, ?_, ?_⟩
    · intro i
      let m : G.induce (B i) →g H.induce (f '' B i) :=
        ⟨fun x => ⟨f x.val,⟨x.val,x.property,rfl⟩⟩, fun h => hmap h⟩
      apply (hconn i).map m
      rintro ⟨x,⟨y,hy,rfl⟩⟩
      exact ⟨⟨y,hy⟩,rfl⟩
    · intro i j hij
      apply Set.disjoint_left.mpr
      rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
      exact Set.disjoint_left.mp (hdis hij) hx ((hinj he).symm ▸ hy)
    · intro i j hij
      obtain ⟨x,hx,y,hy,he⟩ := hcross i j hij
      exact ⟨f x,⟨x,hx,rfl⟩,f y,⟨y,hy,rfl⟩,hmap he⟩

  have collapse_collisions {V : Type} {u v : V} (hne : u ≠ v) {x y : V}
      (h : collapse u v hne x = collapse u v hne y) :
      x = y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
    have ht := congrArg Subtype.val h
    by_cases hx : x = v <;> by_cases hy : y = v
    · exact Or.inl (hx.trans hy.symm)
    · exact Or.inr (Or.inr ⟨hx, (by simpa [collapse,hx,hy] using ht.symm)⟩)
    · exact Or.inr (Or.inl ⟨(by simpa [collapse,hx,hy] using ht),hy⟩)
    · exact Or.inl (by simpa [collapse,hx,hy] using ht)

  have minor_of_edge_contraction {V : Type} {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) {k : ℕ}
      (h : HasCompleteMinor (G.map (collapse u v huv.ne)) k) : HasCompleteMinor G k := by
    apply minor_of_connected_fibers _ _ h
    · intro x
      exact ⟨x.val, Subtype.ext (by simp only [collapse,dif_neg x.property])⟩
    · intro w x y
      rcases collapse_collisions huv.ne (x.property.trans y.property.symm) with hxy | ⟨hx,hy⟩ | ⟨hx,hy⟩
      · rw [Subtype.ext hxy]
      · exact Adj.reachable (show G.Adj x.val y.val by rw [hx,hy]; exact huv)
      · exact Adj.reachable (show G.Adj x.val y.val by rw [hx,hy]; exact huv.symm)

  have degree_lower_transfer {U : Type} {H : SimpleGraph U} {z : U} {d : ℕ}
      {i j : Fintype (H.neighborSet z)} (h : d ≤ @SimpleGraph.degree U H z i) :
      d ≤ @SimpleGraph.degree U H z j :=
    Subsingleton.elim i j ▸ h

  have degree_lower_transport {U : Type} {H J : SimpleGraph U} {z : U} {d : ℕ}
      {i : Fintype (H.neighborSet z)} {j : Fintype (J.neighborSet z)}
      (he : H = J) (h : d ≤ @SimpleGraph.degree U H z i) : d ≤ @SimpleGraph.degree U J z j := by
    subst J
    exact degree_lower_transfer h

  have degree_by_image {V W : Type} {H : SimpleGraph W} [Fintype W] [DecidableRel H.Adj]
      (x : W) (S : Finset V) (f : V → W) (hi : Set.InjOn f S)
      (hAdj : ∀ y ∈ S, H.Adj x (f y)) : S.card ≤ H.degree x := by
    rw [← card_neighborFinset_eq_degree, ← card_image_of_injOn hi]
    apply card_le_card
    intro _ hy
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
    exact (H.mem_neighborFinset _ _).mpr (hAdj a ha)

  have collapse_neighbors_injOn {V : Type} {u v : V} (huv : u ≠ v)
      (S : Finset V) (h : u ∉ S ∨ v ∉ S) :
      Set.InjOn (collapse u v huv) S := by
    intro x hx y hy he
    rcases collapse_collisions huv he with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    all_goals rcases h with h | h <;> contradiction

  have collapse_adj_of_other {V : Type} {G : SimpleGraph V} {u v x y : V}
      (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) (hxy : G.Adj x y) :
      (G.map (collapse u v huv)).Adj (collapse u v huv x) (collapse u v huv y) := by
    apply map_adj_apply' hxy
    intro he
    rcases collapse_collisions huv he with he | ⟨he,_⟩ | ⟨he,_⟩
    · exact hxy.ne he
    · exact hxu he
    · exact hxv he

  have contraction_degree_other {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (huv : u ≠ v) (hxu : x ≠ u) (hxv : x ≠ v) :
      G.degree x - 1 ≤ (G.map (collapse u v huv)).degree (collapse u v huv x) := by
    let S := (G.neighborFinset x).erase v
    have hc : G.degree x - 1 ≤ S.card := by
      rw [← card_neighborFinset_eq_degree]
      exact pred_card_le_card_erase
    exact hc.trans (degree_by_image _ S _
      (collapse_neighbors_injOn huv S (Or.inr (notMem_erase v _)))
      (fun y hy => collapse_adj_of_other huv hxu hxv ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy))))

  have contraction_degree_other_of_not_common {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v x : V} (huv : u ≠ v) (hxu : x ≠ u)
      (hxv : x ≠ v) (hnc : ¬ (G.Adj x u ∧ G.Adj x v)) :
      G.degree x ≤ (G.map (collapse u v huv)).degree (collapse u v huv x) := by
    rw [← card_neighborFinset_eq_degree]
    have hn : u ∉ G.neighborFinset x ∨ v ∉ G.neighborFinset x := by
      by_cases h : G.Adj x u
      · exact Or.inr (fun hv => hnc ⟨h,(G.mem_neighborFinset _ _).mp hv⟩)
      · exact Or.inl (fun hu => h ((G.mem_neighborFinset _ _).mp hu))
    exact degree_by_image _ _ _ (collapse_neighbors_injOn huv _ hn)
      (fun y hy => collapse_adj_of_other huv hxu hxv ((G.mem_neighborFinset _ _).mp hy))

  have merged_adj_of_left {V : Type} (G : SimpleGraph V) {u v y : V} (huv : G.Adj u v)
      (hy : G.Adj u y) (hyv : y ≠ v) :
      (G.map (collapse u v huv.ne)).Adj (collapse u v huv.ne u) (collapse u v huv.ne y) := by
    apply map_adj_apply' hy
    intro h
    rcases collapse_collisions huv.ne h with he | ⟨_,he⟩ | ⟨he,_⟩
    · exact hy.ne he
    · exact hyv he
    · exact huv.ne he

  have merged_adj_of_right {V : Type} (G : SimpleGraph V) {u v y : V} (huv : G.Adj u v)
      (hy : G.Adj v y) (hyu : y ≠ u) :
      (G.map (collapse u v huv.ne)).Adj (collapse u v huv.ne u) (collapse u v huv.ne y) := by
    have heq : collapse u v huv.ne u = collapse u v huv.ne v := by
      simp [collapse,huv.ne]
    rw [heq]
    apply map_adj_apply' hy
    intro h
    rcases collapse_collisions huv.ne h with he | ⟨he,_⟩ | ⟨_,he⟩
    · exact hy.ne he
    · exact huv.ne he.symm
    · exact hyu he

  have contraction_degree_merged {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
      max (G.degree u) (G.degree v) - 1 ≤
        (G.map (collapse u v huv.ne)).degree (collapse u v huv.ne u) := by
    have left : G.degree u-1 ≤ (G.map (collapse u v huv.ne)).degree (collapse u v huv.ne u) := by
      let S := (G.neighborFinset u).erase v
      have hc : S.card = G.degree u-1 := card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv)
      rw [← hc]
      exact degree_by_image _ S _
        (collapse_neighbors_injOn huv.ne _ (Or.inr (notMem_erase v _)))
        (fun y hy => merged_adj_of_left G huv ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy))
          (ne_of_mem_erase hy))
    have right : G.degree v-1 ≤ (G.map (collapse u v huv.ne)).degree (collapse u v huv.ne u) := by
      let S := (G.neighborFinset v).erase u
      have hc : S.card = G.degree v-1 := card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm)
      rw [← hc]
      exact degree_by_image _ S _
        (collapse_neighbors_injOn huv.ne _ (Or.inl (notMem_erase u _)))
        (fun y hy => merged_adj_of_right G huv ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy))
          (ne_of_mem_erase hy))
    omega

  have contraction_degree_merged_of_new_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {u v y : V} (huv : G.Adj u v)
      (hvy : G.Adj v y) (hyu : y ≠ u) (hy : ¬ G.Adj u y) :
      G.degree u ≤ (G.map (collapse u v huv.ne)).degree (collapse u v huv.ne u) := by
    let S := insert y ((G.neighborFinset u).erase v)
    have hc : S.card = G.degree u := by
      have hn : y ∉ (G.neighborFinset u).erase v := fun h => hy ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase h))
      rw [card_insert_of_notMem hn, card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv),
        card_neighborFinset_eq_degree]
      have hpos : 0 < G.degree u := card_pos.mpr ⟨v, (G.mem_neighborFinset _ _).mpr huv⟩
      omega
    rw [← hc]
    have hv : v ∉ S := by simp [S, hvy.ne]
    apply degree_by_image _ S _ (collapse_neighbors_injOn huv.ne _ (Or.inr hv))
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact merged_adj_of_right G huv hvy hyu
    · exact merged_adj_of_left G huv ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hx)) (ne_of_mem_erase hx)

  have triangle_or_twins {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hsmall : SmallerForce V d k)
      (hbad : ¬ HasCompleteMinor G k) (hdeg : ∀ x, d ≤ G.degree x)
      {u v : V} (huv : G.Adj u v) :
      (∃ w, G.Adj u w ∧ G.Adj v w ∧ G.degree w = d) ∨
        (G.degree u = d ∧ G.degree v = d ∧
          ∀ w, w ≠ u → w ≠ v → (G.Adj u w ↔ G.Adj v w)) := by
    by_cases htri : ∃ w, G.Adj u w ∧ G.Adj v w ∧ G.degree w = d
    · exact Or.inl htri
    right
    let f := collapse u v huv.ne
    let H := G.map f
    have hsize : Fintype.card {x : V // x ≠ v} < Fintype.card V :=
      Fintype.card_subtype_lt (x := v) (by simp)
    let : Nonempty {x : V // x ≠ v} := ⟨f u⟩
    have hfail : ¬ ∀ w, d ≤ H.degree w := fun hd =>
      hbad (minor_of_edge_contraction huv (hsmall _ H hsize hd))
    have hout (w : {x : V // x ≠ v}) (hwu : w.val ≠ u) : d ≤ H.degree w := by
      have hf : f w.val = w := Subtype.ext (by simp [f,collapse,w.property])
      rw [← hf]
      by_cases hc : G.Adj w.val u ∧ G.Adj w.val v
      · have hh : G.degree w.val ≠ d := fun hd => htri ⟨w.val,hc.1.symm,hc.2.symm,hd⟩
        have h := contraction_degree_other G huv.ne hwu w.property
        change G.degree w.val - 1 ≤ H.degree (f w.val) at h
        have := hdeg w.val
        omega
      · exact (hdeg w.val).trans (contraction_degree_other_of_not_common G huv.ne hwu w.property hc)
    have hmerge : ¬ d ≤ H.degree (f u) := by
      intro h
      apply hfail
      intro w
      by_cases hw : w.val = u
      · have he : w = f u := Subtype.ext (by simp [f,collapse,huv.ne,hw])
        exact he.symm ▸ h
      · exact hout w hw
    have hmerged := contraction_degree_merged G huv
    change max (G.degree u) (G.degree v) - 1 ≤ H.degree (f u) at hmerged
    have hu : G.degree u = d := by have := hdeg u; omega
    have hv : G.degree v = d := by have := hdeg v; omega
    refine ⟨hu,hv,?_⟩
    have hsub : (G.neighborFinset v).erase u ⊆ (G.neighborFinset u).erase v := by
      intro y hy
      have hya : y ≠ u := ne_of_mem_erase hy
      have hyv := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hy)
      apply mem_erase.mpr
      refine ⟨hyv.ne.symm,(G.mem_neighborFinset _ _).mpr ?_⟩
      by_contra hn
      exact hmerge (hu ▸ contraction_degree_merged_of_new_neighbor G huv hyv hya hn)
    have heq : (G.neighborFinset v).erase u = (G.neighborFinset u).erase v := by
      apply eq_of_subset_of_card_le hsub
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv),
        card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm),
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, hu, hv]
    intro w hwu hwv
    constructor
    · intro hw
      have hw' := mem_erase.mpr ⟨hwv,(G.mem_neighborFinset _ _).mpr hw⟩
      rw [← heq] at hw'
      exact (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hw')
    · intro hw
      have hw' := mem_erase.mpr ⟨hwu,(G.mem_neighborFinset _ _).mpr hw⟩
      rw [heq] at hw'
      exact (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hw')

  have degree_induce_without {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) (x : {w : V // w ≠ v}) :
      (G.induce {w | w ≠ v}).degree x = ((G.neighborFinset x.val).erase v).card := by
    have h : ((G.induce {w | w ≠ v}).neighborFinset x).map
        (Function.Embedding.subtype (· ≠ v)) = (G.neighborFinset x.val).erase v := by
      ext w
      simp only [mem_map, mem_erase, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨y.property, hy⟩
      · rintro ⟨hw, he⟩
        exact ⟨⟨w,hw⟩,he,rfl⟩
    simpa only [card_map, card_neighborFinset_eq_degree] using congrArg Finset.card h

  have common_degree_neighbor {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d k : ℕ} (hd : 3 ≤ d) (hsmall : SmallerForce V d k)
      (hbad : ¬ HasCompleteMinor G k) (hdeg : ∀ x, d ≤ G.degree x)
      (hHigh : ∀ ⦃x y⦄, G.Adj x y → d < G.degree x → d < G.degree y → False)
      {u v : V} (huv : G.Adj u v) :
      ∃ w, G.Adj u w ∧ G.Adj v w ∧ G.degree w = d := by
    by_contra hn
    obtain htri | ⟨hu,hv,twin⟩ := triangle_or_twins G hsmall hbad hdeg huv
    · exact hn htri
    let S := (G.neighborFinset u).erase v
    have hS : S.card = d-1 := by
      rw [show S = (G.neighborFinset u).erase v from rfl,
        card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv), card_neighborFinset_eq_degree, hu]
    have ends {w : V} (hw : w ∈ S) : G.Adj u w ∧ G.Adj v w ∧ w ≠ u ∧ w ≠ v := by
      have hwu := (G.mem_neighborFinset _ _).mp (mem_of_mem_erase hw)
      have hwv := ne_of_mem_erase hw
      exact ⟨hwu,(twin w hwu.ne.symm hwv).mp hwu,hwu.ne.symm,hwv⟩
    have high {w : V} (hw : w ∈ S) : d < G.degree w := by
      have h := ends hw
      exact lt_of_le_of_ne (hdeg w) (fun he => hn ⟨w,h.1,h.2.1,he.symm⟩)
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (S.erase x).card by rw [card_erase_of_mem hx]; omega)
    have hyS := mem_of_mem_erase hy
    have hyx := ne_of_mem_erase hy

    let T := {w : V // w ≠ v}
    let J : SimpleGraph T := G.induce {w | w ≠ v}
    let a : T := ⟨u,huv.ne⟩
    let b : T := ⟨x,(ends hx).2.2.2⟩
    let c : T := ⟨y,(ends hyS).2.2.2⟩
    have hba : J.Adj b a := (ends hx).1.symm
    have hac : J.Adj a c := (ends hyS).1
    have hbc : ¬ J.Adj b c := fun he => hHigh he (high hx) (high hyS)
    let f := collapse b a hba.ne
    let H := J.map f
    have haSize : Fintype.card {z : T // z ≠ a} < Fintype.card T :=
      Fintype.card_subtype_lt (x := a) (by simp)
    have hvSize : Fintype.card T < Fintype.card V :=
      Fintype.card_subtype_lt (x := v) (by simp)
    let : Nonempty {z : T // z ≠ a} := ⟨f b⟩
    have localDegree (w : T) (hwu : w.val ≠ u) : d ≤ J.degree w := by
      change d ≤ (G.induce {z | z ≠ v}).degree w
      rw [degree_induce_without]
      by_cases hw : G.Adj w.val v
      · have hww : G.Adj u w.val := (twin _ hwu w.property).mpr hw.symm
        have hwS : w.val ∈ S := mem_erase.mpr ⟨w.property,(G.mem_neighborFinset _ _).mpr hww⟩
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hw), card_neighborFinset_eq_degree]
        have := high hwS
        omega
      · rw [erase_eq_of_notMem (fun he => hw ((G.mem_neighborFinset _ _).mp he)),
          card_neighborFinset_eq_degree]
        exact hdeg _
    have hH : ∀ w, d ≤ H.degree w := by
      intro w
      by_cases hw : w.val = b
      · have he : w = f b := Subtype.ext (by simp [f,collapse,hba.ne,hw])
        rw [he]
        apply (localDegree b (ends hx).2.2.1).trans
        change J.degree b ≤ (J.map (collapse b a hba.ne)).degree (collapse b a hba.ne b)
        exact degree_lower_transfer (contraction_degree_merged_of_new_neighbor J hba hac
          (fun he : c = b => hyx (congrArg Subtype.val he)) hbc)
      · have hwu : w.val.val ≠ u := fun he => w.property (Subtype.ext he)
        have noCommon : ¬ (J.Adj w.val b ∧ J.Adj w.val a) := by
          rintro ⟨h₁,h₂⟩
          have he : G.Adj u w.val.val := (show G.Adj w.val.val u from h₂).symm
          have hwS : w.val.val ∈ S :=
            mem_erase.mpr ⟨w.val.property,(G.mem_neighborFinset _ _).mpr he⟩
          exact hHigh h₁ (high hwS) (high hx)
        have hf : f w.val = w := Subtype.ext (by simp [f,collapse,w.property])
        rw [← hf]
        change d ≤ (J.map (collapse b a hba.ne)).degree (collapse b a hba.ne w.val)
        exact (localDegree w.val hwu).trans
          (degree_lower_transfer (contraction_degree_other_of_not_common J hba.ne hw w.property noCommon))
    have hminor := hsmall _ H (haSize.trans hvSize) hH
    have hJ : HasCompleteMinor J k := minor_of_edge_contraction hba hminor
    exact hbad (minor_of_injective Subtype.val Subtype.val_injective (fun {_ _} h => h) hJ)

  have delete_high_edge_preserves {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hdeg : ∀ w, d ≤ G.degree w)
      {u v : V} (huv : G.Adj u v) (hu : d < G.degree u) (hv : d < G.degree v) :
      ∀ w, d ≤ (G.deleteEdges {s(u,v)}).degree w := by
    intro w
    let H := G.deleteEdges ({s(u,v)} : Set (Sym2 V))
    have keep {z : V} (h : G.Adj w z) (he : s(w,z) ≠ s(u,v)) : H.Adj w z :=
      SimpleGraph.deleteEdges_adj.mpr ⟨h, he⟩
    by_cases hwu : w = u
    · subst w
      have hc : d ≤ ((G.neighborFinset u).erase v).card := by
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv), card_neighborFinset_eq_degree]
        omega
      apply hc.trans
      exact degree_by_image u _ id (Set.injOn_id _) (fun z hz =>
        keep ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hz)) (fun he =>
          (Sym2.eq_iff.mp he).elim (fun h => ne_of_mem_erase hz h.2) (fun h => huv.ne h.1)))
    · by_cases hwv : w = v
      · subst w
        have hc : d ≤ ((G.neighborFinset v).erase u).card := by
          rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr huv.symm),
            card_neighborFinset_eq_degree]
          omega
        apply hc.trans
        exact degree_by_image v _ id (Set.injOn_id _) (fun z hz =>
          keep ((G.mem_neighborFinset _ _).mp (mem_of_mem_erase hz)) (fun he =>
            (Sym2.eq_iff.mp he).elim (fun h => huv.ne h.1.symm) (fun h => ne_of_mem_erase hz h.2)))
      · have hc : d ≤ (G.neighborFinset w).card := hdeg w
        exact hc.trans (degree_by_image w _ id (Set.injOn_id _) (fun z hz =>
          keep ((G.mem_neighborFinset _ _).mp hz) (fun he =>
            (Sym2.eq_iff.mp he).elim (fun h => hwu h.1) (fun h => hwv h.1))))

  intro T iT ne J dec hdeg
  by_contra hbad
  let Bad (n e : ℕ) : Prop :=
    ∃ (X : Type) (iX : Fintype X) (neX : Nonempty X) (H : SimpleGraph X) (dH : DecidableRel H.Adj),
      letI := iX
      letI := dH
      Fintype.card X = n ∧ H.edgeFinset.card = e ∧
        (∀ x, 7 ≤ H.degree x) ∧ ¬ HasCompleteMinor H 6
  have available : ∃ n e, Bad n e := ⟨_, _, T, iT, ne, J, dec, rfl, rfl, hdeg, hbad⟩
  let n := Nat.find available
  have hn : ∃ e, Bad n e := Nat.find_spec available
  let e := Nat.find hn
  obtain ⟨X,iX,neX,H,dH,hcard,hedges,hDeg,hBad⟩ := Nat.find_spec hn
  let : Fintype X := iX
  let : Nonempty X := neX
  let : DecidableRel H.Adj := dH
  have hsmall : SmallerForce X 7 6 := by
    intro Y iY neY K dK hlt hd
    by_contra hK
    have hy : ∃ r, Bad (Fintype.card Y) r := ⟨_,Y,iY,neY,K,dK,rfl,rfl,hd,hK⟩
    have hmin := Nat.find_min' available hy
    change n ≤ Fintype.card Y at hmin
    exact hlt.not_ge (hcard.symm ▸ hmin)
  have hhigh : ∀ ⦃u v⦄, H.Adj u v → 7 < H.degree u → 7 < H.degree v → False := by
    intro u v huv hu hv
    let removed : Finset (Sym2 X) := {s(u,v)}
    let H' := H.deleteEdges (removed : Set (Sym2 X))
    have hH'eq : H' = H.deleteEdges {s(u,v)} := by
      change H.deleteEdges (removed : Set (Sym2 X)) = _
      rw [show (removed : Set (Sym2 X)) = {s(u,v)} by simp [removed]]
    have hH'deg (w : X) : 7 ≤ H'.degree w :=
      degree_lower_transport hH'eq.symm (delete_high_edge_preserves H hDeg huv hu hv w)
    have hH'bad : ¬ HasCompleteMinor H' 6 := fun h =>
      hBad (minor_of_injective id Function.injective_id
        (fun {_ _} he => (SimpleGraph.deleteEdges_le (G := H) removed) he) h)
    have hs : s(u,v) ∈ H.edgeFinset := by
      simpa only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] using huv
    have hCard : H'.edgeFinset.card < H.edgeFinset.card := by
      change (H.deleteEdges (removed : Set (Sym2 X))).edgeFinset.card < _
      rw [SimpleGraph.edgeFinset_deleteEdges, show removed = {s(u,v)} from rfl,
        sdiff_singleton_eq_erase]
      exact card_erase_lt_of_mem hs
    have he' : Bad n H'.edgeFinset.card :=
      ⟨X,iX,neX,H',inferInstance,hcard,rfl,hH'deg,hH'bad⟩
    have hmin := Nat.find_min' hn he'
    change e ≤ H'.edgeFinset.card at hmin
    exact hCard.not_ge (hedges.symm ▸ hmin)
  have htri (u v) (he : H.Adj u v) : ∃ w, H.Adj u w ∧ H.Adj v w ∧ H.degree w = 7 :=
    common_degree_neighbor H (by decide) hsmall hBad hDeg hhigh he
  apply hBad
  by_cases hI : ∃ w, 7 < H.degree w
  · exact irregular X H hDeg hI (fun _ _ he ha hb => hhigh he ha hb) htri
  · have heq : ∀ w, H.degree w = 7 :=
      fun w => (hDeg w).antisymm' (not_lt.mp (fun he => hI ⟨w,he⟩))
    exact regular X H heq (fun u v he => by
      obtain ⟨w,hu,hv,_⟩ := htri u v he
      exact ⟨w,hu,hv⟩)

end OMA.R_opg_forcing_a_k_6_minor_R1_H1_R1
