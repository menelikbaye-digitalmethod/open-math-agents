import OMAStatements.S_mo_299722

namespace MO299722

open Cardinal OMA.S_mo_299722

private def Part : ℕ → Type
  | 0 => ℕ
  | i + 1 => Set (Part i)

private abbrev Vertex := Σ i, Part i

private def graph : SimpleGraph Vertex where
  Adj u v := u.1 ≠ v.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

private def group (i : ℕ) : Set Vertex := {v | v.1 = i}

private def slice (S : Set Vertex) (i : ℕ) : Set Vertex := S ∩ group i

private def Uniform (S : Set Vertex) (κ : Cardinal) : Prop :=
  ∀ i, (slice S i).Nonempty → #(slice S i) = κ

private theorem group_card (i : ℕ) : #(group i) = #(Part i) := by
  symm
  apply Cardinal.mk_congr
  refine Equiv.ofBijective (fun x : Part i => ⟨⟨i, x⟩, rfl⟩) ⟨?_, ?_⟩
  · intro x y h
    simpa using congrArg Subtype.val h
  · rintro ⟨⟨j, x⟩, h⟩
    change j = i at h
    subst j
    exact ⟨x, rfl⟩

private theorem part_lt : StrictMono (fun i => #(Part i)) := by
  apply strictMono_nat_of_lt_succ
  intro i
  change #(Part i) < #(Set (Part i))
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

private theorem group_infinite (i : ℕ) : ℵ₀ ≤ #(group i) := by
  rw [group_card]
  exact (show ℵ₀ ≤ #(Part 0) by simp [Part]).trans (part_lt.monotone (Nat.zero_le i))

private def liftSlice (S : Set Vertex) (j : ℕ) : (slice S j : Type) ≃ {u : S // u.val.1 = j} where
  toFun v := ⟨⟨v.val, v.property.1⟩, v.property.2⟩
  invFun v := ⟨v.val.val, v.val.property, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem uniform_of_transitive (S : Set Vertex) (hS : IsVertexTransitiveOn graph S)
    (a : S) : Uniform S #(slice S a.val.1) := by
  intro i hi
  obtain ⟨b, hbS, hb⟩ := hi
  change b.1 = i at hb
  obtain ⟨φ, hφ⟩ := hS ⟨b, hbS⟩ a
  let e := φ.toEquiv
  have he (u : S) : u.val.1 = i ↔ (e u).val.1 = a.val.1 := by
    have h : (e u).val.1 ≠ (e ⟨b, hbS⟩).val.1 ↔ u.val.1 ≠ b.1 :=
      φ.map_rel_iff (a := u) (b := ⟨b, hbS⟩)
    have h' : e ⟨b, hbS⟩ = a := hφ
    rw [h', hb] at h
    simpa only [not_ne_iff] using not_congr h.symm
  exact Cardinal.mk_congr ((liftSlice S i).trans ((e.subtypeEquiv he).trans
    (liftSlice S a.val.1).symm))

private theorem transitive_of_uniform (S : Set Vertex) (κ : Cardinal) (h : Uniform S κ) :
    IsVertexTransitiveOn graph S := by
  classical
  intro u v
  let I := {i : ℕ // (slice S i).Nonempty}
  let F : I → Type := fun i => slice S i.val
  let i₀ : I := ⟨u.val.1, ⟨u.val, u.property, rfl⟩⟩
  let encode (x : S) : Σ i : I, F i :=
    ⟨⟨x.val.1, ⟨x.val, x.property, rfl⟩⟩, ⟨x.val, x.property, rfl⟩⟩
  have hb : Function.Bijective encode := by
    constructor
    · intro x y he
      exact Subtype.ext (congrArg (fun z : (Σ i : I, F i) => z.2.val) he)
    · rintro ⟨⟨i, hi⟩, ⟨⟨j, x⟩, hxS, hx⟩⟩
      change j = i at hx
      subst j
      exact ⟨⟨⟨i, x⟩, hxS⟩, rfl⟩
  let E : S ≃ I × F i₀ := (Equiv.ofBijective encode hb).trans <|
    Equiv.sigmaEquivProdOfEquiv (fun i =>
      Classical.choice (Cardinal.eq.mp ((h i.val i.property).trans (h i₀.val i₀.property).symm)))
  have hpart (x : S) : (E x).1.val = x.val.1 := rfl
  let s : Equiv.Perm I := Equiv.swap (E u).1 (E v).1
  let t : Equiv.Perm (F i₀) := Equiv.swap (E u).2 (E v).2
  let e : Equiv.Perm S := E.trans ((Equiv.prodCongr s t).trans E.symm)
  have he (x : S) : (E (e x)).1 = s (E x).1 := by simp [e]
  refine ⟨{toEquiv := e, map_rel_iff' := ?_}, ?_⟩
  · intro x y
    change (e x).val.1 ≠ (e y).val.1 ↔ x.val.1 ≠ y.val.1
    rw [← hpart (e x), ← hpart (e y), ← hpart x, ← hpart y, Subtype.coe_ne_coe,
      Subtype.coe_ne_coe, he, he]
    exact s.injective.ne_iff
  · change e u = v
    apply E.injective
    simp only [e, Equiv.trans_apply, Equiv.apply_symm_apply]
    exact Prod.ext (Equiv.swap_apply_left _ _) (Equiv.swap_apply_left _ _)

end MO299722

namespace MO299722

open Cardinal OMA.S_mo_299722

private theorem slice_le_group (S : Set Vertex) (i : ℕ) : #(slice S i) ≤ #(group i) :=
  Cardinal.mk_le_mk_of_subset Set.inter_subset_right

private theorem spare (S : Set Vertex) (i : ℕ) (hi : #(slice S i) < #(group i)) :
    ∃ v ∈ group i, v ∉ S := by
  by_contra! hn
  have h : slice S i = group i := Set.inter_eq_right.mpr hn
  rw [h] at hi
  exact (lt_irrefl _) hi

private theorem slice_union (S A : Set Vertex) (i : ℕ) :
    slice (S ∪ A) i = slice S i ∪ slice A i := by
  ext v
  simp only [slice, Set.mem_inter_iff, Set.mem_union]
  tauto

private theorem slice_insert (S : Set Vertex) (x : Vertex) (i : ℕ) :
    slice (insert x S) i = if x.1 = i then insert x (slice S i) else slice S i := by
  by_cases h : x.1 = i
  · rw [if_pos h]
    ext v
    simp only [slice, group, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨hv | hv, hi⟩
      · exact Or.inl hv
      · exact Or.inr ⟨hv, hi⟩
    · rintro (rfl | hv)
      · exact ⟨Or.inl rfl, h⟩
      · exact ⟨Or.inr hv.1, hv.2⟩
  · rw [if_neg h]
    ext v
    simp only [slice, group, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | hv, hi⟩
      · exact False.elim (h hi)
      · exact ⟨hv, hi⟩
    · exact fun hv => ⟨Or.inr hv.1, hv.2⟩

private theorem strict_union {S A : Set Vertex} (x : Vertex) (hx : x ∈ A) (h : x ∉ S) :
    S ⊂ S ∪ A := by
  refine Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_union_left, ?_⟩
  intro he
  apply h
  rw [he]
  exact Or.inr hx

private theorem finite_extension (S : Set Vertex) (a : S) (κ : Cardinal) (h : Uniform S κ)
    (hfin : κ < ℵ₀) : ∃ T : Set Vertex, S ⊂ T ∧ IsVertexTransitiveOn graph T := by
  classical
  let I := {i : ℕ // (slice S i).Nonempty}
  have hnew (i : I) : ∃ v ∈ group i.val, v ∉ S := by
    apply spare
    rw [h i.val i.property]
    exact hfin.trans_le (group_infinite i.val)
  choose x hxgroup hxnew using hnew
  let A : Set Vertex := Set.range x
  let i₀ : I := ⟨a.val.1, ⟨a.val, a.property, rfl⟩⟩
  have hxpart (j : I) : (x j).1 = j.val := hxgroup j
  refine ⟨S ∪ A, strict_union (x i₀) ⟨i₀, rfl⟩ (hxnew i₀), transitive_of_uniform _ (κ + 1) ?_⟩
  intro i hi
  rw [slice_union] at hi ⊢
  by_cases hocc : (slice S i).Nonempty
  · let j : I := ⟨i, hocc⟩
    have he : slice A i = {x j} := by
      ext v
      constructor
      · rintro ⟨⟨k, rfl⟩, hpart⟩
        have hk : k = j := Subtype.ext ((hxpart k).symm.trans hpart)
        exact Set.mem_singleton_iff.mpr (congrArg x hk)
      · intro hv
        have heq := Set.mem_singleton_iff.mp hv
        rw [heq]
        exact ⟨⟨j, rfl⟩, hxgroup j⟩
    rw [he, Set.union_comm, Set.singleton_union, Cardinal.mk_insert]
    · rw [h i hocc]
    · exact fun hm => hxnew j hm.1
  · obtain ⟨v, hv⟩ := hi
    rcases hv with hs | ⟨⟨j, rfl⟩, hj⟩
    · exact False.elim (hocc ⟨v, hs⟩)
    · have heq : j.val = i := (hxpart j).symm.trans hj
      exact False.elim (hocc (heq ▸ j.property))

private theorem infinite_extension (S : Set Vertex) (a : S) (κ : Cardinal) (h : Uniform S κ)
    (hinf : ℵ₀ ≤ κ) : ∃ T : Set Vertex, S ⊂ T ∧ IsVertexTransitiveOn graph T := by
  classical
  let i := a.val.1
  let j := i + 1
  have hi : (slice S i).Nonempty := ⟨a.val, a.property, rfl⟩
  have hik : #(slice S i) = κ := h i hi
  have hle : κ ≤ #(group i) := hik ▸ slice_le_group S i
  have hjκ : κ < #(group j) := by
    have hg : #(group i) < #(group j) := by
      rw [group_card, group_card]
      exact part_lt (by dsimp [j]; omega)
    exact hle.trans_lt hg
  by_cases hj : (slice S j).Nonempty
  · obtain ⟨x, hxg, hxs⟩ := spare S j (by rw [h j hj]; exact hjκ)
    have hpart : x.1 = j := hxg
    refine ⟨insert x S, Set.ssubset_insert hxs, transitive_of_uniform _ κ ?_⟩
    intro k hk
    rw [slice_insert] at hk ⊢
    by_cases hkj : x.1 = k
    · rw [if_pos hkj, ← hkj, hpart, Cardinal.mk_insert]
      · rw [h j hj]
        exact Cardinal.add_eq_left hinf (Cardinal.one_lt_aleph0.le.trans hinf)
      · exact fun hm => hxs hm.1
    · rw [if_neg hkj] at hk ⊢
      exact h k hk
  · have hle' : #(slice S i) ≤ #(group j) := hik.trans_le hjκ.le
    obtain ⟨e⟩ := (Cardinal.le_def (slice S i) (group j)).mp hle'
    let f : slice S i → Vertex := fun v => (e v).val
    let A : Set Vertex := Set.range f
    have hf : Function.Injective f := Subtype.val_injective.comp e.injective
    have hc : #A = κ := by
      have heq : #A = #(slice S i) := by
        simpa only [Cardinal.lift_id] using Cardinal.mk_range_eq_of_injective hf
      exact heq.trans hik
    let y : slice S i := ⟨a.val, a.property, rfl⟩
    have hfg (v : slice S i) : f v ∈ group j := (e v).property
    have hout : f y ∉ S := fun hs => hj ⟨f y, hs, hfg y⟩
    refine ⟨S ∪ A, strict_union (f y) ⟨y, rfl⟩ hout, transitive_of_uniform _ κ ?_⟩
    intro k hk
    rw [slice_union] at hk ⊢
    by_cases hkj : k = j
    · subst k
      have he : slice A j = A := Set.inter_eq_left.mpr (by rintro _ ⟨v, rfl⟩; exact hfg v)
      rw [he, Set.not_nonempty_iff_eq_empty.mp hj, Set.empty_union]
      exact hc
    · have he : slice A k = ∅ := by
        apply Set.not_nonempty_iff_eq_empty.mp
        rintro ⟨_, ⟨v, rfl⟩, hv⟩
        exact hkj (hv.symm.trans (hfg v))
      rw [he, Set.union_empty] at hk ⊢
      exact h k hk

private theorem result :
    ∃ (V : Type) (G : SimpleGraph V), ∀ S : Set V, IsVertexTransitiveOn G S →
      ∃ T : Set V, S ⊂ T ∧ IsVertexTransitiveOn G T := by
  refine ⟨Vertex, graph, fun S hS => ?_⟩
  by_cases h : S.Nonempty
  · obtain ⟨x, hx⟩ := h
    let a : S := ⟨x, hx⟩
    let κ := #(slice S a.val.1)
    have hu : Uniform S κ := uniform_of_transitive S hS a
    rcases lt_or_ge κ ℵ₀ with hfin | hinf
    · exact finite_extension S a κ hu hfin
    · exact infinite_extension S a κ hu hinf
  · have he : S = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    let x : Vertex := ⟨0, (0 : ℕ)⟩
    refine ⟨{x}, ?_, ?_⟩
    · rw [he]
      exact Set.empty_ssubset.mpr ⟨x, rfl⟩
    · intro u v
      have h₁ := Set.mem_singleton_iff.mp u.property
      have h₂ := Set.mem_singleton_iff.mp v.property
      refine ⟨SimpleGraph.Iso.refl (G := graph.induce ({x} : Set Vertex)), ?_⟩
      change u = v
      exact Subtype.ext (h₁.trans h₂.symm)

end MO299722

/--
Take a complete multipartite graph whose parts have strictly increasing
infinite cardinalities. A transitive induced subgraph has equally sized
occupied parts. Finite parts can all gain one vertex. For infinite size,
the next ambient part can gain one vertex or receive a new equal-sized part.
-/
theorem OMA.solution : type_of% @OMA.S_mo_299722.main := by
  exact MO299722.result
