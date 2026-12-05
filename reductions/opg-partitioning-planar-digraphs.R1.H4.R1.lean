import OMAReductions.R_opg_partitioning_planar_digraphs_R1
import Mathlib

-- Reduction opg-partitioning-planar-digraphs.R1.H4.R1 of The Two Color Conjecture (step R1.H4)
-- Credit: @pyaf, @julianibarz

/-!
Erdos-Moser Order-6 Theorem, Bipartite Discharge, and Li-Mohar Digirth-4 Split for `R1.H4`

Proves unconditionally:
1. Subset Acyclicity Criterion (`isAcyclicOn_of_card_le_three`): in any oriented graph `G`, every
   subset `S` of cardinality at most `3` containing no directed `3`-cycle induces an acyclic
   subdigraph (in particular, every subset of size at most `2` is acyclic).
2. Erdos-Moser (1964) / Kendall-Babington Smith (1940) Theorem (`fin6_two_acyclic`,
   `two_acyclic_of_card_le_six`): every oriented graph on `Fintype.card V ≤ 6` vertices admits an
   acyclic `2`-coloring. Completing the embedded digraph on `Fin 6` to a tournament `T` (`15` arcs),
   convexity `4 * d ≤ 2 * d.choose 2 + 6` forces at least `12` transitive `3`-subsets out of `20`,
   so among the `10` complementary `3`-subset pairs `(S, Sᶜ)` at least `2` have both `S` and `Sᶜ`
   transitive in `T` and hence acyclic in `G`.
3. Bipartite Underlying Graph Discharge (`two_acyclic_of_bipartite`): whenever `G` admits a proper
   `2`-coloring `c : V → Fin 2` (`G.Adj u v → c u ≠ c v`), each color class has zero internal arcs
   and is immediately acyclic.

Splits the remaining `7 ≤ Fintype.card V`, non-bipartite core into:
* `H1`: Li-Mohar (2017) Digirth-4 Theorem (`∀ u v w, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)`).
* `H2`: Directed-Triangle Neumann-Lara Core (`∃ u v w, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u`).
-/

namespace OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1

open OMA.S_opg_partitioning_planar_digraphs

/-- Unfolds the first step of a `Relation.TransGen` chain. -/
private lemma transGen_step {α : Type} {r : α → α → Prop} {a c : α}
    (h : Relation.TransGen r a c) : ∃ b, r a b ∧ (b = c ∨ Relation.TransGen r b c) := by
  induction h with
  | single hac => exact ⟨_, hac, Or.inl rfl⟩
  | tail _ hbc ih =>
    obtain ⟨d, had, hrest⟩ := ih
    rcases hrest with rfl | hdb
    · exact ⟨_, had, Or.inr (Relation.TransGen.single hbc)⟩
    · exact ⟨d, had, Or.inr (hdb.tail hbc)⟩

/-- Maps a `Relation.TransGen` chain along a relation-preserving function. -/
private lemma transGen_map {α β : Type} {r : α → α → Prop} {s : β → β → Prop} (f : α → β)
    (h : ∀ x y, r x y → s (f x) (f y)) {a b : α} (hab : Relation.TransGen r a b) :
    Relation.TransGen s (f a) (f b) := by
  induction hab with
  | single hxy => exact Relation.TransGen.single (h _ _ hxy)
  | tail _ hyz ih => exact ih.tail (h _ _ hyz)

/-- In a `Finset` of cardinality at most `3` containing three distinct elements `x, y, z`, every
element equals one of `x, y, z`. -/
private lemma mem_of_card_le_three {α : Type} [DecidableEq α] {S : Finset α}
    (hS : S.card ≤ 3) {x y z w : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) (hw : w ∈ S)
    (hxy : x ≠ y) (hyz : y ≠ z) (hxz : x ≠ z) :
    w = x ∨ w = y ∨ w = z := by
  by_contra hne
  have hwx : w ≠ x := fun h => hne (Or.inl h)
  have hwy : w ≠ y := fun h => hne (Or.inr (Or.inl h))
  have hwz : w ≠ z := fun h => hne (Or.inr (Or.inr h))
  have hsub : ({w, x, y, z} : Finset α) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> assumption
  have hcard : ({w, x, y, z} : Finset α).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hwx, hwy, hwz]),
      Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]),
      Finset.card_singleton]
  have hle := Finset.card_le_card hsub
  omega

/-- Every subset `S` of size `≤ 3` in an oriented graph with no directed `3`-cycle in `S` is
acyclic. -/
private lemma isAcyclicOn_of_card_le_three {V : Type} [DecidableEq V] {G : Digraph V}
    (ho : IsOriented G) {S : Finset V} (hS : S.card ≤ 3)
    (hno3 : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ¬ (G.Adj x y ∧ G.Adj y z ∧ G.Adj z x)) :
    IsAcyclicOn G (S : Set V) := by
  intro x hx hcyc
  have hxS : x ∈ S := Finset.mem_coe.mp hx
  obtain ⟨y, ⟨-, hy_set, hxy⟩, hrest1⟩ := transGen_step hcyc
  have hyS : y ∈ S := Finset.mem_coe.mp hy_set
  have hxy_ne : x ≠ y := fun h => ho x x (h ▸ hxy) (h ▸ hxy)
  rcases hrest1 with rfl | htrans1
  · exact hxy_ne rfl
  · obtain ⟨z, ⟨-, hz_set, hyz⟩, hrest2⟩ := transGen_step htrans1
    have hzS : z ∈ S := Finset.mem_coe.mp hz_set
    have hyz_ne : y ≠ z := fun h => ho y y (h ▸ hyz) (h ▸ hyz)
    have hxz_ne : x ≠ z := fun h => ho x y hxy (h ▸ hyz)
    rcases hrest2 with rfl | htrans2
    · exact hxz_ne rfl
    · obtain ⟨w, ⟨-, hw_set, hzw⟩, -⟩ := transGen_step htrans2
      have hwS : w ∈ S := Finset.mem_coe.mp hw_set
      rcases mem_of_card_le_three hS hxS hyS hzS hwS hxy_ne hyz_ne hxz_ne with
        hw_eq | hw_eq | hw_eq
      · rw [hw_eq] at hzw
        exact hno3 x hxS y hyS z hzS ⟨hxy, hyz, hzw⟩
      · rw [hw_eq] at hzw
        exact ho y z hyz hzw
      · rw [hw_eq] at hzw
        exact ho z z hzw hzw

private lemma fin6_offDiag_card :
    (((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter (fun p => p.1 ≠ p.2)).card = 30 := by
  decide

private lemma choose_two_lower_bound :
    ∀ d ∈ Finset.range 7, 4 * d ≤ 2 * d.choose 2 + 6 := by
  decide

private lemma fin6_half_triples_card :
    (((Finset.univ : Finset (Fin 6)).powersetCard 3).filter (fun S => (0 : Fin 6) ∈ S)).card =
      10 := by
  decide

/-- Erdos-Moser / Kendall-Babington Smith theorem on `Fin 6`: every oriented graph on `Fin 6`
admits a partition into two acyclic subsets. -/
private lemma fin6_two_acyclic (G : Digraph (Fin 6)) (ho : IsOriented G) :
    ∃ c : Fin 6 → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
  let OffDiag : Finset (Fin 6 × Fin 6) :=
    ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter fun p => p.1 ≠ p.2
  have hOff : OffDiag.card = 30 := fin6_offDiag_card
  let Half : Finset (Finset (Fin 6)) :=
    ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun S => (0 : Fin 6) ∈ S
  have hHalf : Half.card = 10 := fin6_half_triples_card
  classical
  let T : Fin 6 → Fin 6 → Prop :=
    fun u v => G.Adj u v ∨ (¬ G.Adj u v ∧ ¬ G.Adj v u ∧ u < v)
  have hT_irrefl : ∀ u, ¬ T u u := by
    intro u h
    rcases h with hG | ⟨-, -, hlt⟩
    · exact ho u u hG hG
    · exact lt_irrefl u hlt
  have hT_asym : ∀ u v, T u v → ¬ T v u := by
    intro u v h1 h2
    rcases h1 with hG1 | ⟨hn1, hn2, hlt1⟩ <;> rcases h2 with hG2 | ⟨hm1, hm2, hlt2⟩
    · exact ho u v hG1 hG2
    · exact hm2 hG1
    · exact hn2 hG2
    · exact lt_asymm hlt1 hlt2
  have hT_total : ∀ u v, u ≠ v → T u v ∨ T v u := by
    intro u v hne
    by_cases h1 : G.Adj u v
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : G.Adj v u
      · exact Or.inr (Or.inl h2)
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl (Or.inr ⟨h1, h2, hlt⟩)
        · exact Or.inr (Or.inr ⟨h2, h1, hgt⟩)
  let outSet : Fin 6 → Finset (Fin 6) := fun v => Finset.univ.filter fun u => T v u
  let A : Finset (Fin 6 × Fin 6) :=
    ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter fun p => T p.1 p.2
  let B : Finset (Fin 6 × Fin 6) :=
    ((Finset.univ : Finset (Fin 6)) ×ˢ Finset.univ).filter fun p => T p.2 p.1
  have hAB_union : A ∪ B = OffDiag := by
    ext ⟨u, v⟩
    simp only [A, B, OffDiag, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, true_and]
    refine ⟨fun h => ?_, fun hne => hT_total u v hne⟩
    intro heq
    subst heq
    exact h.elim (hT_irrefl u) (hT_irrefl u)
  have hAB_disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun ⟨u, v⟩ hA hB => ?_
    exact hT_asym u v (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hB).2
  have hAB_card : B.card = A.card := by
    have hB_eq : B = A.image Prod.swap := by
      ext ⟨u, v⟩
      simp only [A, B, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
      exact ⟨fun h => ⟨v, u, h, rfl, rfl⟩, fun ⟨a, b, hab, ha, hb⟩ => ha ▸ hb ▸ hab⟩
    rw [hB_eq, Finset.card_image_of_injective _ Prod.swap_injective]
  have hA_card15 : A.card = 15 := by
    have hu := Finset.card_union_of_disjoint hAB_disj
    rw [hAB_union, hOff, hAB_card] at hu
    omega
  have hsum_out : ∑ v ∈ (Finset.univ : Finset (Fin 6)), (outSet v).card = 15 := by
    let fiber : Fin 6 → Finset (Fin 6 × Fin 6) := fun v => (outSet v).image fun u => (v, u)
    have hbi : (Finset.univ : Finset (Fin 6)).biUnion fiber = A := by
      ext ⟨v, u⟩
      simp only [fiber, outSet, A, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_image, Finset.mem_filter, Finset.mem_product, Prod.mk.injEq]
      exact ⟨fun ⟨v', ⟨u', hu', hv_eq, hu_eq⟩⟩ => hv_eq ▸ hu_eq ▸ hu',
        fun h => ⟨v, u, h, rfl, rfl⟩⟩
    have hdisj_f : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)) fiber := by
      intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      obtain ⟨u₁, -, rfl⟩ := Finset.mem_image.mp hp1
      obtain ⟨u₂, -, heq⟩ := Finset.mem_image.mp hp2
      exact (Prod.mk.inj heq).1.symm
    have hcard_f : ∀ v : Fin 6, (fiber v).card = (outSet v).card := fun v =>
      Finset.card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).2
    calc
      ∑ v ∈ (Finset.univ : Finset (Fin 6)), (outSet v).card =
          ∑ v ∈ (Finset.univ : Finset (Fin 6)), (fiber v).card :=
        Finset.sum_congr rfl fun v _ => (hcard_f v).symm
      _ = ((Finset.univ : Finset (Fin 6)).biUnion fiber).card :=
        (Finset.card_biUnion hdisj_f).symm
      _ = 15 := by rw [hbi, hA_card15]
  have hsum_choose : 12 ≤ ∑ v ∈ (Finset.univ : Finset (Fin 6)), ((outSet v).card).choose 2 := by
    have hle_each : ∀ v ∈ (Finset.univ : Finset (Fin 6)),
        4 * (outSet v).card ≤ 2 * ((outSet v).card).choose 2 + 6 := by
      intro v _
      have hcard6 : (outSet v).card ≤ 6 := by
        calc
          (outSet v).card ≤ Fintype.card (Fin 6) := Finset.card_le_univ _
          _ = 6 := Fintype.card_fin 6
      exact choose_two_lower_bound (outSet v).card (Finset.mem_range.mpr (by omega))
    have hsum_ineq := Finset.sum_le_sum hle_each
    rw [← Finset.mul_sum, hsum_out, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum_ineq
    omega
  let Trans3 : Finset (Finset (Fin 6)) :=
    ((Finset.univ : Finset (Fin 6)).powersetCard 3).filter fun S =>
      ∃ v ∈ S, ∀ u ∈ S, u ≠ v → T v u
  have hTrans3_card : 12 ≤ Trans3.card := by
    let F : Fin 6 → Finset (Finset (Fin 6)) :=
      fun v => ((outSet v).powersetCard 2).image (insert v)
    have hsub_T : (Finset.univ : Finset (Fin 6)).biUnion F ⊆ Trans3 := by
      intro S hS
      obtain ⟨v, -, hSF⟩ := Finset.mem_biUnion.mp hS
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hSF
      obtain ⟨hPsub, hPcard⟩ := Finset.mem_powersetCard.mp hP
      have hvP : v ∉ P := fun hv => hT_irrefl v (Finset.mem_filter.mp (hPsub hv)).2
      have hScard : (insert v P).card = 3 := by
        rw [Finset.card_insert_of_notMem hvP, hPcard]
      refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hScard⟩,
        v, Finset.mem_insert_self v P, ?_⟩
      intro u hu huv
      exact (Finset.mem_filter.mp (hPsub ((Finset.mem_insert.mp hu).resolve_left huv))).2
    have hdisj_F : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin 6)) : Set (Fin 6)) F := by
      intro v₁ _ v₂ _ hne
      refine Finset.disjoint_left.mpr fun S hS1 hS2 => ?_
      obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp hS1
      obtain ⟨P₂, hP₂, heq⟩ := Finset.mem_image.mp hS2
      have hP₁sub := (Finset.mem_powersetCard.mp hP₁).1
      have hP₂sub := (Finset.mem_powersetCard.mp hP₂).1
      have hv₂_mem : v₂ ∈ insert v₁ P₁ := heq ▸ Finset.mem_insert_self v₂ P₂
      have hv₁_mem : v₁ ∈ insert v₂ P₂ := heq.symm ▸ Finset.mem_insert_self v₁ P₁
      have h12 : T v₁ v₂ :=
        (Finset.mem_filter.mp (hP₁sub ((Finset.mem_insert.mp hv₂_mem).resolve_left hne.symm))).2
      have h21 : T v₂ v₁ :=
        (Finset.mem_filter.mp (hP₂sub ((Finset.mem_insert.mp hv₁_mem).resolve_left hne))).2
      exact hT_asym v₁ v₂ h12 h21
    have hcard_F : ∀ v : Fin 6, (F v).card = ((outSet v).card).choose 2 := by
      intro v
      have hinj :
          Set.InjOn (insert v) (((outSet v).powersetCard 2 : Finset (Finset (Fin 6))) :
            Set (Finset (Fin 6))) := by
        intro P₁ hP₁ P₂ hP₂ h_eq
        have hv1 : v ∉ P₁ := fun hv =>
          hT_irrefl v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hP₁).1 hv)).2
        have hv2 : v ∉ P₂ := fun hv =>
          hT_irrefl v (Finset.mem_filter.mp ((Finset.mem_powersetCard.mp hP₂).1 hv)).2
        ext z
        constructor
        · intro hz
          have hzne : z ≠ v := fun h => hv1 (h ▸ hz)
          exact (Finset.mem_insert.mp (h_eq ▸ Finset.mem_insert_of_mem hz)).resolve_left hzne
        · intro hz
          have hzne : z ≠ v := fun h => hv2 (h ▸ hz)
          exact (Finset.mem_insert.mp (h_eq.symm ▸ Finset.mem_insert_of_mem hz)).resolve_left hzne
      rw [Finset.card_image_of_injOn hinj, Finset.card_powersetCard]
    calc
      12 ≤ ∑ v ∈ (Finset.univ : Finset (Fin 6)), ((outSet v).card).choose 2 := hsum_choose
      _ = ∑ v ∈ (Finset.univ : Finset (Fin 6)), (F v).card :=
        Finset.sum_congr rfl fun v _ => (hcard_F v).symm
      _ = ((Finset.univ : Finset (Fin 6)).biUnion F).card :=
        (Finset.card_biUnion hdisj_F).symm
      _ ≤ Trans3.card := Finset.card_le_card hsub_T
  have hTrans3_acyc : ∀ S ∈ Trans3, IsAcyclicOn G (S : Set (Fin 6)) := by
    intro S hS
    obtain ⟨hSpow, v, hvS, hv_win⟩ := Finset.mem_filter.mp hS
    have hScard : S.card = 3 := (Finset.mem_powersetCard.mp hSpow).2
    refine isAcyclicOn_of_card_le_three ho hScard.le ?_
    rintro x hxS y hyS z hzS ⟨hxy, hyz, hzx⟩
    have hxy_ne : x ≠ y := fun h => ho x x (h ▸ hxy) (h ▸ hxy)
    have hyz_ne : y ≠ z := fun h => ho y y (h ▸ hyz) (h ▸ hyz)
    have hxz_ne : x ≠ z := fun h => ho x y hxy (h ▸ hyz)
    rcases mem_of_card_le_three hScard.le hxS hyS hzS hvS hxy_ne hyz_ne hxz_ne with
      rfl | rfl | rfl
    · exact hT_asym v z (hv_win z hzS hxz_ne.symm) (Or.inl hzx)
    · exact hT_asym v x (hv_win x hxS hxy_ne) (Or.inl hxy)
    · exact hT_asym v y (hv_win y hyS hyz_ne) (Or.inl hyz)
  let compl6 : Finset (Fin 6) → Finset (Fin 6) := fun S => Finset.univ \ S
  have hcompl_inv : ∀ S : Finset (Fin 6), compl6 (compl6 S) = S := by
    intro S
    ext x
    by_cases hx : x ∈ S <;> simp [compl6, hx]
  have hcompl_inj : Function.Injective compl6 := fun S₁ S₂ h => by
    rw [← hcompl_inv S₁, h, hcompl_inv S₂]
  let T₀ : Finset (Finset (Fin 6)) := Trans3.filter fun S => (0 : Fin 6) ∈ S
  let T₁ : Finset (Finset (Fin 6)) := Trans3.filter fun S => (0 : Fin 6) ∉ S
  have hT₀₁_card : T₀.card + T₁.card = Trans3.card := by
    have hunion : T₀ ∪ T₁ = Trans3 := by
      ext S
      simp only [T₀, T₁, Finset.mem_union, Finset.mem_filter]
      exact ⟨fun h => h.elim And.left And.left, fun h =>
        if h0 : (0 : Fin 6) ∈ S then Or.inl ⟨h, h0⟩ else Or.inr ⟨h, h0⟩⟩
    have hdisj : Disjoint T₀ T₁ :=
      Finset.disjoint_left.mpr fun S h0 h1 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h0).2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hT₀_sub : T₀ ⊆ Half := by
    intro S hS
    obtain ⟨hST, h0S⟩ := Finset.mem_filter.mp hS
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hST).1, h0S⟩
  have hT₁_sub : T₁.image compl6 ⊆ Half := by
    intro S hS
    obtain ⟨U, hUT₁, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨hUTrans, h0U⟩ := Finset.mem_filter.mp hUT₁
    have hUcard : U.card = 3 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hUTrans).1).2
    have hCcard : (compl6 U).card = 3 := by
      dsimp only [compl6]
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ,
        Fintype.card_fin, hUcard]
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hCcard⟩,
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h0U⟩⟩
  have hinter_ne : (T₀ ∩ T₁.image compl6).Nonempty := by
    have hu_le : (T₀ ∪ T₁.image compl6).card ≤ 10 := by
      rw [← hHalf]
      exact Finset.card_le_card (Finset.union_subset hT₀_sub hT₁_sub)
    have hcard_img : (T₁.image compl6).card = T₁.card :=
      Finset.card_image_of_injective _ hcompl_inj
    have hadd := Finset.card_union_add_card_inter T₀ (T₁.image compl6)
    exact Finset.card_pos.mp (by omega)
  obtain ⟨S, hS_inter⟩ := hinter_ne
  have hS_T₀ : S ∈ T₀ := (Finset.mem_inter.mp hS_inter).1
  obtain ⟨U, hU_T₁, hU_eq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp hS_inter).2
  have hS_acyc : IsAcyclicOn G (S : Set (Fin 6)) :=
    hTrans3_acyc S (Finset.mem_filter.mp hS_T₀).1
  have hSc_acyc : IsAcyclicOn G (compl6 S : Set (Fin 6)) := by
    have hU_acyc : IsAcyclicOn G (U : Set (Fin 6)) :=
      hTrans3_acyc U (Finset.mem_filter.mp hU_T₁).1
    have h_eq_U : compl6 S = U := by
      rw [← hU_eq, hcompl_inv]
    rwa [h_eq_U]
  refine ⟨fun x => if x ∈ S then 0 else 1, fun i => ?_⟩
  rcases (by have := i.isLt; omega : i.val = 0 ∨ i.val = 1) with hi0 | hi1
  · have hi : i = 0 := Fin.ext hi0
    subst hi
    have hset : {x : Fin 6 | (if x ∈ S then (0 : Fin 2) else 1) = 0} = (S : Set (Fin 6)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [hx]
    rwa [hset]
  · have hi : i = 1 := Fin.ext hi1
    subst hi
    have hset :
        {x : Fin 6 | (if x ∈ S then (0 : Fin 2) else 1) = 1} = (compl6 S : Set (Fin 6)) := by
      ext x
      by_cases hx : x ∈ S <;> simp [compl6, hx]
    rwa [hset]

/-- Every oriented graph on at most `6` vertices admits an acyclic `2`-coloring. -/
private lemma two_acyclic_of_card_le_six (V : Type) [Fintype V] (G : Digraph V)
    (ho : IsOriented G) (hV : Fintype.card V ≤ 6) :
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i} := by
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let emb : V → Fin 6 := fun v => Fin.castLE hV (eV v)
  have hemb_inj : Function.Injective emb := (Fin.castLE_injective hV).comp eV.injective
  let G₆ : Digraph (Fin 6) :=
    { Adj := fun i j => ∃ u v : V, emb u = i ∧ emb v = j ∧ G.Adj u v }
  have ho₆ : IsOriented G₆ := by
    rintro i j ⟨u, v, rfl, rfl, huv⟩ ⟨u', v', hu', hv', hu'v'⟩
    exact ho u v huv ((hemb_inj hv') ▸ (hemb_inj hu') ▸ hu'v')
  obtain ⟨c₆, hc₆⟩ := fin6_two_acyclic G₆ ho₆
  refine ⟨fun v => c₆ (emb v), fun i v hv hcyc => ?_⟩
  exact hc₆ i (emb v) hv
    (transGen_map emb (fun x y ⟨hx, hy, hxy⟩ => ⟨hx, hy, x, y, rfl, rfl, hxy⟩) hcyc)

/-- Every orientation of a bipartite underlying graph admits an acyclic `2`-coloring. -/
private lemma two_acyclic_of_bipartite {V : Type} {G : Digraph V} {c : V → Fin 2}
    (hc : ∀ u v, G.Adj u v → c u ≠ c v) :
    ∀ i, IsAcyclicOn G {x | c x = i} := by
  intro i v _ hcyc
  obtain ⟨w, ⟨hv_col, hw_col, hvw⟩, -⟩ := transGen_step hcyc
  exact hc v w hvw (hv_col.trans hw_col.symm)

/-- Li-Mohar (2017) Digirth-4 Theorem: every non-bipartite strongly connected planar oriented graph
on `7 ≤ Fintype.card V` vertices with minimum in- and out-degree at least `2` and no directed
`3`-cycles admits an acyclic `2`-coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    7 ≤ Fintype.card V →
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∀ u v w : V, ¬ (G.Adj u v ∧ G.Adj v w ∧ G.Adj w u)) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

/-- Directed-Triangle Neumann-Lara Core: every non-bipartite strongly connected planar oriented
graph on `7 ≤ Fintype.card V` vertices with minimum in- and out-degree at least `2` containing a
directed `3`-cycle admits an acyclic `2`-coloring. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : Digraph V),
    7 ≤ Fintype.card V →
    IsOriented G → IsPlanar (SimpleGraph.fromRel G.Adj) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj v a ∧ G.Adj v b) →
    (∀ v, ∃ a b, a ≠ b ∧ G.Adj a v ∧ G.Adj b v) →
    (¬ ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v) →
    (∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u) →
    ∃ c : V → Fin 2, ∀ i, IsAcyclicOn G {x | c x = i}

theorem main : H1 → H2 → OMA.R_opg_partitioning_planar_digraphs_R1.H4 := by
  intro h1 h2 V _ G ho hp hs hout hin
  by_cases hcard : Fintype.card V ≤ 6
  · exact two_acyclic_of_card_le_six V G ho hcard
  · by_cases hbip : ∃ c : V → Fin 2, ∀ u v, G.Adj u v → c u ≠ c v
    · obtain ⟨c, hc⟩ := hbip
      exact ⟨c, two_acyclic_of_bipartite hc⟩
    · have h7 : 7 ≤ Fintype.card V := by omega
      by_cases htri : ∃ u v w : V, G.Adj u v ∧ G.Adj v w ∧ G.Adj w u
      · exact h2 V G h7 ho hp hs hout hin hbip htri
      · refine h1 V G h7 ho hp hs hout hin hbip ?_
        intro u v w h3
        exact htri ⟨u, v, w, h3⟩

end OMA.R_opg_partitioning_planar_digraphs_R1_H4_R1
