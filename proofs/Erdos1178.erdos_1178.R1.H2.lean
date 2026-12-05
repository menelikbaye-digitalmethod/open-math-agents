import OMAReductions.R_Erdos1178_erdos_1178_R1

/-!
Choose a triple in every edge. Each triple is chosen at most twice, and three
distinct chosen triples on six vertices would give three original edges on
at most `6 + 3 * (r - 3)` vertices.

The three-uniform input is the Ruzsa–Szemerédi theorem. Its proof below uses
the shadow graph and triangle removal, as in the project's Erdős 716 proof.
-/

open Asymptotics Filter Finset SimpleGraph

namespace Erdos1178H2

variable {n r v : ℕ} {H : Finset (Finset (Fin n))}

/-- Three distinct edges covered by a small vertex set give a forbidden configuration. -/
private theorem containsThree {S a b c : Finset (Fin n)}
    (hv : v ≤ n) (hS : S.card ≤ v)
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (haS : a ⊆ S) (hbS : b ⊆ S) (hcS : c ⊆ S) :
    H.ContainsSubgraph v 3 := by
  obtain ⟨U, hSU, hU⟩ := exists_superset_card_eq hS (by simpa using hv)
  refine ⟨U, hU, two_lt_card.mpr ?_⟩
  exact ⟨a, mem_filter.mpr ⟨ha, haS.trans hSU⟩,
    b, mem_filter.mpr ⟨hb, hbS.trans hSU⟩,
    c, mem_filter.mpr ⟨hc, hcS.trans hSU⟩, hab, hac, hbc⟩

/-- Enlarging each of three subsets by at most `k` vertices adds at most `3 * k`
vertices to any set covering the three subsets. -/
private theorem coverExtensions {α : Type*} [DecidableEq α]
    {S a b c sa sb sc : Finset α} {k : ℕ}
    (ha : sa ⊆ S) (hb : sb ⊆ S) (hc : sc ⊆ S)
    (hka : (a \ sa).card ≤ k) (hkb : (b \ sb).card ≤ k) (hkc : (c \ sc).card ≤ k) :
    ∃ U : Finset α, U.card ≤ S.card + 3 * k ∧ a ⊆ U ∧ b ⊆ U ∧ c ⊆ U := by
  let U := S ∪ (a \ sa) ∪ (b \ sb) ∪ (c \ sc)
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · have h1 := card_union_le S (a \ sa)
    have h2 := card_union_le (S ∪ (a \ sa)) (b \ sb)
    have h3 := card_union_le (S ∪ (a \ sa) ∪ (b \ sb)) (c \ sc)
    dsimp [U]
    omega
  · intro x hx
    by_cases h : x ∈ sa
    · simp [U, ha h]
    · simp [U, hx, h]
  · intro x hx
    by_cases h : x ∈ sb
    · simp [U, hb h]
    · simp [U, hx, h]
  · intro x hx
    by_cases h : x ∈ sc
    · simp [U, hc h]
    · simp [U, hx, h]

private theorem le_configurationExtremalNumber {k w : ℕ}
    (hU : H.IsUniform k) (hfree : ¬ H.ContainsSubgraph w 3) :
    H.card ≤ Hypergraph.configurationExtremalNumber n k w 3 := by
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.le_sup
  simp only [mem_filter, mem_powerset]
  exact ⟨fun e he ↦ mem_powersetCard.mpr ⟨subset_univ e, hU e he⟩, hfree⟩

private theorem extremal_le_twice_three (hr : 3 ≤ r) (hn : (r - 2) * 3 + 3 ≤ n) :
    Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 ≤
      2 * Hypergraph.configurationExtremalNumber n 3 6 3 := by
  classical
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  apply Finset.sup_le
  intro H hH
  simp only [mem_filter] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hU : H.IsUniform r := fun e he ↦
    (mem_powersetCard.mp (mem_powerset.mp hH he)).2
  have hex (e : Finset (Fin n)) (he : e ∈ H) :
      ∃ t ⊆ e, t.card = 3 :=
    exists_subset_card_eq (by rw [hU e he]; exact hr)
  let pick (e : Finset (Fin n)) := if he : e ∈ H then (hex e he).choose else ∅
  have hpick {e : Finset (Fin n)} (he : e ∈ H) : pick e ⊆ e ∧ (pick e).card = 3 := by
    simpa only [pick, dif_pos he] using (hex e he).choose_spec
  have hrest {e : Finset (Fin n)} (he : e ∈ H) : (e \ pick e).card ≤ r - 3 := by
    rw [card_sdiff_of_subset (hpick he).1, hU e he, (hpick he).2]
  have liftThree {S a b c : Finset (Fin n)} (hS : S.card ≤ 6)
      (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hpa : pick a ⊆ S) (hpb : pick b ⊆ S) (hpc : pick c ⊆ S) : False := by
    obtain ⟨U, hUcard, haU, hbU, hcU⟩ :=
      coverExtensions hpa hpb hpc (hrest ha) (hrest hb) (hrest hc)
    exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)
  have hcount : H.card ≤ 2 * (H.image pick).card := by
    apply card_le_mul_card_image
    intro t ht
    have htc : t.card = 3 := by
      obtain ⟨e, he, rfl⟩ := mem_image.mp ht
      exact (hpick he).2
    by_contra! hmany
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
    obtain ⟨ha, hpa⟩ := mem_filter.mp ha
    obtain ⟨hb, hpb⟩ := mem_filter.mp hb
    obtain ⟨hc, hpc⟩ := mem_filter.mp hc
    exact liftThree (S := t) (by omega) ha hb hc hab hac hbc
      hpa.subset hpb.subset hpc.subset
  apply hcount.trans
  apply Nat.mul_le_mul_left
  change (H.image pick).card ≤ Hypergraph.configurationExtremalNumber n 3 6 3
  apply le_configurationExtremalNumber
  · intro t ht
    obtain ⟨e, he, rfl⟩ := mem_image.mp ht
    exact (hpick he).2
  · rintro ⟨S, hS, hmany⟩
    obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
    obtain ⟨ha, haS⟩ := mem_filter.mp ha
    obtain ⟨hb, hbS⟩ := mem_filter.mp hb
    obtain ⟨hc, hcS⟩ := mem_filter.mp hc
    obtain ⟨ea, hea, rfl⟩ := mem_image.mp ha
    obtain ⟨eb, heb, rfl⟩ := mem_image.mp hb
    obtain ⟨ec, hec, rfl⟩ := mem_image.mp hc
    exact liftThree hS.le hea heb hec (ne_of_apply_ne pick hab)
      (ne_of_apply_ne pick hac) (ne_of_apply_ne pick hbc) haS hbS hcS

/-- The shadow graph joins vertices whenever they belong to a common hyperedge. -/
private def shadow (H : Finset (Finset (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e
  symm := ⟨fun _ _ ⟨hne, e, he, hx, hy⟩ ↦ ⟨hne.symm, e, he, hy, hx⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- A pair in a triple leaves one vertex outside the pair. -/
private theorem card_sdiff_pair_le {e : Finset (Fin n)} {x y : Fin n}
    (he : e.card = 3) (hne : x ≠ y) (hx : x ∈ e) (hy : y ∈ e) :
    (e \ {x, y}).card ≤ 1 := by
  rw [card_sdiff_of_subset (by simp [insert_subset_iff, hx, hy]), he, card_pair hne]

private theorem shadow_triangles {hG : DecidableRel (shadow H).Adj}
    (hn : 6 ≤ n) (hU : H.IsUniform 3) (hfree : ¬ H.ContainsSubgraph 6 3) :
    (shadow H).cliqueFinset 3 ⊆ H := by
  classical
  intro T hT
  obtain ⟨x, y, z, ⟨hxy, a, ha, hxa, hya⟩, ⟨hxz, b, hb, hxb, hzb⟩,
    ⟨hyz, c, hc, hyc, hzc⟩, rfl⟩ := is3Clique_iff.mp (mem_cliqueFinset_iff.mp hT)
  let S : Finset (Fin n) := {x, y, z}
  have hS : S.card = 3 := card_eq_three.mpr ⟨x, y, z, hxy, hxz, hyz, rfl⟩
  have member {e : Finset (Fin n)} (he : e ∈ H)
      (hx : x ∈ e) (hy : y ∈ e) (hz : z ∈ e) : S ∈ H := by
    have hsub : S ⊆ e := by simp [S, insert_subset_iff, hx, hy, hz]
    rwa [eq_of_subset_of_card_le hsub (by rw [hS, hU e he])]
  by_cases hab : a = b
  · subst b
    exact member ha hxa hya hzb
  by_cases hac : a = c
  · subst c
    exact member ha hxa hya hzc
  by_cases hbc : b = c
  · subst c
    exact member hb hxb hyc hzb
  exfalso
  obtain ⟨U, hcard, haU, hbU, hcU⟩ := coverExtensions (S := S)
    (by simp [S] : ({x, y} : Finset (Fin n)) ⊆ S)
    (by simp [S] : ({x, z} : Finset (Fin n)) ⊆ S)
    (by simp [S] : ({y, z} : Finset (Fin n)) ⊆ S)
    (card_sdiff_pair_le (hU a ha) hxy hxa hya)
    (card_sdiff_pair_le (hU b hb) hxz hxb hzb)
    (card_sdiff_pair_le (hU c hc) hyz hyc hzc)
  exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)

private theorem pair_degree_le (hn : 6 ≤ n) (hU : H.IsUniform 3)
    (hfree : ¬ H.ContainsSubgraph 6 3) {x y : Fin n} (hne : x ≠ y) :
    (H.filter (fun e ↦ ({x, y} : Finset (Fin n)) ⊆ e)).card ≤ 2 := by
  classical
  by_contra! hmany
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := two_lt_card.mp hmany
  obtain ⟨ha, hpa⟩ := mem_filter.mp ha
  obtain ⟨hb, hpb⟩ := mem_filter.mp hb
  obtain ⟨hc, hpc⟩ := mem_filter.mp hc
  let S : Finset (Fin n) := {x, y}
  have hS : S.card = 2 := card_pair hne
  have hrest {e : Finset (Fin n)} (he : e ∈ H) (hse : S ⊆ e) :
      (e \ S).card ≤ 1 := by rw [card_sdiff_of_subset hse, hU e he, hS]
  obtain ⟨U, hcard, haU, hbU, hcU⟩ :=
    coverExtensions (S := S) (Subset.rfl) (Subset.rfl) (Subset.rfl)
      (hrest ha hpa) (hrest hb hpb) (hrest hc hpc)
  exact hfree (containsThree hn (by omega) ha hb hc hab hac hbc haU hbU hcU)

/-- Every original triple must lose a pair when the shadow graph is made triangle-free. -/
private theorem card_le_twice_removed {G' : SimpleGraph (Fin n)}
    [DecidableRel (shadow H).Adj] [DecidableRel G'.Adj]
    (hn : 6 ≤ n) (hU : H.IsUniform 3) (hfree : ¬ H.ContainsSubgraph 6 3)
    (htriangle : G'.CliqueFree 3) :
    H.card ≤ 2 * ((shadow H).edgeFinset \ G'.edgeFinset).card := by
  classical
  let lost := (shadow H).edgeFinset \ G'.edgeFinset
  have hex (e : Finset (Fin n)) (he : e ∈ H) : ∃ p ∈ lost, p ∈ e.sym2 := by
    have hbad : ¬ (e : Set (Fin n)).Pairwise G'.Adj := fun hp ↦
      htriangle e ⟨hp, hU e he⟩
    simp only [Set.Pairwise, mem_coe, not_forall] at hbad
    obtain ⟨x, hx, y, hy, hxy, hnG'⟩ := hbad
    refine ⟨s(x, y), mem_sdiff.mpr ⟨mem_edgeFinset.mpr ?_, ?_⟩, by simp [hx, hy]⟩
    · exact ⟨hxy, e, he, hx, hy⟩
    · exact fun hp ↦ hnG' (mem_edgeFinset.mp hp)
  let zeroVertex : Fin n := ⟨0, by omega⟩
  let dropPair (e : Finset (Fin n)) : Sym2 (Fin n) :=
    if he : e ∈ H then (hex e he).choose else s(zeroVertex, zeroVertex)
  have hd {e : Finset (Fin n)} (he : e ∈ H) :
      dropPair e ∈ lost ∧ dropPair e ∈ e.sym2 := by
    simpa only [dropPair, dif_pos he] using (hex e he).choose_spec
  apply card_le_mul_card_image_of_maps_to (fun e he ↦ (hd he).1)
  intro p hp
  induction p using Sym2.ind with
  | _ x y =>
    have hAdj : (shadow H).Adj x y := mem_edgeFinset.mp (mem_sdiff.mp hp).1
    have hne : x ≠ y := hAdj.1
    refine le_trans (card_le_card ?_) (pair_degree_le hn hU hfree hne)
    intro e he
    obtain ⟨he, hpe⟩ := mem_filter.mp he
    have hmem := hpe ▸ (hd he).2
    exact mem_filter.mpr ⟨he, by simpa [insert_subset_iff] using hmem⟩

/-- Ruzsa–Szemerédi for the Finset extremal number used by the target. -/
private theorem three_uniform :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ 2) := by
  classical
  rw [isLittleO_iff]
  intro ε hε
  let δ := triangleRemovalBound (ε / 2)
  have hδ : 0 < δ := triangleRemovalBound_pos (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
  filter_upwards [eventually_ge_atTop (max 6 N)] with n hn
  have hn₆ : 6 ≤ n := (le_max_left _ _).trans hn
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast (le_max_right 6 N).trans hn
  have hnδ : 1 < δ * n := by
    have h := (div_lt_iff₀ hδ).mp (hN.trans_le hnN)
    simpa only [mul_comm] using h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity),
    Hypergraph.configurationExtremalNumber, Hypergraph.extremalNumber]
  refine (Nat.cast_le.mpr (Finset.sup_le fun H hH ↦ Nat.le_floor ?_)).trans
    (Nat.floor_le (by positivity))
  simp only [mem_filter, mem_powerset] at hH
  obtain ⟨hH, hfree⟩ := hH
  have hU : H.IsUniform 3 := fun e he ↦ (mem_powersetCard.mp (hH he)).2
  let G := shadow H
  have hbound : H.card ≤ n ^ 2 := by
    have h := card_le_twice_removed hn₆ hU hfree (cliqueFree_bot (by decide))
    have hchoose : G.edgeFinset.card ≤ n.choose 2 := by
      simpa using G.card_edgeFinset_le_card_choose_two
    have hnchoose : 2 * n.choose 2 ≤ n ^ 2 := by
      rw [mul_comm, Nat.choose_two_right, sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    exact h.trans ((Nat.mul_le_mul_left 2 ((card_le_card (sdiff_subset)).trans hchoose)).trans hnchoose)
  have htri : ((G.cliqueFinset 3).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    exact_mod_cast (card_le_card (shadow_triangles hn₆ hU hfree)).trans hbound
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hsmall : ((G.cliqueFinset 3).card : ℝ) < δ * (n : ℝ) ^ 3 := by
    calc
      _ ≤ (n : ℝ) ^ 2 := htri
      _ < (δ * n) * (n : ℝ) ^ 2 := by
        simpa only [one_mul] using mul_lt_mul_of_pos_right hnδ (pow_pos hnpos 2)
      _ = _ := by ring
  obtain ⟨G', hle, _, hremoved, hfree'⟩ := G.triangle_removal (ε := ε / 2)
    (by simpa only [Fintype.card_fin] using hsmall)
  have hcount := card_le_twice_removed hn₆ hU hfree hfree'
  change H.card ≤ 2 * (G.edgeFinset \ G'.edgeFinset).card at hcount
  rw [card_sdiff_of_subset (edgeFinset_mono hle)] at hcount
  have hreal : (H.card : ℝ) ≤ 2 * ((G.edgeFinset.card : ℝ) - G'.edgeFinset.card) := by
    rw [← Nat.cast_sub (card_le_card (edgeFinset_mono hle))]
    exact_mod_cast hcount
  simp only [Fintype.card_fin, Nat.cast_pow] at hremoved
  linarith

end Erdos1178H2

theorem OMA.solution : OMA.R_Erdos1178_erdos_1178_R1.H2 := by
  intro r hr
  rw [isLittleO_iff]
  intro ε hε
  have h3 := (isLittleO_iff.mp Erdos1178H2.three_uniform) (c := ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop ((r - 2) * 3 + 3), h3] with n hn hsmall
  have hbound : (Hypergraph.configurationExtremalNumber n r ((r - 2) * 3 + 3) 3 : ℝ) ≤
      2 * (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ) := by
    exact_mod_cast Erdos1178H2.extremal_le_twice_three hr hn
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at hsmall ⊢
  linarith
