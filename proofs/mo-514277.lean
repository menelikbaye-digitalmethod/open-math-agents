import OMAStatements.S_mo_514277

/-!
The complement of the nine-cycle is the required graph. A clique is disjoint
from its cyclic translate, which bounds the number of singleton branch sets
in any clique minor. Explicit branch sets attain the bound and give a larger
minor after one adds a missing edge.
-/

open OMA.S_mo_514277

namespace MO514277Proof

private abbrev V := Fin 9

private def cycleAdj (x y : V) : Prop :=
  (x.val + 1) % 9 = y.val ∨ (y.val + 1) % 9 = x.val

private instance : DecidableRel cycleAdj := fun x y =>
  inferInstanceAs (Decidable ((x.val + 1) % 9 = y.val ∨ (y.val + 1) % 9 = x.val))

private def G : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ cycleAdj x y
  symm := ⟨by
    intro x y h
    refine ⟨h.1.symm, ?_⟩
    simpa only [cycleAdj, or_comm] using h.2⟩
  loopless := ⟨by intro x h; exact h.1 rfl⟩

private instance : DecidableRel G.Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ ¬ cycleAdj x y))

private def next (x : V) : V := ⟨(x.val + 1) % 9, by omega⟩

private theorem next_injective : Function.Injective next := by decide +kernel

private theorem next_not_adj : ∀ x : V, x ≠ next x ∧ ¬ G.Adj x (next x) := by decide +kernel

/-- A clique and its one-step cyclic translate are disjoint. -/
private theorem clique_le_four (S : Finset V)
    (hc : ∀ x y : V, x ∈ S → y ∈ S → x ≠ y → G.Adj x y) : S.card ≤ 4 := by
  have hd : Disjoint S (S.image next) := by
    refine Finset.disjoint_left.mpr ?_
    intro y hy him
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp him
    exact (next_not_adj x).2 (hc x (next x) hx hy (next_not_adj x).1)
  have h := Finset.card_le_univ (S ∪ S.image next)
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ next_injective,
    Fintype.card_fin] at h
  omega

private theorem three_contact :
    ∀ x y z : V, x ≠ y → x ≠ z → y ≠ z → G.Adj x y ∨ G.Adj x z ∨ G.Adj y z := by
  decide +kernel

private theorem independent_le_two (S : Finset V) (h : 3 ≤ S.card) :
    ∃ x y : V, x ∈ S ∧ y ∈ S ∧ G.Adj x y := by
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp (by omega : 2 < S.card)
  rcases three_contact x y z hxy hxz hyz with hadj | hadj | hadj
  · exact ⟨x, y, hx, hy, hadj⟩
  · exact ⟨x, z, hx, hz, hadj⟩
  · exact ⟨y, z, hy, hz, hadj⟩

private theorem not_four_colors : ¬ G.Colorable 4 := by
  rintro ⟨c⟩
  have hcard (i : Fin 4) : (Finset.univ.filter (fun v : V => c v = i)).card ≤ 2 := by
    by_contra! h
    obtain ⟨x, y, hx, hy, hxy⟩ := independent_le_two (Finset.univ.filter (fun v : V => c v = i)) (by omega)
    have hxc : c x = i := (Finset.mem_filter.mp hx).2
    have hyc : c y = i := (Finset.mem_filter.mp hy).2
    exact c.valid hxy (hxc.trans hyc.symm)
  have he : (9 : ℕ) = ∑ i : Fin 4, (Finset.univ.filter (fun v : V => c v = i)).card := by
    simpa using (Finset.card_eq_sum_card_fiberwise (f := fun v : V => c v)
      (s := Finset.univ) (t := Finset.univ) (by intro; simp))
  have hp : (∑ i : Fin 4, (Finset.univ.filter (fun v : V => c v = i)).card) ≤
      ∑ _i : Fin 4, (2 : ℕ) := Finset.sum_le_sum (fun i _ => hcard i)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
  omega

private def deleteColor (z x : V) : Fin 4 :=
  ⟨(((x.val + 17 - z.val) % 9) / 2) % 4, by omega⟩

private theorem delete_color_valid :
    ∀ z x y : V, x ≠ z → y ≠ z → G.Adj x y → deleteColor z x ≠ deleteColor z y := by
  decide +kernel

private theorem vertex_critical (z : V) :
    (G.induce {x : V | x ≠ z}).chromaticNumber < G.chromaticNumber := by
  have h : (G.induce {x : V | x ≠ z}).Colorable 4 := by
    refine ⟨SimpleGraph.Coloring.mk (fun x => deleteColor z x.val) ?_⟩
    intro x y hxy
    exact delete_color_valid _ _ _ x.property y.property hxy
  have hle := SimpleGraph.chromaticNumber_le_iff_colorable.mpr h
  have hlt : (4 : ℕ∞) < G.chromaticNumber :=
    lt_of_not_ge (fun hf => not_four_colors (SimpleGraph.chromaticNumber_le_iff_colorable.mp hf))
  exact hle.trans_lt hlt

private theorem induced_connected {H : SimpleGraph V} {S : Finset V} (hne : S.Nonempty)
    (hc : ∀ x y : V, x ∈ S → y ∈ S → x ≠ y → H.Adj x y) :
    (H.induce (S : Set V)).Connected := by
  obtain ⟨u, hu⟩ := hne
  refine (SimpleGraph.connected_iff_exists_forall_reachable (H.induce (S : Set V))).mpr ⟨⟨u, hu⟩, ?_⟩
  intro v
  by_cases h : u = v.val
  · have he : (⟨u, hu⟩ : (S : Set V)) = v := Subtype.ext h
    rw [he]
  · exact SimpleGraph.Adj.reachable (G := H.induce (S : Set V)) (hc u v.val hu v.property h)

private def six : Fin 6 → Finset V := ![{0}, {2}, {4}, {1, 5}, {3, 7}, {6, 8}]

private theorem six_internal :
    ∀ i : Fin 6, (six i).Nonempty ∧
      ∀ x y : V, x ∈ six i → y ∈ six i → x ≠ y → G.Adj x y := by
  decide +kernel

private theorem six_contacts :
    ∀ i j : Fin 6, i ≠ j → Disjoint (six i) (six j) ∧
      ∃ x : V, x ∈ six i ∧ ∃ y : V, y ∈ six j ∧ G.Adj x y := by
  decide +kernel

private theorem six_mem : 6 ∈ cliqueMinorOrders G :=
  ⟨six, fun i => induced_connected (six_internal i).1 (six_internal i).2, six_contacts⟩

private theorem minor_order_le_six {k : ℕ} (hk : k ∈ cliqueMinorOrders G) : k ≤ 6 := by
  obtain ⟨B, hconn, hcontact⟩ := hk
  let I := (Finset.univ : Finset (Fin k)).filter (fun i => (B i).card = 1)
  let S := I.biUnion B
  have hpair (t : Finset (Fin k)) : Set.PairwiseDisjoint (↑t : Set (Fin k)) B := by
    intro i _ j _ hij
    exact (hcontact i j hij).1
  have hI (i : Fin k) (hi : i ∈ I) : (B i).card = 1 := (Finset.mem_filter.mp hi).2
  have hS : S.card = I.card := by
    change (I.biUnion B).card = I.card
    rw [Finset.card_biUnion (hpair I)]
    simp only [Finset.sum_const_nat (m := 1) hI, mul_one]
  have hc : ∀ x y : V, x ∈ S → y ∈ S → x ≠ y → G.Adj x y := by
    intro x y hx hy hne
    obtain ⟨i, hi, hxi⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
    have hxi' := Finset.card_le_one.mp (hI i hi).le
    have hyj' := Finset.card_le_one.mp (hI j hj).le
    have hij : i ≠ j := by
      intro he
      subst j
      exact hne (hxi' x hxi y hyj)
    obtain ⟨u, hu, v, hv, hadj⟩ := (hcontact i j hij).2
    simpa only [hxi' u hu x hxi, hyj' v hv y hyj] using hadj
  have hSmall : I.card ≤ 4 := hS ▸ clique_le_four S hc
  have htotal : ∑ i : Fin k, (B i).card ≤ 9 := by
    rw [← Finset.card_biUnion (hpair Finset.univ)]
    exact Finset.card_le_univ _
  have hpos (i : Fin k) : 0 < (B i).card := by
    have hin := (hconn i).nonempty
    obtain ⟨x⟩ := hin
    exact Finset.card_pos.mpr ⟨x.val, x.property⟩
  have hsum : 2 * k ≤ (∑ i : Fin k, (B i).card) + I.card := by
    calc
      2 * k = ∑ _i : Fin k, 2 := by simp [smul_eq_mul, Nat.mul_comm]
      _ ≤ ∑ i : Fin k, ((B i).card + if (B i).card = 1 then 1 else 0) := by
        apply Finset.sum_le_sum
        intro i _
        have hp := hpos i
        split <;> omega
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        simp [I]
  omega

private def sevenBase : Fin 7 → Finset V := ![{0}, {2}, {4}, {6}, {8}, {1, 5}, {3, 7}]

private def rotate (r x : V) : V := ⟨(x.val + r.val) % 9, by omega⟩

private def alignment (u v : V) : V := if (u.val + 1) % 9 = v.val then v else u

private def seven (u v : V) (i : Fin 7) : Finset V :=
  (sevenBase i).image (rotate (alignment u v))

private theorem rotate_injective : ∀ r : V, Function.Injective (rotate r) := by decide +kernel

private theorem rotate_adj : ∀ r x y : V, G.Adj (rotate r x) (rotate r y) ↔ G.Adj x y := by
  decide +kernel

private theorem alignment_ends : ∀ u v : V, u ≠ v → ¬ G.Adj u v →
    rotate (alignment u v) 8 = u ∧ rotate (alignment u v) 0 = v ∨
    rotate (alignment u v) 8 = v ∧ rotate (alignment u v) 0 = u := by
  decide +kernel

private def augmentedAdj (u v x y : V) : Prop :=
  G.Adj x y ∨ x = u ∧ y = v ∨ x = v ∧ y = u

private instance (u v : V) : DecidableRel (augmentedAdj u v) := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∨ x = u ∧ y = v ∨ x = v ∧ y = u))

private theorem augmented_of_rel {u v x y : V} (huv : u ≠ v) (h : augmentedAdj u v x y) :
    (G ⊔ SimpleGraph.edge u v).Adj x y := by
  apply (SimpleGraph.sup_adj _ _ _ _).mpr
  rcases h with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl h
  · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩)
  · exact Or.inr ((SimpleGraph.edge_adj _ _ _ _).mpr ⟨Or.inr ⟨rfl, rfl⟩, huv.symm⟩)

private theorem seven_base_internal :
    ∀ i : Fin 7, (sevenBase i).Nonempty ∧
      ∀ x y : V, x ∈ sevenBase i → y ∈ sevenBase i → x ≠ y → G.Adj x y := by
  decide +kernel

private theorem seven_base_contacts :
    ∀ i j : Fin 7, i ≠ j → Disjoint (sevenBase i) (sevenBase j) ∧
        ∃ x : V, x ∈ sevenBase i ∧ ∃ y : V, y ∈ sevenBase j ∧ augmentedAdj 8 0 x y := by
  decide +kernel

private theorem seven_internal (u v : V) (i : Fin 7) : (seven u v i).Nonempty ∧
    ∀ x y : V, x ∈ seven u v i → y ∈ seven u v i → x ≠ y → G.Adj x y := by
  obtain ⟨hin, hcomplete⟩ := seven_base_internal i
  refine ⟨hin.image _, ?_⟩
  intro x y hx hy hxy
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
  exact (rotate_adj _ _ _).mpr (hcomplete x' y' hx' hy' (fun h => hxy (congrArg _ h)))

private theorem seven_contacts (u v : V) (hne : u ≠ v) (hn : ¬ G.Adj u v)
    (i j : Fin 7) (hij : i ≠ j) : Disjoint (seven u v i) (seven u v j) ∧
      ∃ x : V, x ∈ seven u v i ∧ ∃ y : V, y ∈ seven u v j ∧ augmentedAdj u v x y := by
  obtain ⟨hd, x, hx, y, hy, hxy⟩ := seven_base_contacts i j hij
  refine ⟨?_, _, Finset.mem_image_of_mem _ hx, _, Finset.mem_image_of_mem _ hy, ?_⟩
  · refine Finset.disjoint_left.mpr ?_
    intro w hwi hwj
    obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hwi
    obtain ⟨q, hq, heq'⟩ := Finset.mem_image.mp hwj
    have he : p = q := rotate_injective _ (heq.trans heq'.symm)
    exact Finset.disjoint_left.mp hd hp (he.symm ▸ hq)
  · have hab := alignment_ends u v hne hn
    rcases hxy with h | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ((rotate_adj _ _ _).mpr h)
    · exact Or.inr hab
    · exact Or.inr (hab.elim (fun h => Or.inr ⟨h.2, h.1⟩) (fun h => Or.inl ⟨h.2, h.1⟩))

private theorem seven_mem {u v : V} (hne : u ≠ v) (hn : ¬ G.Adj u v) :
    7 ∈ cliqueMinorOrders (G ⊔ SimpleGraph.edge u v) := by
  refine ⟨seven u v, ?_, ?_⟩
  · intro i
    obtain ⟨hin, hcomplete⟩ := seven_internal u v i
    exact induced_connected hin (fun x y hx hy hh =>
      (SimpleGraph.sup_adj _ _ _ _).mpr (Or.inl (hcomplete x y hx hy hh)))
  · intro i j hij
    obtain ⟨hd, x, hx, y, hy, hxy⟩ := seven_contacts u v hne hn i j hij
    exact ⟨hd, x, hx, y, hy, augmented_of_rel hne hxy⟩

theorem witness :
    ∃ (n h : ℕ) (H : SimpleGraph (Fin n)),
      (∃ u v, u ≠ v ∧ ¬ H.Adj u v) ∧
      (∀ v : Fin n, (H.induce {u : Fin n | u ≠ v}).chromaticNumber < H.chromaticNumber) ∧
      IsGreatest (cliqueMinorOrders H) h ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v →
        ∃ h' ∈ cliqueMinorOrders (H ⊔ SimpleGraph.edge u v), h < h' := by
  exact ⟨9, 6, G, ⟨0, 1, by decide, by decide⟩, vertex_critical,
    ⟨six_mem, fun _ hx => minor_order_le_six hx⟩,
    fun _ _ hne hn => ⟨7, seven_mem hne hn, by decide⟩⟩

end MO514277Proof

theorem OMA.solution : type_of% @OMA.S_mo_514277.main :=
  MO514277Proof.witness
