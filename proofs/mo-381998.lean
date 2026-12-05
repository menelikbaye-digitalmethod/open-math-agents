import OMAStatements.S_mo_381998

-- Problem: mo-381998 (MathOverflow 381998, D. van der Zypen): a connected, non-complete,
-- vertex-critical graph in which adding any missing edge increases the Hadwiger number.
-- Witness: the complement of the 9-cycle. It is 5-chromatic and vertex-critical (colour classes
-- are cliques of C9, so of size at most 2; deleting a vertex leaves a path, which splits into 4
-- consecutive pairs). It has no K7 minor: 7 disjoint branch sets on 9 vertices include 5
-- singletons, which would be 5 pairwise non-consecutive vertices of C9. Adding the missing edge
-- {i, i+1} gives a K7 minor with branch sets {i}, {i+1}, {i+3}, {i+5}, {i+7}, {i+2, i+6},
-- {i+4, i+8}.

namespace OMA.Sol_mo_381998

open OMA.S_mo_381998

/-! Witness: the complement of the 9-cycle. -/

/-- Adjacency of the complement of the 9-cycle. -/
def adjB (x y : Fin 9) : Bool :=
  decide (x ≠ y) && (decide ((x.val + 1) % 9 ≠ y.val) && decide ((y.val + 1) % 9 ≠ x.val))

theorem adjB_symm : ∀ a b : Fin 9, adjB a b = true → adjB b a = true := by decide

theorem adjB_irrefl : ∀ a : Fin 9, ¬ adjB a a = true := by decide

def W : SimpleGraph (Fin 9) where
  Adj x y := adjB x y = true
  symm := ⟨adjB_symm⟩
  loopless := ⟨adjB_irrefl⟩

theorem W_adj (x y : Fin 9) : W.Adj x y ↔ adjB x y = true := Iff.rfl

theorem W_mid : ∀ w : Fin 9, ∃ m : Fin 9, adjB 0 m = true ∧ adjB m w = true := by decide

theorem W_conn : W.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun w => ?_⟩
  obtain ⟨m, h1, h2⟩ := W_mid w
  have r1 : W.Reachable 0 m := SimpleGraph.Adj.reachable ((W_adj 0 m).mpr h1)
  have r2 : W.Reachable m w := SimpleGraph.Adj.reachable ((W_adj m w).mpr h2)
  exact r1.trans r2

theorem W_ne_top : W ≠ ⊤ := by
  intro h
  have h1 : (⊤ : SimpleGraph (Fin 9)).Adj 0 1 := by
    rw [SimpleGraph.top_adj]; decide
  rw [← h] at h1
  exact (by decide : ¬ adjB 0 1 = true) ((W_adj 0 1).mp h1)

/-! Chromatic number. -/

theorem three_adj : ∀ a b c : Fin 9, a ≠ b → a ≠ c → b ≠ c →
    adjB a b = true ∨ adjB a c = true ∨ adjB b c = true := by decide

theorem W_not_col4 : ¬ W.Colorable 4 := by
  rintro ⟨C⟩
  obtain ⟨y, hy⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card (f := ⇑C) (n := 2) (by simp)
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.mp hy
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb hc
  rcases three_adj a b c hab hac hbc with h | h | h
  · exact C.valid ((W_adj a b).mpr h) (ha.trans hb.symm)
  · exact C.valid ((W_adj a c).mpr h) (ha.trans hc.symm)
  · exact C.valid ((W_adj b c).mpr h) (hb.trans hc.symm)

def colN (v x : Fin 9) : Fin 4 :=
  ⟨((x.val + 8 - v.val) % 9) / 2 % 4, Nat.mod_lt _ (by norm_num)⟩

theorem colN_valid : ∀ v x y : Fin 9, x ≠ v → y ≠ v → adjB x y = true →
    colN v x ≠ colN v y := by decide

theorem crit (v : Fin 9) :
    (W.induce ({v}ᶜ : Set (Fin 9))).chromaticNumber < W.chromaticNumber := by
  have h1 : (W.induce ({v}ᶜ : Set (Fin 9))).chromaticNumber ≤ (4 : ℕ) := by
    apply SimpleGraph.Colorable.chromaticNumber_le
    refine ⟨SimpleGraph.Coloring.mk (fun x => colN v x.val) ?_⟩
    intro a b hab
    have ha : a.val ≠ v := a.2
    have hb : b.val ≠ v := b.2
    exact colN_valid v a.val b.val ha hb hab
  have h2 : ¬ W.chromaticNumber ≤ (4 : ℕ) := fun h =>
    W_not_col4 (SimpleGraph.chromaticNumber_le_iff_colorable.mp h)
  exact lt_of_le_of_lt h1 (not_le.mp h2)

/-! Upper bound for the Hadwiger number of `W`. -/

theorem minor_le (G : SimpleGraph (Fin 9)) (t : ℕ) (h : HasCompleteMinor G t) : t ≤ 9 := by
  obtain ⟨B, hconn, hdisj, -⟩ := h
  have hne : ∀ i, ∃ x, x ∈ B i := fun i => by
    obtain ⟨x⟩ := (hconn i).nonempty
    exact ⟨x.1, x.2⟩
  choose r hr using hne
  have inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hd : Disjoint (B i) (B j) := hdisj hne
    exact Set.disjoint_left.mp hd (hr i) (by rw [hij]; exact hr j)
  have := Fintype.card_le_of_injective r inj
  simpa using this

theorem half_ne : ∀ x y : Fin 9, adjB x y = true → x.val / 2 ≠ y.val / 2 := by decide

theorem half_ne' : ∀ x y : Fin 9, adjB x y = true →
    ((x.val + 1) % 9) / 2 ≠ ((y.val + 1) % 9) / 2 := by decide

theorem half_eq : ∀ x : Fin 9, x.val / 2 = 4 → x = 8 := by decide

theorem half_eq' : ∀ x : Fin 9, ((x.val + 1) % 9) / 2 = 4 → x = 7 := by decide

theorem clique_small (S : Finset (Fin 9))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → adjB x y = true) : S.card ≤ 4 := by
  by_contra hcard
  have hcard' : 5 ≤ S.card := by omega
  have e1 : S.image (fun x : Fin 9 => x.val / 2) = Finset.range 5 := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
      have := x.isLt
      simp only [Finset.mem_range]
      omega
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      · exact hcard'
      · intro x hx y hy hxy
        by_contra hne
        exact half_ne x y (hS x hx y hy hne) hxy
  have e2 : S.image (fun x : Fin 9 => ((x.val + 1) % 9) / 2) = Finset.range 5 := by
    apply Finset.eq_of_subset_of_card_le
    · intro n hn
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hn
      simp only [Finset.mem_range]
      omega
    · rw [Finset.card_image_of_injOn, Finset.card_range]
      · exact hcard'
      · intro x hx y hy hxy
        by_contra hne
        exact half_ne' x y (hS x hx y hy hne) hxy
  have m1 : (4 : ℕ) ∈ S.image (fun x : Fin 9 => x.val / 2) := by
    rw [e1]; simp
  have m2 : (4 : ℕ) ∈ S.image (fun x : Fin 9 => ((x.val + 1) % 9) / 2) := by
    rw [e2]; simp
  obtain ⟨x, hx, hx4⟩ := Finset.mem_image.mp m1
  obtain ⟨y, hy, hy4⟩ := Finset.mem_image.mp m2
  have hx8 : x = 8 := half_eq x hx4
  have hy7 : y = 7 := half_eq' y hy4
  subst hx8
  subst hy7
  exact (by decide : ¬ adjB 8 7 = true) (hS 8 hx 7 hy (by decide))

theorem no_big_minor (t : ℕ) (h : HasCompleteMinor W t) : t ≤ 6 := by
  classical
  by_contra ht
  have ht' : 7 ≤ t := by omega
  obtain ⟨B, hconn, hdisj, hadj⟩ := h
  have hne : ∀ i, ∃ x, x ∈ B i := fun i => by
    obtain ⟨x⟩ := (hconn i).nonempty
    exact ⟨x.1, x.2⟩
  choose r hr using hne
  have inj : Function.Injective r := by
    intro i j hij
    by_contra hne
    have hd : Disjoint (B i) (B j) := hdisj hne
    exact Set.disjoint_left.mp hd (hr i) (by rw [hij]; exact hr j)
  obtain ⟨F, hF⟩ : ∃ F : Fin t → Finset (Fin 9), ∀ i x, x ∈ F i ↔ x ∈ B i :=
    ⟨fun i => Finset.univ.filter (fun x => x ∈ B i), fun i x => by simp⟩
  have hsum : ∑ i, (F i).card ≤ 9 := by
    have hd : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).PairwiseDisjoint F := by
      intro i _ j _ hij
      show Disjoint (F i) (F j)
      rw [Finset.disjoint_left]
      intro x hx hx'
      have hd : Disjoint (B i) (B j) := hdisj hij
      exact Set.disjoint_left.mp hd ((hF i x).mp hx) ((hF j x).mp hx')
    rw [← Finset.card_biUnion hd]
    exact le_of_le_of_eq (Finset.card_le_univ _) (Fintype.card_fin 9)
  have hpos : ∀ i, 1 ≤ (F i).card := fun i =>
    Finset.card_pos.mpr ⟨r i, (hF i _).mpr (hr i)⟩
  have hS1 : 5 ≤ (Finset.univ.filter (fun i : Fin t => (F i).card = 1)).card := by
    have key : ∀ i, 2 ≤ (F i).card + (if (F i).card = 1 then 1 else 0) := by
      intro i
      have := hpos i
      split_ifs <;> omega
    have h2 : ∑ _i : Fin t, 2 ≤ ∑ i, ((F i).card + (if (F i).card = 1 then 1 else 0)) :=
      Finset.sum_le_sum (fun i _ => key i)
    rw [Finset.sum_add_distrib, ← Finset.card_filter] at h2
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h2
    omega
  have hsing : ∀ i, (F i).card = 1 → ∀ x ∈ B i, x = r i := by
    intro i hi x hx
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hi
    have h1 : x ∈ F i := (hF i x).mpr hx
    have h2 : r i ∈ F i := (hF i _).mpr (hr i)
    rw [ha, Finset.mem_singleton] at h1 h2
    rw [h1, h2]
  have hScard : 5 ≤ ((Finset.univ.filter (fun i : Fin t => (F i).card = 1)).image r).card := by
    rw [Finset.card_image_of_injective _ inj]
    exact hS1
  have hclique : ∀ x ∈ (Finset.univ.filter (fun i : Fin t => (F i).card = 1)).image r,
      ∀ y ∈ (Finset.univ.filter (fun i : Fin t => (F i).card = 1)).image r,
      x ≠ y → adjB x y = true := by
    intro x hx y hy hxy
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hi' := (Finset.mem_filter.mp hi).2
    have hj' := (Finset.mem_filter.mp hj).2
    have hij : i ≠ j := fun h => hxy (by rw [h])
    obtain ⟨x', hx', y', hy', hxy'⟩ := hadj i j hij
    rw [hsing i hi' x' hx', hsing j hj' y' hy'] at hxy'
    exact (W_adj _ _).mp hxy'
  have := clique_small _ hclique
  omega

/-! A `K₇` minor after adding any missing edge. -/

def cls (d : ℕ) : ℕ :=
  if d = 0 then 0 else if d = 1 then 1 else if d = 3 then 2 else if d = 5 then 3
  else if d = 7 then 4 else if d = 2 then 5 else if d = 6 then 5 else 6

def base (v w : Fin 9) : Fin 9 := if (v.val + 1) % 9 = w.val then v else w

def off (v w x : Fin 9) : ℕ := cls ((x.val + 9 - (base v w).val) % 9)

def adjP (v w x y : Fin 9) : Bool :=
  adjB x y ||
    (decide (x ≠ y) && ((decide (x = v) && decide (y = w)) || (decide (x = w) && decide (y = v))))

theorem adjP_iff (v w x y : Fin 9) :
    (W ⊔ SimpleGraph.edge v w).Adj x y ↔ adjP v w x y = true := by
  rw [SimpleGraph.sup_adj, SimpleGraph.edge_adj, W_adj]
  simp only [adjP, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  tauto

set_option maxRecDepth 100000 in
theorem cross : ∀ v w : Fin 9, v ≠ w → adjB v w = false → ∀ k l : Fin 7, k ≠ l →
    ∃ x : Fin 9, off v w x = k.val ∧ ∃ y : Fin 9, off v w y = l.val ∧ adjP v w x y = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem centre : ∀ v w : Fin 9, v ≠ w → adjB v w = false → ∀ k : Fin 7,
    ∃ a : Fin 9, off v w a = k.val ∧
      ∀ x : Fin 9, off v w x = k.val → x = a ∨ adjP v w a x = true := by
  decide +kernel

theorem big_minor (v w : Fin 9) (hvw : v ≠ w) (hn : ¬ W.Adj v w) :
    HasCompleteMinor (W ⊔ SimpleGraph.edge v w) 7 := by
  have hb : adjB v w = false := by
    cases h : adjB v w
    · rfl
    · exact absurd ((W_adj v w).mpr h) hn
  refine ⟨fun k => {x | off v w x = k.val}, ?_, ?_, ?_⟩
  · intro k
    obtain ⟨a, ha, hall⟩ := centre v w hvw hb k
    rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨a, ha⟩, ?_⟩
    rintro ⟨x, hx⟩
    rcases hall x hx with h | h
    · subst h
      exact SimpleGraph.Reachable.refl _
    · exact SimpleGraph.Adj.reachable ((adjP_iff v w a x).mpr h)
  · intro k l hkl
    show Disjoint {x | off v w x = k.val} {x | off v w x = l.val}
    rw [Set.disjoint_left]
    intro x (hx : off v w x = k.val) (hx' : off v w x = l.val)
    exact hkl (Fin.ext (hx.symm.trans hx'))
  · intro k l hkl
    obtain ⟨x, hx, y, hy, hxy⟩ := cross v w hvw hb k l hkl
    exact ⟨x, hx, y, hy, (adjP_iff v w x y).mpr hxy⟩

end OMA.Sol_mo_381998

open OMA.S_mo_381998 OMA.Sol_mo_381998 in
theorem OMA.solution : type_of% @OMA.S_mo_381998.main := by
  refine ⟨9, W, W_conn, W_ne_top, crit, fun v w hvw hn => ?_⟩
  have h1 : hadwigerNumber W ≤ 6 := by
    unfold hadwigerNumber
    exact csSup_le' (fun t ht => no_big_minor t ht)
  have h2 : 7 ≤ hadwigerNumber (W ⊔ SimpleGraph.edge v w) := by
    unfold hadwigerNumber
    exact le_csSup ⟨9, fun t ht => minor_le _ t ht⟩ (big_minor v w hvw hn)
  omega
