import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2

/-!
# Transversal triangles and intercalates

The three sides and the transversal support four triples, one point of each
color per triple. At most two such triples have any given supporting line.
Selecting one triple per line gives a partial Latin square. A configuration
survives when its four entries survive, and they have distinct supporting lines.
The surviving entries form an intercalate: a two-by-two subsquare in which the
two symbols alternate.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2

open EuclideanGeometry MvPolynomial SimpleGraph.TripartiteFromTriangles
open scoped Classical

/-- A choice from fibers of size at most two retains at least a sixteenth of
any family of requests prescribing one entry in each of four distinct fibers. -/
def H1 : Prop :=
  ∀ {α β ι : Type} (T : Finset α) (key : α → β) (C : Finset ι)
    (w : C → Fin 4 → α),
    (∀ k, (T.filter (fun t => key t = k)).card ≤ 2) →
    (∀ e j, w e j ∈ T) → (∀ e, Function.Injective (fun j => key (w e j))) →
    ∃ M ⊆ T, Set.InjOn key (M : Set α) ∧ ∃ D ⊆ C,
      C.card ≤ 16 * D.card ∧ ∀ e : C, (e : ι) ∈ D → ∀ j, w e j ∈ M

/-- Curve capture from a cubic number of intercalates in a partial Latin
square whose entries are collinear triples of points of three disjoint colors. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ W1 W2 W3 : Finset ℝ², Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
    N ≤ (W1 ∪ W2 ∪ W3).card → NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²) →
    ∀ M D : Finset (W1 × W2 × W3), ExplicitDisjoint M →
    (∀ t ∈ M, (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]) →
    η * ((W1 ∪ W2 ∪ W3).card : ℝ)^3 ≤ D.card →
    (∀ e ∈ D, e ∉ M ∧ ∃ x : W1, ∃ y : W2, ∃ z : W3,
      (e.1, e.2.1, z) ∈ M ∧ (x, e.2.1, e.2.2) ∈ M ∧
      (e.1, y, e.2.2) ∈ M ∧ (x, y, z) ∈ M) →
    ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
      c * ((W1 ∪ W2 ∪ W3).card : ℝ) ≤
        ((W1 ∪ W2 ∪ W3).filter (fun p => eval (fun i => p i) F = 0)).card

lemma line_cap {S : Finset ℝ²} (h : NonCollinearFor 5 (S : Set ℝ²)) (a b : ℝ²) :
    (S.filter (fun p => p ∈ line[ℝ, a, b])).card ≤ 4 := by
  by_contra! hlarge
  obtain ⟨P, hP, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hlarge)
  apply h (P : Set ℝ²) (Finset.coe_subset.mpr (hP.trans (Finset.filter_subset ..)))
    P.finite_toSet (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun p hp => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp (hP hp)).2
  exact ⟨t, by simpa [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add] using ht.symm⟩

lemma product_le_two {a b c : ℕ} (h : a + b + c ≤ 4) : a * (b * c) ≤ 2 := by
  by_cases ha : a = 0
  · simp [ha]
  by_cases hb : b = 0
  · simp [hb]
  by_cases hc : c = 0
  · simp [hc]
  have pairs : (a = 1 ∧ b = 1) ∨ (a = 1 ∧ c = 1) ∨ (b = 1 ∧ c = 1) := by omega
  rcases pairs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp_all <;> omega

lemma rainbow_fiber {W1 W2 W3 : Finset ℝ²} (d12 : Disjoint W1 W2)
    (d13 : Disjoint W1 W3) (d23 : Disjoint W2 W3)
    (cap : NonCollinearFor 5 ((W1 ∪ W2 ∪ W3 : Finset ℝ²) : Set ℝ²))
    (T : Finset (W1 × W2 × W3))
    (onLine : ∀ t ∈ T, (t.2.2 : ℝ²) ∈ line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)])
    (L : AffineSubspace ℝ ℝ²) :
    (T.filter (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = L)).card ≤ 2 := by
  classical
  let E := T.filter (fun t => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = L)
  change E.card ≤ 2
  obtain h | ⟨t, ht⟩ := E.eq_empty_or_nonempty
  · simp [h]
  let A := W1.filter (fun p => p ∈ L)
  let B := W2.filter (fun p => p ∈ L)
  let C := W3.filter (fun p => p ∈ L)
  have ab : Disjoint A B := d12.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have ac : Disjoint A C := d13.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have bc : Disjoint B C := d23.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have bound := line_cap cap (t.1 : ℝ²) (t.2.1 : ℝ²)
  rw [(Finset.mem_filter.mp ht).2, Finset.filter_union, Finset.filter_union] at bound
  change (A ∪ B ∪ C).card ≤ 4 at bound
  rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨ac, bc⟩),
    Finset.card_union_of_disjoint ab] at bound
  let coords := fun v : W1 × W2 × W3 => ((v.1 : ℝ²), (v.2.1 : ℝ²), (v.2.2 : ℝ²))
  have incl : Set.MapsTo coords (E : Set _) (↑(A ×ˢ (B ×ˢ C)) : Set _) := by
    intro v hv
    obtain ⟨hvT, hL⟩ := Finset.mem_filter.mp hv
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨v.1.property, hL ▸ left_mem_affineSpan_pair ..⟩,
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨v.2.1.property, hL ▸ right_mem_affineSpan_pair ..⟩,
        Finset.mem_filter.mpr ⟨v.2.2.property, hL ▸ onLine v hvT⟩⟩⟩
  have inj : Function.Injective coords := by
    intro u v huv
    exact Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (Prod.ext
      (Subtype.ext (congrArg (fun t => t.2.1) huv)) (Subtype.ext (congrArg (fun t => t.2.2) huv)))
  have count := Finset.card_le_card_of_injOn coords incl inj.injOn
  rw [Finset.card_product, Finset.card_product] at count
  exact count.trans (product_le_two bound)

lemma four_keys {β : Type} {k : Fin 4 → β}
    (h01 : k 0 ≠ k 1) (h02 : k 0 ≠ k 2) (h03 : k 0 ≠ k 3)
    (h12 : k 1 ≠ k 2) (h13 : k 1 ≠ k 3) (h23 : k 2 ≠ k 3) : Function.Injective k := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | rfl | solve_by_elim [False.elim, Ne.symm]

lemma pasch_sides {a b c x y : ℝ²} (hxb : x ≠ b) (hay : a ≠ y) (hab : a ≠ b)
    (hxc : x ≠ c) (hyc : y ≠ c) (hn : c ∉ line[ℝ, a, b])
    (hx : x ∈ line[ℝ, b, c]) (hy : y ∈ line[ℝ, a, c]) :
    c ∈ line[ℝ, x, b] ∧ c ∈ line[ℝ, a, y] ∧
    Function.Injective (![line[ℝ, a, b], line[ℝ, x, b], line[ℝ, a, y], line[ℝ, x, y]] :
      Fin 4 → AffineSubspace ℝ ℝ²) := by
  have xb : line[ℝ, x, b] = line[ℝ, b, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hx (left_mem_affineSpan_pair ..) hxb
  have ay : line[ℝ, a, y] = line[ℝ, a, c] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..) hy hay
  have ab_bc : line[ℝ, a, b] ≠ line[ℝ, b, c] := fun h => hn (h ▸ right_mem_affineSpan_pair ..)
  have ab_ac : line[ℝ, a, b] ≠ line[ℝ, a, c] := fun h => hn (h ▸ right_mem_affineSpan_pair ..)
  have bc_ac : line[ℝ, b, c] ≠ line[ℝ, a, c] := by
    intro h
    exact ab_ac (affineSpan_pair_eq_of_mem_of_mem_of_ne (left_mem_affineSpan_pair ..)
      (h ▸ left_mem_affineSpan_pair ℝ b c) hab)
  have xy_ab : line[ℝ, x, y] ≠ line[ℝ, a, b] := by
    intro h
    exact ab_bc (xb.symm.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hxb)).symm
  have xy_bc : line[ℝ, x, y] ≠ line[ℝ, b, c] := by
    intro h
    have yc : line[ℝ, y, c] = line[ℝ, a, c] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hy (right_mem_affineSpan_pair ..) hyc
    exact bc_ac ((affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ right_mem_affineSpan_pair ℝ x y) (right_mem_affineSpan_pair ℝ b c) hyc).symm.trans yc)
  have xy_ac : line[ℝ, x, y] ≠ line[ℝ, a, c] := by
    intro h
    have xc : line[ℝ, x, c] = line[ℝ, b, c] :=
      affineSpan_pair_eq_of_mem_of_mem_of_ne hx (right_mem_affineSpan_pair ..) hxc
    exact bc_ac (xc.symm.trans (affineSpan_pair_eq_of_mem_of_mem_of_ne
      (h ▸ left_mem_affineSpan_pair ..) (right_mem_affineSpan_pair ..) hxc))
  refine ⟨xb ▸ right_mem_affineSpan_pair .., ay ▸ right_mem_affineSpan_pair .., ?_⟩
  simpa only [xb, ay] using (four_keys
    (k := ![line[ℝ, a, b], line[ℝ, b, c], line[ℝ, a, c], line[ℝ, x, y]])
    ab_bc ab_ac xy_ab.symm bc_ac xy_bc.symm xy_ac.symm)

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.H1 := by
  classical
  intro prune capture δ hδ
  obtain ⟨d, c, hc, N, hN⟩ := capture (δ / 16) (by positivity)
  refine ⟨d, c, hc, N, ?_⟩
  intro W1 W2 W3 d12 d13 d23 hsize hcap C hdense hC
  let key := fun t : W1 × W2 × W3 => line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)]
  let T := Finset.univ.filter (fun t : W1 × W2 × W3 => (t.2.2 : ℝ²) ∈ key t)
  have onLine : ∀ t ∈ T, (t.2.2 : ℝ²) ∈ key t := fun _ ht => (Finset.mem_filter.mp ht).2
  choose x y z hx hy hz ht using fun e : C => (hC e.val e.property).2
  let w := fun e : C => ![(e.val.1, e.val.2.1, z e), (x e, e.val.2.1, e.val.2.2),
    (e.val.1, y e, e.val.2.2), (x e, y e, z e)]
  have sides (e : C) := pasch_sides
    (a := (e.val.1 : ℝ²)) (b := (e.val.2.1 : ℝ²)) (c := (e.val.2.2 : ℝ²))
    (x := (x e : ℝ²)) (y := (y e : ℝ²))
    (fun eq => Finset.disjoint_left.mp d12 (x e).property (eq ▸ e.val.2.1.property))
    (fun eq => Finset.disjoint_left.mp d12 e.val.1.property (eq ▸ (y e).property))
    (fun eq => Finset.disjoint_left.mp d12 e.val.1.property (eq ▸ e.val.2.1.property))
    (fun eq => Finset.disjoint_left.mp d13 (x e).property (eq ▸ e.val.2.2.property))
    (fun eq => Finset.disjoint_left.mp d23 (y e).property (eq ▸ e.val.2.2.property))
    (hC e.val e.property).1 (hx e) (hy e)
  have entries (e : C) (j : Fin 4) : w e j ∈ T := by
    apply Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    fin_cases j
    · exact hz e
    · exact (sides e).1
    · exact (sides e).2.1
    · exact ht e
  have distinct (e : C) : Function.Injective (fun j => key (w e j)) := by
    intro i j hij
    apply @(sides e).2.2 i j
    fin_cases i <;> fin_cases j <;> exact hij
  obtain ⟨M, hMT, hkey, D, hDC, hcount, keep⟩ :=
    prune T key C w (rainbow_fiber d12 d13 d23 hcap T onLine) entries distinct
  have hM : ∀ t ∈ M, (t.2.2 : ℝ²) ∈ key t := fun t ht => onLine t (hMT ht)
  apply hN W1 W2 W3 d12 d13 d23 hsize hcap M D
    (OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2.pair_uniqueness d13 d23 hM hkey) hM
  · have hcountR : (C.card : ℝ) ≤ 16 * D.card := by exact_mod_cast hcount
    linarith
  · intro e he
    let i : C := ⟨e, hDC he⟩
    refine ⟨fun h => (hC e i.property).1 (hM e h), x i, y i, z i,
      keep i he 0, keep i he 1, keep i he 2, keep i he 3⟩

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R2_H1_R2
