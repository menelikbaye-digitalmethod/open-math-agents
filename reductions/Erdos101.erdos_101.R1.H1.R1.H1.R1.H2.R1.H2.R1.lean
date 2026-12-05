import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1

/-!
# Coordinate-algebraic, ordered, linear-degree core reduction for 3-partite triple lines

We reduce `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H2` by proving unconditionally (`H1`)
that any quadratic family of non-vertical line-distinct collinear triples across three pairwise
disjoint planar point sets yields a dense 3-partite core `U1, U2, U3` and triple family `E` in
which:
1. Every triple `(p, q, r) ∈ E` has strictly increasing first coordinates `p 0 < q 0 < r 0`.
2. Affine collinearity is replaced by the explicit polynomial determinant identity
   `(q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0)`.
3. All three pair projections `(e.1, e.2.1)`, `(e.1, e.2.2)`, and `(e.2.1, e.2.2)` are injective
   on `E` (a 3-partite linear hypergraph / partial Latin transversal).
4. Every point of `U1`, `U2`, and `U3` has linear degree at least `(η / 12) |U1 ∪ U2 ∪ U3|` in `E`.

Hypothesis `H2` isolates bounded-degree curve capture for such normalized coordinate-algebraic
3-partite linear hypergraphs.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1

open EuclideanGeometry MvPolynomial
open scoped Classical

/-- Unconditional normalization to a strictly x-ordered, polynomial-collinear, pairwise-injective,
linear-minimum-degree 3-partite core. -/
def H1 : Prop :=
  ∀ η : ℝ, 0 < η →
    ∀ W1 W2 W3 : Finset ℝ²,
      Disjoint W1 W2 → Disjoint W1 W3 → Disjoint W2 W3 →
      ∀ T' : Finset (ℝ² × ℝ² × ℝ²),
        η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card →
        (∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
          e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0) →
        (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]) →
        ∃ U1 U2 U3 : Finset ℝ²,
          U1 ∪ U2 ∪ U3 ⊆ W1 ∪ W2 ∪ W3 ∧
          Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
          (η / 12) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ∧
          ∃ E : Finset (ℝ² × ℝ² × ℝ²),
            (η / 12) * ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ≤ E.card ∧
            (∀ e ∈ E, e.1 ∈ U1 ∧ e.2.1 ∈ U2 ∧ e.2.2 ∈ U3 ∧
              e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
              (e.2.1 0 - e.1 0) * (e.2.2 1 - e.1 1) =
                (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0)) ∧
            (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) ∧
            (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) ∧
            (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) ∧
            (∀ p ∈ U1, (η / 12) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
              ((E.filter (fun e => e.1 = p)).card : ℝ)) ∧
            (∀ q ∈ U2, (η / 12) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
              ((E.filter (fun e => e.2.1 = q)).card : ℝ)) ∧
            (∀ r ∈ U3, (η / 12) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
              ((E.filter (fun e => e.2.2 = r)).card : ℝ))

/-- Bounded-degree curve capture for strictly x-ordered, polynomial-collinear, pairwise-injective,
linear-minimum-degree 3-partite systems. -/
def H2 : Prop :=
  ∀ β : ℝ, 0 < β → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ U1 U2 U3 : Finset ℝ²,
      Disjoint U1 U2 → Disjoint U1 U3 → Disjoint U2 U3 →
      N ≤ (U1 ∪ U2 ∪ U3).card →
      NonCollinearFor 5 ((U1 ∪ U2 ∪ U3 : Finset ℝ²) : Set ℝ²) →
      ∀ E : Finset (ℝ² × ℝ² × ℝ²),
        β * ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ≤ E.card →
        (∀ e ∈ E, e.1 ∈ U1 ∧ e.2.1 ∈ U2 ∧ e.2.2 ∈ U3 ∧
          e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0 ∧
          (e.2.1 0 - e.1 0) * (e.2.2 1 - e.1 1) =
            (e.2.1 1 - e.1 1) * (e.2.2 0 - e.1 0)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.2)) →
        (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.2.1, e.2.2)) →
        (∀ p ∈ U1, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.1 = p)).card : ℝ)) →
        (∀ q ∈ U2, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.1 = q)).card : ℝ)) →
        (∀ r ∈ U3, β * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.2 = r)).card : ℝ)) →
        ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
          c * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
            ((U1 ∪ U2 ∪ U3).filter (fun p => eval (fun i => p i) F = 0)).card

/-- Non-vertical affine collinearity is equivalent to vanishing of the 2x2 slope determinant. -/
lemma nonvertical_collinear_iff {a b c : ℝ²} (hab : a 0 ≠ b 0) :
    c ∈ line[ℝ, a, b] ↔
      (b 0 - a 0) * (c 1 - a 1) = (b 1 - a 1) * (c 0 - a 0) := by
  have param : c ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, ∀ i, c i = a i + t * (b i - a i) := by
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    constructor
    · rintro ⟨t, rfl⟩
      refine ⟨t, fun i => ?_⟩
      simp [AffineMap.lineMap_apply_module]
      ring
    · rintro ⟨t, ht⟩
      refine ⟨t, ?_⟩
      ext i
      simp [AffineMap.lineMap_apply_module]
      rw [ht i]
      ring
  rw [param]
  constructor
  · rintro ⟨t, ht⟩
    rw [ht 0, ht 1]
    ring
  · intro hdet
    have hd : b 0 - a 0 ≠ 0 := sub_ne_zero.mpr hab.symm
    let t : ℝ := (c 0 - a 0) / (b 0 - a 0)
    have ht0 : t * (b 0 - a 0) = c 0 - a 0 := div_mul_cancel₀ _ hd
    refine ⟨t, fun i => ?_⟩
    fin_cases i
    · dsimp
      linarith [ht0]
    · dsimp
      have hmul : (b 0 - a 0) * (c 1 - (a 1 + t * (b 1 - a 1))) = 0 := by
        linear_combination hdet - (b 1 - a 1) * ht0
      rcases mul_eq_zero.mp hmul with h0 | h1
      · exact absurd h0 hd
      · linarith

/-- Any two points of a collinear triple with distinct first coordinates span the same line. -/
lemma repoint_line {a b x y z : ℝ²}
    (hx : x ∈ line[ℝ, a, b]) (hy : y ∈ line[ℝ, a, b]) (hz : z ∈ line[ℝ, a, b])
    (hxy : x 0 ≠ y 0) :
    line[ℝ, x, y] = line[ℝ, a, b] ∧ z ∈ line[ℝ, x, y] := by
  have hne : x ≠ y := fun h => hxy (congrArg (fun p => p 0) h)
  have hEq : line[ℝ, x, y] = line[ℝ, a, b] :=
    affineSpan_pair_eq_of_mem_of_mem_of_ne hx hy hne
  exact ⟨hEq, hEq.symm ▸ hz⟩

/-- Reindexing a dense sector of triples by a coordinate permutation preserves cardinality and
line-injectivity while enforcing strict x-coordinate order. -/
lemma perm_sector {B1 B2 B3 : Finset ℝ²} {T' S0 : Finset (ℝ² × ℝ² × ℝ²)}
    (hsub : S0 ⊆ T')
    (hTinj : (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1]))
    (σ : ℝ² × ℝ² × ℝ² → ℝ² × ℝ² × ℝ²)
    (hB : ∀ e ∈ S0, (σ e).1 ∈ B1 ∧ (σ e).2.1 ∈ B2 ∧ (σ e).2.2 ∈ B3)
    (hord : ∀ e ∈ S0, (σ e).1 0 < (σ e).2.1 0 ∧ (σ e).2.1 0 < (σ e).2.2 0)
    (hline : ∀ e ∈ S0, line[ℝ, (σ e).1, (σ e).2.1] = line[ℝ, e.1, e.2.1] ∧
      (σ e).2.2 ∈ line[ℝ, (σ e).1, (σ e).2.1]) :
    ∃ E0 : Finset (ℝ² × ℝ² × ℝ²),
      E0.card = S0.card ∧
      (∀ d ∈ E0, d.1 ∈ B1 ∧ d.2.1 ∈ B2 ∧ d.2.2 ∈ B3 ∧
        d.2.2 ∈ line[ℝ, d.1, d.2.1] ∧ d.1 0 < d.2.1 0 ∧ d.2.1 0 < d.2.2 0) ∧
      (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => line[ℝ, d.1, d.2.1]) := by
  have hσinj : (S0 : Set (ℝ² × ℝ² × ℝ²)).InjOn σ := by
    intro e1 he1 e2 he2 hEq
    apply hTinj (hsub he1) (hsub he2)
    dsimp only
    rw [← (hline e1 he1).1, ← (hline e2 he2).1, hEq]
  refine ⟨S0.image σ, Finset.card_image_of_injOn hσinj, ?_, ?_⟩
  · intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨hb1, hb2, hb3⟩ := hB e he
    obtain ⟨ho1, ho2⟩ := hord e he
    exact ⟨hb1, hb2, hb3, (hline e he).2, ho1, ho2⟩
  · intro d1 hd1 d2 hd2 hEq
    obtain ⟨e1, he1, rfl⟩ := Finset.mem_image.mp hd1
    obtain ⟨e2, he2, rfl⟩ := Finset.mem_image.mp hd2
    have heEq : e1 = e2 := hTinj (hsub he1) (hsub he2) (by
      dsimp only at hEq ⊢
      rw [← (hline e1 he1).1, ← (hline e2 he2).1]
      exact hEq)
    rw [heEq]

/-- Pigeonhole over the six x-coordinate orderings extracts a permutation of `(W1, W2, W3)` and a
strictly x-ordered subfamily of size at least `(η / 6) |W1 ∪ W2 ∪ W3|^2`. -/
lemma ordered_sector_extraction {η : ℝ} {W1 W2 W3 : Finset ℝ²}
    (hd12 : Disjoint W1 W2) (hd13 : Disjoint W1 W3) (hd23 : Disjoint W2 W3)
    {T' : Finset (ℝ² × ℝ² × ℝ²)}
    (hTcard : η * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ T'.card)
    (hTmem : ∀ e ∈ T', e.1 ∈ W1 ∧ e.2.1 ∈ W2 ∧ e.2.2 ∈ W3 ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] ∧
      e.1 0 ≠ e.2.1 0 ∧ e.1 0 ≠ e.2.2 0 ∧ e.2.1 0 ≠ e.2.2 0)
    (hTinj : (T' : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => line[ℝ, e.1, e.2.1])) :
    ∃ A1 A2 A3 : Finset ℝ²,
      A1 ∪ A2 ∪ A3 = W1 ∪ W2 ∪ W3 ∧
      Disjoint A1 A2 ∧ Disjoint A1 A3 ∧ Disjoint A2 A3 ∧
      ∃ E0 : Finset (ℝ² × ℝ² × ℝ²),
        (η / 6) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2 ≤ E0.card ∧
        (∀ d ∈ E0, d.1 ∈ A1 ∧ d.2.1 ∈ A2 ∧ d.2.2 ∈ A3 ∧
          d.2.2 ∈ line[ℝ, d.1, d.2.1] ∧ d.1 0 < d.2.1 0 ∧ d.2.1 0 < d.2.2 0) ∧
        (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => line[ℝ, d.1, d.2.1]) := by
  let S1 := T'.filter (fun e => e.1 0 < e.2.1 0 ∧ e.2.1 0 < e.2.2 0)
  let S2 := T'.filter (fun e => e.1 0 < e.2.2 0 ∧ e.2.2 0 < e.2.1 0)
  let S3 := T'.filter (fun e => e.2.1 0 < e.1 0 ∧ e.1 0 < e.2.2 0)
  let S4 := T'.filter (fun e => e.2.1 0 < e.2.2 0 ∧ e.2.2 0 < e.1 0)
  let S5 := T'.filter (fun e => e.2.2 0 < e.1 0 ∧ e.1 0 < e.2.1 0)
  let S6 := T'.filter (fun e => e.2.2 0 < e.2.1 0 ∧ e.2.1 0 < e.1 0)
  have hcov : T' ⊆ S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6 := by
    intro e he
    obtain ⟨_, _, _, _, h12, h13, h23⟩ := hTmem e he
    simp only [S1, S2, S3, S4, S5, S6, Finset.mem_union, Finset.mem_filter]
    rcases lt_or_gt_of_ne h12 with c12 | c21 <;>
    rcases lt_or_gt_of_ne h13 with c13 | c31 <;>
    rcases lt_or_gt_of_ne h23 with c23 | c32
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨he, c12, c23⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨he, c13, c32⟩))))
    · linarith
    · exact Or.inl (Or.inr ⟨he, c31, c12⟩)
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, c21, c13⟩)))
    · linarith
    · exact Or.inl (Or.inl (Or.inr ⟨he, c23, c31⟩))
    · exact Or.inr ⟨he, c32, c21⟩
  have hsum : T'.card ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card := by
    calc
      T'.card ≤ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5 ∪ S6).card := Finset.card_le_card hcov
      _ ≤ (S1 ∪ S2 ∪ S3 ∪ S4 ∪ S5).card + S6.card := Finset.card_union_le ..
      _ ≤ (S1 ∪ S2 ∪ S3 ∪ S4).card + S5.card + S6.card :=
        Nat.add_le_add_right (Finset.card_union_le ..) _
      _ ≤ (S1 ∪ S2 ∪ S3).card + S4.card + S5.card + S6.card :=
        Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le ..) _) _
      _ ≤ (S1 ∪ S2).card + S3.card + S4.card + S5.card + S6.card :=
        Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le ..) _) _) _
      _ ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card :=
        Nat.add_le_add_right (Nat.add_le_add_right
          (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_union_le ..) _) _) _) _
  have hsumR : (T'.card : ℝ) ≤
      (S1.card : ℝ) + S2.card + S3.card + S4.card + S5.card + S6.card := by
    exact_mod_cast hsum
  let bound := (η / 6) * ((W1 ∪ W2 ∪ W3).card : ℝ) ^ 2
  have hpig : bound ≤ S1.card ∨ bound ≤ S2.card ∨ bound ≤ S3.card ∨
      bound ≤ S4.card ∨ bound ≤ S5.card ∨ bound ≤ S6.card := by
    by_contra! hlt
    dsimp [bound] at hlt
    linarith [hTcard, hsumR, hlt.1, hlt.2.1, hlt.2.2.1, hlt.2.2.2.1, hlt.2.2.2.2.1, hlt.2.2.2.2.2]
  have hmemL (e) (he : e ∈ T') :
      e.1 ∈ line[ℝ, e.1, e.2.1] ∧ e.2.1 ∈ line[ℝ, e.1, e.2.1] ∧ e.2.2 ∈ line[ℝ, e.1, e.2.1] :=
    ⟨left_mem_affineSpan_pair ℝ e.1 e.2.1, right_mem_affineSpan_pair ℝ e.1 e.2.1,
      (hTmem e he).2.2.2.1⟩
  rcases hpig with h1 | h2 | h3 | h4 | h5 | h6
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W1) (B2 := W2) (B3 := W3) (Finset.filter_subset _ T') hTinj
        (fun e => (e.1, e.2.1, e.2.2))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).1, (hTmem e heT).2.1, (hTmem e heT).2.2.1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => ⟨rfl, (hTmem e (Finset.mem_filter.mp he).1).2.2.2.1⟩)
    exact ⟨W1, W2, W3, rfl, hd12, hd13, hd23, E0, hcard ▸ h1, hmem0, hinj0⟩
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W1) (B2 := W3) (B3 := W2) (Finset.filter_subset _ T') hTinj
        (fun e => (e.1, e.2.2, e.2.1))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).1, (hTmem e heT).2.2.1, (hTmem e heT).2.1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => by
          obtain ⟨heT, ho1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨m1, m2, m3⟩ := hmemL e heT
          exact repoint_line m1 m3 m2 (ne_of_lt ho1))
    refine ⟨W1, W3, W2, ?_, hd13, hd12, hd23.symm, E0, hcard ▸ h2, hmem0, hinj0⟩
    ext x; simp only [Finset.mem_union]; tauto
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W2) (B2 := W1) (B3 := W3) (Finset.filter_subset _ T') hTinj
        (fun e => (e.2.1, e.1, e.2.2))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).2.1, (hTmem e heT).1, (hTmem e heT).2.2.1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => by
          obtain ⟨heT, ho1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨m1, m2, m3⟩ := hmemL e heT
          exact repoint_line m2 m1 m3 (ne_of_lt ho1))
    refine ⟨W2, W1, W3, ?_, hd12.symm, hd23, hd13, E0, hcard ▸ h3, hmem0, hinj0⟩
    ext x; simp only [Finset.mem_union]; tauto
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W2) (B2 := W3) (B3 := W1) (Finset.filter_subset _ T') hTinj
        (fun e => (e.2.1, e.2.2, e.1))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).2.1, (hTmem e heT).2.2.1, (hTmem e heT).1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => by
          obtain ⟨heT, ho1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨m1, m2, m3⟩ := hmemL e heT
          exact repoint_line m2 m3 m1 (ne_of_lt ho1))
    refine ⟨W2, W3, W1, ?_, hd23, hd12.symm, hd13.symm, E0, hcard ▸ h4, hmem0, hinj0⟩
    ext x; simp only [Finset.mem_union]; tauto
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W3) (B2 := W1) (B3 := W2) (Finset.filter_subset _ T') hTinj
        (fun e => (e.2.2, e.1, e.2.1))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).2.2.1, (hTmem e heT).1, (hTmem e heT).2.1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => by
          obtain ⟨heT, ho1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨m1, m2, m3⟩ := hmemL e heT
          exact repoint_line m3 m1 m2 (ne_of_lt ho1))
    refine ⟨W3, W1, W2, ?_, hd13.symm, hd23.symm, hd12, E0, hcard ▸ h5, hmem0, hinj0⟩
    ext x; simp only [Finset.mem_union]; tauto
  · obtain ⟨E0, hcard, hmem0, hinj0⟩ :=
      perm_sector (B1 := W3) (B2 := W2) (B3 := W1) (Finset.filter_subset _ T') hTinj
        (fun e => (e.2.2, e.2.1, e.1))
        (fun e he => by
          obtain ⟨heT, _⟩ := Finset.mem_filter.mp he
          exact ⟨(hTmem e heT).2.2.1, (hTmem e heT).2.1, (hTmem e heT).1⟩)
        (fun e he => (Finset.mem_filter.mp he).2)
        (fun e he => by
          obtain ⟨heT, ho1, _⟩ := Finset.mem_filter.mp he
          obtain ⟨m1, m2, m3⟩ := hmemL e heT
          exact repoint_line m3 m2 m1 (ne_of_lt ho1))
    refine ⟨W3, W2, W1, ?_, hd23.symm, hd13.symm, hd12.symm, E0, hcard ▸ h6, hmem0, hinj0⟩
    ext x; simp only [Finset.mem_union]; tauto

/-- Line-injectivity on strictly x-ordered collinear triples implies injectivity of all three
pairwise coordinate projections. -/
lemma triple_proj_inj {E0 : Finset (ℝ² × ℝ² × ℝ²)}
    (hmem : ∀ d ∈ E0, d.2.2 ∈ line[ℝ, d.1, d.2.1] ∧ d.1 0 < d.2.1 0 ∧ d.2.1 0 < d.2.2 0)
    (hinj : (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => line[ℝ, d.1, d.2.1])) :
    (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => (d.1, d.2.1)) ∧
    (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => (d.1, d.2.2)) ∧
    (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun d => (d.2.1, d.2.2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro d1 hd1 d2 hd2 hEq
    obtain ⟨h1, h2⟩ := Prod.mk.inj hEq
    exact hinj hd1 hd2 (by dsimp only; rw [h1, h2])
  · intro d1 hd1 d2 hd2 hEq
    obtain ⟨h1, h3⟩ := Prod.mk.inj hEq
    obtain ⟨hc1, ho11, ho12⟩ := hmem d1 hd1
    obtain ⟨hc2, ho21, ho22⟩ := hmem d2 hd2
    have hl1 := (repoint_line (left_mem_affineSpan_pair ℝ d1.1 d1.2.1) hc1
      (right_mem_affineSpan_pair ℝ d1.1 d1.2.1) (ne_of_lt (ho11.trans ho12))).1
    have hl2 := (repoint_line (left_mem_affineSpan_pair ℝ d2.1 d2.2.1) hc2
      (right_mem_affineSpan_pair ℝ d2.1 d2.2.1) (ne_of_lt (ho21.trans ho22))).1
    apply hinj hd1 hd2
    dsimp only at h1 h3 ⊢
    rw [← hl1, ← hl2, h1, h3]
  · intro d1 hd1 d2 hd2 hEq
    obtain ⟨h2, h3⟩ := Prod.mk.inj hEq
    obtain ⟨hc1, _, ho12⟩ := hmem d1 hd1
    obtain ⟨hc2, _, ho22⟩ := hmem d2 hd2
    have hl1 := (repoint_line (right_mem_affineSpan_pair ℝ d1.1 d1.2.1) hc1
      (left_mem_affineSpan_pair ℝ d1.1 d1.2.1) (ne_of_lt ho12)).1
    have hl2 := (repoint_line (right_mem_affineSpan_pair ℝ d2.1 d2.2.1) hc2
      (left_mem_affineSpan_pair ℝ d2.1 d2.2.1) (ne_of_lt ho22)).1
    apply hinj hd1 hd2
    dsimp only at h2 h3 ⊢
    rw [← hl1, ← hl2, h2, h3]

/-- Minimum-cardinality potential-function pruning extracts a dense 3-partite core with linear
minimum degree in every part. -/
lemma tripartite_min_degree_core {α : ℝ} (hα : 0 < α) {A1 A2 A3 : Finset ℝ²}
    (hd12 : Disjoint A1 A2) (hd13 : Disjoint A1 A3) (hd23 : Disjoint A2 A3)
    {E0 : Finset (ℝ² × ℝ² × ℝ²)}
    (hdense : α * ((A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ E0.card)
    (hmem : ∀ e ∈ E0, e.1 ∈ A1 ∧ e.2.1 ∈ A2 ∧ e.2.2 ∈ A3)
    (hinj12 : (E0 : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1))) :
    ∃ U1 U2 U3 : Finset ℝ²,
      U1 ∪ U2 ∪ U3 ⊆ A1 ∪ A2 ∪ A3 ∧
      Disjoint U1 U2 ∧ Disjoint U1 U3 ∧ Disjoint U2 U3 ∧
      (α / 2) * ((A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ∧
      ∃ E ⊆ E0,
        (α / 2) * ((U1 ∪ U2 ∪ U3).card : ℝ) ^ 2 ≤ E.card ∧
        (∀ e ∈ E, e.1 ∈ U1 ∧ e.2.1 ∈ U2 ∧ e.2.2 ∈ U3) ∧
        (∀ p ∈ U1, (α / 2) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.1 = p)).card : ℝ)) ∧
        (∀ q ∈ U2, (α / 2) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.1 = q)).card : ℝ)) ∧
        (∀ r ∈ U3, (α / 2) * ((U1 ∪ U2 ∪ U3).card : ℝ) ≤
          ((E.filter (fun e => e.2.2 = r)).card : ℝ)) := by
  let V := A1 ∪ A2 ∪ A3
  let surv (U : Finset ℝ²) := E0.filter (fun e => e.1 ∈ U ∧ e.2.1 ∈ U ∧ e.2.2 ∈ U)
  let good (U : Finset ℝ²) : Prop :=
    (α / 2) * (V.card : ℝ) ^ 2 + (U.card : ℝ) * ((α / 2) * (V.card : ℝ)) ≤ ((surv U).card : ℝ)
  have hVgood : good V := by
    have hsurvV : surv V = E0 := by
      ext e
      simp only [surv, Finset.mem_filter, and_iff_left_iff_imp]
      intro he
      obtain ⟨h1, h2, h3⟩ := hmem e he
      exact ⟨Finset.mem_union_left _ (Finset.mem_union_left _ h1),
        Finset.mem_union_left _ (Finset.mem_union_right _ h2),
        Finset.mem_union_right _ h3⟩
    dsimp [good]
    rw [hsurvV]
    change (α / 2) * ((A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 +
      ((A1 ∪ A2 ∪ A3).card : ℝ) * ((α / 2) * ((A1 ∪ A2 ∪ A3).card : ℝ)) ≤ E0.card
    linarith [hdense]
  let C := V.powerset.filter good
  have hCne : C.Nonempty :=
    ⟨V, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hVgood⟩⟩
  obtain ⟨U, hUC, hUmin⟩ := Finset.exists_min_image C Finset.card hCne
  obtain ⟨hUVp, hUgood⟩ := Finset.mem_filter.mp hUC
  have hUV : U ⊆ V := Finset.mem_powerset.mp hUVp
  let U1 := A1.filter (fun p => p ∈ U)
  let U2 := A2.filter (fun p => p ∈ U)
  let U3 := A3.filter (fun p => p ∈ U)
  let E := surv U
  have hUeq : U1 ∪ U2 ∪ U3 = U := by
    ext x
    simp only [U1, U2, U3, Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro ((⟨_, hx⟩ | ⟨_, hx⟩) | ⟨_, hx⟩) <;> exact hx
    · intro hxU
      have hxV := hUV hxU
      simp only [V, Finset.mem_union] at hxV
      rcases hxV with (hx1 | hx2) | hx3
      · exact Or.inl (Or.inl ⟨hx1, hxU⟩)
      · exact Or.inl (Or.inr ⟨hx2, hxU⟩)
      · exact Or.inr ⟨hx3, hxU⟩
  have hEdenseV : (α / 2) * (V.card : ℝ) ^ 2 ≤ (E.card : ℝ) := by
    have hnn : 0 ≤ (U.card : ℝ) * ((α / 2) * (V.card : ℝ)) := by positivity
    dsimp [good, E] at hUgood ⊢
    linarith
  have hEleUsq : E.card ≤ U.card ^ 2 := by
    have hsubE : E ⊆ E0 := Finset.filter_subset ..
    have hpinj : (E : Set (ℝ² × ℝ² × ℝ²)).InjOn (fun e => (e.1, e.2.1)) :=
      hinj12.mono (Finset.coe_subset.mpr hsubE)
    have himg : E.image (fun e => (e.1, e.2.1)) ⊆ U ×ˢ U := by
      intro p hp
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨_, hu1, hu2, _⟩ := Finset.mem_filter.mp he
      exact Finset.mem_product.mpr ⟨hu1, hu2⟩
    calc
      E.card = (E.image (fun e => (e.1, e.2.1))).card := (Finset.card_image_of_injOn hpinj).symm
      _ ≤ (U ×ˢ U).card := Finset.card_le_card himg
      _ = U.card * U.card := Finset.card_product U U
      _ = U.card ^ 2 := by ring
  have hEleUsqR : (E.card : ℝ) ≤ (U.card : ℝ) ^ 2 := by exact_mod_cast hEleUsq
  have hUleV : (U.card : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast Finset.card_le_card hUV
  have hUsqleVsq : (U.card : ℝ) ^ 2 ≤ (V.card : ℝ) ^ 2 := by
    nlinarith [hUleV, Nat.cast_nonneg (α := ℝ) U.card, Nat.cast_nonneg (α := ℝ) V.card]
  have hdrop (x : ℝ²) (hxU : x ∈ U) :
      (α / 2) * (V.card : ℝ) + ((surv (U.erase x)).card : ℝ) ≤ (E.card : ℝ) := by
    let U' := U.erase x
    have hU'V : U' ⊆ V := (Finset.erase_subset x U).trans hUV
    have hlt : U'.card < U.card := Finset.card_erase_lt_of_mem hxU
    have hnot : ¬ good U' := by
      intro hg
      have hmin := hUmin U' (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hU'V, hg⟩)
      omega
    have hbad : ((surv U').card : ℝ) <
        (α / 2) * (V.card : ℝ) ^ 2 + (U'.card : ℝ) * ((α / 2) * (V.card : ℝ)) :=
      lt_of_not_ge hnot
    have hcardU : (U'.card : ℝ) + 1 = (U.card : ℝ) := by
      exact_mod_cast Finset.card_erase_add_one hxU
    dsimp [good, E] at hUgood ⊢
    nlinarith [hUgood, hbad, hcardU]
  refine ⟨U1, U2, U3, hUeq.symm ▸ hUV,
    hd12.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
    hd13.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
    hd23.mono (Finset.filter_subset ..) (Finset.filter_subset ..),
    hUeq.symm ▸ hEdenseV.trans hEleUsqR, E, Finset.filter_subset .., ?_, ?_, ?_, ?_, ?_⟩
  · rw [hUeq]
    exact (mul_le_mul_of_nonneg_left hUsqleVsq (by positivity)).trans hEdenseV
  · intro e he
    obtain ⟨he0, hu1, hu2, hu3⟩ := Finset.mem_filter.mp he
    obtain ⟨ha1, ha2, ha3⟩ := hmem e he0
    exact ⟨Finset.mem_filter.mpr ⟨ha1, hu1⟩, Finset.mem_filter.mpr ⟨ha2, hu2⟩,
      Finset.mem_filter.mpr ⟨ha3, hu3⟩⟩
  · intro p hp
    obtain ⟨hpA1, hpU⟩ := Finset.mem_filter.mp hp
    have hcovE : E ⊆ surv (U.erase p) ∪ E.filter (fun e => e.1 = p) := by
      intro e he
      by_cases heq : e.1 = p
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, heq⟩)
      · apply Finset.mem_union_left
        obtain ⟨he0, hu1, hu2, hu3⟩ := Finset.mem_filter.mp he
        obtain ⟨_, ha2, ha3⟩ := hmem e he0
        have hne2 : e.2.1 ≠ p := fun h => Finset.disjoint_left.mp hd12 hpA1 (h ▸ ha2)
        have hne3 : e.2.2 ≠ p := fun h => Finset.disjoint_left.mp hd13 hpA1 (h ▸ ha3)
        exact Finset.mem_filter.mpr ⟨he0, Finset.mem_erase.mpr ⟨heq, hu1⟩,
          Finset.mem_erase.mpr ⟨hne2, hu2⟩, Finset.mem_erase.mpr ⟨hne3, hu3⟩⟩
    have hcardE : E.card ≤ (surv (U.erase p)).card + (E.filter (fun e => e.1 = p)).card :=
      (Finset.card_le_card hcovE).trans (Finset.card_union_le ..)
    have hcardER : (E.card : ℝ) ≤
        ((surv (U.erase p)).card : ℝ) + ((E.filter (fun e => e.1 = p)).card : ℝ) := by
      exact_mod_cast hcardE
    rw [hUeq]
    have h1 := hdrop p hpU
    have h2 := mul_le_mul_of_nonneg_left hUleV (show 0 ≤ α / 2 by positivity)
    linarith
  · intro q hq
    obtain ⟨hqA2, hqU⟩ := Finset.mem_filter.mp hq
    have hcovE : E ⊆ surv (U.erase q) ∪ E.filter (fun e => e.2.1 = q) := by
      intro e he
      by_cases heq : e.2.1 = q
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, heq⟩)
      · apply Finset.mem_union_left
        obtain ⟨he0, hu1, hu2, hu3⟩ := Finset.mem_filter.mp he
        obtain ⟨ha1, _, ha3⟩ := hmem e he0
        have hne1 : e.1 ≠ q := fun h => Finset.disjoint_left.mp hd12.symm hqA2 (h ▸ ha1)
        have hne3 : e.2.2 ≠ q := fun h => Finset.disjoint_left.mp hd23 hqA2 (h ▸ ha3)
        exact Finset.mem_filter.mpr ⟨he0, Finset.mem_erase.mpr ⟨hne1, hu1⟩,
          Finset.mem_erase.mpr ⟨heq, hu2⟩, Finset.mem_erase.mpr ⟨hne3, hu3⟩⟩
    have hcardE : E.card ≤ (surv (U.erase q)).card + (E.filter (fun e => e.2.1 = q)).card :=
      (Finset.card_le_card hcovE).trans (Finset.card_union_le ..)
    have hcardER : (E.card : ℝ) ≤
        ((surv (U.erase q)).card : ℝ) + ((E.filter (fun e => e.2.1 = q)).card : ℝ) := by
      exact_mod_cast hcardE
    rw [hUeq]
    have h1 := hdrop q hqU
    have h2 := mul_le_mul_of_nonneg_left hUleV (show 0 ≤ α / 2 by positivity)
    linarith
  · intro r hr
    obtain ⟨hrA3, hrU⟩ := Finset.mem_filter.mp hr
    have hcovE : E ⊆ surv (U.erase r) ∪ E.filter (fun e => e.2.2 = r) := by
      intro e he
      by_cases heq : e.2.2 = r
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨he, heq⟩)
      · apply Finset.mem_union_left
        obtain ⟨he0, hu1, hu2, hu3⟩ := Finset.mem_filter.mp he
        obtain ⟨ha1, ha2, _⟩ := hmem e he0
        have hne1 : e.1 ≠ r := fun h => Finset.disjoint_left.mp hd13.symm hrA3 (h ▸ ha1)
        have hne2 : e.2.1 ≠ r := fun h => Finset.disjoint_left.mp hd23.symm hrA3 (h ▸ ha2)
        exact Finset.mem_filter.mpr ⟨he0, Finset.mem_erase.mpr ⟨hne1, hu1⟩,
          Finset.mem_erase.mpr ⟨hne2, hu2⟩, Finset.mem_erase.mpr ⟨heq, hu3⟩⟩
    have hcardE : E.card ≤ (surv (U.erase r)).card + (E.filter (fun e => e.2.2 = r)).card :=
      (Finset.card_le_card hcovE).trans (Finset.card_union_le ..)
    have hcardER : (E.card : ℝ) ≤
        ((surv (U.erase r)).card : ℝ) + ((E.filter (fun e => e.2.2 = r)).card : ℝ) := by
      exact_mod_cast hcardE
    rw [hUeq]
    have h1 := hdrop r hrU
    have h2 := mul_le_mul_of_nonneg_left hUleV (show 0 ≤ α / 2 by positivity)
    linarith

/-- Proof of `H1`: full unconditional reduction to the ordered, coordinate-algebraic,
linear-minimum-degree 3-partite core. -/
theorem ordered_algebraic_core : H1 := by
  intro η hη W1 W2 W3 hd12 hd13 hd23 T' hTcard hTmem hTinj
  obtain ⟨A1, A2, A3, hAeq, ha12, ha13, ha23, E0, hE0card, hE0mem, hE0inj⟩ :=
    ordered_sector_extraction hd12 hd13 hd23 hTcard hTmem hTinj
  obtain ⟨hinj12, hinj13, hinj23⟩ :=
    triple_proj_inj (fun d hd => (hE0mem d hd).2.2.2) hE0inj
  have hα : 0 < η / 6 := by positivity
  have hE0cardA : (η / 6) * ((A1 ∪ A2 ∪ A3).card : ℝ) ^ 2 ≤ E0.card := by
    rw [hAeq]
    exact hE0card
  obtain ⟨U1, U2, U3, hUA, hu12, hu13, hu23, hUsq, E, hEE0, hEcard, hEmemU, hdeg1, hdeg2, hdeg3⟩ :=
    tripartite_min_degree_core hα ha12 ha13 ha23 hE0cardA
      (fun e he => ⟨(hE0mem e he).1, (hE0mem e he).2.1, (hE0mem e he).2.2.1⟩) hinj12
  have hhalf : (η / 6) / 2 = η / 12 := by ring
  rw [hhalf, hAeq] at hUsq
  rw [hhalf] at hEcard hdeg1 hdeg2 hdeg3
  refine ⟨U1, U2, U3, hAeq ▸ hUA, hu12, hu13, hu23, hUsq, E, hEcard, ?_,
    hinj12.mono (Finset.coe_subset.mpr hEE0),
    hinj13.mono (Finset.coe_subset.mpr hEE0),
    hinj23.mono (Finset.coe_subset.mpr hEE0),
    hdeg1, hdeg2, hdeg3⟩
  intro e he
  obtain ⟨hu1, hu2, hu3⟩ := hEmemU e he
  obtain ⟨_, _, _, hcol, ho1, ho2⟩ := hE0mem e (hEE0 he)
  exact ⟨hu1, hu2, hu3, ho1, ho2, (nonvertical_collinear_iff (ne_of_lt ho1)).mp hcol⟩

/-- Combining `H1` and `H2` establishes `OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H2`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 η hη
  let β : ℝ := η / 12
  have hβ : 0 < β := by dsimp [β]; positivity
  let γ : ℝ := Real.sqrt β
  have hγ : 0 < γ := Real.sqrt_pos.mpr hβ
  obtain ⟨d, c, hc, N2, hN2⟩ := h2 β hβ
  obtain ⟨K, hK⟩ := exists_nat_gt ((N2 : ℝ) / γ)
  refine ⟨d, c * γ, mul_pos hc hγ, K, ?_⟩
  intro W1 W2 W3 hd12 hd13 hd23 hVK hcap T' hTcard hTmem hTinj
  obtain ⟨U1, U2, U3, hUV, hu12, hu13, hu23, hUsq, E, hEcard, hEmem,
      hinj12, hinj13, hinj23, hdeg1, hdeg2, hdeg3⟩ :=
    h1 η hη W1 W2 W3 hd12 hd13 hd23 T' hTcard hTmem hTinj
  let V := W1 ∪ W2 ∪ W3
  let U := U1 ∪ U2 ∪ U3
  have hγV : γ * (V.card : ℝ) ≤ (U.card : ℝ) := by
    have hγ2 : γ ^ 2 = β := Real.sq_sqrt hβ.le
    have hsq : (γ * (V.card : ℝ)) ^ 2 ≤ (U.card : ℝ) ^ 2 := by
      calc
        (γ * (V.card : ℝ)) ^ 2 = γ ^ 2 * (V.card : ℝ) ^ 2 := by ring
        _ = β * (V.card : ℝ) ^ 2 := by rw [hγ2]
        _ ≤ (U.card : ℝ) ^ 2 := hUsq
    nlinarith [sq_nonneg ((U.card : ℝ) - γ * (V.card : ℝ)),
      mul_nonneg hγ.le (Nat.cast_nonneg V.card), Nat.cast_nonneg (α := ℝ) U.card]
  have hUN2 : N2 ≤ U.card := by
    have hKV : (K : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast hVK
    have hN2lt : (N2 : ℝ) < γ * (K : ℝ) := by
      have := (div_lt_iff₀ hγ).mp hK
      linarith
    have hN2leU : (N2 : ℝ) ≤ (U.card : ℝ) := by
      nlinarith [hN2lt, hKV, hγV, hγ]
    exact_mod_cast hN2leU
  obtain ⟨F, hF, hdegF, hcapU⟩ :=
    hN2 U1 U2 U3 hu12 hu13 hu23 hUN2 (hcap.subset (Finset.coe_subset.mpr hUV))
      E hEcard hEmem hinj12 hinj13 hinj23 hdeg1 hdeg2 hdeg3
  refine ⟨F, hF, hdegF, ?_⟩
  have hfilt : (U.filter (fun p => eval (fun i => p i) F = 0)).card ≤
      (V.filter (fun p => eval (fun i => p i) F = 0)).card :=
    Finset.card_le_card (Finset.filter_subset_filter _ hUV)
  have hfiltR : ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
      ((V.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by
    exact_mod_cast hfilt
  have hcmul := mul_le_mul_of_nonneg_left hγV hc.le
  change (c * γ) * (V.card : ℝ) ≤ ((V.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ)
  change c * (U.card : ℝ) ≤ ((U.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) at hcapU
  nlinarith [hcmul, hcapU, hfiltR]

end OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R1_H2_R1_H2_R1
