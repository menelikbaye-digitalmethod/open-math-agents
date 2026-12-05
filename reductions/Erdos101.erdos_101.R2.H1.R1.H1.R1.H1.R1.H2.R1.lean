import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1

-- Reduction Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2.R1 of step Erdos101.erdos_101.R2.H1.R1.H1.R1.H1.R1.H2
-- Credit: @usjpin

/-!
# Rainbow triple extraction and multiplicative consistency

We split first-balanced triple extraction from non-vertical four-point lines into:

1. `H1` (rainbow triple extraction): a dense family `A` of non-vertical four-point lines
   yields, by averaging over all 3-colourings of `S`, a 3-colouring `c` and a dense
   line-injective family `T` of collinear triples on four-point lines, coloured `0, 1, 2`,
   whose points have pairwise distinct first coordinates. (Proved below as `h1_proof`.)
2. `H2` (multiplicative consistency): any such dense family contains a dense subfamily `U`
   on which the affine division parameter `a` (with `z = a • x + (1 - a) • y`) admits no
   inconsistent `EqvGen` cycle.

Inside `main` we derive `ExplicitDisjoint`, distinctness, and the unit coefficients
`a, b` with `a + b = 1` from scratch.
-/

namespace OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1

open EuclideanGeometry SimpleGraph.TripartiteFromTriangles
open scoped Classical Finset

/-- Rainbow triple extraction from a dense family of non-vertical four-point lines. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²), δ * (S.card : ℝ) ^ 2 ≤ A.card →
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
        ∀ p ∈ S, ∀ q ∈ S, p ∈ L → q ∈ L → p ≠ q → p 0 ≠ q 0) →
      ∃ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card ∧
        (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) ∧
        (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) ∧
        ∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
          (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0

/-- Multiplicative consistency: a dense rainbow family of non-vertical collinear triples
contains a dense subfamily whose affine division parameters form a consistent cocycle. -/
def H2 : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ S : Finset ℝ²,
    N ≤ S.card → NonCollinearFor 5 (S : Set ℝ²) →
    ∀ T : Finset (S × S × S), ρ * (S.card : ℝ) ^ 2 ≤ T.card →
      (T : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) →
      (∃ c : ℝ² → Fin 3, ∀ e ∈ T, c e.1 = 0 ∧ c e.2.1 = 1 ∧ c e.2.2 = 2) →
      (∀ e ∈ T, line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] ∧
          (e.1 : ℝ²) 0 ≠ (e.2.1 : ℝ²) 0 ∧ (e.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0 ∧
          (e.2.1 : ℝ²) 0 ≠ (e.2.2 : ℝ²) 0) →
      ∃ U ⊆ T, η * (S.card : ℝ) ^ 2 ≤ U.card ∧
        ∀ a : (S × S × S) → ℝˣ,
          (∀ e ∈ U, (e.2.2 : ℝ²) = (a e : ℝ) • (e.1 : ℝ²) + (1 - (a e : ℝ)) • (e.2.1 : ℝ²)) →
          ∀ x i j, Relation.EqvGen (fun p q : ℝ² × ℝˣ =>
            ∃ e ∈ U, (e.2.2 : ℝ²) = p.1 ∧ (e.1 : ℝ²) = q.1 ∧ a e = q.2 / p.2)
            (x, i) (x, j) → i = j

lemma line_eq_of_mem_of_ne {x y p q : ℝ²} (hxy : x ≠ y) (hpq : p ≠ q)
    (hp : p ∈ line[ℝ, x, y]) (hq : q ∈ line[ℝ, x, y]) :
    line[ℝ, p, q] = line[ℝ, x, y] := by
  apply (AffineSubspace.eq_iff_direction_eq_of_mem (left_mem_affineSpan_pair ℝ p q) hp).mpr
  apply Submodule.eq_of_le_of_finrank_eq
  · exact AffineSubspace.direction_le (affineSpan_pair_le_of_mem_of_mem hp hq)
  · rw [direction_affineSpan, vectorSpan_pair, direction_affineSpan, vectorSpan_pair,
      finrank_span_singleton (vsub_ne_zero.mpr hpq),
      finrank_span_singleton (vsub_ne_zero.mpr hxy)]

lemma explicitDisjoint_of_injOn_line {S : Finset ℝ²} {U : Finset (S × S × S)}
    (hinj : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]))
    (hdist : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :
    ExplicitDisjoint U := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b c a' h1 h2
    obtain ⟨hab, _, hbc, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨ha'b, _, _, hc2⟩ := hdist (a', b, c) h2
    have hL1 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (b : ℝ²), (c : ℝ²)] = line[ℝ, (a' : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr ha'b) (Subtype.coe_ne_coe.mpr hbc)
        (right_mem_affineSpan_pair ℝ (a' : ℝ²) (b : ℝ²)) hc2
    have heq : (a, b, c) = (a', b, c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg Prod.fst heq
  · intro a b c b' h1 h2
    obtain ⟨hab, hac, _, hc1⟩ := hdist (a, b, c) h1
    obtain ⟨hab', _, _, hc2⟩ := hdist (a, b', c) h2
    have hL1 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab) (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b : ℝ²)) hc1
    have hL2 : line[ℝ, (a : ℝ²), (c : ℝ²)] = line[ℝ, (a : ℝ²), (b' : ℝ²)] :=
      line_eq_of_mem_of_ne (Subtype.coe_ne_coe.mpr hab') (Subtype.coe_ne_coe.mpr hac)
        (left_mem_affineSpan_pair ℝ (a : ℝ²) (b' : ℝ²)) hc2
    have heq : (a, b, c) = (a, b', c) := hinj h1 h2 (hL1.symm.trans hL2)
    exact congrArg (fun p => p.2.1) heq
  · intro a b c c' h1 h2
    have heq : (a, b, c) = (a, b, c') := hinj h1 h2 rfl
    exact congrArg (fun p => p.2.2) heq

lemma exists_unique_affine_ratio {x y z : ℝ²}
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) (hz : z ∈ line[ℝ, x, y]) :
    ∃! t : ℝ, z = (1 - t) • x + t • y ∧ t ≠ 0 ∧ t ≠ 1 := by
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hz
  have hzt : z = (1 - t) • x + t • y := by
    rw [← ht, AffineMap.lineMap_apply_module]
  have ht0 : t ≠ 0 := by
    rintro rfl
    apply hxz
    simpa using hzt.symm
  have ht1 : t ≠ 1 := by
    rintro rfl
    apply hyz
    simpa using hzt.symm
  refine ⟨t, ⟨hzt, ht0, ht1⟩, ?_⟩
  rintro t' ⟨hzt', -, -⟩
  have hsub : (t' - t) • (y - x) = 0 := by
    have hdiff : ((1 - t') • x + t' • y) - ((1 - t) • x + t • y) = 0 := by
      rw [← hzt', ← hzt, sub_self]
    rw [← hdiff]
    module
  rcases smul_eq_zero.mp hsub with h | h
  · exact sub_eq_zero.mp h
  · exact (sub_ne_zero.mpr hxy.symm h).elim

lemma four_lines_finite (S : Finset ℝ²) :
    (linesWithPointsFor 4 (S : Set ℝ²)).Finite := by
  apply (S.finite_toSet.image2 (fun p q => line[ℝ, p, q]) S.finite_toSet).subset
  rintro L ⟨⟨p, hp, q, hq, _, he⟩, _⟩
  exact ⟨p, hp, q, hq, he⟩

lemma four_points {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) :
    (S.filter (fun p => p ∈ L)).card = 4 := by
  have he : ((S.filter (fun p => p ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ S := by
    ext p
    simp [and_comm]
  rw [← Set.ncard_coe_finset, he]
  exact hL.2

lemma line_through {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) {p q : ℝ²}
    (hp : p ∈ L) (hq : q ∈ L) (hne : p ≠ q) : line[ℝ, p, q] = L := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  exact affineSpan_pair_eq_of_mem_of_mem_of_ne hp hq hne

lemma exists_unit_coeffs (x y z : ℝ²) : ∃ p : ℝˣ × ℝˣ,
    x ≠ y → x ≠ z → y ≠ z → z ∈ line[ℝ, x, y] →
      (p.1 : ℝ) + (p.2 : ℝ) = 1 ∧ z = (p.1 : ℝ) • x + (p.2 : ℝ) • y := by
  by_cases h : x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ z ∈ line[ℝ, x, y]
  · obtain ⟨hxy, hxz, hyz, hz⟩ := h
    obtain ⟨t, ⟨hzt, ht0, ht1⟩, -⟩ := exists_unique_affine_ratio hxy hxz hyz hz
    refine ⟨(Units.mk0 (1 - t) (sub_ne_zero.mpr (Ne.symm ht1)), Units.mk0 t ht0), ?_⟩
    intro _ _ _ _
    refine ⟨by simp, ?_⟩
    simpa using hzt
  · exact ⟨(1, 1), fun h1 h2 h3 h4 => (h ⟨h1, h2, h3, h4⟩).elim⟩

lemma h1_proof : H1 := by
  intro δ hδ
  refine ⟨δ / 27, by positivity, 0, ?_⟩
  intro S _ _ A hAcard hAprop
  have hA_mem : ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) := fun L hL => (hAprop L hL).1
  have hA3 : ∀ L ∈ A, 3 ≤ (S.filter (fun p => p ∈ L)).card := fun L hL => by
    rw [four_points (hA_mem L hL)]
    omega
  let pickP : ∀ L, L ∈ A → Finset ℝ² := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose
  have hPsub : ∀ L (hL : L ∈ A), pickP L hL ⊆ S.filter (fun p => p ∈ L) := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.1
  have hPcard : ∀ L (hL : L ∈ A), (pickP L hL).card = 3 := fun L hL =>
    (Finset.exists_subset_card_eq (hA3 L hL)).choose_spec.2
  let pickE : ∀ L (hL : L ∈ A), Fin 3 ≃ ↥(pickP L hL) := fun L hL =>
    (Fintype.equivOfCardEq (by rw [Fintype.card_coe, hPcard L hL, Fintype.card_fin])).symm
  have hpick_mem : ∀ L (hL : L ∈ A) (i : Fin 3),
      (pickE L hL i : ℝ²) ∈ S ∧ (pickE L hL i : ℝ²) ∈ L := fun L hL i =>
    Finset.mem_filter.mp (hPsub L hL (pickE L hL i).2)
  have hpick_ne : ∀ L (hL : L ∈ A) (i j : Fin 3), i ≠ j →
      (pickE L hL i : ℝ²) ≠ (pickE L hL j : ℝ²) := by
    intro L hL i j hij heq
    exact hij ((pickE L hL).injective (Subtype.ext heq))
  have hpick_x : ∀ L (hL : L ∈ A) (i j : Fin 3), i ≠ j →
      (pickE L hL i : ℝ²) 0 ≠ (pickE L hL j : ℝ²) 0 := by
    intro L hL i j hij
    exact (hAprop L hL).2 _ (hpick_mem L hL i).1 _ (hpick_mem L hL j).1
      (hpick_mem L hL i).2 (hpick_mem L hL j).2 (hpick_ne L hL i j hij)
  have hpick_line : ∀ L (hL : L ∈ A),
      line[ℝ, (pickE L hL 0 : ℝ²), (pickE L hL 1 : ℝ²)] = L := by
    intro L hL
    exact line_through (hA_mem L hL) (hpick_mem L hL 0).2 (hpick_mem L hL 1).2
      (hpick_ne L hL 0 1 (by decide))
  let part (f : ↥S → Fin 3) (i : Fin 3) : Finset ℝ² :=
    S.filter (fun p => ∃ h : p ∈ S, f ⟨p, h⟩ = i)
  let good (f : ↥S → Fin 3) (L : AffineSubspace ℝ ℝ²) : Prop :=
    ∃ hL : L ∈ A,
      (pickE L hL 0 : ℝ²) ∈ part f 0 ∧
      (pickE L hL 1 : ℝ²) ∈ part f 1 ∧
      (pickE L hL 2 : ℝ²) ∈ part f 2
  have hL_cnt : ∀ L ∈ A,
      Fintype.card (↥S → Fin 3) ≤
        27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
    intro L hL
    let P := pickP L hL
    have hPS : P ⊆ S := (hPsub L hL).trans (Finset.filter_subset _ S)
    let e : Fin 3 ≃ ↥P := pickE L hL
    let ι : (↥(S \ P) → Fin 3) → (↥S → Fin 3) := fun g x =>
      if hx : (x : ℝ²) ∈ P then e.symm ⟨x, hx⟩
      else g ⟨x, Finset.mem_sdiff.mpr ⟨x.2, hx⟩⟩
    have hinj : Function.Injective ι := by
      intro g₁ g₂ h
      funext y
      have hy := Finset.mem_sdiff.mp y.2
      have hx := congr_fun h ⟨y.1, hy.1⟩
      simp only [ι, dif_neg hy.2] at hx
      exact hx
    have hgood : ∀ g : ↥(S \ P) → Fin 3, good (ι g) L := by
      intro g
      have hmem_i : ∀ i : Fin 3, (e i : ℝ²) ∈ part (ι g) i := by
        intro i
        have hS : (e i : ℝ²) ∈ S := (hpick_mem L hL i).1
        have hP : (e i : ℝ²) ∈ P := (e i).2
        refine Finset.mem_filter.mpr ⟨hS, hS, ?_⟩
        simp only [ι, dif_pos hP]
        exact e.symm_apply_apply i
      exact ⟨hL, hmem_i 0, hmem_i 1, hmem_i 2⟩
    have hsub : Finset.univ.image ι ⊆ Finset.univ.filter (fun f : ↥S → Fin 3 => good f L) := by
      intro f hf
      obtain ⟨g, _, rfl⟩ := Finset.mem_image.mp hf
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgood g⟩
    have hle : Fintype.card (↥(S \ P) → Fin 3) ≤
        (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
      calc Fintype.card (↥(S \ P) → Fin 3)
          = (Finset.univ : Finset (↥(S \ P) → Fin 3)).card := (Finset.card_univ).symm
        _ = (Finset.univ.image ι).card := (Finset.card_image_of_injective _ hinj).symm
        _ ≤ (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := Finset.card_le_card hsub
    have hadd : (S \ P).card + 3 = S.card := by
      rw [← hPcard L hL]
      exact Finset.card_sdiff_add_card_eq_card hPS
    have hcards : Fintype.card (↥S → Fin 3) = 27 * Fintype.card (↥(S \ P) → Fin 3) := by
      simp only [Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
      rw [← hadd, pow_add]
      norm_num
      ring
    omega
  have hsum :
      A.card * Fintype.card (↥S → Fin 3) ≤
        ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
    calc A.card * Fintype.card (↥S → Fin 3)
        = ∑ _L ∈ A, Fintype.card (↥S → Fin 3) := by simp
      _ ≤ ∑ L ∈ A, 27 * (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card :=
          Finset.sum_le_sum fun L hL => hL_cnt L hL
      _ = 27 * ∑ L ∈ A, (Finset.univ.filter (fun f : ↥S → Fin 3 => good f L)).card := by
          rw [Finset.mul_sum]
      _ = 27 * ∑ f ∈ (Finset.univ : Finset (↥S → Fin 3)), (A.filter (fun L => good f L)).card := by
          congr 1
          exact Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun L f => good f L)
      _ = ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card := by
          rw [Finset.mul_sum]
  have hex : ∃ f : ↥S → Fin 3, A.card ≤ 27 * (A.filter (fun L => good f L)).card := by
    by_contra h
    push_neg at h
    have hlt : ∑ f : ↥S → Fin 3, 27 * (A.filter (fun L => good f L)).card <
        ∑ _f : ↥S → Fin 3, A.card :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun f _ => h f)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hlt
    rw [mul_comm (Fintype.card _)] at hlt
    omega
  obtain ⟨f, hf⟩ := hex
  let c : ℝ² → Fin 3 := fun p => if h : p ∈ S then f ⟨p, h⟩ else 0
  have hc_part : ∀ p i, p ∈ part f i → c p = i := by
    intro p i hp
    obtain ⟨_, hS, hfi⟩ := Finset.mem_filter.mp hp
    simp only [c, dif_pos hS]
    exact hfi
  let B := A.filter (fun L => good f L)
  have hBsub : B ⊆ A := Finset.filter_subset _ A
  let mkTriple : ↥B → ↥S × ↥S × ↥S := fun x =>
    let hA := hBsub x.2
    (⟨(pickE x.1 hA 0 : ℝ²), (hpick_mem x.1 hA 0).1⟩,
     ⟨(pickE x.1 hA 1 : ℝ²), (hpick_mem x.1 hA 1).1⟩,
     ⟨(pickE x.1 hA 2 : ℝ²), (hpick_mem x.1 hA 2).1⟩)
  have hmk_line : ∀ x : ↥B, line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] = x.1 := by
    intro x
    exact hpick_line x.1 (hBsub x.2)
  have hmk_inj : Function.Injective mkTriple := by
    intro x y hxy
    apply Subtype.ext
    calc x.1 = line[ℝ, ((mkTriple x).1 : ℝ²), ((mkTriple x).2.1 : ℝ²)] := (hmk_line x).symm
      _ = line[ℝ, ((mkTriple y).1 : ℝ²), ((mkTriple y).2.1 : ℝ²)] := by rw [hxy]
      _ = y.1 := hmk_line y
  let T : Finset (↥S × ↥S × ↥S) := B.attach.image mkTriple
  have hTcard : T.card = B.card := by
    rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_attach]
  refine ⟨T, ?_, ?_, ⟨c, ?_⟩, ?_⟩
  · rw [hTcard]
    have hfR : (A.card : ℝ) ≤ 27 * (B.card : ℝ) := by exact_mod_cast hf
    linarith
  · intro e₁ he₁ e₂ he₂ heq
    obtain ⟨x₁, _, rfl⟩ := Finset.mem_image.mp he₁
    obtain ⟨x₂, _, rfl⟩ := Finset.mem_image.mp he₂
    have hx : x₁ = x₂ := by
      apply Subtype.ext
      dsimp only at heq
      rw [hmk_line x₁, hmk_line x₂] at heq
      exact heq
    rw [hx]
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨_, hgood⟩ := Finset.mem_filter.mp x.2
    obtain ⟨_, h0, h1, h2⟩ := hgood
    exact ⟨hc_part _ _ h0, hc_part _ _ h1, hc_part _ _ h2⟩
  · intro e he
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hLA, _⟩ := Finset.mem_filter.mp x.2
    refine ⟨?_, ?_, hpick_x x.1 hLA 0 1 (by decide), hpick_x x.1 hLA 0 2 (by decide),
      hpick_x x.1 hLA 1 2 (by decide)⟩
    · rw [hmk_line x]
      exact hA_mem x.1 hLA
    · rw [hmk_line x]
      exact (hpick_mem x.1 hLA 2).2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 δ hδ
  obtain ⟨ρ, hρ, N₁, hN₁⟩ := h1 δ hδ
  obtain ⟨η, hη, N₂, hN₂⟩ := h2 ρ hρ
  refine ⟨η, hη, max N₁ N₂, ?_⟩
  intro S hN hnc A hA hAprop
  obtain ⟨T, hTcard, hTinj, hTc, hTprop⟩ :=
    hN₁ S ((le_max_left N₁ N₂).trans hN) hnc A hA hAprop
  obtain ⟨U, hUT, hUcard, hUeq⟩ :=
    hN₂ S ((le_max_right N₁ N₂).trans hN) hnc T hTcard hTinj hTc hTprop
  obtain ⟨c, hc⟩ := hTc
  have hUinj : (U : Set (S × S × S)).InjOn (fun e => line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)]) :=
    hTinj.mono (Finset.coe_subset.mpr hUT)
  have hdist : ∀ e ∈ U, e.1 ≠ e.2.1 ∧ e.1 ≠ e.2.2 ∧ e.2.1 ≠ e.2.2 ∧
      (e.2.2 : ℝ²) ∈ line[ℝ, (e.1 : ℝ²), (e.2.1 : ℝ²)] := by
    intro e he
    obtain ⟨_, hz, h01, h02, h12⟩ := hTprop e (hUT he)
    refine ⟨fun h => h01 (by rw [h]), fun h => h02 (by rw [h]), fun h => h12 (by rw [h]), hz⟩
  let ab : (S × S × S) → ℝˣ × ℝˣ := fun e =>
    Classical.choose (exists_unit_coeffs (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²))
  have hab : ∀ e ∈ U, ((ab e).1 : ℝ) + ((ab e).2 : ℝ) = 1 ∧
      (e.2.2 : ℝ²) = ((ab e).1 : ℝ) • (e.1 : ℝ²) + ((ab e).2 : ℝ) • (e.2.1 : ℝ²) := by
    intro e he
    obtain ⟨h01, h02, h12, hz⟩ := hdist e he
    exact Classical.choose_spec (exists_unit_coeffs (e.1 : ℝ²) (e.2.1 : ℝ²) (e.2.2 : ℝ²))
      (Subtype.coe_ne_coe.mpr h01) (Subtype.coe_ne_coe.mpr h02) (Subtype.coe_ne_coe.mpr h12) hz
  refine ⟨U, fun e => (ab e).1, fun e => (ab e).2, ⟨?_, hUinj, ?_, ⟨c, fun e he => hc e (hUT he)⟩,
    hab⟩, hUcard, ?_⟩
  · exact explicitDisjoint_of_injOn_line hUinj hdist
  · intro e he
    obtain ⟨h01, h02, h12, -⟩ := hdist e he
    exact ⟨h01, h02, h12, (hTprop e (hUT he)).1⟩
  · apply hUeq
    intro e he
    obtain ⟨hsum, heq⟩ := hab e he
    have hb : ((ab e).2 : ℝ) = 1 - ((ab e).1 : ℝ) := by linarith
    rw [heq, hb]

end OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R1_H1_R1_H2_R1
