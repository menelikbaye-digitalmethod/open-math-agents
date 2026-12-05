import OMAReductions.R_Erdos101_erdos_101_R1

/-!
# 1D Bézout line-root dichotomy, axis-aligned median-cross bisection, and dyadic degree bucketing

Reduces `OMA.R_Erdos101_erdos_101_R1.H1` (bounded-degree algebraic curve capture from dense
four-point-line stars) via extremal incidence decomposition rather than coordinate changes.

Unconditionally proved below:
1. `bezout_line_root_bound`: for every nonzero bivariate polynomial `F : MvPolynomial (Fin 2) ℝ`
   of total degree `≤ d` and every line `line[ℝ, u, v]` (`u ≠ v`), either `F` vanishes
   identically along the line or `F` has at most `d` roots on `S ∩ line[ℝ, u, v]`.
2. `line_misses_some_quadrant` and `four_line_has_same_quadrant_pair`: no straight line in `ℝ²`
   intersects all four open quadrants of any axis-aligned cross `(x0, y0)`, so every four-point
   line disjoint from `{x = x0} ∪ {y = y0}` must contain at least two distinct points inside the
   same open quadrant.
3. `exists_axis_median_cross`: every finite point set `S ⊆ ℝ²` admits an axis-aligned median
   cross `(x0, y0)` whose four open half-planes each contain at most `|S| / 2` points of `S`.

This splits `OMA.R_Erdos101_erdos_101_R1.H1` into:
- `H1`: simultaneous extraction of an axis-aligned median cross `(x0, y0)` and a dyadic
  `D`-near-regular off-cross subset `T' ⊆ T` (`τ |S| ≤ D`, `3 * D ≤ |S|`, `|T'| ≥ η |S|`,
  every `p ∈ T'` lying on `[D, 2 * D)` four-point lines of `S`);
- `H2`: bounded-degree algebraic curve capture on a dyadic `D`-near-regular off-cross core
  equipped with the median-cross half-plane caps, monochromatic-quadrant secant-pair property,
  and 1D Bézout line-root dichotomy.
-/

namespace OMA.R_Erdos101_erdos_101_R1_H1_R8

open EuclideanGeometry MvPolynomial
open scoped Classical Finset Polynomial

/-- Simultaneous axis-aligned median-cross bisection and dyadic near-regular degree-bucket
extraction on `T ⊆ S`. -/
def H1 : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ S T : Finset ℝ², N ≤ S.card → T ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      τ * (S.card : ℝ) ≤ T.card →
      (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * (S.card : ℝ) ≤ A.card ∧
        ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
      ∃ (x0 y0 : ℝ) (T' : Finset ℝ²) (D : ℕ),
        T' ⊆ T ∧
        2 * (S.filter (fun p => p 0 < x0)).card ≤ S.card ∧
        2 * (S.filter (fun p => x0 < p 0)).card ≤ S.card ∧
        2 * (S.filter (fun p => p 1 < y0)).card ≤ S.card ∧
        2 * (S.filter (fun p => y0 < p 1)).card ≤ S.card ∧
        (∀ p ∈ T', p 0 ≠ x0 ∧ p 1 ≠ y0) ∧
        η * (S.card : ℝ) ≤ T'.card ∧
        τ * (S.card : ℝ) ≤ D ∧
        3 * D ≤ S.card ∧
        ∀ p ∈ T',
          D ≤ ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card ∧
          ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card < 2 * D

/-- Bounded-degree algebraic curve capture for a dyadic `D`-near-regular off-cross core `(S, T', D)`
equipped with an axis-aligned median cross `(x0, y0)`, the monochromatic-quadrant secant-pair
property on every off-cross four-point line, and the 1D Bézout line-root bound. -/
def H2 : Prop :=
  ∀ τ η : ℝ, 0 < τ → 0 < η → ∃ d : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ,
    ∀ (S T' : Finset ℝ²) (x0 y0 : ℝ) (D : ℕ),
      N ≤ S.card → T' ⊆ S → NonCollinearFor 5 (S : Set ℝ²) →
      2 * (S.filter (fun p => p 0 < x0)).card ≤ S.card →
      2 * (S.filter (fun p => x0 < p 0)).card ≤ S.card →
      2 * (S.filter (fun p => p 1 < y0)).card ≤ S.card →
      2 * (S.filter (fun p => y0 < p 1)).card ≤ S.card →
      (∀ p ∈ T', p 0 ≠ x0 ∧ p 1 ≠ y0) →
      η * (S.card : ℝ) ≤ T'.card →
      τ * (S.card : ℝ) ≤ D →
      3 * D ≤ S.card →
      (∀ p ∈ T',
        D ≤ ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card ∧
        ((OMA.R_Erdos101_erdos_101_R1.four_lines_finite S).toFinset.filter (fun L => p ∈ L)).card < 2 * D) →
      (∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
        (∀ p ∈ S, p ∈ L → p 0 ≠ x0 ∧ p 1 ≠ y0) →
        ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
          (p 0 < x0 ↔ q 0 < x0) ∧ (p 1 < y0 ↔ q 1 < y0)) →
      (∀ (F : MvPolynomial (Fin 2) ℝ) (r : ℕ), F.totalDegree ≤ r →
        ∀ u v : ℝ², u ≠ v →
          (∀ t : ℝ, eval (fun i => (AffineMap.lineMap u v t) i) F = 0) ∨
          (S.filter (fun p => p ∈ line[ℝ, u, v] ∧ eval (fun i => p i) F = 0)).card ≤ r) →
      ∃ F : MvPolynomial (Fin 2) ℝ, F ≠ 0 ∧ F.totalDegree ≤ d ∧
        c * (S.card : ℝ) ≤ (T'.filter (fun p => eval (fun i => p i) F = 0)).card

/-- Exact 1D Bézout line-root dichotomy: any bivariate polynomial `F` of total degree `≤ r`
either vanishes identically on `line[ℝ, u, v]` (`u ≠ v`) or vanishes at `≤ r` points of
`S ∩ line[ℝ, u, v]`. -/
theorem bezout_line_root_bound (F : MvPolynomial (Fin 2) ℝ) {r : ℕ} (hdeg : F.totalDegree ≤ r)
    {u v : ℝ²} (huv : u ≠ v) (S : Finset ℝ²) :
    (∀ t : ℝ, eval (fun i => (AffineMap.lineMap u v t) i) F = 0) ∨
    (S.filter (fun p => p ∈ line[ℝ, u, v] ∧ eval (fun i => p i) F = 0)).card ≤ r := by
  let φ : Fin 2 → Polynomial ℝ := fun i => Polynomial.C (u i) + Polynomial.C (v i - u i) * Polynomial.X
  let g : Polynomial ℝ := MvPolynomial.eval₂ Polynomial.C φ F
  have hg_eval_aux : ∀ (P : MvPolynomial (Fin 2) ℝ) (t : ℝ),
      (MvPolynomial.eval₂ Polynomial.C φ P).eval t =
      eval (fun i => (AffineMap.lineMap u v t) i) P := by
    intro P t
    induction P using MvPolynomial.induction_on with
    | C a =>
      simp [MvPolynomial.eval₂_C, MvPolynomial.eval_C]
    | add p q hp hq =>
      simp [MvPolynomial.eval₂_add, Polynomial.eval_add, map_add, hp, hq]
    | mul_X p i hp =>
      simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_X, Polynomial.eval_mul, map_mul,
        MvPolynomial.eval_X, hp, φ, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X,
        AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, PiLp.sub_apply]
      ring
  have hg_eval : ∀ t : ℝ, g.eval t = eval (fun i => (AffineMap.lineMap u v t) i) F :=
    fun t => hg_eval_aux F t
  have hφ_deg : ∀ i : Fin 2, (φ i).natDegree ≤ 1 := by
    intro i
    dsimp only [φ]
    have h1 : (Polynomial.C (u i) + Polynomial.C (v i - u i) * Polynomial.X).natDegree ≤
        max (Polynomial.C (u i)).natDegree (Polynomial.C (v i - u i) * Polynomial.X).natDegree :=
      Polynomial.natDegree_add_le _ _
    have h2 : (Polynomial.C (v i - u i) * Polynomial.X).natDegree ≤
        (Polynomial.C (v i - u i)).natDegree + Polynomial.X.natDegree :=
      Polynomial.natDegree_mul_le
    simp only [Polynomial.natDegree_C, Polynomial.natDegree_X] at h1 h2
    omega
  have hg_deg : g.natDegree ≤ F.totalDegree := by
    dsimp only [g]
    rw [MvPolynomial.eval₂_eq']
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
    have hprod : (∏ i : Fin 2, (φ i) ^ (m i)) = (φ 0) ^ (m 0) * (φ 1) ^ (m 1) :=
      Fin.prod_univ_two _
    rw [hprod]
    have hm1 : (Polynomial.C (MvPolynomial.coeff m F) * ((φ 0) ^ (m 0) * (φ 1) ^ (m 1))).natDegree ≤
        (Polynomial.C (MvPolynomial.coeff m F)).natDegree +
          ((φ 0) ^ (m 0) * (φ 1) ^ (m 1)).natDegree :=
      Polynomial.natDegree_mul_le
    rw [Polynomial.natDegree_C, zero_add] at hm1
    have hm2 : ((φ 0) ^ (m 0) * (φ 1) ^ (m 1)).natDegree ≤
        ((φ 0) ^ (m 0)).natDegree + ((φ 1) ^ (m 1)).natDegree :=
      Polynomial.natDegree_mul_le
    have hp0 : ((φ 0) ^ (m 0)).natDegree ≤ m 0 * (φ 0).natDegree := Polynomial.natDegree_pow_le
    have hp1 : ((φ 1) ^ (m 1)).natDegree ≤ m 1 * (φ 1).natDegree := Polynomial.natDegree_pow_le
    have h01 : m 0 + m 1 ≤ F.totalDegree := by
      have hsup : m.sum (fun _ e => e) ≤ F.totalDegree :=
        Finset.le_sup (f := fun s : Fin 2 →₀ ℕ => s.sum fun _ e => e) hm
      have hmsum : m.sum (fun _ e => e) = m 0 + m 1 := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
      omega
    have hd0 := hφ_deg 0
    have hd1 := hφ_deg 1
    have hle0 : ((φ 0) ^ (m 0)).natDegree ≤ m 0 := hp0.trans (by nlinarith)
    have hle1 : ((φ 1) ^ (m 1)).natDegree ≤ m 1 := hp1.trans (by nlinarith)
    omega
  by_cases hg0 : g = 0
  · left
    intro t
    rw [← hg_eval t, hg0, Polynomial.eval_zero]
  · right
    let Shit : Finset ℝ² := S.filter (fun p => p ∈ line[ℝ, u, v] ∧ eval (fun i => p i) F = 0)
    let tOf (p : ℝ²) : ℝ :=
      if hp : p ∈ Shit then
        (mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2.1).choose
      else 0
    have ht_spec : ∀ p (hp : p ∈ Shit), AffineMap.lineMap u v (tOf p) = p := by
      intro p hp
      dsimp only [tOf]
      rw [dif_pos hp]
      exact (mem_affineSpan_pair_iff_exists_lineMap_eq.mp (Finset.mem_filter.mp hp).2.1).choose_spec
    have ht_inj : Set.InjOn tOf (Shit : Set ℝ²) := by
      intro p hp q hq heq
      rw [← ht_spec p hp, ← ht_spec q hq, heq]
    have hsub : Shit.image tOf ⊆ g.roots.toFinset := by
      intro t ht
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ht
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hg0]
      show g.eval (tOf p) = 0
      rw [hg_eval (tOf p), ht_spec p hp]
      exact (Finset.mem_filter.mp hp).2.2
    calc
      Shit.card = (Shit.image tOf).card := (Finset.card_image_of_injOn ht_inj).symm
      _ ≤ g.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ g.roots.card := Multiset.toFinset_card_le g.roots
      _ ≤ g.natDegree := Polynomial.card_roots' g
      _ ≤ F.totalDegree := hg_deg
      _ ≤ r := hdeg

/-- No straight line in `ℝ²` can intersect all four strict open quadrants of any axis-aligned
cross `(x0, y0)`. -/
theorem line_misses_some_quadrant (x0 y0 : ℝ) {u v : ℝ²} (huv : u ≠ v) :
    ¬ ((∃ p ∈ line[ℝ, u, v], x0 < p 0 ∧ y0 < p 1) ∧
       (∃ p ∈ line[ℝ, u, v], x0 < p 0 ∧ p 1 < y0) ∧
       (∃ p ∈ line[ℝ, u, v], p 0 < x0 ∧ y0 < p 1) ∧
       (∃ p ∈ line[ℝ, u, v], p 0 < x0 ∧ p 1 < y0)) := by
  rintro ⟨⟨p1, hp1, h1x, h1y⟩, ⟨p2, hp2, h2x, h2y⟩, ⟨p3, hp3, h3x, h3y⟩, ⟨p4, hp4, h4x, h4y⟩⟩
  obtain ⟨t1, ht1⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp1
  obtain ⟨t2, ht2⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp2
  obtain ⟨t3, ht3⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp3
  obtain ⟨t4, ht4⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp4
  let dx : ℝ := v 0 - u 0
  let dy : ℝ := v 1 - u 1
  have hc : ∀ (p : ℝ²) (t : ℝ), AffineMap.lineMap u v t = p →
      p 0 = u 0 + t * dx ∧ p 1 = u 1 + t * dy := by
    intro p t ht
    rw [← ht]
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, dx, dy]
    constructor <;> ring
  obtain ⟨e1x, e1y⟩ := hc p1 t1 ht1
  obtain ⟨e2x, e2y⟩ := hc p2 t2 ht2
  obtain ⟨e3x, e3y⟩ := hc p3 t3 ht3
  obtain ⟨e4x, e4y⟩ := hc p4 t4 ht4
  rw [e1x] at h1x; rw [e1y] at h1y
  rw [e2x] at h2x; rw [e2y] at h2y
  rw [e3x] at h3x; rw [e3y] at h3y
  rw [e4x] at h4x; rw [e4y] at h4y
  rcases lt_trichotomy dx 0 with hdxn | hdx0 | hdxp
  · rcases lt_trichotomy dy 0 with hdyn | hdy0 | hdyp
    · have a1 : (t2 * dx) * dy < (x0 - u 0) * dy := mul_lt_mul_of_neg_right (by linarith) hdyn
      have a2 : (y0 - u 1) * dx < (t2 * dy) * dx := mul_lt_mul_of_neg_right (by linarith) hdxn
      have a3 : (x0 - u 0) * dy < (t3 * dx) * dy := mul_lt_mul_of_neg_right (by linarith) hdyn
      have a4 : (t3 * dy) * dx < (y0 - u 1) * dx := mul_lt_mul_of_neg_right (by linarith) hdxn
      linarith [mul_right_comm t2 dx dy, mul_right_comm t3 dx dy]
    · rw [hdy0] at h1y h2y; linarith
    · have a1 : (x0 - u 0) * dy < (t1 * dx) * dy := mul_lt_mul_of_pos_right (by linarith) hdyp
      have a2 : (t1 * dy) * dx < (y0 - u 1) * dx := mul_lt_mul_of_neg_right (by linarith) hdxn
      have a3 : (y0 - u 1) * dx < (t4 * dy) * dx := mul_lt_mul_of_neg_right (by linarith) hdxn
      have a4 : (t4 * dx) * dy < (x0 - u 0) * dy := mul_lt_mul_of_pos_right (by linarith) hdyp
      linarith [mul_right_comm t1 dx dy, mul_right_comm t4 dx dy]
  · rw [hdx0] at h1x h3x; linarith
  · rcases lt_trichotomy dy 0 with hdyn | hdy0 | hdyp
    · have a1 : (t1 * dx) * dy < (x0 - u 0) * dy := mul_lt_mul_of_neg_right (by linarith) hdyn
      have a2 : (y0 - u 1) * dx < (t1 * dy) * dx := mul_lt_mul_of_pos_right (by linarith) hdxp
      have a3 : (x0 - u 0) * dy < (t4 * dx) * dy := mul_lt_mul_of_neg_right (by linarith) hdyn
      have a4 : (t4 * dy) * dx < (y0 - u 1) * dx := mul_lt_mul_of_pos_right (by linarith) hdxp
      linarith [mul_right_comm t1 dx dy, mul_right_comm t4 dx dy]
    · rw [hdy0] at h1y h2y; linarith
    · have a1 : (x0 - u 0) * dy < (t2 * dx) * dy := mul_lt_mul_of_pos_right (by linarith) hdyp
      have a2 : (t2 * dy) * dx < (y0 - u 1) * dx := mul_lt_mul_of_pos_right (by linarith) hdxp
      have a3 : (y0 - u 1) * dx < (t3 * dy) * dx := mul_lt_mul_of_pos_right (by linarith) hdxp
      have a4 : (t3 * dx) * dy < (x0 - u 0) * dy := mul_lt_mul_of_pos_right (by linarith) hdyp
      linarith [mul_right_comm t2 dx dy, mul_right_comm t3 dx dy]

/-- Every four-point line disjoint from an axis-aligned cross `{x = x0} ∪ {y = y0}` must contain
two distinct points in the same strict open quadrant. -/
theorem four_line_has_same_quadrant_pair {S : Finset ℝ²} {L : AffineSubspace ℝ ℝ²}
    (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²)) (x0 y0 : ℝ)
    (hoff : ∀ p ∈ S, p ∈ L → p 0 ≠ x0 ∧ p 1 ≠ y0) :
    ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
      (p 0 < x0 ↔ q 0 < x0) ∧ (p 1 < y0 ↔ q 1 < y0) := by
  let F : Finset ℝ² := S.filter (fun p => p ∈ L)
  have hF4 : F.card = 4 := OMA.R_Erdos101_erdos_101_R1.four_points hL
  obtain ⟨⟨u, _, v, _, huv, rfl⟩, _⟩ := hL
  let code : ℝ² → Bool × Bool := fun p => (decide (p 0 < x0), decide (p 1 < y0))
  have hnot_surj : ¬ (F.image code = Finset.univ) := by
    intro hsurj
    apply line_misses_some_quadrant x0 y0 huv
    have hex : ∀ b1 b2 : Bool, ∃ p ∈ F, code p = (b1, b2) := by
      intro b1 b2
      have hmem : (b1, b2) ∈ F.image code := by rw [hsurj]; exact Finset.mem_univ _
      exact Finset.mem_image.mp hmem
    obtain ⟨p1, hp1, hc1⟩ := hex false false
    obtain ⟨p2, hp2, hc2⟩ := hex false true
    obtain ⟨p3, hp3, hc3⟩ := hex true false
    obtain ⟨p4, hp4, hc4⟩ := hex true true
    have hlt_or_gt : ∀ p ∈ F, (decide (p 0 < x0) = false → x0 < p 0) ∧
        (decide (p 0 < x0) = true → p 0 < x0) ∧
        (decide (p 1 < y0) = false → y0 < p 1) ∧
        (decide (p 1 < y0) = true → p 1 < y0) := by
      intro p hp
      obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
      obtain ⟨hxne, hyne⟩ := hoff p hpS hpL
      refine ⟨fun h => ?_, fun h => of_decide_eq_true h, fun h => ?_, fun h => of_decide_eq_true h⟩
      · have hnot : ¬ (p 0 < x0) := of_decide_eq_false h
        exact lt_of_le_of_ne (le_of_not_gt hnot) hxne.symm
      · have hnot : ¬ (p 1 < y0) := of_decide_eq_false h
        exact lt_of_le_of_ne (le_of_not_gt hnot) hyne.symm
    have h1 := hlt_or_gt p1 hp1
    have h2 := hlt_or_gt p2 hp2
    have h3 := hlt_or_gt p3 hp3
    have h4 := hlt_or_gt p4 hp4
    simp only [code, Prod.mk.injEq] at hc1 hc2 hc3 hc4
    exact ⟨⟨p1, (Finset.mem_filter.mp hp1).2, h1.1 hc1.1, h1.2.2.1 hc1.2⟩,
      ⟨p2, (Finset.mem_filter.mp hp2).2, h2.1 hc2.1, h2.2.2.2 hc2.2⟩,
      ⟨p3, (Finset.mem_filter.mp hp3).2, h3.2.1 hc3.1, h3.2.2.1 hc3.2⟩,
      ⟨p4, (Finset.mem_filter.mp hp4).2, h4.2.1 hc4.1, h4.2.2.2 hc4.2⟩⟩
  have hlt : (F.image code).card < F.card := by
    have hsub : F.image code ⊂ (Finset.univ : Finset (Bool × Bool)) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hnot_surj⟩
    have hcard_lt : (F.image code).card < (Finset.univ : Finset (Bool × Bool)).card :=
      Finset.card_lt_card hsub
    have huniv : (Finset.univ : Finset (Bool × Bool)).card = 4 := by decide
    omega
  obtain ⟨p, hp, q, hq, hpq, hceq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun x hx => Finset.mem_image_of_mem code hx)
  obtain ⟨hpS, hpL⟩ := Finset.mem_filter.mp hp
  obtain ⟨hqS, hqL⟩ := Finset.mem_filter.mp hq
  simp only [code, Prod.mk.injEq, decide_eq_decide] at hceq
  exact ⟨p, hpS, q, hqS, hpL, hqL, hpq, hceq.1, hceq.2⟩

/-- 1D median cut for any real-valued coordinate on a finite set `S : Finset ℝ²`. -/
theorem exists_coord_median (S : Finset ℝ²) (f : ℝ² → ℝ) :
    ∃ m : ℝ, 2 * (S.filter (fun p => f p < m)).card ≤ S.card ∧
      2 * (S.filter (fun p => m < f p)).card ≤ S.card := by
  by_cases hSne : S.Nonempty
  · let M : Finset ℝ := S.image f
    have hMne : M.Nonempty := hSne.image f
    let A : Finset ℝ := M.filter (fun x => S.card ≤ 2 * (S.filter (fun p => f p ≤ x)).card)
    have hAne : A.Nonempty := by
      refine ⟨M.max' hMne, Finset.mem_filter.mpr ⟨Finset.max'_mem M hMne, ?_⟩⟩
      have hall : S.filter (fun p => f p ≤ M.max' hMne) = S := by
        ext p
        simp only [Finset.mem_filter, and_iff_left_iff_imp]
        intro hp
        exact Finset.le_max' M (f p) (Finset.mem_image_of_mem f hp)
      rw [hall]
      omega
    let m : ℝ := A.min' hAne
    have hmA : m ∈ A := Finset.min'_mem A hAne
    have hm_ge : S.card ≤ 2 * (S.filter (fun p => f p ≤ m)).card := (Finset.mem_filter.mp hmA).2
    have hright : 2 * (S.filter (fun p => m < f p)).card ≤ S.card := by
      have hsplit : (S.filter (fun p => f p ≤ m)).card +
          (S.filter (fun p => ¬ (f p ≤ m))).card = S.card :=
        Finset.card_filter_add_card_filter_not _
      have heq : S.filter (fun p => m < f p) = S.filter (fun p => ¬ (f p ≤ m)) := by
        ext p; simp [not_le]
      rw [heq]; omega
    have hleft : 2 * (S.filter (fun p => f p < m)).card ≤ S.card := by
      let L : Finset ℝ := M.filter (fun x => x < m)
      by_cases hLne : L.Nonempty
      · let prev : ℝ := L.max' hLne
        have hprevL : prev ∈ L := Finset.max'_mem L hLne
        have hprevM : prev ∈ M := (Finset.mem_filter.mp hprevL).1
        have hprev_lt : prev < m := (Finset.mem_filter.mp hprevL).2
        have hprev_notA : prev ∉ A := by
          intro hpA
          have hle : m ≤ prev := Finset.min'_le A prev hpA
          linarith
        have hprev_card : 2 * (S.filter (fun p => f p ≤ prev)).card < S.card := by
          by_contra hge
          push Not at hge
          exact hprev_notA (Finset.mem_filter.mpr ⟨hprevM, hge⟩)
        have hsub : S.filter (fun p => f p < m) ⊆ S.filter (fun p => f p ≤ prev) := by
          intro p hp
          obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpS, Finset.le_max' L (f p)
            (Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hpS, hpm⟩)⟩
        have hle := Finset.card_le_card hsub
        omega
      · have hemp : S.filter (fun p => f p < m) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro p hp
          obtain ⟨hpS, hpm⟩ := Finset.mem_filter.mp hp
          exact hLne ⟨f p, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem f hpS, hpm⟩⟩
        rw [hemp]; simp
    exact ⟨m, hleft, hright⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hSne
    subst hSne
    exact ⟨0, by simp, by simp⟩

/-- Main reduction: simultaneous axis-aligned median-cross bisection + dyadic degree bucketing
(`H1`) and dyadic Bézout/quadrant algebraic curve capture (`H2`) imply
`OMA.R_Erdos101_erdos_101_R1.H1`. -/
theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R1.H1 := by
  intro h1 h2 τ hτ
  obtain ⟨η, hη, N1, hextr⟩ := h1 τ hτ
  obtain ⟨d, c, hc, N2, hcap⟩ := h2 τ η hτ hη
  refine ⟨d, c, hc, max N1 N2, fun S T hSN hTS h5 hTcard hTdeg => ?_⟩
  obtain ⟨x0, y0, T', D, hT'T, hxlo, hxhi, hylo, hyhi, hoff, hT'card, hDge, hDle, hT'deg⟩ :=
    hextr S T ((le_max_left _ _).trans hSN) hTS h5 hTcard hTdeg
  have hT'S : T' ⊆ S := hT'T.trans hTS
  have hquad : ∀ L ∈ linesWithPointsFor 4 (S : Set ℝ²),
      (∀ p ∈ S, p ∈ L → p 0 ≠ x0 ∧ p 1 ≠ y0) →
      ∃ p ∈ S, ∃ q ∈ S, p ∈ L ∧ q ∈ L ∧ p ≠ q ∧
        (p 0 < x0 ↔ q 0 < x0) ∧ (p 1 < y0 ↔ q 1 < y0) :=
    fun L hL hLoff => four_line_has_same_quadrant_pair hL x0 y0 hLoff
  have hbez : ∀ (F : MvPolynomial (Fin 2) ℝ) (r : ℕ), F.totalDegree ≤ r →
      ∀ u v : ℝ², u ≠ v →
        (∀ t : ℝ, eval (fun i => (AffineMap.lineMap u v t) i) F = 0) ∨
        (S.filter (fun p => p ∈ line[ℝ, u, v] ∧ eval (fun i => p i) F = 0)).card ≤ r :=
    fun F r hdeg u v huv => bezout_line_root_bound F hdeg huv S
  obtain ⟨F, hFne, hFdeg, hFcap⟩ :=
    hcap S T' x0 y0 D ((le_max_right _ _).trans hSN) hT'S h5 hxlo hxhi hylo hyhi
      hoff hT'card hDge hDle hT'deg hquad hbez
  refine ⟨F, hFne, hFdeg, ?_⟩
  have hsub : T'.filter (fun p => eval (fun i => p i) F = 0) ⊆
      T.filter (fun p => eval (fun i => p i) F = 0) :=
    Finset.filter_subset_filter _ hT'T
  have hle : ((T'.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) ≤
      ((T.filter (fun p => eval (fun i => p i) F = 0)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  linarith

end OMA.R_Erdos101_erdos_101_R1_H1_R8
