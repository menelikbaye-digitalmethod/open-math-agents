import FormalConjectures.ErdosProblems.«101»

/-!
# Circular polarity and symmetric unit dot-product (`⟨p, q⟩ = 1`) sparsity

Reduces `Erdos101.erdos_101` via circular reciprocation (polar duality in the unit circle
`S¹ ⊆ ℝ²`), mapping a planar point set `S` shifted away from all spanned lines to a
symmetric unit dot-product incidence configuration `(P, Q)` where point-line incidence is
governed identically by `p 0 * q 0 + p 1 * q 1 = 1`.

Unconditionally proved below:
1. Off-arrangement origin existence (`exists_off_origin`): every finite set `T ⊆ ℝ²` admits a
   translation center `o ∈ ℝ²` lying on no line spanned by distinct points of `T`.
2. Exact polar-point bijection (`unique_polar_of_line_avoiding_zero`): every planar line `L`
   avoiding `0` has a unique polar point `q ∈ ℝ² \ {0}` such that
   `p ∈ L ↔ p 0 * q 0 + p 1 * q 1 = 1`, given explicitly by
   `q = ((v 1 - u 1) / Δ, (u 0 - v 0) / Δ)` with `Δ = u 0 * v 1 - u 1 * v 0 ≠ 0`.
3. Automatic linear-space uniqueness (`polar_unique_of_two_pts`): any two distinct points
   `p1 ≠ p2` in `ℝ²` satisfying `⟨p1, q⟩ = 1` and `⟨p2, q⟩ = 1` automatically have nonzero
   determinant `p1 0 * p2 1 - p1 1 * p2 0 ≠ 0`, hence determine `q` uniquely.
4. Orthogonal `O(2)` rotational invariance (`orthogonal_preserves_dot_one`): every planar
   rotation `(c, s)` (`c^2 + s^2 = 1`) preserves the unit dot-product incidence relation
   `⟨p, q⟩ = 1` identically across all directions without vertical-line exclusions.

This splits `Erdos101.erdos_101` into:
- `H1`: minimum-degree unit dot-product core extraction (`P' ⊆ P`, `Q' ⊆ Q`);
- `H2`: subquadratic sparsity of five-free, minimum-degree unit dot-product (`⟨p, q⟩ = 1`)
  four-regular configurations `(P', Q')` in `ℝ² \ {0}`.
-/

namespace OMA.R_Erdos101_erdos_101_R13

open EuclideanGeometry Filter Asymptotics
open scoped Classical Finset

/-- Minimum-degree unit dot-product core extraction: from any sufficiently large five-free
configuration `(P, Q)` in `ℝ² \ {0}` where every `q ∈ Q` has exact `⟨p, q⟩ = 1` degree `4`
in `P` and `|Q| ≥ δ |P|^2`, extract a linear-sized core `(P', Q')` retaining exact `4`-regularity
on `Q'`, quadratic `|Q'| ≥ η |P'|^2`, and linear minimum degree `≥ η |P'|` on `P'`. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ,
    ∀ P Q : Finset ℝ², N ≤ P.card →
      (∀ q : ℝ², (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
      δ * (P.card : ℝ) ^ 2 ≤ Q.card →
      ∃ P' Q' : Finset ℝ², P' ⊆ P ∧ Q' ⊆ Q ∧
        η * (P.card : ℝ) ≤ P'.card ∧
        η * (P'.card : ℝ) ^ 2 ≤ Q'.card ∧
        (∀ q ∈ Q', (P'.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) ∧
        (∀ p ∈ P', η * (P'.card : ℝ) ≤
          (Q'.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card)

/-- Subquadratic sparsity of five-free, minimum-degree unit dot-product (`⟨p, q⟩ = 1`)
four-regular configurations `(P, Q)` in `ℝ²`. -/
def H2 : Prop :=
  ∀ η : ℝ, 0 < η → ∃ N : ℕ,
    ∀ P Q : Finset ℝ², N ≤ P.card →
      (∀ q : ℝ², (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4) →
      (∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4) →
      (∀ p ∈ P, η * (P.card : ℝ) ≤
        (Q.filter (fun q => p 0 * q 0 + p 1 * q 1 = 1)).card) →
      (Q.card : ℝ) < η * (P.card : ℝ) ^ 2

/-- Rotational `O(2)` invariance of the Euclidean unit dot-product relation. -/
theorem orthogonal_preserves_dot_one {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) (p q : ℝ²) :
    (c * p 0 - s * p 1) * (c * q 0 - s * q 1) + (s * p 0 + c * p 1) * (s * q 0 + c * q 1) =
    p 0 * q 0 + p 1 * q 1 := by
  linear_combination (p 0 * q 0 + p 1 * q 1) * hcs

/-- Automatic linear-space uniqueness for circular polarity: any two distinct points `p1 ≠ p2`
incident to the same polar point `q1` under `⟨p, q⟩ = 1` determine `q1` uniquely. -/
theorem polar_unique_of_two_pts {p1 p2 q1 q2 : ℝ²} (hne : p1 ≠ p2)
    (h11 : p1 0 * q1 0 + p1 1 * q1 1 = 1) (h21 : p2 0 * q1 0 + p2 1 * q1 1 = 1)
    (h12 : p1 0 * q2 0 + p1 1 * q2 1 = 1) (h22 : p2 0 * q2 0 + p2 1 * q2 1 = 1) :
    q1 = q2 := by
  have hdet : p1 0 * p2 1 - p1 1 * p2 0 ≠ 0 := by
    intro h0
    apply hne
    ext i; fin_cases i
    · have : p1 0 - p2 0 = 0 := by
        linear_combination p2 0 * h11 - p1 0 * h21 + q1 1 * h0
      exact sub_eq_zero.mp this
    · have : p1 1 - p2 1 = 0 := by
        linear_combination p2 1 * h11 - p1 1 * h21 - q1 0 * h0
      exact sub_eq_zero.mp this
  ext i; fin_cases i
  · have hmul : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 0 - q2 0) = 0 := by
      linear_combination p2 1 * (h11 - h12) - p1 1 * (h21 - h22)
    have hdiff := (mul_eq_zero.mp hmul).resolve_left hdet
    exact sub_eq_zero.mp hdiff
  · have hmul : (p1 0 * p2 1 - p1 1 * p2 0) * (q1 1 - q2 1) = 0 := by
      linear_combination p1 0 * (h21 - h22) - p2 0 * (h11 - h12)
    have hdiff := (mul_eq_zero.mp hmul).resolve_left hdet
    exact sub_eq_zero.mp hdiff

/-- Every finite point set `T ⊆ ℝ²` admits an off-arrangement origin `o ∈ ℝ²` lying on no
line spanned by two distinct points of `T`. -/
theorem exists_off_origin (T : Finset ℝ²) :
    ∃ o : ℝ², ∀ a ∈ T, ∀ b ∈ T, a ≠ b → o ∉ line[ℝ, a, b] := by
  let x0 : ℝ := 1 + ∑ p ∈ T, |p 0|
  let ybad : ℝ² × ℝ² → ℝ := fun pq =>
    pq.1 1 + ((x0 - pq.1 0) / (pq.2 0 - pq.1 0)) * (pq.2 1 - pq.1 1)
  let y0 : ℝ := 1 + ∑ pq ∈ T ×ˢ T, |ybad pq|
  let o : ℝ² := x0 • EuclideanSpace.single 0 (1 : ℝ) + y0 • EuclideanSpace.single 1 (1 : ℝ)
  have ho0 : o 0 = x0 := by
    simp [o, EuclideanSpace.single_apply]
  have ho1 : o 1 = y0 := by
    simp [o, EuclideanSpace.single_apply]
  refine ⟨o, fun a ha b hb hab hoL => ?_⟩
  obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hoL
  have h0eq : (1 - t) * a 0 + t * b 0 = x0 := by
    have h := congrArg (fun p : ℝ² => p 0) ht
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, ho0] at h
    linarith
  have h1eq : (1 - t) * a 1 + t * b 1 = y0 := by
    have h := congrArg (fun p : ℝ² => p 1) ht
    simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, ho1] at h
    linarith
  have ha_lt : a 0 < x0 := by
    have h1 : |a 0| ≤ ∑ p ∈ T, |p 0| :=
      Finset.single_le_sum (fun p _ => abs_nonneg (p 0)) ha
    have h2 : a 0 ≤ |a 0| := le_abs_self (a 0)
    dsimp only [x0]
    linarith
  by_cases hba : b 0 - a 0 = 0
  · have : a 0 = x0 := by linear_combination h0eq - t * hba
    linarith
  · have ht_eq : t = (x0 - a 0) / (b 0 - a 0) := by
      field_simp [hba]
      linarith
    have hy_eq : y0 = ybad (a, b) := by
      dsimp only [ybad]
      rw [← ht_eq]
      linarith
    have hy_lt : ybad (a, b) < y0 := by
      have h1 : |ybad (a, b)| ≤ ∑ pq ∈ T ×ˢ T, |ybad pq| :=
        Finset.single_le_sum (fun pq _ => abs_nonneg (ybad pq)) (Finset.mem_product.mpr ⟨ha, hb⟩)
      have h2 : ybad (a, b) ≤ |ybad (a, b)| := le_abs_self _
      dsimp only [y0]
      linarith
    linarith

/-- Exact circular polar point for any line `line[ℝ, u, v]` avoiding the origin `0`: there exists
a unique `q : ℝ²` such that `∀ p : ℝ², p ∈ line[ℝ, u, v] ↔ p 0 * q 0 + p 1 * q 1 = 1`. -/
theorem unique_polar_of_line_avoiding_zero {u v : ℝ²} (huv : u ≠ v)
    (h0 : (0 : ℝ²) ∉ line[ℝ, u, v]) :
    ∃! q : ℝ², ∀ p : ℝ², p ∈ line[ℝ, u, v] ↔ p 0 * q 0 + p 1 * q 1 = 1 := by
  let Δ : ℝ := u 0 * v 1 - u 1 * v 0
  have hΔ : Δ ≠ 0 := by
    intro hΔ0
    apply h0
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    have hpos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
      by_contra hle
      apply huv
      ext i; fin_cases i
      · exact (sub_eq_zero.mp (by nlinarith : v 0 - u 0 = 0)).symm
      · exact (sub_eq_zero.mp (by nlinarith : v 1 - u 1 = 0)).symm
    have hne : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := ne_of_gt hpos
    refine ⟨((-u 0) * (v 0 - u 0) + (-u 1) * (v 1 - u 1)) /
        ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2), ?_⟩
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]
      field_simp [hne]
      dsimp only [Δ] at hΔ0
      linear_combination (v 1 - u 1) * hΔ0
    · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
        PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply]
      field_simp [hne]
      dsimp only [Δ] at hΔ0
      linear_combination -(v 0 - u 0) * hΔ0
  let q : ℝ² :=
    ((v 1 - u 1) / Δ) • EuclideanSpace.single 0 (1 : ℝ) +
    ((u 0 - v 0) / Δ) • EuclideanSpace.single 1 (1 : ℝ)
  have hq0 : q 0 = (v 1 - u 1) / Δ := by simp [q]
  have hq1 : q 1 = (u 0 - v 0) / Δ := by simp [q]
  have hq_iff : ∀ p : ℝ², p ∈ line[ℝ, u, v] ↔ p 0 * q 0 + p 1 * q 1 = 1 := by
    intro p
    constructor
    · intro hp
      obtain ⟨t, rfl⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hp
      simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, hq0, hq1]
      field_simp [hΔ]
      dsimp only [Δ]
      ring
    · intro hdot
      rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
      have hdet : (v 0 - u 0) * (p 1 - u 1) - (v 1 - u 1) * (p 0 - u 0) = 0 := by
        rw [hq0, hq1] at hdot
        have hmul : Δ * (p 0 * ((v 1 - u 1) / Δ) + p 1 * ((u 0 - v 0) / Δ)) = Δ * 1 :=
          congrArg (Δ * ·) hdot
        have h1 : Δ * (p 0 * ((v 1 - u 1) / Δ) + p 1 * ((u 0 - v 0) / Δ)) =
            p 0 * (v 1 - u 1) + p 1 * (u 0 - v 0) := by
          field_simp [hΔ]
        dsimp only [Δ] at hmul h1
        linarith
      have hpos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
        by_contra hle
        apply huv
        ext i; fin_cases i
        · exact (sub_eq_zero.mp (by nlinarith : v 0 - u 0 = 0)).symm
        · exact (sub_eq_zero.mp (by nlinarith : v 1 - u 1 = 0)).symm
      have hne : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := ne_of_gt hpos
      refine ⟨((p 0 - u 0) * (v 0 - u 0) + (p 1 - u 1) * (v 1 - u 1)) /
          ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2), ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        field_simp [hne]
        linear_combination (v 1 - u 1) * hdet
      · simp only [Fin.mk_one, Fin.isValue, AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub,
          PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
        field_simp [hne]
        linear_combination -(v 0 - u 0) * hdet
  refine ⟨q, hq_iff, fun q' hq' => ?_⟩
  have hu1 : u 0 * q 0 + u 1 * q 1 = 1 := (hq_iff u).mp (left_mem_affineSpan_pair ℝ u v)
  have hv1 : v 0 * q 0 + v 1 * q 1 = 1 := (hq_iff v).mp (right_mem_affineSpan_pair ℝ u v)
  have hu2 : u 0 * q' 0 + u 1 * q' 1 = 1 := (hq' u).mp (left_mem_affineSpan_pair ℝ u v)
  have hv2 : v 0 * q' 0 + v 1 * q' 1 = 1 := (hq' v).mp (right_mem_affineSpan_pair ℝ u v)
  exact (polar_unique_of_two_pts huv hu1 hv1 hu2 hv2).symm

lemma four_lines_finite (T : Finset ℝ²) : (linesWithPointsFor 4 (T : Set ℝ²)).Finite := by
  have hsub : linesWithPointsFor 4 (T : Set ℝ²) ⊆
      ((T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2]) : Set (AffineSubspace ℝ ℝ²)) := by
    intro L hL
    obtain ⟨⟨a, ha, b, hb, _, rfl⟩, _⟩ := hL
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩)
  exact ((T ×ˢ T).image (fun pq => line[ℝ, pq.1, pq.2])).finite_toSet.subset hsub

/-- Main reduction: unit dot-product core extraction (`H1`) and five-free unit dot-product
four-regular sparsity (`H2`) imply Erdős Problem 101. -/
theorem main : H1 → H2 → type_of% @Erdos101.erdos_101 := by
  intro h1 h2
  apply IsLittleO.of_bound
  intro ε hε
  obtain ⟨η, hη, N1, hcore⟩ := h1 ε hε
  obtain ⟨N2, hsparse⟩ := h2 η hη
  let N0 : ℕ := max N1 (⌈(N2 : ℝ) / η⌉₊ + 1)
  filter_upwards [eventually_ge_atTop N0] with n hn
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (sq_nonneg _)]
  have hmax : Erdos101.numLinesWithFourPointMax n ≤ ⌊ε * (n : ℝ) ^ 2⌋₊ := by
    apply csSup_le'
    rintro b ⟨S, hcard, hfin, hS, rfl⟩
    let T : Finset ℝ² := hfin.toFinset
    have he : (T : Set ℝ²) = S := hfin.coe_toFinset
    have hTcard : T.card = n := (Set.ncard_eq_toFinset_card S hfin).symm.trans hcard
    have hTnc : NonCollinearFor 5 (T : Set ℝ²) := he.symm ▸ hS
    apply Nat.le_floor
    by_contra hgt
    push Not at hgt
    obtain ⟨o, ho⟩ := exists_off_origin T
    let sh : ℝ² → ℝ² := fun p => p - o
    have hsh_inj : Function.Injective sh := fun x y hxy => sub_left_injective hxy
    let P : Finset ℝ² := T.image sh
    have hPcard : P.card = n := (Finset.card_image_of_injective T hsh_inj).trans hTcard
    have hP5 : ∀ q : ℝ², (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4 := by
      intro q
      by_contra h5
      have hge5 : 5 ≤ (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card := by omega
      obtain ⟨F, hFsub, hF5⟩ := Finset.exists_subset_card_eq hge5
      have hF_dot : ∀ p ∈ F, p 0 * q 0 + p 1 * q 1 = 1 :=
        fun p hp => (Finset.mem_filter.mp (hFsub hp)).2
      let A : Finset ℝ² := T.filter (fun x => sh x ∈ F)
      have hAimg : A.image sh = F := by
        ext p
        simp only [A, Finset.mem_image, Finset.mem_filter]
        constructor
        · rintro ⟨x, ⟨_, hxF⟩, rfl⟩; exact hxF
        · intro hpF
          obtain ⟨x, hxT, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp (hFsub hpF)).1
          exact ⟨x, ⟨hxT, hpF⟩, rfl⟩
      have hAcard : A.card = 5 := by
        have := Finset.card_image_of_injective A hsh_inj
        rw [hAimg, hF5] at this
        exact this.symm
      have hAcol : Collinear ℝ (A : Set ℝ²) := by
        have h1lt : 1 < A.card := by omega
        obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp h1lt
        have hu_dot : (sh u) 0 * q 0 + (sh u) 1 * q 1 = 1 := hF_dot _ (Finset.mem_filter.mp hu).2
        have hv_dot : (sh v) 0 * q 0 + (sh v) 1 * q 1 = 1 := hF_dot _ (Finset.mem_filter.mp hv).2
        have hqne : q 0 ^ 2 + q 1 ^ 2 ≠ 0 := by
          intro hq0
          have h0 : q 0 = 0 := by nlinarith
          have h1 : q 1 = 0 := by nlinarith
          rw [h0, h1] at hu_dot
          norm_num at hu_dot
        rw [collinear_iff_of_mem hu]
        refine ⟨v - u, fun x hx => ?_⟩
        have hx_dot : (sh x) 0 * q 0 + (sh x) 1 * q 1 = 1 := hF_dot _ (Finset.mem_filter.mp hx).2
        have hdet : (v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0) = 0 := by
          have hvu : (v 0 - u 0) * q 0 + (v 1 - u 1) * q 1 = 0 := by
            simp only [sh, PiLp.sub_apply] at hu_dot hv_dot
            linarith
          have hxu : (x 0 - u 0) * q 0 + (x 1 - u 1) * q 1 = 0 := by
            simp only [sh, PiLp.sub_apply] at hu_dot hx_dot
            linarith
          have hq0mul : q 0 * ((v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0)) = 0 := by
            linear_combination (x 1 - u 1) * hvu - (v 1 - u 1) * hxu
          have hq1mul : q 1 * ((v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0)) = 0 := by
            linear_combination (v 0 - u 0) * hxu - (x 0 - u 0) * hvu
          have hsq : (q 0 ^ 2 + q 1 ^ 2) *
              ((v 0 - u 0) * (x 1 - u 1) - (v 1 - u 1) * (x 0 - u 0)) = 0 := by
            linear_combination q 0 * hq0mul + q 1 * hq1mul
          exact (mul_eq_zero.mp hsq).resolve_left hqne
        have hpos : 0 < (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
          by_contra hle
          apply huv
          ext i; fin_cases i
          · exact (sub_eq_zero.mp (by nlinarith : v 0 - u 0 = 0)).symm
          · exact (sub_eq_zero.mp (by nlinarith : v 1 - u 1 = 0)).symm
        have hne : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 ≠ 0 := ne_of_gt hpos
        refine ⟨((x 0 - u 0) * (v 0 - u 0) + (x 1 - u 1) * (v 1 - u 1)) /
            ((v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2), ?_⟩
        ext i; fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          field_simp [hne]
          linear_combination -(v 1 - u 1) * hdet
        · simp only [Fin.mk_one, Fin.isValue, vadd_eq_add, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, PiLp.sub_apply]
          field_simp [hne]
          linear_combination (v 0 - u 0) * hdet
      exact hTnc (A : Set ℝ²) (Finset.coe_subset.mpr (Finset.filter_subset _ T))
        A.finite_toSet (by simpa [Set.ncard_coe_finset] using hAcard) hAcol
    let Lfin : Finset (AffineSubspace ℝ ℝ²) := (four_lines_finite T).toFinset
    have hLfin_card : Lfin.card = (linesWithPointsFor 4 S).ncard := by
      rw [← he, ← Set.ncard_coe_finset]
      congr 1
      exact (four_lines_finite T).coe_toFinset
    have hex_polar : ∀ L ∈ Lfin, ∃ q : ℝ², ∀ x : ℝ², x ∈ L ↔ (sh x) 0 * q 0 + (sh x) 1 * q 1 = 1 := by
      intro L hL
      obtain ⟨⟨a, ha, b, hb, hab, rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hL
      have h0not : (0 : ℝ²) ∉ line[ℝ, sh a, sh b] := by
        intro h0in
        obtain ⟨t, ht⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp h0in
        apply ho a ha b hb hab
        rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
        refine ⟨t, ?_⟩
        ext i
        have hi := congrArg (fun p : ℝ² => p i) ht
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, PiLp.zero_apply, sh] at hi ⊢
        linarith
      have hsh_ab : sh a ≠ sh b := fun h => hab (hsh_inj h)
      obtain ⟨q, hq, _⟩ := unique_polar_of_line_avoiding_zero hsh_ab h0not
      refine ⟨q, fun x => ?_⟩
      rw [← hq (sh x), mem_affineSpan_pair_iff_exists_lineMap_eq,
        mem_affineSpan_pair_iff_exists_lineMap_eq]
      constructor
      · rintro ⟨t, rfl⟩
        refine ⟨t, ?_⟩
        ext i
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, sh]
        ring
      · rintro ⟨t, ht⟩
        refine ⟨t, ?_⟩
        ext i
        have hi := congrArg (fun p : ℝ² => p i) ht
        simp only [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub, PiLp.add_apply,
          PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply, sh] at hi ⊢
        linarith
    let polarOf (L : AffineSubspace ℝ ℝ²) : ℝ² :=
      if hL : L ∈ Lfin then (hex_polar L hL).choose else 0
    have hpolar_spec : ∀ L (hL : L ∈ Lfin), ∀ x : ℝ²,
        x ∈ L ↔ (sh x) 0 * (polarOf L) 0 + (sh x) 1 * (polarOf L) 1 = 1 := by
      intro L hL
      dsimp only [polarOf]
      rw [dif_pos hL]
      exact (hex_polar L hL).choose_spec
    have hpolar_card : ∀ L ∈ Lfin,
        (P.filter (fun p => p 0 * (polarOf L) 0 + p 1 * (polarOf L) 1 = 1)).card = 4 := by
      intro L hL
      have hfilt : P.filter (fun p => p 0 * (polarOf L) 0 + p 1 * (polarOf L) 1 = 1) =
          (T.filter (fun x => x ∈ L)).image sh := by
        ext p
        simp only [P, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hxT, rfl⟩, hdot⟩
          exact ⟨x, ⟨hxT, (hpolar_spec L hL x).mpr hdot⟩, rfl⟩
        · rintro ⟨x, ⟨hxT, hxL⟩, rfl⟩
          exact ⟨⟨x, hxT, rfl⟩, (hpolar_spec L hL x).mp hxL⟩
      rw [hfilt, Finset.card_image_of_injective _ hsh_inj]
      have hL4 : L ∈ linesWithPointsFor 4 (T : Set ℝ²) := (four_lines_finite T).mem_toFinset.mp hL
      have hset : ((T.filter (fun x => x ∈ L) : Finset ℝ²) : Set ℝ²) = (L : Set ℝ²) ∩ (T : Set ℝ²) := by
        ext x; simp [and_comm]
      rw [← Set.ncard_coe_finset, hset]
      exact hL4.2
    have hpolar_inj : Set.InjOn polarOf (Lfin : Set (AffineSubspace ℝ ℝ²)) := by
      intro L1 hL1 L2 hL2 heq
      have h1card : 1 < (T.filter (fun x => x ∈ L1)).card := by
        have hc := hpolar_card L1 hL1
        have hfilt : P.filter (fun p => p 0 * (polarOf L1) 0 + p 1 * (polarOf L1) 1 = 1) =
            (T.filter (fun x => x ∈ L1)).image sh := by
          ext p
          simp only [P, Finset.mem_filter, Finset.mem_image]
          constructor
          · rintro ⟨⟨x, hxT, rfl⟩, hdot⟩
            exact ⟨x, ⟨hxT, (hpolar_spec L1 hL1 x).mpr hdot⟩, rfl⟩
          · rintro ⟨x, ⟨hxT, hxL⟩, rfl⟩
            exact ⟨⟨x, hxT, rfl⟩, (hpolar_spec L1 hL1 x).mp hxL⟩
        rw [hfilt, Finset.card_image_of_injective _ hsh_inj] at hc
        omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1card
      have hxL1 : x ∈ L1 := (Finset.mem_filter.mp hx).2
      have hyL1 : y ∈ L1 := (Finset.mem_filter.mp hy).2
      have hxL2 : x ∈ L2 := (hpolar_spec L2 hL2 x).mpr (heq ▸ (hpolar_spec L1 hL1 x).mp hxL1)
      have hyL2 : y ∈ L2 := (hpolar_spec L2 hL2 y).mpr (heq ▸ (hpolar_spec L1 hL1 y).mp hyL1)
      obtain ⟨⟨a1, _, b1, _, _, h1rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hL1
      obtain ⟨⟨a2, _, b2, _, _, h2rfl⟩, _⟩ := (four_lines_finite T).mem_toFinset.mp hL2
      have e1 : line[ℝ, x, y] = L1 := by
        rw [← h1rfl] at hxL1 hyL1 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL1 hyL1 hxy
      have e2 : line[ℝ, x, y] = L2 := by
        rw [← h2rfl] at hxL2 hyL2 ⊢
        exact affineSpan_pair_eq_of_mem_of_mem_of_ne hxL2 hyL2 hxy
      exact e1.symm.trans e2
    let Q : Finset ℝ² := Lfin.image polarOf
    have hQcard : Q.card = (linesWithPointsFor 4 S).ncard :=
      (Finset.card_image_of_injOn hpolar_inj).trans hLfin_card
    have hQ4 : ∀ q ∈ Q, (P.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card = 4 := by
      intro q hq
      obtain ⟨L, hLL, rfl⟩ := Finset.mem_image.mp hq
      exact hpolar_card L hLL
    have hQge : ε * (P.card : ℝ) ^ 2 ≤ (Q.card : ℝ) := by
      rw [hPcard, hQcard]; exact le_of_lt hgt
    have hPN1 : N1 ≤ P.card := by rw [hPcard]; exact (le_max_left _ _).trans hn
    obtain ⟨P', Q', hP'P, _hQ'Q, hP'ge, hQ'ge, hQ'4, hP'deg⟩ := hcore P Q hPN1 hP5 hQ4 hQge
    have hP'5 : ∀ q : ℝ², (P'.filter (fun p => p 0 * q 0 + p 1 * q 1 = 1)).card ≤ 4 :=
      fun q => (Finset.card_le_card (Finset.filter_subset_filter _ hP'P)).trans (hP5 q)
    have hP'N2 : N2 ≤ P'.card := by
      have hN2real : (N2 : ℝ) / η ≤ (P.card : ℝ) := by
        have h1 : (⌈(N2 : ℝ) / η⌉₊ : ℝ) ≤ (P.card : ℝ) := by
          have : ⌈(N2 : ℝ) / η⌉₊ ≤ P.card := by
            rw [hPcard]
            have := (le_max_right N1 (⌈(N2 : ℝ) / η⌉₊ + 1)).trans hn
            omega
          exact_mod_cast this
        exact (Nat.le_ceil _).trans h1
      have hmul : (N2 : ℝ) ≤ η * (P.card : ℝ) := by
        have h := mul_le_mul_of_nonneg_left hN2real (le_of_lt hη)
        have heq : η * ((N2 : ℝ) / η) = (N2 : ℝ) := by field_simp [ne_of_gt hη]
        linarith
      have hleR : (N2 : ℝ) ≤ (P'.card : ℝ) := hmul.trans hP'ge
      exact_mod_cast hleR
    have hlt := hsparse P' Q' hP'N2 hP'5 hQ'4 hP'deg
    exact hlt.not_ge hQ'ge
  exact (Nat.cast_le.mpr hmax).trans (Nat.floor_le (mul_nonneg hε.le (sq_nonneg _)))

end OMA.R_Erdos101_erdos_101_R13
