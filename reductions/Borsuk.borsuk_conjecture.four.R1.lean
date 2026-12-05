import FormalConjectures.Wikipedia.BorsukConjecture

/- A set containing an affine basis whose squared edge lengths are within
   one thousandth of the squared diameter bound admits a uniform five-colour
   contraction. Colour by a largest barycentric coordinate. The remaining
   hypotheses concern finite configurations only. -/

open scoped BigOperators

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

theorem simplex_shift_bounds (η : ℝ) (x : Fin 5 → ℝ) (j : Fin 5)
    (hη : 0 ≤ η) (hx : ∑ i, x i = 1)
    (k : ℝ) (hk : k = 1 + 2 * η - ∑ i, (x i) ^ 2)
    (ha : ∀ i, 0 ≤ x i + k / 2) (hm : ∀ i, x i ≤ x j) :
    0 ≤ k ∧ (4 : ℝ) / 7 ≤ x j + k / 2 := by
  constructor
  · by_contra hn'
    have hn : k < 0 := lt_of_not_ge hn'
    have hpos (i : Fin 5) : 0 ≤ x i := by linarith [ha i]
    have hone (i : Fin 5) : x i ≤ 1 := by
      rw [← hx]
      exact Finset.single_le_sum (fun i _ => hpos i) (Finset.mem_univ i)
    have hsum : ∑ i, (x i) ^ 2 ≤ ∑ i, x i :=
      Finset.sum_le_sum fun i _ => by
        nlinarith [mul_nonneg (hpos i) (sub_nonneg.mpr (hone i))]
    linarith
  · let a (i : Fin 5) := x i + k / 2
    have hasum : ∑ i, a i = 1 + 5 * (k / 2) := by
      simp [a, Finset.sum_add_distrib, hx, nsmul_eq_mul]
    have hasq : ∑ i, (a i) ^ 2 = (∑ i, (x i) ^ 2) + k + 5 * (k ^ 2 / 4) := by
      calc
        _ = ∑ i, ((x i) ^ 2 + k * x i + k ^ 2 / 4) :=
          Finset.sum_congr rfl fun i _ => by dsimp [a]; ring
        _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx, nsmul_eq_mul]
    have hh : ∑ i, (a i) ^ 2 ≤ ∑ i, (a j * a i) := by
      apply Finset.sum_le_sum
      intro i _
      rw [pow_two]
      apply mul_le_mul_of_nonneg_right _ (ha i)
      dsimp [a]
      linarith [hm i]
    rw [← Finset.mul_sum, hasq, hasum] at hh
    by_contra hsmall'
    have hsmall : x j + k / 2 < 4 / 7 := lt_of_not_ge hsmall'
    have hsumpos : 0 ≤ 1 + 5 * (k / 2) := by
      rw [← hasum]
      exact Finset.sum_nonneg fun i _ => ha i
    have hupper := mul_le_mul_of_nonneg_right hsmall.le hsumpos
    change (x j + k / 2) * (1 + 5 * (k / 2)) ≥ _ at hh
    nlinarith [sq_nonneg (7 * k - 4)]

theorem simplex_same_max_sqdist_bound (η : ℝ) (t u : Fin 5 → ℝ) (j : Fin 5)
    (hη : 0 ≤ η)
    (ht : ∑ i, t i = 1) (hu : ∑ i, u i = 1)
    (hrt : ∀ i, 0 ≤ t i + (1 + 2 * η - ∑ l, (t l) ^ 2) / 2)
    (hru : ∀ i, 0 ≤ u i + (1 + 2 * η - ∑ l, (u l) ^ 2) / 2)
    (hmt : ∀ i, t i ≤ t j) (hmu : ∀ i, u i ≤ u j) :
    (∑ i, (t i - u i) ^ 2) / 2 ≤ 17 / 20 + 4 * η := by
  let k := 1 + 2 * η - ∑ i, (t i) ^ 2
  let h := 1 + 2 * η - ∑ i, (u i) ^ 2
  have hk : k = 1 + 2 * η - ∑ i, (t i) ^ 2 := rfl
  have hh : h = 1 + 2 * η - ∑ i, (u i) ^ 2 := rfl
  obtain ⟨hk0, haj⟩ := simplex_shift_bounds η t j hη ht k hk hrt hmt
  obtain ⟨hh0, hbj⟩ := simplex_shift_bounds η u j hη hu h hh hru hmu
  by_cases hsmall : k + h ≤ 3 / 4
  · have hkh : k * h ≤ 9 / 64 := by
      nlinarith [sq_nonneg (k - h),
        mul_nonneg (sub_nonneg.mpr hsmall)
          (show 0 ≤ (3 : ℝ) / 4 + (k + h) by linarith)]
    have hlower : (4 / 7 : ℝ) * (4 / 7) ≤
        ∑ i, (t i + k / 2) * (u i + h / 2) := by
      calc
        _ ≤ (t j + k / 2) * (u j + h / 2) :=
          mul_le_mul haj hbj (by norm_num) (hrt j)
        _ ≤ _ := Finset.single_le_sum (fun i _ => mul_nonneg (hrt i) (hru i))
          (Finset.mem_univ j)
    have hdist : (∑ i, (t i - u i) ^ 2) =
        (∑ i, (t i) ^ 2) + (∑ i, (u i) ^ 2) -
        2 * (∑ i, (t i + k / 2) * (u i + h / 2)) +
        h + k + 5 * (k * h / 2) := by
      calc
        _ = ∑ i, ((t i) ^ 2 + (u i) ^ 2 -
            2 * ((t i + k / 2) * (u i + h / 2)) +
            h * t i + k * u i + k * h / 2) :=
          Finset.sum_congr rfl fun i _ => by ring
        _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hu,
            nsmul_eq_mul]
    linarith
  · have hbound : (∑ i, (t i - u i) ^ 2) ≤
        2 * (∑ i, (t i) ^ 2) + 2 * (∑ i, (u i) ^ 2) -
        4 / 5 * (1 + 1) + 5 * (4 / 25) := by
      calc
        _ ≤ ∑ i, (2 * (t i) ^ 2 + 2 * (u i) ^ 2 -
            4 / 5 * (t i + u i) + 4 / 25) := by
          apply Finset.sum_le_sum
          intro i _
          nlinarith [sq_nonneg (t i + u i - 2 / 5)]
        _ = _ := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ht, hu,
            nsmul_eq_mul]
    linarith

theorem simplex_same_max_sqdist_le (η : ℝ) (t u : Fin 5 → ℝ) (j : Fin 5)
    (hη : 0 ≤ η) (hη' : η ≤ 1 / 100)
    (ht : ∑ i, t i = 1) (hu : ∑ i, u i = 1)
    (hrt : ∀ i, 0 ≤ t i + (1 + 2 * η - ∑ l, (t l) ^ 2) / 2)
    (hru : ∀ i, 0 ≤ u i + (1 + 2 * η - ∑ l, (u l) ^ 2) / 2)
    (hmt : ∀ i, t i ≤ t j) (hmu : ∀ i, u i ≤ u j) :
    (∑ i, (t i - u i) ^ 2) / 2 ≤ 9 / 10 := by
  linarith [simplex_same_max_sqdist_bound η t u j hη ht hu hrt hru hmt hmu]

end OMA.R_Borsuk_borsuk_conjecture_four_R1

open scoped BigOperators

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

theorem frame_distortion
    (b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)))
    (d : ℝ) (hd : 0 < d)
    (h : ∀ i j, i ≠ j →
      999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2 ∧ dist (b i) (b j) ^ 2 ≤ d ^ 2)
    (x y : EuclideanSpace ℝ (Fin 4)) :
    let Q := (∑ i, (b.coord i x - b.coord i y) ^ 2) / 2
    (100 / 101 : ℝ) * d ^ 2 * Q ≤ dist x y ^ 2 ∧
      dist x y ^ 2 ≤ (101 / 100 : ℝ) * d ^ 2 * Q := by
  classical
  let v (i : Fin 5) := b.coord i x - b.coord i y
  let A := ∑ i, v i ^ 2
  let e (i j : Fin 5) := if i = j then 0 else d ^ 2 - dist (b i) (b j) ^ 2
  let E := ∑ i, ∑ j, v i * v j * e i j
  let T (i j : Fin 5) := v i ^ 2 * (d ^ 2 / 2000) + v j ^ 2 * (d ^ 2 / 2000)
  have hv : ∑ i, v i = 0 := by
    simp [v, Finset.sum_sub_distrib, b.sum_coord_apply_eq_one]
  have he (i j : Fin 5) : 0 ≤ e i j ∧ e i j ≤ d ^ 2 / 1000 := by
    by_cases hij : i = j
    · simp [e, hij] <;> positivity
    · obtain ⟨hl, hu⟩ := h i j hij
      dsimp [e]
      rw [if_neg hij]
      constructor <;> linarith
  have hT (i j : Fin 5) : |v i * v j * e i j| ≤ T i j := by
    rw [abs_mul, abs_mul, abs_of_nonneg (he i j).1]
    have hprod : |v i| * |v j| ≤ (v i ^ 2 + v j ^ 2) / 2 := by
      nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
    calc
      _ ≤ ((v i ^ 2 + v j ^ 2) / 2) * (d ^ 2 / 1000) :=
        mul_le_mul hprod (he i j).2 (he i j).1 (by positivity)
      _ = T i j := by dsimp [T]; ring
  have hTsum : ∑ i, ∑ j, T i j = A * d ^ 2 / 200 := by
    simp [T, A, Finset.sum_add_distrib, nsmul_eq_mul, ← Finset.sum_mul,
      ← Finset.mul_sum] <;> ring
  have hEu : E ≤ A * d ^ 2 / 200 := by
    rw [← hTsum]
    exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => (abs_le.mp (hT i j)).2
  have hEl : -(A * d ^ 2 / 200) ≤ E := by
    rw [← hTsum]
    calc
      _ = ∑ i, ∑ j, -(T i j) := by simp [Finset.sum_neg_distrib]
      _ ≤ E := Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => (abs_le.mp (hT i j)).1
  have hpair (i j : Fin 5) :
      v i * v j * (dist (b i) (b j) * dist (b i) (b j)) =
        v i * (v j * d ^ 2) - (if j = i then v i ^ 2 * d ^ 2 else 0)
          - v i * v j * e i j := by
    by_cases hij : i = j
    · subst j
      simp [e] <;> ring
    · simp [e, hij, Ne.symm hij]
      ring
  have hdouble :
      (∑ i, ∑ j, v i * v j * (dist (b i) (b j) * dist (b i) (b j))) =
        -A * d ^ 2 - E := by
    simp_rw [hpair]
    simp [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hv, A, E]
  have hdist := EuclideanGeometry.dist_affineCombination (fun i => b i)
    (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
  dsimp only at hdist
  rw [b.affineCombination_coord_eq_self x, b.affineCombination_coord_eq_self y] at hdist
  change dist x y * dist x y = -(∑ i, ∑ j, v i * v j *
    (dist (b i) (b j) * dist (b i) (b j))) / 2 at hdist
  rw [hdouble] at hdist
  have hAd : 0 ≤ A * d ^ 2 :=
    mul_nonneg (Finset.sum_nonneg fun i _ => sq_nonneg _) (sq_pos_of_pos hd).le
  change (100 / 101 : ℝ) * d ^ 2 * (A / 2) ≤ dist x y ^ 2 ∧
    dist x y ^ 2 ≤ (101 / 100 : ℝ) * d ^ 2 * (A / 2)
  constructor <;> nlinarith

end OMA.R_Borsuk_borsuk_conjecture_four_R1

open Finset

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

theorem frame_colour (s : Set (EuclideanSpace ℝ (Fin 4))) (d : ℝ) (hd : 0 < d)
    (hdiam : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d)
    (b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4))) (hb : ∀ i, b i ∈ s)
    (hedge : ∀ i j, i ≠ j → 999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2) :
    ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
      ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ 24 / 25 * d := by
  classical
  have edges (i j : Fin 5) (hij : i ≠ j) :
      999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2 ∧ dist (b i) (b j) ^ 2 ≤ d ^ 2 :=
    ⟨hedge i j hij, (sq_le_sq₀ dist_nonneg hd.le).mpr (hdiam _ (hb i) _ (hb j))⟩
  have max_coord (x : EuclideanSpace ℝ (Fin 4)) :
      ∃ j, ∀ i, b.coord i x ≤ b.coord j x := by
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ (fun i => b.coord i x)
      Finset.univ_nonempty
    exact ⟨j, fun i => hj i (Finset.mem_univ i)⟩
  let f (x : EuclideanSpace ℝ (Fin 4)) := Classical.choose (max_coord x)
  have hf (x : EuclideanSpace ℝ (Fin 4)) (i : Fin 5) : b.coord i x ≤ b.coord (f x) x :=
    Classical.choose_spec (max_coord x) i
  have relaxed (x : EuclideanSpace ℝ (Fin 4)) (hx : x ∈ s) (j : Fin 5) :
      0 ≤ b.coord j x + (1 + 2 * (1 / 100 : ℝ) - ∑ i, b.coord i x ^ 2) / 2 := by
    have H := (frame_distortion b d hd edges x (b j)).1
    have hdist := (sq_le_sq₀ dist_nonneg hd.le).mpr (hdiam x hx (b j) (hb j))
    have shift : (∑ i, (b.coord i x - b.coord i (b j)) ^ 2) =
        (∑ i, b.coord i x ^ 2) + (1 - 2 * b.coord j x) := by
      calc
        _ = ∑ i, (b.coord i x ^ 2 + if i = j then 1 - 2 * b.coord i x else 0) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hij : i = j <;> simp [b.coord_apply, hij] <;> ring
        _ = _ := by simp [Finset.sum_add_distrib]
    change 100 / 101 * d ^ 2 * ((∑ i, (b.coord i x - b.coord i (b j)) ^ 2) / 2) ≤ _ at H
    rw [shift] at H
    by_contra! hneg
    have hpos : 0 < (∑ i, b.coord i x ^ 2) + (1 - 2 * b.coord j x) - 202 / 100 := by
      linarith
    nlinarith [mul_pos (sq_pos_of_pos hd) hpos]
  refine ⟨f, ?_⟩
  intro x hx y hy hxy
  have hymax (i : Fin 5) : b.coord i y ≤ b.coord (f x) y := by
    rw [hxy]
    exact hf y i
  have hq := simplex_same_max_sqdist_le (1 / 100) (fun i => b.coord i x)
    (fun i => b.coord i y) (f x) (by norm_num) (by norm_num)
    (b.sum_coord_apply_eq_one x) (b.sum_coord_apply_eq_one y)
    (relaxed x hx) (relaxed y hy) (hf x) hymax
  apply (sq_le_sq₀ dist_nonneg (by positivity : 0 ≤ 24 / 25 * d)).mp
  calc
    _ ≤ 101 / 100 * d ^ 2 * ((∑ i, (b.coord i x - b.coord i y) ^ 2) / 2) :=
      (frame_distortion b d hd edges x y).2
    _ ≤ 101 / 100 * d ^ 2 * (9 / 10) := mul_le_mul_of_nonneg_left hq (by positivity)
    _ ≤ _ := by nlinarith [sq_nonneg d]

end OMA.R_Borsuk_borsuk_conjecture_four_R1

open Metric Bornology

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

theorem finite_colour_lift {E : Type*} [MetricSpace E] [ProperSpace E]
    (k : ℕ) (c : ℝ) (hc : c < 1)
    (hfinite : ∀ (s : Finset E) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      ∃ f : E → Fin k, ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d)
    (s : Set E) (hbounded : IsBounded s) (hs : s.Nontrivial) :
    ∃ pieces : Fin k → Set E, s ⊆ ⋃ i, pieces i ∧ ∀ i, ediam (pieces i) < ediam s := by
  classical
  let d := diam s
  have hd : 0 < d := diam_pos hs hbounded
  let ε := (1 - c) * d / 4
  have hε : 0 < ε := div_pos (mul_pos (sub_pos.mpr hc) hd) (by norm_num)
  obtain ⟨t, hts, ht, hcover⟩ := finite_approx_of_totallyBounded
    (hbounded.isCompact_closure.totallyBounded.subset subset_closure) ε hε
  have bound (x) (hx : x ∈ ht.toFinset) (y) (hy : y ∈ ht.toFinset) : dist x y ≤ d :=
    dist_le_diam_of_mem hbounded (hts (ht.mem_toFinset.mp hx)) (hts (ht.mem_toFinset.mp hy))
  obtain ⟨f, hf⟩ := hfinite ht.toFinset d hd bound
  let pieces : Fin k → Set E := fun i => {x | ∃ z ∈ t, f z = i ∧ dist x z < ε}
  refine ⟨pieces, ?_, ?_⟩
  · intro x hx
    obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hcover hx)
    obtain ⟨hzt, hxz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨f z, z, hzt, rfl, hxz⟩
  · intro i
    have hpair : ∀ x ∈ pieces i, ∀ y ∈ pieces i, dist x y ≤ 2 * ε + c * d := by
      rintro x ⟨a, ha, hfa, hxa⟩ y ⟨b, hb, hfb, hyb⟩
      have hab := hf a (ht.mem_toFinset.mpr ha) b (ht.mem_toFinset.mpr hb) (hfa.trans hfb.symm)
      calc
        dist x y ≤ dist x a + dist a b + dist b y := by
          linarith [dist_triangle x a y, dist_triangle a b y]
        _ ≤ 2 * ε + c * d := by rw [dist_comm b y]; linarith
    have hstrict : 2 * ε + c * d < d := by
      dsimp [ε]
      nlinarith [mul_pos (sub_pos.mpr hc) hd]
    calc
      ediam (pieces i) ≤ ENNReal.ofReal (2 * ε + c * d) := ediam_le_of_forall_dist_le hpair
      _ < ENNReal.ofReal d := (ENNReal.ofReal_lt_ofReal_iff hd).mpr hstrict
      _ = ediam s := ENNReal.ofReal_toReal hbounded.ediam_ne_top

end OMA.R_Borsuk_borsuk_conjecture_four_R1

open OMA.R_Borsuk_borsuk_conjecture_four_R1

namespace OMA.R_Borsuk_borsuk_conjecture_four_R1

/-- Uniform five-colour contraction for finite configurations with no four points
whose mutual distances all exceed nineteen twentieths of the diameter bound. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (¬ ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d

/-- Uniform contraction in the presence of a near-diametral tetrahedron,
when the set contains no affine basis with all ten squared distances
at least 999/1000 of the squared diameter bound. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧
    ∀ (s : Finset (EuclideanSpace ℝ (Fin 4))) (d : ℝ), 0 < d →
      (∀ x ∈ s, ∀ y ∈ s, dist x y ≤ d) →
      (∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
        ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)) →
      (¬ ∃ b : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)), (∀ i, b i ∈ s) ∧
        ∀ i j, i ≠ j → 999 / 1000 * d ^ 2 ≤ dist (b i) (b j) ^ 2) →
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d

theorem main : H1 → H2 → type_of% @Borsuk.borsuk_conjecture.four := by
  classical
  rintro ⟨a, _, ha, h₁⟩ ⟨b, _, hb, h₂⟩
  let c := max (max a b) (24 / 25 : ℝ)
  have hc : c < 1 := max_lt (max_lt ha hb) (by norm_num)
  intro S hS hN
  refine finite_colour_lift 5 c hc ?_ S hS hN
  intro s d hd hdiam
  have extend {k : ℝ} (hk : k ≤ c)
      (h : ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ k * d) :
      ∃ f : EuclideanSpace ℝ (Fin 4) → Fin 5,
        ∀ x ∈ s, ∀ y ∈ s, f x = f y → dist x y ≤ c * d := by
    obtain ⟨f, hf⟩ := h
    exact ⟨f, fun x hx y hy he => (hf x hx y hy he).trans
      (mul_le_mul_of_nonneg_right hk hd.le)⟩
  by_cases hfour : ∃ p : Fin 4 → EuclideanSpace ℝ (Fin 4), (∀ i, p i ∈ s) ∧
      ∀ i j, i ≠ j → 19 / 20 * d < dist (p i) (p j)
  · by_cases hframe : ∃ p : AffineBasis (Fin 5) ℝ (EuclideanSpace ℝ (Fin 4)),
        (∀ i, p i ∈ s) ∧ ∀ i j, i ≠ j → 999 / 1000 * d ^ 2 ≤ dist (p i) (p j) ^ 2
    · obtain ⟨p, hp, he⟩ := hframe
      exact extend (le_max_right _ _) (frame_colour (s : Set _) d hd hdiam p hp he)
    · exact extend ((le_max_right a b).trans (le_max_left _ _)) (h₂ s d hd hdiam hfour hframe)
  · exact extend ((le_max_left a b).trans (le_max_left _ _)) (h₁ s d hd hdiam hfour)

end OMA.R_Borsuk_borsuk_conjecture_four_R1
