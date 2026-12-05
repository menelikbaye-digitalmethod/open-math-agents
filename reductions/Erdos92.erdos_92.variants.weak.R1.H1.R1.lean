import OMAReductions.R_Erdos92_erdos_92_variants_weak_R1

-- Reduction Erdos92.erdos_92.variants.weak.R1.H1.R1 of step Erdos92.erdos_92.variants.weak.R1.H1
-- Credit: @Narden91

/-!
# Sawin Lattice-to-Unit-Distance Reduction for Erdős Problem 92 (Weak Variant)

Reduces the polynomial planar unit-distance lower bound `OMA.R_Erdos92_erdos_92_variants_weak_R1.H1`
(`∃ c > 0, ∀ N, ∃ P, N ≤ P.card ∧ |P|^(1 + c) ≤ unitDistNum P`) to two canonical number-theoretic
pillars from Sawin (arXiv:2605.20579) and Alon-Bloom-Gowers-Litt-Sawin-Shankar-Tsimerman-Wang-Wood
(arXiv:2605.20695):

* `H1`: Existence of a totally real / CM splitting tower of unbounded degree `d = [F : Q]` with
  relative discriminant bound `|discr K| / |discr F| ≤ lam^d`, prescribed prime splitting over a
  fixed finite prime set `S_Q`, and strict exponential surplus exceeding the Louboutin loss factor.
* `H2`: CM relative-norm-1 ideal lattice and Euclidean unit-vector embedding (Sawin Lemmas 4-9),
  producing a `2d`-dimensional lattice `Λ`, minimal nonzero norm `ρ > 0`, injective additive
  projection `π : Λ →+ R^2`, and matching set `S ⊆ Λ` with `‖v‖ ≤ 1`, `‖π v‖ = 1`.

Inside `main`, we prove completely unconditionally:
1. Euclidean ball volume scaling and disjoint `ρ/2`-ball packing bound `|Λ ∩ B(w, r)| ≤ (2r/ρ + 1)^(2d)`.
2. Elementary Bernoulli polynomial-vs-exponential telescopic doubling radius `m` with
   `|Λ ∩ B(0, (2m + 3)R)| ≤ (3/2) |Λ ∩ B(0, (2m + 1)R)|`.
3. Integral averaging over `B(0, (2m + 2)R)` yielding a translate `y` and finite planar set
   `U = π(Λ ∩ B(y, R))` with `0 < |U| ≤ (2R/ρ + 1)^(2d)` and
   `(1 - 1/R)^(2d) * |S| * |U| ≤ 4 * unitDistNum U` (Sawin Lemma 2).
4. Explicit positive exponent extraction `c = log Y / (2 log X) > 0` and large-degree assembly
   yielding both `N ≤ |U|` and `|U|^(1 + c) ≤ unitDistNum U`.
-/

namespace OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1

open Filter MeasureTheory NumberField
open scoped BigOperators EuclideanGeometry

private lemma nontrivial_euclid_two_mul {d : ℕ} (hd : 1 ≤ d) :
    Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := by
  refine ⟨⟨0, WithLp.toLp 2 (fun _ => (1 : ℝ)), fun h => ?_⟩⟩
  have hi : (0 : ℝ) = 1 := congr_fun (congrArg WithLp.ofLp h) ⟨0, by omega⟩
  norm_num at hi

private lemma vol_ball_two_mul {d : ℕ} (hd : 1 ≤ d) (x : EuclideanSpace ℝ (Fin (2 * d)))
    {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.ball x r) =
      r ^ (2 * d) * volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin (2 * d))) := nontrivial_euclid_two_mul hd
  rw [← Measure.addHaar_real_closedBall_eq_addHaar_real_ball volume x r,
    Measure.addHaar_real_closedBall volume x hr, finrank_euclideanSpace_fin]

private lemma vol_unit_ball_pos (d : ℕ) :
    0 < volume.real (Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * d))) 1) := by
  rw [measureReal_def]
  exact ENNReal.toReal_pos
    (ne_of_gt (Metric.measure_ball_pos volume 0 zero_lt_one))
    (ne_of_lt measure_ball_lt_top)

private lemma lattice_finset_card_le {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r)
    (T : Finset Λ)
    (hT : ∀ v ∈ T, (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r) :
    (T.card : ℝ) ≤ (2 * r / ρ + 1) ^ (2 * d) := by
  let E := EuclideanSpace ℝ (Fin (2 * d))
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := vol_unit_ball_pos d
  have hdisj : (T : Set Λ).PairwiseDisjoint (fun v : Λ => Metric.ball (v : E) (ρ / 2)) := by
    intro v₁ _ v₂ _ hne
    dsimp [Function.onFun]
    apply Metric.ball_disjoint_ball
    have hnorm := hΛ (v₁ - v₂) (sub_ne_zero.2 hne)
    rw [dist_eq_norm]
    have hcoe : ((v₁ - v₂ : Λ) : E) = (v₁ : E) - (v₂ : E) := rfl
    linarith [hcoe ▸ hnorm]
  have hsub : (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ⊆ Metric.ball w (r + ρ / 2) := by
    intro z hz
    simp only [Set.mem_iUnion] at hz
    rcases hz with ⟨v, hvT, hzv⟩
    have hvw : dist (v : E) w < r := Metric.mem_ball.1 (hT v hvT)
    have hzv' : dist z (v : E) < ρ / 2 := Metric.mem_ball.1 hzv
    rw [Metric.mem_ball]
    linarith [dist_triangle z (v : E) w]
  have hmeas_union : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) =
      ∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) := by
    refine measureReal_biUnion_finset hdisj (fun _ _ => measurableSet_ball) ?_
    intro _ _
    exact ne_of_lt measure_ball_lt_top
  have hmono : volume.real (⋃ v ∈ T, Metric.ball (v : E) (ρ / 2)) ≤
      volume.real (Metric.ball w (r + ρ / 2)) :=
    measureReal_mono hsub (ne_of_lt measure_ball_lt_top)
  rw [hmeas_union, vol_ball_two_mul hd w (by positivity)] at hmono
  have hsum_eq : (∑ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2))) =
      (T.card : ℝ) * ((ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hconst : ∀ v ∈ T, volume.real (Metric.ball (v : E) (ρ / 2)) =
        (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) :=
      fun v _ => vol_ball_two_mul hd (v : E) (by positivity)
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  rw [hsum_eq] at hmono
  have hpos_denom : 0 < (ρ / 2) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
  have hbase : r + ρ / 2 = (2 * r / ρ + 1) * (ρ / 2) := by field_simp
  rw [hbase, mul_pow] at hmono
  exact le_of_mul_le_mul_right (by linarith) hpos_denom

private lemma lattice_ball_finite {d : ℕ} (hd : 1 ≤ d)
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d)))}
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (w : EuclideanSpace ℝ (Fin (2 * d))) {r : ℝ} (hr : 0 < r) :
    {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Finite := by
  by_contra hinf
  have hinf' : {v : Λ | (v : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball w r}.Infinite := hinf
  set B := (2 * r / ρ + 1) ^ (2 * d)
  obtain ⟨T, hTsub, hTcard⟩ := hinf'.exists_subset_card_eq (Nat.floor B + 1)
  have hle := lattice_finset_card_le hd hρ hΛ w hr T (fun v hv => hTsub hv)
  have hgt : B < (T.card : ℝ) := by
    rw [hTcard]
    push_cast
    exact Nat.lt_floor_add_one B
  linarith

private lemma ordered_unit_le_two_unitDistNum (U : Finset (EuclideanSpace ℝ (Fin 2))) :
    (U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
      dist p.1 p.2 = 1)).card ≤ 2 * unitDistNum U := by
  classical
  let F_ord := U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
    dist p.1 p.2 = 1)
  let F_sym := U.sym2.filter (fun q : Sym2 (EuclideanSpace ℝ (Fin 2)) => dist q.out.1 q.out.2 = 1)
  have hsub : F_ord ⊆ F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)))) := by
    intro p hp
    rcases Finset.mem_filter.1 hp with ⟨hp_off, hp_dist⟩
    rcases Finset.mem_offDiag.1 hp_off with ⟨hp1, hp2, _⟩
    let q : Sym2 (EuclideanSpace ℝ (Fin 2)) := s(p.1, p.2)
    have hq_sym2 : q ∈ U.sym2 := by
      rw [Finset.mem_sym2_iff]
      intro a ha
      rcases Sym2.mem_iff.1 ha with rfl | rfl <;> assumption
    have hq_out_eq : s(q.out.1, q.out.2) = s(p.1, p.2) := Quot.out_eq q
    have hcases := Sym2.eq_iff.1 hq_out_eq
    have hq_dist : dist q.out.1 q.out.2 = 1 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]; exact hp_dist
      · rw [h1, h2, dist_comm]; exact hp_dist
    refine Finset.mem_biUnion.2 ⟨q, Finset.mem_filter.2 ⟨hq_sym2, hq_dist⟩, ?_⟩
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hpq : p = q.out := Prod.ext h1.symm h2.symm
      rw [hpq]
      exact Finset.mem_insert_self _ _
    · have hpq : p = q.out.swap := Prod.ext h2.symm h1.symm
      rw [hpq]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  have hcard1 : F_ord.card ≤ (F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))).card :=
    Finset.card_le_card hsub
  have hcard2 : (F_sym.biUnion
      (fun q => ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))))).card ≤
      ∑ q ∈ F_sym, ({q.out, q.out.swap} : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card :=
    Finset.card_biUnion_le
  have hcard3 : ∑ q ∈ F_sym, ({q.out, q.out.swap} :
      Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2))).card ≤ ∑ _q ∈ F_sym, 2 :=
    Finset.sum_le_sum fun _ _ => (Finset.card_insert_le _ _).trans (by simp)
  have hsym_eq : F_sym.card = unitDistNum U := rfl
  simp only [Finset.sum_const, smul_eq_mul] at hcard3
  rw [hsym_eq] at hcard3
  linarith

private lemma exists_exp_gt_poly (M₀ : ℝ) (hM₀ : 0 < M₀) (p : ℕ) :
    ∃ K : ℕ, M₀ * ((K : ℝ) + 1) ^ p < (3 / 2 : ℝ) ^ K := by
  let s : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / ((p + 1 : ℕ) : ℝ))
  have hs_gt : 1 < s := Real.one_lt_rpow (by norm_num) (by positivity)
  have hs_pow : s ^ (p + 1) = (3 / 2 : ℝ) := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
      one_div_mul_cancel (by positivity), Real.rpow_one]
  let δ : ℝ := s - 1
  have hδ : 0 < δ := by dsimp [δ]; linarith
  let B : ℝ := max 1 (1 / δ)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hBδ : 1 / δ ≤ B := le_max_right _ _
  have hBpos : 0 < B := by linarith
  obtain ⟨K, hK⟩ := exists_nat_gt ((M₀ * B ^ p) / δ)
  refine ⟨K, ?_⟩
  have hbern : 1 + (K : ℝ) * δ ≤ s ^ K := by
    have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ δ by linarith) K
    have h2 : (1 : ℝ) + δ = s := by dsimp [δ]; ring
    rw [h2] at h1
    linarith
  have hK1 : (K : ℝ) + 1 ≤ B * (1 + (K : ℝ) * δ) := by
    have hmul : (K : ℝ) ≤ B * ((K : ℝ) * δ) := by
      calc (K : ℝ) = (1 / δ) * ((K : ℝ) * δ) := by field_simp
        _ ≤ B * ((K : ℝ) * δ) := mul_le_mul_of_nonneg_right hBδ (by positivity)
    nlinarith
  have hK1_pow : ((K : ℝ) + 1) ^ p ≤ B ^ p * (1 + (K : ℝ) * δ) ^ p := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) hK1 p
  have hlin : M₀ * B ^ p < 1 + (K : ℝ) * δ := by
    have := (div_lt_iff₀ hδ).1 hK
    linarith
  have hpos_pow : 0 < (1 + (K : ℝ) * δ) ^ p := by positivity
  calc M₀ * ((K : ℝ) + 1) ^ p
      ≤ M₀ * (B ^ p * (1 + (K : ℝ) * δ) ^ p) := mul_le_mul_of_nonneg_left hK1_pow hM₀.le
    _ = (M₀ * B ^ p) * (1 + (K : ℝ) * δ) ^ p := by ring
    _ < (1 + (K : ℝ) * δ) * (1 + (K : ℝ) * δ) ^ p := mul_lt_mul_of_pos_right hlin hpos_pow
    _ = (1 + (K : ℝ) * δ) ^ (p + 1) := by rw [pow_succ']
    _ ≤ (s ^ K) ^ (p + 1) := pow_le_pow_left₀ (by positivity) hbern (p + 1)
    _ = (s ^ (p + 1)) ^ K := by rw [← pow_mul, mul_comm, pow_mul]
    _ = (3 / 2 : ℝ) ^ K := by rw [hs_pow]

private lemma exists_doubling_radius {d : ℕ} (hd : 1 ≤ d) {R ρ : ℝ} (hR : 1 < R) (hρ : 0 < ρ)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖) :
    ∃ m : ℕ,
      (((lattice_ball_finite hd hρ hΛ 0 (r := ((2 * (m + 1) + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card : ℝ)) ≤
        (3 / 2 : ℝ) *
          (((lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card : ℝ)) := by
  let f : ℕ → ℕ := fun m =>
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset.card
  by_contra hno
  push Not at hno
  have hf0 : 1 ≤ f 0 := by
    have h0mem : (0 : Λ) ∈ (lattice_ball_finite hd hρ hΛ 0
        (r := ((2 * 0 + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset := by
      rw [Set.Finite.mem_toFinset]
      change (0 : EuclideanSpace ℝ (Fin (2 * d))) ∈ Metric.ball 0 (((2 * 0 + 1 : ℕ) : ℝ) * R)
      rw [Metric.mem_ball, dist_self]
      positivity
    exact Finset.card_pos.2 ⟨0, h0mem⟩
  have hgrow : ∀ K : ℕ, (3 / 2 : ℝ) ^ K ≤ (f K : ℝ) := by
    intro K
    induction K with
    | zero =>
      simp only [pow_zero]
      exact_mod_cast hf0
    | succ k ih =>
      have hk := hno k
      have hstep : (3 / 2 : ℝ) ^ (k + 1) = (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k := by rw [pow_succ']
      rw [hstep]
      have h1 : (3 / 2 : ℝ) * (3 / 2 : ℝ) ^ k ≤ (3 / 2 : ℝ) * (f k : ℝ) :=
        mul_le_mul_of_nonneg_left ih (by norm_num)
      exact h1.trans (le_of_lt hk)
  let C : ℝ := 4 * R / ρ + 1
  have hCpos : 0 < C := by dsimp [C]; positivity
  have hpoly : ∀ K : ℕ, (f K : ℝ) ≤ C ^ (2 * d) * ((K : ℝ) + 1) ^ (2 * d) := by
    intro K
    have hle := lattice_finset_card_le hd hρ hΛ 0
      (r := ((2 * K + 1 : ℕ) : ℝ) * R) (by positivity)
      (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * K + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
      (fun v hv => by simpa using hv)
    have hlin : 2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1 ≤ C * ((K : ℝ) + 1) := by
      have hdiff : C * ((K : ℝ) + 1) - (2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1) =
          2 * R / ρ + (K : ℝ) := by
        dsimp [C]; push_cast; ring
      have hnn : 0 ≤ 2 * R / ρ + (K : ℝ) := by positivity
      linarith
    calc (f K : ℝ)
        ≤ (2 * (((2 * K + 1 : ℕ) : ℝ) * R) / ρ + 1) ^ (2 * d) := hle
      _ ≤ (C * ((K : ℝ) + 1)) ^ (2 * d) := pow_le_pow_left₀ (by positivity) hlin (2 * d)
      _ = C ^ (2 * d) * ((K : ℝ) + 1) ^ (2 * d) := mul_pow _ _ _
  obtain ⟨K, hK⟩ := exists_exp_gt_poly (C ^ (2 * d)) (by positivity) (2 * d)
  linarith [hgrow K, hpoly K]

private lemma sawin_lattice_half_factor
    {d : ℕ} (hd : 1 ≤ d) {R : ℝ} (hR : 1 < R)
    (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * d))))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hΛ : ∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖)
    (π : Λ →+ EuclideanSpace ℝ (Fin 2)) (hπ : Function.Injective π)
    (S : Finset Λ)
    (hS_norm : ∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * d)))‖ ≤ 1)
    (hS_proj : ∀ v ∈ S, ‖π v‖ = 1) :
    ∃ U : Finset (EuclideanSpace ℝ (Fin 2)),
      0 < U.card ∧ (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) ∧
      ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * (U.card : ℝ) ≤ 4 * (unitDistNum U : ℝ) := by
  classical
  let E := EuclideanSpace ℝ (Fin (2 * d))
  obtain ⟨m, hm⟩ := exists_doubling_radius hd hR hρ Λ hΛ
  let M : ℝ := ((2 * m + 2 : ℕ) : ℝ) * R
  have hMpos : 0 < M := by dsimp [M]; positivity
  have hMR_sub : M - R = ((2 * m + 1 : ℕ) : ℝ) * R := by
    dsimp [M]; push_cast; ring
  have hMR_add : M + R = ((2 * (m + 1) + 1 : ℕ) : ℝ) * R := by
    dsimp [M]; push_cast; ring
  have hR1 : 0 < R - 1 := by linarith
  have hRpos : 0 < R := by linarith
  let F : Finset Λ :=
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * (m + 1) + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
  let F_in : Finset Λ :=
    (lattice_ball_finite hd hρ hΛ 0 (r := ((2 * m + 1 : ℕ) : ℝ) * R) (by positivity)).toFinset
  have hFin_sub : F_in ⊆ F := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R) at hv
    change (v : E) ∈ Metric.ball 0 (((2 * (m + 1) + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball] at hv ⊢
    have hlt : ((2 * m + 1 : ℕ) : ℝ) * R ≤ ((2 * (m + 1) + 1 : ℕ) : ℝ) * R := by
      push_cast; nlinarith
    linarith
  have hFin_pos : 0 < F_in.card := by
    refine Finset.card_pos.2 ⟨0, ?_⟩
    rw [Set.Finite.mem_toFinset]
    change (0 : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball, dist_self]
    positivity
  have hF_le : (F.card : ℝ) ≤ (3 / 2 : ℝ) * (F_in.card : ℝ) := hm
  let cntR : E → ℝ := fun y =>
    ∑ x ∈ F, (Metric.ball (x : E) R).indicator (fun _ => (1 : ℝ)) y
  let cntR1 : E → ℝ := fun y =>
    ∑ x ∈ F, (Metric.ball (x : E) (R - 1)).indicator (fun _ => (1 : ℝ)) y
  let c : ℝ := ((1 : ℝ) - 1 / R) ^ (2 * d)
  let h : E → ℝ := fun y => 2 * cntR1 y - c * cntR y
  have hvolM_lt : volume (Metric.ball (0 : E) M) ≠ ⊤ := ne_of_lt measure_ball_lt_top
  have hint_ind : ∀ (x : E) (r : ℝ),
      IntegrableOn ((Metric.ball x r).indicator (fun _ => (1 : ℝ))) (Metric.ball (0 : E) M) volume :=
    fun x r => (integrableOn_const (C := (1 : ℝ)) hvolM_lt (by simp)).indicator measurableSet_ball
  have hint_cntR : IntegrableOn cntR (Metric.ball (0 : E) M) volume :=
    integrable_finsetSum F (fun x _ => hint_ind (x : E) R)
  have hint_cntR1 : IntegrableOn cntR1 (Metric.ball (0 : E) M) volume :=
    integrable_finsetSum F (fun x _ => hint_ind (x : E) (R - 1))
  have hint_h : IntegrableOn h (Metric.ball (0 : E) M) volume :=
    (hint_cntR1.const_mul 2).sub (hint_cntR.const_mul c)
  have hI1 : (F_in.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) ≤
      ∫ y in Metric.ball (0 : E) M, cntR1 y := by
    have hsum : ∫ y in Metric.ball (0 : E) M, cntR1 y =
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) := by
      dsimp [cntR1]
      rw [integral_finsetSum F (fun x _ => hint_ind (x : E) (R - 1))]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum]
    have hsub_sum : ∑ x ∈ F_in, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) ≤
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hFin_sub (fun _ _ _ => measureReal_nonneg)
    have hinner : ∑ x ∈ F_in, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) =
        (F_in.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
      have hterm : ∀ x ∈ F_in,
          volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) (R - 1)) =
            (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by
        intro x hx
        rw [Set.Finite.mem_toFinset] at hx
        change (x : E) ∈ Metric.ball 0 (((2 * m + 1 : ℕ) : ℝ) * R) at hx
        have hball_sub : Metric.ball (x : E) (R - 1) ⊆ Metric.ball (0 : E) M := by
          intro z hz
          rw [Metric.mem_ball] at hx hz ⊢
          have htri := dist_triangle z (x : E) 0
          linarith [hMR_sub]
        rw [Set.inter_eq_right.2 hball_sub]
        exact vol_ball_two_mul hd (x : E) hR1.le
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
    linarith
  have hI2 : ∫ y in Metric.ball (0 : E) M, cntR y ≤
      (F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
    have hsum : ∫ y in Metric.ball (0 : E) M, cntR y =
        ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) R) := by
      dsimp [cntR]
      rw [integral_finsetSum F (fun x _ => hint_ind (x : E) R)]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [setIntegral_indicator measurableSet_ball, setIntegral_const, smul_eq_mul, mul_one]
    rw [hsum]
    calc ∑ x ∈ F, volume.real (Metric.ball (0 : E) M ∩ Metric.ball (x : E) R)
        ≤ ∑ x ∈ F, volume.real (Metric.ball (x : E) R) :=
          Finset.sum_le_sum fun x _ =>
            measureReal_mono Set.inter_subset_right (ne_of_lt measure_ball_lt_top)
      _ = ∑ _x ∈ F, (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) :=
          Finset.sum_congr rfl fun x _ => vol_ball_two_mul hd (x : E) hRpos.le
      _ = (F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcR : c * R ^ (2 * d) = (R - 1) ^ (2 * d) := by
    dsimp [c]
    rw [← mul_pow]
    congr 1
    field_simp
  have hc_nonneg : 0 ≤ c := by
    dsimp [c]
    have h1 : (0 : ℝ) ≤ 1 - 1 / R := by
      rw [sub_nonneg, div_le_one hRpos]
      exact hR.le
    exact pow_nonneg h1 _
  have hV1 : 0 < volume.real (Metric.ball (0 : E) 1) := vol_unit_ball_pos d
  have hIh_pos : 0 < ∫ y in Metric.ball (0 : E) M, h y := by
    have hlin : ∫ y in Metric.ball (0 : E) M, h y =
        2 * (∫ y in Metric.ball (0 : E) M, cntR1 y) -
          c * (∫ y in Metric.ball (0 : E) M, cntR y) := by
      dsimp [h]
      rw [integral_sub (hint_cntR1.const_mul 2) (hint_cntR.const_mul c),
        integral_const_mul, integral_const_mul]
    rw [hlin]
    have hterm2 : c * (∫ y in Metric.ball (0 : E) M, cntR y) ≤
        (F.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by
      calc c * (∫ y in Metric.ball (0 : E) M, cntR y)
          ≤ c * ((F.card : ℝ) * (R ^ (2 * d) * volume.real (Metric.ball (0 : E) 1))) :=
            mul_le_mul_of_nonneg_left hI2 hc_nonneg
        _ = (F.card : ℝ) * ((c * R ^ (2 * d)) * volume.real (Metric.ball (0 : E) 1)) := by ring
        _ = (F.card : ℝ) * ((R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1)) := by rw [hcR]
    have hFin_posR : (0 : ℝ) < (F_in.card : ℝ) := Nat.cast_pos.2 hFin_pos
    have hscale_pos : 0 < (R - 1) ^ (2 * d) * volume.real (Metric.ball (0 : E) 1) := by positivity
    nlinarith
  have hex_y : ∃ y ∈ Metric.ball (0 : E) M, 0 < h y := by
    by_contra hno
    push Not at hno
    have hle0 : ∫ y in Metric.ball (0 : E) M, h y ≤ 0 :=
      setIntegral_nonpos measurableSet_ball hno
    linarith
  obtain ⟨y, hyM, hy_pos⟩ := hex_y
  let A : Finset Λ := (lattice_ball_finite hd hρ hΛ y hRpos).toFinset
  let A_in : Finset Λ := (lattice_ball_finite hd hρ hΛ y hR1).toFinset
  have hA_sub_F : A ⊆ F := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball y R at hv
    change (v : E) ∈ Metric.ball 0 (((2 * (m + 1) + 1 : ℕ) : ℝ) * R)
    rw [Metric.mem_ball] at hv hyM ⊢
    have htri := dist_triangle (v : E) y 0
    linarith [hMR_add]
  have hAin_sub_A : A_in ⊆ A := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv ⊢
    change (v : E) ∈ Metric.ball y (R - 1) at hv
    change (v : E) ∈ Metric.ball y R
    rw [Metric.mem_ball] at hv ⊢
    linarith
  have hcntR_eq : cntR y = (A.card : ℝ) := by
    dsimp [cntR]
    have hind : ∀ x ∈ F, (Metric.ball (x : E) R).indicator (fun _ => (1 : ℝ)) y =
        if x ∈ A then (1 : ℝ) else 0 := by
      intro x _
      by_cases hxA : x ∈ A
      · have hxy : y ∈ Metric.ball (x : E) R := by
          rw [Set.Finite.mem_toFinset] at hxA
          change (x : E) ∈ Metric.ball y R at hxA
          rw [Metric.mem_ball] at hxA ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
      · have hxy : y ∉ Metric.ball (x : E) R := by
          intro hmem
          apply hxA
          rw [Set.Finite.mem_toFinset]
          change (x : E) ∈ Metric.ball y R
          rw [Metric.mem_ball] at hmem ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
    rw [Finset.sum_congr rfl hind, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hA_sub_F]
    simp
  have hcntR1_eq : cntR1 y = (A_in.card : ℝ) := by
    dsimp [cntR1]
    have hind : ∀ x ∈ F, (Metric.ball (x : E) (R - 1)).indicator (fun _ => (1 : ℝ)) y =
        if x ∈ A_in then (1 : ℝ) else 0 := by
      intro x _
      by_cases hxA : x ∈ A_in
      · have hxy : y ∈ Metric.ball (x : E) (R - 1) := by
          rw [Set.Finite.mem_toFinset] at hxA
          change (x : E) ∈ Metric.ball y (R - 1) at hxA
          rw [Metric.mem_ball] at hxA ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
      · have hxy : y ∉ Metric.ball (x : E) (R - 1) := by
          intro hmem
          apply hxA
          rw [Set.Finite.mem_toFinset]
          change (x : E) ∈ Metric.ball y (R - 1)
          rw [Metric.mem_ball] at hmem ⊢
          rwa [dist_comm]
        simp [hxA, hxy]
    rw [Finset.sum_congr rfl hind, ← Finset.sum_filter,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hAin_sub_A.trans hA_sub_F)]
    simp
  have hy_ratio : c * (A.card : ℝ) < 2 * (A_in.card : ℝ) := by
    dsimp [h] at hy_pos
    rw [hcntR_eq, hcntR1_eq] at hy_pos
    linarith
  have hAin_pos : 0 < A_in.card := by
    have h2 : (0 : ℝ) < 2 * (A_in.card : ℝ) :=
      lt_of_le_of_lt (mul_nonneg hc_nonneg (Nat.cast_nonneg _)) hy_ratio
    exact Nat.cast_pos.1 (show (0 : ℝ) < (A_in.card : ℝ) by linarith)
  have hA_pos : 0 < A.card := lt_of_lt_of_le hAin_pos (Finset.card_le_card hAin_sub_A)
  let U : Finset (EuclideanSpace ℝ (Fin 2)) := A.image π
  have hU_card : U.card = A.card := Finset.card_image_of_injective A hπ
  have hU_le : (U.card : ℝ) ≤ (2 * R / ρ + 1) ^ (2 * d) := by
    rw [hU_card]
    exact lattice_finset_card_le hd hρ hΛ y hRpos A (fun v hv => by simpa [A] using hv)
  have hpairs : A_in.card * S.card ≤
      (U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
        dist p.1 p.2 = 1)).card := by
    let φ : Λ × Λ → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) :=
      fun vs => (π vs.1, π (vs.1 + vs.2))
    have hinj : Set.InjOn φ (↑(A_in ×ˢ S) : Set (Λ × Λ)) := by
      intro p₁ _ p₂ _ hEq
      have h1 : π p₁.1 = π p₂.1 := congrArg Prod.fst hEq
      have h2 : π (p₁.1 + p₁.2) = π (p₂.1 + p₂.2) := congrArg Prod.snd hEq
      have hv : p₁.1 = p₂.1 := hπ h1
      have hvs : p₁.1 + p₁.2 = p₂.1 + p₂.2 := hπ h2
      have hs : p₁.2 = p₂.2 := add_left_cancel (hv ▸ hvs)
      exact Prod.ext hv hs
    have hmaps : ∀ vs ∈ A_in ×ˢ S,
        φ vs ∈ U.offDiag.filter (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) =>
          dist p.1 p.2 = 1) := by
      intro vs hvs
      rcases Finset.mem_product.1 hvs with ⟨hv_in, hsS⟩
      have hvA : vs.1 ∈ A := hAin_sub_A hv_in
      have hv_sum : vs.1 + vs.2 ∈ A := by
        rw [Set.Finite.mem_toFinset] at hv_in ⊢
        change (vs.1 : E) ∈ Metric.ball y (R - 1) at hv_in
        change ((vs.1 + vs.2 : Λ) : E) ∈ Metric.ball y R
        rw [Metric.mem_ball, dist_eq_norm] at hv_in ⊢
        have hcoe : ((vs.1 + vs.2 : Λ) : E) - y = ((vs.1 : E) - y) + (vs.2 : E) := by
          change ((vs.1 : E) + (vs.2 : E)) - y = ((vs.1 : E) - y) + (vs.2 : E)
          abel
        rw [hcoe]
        have htri := norm_add_le ((vs.1 : E) - y) (vs.2 : E)
        linarith [hS_norm vs.2 hsS]
      have hdist : dist (π vs.1) (π (vs.1 + vs.2)) = 1 := by
        rw [dist_eq_norm, map_add, sub_add_cancel_left, norm_neg]
        exact hS_proj vs.2 hsS
      have hne : π vs.1 ≠ π (vs.1 + vs.2) := by
        intro heq
        rw [heq, dist_self] at hdist
        norm_num at hdist
      exact Finset.mem_filter.2 ⟨Finset.mem_offDiag.2
        ⟨Finset.mem_image_of_mem π hvA, Finset.mem_image_of_mem π hv_sum, hne⟩, hdist⟩
    have hcard_prod : (A_in ×ˢ S).card = A_in.card * S.card := Finset.card_product A_in S
    rw [← hcard_prod, ← Finset.card_image_of_injOn hinj]
    refine Finset.card_le_card fun p hp => ?_
    obtain ⟨vs, hvs, rfl⟩ := Finset.mem_image.1 hp
    exact hmaps vs hvs
  have hreal_le : (A_in.card : ℝ) * (S.card : ℝ) ≤ 2 * (unitDistNum U : ℝ) := by
    exact_mod_cast hpairs.trans (ordered_unit_le_two_unitDistNum U)
  refine ⟨U, hU_card ▸ hA_pos, hU_le, ?_⟩
  rw [hU_card]
  have hmul : (c * (A.card : ℝ)) * (S.card : ℝ) ≤ (2 * (A_in.card : ℝ)) * (S.card : ℝ) :=
    mul_le_mul_of_nonneg_right hy_ratio.le (Nat.cast_nonneg _)
  dsimp [c] at hmul
  linarith

private lemma exp_algebra_two_d {R lam P2 : ℝ} {d : ℕ} (hlam : 1 < lam) (hR : 1 < R)
    (hP2 : 0 < P2) :
    ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d) / (8 * lam ^ 2) =
    ((1 - 1 / R) ^ (2 * d) * (P2 ^ (2 * d))) /
      (2 ^ d * (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^ d)) := by
  have hlog : 0 < Real.log lam := Real.log_pos hlam
  have hlam0 : 0 < lam := by linarith
  have hsqrt_lam : (lam ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt lam := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hlam0.le, Real.sqrt_eq_rpow]
    norm_num
  have hsqrt_log : (Real.sqrt (Real.log lam)) ^ 2 = Real.log lam := Real.sq_sqrt hlog.le
  have hsqrt_pi : (Real.sqrt (2 * Real.pi / Real.exp 1)) ^ 2 = 2 * Real.pi / Real.exp 1 :=
    Real.sq_sqrt (by positivity)
  have hsq : ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ 2 =
      ((1 - 1 / R) ^ 2 * (P2 ^ 2)) /
        (2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi)))) := by
    rw [div_pow, mul_pow, mul_pow, mul_pow, hsqrt_pi, hsqrt_lam, hsqrt_log]
    field_simp
    ring
  set C : ℝ := Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))
  have h1 : ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
      (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d) =
      ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / (2 ^ d * C ^ d) := by
    calc ((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
        (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ (2 * d)
        = (((1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 /
            (lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam))) ^ 2) ^ d := pow_mul _ 2 d
      _ = (((1 - 1 / R) ^ 2 * P2 ^ 2) / (2 * C)) ^ d := by rw [hsq]
      _ = ((1 - 1 / R) ^ 2 * P2 ^ 2) ^ d / (2 * C) ^ d := div_pow _ _ d
      _ = (((1 - 1 / R) ^ 2) ^ d * (P2 ^ 2) ^ d) / (2 ^ d * C ^ d) := by rw [mul_pow, mul_pow]
      _ = ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / (2 ^ d * C ^ d) := by rw [← pow_mul, ← pow_mul]
  rw [h1, div_div, mul_assoc (2 ^ d) (C ^ d) (8 * lam ^ 2), mul_comm (C ^ d) (8 * lam ^ 2)]

/-- Totally real / CM splitting tower with strict exponential surplus (Sawin Lemmas 11-12):
there exist a finite prime set `S_Q`, local parameters `e, f, k`, root discriminant bound
`lam > 1`, and radius `R > 1` with strict exponential surplus, together with CM quadratic
extensions `K / F` of arbitrarily large degree `d` where every prime of `O_F` over `p ∈ S_Q`
splits in `K` with ramification index `e p` and inertia degree at most `f p`. -/
def H1 : Prop :=
  ∃ (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (lam R : ℝ),
    1 < lam ∧ 1 < R ∧
    (∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p) ∧
    lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam) <
      (1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) *
        (∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * (f p : ℝ)))) ∧
    ∀ N : ℕ, ∃ (F K : Type) (_ : Field F) (_ : CharZero F) (_ : NumberField F)
      (_ : IsTotallyReal F) (_ : Field K) (_ : CharZero K) (_ : NumberField K)
      (_ : IsTotallyComplex K) (_ : Algebra F K) (_ : Algebra.IsQuadraticExtension F K),
      N ≤ Module.finrank ℚ F ∧
      |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F) ∧
      ∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
        𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2

/-- CM relative-norm-1 ideal lattice and Euclidean unit-vector embedding (Sawin Lemmas 4-9):
given a CM extension `K / F` of degree `d ≥ 1` with `|discr K| / |discr F| ≤ lam^d` and primes
`p ∈ S_Q` splitting in `K` with `e p, f p`, there exist a lattice `Λ ⊆ R^(2d)`, minimal nonzero
norm `ρ > 0`, injective additive projection `π : Λ →+ R^2`, and finite set `S ⊆ Λ` of vectors of
norm `≤ 1` projecting to unit vectors, satisfying the Sawin-Louboutin packing bounds. -/
def H2 : Prop :=
  ∀ (F K : Type) [Field F] [CharZero F] [NumberField F] [IsTotallyReal F]
    [Field K] [CharZero K] [NumberField K] [IsTotallyComplex K]
    [Algebra F K] [Algebra.IsQuadraticExtension F K]
    (S_Q : Finset ℕ) (e f k : ℕ → ℕ) (lam : ℝ),
    1 ≤ Module.finrank ℚ F → 1 < lam →
    |(NumberField.discr K : ℝ)| / |(NumberField.discr F : ℝ)| ≤ lam ^ (Module.finrank ℚ F) →
    (∀ p ∈ S_Q, p.Prime ∧ 1 ≤ e p ∧ 1 ≤ f p ∧ 1 ≤ k p) →
    (∀ p ∈ S_Q, ∀ 𝔭 ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 F),
      𝔭.ramificationIdx ℤ = e p ∧ 𝔭.inertiaDeg ℤ ≤ f p ∧ Nat.card (𝔭.primesOver (𝓞 K)) = 2) →
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F))))
      (ρ : ℝ) (π : Λ →+ EuclideanSpace ℝ (Fin 2)) (S : Finset Λ),
      0 < ρ ∧
      (∀ v : Λ, v ≠ 0 → ρ ≤ ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖) ∧
      Function.Injective π ∧
      (∀ v ∈ S, ‖(v : EuclideanSpace ℝ (Fin (2 * Module.finrank ℚ F)))‖ ≤ 1) ∧
      (∀ v ∈ S, ‖π v‖ = 1) ∧
      ρ⁻¹ ≤ ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ))) ∧
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((Module.finrank ℚ F : ℝ) / ((e p : ℝ) * (f p : ℝ))) ≤
        (S.card : ℝ) * (2 ^ (Module.finrank ℚ F) *
          (8 * lam ^ 2 * (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^
            (Module.finrank ℚ F)))

theorem main : H1 → H2 → OMA.R_Erdos92_erdos_92_variants_weak_R1.H1 := by
  intro h1 h2
  obtain ⟨S_Q, e, f, k, lam, R, hlam, hR, hp_S, hgain, htower⟩ := h1
  have hlog_lam : 0 < Real.log lam := Real.log_pos hlam
  have hlam_pos : 0 < lam := by linarith
  have hR_pos : 0 < R := by linarith
  let P1 : ℝ := ∏ p ∈ S_Q, (p : ℝ) ^ ((k p : ℝ) / (2 * (e p : ℝ)))
  let P2 : ℝ := ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((1 : ℝ) / (2 * (e p : ℝ) * (f p : ℝ)))
  have hP1_pos : 0 < P1 := Finset.prod_pos fun p hp => by
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.2 (hp_S p hp).1.pos
    exact Real.rpow_pos_of_pos hp_pos _
  have hP2_pos : 0 < P2 := Finset.prod_pos fun p hp => Real.rpow_pos_of_pos (by positivity) _
  let X : ℝ := 2 * R * P1 + 1
  have hX_gt1 : 1 < X := by
    dsimp [X]
    nlinarith
  have hX_pos : 0 < X := by linarith
  let denom : ℝ := lam ^ ((1 : ℝ) / 4) * Real.sqrt (Real.log lam)
  have hdenom_pos : 0 < denom := by dsimp [denom]; positivity
  let Y : ℝ := (1 - 1 / R) * Real.sqrt (2 * Real.pi / Real.exp 1) * P2 / denom
  have hY_gt1 : 1 < Y := (one_lt_div hdenom_pos).2 hgain
  have hY_pos : 0 < Y := by linarith
  let c : ℝ := Real.log Y / (2 * Real.log X)
  have hlogX : 0 < Real.log X := Real.log_pos hX_gt1
  have hlogY : 0 < Real.log Y := Real.log_pos hY_gt1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hXc_sq : (X ^ c) ^ 2 = Y := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
    have hexp : c * (2 : ℕ) = Real.log Y / Real.log X := by
      dsimp [c]; field_simp
    rw [hexp, Real.rpow_def_of_pos hX_pos, mul_div_cancel₀ _ hlogX.ne', Real.exp_log hY_pos]
  refine ⟨c, hc_pos, fun N => ?_⟩
  have htend : Tendsto (fun d : ℕ => Y ^ d) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hY_gt1
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1
    (htend.eventually_ge_atTop (max (32 * lam ^ 2) (16 * lam ^ 2 * ((N : ℝ) + 1))))
  obtain ⟨F, K, _, _, _, _, _, _, _, _, _, _, hd_ge, hdiscr, hsplit⟩ := htower (max D₀ 1)
  let d : ℕ := Module.finrank ℚ F
  have hd1 : 1 ≤ d := (le_max_right D₀ 1).trans hd_ge
  have hdD₀ : D₀ ≤ d := (le_max_left D₀ 1).trans hd_ge
  have hYd_ge_32 : 32 * lam ^ 2 ≤ Y ^ d :=
    (le_max_left _ _).trans (hD₀ d hdD₀)
  have hYd_ge_N : 16 * lam ^ 2 * ((N : ℝ) + 1) ≤ Y ^ d :=
    (le_max_right _ _).trans (hD₀ d hdD₀)
  have hYd_le_Y2d : Y ^ d ≤ Y ^ (2 * d) :=
    pow_le_pow_right₀ hY_gt1.le (by omega)
  obtain ⟨Λ, ρ, π, S, hρ, hΛ, hπ, hS_norm, hS_proj, hρ_inv, hS_card⟩ :=
    h2 F K S_Q e f k lam hd1 hlam hdiscr hp_S hsplit
  obtain ⟨U, hU_pos, hU_le, hU_dens⟩ :=
    sawin_lattice_half_factor hd1 hR Λ hρ hΛ π hπ S hS_norm hS_proj
  have hP2_pow : P2 ^ (2 * d) =
      ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ))) := by
    dsimp [P2]
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun p hp => ?_
    obtain ⟨_, hep, hfp, _⟩ := hp_S p hp
    have h1 : (0 : ℝ) < (k p : ℝ) + 1 := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul h1.le]
    congr 1
    have he0 : (e p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hf0 : (f p : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    push_cast
    field_simp
  let C_loss : ℝ := 2 ^ d * (8 * lam ^ 2 *
    (Real.sqrt lam * Real.log lam * (Real.exp 1 / (4 * Real.pi))) ^ d)
  have hC_pos : 0 < C_loss := by dsimp [C_loss]; positivity
  have hS_lower : Y ^ (2 * d) / (8 * lam ^ 2) ≤ ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) := by
    have hexp : Y ^ (2 * d) / (8 * lam ^ 2) =
        ((1 - 1 / R) ^ (2 * d) * P2 ^ (2 * d)) / C_loss := by
      dsimp [Y, denom, C_loss]
      exact exp_algebra_two_d hlam hR hP2_pos
    rw [hexp, hP2_pow, div_le_iff₀ hC_pos]
    have h1R : 0 ≤ (1 : ℝ) - 1 / R := by
      rw [sub_nonneg, div_le_one hR_pos]
      exact hR.le
    calc ((1 : ℝ) - 1 / R) ^ (2 * d) *
          ∏ p ∈ S_Q, ((k p : ℝ) + 1) ^ ((d : ℝ) / ((e p : ℝ) * (f p : ℝ)))
        ≤ ((1 : ℝ) - 1 / R) ^ (2 * d) * ((S.card : ℝ) * C_loss) :=
          mul_le_mul_of_nonneg_left hS_card (pow_nonneg h1R _)
      _ = ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * C_loss := by ring
  refine ⟨U, ?_, ?_⟩
  · have hU_sq : 4 * (unitDistNum U : ℝ) ≤ 2 * (U.card : ℝ) * (U.card : ℝ) := by
      have h1 : unitDistNum U ≤ U.card.choose 2 := unitDistNum_le_choose_two U
      have h2 : 2 * U.card.choose 2 ≤ U.card * U.card := by
        rw [Nat.choose_two_right]
        calc 2 * (U.card * (U.card - 1) / 2) ≤ U.card * (U.card - 1) := Nat.mul_div_le _ 2
          _ ≤ U.card * U.card := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
      have h3 : 4 * unitDistNum U ≤ 2 * (U.card * U.card) := by omega
      have h4 : (4 * (unitDistNum U : ℝ)) ≤ 2 * ((U.card : ℝ) * (U.card : ℝ)) := by
        exact_mod_cast h3
      linarith
    have hU_ge_S : ((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) ≤ 2 * (U.card : ℝ) := by
      have hU_posR : (0 : ℝ) < (U.card : ℝ) := Nat.cast_pos.2 hU_pos
      exact le_of_mul_le_mul_right (hU_dens.trans hU_sq) hU_posR
    have hN_le_U : (N : ℝ) ≤ (U.card : ℝ) := by
      have h2 : (N : ℝ) + 1 ≤ Y ^ (2 * d) / (16 * lam ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hdiv2 : Y ^ (2 * d) / (16 * lam ^ 2) = (Y ^ (2 * d) / (8 * lam ^ 2)) / 2 := by ring
      linarith
    exact Nat.cast_le.1 hN_le_U
  · have hU_le_X : (U.card : ℝ) ≤ X ^ (2 * d) := by
      refine hU_le.trans (pow_le_pow_left₀ (by positivity) ?_ _)
      rw [div_eq_mul_inv]
      dsimp [X, P1]
      linarith [mul_le_mul_of_nonneg_left hρ_inv (by linarith : (0 : ℝ) ≤ 2 * R)]
    have hU_c_le : (U.card : ℝ) ^ c ≤ Y ^ d := by
      calc (U.card : ℝ) ^ c
          ≤ (X ^ (2 * d)) ^ c := Real.rpow_le_rpow (Nat.cast_nonneg _) hU_le_X hc_pos.le
        _ = (X ^ c) ^ (2 * d) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le, mul_comm,
              Real.rpow_mul hX_pos.le, Real.rpow_natCast]
        _ = ((X ^ c) ^ 2) ^ d := pow_mul _ 2 d
        _ = Y ^ d := by rw [hXc_sq]
    have hYd_le_S : Y ^ d ≤ (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ)) := by
      have hY2d_eq : Y ^ (2 * d) = Y ^ d * Y ^ d := by
        rw [two_mul, pow_add]
      have h1 : Y ^ d ≤ Y ^ (2 * d) / (32 * lam ^ 2) := by
        rw [le_div_iff₀ (by positivity), hY2d_eq]
        exact mul_le_mul_of_nonneg_left hYd_ge_32 (by positivity)
      calc Y ^ d
          ≤ Y ^ (2 * d) / (32 * lam ^ 2) := h1
        _ = (1 / 4 : ℝ) * (Y ^ (2 * d) / (8 * lam ^ 2)) := by ring
        _ ≤ (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ)) :=
            mul_le_mul_of_nonneg_left hS_lower (by norm_num)
    have hsplit_exp : (U.card : ℝ) ^ (1 + c) = (U.card : ℝ) ^ c * (U.card : ℝ) := by
      rw [add_comm, Real.rpow_add (Nat.cast_pos.2 hU_pos), Real.rpow_one]
    rw [hsplit_exp]
    calc (U.card : ℝ) ^ c * (U.card : ℝ)
        ≤ ((1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ))) * (U.card : ℝ) :=
          mul_le_mul_of_nonneg_right (hU_c_le.trans hYd_le_S) (Nat.cast_nonneg _)
      _ = (1 / 4 : ℝ) * (((1 : ℝ) - 1 / R) ^ (2 * d) * (S.card : ℝ) * (U.card : ℝ)) := by ring
      _ ≤ (1 / 4 : ℝ) * (4 * (unitDistNum U : ℝ)) :=
          mul_le_mul_of_nonneg_left hU_dens (by norm_num)
      _ = (unitDistNum U : ℝ) := by ring

end OMA.R_Erdos92_erdos_92_variants_weak_R1_H1_R1
