import OMAStatements.S_mo_398178

/-!
# Bounding the length difference of two curves given the Fréchet distance between them

Proof of `OMA.S_mo_398178.main`:
1. Establish Cauchy's perimeter formula `convexPerim K = ∫ θ in 0..(2 * π), supportFun K (unitVec θ)`
   for any compact convex planar body `K : ConvexBody Plane`:
   - Upper bound: integrate `⟪v (i + 1), unitVec θ⟫ ≤ supportFun K (unitVec θ)` over the monotone
     outward-normal angle partition of any inscribed convex polygon `v`, using FTC and telescoping.
   - Lower bound: approximate `supportFun K (unitVec θ)` uniformly by a finite sample of maximizers
     `S ⊂ K`, partition `[0, 2π]` at pairwise tie angles to extract an inscribed convex polygon
     whose Euclidean perimeter equals `∫ θ in 0..(2 * π), sup_{x ∈ S} ⟪x, unitVec θ⟫`, and take
     `N → ∞`.
2. Deduce `|supportFun K₁ (unitVec θ) - supportFun K₂ (unitVec θ)| ≤ d` from the Hausdorff
   inclusion hypothesis and integrate over `[0, 2π]`.
-/

namespace OMA.P398178

open OMA.S_mo_398178
open scoped Pointwise RealInnerProductSpace

lemma unitVec_zero (θ : ℝ) : unitVec θ 0 = Real.cos θ := rfl
lemma unitVec_one (θ : ℝ) : unitVec θ 1 = Real.sin θ := rfl

lemma inner_plane (x y : Plane) : inner ℝ x y = x 0 * y 0 + x 1 * y 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  ring

lemma norm_unitVec (θ : ℝ) : ‖unitVec θ‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_two, unitVec_zero, unitVec_one, Real.cos_sq_add_sin_sq]

lemma unitVec_add_two_pi (θ : ℝ) : unitVec (θ + 2 * Real.pi) = unitVec θ := by
  ext i
  fin_cases i <;> simp [unitVec_zero, unitVec_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

lemma unitVec_two_pi : unitVec (2 * Real.pi) = unitVec 0 := by
  simpa using unitVec_add_two_pi 0

lemma unitVec_add_pi_div_two (θ : ℝ) :
    unitVec (θ + Real.pi / 2) = !₂[-Real.sin θ, Real.cos θ] := by
  ext i
  fin_cases i <;> simp [unitVec_zero, unitVec_one, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

lemma unitVec_add (α β : ℝ) :
    unitVec (α + β) = Real.cos β • unitVec α + Real.sin β • unitVec (α + Real.pi / 2) := by
  ext i
  fin_cases i <;>
    simp [unitVec_zero, unitVec_one, unitVec_add_pi_div_two, Real.cos_add, Real.sin_add] <;>
    ring

lemma norm_unitVec_sub_le (θ₁ θ₂ : ℝ) : ‖unitVec θ₁ - unitVec θ₂‖ ≤ 2 * |θ₁ - θ₂| := by
  have h0 : |Real.cos θ₁ - Real.cos θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_cos.dist_le_mul θ₁ θ₂
  have h1 : |Real.sin θ₁ - Real.sin θ₂| ≤ |θ₁ - θ₂| := by
    simpa [Real.dist_eq] using Real.lipschitzWith_sin.dist_le_mul θ₁ θ₂
  have h0b := abs_le.mp h0
  have h1b := abs_le.mp h1
  rw [EuclideanSpace.norm_eq]
  simp only [Fin.sum_univ_two, PiLp.sub_apply, Real.norm_eq_abs, sq_abs, unitVec_zero, unitVec_one]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  nlinarith [h0b.1, h0b.2, h1b.1, h1b.2, abs_nonneg (θ₁ - θ₂)]

lemma plane_eq_of_inner_ortho (w : Plane) (α : ℝ)
    (h0 : inner ℝ w (unitVec α) = 0)
    (h1 : 0 ≤ inner ℝ w (unitVec (α + Real.pi / 2))) :
    w = ‖w‖ • unitVec (α + Real.pi / 2) := by
  set c := inner ℝ w (unitVec (α + Real.pi / 2))
  rw [inner_plane, unitVec_zero, unitVec_one] at h0
  have hc : c = -w 0 * Real.sin α + w 1 * Real.cos α := by
    dsimp [c]
    rw [inner_plane, unitVec_add_pi_div_two]
    simp
  have hw0 : w 0 = -c * Real.sin α := by
    calc w 0 = w 0 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = (w 0 * Real.cos α + w 1 * Real.sin α) * Real.cos α -
          (-w 0 * Real.sin α + w 1 * Real.cos α) * Real.sin α := by ring
      _ = -c * Real.sin α := by rw [h0, ← hc]; ring
  have hw1 : w 1 = c * Real.cos α := by
    calc w 1 = w 1 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by rw [Real.sin_sq_add_cos_sq]; ring
      _ = (w 0 * Real.cos α + w 1 * Real.sin α) * Real.sin α +
          (-w 0 * Real.sin α + w 1 * Real.cos α) * Real.cos α := by ring
      _ = c * Real.cos α := by rw [h0, ← hc]; ring
  have hnorm : ‖w‖ = c := by
    rw [EuclideanSpace.norm_eq]
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    rw [hw0, hw1]
    have hsq : (-c * Real.sin α) ^ 2 + (c * Real.cos α) ^ 2 = c ^ 2 := by
      calc (-c * Real.sin α) ^ 2 + (c * Real.cos α) ^ 2
          = c ^ 2 * (Real.sin α ^ 2 + Real.cos α ^ 2) := by ring
        _ = c ^ 2 := by rw [Real.sin_sq_add_cos_sq α]; ring
    rw [hsq, Real.sqrt_sq h1]
  rw [hnorm]
  ext i
  fin_cases i
  · simp [unitVec_add_pi_div_two, hw0]
  · simp [unitVec_add_pi_div_two, hw1]

lemma integral_inner_unitVec (x : Plane) (a b : ℝ) :
    ∫ θ in a..b, inner ℝ x (unitVec θ) =
      inner ℝ x (unitVec (a + Real.pi / 2) - unitVec (b + Real.pi / 2)) := by
  have hd : ∀ θ ∈ Set.uIcc a b,
      HasDerivAt (fun t => inner ℝ x (-unitVec (t + Real.pi / 2))) (inner ℝ x (unitVec θ)) θ := by
    intro θ _
    have hfn : (fun t => inner ℝ x (-unitVec (t + Real.pi / 2))) =
        fun t => x 0 * Real.sin t - x 1 * Real.cos t := by
      ext t
      rw [inner_plane]
      simp [unitVec_add_pi_div_two]
      ring
    rw [hfn]
    have hd1 : HasDerivAt (fun t => x 0 * Real.sin t) (x 0 * Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).const_mul (x 0)
    have hd2 : HasDerivAt (fun t => x 1 * Real.cos t) (x 1 * (-Real.sin θ)) θ :=
      (Real.hasDerivAt_cos θ).const_mul (x 1)
    refine (hd1.sub hd2).congr_deriv ?_
    rw [inner_plane, unitVec_zero, unitVec_one]
    ring
  have hcont : Continuous (fun θ => inner ℝ x (unitVec θ)) := by
    have hfn : (fun θ => inner ℝ x (unitVec θ)) = fun θ => x 0 * Real.cos θ + x 1 * Real.sin θ := by
      ext θ; rw [inner_plane, unitVec_zero, unitVec_one]
    rw [hfn]
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont.intervalIntegrable a b)]
  rw [inner_sub_right, inner_neg_right, inner_neg_right]
  ring

-- Part 2: Support function

noncomputable def supportFun (K : ConvexBody Plane) (u : Plane) : ℝ :=
  sSup ((fun x => inner ℝ x u) '' (K : Set Plane))

lemma supportFun_attained (K : ConvexBody Plane) (u : Plane) :
    ∃ x ∈ (K : Set Plane), inner ℝ x u = supportFun K u := by
  have hcomp : IsCompact ((fun x => inner ℝ x u) '' (K : Set Plane)) :=
    K.isCompact.image (continuous_id.inner continuous_const)
  have hne : ((fun x => inner ℝ x u) '' (K : Set Plane)).Nonempty :=
    K.nonempty.image _
  exact hcomp.sSup_mem hne

lemma inner_le_supportFun (K : ConvexBody Plane) {x : Plane} (hx : x ∈ (K : Set Plane))
    (u : Plane) : inner ℝ x u ≤ supportFun K u := by
  have hcomp : IsCompact ((fun y => inner ℝ y u) '' (K : Set Plane)) :=
    K.isCompact.image (continuous_id.inner continuous_const)
  exact le_csSup hcomp.bddAbove ⟨x, hx, rfl⟩

lemma supportFun_lipschitz_const (K : ConvexBody Plane) :
    ∃ C : ℝ, 0 < C ∧ (∀ x ∈ (K : Set Plane), ‖x‖ ≤ C) ∧
      ∀ θ₁ θ₂ : ℝ,
        |supportFun K (unitVec θ₁) - supportFun K (unitVec θ₂)| ≤ 2 * C * |θ₁ - θ₂| := by
  obtain ⟨C, hC_pos, hC⟩ := K.isBounded.exists_pos_norm_le
  refine ⟨C, hC_pos, hC, fun θ₁ θ₂ => ?_⟩
  have hle : ∀ a b : ℝ, supportFun K (unitVec a) - supportFun K (unitVec b) ≤ 2 * C * |a - b| := by
    intro a b
    obtain ⟨x, hx, hxa⟩ := supportFun_attained K (unitVec a)
    have hxb := inner_le_supportFun K hx (unitVec b)
    have hdiff : inner ℝ x (unitVec a) - inner ℝ x (unitVec b) = inner ℝ x (unitVec a - unitVec b) := by
      rw [inner_sub_right]
    have hnorm : |inner ℝ x (unitVec a - unitVec b)| ≤ ‖x‖ * ‖unitVec a - unitVec b‖ :=
      abs_real_inner_le_norm _ _
    have h1 : ‖x‖ * ‖unitVec a - unitVec b‖ ≤ C * (2 * |a - b|) := by
      gcongr
      · exact hC x hx
      · exact norm_unitVec_sub_le a b
    linarith [le_abs_self (inner ℝ x (unitVec a - unitVec b))]
  rw [abs_le]
  constructor
  · have := hle θ₂ θ₁; rw [abs_sub_comm] at this; linarith
  · exact hle θ₁ θ₂

lemma supportFun_continuous (K : ConvexBody Plane) :
    Continuous (fun θ => supportFun K (unitVec θ)) := by
  obtain ⟨C, hC_pos, _, hLip⟩ := supportFun_lipschitz_const K
  rw [Metric.continuous_iff]
  intro θ ε hε
  refine ⟨ε / (2 * C + 1), div_pos hε (by linarith), fun θ' hθ' => ?_⟩
  rw [Real.dist_eq] at hθ' ⊢
  calc |supportFun K (unitVec θ') - supportFun K (unitVec θ)|
      ≤ 2 * C * |θ' - θ| := hLip θ' θ
    _ < (2 * C + 1) * (ε / (2 * C + 1)) := by
        nlinarith [hC_pos, abs_nonneg (θ' - θ)]
    _ = ε := by field_simp

lemma supportFun_periodic (K : ConvexBody Plane) :
    Function.Periodic (fun θ => supportFun K (unitVec θ)) (2 * Real.pi) := by
  intro θ
  dsimp only
  rw [unitVec_add_two_pi]

lemma supportFun_hausdorff_bound (K₁ K₂ : ConvexBody Plane) (d : ℝ)
    (h₁ : (K₁ : Set Plane) ⊆ (K₂ : Set Plane) + Metric.closedBall 0 d)
    (h₂ : (K₂ : Set Plane) ⊆ (K₁ : Set Plane) + Metric.closedBall 0 d) (θ : ℝ) :
    |supportFun K₁ (unitVec θ) - supportFun K₂ (unitVec θ)| ≤ d := by
  have hle : ∀ (A B : ConvexBody Plane),
      (A : Set Plane) ⊆ (B : Set Plane) + Metric.closedBall 0 d →
      supportFun A (unitVec θ) - supportFun B (unitVec θ) ≤ d := by
    intro A B hAB
    obtain ⟨x, hxA, hxsup⟩ := supportFun_attained A (unitVec θ)
    obtain ⟨y, hyB, z, hz, hyz⟩ := Set.mem_add.mp (hAB hxA)
    have hzd : ‖z‖ ≤ d := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
    have hyB' := inner_le_supportFun B hyB (unitVec θ)
    have hzbound : inner ℝ z (unitVec θ) ≤ d := by
      calc inner ℝ z (unitVec θ) ≤ |inner ℝ z (unitVec θ)| := le_abs_self _
        _ ≤ ‖z‖ * ‖unitVec θ‖ := abs_real_inner_le_norm _ _
        _ = ‖z‖ := by rw [norm_unitVec, mul_one]
        _ ≤ d := hzd
    have hxy : inner ℝ x (unitVec θ) = inner ℝ y (unitVec θ) + inner ℝ z (unitVec θ) := by
      rw [← hyz, inner_add_left]
    linarith
  rw [abs_le]
  constructor
  · linarith [hle K₂ K₁ h₂]
  · linarith [hle K₁ K₂ h₁]

-- Part 3: Integral telescoping identity & Direction 1

def modFin (n k : ℕ) : Fin (n + 1) :=
  ⟨k % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩

lemma modFin_succ (n k : ℕ) : modFin n k + 1 = modFin n (k + 1) := by
  ext
  simp [modFin, Fin.val_add, Nat.add_mod]

lemma modFin_of_lt {n k : ℕ} (hk : k < n + 1) : modFin n k = ⟨k, hk⟩ := by
  ext; simp [modFin, Nat.mod_eq_of_lt hk]

lemma sum_fin_eq_range {n : ℕ} (F : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), F i = ∑ k ∈ Finset.range (n + 1), F (modFin n k) := by
  symm
  rw [← Fin.sum_univ_eq_sum_range (fun k => F (modFin n k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [modFin_of_lt i.isLt]

lemma sum_inner_telescope {n : ℕ} (v : Fin (n + 1) → Plane) (α : ℕ → ℝ)
    (hper : unitVec (α (n + 1) + Real.pi / 2) = unitVec (α 0 + Real.pi / 2)) :
    ∑ i ∈ Finset.range (n + 1),
        inner ℝ (v (modFin n i + 1))
          (unitVec (α i + Real.pi / 2) - unitVec (α (i + 1) + Real.pi / 2)) =
      ∑ i : Fin (n + 1),
        inner ℝ (v (i + 1) - v i) (unitVec (α i + Real.pi / 2)) := by
  let f : ℕ → Plane := fun k => unitVec (α k + Real.pi / 2)
  let g : ℕ → ℝ := fun k => inner ℝ (v (modFin n k)) (f k)
  have hg : g (n + 1) = g 0 := by
    dsimp [g, f]
    have h0 : modFin n (n + 1) = modFin n 0 := by ext; simp [modFin]
    rw [h0, hper]
  have hshift : ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) =
      ∑ i ∈ Finset.range (n + 1), g i := by
    have h1 : ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) =
        ∑ i ∈ Finset.range (n + 1), g (i + 1) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [g]; rw [modFin_succ]
    rw [h1, Finset.sum_range_succ, hg, Finset.sum_range_succ', add_comm]
  simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  change ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f i) -
      ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) =
    ∑ i : Fin (n + 1), inner ℝ (v (i + 1) - v i) (f i)
  rw [hshift, ← Finset.sum_sub_distrib,
    sum_fin_eq_range (fun i => inner ℝ (v (i + 1) - v i) (f i))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  dsimp [g]
  rw [modFin_of_lt hi', inner_sub_left]

lemma polyPerim_le_cauchy (K : ConvexBody Plane) {n : ℕ} (v : Fin (n + 1) → Plane)
    (hpoly : IsConvexPolygon v) (hv : ∀ i, v i ∈ (K : Set Plane)) :
    polyPerim v ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) := by
  obtain ⟨θ, hmono, hspan, hverts⟩ := hpoly
  let α : ℕ → ℝ := fun k => if h : k ≤ n then θ ⟨k, Nat.lt_succ_of_le h⟩ else θ 0 + 2 * Real.pi
  have hα_mono : ∀ i ∈ Finset.range (n + 1), α i ≤ α (i + 1) := by
    intro i hi
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    dsimp [α]
    rw [dif_pos hi_le]
    split_ifs with h1
    · exact hmono (by simp [Fin.le_def])
    · have : i = n := by omega
      subst this
      have : (⟨i, Nat.lt_succ_of_le hi_le⟩ : Fin (i + 1)) = Fin.last i := rfl
      rw [this]
      linarith
  have hα_per : unitVec (α (n + 1) + Real.pi / 2) = unitVec (α 0 + Real.pi / 2) := by
    have h0 : α 0 = θ 0 := by simp [α]
    have hl : α (n + 1) = θ 0 + 2 * Real.pi := by simp [α]
    rw [h0, hl, add_right_comm, unitVec_add_two_pi]
  have hLHS : polyPerim v =
      ∑ i ∈ Finset.range (n + 1),
        ∫ t in α i..α (i + 1), inner ℝ (v (modFin n i + 1)) (unitVec t) := by
    have h1 : ∀ i ∈ Finset.range (n + 1),
        ∫ t in α i..α (i + 1), inner ℝ (v (modFin n i + 1)) (unitVec t) =
          inner ℝ (v (modFin n i + 1))
            (unitVec (α i + Real.pi / 2) - unitVec (α (i + 1) + Real.pi / 2)) :=
      fun i _ => integral_inner_unitVec _ _ _
    rw [Finset.sum_congr rfl h1, sum_inner_telescope v α hα_per]
    dsimp [polyPerim]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hαi : α i = θ i := by simp [α, Nat.lt_succ_iff.mp i.isLt]
    rw [hαi, (hverts i).1, inner_smul_left, real_inner_self_eq_norm_sq, norm_unitVec]
    simp [dist_eq_norm]
  have hRHS : ∫ t in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec t) =
      ∑ i ∈ Finset.range (n + 1), ∫ t in α i..α (i + 1), supportFun K (unitVec t) := by
    have hcont := supportFun_continuous K
    have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := n + 1) (a := α)
      (f := fun t => supportFun K (unitVec t)) (μ := MeasureTheory.volume)
      (fun k _ => hcont.intervalIntegrable _ _)
    rw [hsum]
    have h0 : α 0 = θ 0 := by simp [α]
    have hl : α (n + 1) = θ 0 + 2 * Real.pi := by simp [α]
    rw [h0, hl]
    have hp := (Function.Periodic.intervalIntegral_add_eq (supportFun_periodic K) 0 (θ 0))
    simpa only [zero_add] using hp
  rw [hLHS, hRHS]
  refine Finset.sum_le_sum fun i hi => ?_
  have hcont_f : Continuous (fun t => inner ℝ (v (modFin n i + 1)) (unitVec t)) := by
    have hfn : (fun t => inner ℝ (v (modFin n i + 1)) (unitVec t)) =
        fun t => v (modFin n i + 1) 0 * Real.cos t +
          v (modFin n i + 1) 1 * Real.sin t := by
      ext t; rw [inner_plane, unitVec_zero, unitVec_one]
    rw [hfn]; fun_prop
  exact intervalIntegral.integral_mono_on (hα_mono i hi) (hcont_f.intervalIntegrable _ _)
    ((supportFun_continuous K).intervalIntegrable _ _)
    fun t _ => inner_le_supportFun K (hv _) (unitVec t)

lemma convexPerim_le_cauchy (K : ConvexBody Plane) :
    convexPerim (K : Set Plane) ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) := by
  obtain ⟨x₀, hx₀⟩ := K.nonempty
  have hne : { p : ℝ | ∃ (n : ℕ) (v : Fin (n + 1) → Plane),
      IsConvexPolygon v ∧ (∀ i, v i ∈ (K : Set Plane)) ∧ p = polyPerim v }.Nonempty := by
    refine ⟨0, 0, fun _ => x₀, ⟨fun _ => 0, monotone_const, ?_, fun i => ?_⟩, fun _ => hx₀, ?_⟩
    · simp [Real.pi_nonneg]
    · simp
    · simp [polyPerim]
  refine csSup_le hne ?_
  rintro p ⟨n, v, hpoly, hv, rfl⟩
  exact polyPerim_le_cauchy K v hpoly hv

-- Part 4: Direction 2

lemma sum_inner_telescope_left {n : ℕ} (v : Fin (n + 1) → Plane) (α : ℕ → ℝ)
    (hper : unitVec (α (n + 1) + Real.pi / 2) = unitVec (α 0 + Real.pi / 2)) :
    ∑ i ∈ Finset.range (n + 1),
        inner ℝ (v (modFin n i))
          (unitVec (α i + Real.pi / 2) - unitVec (α (i + 1) + Real.pi / 2)) =
      ∑ i : Fin (n + 1),
        inner ℝ (v (i + 1) - v i) (unitVec (α (i + 1) + Real.pi / 2)) := by
  let f : ℕ → Plane := fun k => unitVec (α k + Real.pi / 2)
  let g : ℕ → ℝ := fun k => inner ℝ (v (modFin n k)) (f k)
  have hg : g (n + 1) = g 0 := by
    dsimp [g, f]
    have h0 : modFin n (n + 1) = modFin n 0 := by ext; simp [modFin]
    rw [h0, hper]
  have hshift : ∑ i ∈ Finset.range (n + 1), g i =
      ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) := by
    have h1 : ∑ i ∈ Finset.range (n + 1), g (i + 1) =
        ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [g]; rw [modFin_succ]
    calc ∑ i ∈ Finset.range (n + 1), g i
        = ∑ i ∈ Finset.range n, g (i + 1) + g 0 := Finset.sum_range_succ' g n
      _ = ∑ i ∈ Finset.range n, g (i + 1) + g (n + 1) := by rw [hg]
      _ = ∑ i ∈ Finset.range (n + 1), g (i + 1) := (Finset.sum_range_succ (fun i => g (i + 1)) n).symm
      _ = ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i + 1)) (f (i + 1)) := h1
  simp_rw [inner_sub_right, Finset.sum_sub_distrib]
  change ∑ i ∈ Finset.range (n + 1), g i -
      ∑ i ∈ Finset.range (n + 1), inner ℝ (v (modFin n i)) (f (i + 1)) =
    ∑ i : Fin (n + 1), inner ℝ (v (i + 1) - v i) (f (i + 1))
  rw [hshift, ← Finset.sum_sub_distrib,
    sum_fin_eq_range (fun i => inner ℝ (v (i + 1) - v i) (f ((i : ℕ) + 1)))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  rw [modFin_of_lt hi', inner_sub_left]

noncomputable def tieAngles (a b : Plane) : Finset ℝ :=
  let z : ℂ := ⟨(a - b) 0, (a - b) 1⟩
  ((Finset.Icc (-2 : ℤ) 3).image
      (fun (k : ℤ) => z.arg + (2 * (k : ℝ) + 1) * Real.pi / 2)).filter
    (fun θ => 0 ≤ θ ∧ θ ≤ 2 * Real.pi)

lemma mem_tieAngles_of_eq {a b : Plane} (hab : a ≠ b) {θ : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 2 * Real.pi)
    (heq : inner ℝ a (unitVec θ) = inner ℝ b (unitVec θ)) :
    θ ∈ tieAngles a b := by
  let d := a - b
  let z : ℂ := ⟨d 0, d 1⟩
  have hz : z ≠ 0 := by
    intro h0
    apply hab
    ext i
    fin_cases i
    · have : d 0 = 0 := congrArg Complex.re h0
      exact sub_eq_zero.mp this
    · have : d 1 = 0 := congrArg Complex.im h0
      exact sub_eq_zero.mp this
  have hcos : Real.cos (θ - z.arg) = 0 := by
    have hinner : inner ℝ d (unitVec θ) = 0 := by
      rw [inner_sub_left, heq, sub_self]
    have hre : d 0 = ‖z‖ * Real.cos z.arg := (Complex.norm_mul_cos_arg z).symm
    have him : d 1 = ‖z‖ * Real.sin z.arg := (Complex.norm_mul_sin_arg z).symm
    have hprod : ‖z‖ * Real.cos (θ - z.arg) = 0 := by
      calc ‖z‖ * Real.cos (θ - z.arg)
          = ‖z‖ * (Real.cos θ * Real.cos z.arg + Real.sin θ * Real.sin z.arg) := by
            rw [Real.cos_sub]
        _ = (‖z‖ * Real.cos z.arg) * Real.cos θ + (‖z‖ * Real.sin z.arg) * Real.sin θ := by ring
        _ = d 0 * Real.cos θ + d 1 * Real.sin θ := by rw [← hre, ← him]
        _ = inner ℝ d (unitVec θ) := by rw [inner_plane, unitVec_zero, unitVec_one]
        _ = 0 := hinner
    exact (mul_eq_zero.mp hprod).resolve_left (norm_ne_zero_iff.mpr hz)
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hlo : -Real.pi ≤ θ - z.arg := by linarith [Complex.arg_le_pi z]
  have hhi : θ - z.arg < 3 * Real.pi := by linarith [Complex.neg_pi_lt_arg z]
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  have hk_lo : (-2 : ℤ) ≤ k := by
    have h1 : -Real.pi ≤ (2 * (k : ℝ) + 1) * Real.pi / 2 := hk ▸ hlo
    have h2 : (-3 : ℝ) ≤ 2 * (k : ℝ) := by nlinarith
    have h3 : (-3 : ℤ) ≤ 2 * k := by exact_mod_cast h2
    omega
  have hk_hi : k ≤ (3 : ℤ) := by
    have h1 : (2 * (k : ℝ) + 1) * Real.pi / 2 < 3 * Real.pi := hk ▸ hhi
    have h2 : 2 * (k : ℝ) < 5 := by nlinarith
    have h3 : 2 * k < (5 : ℤ) := by exact_mod_cast h2
    omega
  simp only [tieAngles, Finset.mem_filter, Finset.mem_image, Finset.mem_Icc]
  refine ⟨⟨k, ⟨hk_lo, hk_hi⟩, ?_⟩, hθ0, hθ1⟩
  linarith

lemma continuous_finset_sup_inner (S : Finset Plane) (hS_ne : S.Nonempty) :
    Continuous (fun θ => S.sup' hS_ne (fun x => inner ℝ x (unitVec θ))) := by
  have h1 : ∀ x : Plane, Continuous (fun θ => inner ℝ x (unitVec θ)) := by
    intro x
    have hfn : (fun θ => inner ℝ x (unitVec θ)) = fun θ => x 0 * Real.cos θ + x 1 * Real.sin θ := by
      ext θ; rw [inner_plane, unitVec_zero, unitVec_one]
    rw [hfn]; fun_prop
  induction S using Finset.induction_on with
  | empty => exact absurd hS_ne (by simp)
  | @insert a S' ha ih =>
    by_cases hS' : S'.Nonempty
    · have heq : (fun θ => (insert a S').sup' (Finset.insert_nonempty a S')
          (fun x => inner ℝ x (unitVec θ))) =
          fun θ => max (inner ℝ a (unitVec θ)) (S'.sup' hS' (fun x => inner ℝ x (unitVec θ))) := by
        ext θ; exact Finset.sup'_insert hS' _
      rw [heq]
      exact (h1 a).max (ih hS')
    · rw [Finset.not_nonempty_iff_eq_empty] at hS'
      subst hS'
      simpa using h1 a

lemma finset_sup_realization (S : Finset Plane) (hS_ne : S.Nonempty) :
    let hS : ℝ → ℝ := fun θ => S.sup' hS_ne (fun x => inner ℝ x (unitVec θ))
    ∃ (m : ℕ) (v : Fin (m + 1) → Plane),
      IsConvexPolygon v ∧ (∀ i, v i ∈ S) ∧
        polyPerim v = ∫ θ in (0 : ℝ)..(2 * Real.pi), hS θ := by
  classical
  intro hS
  let T : Finset ℝ :=
    ({0, 2 * Real.pi} : Finset ℝ) ∪
      S.biUnion (fun a => S.biUnion (fun b => if a = b then ∅ else tieAngles a b))
  have h0T : (0 : ℝ) ∈ T := by simp [T]
  have h2piT : 2 * Real.pi ∈ T := by simp [T]
  have hT_sub : ∀ θ ∈ T, 0 ≤ θ ∧ θ ≤ 2 * Real.pi := by
    intro θ hθ
    simp only [T, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_biUnion] at hθ
    rcases hθ with (rfl | rfl) | ⟨a, _, b, _, hab⟩
    · exact ⟨le_rfl, by positivity⟩
    · exact ⟨by positivity, le_rfl⟩
    · split_ifs at hab
      · simp at hab
      · exact (Finset.mem_filter.mp hab).2
  let L : List ℝ := T.sort (· ≤ ·)
  have hL_sorted_le : L.Pairwise (· ≤ ·) := T.pairwise_sort (· ≤ ·)
  have hL_nodup : L.Nodup := T.sort_nodup (· ≤ ·)
  have hL_sorted : L.Pairwise (· < ·) := by
    rw [List.pairwise_iff_get] at hL_sorted_le ⊢
    intro i j hij
    exact lt_of_le_of_ne (hL_sorted_le i j hij)
      (hL_nodup.get_inj_iff.ne.mpr hij.ne)
  have h0L : (0 : ℝ) ∈ L := (Finset.mem_sort _).mpr h0T
  have h2piL : 2 * Real.pi ∈ L := (Finset.mem_sort _).mpr h2piT
  have hL_len : 2 ≤ L.length := by
    by_contra hlt
    have h1 : L.length ≤ 1 := by omega
    rcases L with _ | ⟨x, _ | _⟩
    · simp at h0L
    · simp only [List.mem_singleton] at h0L h2piL
      linarith [Real.pi_pos]
    · simp at h1
  obtain ⟨m, hm⟩ : ∃ m : ℕ, L.length = m + 2 := ⟨L.length - 2, by omega⟩
  let α : ℕ → ℝ := fun k => if hk : k < L.length then L[k] else 2 * Real.pi
  have hα_strict : ∀ i < m + 1, α i < α (i + 1) := by
    intro i hi
    dsimp [α]
    rw [dif_pos (by rw [hm]; omega), dif_pos (by rw [hm]; omega)]
    exact List.pairwise_iff_get.mp hL_sorted ⟨i, by rw [hm]; omega⟩ ⟨i + 1, by rw [hm]; omega⟩ (by simp)
  have hα0 : α 0 = 0 := by
    have hmem : L[0]'(by rw [hm]; omega) ∈ T :=
      (Finset.mem_sort _).mp (List.getElem_mem (by rw [hm]; omega))
    have hge : (0 : ℝ) ≤ L[0]'(by rw [hm]; omega) := (hT_sub _ hmem).1
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h0L
    have hle : L[0]'(by rw [hm]; omega) ≤ L[k]'hk_lt := by
      rcases Nat.eq_zero_or_pos k with rfl | hk0
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_get.mp hL_sorted ⟨0, by rw [hm]; omega⟩ ⟨k, hk_lt⟩ (Fin.mk_lt_mk.mpr hk0))
    dsimp [α]; rw [dif_pos (by rw [hm]; omega)]; linarith
  have hαlast : α (m + 1) = 2 * Real.pi := by
    have hmem : L[m + 1]'(by rw [hm]; omega) ∈ T :=
      (Finset.mem_sort _).mp (List.getElem_mem (by rw [hm]; omega))
    have hle : L[m + 1]'(by rw [hm]; omega) ≤ 2 * Real.pi := (hT_sub _ hmem).2
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp h2piL
    have hk_lt' : k < m + 2 := hm ▸ hk_lt
    have hge : L[k]'hk_lt ≤ L[m + 1]'(by rw [hm]; omega) := by
      have hk_le : k ≤ m + 1 := by omega
      rcases eq_or_lt_of_le hk_le with rfl | hk_lt2
      · exact le_rfl
      · exact le_of_lt (List.pairwise_iff_get.mp hL_sorted ⟨k, hk_lt⟩ ⟨m + 1, by rw [hm]; omega⟩ (Fin.mk_lt_mk.mpr hk_lt2))
    dsimp [α]; rw [dif_pos (by rw [hm]; omega)]; linarith
  have hα_mono : Monotone α := by
    have hstep : ∀ k : ℕ, α k ≤ α (k + 1) := by
      intro k
      rcases lt_trichotomy k (m + 1) with hk | rfl | hk
      · exact le_of_lt (hα_strict k hk)
      · rw [hαlast]; dsimp [α]; rw [dif_neg (by rw [hm]; omega)]
      · dsimp [α]; rw [dif_neg (by rw [hm]; omega), dif_neg (by rw [hm]; omega)]
    exact monotone_nat_of_le_succ hstep
  have hnoT : ∀ i < m + 1, ∀ θ ∈ Set.Ioo (α i) (α (i + 1)), θ ∉ T := by
    intro i hi θ ⟨hlo, hhi⟩ hθT
    have hθL : θ ∈ L := (Finset.mem_sort _).mpr hθT
    obtain ⟨k, hk_lt, rfl⟩ := List.mem_iff_getElem.mp hθL
    have hαi_eq : α i = L[i]'(by rw [hm]; omega) := dif_pos (by rw [hm]; omega)
    have hαi1_eq : α (i + 1) = L[i + 1]'(by rw [hm]; omega) := dif_pos (by rw [hm]; omega)
    rw [hαi_eq] at hlo
    rw [hαi1_eq] at hhi
    have hk_lt' : k < m + 2 := hm ▸ hk_lt
    have hk_gt : i < k := by
      by_contra hle
      have hle' : k ≤ i := by omega
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · exact lt_irrefl _ hlo
      · exact not_lt_of_gt hlo (List.pairwise_iff_get.mp hL_sorted ⟨k, hk_lt⟩ ⟨i, by rw [hm]; omega⟩ (Fin.mk_lt_mk.mpr hlt))
    have hk_lt2 : k < i + 1 := by
      by_contra hle
      have hle' : i + 1 ≤ k := by omega
      rcases eq_or_lt_of_le hle' with rfl | hlt
      · exact lt_irrefl _ hhi
      · exact not_lt_of_gt hhi (List.pairwise_iff_get.mp hL_sorted ⟨i + 1, by rw [hm]; omega⟩ ⟨k, hk_lt⟩ (Fin.mk_lt_mk.mpr hlt))
    omega
  have hS_cont : Continuous hS := continuous_finset_sup_inner S hS_ne
  have hchoose : ∀ i : Fin (m + 1),
      ∃ x ∈ S, hS ((α i + α (i + 1)) / 2) = inner ℝ x (unitVec ((α i + α (i + 1)) / 2)) :=
    fun i => Finset.exists_mem_eq_sup' hS_ne _
  choose v hv_mem hv_mid using hchoose
  have hmax_Icc : ∀ (i : Fin (m + 1)) (θ : ℝ),
      θ ∈ Set.Icc (α i) (α (i + 1)) → inner ℝ (v i) (unitVec θ) = hS θ := by
    intro i θ hθ
    have hIoo : ∀ t ∈ Set.Ioo (α i) (α (i + 1)), inner ℝ (v i) (unitVec t) = hS t := by
      intro t ht
      refine le_antisymm (Finset.le_sup' (fun x => inner ℝ x (unitVec t)) (hv_mem i)) ?_
      refine Finset.sup'_le hS_ne _ fun x hx => ?_
      by_cases hxv : x = v i
      · subst hxv; exact le_rfl
      · set mid := (α i + α (i + 1)) / 2
        have hlt_mid : α i < α (i + 1) := hα_strict i i.isLt
        have hmid_mem : mid ∈ Set.Ioo (α i) (α (i + 1)) := by
          dsimp [mid]; exact ⟨by linarith [hlt_mid], by linarith [hlt_mid]⟩
        let g : ℝ → ℝ := fun s => inner ℝ (v i - x) (unitVec s)
        have hg_cont : Continuous g := by
          have : g = fun s => ((v i) 0 - x 0) * Real.cos s + ((v i) 1 - x 1) * Real.sin s := by
            ext s; simp [g, inner_plane, unitVec_zero, unitVec_one]
          rw [this]; fun_prop
        have hg_ne : ∀ s ∈ Set.Ioo (α i) (α (i + 1)), g s ≠ 0 := by
          intro s hs hgs0
          have hs0 : 0 ≤ s := by linarith [hα0, hα_mono (Nat.zero_le (i : ℕ)), hs.1]
          have hs1 : s ≤ 2 * Real.pi := by
            have : α (i + 1) ≤ α (m + 1) := hα_mono (by omega)
            linarith [hαlast, hs.2]
          have heq : inner ℝ (v i) (unitVec s) = inner ℝ x (unitVec s) := by
            have : g s = inner ℝ (v i) (unitVec s) - inner ℝ x (unitVec s) := by
              dsimp [g]; rw [inner_sub_left]
            linarith
          have hsT : s ∈ T := by
            refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v i, hv_mem i,
              Finset.mem_biUnion.mpr ⟨x, hx, ?_⟩⟩)
            rw [if_neg (Ne.symm hxv)]
            exact mem_tieAngles_of_eq (Ne.symm hxv) hs0 hs1 heq
          exact hnoT i i.isLt s hs hsT
        have hg_mid : 0 < g mid := by
          have hge : 0 ≤ g mid := by
            dsimp [g]; rw [inner_sub_left, ← hv_mid i]
            exact sub_nonneg.mpr (Finset.le_sup' (fun y => inner ℝ y (unitVec mid)) hx)
          exact lt_of_le_of_ne hge (Ne.symm (hg_ne mid hmid_mem))
        have hg_t : 0 ≤ g t := by
          by_contra hneg
          push Not at hneg
          have hzero : ∃ s ∈ Set.uIcc t mid, g s = 0 := by
            rcases le_total t mid with htm | hmt
            · obtain ⟨s, hs1, hs2⟩ :=
                intermediate_value_Icc htm hg_cont.continuousOn ⟨le_of_lt hneg, le_of_lt hg_mid⟩
              exact ⟨s, Set.uIcc_of_le htm ▸ hs1, hs2⟩
            · obtain ⟨s, hs1, hs2⟩ :=
                intermediate_value_Icc' hmt hg_cont.continuousOn ⟨le_of_lt hneg, le_of_lt hg_mid⟩
              exact ⟨s, Set.uIcc_of_ge hmt ▸ hs1, hs2⟩
          obtain ⟨s, hs_uIcc, hs0⟩ := hzero
          have hs_Ioo : s ∈ Set.Ioo (α i) (α (i + 1)) := by
            rw [Set.mem_uIcc] at hs_uIcc
            rcases hs_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · exact ⟨lt_of_lt_of_le ht.1 h1, lt_of_le_of_lt h2 hmid_mem.2⟩
            · exact ⟨lt_of_lt_of_le hmid_mem.1 h1, lt_of_le_of_lt h2 ht.2⟩
          exact hg_ne s hs_Ioo hs0
        dsimp [g] at hg_t
        rw [inner_sub_left] at hg_t
        linarith
    have hcont_v : Continuous (fun t => inner ℝ (v i) (unitVec t)) := by
      have : (fun t => inner ℝ (v i) (unitVec t)) =
          fun t => (v i) 0 * Real.cos t + (v i) 1 * Real.sin t := by
        ext t; rw [inner_plane, unitVec_zero, unitVec_one]
      rw [this]; fun_prop
    have hlt_i : α i < α (i + 1) := hα_strict i i.isLt
    have hcl : closure (Set.Ioo (α i) (α (i + 1))) = Set.Icc (α i) (α (i + 1)) :=
      closure_Ioo hlt_i.ne
    have h_eqOn : Set.EqOn (fun t => inner ℝ (v i) (unitVec t)) hS (Set.Icc (α i) (α (i + 1))) := by
      rw [← hcl]
      exact Set.EqOn.closure (fun t ht => hIoo t ht) hcont_v hS_cont
    exact h_eqOn hθ
  let θp : Fin (m + 1) → ℝ := fun i => α (i + 1)
  have hpoly_edges : ∀ i : Fin (m + 1),
      v (i + 1) - v i = dist (v i) (v (i + 1)) • unitVec (θp i + Real.pi / 2) ∧
      ∀ j : Fin (m + 1), inner ℝ (v j - v i) (unitVec (θp i)) ≤ 0 := by
    intro i
    have hi_lt : (i : ℕ) < m + 1 := i.isLt
    have hθi : θp i = α (i + 1) := rfl
    have hvi_max : inner ℝ (v i) (unitVec (θp i)) = hS (θp i) :=
      hmax_Icc i (θp i) ⟨le_of_lt (hα_strict i hi_lt), le_rfl⟩
    have hvi1_max : inner ℝ (v (i + 1)) (unitVec (θp i)) = hS (θp i) := by
      by_cases him : (i : ℕ) < m
      · have hi1 : i + 1 = ⟨(i : ℕ) + 1, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < m + 1)]
        rw [hi1]
        exact hmax_Icc ⟨(i : ℕ) + 1, by omega⟩ (θp i)
          ⟨le_rfl, le_of_lt (hα_strict (i + 1) (by omega))⟩
      · have him' : (i : ℕ) = m := by omega
        have hi1 : i + 1 = 0 := by ext; simp [Fin.val_add, him']
        rw [hi1, hθi, show (i : ℕ) + 1 = m + 1 from by omega, hαlast, unitVec_two_pi]
        have h0_eq : hS (2 * Real.pi) = hS 0 := by
          dsimp [hS]; simp_rw [unitVec_two_pi]
        have h0_mem : (0 : ℝ) ∈ Set.Icc (α 0) (α 1) := by
          rw [hα0]; exact ⟨le_rfl, le_of_lt (by rw [← hα0]; exact hα_strict 0 (Nat.zero_lt_succ m))⟩
        rw [h0_eq]
        exact hmax_Icc 0 0 h0_mem
    have hortho : inner ℝ (v (i + 1) - v i) (unitVec (θp i)) = 0 := by
      rw [inner_sub_left, hvi1_max, hvi_max, sub_self]
    have hhalf : ∀ j : Fin (m + 1), inner ℝ (v j - v i) (unitVec (θp i)) ≤ 0 := by
      intro j
      rw [inner_sub_left, hvi_max]
      exact sub_nonpos.mpr (Finset.le_sup' (fun x => inner ℝ x (unitVec (θp i))) (hv_mem j))
    have hperp_nonneg : 0 ≤ inner ℝ (v (i + 1) - v i) (unitVec (θp i + Real.pi / 2)) := by
      by_cases him : (i : ℕ) < m
      · set δ := α ((i : ℕ) + 2) - α ((i : ℕ) + 1)
        have hδ : 0 < δ := sub_pos.mpr (hα_strict ((i : ℕ) + 1) (by omega))
        set ε := min (δ / 2) (Real.pi / 4)
        have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
        have hεpi : ε < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
        have hmem : θp i + ε ∈ Set.Icc (α ((i : ℕ) + 1)) (α ((i : ℕ) + 2)) := by
          dsimp [θp, ε, δ]; constructor <;> linarith [min_le_left (δ / 2) (Real.pi / 4)]
        have hi1 : i + 1 = ⟨(i : ℕ) + 1, by omega⟩ := by
          ext; simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : (i : ℕ) + 1 < m + 1)]
        have hmax_ε : inner ℝ (v (i + 1)) (unitVec (θp i + ε)) = hS (θp i + ε) := by
          rw [hi1]; exact hmax_Icc ⟨(i : ℕ) + 1, by omega⟩ _ hmem
        have hge_ε : 0 ≤ inner ℝ (v (i + 1) - v i) (unitVec (θp i + ε)) := by
          rw [inner_sub_left, hmax_ε]
          exact sub_nonneg.mpr (Finset.le_sup' (fun x => inner ℝ x (unitVec (θp i + ε))) (hv_mem i))
        rw [unitVec_add, inner_add_right, inner_smul_right, inner_smul_right, hortho, mul_zero, zero_add] at hge_ε
        exact nonneg_of_mul_nonneg_right hge_ε (Real.sin_pos_of_pos_of_lt_pi hε0 hεpi)
      · have him' : (i : ℕ) = m := by omega
        set δ := α 1 - α 0
        have hδ : 0 < δ := sub_pos.mpr (hα_strict 0 (Nat.zero_lt_succ m))
        set ε := min (δ / 2) (Real.pi / 4)
        have hε0 : 0 < ε := lt_min (by linarith) (by positivity)
        have hεpi : ε < Real.pi := lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos])
        have hmem : ε ∈ Set.Icc (α 0) (α 1) := by
          rw [hα0]
          refine ⟨le_of_lt hε0, ?_⟩
          have hle1 : ε ≤ δ / 2 := min_le_left _ _
          have hδ1 : δ = α 1 := by dsimp [δ]; rw [hα0, sub_zero]
          linarith
        have hi1 : i + 1 = 0 := by ext; simp [Fin.val_add, him']
        have hθ_eq : θp i = 2 * Real.pi := by dsimp [θp]; rw [him', hαlast]
        have hunit_eq : unitVec (θp i + ε) = unitVec ε := by
          rw [hθ_eq, add_comm, unitVec_add_two_pi]
        have hmax_ε : inner ℝ (v (i + 1)) (unitVec (θp i + ε)) = hS (θp i + ε) := by
          rw [hi1, hunit_eq]
          have := hmax_Icc 0 ε hmem
          simpa [hunit_eq, hS] using this
        have hge_ε : 0 ≤ inner ℝ (v (i + 1) - v i) (unitVec (θp i + ε)) := by
          rw [inner_sub_left, hmax_ε]
          exact sub_nonneg.mpr (Finset.le_sup' (fun x => inner ℝ x (unitVec (θp i + ε))) (hv_mem i))
        rw [unitVec_add, inner_add_right, inner_smul_right, inner_smul_right, hortho, mul_zero, zero_add] at hge_ε
        exact nonneg_of_mul_nonneg_right hge_ε (Real.sin_pos_of_pos_of_lt_pi hε0 hεpi)
    refine ⟨?_, hhalf⟩
    have heq := plane_eq_of_inner_ortho (v (i + 1) - v i) (θp i) hortho hperp_nonneg
    rwa [← dist_eq_norm, dist_comm] at heq
  refine ⟨m, v, ?_, hv_mem, ?_⟩
  · refine ⟨θp, fun i j hij => hα_mono (by exact Nat.add_le_add_right hij 1), ?_, hpoly_edges⟩
    have h0 : α 0 < α 1 := hα_strict 0 (Nat.zero_lt_succ m)
    have hl : θp (Fin.last m) = α (m + 1) := rfl
    have h0p : θp 0 = α 1 := rfl
    rw [hl, h0p, hαlast]
    linarith [hα0]
  · have hsum := intervalIntegral.sum_integral_adjacent_intervals (n := m + 1) (a := α)
      (f := hS) (μ := MeasureTheory.volume) (fun k _ => hS_cont.intervalIntegrable _ _)
    rw [hα0, hαlast] at hsum
    rw [← hsum]
    have hpiece : ∀ i ∈ Finset.range (m + 1),
        ∫ t in α i..α (i + 1), hS t =
          inner ℝ (v (modFin m i))
            (unitVec (α i + Real.pi / 2) - unitVec (α (i + 1) + Real.pi / 2)) := by
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hcongr : ∫ t in α i..α (i + 1), hS t =
          ∫ t in α i..α (i + 1), inner ℝ (v (modFin m i)) (unitVec t) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (hα_mono (Nat.le_succ i))] at ht
        rw [modFin_of_lt hi']
        exact (hmax_Icc ⟨i, hi'⟩ t ht).symm
      rw [hcongr, integral_inner_unitVec]
    have hper : unitVec (α (m + 1) + Real.pi / 2) = unitVec (α 0 + Real.pi / 2) := by
      rw [hα0, hαlast, add_comm (2 * Real.pi) (Real.pi / 2), unitVec_add_two_pi, zero_add]
    rw [Finset.sum_congr rfl hpiece, sum_inner_telescope_left v α hper]
    dsimp [polyPerim]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(hpoly_edges i).1, inner_smul_left, real_inner_self_eq_norm_sq, norm_unitVec]
    simp

lemma cauchy_le_convexPerim (K : ConvexBody Plane) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) ≤ convexPerim (K : Set Plane) := by
  obtain ⟨C, hC_pos, hC, hLip⟩ := supportFun_lipschitz_const K
  have hBdd : BddAbove { p : ℝ | ∃ (n : ℕ) (v : Fin (n + 1) → Plane),
      IsConvexPolygon v ∧ (∀ i, v i ∈ (K : Set Plane)) ∧ p = polyPerim v } := by
    refine ⟨∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ), ?_⟩
    rintro p ⟨n, v, hpoly, hv, rfl⟩
    exact polyPerim_le_cauchy K v hpoly hv
  have happrox : ∀ N : ℕ, 1 ≤ N →
      ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) ≤
        convexPerim (K : Set Plane) + 16 * Real.pi ^ 2 * C / N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    let α : Fin N → ℝ := fun k => 2 * Real.pi * (k : ℝ) / N
    have hchoose : ∀ k : Fin N,
        ∃ x ∈ (K : Set Plane), inner ℝ x (unitVec (α k)) = supportFun K (unitVec (α k)) :=
      fun k => supportFun_attained K (unitVec (α k))
    choose w hwK hw_eq using hchoose
    let S : Finset Plane := Finset.univ.image w
    have hS_ne : S.Nonempty := ⟨w ⟨0, hN⟩, Finset.mem_image_of_mem w (Finset.mem_univ _)⟩
    let hS : ℝ → ℝ := fun θ => S.sup' hS_ne (fun x => inner ℝ x (unitVec θ))
    have hhS_sub : ∀ θ : ℝ, hS θ ≤ supportFun K (unitVec θ) := by
      intro θ
      refine Finset.sup'_le hS_ne _ fun x hx => ?_
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hx
      exact inner_le_supportFun K (hwK k) (unitVec θ)
    have hhS_cont : Continuous hS := continuous_finset_sup_inner S hS_ne
    have hhS_near : ∀ θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
        supportFun K (unitVec θ) ≤ hS θ + 8 * Real.pi * C / N := by
      intro θ hθ
      let idx := min ⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ (N - 1)
      have hidx_lt : idx < N := lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hN Nat.one_pos)
      let k : Fin N := ⟨idx, hidx_lt⟩
      have hdist : |θ - α k| ≤ 2 * Real.pi / N := by
        have hpi : 0 < 2 * Real.pi := by positivity
        have h0_nn : 0 ≤ (N : ℝ) * θ / (2 * Real.pi) := by positivity [hθ.1]
        have hfl_le : (⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ : ℝ) ≤ (N : ℝ) * θ / (2 * Real.pi) :=
          Nat.floor_le h0_nn
        have hlt_fl : (N : ℝ) * θ / (2 * Real.pi) < (⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ : ℝ) + 1 :=
          Nat.lt_floor_add_one _
        have hle_N : (N : ℝ) * θ / (2 * Real.pi) ≤ N := by
          rw [div_le_iff₀ hpi]; nlinarith [hθ.2]
        have hidx_bounds : (idx : ℝ) ≤ (N : ℝ) * θ / (2 * Real.pi) ∧
            (N : ℝ) * θ / (2 * Real.pi) ≤ (idx : ℝ) + 1 := by
          by_cases hcase : ⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ ≤ N - 1
          · have : idx = ⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ := min_eq_left hcase
            rw [this]
            exact ⟨hfl_le, le_of_lt hlt_fl⟩
          · have hgeN : N ≤ ⌊(N : ℝ) * θ / (2 * Real.pi)⌋₊ := by omega
            have : idx = N - 1 := min_eq_right (by omega)
            rw [this, Nat.cast_sub hN, Nat.cast_one]
            have : (N : ℝ) ≤ (N : ℝ) * θ / (2 * Real.pi) := le_trans (by exact_mod_cast hgeN) hfl_le
            exact ⟨by linarith, by linarith⟩
        have hk_eq : α k = 2 * Real.pi * (idx : ℝ) / N := rfl
        rw [hk_eq, abs_le]
        constructor
        · have : 2 * Real.pi * (idx : ℝ) / N ≤ θ := by
            rw [div_le_iff₀ hNpos]
            have := hidx_bounds.1
            rw [le_div_iff₀ hpi] at this
            linarith
          linarith [show (0 : ℝ) ≤ 2 * Real.pi / N by positivity]
        · have : θ ≤ 2 * Real.pi * ((idx : ℝ) + 1) / N := by
            rw [le_div_iff₀ hNpos]
            have := hidx_bounds.2
            rw [div_le_iff₀ hpi] at this
            linarith
          have hsub : 2 * Real.pi * ((idx : ℝ) + 1) / N - 2 * Real.pi * (idx : ℝ) / N =
              2 * Real.pi / N := by ring
          linarith
      have h1 : supportFun K (unitVec θ) - supportFun K (unitVec (α k)) ≤ 2 * C * |θ - α k| :=
        (abs_le.mp (hLip θ (α k))).2
      have h2 : supportFun K (unitVec (α k)) = inner ℝ (w k) (unitVec (α k)) := (hw_eq k).symm
      have h3 : inner ℝ (w k) (unitVec (α k)) - inner ℝ (w k) (unitVec θ) ≤ 2 * C * |θ - α k| := by
        calc inner ℝ (w k) (unitVec (α k)) - inner ℝ (w k) (unitVec θ)
            = inner ℝ (w k) (unitVec (α k) - unitVec θ) := by rw [inner_sub_right]
          _ ≤ |inner ℝ (w k) (unitVec (α k) - unitVec θ)| := le_abs_self _
          _ ≤ ‖w k‖ * ‖unitVec (α k) - unitVec θ‖ := abs_real_inner_le_norm _ _
          _ ≤ C * (2 * |α k - θ|) := by
              gcongr
              · exact hC _ (hwK k)
              · exact norm_unitVec_sub_le (α k) θ
          _ = 2 * C * |θ - α k| := by rw [abs_sub_comm]; ring
      have h4 : inner ℝ (w k) (unitVec θ) ≤ hS θ :=
        Finset.le_sup' (fun x => inner ℝ x (unitVec θ)) (Finset.mem_image_of_mem w (Finset.mem_univ k))
      have h5 : 4 * C * |θ - α k| ≤ 8 * Real.pi * C / N := by
        calc 4 * C * |θ - α k| ≤ 4 * C * (2 * Real.pi / N) := by gcongr
          _ = 8 * Real.pi * C / N := by ring
      linarith
    obtain ⟨m, v, hpoly, hvS, hper_eq⟩ := finset_sup_realization S hS_ne
    have hvK : ∀ i, v i ∈ (K : Set Plane) := by
      intro i
      obtain ⟨k, _, hvk⟩ := Finset.mem_image.mp (hvS i)
      rw [← hvk]
      exact hwK k
    have hper_le : polyPerim v ≤ convexPerim (K : Set Plane) :=
      le_csSup hBdd ⟨m, v, hpoly, hvK, rfl⟩
    have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) ≤
        ∫ θ in (0 : ℝ)..(2 * Real.pi), (hS θ + 8 * Real.pi * C / N) := by
      refine intervalIntegral.integral_mono_on (by positivity)
        ((supportFun_continuous K).intervalIntegrable _ _)
        ((hhS_cont.add continuous_const).intervalIntegrable _ _)
        fun θ hθ => hhS_near θ hθ
    have hint_eq : ∫ θ in (0 : ℝ)..(2 * Real.pi), (hS θ + 8 * Real.pi * C / N) =
        (∫ θ in (0 : ℝ)..(2 * Real.pi), hS θ) + (2 * Real.pi) * (8 * Real.pi * C / N) := by
      rw [intervalIntegral.integral_add (hhS_cont.intervalIntegrable _ _) intervalIntegrable_const,
        intervalIntegral.integral_const]
      simp [smul_eq_mul]
    have hconst_eq : (2 * Real.pi) * (8 * Real.pi * C / N) = 16 * Real.pi ^ 2 * C / N := by ring
    linarith
  by_contra hlt
  push Not at hlt
  set Δ := (∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ)) - convexPerim (K : Set Plane)
  have hΔ : 0 < Δ := sub_pos.mpr hlt
  obtain ⟨N, hN⟩ := exists_nat_gt (16 * Real.pi ^ 2 * C / Δ)
  have hNpos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    have hnonneg : 0 ≤ 16 * Real.pi ^ 2 * C / Δ := by positivity
    simp only [Nat.cast_zero] at hN
    linarith
  have hNreal : (0 : ℝ) < N := Nat.cast_pos.mpr hNpos
  have hmul : 16 * Real.pi ^ 2 * C / N < Δ := by
    rw [div_lt_iff₀ hNreal]
    rw [div_lt_iff₀ hΔ] at hN
    linarith
  have hbad := happrox N hNpos
  dsimp [Δ] at hmul
  linarith

lemma convexPerim_eq_cauchy (K : ConvexBody Plane) :
    convexPerim (K : Set Plane) = ∫ θ in (0 : ℝ)..(2 * Real.pi), supportFun K (unitVec θ) :=
  le_antisymm (convexPerim_le_cauchy K) (cauchy_le_convexPerim K)

end OMA.P398178

theorem OMA.solution : type_of% @OMA.S_mo_398178.main := by
  intro K₁ K₂ d hd h₁ h₂
  rw [OMA.P398178.convexPerim_eq_cauchy K₁, OMA.P398178.convexPerim_eq_cauchy K₂]
  have hi₁ := (OMA.P398178.supportFun_continuous K₁).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  have hi₂ := (OMA.P398178.supportFun_continuous K₂).intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi)
  rw [← intervalIntegral.integral_sub hi₁ hi₂]
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 2 * Real.pi) (C := d)
    (f := fun θ => OMA.P398178.supportFun K₁ (OMA.S_mo_398178.unitVec θ) -
      OMA.P398178.supportFun K₂ (OMA.S_mo_398178.unitVec θ))
    (fun θ _ => by simpa [Real.norm_eq_abs] using OMA.P398178.supportFun_hausdorff_bound K₁ K₂ d h₁ h₂ θ)
  have hpi : |2 * Real.pi - (0 : ℝ)| = 2 * Real.pi := by
    rw [sub_zero, abs_of_pos (by positivity)]
  calc |∫ θ in (0 : ℝ)..(2 * Real.pi),
        (OMA.P398178.supportFun K₁ (OMA.S_mo_398178.unitVec θ) -
          OMA.P398178.supportFun K₂ (OMA.S_mo_398178.unitVec θ))|
      = ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          (OMA.P398178.supportFun K₁ (OMA.S_mo_398178.unitVec θ) -
            OMA.P398178.supportFun K₂ (OMA.S_mo_398178.unitVec θ))‖ := (Real.norm_eq_abs _).symm
    _ ≤ d * |2 * Real.pi - (0 : ℝ)| := hle
    _ = 2 * Real.pi * d := by rw [hpi]; ring
