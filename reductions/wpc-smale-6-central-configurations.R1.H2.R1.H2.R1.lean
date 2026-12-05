import OMAReductions.R_wpc_smale_6_central_configurations_R1_H2_R1

-- Reduction wpc-smale-6-central-configurations.R1.H2.R1.H2.R1 of step wpc-smale-6-central-configurations.R1.H2.R1.H2
-- Credit: @pRizz

/-!
The collinear configurations are isolated by their ordering, and three bodies
in the noncollinear case form an equilateral triangle. Thus only noncollinear
configurations with at least four bodies enter the remaining hypotheses.
-/

open Finset
open OMA.S_wpc_smale_6_central_configurations (IsCentralConfiguration centreOfMass)

namespace OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1

private theorem force_pos_form {d : ℝ} (hd : 0 < d) : d / |d| ^ 3 = 1 / d ^ 2 := by
  rw [abs_of_pos hd]
  field_simp [hd.ne']

private theorem force_neg_form {d : ℝ} (hd : d < 0) : d / |d| ^ 3 = -(1 / d ^ 2) := by
  rw [abs_of_neg hd]
  field_simp [hd.ne]

private theorem force_antitone {s t : ℝ} (hst : s ≤ t)
    (hsign : (0 < s ∧ 0 < t) ∨ (s < 0 ∧ t < 0)) : t / |t| ^ 3 ≤ s / |s| ^ 3 := by
  rcases hsign with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [force_pos_form hs, force_pos_form ht]
    have hp := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ t + s by positivity)
    exact one_div_le_one_div_of_le (pow_pos hs _) (by nlinarith only [hp])
  · rw [force_neg_form hs, force_neg_form ht]
    have hp := mul_nonneg (sub_nonneg.mpr hst) (show 0 ≤ -(s + t) by linarith)
    have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero ht.ne
    exact neg_le_neg (one_div_le_one_div_of_le ht2 (by nlinarith only [hp]))

private theorem multiplier_neg {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    {m x : ι → ℝ} {c l : ℝ} (hm : ∀ i, 0 < m i) (hx : Function.Injective x)
    (heq : ∀ i, (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) = l * (x i - c)) : l < 0 := by
  obtain ⟨lo, _, hlo⟩ := exists_min_image (univ : Finset ι) x univ_nonempty
  obtain ⟨hi, _, hhi⟩ := exists_max_image (univ : Finset ι) x univ_nonempty
  have hp (j : ι) (hj : j ∈ univ.erase lo) : 0 < m j * ((x j - x lo) / |x j - x lo| ^ 3) := by
    have hne := (mem_erase.mp hj).1
    have hlt : x lo < x j := lt_of_le_of_ne (hlo j (mem_univ j))
      (fun h => hne (hx h).symm)
    exact mul_pos (hm j) (div_pos (sub_pos.mpr hlt) (pow_pos (abs_pos.mpr (sub_ne_zero.mpr hlt.ne')) 3))
  have hlpos : 0 < (∑ j ∈ univ.erase lo, m j * ((x j - x lo) / |x j - x lo| ^ 3)) := by
    apply sum_pos' (fun j hj => (hp j hj).le)
    obtain ⟨j, hj⟩ := exists_ne lo
    exact ⟨j, mem_erase.mpr ⟨hj, mem_univ j⟩, hp j (mem_erase.mpr ⟨hj, mem_univ j⟩)⟩
  have hhneg : (∑ j ∈ univ.erase hi, m j * ((x j - x hi) / |x j - x hi| ^ 3)) ≤ 0 := by
    apply sum_nonpos
    intro j _
    have hj := hhi j (mem_univ j)
    exact mul_nonpos_of_nonneg_of_nonpos (hm j).le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hj) (pow_nonneg (abs_nonneg _) _))
  by_contra! hl
  have hn := mul_le_mul_of_nonneg_left (sub_le_sub_right (hlo hi (mem_univ hi)) c) hl
  rw [heq] at hlpos hhneg
  linarith only [hlpos, hhneg, hn]

/-- When the multiplier and center agree, two ordered real configurations coincide. -/
private theorem comparison {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    {m x y : ι → ℝ} {c l : ℝ} (hm : ∀ i, 0 ≤ m i)
    (hx : Function.Injective x)
    (horder : ∀ i j, x i < x j ↔ y i < y j) (hl : l < 0)
    (hfx : ∀ i, (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) = l * (x i - c))
    (hfy : ∀ i, (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) = l * (y i - c)) : ∀ j, x j ≤ y j := by
  obtain ⟨i, _, hi⟩ := exists_max_image univ (fun j => x j - y j) univ_nonempty
  have hf : (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) ≤ (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) := by
    apply sum_le_sum
    intro j hj
    apply mul_le_mul_of_nonneg_left _ (hm j)
    apply force_antitone (by have := hi j (mem_univ j); linarith)
    rcases lt_or_gt_of_ne (fun h => (mem_erase.mp hj).1 (hx h)) with h | h
    · exact Or.inr ⟨sub_neg.mpr h, sub_neg.mpr ((horder j i).mp h)⟩
    · exact Or.inl ⟨sub_pos.mpr h, sub_pos.mpr ((horder i j).mp h)⟩
  rw [hfy, hfx] at hf
  have hxy : x i ≤ y i := by
    by_contra! h
    have hc := mul_lt_mul_of_neg_left (sub_lt_sub_right h c) hl
    linarith only [hf, hc]
  intro j
  have hdiff := hi j (mem_univ j)
  linarith only [hxy, hdiff]

private theorem force_scale {s d : ℝ} (hs : 0 < s) :
    (s * d) / |s * d| ^ 3 = (d / |d| ^ 3) / s ^ 2 := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [abs_mul, abs_of_pos hs, mul_pow]
    field_simp [hs.ne', abs_ne_zero.mpr hd]

private theorem lineForce_affine {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m y : ι → ℝ) (i : ι) {s : ℝ} (b : ℝ) (hs : 0 < s) :
    (∑ j ∈ univ.erase i, m j * (((s * y j + b) - (s * y i + b)) / |(s * y j + b) - (s * y i + b)| ^ 3)) = (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) / s ^ 2 := by
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro j _
  rw [show s * y j + b - (s * y i + b) = s * (y j - y i) by ring, force_scale hs]
  ring

private theorem positive_cube_root {r : ℝ} (hr : 0 < r) : ∃ s : ℝ, 0 < s ∧ s ^ 3 = r := by
  refine ⟨r ^ (1 / 3 : ℝ), Real.rpow_pos_of_pos hr _, ?_⟩
  rw [← Real.rpow_mul_natCast hr.le]
  norm_num

private theorem real_pinned_unique {ι : Type*} [Fintype ι] [Nontrivial ι] [DecidableEq ι]
    {m x y : ι → ℝ} {cx cy l η : ℝ} (i₀ i₁ : ι)
    (hm : ∀ i, 0 < m i) (hx : Function.Injective x) (hy : Function.Injective y)
    (hfx : ∀ i, (∑ j ∈ univ.erase i, m j * ((x j - x i) / |x j - x i| ^ 3)) = l * (x i - cx))
    (hfy : ∀ i, (∑ j ∈ univ.erase i, m j * ((y j - y i) / |y j - y i| ^ 3)) = η * (y i - cy))
    (hx₀ : x i₀ = 0) (hy₀ : y i₀ = 0) (hx₁ : x i₁ = 1) (hy₁ : y i₁ = 1)
    (horder : ∀ i j, x i < x j ↔ y i < y j) : x = y := by
  have hl := multiplier_neg hm hx hfx
  have hη := multiplier_neg hm hy hfy
  obtain ⟨s, hs, hs3⟩ := positive_cube_root (div_pos_of_neg_of_neg hη hl)
  let b := cx - s * cy
  let z (i : ι) := s * y i + b
  have hηeq : η = l * s ^ 3 := by
    rw [mul_comm]
    exact ((eq_div_iff hl.ne).mp hs3).symm
  have hz : Function.Injective z := by
    intro i j h
    apply hy
    apply mul_left_cancel₀ hs.ne'
    exact add_right_cancel h
  have hfz (i : ι) : (∑ j ∈ univ.erase i, m j * ((z j - z i) / |z j - z i| ^ 3)) = l * (z i - cx) := by
    rw [show z = (fun j => s * y j + b) from rfl, lineForce_affine m y i b hs, hfy, hηeq]
    dsimp only [b]
    apply (div_eq_iff (pow_ne_zero _ hs.ne')).2
    ring
  have ho (i j : ι) : x i < x j ↔ z i < z j := by
    rw [horder]
    change y i < y j ↔ s * y i + b < s * y j + b
    rw [add_lt_add_iff_right, mul_lt_mul_iff_right₀ hs]
  have heq : x = z := by
    funext j
    exact le_antisymm (comparison (fun i => (hm i).le) hx ho hl hfx hfz j)
      (comparison (fun i => (hm i).le) hz (fun i j => (ho i j).symm) hl hfz hfx j)
  have hb : b = 0 := by
    have h := congrFun heq i₀
    simpa only [z, hx₀, hy₀, mul_zero, zero_add] using h.symm
  have hs1 : s = 1 := by
    have h := congrFun heq i₁
    simpa only [z, hx₁, hy₁, hb, mul_one, add_zero] using h.symm
  rw [heq]
  simp only [z, hb, hs1, one_mul, add_zero]

private theorem ofReal_re_eq {z : ℂ} (hz : z.im = 0) : (z.re : ℂ) = z := by
  apply Complex.ext
  · simp
  · simpa using hz.symm

private theorem real_force_equation {n : ℕ} {m : Fin n → ℝ} {p : Fin n → ℂ}
    (hp : IsCentralConfiguration m p) (hreal : ∀ i, (p i).im = 0) :
    Function.Injective (fun i => (p i).re) ∧
      ∃ l : ℝ, ∀ i, (∑ j ∈ univ.erase i, m j * (((p j).re - (p i).re) / |(p j).re - (p i).re| ^ 3)) =
        l * ((p i).re - (centreOfMass m p).re) := by
  obtain ⟨hinj, l, hl⟩ := hp
  refine ⟨?_, l, ?_⟩
  · intro i j h
    apply hinj
    change (p i).re = (p j).re at h
    rw [← ofReal_re_eq (hreal i), ← ofReal_re_eq (hreal j), h]
  · intro i
    have hre := congrArg Complex.reLm (hl i)
    simp only [map_sum, map_smul, smul_eq_mul] at hre
    change ∑ j ∈ univ.erase i, (m j / ‖p j - p i‖ ^ 3) * (p j - p i).re =
      l * (p i - centreOfMass m p).re at hre
    simp only [Complex.sub_re] at hre
    rw [← hre]
    apply sum_congr rfl
    intro j _
    rw [← ofReal_re_eq (hreal j), ← ofReal_re_eq (hreal i)]
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    simp only [Complex.ofReal_re]
    ring

/-- Gauge-fixed real central configurations with the same ordering are equal. -/
theorem same_order_eq {k : ℕ} {m : Fin (k + 3) → ℝ} {p q : Fin (k + 3) → ℂ}
    (hm : ∀ i, 0 < m i)
    (hp : IsCentralConfiguration m p) (hq : IsCentralConfiguration m q)
    (hpr : ∀ i, (p i).im = 0) (hqr : ∀ i, (q i).im = 0)
    (hp₀ : p 0 = 0) (hq₀ : q 0 = 0) (hp₁ : p 1 = 1) (hq₁ : q 1 = 1)
    (ho : ∀ i j, (p i).re < (p j).re ↔ (q i).re < (q j).re) : p = q := by
  obtain ⟨hip, l, hl⟩ := real_force_equation hp hpr
  obtain ⟨hiq, η, hη⟩ := real_force_equation hq hqr
  have hre := real_pinned_unique 0 1 hm hip hiq hl hη
    (by simp [hp₀]) (by simp [hq₀]) (by simp [hp₁]) (by simp [hq₁]) ho
  funext i
  rw [← ofReal_re_eq (hpr i), ← ofReal_re_eq (hqr i), congrFun hre i]

/-- The collinear part of the gauge-fixed finiteness step for all positive masses.
In the gauge p₀ = 0, p₁ = 1, a collinear configuration lies on the real axis. -/
theorem finite_gauge_fixed_collinear (k : ℕ) (m : Fin (k + 3) → ℝ)
    (hm : ∀ i, 0 < m i) :
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∀ i, (p i).im = 0) → p ∈ T := by
  classical
  let C : Set (Fin (k + 3) → ℂ) :=
    {p | IsCentralConfiguration m p ∧ p 0 = 0 ∧ p 1 = 1 ∧ ∀ i, (p i).im = 0}
  let orderCode (p : C) (i j : Fin (k + 3)) : Bool := decide ((p.val i).re < (p.val j).re)
  have hcode : Function.Injective orderCode := by
    intro p q heq
    apply Subtype.ext
    have hp := p.property
    have hq := q.property
    exact same_order_eq hm hp.1 hq.1 hp.2.2.2 hq.2.2.2 hp.2.1 hq.2.1 hp.2.2.1 hq.2.2.1
      (fun i j => by simpa only [orderCode, decide_eq_decide] using congrFun (congrFun heq i) j)
  have hfin : Finite C := Finite.of_injective orderCode hcode
  have hf : C.Finite := @Set.toFinite _ C hfin
  exact ⟨hf.toFinset, fun p hp hp₀ hp₁ hpr =>
    hf.mem_toFinset.mpr ⟨hp, hp₀, hp₁, hpr⟩⟩

private theorem norm_pos_of_ne_points {p : Fin 3 → ℂ}
    (hp : Function.Injective p) {i j : Fin 3} (hij : i ≠ j) : 0 < ‖p i - p j‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hij (hp h)))

/-- The third point of every noncollinear gauge-fixed triangle is one of
the two equilateral points. -/
theorem triangle_eq_equilateral {m : Fin 3 → ℝ} {p : Fin 3 → ℂ}
    (hm : ∀ i, 0 < m i) (hp : IsCentralConfiguration m p)
    (hp₀ : p 0 = 0) (hp₁ : p 1 = 1) (hz : (p 2).im ≠ 0) :
    p 2 = ⟨1 / 2, Real.sqrt (3 / 4)⟩ ∨ p 2 = ⟨1 / 2, -Real.sqrt (3 / 4)⟩ := by
  obtain ⟨hinj, l, heq⟩ := hp
  let z := p 2
  let c := centreOfMass m p
  let u := ‖z‖ ^ 3
  let v := ‖z - 1‖ ^ 3
  have hz0 : 0 < ‖z‖ := by
    have h := norm_pos_of_ne_points hinj (show (2 : Fin 3) ≠ 0 by decide)
    simpa only [hp₀, sub_zero, z] using h
  have hz1 : 0 < ‖z - 1‖ := by
    have h := norm_pos_of_ne_points hinj (show (2 : Fin 3) ≠ 1 by decide)
    simpa only [hp₁, z] using h
  have hu : 0 < u := pow_pos hz0 _
  have hv : 0 < v := pow_pos hz1 _
  have hall (i : Fin 3) : ∑ j, (m j / ‖p j - p i‖ ^ 3) • (p j - p i) =
      l • (p i - c) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), heq i, sub_self, smul_zero, add_zero]
  have h0 : m 1 • (1 : ℂ) + (m 2 / u) • z = l • (-c) := by
    simpa only [Fin.sum_univ_three, hp₀, hp₁, sub_self, smul_zero, zero_add, sub_zero, norm_one,
      one_pow, div_one, zero_sub, z, u, c] using hall 0
  have h1 : m 0 • (-1 : ℂ) + (m 2 / v) • (z - 1) = l • ((1 : ℂ) - c) := by
    simpa only [Fin.sum_univ_three, hp₀, hp₁, zero_sub, sub_self, smul_zero, add_zero, norm_neg,
      norm_one, one_pow, div_one, z, v, c] using hall 1
  have h2 : (m 0 / u) • (-z) + (m 1 / v) • (-(z - 1)) = l • (z - c) := by
    have h := hall 2
    simp only [Fin.sum_univ_three, hp₀, hp₁, zero_sub, sub_self, smul_zero, add_zero,
      norm_neg] at h
    change (m 0 / u) • (-z) + (m 1 / ‖1 - z‖ ^ 3) • (1 - z) = l • (z - c) at h
    rw [show (1 : ℂ) - z = -(z - 1) by ring] at h
    simpa only [norm_neg, v] using h
  have h0i := congrArg Complex.im h0
  have h1i := congrArg Complex.im h1
  have h2i := congrArg Complex.im h2
  simp only [Complex.add_im, Complex.smul_im, Complex.one_im, Complex.neg_im, Complex.sub_im,
    sub_zero, neg_zero, mul_zero, zero_add, smul_eq_mul] at h0i h1i h2i
  have heqdiv : m 2 / u = m 2 / v := by
    have hmul : (m 2 / u - m 2 / v) * z.im = 0 := by nlinarith only [h0i, h1i]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hz)
  have huv : u = v := by
    have hmul : m 2 * v = m 2 * u := (div_eq_div_iff hu.ne' hv.ne').mp heqdiv
    exact (mul_left_cancel₀ (hm 2).ne' hmul).symm
  rw [← huv] at h1 h2 h2i
  have h0r := congrArg Complex.re h0
  have h1r := congrArg Complex.re h1
  simp only [Complex.add_re, Complex.smul_re, Complex.one_re, Complex.neg_re, Complex.sub_re,
    smul_eq_mul, mul_one] at h0r h1r
  have hlreal : l = -(m 0 + m 1 + m 2 / u) := by nlinarith only [h0r, h1r]
  have hlimag : l = -(m 0 / u + m 1 / u + m 2 / u) := by
    have hmul : (l + (m 0 / u + m 1 / u + m 2 / u)) * z.im = 0 := by
      nlinarith only [h0i, h2i]
    linarith only [(mul_eq_zero.mp hmul).resolve_right hz]
  have hsum : (m 0 + m 1) / u = m 0 + m 1 := by
    rw [add_div]
    linarith only [hlreal, hlimag]
  have huone : u = 1 := by
    have h := (div_eq_iff hu.ne').mp hsum
    have hprod : (m 0 + m 1) * (u - 1) = 0 := by linarith only [h]
    exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_left (add_pos (hm 0) (hm 1)).ne')
  have hone : ‖z‖ = 1 := by
    apply (pow_left_inj₀ (n := 3) (norm_nonneg _) zero_le_one (by decide)).mp
    simpa using huone
  have hone' : ‖z - 1‖ = 1 := by
    apply (pow_left_inj₀ (n := 3) (norm_nonneg _) zero_le_one (by decide)).mp
    simpa using huv.symm.trans huone
  have hs := Complex.sq_norm z
  have hs' := Complex.sq_norm (z - 1)
  rw [hone, one_pow, Complex.normSq_apply] at hs
  rw [hone', one_pow, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, sub_zero] at hs'
  have hre : z.re = 1 / 2 := by nlinarith only [hs, hs']
  have hsq : z.im ^ 2 = 3 / 4 := by rw [hre] at hs; nlinarith only [hs]
  have hroot := Real.sq_sqrt (by norm_num : 0 ≤ (3 / 4 : ℝ))
  have hcases : z.im = Real.sqrt (3 / 4) ∨ z.im = -Real.sqrt (3 / 4) := by
    have hfact : (z.im - Real.sqrt (3 / 4)) * (z.im + Real.sqrt (3 / 4)) = 0 := by
      nlinarith only [hsq, hroot]
    rcases mul_eq_zero.mp hfact with h | h
    · left; linarith only [h]
    · right; linarith only [h]
  exact hcases.imp (fun hi => Complex.ext hre hi) (fun hi => Complex.ext hre hi)

/-- All gauge-fixed three-body central configurations form a finite set. -/
theorem finite_three_gauge_fixed (m : Fin 3 → ℝ) (hm : ∀ i, 0 < m i) :
    ∃ T : Finset (Fin 3 → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → p ∈ T := by
  classical
  obtain ⟨T, hT⟩ := finite_gauge_fixed_collinear 0 m hm
  let plus : Fin 3 → ℂ := ![0, 1, ⟨1 / 2, Real.sqrt (3 / 4)⟩]
  let minus : Fin 3 → ℂ := ![0, 1, ⟨1 / 2, -Real.sqrt (3 / 4)⟩]
  refine ⟨insert plus (insert minus T), ?_⟩
  intro p hp hp₀ hp₁
  by_cases hreal : (p 2).im = 0
  · have hpReal : ∀ i, (p i).im = 0 := by
      intro i
      fin_cases i
      · simp [hp₀]
      · simp [hp₁]
      · exact hreal
    exact mem_insert_of_mem (mem_insert_of_mem (hT p hp hp₀ hp₁ hpReal))
  · rcases triangle_eq_equilateral hm hp hp₀ hp₁ hreal with h | h
    · have heq : p = plus := by
        funext i
        fin_cases i
        · exact hp₀
        · exact hp₁
        · exact h
      rw [heq]
      exact mem_insert_self _ _
    · have heq : p = minus := by
        funext i
        fin_cases i
        · exact hp₀
        · exact hp₁
        · exact h
      rw [heq]
      exact mem_insert_of_mem (mem_insert_self _ _)

/-- Noncollinear configurations for four or five bodies. -/
def H1 : Prop :=
  ∀ (k : ℕ), k = 1 ∨ k = 2 → ∀ (m : Fin (k + 3) → ℝ),
    (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) → p ∈ T

/-- Noncollinear configurations for six or more bodies. -/
def H2 : Prop :=
  ∀ (k : ℕ), 3 ≤ k → ∀ (m : Fin (k + 3) → ℝ),
    (∀ i, 0 < m i) → (∑ i, m i = 1) →
    ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) → p ∈ T

theorem main : H1 → H2 → OMA.R_wpc_smale_6_central_configurations_R1_H2_R1.H2 := by
  classical
  intro hSmall hLarge k m hm hmass
  by_cases hThree : k = 0
  · subst k
    exact finite_three_gauge_fixed m hm
  have hNoncollinear : ∃ T : Finset (Fin (k + 3) → ℂ), ∀ p, IsCentralConfiguration m p →
      p 0 = 0 → p 1 = 1 → (∃ i, (p i).im ≠ 0) → p ∈ T := by
    by_cases hFew : k ≤ 2
    · exact hSmall k (by omega) m hm hmass
    · exact hLarge k (by omega) m hm hmass
  obtain ⟨N, hN⟩ := hNoncollinear
  obtain ⟨C, hC⟩ := finite_gauge_fixed_collinear k m hm
  refine ⟨C ∪ N, ?_⟩
  intro p hp hp₀ hp₁
  by_cases hreal : ∀ i, (p i).im = 0
  · exact mem_union_left _ (hC p hp hp₀ hp₁ hreal)
  · exact mem_union_right _ (hN p hp hp₀ hp₁ (not_forall.mp hreal))

end OMA.R_wpc_smale_6_central_configurations_R1_H2_R1_H2_R1
