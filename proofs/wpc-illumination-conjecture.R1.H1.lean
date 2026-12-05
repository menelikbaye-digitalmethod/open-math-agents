import OMAReductions.R_wpc_illumination_conjecture_R1
import Mathlib

/-!
Step wpc-illumination-conjecture.R1.H1: Levi (1955), a planar convex body that is not a
parallelogram is covered by three smaller homothetic copies of itself.

Route: illumination. Outer normal angles of a point form an arc of length less than pi;
a gap angle is one that lies strictly inside no such arc. Three directions illuminate the body
when there are gap angles u < y < v < u + pi with u, v and y + pi gaps (apex criterion plus
separation); without such a triple the gap angles are exactly a, b, a + pi, b + pi and four
corners make the body a parallelogram. Illumination by three directions gives the cover by
three smaller homothets (compactness).
-/

-- Step wpc-illumination-conjecture.R1.H1: hypothesis H1 of reduction wpc-illumination-conjecture.R1
-- Credit: @jonradoff

open Set Real

namespace Illumination

open OMA.S_wpc_illumination_conjecture (CoveredBy IsParallelepiped)

/-! ## Part A: any dimension -/

/-- The direction `d` illuminates the point `x`: the ray from `x` along `d` enters the
interior of `K` at once. -/
def Illuminates {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) (d x : EuclideanSpace ℝ (Fin n)) :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ x + ε • d ∈ interior K

theorem illuminates_of_mem_interior {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ interior K) (d : EuclideanSpace ℝ (Fin n)) :
    Illuminates K d x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hd : 0 < ‖d‖ + 1 := by positivity
  have he : 0 < r / (‖d‖ + 1) := div_pos hr hd
  refine ⟨r / (‖d‖ + 1), he, hball ?_⟩
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos he]
  have hmul : r / (‖d‖ + 1) * (‖d‖ + 1) = r :=
    div_mul_cancel₀ r (ne_of_gt hd)
  nlinarith

theorem add_smul_mem_interior_of_le {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : Convex ℝ K) {x d : EuclideanSpace ℝ (Fin n)} (hx : x ∈ K) {ε ε' : ℝ}
    (h : x + ε • d ∈ interior K) (h0 : 0 < ε') (h1 : ε' ≤ ε) : x + ε' • d ∈ interior K := by
  have hε : 0 < ε := lt_of_lt_of_le h0 h1
  have ht : ε' / ε ∈ Ioc (0 : ℝ) 1 :=
    ⟨div_pos h0 hε, (div_le_one hε).2 h1⟩
  simpa only [smul_smul, div_mul_cancel₀ _ (ne_of_gt hε)] using
    hK.add_smul_mem_interior hx h ht

theorem exists_uniform_of_illuminates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) (d : Fin m → EuclideanSpace ℝ (Fin n))
    (h : ∀ x ∈ K, ∃ i, Illuminates K (d i) x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∃ i, x + δ • d i ∈ interior K := by
  classical
  let U : Fin m × ℕ → Set (EuclideanSpace ℝ (Fin n)) :=
    fun p => {x | x + (1 / ((p.2 : ℝ) + 1)) • d p.1 ∈ interior K}
  have hU : ∀ p, IsOpen (U p) := by
    intro p
    exact isOpen_interior.preimage (continuous_id.add continuous_const)
  have hcov : K ⊆ ⋃ p, U p := by
    intro x hx
    obtain ⟨i, ε, hε, hi⟩ := h x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    refine mem_iUnion.2 ⟨(i, k), ?_⟩
    exact add_smul_mem_interior_of_le hK hx hi (by positivity) hk.le
  obtain ⟨t, ht⟩ := hKc.elim_finite_subcover U hU hcov
  let N : ℕ := t.sup Prod.snd
  have hpos : 0 < (1 / ((N : ℝ) + 1)) := by positivity
  refine ⟨1 / ((N : ℝ) + 1), hpos, ?_⟩
  intro x hx
  obtain ⟨p, hp⟩ := mem_iUnion.1 (ht hx)
  obtain ⟨hpt, hpx⟩ := mem_iUnion.1 hp
  refine ⟨p.1, add_smul_mem_interior_of_le hK hx hpx hpos ?_⟩
  have hpN : p.2 ≤ N := Finset.le_sup hpt
  apply one_div_le_one_div_of_le (by positivity)
  exact_mod_cast Nat.add_le_add_right hpN 1

theorem coveredBy_of_translates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) {c : EuclideanSpace ℝ (Fin n)} (hc : c ∈ interior K)
    (t : Fin m → EuclideanSpace ℝ (Fin n)) (h : ∀ x ∈ K, ∃ i, x + t i ∈ interior K) :
    CoveredBy K m := by
  classical
  have hnear : Filter.Eventually
      (fun r : ℝ => ∀ x ∈ K, ∃ i, c + r • (x + t i - c) ∈ interior K)
      (nhds 1) := by
    apply hKc.eventually_forall_of_forall_eventually
    intro x hx
    obtain ⟨i, hi⟩ := h x hx
    have hf : Continuous (fun z : ℝ × EuclideanSpace ℝ (Fin n) =>
        c + z.1 • (z.2 + t i - c)) := by fun_prop
    have hi' : c + (1 : ℝ) • (x + t i - c) ∈ interior K := by
      have heq : c + (1 : ℝ) • (x + t i - c) = x + t i := by module
      rw [heq]
      exact hi
    exact (hf.continuousAt.eventually (isOpen_interior.mem_nhds hi')).mono
      (fun z hz => ⟨i, hz⟩)
  obtain ⟨ε, hε, he⟩ := Metric.eventually_nhds_iff.mp hnear
  let r : ℝ := 1 + ε / 2
  have hr : 1 < r := by dsimp [r]; linarith
  have hr0 : 0 < r := lt_trans zero_lt_one hr
  have hrne : r ≠ 0 := ne_of_gt hr0
  have hdist : dist r 1 < ε := by
    rw [Real.dist_eq, abs_of_nonneg (by dsimp [r]; linarith)]
    dsimp [r]
    linarith
  have hcov := he hdist
  refine ⟨(fun _ => r⁻¹), (fun i => (1 - r⁻¹) • c - t i), ?_, ?_⟩
  · intro i
    exact ⟨inv_pos.mpr hr0, inv_lt_one_of_one_lt₀ hr⟩
  · intro x hx
    obtain ⟨i, hi⟩ := hcov x hx
    apply Set.mem_iUnion.mpr
    refine ⟨i, c + r • (x + t i - c), interior_subset hi, ?_⟩
    simp only [smul_add, smul_smul, inv_mul_cancel₀ hrne, one_smul, sub_smul]
    module

/-- Bridge: illumination of every point by `m` directions gives a cover by `m` smaller
homothets. -/
theorem coveredBy_of_illuminates {n m : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hKc : IsCompact K) (hK : Convex ℝ K) (hKi : (interior K).Nonempty)
    (d : Fin m → EuclideanSpace ℝ (Fin n)) (h : ∀ x ∈ K, ∃ i, Illuminates K (d i) x) :
    CoveredBy K m := by
  obtain ⟨δ, -, hcov⟩ := exists_uniform_of_illuminates hKc hK d h
  obtain ⟨c, hc⟩ := hKi
  exact coveredBy_of_translates hKc hK hc (fun i => δ • d i) hcov

/-! ## Part B: the plane -/

/-- The linear functional `x ↦ ⟪(cos θ, sin θ), x⟫`. -/
noncomputable def pr (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos θ * x 0 + Real.sin θ * x 1

/-- `θ` is an outer normal angle of `K` at `x`: the point `x ∈ K` maximizes `pr θ` on `K`. -/
def IsNormal (K : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Prop :=
  x ∈ K ∧ ∀ y ∈ K, pr θ y ≤ pr θ x

/-- The unit vector at angle `θ`. -/
noncomputable def dir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[Real.cos θ, Real.sin θ]

/-- `θ` is a gap angle: it is not strictly inside the normal arc of any point (it is the normal of
an edge, a smooth point, or an end of a corner's normal arc). -/
def IsGap (K : Set (EuclideanSpace ℝ (Fin 2))) (θ : ℝ) : Prop :=
  ¬ ∃ (x : EuclideanSpace ℝ (Fin 2)) (a b : ℝ),
    a < θ ∧ θ < b ∧ b - a < π ∧ IsNormal K a x ∧ IsNormal K b x

theorem dir_apply_zero (θ : ℝ) : dir θ 0 = Real.cos θ := by
  simp [dir]

theorem dir_apply_one (θ : ℝ) : dir θ 1 = Real.sin θ := by
  simp [dir]

/-- The angle-combination identity behind every interpolation of normals. -/
theorem pr_comb (a b θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Real.sin (b - a) * pr θ x = Real.sin (b - θ) * pr a x + Real.sin (θ - a) * pr b x := by
  simp only [pr, Real.sin_sub]
  ring

theorem pr_add_two_pi_mul (θ : ℝ) (k : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    pr (θ + 2 * π * k) x = pr θ x := by
  have h : θ + 2 * π * k = θ + (k : ℝ) * (2 * π) := by ring
  simp only [pr, h, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

theorem pr_add_pi (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : pr (θ + π) x = - pr θ x := by
  simp only [pr, Real.cos_add_pi, Real.sin_add_pi]
  ring

theorem isNormal_add_two_pi_mul {K : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (k : ℤ) : IsNormal K (θ + 2 * π * k) x ↔ IsNormal K θ x := by
  simp only [IsNormal, pr_add_two_pi_mul]

theorem isGap_add_two_pi_mul {K : Set (EuclideanSpace ℝ (Fin 2))} {θ : ℝ} (k : ℤ) :
    IsGap K (θ + 2 * π * k) ↔ IsGap K θ := by
  unfold IsGap
  constructor
  · intro h ⟨x, a, b, ha, hb, hab, hna, hnb⟩
    apply h
    refine ⟨x, a + 2 * π * k, b + 2 * π * k, ?_, ?_, ?_,
      (isNormal_add_two_pi_mul k).mpr hna, (isNormal_add_two_pi_mul k).mpr hnb⟩
    · linarith
    · linarith
    · linarith
  · intro h ⟨x, a, b, ha, hb, hab, hna, hnb⟩
    apply h
    refine ⟨x, a - 2 * π * k, b - 2 * π * k, ?_, ?_, ?_, ?_, ?_⟩
    · linarith
    · linarith
    · linarith
    · apply (isNormal_add_two_pi_mul k).mp
      simpa only [sub_add_cancel] using hna
    · apply (isNormal_add_two_pi_mul k).mp
      simpa only [sub_add_cancel] using hnb

/-- Normal angles at a point form an arc: everything between two of them (less than `π` apart)
is again a normal angle. -/
theorem isNormal_of_between {K : Set (EuclideanSpace ℝ (Fin 2))} {x : EuclideanSpace ℝ (Fin 2)}
    {a b θ : ℝ} (ha : IsNormal K a x) (hb : IsNormal K b x) (h1 : a ≤ θ) (h2 : θ ≤ b)
    (h3 : b - a < π) : IsNormal K θ x := by
  by_cases hab : a = b
  · have hθ : θ = a := by linarith
    simpa only [hθ] using ha
  · have hab' : 0 < b - a := by
      have : a ≤ b := le_trans h1 h2
      exact sub_pos.mpr (lt_of_le_of_ne this hab)
    have hs : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hab' h3
    have hs₁ : 0 ≤ Real.sin (b - θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    have hs₂ : 0 ≤ Real.sin (θ - a) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
    refine ⟨ha.1, ?_⟩
    intro y hy
    apply le_of_mul_le_mul_left (a := Real.sin (b - a)) _ hs
    rw [pr_comb a b θ y, pr_comb a b θ x]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha.2 y hy) hs₁)
      (mul_le_mul_of_nonneg_left (hb.2 y hy) hs₂)

/-- A body with interior points has no point with two opposite outer normals. -/
theorem not_isNormal_add_pi {K : Set (EuclideanSpace ℝ (Fin 2))} (hKi : (interior K).Nonempty)
    {θ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h : IsNormal K θ x) : ¬ IsNormal K (θ + π) x := by
  intro h'
  have heq : ∀ y ∈ K, pr θ y = pr θ x := by
    intro y hy
    have hle := h.2 y hy
    have hge := h'.2 y hy
    rw [pr_add_pi, pr_add_pi] at hge
    linarith
  obtain ⟨c, hc⟩ := hKi
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior c hc
  have hnorm : ‖dir θ‖ = 1 := by
    have hs := EuclideanSpace.real_norm_sq_eq (dir θ)
    simp only [Fin.sum_univ_two, dir_apply_zero, dir_apply_one] at hs
    nlinarith [Real.sin_sq_add_cos_sq θ, norm_nonneg (dir θ)]
  have hy : c + (r / 2) • dir θ ∈ K := by
    apply interior_subset
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hnorm]
    rw [Real.norm_eq_abs, abs_of_pos (by positivity : 0 < r / 2)]
    linarith
  have hpr : pr θ (c + (r / 2) • dir θ) = pr θ c + r / 2 := by
    simp only [pr, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      dir_apply_zero, dir_apply_one]
    linear_combination (r / 2) * Real.sin_sq_add_cos_sq θ
  have hc' := heq c (interior_subset hc)
  have hy' := heq (c + (r / 2) • dir θ) hy
  rw [hpr] at hy'
  linarith

/-- An angle strictly inside the normal arc of `x` is a normal angle of `x` only. -/
theorem eq_of_isNormal_strict {K : Set (EuclideanSpace ℝ (Fin 2))}
    {x y : EuclideanSpace ℝ (Fin 2)} {a b θ : ℝ} (ha : IsNormal K a x) (hb : IsNormal K b x)
    (h1 : a < θ) (h2 : θ < b) (h3 : b - a < π) (hy : IsNormal K θ y) : y = x := by
  have hd : 0 < Real.sin (b - a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) h3
  have hs : 0 < Real.sin (b - θ) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have ht : 0 < Real.sin (θ - a) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hya := ha.2 y hy.1
  have hyb := hb.2 y hy.1
  have hxy := hy.2 x ha.1
  have hsa : 0 ≤ Real.sin (b - θ) * (pr a x - pr a y) :=
    mul_nonneg hs.le (sub_nonneg.mpr hya)
  have htb : 0 ≤ Real.sin (θ - a) * (pr b x - pr b y) :=
    mul_nonneg ht.le (sub_nonneg.mpr hyb)
  have hw : Real.sin (b - θ) * (pr a x - pr a y) +
      Real.sin (θ - a) * (pr b x - pr b y) ≤ 0 := by
    nlinarith only [pr_comb a b θ x, pr_comb a b θ y,
      mul_le_mul_of_nonneg_left hxy hd.le]
  have hpa : pr a y = pr a x := by
    have hz : Real.sin (b - θ) * (pr a x - pr a y) = 0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left (ne_of_gt hs)
    linarith
  have hpb : pr b y = pr b x := by
    have hz : Real.sin (θ - a) * (pr b x - pr b y) = 0 := by linarith
    have hz' := (mul_eq_zero.mp hz).resolve_left (ne_of_gt ht)
    linarith
  simp only [pr] at hpa hpb
  have hz0 : Real.sin (b - a) * (y 0 - x 0) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin b * hpa - Real.sin a * hpb
  have hz1 : Real.sin (b - a) * (y 1 - x 1) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.cos a * hpb - Real.cos b * hpa
  have h0 : y 0 = x 0 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz0).resolve_left (ne_of_gt hd))
  have h1' : y 1 = x 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hz1).resolve_left (ne_of_gt hd))
  ext i
  fin_cases i
  · exact h0
  · exact h1'

/-- The normal angles at a point are exactly an arc `[α, β]` (modulo `2π`) of length `< π`. -/
theorem normal_arc {K : Set (EuclideanSpace ℝ (Fin 2))} (hKi : (interior K).Nonempty)
    {θ₀ : ℝ} {x : EuclideanSpace ℝ (Fin 2)} (h : IsNormal K θ₀ x) :
    ∃ α β : ℝ, α ≤ θ₀ ∧ θ₀ ≤ β ∧ β - α < π ∧
      ∀ θ, IsNormal K θ x ↔ ∃ k : ℤ, α ≤ θ + 2 * π * k ∧ θ + 2 * π * k ≤ β := by
  have hp : 0 < π := Real.pi_pos
  have hc (y : EuclideanSpace ℝ (Fin 2)) : Continuous (fun t : ℝ => pr t y) := by
    unfold pr
    fun_prop
  have hclosed : IsClosed {t : ℝ | IsNormal K t x} := by
    have he : {t : ℝ | IsNormal K t x} =
        ⋂ y ∈ K, {t : ℝ | pr t y ≤ pr t x} := by
      ext t
      simp [IsNormal, h.1]
    rw [he]
    exact isClosed_iInter fun y => isClosed_iInter fun _ => isClosed_le (hc y) (hc x)
  let A : Set ℝ := {t : ℝ | IsNormal K t x} ∩ Icc (θ₀ - π) (θ₀ + π)
  have hAc : IsCompact A := isCompact_Icc.inter_left hclosed
  have hzero : θ₀ ∈ A := ⟨h, by constructor <;> linarith⟩
  have hAne : A.Nonempty := ⟨θ₀, hzero⟩
  have hbelow : BddBelow A := ⟨θ₀ - π, fun t ht => ht.2.1⟩
  have habove : BddAbove A := ⟨θ₀ + π, fun t ht => ht.2.2⟩
  let α : ℝ := sInf A
  let β : ℝ := sSup A
  have ha : α ∈ A := hAc.sInf_mem hAne
  have hb : β ∈ A := hAc.sSup_mem hAne
  have ha0 : α ≤ θ₀ := csInf_le hbelow hzero
  have hb0 : θ₀ ≤ β := le_csSup habove hzero
  have hnlo : ¬ IsNormal K (θ₀ - π) x := by
    intro hg
    apply not_isNormal_add_pi hKi hg
    simpa only [sub_add_cancel] using h
  have hnhi : ¬ IsNormal K (θ₀ + π) x := not_isNormal_add_pi hKi h
  have halo : θ₀ - π < α := by
    by_contra hn
    have he : α = θ₀ - π := by linarith [ha.2.1]
    apply hnlo
    rw [← he]
    exact ha.1
  have hbhi : β < θ₀ + π := by
    by_contra hn
    have he : β = θ₀ + π := by linarith [hb.2.2]
    apply hnhi
    rw [← he]
    exact hb.1
  have hbetween : ∀ t : ℝ, α ≤ t → t ≤ β → IsNormal K t x := by
    intro t hat htb
    by_cases ht : t ≤ θ₀
    · exact isNormal_of_between ha.1 h hat ht (by linarith)
    · exact isNormal_of_between h hb.1 (le_of_not_ge ht) htb (by linarith)
  have hwidth : β - α < π := by
    by_contra hn
    apply not_isNormal_add_pi hKi ha.1
    exact hbetween (α + π) (by linarith) (by linarith)
  refine ⟨α, β, ha0, hb0, hwidth, ?_⟩
  intro θ
  constructor
  · intro hθ
    let k : ℤ := ⌈(θ₀ - π - θ) / (2 * π)⌉
    have hpos : 0 < 2 * π := by positivity
    have hklo : (θ₀ - π - θ) / (2 * π) ≤ (k : ℝ) := Int.le_ceil _
    have hkhi : (k : ℝ) - 1 < (θ₀ - π - θ) / (2 * π) := by
      have ht := Int.ceil_lt_add_one ((θ₀ - π - θ) / (2 * π))
      dsimp [k]
      linarith
    have hlo := (div_le_iff₀ hpos).mp hklo
    have hhi := (lt_div_iff₀ hpos).mp hkhi
    have hmem : θ + 2 * π * k ∈ A := by
      refine ⟨(isNormal_add_two_pi_mul k).2 hθ, ?_, ?_⟩
      · nlinarith
      · nlinarith
    exact ⟨k, csInf_le hbelow hmem, le_csSup habove hmem⟩
  · rintro ⟨k, hklo, hkhi⟩
    exact (isNormal_add_two_pi_mul k).1 (hbetween _ hklo hkhi)

/-- Separation: a point the direction `d` does not illuminate has an outer normal making a
non-acute angle with `d`. -/
theorem exists_normal_of_not_illuminates {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKc : IsClosed K) (hKi : (interior K).Nonempty)
    {x d : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K) (h : ¬ Illuminates K d x) :
    ∃ θ : ℝ, IsNormal K θ x ∧ 0 ≤ Real.cos θ * d 0 + Real.sin θ * d 1 := by
  classical
  let R : Set (EuclideanSpace ℝ (Fin 2)) :=
    (fun t : ℝ => x + t • d) '' Ici 0
  have hR : Convex ℝ R := by
    rintro y ⟨s, hs, rfl⟩ z ⟨t, ht, rfl⟩ a b ha hb hab
    refine ⟨a * s + b * t, add_nonneg (mul_nonneg ha hs) (mul_nonneg hb ht), ?_⟩
    simp only [smul_add, smul_smul, add_smul]
    rw [show a • x + (a * s) • d + (b • x + (b * t) • d) =
        (a + b) • x + ((a * s) • d + (b * t) • d) by
      rw [add_smul]
      abel]
    rw [hab, one_smul]
  have hxR : x ∈ R := ⟨(0 : ℝ), by simp, by simp⟩
  have hdisj : Disjoint (interior K) R := by
    apply Set.disjoint_left.mpr
    rintro y hy ⟨t, ht, rfl⟩
    change 0 ≤ t at ht
    rcases eq_or_lt_of_le ht with ht | ht
    · subst t
      simp only [zero_smul, add_zero] at hy
      exact h (illuminates_of_mem_interior hy d)
    · exact h ⟨t, ht, hy⟩
  obtain ⟨f, u, hf, hleft, hright⟩ :=
    geometric_hahn_banach_of_nonempty_interior hK hR hdisj hKi ⟨x, hxR⟩
  have hxu : f x = u := le_antisymm (hleft x hx) (hright x hxR)
  have hfd : 0 ≤ f d := by
    have ht := hright (x + 1 • d) ⟨(1 : ℝ), by simp, rfl⟩
    simp only [one_smul, map_add, hxu] at ht
    linarith
  let e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have hcoords (v : EuclideanSpace ℝ (Fin 2)) :
      f v = f e₀ * v 0 + f e₁ * v 1 := by
    have hv : v = v 0 • e₀ + v 1 • e₁ := by
      ext i
      fin_cases i <;> simp [e₀, e₁]
    calc
      f v = f (v 0 • e₀ + v 1 • e₁) := congrArg f hv
      _ = f e₀ * v 0 + f e₁ * v 1 := by
        simp only [map_add, map_smul, smul_eq_mul]
        ring
  let z : ℂ := ⟨f e₀, f e₁⟩
  have hz : z ≠ 0 := by
    intro hz
    have hp : f e₀ = 0 := congrArg Complex.re hz
    have hq : f e₁ = 0 := congrArg Complex.im hz
    apply hf
    ext v
    change f v = 0
    rw [hcoords v, hp, hq]
    ring
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hpr (v : EuclideanSpace ℝ (Fin 2)) :
      pr z.arg v = f v / ‖z‖ := by
    rw [pr, Complex.cos_arg hz, Complex.sin_arg, hcoords]
    change f e₀ / ‖z‖ * v 0 + f e₁ / ‖z‖ * v 1 =
      (f e₀ * v 0 + f e₁ * v 1) / ‖z‖
    ring
  refine ⟨z.arg, ⟨hx, ?_⟩, ?_⟩
  · intro y hy
    rw [hpr, hpr, hxu]
    exact div_le_div_of_nonneg_right (hleft y hy) hn.le
  · change 0 ≤ pr z.arg d
    rw [hpr]
    exact div_nonneg hfd hn.le

/-- The apex criterion. For `p₁ < p₂ < p₃ < p₁ + π`, a point that none of the three directions
`dir (p₃ - π/2)`, `dir (p₂ + π/2)`, `dir (p₁ - π/2)` illuminates has a normal arc containing one
of `[p₁, p₂]`, `[p₃, p₁ + π]`, `[p₂ + π, p₃ + π]`. -/
theorem apex_of_not_illuminated {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKc : IsClosed K) (hKi : (interior K).Nonempty)
    {p₁ p₂ p₃ : ℝ} (h12 : p₁ < p₂) (h23 : p₂ < p₃) (h31 : p₃ < p₁ + π)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ K)
    (n1 : ¬ Illuminates K (dir (p₃ - π / 2)) x) (n2 : ¬ Illuminates K (dir (p₂ + π / 2)) x)
    (n3 : ¬ Illuminates K (dir (p₁ - π / 2)) x) :
    (IsNormal K p₁ x ∧ IsNormal K p₂ x) ∨ (IsNormal K p₃ x ∧ IsNormal K (p₁ + π) x) ∨
      (IsNormal K (p₂ + π) x ∧ IsNormal K (p₃ + π) x) := by
  obtain ⟨t₁, ht₁, hd₁⟩ := exists_normal_of_not_illuminates hK hKc hKi hx n1
  obtain ⟨t₂, ht₂, hd₂⟩ := exists_normal_of_not_illuminates hK hKc hKi hx n2
  obtain ⟨t₃, ht₃, hd₃⟩ := exists_normal_of_not_illuminates hK hKc hKi hx n3
  simp only [dir_apply_zero, dir_apply_one, Real.cos_sub, Real.sin_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hd₁ hd₃
  simp only [dir_apply_zero, dir_apply_one, Real.cos_add, Real.sin_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two] at hd₂
  have hs₁ : 0 ≤ Real.sin (p₃ - t₁) := by
    rw [Real.sin_sub]
    nlinarith only [hd₁]
  have hs₂ : 0 ≤ Real.sin (t₂ - p₂) := by
    rw [Real.sin_sub]
    nlinarith only [hd₂]
  have hs₃ : 0 ≤ Real.sin (p₁ - t₃) := by
    rw [Real.sin_sub]
    nlinarith only [hd₃]
  have hperiod : 0 < 2 * π := by positivity
  let k : ℤ := toIocDiv hperiod (p₂ - π) t₂
  let t : ℝ := t₂ - (k : ℝ) * (2 * π)
  have hk := sub_toIocDiv_zsmul_mem_Ioc hperiod (p₂ - π) t₂
  simp only [zsmul_eq_mul] at hk
  change p₂ - π < t ∧ t ≤ p₂ - π + 2 * π at hk
  have ht : IsNormal K t x := by
    have he : t = t₂ + 2 * π * ((-k : ℤ) : ℝ) := by
      dsimp [t]
      push_cast
      ring
    rw [he]
    exact (isNormal_add_two_pi_mul (-k)).2 ht₂
  have hs : 0 ≤ Real.sin (t - p₂) := by
    have he : t - p₂ = (t₂ - p₂) - (k : ℝ) * (2 * π) := by
      dsimp [t]
      ring
    rw [he, Real.sin_sub_int_mul_two_pi]
    exact hs₂
  have hlow : p₂ ≤ t := by
    by_contra! hh
    have hn := Real.sin_neg_of_neg_of_neg_pi_lt
      (show t - p₂ < 0 by linarith) (show -π < t - p₂ by linarith [hk.1])
    linarith
  have hhigh : t ≤ p₂ + π := by linarith [hk.2]
  obtain ⟨a, b, hat, htb, hab, harc⟩ := normal_arc hKi ht
  have hn : ∀ u : ℝ, a ≤ u → u ≤ b → IsNormal K u x := by
    intro u hau hub
    apply (harc u).2
    exact ⟨0, by simpa using hau, by simpa using hub⟩
  have hside : ∀ p u : ℝ, 0 ≤ Real.sin (p - u) → u ≤ p ∨ p + π ≤ u := by
    intro p u hu
    by_cases h : u ≤ p
    · exact Or.inl h
    · right
      by_contra! hh
      have hneg := Real.sin_neg_of_neg_of_neg_pi_lt
        (show p - u < 0 by linarith) (show -π < p - u by linarith)
      linarith
  obtain ⟨k₁, ha₁, hb₁⟩ := (harc t₁).1 ht₁
  obtain ⟨k₃, ha₃, hb₃⟩ := (harc t₃).1 ht₃
  have hs₁' : 0 ≤ Real.sin (p₃ - (t₁ + 2 * π * k₁)) := by
    rw [show p₃ - (t₁ + 2 * π * k₁) = (p₃ - t₁) - (k₁ : ℝ) * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
    exact hs₁
  have hs₃' : 0 ≤ Real.sin (p₁ - (t₃ + 2 * π * k₃)) := by
    rw [show p₁ - (t₃ + 2 * π * k₃) = (p₁ - t₃) - (k₃ : ℝ) * (2 * π) by ring,
      Real.sin_sub_int_mul_two_pi]
    exact hs₃
  rcases hside p₃ _ hs₁' with h₁ | h₁ <;> rcases hside p₁ _ hs₃' with h₃ | h₃
  · left
    exact ⟨hn p₁ (by linarith) (by linarith), hn p₂ (by linarith) (by linarith)⟩
  · right
    left
    exact ⟨hn p₃ (by linarith) (by linarith), hn (p₁ + π) (by linarith) (by linarith)⟩
  · exfalso
    linarith
  · right
    right
    exact ⟨hn (p₂ + π) (by linarith) (by linarith),
      hn (p₃ + π) (by linarith) (by linarith)⟩

/-- Three directions illuminate `K` as soon as there are gap angles `u < y < v < u + π` with
`u`, `v` and `y + π` gaps. -/
theorem illuminates_of_triple {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKc : IsClosed K) (hKi : (interior K).Nonempty)
    {u y v : ℝ} (huy : u < y) (hyv : y < v) (huv : v - u < π)
    (hu : IsGap K u) (hv : IsGap K v) (hy : IsGap K (y + π)) :
    ∃ d : Fin 3 → EuclideanSpace ℝ (Fin 2), ∀ x ∈ K, ∃ i, Illuminates K (d i) x := by
  let p₁ : ℝ := u - (π + u - v) / 2
  let p₂ : ℝ := (u + y) / 2
  let p₃ : ℝ := (y + v) / 2
  have h1u : p₁ < u := by dsimp [p₁]; linarith
  have hu2 : u < p₂ := by dsimp [p₂]; linarith
  have h2y : p₂ < y := by dsimp [p₂]; linarith
  have hy3 : y < p₃ := by dsimp [p₃]; linarith
  have h3v : p₃ < v := by dsimp [p₃]; linarith
  have hv1 : v < p₁ + π := by dsimp [p₁]; linarith
  have h12 : p₁ < p₂ := lt_trans h1u hu2
  have h23 : p₂ < p₃ := lt_trans h2y hy3
  have h31 : p₃ < p₁ + π := lt_trans h3v hv1
  refine ⟨![dir (p₃ - π / 2), dir (p₂ + π / 2), dir (p₁ - π / 2)], ?_⟩
  intro x hx
  by_contra h
  have n1 : ¬ Illuminates K (dir (p₃ - π / 2)) x := fun hn => h ⟨0, hn⟩
  have n2 : ¬ Illuminates K (dir (p₂ + π / 2)) x := fun hn => h ⟨1, hn⟩
  have n3 : ¬ Illuminates K (dir (p₁ - π / 2)) x := fun hn => h ⟨2, hn⟩
  rcases apex_of_not_illuminated hK hKc hKi h12 h23 h31 hx n1 n2 n3 with
    hnorm | hnorm | hnorm
  · exact hu ⟨x, p₁, p₂, h1u, hu2, by linarith, hnorm.1, hnorm.2⟩
  · exact hv ⟨x, p₃, p₁ + π, h3v, hv1, by linarith, hnorm.1, hnorm.2⟩
  · exact hy ⟨x, p₂ + π, p₃ + π, by linarith, by linarith,
      by linarith, hnorm.1, hnorm.2⟩

namespace CodexW90077

lemma shift_zero {α β t : ℝ} {k : ℤ} (hwidth : β - α < π)
    (hlo : α - π < t) (hhi : t < β + π)
    (hklo : α ≤ t + 2 * π * k) (hkhi : t + 2 * π * k ≤ β) : k = 0 := by
  have hpos : 0 ≤ 2 * π := by positivity
  have hkl : -1 < k := by
    by_contra hn
    have hk : k ≤ -1 := le_of_not_gt hn
    have hkr : (k : ℝ) ≤ -1 := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hkr hpos
    linarith
  have hku : k < 1 := by
    by_contra hn
    have hk : 1 ≤ k := le_of_not_gt hn
    have hkr : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hm := mul_le_mul_of_nonneg_left hkr hpos
    linarith
  omega

end CodexW90077

/-- A non-gap angle lies strictly inside a normal arc whose two ends are gaps. -/
theorem gap_ends {K : Set (EuclideanSpace ℝ (Fin 2))} (hKi : (interior K).Nonempty) {θ : ℝ}
    (h : ¬ IsGap K θ) :
    ∃ (u v : ℝ) (x : EuclideanSpace ℝ (Fin 2)), u < θ ∧ θ < v ∧ v - u < π ∧
      IsGap K u ∧ IsGap K v ∧ IsNormal K u x ∧ IsNormal K v x := by
  classical
  obtain ⟨x, a, b, ha, hb, hab, hNa, hNb⟩ := not_not.mp h
  obtain ⟨α, β, hαa, haβ, hwidth, hN⟩ := normal_arc hKi hNa
  obtain ⟨k, hklo, hkhi⟩ := (hN b).mp hNb
  have hk : k = 0 := CodexW90077.shift_zero hwidth
    (by linarith [Real.pi_pos]) (by linarith) hklo hkhi
  subst k
  simp only [Int.cast_zero, mul_zero, add_zero] at hklo hkhi
  have hαβ : α ≤ β := le_trans hαa haβ
  have hNα : IsNormal K α x := (hN α).mpr ⟨0, by simpa using hαβ⟩
  have hNβ : IsNormal K β x := (hN β).mpr ⟨0, by simpa using hαβ⟩
  have hgapα : IsGap K α := by
    rintro ⟨y, c, d, hc, hd, hcd, hNc, hNd⟩
    have hxy : x = y := eq_of_isNormal_strict hNc hNd hc hd hcd hNα
    subst y
    obtain ⟨j, hjlo, hjhi⟩ := (hN c).mp hNc
    have hj : j = 0 := CodexW90077.shift_zero hwidth
      (by linarith) (by linarith [Real.pi_pos]) hjlo hjhi
    subst j
    simp only [Int.cast_zero, mul_zero, add_zero] at hjlo
    linarith
  have hgapβ : IsGap K β := by
    rintro ⟨y, c, d, hc, hd, hcd, hNc, hNd⟩
    have hxy : x = y := eq_of_isNormal_strict hNc hNd hc hd hcd hNβ
    subst y
    obtain ⟨j, hjlo, hjhi⟩ := (hN d).mp hNd
    have hj : j = 0 := CodexW90077.shift_zero hwidth
      (by linarith [Real.pi_pos]) (by linarith) hjlo hjhi
    subst j
    simp only [Int.cast_zero, mul_zero, add_zero] at hjhi
    linarith
  exact ⟨α, β, x, by linarith, by linarith, hwidth, hgapα, hgapβ, hNα, hNβ⟩

/-- Every open half-turn contains a gap angle. -/
theorem exists_gap_between {K : Set (EuclideanSpace ℝ (Fin 2))} (hKi : (interior K).Nonempty)
    (θ : ℝ) : ∃ s : ℝ, θ < s ∧ s < θ + π ∧ IsGap K s := by
  by_cases h : IsGap K (θ + π / 2)
  · exact ⟨θ + π / 2, by linarith [Real.pi_pos], by linarith [Real.pi_pos], h⟩
  · obtain ⟨u, v, x, hu, hv, huv, hgu, hgv, _, _⟩ := gap_ends hKi h
    by_cases hv' : v < θ + π
    · exact ⟨v, by linarith [Real.pi_pos], hv', hgv⟩
    · exact ⟨u, by linarith, by linarith [Real.pi_pos], hgu⟩

/-- Without a triple, the gap angles are invariant under a half-turn. -/
theorem isGap_add_pi_of_noTriple {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKi : (interior K).Nonempty)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π))
    {θ : ℝ} (hθ : IsGap K θ) : IsGap K (θ + π) := by
  by_contra h
  obtain ⟨u, v, x, huy, hyv, huv, hu, hv, _, _⟩ := gap_ends hKi h
  apply hno
  refine ⟨u, θ + π, v, huy, hyv, huv, hu, hv, ?_⟩
  have hperiod : IsGap K (θ + 2 * π * (1 : ℤ)) :=
    (isGap_add_two_pi_mul (K := K) (θ := θ) 1).mpr hθ
  convert hperiod using 1 <;> push_cast <;> ring

/-- Without a triple, there are only four gap angles per turn: `a < b < a + π` and their
antipodes. -/
theorem two_gaps_of_noTriple {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKi : (interior K).Nonempty)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π)) :
    ∃ a b : ℝ, a < b ∧ b < a + π ∧ IsGap K a ∧ IsGap K b ∧
      (∀ θ, a < θ → θ < b → ¬ IsGap K θ) ∧ (∀ θ, b < θ → θ < a + π → ¬ IsGap K θ) := by
  obtain ⟨a, _, _, ha⟩ := exists_gap_between hKi 0
  obtain ⟨b, hab, hba, hb⟩ := exists_gap_between hKi a
  refine ⟨a, b, hab, hba, ha, hb, ?_, ?_⟩
  · intro θ haθ hθb hθ
    apply hno
    exact ⟨a, θ, b, haθ, hθb, by linarith,
      ha, hb, isGap_add_pi_of_noTriple hKi hno hθ⟩
  · intro θ hbθ hθa hθ
    apply hno
    exact ⟨b, θ, a + π, hbθ, hθa, by linarith,
      hb, isGap_add_pi_of_noTriple hKi hno ha,
      isGap_add_pi_of_noTriple hKi hno hθ⟩

/-- Between two gap angles less than `π` apart with no gap strictly between them sits a corner
whose normal arc is the whole interval. -/
theorem corner_of_gaps {K : Set (EuclideanSpace ℝ (Fin 2))} (hKi : (interior K).Nonempty)
    {a b : ℝ} (hab : a < b) (hba : b - a < π) (hnone : ∀ θ, a < θ → θ < b → ¬ IsGap K θ) :
    ∃ x : EuclideanSpace ℝ (Fin 2), IsNormal K a x ∧ IsNormal K b x := by
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  obtain ⟨u, v, x, hum, hmv, huv, hu, hv, hux, hvx⟩ :=
    gap_ends hKi (hnone ((a + b) / 2) ham hmb)
  have hua : u ≤ a := by
    by_contra h
    have hau : a < u := lt_of_not_ge h
    exact hnone u hau (lt_trans hum hmb) hu
  have hbv : b ≤ v := by
    by_contra h
    have hvb : v < b := lt_of_not_ge h
    exact hnone v (lt_trans ham hmv) hvb hv
  exact ⟨x, isNormal_of_between hux hvx hua (le_trans hab.le hbv) huv,
    isNormal_of_between hux hvx (le_trans hua hab.le) hbv huv⟩

namespace CodexW49468

lemma pr_add (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    pr θ (x + y) = pr θ x + pr θ y := by
  simp [pr] <;> ring

lemma pr_sub (θ : ℝ) (x y : EuclideanSpace ℝ (Fin 2)) :
    pr θ (x - y) = pr θ x - pr θ y := by
  simp [pr] <;> ring

lemma pr_smul (θ t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    pr θ (t • x) = t * pr θ x := by
  simp [pr] <;> ring

lemma pr_zero (θ : ℝ) : pr θ (0 : EuclideanSpace ℝ (Fin 2)) = 0 := by
  simp [pr]

lemma eq_of_pr {a b : ℝ} (hab : a < b) (hba : b < a + π)
    {x y : EuclideanSpace ℝ (Fin 2)} (ha : pr a x = pr a y)
    (hb : pr b x = pr b y) : x = y := by
  have hs : Real.sin (b - a) ≠ 0 := ne_of_gt
    (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have he (θ : ℝ) : pr θ x = pr θ y := by
    apply mul_left_cancel₀ hs
    rw [pr_comb a b θ x, pr_comb a b θ y, ha, hb]
  ext i
  fin_cases i
  · simpa [pr] using he 0
  · simpa [pr] using he (π / 2)

lemma pr_strict {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hKi : (interior K).Nonempty) {θ : ℝ} {x y : EuclideanSpace ℝ (Fin 2)}
    (hx : IsNormal K θ x) (hy : IsNormal K (θ + π) y) : pr θ y < pr θ x := by
  by_contra hn
  have he : pr θ x = pr θ y :=
    le_antisymm (le_of_not_gt hn) (hx.2 y hy.1)
  apply not_isNormal_add_pi hKi hx
  refine ⟨hx.1, ?_⟩
  intro z hz
  simpa only [pr_add_pi, he] using hy.2 z hz

end CodexW49468

/-- Four corners whose normal arcs tile the circle as `[a, b]`, `[b, a + π]`, `[a + π, b + π]`,
`[b + π, a + 2π]` make `K` a parallelogram. -/
theorem isParallelepiped_of_corners {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    {a b : ℝ} (hab : a < b) (hba : b < a + π) {x₁ x₂ x₃ x₄ : EuclideanSpace ℝ (Fin 2)}
    (h1a : IsNormal K a x₁) (h1b : IsNormal K b x₁) (h2b : IsNormal K b x₂)
    (h2a : IsNormal K (a + π) x₂) (h3a : IsNormal K (a + π) x₃) (h3b : IsNormal K (b + π) x₃)
    (h4b : IsNormal K (b + π) x₄) (h4a : IsNormal K a x₄) : IsParallelepiped K := by
  have ha14 : pr a x₁ = pr a x₄ :=
    le_antisymm (h4a.2 x₁ h1a.1) (h1a.2 x₄ h4a.1)
  have ha23 : pr a x₂ = pr a x₃ := by
    have h := h3a.2 x₂ h2a.1
    have h' := h2a.2 x₃ h3a.1
    simp only [pr_add_pi] at h h'
    linarith
  have hb12 : pr b x₁ = pr b x₂ :=
    le_antisymm (h2b.2 x₁ h1b.1) (h1b.2 x₂ h2b.1)
  have hb34 : pr b x₃ = pr b x₄ := by
    have h := h4b.2 x₃ h3b.1
    have h' := h3b.2 x₄ h4b.1
    simp only [pr_add_pi] at h h'
    linarith
  have hA : 0 < pr a x₄ - pr a x₃ := by
    have h := CodexW49468.pr_strict hKi h4a h3a
    linarith
  have hB : 0 < pr b x₂ - pr b x₃ := by
    have h := CodexW49468.pr_strict hKi h2b h3b
    linarith
  have hcorner : x₁ = x₂ + x₄ - x₃ := by
    apply CodexW49468.eq_of_pr hab hba
    · simp only [CodexW49468.pr_add, CodexW49468.pr_sub]
      linarith
    · simp only [CodexW49468.pr_add, CodexW49468.pr_sub]
      linarith
  refine ⟨![x₄ - x₃, x₂ - x₃], x₃, ?_, ?_⟩
  · apply LinearIndependent.pair_iff.mpr
    intro s t hst
    have ha := congrArg (pr a) hst
    have hb := congrArg (pr b) hst
    simp only [CodexW49468.pr_add, CodexW49468.pr_smul,
      CodexW49468.pr_sub, CodexW49468.pr_zero, ha23, ← hb34] at ha hb
    constructor
    · have hh : s * (pr a x₄ - pr a x₃) = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hA)
    · have hh : t * (pr b x₂ - pr b x₃) = 0 := by linarith
      exact (mul_eq_zero.mp hh).resolve_right (ne_of_gt hB)
  · apply Set.Subset.antisymm
    · intro y hy
      have hay : pr a x₃ ≤ pr a y ∧ pr a y ≤ pr a x₄ := by
        have hlo := h3a.2 y hy
        simp only [pr_add_pi] at hlo
        exact ⟨by linarith, h4a.2 y hy⟩
      have hby : pr b x₃ ≤ pr b y ∧ pr b y ≤ pr b x₂ := by
        have hlo := h3b.2 y hy
        simp only [pr_add_pi] at hlo
        exact ⟨by linarith, h2b.2 y hy⟩
      let s : ℝ := (pr a y - pr a x₃) / (pr a x₄ - pr a x₃)
      let t : ℝ := (pr b y - pr b x₃) / (pr b x₂ - pr b x₃)
      have hs : s ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr hay.1) hA.le
        · exact (div_le_one hA).mpr (by linarith [hay.2])
      have ht : t ∈ Icc (0 : ℝ) 1 := by
        constructor
        · exact div_nonneg (sub_nonneg.mpr hby.1) hB.le
        · exact (div_le_one hB).mpr (by linarith [hby.2])
      have hsval : s * (pr a x₄ - pr a x₃) = pr a y - pr a x₃ :=
        div_mul_cancel₀ _ (ne_of_gt hA)
      have htval : t * (pr b x₂ - pr b x₃) = pr b y - pr b x₃ :=
        div_mul_cancel₀ _ (ne_of_gt hB)
      refine ⟨s • (x₄ - x₃) + t • (x₂ - x₃), ?_, ?_⟩
      · apply (mem_parallelepiped_iff _ _).mpr
        refine ⟨![s, t], ?_, ?_⟩
        · constructor
          · intro i
            fin_cases i
            · exact hs.1
            · exact ht.1
          · intro i
            fin_cases i
            · exact hs.2
            · exact ht.2
        · simp [Fin.sum_univ_two]
      · apply CodexW49468.eq_of_pr hab hba
        · simp only [CodexW49468.pr_add, CodexW49468.pr_sub,
            CodexW49468.pr_smul, ha23]
          linarith
        · simp only [CodexW49468.pr_add, CodexW49468.pr_sub,
            CodexW49468.pr_smul, ← hb34]
          linarith
    · rintro y ⟨z, hz, rfl⟩
      obtain ⟨t, ht, rfl⟩ := (mem_parallelepiped_iff _ _).mp hz
      have ht0 : t 0 ∈ Icc (0 : ℝ) 1 := ⟨ht.1 0, ht.2 0⟩
      have ht1 : t 1 ∈ Icc (0 : ℝ) 1 := ⟨ht.1 1, ht.2 1⟩
      have hp := hK.add_smul_sub_mem h3a.1 h4a.1 ht0
      have hq := hK.add_smul_sub_mem h2a.1 h1a.1 ht0
      have hr := hK.add_smul_sub_mem hp hq ht1
      have he :
          x₃ + t 0 • (x₄ - x₃) +
            t 1 • (x₂ + t 0 • (x₁ - x₂) - (x₃ + t 0 • (x₄ - x₃))) =
          t 0 • (x₄ - x₃) + t 1 • (x₂ - x₃) + x₃ := by
        rw [hcorner]
        module
      rw [he] at hr
      simpa [Fin.sum_univ_two] using hr

theorem isParallelepiped_of_noTriple {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : Convex ℝ K) (hKc : IsCompact K) (hKi : (interior K).Nonempty)
    (hno : ¬ ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π)) :
    IsParallelepiped K := by
  obtain ⟨a, b, hab, hba, ha, hb, hfirst, hsecond⟩ :=
    two_gaps_of_noTriple hKi hno
  have hback : ∀ θ : ℝ, IsGap K θ → IsGap K (θ - π) := by
    intro θ hθ
    have hp : IsGap K (θ + π) := isGap_add_pi_of_noTriple hKi hno hθ
    have heq : θ - π = (θ + π) + 2 * π * ((-1 : ℤ) : ℝ) := by
      norm_num
      ring
    rw [heq]
    exact (isGap_add_two_pi_mul (-1)).mpr hp
  have hthird : ∀ θ : ℝ, a + π < θ → θ < b + π → ¬ IsGap K θ := by
    intro θ hleft hright hgap
    exact hfirst (θ - π) (by linarith) (by linarith) (hback θ hgap)
  have hfourth : ∀ θ : ℝ, b + π < θ → θ < a + 2 * π → ¬ IsGap K θ := by
    intro θ hleft hright hgap
    exact hsecond (θ - π) (by linarith) (by linarith) (hback θ hgap)
  obtain ⟨x₁, h1a, h1b⟩ := corner_of_gaps hKi hab (by linarith) hfirst
  obtain ⟨x₂, h2b, h2a⟩ := corner_of_gaps hKi hba (by linarith) hsecond
  obtain ⟨x₃, h3a, h3b⟩ := corner_of_gaps hKi (by linarith : a + π < b + π)
    (by linarith) hthird
  obtain ⟨x₄, h4b, h4end⟩ := corner_of_gaps hKi
    (by linarith : b + π < a + 2 * π) (by linarith) hfourth
  have h4a : IsNormal K a x₄ := by
    apply (isNormal_add_two_pi_mul (θ := a) 1).mp
    simpa only [Int.cast_one, mul_one] using h4end
  exact isParallelepiped_of_corners hK hKc hKi hab hba
    h1a h1b h2b h2a h3a h3b h4b h4a

/-- **Levi (1955).** A planar convex body that is not a parallelogram is covered by three smaller
homothetic copies of itself. -/
theorem levi {K : Set (EuclideanSpace ℝ (Fin 2))} (hK : Convex ℝ K) (hKc : IsCompact K)
    (hKi : (interior K).Nonempty) (hP : ¬ IsParallelepiped K) : CoveredBy K 3 := by
  by_cases hno : ∃ u y v : ℝ, u < y ∧ y < v ∧ v - u < π ∧ IsGap K u ∧ IsGap K v ∧ IsGap K (y + π)
  · obtain ⟨u, y, v, huy, hyv, huv, hu, hv, hy⟩ := hno
    obtain ⟨d, hd⟩ := illuminates_of_triple hK hKc.isClosed hKi huy hyv huv hu hv hy
    exact coveredBy_of_illuminates hKc hK hKi d hd
  · exact absurd (isParallelepiped_of_noTriple hK hKc hKi hno) hP

end Illumination

theorem OMA.solution : OMA.R_wpc_illumination_conjecture_R1.H1 := by
  intro K hK hKc hKi hP
  exact Illumination.levi hK hKc hKi hP

