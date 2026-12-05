import OMAStatements.S_mo_427699

/-!
# Disproof of mo-427699: a non-reflexive Banach space with Frechet differentiable norm

We construct the real sequence space `c₀` of sequences tending to `0`, equipped
with the Minkowski gauge norm of `{x ∈ c₀ | ∑' n, φ(x n) ≤ 1}` where
`φ t = (max (|t| - 1 / 2) 0) ^ 2`. Since `x n → 0`, `F x = ∑' n, φ (x n)` is
locally a finite sum of `C^1` coordinate functions, so the gauge norm is Frechet
differentiable away from `0`, while `c₀` fails to be reflexive via the double-dual
functional `ℓ ↦ ∑' n, ℓ (eₙ)`.
-/

namespace OMA.Disproof_mo427699

open scoped Topology
open Filter

noncomputable section

private def φ (t : ℝ) : ℝ := (max (|t| - 1 / 2) 0) ^ 2

private def φ' (t : ℝ) : ℝ :=
  if t < -1 / 2 then 2 * (t + 1 / 2)
  else if t ≤ 1 / 2 then 0
  else 2 * (t - 1 / 2)

private lemma φ_nonneg (t : ℝ) : 0 ≤ φ t := sq_nonneg _

private lemma φ_neg (t : ℝ) : φ (-t) = φ t := by simp [φ, abs_neg]

private lemma φ_eq_zero_iff (t : ℝ) : φ t = 0 ↔ |t| ≤ 1 / 2 := by
  simp only [φ, sq_eq_zero_iff, max_eq_right_iff, sub_nonpos]

private lemma φ_pos {t : ℝ} (ht : 1 / 2 < |t|) : 0 < φ t :=
  sq_pos_of_pos (lt_max_of_lt_left (sub_pos.2 ht))

private lemma φ_ge_one {t : ℝ} (ht : 3 / 2 ≤ |t|) : 1 ≤ φ t := by
  have h1 : (1 : ℝ) ≤ max (|t| - 1 / 2) 0 := le_max_of_le_left (by linarith)
  have h2 : (1 : ℝ) ^ 2 ≤ (max (|t| - 1 / 2) 0) ^ 2 := by nlinarith
  simpa [φ] using h2

private lemma φ_mono_abs {a b : ℝ} (hab : |a| ≤ |b|) : φ a ≤ φ b := by
  have h1 : max (|a| - 1 / 2) 0 ≤ max (|b| - 1 / 2) 0 := max_le_max (by linarith) le_rfl
  have h2 : 0 ≤ max (|a| - 1 / 2) 0 := le_max_right _ _
  exact pow_le_pow_left₀ h2 h1 2

private lemma φ_convex (a b : ℝ) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    φ ((1 - s) * a + s * b) ≤ (1 - s) * φ a + s * φ b := by
  set u := max (|a| - 1 / 2) 0
  set v := max (|b| - 1 / 2) 0
  set w := max (|(1 - s) * a + s * b| - 1 / 2) 0
  have hu0 : 0 ≤ u := le_max_right _ _
  have hv0 : 0 ≤ v := le_max_right _ _
  have hw0 : 0 ≤ w := le_max_right _ _
  have hw_le : w ≤ (1 - s) * u + s * v := by
    refine max_le ?_ (by positivity)
    have htri : |(1 - s) * a + s * b| ≤ (1 - s) * |a| + s * |b| := by
      calc
        |(1 - s) * a + s * b| ≤ |(1 - s) * a| + |s * b| := abs_add_le _ _
        _ = (1 - s) * |a| + s * |b| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0]
    have hua : |a| - 1 / 2 ≤ u := le_max_left _ _
    have hvb : |b| - 1 / 2 ≤ v := le_max_left _ _
    nlinarith
  have hsq : w ^ 2 ≤ ((1 - s) * u + s * v) ^ 2 := pow_le_pow_left₀ hw0 hw_le 2
  have hquad : ((1 - s) * u + s * v) ^ 2 ≤ (1 - s) * u ^ 2 + s * v ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg hs0 (sub_nonneg.2 hs1)) (sq_nonneg (u - v))]
  exact hsq.trans hquad

private lemma φ_le_mul_deriv (t : ℝ) : φ t ≤ φ' t * t := by
  unfold φ φ'
  split_ifs with h1 h2
  · rw [abs_of_neg (by linarith), max_eq_left (by linarith)]
    nlinarith
  · have habs : |t| ≤ 1 / 2 := abs_le.2 ⟨by linarith, h2⟩
    rw [max_eq_right (by linarith)]
    norm_num
  · rw [abs_of_pos (by linarith), max_eq_left (by linarith)]
    nlinarith

private lemma hasDerivAt_φ (t : ℝ) : HasDerivAt φ (φ' t) t := by
  by_cases hgt : 1 / 2 < t
  · have hev : φ =ᶠ[𝓝 t] fun s => (s - 1 / 2) ^ 2 := by
      filter_upwards [Ioi_mem_nhds hgt] with s hs
      have hmem : 1 / 2 < s := hs
      rw [φ, abs_of_pos (by linarith), max_eq_left (by linarith)]
    have hd0 : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2)
        ((2 : ℕ) * (t - 1 / 2) ^ (2 - 1) * 1) t :=
      ((hasDerivAt_id t).sub_const (1 / 2 : ℝ)).pow 2
    have hd : HasDerivAt (fun s : ℝ => (s - 1 / 2) ^ 2) (2 * (t - 1 / 2)) t := by
      simpa using hd0
    have hφ' : φ' t = 2 * (t - 1 / 2) := by
      unfold φ'
      rw [if_neg (by linarith), if_neg (by linarith)]
    rw [hφ']
    exact hd.congr_of_eventuallyEq hev
  · by_cases hlt : t < -1 / 2
    · have hev : φ =ᶠ[𝓝 t] fun s => (s + 1 / 2) ^ 2 := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        have hmem : s < -1 / 2 := hs
        rw [φ, abs_of_neg (by linarith), max_eq_left (by linarith)]
        ring
      have hd0 : HasDerivAt (fun s : ℝ => (s + 1 / 2) ^ 2)
          ((2 : ℕ) * (t + 1 / 2) ^ (2 - 1) * 1) t :=
        ((hasDerivAt_id t).add_const (1 / 2 : ℝ)).pow 2
      have hd : HasDerivAt (fun s : ℝ => (s + 1 / 2) ^ 2) (2 * (t + 1 / 2)) t := by
        simpa using hd0
      have hφ' : φ' t = 2 * (t + 1 / 2) := by
        unfold φ'
        rw [if_pos hlt]
      rw [hφ']
      exact hd.congr_of_eventuallyEq hev
    · by_cases hmid : -1 / 2 < t ∧ t < 1 / 2
      · have hev : φ =ᶠ[𝓝 t] fun _ => (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds hmid.1 hmid.2] with s hs
          exact (φ_eq_zero_iff s).2 (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩)
        have hφ' : φ' t = 0 := by
          unfold φ'
          rw [if_neg (by linarith), if_pos (by linarith)]
        rw [hφ']
        exact (hasDerivAt_const t 0).congr_of_eventuallyEq hev
      · have hcases : t = 1 / 2 ∨ t = -1 / 2 := by
          by_cases h1 : t = 1 / 2
          · exact Or.inl h1
          · refine Or.inr ?_
            by_contra h2
            exact hmid ⟨lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm h2), lt_of_le_of_ne (not_lt.1 hgt) h1⟩
        rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
        intro ε hε
        refine Metric.eventually_nhds_iff.2 ⟨ε, hε, fun h hh => ?_⟩
        rw [dist_zero_right, Real.norm_eq_abs] at hh
        rcases hcases with rfl | rfl
        · have hφ0 : φ (1 / 2) = 0 := (φ_eq_zero_iff _).2 (by norm_num)
          have hφ'0 : φ' (1 / 2) = 0 := by unfold φ'; norm_num
          rw [hφ0, hφ'0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
            abs_of_nonneg (φ_nonneg _), Real.norm_eq_abs]
          have hle : φ (1 / 2 + h) ≤ |h| ^ 2 := by
            by_cases ha : |1 / 2 + h| ≤ 1 / 2
            · rw [(φ_eq_zero_iff _).2 ha]
              exact sq_nonneg _
            · have hb : |1 / 2 + h| - 1 / 2 ≤ |h| := by
                have := abs_add_le (1 / 2 : ℝ) h
                linarith [show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
              have hc : max (|1 / 2 + h| - 1 / 2) 0 ≤ |h| := max_le hb (abs_nonneg _)
              exact pow_le_pow_left₀ (le_max_right _ _) hc 2
          calc
            φ (1 / 2 + h) ≤ |h| ^ 2 := hle
            _ = |h| * |h| := sq _
            _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
        · have hφ0 : φ (-1 / 2) = 0 := (φ_eq_zero_iff _).2 (by norm_num)
          have hφ'0 : φ' (-1 / 2) = 0 := by unfold φ'; norm_num
          rw [hφ0, hφ'0, sub_zero, smul_zero, sub_zero, Real.norm_eq_abs,
            abs_of_nonneg (φ_nonneg _), Real.norm_eq_abs]
          have hle : φ (-1 / 2 + h) ≤ |h| ^ 2 := by
            by_cases ha : |-1 / 2 + h| ≤ 1 / 2
            · rw [(φ_eq_zero_iff _).2 ha]
              exact sq_nonneg _
            · have hb : |-1 / 2 + h| - 1 / 2 ≤ |h| := by
                have := abs_add_le (-1 / 2 : ℝ) h
                linarith [show |(-1 / 2 : ℝ)| = 1 / 2 by norm_num]
              have hc : max (|-1 / 2 + h| - 1 / 2) 0 ≤ |h| := max_le hb (abs_nonneg _)
              exact pow_le_pow_left₀ (le_max_right _ _) hc 2
          calc
            φ (-1 / 2 + h) ≤ |h| ^ 2 := hle
            _ = |h| * |h| := sq _
            _ ≤ ε * |h| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)

private structure c0 : Type where
  toFun : ℕ → ℝ
  tendsto_zero : Tendsto toFun atTop (𝓝 0)

namespace c0

private lemma ext {x y : c0} (h : x.toFun = y.toFun) : x = y := by
  cases x
  cases y
  congr

instance : Zero c0 where
  zero := ⟨fun _ => 0, tendsto_const_nhds⟩

instance : Add c0 where
  add x y := ⟨fun k => x.toFun k + y.toFun k, by simpa using x.tendsto_zero.add y.tendsto_zero⟩

instance : Neg c0 where
  neg x := ⟨fun k => -x.toFun k, by simpa using x.tendsto_zero.neg⟩

instance : Sub c0 where
  sub x y := ⟨fun k => x.toFun k - y.toFun k, by simpa using x.tendsto_zero.sub y.tendsto_zero⟩

instance : SMul ℝ c0 where
  smul c x := ⟨fun k => c * x.toFun k, by simpa using tendsto_const_nhds.mul x.tendsto_zero⟩

@[simp] lemma zero_apply (n : ℕ) : (0 : c0).toFun n = 0 := rfl
@[simp] lemma add_apply (x y : c0) (n : ℕ) : (x + y).toFun n = x.toFun n + y.toFun n := rfl
@[simp] lemma neg_apply (x : c0) (n : ℕ) : (-x).toFun n = -x.toFun n := rfl
@[simp] lemma sub_apply (x y : c0) (n : ℕ) : (x - y).toFun n = x.toFun n - y.toFun n := rfl
@[simp] lemma smul_apply (c : ℝ) (x : c0) (n : ℕ) : (c • x).toFun n = c * x.toFun n := rfl

instance : AddCommGroup c0 where
  add_assoc a b c := by apply c0.ext; funext n; simp [add_assoc]
  zero_add a := by apply c0.ext; funext n; simp
  add_zero a := by apply c0.ext; funext n; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply c0.ext; funext n; simp
  add_comm a b := by apply c0.ext; funext n; simp [add_comm]
  sub_eq_add_neg a b := by apply c0.ext; funext n; simp [sub_eq_add_neg]

instance : Module ℝ c0 where
  one_smul x := by apply c0.ext; funext n; simp
  mul_smul a b x := by apply c0.ext; funext n; simp [mul_assoc]
  smul_zero a := by apply c0.ext; funext n; simp
  smul_add a x y := by apply c0.ext; funext n; simp [mul_add]
  add_smul a b x := by apply c0.ext; funext n; simp [add_mul]
  zero_smul x := by apply c0.ext; funext n; simp

private lemma exists_tail_le (x : c0) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |x.toFun n| ≤ ε := by
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 x.tendsto_zero ε hε
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn
  rw [Real.dist_eq, sub_zero] at h
  exact h.le

private lemma exists_bdd (x : c0) : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, |x.toFun n| ≤ B := by
  obtain ⟨N, hN⟩ := x.exists_tail_le one_pos
  refine ⟨1 + ∑ n ∈ Finset.range N, |x.toFun n|, by positivity, fun n => ?_⟩
  by_cases hn : n < N
  · have hmem : |x.toFun n| ≤ ∑ k ∈ Finset.range N, |x.toFun k| :=
      Finset.single_le_sum (f := fun k => |x.toFun k|) (fun _ _ => abs_nonneg _)
        (Finset.mem_range.2 hn)
    linarith
  · exact (hN n (Nat.le_of_not_lt hn)).trans (by linarith [Finset.sum_nonneg (s := Finset.range N) (fun k _ => abs_nonneg (x.toFun k))])

private def F (x : c0) : ℝ := ∑' n : ℕ, φ (x.toFun n)

private lemma F_eq_sum_range {x : c0} {N : ℕ} (hN : ∀ n ≥ N, |x.toFun n| ≤ 1 / 2) :
    F x = ∑ n ∈ Finset.range N, φ (x.toFun n) :=
  tsum_eq_sum fun n hn => (φ_eq_zero_iff _).2 (hN n (Nat.le_of_not_lt (Finset.mem_range.not.1 hn)))

private lemma summable_φ (x : c0) : Summable (fun n : ℕ => φ (x.toFun n)) := by
  obtain ⟨N, hN⟩ := x.exists_tail_le (by norm_num : (0 : ℝ) < 1 / 2)
  exact summable_of_ne_finset_zero (s := Finset.range N) fun n hn =>
    (φ_eq_zero_iff _).2 (hN n (Nat.le_of_not_lt (Finset.mem_range.not.1 hn)))

private lemma F_nonneg (x : c0) : 0 ≤ F x :=
  tsum_nonneg fun _ => φ_nonneg _

private lemma φ_le_F (x : c0) (n : ℕ) : φ (x.toFun n) ≤ F x :=
  (summable_φ x).le_tsum n fun _ _ => φ_nonneg _

private lemma F_neg (x : c0) : F (-x) = F x :=
  tsum_congr fun n => by simp [φ_neg]

private lemma F_convex (x y : c0) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    F ((1 - s) • x + s • y) ≤ (1 - s) * F x + s * F y := by
  obtain ⟨Nx, hNx⟩ := x.exists_tail_le (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨Ny, hNy⟩ := y.exists_tail_le (by norm_num : (0 : ℝ) < 1 / 2)
  let N := max Nx Ny
  have hNx' : ∀ n ≥ N, |x.toFun n| ≤ 1 / 2 := fun n hn => hNx n ((le_max_left _ _).trans hn)
  have hNy' : ∀ n ≥ N, |y.toFun n| ≤ 1 / 2 := fun n hn => hNy n ((le_max_right _ _).trans hn)
  have hNxy : ∀ n ≥ N, |((1 - s) • x + s • y).toFun n| ≤ 1 / 2 := fun n hn => by
    simp only [add_apply, smul_apply]
    calc
      |(1 - s) * x.toFun n + s * y.toFun n| ≤ |(1 - s) * x.toFun n| + |s * y.toFun n| :=
        abs_add_le _ _
      _ = (1 - s) * |x.toFun n| + s * |y.toFun n| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs1), abs_of_nonneg hs0]
      _ ≤ (1 - s) * (1 / 2) + s * (1 / 2) := by
        gcongr
        · exact hNx' n hn
        · exact hNy' n hn
      _ = 1 / 2 := by ring
  rw [F_eq_sum_range hNxy, F_eq_sum_range hNx', F_eq_sum_range hNy', Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun n _ => ?_
  simpa using φ_convex (x.toFun n) (y.toFun n) hs0 hs1

private lemma F_antitone_smul (x : c0) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) :
    F (r₂⁻¹ • x) ≤ F (r₁⁻¹ • x) := by
  have hr₂ : 0 < r₂ := lt_of_lt_of_le hr₁ hr
  refine (summable_φ (r₂⁻¹ • x)).tsum_le_tsum (fun n => ?_) (summable_φ (r₁⁻¹ • x))
  apply φ_mono_abs
  simp only [smul_apply, abs_mul, abs_inv, abs_of_pos hr₁, abs_of_pos hr₂]
  exact mul_le_mul_of_nonneg_right (inv_anti₀ hr₁ hr) (abs_nonneg _)

private def gaugeSet (x : c0) : Set ℝ := { r : ℝ | 0 < r ∧ F (r⁻¹ • x) ≤ 1 }

open Classical in
instance : Norm c0 where
  norm x := if x = 0 then 0 else sInf (gaugeSet x)

private lemma norm_def_ne_zero {x : c0} (hx : x ≠ 0) : ‖x‖ = sInf (gaugeSet x) := by
  classical
  change (if x = 0 then (0 : ℝ) else sInf (gaugeSet x)) = sInf (gaugeSet x)
  exact if_neg hx

private lemma gaugeSet_nonempty (x : c0) : (gaugeSet x).Nonempty := by
  obtain ⟨B, hB, hBx⟩ := x.exists_bdd
  refine ⟨2 * B, by positivity, ?_⟩
  have hle : ∀ n ≥ 0, |((2 * B)⁻¹ • x).toFun n| ≤ 1 / 2 := fun n _ => by
    simp only [smul_apply, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * B)]
    rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [hBx n]
  rw [F_eq_sum_range hle]
  simp

private lemma gaugeSet_lower {x : c0} {k : ℕ} (_hk : x.toFun k ≠ 0) {r : ℝ} (hr : r ∈ gaugeSet x) :
    (2 / 3) * |x.toFun k| ≤ r := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < r := hr.1
  have habs : 3 / 2 < |(r⁻¹ • x).toFun k| := by
    simp only [smul_apply, inv_mul_eq_div]
    rw [abs_div, abs_of_pos hpos, lt_div_iff₀ hpos]
    linarith
  have hgt : 1 < φ ((r⁻¹ • x).toFun k) := by
    have hlt1 : (1 : ℝ) < |(r⁻¹ • x).toFun k| - 1 / 2 := by linarith
    have hmax : (1 : ℝ) < max (|(r⁻¹ • x).toFun k| - 1 / 2) 0 := lt_max_of_lt_left hlt1
    have hsq : (1 : ℝ) ^ 2 < (max (|(r⁻¹ • x).toFun k| - 1 / 2) 0) ^ 2 := by nlinarith
    simpa [φ] using hsq
  exact absurd ((φ_le_F (r⁻¹ • x) k).trans hr.2) (not_le.2 hgt)

private lemma norm_pos_of_ne_zero {x : c0} (hx : x ≠ 0) : 0 < ‖x‖ := by
  have hk : ∃ k : ℕ, x.toFun k ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (c0.ext (funext h))
  obtain ⟨k, hk⟩ := hk
  have hbdd : ∀ r ∈ gaugeSet x, (2 / 3) * |x.toFun k| ≤ r := fun _ hr => gaugeSet_lower hk hr
  have hle : (2 / 3) * |x.toFun k| ≤ ‖x‖ := by
    rw [norm_def_ne_zero hx]
    exact le_csInf (gaugeSet_nonempty x) hbdd
  have hpos : 0 < (2 / 3) * |x.toFun k| := mul_pos (by norm_num) (abs_pos.2 hk)
  exact lt_of_lt_of_le hpos hle

private lemma F_norm_inv_smul_eq_one {x : c0} (hx : x ≠ 0) : F (‖x‖⁻¹ • x) = 1 := by
  have hnx : 0 < ‖x‖ := norm_pos_of_ne_zero hx
  obtain ⟨N, hN⟩ := x.exists_tail_le (by positivity : 0 < (1 / 4) * ‖x‖)
  let g : ℝ → ℝ := fun r => ∑ n ∈ Finset.range N, φ (r⁻¹ * x.toFun n)
  have hg_eq : ∀ r : ℝ, (1 / 2) * ‖x‖ ≤ r → F (r⁻¹ • x) = g r := fun r hr => by
    refine F_eq_sum_range fun n hn => ?_
    have hrpos : 0 < r := lt_of_lt_of_le (by positivity) hr
    simp only [smul_apply, abs_mul, abs_inv, abs_of_pos hrpos]
    rw [inv_mul_eq_div, div_le_iff₀ hrpos]
    linarith [hN n hn]
  have hg_cont : ContinuousAt g ‖x‖ := by
    change ContinuousAt (fun r => ∑ n ∈ Finset.range N, φ (r⁻¹ * x.toFun n)) ‖x‖
    induction Finset.range N using Finset.induction with
    | empty => simpa using continuousAt_const
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_cont : ContinuousAt (fun r : ℝ => φ (r⁻¹ * x.toFun a)) ‖x‖ :=
        (hasDerivAt_φ _).continuousAt.comp ((continuousAt_inv₀ hnx.ne').mul continuousAt_const)
      exact ha_cont.add ih
  have hgx : F (‖x‖⁻¹ • x) = g ‖x‖ := hg_eq ‖x‖ (by linarith)
  refine le_antisymm ?_ ?_
  · by_contra hgt
    push Not at hgt
    rw [hgx] at hgt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 hg_cont ((g ‖x‖ - 1) / 2) (by linarith)
    set r₁ : ℝ := ‖x‖ + δ / 2 with hr₁_def
    have hr₁_ge : (1 / 2) * ‖x‖ ≤ r₁ := by linarith [hr₁_def]
    have hr₁_dist : dist r₁ ‖x‖ < δ := by
      rw [Real.dist_eq, abs_of_pos (by linarith [hr₁_def])]
      linarith [hr₁_def]
    have hg_r₁ : 1 < F (r₁⁻¹ • x) := by
      rw [hg_eq r₁ hr₁_ge]
      have hd := hδ_lt hr₁_dist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.1 hd).1]
    have hlb : ∀ r ∈ gaugeSet x, r₁ ≤ r := fun r hr => by
      by_contra hr_lt
      push Not at hr_lt
      have hle : F (r₁⁻¹ • x) ≤ F (r⁻¹ • x) := F_antitone_smul x hr.1 hr_lt.le
      linarith [hr.2]
    have hle_inf : r₁ ≤ ‖x‖ := by
      rw [norm_def_ne_zero hx]
      exact le_csInf (gaugeSet_nonempty x) hlb
    linarith [hr₁_def]
  · by_contra hlt
    push Not at hlt
    rw [hgx] at hlt
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.1 hg_cont ((1 - g ‖x‖) / 2) (by linarith)
    set η : ℝ := min (δ / 2) (‖x‖ / 4)
    have hη_pos : 0 < η := lt_min (by positivity) (by positivity)
    set r₁ : ℝ := ‖x‖ - η with hr₁_def
    have hr₁_ge : (1 / 2) * ‖x‖ ≤ r₁ := by
      have : η ≤ ‖x‖ / 4 := min_le_right _ _
      linarith [hr₁_def]
    have hr₁_pos : 0 < r₁ := by linarith [hr₁_def]
    have hr₁_dist : dist r₁ ‖x‖ < δ := by
      rw [Real.dist_eq, abs_of_neg (by linarith [hr₁_def])]
      have : η ≤ δ / 2 := min_le_left _ _
      linarith [hr₁_def]
    have hg_r₁ : F (r₁⁻¹ • x) ≤ 1 := by
      rw [hg_eq r₁ hr₁_ge]
      have hd := hδ_lt hr₁_dist
      rw [Real.dist_eq] at hd
      linarith [(abs_lt.1 hd).2]
    have hmem : r₁ ∈ gaugeSet x := ⟨hr₁_pos, hg_r₁⟩
    have hle_inf : ‖x‖ ≤ r₁ := by
      rw [norm_def_ne_zero hx]
      exact csInf_le ⟨0, fun _ hr => hr.1.le⟩ hmem
    linarith

private lemma norm_zero' : ‖(0 : c0)‖ = 0 := by
  classical
  change (if (0 : c0) = 0 then (0 : ℝ) else sInf (gaugeSet 0)) = 0
  exact if_pos rfl

private lemma norm_nonneg' (x : c0) : 0 ≤ ‖x‖ := by
  by_cases hx : x = 0
  · simp [hx, norm_zero']
  · exact (norm_pos_of_ne_zero hx).le

private lemma norm_eq_zero_iff' (x : c0) : ‖x‖ = 0 ↔ x = 0 := by
  constructor
  · intro h
    by_contra hx
    exact (norm_pos_of_ne_zero hx).ne' h
  · intro h
    subst h
    exact norm_zero'

private lemma norm_smul' (c : ℝ) (x : c0) : ‖c • x‖ = |c| * ‖x‖ := by
  by_cases hc : c = 0
  · subst hc
    simp [norm_zero']
  by_cases hx : x = 0
  · subst hx
    simp [norm_zero']
  have hcx : c • x ≠ 0 := fun h => by
    have h0 : c⁻¹ • (c • x) = 0 := by rw [h, smul_zero]
    rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h0
    exact hx h0
  have hset : gaugeSet (c • x) = (fun r => |c| * r) '' gaugeSet x := by
    ext r
    simp only [gaugeSet, Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro ⟨hr, hF⟩
      refine ⟨r / |c|, ⟨div_pos hr (abs_pos.2 hc), ?_⟩, mul_div_cancel₀ r (abs_ne_zero.2 hc)⟩
      rcases abs_choice c with hc_eq | hc_eq
      · have heq' : (r / |c|)⁻¹ • x = r⁻¹ • (c • x) := by
          apply c0.ext; funext n; simp only [smul_apply]; rw [hc_eq, inv_eq_one_div, inv_eq_one_div]
          field_simp [hc, hr.ne']
        rwa [heq']
      · have heq' : (r / |c|)⁻¹ • x = -(r⁻¹ • (c • x)) := by
          apply c0.ext; funext n; simp only [smul_apply, neg_apply]; rw [hc_eq, inv_eq_one_div, inv_eq_one_div]
          field_simp [hc, hr.ne']
        rwa [heq', F_neg]
    · rintro ⟨s, ⟨hs, hF⟩, rfl⟩
      refine ⟨mul_pos (abs_pos.2 hc) hs, ?_⟩
      rcases abs_choice c with hc_eq | hc_eq
      · have heq : (|c| * s)⁻¹ • (c • x) = s⁻¹ • x := by
          apply c0.ext; funext n; simp only [smul_apply]; rw [hc_eq, inv_eq_one_div, inv_eq_one_div]
          field_simp [hc, hs.ne']
        rwa [heq]
      · have heq : (|c| * s)⁻¹ • (c • x) = -(s⁻¹ • x) := by
          apply c0.ext; funext n; simp only [smul_apply, neg_apply]; rw [hc_eq, inv_eq_one_div, inv_eq_one_div]
          field_simp [hc, hs.ne']
        rwa [heq, F_neg]
  rw [norm_def_ne_zero hcx, norm_def_ne_zero hx, hset]
  have hmul : sInf ((fun r => |c| * r) '' gaugeSet x) = |c| * sInf (gaugeSet x) := by
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' (abs_pos.2 hc)]
      refine le_csInf (gaugeSet_nonempty x) fun s hs => ?_
      rw [div_le_iff₀' (abs_pos.2 hc)]
      exact csInf_le ⟨0, fun _ hr => by obtain ⟨t, ht, rfl⟩ := hr; exact mul_nonneg (abs_nonneg _) ht.1.le⟩
        ⟨s, hs, rfl⟩
    · refine le_csInf ((gaugeSet_nonempty x).image _) ?_
      rintro _ ⟨s, hs, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le ⟨0, fun _ hr => hr.1.le⟩ hs) (abs_nonneg _)
  exact hmul

private lemma norm_add_le' (x y : c0) : ‖x + y‖ ≤ ‖x‖ + ‖y‖ := by
  by_cases hx : x = 0
  · subst hx; simp [norm_zero']
  by_cases hy : y = 0
  · subst hy; simp [norm_zero']
  by_cases hxy : x + y = 0
  · rw [hxy, norm_zero']
    linarith [norm_nonneg' x, norm_nonneg' y]
  have hnx : 0 < ‖x‖ := norm_pos_of_ne_zero hx
  have hny : 0 < ‖y‖ := norm_pos_of_ne_zero hy
  let s : ℝ := ‖y‖ / (‖x‖ + ‖y‖)
  have hs0 : 0 ≤ s := by positivity
  have hs1 : s ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have hcomb : (‖x‖ + ‖y‖)⁻¹ • (x + y) = (1 - s) • (‖x‖⁻¹ • x) + s • (‖y‖⁻¹ • y) := by
    apply c0.ext; funext n
    simp only [add_apply, smul_apply]
    have hsum_pos : ‖x‖ + ‖y‖ ≠ 0 := by linarith
    dsimp [s]
    rw [inv_eq_one_div, inv_eq_one_div, inv_eq_one_div]
    field_simp [hnx.ne', hny.ne', hsum_pos]
    ring
  have hF : F ((‖x‖ + ‖y‖)⁻¹ • (x + y)) ≤ 1 := by
    rw [hcomb]
    calc
      F ((1 - s) • (‖x‖⁻¹ • x) + s • (‖y‖⁻¹ • y))
          ≤ (1 - s) * F (‖x‖⁻¹ • x) + s * F (‖y‖⁻¹ • y) := F_convex _ _ hs0 hs1
      _ = (1 - s) * 1 + s * 1 := by
          rw [F_norm_inv_smul_eq_one hx, F_norm_inv_smul_eq_one hy]
      _ = 1 := by ring
  have hmem : ‖x‖ + ‖y‖ ∈ gaugeSet (x + y) := ⟨by linarith, hF⟩
  rw [norm_def_ne_zero hxy]
  exact csInf_le ⟨0, fun _ hr => hr.1.le⟩ hmem

private lemma normCore : NormedSpace.Core ℝ c0 where
  norm_nonneg := norm_nonneg'
  norm_eq_zero_iff := norm_eq_zero_iff'
  norm_smul := norm_smul'
  norm_triangle := norm_add_le'

instance : NormedAddCommGroup c0 := NormedAddCommGroup.ofCore normCore

instance : NormedSpace ℝ c0 where
  norm_smul_le c x := (normCore.norm_smul c x).le

private lemma abs_apply_le_norm (x : c0) (n : ℕ) : |x.toFun n| ≤ (3 / 2) * ‖x‖ := by
  by_cases hx : x = 0
  · subst hx; simp
  have hnx : 0 < ‖x‖ := norm_pos_of_ne_zero hx
  have hF : F (‖x‖⁻¹ • x) = 1 := F_norm_inv_smul_eq_one hx
  have hφ : φ ((‖x‖⁻¹ • x).toFun n) ≤ 1 := (φ_le_F _ n).trans hF.le
  have habs : |(‖x‖⁻¹ • x).toFun n| ≤ 3 / 2 := by
    by_contra hlt
    push Not at hlt
    have h1 : (1 : ℝ) < max (|(‖x‖⁻¹ • x).toFun n| - 1 / 2) 0 :=
      lt_max_of_lt_left (by linarith)
    have h2 : (1 : ℝ) < φ ((‖x‖⁻¹ • x).toFun n) := by
      have : (1 : ℝ) ^ 2 < (max (|(‖x‖⁻¹ • x).toFun n| - 1 / 2) 0) ^ 2 := by nlinarith
      simpa [φ] using this
    linarith
  simp only [smul_apply, abs_mul, abs_inv, abs_of_pos hnx] at habs
  rwa [inv_mul_eq_div, div_le_iff₀ hnx] at habs

private lemma norm_le_of_forall_abs_le {x : c0} {M : ℝ} (hM : 0 ≤ M) (hx : ∀ n : ℕ, |x.toFun n| ≤ M) :
    ‖x‖ ≤ 2 * M := by
  by_cases hx0 : x = 0
  · subst hx0; rw [norm_zero]; linarith
  have hM_pos : 0 < M := by
    by_contra hle
    have h0 : M = 0 := le_antisymm (not_lt.1 hle) hM
    subst h0
    exact hx0 (c0.ext (funext fun n => abs_nonpos_iff.1 (hx n)))
  have hmem : 2 * M ∈ gaugeSet x := by
    refine ⟨by positivity, ?_⟩
    have hle : ∀ n ≥ 0, |((2 * M)⁻¹ • x).toFun n| ≤ 1 / 2 := fun n _ => by
      simp only [smul_apply, abs_mul, abs_inv, abs_of_pos (by positivity : 0 < 2 * M)]
      rw [inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [hx n]
    rw [F_eq_sum_range hle]
    simp
  rw [norm_def_ne_zero hx0]
  exact csInf_le ⟨0, fun _ hr => hr.1.le⟩ hmem

instance : CompleteSpace c0 := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu => ?_
  have hcoord : ∀ k : ℕ, CauchySeq (fun n : ℕ => (u n).toFun k) := fun k => by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu (2 * ε / 3) (by positivity)
    refine ⟨N, fun m hm n hn => ?_⟩
    have hd := hN m hm n hn
    rw [dist_eq_norm] at hd
    rw [Real.dist_eq]
    have hle : |(u m).toFun k - (u n).toFun k| ≤ (3 / 2) * ‖u m - u n‖ := by
      simpa [sub_apply] using abs_apply_le_norm (u m - u n) k
    linarith
  choose v hv using fun k => cauchySeq_tendsto_of_complete (hcoord k)
  have hunif : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ∀ k : ℕ, |(u n).toFun k - v k| ≤ ε := by
    intro ε hε
    rw [Metric.cauchySeq_iff] at hu
    obtain ⟨N, hN⟩ := hu (ε / 3) (by positivity)
    refine ⟨N, fun n hn k => ?_⟩
    have h_cau : ∀ m ≥ N, |(u n).toFun k - (u m).toFun k| ≤ ε / 2 := fun m hm => by
      have hd := hN n hn m hm
      rw [dist_eq_norm] at hd
      have hle : |(u n).toFun k - (u m).toFun k| ≤ (3 / 2) * ‖u n - u m‖ := by
        simpa [sub_apply] using abs_apply_le_norm (u n - u m) k
      linarith
    have h_lim : Tendsto (fun m : ℕ => |(u n).toFun k - (u m).toFun k|) atTop
        (𝓝 |(u n).toFun k - v k|) :=
      (tendsto_const_nhds.sub (hv k)).abs
    have h_le : |(u n).toFun k - v k| ≤ ε / 2 :=
      le_of_tendsto h_lim (eventually_atTop.2 ⟨N, h_cau⟩)
    linarith
  have hv_zero : Tendsto v atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hunif (ε / 3) (by positivity)
    obtain ⟨K, hK⟩ := (u N).exists_tail_le (by positivity : 0 < ε / 3)
    refine ⟨K, fun k hk => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 : |v k| ≤ |(u N).toFun k - v k| + |(u N).toFun k| := by
      have htri := abs_add_le (v k - (u N).toFun k) ((u N).toFun k)
      rw [sub_add_cancel, abs_sub_comm] at htri
      exact htri
    linarith [hN N le_rfl k, hK k hk]
  refine ⟨⟨v, hv_zero⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := hunif (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hle := norm_le_of_forall_abs_le (x := u n - ⟨v, hv_zero⟩) (M := ε / 4) (by positivity)
    (fun k => by simpa [sub_apply] using hN n hn k)
  linarith

private def coord (k : ℕ) : c0 →L[ℝ] ℝ where
  toFun x := x.toFun k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := by
    refine continuous_of_linear_of_bound (𝕜 := ℝ) (fun _ _ => rfl) (fun _ _ => rfl)
      (C := 3 / 2) fun x => ?_
    simpa [Real.norm_eq_abs] using abs_apply_le_norm x k

private lemma norm_differentiableAt {x₀ : c0} (hx₀ : x₀ ≠ 0) :
    DifferentiableAt ℝ (Norm.norm : c0 → ℝ) x₀ := by
  let r₀ : ℝ := ‖x₀‖
  have hr₀ : 0 < r₀ := norm_pos_of_ne_zero hx₀
  let u₀ : c0 := r₀⁻¹ • x₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    rw [norm_smul', abs_of_pos (inv_pos.2 hr₀), inv_mul_cancel₀ hr₀.ne']
  have hFu₀ : F u₀ = 1 := F_norm_inv_smul_eq_one hx₀
  obtain ⟨N, hN⟩ := u₀.exists_tail_le (by norm_num : (0 : ℝ) < 1 / 4)
  let F_N : c0 → ℝ := fun u => ∑ n ∈ Finset.range N, φ (u.toFun n)
  let DF₀ : c0 →L[ℝ] ℝ := ∑ n ∈ Finset.range N, φ' (u₀.toFun n) • coord n
  have hF_N_deriv : HasFDerivAt F_N DF₀ u₀ := by
    change HasFDerivAt (fun u => ∑ n ∈ Finset.range N, φ (coord n u))
      (∑ n ∈ Finset.range N, φ' (u₀.toFun n) • coord n) u₀
    induction Finset.range N using Finset.induction with
    | empty => simpa using hasFDerivAt_const (0 : ℝ) u₀
    | insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact ((hasDerivAt_φ (coord a u₀)).comp_hasFDerivAt u₀ (coord a).hasFDerivAt).add ih
  have hDF₀_pos : 1 ≤ DF₀ u₀ := by
    have hsum_eq : DF₀ u₀ = ∑ n ∈ Finset.range N, φ' (u₀.toFun n) * u₀.toFun n := by
      simp [DF₀, coord]
    have hF_N_eq : F_N u₀ = 1 := by
      change ∑ n ∈ Finset.range N, φ (u₀.toFun n) = 1
      rw [← F_eq_sum_range fun n hn => (hN n hn).trans (by norm_num), hFu₀]
    rw [hsum_eq, ← hF_N_eq]
    exact Finset.sum_le_sum fun n _ => φ_le_mul_deriv (u₀.toFun n)
  have hD_pos : 0 < DF₀ u₀ := by linarith
  let L : c0 →L[ℝ] ℝ := (DF₀ u₀)⁻¹ • DF₀
  refine ⟨L, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hF_N_o⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasFDerivAt_iff_isLittleO_nhds_zero.1 hF_N_deriv)
      (by positivity : 0 < ε * DF₀ u₀ / 6))
  let δ : ℝ := min (r₀ / 2) (min (r₀ * δ₁ / 4) (r₀ / 24))
  have hδ : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  refine Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun h hh => ?_⟩
  rw [dist_zero_right] at hh
  have hh1 : ‖h‖ < r₀ / 2 := lt_of_lt_of_le hh (min_le_left _ _)
  have hh2 : ‖h‖ < r₀ * δ₁ / 4 := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_left _ _))
  have hh3 : ‖h‖ < r₀ / 24 := lt_of_lt_of_le hh ((min_le_right _ _).trans (min_le_right _ _))
  have hxh_ne : x₀ + h ≠ 0 := by
    intro h0
    have hnorm : ‖x₀‖ = ‖h‖ := by
      rw [eq_neg_of_add_eq_zero_left h0, norm_neg]
    linarith
  let r : ℝ := ‖x₀ + h‖
  have hr_gt : r₀ / 2 < r := by
    have htri : ‖x₀‖ ≤ ‖x₀ + h‖ + ‖-h‖ := by
      simpa using norm_add_le (x₀ + h) (-h)
    rw [norm_neg] at htri
    linarith
  have hr_pos : 0 < r := by linarith
  have hr_lt : r < 3 / 2 * r₀ := by
    have htri : ‖x₀ + h‖ ≤ ‖x₀‖ + ‖h‖ := norm_add_le x₀ h
    linarith
  have hr_diff : |r - r₀| ≤ ‖h‖ := by
    simpa [r, r₀] using abs_norm_sub_norm_le (x₀ + h) x₀
  let v : c0 := r⁻¹ • (h - (r - r₀) • u₀)
  have hv_eq : u₀ + v = r⁻¹ • (x₀ + h) := by
    apply c0.ext; funext n
    simp only [add_apply, smul_apply, sub_apply, v, u₀]
    rw [inv_eq_one_div, inv_eq_one_div]
    field_simp [hr₀.ne', hr_pos.ne']
    ring
  have hv_norm : ‖v‖ ≤ (4 / r₀) * ‖h‖ := by
    have h1 : ‖h - (r - r₀) • u₀‖ ≤ ‖h‖ + ‖(r - r₀) • u₀‖ := norm_sub_le _ _
    have h2 : ‖(r - r₀) • u₀‖ = |r - r₀| := by
      rw [norm_smul', hu₀_norm, mul_one]
    have h3 : ‖v‖ = r⁻¹ * ‖h - (r - r₀) • u₀‖ := by
      rw [norm_smul', abs_of_pos (inv_pos.2 hr_pos)]
    have hr_inv : r⁻¹ < 2 / r₀ := by
      have h' : r⁻¹ < (r₀ / 2)⁻¹ := inv_lt_inv₀ hr_pos (by positivity) |>.mpr hr_gt
      rwa [inv_div] at h'
    calc
      ‖v‖ = r⁻¹ * ‖h - (r - r₀) • u₀‖ := h3
      _ ≤ (2 / r₀) * (2 * ‖h‖) :=
        mul_le_mul hr_inv.le (by linarith) (norm_nonneg _) (by positivity)
      _ = (4 / r₀) * ‖h‖ := by ring
  have hv_lt1 : ‖v‖ < δ₁ := by
    calc
      ‖v‖ ≤ (4 / r₀) * ‖h‖ := hv_norm
      _ < (4 / r₀) * (r₀ * δ₁ / 4) := by gcongr
      _ = δ₁ := by field_simp [hr₀.ne']
  have hv_lt2 : ‖v‖ < 1 / 6 := by
    calc
      ‖v‖ ≤ (4 / r₀) * ‖h‖ := hv_norm
      _ < (4 / r₀) * (r₀ / 24) := by gcongr
      _ = 1 / 6 := by field_simp [hr₀.ne']; norm_num
  have hF_v : F_N (u₀ + v) = 1 := by
    have htail : ∀ n ≥ N, |(u₀ + v).toFun n| ≤ 1 / 2 := fun n hn => by
      have hv_coord : |v.toFun n| < 1 / 4 := by
        have hle := abs_apply_le_norm v n
        linarith
      have htri : |(u₀ + v).toFun n| ≤ |u₀.toFun n| + |v.toFun n| := by
        simpa [add_apply] using abs_add_le (u₀.toFun n) (v.toFun n)
      linarith [hN n hn]
    change ∑ n ∈ Finset.range N, φ ((u₀ + v).toFun n) = 1
    rw [← F_eq_sum_range htail, hv_eq, F_norm_inv_smul_eq_one hxh_ne]
  have hF_N_u0 : F_N u₀ = 1 := by
    change ∑ n ∈ Finset.range N, φ (u₀.toFun n) = 1
    rw [← F_eq_sum_range fun n hn => (hN n hn).trans (by norm_num), hFu₀]
  have hDF₀_v : |DF₀ v| ≤ (ε * DF₀ u₀ / 6) * ‖v‖ := by
    have hv_dist : dist v 0 < δ₁ := by rwa [dist_zero_right]
    have hbound := hF_N_o hv_dist
    rw [hF_v, hF_N_u0, sub_self, zero_sub, norm_neg, Real.norm_eq_abs] at hbound
    exact hbound
  have hident : r - r₀ - L h = -(r / DF₀ u₀) * DF₀ v := by
    have hDFv : DF₀ v = r⁻¹ * (DF₀ h - (r - r₀) * DF₀ u₀) := by
      simp only [v, map_smul, map_sub, smul_eq_mul]
    have hL : L h = (DF₀ u₀)⁻¹ * DF₀ h := rfl
    have hrr : r * r⁻¹ = 1 := mul_inv_cancel₀ hr_pos.ne'
    have hDD : DF₀ u₀ * (DF₀ u₀)⁻¹ = 1 := mul_inv_cancel₀ hD_pos.ne'
    rw [hDFv, hL]
    calc
      r - r₀ - (DF₀ u₀)⁻¹ * DF₀ h
          = (r * r⁻¹) * ((DF₀ u₀ * (DF₀ u₀)⁻¹) * (r - r₀) - (DF₀ u₀)⁻¹ * DF₀ h) := by
              rw [hrr, hDD, one_mul, one_mul]
      _ = -(r / DF₀ u₀) * (r⁻¹ * (DF₀ h - (r - r₀) * DF₀ u₀)) := by
              rw [div_eq_mul_inv]; ring
  rw [Real.norm_eq_abs, hident, abs_mul, abs_neg, abs_of_pos (div_pos (by linarith) hD_pos)]
  calc
    (r / DF₀ u₀) * |DF₀ v| ≤ ((3 / 2 * r₀) / DF₀ u₀) * ((ε * DF₀ u₀ / 6) * ((4 / r₀) * ‖h‖)) := by
      gcongr
      exact hDF₀_v.trans (mul_le_mul_of_nonneg_left hv_norm (by positivity))
    _ = ε * ‖h‖ := by field_simp [hr₀.ne', hD_pos.ne']; ring

private def basisVec (n : ℕ) : c0 where
  toFun k := if k = n then 1 else 0
  tendsto_zero := tendsto_atTop_of_eventually_const (i₀ := n + 1) fun k hk => by
    simp [Nat.ne_of_gt hk]

private lemma basisVec_norm_le (n : ℕ) : ‖basisVec n‖ ≤ 2 := by
  have hle := norm_le_of_forall_abs_le (x := basisVec n) (M := 1) zero_le_one fun k => by
    dsimp [basisVec]
    split_ifs <;> norm_num
  linarith

private lemma sum_toFun_apply (s : Finset ℕ) (g : ℕ → c0) (k : ℕ) :
    (∑ n ∈ s, g n).toFun k = ∑ n ∈ s, (g n).toFun k := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma dual_abs_sum_le (ℓ : StrongDual ℝ c0) (N : ℕ) :
    ∑ n ∈ Finset.range N, |ℓ (basisVec n)| ≤ 2 * ‖ℓ‖ := by
  let s : ℕ → ℝ := fun n => if 0 ≤ ℓ (basisVec n) then 1 else -1
  let y : c0 := ∑ n ∈ Finset.range N, s n • basisVec n
  have hy_abs : ∀ k : ℕ, |y.toFun k| ≤ 1 := fun k => by
    have hyk : y.toFun k = ∑ n ∈ Finset.range N, s n * (basisVec n).toFun k := by
      rw [sum_toFun_apply]
      simp [smul_apply]
    rw [hyk]
    have hsum : ∑ n ∈ Finset.range N, s n * (basisVec n).toFun k =
        ∑ n ∈ Finset.range N, if n = k then s k else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      by_cases hnk : n = k
      · subst hnk; simp [basisVec]
      · simp [basisVec, Ne.symm hnk, hnk]
    rw [hsum, Finset.sum_ite_eq']
    split_ifs with hk
    · dsimp [s]; split_ifs <;> norm_num
    · norm_num
  have hy_norm : ‖y‖ ≤ 2 := by
    have := norm_le_of_forall_abs_le (x := y) (M := 1) zero_le_one hy_abs
    linarith
  have hℓy : ℓ y = ∑ n ∈ Finset.range N, |ℓ (basisVec n)| := by
    simp only [y, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp [s]
    split_ifs with h
    · rw [one_mul, abs_of_nonneg h]
    · rw [neg_one_mul, abs_of_neg (lt_of_not_ge h)]
  calc
    ∑ n ∈ Finset.range N, |ℓ (basisVec n)| = ℓ y := hℓy.symm
    _ ≤ ‖ℓ y‖ := le_abs_self _
    _ ≤ ‖ℓ‖ * ‖y‖ := ℓ.le_opNorm y
    _ ≤ ‖ℓ‖ * 2 := by gcongr
    _ = 2 * ‖ℓ‖ := mul_comm _ _

private lemma dual_summable (ℓ : StrongDual ℝ c0) :
    Summable (fun n : ℕ => ℓ (basisVec n)) :=
  (summable_of_sum_range_le (fun _ => abs_nonneg _) (dual_abs_sum_le ℓ)).of_abs

private def doubleDualWitness : StrongDual ℝ (StrongDual ℝ c0) where
  toFun ℓ := ∑' n : ℕ, ℓ (basisVec n)
  map_add' ℓ₁ ℓ₂ := by
    simpa using (dual_summable ℓ₁).tsum_add (dual_summable ℓ₂)
  map_smul' c ℓ := by
    simpa [smul_eq_mul] using (dual_summable ℓ).tsum_const_smul c
  cont := by
    refine continuous_of_linear_of_bound (𝕜 := ℝ)
      (fun ℓ₁ ℓ₂ => by simpa using (dual_summable ℓ₁).tsum_add (dual_summable ℓ₂))
      (fun c ℓ => by simpa [smul_eq_mul] using (dual_summable ℓ).tsum_const_smul c)
      (C := 2) fun ℓ => ?_
    have habs : Summable (fun n : ℕ => ‖ℓ (basisVec n)‖) := by
      simpa [Real.norm_eq_abs] using
        summable_of_sum_range_le (fun _ => abs_nonneg _) (dual_abs_sum_le ℓ)
    have h1 : ‖∑' n : ℕ, ℓ (basisVec n)‖ ≤ ∑' n : ℕ, ‖ℓ (basisVec n)‖ :=
      norm_tsum_le_tsum_norm habs
    have h2 : ∑' n : ℕ, ‖ℓ (basisVec n)‖ ≤ 2 * ‖ℓ‖ := by
      simpa [Real.norm_eq_abs] using habs.tsum_le_of_sum_range_le fun N => by
        simpa [Real.norm_eq_abs] using dual_abs_sum_le ℓ N
    exact h1.trans h2

private lemma not_surjective_doubleDual :
    ¬ Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ c0) := by
  intro hsurj
  obtain ⟨x, hx⟩ := hsurj doubleDualWitness
  have hx_one : ∀ k : ℕ, x.toFun k = 1 := fun k => by
    have hcoord := congr_arg (fun Φ : StrongDual ℝ (StrongDual ℝ c0) => Φ (coord k)) hx
    change coord k x = ∑' n : ℕ, coord k (basisVec n) at hcoord
    have htsum : ∑' n : ℕ, coord k (basisVec n) = 1 := by
      have heq : (fun n : ℕ => coord k (basisVec n)) = fun n => if n = k then 1 else 0 := by
        ext n
        dsimp [coord, basisVec]
        simp [eq_comm]
      rw [heq, tsum_ite_eq]
    exact hcoord.trans htsum
  obtain ⟨K, hK⟩ := x.exists_tail_le (by norm_num : (0 : ℝ) < 1 / 2)
  have h1 := hK K le_rfl
  rw [hx_one K] at h1
  norm_num at h1

end c0

end

end OMA.Disproof_mo427699

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_427699.main) := by
  intro h
  exact OMA.Disproof_mo427699.c0.not_surjective_doubleDual
    (h OMA.Disproof_mo427699.c0 fun _ hx => OMA.Disproof_mo427699.c0.norm_differentiableAt hx)
