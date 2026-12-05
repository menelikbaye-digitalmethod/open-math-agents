import OMAStatements.S_mo_266624

open Filter Set Real
open scoped Topology Nat Interval

namespace MO266624Proof

open OMA.S_mo_266624

private theorem fac_pos (n : ℕ) : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n

private theorem fac_one_le (n : ℕ) : (1 : ℝ) ≤ n ! := by exact_mod_cast Nat.factorial_pos n

/- Absolute convergence and termwise differentiation of the Bessel series. -/
private theorem norm_term (n k : ℕ) (x R : ℝ) (h : |x| ≤ R) :
    ‖term n x k‖ ≤ R^k / (k ! : ℝ) := by
  simp only [term, Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_mul,
    abs_of_pos (fac_pos _)]
  rw [← div_div]
  apply (div_le_self (by positivity) (fac_one_le _)).trans
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h _) (fac_pos _).le

private theorem summable_term (n : ℕ) (x : ℝ) : Summable (term n x) :=
  Summable.of_norm_bounded (Real.summable_pow_div_factorial |x|) (fun k => norm_term n k x |x| le_rfl)

private theorem term_zero (n : ℕ) (t : ℝ) : term n t 0 = 1 / (n ! : ℝ) := by
  simp [term]

private theorem core_zero (n : ℕ) : core n 0 = 1 / (n ! : ℝ) := by
  rw [core, (summable_term n 0).tsum_eq_zero_add]
  simp [term, pow_succ]

private theorem deriv_term (n k : ℕ) (x : ℝ) :
    HasDerivAt (fun t => term n t (k+1)) (-term (n+1) x k) x := by
  have h := (((hasDerivAt_id x).neg.pow (k + 1)).div_const
    (((k + 1)! : ℝ) * ((n + (k + 1))! : ℝ)))
  convert h using 1
  all_goals try rfl
  simp only [term, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.neg_apply, id_eq]
  rw [show n + (k + 1) = n + 1 + k by omega]
  have hk : 0 < (k : ℝ) + 1 := by positivity
  field_simp

private theorem deriv_core (n : ℕ) (x : ℝ) :
    HasDerivAt (core n) (-core (n+1) x) x := by
  let R := |x| + 1
  have hR : 0 < R := by dsimp [R]; positivity
  have hx : x ∈ Ioo (-R) R := by
    rw [mem_Ioo, ← abs_lt]
    dsimp [R]; linarith
  have hh := hasDerivAt_tsum_of_isPreconnected (Real.summable_pow_div_factorial R)
    (t := Ioo (-R) R) (y₀ := 0) isOpen_Ioo (convex_Ioo ..).isPreconnected
    (fun k t _ => deriv_term n k t)
    (fun k t ht => by
      rw [norm_neg]
      exact norm_term (n+1) k t R (abs_lt.mpr ht).le)
    (by simpa using hR) ((summable_nat_add_iff 1).mpr (summable_term n 0)) hx
  have hh' := hh.const_add (1 / (n ! : ℝ))
  rw [tsum_neg] at hh'
  have heq : core n = fun t => 1/(n ! : ℝ) + ∑' k, term n t (k+1) := by
    funext t
    rw [core, (summable_term n t).tsum_eq_zero_add, term_zero]
  rw [heq]
  exact hh'

private theorem continuous_core (n : ℕ) : Continuous (core n) :=
  continuous_iff_continuousAt.mpr fun x => (deriv_core n x).continuousAt

private theorem term_rec (n k : ℕ) (t : ℝ) :
    term n t k + t * (if k = 0 then 0 else term (n+2) t (k-1)) =
      ((n : ℝ) + 1) * term (n+1) t k := by
  cases k with
  | zero =>
    simp only [ite_true, mul_zero, add_zero, term_zero, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    have : 0 < (n : ℝ) + 1 := by positivity
    field_simp [ne_of_gt (fac_pos _)]
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    unfold term
    rw [show n + (k+1) = n+1+k by omega, show n+1+(k+1) = (n+1+k)+1 by omega,
        show n+2+k = (n+1+k)+1 by omega]
    simp only [pow_succ, Nat.factorial_succ (n := k), Nat.factorial_succ (n := n + 1 + k),
       Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk : 0 < (k : ℝ) + 1 := by positivity
    have hn : 0 < (n : ℝ) + 1 + k + 1 := by positivity
    field_simp [ne_of_gt (fac_pos _)]; ring

private theorem core_rec (n : ℕ) (t : ℝ) :
    core n t + t * core (n+2) t = ((n : ℝ) + 1) * core (n+1) t := by
  let a := fun k : ℕ => if k = 0 then (0 : ℝ) else term (n+2) t (k-1)
  have ha : Summable a := by
    apply (summable_nat_add_iff 1).mp
    simpa [a] using summable_term (n+2) t
  have ha' : ∑' k, a k = core (n+2) t := by
    rw [ha.tsum_eq_zero_add]
    simp [a, core]
  rw [← ha', core, ← tsum_mul_left, ← (summable_term n t).tsum_add (ha.mul_left t)]
  simp_rw [a, term_rec]
  rw [tsum_mul_left, core]

/- Alternating-series bounds start the order recurrence at large order for fixed t. -/
private theorem seed_bound (n : ℕ) (t : ℝ) (ht : 0 ≤ t) (hn : 2*t ≤ (n : ℝ)+1) :
    (1 / 2) / (n ! : ℝ) ≤ core n t ∧ core n t ≤ 1 / (n ! : ℝ) := by
  let f := fun k : ℕ => t^k / ((k ! : ℝ) * ((n+k)! : ℝ))
  have hf : Summable f := by
    simpa only [f, term, neg_neg] using (show Summable (fun k => term n (-t) k) from summable_term n (-t))
  have H : Antitone f := by
    apply antitone_nat_of_succ_le
    intro k
    have hrec : f (k+1) = f k * (t / (((k : ℝ)+1) * ((n : ℝ)+k+1))) := by
      simp only [f, pow_succ, ← Nat.add_assoc, Nat.factorial_succ, Nat.cast_mul,
        Nat.cast_add, Nat.cast_one]
      have h₁ : 0 < (k : ℝ)+1 := by positivity
      have h₂ : 0 < (n : ℝ)+k+1 := by positivity
      field_simp [ne_of_gt (fac_pos _)]
    rw [hrec]
    apply mul_le_of_le_one_right (by dsimp [f]; positivity)
    have hp : (1 : ℝ) ≤ k+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    have hq : (0 : ℝ) < n+k+1 := by positivity
    apply (div_le_one (mul_pos (by positivity) hq)).mpr
    calc
      t ≤ (n : ℝ)+k+1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      _ ≤ ((k : ℝ)+1) * ((n : ℝ)+k+1) := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hp hq.le
  have heq : core n t = ∑' k : ℕ, (-1 : ℝ)^k * f k := by
    unfold core
    congr 1
    funext k
    simp only [f, term, neg_eq_neg_one_mul t, mul_pow, mul_div_assoc]
  rw [heq]
  have hlow := H.alternating_series_le_tendsto hf.tendsto_alternating_series_tsum 1
  have hhigh := H.tendsto_le_alternating_series hf.tendsto_alternating_series_tsum 0
  constructor
  · apply le_trans _ hlow
    simp only [f, Nat.reduceMul, Finset.sum_range_succ, Finset.sum_range_zero, add_zero,
      pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul,
      Nat.factorial_succ (n := n), Nat.cast_mul, Nat.cast_add, neg_one_mul,
      zero_add]
    have hnp : 0 < (n : ℝ) + 1 := by positivity
    rw [← sub_eq_add_neg]
    apply (le_sub_comm.mp ?_)
    have hh : t / ((n : ℝ)+1) ≤ 1/2 := (div_le_iff₀ hnp).mpr (by linarith)
    rw [← div_div, ← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (fac_pos _).le
  · simpa [f] using hhigh

private noncomputable def rootRate (m t : ℝ) : ℝ := 2 / (m + sqrt (m^2 - 4*t))

private theorem rootRate_pos {m : ℝ} (t : ℝ) (hm : 0 < m) : 0 < rootRate m t :=
  div_pos (by norm_num) (add_pos_of_pos_of_nonneg hm (sqrt_nonneg _))

private theorem rootRate_le {m : ℝ} (t : ℝ) (hm : 0 < m) : rootRate m t ≤ 2/m := by
  unfold rootRate
  exact div_le_div_of_nonneg_left (by norm_num) hm (le_add_of_nonneg_right (sqrt_nonneg _))

private theorem rootRate_ge {m t : ℝ} (hm : 0 < m) (ht : 0 ≤ t) :
    1/m ≤ rootRate m t := by
  have hs : sqrt (m^2 - 4*t) ≤ m := (sqrt_le_iff.mpr ⟨hm.le, by linarith⟩)
  unfold rootRate
  have hh : 0 < m + sqrt (m^2 - 4*t) := add_pos_of_pos_of_nonneg hm (sqrt_nonneg _)
  rw [div_le_div_iff₀ hm hh]
  linarith

private theorem rootRate_inv {m t : ℝ} (hm : 0 < m) (ht : 4*t ≤ m^2) :
    (rootRate m t)⁻¹ = m - t * rootRate m t := by
  have hs := sq_sqrt (show 0 ≤ m^2-4*t by linarith)
  have h : m + sqrt (m^2-4*t) ≠ 0 :=
    (add_pos_of_pos_of_nonneg hm (sqrt_nonneg _)).ne'
  simp only [rootRate, inv_div]
  field_simp
  nlinarith

private theorem rootRate_antitone {m p t : ℝ} (hm : 0 < m) (hmp : m ≤ p) :
    rootRate p t ≤ rootRate m t := by
  unfold rootRate
  apply div_le_div_of_nonneg_left (by norm_num)
    (add_pos_of_pos_of_nonneg hm (sqrt_nonneg _))
  have hsq : m ^ 2 ≤ p ^ 2 := by gcongr
  exact add_le_add hmp (sqrt_le_sqrt (by linarith))

private theorem rootRate_gap {m p t : ℝ} (hm : 0 < m) (hmp : m ≤ p)
    (ht : 0 ≤ t) (hb : 16*t ≤ m^2) :
    rootRate m t - rootRate p t ≤ 8*(p-m)/m^2 := by
  have hp := hm.trans_le hmp
  have h₁ := rootRate_pos t hm
  have h₂ := rootRate_pos t hp
  have hs : m^2 ≤ p^2 := by gcongr
  have hi := rootRate_inv hm (show 4*t ≤ m^2 by linarith)
  have hj := rootRate_inv hp (show 4*t ≤ p^2 by linarith)
  have heq := congrArg (fun a : ℝ => a * (rootRate m t * rootRate p t))
    ((by linarith [hi,hj]) :
      (rootRate p t)⁻¹ - (rootRate m t)⁻¹ =
        (p-m) + t * (rootRate m t - rootRate p t))
  have heq' : rootRate m t - rootRate p t =
      ((p-m) + t * (rootRate m t - rootRate p t)) *
        (rootRate m t * rootRate p t) := by
    convert heq using 1
    have h₁' := h₁.ne'
    have h₂' := h₂.ne'
    field_simp
  have hprod : rootRate m t * rootRate p t ≤ 4/m^2 := by
    calc
      _ ≤ (2/m) * (2/m) := mul_le_mul (rootRate_le t hm)
        ((rootRate_antitone hm hmp).trans (rootRate_le t hm)) h₂.le (by positivity)
      _ = _ := by ring
  have hg := sub_nonneg.mpr (rootRate_antitone (t := t) hm hmp)
  have htprod : t * (rootRate m t * rootRate p t) ≤ 1/2 := by
    calc
      _ ≤ t * (4/m^2) := mul_le_mul_of_nonneg_left hprod ht
      _ ≤ 1/2 := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < m^2)]
        linarith
  have hh := mul_le_mul_of_nonneg_right htprod hg
  have hh' := mul_le_mul_of_nonneg_left hprod (sub_nonneg.mpr hmp)
  have hfin : rootRate m t - rootRate p t ≤ 2 * ((p-m) * (4/m^2)) := by
    linarith [show rootRate m t - rootRate p t =
      (p-m) * (rootRate m t * rootRate p t) +
        t * (rootRate m t * rootRate p t) * (rootRate m t - rootRate p t) by
          conv_lhs => rw [heq']
          ring]
  convert hfin using 1; ring

private noncomputable def q (n : ℕ) (t : ℝ) : ℝ := core (n+1) t / core n t

/- Descend in the order using qₙ = 1 / (n + 1 − t qₙ₊₁).
The smaller positive roots for orders n and n + 2 bound the ratio. -/
private theorem q_good (n : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 ≤ t)
    (hb : 16*t ≤ (n : ℝ)^2) :
    0 < core n t ∧ rootRate ((n : ℝ)+2) t ≤ q n t ∧ q n t ≤ rootRate n t := by
  let P (k : ℕ) := 0 < core k t ∧ rootRate ((k : ℝ)+2) t ≤ q k t ∧ q k t ≤ rootRate k t
  obtain ⟨b, hbt⟩ := exists_nat_ge (2*t)
  let B := max n b
  have hnB : n ≤ B := le_max_left _ _
  have htB : 2*t ≤ (B : ℝ) := hbt.trans (by exact_mod_cast le_max_right n b)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have big (k : ℕ) (hk : n ≤ k) : 0 < (k : ℝ) ∧ 16*t ≤ (k : ℝ)^2 := by
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨hn'.trans_le hnk, hb.trans (by gcongr)⟩
  have step (k : ℕ) (hk : n ≤ k) (hpos : 0 < core (k+1) t)
      (hlo : rootRate ((k : ℝ)+3) t ≤ q (k+1) t)
      (hhi : q (k+1) t ≤ rootRate k t) : P k := by
    obtain ⟨hk',hkb⟩ := big k hk
    let D := (k : ℝ)+1-t*q (k+1) t
    have hD : (rootRate k t)⁻¹ ≤ D := by
      rw [rootRate_inv hk' (by linarith)]
      dsimp [D]
      linarith [mul_le_mul_of_nonneg_left hhi ht]
    have hDp : 0 < D := (inv_pos.mpr (rootRate_pos t hk')).trans_le hD
    have he : core k t = D * core (k+1) t := by
      have hq : q (k+1) t * core (k+1) t = core (k+2) t := by
        unfold q
        exact div_mul_cancel₀ _ hpos.ne'
      dsimp [D]
      rw [sub_mul, mul_assoc, hq]
      linarith [core_rec k t]
    have hqe : q k t = D⁻¹ := by
      unfold q
      rw [he]
      field_simp [hpos.ne', hDp.ne']
    have hD' : D ≤ (rootRate ((k : ℝ)+2) t)⁻¹ := by
      rw [rootRate_inv (by positivity) (by nlinarith)]
      have hgap := rootRate_gap (m := (k : ℝ)+2) (p := (k : ℝ)+3)
        (by positivity) (by linarith) ht (by nlinarith : 16*t ≤ ((k : ℝ)+2)^2)
      have htmp : t * (rootRate ((k : ℝ)+2) t - rootRate ((k : ℝ)+3) t) ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left hgap ht).trans ?_
        rw [show (k : ℝ) + 3 - (↑k + 2) = 1 by ring, mul_one, ← mul_div_assoc]
        apply (div_le_one (by positivity)).mpr
        nlinarith
      dsimp [D]
      linarith [mul_le_mul_of_nonneg_left hlo ht]
    refine ⟨he.symm ▸ mul_pos hDp hpos, ?_, ?_⟩
    · rw [hqe, ← inv_inv (rootRate ((k : ℝ)+2) t)]
      exact inv_anti₀ hDp hD'
    · rw [hqe, ← inv_inv (rootRate k t)]
      exact inv_anti₀ (inv_pos.mpr (rootRate_pos t hk')) hD
  have base : P B := by
    obtain ⟨hp, hb'⟩ := big B hnB
    have hseed (k : ℕ) (hk : B ≤ k) :
        (1/2) / (k ! : ℝ) ≤ core k t ∧ core k t ≤ 1/(k ! : ℝ) := by
      have hh : (B : ℝ) ≤ k := by exact_mod_cast hk
      exact seed_bound k t ht (by linarith)
    have hpos (k : ℕ) (hk : B ≤ k) : 0 < core k t :=
      (show 0 < (1/2) / (k ! : ℝ) by positivity).trans_le (hseed k hk).1
    have ha := hpos B le_rfl
    have hc := hpos (B+1) (by omega)
    have hd := hpos (B+2) (by omega)
    have hQ0 : 0 ≤ q (B+1) t := (div_pos hd hc).le
    have hQ : q (B+1) t ≤ 2 / ((B : ℝ)+2) := by
      unfold q
      apply (div_le_iff₀ hc).mpr
      have hu := (hseed (B+2) (by omega)).2
      refine hu.trans ?_
      have hlow := (hseed (B+1) (by omega)).1
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity))
      rw [show B + 2 = (B+1)+1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast
      have hh : 0 < (B : ℝ)+2 := by positivity
      apply le_of_eq
      field_simp [ne_of_gt (fac_pos (B+1))]; ring
    let D := (B : ℝ)+1-t*q (B+1) t
    have hDlow : (B : ℝ) ≤ D := by
      dsimp [D]
      have hb'' : t * (2 / ((B : ℝ)+2)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_one (by positivity)]
        linarith
      linarith [mul_le_mul_of_nonneg_left hQ ht]
    have hD : 0 < D := hp.trans_le hDlow
    have hqe : q B t = D⁻¹ := by
      have he : core B t = D * core (B+1) t := by
        have hh : q (B+1) t * core (B+1) t = core (B+2) t := div_mul_cancel₀ _ hc.ne'
        dsimp [D]
        rw [sub_mul, mul_assoc, hh]
        linarith [core_rec B t]
      unfold q
      rw [he]
      field_simp [hc.ne', hD.ne']
    have hDhigh : D ≤ (rootRate ((B : ℝ)+2) t)⁻¹ := by
      rw [rootRate_inv (by positivity) (by nlinarith)]
      have htR : t * rootRate ((B : ℝ)+2) t ≤ 1 := by
        refine (mul_le_mul_of_nonneg_left (rootRate_le _ (by positivity)) ht).trans ?_
        rw [← mul_div_assoc, div_le_one (by positivity)]
        linarith
      dsimp [D]
      linarith [mul_nonneg ht hQ0]
    refine ⟨ha, ?_, ?_⟩
    · rw [hqe, ← inv_inv (rootRate ((B : ℝ)+2) t)]
      exact inv_anti₀ hD hDhigh
    · rw [hqe, ← one_div]
      exact (one_div_le_one_div_of_le hp hDlow).trans (rootRate_ge hp ht)
  refine Nat.decreasingInduction (motive := fun k _ => n ≤ k → P k) ?_ (fun _ => base) hnB le_rfl
  intro k _ ih hnk
  obtain ⟨h₁, h₂, h₃⟩ := ih (by omega)
  push_cast at h₂ h₃
  exact step k hnk h₁ (by convert h₂ using 2; ring)
    (h₃.trans (rootRate_antitone (by exact_mod_cast hn.trans_le hnk) (by linarith)))

private theorem slope_bounds {f f' : ℝ → ℝ} {a b l u : ℝ} (hab : a ≤ b)
    (hd : ∀ x ∈ Icc a b, HasDerivAt f (f' x) x)
    (hl : ∀ x ∈ Icc a b, l ≤ f' x) (hu : ∀ x ∈ Icc a b, f' x ≤ u) :
    l*(b-a) ≤ f b-f a ∧ f b-f a ≤ u*(b-a) := by
  have hc : ContinuousOn f (Icc a b) := fun x hx => (hd x hx).continuousAt.continuousWithinAt
  have H : ∀ x ∈ interior (Icc a b), x ∈ Icc a b := fun _ hx => interior_subset hx
  have hf : DifferentiableOn ℝ f (interior (Icc a b)) :=
    fun x hx => (hd x (H x hx)).differentiableAt.differentiableWithinAt
  refine ⟨(convex_Icc a b).mul_sub_le_image_sub_of_le_deriv hc hf ?_
    a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab,
    (convex_Icc a b).image_sub_le_mul_sub_of_deriv_le hc hf ?_
    a ⟨le_rfl,hab⟩ b ⟨hab,le_rfl⟩ hab⟩
  · intro x hx; rw [(hd x (H x hx)).deriv]; exact hl x (H x hx)
  · intro x hx; rw [(hd x (H x hx)).deriv]; exact hu x (H x hx)

private noncomputable def phase (m t : ℝ) : ℝ :=
  sqrt (m^2-4*t) - m + m*(log (2*m) - log (m+sqrt (m^2-4*t)))

private theorem phase_zero {m : ℝ} (hm : 0 < m) : phase m 0 = 0 := by
  simp [phase, sqrt_sq hm.le, two_mul]

private theorem deriv_phase {m t : ℝ} (hm : 0 < m) (ht : 4*t < m^2) :
    HasDerivAt (phase m) (-rootRate m t) t := by
  have hpos : 0 < m^2-4*t := by linarith
  have hs := sqrt_pos.2 hpos
  have hd : HasDerivAt (fun x => m^2-4*x) (-4 : ℝ) t := by
    simpa using (hasDerivAt_id t).const_mul 4 |>.const_sub (m^2)
  have h := (hasDerivAt_sqrt hpos.ne').comp t hd
  have h' : HasDerivAt (fun x => sqrt (m^2-4*x)) (-2/sqrt (m^2-4*t)) t := by
    convert h using 1 <;> first | rfl | ring
  have hp : 0 < m+sqrt (m^2-4*t) := add_pos hm hs
  have hh := (h'.sub_const m).add (((h'.const_add m).log hp.ne').const_sub (log (2*m)) |>.const_mul m)
  convert hh using 1
  all_goals try rfl
  unfold rootRate
  field_simp [hs.ne', hp.ne']; ring

private theorem deriv_log_core {n : ℕ} {x : ℝ} (h : 0 < core n x) :
    HasDerivAt (fun y => log (core n y)) (-q n x) x := by
  simpa [q, neg_div] using (deriv_core n x).log h.ne'

/- Compare the logarithmic derivative with the derivative of the explicit phase. -/
private theorem magnitude_core (n : ℕ) (t : ℝ) (hn : 0 < n) (ht : 0 ≤ t)
    (hb : 16*t ≤ (n : ℝ)^2) :
    exp (phase n t) / (n ! : ℝ) ≤ core n t ∧
      core n t ≤ exp (phase n t) / (n ! : ℝ) * exp (16*t/(n : ℝ)^2) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let f : ℝ → ℝ := fun x => log (core n x) + log (n ! : ℝ) - phase n x
  have H (x : ℝ) (hx : x ∈ Icc 0 t) : 0 < core n x ∧
      rootRate ((n : ℝ)+2) x ≤ q n x ∧ q n x ≤ rootRate n x :=
    q_good n x hn hx.1 (by linarith [hx.2])
  have hd (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt f (rootRate n x - q n x) x := by
    have hp : 0 < (n : ℝ)^2 := by positivity
    have hh : 4*x < (n : ℝ)^2 := by linarith [hx.2]
    convert ((deriv_log_core (H x hx).1).add_const (log (n ! : ℝ))).sub
      (deriv_phase hn' hh) using 1 <;> first | rfl | ring
  have hR (x : ℝ) (hx : x ∈ Icc 0 t) : rootRate n x - q n x ≤ 16/(n : ℝ)^2 := by
    have hgap := rootRate_gap hn' (by linarith : (n : ℝ) ≤ (n : ℝ)+2) hx.1
      (by linarith [hx.2] : 16*x ≤ (n : ℝ)^2)
    have hh := (H x hx).2.1
    calc
      _ ≤ rootRate n x - rootRate ((n : ℝ)+2) x := sub_le_sub_left hh _
      _ ≤ _ := by convert hgap using 1; ring
  obtain ⟨hlo,hhi⟩ := slope_bounds ht hd (fun x hx => sub_nonneg.mpr (H x hx).2.2) hR
  have hz : f 0 = 0 := by
    dsimp [f]
    rw [core_zero, phase_zero hn', one_div, log_inv]
    ring
  simp only [hz, sub_zero, zero_mul] at hlo hhi
  unfold f at hlo hhi
  have hcp := (H t ⟨ht, le_rfl⟩).1
  have he : exp (log (core n t) + log (n ! : ℝ)) = core n t * (n ! : ℝ) := by
    rw [exp_add, exp_log hcp, exp_log (fac_pos _)]
  constructor
  · apply (div_le_iff₀ (fac_pos _)).mpr
    rw [← he]
    exact exp_le_exp.mpr (by linarith)
  · rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (fac_pos _)).mpr
    rw [← he, ← exp_add]
    apply exp_le_exp.mpr
    calc
      _ ≤ phase n t + 16/(n : ℝ)^2*t := by linarith
      _ = _ := by ring

private theorem core_shift (n : ℕ) {y t : ℝ} (hn : 0 < n) (hy : 0 ≤ y) (hyt : y ≤ t)
    (hb : 16*t ≤ (n : ℝ)^2) :
    core n t ≤ core n y ∧ core n y ≤ core n t * exp (2/(n : ℝ)*(t-y)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have H (x : ℝ) (hx : x ∈ Icc y t) := q_good n x hn (hy.trans hx.1) (by linarith [hx.2])
  obtain ⟨hlo,hhi⟩ := slope_bounds hyt (fun x hx => deriv_log_core (H x hx).1)
    (l := -(2/(n : ℝ))) (u := 0)
    (fun x hx => neg_le_neg ((H x hx).2.2.trans (rootRate_le x hn')))
    (fun x hx => neg_nonpos.mpr ((rootRate_pos x (by positivity)).le.trans (H x hx).2.1))
  have ht' := (H t ⟨hyt,le_rfl⟩).1
  have hy' := (H y ⟨le_rfl,hyt⟩).1
  constructor
  · rw [← exp_log ht', ← exp_log hy', exp_le_exp]
    linarith
  · rw [← exp_log hy', ← exp_log ht', ← exp_add, exp_le_exp]
    linarith

private noncomputable def moment : ℕ → ℝ
  | 0 => π
  | 1 => 2
  | n+2 => ((n : ℝ)+1) / ((n : ℝ)+2) * moment n

private noncomputable def equivalent (n : ℕ) (r : ℝ) : ℝ :=
  (r/2)^n * (exp (phase n (r^2/4)) / (n ! : ℝ) * moment (n+1))

private theorem moment_eq_integral (n : ℕ) :
    moment n = ∫ x in 0..π, sin x^n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [moment]
  | one => norm_num [moment, integral_sin]
  | more n ih _ =>
    rw [moment, ih, integral_sin_pow]
    simp [sin_zero, sin_pi]

private theorem moment_pos (n : ℕ) : 0 < moment n := by
  rw [moment_eq_integral]
  exact integral_sin_pow_pos n

private theorem moment_bound (p d : ℕ) :
    ((p : ℝ)+1) * moment p ≤ ((p : ℝ)+2*d+1) * moment (p+2*d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : p+2*(d+1)=p+2*d+2 := by omega
    rw [h, moment]
    push_cast
    have hh : 0 < (p : ℝ)+2*d+2 := by positivity
    have hm := (moment_pos (p+2*d)).le
    have he : ((p : ℝ)+2*d+1) * moment (p+2*d) ≤
        ((p : ℝ)+2*(d+1)+1) *
        (((p : ℝ)+2*d+1)/((p : ℝ)+2*d+2)*moment (p+2*d)) := by
      have hp : 0 ≤ ((p : ℝ)+2*d+1)/((p : ℝ)+2*d+2)*moment (p+2*d) := by positivity
      have hinc := mul_le_mul_of_nonneg_right
        (by linarith : (p : ℝ)+2*d+2 ≤ (p : ℝ)+2*(d+1)+1) hp
      refine le_trans (le_of_eq ?_) hinc
      field_simp
    exact ih.trans he

private theorem sin_pow_bound {s a : ℝ} {m p : ℕ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (ha : a ≤ m) :
    s^(p+2*m) * exp (a*(1-s^2)) ≤ s^p := by
  have hx : 0 ≤ 1-s^2 := by nlinarith [mul_nonneg hs (sub_nonneg.mpr hs')]
  have h : s^2 * exp (1-s^2) ≤ 1 := by
    have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (s^2-1)) (exp_pos (1-s^2)).le
    rwa [← exp_add, show s^2-1+(1-s^2) = 0 by ring, exp_zero,
      show s^2-1+1 = s^2 by ring] at hh
  calc
    _ ≤ s^(p+2*m) * exp ((m : ℝ)*(1-s^2)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hx))
        (pow_nonneg hs _)
    _ = s^p * (s^2 * exp (1-s^2))^m := by
      rw [exp_nat_mul, pow_add, pow_mul, mul_pow]
      ring
    _ ≤ s^p := by
      apply mul_le_of_le_one_right (pow_nonneg hs _)
      exact pow_le_one₀ (by positivity) h

private noncomputable def angleIntegral (n : ℕ) (t : ℝ) : ℝ :=
  ∫ θ in 0..π, sin θ^(n+1) * core n (t*sin θ^2)

private theorem eval_fIntegral (n : ℕ) (r : ℝ) :
    fIntegral n r = (r/2)^n * angleIntegral n (r^2/4) := by
  unfold fIntegral angleIntegral
  rw [← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro x _
  simp only [besselJ]
  rw [show (r * sin x)^2/4 = (r^2/4)*sin x^2 by ring,
      show r * sin x / 2 = r/2 * sin x by ring, mul_pow, pow_succ]
  ring

/- A ceiling turns the exponential bound into a comparison of two sine moments. -/
private theorem angle_bounds (n : ℕ) (t : ℝ) (hn : 8 ≤ n) (ht : 0 ≤ t)
    (hb : 16*t ≤ (n : ℝ)^2) :
    core n t * moment (n+1) ≤ angleIntegral n t ∧
    angleIntegral n t ≤ core n t * moment (n+1) * (1+8*t/(n : ℝ)^2+4/n) := by
  have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hnat : 0 < n := by omega
  let a := 2*t/(n : ℝ)
  let m := ⌈a⌉₊
  let p := n+1-2*m
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ham : a ≤ (m : ℝ) := Nat.le_ceil _
  have hm : (m : ℝ) < a + 1 := Nat.ceil_lt_add_one ha
  have ha' : a ≤ (n : ℝ)/8 := by
    dsimp [a]
    apply (div_le_iff₀ hn0).mpr
    nlinarith
  have hm' : (m : ℝ) ≤ (n : ℝ)/4 := by linarith
  have hmp : 2*m ≤ n+1 := by
    exact_mod_cast (show (2 : ℝ)*m ≤ (n : ℝ)+1 by linarith)
  have hp : p+2*m = n+1 := Nat.sub_add_cancel hmp
  have hp' : (p : ℝ)+2*m=(n : ℝ)+1 := by exact_mod_cast hp
  have hp0 : (n : ℝ)/2 ≤ (p : ℝ)+1 := by linarith
  have hp1 : 0 < (p : ℝ)+1 := by linarith
  have hcp := (q_good n t hnat ht hb).1
  have hi (k : ℕ) : IntervalIntegrable (fun x => core n t * sin x^k)
      MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hj : IntervalIntegrable (fun x => sin x^(n+1) * core n (t*sin x^2))
      MeasureTheory.volume 0 π := by
    apply Continuous.intervalIntegrable
    exact (continuous_sin.pow _).mul
      ((continuous_core n).comp (continuous_const.mul (continuous_sin.pow _)))
  have hs (x : ℝ) (hx : x ∈ Icc 0 π) : 0 ≤ sin x ∧ sin x ≤ 1 :=
    ⟨sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2, sin_le_one x⟩
  have hshift (x : ℝ) (hx : x ∈ Icc 0 π) :=
    core_shift n hnat (y := t*sin x^2) (by positivity)
      (mul_le_of_le_one_right ht (pow_le_one₀ (hs x hx).1 (hs x hx).2)) hb
  have hlo := intervalIntegral.integral_mono_on pi_pos.le (hi (n+1)) hj
    (fun x hx => by
      rw [mul_comm (core n t)]
      exact mul_le_mul_of_nonneg_left (hshift x hx).1 (pow_nonneg (hs x hx).1 _))
  have hhi := intervalIntegral.integral_mono_on pi_pos.le hj (hi p) (fun x hx => by
    calc
      _ ≤ sin x^(n+1) * (core n t * exp (2/(n : ℝ)*(t-t*sin x^2))) :=
        mul_le_mul_of_nonneg_left (hshift x hx).2 (pow_nonneg (hs x hx).1 _)
      _ = core n t * (sin x^(n+1) * exp (a*(1-sin x^2))) := by
        rw [show 2/(n : ℝ)*(t-t*sin x^2) = a*(1-sin x^2) by dsimp [a]; ring]
        ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hcp.le
        rw [← hp]
        exact sin_pow_bound (hs x hx).1 (hs x hx).2 ham)
  rw [intervalIntegral.integral_const_mul, ← moment_eq_integral] at hlo hhi
  change _ ≤ angleIntegral n t at hlo
  change angleIntegral n t ≤ _ at hhi
  refine ⟨hlo,hhi.trans ?_⟩
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hcp.le
  calc
    moment p ≤ (1 + 2*(m : ℝ)/((p : ℝ)+1)) * moment (n+1) := by
      have hh := moment_bound p m
      rw [hp] at hh
      have H : moment p ≤ (((p : ℝ)+2*m+1) * moment (n+1))/((p : ℝ)+1) := by
        apply (le_div_iff₀ hp1).mpr
        simpa only [mul_comm (moment p)] using hh
      convert H using 1
      field_simp; ring
    _ ≤ _ := by
      rw [mul_comm (moment (n+1))]
      apply mul_le_mul_of_nonneg_right _ (moment_pos _).le
      have hh : 2*(m : ℝ)/((p : ℝ)+1) ≤ 4*(m : ℝ)/(n : ℝ) := by
        calc
          _ ≤ 2*(m : ℝ)/((n : ℝ)/2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hp0
          _ = _ := by ring
      have hh' : 4*(m : ℝ)/(n : ℝ) ≤ 8*t/(n : ℝ)^2+4/n := by
        calc
          _ ≤ 4*(a+1)/(n : ℝ) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm.le (by norm_num)) hn0.le
          _ = _ := by dsimp [a]; ring
      linarith

private theorem ratio_bounds (n : ℕ) (r : ℝ) (hn : 8 ≤ n) (hr : 0 < r)
    (hb : 16*(r^2/4) ≤ (n : ℝ)^2) :
    1 ≤ fIntegral n r / equivalent n r ∧
    fIntegral n r / equivalent n r ≤
      exp (16*(r^2/4)/(n : ℝ)^2) * (1+8*(r^2/4)/(n : ℝ)^2+4/n) := by
  let t := r^2/4
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hn0 : 0 < n := by omega
  have hA := angle_bounds n t hn ht hb
  have hC := magnitude_core n t hn0 ht hb
  have hM := moment_pos (n+1)
  let B := exp (phase n t) / (n ! : ℝ) * moment (n+1)
  have hB : 0 < B := mul_pos (div_pos (exp_pos _) (fac_pos _)) hM
  have hL : B ≤ angleIntegral n t :=
    (mul_le_mul_of_nonneg_right hC.1 hM.le).trans hA.1
  have hp : 0 ≤ 1+8*t/(n : ℝ)^2+4/n := by positivity
  have hU : angleIntegral n t ≤ B*(exp (16*t/(n : ℝ)^2)*(1+8*t/(n : ℝ)^2+4/n)) := by
    refine hA.2.trans ?_
    calc
      _ ≤ exp (phase n t) / (n ! : ℝ) * exp (16*t/(n : ℝ)^2) *
          moment (n+1) * (1+8*t/(n : ℝ)^2+4/n) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC.2 hM.le) hp
      _ = _ := by dsimp [B]; ring
  rw [eval_fIntegral, equivalent]
  change 1 ≤ ((r/2)^n * angleIntegral n t)/((r/2)^n * B) ∧
    ((r/2)^n * angleIntegral n t)/((r/2)^n * B) ≤
      exp (16*t/(n : ℝ)^2) * (1+8*t/(n : ℝ)^2+4/n)
  rw [mul_div_mul_left _ _ (by positivity : (r/2)^n ≠ 0)]
  exact ⟨(le_div_iff₀ hB).mpr (by simpa using hL),
    (div_le_iff₀ hB).mpr (by simpa only [mul_comm B] using hU)⟩

private theorem tendsto_auxiliary_ratio : ∀ (order : ℕ → ℕ) (ρ : ℕ → ℝ),
    Tendsto order atTop atTop → Tendsto ρ atTop atTop →
    Tendsto (fun k => ρ k / (order k : ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => fIntegral (order k) (ρ k) / equivalent (order k) (ρ k))
      atTop (𝓝 1) := by
  intro order ρ horder hρ hsmall
  let u : ℕ → ℝ := fun k => (ρ k)^2 / 4 / (order k : ℝ)^2
  have hu : Tendsto u atTop (𝓝 0) := by
    have h : (fun k => (ρ k / (order k : ℝ))^2 / 4) = u := by
      funext k
      dsimp [u]
      rw [div_pow]
      ring
    simpa [h] using (hsmall.pow 2).div_const 4
  have hneg : Tendsto (fun k => (order k : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_nhds_zero_nat.comp horder
  have hE : Tendsto (fun k => exp (16*u k)) atTop (𝓝 1) := by
    have h := continuous_exp.continuousAt.tendsto.comp (hu.const_mul 16)
    simpa only [Function.comp_def, mul_zero, exp_zero] using h
  have hD : Tendsto (fun k => 1+8*u k+4/(order k : ℝ)) atTop (𝓝 1) := by
    have hh : Tendsto (fun k => 4/(order k : ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero] using hneg.const_mul 4
    simpa only [mul_zero, add_zero] using (tendsto_const_nhds.add (hu.const_mul 8)).add hh
  have hB : ∀ᶠ k in atTop, 1 ≤ fIntegral (order k) (ρ k)/equivalent (order k) (ρ k) ∧
      fIntegral (order k) (ρ k)/equivalent (order k) (ρ k) ≤
        exp (16*u k) * (1+8*u k+4/(order k : ℝ)) := by
    filter_upwards [horder.eventually_ge_atTop 8, hρ.eventually_gt_atTop 0,
      (tendsto_order.mp hsmall).2 (1/2) (by norm_num)] with k hn hr hl
    have hk : 0 < (order k : ℝ) := by exact_mod_cast (show 0 < order k by omega)
    have hlim : ρ k ≤ (order k : ℝ)/2 := by
      have hh := (div_lt_iff₀ hk).mp hl
      linarith
    have hsq : (ρ k)^2 ≤ ((order k : ℝ)/2)^2 := by gcongr
    have hb : 16*((ρ k)^2/4) ≤ (order k : ℝ)^2 := by nlinarith
    simpa only [u, ← mul_div_assoc] using ratio_bounds (order k) (ρ k) hn hr hb
  have hG : Tendsto (fun k => exp (16*u k) * (1+8*u k+4/(order k : ℝ))) atTop (𝓝 1) := by
    simpa only [mul_one] using hE.mul hD
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hG
    (hB.mono fun _ h => h.1) (hB.mono fun _ h => h.2)

/- The sine moment and the factorial contribute the final prefactor by Wallis and Stirling. -/
private theorem moment_succ_le (n : ℕ) : moment (n+1) ≤ moment n := by
  rw [moment_eq_integral, moment_eq_integral]
  exact integral_sin_pow_succ_le n

private theorem moment_mul_succ (n : ℕ) :
    moment n * moment (n+1) = 2*π / ((n : ℝ)+1) := by
  induction n with
  | zero => norm_num [moment]; ring
  | succ n ih =>
    change moment (n+1) * moment (n+2) = 2*π / (((n+1 : ℕ) : ℝ)+1)
    rw [moment]
    push_cast
    calc
      _ = (((n : ℝ)+1)/((n : ℝ)+2)) * (moment n * moment (n+1)) := by ring
      _ = _ := by
        rw [ih]
        have h₁ : 0 < (n : ℝ)+1 := by positivity
        have h₂ : 0 < (n : ℝ)+2 := by positivity
        field_simp; ring

private theorem moment_sq_bounds (n : ℕ) :
    2*π / ((n : ℝ)+2) ≤ moment (n+1)^2 ∧
    moment (n+1)^2 ≤ 2*π / ((n : ℝ)+1) := by
  have hp := moment_pos (n+1)
  constructor
  · calc
      _ = moment (n+1) * moment (n+2) := by
        have h := (moment_mul_succ (n+1)).symm
        push_cast at h
        convert h using 1; ring
      _ ≤ _ := by simpa only [pow_two] using mul_le_mul_of_nonneg_left (moment_succ_le (n+1)) hp.le
  · rw [← moment_mul_succ, pow_two]
    exact mul_le_mul_of_nonneg_right (moment_succ_le n) hp.le

private theorem tendsto_moment_scaled :
    Tendsto (fun n : ℕ => sqrt ((n : ℝ)/2) * moment (n+1)) atTop (𝓝 (sqrt π)) := by
  have hl : Tendsto (fun n : ℕ => π * ((n : ℝ)/(n+2))) atTop (𝓝 π) := by
    simpa only [mul_one] using (tendsto_natCast_div_add_atTop (2 : ℝ)).const_mul π
  have hu : Tendsto (fun n : ℕ => π * ((n : ℝ)/(n+1))) atTop (𝓝 π) := by
    simpa only [mul_one] using (tendsto_natCast_div_add_atTop (1 : ℝ)).const_mul π
  have h (n : ℕ) :
      π * ((n : ℝ)/(n+2)) ≤ (sqrt ((n : ℝ)/2)*moment (n+1))^2 ∧
      (sqrt ((n : ℝ)/2)*moment (n+1))^2 ≤ π * ((n : ℝ)/(n+1)) := by
    rw [mul_pow, sq_sqrt (by positivity)]
    obtain ⟨h1,h2⟩ := moment_sq_bounds n
    constructor
    · calc
        _ = ((n : ℝ)/2)*(2*π/((n : ℝ)+2)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
    · calc
        _ ≤ ((n : ℝ)/2)*(2*π/((n : ℝ)+1)) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = _ := by ring
  have hlim := tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun n => (h n).1) (fun n => (h n).2)
  apply hlim.sqrt.congr
  intro n
  exact sqrt_sq (mul_nonneg (sqrt_nonneg _) (moment_pos (n+1)).le)

private theorem equivalent_eq_leading (n : ℕ) (r : ℝ) (hn : 0 < n) :
    equivalent n r = leading n r *
      (sqrt ((n : ℝ)/2) * moment (n+1) / Stirling.stirlingSeq n) := by
  let s := sqrt ((n : ℝ)^2-r^2)
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : 0 ≤ s := sqrt_nonneg _
  have hd : 0 < (n : ℝ)+s := add_pos_of_pos_of_nonneg hn' hs
  have he := exp_pos (1 : ℝ)
  have hc : 0 < 2*(n : ℝ) := by positivity
  have hR : (r/2)^n * exp (phase n (r^2/4)) =
      exp s * (r/((n : ℝ)+s))^n * (((n : ℝ)/exp 1)^n) := by
    unfold phase
    rw [show (n : ℝ)^2-4*(r^2/4) = (n : ℝ)^2-r^2 by ring]
    change (r/2)^n * exp (s-(n : ℝ)+(n : ℝ)*(log (2*n)-log (n+s))) = _
    have hen : exp (n : ℝ) = exp 1 ^ n := by rw [← exp_nat_mul, mul_one]
    rw [exp_add, exp_sub, exp_nat_mul, exp_sub, exp_log hc, exp_log hd, hen]
    calc
      _ = exp s * ((r/2 * (2*n/((n : ℝ)+s)))/exp 1)^n := by
        simp only [div_pow, mul_pow]
        ring
      _ = _ := by
        rw [mul_assoc, ← mul_pow]
        congr 2
        field_simp
  have hsqrt : sqrt ((n : ℝ)/2) * sqrt (2*(n : ℝ)) = n := by
    rw [← sqrt_mul (by positivity : 0 ≤ (n : ℝ)/2)]
    rw [show (n : ℝ)/2*(2*n) = (n : ℝ)^2 by ring, sqrt_sq hn'.le]
  unfold equivalent
  change (r/2)^n * (exp (phase n (r^2/4)) / (n ! : ℝ) * moment (n+1)) =
    exp s / (n : ℝ) * (r/((n : ℝ)+s))^n *
      (sqrt ((n : ℝ)/2) * moment (n+1) / Stirling.stirlingSeq n)
  rw [show (r/2)^n * (exp (phase n (r^2/4)) / (n ! : ℝ) * moment (n+1)) =
      ((r/2)^n * exp (phase n (r^2/4))) * (moment (n+1) / (n ! : ℝ)) by ring,
    hR, Stirling.stirlingSeq, div_div_eq_mul_div]
  have hc' : sqrt ((n : ℝ)/2) * moment (n+1) *
      (sqrt (2*(n : ℝ)) * ((n : ℝ)/exp 1)^n) =
      (n : ℝ) * moment (n+1) * ((n : ℝ)/exp 1)^n := by
    calc
      _ = (sqrt ((n : ℝ)/2) * sqrt (2*(n : ℝ))) *
          moment (n+1) * ((n : ℝ)/exp 1)^n := by ring
      _ = _ := by rw [hsqrt]
  rw [hc']
  field_simp [ne_of_gt (fac_pos n), hn'.ne', hd.ne', he.ne']

private theorem tendsto_leading_ratio : ∀ (order : ℕ → ℕ) (ρ : ℕ → ℝ),
    Tendsto order atTop atTop → Tendsto ρ atTop atTop →
    Tendsto (fun k => ρ k / (order k : ℝ)) atTop (𝓝 0) →
    Tendsto (fun k => fIntegral (order k) (ρ k) / leading (order k) (ρ k))
      atTop (𝓝 1) := by
  intro order ρ horder hρ hsmall
  have h := tendsto_auxiliary_ratio order ρ horder hρ hsmall
  have hS : Tendsto (fun n : ℕ => sqrt ((n : ℝ)/2)*moment (n+1)/Stirling.stirlingSeq n)
      atTop (𝓝 1) := by
    have hp : sqrt π ≠ 0 := (sqrt_pos.2 pi_pos).ne'
    have hh := tendsto_moment_scaled.div Stirling.tendsto_stirlingSeq_sqrt_pi hp
    rw [div_self hp] at hh
    exact hh.congr (fun _ => rfl)
  have ht := h.mul (hS.comp horder)
  simp only [one_mul] at ht
  apply ht.congr'
  filter_upwards [horder.eventually_gt_atTop 0, hρ.eventually_gt_atTop 0] with k hn hr
  have hn' : 0 < (order k : ℝ) := by exact_mod_cast hn
  have hl : 0 < leading (order k) (ρ k) := by unfold leading; positivity
  have hE : 0 < equivalent (order k) (ρ k) := by
    unfold equivalent
    have hm := moment_pos (order k + 1)
    positivity
  let C := sqrt ((order k : ℝ)/2)*moment (order k+1)/Stirling.stirlingSeq (order k)
  have he := equivalent_eq_leading (order k) (ρ k) hn
  change equivalent (order k) (ρ k) = leading (order k) (ρ k)*C at he
  change fIntegral (order k) (ρ k) / equivalent (order k) (ρ k)*C =
    fIntegral (order k) (ρ k) / leading (order k) (ρ k)
  rw [div_mul_eq_mul_div, div_eq_div_iff hE.ne' hl.ne', he]
  ring

end MO266624Proof

theorem OMA.solution : type_of% @OMA.S_mo_266624.main := by
  exact MO266624Proof.tendsto_leading_ratio
