import OMAStatements.S_mo_473372

-- Problem: mo-473372 (statement written in this run, statements/mo-473372.lean)
-- Credit: @julianibarz

open Complex Polynomial

namespace OMA.Mo473372Proof

def msum {A B : Type} [AddCommMonoid B] (s : Multiset A) (f : A → B) : B :=
  (s.map f).sum

@[simp] lemma msum_zero {A B : Type} [AddCommMonoid B] (f : A → B) :
    msum 0 f = 0 := rfl

@[simp] lemma msum_cons {A B : Type} [AddCommMonoid B] (a : A) (s : Multiset A)
    (f : A → B) : msum (a ::ₘ s) f = f a + msum s f := by
  simp [msum]

lemma msum_congr {A B : Type} [AddCommMonoid B] (s : Multiset A) {f g : A → B}
    (h : ∀ a ∈ s, f a = g a) : msum s f = msum s g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [msum_cons, msum_cons, h a (by simp), ih]
    exact fun x hx => h x (by simp [hx])

lemma msum_sub {B : Type} [AddCommGroup B] (s : Multiset ℂ) (f g : ℂ → B) :
    msum s (fun a => f a - g a) = msum s f - msum s g := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [msum_cons, ih]
    abel

lemma msum_mul_left {B : Type} [NonUnitalNonAssocSemiring B]
    (s : Multiset ℂ) (b : B) (f : ℂ → B) :
    msum s (fun a => b * f a) = b * msum s f :=
  Multiset.sum_map_mul_left

lemma msum_const (s : Multiset ℂ) (b : ℝ) :
    msum s (fun _ => b) = (s.card : ℝ) * b := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [msum_cons, ih, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    ring

lemma msum_re (s : Multiset ℂ) (f : ℂ → ℂ) :
    msum s (fun a => (f a).re) = (msum s f).re := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih => simp [ih, Complex.add_re]

lemma msum_ge (s : Multiset ℂ) (f : ℂ → ℝ) (b : ℝ) (h : ∀ a ∈ s, b ≤ f a) :
    (s.card : ℝ) * b ≤ msum s f := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.card_cons, Nat.cast_add, Nat.cast_one, msum_cons]
    linarith

lemma msum_lt_zero (s : Multiset ℂ) (hs : s ≠ 0) (f : ℂ → ℝ)
    (h : ∀ a ∈ s, f a < 0) : msum s f < 0 := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [msum_cons]
    have ha := h a (by simp)
    by_cases h0 : s = 0
    · simpa [h0] using ha
    · have ht := ih h0 (fun x hx => h x (by simp [hx]))
      linarith

noncomputable def rootProd (s : Multiset ℂ) : ℂ[X] :=
  (s.map (fun a => X - C a)).prod

@[simp] lemma rootProd_cons (a : ℂ) (s : Multiset ℂ) :
    rootProd (a ::ₘ s) = (X - C a) * rootProd s := by
  simp [rootProd]

lemma rootProd_calculus (s : Multiset ℂ) (z : ℂ) (h : ∀ a ∈ s, z ≠ a) :
    (rootProd s).eval z ≠ 0 ∧
    (rootProd s).derivative.eval z =
      (rootProd s).eval z * msum s (fun a => (z - a)⁻¹) ∧
    (rootProd s).derivative.derivative.eval z =
      (rootProd s).eval z *
        ((msum s (fun a => (z - a)⁻¹)) ^ 2 - msum s (fun a => ((z - a)⁻¹) ^ 2)) := by
  induction s using Multiset.induction_on with
  | empty => simp [rootProd]
  | cons a s ih =>
    have ha : z - a ≠ 0 := sub_ne_zero.mpr (h a (by simp))
    obtain ⟨h0, h1, h2⟩ := ih (fun x hx => h x (by simp [hx]))
    simp only [rootProd_cons, derivative_mul, derivative_sub, derivative_X, derivative_C,
      sub_zero, one_mul, derivative_add, eval_add, eval_mul, eval_sub, eval_X, eval_C,
      msum_cons]
    refine ⟨mul_ne_zero ha h0, ?_, ?_⟩
    · rw [h1]
      field_simp
    · rw [h2, h1]
      field_simp
      ring

lemma polynomial_calculus {p : ℂ[X]} (z : ℂ) (h : ∀ a ∈ p.roots, z ≠ a)
    (hp : p ≠ 0) (h1 : p.derivative.IsRoot z) :
    msum p.roots (fun a => (z - a)⁻¹) = 0 ∧
    (p.derivative.derivative.IsRoot z →
      msum p.roots (fun a => ((z - a)⁻¹) ^ 2) = 0) := by
  obtain ⟨h0, hd1, hd2⟩ := rootProd_calculus p.roots z h
  have fac : p = C p.leadingCoeff * rootProd p.roots := (IsAlgClosed.splits p).eq_prod_roots
  have hcoef : p.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hp
  have e1 : p.derivative.eval z = p.leadingCoeff * (rootProd p.roots).derivative.eval z := by
    conv_lhs => rw [fac]
    simp [derivative_mul]
  have e2 : p.derivative.derivative.eval z =
      p.leadingCoeff * (rootProd p.roots).derivative.derivative.eval z := by
    conv_lhs => rw [fac]
    simp [derivative_mul]
  change p.derivative.eval z = 0 at h1
  rw [e1, hd1] at h1
  have hsum := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hcoef)).resolve_left h0
  refine ⟨hsum, fun h2 => ?_⟩
  change p.derivative.derivative.eval z = 0 at h2
  rw [e2, hd2, hsum] at h2
  simpa using (mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hcoef)).resolve_left h0

lemma split_card_roots (p : ℂ[X]) : p.roots.card = p.natDegree := by
  exact splits_iff_card_roots.mp (IsAlgClosed.splits p)

lemma derivative_simple_of_nonroot {q : ℂ[X]} (hq : q ≠ 0) {z : ℂ}
    (h : ¬ q.derivative.IsRoot z) : q.rootMultiplicity z ≤ 1 := by
  rw [rootMultiplicity_le_iff hq]
  rintro ⟨f, hf⟩
  apply h
  unfold IsRoot
  rw [hf, pow_two]
  simp [derivative_mul]

end OMA.Mo473372Proof

open Complex Polynomial

namespace OMA.Mo473372Proof

noncomputable def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * I)

lemma cis_add (s t : ℝ) : cis (s + t) = cis s * cis t := by
  simp only [cis, ofReal_add, add_mul, exp_add]

lemma cis_re (t : ℝ) : (cis t).re = Real.cos t := by
  simp [cis, Complex.exp_re, Complex.mul_re, Complex.mul_im]

lemma cis_im (t : ℝ) : (cis t).im = Real.sin t := by
  simp [cis, Complex.exp_im, Complex.mul_re, Complex.mul_im]

lemma cis_norm (t : ℝ) : ‖cis t‖ = 1 := by
  simp [cis, norm_exp, Complex.mul_re]

lemma cis_ne_zero (t : ℝ) : cis t ≠ 0 := exp_ne_zero _

lemma cis_shift (t : ℝ) (k : ℤ) : cis (t + k • (2 * Real.pi)) = cis t := by
  rw [cis_add]
  have hk : cis (k • (2 * Real.pi)) = 1 := by
    simpa only [cis, zsmul_eq_mul, ofReal_mul, ofReal_intCast, ofReal_ofNat, mul_assoc]
      using Complex.exp_int_mul_two_pi_mul_I k
  rw [hk, mul_one]

lemma angle_representative (a : ℂ) (t : ℝ) :
    ∃ α ∈ Set.Ioc t (t + 2 * Real.pi), cis a.arg = cis α := by
  obtain ⟨k, hk, _⟩ := existsUnique_add_zsmul_mem_Ioc
    (show 0 < 2 * Real.pi by positivity) a.arg t
  exact ⟨_, hk, (cis_shift a.arg k).symm⟩

noncomputable def rotated (r θ α : ℝ) : ℂ :=
  ((r : ℂ) * cis θ - cis α) / cis ((θ + α) / 2)

lemma rotated_eq (r θ α : ℝ) :
    rotated r θ α = (r : ℂ) * cis ((θ - α) / 2) - cis (-(θ - α) / 2) := by
  have hθ : (θ - α) / 2 + (θ + α) / 2 = θ := by ring
  have hα : -(θ - α) / 2 + (θ + α) / 2 = α := by ring
  apply (div_eq_iff (cis_ne_zero _)).2
  rw [sub_mul, mul_assoc, ← cis_add, ← cis_add, hθ, hα]

lemma rotated_re (r θ α : ℝ) :
    (rotated r θ α).re = (r - 1) * Real.cos ((θ - α) / 2) := by
  rw [rotated_eq]
  simp only [Complex.sub_re, Complex.mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
    cis_re, neg_div, Real.cos_neg]
  ring

lemma rotated_im (r θ α : ℝ) :
    (rotated r θ α).im = (r + 1) * Real.sin ((θ - α) / 2) := by
  rw [rotated_eq]
  simp only [Complex.sub_im, Complex.mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
    cis_im, neg_div, Real.sin_neg]
  ring

lemma rotated_normSq (r θ α : ℝ) :
    normSq (rotated r θ α) = ‖(r : ℂ) * cis θ - cis α‖ ^ 2 := by
  rw [normSq_eq_norm_sq]
  simp [rotated, cis_norm]

lemma re_radial_fraction (z a : ℂ) (ha : ‖a‖ = 1) (h : z - a ≠ 0) :
    2 * (z / (z - a)).re = 1 - (1 - ‖z‖ ^ 2) / normSq (z - a) := by
  have hw : normSq (z - a) ≠ 0 := (normSq_pos.mpr h).ne'
  have hnorm : normSq a = 1 := by simp [normSq_eq_norm_sq, ha]
  rw [← normSq_eq_norm_sq, Complex.div_re]
  field_simp
  simp only [Complex.sub_re, Complex.sub_im, normSq_apply] at hnorm ⊢
  linarith

lemma radial_fraction_ge {r : ℝ} (hr : 0 < r) (hr1 : r < 1) {z a : ℂ}
    (hz : ‖z‖ = r) (ha : ‖a‖ = 1) (hne : z ≠ a) :
    (1 - r) / (1 + r) ≤ (1 - r ^ 2) / normSq (z - a) := by
  have hd : ‖z - a‖ ≤ 1 + r := by
    simpa [hz, ha, add_comm] using norm_sub_le z a
  have hd2 : normSq (z - a) ≤ (1 + r) ^ 2 := by
    rw [normSq_eq_norm_sq]
    gcongr
  have hden : 0 < normSq (z - a) := normSq_pos.mpr (sub_ne_zero.mpr hne)
  have hnum : 0 ≤ 1 - r ^ 2 := by nlinarith
  calc
    (1 - r) / (1 + r) = (1 - r ^ 2) / (1 + r) ^ 2 := by
      field_simp
      ring
    _ ≤ (1 - r ^ 2) / normSq (z - a) := div_le_div_of_nonneg_left hnum hden hd2

lemma wedge_of_radial_fraction {n r θ α : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hn : n * (1 - r) < 1)
    (hbound : (1 - r ^ 2) / normSq (rotated r θ α) ≤
      n - (n - 1) * ((1 - r) / (1 + r)))
    (hw : 0 < normSq (rotated r θ α)) :
    (rotated r θ α).re ^ 2 < (rotated r θ α).im ^ 2 := by
  have hrp : 0 < 1 + r := by linarith
  have hdn := (div_le_iff₀ hw).mp hbound
  have hdn' : (1 - r ^ 2) * (1 + r) ≤
      (2 * n * r + 1 - r) * normSq (rotated r θ α) := by
    have hh := mul_le_mul_of_nonneg_left hdn hrp.le
    have he : (1 + r) * (n - (n - 1) * ((1 - r) / (1 + r))) =
        2 * n * r + 1 - r := by
      field_simp
      ring
    calc
      _ = (1 + r) * (1 - r ^ 2) := by ring
      _ ≤ _ := hh
      _ = _ := by rw [← mul_assoc, he]
  have hs : (1 - r) * (2 * n * r + 1 - r) < 1 + r ^ 2 := by
    nlinarith [mul_lt_mul_of_pos_right hn (show 0 < 2 * r by positivity)]
  have hD : (1 - r ^ 2) ^ 2 < (1 + r ^ 2) * normSq (rotated r θ α) := by
    have hh := mul_le_mul_of_nonneg_right hdn' (show 0 ≤ 1 - r by linarith)
    have ht := mul_lt_mul_of_pos_right hs hw
    nlinarith
  rw [normSq_apply, rotated_re, rotated_im] at hD
  rw [rotated_re, rotated_im]
  have htrig := Real.sin_sq_add_cos_sq ((θ - α) / 2)
  have he : (1 + r ^ 2) *
        (((r - 1) * Real.cos ((θ - α) / 2)) ^ 2 + ((r + 1) * Real.sin ((θ - α) / 2)) ^ 2)
        - (1 - r ^ 2) ^ 2 =
      2 * r * (((r + 1) * Real.sin ((θ - α) / 2)) ^ 2 -
        ((r - 1) * Real.cos ((θ - α) / 2)) ^ 2) := by
    linear_combination (1 - r ^ 2) ^ 2 * htrig
  have hpos : 0 < 2 * r * (((r + 1) * Real.sin ((θ - α) / 2)) ^ 2 -
        ((r - 1) * Real.cos ((θ - α) / 2)) ^ 2) := by linarith
  exact sub_pos.mp ((mul_pos_iff_of_pos_left (show 0 < 2 * r by positivity)).mp hpos)

lemma inv_mul_re_neg {u v : ℂ} (hu : u.re ^ 2 < u.im ^ 2) (hv : v.re ^ 2 < v.im ^ 2)
    (hui : u.im < 0) (hvi : v.im < 0) : (u⁻¹ * v⁻¹).re < 0 := by
  have hu' : |u.re| < -u.im := by
    rw [← abs_of_neg hui]
    exact (sq_lt_sq.mp hu)
  have hv' : |v.re| < -v.im := by
    rw [← abs_of_neg hvi]
    exact (sq_lt_sq.mp hv)
  have hprod : u.re * v.re < u.im * v.im := calc
    u.re * v.re ≤ |u.re * v.re| := le_abs_self _
    _ = |u.re| * |v.re| := abs_mul _ _
    _ < (-u.im) * (-v.im) := mul_lt_mul'' hu' hv' (abs_nonneg _) (abs_nonneg _)
    _ = u.im * v.im := neg_mul_neg _ _
  rw [← mul_inv_rev, inv_re]
  apply div_neg_of_neg_of_pos
  · rw [Complex.mul_re]
    nlinarith
  · exact normSq_pos.mpr (mul_ne_zero
      (fun e => hvi.ne (by simp [e])) (fun e => hui.ne (by simp [e])))

end OMA.Mo473372Proof

namespace OMA.Mo473372Proof

open Complex Polynomial OMA.S_mo_473372

-- The real part of the logarithmic derivative bounds each summand.
lemma wedge_of_critical {s : Multiset ℂ} {n : ℕ} (hs : s.card = n)
    (hu : ∀ a ∈ s, ‖a‖ = 1) {r θ : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hδ : (n : ℝ) * (1 - r) < 1) {z : ℂ} (hz : z = (r : ℂ) * cis θ)
    (hlog : msum s (fun a => (z - a)⁻¹) = 0)
    {a : ℂ} (ha : a ∈ s) {α : ℝ} (hα : a = cis α) :
    (rotated r θ α).re ^ 2 < (rotated r θ α).im ^ 2 := by
  classical
  have hzr : ‖z‖ = r := by rw [hz]; simp [cis_norm, abs_of_pos hr]
  have hne : ∀ a ∈ s, z ≠ a := by
    intro a ha he
    have hh := hu a ha
    rw [← he, hzr] at hh
    linarith
  let f : ℂ → ℝ := fun a => (1 - r ^ 2) / normSq (z - a)
  have hscaled : msum s (fun a => z * (z - a)⁻¹) = 0 := by
    rw [msum_mul_left, hlog, mul_zero]
  have hsum : msum s f = n := by
    calc
      _ = msum s (fun a => 1 - 2 * (z * (z - a)⁻¹).re) := by
        apply msum_congr
        intro a ha
        have hh := re_radial_fraction z a (hu a ha) (sub_ne_zero.mpr (hne a ha))
        rw [hzr, div_eq_mul_inv z] at hh
        dsimp [f]
        linarith
      _ = _ := by
        rw [msum_sub, msum_const, msum_mul_left, msum_re, hscaled, zero_re,
          mul_zero, sub_zero, mul_one, hs]
  have hc : a ::ₘ s.erase a = s := Multiset.cons_erase ha
  have hcount : ((s.erase a).card : ℝ) + 1 = (n : ℝ) := by
    exact_mod_cast (show (s.erase a).card + 1 = n by
      rw [← Multiset.card_cons, hc, hs])
  have hrest := msum_ge (s.erase a) f ((1 - r) / (1 + r)) (fun b hb =>
    radial_fraction_ge hr hr1 hzr (hu b (Multiset.mem_of_mem_erase hb))
      (hne b (Multiset.mem_of_mem_erase hb)))
  rw [show ((s.erase a).card : ℝ) = (n : ℝ) - 1 by linarith] at hrest
  have hh : f a + msum (s.erase a) f = (n : ℝ) := by
    rw [← msum_cons, hc, hsum]
  have hbound : f a ≤ (n : ℝ) - ((n : ℝ) - 1) * ((1 - r) / (1 + r)) := by
    linarith
  have hd : normSq (rotated r θ α) = normSq (z - a) := by
    rw [rotated_normSq, ← hz, ← hα, normSq_eq_norm_sq]
  have hpos : 0 < normSq (rotated r θ α) := by
    rw [hd]
    exact normSq_pos.mpr (sub_ne_zero.mpr (hne a ha))
  apply wedge_of_radial_fraction hr hr1 hδ _ hpos
  rwa [hd]

lemma rotated_im_negative {r θ α : ℝ} (hr : 0 < r)
    (hlo : α - 2 * Real.pi ≤ θ) (hhi : θ ≤ α)
    (h : (rotated r θ α).re ^ 2 < (rotated r θ α).im ^ 2) :
    (rotated r θ α).im < 0 := by
  have hne : (rotated r θ α).im ≠ 0 := by
    intro he
    rw [he] at h
    nlinarith [sq_nonneg (rotated r θ α).re]
  have hb : -Real.pi ≤ (θ - α) / 2 := by linarith
  have ht : (θ - α) / 2 ≤ 0 := by linarith
  rcases hb.lt_or_eq with hb | hb
  · rcases ht.lt_or_eq with ht | ht
    · rw [rotated_im]
      exact mul_neg_of_pos_of_neg (by linarith) (Real.sin_neg_of_neg_of_neg_pi_lt ht hb)
    · exfalso
      exact hne (by rw [rotated_im, ht, Real.sin_zero, mul_zero])
  · exfalso
    exact hne (by rw [rotated_im, ← hb, Real.sin_neg, Real.sin_pi, neg_zero, mul_zero])

lemma sector_polar {n : ℕ} (hn : 1 ≤ n) {lo hi : ℝ} {z : ℂ}
    (h : z ∈ sector n lo hi) :
    ∃ r θ : ℝ, 0 < r ∧ r < 1 ∧ (n : ℝ) * (1 - r) < 1 ∧
      lo ≤ θ ∧ θ ≤ hi ∧ z = (r : ℂ) * cis θ := by
  obtain ⟨r, θ, hr, hr1, hθ, hθ', hz⟩ := h
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hdiv : 1 / (n : ℝ) ≤ 1 := (div_le_iff₀ hnp).mpr (by simpa using hn')
  have hδ : 1 - r < 1 / (n : ℝ) := by linarith
  exact ⟨r, θ, by linarith, hr1,
    by simpa [mul_comm] using (lt_div_iff₀ hnp).mp hδ, hθ, hθ', hz⟩

lemma critical_pair {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]} (hp : p.natDegree = n)
    (hu : ∀ a ∈ p.roots, ‖a‖ = 1) {lo hi : ℝ}
    (hgap : ∀ θ : ℝ, lo < θ → θ < hi → ¬ p.IsRoot (cis θ))
    {z w : ℂ} (hzmem : z ∈ sector n lo hi) (hwmem : w ∈ sector n lo hi)
    (hzroot : p.derivative.IsRoot z) (hwroot : p.derivative.IsRoot w)
    (hrep : z = w → p.derivative.derivative.IsRoot z) : False := by
  classical
  obtain ⟨r, θ, hr, hr1, hrn, hθlo, hθhi, hz⟩ := sector_polar hn hzmem
  obtain ⟨s, φ, hs, hs1, hsn, hφlo, hφhi, hw⟩ := sector_polar hn hwmem
  have hp0 : p ≠ 0 := by
    intro h
    simp [h] at hp
    omega
  have hcard : p.roots.card = n := (split_card_roots p).trans hp
  have hnonempty : p.roots ≠ 0 := by
    intro h
    simp [h] at hcard
    omega
  have hzdist : ∀ a ∈ p.roots, z ≠ a := by
    intro a ha he
    have hh := hu a ha
    rw [← he, hz] at hh
    simp [cis_norm, abs_of_pos hr] at hh
    linarith
  have hwdist : ∀ a ∈ p.roots, w ≠ a := by
    intro a ha he
    have hh := hu a ha
    rw [← he, hw] at hh
    simp [cis_norm, abs_of_pos hs] at hh
    linarith
  obtain ⟨hzlog, hzlog2⟩ := polynomial_calculus z hzdist hp0 hzroot
  obtain ⟨hwlog, _⟩ := polynomial_calculus w hwdist hp0 hwroot
  -- This sum vanishes by a divided difference, or by the second derivative.
  let f : ℂ → ℂ := fun a => a * (z - a)⁻¹ * (w - a)⁻¹
  have hzero : msum p.roots f = 0 := by
    by_cases he : z = w
    · have h2 := hzlog2 (hrep he)
      have hh : msum p.roots f =
          z * msum p.roots (fun a => ((z - a)⁻¹) ^ 2) -
            msum p.roots (fun a => (z - a)⁻¹) := by
        rw [← msum_mul_left, ← msum_sub]
        apply msum_congr
        intro a ha
        dsimp [f]
        rw [← he]
        field_simp [sub_ne_zero.mpr (hzdist a ha)]
        ring
      rw [hh, h2, hzlog, mul_zero, sub_zero]
    · have hh : msum p.roots (fun a => z * (z - a)⁻¹ - w * (w - a)⁻¹) =
          (w - z) * msum p.roots f := by
        rw [← msum_mul_left]
        apply msum_congr
        intro a ha
        dsimp [f]
        field_simp [sub_ne_zero.mpr (hzdist a ha), sub_ne_zero.mpr (hwdist a ha)]
        ring
      rw [msum_sub, msum_mul_left, msum_mul_left, hzlog, hwlog, mul_zero, mul_zero,
        sub_zero] at hh
      exact (mul_eq_zero.mp hh.symm).resolve_left (sub_ne_zero.mpr (fun h => he h.symm))
  -- A common rotation makes the real part of every summand negative.
  have hneg : ∀ a ∈ p.roots, (cis ((θ + φ) / 2) * f a).re < 0 := by
    intro a ha
    obtain ⟨α, hα, hα'⟩ := angle_representative a lo
    have he : a = cis α := by
      rw [← hα']
      simpa [hu a ha, cis] using (norm_mul_exp_arg_mul_I a).symm
    have hαhi : hi ≤ α := by
      by_contra! hh
      exact hgap α hα.1 hh (he ▸ (mem_roots hp0).mp ha)
    have h1 := wedge_of_critical hcard hu hr hr1 hrn hz hzlog ha he
    have h2 := wedge_of_critical hcard hu hs hs1 hsn hw hwlog ha he
    have h1i := rotated_im_negative hr (by linarith [hα.2]) (hθhi.trans hαhi) h1
    have h2i := rotated_im_negative hs (by linarith [hα.2]) (hφhi.trans hαhi) h2
    have hn := inv_mul_re_neg h1 h2 h1i h2i
    have hang : (θ + α) / 2 + (φ + α) / 2 = (θ + φ) / 2 + α := by ring
    unfold rotated at hn
    rw [← hz, ← hw, ← he, inv_div, inv_div, div_mul_div_comm,
      ← cis_add, hang, cis_add, ← he] at hn
    convert hn using 1
    congr 1
    simp only [f, div_eq_mul_inv, mul_inv_rev]
    ring
  have hh := msum_lt_zero p.roots hnonempty _ hneg
  rw [msum_re, msum_mul_left, hzero, mul_zero, zero_re] at hh
  exact (lt_irrefl _ hh)

end OMA.Mo473372Proof

open Complex Polynomial OMA.S_mo_473372 OMA.Mo473372Proof

theorem OMA.solution : type_of% @OMA.S_mo_473372.main := by
  classical
  intro n hn p hp hu lo hi _ _ _ _ hgap
  let q := p.derivative
  let inside := q.roots.filter (· ∈ sector n lo hi)
  change inside.card ≤ 1
  have hq : q ≠ 0 := by
    intro he
    have h := derivative_eq_zero.mp he
    omega
  by_cases hempty : inside = 0
  · simp [hempty]
  obtain ⟨z, hz⟩ := Multiset.exists_mem_of_ne_zero hempty
  have hz' := Multiset.mem_filter.mp hz
  have hroot : q.IsRoot z := (mem_roots hq).mp hz'.1
  have hmult : q.rootMultiplicity z ≤ 1 := by
    apply derivative_simple_of_nonroot hq
    intro h2
    exact critical_pair hn hp hu hgap hz'.2 hz'.2 hroot hroot (fun _ => h2)
  have hone : ∀ w ∈ inside, w = z := by
    intro w hw
    have hw' := Multiset.mem_filter.mp hw
    by_contra hne
    exact critical_pair hn hp hu hgap hz'.2 hw'.2 hroot ((mem_roots hq).mp hw'.1)
      (fun he => (hne he.symm).elim)
  have hle : inside ≤ {z} := by
    rw [Multiset.le_iff_count]
    intro w
    by_cases hw : w ∈ inside
    · have hwz := hone w hw
      subst w
      have hf : inside ≤ q.roots := Multiset.filter_le _ _
      have hc := (Multiset.le_iff_count.mp hf) z
      rw [Polynomial.count_roots] at hc
      simpa using hc.trans hmult
    · rw [Multiset.count_eq_zero_of_notMem hw]
      exact Nat.zero_le _
  simpa using Multiset.card_le_card hle
