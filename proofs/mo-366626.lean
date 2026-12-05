import OMAStatements.S_mo_366626
import Mathlib

namespace OMA.P_mo_366626

open MeasureTheory AddCircle

lemma norm_fourier (n : ℤ) (x : AddCircle (1 : ℝ)) : ‖fourier n x‖ = 1 := by
  rw [fourier_apply]
  exact Circle.norm_coe _

/-- trigonometric polynomial with coefficients a on the range below 2^k -/
noncomputable def poly (a : ℕ → ℂ) (k : ℕ) (x : AddCircle (1 : ℝ)) : ℂ :=
  ∑ i ∈ Finset.range (2 ^ k), a i * fourier (i : ℤ) x

lemma poly_cont (a : ℕ → ℂ) (k : ℕ) : Continuous (poly a k) := by
  change Continuous (fun x : AddCircle (1 : ℝ) => ∑ i ∈ Finset.range (2 ^ k), a i * fourier (i : ℤ) x)
  exact continuous_finset_sum _ fun i _ => continuous_const.mul (fourier (i : ℤ)).continuous

lemma int_cont {E : Type*} [NormedAddCommGroup E] {f : AddCircle (1 : ℝ) → E} (hf : Continuous f) :
    Integrable f haarAddCircle :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

lemma coeffN (a : ℕ → ℂ) (k : ℕ) (m : ℤ) :
    fourierCoeff (poly a k) m
      = ∑ i ∈ Finset.range (2 ^ k), a i * (if m = (i : ℤ) then 1 else 0) := by
  have h : poly a k = ∑ i ∈ Finset.range (2 ^ k),
      (fun x : AddCircle (1 : ℝ) => a i * fourier (i : ℤ) x) := by
    funext x
    simp [poly, Finset.sum_apply]
  rw [h, fourierCoeff.sum (Finset.range (2 ^ k))
    (fun i => fun x : AddCircle (1 : ℝ) => a i * fourier (i : ℤ) x)
    (fun i _ => int_cont (continuous_const.mul (fourier (i : ℤ)).continuous)), Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply]

lemma signed_sum (a : ℕ → ℂ) (s : ℤ → ℂ) (k : ℕ) (x : AddCircle (1 : ℝ)) :
    ∑ m ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
        s m * fourierCoeff (poly a k) m * fourier m x
      = ∑ i ∈ Finset.range (2 ^ k), s i * a i * fourier (i : ℤ) x := by
  simp_rw [coeffN, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_eq_single (i : ℤ)]
  · simp
  · intro m _ hm
    simp [hm]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_Icc]
    have h1 : (i : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast Finset.mem_range.1 hi
    have h0 : (0 : ℤ) ≤ i := Int.natCast_nonneg i
    exact ⟨by linarith, by linarith⟩

lemma key (p C : ℝ)
    (H : ∀ f : AddCircle (1 : ℝ) → ℂ, MemLp f (ENNReal.ofReal p) haarAddCircle →
      ∀ N : ℕ, 1 ≤ N → ∀ s : ℤ → ℂ, (∀ n, s n = 1 ∨ s n = -1) →
        OMA.S_mo_366626.pNorm p (fun x ↦ ∑ n ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          s n * fourierCoeff f n * fourier n x) ≤ C * OMA.S_mo_366626.pNorm p f)
    (a b : ℕ → ℂ) (ha : ∀ n, a n = 1 ∨ a n = -1) (hb : ∀ n, b n = 1 ∨ b n = -1) (k : ℕ) :
    OMA.S_mo_366626.pNorm p (poly b k) ≤ C * OMA.S_mo_366626.pNorm p (poly a k) := by
  have h := H (poly a k) ((poly_cont a k).memLp_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) (2 ^ k) Nat.one_le_two_pow
    (fun m => b m.toNat * a m.toNat) (fun m => by
      rcases ha m.toNat with h | h <;> rcases hb m.toNat with h' | h' <;> simp [h, h'])
  have e : (fun x => ∑ n ∈ Finset.Icc (-((2 ^ k : ℕ) : ℤ)) ((2 ^ k : ℕ) : ℤ),
      (fun m : ℤ => b m.toNat * a m.toNat) n * fourierCoeff (poly a k) n * fourier n x)
      = poly b k := by
    funext x
    rw [signed_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : a i * a i = 1 := by rcases ha i with h | h <;> simp [h]
    simp only [Int.toNat_natCast]
    rw [mul_assoc (b i), this, mul_one]
  rw [← e]
  exact h

/-- Rudin-Shapiro pair -/
noncomputable def PQ : ℕ → AddCircle (1 : ℝ) → ℂ × ℂ
  | 0 => fun _ => (1, 1)
  | k + 1 => fun x => ((PQ k x).1 + fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2,
      (PQ k x).1 - fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2)

/-- the pointwise identity behind the sup bound sqrt(2 M) -/
lemma PQ_sq (k : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖(PQ k x).1‖ * ‖(PQ k x).1‖ + ‖(PQ k x).2‖ * ‖(PQ k x).2‖ = 2 ^ (k + 1) := by
  induction k with
  | zero => simp [PQ]; norm_num
  | succ k ih =>
    have h := parallelogram_law_with_norm ℂ (PQ k x).1 (fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2)
    rw [norm_mul, norm_fourier, one_mul] at h
    change ‖(PQ k x).1 + fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2‖ *
        ‖(PQ k x).1 + fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2‖ +
      ‖(PQ k x).1 - fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2‖ *
        ‖(PQ k x).1 - fourier ((2 ^ k : ℕ) : ℤ) x * (PQ k x).2‖ = 2 ^ (k + 1 + 1)
    simp only [← sq] at ih ⊢
    rw [h, ih]
    ring

lemma poly_succ (a c : ℕ → ℂ) (k : ℕ) (x : AddCircle (1 : ℝ)) :
    poly (fun n => if n < 2 ^ k then a n else c (n - 2 ^ k)) (k + 1) x
      = poly a k x + fourier ((2 ^ k : ℕ) : ℤ) x * poly c k x := by
  unfold poly
  rw [pow_succ, mul_two, Finset.sum_range_add, Finset.mul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    dsimp only
    rw [if_pos (Finset.mem_range.1 hi)]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h1 : ¬ (2 ^ k + i < 2 ^ k) := by omega
    dsimp only
    rw [if_neg h1, Nat.add_sub_cancel_left, Nat.cast_add, fourier_add]
    ring

/-- both members of the pair have coefficients plus or minus one -/
lemma PQ_coeff (k : ℕ) : ∃ a b : ℕ → ℂ, (∀ n, a n = 1 ∨ a n = -1) ∧ (∀ n, b n = 1 ∨ b n = -1) ∧
    ∀ x, (PQ k x).1 = poly a k x ∧ (PQ k x).2 = poly b k x := by
  induction k with
  | zero =>
    exact ⟨fun _ => 1, fun _ => 1, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
      fun x => by simp [PQ, poly]⟩
  | succ k ih =>
    obtain ⟨a, b, ha, hb, hab⟩ := ih
    refine ⟨fun n => if n < 2 ^ k then a n else b (n - 2 ^ k),
      fun n => if n < 2 ^ k then a n else - b (n - 2 ^ k), ?_, ?_, ?_⟩
    · intro n
      by_cases h : n < 2 ^ k
      · simp only [if_pos h]; exact ha n
      · simp only [if_neg h]; exact hb _
    · intro n
      by_cases h : n < 2 ^ k
      · simp only [if_pos h]; exact ha n
      · simp only [if_neg h]
        rcases hb (n - 2 ^ k) with h' | h' <;> simp [h']
    · intro x
      rw [poly_succ, show poly (fun n => if n < 2 ^ k then a n else - b (n - 2 ^ k)) (k + 1) x = _
        from poly_succ a (fun n => - b n) k x]
      have hneg : poly (fun n => - b n) k x = - poly b k x := by
        simp [poly, Finset.sum_neg_distrib]
      rw [hneg, ← (hab x).1, ← (hab x).2]
      exact ⟨rfl, by change _ - _ = _; ring⟩

/-- the Dirichlet-type kernel: all coefficients one -/
noncomputable def Dk (k : ℕ) (x : AddCircle (1 : ℝ)) : ℂ := poly (fun _ => 1) k x

lemma fpow (n : ℕ) (x : AddCircle (1 : ℝ)) : fourier (n : ℤ) x = (fourier 1 x) ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma Dk_eq (k : ℕ) (x : AddCircle (1 : ℝ)) :
    Dk k x = ∑ n ∈ Finset.range (2 ^ k), (fourier 1 x) ^ n := by
  unfold Dk poly
  simp only [one_mul, fpow]

lemma kernel (k : ℕ) (x : AddCircle (1 : ℝ)) : ‖Dk k x‖ * ‖1 - fourier 1 x‖ ≤ 2 := by
  have h : Dk k x * (1 - fourier 1 x) = 1 - (fourier 1 x) ^ (2 ^ k) := by
    rw [Dk_eq]
    exact geom_sum_mul_neg _ _
  rw [← norm_mul, h]
  calc ‖1 - (fourier 1 x) ^ (2 ^ k)‖ ≤ ‖(1 : ℂ)‖ + ‖(fourier 1 x) ^ (2 ^ k)‖ := norm_sub_le _ _
    _ = 2 := by rw [norm_pow, norm_fourier]; norm_num

lemma zpow_bound (z : ℂ) (hz : ‖z‖ = 1) (n : ℕ) : ‖z ^ n - 1‖ ≤ n * ‖1 - z‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : z ^ (n + 1) - 1 = z ^ n * (z - 1) + (z ^ n - 1) := by ring
    rw [h]
    calc ‖z ^ n * (z - 1) + (z ^ n - 1)‖ ≤ ‖z ^ n * (z - 1)‖ + ‖z ^ n - 1‖ := norm_add_le _ _
      _ ≤ ‖1 - z‖ + n * ‖1 - z‖ := by
        rw [norm_mul, norm_pow, hz, one_pow, one_mul, norm_sub_rev]
        linarith
      _ = ((n + 1 : ℕ) : ℝ) * ‖1 - z‖ := by push_cast; ring

lemma near (j : ℕ) (x : AddCircle (1 : ℝ)) :
    ‖Dk j x - 2 ^ j‖ ≤ 2 ^ j * 2 ^ j * ‖1 - fourier 1 x‖ := by
  have h : Dk j x - 2 ^ j = ∑ n ∈ Finset.range (2 ^ j), ((fourier 1 x) ^ n - 1) := by
    rw [Dk_eq, Finset.sum_sub_distrib]
    simp
  rw [h]
  calc ‖∑ n ∈ Finset.range (2 ^ j), ((fourier 1 x) ^ n - 1)‖
      ≤ ∑ n ∈ Finset.range (2 ^ j), ‖(fourier 1 x) ^ n - 1‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Finset.range (2 ^ j), (2 ^ j * ‖1 - fourier 1 x‖ : ℝ) := by
        refine Finset.sum_le_sum fun n hn => ?_
        refine (zpow_bound _ (norm_fourier 1 x) n).trans ?_
        have : (n : ℝ) ≤ 2 ^ j := by exact_mod_cast (Finset.mem_range.1 hn).le
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
    _ = 2 ^ j * 2 ^ j * ‖1 - fourier 1 x‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        ring

lemma dich (j k : ℕ) (x : AddCircle (1 : ℝ)) :
    (2 : ℝ) ^ j / 2 ≤ ‖Dk j x‖ ∨ ‖Dk k x‖ ≤ 4 * 2 ^ j := by
  have mpos : (0 : ℝ) < 2 ^ j := by positivity
  by_cases hw : ‖1 - fourier 1 x‖ < 1 / (2 * 2 ^ j)
  · left
    have h1 : ‖1 - fourier 1 x‖ * (2 * 2 ^ j) < 1 := (lt_div_iff₀ (by positivity)).1 hw
    have h2 := near j x
    have h3 : ‖((2 : ℂ) ^ j)‖ - ‖Dk j x‖ ≤ ‖Dk j x - 2 ^ j‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le _ _
    have h4 : ‖((2 : ℂ) ^ j)‖ = 2 ^ j := by simp
    rw [h4] at h3
    nlinarith [mul_pos mpos (sub_pos.2 h1)]
  · right
    have h1 := kernel k x
    have h2 := mul_le_mul_of_nonneg_left (not_lt.1 hw) (norm_nonneg (Dk k x))
    have h3 : ‖Dk k x‖ * (1 / (2 * 2 ^ j)) ≤ 2 := h2.trans h1
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h3
    linarith

lemma pars (k : ℕ) : ∫ x, ‖Dk k x‖ ^ 2 ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) = 2 ^ k := by
  have hc : ∀ x : AddCircle (1 : ℝ), ((‖Dk k x‖ ^ 2 : ℝ) : ℂ)
      = ∑ i ∈ Finset.range (2 ^ k), fourier (-(i : ℤ)) x • Dk k x := by
    intro x
    rw [← Finset.sum_smul]
    have h : ∑ i ∈ Finset.range (2 ^ k), (fourier (-(i : ℤ)) x : ℂ)
        = (starRingEnd ℂ) (Dk k x) := by
      unfold Dk poly
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [one_mul, fourier_neg]
    rw [h, smul_eq_mul, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h1 : ∫ x, ((‖Dk k x‖ ^ 2 : ℝ) : ℂ) ∂(haarAddCircle : Measure (AddCircle (1 : ℝ)))
      = (2 ^ k : ℂ) := by
    rw [show (fun x : AddCircle (1 : ℝ) => ((‖Dk k x‖ ^ 2 : ℝ) : ℂ))
      = fun x => ∑ i ∈ Finset.range (2 ^ k), fourier (-(i : ℤ)) x • Dk k x from funext hc]
    rw [integral_finset_sum (Finset.range (2 ^ k))
      (f := fun i => fun x : AddCircle (1 : ℝ) => fourier (-(i : ℤ)) x • Dk k x) (fun i _ => int_cont
      ((fourier (-(i : ℤ))).continuous.smul (show Continuous (Dk k) from poly_cont _ k)))]
    have h2 : ∀ i ∈ Finset.range (2 ^ k),
        ∫ x, fourier (-(i : ℤ)) x • Dk k x ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) = 1 := by
      intro i hi
      change fourierCoeff (poly (fun _ => 1) k) (i : ℤ) = 1
      rw [coeffN]
      simp [Finset.mem_range.1 hi]
    rw [Finset.sum_congr rfl h2]
    simp
  have h3 := integral_ofReal (μ := (haarAddCircle : Measure (AddCircle (1 : ℝ)))) (𝕜 := ℂ)
    (f := fun x : AddCircle (1 : ℝ) => ‖Dk k x‖ ^ 2)
  have h4 : ((∫ x, ‖Dk k x‖ ^ 2 ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) : ℝ) : ℂ)
      = (2 : ℂ) ^ k := h3.symm.trans h1
  exact_mod_cast h4

/-- real-exponent moment of the kernel -/
noncomputable def J (q : ℝ) (k : ℕ) : ℝ :=
  ∫ x, ‖Dk k x‖ ^ q ∂(haarAddCircle : Measure (AddCircle (1 : ℝ)))

lemma Dk_cont (k : ℕ) : Continuous (Dk k) := poly_cont _ k

lemma J_two (k : ℕ) : J 2 k = 2 ^ k := by
  unfold J
  simp_rw [Real.rpow_two]
  exact pars k

lemma pw (q r : ℝ) (hq : 0 < q) (hqr : q < r) (j k : ℕ) (x : AddCircle (1 : ℝ)) (lam : ℝ)
    (hl : 0 < lam) :
    ‖Dk k x‖ ^ q ≤ lam ^ (q - r) * ‖Dk k x‖ ^ r
      + (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ) + (4 * 2 ^ j) ^ q := by
  have hu := norm_nonneg (Dk k x)
  have hv := norm_nonneg (Dk j x)
  have mpos : (0 : ℝ) < 2 ^ j := by positivity
  have t1 : 0 ≤ lam ^ (q - r) * ‖Dk k x‖ ^ r := by positivity
  have t2 : 0 ≤ (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ) := by positivity
  have t3 : 0 ≤ (4 * (2 : ℝ) ^ j) ^ q := by positivity
  rcases dich j k x with h | h
  · have h4 : lam ^ q ≤ (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      have h0 := mul_le_mul h h (by positivity) hv
      have h5 : ((2 : ℝ) ^ j) ^ 2 ≤ 4 * ‖Dk j x‖ ^ 2 := by nlinarith
      have lq : 0 < lam ^ q := Real.rpow_pos_of_pos hl _
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h5 lq.le]
    by_cases hul : ‖Dk k x‖ ≤ lam
    · have := Real.rpow_le_rpow hu hul hq.le
      linarith
    · have hul' := not_le.1 hul
      have hu0 : 0 < ‖Dk k x‖ := lt_trans hl hul'
      have e1 : ‖Dk k x‖ ^ r = ‖Dk k x‖ ^ q * ‖Dk k x‖ ^ (r - q) := by
        rw [← Real.rpow_add hu0]
        congr 1
        ring
      have e2 : lam ^ (q - r) = (lam ^ (r - q))⁻¹ := by
        rw [← Real.rpow_neg hl.le]
        congr 1
        ring
      have e3 : lam ^ (r - q) ≤ ‖Dk k x‖ ^ (r - q) :=
        Real.rpow_le_rpow hl.le hul'.le (by linarith)
      have e4 : 0 < lam ^ (r - q) := Real.rpow_pos_of_pos hl _
      have e5 : 1 ≤ (lam ^ (r - q))⁻¹ * ‖Dk k x‖ ^ (r - q) := by
        rw [inv_mul_eq_div, le_div_iff₀ e4]
        linarith
      have e6 : ‖Dk k x‖ ^ q ≤ lam ^ (q - r) * ‖Dk k x‖ ^ r := by
        rw [e1, e2]
        calc ‖Dk k x‖ ^ q = ‖Dk k x‖ ^ q * 1 := (mul_one _).symm
          _ ≤ ‖Dk k x‖ ^ q * ((lam ^ (r - q))⁻¹ * ‖Dk k x‖ ^ (r - q)) :=
              mul_le_mul_of_nonneg_left e5 (Real.rpow_nonneg hu _)
          _ = _ := by ring
      linarith
  · have := Real.rpow_le_rpow hu h hq.le
    linarith

lemma integ (q r : ℝ) (hq : 0 < q) (hqr : q < r) (j k : ℕ) (lam : ℝ) (hl : 0 < lam) :
    J q k ≤ lam ^ (q - r) * J r k + lam ^ q * 4 / 2 ^ j + (4 * 2 ^ j) ^ q := by
  have hr : 0 < r := by linarith
  have ic : ∀ (e : ℝ) (_ : 0 < e) (i : ℕ),
      Integrable (fun x => ‖Dk i x‖ ^ e) (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
    fun e he i => int_cont ((Dk_cont i).norm.rpow_const (fun _ => Or.inr he.le))
  have hA : Integrable (fun x => lam ^ (q - r) * ‖Dk k x‖ ^ r)
      (haarAddCircle : Measure (AddCircle (1 : ℝ))) := (ic r hr k).const_mul _
  have hB : Integrable (fun x => (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ))
      (haarAddCircle : Measure (AddCircle (1 : ℝ))) := (ic 2 two_pos j).const_mul _
  have hAB : Integrable (fun x => lam ^ (q - r) * ‖Dk k x‖ ^ r
      + (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ))
      (haarAddCircle : Measure (AddCircle (1 : ℝ))) := hA.add hB
  have hc3 : Integrable (fun _ : AddCircle (1 : ℝ) => (4 * (2 : ℝ) ^ j) ^ q)
      (haarAddCircle : Measure (AddCircle (1 : ℝ))) := integrable_const _
  have h := integral_mono (ic q hq k) (hAB.add hc3) (fun x => pw q r hq hqr j k x lam hl)
  have h' : J q k ≤ ∫ x, (lam ^ (q - r) * ‖Dk k x‖ ^ r
      + (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ) + (4 * (2 : ℝ) ^ j) ^ q)
      ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) := h
  have e : ∫ x, (lam ^ (q - r) * ‖Dk k x‖ ^ r
      + (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * ‖Dk j x‖ ^ (2 : ℝ) + (4 * (2 : ℝ) ^ j) ^ q)
      ∂(haarAddCircle : Measure (AddCircle (1 : ℝ)))
      = lam ^ (q - r) * J r k + (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * J 2 j + (4 * 2 ^ j) ^ q := by
    rw [integral_add hAB hc3, integral_add hA hB, integral_const_mul, integral_const_mul,
      integral_const]
    simp [J]
  rw [e, J_two] at h'
  have e2 : (lam ^ q * 4 / ((2 : ℝ) ^ j) ^ 2) * 2 ^ j = lam ^ q * 4 / 2 ^ j := by
    field_simp
  rw [e2] at h'
  exact h'

lemma pn_to_int (p C : ℝ) (hp : 0 < p) (hC : 0 ≤ C) (f g : AddCircle (1 : ℝ) → ℂ)
    (h : OMA.S_mo_366626.pNorm p g ≤ C * OMA.S_mo_366626.pNorm p f) :
    ∫ x, ‖g x‖ ^ p ∂haarAddCircle ≤ C ^ p * ∫ x, ‖f x‖ ^ p ∂haarAddCircle := by
  have If : 0 ≤ ∫ x, ‖f x‖ ^ p ∂haarAddCircle :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  have Ig : 0 ≤ ∫ x, ‖g x‖ ^ p ∂haarAddCircle :=
    integral_nonneg fun x => Real.rpow_nonneg (norm_nonneg _) _
  unfold OMA.S_mo_366626.pNorm at h
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg Ig _) h hp.le
  rw [Real.mul_rpow hC (Real.rpow_nonneg If _), ← Real.rpow_mul Ig, ← Real.rpow_mul If,
    one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one] at h2
  exact h2

lemma small (e K : ℝ) (he : e < 0) (hK : 0 ≤ K) : ∃ c : ℝ, 0 < c ∧ c ^ e * K ≤ 1 / 4 := by
  refine ⟨(4 * K + 1) ^ (-1 / e), Real.rpow_pos_of_pos (by linarith) _, ?_⟩
  rw [← Real.rpow_mul (by linarith), div_mul_cancel₀ _ he.ne, Real.rpow_neg_one,
    inv_mul_le_iff₀ (by linarith)]
  linarith

lemma alg (c M e : ℝ) (hc : 0 < c) (hM : 0 < M) :
    (c * M ^ (1 / 2 : ℝ)) ^ e = c ^ e * M ^ (e / 2) := by
  rw [Real.mul_rpow hc.le (Real.rpow_nonneg hM.le _), ← Real.rpow_mul hM.le]
  congr 2
  ring

lemma sq_rpow (z : ℂ) (p : ℝ) : ‖z‖ ^ p = (‖z‖ ^ 2) ^ (p / 2) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
  congr 1
  push_cast
  ring

end OMA.P_mo_366626

open MeasureTheory AddCircle OMA.P_mo_366626 in
theorem OMA.solution : type_of% @OMA.S_mo_366626.main := by
  intro p hp hex
  obtain ⟨C, hC, H⟩ := hex
  by_contra hne
  have hp0 : 0 < p := by linarith
  have one : ∀ n : ℕ, (fun _ : ℕ => (1 : ℂ)) n = 1 ∨ (fun _ : ℕ => (1 : ℂ)) n = -1 :=
    fun _ => Or.inl rfl
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 2 * C ^ p := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    obtain ⟨c, hc, hcK⟩ := small (p - 2) K (by linarith) hK0
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (16 * K * c ^ p) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨R, hR⟩ : ∃ R : ℝ, R = K * (4 * (2 : ℝ) ^ j) ^ p := ⟨_, rfl⟩
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((2 * R + 1) ^ 2) (one_lt_two : (1 : ℝ) < 2)
    have hM : (0 : ℝ) < 2 ^ k := by positivity
    have hm : (0 : ℝ) < 2 ^ j := by positivity
    obtain ⟨a, b, ha, hb, hab⟩ := PQ_coeff k
    have hP : ∫ x, ‖poly a k x‖ ^ p ∂haarAddCircle ≤ C ^ p * J p k :=
      pn_to_int p C hp0 hC (poly (fun _ => 1) k) (poly a k) (key p C H (fun _ => 1) a one ha k)
    have hQ : ∫ x, ‖poly b k x‖ ^ p ∂haarAddCircle ≤ C ^ p * J p k :=
      pn_to_int p C hp0 hC (poly (fun _ => 1) k) (poly b k) (key p C H (fun _ => 1) b one hb k)
    obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = ((2 : ℝ) ^ k) ^ (p / 2) := ⟨_, rfl⟩
    have Ypos : 0 ≤ Y := by rw [hY]; positivity
    have hlow : Y ≤ ∫ x, ‖poly a k x‖ ^ p ∂haarAddCircle + ∫ x, ‖poly b k x‖ ^ p ∂haarAddCircle := by
      have hpt : ∀ x, Y ≤ ‖poly a k x‖ ^ p + ‖poly b k x‖ ^ p := by
        intro x
        have hs := PQ_sq k x
        rw [(hab x).1, (hab x).2, pow_succ] at hs
        have na : 0 ≤ ‖poly a k x‖ ^ p := by positivity
        have nb : 0 ≤ ‖poly b k x‖ ^ p := by positivity
        rw [hY]
        by_cases hc' : (2 : ℝ) ^ k ≤ ‖poly a k x‖ ^ 2
        · have := Real.rpow_le_rpow hM.le hc' (by linarith : 0 ≤ p / 2)
          rw [← sq_rpow] at this
          linarith
        · have hc'' : (2 : ℝ) ^ k ≤ ‖poly b k x‖ ^ 2 := by nlinarith
          have := Real.rpow_le_rpow hM.le hc'' (by linarith : 0 ≤ p / 2)
          rw [← sq_rpow] at this
          linarith
      have ia : Integrable (fun x => ‖poly a k x‖ ^ p) (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
        int_cont ((poly_cont a k).norm.rpow_const fun _ => Or.inr hp0.le)
      have ib : Integrable (fun x => ‖poly b k x‖ ^ p) (haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
        int_cont ((poly_cont b k).norm.rpow_const fun _ => Or.inr hp0.le)
      calc Y = ∫ _x, Y ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) := by simp
        _ ≤ ∫ x, (‖poly a k x‖ ^ p + ‖poly b k x‖ ^ p) ∂haarAddCircle :=
            integral_mono (integrable_const _) (ia.add ib) hpt
        _ = _ := integral_add ia ib
    have h3 := integ p 2 hp0 hlt j k (c * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) (by positivity)
    rw [J_two, alg c _ (p - 2) hc hM, alg c _ p hc hM, ← hY] at h3
    have e1 : ((2 : ℝ) ^ k) ^ ((p - 2) / 2) * (2 : ℝ) ^ k = Y := by
      have := Real.rpow_add hM ((p - 2) / 2) 1
      rw [Real.rpow_one] at this
      rw [← this, hY]
      congr 1
      ring
    have hYJ : Y ≤ K * J p k := by rw [hK]; linarith
    have h7 : K * (c ^ (p - 2) * ((2 : ℝ) ^ k) ^ ((p - 2) / 2) * 2 ^ k) = (c ^ (p - 2) * K) * Y := by
      rw [← e1]
      ring
    have h8 : K * (c ^ p * Y * 4 / 2 ^ j) ≤ (1 / 4) * Y := by
      rw [show K * (c ^ p * Y * 4 / 2 ^ j) = (4 * K * c ^ p * Y) / 2 ^ j by ring, div_le_iff₀ hm]
      nlinarith [mul_le_mul_of_nonneg_left hj.le Ypos]
    have h9 : (c ^ (p - 2) * K) * Y ≤ (1 / 4) * Y := mul_le_mul_of_nonneg_right hcK Ypos
    have h10 : K * J p k ≤ (c ^ (p - 2) * K) * Y + K * (c ^ p * Y * 4 / 2 ^ j) + R := by
      calc K * J p k ≤ K * (c ^ (p - 2) * ((2 : ℝ) ^ k) ^ ((p - 2) / 2) * 2 ^ k
            + c ^ p * Y * 4 / 2 ^ j + (4 * 2 ^ j) ^ p) := mul_le_mul_of_nonneg_left h3 hK0
        _ = _ := by rw [← h7, hR]; ring
    have hY1 : ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) ≤ Y := by
      rw [hY]
      exact Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
    have hsq : 2 * R + 1 < ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.lt_sqrt_of_sq_lt hk
    linarith
  · obtain ⟨K, hK⟩ : ∃ K : ℝ, K = C ^ p * (2 : ℝ) ^ (p / 2) := ⟨_, rfl⟩
    have hK0 : 0 ≤ K := by rw [hK]; positivity
    obtain ⟨c, hc, hcK⟩ := small (2 - p) K (by linarith) hK0
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt (16 * c ^ 2) (one_lt_two : (1 : ℝ) < 2)
    obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * (4 * (2 : ℝ) ^ j) ^ 2) (one_lt_two : (1 : ℝ) < 2)
    have hM : (0 : ℝ) < 2 ^ k := by positivity
    have hm : (0 : ℝ) < 2 ^ j := by positivity
    obtain ⟨a, b, ha, hb, hab⟩ := PQ_coeff k
    have h1 : J p k ≤ C ^ p * ∫ x, ‖poly a k x‖ ^ p ∂haarAddCircle :=
      pn_to_int p C hp0 hC (poly a k) (poly (fun _ => 1) k) (key p C H a (fun _ => 1) ha one k)
    have h2 : ∫ x, ‖poly a k x‖ ^ p ∂haarAddCircle ≤ (2 * 2 ^ k) ^ (p / 2) := by
      have hpt : ∀ x, ‖poly a k x‖ ^ p ≤ (2 * (2 : ℝ) ^ k) ^ (p / 2) := by
        intro x
        have hs := PQ_sq k x
        rw [(hab x).1, pow_succ] at hs
        rw [sq_rpow]
        refine Real.rpow_le_rpow (sq_nonneg _) ?_ (by linarith)
        have := mul_self_nonneg ‖(PQ k x).2‖
        nlinarith
      calc ∫ x, ‖poly a k x‖ ^ p ∂haarAddCircle
          ≤ ∫ _x, (2 * (2 : ℝ) ^ k) ^ (p / 2) ∂(haarAddCircle : Measure (AddCircle (1 : ℝ))) :=
            integral_mono (int_cont ((poly_cont a k).norm.rpow_const fun _ => Or.inr hp0.le))
              (integrable_const _) hpt
        _ = _ := by simp
    have h3 := integ 2 p two_pos hgt j k (c * ((2 : ℝ) ^ k) ^ (1 / 2 : ℝ)) (by positivity)
    rw [J_two, alg c _ (2 - p) hc hM, alg c _ 2 hc hM] at h3
    have e1 : ((2 : ℝ) ^ k) ^ ((2 - p) / 2) * ((2 : ℝ) ^ k) ^ (p / 2) = 2 ^ k := by
      rw [← Real.rpow_add hM]
      have : (2 - p) / 2 + p / 2 = 1 := by ring
      rw [this, Real.rpow_one]
    have e2 : (2 * (2 : ℝ) ^ k) ^ (p / 2) = 2 ^ (p / 2) * ((2 : ℝ) ^ k) ^ (p / 2) :=
      Real.mul_rpow two_pos.le hM.le
    have e3 : ((2 : ℝ) ^ k) ^ ((2 : ℝ) / 2) = 2 ^ k := by
      rw [show (2 : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
    rw [e3, Real.rpow_two, Real.rpow_two] at h3
    have h4 : c ^ (2 - p) * ((2 : ℝ) ^ k) ^ ((2 - p) / 2) * J p k ≤ (c ^ (2 - p) * K) * 2 ^ k := by
      have hJ : J p k ≤ K * ((2 : ℝ) ^ k) ^ (p / 2) := by
        calc J p k ≤ C ^ p * (2 * 2 ^ k) ^ (p / 2) :=
              h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
          _ = _ := by rw [e2, hK]; ring
      have pos : 0 ≤ c ^ (2 - p) * ((2 : ℝ) ^ k) ^ ((2 - p) / 2) := by positivity
      calc c ^ (2 - p) * ((2 : ℝ) ^ k) ^ ((2 - p) / 2) * J p k
          ≤ c ^ (2 - p) * ((2 : ℝ) ^ k) ^ ((2 - p) / 2) * (K * ((2 : ℝ) ^ k) ^ (p / 2)) :=
            mul_le_mul_of_nonneg_left hJ pos
        _ = c ^ (2 - p) * K * (((2 : ℝ) ^ k) ^ ((2 - p) / 2) * ((2 : ℝ) ^ k) ^ (p / 2)) := by ring
        _ = _ := by rw [e1]
    have h5 : c ^ 2 * 2 ^ k * 4 / 2 ^ j ≤ (1 / 4) * 2 ^ k := by
      rw [div_le_iff₀ hm]
      nlinarith [mul_le_mul_of_nonneg_left hj.le hM.le]
    have h6 : (c ^ (2 - p) * K) * 2 ^ k ≤ (1 / 4) * 2 ^ k := mul_le_mul_of_nonneg_right hcK hM.le
    linarith
