import OMAStatements.S_oeis_a059269
import Mathlib

namespace OMA.P_oeis_a059269

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def sqi (d : ℕ) : ℝ := if Squarefree d then 1 else 0

lemma fact_ab {a b k : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b ^ k).factorization p = a.factorization p + k * b.factorization p := by
  rw [Nat.factorization_mul ha (pow_ne_zero k hb), Nat.factorization_pow]; simp

lemma key {k a b : ℕ} (hk : 2 ≤ k) (ha : Squarefree a) (hb : b ≠ 0) (p : ℕ) :
    a.factorization p = (a * b ^ k).factorization p % k ∧
      b.factorization p = (a * b ^ k).factorization p / k := by
  have h1 := (Nat.squarefree_iff_factorization_le_one ha.ne_zero).1 ha p
  rw [fact_ab ha.ne_zero hb]
  constructor
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega)]; simp

lemma uniq {k a1 b1 a2 b2 : ℕ} (hk : 2 ≤ k) (h1 : Squarefree a1) (h2 : Squarefree a2)
    (hb1 : b1 ≠ 0) (hb2 : b2 ≠ 0) (h : a1 * b1 ^ k = a2 * b2 ^ k) : a1 = a2 ∧ b1 = b2 := by
  constructor
  · apply Nat.eq_of_factorization_eq h1.ne_zero h2.ne_zero
    intro p; rw [(key hk h1 hb1 p).1, (key hk h2 hb2 p).1, h]
  · apply Nat.eq_of_factorization_eq hb1 hb2
    intro p; rw [(key hk h1 hb1 p).2, (key hk h2 hb2 p).2, h]

lemma fwd {k a b : ℕ} (hk : 2 ≤ k) (ha : Squarefree a) (hb : b ≠ 0) (p : ℕ) :
    (a * b ^ k).factorization p % k ≤ 1 := by
  rw [← (key hk ha hb p).1]
  exact (Nat.squarefree_iff_factorization_le_one ha.ne_zero).1 ha p

lemma exists_dec {k m : ℕ} (hm : m ≠ 0) (h : ∀ p, m.factorization p % k ≤ 1) :
    ∃ a b, Squarefree a ∧ b ≠ 0 ∧ m = a * b ^ k := by
  let fb : ℕ →₀ ℕ := Finsupp.mapRange (fun e => e / k) (by simp) m.factorization
  let b := fb.prod (· ^ ·)
  have hsupp : ∀ p ∈ fb.support, p.Prime := by
    intro p hp
    have := Finsupp.support_mapRange hp
    exact Nat.prime_of_mem_primeFactors this
  have hfb : b.factorization = fb := Nat.prod_pow_factorization_eq_self hsupp
  have hb0 : b ≠ 0 := by
    apply Nat.pos_iff_ne_zero.1
    exact Finset.prod_pos (fun p hp => pow_pos (hsupp p hp).pos _)
  have hdvd : b ^ k ∣ m := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hb0) hm, Nat.factorization_pow, hfb]
    intro p
    simp only [Finsupp.smul_apply, smul_eq_mul, fb, Finsupp.mapRange_apply]
    exact Nat.mul_div_le _ _
  have ha0 : m / b ^ k ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdvd) (by positivity)).ne'
  refine ⟨m / b ^ k, b, ?_, hb0, (Nat.div_mul_cancel hdvd).symm⟩
  rw [Nat.squarefree_iff_factorization_le_one ha0, Nat.factorization_div hdvd,
    Nat.factorization_pow, hfb]
  intro p
  simp only [Finsupp.tsub_apply, Finsupp.smul_apply, smul_eq_mul, fb, Finsupp.mapRange_apply]
  have h1 := Nat.mod_add_div (m.factorization p) k
  have h2 := h p
  generalize k * (m.factorization p / k) = t at h1 ⊢
  omega

open scoped Classical in
lemma ind_sum {k m N : ℕ} (hk : 2 ≤ k) (hm : m ≠ 0) (hmN : m ≤ N) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d ^ k ∣ m), sqi (m / d ^ k) =
      if (∀ p, m.factorization p % k ≤ 1) then 1 else 0 := by
  unfold sqi
  rw [Finset.sum_boole]
  split_ifs with hc
  · obtain ⟨a, b, ha, hb0, hab⟩ := exists_dec hm hc
    have hcard : ((Icc 1 N).filter (fun d => d ^ k ∣ m)).filter
        (fun d => Squarefree (m / d ^ k)) = {b} := by
      ext d
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨⟨h1, _⟩, h3⟩, h4⟩
        have he : m / d ^ k * d ^ k = a * b ^ k := by rw [Nat.div_mul_cancel h3, hab]
        exact (uniq hk h4 ha (by omega) hb0 he).2
      · rintro rfl
        have hbk : d ^ k ∣ m := ⟨a, by rw [hab]; ring⟩
        refine ⟨⟨⟨Nat.pos_of_ne_zero hb0, ?_⟩, hbk⟩, ?_⟩
        · exact (Nat.le_self_pow (by omega) d).trans ((Nat.le_of_dvd (by omega) hbk).trans hmN)
        · rw [hab, Nat.mul_div_cancel _ (by positivity)]; exact ha
    rw [hcard]; simp
  · have : ((Icc 1 N).filter (fun d => d ^ k ∣ m)).filter
        (fun d => Squarefree (m / d ^ k)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd hsq
      simp only [mem_filter, mem_Icc] at hd
      apply hc
      intro p
      have := fwd hk hsq (b := d) (by omega) p
      rwa [Nat.div_mul_cancel hd.2] at this
    rw [this]; simp

lemma mu_sum {m N : ℕ} (hm : m ≠ 0) (hmN : m ≤ N) :
    ∑ d ∈ (Icc 1 N).filter (fun d => d ^ 2 ∣ m), (μ d : ℝ) = if Squarefree m then 1 else 0 := by
  obtain ⟨a, c, ha0, hc0, hca, ha⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hm)
  have hdiv : ∀ d, d ≠ 0 → (d ^ 2 ∣ m ↔ d ∣ c) := by
    intro d hd
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero _ hd) hm,
      ← Nat.factorization_le_iff_dvd hd hc0.ne', Finsupp.le_def, Finsupp.le_def]
    have hf : ∀ p, m.factorization p = a.factorization p + 2 * c.factorization p := by
      intro p; rw [← hca, mul_comm]; exact fact_ab ha0.ne' hc0.ne' p
    have hle := (Nat.squarefree_iff_factorization_le_one ha0.ne').1 ha
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    constructor
    · intro h p; have := h p; have := hle p; rw [hf] at *; omega
    · intro h p; have := h p; have := hle p; rw [hf]; omega
  have hset : (Icc 1 N).filter (fun d => d ^ 2 ∣ m) = c.divisors := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨(hdiv d (by omega)).1 h3, hc0.ne'⟩
    · rintro ⟨h1, _⟩
      have hd : d ≠ 0 := by rintro rfl; simp at h1; omega
      refine ⟨⟨Nat.pos_of_ne_zero hd, ?_⟩, (hdiv d hd).2 h1⟩
      have : c ≤ m := by
        rw [← hca]; exact (Nat.le_self_pow (by norm_num) c).trans (Nat.le_mul_of_pos_right _ ha0)
      exact (Nat.le_of_dvd hc0 h1).trans (this.trans hmN)
  rw [hset]
  have h := congrArg (fun f => f c) (coe_moebius_mul_coe_zeta (R := ℝ))
  simp only [coe_mul_zeta_apply, intCoe_apply, one_apply] at h
  rw [h]
  have : Squarefree m ↔ c = 1 := by
    constructor
    · intro hs
      exact Nat.isUnit_iff.1 (hs c ⟨a, by rw [← hca]; ring⟩)
    · rintro rfl; rw [← hca]; simpa using ha
  by_cases hc : c = 1
  · simp [hc, this.2 hc]
  · simp [hc, mt this.1 hc]

end OMA.P_oeis_a059269

namespace OMA.P_oeis_a059269

open Finset Filter Topology

lemma swap (k : ℕ) (w v : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => d ^ k ∣ m), w d * v (m / d ^ k) =
      ∑ d ∈ Icc 1 N, w d * ∑ j ∈ Icc 1 (N / d ^ k), v j := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd1 : 1 ≤ d := (mem_Icc.1 hd).1
  have hq : 0 < d ^ k := by positivity
  rw [← Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_nbij' (fun m => m / d ^ k) (fun j => j * d ^ k) ?_ ?_ ?_ ?_ ?_
  · intro m hm
    simp only [mem_filter, mem_Icc] at hm ⊢
    exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hm.2) hq, Nat.div_le_div_right hm.1.2⟩
  · intro j hj
    simp only [mem_filter, mem_Icc] at hj ⊢
    exact ⟨⟨Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by omega) hq.ne'),
      (Nat.le_div_iff_mul_le hq).1 hj.2⟩, Dvd.intro_left _ rfl⟩
  · intro m hm
    simp only [mem_filter] at hm
    exact Nat.div_mul_cancel hm.2
  · intro j _
    exact Nat.mul_div_cancel j hq
  · intro m _; rfl

lemma lim_div {A : ℕ → ℝ} {α : ℝ} (hlim : Tendsto (fun x : ℕ => A x / x) atTop (𝓝 α))
    {q : ℕ} (hq : 0 < q) : Tendsto (fun N : ℕ => A (N / q) / N) atTop (𝓝 (α / q)) := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h1 : Tendsto (fun N : ℕ => N / q) atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    exact ⟨b * q, fun a ha => (Nat.le_div_iff_mul_le hq).2 ha⟩
  have h2 : Tendsto (fun N : ℕ => ((N / q : ℕ) : ℝ) / N) atTop (𝓝 (1 / q)) := by
    have hlow : Tendsto (fun N : ℕ => 1 / (q : ℝ) - 1 / N) atTop (𝓝 (1 / q)) := by
      simpa using (tendsto_const_nhds (x := 1 / (q : ℝ))).sub tendsto_one_div_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      have hdm := Nat.div_add_mod N q
      have hml := Nat.mod_lt N hq
      have hc : (N : ℝ) < q * ((N / q : ℕ) : ℝ) + q := by
        have : N < q * (N / q) + q := by omega
        exact_mod_cast this
      have : (N : ℝ) / q - 1 ≤ ((N / q : ℕ) : ℝ) := by
        rw [sub_le_iff_le_add, div_le_iff₀ hqR]; linarith
      calc 1 / (q : ℝ) - 1 / N = ((N : ℝ) / q - 1) / N := by field_simp
        _ ≤ _ := by gcongr
    · filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
      calc ((N / q : ℕ) : ℝ) / N ≤ ((N : ℝ) / q) / N := by gcongr; exact Nat.cast_div_le
        _ = 1 / q := by field_simp
  have h3 := (hlim.comp h1).mul h2
  rw [show α / q = α * (1 / q) by ring]
  refine h3.congr' ?_
  filter_upwards [eventually_ge_atTop q] with N hN
  simp only [Function.comp]
  have hM : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast Nat.div_pos hN hq
  field_simp

lemma tann {A : ℕ → ℝ} {α C : ℝ} (hC : 0 ≤ C) (hA0 : A 0 = 0) (hAC : ∀ x, |A x| ≤ C * x)
    (hlim : Tendsto (fun x : ℕ => A x / x) atTop (𝓝 α)) {w : ℕ → ℝ} (hw : ∀ d, |w d| ≤ 1)
    {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun N : ℕ => (∑ d ∈ Icc 1 N, w d * A (N / d ^ k)) / N) atTop
      (𝓝 (∑' d : ℕ, α * (w d / (d : ℝ) ^ k))) := by
  set f : ℕ → ℕ → ℝ := fun N d => w d * A (N / d ^ k) / N with hf
  have hk0 : k ≠ 0 := by omega
  have heq : ∀ N, (∑ d ∈ Icc 1 N, w d * A (N / d ^ k)) / N = ∑' d, f N d := by
    intro N
    rw [tsum_eq_sum (s := Icc 1 N)]
    · rw [Finset.sum_div]
    · intro d hd
      simp only [mem_Icc, not_and_or, not_le] at hd
      have : N / d ^ k = 0 := by
        rcases hd with h | h
        · have : d = 0 := by omega
          subst this; simp [zero_pow hk0]
        · exact Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.le_self_pow hk0 d))
      simp only [f, this, hA0]; simp
  refine (tendsto_congr heq).2 ?_
  apply tendsto_tsum_of_dominated_convergence (bound := fun d : ℕ => C * (1 / (d : ℝ) ^ k))
  · exact (Real.summable_one_div_nat_pow.2 (by omega)).mul_left C
  · intro d
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [f, zero_pow hk0, hA0]
    · have h2 := (lim_div hlim (q := d ^ k) (by positivity)).const_mul (w d)
      convert h2 using 1
      · ext N; simp only [f]; ring_nf
      · push_cast; ring_nf
  · filter_upwards [eventually_ge_atTop 1] with N hN d
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    simp only [f, Real.norm_eq_abs]
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [zero_pow hk0, hA0]
    have hdR : (0 : ℝ) < (d : ℝ) ^ k := by positivity
    rw [abs_div, abs_mul, abs_of_pos hNpos]
    have hM : (((N / d ^ k : ℕ)) : ℝ) ≤ (N : ℝ) / (d : ℝ) ^ k := by
      have := Nat.cast_div_le (m := N) (n := d ^ k) (α := ℝ); push_cast at this; exact this
    calc |w d| * |A (N / d ^ k)| / N ≤ 1 * (C * ((N / d ^ k : ℕ) : ℝ)) / N := by
          gcongr
          · exact hw d
          · exact hAC _
      _ ≤ 1 * (C * ((N : ℝ) / (d : ℝ) ^ k)) / N := by gcongr
      _ = C * (1 / (d : ℝ) ^ k) := by field_simp

end OMA.P_oeis_a059269

namespace OMA.P_oeis_a059269

open Finset Filter Topology ArithmeticFunction
open scoped ArithmeticFunction.Moebius

noncomputable def Q (n : ℕ) : ℝ := ∑ j ∈ Icc 1 n, sqi j

lemma sqi_nonneg (j : ℕ) : 0 ≤ sqi j := by unfold sqi; split_ifs <;> norm_num

lemma sqi_le (j : ℕ) : sqi j ≤ 1 := by unfold sqi; split_ifs <;> norm_num

lemma Q_zero : Q 0 = 0 := by simp [Q]

lemma Q_bound (x : ℕ) : |Q x| ≤ 1 * x := by
  unfold Q
  rw [abs_of_nonneg (Finset.sum_nonneg fun j _ => sqi_nonneg j), one_mul]
  calc ∑ j ∈ Icc 1 x, sqi j ≤ ∑ j ∈ Icc 1 x, (1 : ℝ) := Finset.sum_le_sum fun j _ => sqi_le j
    _ = x := by simp

noncomputable def c2 : ℝ := ∑' d : ℕ, 1 * ((μ d : ℝ) / (d : ℝ) ^ 2)

lemma lim1 : Tendsto (fun N : ℕ => Q N / N) atTop (𝓝 c2) := by
  have hQ : ∀ N, Q N = ∑ d ∈ Icc 1 N, (μ d : ℝ) * ∑ j ∈ Icc 1 (N / d ^ 2), (1 : ℝ) := by
    intro N
    rw [← swap 2 (fun d => (μ d : ℝ)) (fun _ => (1 : ℝ)) N, Q]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    simp only [mul_one]
    rw [mu_sum (by omega) hm'.2]; rfl
  have hA : ∀ x : ℕ, ∑ j ∈ Icc 1 x, (1 : ℝ) = x := by intro x; simp
  have hlim : Tendsto (fun x : ℕ => (∑ j ∈ Icc 1 x, (1 : ℝ)) / x) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with x hx
    rw [hA]; have : (0 : ℝ) < x := by exact_mod_cast hx
    field_simp
  have := tann (A := fun x => ∑ j ∈ Icc 1 x, (1 : ℝ)) (C := 1) zero_le_one (by simp)
    (fun x => by rw [hA, abs_of_nonneg (Nat.cast_nonneg _), one_mul]) hlim
    (w := fun d => (μ d : ℝ)) (fun d => by exact_mod_cast abs_moebius_le_one) (k := 2) le_rfl
  refine (tendsto_congr fun N => ?_).2 this
  rw [hQ]

lemma tendsto_self_div : Tendsto (fun N : ℕ => (N : ℝ) / N) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have : (0 : ℝ) < x := by exact_mod_cast hx
  field_simp

lemma c2_eq : c2 = 6 / Real.pi ^ 2 := by
  have hN : ∀ N : ℕ, (N : ℝ) = ∑ d ∈ Icc 1 N, (fun _ => (1 : ℝ)) d * Q (N / d ^ 2) := by
    intro N
    simp only [Q]
    rw [← swap 2 (fun _ => (1 : ℝ)) sqi N]
    have : ∀ m ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => d ^ 2 ∣ m),
        (fun _ => (1 : ℝ)) d * sqi (m / d ^ 2) = 1 := by
      intro m hm
      have hm' := mem_Icc.1 hm
      simp only [one_mul]
      rw [ind_sum le_rfl (by omega) hm'.2, if_pos]
      intro p; have := Nat.mod_lt (m.factorization p) two_pos; omega
    rw [Finset.sum_congr rfl this]; simp
  have h2 := tann (A := Q) (C := 1) zero_le_one Q_zero Q_bound lim1
    (w := fun _ => (1 : ℝ)) (fun d => by simp) (k := 2) le_rfl
  have h3 : Tendsto (fun N : ℕ => (N : ℝ) / N) atTop
      (𝓝 (∑' d : ℕ, c2 * ((fun _ => (1 : ℝ)) d / (d : ℝ) ^ 2))) :=
    (tendsto_congr fun N => by rw [← hN]).1 h2
  have h4 := tendsto_nhds_unique h3 tendsto_self_div
  simp only [] at h4
  rw [tsum_mul_left, hasSum_zeta_two.tsum_eq] at h4
  have hpi : Real.pi ^ 2 ≠ 0 := by positivity
  field_simp
  linarith

open scoped Classical in
noncomputable def cT (N : ℕ) : ℝ :=
  ∑ m ∈ Icc 1 N, if (∀ p, m.factorization p % 3 ≤ 1) then 1 else 0

lemma zeta3_eq : OMA.S_oeis_a059269.zeta3 = ∑' d : ℕ, 1 / (d : ℝ) ^ 3 := by
  rw [(Real.summable_one_div_nat_pow.2 (by norm_num : 1 < 3)).tsum_eq_zero_add]
  simp [OMA.S_oeis_a059269.zeta3]

lemma lim3 : Tendsto (fun N : ℕ => cT N / N) atTop
    (𝓝 (6 / Real.pi ^ 2 * OMA.S_oeis_a059269.zeta3)) := by
  have hN : ∀ N : ℕ, cT N = ∑ d ∈ Icc 1 N, (fun _ => (1 : ℝ)) d * Q (N / d ^ 3) := by
    intro N
    simp only [Q]
    rw [← swap 3 (fun _ => (1 : ℝ)) sqi N, cT]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm' := mem_Icc.1 hm
    simp only [one_mul]
    rw [ind_sum (by norm_num) (by omega) hm'.2]
  have h2 := tann (A := Q) (C := 1) zero_le_one Q_zero Q_bound lim1
    (w := fun _ => (1 : ℝ)) (fun d => by simp) (k := 3) (by norm_num)
  rw [tsum_mul_left, c2_eq, ← zeta3_eq] at h2
  exact (tendsto_congr fun N => by rw [hN]).2 h2

end OMA.P_oeis_a059269

namespace OMA.P_oeis_a059269

open Finset Filter Topology Asymptotics
open scoped Classical

lemma tau_iff {m : ℕ} (hm : m ≠ 0) :
    3 ∣ (Nat.divisors m).card ↔ ¬ ∀ p, m.factorization p % 3 ≤ 1 := by
  rw [Nat.card_divisors hm, Prime.dvd_finsetProd_iff Nat.prime_three.prime]
  constructor
  · rintro ⟨p, _, hp⟩ h; have := h p; omega
  · intro h; obtain ⟨p, hp⟩ := not_forall.1 h
    refine ⟨p, ?_, by omega⟩
    by_contra hn
    have : m.factorization p = 0 :=
      Finsupp.notMem_support_iff.1 (by rwa [Nat.support_factorization])
    omega

lemma count_eq (N : ℕ) :
    (Nat.count (fun m => 3 ∣ (Nat.divisors m).card) (N + 1) : ℝ) = N + 1 - cT N := by
  induction N with
  | zero => simp [Nat.count_succ, cT]
  | succ n ih =>
    have ht := tau_iff (m := n + 1) (by omega)
    rw [Nat.count_succ]; push_cast; rw [ih]; unfold cT
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ n + 1)]
    by_cases h : 3 ∣ (Nat.divisors (n + 1)).card
    · rw [if_pos h, if_neg (ht.1 h)]; ring
    · rw [if_neg h, if_pos (by by_contra h'; exact h (ht.2 h'))]; ring

noncomputable def δ : ℝ := 1 - 6 / Real.pi ^ 2 * OMA.S_oeis_a059269.zeta3

lemma dens : Tendsto (fun N : ℕ =>
    (Nat.count (fun m => 3 ∣ (Nat.divisors m).card) (N + 1) : ℝ) / N) atTop (𝓝 δ) := by
  have := (tendsto_self_div.add tendsto_one_div_atTop_nhds_zero_nat).sub lim3
  rw [show δ = 1 + 0 - 6 / Real.pi ^ 2 * OMA.S_oeis_a059269.zeta3 by unfold δ; ring]
  refine this.congr fun N => ?_
  rw [count_eq]; ring

lemma δ_pos : 0 < δ := by
  have hz : OMA.S_oeis_a059269.zeta3 < Real.pi ^ 2 / 6 := by
    rw [zeta3_eq, ← hasSum_zeta_two.tsum_eq]
    refine Summable.tsum_lt_tsum_of_nonneg (i := 2) (fun b => by positivity) (fun b => ?_)
      (by norm_num) (Real.summable_one_div_nat_pow.2 (by norm_num))
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · simp
    · have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hb
      apply one_div_le_one_div_of_le (by positivity)
      exact pow_le_pow_right₀ hb1 (by norm_num)
  unfold δ
  have hpi : 0 < Real.pi ^ 2 := by positivity
  rw [div_mul_eq_mul_div, sub_pos, div_lt_one hpi]
  linarith

lemma P_inf : (Set.ofPred (fun m => 3 ∣ (Nat.divisors m).card)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun j : ℕ => 2 ^ (3 * j + 2)) ?_ ?_
  · intro a b h
    have := Nat.pow_right_injective le_rfl h
    omega
  · intro j
    show 3 ∣ (Nat.divisors (2 ^ (3 * j + 2))).card
    rw [Nat.divisors_prime_pow Nat.prime_two]
    simp only [Finset.card_map, Finset.card_range]
    exact ⟨j + 1, by ring⟩

theorem final : IsEquivalent atTop (fun n : ℕ => (OMA.S_oeis_a059269.a n : ℝ))
    (fun n : ℕ => OMA.S_oeis_a059269.k * n) := by
  set P := fun m => 3 ∣ (Nat.divisors m).card with hP
  set g := Nat.nth P with hg
  have hmono : StrictMono g := Nat.nth_strictMono P_inf
  have hcount : ∀ n, Nat.count P (g n) = n := Nat.count_nth_of_infinite P_inf
  have hg1 : ∀ n, 1 ≤ n → 1 ≤ g n := fun n hn =>
    lt_of_le_of_lt (Nat.zero_le _) (hmono (by omega : 0 < n))
  have hgt : Tendsto g atTop atTop := hmono.tendsto_atTop
  set h := fun n => g n - 1 with hh
  have hht : Tendsto h atTop atTop := by
    rw [tendsto_atTop_atTop]; intro b
    obtain ⟨i, hi⟩ := (tendsto_atTop_atTop.1 hgt) (b + 1)
    exact ⟨i, fun n hn => by have := hi n hn; simp only [h]; omega⟩
  have h1 := dens.comp hht
  have h2 : Tendsto (fun n : ℕ => (n : ℝ) / (h n)) atTop (𝓝 δ) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp only [Function.comp, h]
    rw [Nat.sub_add_cancel (hg1 n hn), hcount]
  have h3 : Tendsto (fun n : ℕ => (h n : ℝ) / n) atTop (𝓝 δ⁻¹) := by
    refine (h2.inv₀ δ_pos.ne').congr fun n => ?_
    simp only [inv_div]
  have h4 : Tendsto (fun n : ℕ => (g n : ℝ) / n) atTop (𝓝 δ⁻¹) := by
    have := h3.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (g n : ℝ) = (h n : ℝ) + 1 := by
      simp only [h]; rw [Nat.cast_sub (hg1 n hn)]; ring
    rw [this]; ring
  have h5 : Tendsto (fun n : ℕ => (OMA.S_oeis_a059269.a (n + 1) : ℝ) / ((n + 1 : ℕ) : ℝ))
      atTop (𝓝 δ⁻¹) := by
    have := h4.mul (tendsto_natCast_div_add_atTop (1 : ℝ))
    rw [mul_one] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [OMA.S_oeis_a059269.a, Nat.add_sub_cancel]
    push_cast
    field_simp
    rfl
  have h6 : Tendsto (fun n : ℕ => (OMA.S_oeis_a059269.a n : ℝ) / n) atTop (𝓝 δ⁻¹) :=
    (tendsto_add_atTop_iff_nat 1).1 h5
  have hk : OMA.S_oeis_a059269.k = δ⁻¹ := by
    simp only [OMA.S_oeis_a059269.k, δ]; rw [one_div]; congr 1; ring
  apply isEquivalent_of_tendsto_one
  have := h6.div_const OMA.S_oeis_a059269.k
  rw [hk, div_self (inv_ne_zero δ_pos.ne')] at this
  rw [hk]
  refine this.congr fun n => ?_
  simp only [Pi.div_apply]; rw [div_div, mul_comm]

end OMA.P_oeis_a059269

theorem OMA.solution : type_of% @OMA.S_oeis_a059269.main := OMA.P_oeis_a059269.final
