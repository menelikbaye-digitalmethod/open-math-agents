import OMAStatements.S_mo_361852
import Mathlib

namespace OMA.P_mo_361852

open MeasureTheory AddCircle Finset
open scoped BigOperators Topology ComplexConjugate

noncomputable section

/-- one coordinate factor of the kernel: |1 + e(t)|^2 / 4 -/
def q (t : AddCircle (1 : ℝ)) : ℝ := Complex.normSq (1 + fourier 1 t) / 4

/-- coefficients of q^N -/
def a (N i : ℕ) : ℝ := ((2 * N).choose i : ℝ) / 4 ^ N

lemma fourier_nat (t : AddCircle (1 : ℝ)) (n : ℕ) :
    fourier (n : ℤ) t = (fourier 1 t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, fourier_add, ih, pow_succ]

lemma fourier_neg_nat (t : AddCircle (1 : ℝ)) (n : ℕ) :
    fourier (-(n : ℤ)) t = (fourier (-1) t) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ, neg_add, fourier_add, ih, pow_succ]

lemma fz_mul (t : AddCircle (1 : ℝ)) : fourier 1 t * fourier (-1) t = 1 := by
  rw [← fourier_add]; simp

lemma q_expand (t : AddCircle (1 : ℝ)) (N : ℕ) :
    ((q t ^ N : ℝ) : ℂ) = ∑ i ∈ range (2 * N + 1), (a N i : ℂ) * fourier ((i : ℤ) - N) t := by
  set z := fourier 1 t
  set w := fourier (-1) t
  have hzw : z * w = 1 := fz_mul t
  have hw : conj z = w := by
    simp only [z, w]; rw [← fourier_neg]
  have h1 : ((Complex.normSq (1 + z) : ℝ) : ℂ) = w * (1 + z) ^ 2 := by
    rw [← Complex.mul_conj, map_add, map_one, hw]
    linear_combination (-(1 + z)) * hzw
  have h2 : ∀ i : ℕ, fourier ((i : ℤ) - N) t = z ^ i * w ^ N := by
    intro i
    rw [sub_eq_add_neg, fourier_add, fourier_nat, fourier_neg_nat]
  simp only [q, a, h2]
  push_cast
  rw [div_pow, h1, mul_pow, ← pow_mul, add_comm (1 : ℂ) z, add_pow]
  rw [Finset.mul_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [one_pow, mul_one]
  have : (4 : ℂ) ^ N ≠ 0 := pow_ne_zero _ (by norm_num)
  field_simp


lemma int_fourier (k : ℤ) :
    ∫ t : AddCircle (1 : ℝ), fourier k t = if k = 0 then 1 else 0 := by
  have h := congrFun (fourierCoeff_fourier (T := 1) k) 0
  rw [fourierCoeff, integral_haarAddCircle] at h
  simp only [neg_zero, fourier_zero, one_smul, inv_one] at h
  rw [h]
  by_cases hk : k = 0
  · subst hk; simp
  · simp [hk, Ne.symm hk]

lemma normSq_fourier (t : AddCircle (1 : ℝ)) : Complex.normSq (fourier 1 t) = 1 := by
  rw [fourier_apply]; exact Circle.normSq_coe _

lemma q_nonneg (t : AddCircle (1 : ℝ)) : 0 ≤ q t := by
  unfold q; exact div_nonneg (Complex.normSq_nonneg _) (by norm_num)

lemma q_le_one (t : AddCircle (1 : ℝ)) : q t ≤ 1 := by
  have h := normSq_fourier t
  unfold q
  rw [Complex.normSq_apply] at h ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  nlinarith [sq_nonneg ((fourier 1 t).re - 1), sq_nonneg (fourier 1 t).im]

lemma q_lt_one (t : AddCircle (1 : ℝ)) (ht : t ≠ 0) : q t < 1 := by
  have h := normSq_fourier t
  have hne : fourier 1 t ≠ 1 := by
    intro h1
    apply ht
    apply AddCircle.injective_toCircle (T := 1) one_ne_zero
    apply Circle.coe_injective
    rw [← fourier_one, h1, AddCircle.toCircle_zero]; rfl
  unfold q
  rw [Complex.normSq_apply] at h ⊢
  simp only [Complex.add_re, Complex.one_re, Complex.add_im, Complex.one_im, zero_add]
  by_contra hc
  apply hne
  have hre : (fourier 1 t).re = 1 := by nlinarith [sq_nonneg ((fourier 1 t).re - 1), sq_nonneg (fourier 1 t).im]
  have him : (fourier 1 t).im = 0 := by nlinarith [sq_nonneg ((fourier 1 t).re - 1), sq_nonneg (fourier 1 t).im]
  exact Complex.ext hre him

lemma q_cont : Continuous q := by
  unfold q
  exact (Complex.continuous_normSq.comp (continuous_const.add (fourier 1).continuous)).div_const _

lemma int_q_pow (N : ℕ) : ∫ t : AddCircle (1 : ℝ), q t ^ N = a N N := by
  have hint : ∀ k : ℤ, Integrable (fun t : AddCircle (1 : ℝ) => fourier k t) :=
    fun k => (fourier k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  simp_rw [q_expand]
  rw [integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
  simp_rw [integral_const_mul, int_fourier, sub_eq_zero, Nat.cast_inj]
  simp [Finset.sum_ite_eq', mul_ite]
  omega

lemma choose_ratio (N k : ℕ) (hk : k ≤ N) :
    ((N : ℝ) - k ^ 2) * ((2 * N).choose N : ℝ) ≤ (N : ℝ) * ((2 * N).choose (N + k) : ℝ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ih := ih (by omega)
    have hrec := Nat.choose_succ_right_eq (2 * N) (N + k)
    have e1 : 2 * N - (N + k) = N - k := by omega
    rw [e1] at hrec
    have hrec' : ((2 * N).choose (N + k + 1) : ℝ) * ((N : ℝ) + k + 1) =
        ((2 * N).choose (N + k) : ℝ) * ((N : ℝ) - k) := by
      have := congrArg (fun n : ℕ => (n : ℝ)) hrec
      push_cast [Nat.cast_sub (show k ≤ N by omega)] at this
      linarith
    have hk' : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have h0 : (0 : ℝ) ≤ (2 * N).choose N := Nat.cast_nonneg _
    have hpos : (0 : ℝ) < (N : ℝ) + k + 1 := by positivity
    rw [show N + (k + 1) = N + k + 1 by ring]
    push_cast
    have key : ((N : ℝ) - (k + 1) ^ 2) * ((N : ℝ) + k + 1) * ((2 * N).choose N : ℝ)
        ≤ (N : ℝ) * ((2 * N).choose (N + k + 1) : ℝ) * ((N : ℝ) + k + 1) := by
      rw [mul_assoc (N : ℝ), hrec']
      have hNk : (0 : ℝ) ≤ (N : ℝ) - k := by linarith
      have := mul_le_mul_of_nonneg_right ih hNk
      nlinarith [mul_nonneg (by positivity : (0:ℝ) ≤ (k : ℝ) ^ 3 + ((k : ℝ) + 1) ^ 3) h0]
    nlinarith

lemma choose_half (N m i : ℕ) (hm : 2 * m ^ 2 ≤ N) (hi1 : N ≤ i + m) (hi2 : i ≤ N + m) :
    ((2 * N).choose N : ℝ) ≤ 2 * ((2 * N).choose i : ℝ) := by
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have : m = 0 := by nlinarith
    subst this
    have : i = 0 := by omega
    subst this; simp
  obtain ⟨k, hk, hik⟩ : ∃ k, k ≤ m ∧ (2 * N).choose i = (2 * N).choose (N + k) := by
    rcases le_total N i with h | h
    · exact ⟨i - N, by omega, by congr 1; omega⟩
    · refine ⟨N - i, by omega, ?_⟩
      exact Nat.choose_symm_of_eq_add (by omega)
  rw [hik]
  have h := choose_ratio N k (by nlinarith)
  have hkm : (k : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 := by
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  have hmN : 2 * (m : ℝ) ^ 2 ≤ N := by exact_mod_cast hm
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h0 : (0 : ℝ) ≤ (2 * N).choose N := Nat.cast_nonneg _
  nlinarith

lemma middle_lb (N : ℕ) : (4 : ℝ) ^ N ≤ (2 * N + 1) * ((2 * N).choose N : ℝ) := by
  have h1 := Nat.sum_range_choose (2 * N)
  have h2 : ∀ i ∈ range (2 * N + 1), (2 * N).choose i ≤ (2 * N).choose N := by
    intro i _
    have := Nat.choose_le_middle i (2 * N)
    simpa using this
  have h3 := Finset.sum_le_sum h2
  rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h3
  have : (4 : ℝ) ^ N = ((2 ^ (2 * N) : ℕ) : ℝ) := by push_cast; rw [pow_mul]; norm_num
  rw [this]
  exact_mod_cast h3


variable {d : ℕ}

/-- the kernel base: product of the coordinate factors -/
def G (x : Fin d → AddCircle (1 : ℝ)) : ℝ := ∏ j, q (x j)

lemma G_cont : Continuous (G (d := d)) :=
  continuous_finsetProd _ fun j _ => q_cont.comp (continuous_apply j)

lemma G_nonneg (x : Fin d → AddCircle (1 : ℝ)) : 0 ≤ G x :=
  Finset.prod_nonneg fun j _ => q_nonneg _

lemma G_le_one (x : Fin d → AddCircle (1 : ℝ)) : G x ≤ 1 :=
  Finset.prod_le_one (fun j _ => q_nonneg _) fun j _ => q_le_one _

lemma G_lt_one (x : Fin d → AddCircle (1 : ℝ)) (hx : x ≠ 0) : G x < 1 := by
  obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by
    by_contra h; push Not at h; exact hx (funext h)
  unfold G
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  have h1 := q_lt_one _ hj
  have h2 : ∏ i ∈ univ.erase j, q (x i) ≤ 1 :=
    Finset.prod_le_one (fun i _ => q_nonneg _) fun i _ => q_le_one _
  have h3 := q_nonneg (x j)
  nlinarith [Finset.prod_nonneg (fun i (_ : i ∈ univ.erase j) => q_nonneg (x i))]

lemma G_expand (N : ℕ) (x : Fin d → AddCircle (1 : ℝ)) :
    ((G x ^ N : ℝ) : ℂ) = ∑ i ∈ Fintype.piFinset (fun _ : Fin d => range (2 * N + 1)),
      (∏ j, (a N (i j) : ℂ)) * ∏ j, fourier (-((N : ℤ) - (i j : ℤ))) (x j) := by
  unfold G
  rw [← Finset.prod_pow, Complex.ofReal_prod]
  simp_rw [q_expand, neg_sub]
  rw [Finset.prod_univ_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.prod_mul_distrib]

lemma int_G_pow (N : ℕ) : ∫ x : Fin d → AddCircle (1 : ℝ), G x ^ N = a N N ^ d := by
  unfold G
  simp_rw [← Finset.prod_pow]
  rw [integral_fintype_prod_volume_eq_prod (fun _ t => q t ^ N)]
  simp [int_q_pow]

lemma prod_fourier_bound (k : Fin d → ℤ) (x : Fin d → AddCircle (1 : ℝ)) :
    ‖∏ j, fourier (k j) (x j)‖ ≤ 1 := by
  rw [norm_prod]
  refine Finset.prod_le_one (fun _ _ => norm_nonneg _) fun j _ => ?_
  rw [fourier_apply]; exact (Circle.norm_coe _).le

lemma prod_fourier_cont (k : Fin d → ℤ) :
    Continuous (fun x : Fin d → AddCircle (1 : ℝ) => ∏ j, fourier (k j) (x j)) :=
  continuous_finsetProd _ fun j _ => (fourier (k j)).continuous.comp (continuous_apply j)

lemma int_expand (f : (Fin d → AddCircle (1 : ℝ)) → ℝ) (hf : Integrable f)
    (c : (Fin d → ℤ) → ℝ)
    (hc : ∀ n : Fin d → ℤ,
      (∫ x : Fin d → AddCircle (1 : ℝ),
        (f x : ℂ) * ∏ j : Fin d, (fourier (-(n j)) (x j) : ℂ)) = (c n : ℂ)) (N : ℕ) :
    ∫ x, f x * G x ^ N = ∑ i ∈ Fintype.piFinset (fun _ : Fin d => range (2 * N + 1)),
      (∏ j, a N (i j)) * c (fun j => (N : ℤ) - (i j : ℤ)) := by
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  push_cast
  have hfC : Integrable (fun x => (f x : ℂ)) := hf.ofReal
  have hint : ∀ k : Fin d → ℤ,
      Integrable (fun x : Fin d → AddCircle (1 : ℝ) => (f x : ℂ) * ∏ j, fourier (k j) (x j)) :=
    fun k => hfC.mul_bdd (prod_fourier_cont k).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => prod_fourier_bound k x)
  have e : ∀ x, (f x : ℂ) * ((G x : ℂ)) ^ N = ∑ i ∈ Fintype.piFinset (fun _ : Fin d => range (2 * N + 1)),
      (∏ j, (a N (i j) : ℂ)) * ((f x : ℂ) * ∏ j, fourier (-((N : ℤ) - (i j : ℤ))) (x j)) := by
    intro x
    have := G_expand N x
    push_cast at this
    rw [this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  simp_rw [e]
  rw [integral_finsetSum _ (fun i _ => (hint _).const_mul _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, hc]


lemma exists_r (U : Set (Fin d → AddCircle (1 : ℝ))) (hU : IsOpen U) (h0 : 0 ∈ U) :
    ∃ r : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ x ∉ U, G x ≤ r := by
  have hK : IsCompact Uᶜ := hU.isClosed_compl.isCompact
  rcases Uᶜ.eq_empty_or_nonempty with h | h
  · refine ⟨0, le_rfl, one_pos, fun x hx => ?_⟩
    have : x ∈ Uᶜ := hx
    rw [h] at this; exact absurd this (Set.notMem_empty x)
  · obtain ⟨x0, hx0, hmax⟩ := hK.exists_isMaxOn h G_cont.continuousOn
    exact ⟨G x0, G_nonneg _, G_lt_one _ (fun h' => hx0 (h' ▸ h0)), fun x hx => hmax hx⟩

lemma choose_N (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (m : ℕ) :
    ∃ N : ℕ, 1 ≤ N ∧ 2 * m ^ 2 ≤ N ∧ ((2 * N + 1 : ℝ)) ^ d * r ^ N ≤ 1 := by
  have ht := tendsto_pow_const_mul_const_pow_of_abs_lt_one d (abs_lt.mpr ⟨by linarith, hr1⟩)
  have hev := ht.eventually (ge_mem_nhds (show (0 : ℝ) < 1 / 3 ^ d by positivity))
  obtain ⟨N, h1, h2⟩ := (hev.and (Filter.eventually_ge_atTop (2 * m ^ 2 + 1))).exists
  refine ⟨N, by omega, by omega, ?_⟩
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h3 : ((2 * N + 1 : ℝ)) ^ d ≤ 3 ^ d * (N : ℝ) ^ d := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) (by linarith) _
  have h4 : (3 : ℝ) ^ d * ((N : ℝ) ^ d * r ^ N) ≤ 1 := by
    have : (0 : ℝ) < 3 ^ d := by positivity
    rw [le_div_iff₀ this] at h1
    linarith
  calc ((2 * N + 1 : ℝ)) ^ d * r ^ N ≤ 3 ^ d * (N : ℝ) ^ d * r ^ N :=
        mul_le_mul_of_nonneg_right h3 (pow_nonneg hr0 _)
    _ ≤ 1 := by rw [mul_assoc]; exact h4

lemma summable_of_bdd (f : (Fin d → AddCircle (1 : ℝ)) → ℝ) (hf : Integrable f)
    (c : (Fin d → ℤ) → ℝ)
    (hc : ∀ n : Fin d → ℤ,
      (∫ x : Fin d → AddCircle (1 : ℝ),
        (f x : ℂ) * ∏ j : Fin d, (fourier (-(n j)) (x j) : ℂ)) = (c n : ℂ))
    (hpos : ∀ n, 0 < c n) (U : Set (Fin d → AddCircle (1 : ℝ))) (hU : IsOpen U) (h0 : 0 ∈ U)
    (B : ℝ) (hB0 : 0 ≤ B) (hB : ∀ x ∈ U, |f x| ≤ B) : Summable c := by
  obtain ⟨r, hr0, hr1, hr⟩ := exists_r U hU h0
  set L := ∫ x, |f x|
  have hL : 0 ≤ L := integral_nonneg fun x => abs_nonneg _
  apply summable_of_sum_le (fun n => (hpos n).le) (c := 2 ^ d * (B + L))
  intro F
  set m := ∑ n ∈ F, ∑ j, (n j).natAbs
  have hm : ∀ n ∈ F, ∀ j, (n j).natAbs ≤ m := by
    intro n hn j
    calc (n j).natAbs ≤ ∑ j, (n j).natAbs :=
          Finset.single_le_sum (f := fun j => (n j).natAbs) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ j)
      _ ≤ m := Finset.single_le_sum (f := fun n : Fin d → ℤ => ∑ j, (n j).natAbs)
            (fun _ _ => Nat.zero_le _) hn
  obtain ⟨N, hN1, hNm, hNr⟩ := choose_N (d := d) r hr0 hr1 m
  set A := a N N
  have h4 : (0 : ℝ) < 4 ^ N := by positivity
  have hA : 0 < A := by
    unfold A a; exact div_pos (by exact_mod_cast Nat.choose_pos (by omega)) h4
  have hA' : 1 ≤ (2 * N + 1) * A := by
    unfold A a
    rw [mul_div_assoc', le_div_iff₀ h4, one_mul]
    exact middle_lb N
  have hGN : ∀ x : Fin d → AddCircle (1 : ℝ), ‖G x ^ N‖ ≤ 1 := by
    intro x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (G_nonneg x) _)]
    exact pow_le_one₀ (G_nonneg x) (G_le_one x)
  have hGint : Integrable (fun x : Fin d → AddCircle (1 : ℝ) => G x ^ N) :=
    (G_cont.pow N).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hfG : Integrable (fun x => f x * G x ^ N) :=
    hf.mul_bdd (G_cont.pow N).aestronglyMeasurable (Filter.Eventually.of_forall hGN)
  have hup : ∫ x, f x * G x ^ N ≤ B * A ^ d + r ^ N * L := by
    calc ∫ x, f x * G x ^ N ≤ ∫ x, (B * G x ^ N + r ^ N * |f x|) := by
          refine integral_mono hfG ((hGint.const_mul B).add (hf.abs.const_mul _)) fun x => ?_
          have hg0 := pow_nonneg (G_nonneg x) N
          have hfx : f x * G x ^ N ≤ |f x| * G x ^ N :=
            mul_le_mul_of_nonneg_right (le_abs_self _) hg0
          by_cases hx : x ∈ U
          · have := mul_le_mul_of_nonneg_right (hB x hx) hg0
            have : 0 ≤ r ^ N * |f x| := mul_nonneg (pow_nonneg hr0 _) (abs_nonneg _)
            simp only; linarith
          · have hgr : G x ^ N ≤ r ^ N := pow_le_pow_left₀ (G_nonneg x) (hr x hx) N
            have := mul_le_mul_of_nonneg_left hgr (abs_nonneg (f x))
            have : 0 ≤ B * G x ^ N := mul_nonneg hB0 hg0
            simp only; linarith
      _ = B * A ^ d + r ^ N * L := by
          rw [integral_add (hGint.const_mul B) (hf.abs.const_mul _), integral_const_mul,
            integral_const_mul, int_G_pow]
  have hlow : (A / 2) ^ d * ∑ n ∈ F, c n ≤ ∫ x, f x * G x ^ N := by
    rw [int_expand f hf c hc N]
    let φ : (Fin d → ℤ) → (Fin d → ℕ) := fun n j => ((N : ℤ) - n j).toNat
    have hφ : ∀ n ∈ F, ∀ j, ((φ n j : ℕ) : ℤ) = N - n j := by
      intro n hn j
      have := hm n hn j
      have : (m : ℤ) ≤ N := by
        have : m ≤ N := by nlinarith
        exact_mod_cast this
      simp only [φ]
      rw [Int.toNat_of_nonneg (by omega)]
    have hinj : Set.InjOn φ F := by
      intro n hn n' hn' h
      funext j
      have h1 := hφ n hn j
      have h2 := hφ n' hn' j
      rw [h] at h1
      omega
    have hsub : F.image φ ⊆ Fintype.piFinset (fun _ : Fin d => range (2 * N + 1)) := by
      intro i hi
      rw [Finset.mem_image] at hi
      obtain ⟨n, hn, rfl⟩ := hi
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_range]
      have h1 := hφ n hn j
      have h2 := hm n hn j
      have : m ≤ N := by nlinarith
      omega
    have hcoef : ∀ n ∈ F, (A / 2) ^ d ≤ ∏ j, a N (φ n j) := by
      intro n hn
      rw [show (A / 2) ^ d = ∏ _j : Fin d, A / 2 by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]]
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun j _ => ?_
      have h1 := hφ n hn j
      have h2 := hm n hn j
      have hh := choose_half N m (φ n j) hNm (by omega) (by omega)
      unfold A a
      rw [div_div, div_le_div_iff₀ (by positivity) h4]
      nlinarith
    calc (A / 2) ^ d * ∑ n ∈ F, c n = ∑ n ∈ F, (A / 2) ^ d * c n := Finset.mul_sum _ _ _
      _ ≤ ∑ n ∈ F, (∏ j, a N (φ n j)) * c (fun j => (N : ℤ) - (φ n j : ℤ)) := by
          refine Finset.sum_le_sum fun n hn => ?_
          have : (fun j => (N : ℤ) - (φ n j : ℤ)) = n := by
            funext j; rw [hφ n hn j]; ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (hcoef n hn) (hpos n).le
      _ = ∑ i ∈ F.image φ, (∏ j, a N (i j)) * c (fun j => (N : ℤ) - (i j : ℤ)) :=
          by rw [Finset.sum_image hinj]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          mul_nonneg (Finset.prod_nonneg fun j _ => by unfold a; positivity) (hpos _).le
  have hS : 0 ≤ ∑ n ∈ F, c n := Finset.sum_nonneg fun n _ => (hpos n).le
  have hAd : 0 < A ^ d := pow_pos hA d
  have h1 : 1 ≤ ((2 * N + 1) * A) ^ d := one_le_pow₀ hA'
  have h2 : r ^ N * L ≤ A ^ d * L := by
    apply mul_le_mul_of_nonneg_right _ hL
    calc r ^ N ≤ r ^ N * ((2 * N + 1) * A) ^ d := le_mul_of_one_le_right (pow_nonneg hr0 _) h1
      _ = ((2 * N + 1 : ℝ) ^ d * r ^ N) * A ^ d := by rw [mul_pow]; ring
      _ ≤ 1 * A ^ d := mul_le_mul_of_nonneg_right hNr hAd.le
      _ = A ^ d := one_mul _
  have h3 : (A / 2) ^ d * ∑ n ∈ F, c n ≤ A ^ d * (B + L) := by nlinarith
  rw [div_pow] at h3
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have h5 : A ^ d * ∑ n ∈ F, c n ≤ A ^ d * (2 ^ d * (B + L)) := by
    have := mul_le_mul_of_nonneg_left h3 h2d.le
    have e : A ^ d * ∑ n ∈ F, c n = 2 ^ d * (A ^ d / 2 ^ d * ∑ n ∈ F, c n) := by field_simp
    rw [e]; linarith
  exact le_of_mul_le_mul_left h5 hAd

end

end OMA.P_mo_361852

theorem OMA.solution : type_of% @OMA.S_mo_361852.main := by
  intro d hd f hf c hc hsq hpos hrad hdiv hdec
  have hfi : MeasureTheory.Integrable f := hf.integrable one_le_two
  have key : ∀ U ∈ nhds (0 : Fin d → AddCircle (1 : ℝ)), ∀ B : ℝ, ¬ ∀ x ∈ U, |f x| ≤ B := by
    intro U hU B hB
    apply hdiv
    exact OMA.P_mo_361852.summable_of_bdd f hfi c hc hpos (interior U) isOpen_interior
      (mem_interior_iff_mem_nhds.mpr hU) (max B 0) (le_max_right _ _)
      (fun x hx => (hB x (interior_subset hx)).trans (le_max_left _ _))
  refine ⟨fun hcont => ?_, fun U hU B => ?_⟩
  · apply key (f ⁻¹' Metric.ball (f 0) 1) (hcont.preimage_mem_nhds (Metric.ball_mem_nhds _ one_pos))
      (|f 0| + 1)
    intro x hx
    have h1 : |f x - f 0| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
    have h2 := abs_sub_abs_le_abs_sub (f x) (f 0)
    linarith
  · by_contra h
    push Not at h
    exact key U hU B h
