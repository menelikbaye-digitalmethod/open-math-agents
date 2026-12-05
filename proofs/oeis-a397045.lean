import OMAStatements.S_oeis_a397045
import Mathlib

/-!
# Distinct sums of square roots in a unit interval

Square roots of distinct squarefree numbers are linearly independent (traces), so a(n) counts the
tuples of multiplicities of the roots of squarefree d > 1 with total below n + 1.  Boltzmann
weights, the density of squarefree numbers and Chernoff bounds give the growth.
-/

namespace PNT
open Finset Filter MeasureTheory
open scoped Topology Real

noncomputable def mu (k : ℕ) : ℝ := (ArithmeticFunction.moebius k : ℝ)
lemma mu_abs (k : ℕ) : |mu k| ≤ 1 := by
  unfold mu
  have := ArithmeticFunction.abs_moebius_le_one (n := k)
  exact_mod_cast this

lemma LS (s : ℂ) (hs : 1 < s.re) : LSeries (fun n => (ArithmeticFunction.moebius n : ℂ)) s = (riemannZeta s)⁻¹ := by
  have h1 := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h1
  exact eq_inv_of_mul_eq_one_right h1

lemma inner_sum (h : ℕ → ℝ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma pow_sum (e : ℕ) (w h : ℕ → ℝ) (N : ℕ) :
    ∑ n ∈ Icc 1 N, ∑ m ∈ (Icc 1 N).filter (fun m => m ^ e ∣ n), w m * h (n / m ^ e) = ∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j := by
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [← sum_filter, ← mul_sum, inner_sum h N (m ^ e) (Nat.one_le_pow _ _ (mem_Icc.1 hm).1)]

lemma div_lim (c : ℕ) (hc : 1 ≤ c) : Tendsto (fun N : ℕ => ((N / c : ℕ) : ℝ) / N) atTop (𝓝 (1 / c)) := by
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 1 / c) (by positivity)).comp tendsto_natCast_atTop_atTop
  refine h1.congr fun N => ?_
  simp only [Function.comp]
  rw [one_div_mul_eq_div, Nat.floor_div_natCast, Nat.floor_natCast]

lemma pow_lim (e : ℕ) (he : 2 ≤ e) (w h : ℕ → ℝ) (hw : ∀ m, |w m| ≤ 1) (hh : ∀ m, |h m| ≤ 1) (c : ℝ)
    (hc : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, h j) / K) atTop (𝓝 c)) :
    Tendsto (fun N : ℕ => (∑ m ∈ Icc 1 N, w m * ∑ j ∈ Icc 1 (N / m ^ e), h j) / N) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
  set H : ℕ → ℝ := fun K => ∑ j ∈ Icc 1 K, h j with hH
  have hHb : ∀ K, |H K| ≤ K := by
    intro K
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => hh k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp
  have e1 : ∀ N : ℕ, (∑ m ∈ Icc 1 N, w m * H (N / m ^ e)) / N = ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0 := by
    intro N
    rw [tsum_eq_sum (s := range N) (fun m hm => if_neg (by simpa using hm)), sum_div]
    rw [show Icc 1 N = (range N).map ⟨fun m => m + 1, add_left_injective 1⟩ by
      ext k; simp only [mem_Icc, Finset.mem_map, mem_range, Function.Embedding.coeFn_mk]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨k - 1, by omega, by omega⟩
      · rintro ⟨a, h1, h2⟩; omega, sum_map]
    refine sum_congr rfl fun m hm => ?_
    rw [if_pos (mem_range.1 hm)]
    simp only [Function.Embedding.coeFn_mk]; ring
  have hgoal : Tendsto (fun N : ℕ => ∑' m : ℕ, if m < N then w (m+1) * (H (N / (m+1) ^ e) / N) else 0) atTop (𝓝 (∑' m : ℕ, w (m+1) * (c / ((m + 1 : ℕ):ℝ) ^ e))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun m : ℕ => 1 / ((m+1 : ℕ):ℝ) ^ e)
      ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (by omega))) (fun m => ?_) (Eventually.of_forall fun N m => ?_)
    · have hp : 1 ≤ (m+1) ^ e := Nat.one_le_pow _ _ (by omega)
      have hdiv : Tendsto (fun N : ℕ => N / (m+1) ^ e) atTop atTop := Nat.tendsto_div_const_atTop (by omega)
      have h2 := ((hc.comp hdiv).mul (div_lim ((m+1) ^ e) hp)).const_mul (w (m+1))
      rw [mul_one_div, Nat.cast_pow] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop m, hdiv.eventually_gt_atTop 0] with N h3 h4
      rw [if_pos h3]
      have h5 : ((N / (m+1) ^ e : ℕ):ℝ) ≠ 0 := by exact_mod_cast h4.ne'
      simp only [Function.comp, hH]
      field_simp
    · split_ifs with h1
      · have hN : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
        have hp : (0:ℝ) < ((m+1 : ℕ):ℝ) ^ e := by positivity
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_of_pos hN]
        refine (mul_le_of_le_one_left (by positivity) (hw _)).trans ?_
        rw [div_le_div_iff₀ hN hp, one_mul]
        have h6 : ((N / (m+1) ^ e : ℕ):ℝ) * ((m+1 : ℕ):ℝ) ^ e ≤ N := by exact_mod_cast Nat.div_mul_le_self N ((m+1) ^ e)
        exact (mul_le_mul_of_nonneg_right (hHb _) hp.le).trans h6
      · rw [norm_zero]; positivity
  exact hgoal.congr fun N => (e1 N).symm

/-! ### squarefree numbers -/

open scoped Classical in
noncomputable def sf (n : ℕ) : ℝ := if Squarefree n then 1 else 0

lemma sf_abs (n : ℕ) : |sf n| ≤ 1 := by unfold sf; split_ifs <;> simp

lemma sq_dvd (b s q : ℕ) (hs : 0 < s) (hq : Squarefree q) (hd : b ^ 2 ∣ s ^ 2 * q) : b ∣ s := by
  set g := Nat.gcd b s with hg
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right b hs
  obtain ⟨b', hb'⟩ := Nat.gcd_dvd_left b s
  obtain ⟨s', hs'⟩ := Nat.gcd_dvd_right b s
  rw [← hg] at hb' hs'
  have hcop : Nat.Coprime b' s' := by
    have := Nat.coprime_div_gcd_div_gcd (m := b) (n := s) hg0
    rw [← hg] at this
    rwa [hb', hs', Nat.mul_div_cancel_left _ hg0, Nat.mul_div_cancel_left _ hg0] at this
  rw [hb', hs', mul_pow, mul_pow, mul_assoc] at hd
  have h1 := Nat.dvd_of_mul_dvd_mul_left (pow_pos hg0 2) hd
  have h2 : b' ^ 2 ∣ q := (Nat.Coprime.pow 2 2 hcop).dvd_of_dvd_mul_left h1
  have h3 : IsUnit b' := hq b' (by rwa [← sq])
  rw [Nat.isUnit_iff.1 h3, mul_one] at hb'
  rw [hb']; exact hg ▸ Nat.gcd_dvd_right b s

lemma mu_divisors (n : ℕ) (hn : 0 < n) : ∑ d ∈ n.divisors, mu d = if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℤ => f n) ArithmeticFunction.coe_zeta_mul_moebius
  simp only [ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.one_apply] at h
  unfold mu
  have h2 : ((∑ d ∈ n.divisors, ArithmeticFunction.moebius d : ℤ) : ℝ) = ((if n = 1 then 1 else 0 : ℤ) : ℝ) := by rw [h]
  push_cast at h2
  exact h2

lemma sf_eq (n N : ℕ) (hn : 1 ≤ n) (hN : n ≤ N) : sf n = ∑ m ∈ (Icc 1 N).filter (fun m => m ^ 2 ∣ n), mu m * (1:ℝ) := by
  obtain ⟨q, s, hq0, hs0, hqs, hq⟩ := Nat.sq_mul_squarefree_of_pos hn
  have hset : (Icc 1 N).filter (fun m => m ^ 2 ∣ n) = s.divisors := by
    ext m
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    constructor
    · rintro ⟨_, h2⟩
      exact ⟨sq_dvd m s q hs0 hq (by rw [hqs]; exact h2), hs0.ne'⟩
    · rintro ⟨h1, _⟩
      have h2 : m ^ 2 ∣ n := by rw [← hqs]; exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd h1 2) q
      have hm0 : 0 < m := Nat.pos_of_dvd_of_pos h1 hs0
      refine ⟨⟨hm0, ?_⟩, h2⟩
      have := Nat.le_of_dvd hn h2
      nlinarith
  simp only [mul_one]
  rw [hset, mu_divisors s hs0]
  unfold sf
  by_cases h : s = 1
  · rw [if_pos h, if_pos]
    rw [← hqs, h]; simpa using hq
  · rw [if_neg h, if_neg]
    intro hsq
    have := hsq s (by rw [← hqs, ← sq]; exact dvd_mul_right _ _)
    exact h (Nat.isUnit_iff.1 this)

lemma mu_tsum : ∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) = 6 / π ^ 2 := by
  have h := LS 2 (by norm_num)
  rw [riemannZeta_two] at h
  have hsum : Summable (LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2) := ArithmeticFunction.LSeriesSummable_moebius_iff.2 (by norm_num)
  unfold LSeries at h
  rw [hsum.tsum_eq_zero_add, LSeries.term_zero, zero_add] at h
  have e : ∀ m : ℕ, LSeries.term (fun n => (ArithmeticFunction.moebius n : ℂ)) 2 (m+1) = ((mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) := by
    intro m
    rw [LSeries.term_of_ne_zero (Nat.succ_ne_zero m)]
    unfold mu
    have : ((m + 1 : ℕ) : ℂ) ^ (2:ℂ) = ((m + 1 : ℕ) : ℂ) ^ 2 := Complex.cpow_ofNat _ 2
    rw [this]
    push_cast
    ring
  rw [tsum_congr e, ← Complex.ofReal_tsum] at h
  have h2 : ((∑' m : ℕ, mu (m+1) * (1 / ((m + 1 : ℕ):ℝ) ^ 2) : ℝ) : ℂ) = ((6 / π ^ 2 : ℝ) : ℂ) := by
    rw [h]; push_cast; rw [inv_div]
  exact_mod_cast h2

lemma sf_lim : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, sf j) / K) atTop (𝓝 (6 / π ^ 2)) := by
  have h1 : Tendsto (fun K : ℕ => (∑ j ∈ Icc 1 K, (1:ℝ)) / K) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with K hK
    have : (K:ℝ) ≠ 0 := by positivity
    rw [sum_const, Nat.card_Icc]; simp [this]
  have h := pow_lim 2 le_rfl mu (fun _ => 1) mu_abs (fun _ => by simp) 1 h1
  rw [mu_tsum] at h
  refine h.congr fun N => ?_
  rw [← pow_sum 2 mu (fun _ => 1) N]
  congr 1
  refine sum_congr rfl fun n hn => ?_
  rw [sf_eq n N (mem_Icc.1 hn).1 (mem_Icc.1 hn).2]


end PNT

namespace SqrtSum
open Finset Filter Topology

/-! ### linear independence of square roots -/

lemma not_sq (d e : ℕ) (hd : Squarefree d) (he : Squarefree e) (hne : d ≠ e) : ¬ IsSquare (d * e) := by
  rintro ⟨c, hc⟩
  apply hne
  have hd0 := hd.ne_zero
  have he0 := he.ne_zero
  refine Nat.eq_of_factorization_eq hd0 he0 fun p => ?_
  have h1 := hd.natFactorization_le_one p
  have h2 := he.natFactorization_le_one p
  have hc0 : c ≠ 0 := by rintro rfl; simp at hc; omega
  have h3 := congrArg (fun m => m.factorization p) hc
  simp only [Nat.factorization_mul hd0 he0, Nat.factorization_mul hc0 hc0, Finsupp.add_apply] at h3
  omega

/-- Distinct squarefree numbers have linearly independent square roots. -/
theorem indep (S : Finset ℕ) (hS : ∀ d ∈ S, Squarefree d) (c : ℕ → ℚ) (h : ∑ d ∈ S, (c d : ℝ) * Real.sqrt d = 0) : ∀ d ∈ S, c d = 0 := by
  classical
  set R : Set ℝ := (fun d : ℕ => Real.sqrt d) '' (S : Set ℕ) with hR
  have hfin : R.Finite := S.finite_toSet.image _
  have hint : ∀ x ∈ R, IsIntegral ℚ x := by
    rintro x ⟨d, _, rfl⟩
    refine ⟨Polynomial.X ^ 2 - Polynomial.C (d : ℚ), Polynomial.monic_X_pow_sub_C _ two_ne_zero, ?_⟩
    simp [Real.sq_sqrt]
  set K := IntermediateField.adjoin ℚ R with hK
  have : FiniteDimensional ℚ K := by
    have := hfin.to_subtype
    exact IntermediateField.finiteDimensional_adjoin hint
  have hmem : ∀ d ∈ S, Real.sqrt d ∈ K := fun d hd => IntermediateField.subset_adjoin ℚ R ⟨d, hd, rfl⟩
  -- traces of irrational square roots vanish
  have htr : ∀ (x : K) (m : ℕ), (x : ℝ) ^ 2 = m → ¬ IsSquare m → Algebra.trace ℚ K x = 0 := by
    intro x m hx hm
    have hx2 : x ^ 2 = algebraMap ℚ K m := by
      apply Subtype.ext; push_cast; rw [hx]
    have hmin : minpoly ℚ x = Polynomial.X ^ 2 - Polynomial.C (m : ℚ) := by
      symm
      refine minpoly.eq_of_irreducible_of_monic ?_ ?_ (Polynomial.monic_X_pow_sub_C _ two_ne_zero)
      · rw [X_pow_sub_C_irreducible_iff_of_prime Nat.prime_two]
        intro b hb
        apply hm
        have hb2 : b * b = m := by rw [← sq]; exact hb
        have : IsSquare ((m : ℕ) : ℚ) := ⟨b, hb2.symm⟩
        exact Rat.isSquare_natCast_iff.1 this
      · simp [hx2]
    rw [trace_eq_finrank_mul_minpoly_nextCoeff, hmin]
    have : (Polynomial.X ^ 2 - Polynomial.C (m : ℚ)).nextCoeff = 0 := by
      rw [Polynomial.nextCoeff_of_natDegree_pos (by rw [Polynomial.natDegree_X_pow_sub_C]; norm_num), Polynomial.natDegree_X_pow_sub_C]
      simp [Polynomial.coeff_X_pow, Polynomial.coeff_C]
    rw [this]; simp
  intro e he
  set s : ℕ → K := fun d => if hd : d ∈ S then ⟨Real.sqrt d, hmem d hd⟩ else 0 with hs
  have hsv : ∀ d ∈ S, (s d : ℝ) = Real.sqrt d := fun d hd => by simp only [hs, dif_pos hd]
  have hrel : ∑ d ∈ S, c d • (s d * s e) = 0 := by
    apply Subtype.ext
    push_cast
    have : ∑ d ∈ S, ((c d • (s d * s e) : K) : ℝ) = (∑ d ∈ S, (c d : ℝ) * Real.sqrt d) * Real.sqrt e := by
      rw [sum_mul]
      refine sum_congr rfl fun d hd => ?_
      rw [IntermediateField.coe_smul, IntermediateField.coe_mul, hsv d hd, hsv e he, Rat.smul_def]; ring
    rw [h, zero_mul] at this
    rw [← this]; simp
  have ht := congrArg (Algebra.trace ℚ K) hrel
  rw [map_sum, map_zero, sum_eq_single e] at ht
  · rw [map_smul] at ht
    have hee : s e * s e = algebraMap ℚ K e := by
      apply Subtype.ext; push_cast; rw [hsv e he, Real.mul_self_sqrt (by positivity)]
    rw [hee, Algebra.trace_algebraMap, smul_eq_mul, nsmul_eq_mul] at ht
    have h1 : (Module.finrank ℚ K : ℚ) ≠ 0 := by exact_mod_cast (Module.finrank_pos).ne'
    have h2 : (e : ℚ) ≠ 0 := by exact_mod_cast (hS e he).ne_zero
    rcases mul_eq_zero.1 ht with h3 | h3
    · exact h3
    · exact absurd h3 (mul_ne_zero h1 h2)
  · intro d hd hde
    rw [map_smul, htr (s d * s e) (d * e) ?_ (not_sq d e (hS d hd) (hS e he) hde), smul_zero]
    push_cast
    rw [hsv d hd, hsv e he, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  · intro h; exact absurd he h


/-! ### the logarithmic weight -/

noncomputable def hh (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))

lemma exp_lt (u : ℝ) (hu : 0 < u) : Real.exp (-u) < 1 := Real.exp_lt_one_iff.2 (by linarith)

lemma hh_pos (u : ℝ) (hu : 0 < u) : 0 < hh u := by
  unfold hh
  have h1 := exp_lt u hu
  have h2 := Real.exp_pos (-u)
  have := Real.log_neg (x := 1 - Real.exp (-u)) (by linarith) (by linarith)
  linarith

lemma hh_anti (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : hh v ≤ hh u := by
  unfold hh
  have h1 := exp_lt u hu
  have h2 : Real.exp (-v) ≤ Real.exp (-u) := Real.exp_le_exp.2 (by linarith)
  have := Real.log_le_log (x := 1 - Real.exp (-u)) (y := 1 - Real.exp (-v)) (by linarith) (by linarith)
  linarith

lemma hh_eq (u : ℝ) (hu : 0 < u) : hh u = Real.log (1 + 1 / (Real.exp u - 1)) := by
  unfold hh
  have h1 : 0 < Real.exp u - 1 := by have := Real.add_one_lt_exp hu.ne'; linarith
  rw [← Real.log_inv]
  congr 1
  rw [Real.exp_neg]
  have := Real.exp_pos u
  field_simp
  ring

lemma exp_quart (u : ℝ) (hu : 0 ≤ u) : 1 + u + u ^ 2 / 2 + u ^ 3 / 6 + u ^ 4 / 24 ≤ Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 5
  simp only [sum_range_succ, sum_range_zero] at h
  norm_num [Nat.factorial] at h
  linarith

lemma hh_four (u : ℝ) (hu : 0 < u) : hh u ≤ 24 / u ^ 4 := by
  rw [hh_eq u hu]
  have h1 := exp_quart u hu.le
  have h2 : u ^ 4 / 24 ≤ Real.exp u - 1 := by have : 0 ≤ u ^ 3 := (by positivity); have : 0 ≤ u ^ 2 := (by positivity); linarith
  have h3 : 0 < u ^ 4 / 24 := by positivity
  have h3' : 0 < 1 / (Real.exp u - 1) := one_div_pos.2 (by linarith)
  have h4 := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / (Real.exp u - 1) by linarith)
  have h5 : 1 / (Real.exp u - 1) ≤ 1 / (u ^ 4 / 24) := one_div_le_one_div_of_le h3 h2
  have h6 : 1 / (u ^ 4 / 24) = 24 / u ^ 4 := by field_simp
  linarith

lemma hh_sqrt (u : ℝ) (hu : 0 < u) : hh u ≤ 1 / Real.sqrt u := by
  rw [hh_eq u hu]
  have h1 : u ≤ Real.exp u - 1 := by have := Real.add_one_le_exp u; linarith
  have h2 : 1 / (Real.exp u - 1) ≤ 1 / u := one_div_le_one_div_of_le hu h1
  have h3 : 0 < 1 / (Real.exp u - 1) := one_div_pos.2 (by linarith)
  set w := 1 / Real.sqrt u with hw
  have hw0 : 0 < w := by have := Real.sqrt_pos.2 hu; positivity
  have hw2 : w ^ 2 = 1 / u := by rw [hw, div_pow, Real.sq_sqrt hu.le, one_pow]
  have h4 := exp_quart w hw0.le
  have h5 : 1 + w ^ 2 ≤ Real.exp w := by nlinarith [mul_nonneg hw0.le (sq_nonneg (w - 1.5)), sq_nonneg (w ^ 2)]
  rw [Real.log_le_iff_le_exp (by linarith)]
  linarith

noncomputable def G (u : ℝ) : ℝ := hh (Real.sqrt u)

lemma G_pos (u : ℝ) (hu : 0 < u) : 0 < G u := hh_pos _ (Real.sqrt_pos.2 hu)
lemma G_anti (u v : ℝ) (hu : 0 < u) (huv : u ≤ v) : G v ≤ G u := hh_anti _ _ (Real.sqrt_pos.2 hu) (Real.sqrt_le_sqrt huv)

lemma G_small (u : ℝ) (hu : 0 < u) : G u ≤ u ^ (-(1/4) : ℝ) := by
  refine (hh_sqrt _ (Real.sqrt_pos.2 hu)).trans (le_of_eq ?_)
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hu.le, one_div, ← Real.rpow_neg hu.le]; norm_num

lemma G_large (u : ℝ) (hu : 0 < u) : G u ≤ 24 * u ^ (-2 : ℝ) := by
  refine (hh_four _ (Real.sqrt_pos.2 hu)).trans (le_of_eq ?_)
  have : Real.sqrt u ^ 4 = u ^ 2 := by rw [show (4:ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt hu.le]
  rw [this, Real.rpow_neg hu.le, Real.rpow_two]; ring

lemma G_contOn : ContinuousOn G (Set.Ioi 0) := by
  intro u hu
  have hu' : (0:ℝ) < u := hu
  have h1 : 1 - Real.exp (-Real.sqrt u) ≠ 0 := by have := exp_lt _ (Real.sqrt_pos.2 hu'); linarith
  unfold G hh
  refine ContinuousAt.continuousWithinAt ?_
  refine ContinuousAt.neg (ContinuousAt.log ?_ h1)
  fun_prop

lemma G_int : MeasureTheory.IntegrableOn G (Set.Ioi 0) := by
  have hm : MeasureTheory.AEStronglyMeasurable G (MeasureTheory.volume.restrict (Set.Ioi 0)) := G_contOn.aestronglyMeasurable measurableSet_Ioi
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one (α := ℝ)), MeasureTheory.integrableOn_union]
  constructor
  · have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => u ^ (-(1/4) : ℝ)) (Set.Ioc 0 1) := by
      have := intervalIntegral.intervalIntegrable_rpow' (a := 0) (b := 1) (r := -(1/4)) (by norm_num)
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at this
    refine h1.mono' (hm.mono_set Set.Ioc_subset_Ioi_self) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_of_nonneg (G_pos u hu.1).le]; exact G_small u hu.1
  · have h1 : MeasureTheory.IntegrableOn (fun u : ℝ => 24 * u ^ (-2 : ℝ)) (Set.Ioi 1) := (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 24
    refine h1.mono' (hm.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : (0:ℝ) < u := lt_trans one_pos hu
    rw [Real.norm_of_nonneg (G_pos u hu0).le]; exact G_large u hu0

noncomputable def Iz : ℝ := ∫ u in Set.Ioi (0:ℝ), G u

lemma Iz_pos : 0 < Iz := by
  unfold Iz
  rw [MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae]
  · have : Set.Ioi (0:ℝ) ⊆ Function.support G ∩ Set.Ioi 0 := fun u hu => ⟨(G_pos u hu).ne', hu⟩
    refine lt_of_lt_of_le ?_ (MeasureTheory.measure_mono this)
    simp
  · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with u hu
    exact (G_pos u hu).le
  · exact G_int

/-- Riemann sums. -/
lemma riemann (s : ℕ → ℝ) (D : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) (hD : Tendsto (fun n => s n * D n) atTop atTop) (hD1 : ∀ n, 1 ≤ D n) :
    Tendsto (fun n => s n * ∑ k ∈ Icc 1 (D n), G (s n * k)) atTop (𝓝 Iz) := by
  have hii : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable G MeasureTheory.volume a b := by
    intro a b ha hb
    rw [intervalIntegrable_iff]
    refine G_int.mono_set fun x hx => ?_
    rw [Set.mem_uIoc] at hx
    rcases hx with h | h
    · exact lt_of_le_of_lt ha h.1
    · exact lt_of_le_of_lt hb h.1
  have hP0 : Tendsto (fun x : ℝ => ∫ u in (0:ℝ)..x, G u) (𝓝[>] 0) (𝓝 0) := by
    have hb : ∀ x : ℝ, 0 < x → ‖∫ u in (0:ℝ)..x, G u‖ ≤ x ^ (3/4 : ℝ) * (4/3) := by
      intro x hx
      have h1 : ∫ u in (0:ℝ)..x, u ^ (-(1/4) : ℝ) = x ^ (3/4 : ℝ) * (4/3) := by
        rw [integral_rpow (Or.inl (by norm_num)), Real.zero_rpow (by norm_num)]; norm_num; ring
      rw [← h1]
      refine intervalIntegral.norm_integral_le_of_norm_le hx.le ?_ (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
      refine Eventually.of_forall fun u hu => ?_
      rw [Real.norm_of_nonneg (G_pos u hu.1).le]; exact G_small u hu.1
    refine squeeze_zero_norm' (a := fun x : ℝ => x ^ (3/4 : ℝ) * (4/3)) ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with x hx using hb x hx
    · have : Tendsto (fun x : ℝ => x ^ (3/4 : ℝ) * (4/3)) (𝓝 0) (𝓝 ((0:ℝ) ^ (3/4 : ℝ) * (4/3))) := ((Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto).mul_const _
      rw [Real.zero_rpow (by norm_num), zero_mul] at this
      exact this.mono_left nhdsWithin_le_nhds
  have hPinf : Tendsto (fun x : ℝ => ∫ u in (0:ℝ)..x, G u) atTop (𝓝 Iz) := MeasureTheory.intervalIntegral_tendsto_integral_Ioi 0 G_int tendsto_id
  have hsw : Tendsto s atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.2 ⟨hs0, Eventually.of_forall hs⟩
  have hDc : Tendsto (fun n => s n * ((D n : ℝ) + 1)) atTop atTop := tendsto_atTop_mono (fun n => by have := (hs n).le; nlinarith) hD
  have hlow : Tendsto (fun n => (∫ u in (0:ℝ)..(s n * ((D n : ℝ) + 1)), G u) - ∫ u in (0:ℝ)..(s n), G u) atTop (𝓝 (Iz - 0)) := (hPinf.comp hDc).sub (hP0.comp hsw)
  rw [sub_zero] at hlow
  have hup : Tendsto (fun n => s n ^ (3/4 : ℝ) + ∫ u in (0:ℝ)..(s n * (D n : ℝ)), G u) atTop (𝓝 (0 + Iz)) := by
    refine Tendsto.add ?_ (hPinf.comp hD)
    have := ((Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto).comp hs0
    rwa [Real.zero_rpow (by norm_num)] at this
  rw [zero_add] at hup
  have hanti : ∀ n (a b : ℝ), 0 < a → AntitoneOn (fun x => G (s n * x)) (Set.Icc a b) := by
    intro n a b ha x hx y _ hxy
    exact G_anti _ _ (mul_pos (hs n) (lt_of_lt_of_le ha hx.1)) (mul_le_mul_of_nonneg_left hxy (hs n).le)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun n => ?_) (fun n => ?_)
  · have h1 := AntitoneOn.integral_le_sum_Ico (a := 1) (b := D n + 1) (f := fun x => G (s n * x)) (by omega) (by
      have := hanti n ((1:ℕ):ℝ) ((D n + 1 : ℕ):ℝ) (by norm_num); exact this)
    have h2 : s n * ∫ x in (((1:ℕ):ℝ))..(((D n + 1 : ℕ):ℝ)), G (s n * x) = ∫ u in (s n)..(s n * ((D n : ℝ) + 1)), G u := by
      rw [intervalIntegral.integral_comp_mul_left (fun u => G u) (hs n).ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hs n).ne', one_mul]
      push_cast; rw [mul_one]
    have h3 : (∫ u in (0:ℝ)..(s n * ((D n : ℝ) + 1)), G u) - ∫ u in (0:ℝ)..(s n), G u = ∫ u in (s n)..(s n * ((D n : ℝ) + 1)), G u := by
      rw [intervalIntegral.integral_interval_sub_left (hii _ _ le_rfl (by have := hs n; positivity)) (hii _ _ le_rfl (hs n).le)]
    beta_reduce
    rw [h3, ← h2]
    refine mul_le_mul_of_nonneg_left (h1.trans (le_of_eq ?_)) (hs n).le
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_Ico, mem_Icc]; omega
  · have h1 := AntitoneOn.sum_le_integral_Ico (a := 1) (b := D n) (f := fun x => G (s n * x)) (hD1 n) (by
      have := hanti n ((1:ℕ):ℝ) ((D n : ℕ):ℝ) (by norm_num); exact this)
    have h2 : s n * ∫ x in (((1:ℕ):ℝ))..(((D n : ℕ):ℝ)), G (s n * x) = ∫ u in (s n)..(s n * (D n : ℝ)), G u := by
      rw [intervalIntegral.integral_comp_mul_left (fun u => G u) (hs n).ne', smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ (hs n).ne', one_mul]
      push_cast; rw [mul_one]
    have h3 : (∫ u in (0:ℝ)..(s n * (D n : ℝ)), G u) - ∫ u in (0:ℝ)..(s n), G u = ∫ u in (s n)..(s n * (D n : ℝ)), G u := by
      rw [intervalIntegral.integral_interval_sub_left (hii _ _ le_rfl (by have := hs n; positivity)) (hii _ _ le_rfl (hs n).le)]
    have h4 : 0 ≤ ∫ u in (0:ℝ)..(s n), G u := by
      rw [intervalIntegral.integral_of_le (hs n).le]
      refine MeasureTheory.setIntegral_nonneg measurableSet_Ioc fun u hu => (G_pos u hu.1).le
    have h5 : ∑ k ∈ Icc 1 (D n), G (s n * k) = G (s n * (1:ℕ)) + ∑ i ∈ Ico 1 (D n), G (s n * ((i + 1 : ℕ) : ℝ)) := by
      have e : Icc 1 (D n) = Ico 1 (D n + 1) := by ext k; simp only [mem_Ico, mem_Icc]; omega
      rw [e, sum_eq_sum_Ico_succ_bot (show 1 < D n + 1 by have := hD1 n; omega)]
      congr 1
      rw [sum_Ico_add' (fun i : ℕ => G (s n * (i:ℝ))) 1 (D n) 1]
    have h6 : s n * G (s n) ≤ s n ^ (3/4 : ℝ) := by
      calc s n * G (s n) ≤ s n * s n ^ (-(1/4) : ℝ) := mul_le_mul_of_nonneg_left (G_small _ (hs n)) (hs n).le
        _ = s n ^ (1:ℝ) * s n ^ (-(1/4) : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add (hs n)]; norm_num
    rw [h5, mul_add, Nat.cast_one, mul_one]
    have h7 := mul_le_mul_of_nonneg_left h1 (hs n).le
    rw [h2, ← h3] at h7
    beta_reduce
    linarith

lemma abel_gen (ϑ H : ℕ → ℝ) (c C : ℝ) (hϑ : ∀ N, ∑ i ∈ Icc 1 N, ϑ i ≤ c * N + C) (hH : ∀ i, 1 ≤ i → H (i + 1) ≤ H i) (N : ℕ) (hN : 1 ≤ N) (hHN : 0 ≤ H N) :
    ∑ i ∈ Icc 1 N, ϑ i * H i ≤ c * ∑ i ∈ Icc 1 N, H i + C * H 1 := by
  have key : ∑ i ∈ Icc 1 N, ϑ i * H i ≤ c * ∑ i ∈ Icc 1 N, H i + C * H 1 + (∑ i ∈ Icc 1 N, ϑ i - c * N - C) * H N := by
    clear hHN
    induction N, hN using Nat.le_induction with
    | base => simp; ring_nf; exact le_rfl
    | succ N hN ih =>
      rw [sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega), sum_Icc_succ_top (by omega)]
      have h1 := hϑ N
      have h2 := hH N hN
      push_cast
      nlinarith
  have h1 := hϑ N
  have : (∑ i ∈ Icc 1 N, ϑ i - c * N - C) * H N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by linarith) hHN
  linarith

noncomputable def ρ : ℝ := 6 / Real.pi ^ 2
lemma ρ_pos : 0 < ρ := by unfold ρ; have := Real.pi_pos; positivity

lemma sf_close (η : ℝ) (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, |∑ i ∈ Icc 1 N, PNT.sf i - ρ * N| ≤ η * N + C := by
  have h := (Metric.tendsto_atTop.1 PNT.sf_lim) η hη
  obtain ⟨N0, hN0⟩ := h
  have hρ := ρ_pos
  refine ⟨(1 + ρ) * N0, by positivity, fun N => ?_⟩
  by_cases hN : N0 ≤ N ∧ 0 < N
  · have h1 := hN0 N hN.1
    have hNr : (0:ℝ) < N := by exact_mod_cast hN.2
    rw [Real.dist_eq] at h1
    have e : ∑ i ∈ Icc 1 N, PNT.sf i - ρ * N = ((∑ i ∈ Icc 1 N, PNT.sf i) / N - 6 / Real.pi ^ 2) * N := by unfold ρ; field_simp
    rw [e, abs_mul, abs_of_pos hNr]
    have : 0 ≤ (1 + ρ) * (N0:ℝ) := by positivity
    nlinarith
  · have hle : N ≤ N0 := by
      by_contra hc; exact hN ⟨by omega, by omega⟩
    have hNr : (N:ℝ) ≤ N0 := by exact_mod_cast hle
    have h1 : |∑ i ∈ Icc 1 N, PNT.sf i| ≤ N := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ i ∈ Icc 1 N, (1:ℝ) := sum_le_sum fun i _ => PNT.sf_abs i
        _ = N := by simp
    have h2 := abs_sub (∑ i ∈ Icc 1 N, PNT.sf i) (ρ * N)
    rw [abs_of_nonneg (by positivity : 0 ≤ ρ * (N:ℝ))] at h2
    have : 0 ≤ η * (N:ℝ) := by positivity
    nlinarith

/-- Weighted Riemann sums over squarefree numbers. -/
theorem riemann_sf (s : ℕ → ℝ) (D : ℕ → ℕ) (hs : ∀ n, 0 < s n) (hs0 : Tendsto s atTop (𝓝 0)) (hD : Tendsto (fun n => s n * D n) atTop atTop) (hD1 : ∀ n, 1 ≤ D n) :
    Tendsto (fun n => s n * ∑ k ∈ Icc 1 (D n), PNT.sf k * G (s n * k)) atTop (𝓝 (ρ * Iz)) := by
  have hR := riemann s D hs hs0 hD hD1
  have hI := Iz_pos
  have hG1 : Tendsto (fun n => s n * G (s n)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => s n ^ (3/4 : ℝ)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto).comp hs0
      rwa [Real.zero_rpow (by norm_num)] at this
    refine squeeze_zero (fun n => mul_nonneg (hs n).le (G_pos _ (hs n)).le) (fun n => ?_) h1
    calc s n * G (s n) ≤ s n * s n ^ (-(1/4) : ℝ) := mul_le_mul_of_nonneg_left (G_small _ (hs n)) (hs n).le
      _ = s n ^ (1:ℝ) * s n ^ (-(1/4) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (hs n)]; norm_num
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨C, hC0, hC⟩ := sf_close (ε / (8 * (Iz + 1))) (by positivity)
  have hρ := ρ_pos
  have e1 := (Metric.tendsto_nhds.1 hR) (min 1 (ε / (8 * ρ))) (by positivity)
  have e2 := hG1.eventually (gt_mem_nhds (show (0:ℝ) < ε / (8 * (C + 1)) by positivity))
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (e1.and e2)
  refine ⟨N0, fun n hn => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 n (by omega)
  set A := ∑ k ∈ Icc 1 (D n), G (s n * k) with hA
  set B := ∑ k ∈ Icc 1 (D n), PNT.sf k * G (s n * k) with hB
  have hsn := hs n
  have hHmono : ∀ i : ℕ, 1 ≤ i → G (s n * ((i + 1 : ℕ):ℝ)) ≤ G (s n * (i:ℝ)) := by
    intro i hi
    have : (0:ℝ) < i := by exact_mod_cast hi
    refine G_anti _ _ (by positivity) (mul_le_mul_of_nonneg_left (by push_cast; linarith) hsn.le)
  have hDpos : (0:ℝ) < D n := by exact_mod_cast hD1 n
  have hHN : 0 ≤ G (s n * (D n : ℝ)) := (G_pos _ (by positivity)).le
  set η := ε / (8 * (Iz + 1)) with hη
  have up := abel_gen PNT.sf (fun k => G (s n * k)) (ρ + η) C (fun N => by have := (abs_le.1 (hC N)).2; nlinarith) hHmono (D n) (hD1 n) hHN
  have lo := abel_gen (fun k => -PNT.sf k) (fun k => G (s n * k)) (-(ρ - η)) C (fun N => by
    rw [sum_neg_distrib]; have := (abs_le.1 (hC N)).1; nlinarith) hHmono (D n) (hD1 n) hHN
  simp only [neg_mul, sum_neg_distrib, Nat.cast_one, mul_one] at up lo
  rw [Real.dist_eq] at h1 ⊢
  have hm1 : |s n * A - Iz| < 1 := lt_of_lt_of_le h1 (min_le_left _ _)
  have hm2 : |s n * A - Iz| < ε / (8 * ρ) := lt_of_lt_of_le h1 (min_le_right _ _)
  rw [abs_lt] at hm1 hm2
  have hηA : η * (s n * A) ≤ ε / 8 := by
    have : s n * A ≤ Iz + 1 := by linarith
    calc η * (s n * A) ≤ η * (Iz + 1) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε / 8 := by rw [hη]; field_simp
  have hCG : C * (s n * G (s n)) ≤ ε / 8 := by
    have h3 : C * (s n * G (s n)) ≤ C * (ε / (8 * (C + 1))) := mul_le_mul_of_nonneg_left h2.le hC0
    have h4 : C * (ε / (8 * (C + 1))) ≤ ε / 8 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith
  have hρ1 : ρ * (s n * A - Iz) < ε / 8 := by
    calc ρ * (s n * A - Iz) < ρ * (ε / (8 * ρ)) := mul_lt_mul_of_pos_left hm2.2 hρ
      _ = ε / 8 := by field_simp
  have hρ2 : -(ε / 8) < ρ * (s n * A - Iz) := by
    calc -(ε / 8) = ρ * (-(ε / (8 * ρ))) := by field_simp
      _ < _ := mul_lt_mul_of_pos_left hm2.1 hρ
  have up2 := mul_le_mul_of_nonneg_left up hsn.le
  have lo2 := mul_le_mul_of_nonneg_left lo hsn.le
  rw [abs_lt]
  constructor <;> nlinarith

/-! ### counting -/

def Sq (D : ℕ) : Finset ℕ := (Icc 2 D).filter Squarefree
abbrev Ix (D : ℕ) := {d // d ∈ Sq D}

noncomputable def σ (D : ℕ) (m : Ix D → ℕ) : ℝ := ∑ i, (m i : ℝ) * Real.sqrt (i : ℕ)

lemma σ_nonneg (D : ℕ) (m : Ix D → ℕ) : 0 ≤ σ D m := sum_nonneg fun i _ => by positivity

lemma sq_mem (D : ℕ) (i : Ix D) : 2 ≤ (i : ℕ) ∧ (i : ℕ) ≤ D ∧ Squarefree (i : ℕ) := by
  have := i.2
  unfold Sq at this
  rw [mem_filter, mem_Icc] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

open Classical in
noncomputable def Bx (D M : ℕ) (y : ℝ) : Finset (Ix D → ℕ) := (Fintype.piFinset fun _ : Ix D => range M).filter (fun m => σ D m < y)

noncomputable def val (n D : ℕ) (m : Ix D → ℕ) : ℝ := σ D m + ⌈(n:ℝ) - σ D m⌉

lemma coe_ms (s : Multiset ℕ) : (s.map (fun k => Real.sqrt (k:ℝ))).sum = (s.map (fun k : ℕ => Real.sqrt (k:ℝ))).sum := by
  simp [Multiset.bind_def, Multiset.pure_def]

lemma prod_one_sub_ge {ι : Type*} (S : Finset ι) (x : ι → ℝ) (h0 : ∀ i, 0 ≤ x i) (h1 : ∀ i, x i ≤ 1) : 1 - ∑ i ∈ S, x i ≤ ∏ i ∈ S, (1 - x i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have h2 : ∏ i ∈ S, (1 - x i) ≤ 1 := prod_le_one (fun i _ => by linarith [h1 i]) fun i _ => by linarith [h0 i]
    have h3 : 0 ≤ ∏ i ∈ S, (1 - x i) := prod_nonneg fun i _ => by linarith [h1 i]
    nlinarith [h0 a, h1 a]

/-- Every sum of square roots has the canonical form. -/
lemma canon (s : Multiset ℕ) (hs : ∀ k ∈ s, 1 ≤ k) : ∃ f : ℕ → ℕ, (∀ d, f d ≠ 0 → Squarefree d) ∧ ∃ N : ℕ, (∀ d, N < d → f d = 0) ∧ (s.map (fun k : ℕ => Real.sqrt (k : ℝ))).sum = ∑ d ∈ Icc 1 N, (f d : ℝ) * Real.sqrt d := by
  classical
  induction s using Multiset.induction with
  | empty => exact ⟨fun _ => 0, fun d h => absurd rfl h, 0, fun _ _ => rfl, by simp⟩
  | cons k s ih =>
    obtain ⟨f, h1, N, h2, h3⟩ := ih (fun j hj => hs j (Multiset.mem_cons_of_mem hj))
    have hk := hs k (Multiset.mem_cons_self k s)
    obtain ⟨a, b, hab, ha⟩ := Nat.sq_mul_squarefree k
    have ha0 : 1 ≤ a := by
      rcases Nat.eq_zero_or_pos a with h | h
      · subst h; simp at hab; omega
      · exact h
    refine ⟨fun d => f d + if d = a then b else 0, fun d hd => ?_, max N a, fun d hd => ?_, ?_⟩
    · by_cases h : d = a
      · rw [h]; exact ha
      · beta_reduce at hd
        rw [if_neg h, add_zero] at hd; exact h1 d hd
    · beta_reduce
      rw [h2 d (by omega), if_neg (by omega)]
    · rw [Multiset.map_cons, Multiset.sum_cons, h3]
      have e1 : ∑ d ∈ Icc 1 (max N a), (f d : ℝ) * Real.sqrt d = ∑ d ∈ Icc 1 N, (f d : ℝ) * Real.sqrt d := by
        symm
        refine sum_subset (Icc_subset_Icc_right (le_max_left _ _)) fun d hd hnd => ?_
        rw [mem_Icc] at hd hnd
        rw [h2 d (by omega)]; simp
      have e2 : Real.sqrt k = b * Real.sqrt a := by
        rw [← hab]; push_cast
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      push_cast
      simp_rw [add_mul]
      rw [sum_add_distrib, e1, e2, add_comm]
      congr 1
      rw [sum_eq_single a]
      · simp
      · intro d _ hd; simp [hd]
      · intro h; exact absurd (mem_Icc.2 ⟨ha0, le_max_right _ _⟩) h

abbrev XX (n : ℕ) : Set ℝ := {x : ℝ | (n : ℝ) ≤ x ∧ x < (n : ℝ) + 1 ∧
    ∃ s : Multiset ℕ, (∀ k ∈ s, 1 ≤ k) ∧ x = (s.map (fun k => Real.sqrt (k : ℝ))).sum}

lemma sum_Sq (D : ℕ) (g : ℕ → ℝ) : ∑ i : Ix D, g (i : ℕ) = ∑ d ∈ Sq D, g d := Finset.sum_coe_sort (Sq D) g

lemma X_sub (n D M : ℕ) (hD : (n + 1) ^ 2 ≤ D) (hM : n + 1 ≤ M) : XX n ⊆ (fun m => val n D m) '' (Bx D M ((n:ℝ) + 1) : Set (Ix D → ℕ)) := by
  classical
  rintro x ⟨h1, h2, s, hs, hx⟩
  obtain ⟨f, f1, N, f2, f3⟩ := canon s hs
  rw [coe_ms] at hx
  rw [← hx] at f3
  have hterm : ∀ d, 1 ≤ d → (f d : ℝ) * Real.sqrt d ≤ x := by
    intro d hd
    by_cases hN : d ≤ N
    · rw [f3]; exact single_le_sum (f := fun d : ℕ => (f d : ℝ) * Real.sqrt d) (fun i _ => by positivity) (mem_Icc.2 ⟨hd, hN⟩)
    · rw [f2 d (by omega), f3]; simp; exact sum_nonneg fun i _ => by positivity
  have hfM : ∀ d, 1 ≤ d → f d < n + 1 := by
    intro d hd
    have h := hterm d hd
    have hs1 : 1 ≤ Real.sqrt d := Real.one_le_sqrt.2 (by exact_mod_cast hd)
    have : (f d : ℝ) < (n:ℝ) + 1 := by
      have : (f d : ℝ) ≤ f d * Real.sqrt d := le_mul_of_one_le_right (by positivity) hs1
      linarith
    exact_mod_cast this
  have hfD : ∀ d, D < d → f d = 0 := by
    intro d hd
    by_contra h0
    have h := hterm d (by omega)
    have hf1 : (1:ℝ) ≤ f d := by exact_mod_cast Nat.pos_of_ne_zero h0
    have hsd : (n:ℝ) + 1 ≤ Real.sqrt d := by
      refine Real.le_sqrt_of_sq_le ?_
      have : (n + 1) ^ 2 ≤ d := by omega
      exact_mod_cast this
    have : Real.sqrt d ≤ f d * Real.sqrt d := le_mul_of_one_le_left (by positivity) hf1
    linarith
  set m : Ix D → ℕ := fun i => f (i : ℕ) with hm
  have hxs : x = f 1 + σ D m := by
    have e1 : ∑ d ∈ Icc 1 N, (f d : ℝ) * Real.sqrt d = ∑ d ∈ Icc 1 (max N (max D 1)), (f d : ℝ) * Real.sqrt d := by
      refine sum_subset (Icc_subset_Icc_right (le_max_left _ _)) fun d hd hnd => ?_
      rw [mem_Icc] at hd hnd
      rw [f2 d (by omega)]; simp
    have e2 : σ D m = ∑ d ∈ Sq D, (f d : ℝ) * Real.sqrt d := sum_Sq D (fun d => (f d : ℝ) * Real.sqrt d)
    have e3 : ∑ d ∈ Icc 1 (max N (max D 1)), (f d : ℝ) * Real.sqrt d = ∑ d ∈ insert 1 (Sq D), (f d : ℝ) * Real.sqrt d := by
      symm
      refine sum_subset ?_ fun d hd hnd => ?_
      · intro d hd
        rw [mem_insert, Sq, mem_filter, mem_Icc] at hd
        rw [mem_Icc]
        rcases hd with rfl | hd
        · exact ⟨le_rfl, (le_max_right D 1).trans (le_max_right _ _)⟩
        · exact ⟨by omega, hd.1.2.trans ((le_max_left D 1).trans (le_max_right _ _))⟩
      · rw [mem_Icc] at hd
        rw [mem_insert, Sq, mem_filter, mem_Icc] at hnd
        have : f d = 0 := by
          by_contra h0
          have hsq := f1 d h0
          have hdD : d ≤ D := by
            by_contra hc; exact h0 (hfD d (by omega))
          apply hnd
          by_cases hd1 : d = 1
          · exact Or.inl hd1
          · exact Or.inr ⟨⟨by omega, hdD⟩, hsq⟩
        rw [this]; simp
    rw [f3, e1, e3, sum_insert (by rw [Sq, mem_filter, mem_Icc]; omega), e2]
    simp
  refine ⟨m, ?_, ?_⟩
  · rw [mem_coe, Bx, mem_filter, Fintype.mem_piFinset]
    refine ⟨fun i => ?_, ?_⟩
    · rw [mem_range]; exact lt_of_lt_of_le (hfM _ (by have := sq_mem D i; omega)) hM
    · have : (0:ℝ) ≤ f 1 := by positivity
      linarith
  · beta_reduce
    unfold val
    have hceil : ⌈(n:ℝ) - σ D m⌉ = (f 1 : ℤ) := by
      rw [Int.ceil_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hceil, hxs]; push_cast; ring

lemma val_mem (n D M : ℕ) (m : Ix D → ℕ) (hm : m ∈ Bx D M ((n:ℝ) + 1)) : val n D m ∈ XX n := by
  classical
  rw [Bx, mem_filter] at hm
  have hc1 := Int.le_ceil ((n:ℝ) - σ D m)
  have hc2 := Int.ceil_lt_add_one ((n:ℝ) - σ D m)
  have hc0 : 0 ≤ ⌈(n:ℝ) - σ D m⌉ := by
    by_contra hc
    have h1 : ⌈(n:ℝ) - σ D m⌉ ≤ -1 := by omega
    have h2 : ((⌈(n:ℝ) - σ D m⌉ : ℤ) : ℝ) ≤ -1 := by exact_mod_cast h1
    linarith [hm.2]
  obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hc0
  have hcr : ((⌈(n:ℝ) - σ D m⌉ : ℤ) : ℝ) = c := by rw [hc]; simp
  unfold val
  refine ⟨by linarith, by linarith, (∑ i : Ix D, Multiset.replicate (m i) (i : ℕ)) + Multiset.replicate c 1, ?_, ?_⟩
  · intro k hk
    rw [Multiset.mem_add, Multiset.mem_sum] at hk
    rcases hk with ⟨i, _, hi⟩ | hk
    · rw [Multiset.eq_of_mem_replicate hi]; have := sq_mem D i; omega
    · rw [Multiset.eq_of_mem_replicate hk]
  · rw [coe_ms, Multiset.map_add, Multiset.sum_add, Multiset.map_replicate, Multiset.sum_replicate, hcr]
    have e : ((∑ i : Ix D, Multiset.replicate (m i) (i : ℕ)).map (fun k : ℕ => Real.sqrt (k:ℝ))).sum = σ D m := by
      have h1 := map_sum (Multiset.mapAddMonoidHom (fun k : ℕ => Real.sqrt (k:ℝ))) (fun i : Ix D => Multiset.replicate (m i) (i : ℕ)) univ
      simp only [Multiset.coe_mapAddMonoidHom] at h1
      rw [h1, Multiset.sum_sum]
      unfold σ
      refine sum_congr rfl fun i _ => ?_
      rw [Multiset.map_replicate, Multiset.sum_replicate, nsmul_eq_mul]
    rw [e]; simp

lemma val_inj (n D M : ℕ) : Set.InjOn (fun m => val n D m) (Bx D M ((n:ℝ) + 1) : Set (Ix D → ℕ)) := by
  classical
  intro m _ m' _ h
  have h' : val n D m = val n D m' := h
  unfold val at h'
  set c : ℕ → ℚ := fun d => if hd : d ∈ Sq D then (m ⟨d, hd⟩ : ℚ) - m' ⟨d, hd⟩ else (if d = 1 then ((⌈(n:ℝ) - σ D m⌉ : ℚ) - ⌈(n:ℝ) - σ D m'⌉) else 0) with hc
  have h1n : 1 ∉ Sq D := by rw [Sq, mem_filter, mem_Icc]; omega
  have hrel : ∑ d ∈ insert 1 (Sq D), (c d : ℝ) * Real.sqrt d = 0 := by
    rw [sum_insert h1n]
    have e1 : c 1 = (⌈(n:ℝ) - σ D m⌉ : ℚ) - ⌈(n:ℝ) - σ D m'⌉ := by simp only [hc, dif_neg h1n, if_true]
    have e2 : ∑ d ∈ Sq D, (c d : ℝ) * Real.sqrt d = σ D m - σ D m' := by
      rw [← sum_Sq D (fun d => (c d : ℝ) * Real.sqrt d)]
      unfold σ
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      have : c (i : ℕ) = (m i : ℚ) - m' i := by simp only [hc, dif_pos i.2]
      rw [this]; push_cast; ring
    rw [e1, e2]; push_cast; simp; linarith
  have hind := indep (insert 1 (Sq D)) (by
    intro d hd
    rw [mem_insert, Sq, mem_filter] at hd
    rcases hd with rfl | hd
    · exact squarefree_one
    · exact hd.2) c hrel
  funext i
  have h3 := hind (i : ℕ) (mem_insert_of_mem i.2)
  have : c (i : ℕ) = (m i : ℚ) - m' i := by simp only [hc, dif_pos i.2]
  rw [this] at h3
  have h4 : (m i : ℚ) = m' i := by linarith
  exact_mod_cast h4

lemma a_eq (n D M : ℕ) (hD : (n + 1) ^ 2 ≤ D) (hM : n + 1 ≤ M) : OMA.S_oeis_a397045.a n = (Bx D M ((n:ℝ) + 1)).card := by
  have h1 : XX n = (fun m => val n D m) '' (Bx D M ((n:ℝ) + 1) : Set (Ix D → ℕ)) := by
    refine Set.Subset.antisymm (X_sub n D M hD hM) ?_
    rintro _ ⟨m, hm, rfl⟩
    exact val_mem n D M m hm
  have : OMA.S_oeis_a397045.a n = (XX n).ncard := rfl
  rw [this, h1, (val_inj n D M).ncard_image, Set.ncard_coe_finset]

/-! ### Boltzmann weights -/

noncomputable def Λ (D : ℕ) (t : ℝ) : ℝ := ∑ d ∈ Sq D, hh (t * Real.sqrt d)
noncomputable def Z (D M : ℕ) (t : ℝ) : ℝ := ∑ m ∈ Fintype.piFinset fun _ : Ix D => range M, Real.exp (-(t * σ D m))

lemma Z_prod (D M : ℕ) (t : ℝ) : Z D M t = ∏ i : Ix D, ∑ j ∈ range M, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ j := by
  classical
  unfold Z
  rw [← Finset.sum_prod_piFinset (range M) (fun (i : Ix D) j => Real.exp (-(t * Real.sqrt (i : ℕ))) ^ j)]
  refine sum_congr rfl fun m _ => ?_
  simp_rw [← Real.exp_nat_mul]
  rw [← Real.exp_sum]
  congr 1
  unfold σ
  rw [mul_sum, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by ring

lemma expΛ (D : ℕ) (t : ℝ) (ht : 0 < t) : Real.exp (Λ D t) = ∏ i : Ix D, (1 - Real.exp (-(t * Real.sqrt (i : ℕ))))⁻¹ := by
  have : Λ D t = ∑ i : Ix D, hh (t * Real.sqrt (i : ℕ)) := (sum_Sq D (fun d => hh (t * Real.sqrt d))).symm
  rw [this, Real.exp_sum]
  refine prod_congr rfl fun i _ => ?_
  have hi : (0:ℝ) < (i : ℕ) := by exact_mod_cast (by have := sq_mem D i; omega : 0 < (i : ℕ))
  have := exp_lt (t * Real.sqrt (i : ℕ)) (mul_pos ht (Real.sqrt_pos.2 hi))
  unfold hh
  rw [Real.exp_neg (Real.log _), Real.exp_log (by linarith)]

lemma Z_le (D M : ℕ) (t : ℝ) (ht : 0 < t) : Z D M t ≤ Real.exp (Λ D t) := by
  rw [Z_prod, expΛ D t ht]
  refine prod_le_prod (fun i _ => sum_nonneg fun j _ => by positivity) fun i _ => ?_
  have hi : (0:ℝ) < (i : ℕ) := by exact_mod_cast (by have := sq_mem D i; omega : 0 < (i : ℕ))
  have hlt := exp_lt (t * Real.sqrt (i : ℕ)) (mul_pos ht (Real.sqrt_pos.2 hi))
  rw [← tsum_geometric_of_lt_one (Real.exp_pos _).le hlt]
  exact (summable_geometric_of_lt_one (Real.exp_pos _).le hlt).sum_le_tsum _ fun _ _ => by positivity

lemma Z_ge (D M : ℕ) (t : ℝ) (ht : 0 < t) (hM : (D:ℝ) * Real.exp (-(t * M)) ≤ 1/2) : Real.exp (Λ D t) / 2 ≤ Z D M t := by
  rw [Z_prod, expΛ D t ht]
  have h1 : ∀ i : Ix D, ∑ j ∈ range M, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ j = (1 - Real.exp (-(t * Real.sqrt (i : ℕ))))⁻¹ * (1 - Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M) := by
    intro i
    have hi : (0:ℝ) < (i : ℕ) := by exact_mod_cast (by have := sq_mem D i; omega : 0 < (i : ℕ))
    have hlt := exp_lt (t * Real.sqrt (i : ℕ)) (mul_pos ht (Real.sqrt_pos.2 hi))
    rw [geom_sum_eq hlt.ne]
    have h2 : Real.exp (-(t * Real.sqrt (i : ℕ))) - 1 ≠ 0 := by linarith
    have h3 : 1 - Real.exp (-(t * Real.sqrt (i : ℕ))) ≠ 0 := by linarith
    field_simp
    ring
  simp_rw [h1]
  rw [prod_mul_distrib, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (prod_nonneg fun i _ => inv_nonneg.2 ?_)
  · have hx : ∀ i : Ix D, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M ≤ Real.exp (-(t * M)) := by
      intro i
      have hi : (1:ℝ) ≤ (i : ℕ) := by exact_mod_cast (by have := sq_mem D i; omega : 1 ≤ (i : ℕ))
      have hs := Real.one_le_sqrt.2 hi
      rw [← Real.exp_nat_mul, Real.exp_le_exp]
      have : t * M ≤ t * M * Real.sqrt (i : ℕ) := le_mul_of_one_le_right (by positivity) hs
      linarith
    have h2 : 1 - ∑ i : Ix D, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M ≤ ∏ i : Ix D, (1 - Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M) := by
      refine prod_one_sub_ge _ _ (fun i => by positivity) (fun i => ?_)
      exact pow_le_one₀ (by positivity) (Real.exp_le_one_iff.2 (by have : 0 ≤ t * Real.sqrt (i : ℕ) := (by positivity); linarith))
    have h3 : ∑ i : Ix D, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M ≤ D * Real.exp (-(t * M)) := by
      calc _ ≤ ∑ i : Ix D, Real.exp (-(t * M)) := sum_le_sum fun i _ => hx i
        _ = (Sq D).card * Real.exp (-(t * M)) := by rw [sum_const, nsmul_eq_mul]; simp
        _ ≤ _ := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            have : (Sq D).card ≤ D := (card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
            exact_mod_cast this
    calc (2:ℝ)⁻¹ = 1 - 1/2 := by norm_num
      _ ≤ 1 - ∑ i : Ix D, Real.exp (-(t * Real.sqrt (i : ℕ))) ^ M := by linarith
      _ ≤ _ := h2
  · have hi : (0:ℝ) < (i : ℕ) := by exact_mod_cast (by have := sq_mem D i; omega : 0 < (i : ℕ))
    have hlt := exp_lt (t * Real.sqrt (i : ℕ)) (mul_pos ht (Real.sqrt_pos.2 hi))
    linarith

lemma count_up (D M : ℕ) (t y : ℝ) (ht : 0 < t) : ((Bx D M y).card : ℝ) ≤ Real.exp (t * y + Λ D t) := by
  classical
  have h : ((Bx D M y).card : ℝ) * Real.exp (-(t * y)) ≤ Z D M t := by
    unfold Z
    rw [← nsmul_eq_mul, ← sum_const]
    calc _ ≤ ∑ m ∈ Bx D M y, Real.exp (-(t * σ D m)) := by
          refine sum_le_sum fun m hm => ?_
          rw [Bx, mem_filter] at hm
          rw [Real.exp_le_exp]; nlinarith [hm.2]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le
  have h2 := h.trans (Z_le D M t ht)
  have h3 := mul_le_mul_of_nonneg_right h2 (Real.exp_pos (t * y)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one, ← Real.exp_add] at h3
  rwa [add_comm]

lemma count_low (D M : ℕ) (t y1 y2 η : ℝ) (ht : 0 < t) (hη : 0 < η) (hη1 : η < 1) (hM : (D:ℝ) * Real.exp (-(t * M)) ≤ 1/2)
    (hT1 : Λ D ((1 + η) * t) + η * t * y1 ≤ Λ D t - Real.log 8) (hT2 : Λ D ((1 - η) * t) - η * t * y2 ≤ Λ D t - Real.log 8) :
    Real.exp (t * y1 + Λ D t) / 4 ≤ ((Bx D M y2).card : ℝ) := by
  classical
  have hZ := Z_ge D M t ht hM
  set B := Fintype.piFinset fun _ : Ix D => range M with hB
  have hsplit : Z D M t ≤ ∑ m ∈ B.filter (fun m => σ D m ≤ y1), Real.exp (-(t * σ D m)) + ∑ m ∈ B.filter (fun m => y2 ≤ σ D m), Real.exp (-(t * σ D m)) + ∑ m ∈ B.filter (fun m => y1 < σ D m ∧ σ D m < y2), Real.exp (-(t * σ D m)) := by
    unfold Z
    rw [← hB, sum_filter, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_le_sum fun m _ => ?_
    have hp := (Real.exp_pos (-(t * σ D m))).le
    by_cases h1 : σ D m ≤ y1
    · rw [if_pos h1]
      have a1 : 0 ≤ (if y2 ≤ σ D m then Real.exp (-(t * σ D m)) else 0) := by split_ifs <;> positivity
      have a2 : 0 ≤ (if y1 < σ D m ∧ σ D m < y2 then Real.exp (-(t * σ D m)) else 0) := by split_ifs <;> positivity
      linarith
    · by_cases h2 : y2 ≤ σ D m
      · rw [if_neg h1, if_pos h2]
        have a2 : 0 ≤ (if y1 < σ D m ∧ σ D m < y2 then Real.exp (-(t * σ D m)) else 0) := by split_ifs <;> positivity
        linarith
      · rw [if_neg h1, if_neg h2, if_pos ⟨not_le.1 h1, not_le.1 h2⟩]; linarith
  have e8 : Real.exp (Λ D t - Real.log 8) = Real.exp (Λ D t) / 8 := by rw [Real.exp_sub, Real.exp_log (by norm_num)]
  have p1 : ∑ m ∈ B.filter (fun m => σ D m ≤ y1), Real.exp (-(t * σ D m)) ≤ Real.exp (Λ D t) / 8 := by
    calc _ ≤ ∑ m ∈ B.filter (fun m => σ D m ≤ y1), Real.exp (η * t * y1) * Real.exp (-((1 + η) * t * σ D m)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_filter] at hm
          rw [← Real.exp_add, Real.exp_le_exp]
          have : η * t * σ D m ≤ η * t * y1 := mul_le_mul_of_nonneg_left hm.2 (by positivity)
          linarith
      _ ≤ Real.exp (η * t * y1) * Z D M ((1 + η) * t) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ Real.exp (η * t * y1) * Real.exp (Λ D ((1 + η) * t)) := mul_le_mul_of_nonneg_left (Z_le D M _ (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (Λ D ((1 + η) * t) + η * t * y1) := by rw [← Real.exp_add, add_comm]
      _ ≤ Real.exp (Λ D t - Real.log 8) := Real.exp_le_exp.2 hT1
      _ = _ := e8
  have p2 : ∑ m ∈ B.filter (fun m => y2 ≤ σ D m), Real.exp (-(t * σ D m)) ≤ Real.exp (Λ D t) / 8 := by
    have h1η : 0 < 1 - η := by linarith
    calc _ ≤ ∑ m ∈ B.filter (fun m => y2 ≤ σ D m), Real.exp (-(η * t * y2)) * Real.exp (-((1 - η) * t * σ D m)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_filter] at hm
          rw [← Real.exp_add, Real.exp_le_exp]
          have : η * t * y2 ≤ η * t * σ D m := mul_le_mul_of_nonneg_left hm.2 (by positivity)
          linarith
      _ ≤ Real.exp (-(η * t * y2)) * Z D M ((1 - η) * t) := by
          rw [← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ ≤ Real.exp (-(η * t * y2)) * Real.exp (Λ D ((1 - η) * t)) := mul_le_mul_of_nonneg_left (Z_le D M _ (by positivity)) (Real.exp_pos _).le
      _ = Real.exp (Λ D ((1 - η) * t) - η * t * y2) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (Λ D t - Real.log 8) := Real.exp_le_exp.2 hT2
      _ = _ := e8
  have p3 : ∑ m ∈ B.filter (fun m => y1 < σ D m ∧ σ D m < y2), Real.exp (-(t * σ D m)) ≤ ((Bx D M y2).card : ℝ) * Real.exp (-(t * y1)) := by
    calc _ ≤ ∑ m ∈ B.filter (fun m => y1 < σ D m ∧ σ D m < y2), Real.exp (-(t * y1)) := by
          refine sum_le_sum fun m hm => ?_
          rw [mem_filter] at hm
          rw [Real.exp_le_exp]; nlinarith [hm.2.1]
      _ = ((B.filter (fun m => y1 < σ D m ∧ σ D m < y2)).card : ℝ) * Real.exp (-(t * y1)) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          have : B.filter (fun m => y1 < σ D m ∧ σ D m < y2) ⊆ Bx D M y2 := by
            intro m hm; rw [mem_filter] at hm; rw [Bx, mem_filter]; exact ⟨hm.1, hm.2.2⟩
          exact_mod_cast card_le_card this
  have p4 : Real.exp (Λ D t) / 4 ≤ ((Bx D M y2).card : ℝ) * Real.exp (-(t * y1)) := by linarith
  have p5 := mul_le_mul_of_nonneg_right p4 (Real.exp_pos (t * y1)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at p5
  rw [Real.exp_add]; linarith

/-! ### assembly -/

noncomputable def ww (n : ℕ) : ℝ := ((n:ℝ) + 1) ^ (1/3 : ℝ)
def DD (n : ℕ) : ℕ := (n + 1) ^ 2
def MM (n : ℕ) : ℕ := (n + 1) ^ 2

lemma ww_pos (n : ℕ) : 0 < ww n := by unfold ww; positivity
lemma ww_cube (n : ℕ) : ww n ^ 3 = (n:ℝ) + 1 := by
  unfold ww; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
lemma ww_top : Tendsto ww atTop atTop := by
  unfold ww
  exact (tendsto_rpow_atTop (by norm_num)).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
lemma ww_one (n : ℕ) : 1 ≤ ww n := by unfold ww; exact Real.one_le_rpow (by have : (0:ℝ) ≤ n := (by positivity); linarith) (by norm_num)
lemma DD_ww (n : ℕ) : (DD n : ℝ) = ww n ^ 6 := by
  unfold DD; push_cast; rw [← ww_cube n]; ring

noncomputable def κ : ℝ := ρ * Iz
lemma κ_pos : 0 < κ := mul_pos ρ_pos Iz_pos

lemma Lam (c : ℝ) (hc : 0 < c) : Tendsto (fun n => Λ (DD n) (c / ww n) / ww n ^ 2) atTop (𝓝 (κ / c ^ 2)) := by
  have hs : ∀ n, 0 < (c / ww n) ^ 2 := fun n => by have := ww_pos n; positivity
  have hs0 : Tendsto (fun n => (c / ww n) ^ 2) atTop (𝓝 0) := by
    have := (tendsto_const_nhds (x := c)).div_atTop ww_top
    have := this.pow 2
    simpa using this
  have hD : Tendsto (fun n => (c / ww n) ^ 2 * (DD n : ℝ)) atTop atTop := by
    have h1 : Tendsto (fun n => c ^ 2 * ww n) atTop atTop := ww_top.const_mul_atTop (by positivity)
    refine tendsto_atTop_mono (fun n => ?_) h1
    have h2 := ww_one n
    have h3 := ww_pos n
    have e : (c / ww n) ^ 2 * (DD n : ℝ) = c ^ 2 * ww n ^ 4 := by rw [DD_ww]; field_simp
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    calc ww n = ww n ^ 1 := (pow_one _).symm
      _ ≤ _ := pow_le_pow_right₀ h2 (by norm_num)
  have hR := riemann_sf (fun n => (c / ww n) ^ 2) DD hs hs0 hD (fun n => Nat.one_le_pow _ _ (by omega))
  have hG1 : Tendsto (fun n => (c / ww n) ^ 2 * G ((c / ww n) ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => ((c / ww n) ^ 2) ^ (3/4 : ℝ)) atTop (𝓝 0) := by
      have := ((Real.continuousAt_rpow_const 0 (3/4) (Or.inr (by norm_num))).tendsto).comp hs0
      rwa [Real.zero_rpow (by norm_num)] at this
    refine squeeze_zero (fun n => mul_nonneg (hs n).le (G_pos _ (hs n)).le) (fun n => ?_) h1
    calc (c / ww n) ^ 2 * G ((c / ww n) ^ 2) ≤ (c / ww n) ^ 2 * ((c / ww n) ^ 2) ^ (-(1/4) : ℝ) := mul_le_mul_of_nonneg_left (G_small _ (hs n)) (hs n).le
      _ = ((c / ww n) ^ 2) ^ (1:ℝ) * ((c / ww n) ^ 2) ^ (-(1/4) : ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add (hs n)]; norm_num
  have h3 := (hR.sub hG1).div_const (c ^ 2)
  rw [sub_zero] at h3
  refine h3.congr fun n => ?_
  have hw := ww_pos n
  have e1 : ∑ k ∈ Icc 1 (DD n), PNT.sf k * G ((c / ww n) ^ 2 * k) = G ((c / ww n) ^ 2) + Λ (DD n) (c / ww n) := by
    have hD1 : 1 ≤ DD n := Nat.one_le_pow _ _ (by omega)
    have e2 : Icc 1 (DD n) = insert 1 (Icc 2 (DD n)) := by ext k; simp only [mem_insert, mem_Icc]; omega
    rw [e2, sum_insert (by rw [mem_Icc]; omega)]
    congr 1
    · have : PNT.sf 1 = 1 := by unfold PNT.sf; simp
      rw [this]; simp
    · unfold Λ Sq
      rw [sum_filter]
      refine sum_congr rfl fun k _ => ?_
      unfold PNT.sf G
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
      split_ifs <;> simp
  rw [e1]
  field_simp
  ring

lemma cube_root (x : ℝ) (hx : 0 < x) : ∃ c : ℝ, 0 < c ∧ c ^ 3 = x := by
  refine ⟨x ^ (1/3 : ℝ), by positivity, ?_⟩
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]; norm_num

lemma expM (c : ℝ) (hc : 0 < c) : ∀ᶠ n : ℕ in atTop, (DD n : ℝ) * Real.exp (-(c / ww n * MM n)) ≤ 1/2 := by
  have h1 : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-(c * x))) atTop (𝓝 0) := by
    have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
    have h2 : Tendsto (fun x : ℝ => c * x) atTop atTop := tendsto_id.const_mul_atTop hc
    have h3 := (this.comp h2).const_mul ((1 / c) ^ 2)
    rw [mul_zero] at h3
    refine h3.congr fun x => ?_
    simp only [Function.comp]
    field_simp
  have h4 := h1.comp (tendsto_atTop_add_const_right _ (1:ℝ) tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ) + 1) atTop atTop)
  filter_upwards [h4.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  simp only [Function.comp] at hn
  refine le_trans ?_ hn.le
  have hw := ww_pos n
  have hw1 := ww_one n
  unfold DD MM
  push_cast
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (neg_le_neg ?_)) (by positivity)
  rw [← ww_cube n]
  rw [div_mul_eq_mul_div, le_div_iff₀ hw]
  have : ww n ^ 4 ≤ ww n ^ 6 := pow_le_pow_right₀ hw1 (by norm_num)
  nlinarith

lemma a_card (n : ℕ) (hn : 1 ≤ n) : OMA.S_oeis_a397045.a n = (Bx (DD n) (MM n) ((n:ℝ) + 1)).card :=
  a_eq n (DD n) (MM n) le_rfl (by unfold MM; nlinarith)

lemma upper (c : ℝ) (hc : 0 < c) (n : ℕ) (hn : 1 ≤ n) : Real.log (OMA.S_oeis_a397045.a n) / ww n ^ 2 ≤ c + Λ (DD n) (c / ww n) / ww n ^ 2 := by
  have hw := ww_pos n
  have h := count_up (DD n) (MM n) (c / ww n) ((n:ℝ) + 1) (by positivity)
  rw [← a_card n hn] at h
  have e : c / ww n * ((n:ℝ) + 1) = c * ww n ^ 2 := by rw [← ww_cube n]; field_simp
  rw [e] at h
  rw [div_le_iff₀ (by positivity), add_mul, div_mul_cancel₀ _ (by positivity)]
  rcases Nat.eq_zero_or_pos (OMA.S_oeis_a397045.a n) with h0 | h0
  · rw [h0]; simp
    have : 0 ≤ Λ (DD n) (c / ww n) := sum_nonneg fun d hd => by
      have hd2 : (0:ℝ) < d := by
        rw [Sq, mem_filter, mem_Icc] at hd
        exact_mod_cast (by omega : 0 < d)
      exact (hh_pos _ (mul_pos (by positivity) (Real.sqrt_pos.2 hd2))).le
    positivity
  · have h2 := Real.log_le_log (by exact_mod_cast h0) h
    rwa [Real.log_exp] at h2

lemma ineq1 (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1/4) : 1 / (1 + δ / 4) ^ 2 + 2 * (δ / 4) * (1 - 2 * δ) / (1 - δ) < 1 := by
  have a1 : 1 / (1 + δ / 4) ^ 2 ≤ 1 - 2 * (δ / 4) + 3 * (δ / 4) ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]
  have a2 : 2 * (δ / 4) * (1 - 2 * δ) / (1 - δ) ≤ 2 * (δ / 4) * (1 - δ) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [pow_pos h0 2, pow_pos h0 3]
  nlinarith [pow_pos h0 2]

lemma ineq2 (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1/4) : 1 / (1 - δ / 4) ^ 2 < 1 + 2 * (δ / 4) / (1 - δ) := by
  have a1 : 1 / (1 - δ / 4) ^ 2 ≤ 1 + 2 * (δ / 4) + 4 * (δ / 4) ^ 2 := by
    have : 0 < 1 - δ / 4 := by linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [pow_pos h0 2, pow_pos h0 3, pow_pos h0 4]
  have a2 : 2 * (δ / 4) * (1 + δ) ≤ 2 * (δ / 4) / (1 - δ) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith [pow_pos h0 2, pow_pos h0 3]
  nlinarith [pow_pos h0 2]

lemma lower_ev (δ : ℝ) (h0 : 0 < δ) (h1 : δ ≤ 1/4) (c : ℝ) (hc : 0 < c) (hc3 : c ^ 3 = 2 * κ / (1 - δ)) :
    ∀ᶠ n : ℕ in atTop, c * (1 - 2 * δ) + Λ (DD n) (c / ww n) / ww n ^ 2 - Real.log 4 / ww n ^ 2 ≤ Real.log (OMA.S_oeis_a397045.a n) / ww n ^ 2 := by
  have hκ := κ_pos
  set η := δ / 4 with hη
  have hη0 : 0 < η := by rw [hη]; linarith
  have hη1 : η < 1 := by rw [hη]; linarith
  have hw2 : Tendsto (fun n => Real.log 8 / ww n ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ww_top)
  have L0 := Lam c hc
  have L1 := Lam ((1 + η) * c) (by positivity)
  have L2 := Lam ((1 - η) * c) (mul_pos (by linarith) hc)
  have hcc : c = 2 * κ / ((1 - δ) * c ^ 2) := by
    rw [eq_div_iff (by have : 0 < 1 - δ := (by linarith); positivity)]
    have : c ^ 3 * (1 - δ) = 2 * κ := by rw [hc3]; field_simp [show (1 - δ) ≠ 0 by linarith]
    linarith
  have hκc : 0 < κ / c ^ 2 := by positivity
  have S1 : κ / ((1 + η) * c) ^ 2 + η * c * (1 - 2 * δ) < κ / c ^ 2 - 0 := by
    have hi := ineq1 δ h0 h1
    rw [← hη] at hi
    have e1 : κ / ((1 + η) * c) ^ 2 = κ / c ^ 2 * (1 / (1 + η) ^ 2) := by field_simp
    have e2 : η * c * (1 - 2 * δ) = κ / c ^ 2 * (2 * η * (1 - 2 * δ) / (1 - δ)) := by
      have h1δ : (1 - δ) ≠ 0 := by linarith
      conv_lhs => rw [hcc]
      field_simp
    rw [e1, e2, sub_zero, ← mul_add]
    nlinarith
  have S2 : κ / ((1 - η) * c) ^ 2 - η * c < κ / c ^ 2 - 0 := by
    have hi := ineq2 δ h0 h1
    rw [← hη] at hi
    have e1 : κ / ((1 - η) * c) ^ 2 = κ / c ^ 2 * (1 / (1 - η) ^ 2) := by
      have : (1 - η) ≠ 0 := by linarith
      field_simp
    have e2 : η * c = κ / c ^ 2 * (2 * η / (1 - δ)) := by
      have h1δ : (1 - δ) ≠ 0 := by linarith
      conv_lhs => rw [hcc]
      field_simp
    rw [e1, e2, sub_zero]
    nlinarith
  have E1 := (L1.add_const (η * c * (1 - 2 * δ))).eventually_lt (L0.sub hw2) S1
  have E2 := (L2.sub_const (η * c)).eventually_lt (L0.sub hw2) S2
  filter_upwards [E1, E2, expM c hc, eventually_ge_atTop 1] with n g1 g2 g3 hn
  have hw := ww_pos n
  have hw22 : 0 < ww n ^ 2 := by positivity
  have hy : c / ww n * ((n:ℝ) + 1) = c * ww n ^ 2 := by rw [← ww_cube n]; field_simp
  have hcl := count_low (DD n) (MM n) (c / ww n) ((1 - 2 * δ) * ((n:ℝ) + 1)) ((n:ℝ) + 1) η (by positivity) hη0 hη1 g3 (by
    have e1 : (1 + η) * (c / ww n) = (1 + η) * c / ww n := by ring
    have e2 : η * (c / ww n) * ((1 - 2 * δ) * ((n:ℝ) + 1)) = η * c * (1 - 2 * δ) * ww n ^ 2 := by
      calc _ = η * (1 - 2 * δ) * (c / ww n * ((n:ℝ) + 1)) := by ring
        _ = _ := by rw [hy]; ring
    rw [e1, e2]
    have := mul_lt_mul_of_pos_right g1 hw22
    rw [add_mul, sub_mul, div_mul_cancel₀ _ hw22.ne', div_mul_cancel₀ _ hw22.ne', div_mul_cancel₀ _ hw22.ne'] at this
    linarith) (by
    have e1 : (1 - η) * (c / ww n) = (1 - η) * c / ww n := by ring
    have e2 : η * (c / ww n) * ((n:ℝ) + 1) = η * c * ww n ^ 2 := by
      calc _ = η * (c / ww n * ((n:ℝ) + 1)) := by ring
        _ = _ := by rw [hy]; ring
    rw [e1, e2]
    generalize Λ (DD n) ((1 - η) * c / ww n) = X at g2 ⊢
    have := mul_lt_mul_of_pos_right g2 hw22
    rw [sub_mul, sub_mul, div_mul_cancel₀ _ hw22.ne', div_mul_cancel₀ _ hw22.ne', div_mul_cancel₀ _ hw22.ne'] at this
    linarith)
  rw [← a_card n hn] at hcl
  have h5 := Real.log_le_log (by positivity) hcl
  rw [Real.log_div (Real.exp_pos _).ne' (by norm_num), Real.log_exp] at h5
  have e3 : c / ww n * ((1 - 2 * δ) * ((n:ℝ) + 1)) = c * (1 - 2 * δ) * ww n ^ 2 := by
    calc _ = (1 - 2 * δ) * (c / ww n * ((n:ℝ) + 1)) := by ring
      _ = _ := by rw [hy]; ring
  rw [e3] at h5
  rw [le_div_iff₀ hw22, sub_mul, add_mul, div_mul_cancel₀ _ hw22.ne', div_mul_cancel₀ _ hw22.ne']
  exact h5

end SqrtSum

open SqrtSum Filter Topology in
theorem OMA.solution : type_of% @OMA.S_oeis_a397045.main := by
  have hκ := κ_pos
  obtain ⟨c0, hc0, hc03⟩ := cube_root (2 * κ) (by positivity)
  set k0 := c0 + κ / c0 ^ 2 with hk0
  have hk0pos : 0 < k0 := by rw [hk0]; positivity
  have hmain : Tendsto (fun n : ℕ => Real.log (OMA.S_oeis_a397045.a n) / ww n ^ 2) atTop (𝓝 k0) := by
    rw [Metric.tendsto_atTop']
    intro ε hε
    have hup := (Lam c0 hc0).eventually (gt_mem_nhds (show κ / c0 ^ 2 < κ / c0 ^ 2 + ε by linarith))
    set δ : ℝ := min (1/4) (ε / (4 * (2 * c0 + κ / c0 ^ 2))) with hδ
    have hden : 0 < 2 * c0 + κ / c0 ^ 2 := by positivity
    have hδ0 : 0 < δ := by rw [hδ]; positivity
    have hδ1 : δ ≤ 1/4 := min_le_left _ _
    have hδ2 : δ * (2 * c0 + κ / c0 ^ 2) ≤ ε / 4 := by
      calc _ ≤ ε / (4 * (2 * c0 + κ / c0 ^ 2)) * (2 * c0 + κ / c0 ^ 2) := mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
        _ = ε / 4 := by field_simp
    have h1δ : 0 < 1 - δ := by linarith
    obtain ⟨c, hc, hc3⟩ := cube_root (2 * κ / (1 - δ)) (by positivity)
    have hlow := lower_ev δ hδ0 hδ1 c hc hc3
    have hw4 : Tendsto (fun n => Real.log 4 / ww n ^ 2) atTop (𝓝 0) := tendsto_const_nhds.div_atTop ((tendsto_pow_atTop two_ne_zero).comp ww_top)
    have hL := ((Lam c hc).sub hw4).eventually (lt_mem_nhds (show κ / c ^ 2 - ε / 4 < κ / c ^ 2 - 0 by linarith))
    have hcc0 : c0 ≤ c := by
      by_contra hlt
      push Not at hlt
      have h1 : c ^ 3 < c0 ^ 3 := pow_lt_pow_left₀ hlt hc.le (by norm_num)
      rw [hc3, hc03, div_lt_iff₀ h1δ] at h1
      nlinarith
    have hκ2 : κ / c0 ^ 2 * (1 - δ) ≤ κ / c ^ 2 := by
      have h1 : c0 ^ 3 = c ^ 3 * (1 - δ) := by rw [hc3, hc03]; field_simp
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h2 : (1 - δ) * c ^ 2 ≤ c0 ^ 2 := by
        have h3 : (1 - δ) * c ^ 2 * c ≤ c0 ^ 2 * c := by
          calc (1 - δ) * c ^ 2 * c = c0 ^ 3 := by rw [h1]; ring
            _ = c0 ^ 2 * c0 := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hcc0 (by positivity)
        exact le_of_mul_le_mul_right h3 hc
      nlinarith
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hup.and (hlow.and (hL.and (eventually_ge_atTop 1))))
    refine ⟨N, fun n hn => ?_⟩
    obtain ⟨g1, g2, g3, g4⟩ := hN n hn.le
    have g5 := upper c0 hc0 n g4
    rw [Real.dist_eq, abs_lt]
    constructor
    · have h6 : c0 * (1 - 2 * δ) ≤ c * (1 - 2 * δ) := mul_le_mul_of_nonneg_right hcc0 (by linarith)
      rw [hk0]
      nlinarith
    · rw [hk0]; linarith
  refine ⟨k0, hk0pos, ?_⟩
  have hr : Tendsto (fun n : ℕ => (((n:ℝ) + 1) / n) ^ ((2:ℝ)/3)) atTop (𝓝 1) := by
    have h1 : Tendsto (fun n : ℕ => 1 + 1 / (n:ℝ)) atTop (𝓝 (1 + 0)) := tendsto_const_nhds.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h1
    have h2 := ((Real.continuousAt_rpow_const 1 (2/3) (Or.inl one_ne_zero)).tendsto).comp h1
    rw [Real.one_rpow] at h2
    refine h2.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hnr : (0:ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    congr 1; field_simp
  have := hmain.mul hr
  rw [mul_one] at this
  refine this.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hnr : (0:ℝ) < n := by exact_mod_cast hn
  have e : ww n ^ 2 = ((n:ℝ) + 1) ^ ((2:ℝ)/3) := by
    unfold ww; rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  rw [e, Real.div_rpow (by positivity) hnr.le]
  have : 0 < ((n:ℝ) + 1) ^ ((2:ℝ)/3) := by positivity
  field_simp
