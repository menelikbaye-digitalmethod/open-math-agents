import FormalConjectures.ErdosProblems.«1081»
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Dirichlet series and norm representations for Erdős problem 1081

The proof uses squarefree integers whose primes split in an imaginary quadratic field.
Conductor classes control which choices of conjugate factors represent these integers.
Lattice counting and character orthogonality give divergent reciprocal prime sums in each
class. The resulting lower bound contradicts the proposed asymptotic for sums of two
positive squarefull numbers.
-/

open Finset Filter Asymptotics MeasureTheory Set
open scoped Topology

namespace OMA

private lemma powerful_pow {x k : ℕ} (hk : 2 ≤ k) : (x ^ k).Powerful := by
  intro p hp
  obtain ⟨hprime, hd, -⟩ := Nat.mem_primeFactors.mp hp
  exact (pow_dvd_pow_of_dvd (hprime.dvd_of_dvd_pow hd) 2).trans (pow_dvd_pow x hk)

private lemma powerful_mul {x y : ℕ} (hx : x.Powerful) (hy : y.Powerful) :
    (x * y).Powerful := by
  intro p hp
  obtain ⟨hprime, hd, hne⟩ := Nat.mem_primeFactors.mp hp
  rcases hprime.dvd_mul.mp hd with h | h
  · exact dvd_mul_of_dvd_left (hx p (Nat.mem_primeFactors.mpr
      ⟨hprime, h, left_ne_zero_of_mul hne⟩)) _
  · exact dvd_mul_of_dvd_right (hy p (Nat.mem_primeFactors.mpr
      ⟨hprime, h, right_ne_zero_of_mul hne⟩)) _

theorem squarefull_of_norm {n q : ℕ} (hq : q.Prime) (hn : 1 < n)
    (hs : Squarefree n) (hc : ¬ q ∣ n) {x y : ℤ}
    (he : (n : ℤ) = x ^ 2 + (q : ℤ) ^ 3 * y ^ 2) : Erdos1081.IsSumOfTwoSquarefull n := by
  have h : n = x.natAbs ^ 2 + q ^ 3 * y.natAbs ^ 2 := by
    zify
    simpa [Int.natCast_natAbs, sq_abs] using he
  have hx : x.natAbs ≠ 0 := by
    intro hz
    apply hc
    rw [h, hz]
    exact (by simpa only [zero_pow (by decide : 2 ≠ 0), zero_add] using
      (dvd_mul_of_dvd_left (dvd_pow_self q (by decide : 3 ≠ 0)) (y.natAbs ^ 2)))
  have hy : y.natAbs ≠ 0 := by
    intro hz
    have heq : n = x.natAbs ^ 2 := by simpa [hz] using h
    have hu := hs x.natAbs (show x.natAbs * x.natAbs ∣ n by rw [heq, pow_two])
    have hone := Nat.isUnit_iff.mp hu
    simp_all
  exact ⟨_, _, pow_pos (Nat.pos_of_ne_zero hx) _, mul_pos (pow_pos hq.pos _)
    (pow_pos (Nat.pos_of_ne_zero hy) _), powerful_pow le_rfl,
    powerful_mul (powerful_pow (by decide)) (powerful_pow le_rfl), h⟩

def GoodPrime (p : ℕ) : Prop := p.Prime ∧ (p : ZMod 8) = 5

theorem arbitrarily_large_prime_weight (M : ℝ) :
    ∃ Q : Finset ℕ, (∀ q ∈ Q, GoodPrime q) ∧
      M < ∑ q ∈ Q, (q : ℝ) ^ (-(1 : ℝ) / 4) := by
  classical
  by_contra! h
  let f (n : ℕ) : ℝ := if GoodPrime n then (n : ℝ) ^ (-(1 : ℝ) / 4) else 0
  have hsum : Summable f := by
    apply summable_of_sum_le (c := M)
    · intro n
      dsimp [f]
      split <;> positivity
    · intro S
      simpa only [f, ← Finset.sum_filter] using
        h (S.filter GoodPrime) (fun q hq ↦ (Finset.mem_filter.mp hq).2)
  apply ArithmeticFunction.vonMangoldt.not_summable_residueClass_prime_div
    (a := (5 : ZMod 8)) (by decide)
  refine Summable.of_nonneg_of_le (fun n ↦ div_nonneg ?_ n.cast_nonneg) (fun n ↦ ?_)
    (hsum.mul_left 2)
  · split
    · exact ArithmeticFunction.vonMangoldt.residueClass_nonneg _ _
    · rfl
  · by_cases hp : n.Prime
    · by_cases he : (n : ZMod 8) = 5
      · simp only [hp, if_true, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator,
          Set.mem_ofPred_eq, he, ArithmeticFunction.vonMangoldt_apply_prime hp, f, GoodPrime,
          and_self]
        have hn : 0 < (n : ℝ) := by exact_mod_cast hp.pos
        apply (div_le_iff₀ hn).mpr
        calc Real.log n ≤ (n : ℝ) ^ (3 / 4 : ℝ) / (3 / 4 : ℝ) :=
              Real.log_le_rpow_div hn.le (by norm_num)
          _ ≤ 2 * (n : ℝ) ^ (3 / 4 : ℝ) := by nlinarith [Real.rpow_pos_of_pos hn (3 / 4)]
          _ = _ := by
            rw [mul_assoc, ← Real.rpow_add_one hn.ne']
            norm_num
      · simp [hp, ArithmeticFunction.vonMangoldt.residueClass, Set.indicator, he, f, GoodPrime]
    · simp [hp, f, GoodPrime]

noncomputable def coeff (n : ℕ) : ℝ := by
  classical
  exact if 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n then 1 else 0

private theorem coeff_nonneg (n : ℕ) : 0 ≤ coeff n := by
  classical
  simp only [coeff]
  split <;> norm_num

private theorem count_eq (x : ℝ) :
    (Erdos1081.A x : ℝ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, coeff n := by
  classical
  let S := (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n)
  have h : {n : ℕ | 0 < n ∧ (n : ℝ) ≤ x ∧ Erdos1081.IsSumOfTwoSquarefull n} = (S : Set ℕ) := by
    ext n
    simp only [S, Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc]
    by_cases hn : 0 < n
    · simp [hn, Nat.one_le_iff_ne_zero, hn.ne', Nat.le_floor_iff' hn.ne']
    · simp [hn]
  rw [Erdos1081.A, h, Set.ncard_coe_finset]
  simp only [coeff, Finset.sum_boole]
  rfl

private theorem count_le_floor (x : ℝ) : Erdos1081.A x ≤ ⌊x⌋₊ := by
  have h := count_eq x
  have hle : (Erdos1081.A x : ℝ) ≤ ∑ _n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : ℝ) := by
    rw [h]
    gcongr with n
    simp only [coeff]
    split <;> norm_num
  simpa using hle

private theorem count_bound {c : ℝ} (hc : 0 < c)
    (h : (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop]
      fun x ↦ c * x / Real.sqrt (Real.log x)) :
    ∃ K > (0 : ℝ), ∀ x > (1 : ℝ),
      (Erdos1081.A x : ℝ) ≤ K * x / Real.sqrt (Real.log x) := by
  obtain ⟨b, hb, hb'⟩ := h.isBigO.exists_pos
  obtain ⟨T, hT⟩ := eventually_atTop.1 hb'.bound
  refine ⟨max (b*c) (Real.sqrt (Real.log T)), (mul_pos hb hc).trans_le (le_max_left ..), ?_⟩
  intro x hx
  have hx' : 0 < x := by linarith
  have hl := Real.sqrt_pos.2 (Real.log_pos hx)
  apply (le_div_iff₀ hl).2
  by_cases hTx : T ≤ x
  · have ht := hT x hTx
    change ‖(Erdos1081.A x : ℝ)‖ ≤ b * ‖c * x / Real.sqrt (Real.log x)‖ at ht
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity),
      ← mul_div_assoc] at ht
    exact ((le_div_iff₀ hl).1 ht).trans (by rw [← mul_assoc]; gcongr; exact le_max_left ..)
  · have hxt := le_of_not_ge hTx
    have hax := (Nat.cast_le.mpr (count_le_floor x) : (Erdos1081.A x : ℝ) ≤ ⌊x⌋₊)
    calc
      _ ≤ x * Real.sqrt (Real.log T) :=
        mul_le_mul (hax.trans (Nat.floor_le hx'.le))
          (Real.sqrt_le_sqrt (Real.log_le_log hx' hxt)) hl.le hx'.le
      _ ≤ _ := by rw [mul_comm]; gcongr; exact le_max_right ..

noncomputable def series (s : ℝ) : ℝ := ∑' n : ℕ, coeff n * (n : ℝ) ^ (-s)

private theorem series_integral {s : ℝ} (hs : 1 < s) :
    series s = s * ∫ t in Set.Ioi (1 : ℝ), (Erdos1081.A t : ℝ) * t ^ (-s - 1) := by
  have hb : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, coeff k) =O[atTop]
      fun n ↦ (n : ℝ) ^ (1 : ℝ) := by
    apply isBigO_of_le
    intro n
    have h := count_eq (n : ℝ)
    simp only [Nat.floor_natCast] at h
    rw [← h, Real.rpow_one, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    exact_mod_cast (by simpa using count_le_floor (n : ℝ) : Erdos1081.A n ≤ n)
  have H := LSeries_eq_mul_integral_of_nonneg coeff (r := 1) (s := (s : ℂ))
    zero_le_one (by simpa) hb coeff_nonneg
  apply Complex.ofReal_injective
  calc
    (series s : ℂ) = LSeries (fun n ↦ (coeff n : ℂ)) s := by
      rw [series, Complex.ofReal_tsum]
      apply tsum_congr
      intro n
      rw [LSeries.term_def₀ (by simp [coeff])]
      simp [Complex.ofReal_cpow (Nat.cast_nonneg n)]
    _ = _ := H
    _ = _ := by
      rw [Complex.ofReal_mul, ← integral_complex_ofReal]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ ?_)
      rw [count_eq]
      push_cast
      rw [Complex.ofReal_cpow (by linarith [Set.mem_Ioi.mp ht] : 0 ≤ t)]
      push_cast
      ring_nf

private theorem kernel_integral {s : ℝ} (hs : 1 < s) :
    ∫ x in Set.Ioi (1 : ℝ), x ^ (-s) / Real.sqrt (Real.log x) =
      Real.Gamma (1/2) / Real.sqrt (s-1) := by
  have he := integral_comp_exp_Ioi (fun x : ℝ ↦ x ^ (-s) / Real.sqrt (Real.log x)) 0
  rw [Real.exp_zero] at he
  rw [← he]
  calc
    _ = ∫ t : ℝ in Set.Ioi 0, t ^ (1 / 2 - (1 : ℝ)) * Real.exp (-((s - 1) * t)) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t ht
      have ht' := Set.mem_Ioi.mp ht
      simp only [smul_eq_mul, Real.log_exp, ← Real.exp_mul]
      rw [show (1 / 2 - (1 : ℝ)) = -(1 / 2) by ring, Real.rpow_neg ht'.le,
        ← Real.sqrt_eq_rpow, div_eq_mul_inv, ← mul_assoc, ← Real.exp_add, mul_comm _ (Real.exp _)]
      congr 2
      ring
    _ = _ := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) (by linarith), ← Real.sqrt_eq_rpow,
        one_div, Real.sqrt_inv]
      ring

theorem normalized_series_bound {c : ℝ} (hc : 0 < c)
    (h : (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop]
      fun x ↦ c * x / Real.sqrt (Real.log x)) :
    ∃ M > (0 : ℝ), ∀ s ∈ Set.Ioc (1 : ℝ) 2, Real.sqrt (s - 1) * series s ≤ M := by
  obtain ⟨K, hK, hbound⟩ := count_bound hc h
  have hG : 0 < Real.Gamma (1 / 2) := Real.Gamma_pos_of_pos (by norm_num)
  refine ⟨2 * K * Real.Gamma (1/2), by positivity, ?_⟩
  intro s hs
  have hpos := Real.sqrt_pos.2 (sub_pos.mpr hs.1)
  have hInt : IntegrableOn (fun x : ℝ ↦ x ^ (-s) / Real.sqrt (Real.log x)) (Set.Ioi 1) :=
    .of_integral_ne_zero (by rw [kernel_integral hs.1]; positivity)
  have hi : ∫ x in Set.Ioi (1 : ℝ), (Erdos1081.A x : ℝ) * x ^ (-s - 1) ≤
      K * (Real.Gamma (1/2) / Real.sqrt (s-1)) := by
    rw [← kernel_integral hs.1, ← integral_const_mul]
    refine integral_mono_of_nonneg ?_ (hInt.const_mul K) ?_
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx' : 0 < x := lt_trans zero_lt_one hx
      positivity
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with x hx
      have hx' : 0 < x := lt_trans zero_lt_one hx
      calc
        _ ≤ (K * x / Real.sqrt (Real.log x)) * x ^ (-s - 1) :=
          mul_le_mul_of_nonneg_right (hbound x hx) (Real.rpow_nonneg hx'.le _)
        _ = _ := by rw [Real.rpow_sub_one hx'.ne']; field_simp [hx'.ne']
  rw [series_integral hs.1]
  calc
    _ ≤ Real.sqrt (s-1) * (s * (K * (Real.Gamma (1/2) / Real.sqrt (s-1)))) := by
      gcongr
      exact (lt_trans zero_lt_one hs.1).le
    _ = s * K * Real.Gamma (1/2) := by field_simp
    _ ≤ _ := by gcongr; exact hs.2

end OMA

namespace OMA

theorem choose_conjugates {ι G : Type*} [CommGroup G] [Finite G] (P E : Finset ι)
    (g : ι → G) (b : G) (hprod : ∏ i ∈ P, g i = b ^ 2) (hE : E ⊆ P)
    (hcard : Nat.card G ≤ E.card) (hclass : ∀ i ∈ E, g i = b ∨ g i = b⁻¹) :
    ∃ f : ι → G, (∀ i, f i = g i ∨ f i = (g i)⁻¹) ∧ ∏ i ∈ P, f i = 1 := by
  classical
  have twist (F : Finset ι) (hF : F ⊆ P) (z : G) (hz : ∀ i ∈ F, g i * z = (g i)⁻¹)
      (hone : b ^ 2 * z ^ F.card = 1) :
      ∃ f : ι → G, (∀ i, f i = g i ∨ f i = (g i)⁻¹) ∧ ∏ i ∈ P, f i = 1 := by
    refine ⟨fun i ↦ g i * (if i ∈ F then z else 1), fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ F
      · exact Or.inr (by simpa [hi] using hz i hi)
      · simp [hi]
    · rw [Finset.prod_mul_distrib, hprod, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
        Finset.inter_eq_right.mpr hF, Finset.prod_const, hone]
  by_cases hex : ∃ i ∈ E, g i = b
  · obtain ⟨i, hi, he⟩ := hex
    refine twist {i} (Finset.singleton_subset_iff.mpr (hE hi)) ((b ^ 2)⁻¹) ?_ ?_
    · intro j hj
      obtain rfl := Finset.mem_singleton.mp hj
      rw [he]
      group
    · simp
  · obtain ⟨F, hF, hn⟩ := Finset.exists_subset_card_eq
      ((Nat.sub_le (Nat.card G) 1).trans hcard)
    refine twist F (hF.trans hE) (b ^ 2) ?_ ?_
    · intro i hi
      have he := (hclass i (hF hi)).resolve_left fun h ↦ hex ⟨i, hF hi, h⟩
      simp [he, pow_two]
    · rw [hn, ← pow_succ', Nat.sub_add_cancel (Nat.card_pos (α := G)), pow_card_eq_one']

end OMA

namespace OMA

noncomputable def termOn (S : Set ℕ) (s : ℝ) (n : ℕ) : ℝ :=
  S.indicator (fun k : ℕ ↦ (k : ℝ) ^ (-s)) n

noncomputable def mass (S : Set ℕ) (s : ℝ) : ℝ := ∑' n, termOn S s n

private lemma termOn_nonneg (S : Set ℕ) (s : ℝ) (n : ℕ) : 0 ≤ termOn S s n :=
  Set.indicator_apply_nonneg fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

private lemma termOn_summable (S : Set ℕ) {s : ℝ} (hs : 1 < s) : Summable (termOn S s) :=
  (Real.summable_nat_rpow.mpr (by linarith : -s < -1)).indicator S

private lemma family_sum_bound (Q : Finset ℕ) (T : ℕ → Set ℕ)
    (hT : ∀ q ∈ Q, ∀ n ∈ T q, 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n)
    {s : ℝ} (hs : 1 < s) :
    ∑ q ∈ Q, mass (T q) s ≤ series s + ∑ q ∈ Q, ∑ r ∈ Q.erase q, mass (T q ∩ T r) s := by
  classical
  let A : Set ℕ := {n | 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n}
  have hA : series s = mass A s := by
    apply tsum_congr
    intro n
    by_cases hn : n ∈ A <;> simp_all [termOn, coeff, Set.indicator, A]
  have key (n : ℕ) : ∑ q ∈ Q, termOn (T q) s n ≤
      termOn A s n + ∑ q ∈ Q, ∑ r ∈ Q.erase q, termOn (T q ∩ T r) s n := by
    by_cases hex : ∃ q ∈ Q, n ∈ T q
    · obtain ⟨j, hj, hn⟩ := hex
      rw [← Finset.sum_erase_add _ _ hj]
      have hmain : termOn (T j) s n = termOn A s n := by
        simp [termOn, hn, show n ∈ A from hT j hj n hn]
      rw [hmain, add_comm]
      gcongr
      calc
        _ ≤ ∑ q ∈ Q.erase j, ∑ r ∈ Q.erase q, termOn (T q ∩ T r) s n := by
          apply Finset.sum_le_sum
          intro q hq
          have hjq : j ∈ Q.erase q := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hq).1.symm, hj⟩
          grw [← Finset.single_le_sum (fun i (_ : i ∈ Q.erase q) ↦ termOn_nonneg (T q ∩ T i) s n) hjq]
          by_cases hqn : n ∈ T q <;> simp [termOn, hn, hqn]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset ..)
          fun _ _ _ ↦ Finset.sum_nonneg fun _ _ ↦ termOn_nonneg ..
    · rw [Finset.sum_eq_zero (fun q hq ↦ show termOn (T q) s n = 0 from
        Set.indicator_of_notMem (fun hn ↦ hex ⟨q,hq,hn⟩) _)]
      exact add_nonneg (termOn_nonneg ..) (Finset.sum_nonneg fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ termOn_nonneg ..)
  have hS (u : ℕ → Set ℕ) (F : Finset ℕ) := summable_sum (s := F)
    (fun i (_ : i ∈ F) ↦ termOn_summable (u i) hs)
  have hS' := summable_sum (s := Q)
    (fun i (_ : i ∈ Q) ↦ hS (fun j ↦ T i ∩ T j) (Q.erase i))
  have h := (hS T Q).tsum_le_tsum key ((termOn_summable A hs).add hS')
  rw [hA]
  simpa only [mass, Summable.tsum_finsetSum (fun _ _ ↦ termOn_summable _ hs),
    Summable.tsum_finsetSum (fun i (_ : i ∈ Q) ↦ hS (fun j ↦ T i ∩ T j) (Q.erase i)),
    (termOn_summable A hs).tsum_add hS'] using h

end OMA

namespace OMA

private abbrev Erdos1081Goal : Prop :=
  ¬ ∃ c > (0 : ℝ),
    (fun x : ℝ ↦ (Erdos1081.A x : ℝ)) ~[atTop] fun x ↦ c * x / Real.sqrt (Real.log x)

theorem solution_of_family (T : ℕ → Set ℕ)
    (repr : ∀ q, GoodPrime q → ∀ n ∈ T q, 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n)
    (lower : ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ) ^ (-(1 : ℝ) / 4) / 20 ≤ Real.sqrt (s-1) * mass (T q) s)
    (overlap : ∀ q r, GoodPrime q → GoodPrime r → r ≠ q →
      Tendsto (fun s : ℝ ↦ Real.sqrt (s-1) * mass (T q ∩ T r) s) (𝓝[>] 1) (𝓝 0)) :
    Erdos1081Goal := by
  rintro ⟨c, hc, he⟩
  obtain ⟨M, _, hM⟩ := normalized_series_bound hc he
  obtain ⟨Q, hQ, hlarge⟩ := arbitrarily_large_prime_weight (20 * (M+1))
  have hl := (eventually_all_finset Q).2 (fun q hq ↦ lower q (hQ q hq))
  have ho := tendsto_finsetSum Q (fun q hq ↦ tendsto_finsetSum (Q.erase q)
    (fun r hr ↦ overlap q r (hQ q hq) (hQ r (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)))
  simp only [Finset.sum_const_zero] at ho
  obtain ⟨s, hlow, hsmall, hs⟩ := (hl.and ((ho.eventually_lt_const zero_lt_one).and
    (Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)))).exists
  have h := mul_le_mul_of_nonneg_left (family_sum_bound Q T (fun q hq ↦ repr q (hQ q hq)) hs.1)
    (Real.sqrt_nonneg (s-1))
  simp only [mul_add, Finset.mul_sum] at h
  have hlo := Finset.sum_le_sum hlow
  rw [← Finset.sum_div] at hlo
  linarith [hM s hs]

end OMA

namespace OMA

/-- A uniform bound for the squarefree Euler-product terms with too few marked primes. -/
theorem few_marked_bound {ι : Type*} [DecidableEq ι] (P E : Finset ι) (w : ι → ℝ)
    (hw : ∀ p, 0 ≤ w p) (hw' : ∀ p ∈ E, w p ≤ 1) (h : ℕ) :
    ∑ F ∈ P.powerset.filter (fun F ↦ (F ∩ E).card ≤ h), ∏ p ∈ F, w p ≤
      2 ^ h * ((∏ p ∈ P, (1 + w p)) * Real.exp (-(∑ p ∈ P ∩ E, w p) / 4)) := by
  classical
  let a (p : ι) : ℝ := if p ∈ E then 2⁻¹ else 1
  have ha (p : ι) : 0 ≤ a p := by simp only [a]; split <;> norm_num
  calc
    _ ≤ ∑ F ∈ P.powerset, 2 ^ h * (∏ p ∈ F, a p * w p) := by
      rw [Finset.sum_filter]
      apply Finset.sum_le_sum
      intro F _
      split_ifs with hF
      · dsimp only [a]
        rw [Finset.prod_mul_distrib, ← Finset.prod_filter, Finset.filter_mem_eq_inter,
          Finset.prod_const, inv_pow, ← mul_assoc]
        exact le_mul_of_one_le_left (Finset.prod_nonneg (fun p _ ↦ hw p))
          (by rw [← div_eq_mul_inv, one_le_div (by positivity)]
              exact pow_le_pow_right₀ (by norm_num) hF)
      · exact mul_nonneg (by positivity) (Finset.prod_nonneg fun p _ ↦ mul_nonneg (ha p) (hw p))
    _ = 2 ^ h * ∏ p ∈ P, (1 + a p * w p) := by rw [Finset.prod_one_add, Finset.mul_sum]
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let v (p : ι) : ℝ := if p ∈ E then -(w p) / 4 else 0
      have hv : ∑ p ∈ P, v p = -(∑ p ∈ P ∩ E, w p) / 4 := by
        simp only [v, ← Finset.sum_filter, Finset.filter_mem_eq_inter, ← Finset.sum_div,
          Finset.sum_neg_distrib]
      rw [← hv, Real.exp_sum, ← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod (fun p _ ↦ by have := hw p; have := ha p; positivity)
      intro p _
      by_cases hp : p ∈ E
      · simp only [a, v, if_pos hp]
        have ht := hw p
        have hu := hw' p hp
        calc
          _ ≤ (1 + w p) * (1 + -w p / 4) := by nlinarith [mul_nonneg ht (sub_nonneg.mpr hu)]
          _ ≤ _ := by
            apply mul_le_mul_of_nonneg_left _ (by linarith)
            linarith [Real.add_one_le_exp (-w p / 4)]
      · simp [a, v, hp]

end OMA

namespace OMA

private theorem imaginary_norm {q : ℕ} (z : Zsqrtd (-(q : ℤ))) :
    z.norm = z.re ^ 2 + (q : ℤ) * z.im ^ 2 := by rw [Zsqrtd.norm_def]; ring

theorem imaginary_units {q : ℕ} (hq : 1 < q) (z : Zsqrtd (-(q : ℤ))) (hz : IsUnit z) :
    z = 1 ∨ z = -1 := by
  have hn := (Zsqrtd.norm_eq_one_iff' (show -(q : ℤ) ≤ 0 by exact neg_nonpos.mpr (Int.natCast_nonneg _)) z).2 hz
  rw [imaginary_norm] at hn
  have hi : z.im = 0 := by
    by_contra ne
    have hh : 1 ≤ z.im ^ 2 := by have := sq_pos_of_ne_zero ne; omega
    have hq' : (1 : ℤ) < q := by exact_mod_cast hq
    nlinarith [mul_nonneg (show (0 : ℤ) ≤ q by positivity) (sub_nonneg.mpr hh), sq_nonneg z.re]
  rw [hi] at hn
  have hre : z.re = 1 ∨ z.re = -1 := by
    have : (z.re - 1) * (z.re + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with he | he <;> omega
  rcases hre with he | he
  · exact Or.inl (Zsqrtd.ext he hi)
  · exact Or.inr (Zsqrtd.ext he (by simpa using hi))

noncomputable def residueSlope {q : ℕ} [Fact q.Prime] (z : Zsqrtd (-(q : ℤ))) : ZMod q :=
  (z.im : ZMod q) / (z.re : ZMod q)

private lemma re_mul_mod {q : ℕ} (z w : Zsqrtd (-(q : ℤ))) :
    ((z*w).re : ZMod q) = z.re * w.re := by simp [Zsqrtd.re_mul]

theorem residueSlope_mul {q : ℕ} [Fact q.Prime] (z w : Zsqrtd (-(q : ℤ)))
    (hz : (z.re : ZMod q) ≠ 0) (hw : (w.re : ZMod q) ≠ 0) :
    residueSlope (z*w) = residueSlope z + residueSlope w := by
  simp only [residueSlope, re_mul_mod, Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
  field_simp
  ring

theorem residueSlope_zero_iff {q : ℕ} [Fact q.Prime] (z : Zsqrtd (-(q : ℤ)))
    (hz : (z.re : ZMod q) ≠ 0) : residueSlope z = 0 ↔ (q : ℤ) ∣ z.im := by
  simp [residueSlope, hz, ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem norm_squarefull_of_slope_zero {q n : ℕ} [Fact q.Prime] (hn : 1 < n)
    (hs : Squarefree n) (hc : ¬ q ∣ n) (z : Zsqrtd (-(q : ℤ))) (hz : (z.re : ZMod q) ≠ 0)
    (he : (n : ℤ) = z.norm) (hzero : residueSlope z = 0) : Erdos1081.IsSumOfTwoSquarefull n := by
  obtain ⟨y, hy⟩ := (residueSlope_zero_iff z hz).1 hzero
  apply squarefull_of_norm (Fact.out : q.Prime) hn hs hc (x := z.re) (y := y)
  rw [he, imaginary_norm, hy]
  ring

end OMA

namespace OMA

open ArithmeticFunction vonMangoldt in
theorem prime_reciprocals_diverge {q : ℕ} [NeZero q] (a : ZMod q) (ha : IsUnit a) :
    ¬ Summable (fun p : ℕ ↦ if p.Prime ∧ (p : ZMod q) = a then (p : ℝ)⁻¹ else 0) := by
  classical
  intro hsum
  let B (n : ℕ) : ℝ := (if n.Prime ∧ (n : ZMod q) = a then (n : ℝ)⁻¹ else 0) +
    (if n.Prime then 0 else residueClass a n) / n
  have hB : Summable B := hsum.add (summable_residueClass_non_primes_div a)
  let F (s : ℝ) (n : ℕ) := (s - 1) * (residueClass a n / (n : ℝ) ^ s)
  have ht (n : ℕ) : Tendsto (fun s ↦ F s n) (𝓝[>] 1) (𝓝 0) := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [F]
    · have H : ContinuousAt (fun s : ℝ ↦ F s n) 1 := by
        dsimp only [F]
        have hpos : (0 : ℝ) < n := by exact_mod_cast hn
        fun_prop (disch := positivity)
      simpa [F] using (H.continuousWithinAt (s := Set.Ioi 1)).tendsto
  have hb : ∀ᶠ s in 𝓝[>] (1 : ℝ), ∀ n, ‖F s n‖ ≤ B n := by
    filter_upwards [Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs n
    have hs' := sub_pos.mpr hs.1
    have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hr := residueClass_nonneg a n
    rw [Real.norm_of_nonneg (show 0 ≤ F s n by dsimp [F]; positivity)]
    by_cases hp : n.Prime
    · by_cases he : (n : ZMod q) = a
      · simp only [F, B, hp, he, and_self, if_true, zero_div, add_zero,
          residueClass, Set.indicator, Set.mem_ofPred_eq, vonMangoldt_apply_prime hp]
        have hn : (0 : ℝ) < n := by exact_mod_cast hp.pos
        have hlog := Real.log_le_rpow_div hn.le hs'
        have hpow : (n : ℝ) ^ s = (n : ℝ) ^ (s - 1) * n := by
          simpa using Real.rpow_add_one hn.ne' (s-1)
        rw [hpow]
        field_simp [hn.ne', (Real.rpow_pos_of_pos hn (s-1)).ne']
        linarith [(le_div_iff₀ hs').1 hlog]
      · simp [F, B, hp, he, residueClass, Set.indicator]
    · simp only [F, B, hp, false_and, if_false, zero_add]
      rcases n.eq_zero_or_pos with rfl | hn
      · simp
      · have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
        calc
          _ ≤ 1 * (residueClass a n / (n : ℝ) ^ s) := by
            gcongr
            linarith [hs.2]
          _ ≤ _ := by
            rw [one_mul]
            apply div_le_div_of_nonneg_left hr (by exact_mod_cast hn)
            simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le h1 hs.1.le
  have H := tendsto_tsum_of_dominated_convergence hB ht hb
  simp only [F, tsum_mul_left, tsum_zero] at H
  obtain ⟨C, hC⟩ := LSeries_residueClass_lower_bound ha
  have H' : Tendsto (fun s : ℝ ↦ (q.totient : ℝ)⁻¹ - C * (s-1)) (𝓝[>] 1)
      (𝓝 (q.totient : ℝ)⁻¹) := by
    have hcont : ContinuousAt (fun s : ℝ ↦ (q.totient : ℝ)⁻¹ - C * (s-1)) 1 := by fun_prop
    simpa using (hcont.continuousWithinAt (s := Set.Ioi 1)).tendsto
  have hle := le_of_tendsto_of_tendsto H' H <| by
    filter_upwards [Ioc_mem_nhdsGT (one_lt_two : (1 : ℝ) < 2)] with s hs
    have hp := sub_pos.mpr hs.1
    have hh := mul_le_mul_of_nonneg_right (hC hs) hp.le
    rw [sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
    linarith
  exact (inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero) : 0 < (q.totient : ℝ)⁻¹).not_ge hle

end OMA

namespace OMA

def squarefreeSupport (S : Set ℕ) : Set ℕ :=
  {n | Squarefree n ∧ ∀ p, p.Prime → p ∣ n → p ∈ S}

private lemma support_one (S : Set ℕ) : 1 ∈ squarefreeSupport S :=
  ⟨squarefree_one, fun _ hp hd ↦ (hp.not_dvd_one hd).elim⟩

private lemma support_mul {S : Set ℕ} {m n : ℕ} (hc : m.Coprime n) :
    m * n ∈ squarefreeSupport S ↔ m ∈ squarefreeSupport S ∧ n ∈ squarefreeSupport S := by
  change (Squarefree (m*n) ∧ _) ↔ (_ ∧ _) ∧ (_ ∧ _)
  rw [Nat.squarefree_mul hc]
  constructor
  · rintro ⟨⟨hm,hn⟩, h⟩
    exact ⟨⟨hm, fun p hp hd ↦ h p hp (dvd_mul_of_dvd_left hd _)⟩,
      ⟨hn, fun p hp hd ↦ h p hp (dvd_mul_of_dvd_right hd _)⟩⟩
  · rintro ⟨⟨hm, hm'⟩, ⟨hn, hn'⟩⟩
    exact ⟨⟨hm, hn⟩, fun p hp hd ↦ (hp.dvd_mul.mp hd).elim (hm' p hp) (hn' p hp)⟩

theorem support_euler_product (S : Set ℕ) {s : ℝ} (hs : 1 < s) :
    HasProd (fun p : Nat.Primes ↦ 1 + termOn S s p) (mass (squarefreeSupport S) s) := by
  classical
  let f := termOn (squarefreeSupport S) s
  have h1 : f 1 = 1 := by simp [f, termOn, support_one]
  have h0 : f 0 = 0 := by simp [f, termOn, squarefreeSupport, Set.indicator]
  have hm {m n : ℕ} (hc : m.Coprime n) : f (m*n) = f m * f n := by
    by_cases hm : m ∈ squarefreeSupport S <;> by_cases hn : n ∈ squarefreeSupport S <;>
      simp [f, termOn, Set.indicator, support_mul hc, hm, hn, Real.mul_rpow]
  have H := EulerProduct.eulerProduct_hasProd h1 hm
    (show Summable (‖f ·‖) from (termOn_summable _ hs).norm) h0
  have hp (p : Nat.Primes) : ∑' e : ℕ, f (p ^ e) = 1 + termOn S s p := by
    rw [tsum_eq_sum (s := ({0,1} : Finset ℕ))]
    · have he : (p : ℕ) ∈ squarefreeSupport S ↔ (p : ℕ) ∈ S := by
        refine ⟨fun h ↦ h.2 _ p.prop dvd_rfl, fun h ↦ ⟨p.prop.squarefree, ?_⟩⟩
        intro r hr hd
        obtain rfl := (Nat.prime_dvd_prime_iff_eq hr p.prop).mp hd
        exact h
      simp [f, termOn, Set.indicator, he, support_one]
    · intro e he
      have he0 : e ≠ 0 := fun h ↦ he (by simp [h])
      have he1 : e ≠ 1 := fun h ↦ he (by simp [h])
      have hf : (p : ℕ)^e ∉ squarefreeSupport S := fun h ↦
        he1 ((Nat.squarefree_pow_iff p.prop.ne_one he0).mp h.1).2
      simp [f, termOn, hf]
  rw [show (fun p : Nat.Primes ↦ ∑' e : ℕ, f (p ^ e)) = (fun p : Nat.Primes ↦ 1 + termOn S s p) from funext hp] at H
  exact H

end OMA

namespace OMA

theorem square_ker_card_le_of_odd_ker {G H : Type*} [CommGroup G] [CommGroup H] [Finite H]
    (π : G →* H) (hodd : Odd (Nat.card π.ker)) :
    Nat.card (powMonoidHom (α := G) 2).ker ≤ Nat.card (powMonoidHom (α := H) 2).ker := by
  let f (x : (powMonoidHom (α := G) 2).ker) : (powMonoidHom (α := H) 2).ker :=
    ⟨π x, show π x ^ 2 = 1 by rw [← map_pow, show (x : G) ^ 2 = 1 from x.property, map_one]⟩
  apply Nat.card_le_card_of_injective f
  intro x y he
  have him : π x = π y := congrArg Subtype.val he
  let z : π.ker := ⟨(x : G) / y, by simp [MonoidHom.mem_ker, him]⟩
  have hsq : z ^ 2 = 1 := Subtype.ext <| by
    change ((x : G) / y) ^ 2 = 1
    rw [div_pow, show (x : G)^2 = 1 from x.property, show (y : G)^2 = 1 from y.property, one_div_one]
  obtain ⟨k,hk⟩ := hodd
  have hz := pow_card_eq_one' (x := z)
  rw [hk, pow_succ, pow_mul, hsq, one_pow, one_mul] at hz
  apply Subtype.ext
  exact div_eq_one.mp (congrArg Subtype.val hz : (x : G) / y = 1)

theorem square_range_eq_genus_kernel {G H : Type*} [CommGroup G] [Finite G] [Group H]
    (χ : G →* H) (hχ : Nat.card χ.range = 2)
    (ht : Nat.card (powMonoidHom (α := G) 2).ker ≤ 2) :
    (powMonoidHom (α := G) 2).range = χ.ker := by
  let f := powMonoidHom (α := G) 2
  have hle : f.range ≤ χ.ker := by
    rintro x ⟨y,rfl⟩
    change χ (y ^ 2) = 1
    rw [map_pow]
    have H' := pow_card_eq_one' (x := χ.rangeRestrict y)
    rw [hχ] at H'
    exact congrArg Subtype.val H'
  apply Subgroup.eq_of_le_of_card_ge hle
  have h₁ := f.ker.card_mul_index
  have h₂ := χ.ker.card_mul_index
  rw [Subgroup.index_ker] at h₁ h₂
  rw [hχ] at h₂
  have h₃ := Nat.mul_le_mul_right (Nat.card f.range) ht
  change Nat.card f.ker * _ ≤ _ at h₃
  omega

end OMA

namespace OMA

private theorem mass_mul_missing {S R : Set ℕ} (E : Finset Nat.Primes)
    (hE : ∀ p ∈ E, (p : ℕ) ∈ S ∧ (p : ℕ) ∉ R) {s : ℝ} (hs : 1 < s) :
    mass (squarefreeSupport (S ∩ R)) s * (∏ p ∈ E, (1 + (p.val : ℝ) ^ (-s))) ≤
      mass (squarefreeSupport S) s := by
  classical
  let g (p : Nat.Primes) : ℝ := if p ∈ E then 1 + (p.val : ℝ) ^ (-s) else 1
  have hg : HasProd g (∏ p ∈ E, g p) :=
    hasProd_prod_of_ne_finset_one fun p hp ↦ if_neg hp
  have H := (support_euler_product (S ∩ R) hs).mul hg
  have H' := support_euler_product S hs
  have hk (p : Nat.Primes) :
      (1 + termOn (S ∩ R) s p) * g p ≤ 1 + termOn S s p := by
    by_cases hp : p ∈ E
    · obtain ⟨h₁,h₂⟩ := hE p hp
      simp [hp, h₁, h₂, termOn, g]
    · by_cases h₁ : (p : ℕ) ∈ S <;> by_cases h₂ : (p : ℕ) ∈ R <;>
        simp [hp, h₁, h₂, termOn, g]; positivity
  have hh := le_of_tendsto_of_tendsto H H' (Eventually.of_forall fun F : Finset Nat.Primes ↦
    Finset.prod_le_prod (fun p _ ↦ mul_nonneg (by linarith [termOn_nonneg (S ∩ R) s p])
      (show 0 ≤ g p by dsimp [g]; split <;> positivity)) (fun p _ ↦ hk p))
  have hf : (∏ p ∈ E, g p) = (∏ p ∈ E, (1 + (p.val : ℝ) ^ (-s))) :=
    Finset.prod_congr rfl fun p hp ↦ if_pos hp
  rwa [hf] at hh

private lemma one_add_sum_le_prod {ι : Type*} (F : Finset ι) (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    1 + ∑ i ∈ F, w i ≤ ∏ i ∈ F, (1+w i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    have hsum := Finset.sum_nonneg (s := F) (fun j _ ↦ hw j)
    calc
      _ ≤ (1 + w i) * (1 + ∑ j ∈ F, w j) := by nlinarith [mul_nonneg (hw i) hsum]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by linarith [hw i])

theorem negligible_shared_support {S R : Set ℕ}
    (hdiff : ∀ B : ℝ, ∃ E : Finset Nat.Primes, (∀ p ∈ E, (p : ℕ) ∈ S ∧ (p : ℕ) ∉ R) ∧
      B < ∑ p ∈ E, (p.val : ℝ)⁻¹)
    {K : ℝ} (hK : 0 < K)
    (hbound : ∀ᶠ s in 𝓝[>] (1 : ℝ), Real.sqrt (s-1) * mass (squarefreeSupport S) s ≤ K) :
    Tendsto (fun s : ℝ ↦ Real.sqrt (s-1) * mass (squarefreeSupport (S ∩ R)) s)
      (𝓝[>] 1) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨E, hE, he⟩ := hdiff (K / ε)
  have hcont : ContinuousAt (fun s : ℝ ↦ ∑ p ∈ E, (p.val : ℝ) ^ (-s)) 1 := by
    exact (continuous_finsetSum E fun p _ ↦
      (Real.continuous_const_rpow (by exact_mod_cast p.prop.ne_zero : (p.val : ℝ) ≠ 0)).comp
        continuous_neg).continuousAt
  have he' : K / ε < ∑ p ∈ E, (p.val : ℝ) ^ (-(1 : ℝ)) := by simpa only [Real.rpow_neg_one] using he
  filter_upwards [hbound, self_mem_nhdsWithin, hcont.continuousWithinAt.eventually_const_lt he']
      with s hb hs hh
  have hm : 0 ≤ mass (squarefreeSupport (S ∩ R)) s := tsum_nonneg (termOn_nonneg _ _)
  have hn := mul_nonneg (Real.sqrt_nonneg (s-1)) hm
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn]
  have hu := mul_le_mul_of_nonneg_left (mass_mul_missing E hE hs) (Real.sqrt_nonneg (s-1))
  rw [← mul_assoc] at hu
  have hprod : K / ε < ∏ p ∈ E, (1 + (p.val : ℝ) ^ (-s)) := by
    have hh' := one_add_sum_le_prod E (fun p ↦ (p.val : ℝ) ^ (-s))
      (fun _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    linarith
  by_contra! h
  have hprodpos := (div_pos hK hε).trans hprod
  have hx := mul_le_mul_of_nonneg_right h hprodpos.le
  have hy := (div_lt_iff₀ hε).1 hprod
  nlinarith

end OMA

namespace OMA

private theorem large_prime_class {m : ℕ} [NeZero m] (a : ZMod m) (ha : IsUnit a) (B : ℝ) :
    ∃ E : Finset Nat.Primes, (∀ p ∈ E, (p.val : ZMod m) = a) ∧
      B < ∑ p ∈ E, (p.val : ℝ)⁻¹ := by
  classical
  by_contra! H
  apply prime_reciprocals_diverge a ha
  have hsum : Summable (fun p : Nat.Primes ↦ if (p.val : ZMod m) = a then (p.val : ℝ)⁻¹ else 0) := by
    apply summable_of_sum_le (c := B)
    · intro i
      dsimp only [Pi.zero_apply]
      split <;> positivity
    · intro E
      rw [← Finset.sum_filter]
      exact H _ (fun p hp ↦ (Finset.mem_filter.mp hp).2)
  have h' := (summable_subtype_iff_indicator (s := {n : ℕ | n.Prime})
    (f := fun n : ℕ ↦ if (n : ZMod m) = a then (n : ℝ)⁻¹ else 0)).mp hsum
  apply h'.congr
  intro n
  by_cases hn : n.Prime <;> simp [Set.indicator, hn]

def splitPrimes (q : ℕ) : Set ℕ := {p | ∃ hp : p.Prime, p ≠ 2 ∧ p ≠ q ∧
  @legendreSym p ⟨hp⟩ (-(q : ℤ)) = 1}

private lemma split_criterion {q : ℕ} [Fact q.Prime] (hq : q ≠ 2) (p : Nat.Primes)
    (h₄ : (p.val : ZMod 4) = 1) (hpq : p.val ≠ q) :
    p.val ∈ splitPrimes q ↔ quadraticChar (ZMod q) p.val = 1 := by
  let : Fact p.val.Prime := ⟨p.prop⟩
  have hm : p.val % 4 = 1 := by simpa [ZMod.val_one_eq_one_mod] using congrArg ZMod.val h₄
  have hn : p.val ≠ 2 := by omega
  have hs : legendreSym p.val (-(q : ℤ)) = quadraticChar (ZMod q) p.val := by
    rw [legendreSym.at_neg hn, h₄, map_one, one_mul,
      ← legendreSym.quadratic_reciprocity_one_mod_four hm hq]
    simp [legendreSym]
  exact ⟨fun ⟨_, _, _, h⟩ ↦ hs ▸ h, fun h ↦ ⟨p.prop, hn, hpq, hs.trans h⟩⟩

theorem split_difference_large {q r : ℕ} (hq : GoodPrime q) (hr : GoodPrime r) (hne : q ≠ r)
    (B : ℝ) :
    ∃ E : Finset Nat.Primes, (∀ p ∈ E, p.val ∈ splitPrimes q ∧ p.val ∉ splitPrimes r) ∧
      B < ∑ p ∈ E, (p.val : ℝ)⁻¹ := by
  let : Fact q.Prime := ⟨hq.1⟩
  let : Fact r.Prime := ⟨hr.1⟩
  have hq₂ : q ≠ 2 := by rintro rfl; exact (by decide : (2 : ZMod 8) ≠ 5) hq.2
  have hr₂ : r ≠ 2 := by rintro rfl; exact (by decide : (2 : ZMod 8) ≠ 5) hr.2
  have hc (x : ℕ) (hx : x.Prime) (hx' : x ≠ 2) : Nat.Coprime 4 x := by
    change Nat.Coprime (2^2) x
    exact ((Nat.coprime_primes Nat.prime_two hx).2 hx'.symm).pow_left _
  let e := ZMod.chineseRemainder (hc q hq.1 hq₂)
  let d := ZMod.chineseRemainder (Nat.coprime_mul_iff_left.2
    ⟨hc r hr.1 hr₂, (Nat.coprime_primes hq.1 hr.1).2 hne⟩)
  obtain ⟨v,hv⟩ := quadraticChar_exists_neg_one' (F := ZMod r) (by rwa [ZMod.ringChar_zmod_n])
  let a := d.symm ((1 : ZMod (4*q)), (v : ZMod r))
  have ha : IsUnit a := (Prod.isUnit_iff.mpr ⟨isUnit_one, v.isUnit⟩).map d.symm.toMonoidHom
  obtain ⟨E, hE, hB⟩ := large_prime_class a ha B
  refine ⟨E, fun p hp ↦ ?_, hB⟩
  have hpair := congrArg d (hE p hp)
  change d (p.val : ZMod (4*q*r)) = d (d.symm _) at hpair
  rw [map_natCast, d.apply_symm_apply] at hpair
  have hpair' := congrArg e (congrArg Prod.fst hpair)
  change e (p.val : ZMod (4*q)) = e 1 at hpair'
  rw [map_natCast, map_one] at hpair'
  have h₄ : (p.val : ZMod 4) = 1 := congrArg Prod.fst hpair'
  have hpq : (p.val : ZMod q) = 1 := congrArg Prod.snd hpair'
  have hpr : (p.val : ZMod r) = v := congrArg Prod.snd hpair
  have nq : p.val ≠ q := by intro h; simp [h] at hpq
  have nr : p.val ≠ r := by intro h; exact v.ne_zero (by simpa [h] using hpr.symm)
  rw [split_criterion hq₂ p h₄ nq, split_criterion hr₂ p h₄ nr, hpq, hpr, map_one, hv]
  norm_num

end OMA

namespace OMA

/-- At least half the Euler-product weight is on subsets of positive sign. -/
theorem positive_sign_weight {ι : Type*} (P : Finset ι) (w σ : ι → ℝ)
    (hw : ∀ p ∈ P, w p ≤ 1) (hn : ∀ p ∈ P, 0 ≤ w p)
    (hσ : ∀ p ∈ P, σ p = 1 ∨ σ p = -1) :
    (∏ p ∈ P, (1+w p)) / 2 ≤
      ∑ F ∈ P.powerset.filter (fun F ↦ ∏ p ∈ F, σ p = 1), ∏ p ∈ F, w p := by
  classical
  have hprod (F : Finset ι) (hF : F ⊆ P) : (∏ p ∈ F, σ p) ^ 2 = 1 := by
    rw [← Finset.prod_pow]
    exact Finset.prod_eq_one fun p hp ↦ (hσ p (hF hp)).elim (fun h ↦ by simp [h]) (fun h ↦ by simp [h])
  have H : 0 ≤ ∏ p ∈ P, (1 + σ p * w p) := by
    refine Finset.prod_nonneg fun p hp ↦ ?_
    rcases hσ p hp with h | h <;> rw [h] <;> linarith [hw p hp, hn p hp]
  rw [Finset.prod_one_add] at H ⊢
  rw [Finset.sum_filter]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
  calc
    _ ≤ (∑ F ∈ P.powerset, ∏ p ∈ F, w p) + ∑ F ∈ P.powerset, ∏ p ∈ F, σ p * w p := by linarith
    _ = _ := by
      rw [← Finset.sum_add_distrib, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro F hF
      rw [Finset.prod_mul_distrib]
      have ht := hprod F (Finset.mem_powerset.mp hF)
      rcases (sq_eq_one_iff).mp ht with h | h <;> norm_num [h]
      ring

end OMA

namespace OMA

open scoped QuadraticAlgebra

abbrev ImaginaryField (q : ℕ) := QuadraticAlgebra ℚ (-(q : ℚ)) 0

instance {q : ℕ} [hq : Fact q.Prime] :
    Fact (∀ x : ℚ, x ^ 2 ≠ -(q : ℚ) + 0 * x) := by
  refine ⟨fun x ↦ ?_⟩
  have hp : (0 : ℚ) < q := by exact_mod_cast hq.out.pos
  linarith [sq_nonneg x]

private theorem integral_square_den {q : ℕ} (hq : q.Prime) {v : ℚ} {m : ℤ}
    (h : (q : ℚ) * v ^ 2 = m) : ∃ y : ℤ, (y : ℚ) = v := by
  have hv : v ^ 2 = Rat.divInt m q := by
    rw [Rat.divInt_eq_div, Int.cast_natCast]
    exact (eq_div_iff (by exact_mod_cast hq.ne_zero)).2 (by simpa only [mul_comm] using h)
  have hd := Rat.den_dvd m q
  rw [← hv, Rat.den_pow] at hd
  have hunit := hq.squarefree v.den (by simpa only [← pow_two, Int.natCast_dvd_natCast] using hd)
  refine ⟨v.num, (Rat.eq_num_of_isInt ?_).symm⟩
  simp [Rat.isInt, Nat.isUnit_iff.mp hunit]

private theorem even_coords {a b q c : ℤ} (hq : (q : ZMod 4) = 1)
    (h : a ^ 2 + q * b ^ 2 = 4 * c) : (2 : ℤ) ∣ a ∧ (2 : ℤ) ∣ b := by
  have hh := congrArg (fun z : ℤ ↦ (z : ZMod 4)) h
  push_cast at hh
  rw [hq, one_mul] at hh
  have h4 : (4 : ZMod 4) = 0 := rfl
  rw [h4, zero_mul] at hh
  let f := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have aux : ∀ x y : ZMod 4, x ^ 2 + y ^ 2 = 0 → f x = 0 ∧ f y = 0 := by decide
  have hh' := aux _ _ hh
  simp only [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd] at hh'
  exact hh'

theorem integral_coordinates {q : ℕ} [hq : Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (z : ImaginaryField q) (hz : IsIntegral ℤ z) :
    ∃ x y : ℤ, (x : ℚ) = z.re ∧ (y : ℚ) = z.im := by
  have hstar : IsIntegral ℤ (star z) := hz.map starRingAut.toRingHom.toIntAlgHom
  let C : ℚ →+* ImaginaryField q := {
    toFun := QuadraticAlgebra.C
    map_zero' := rfl
    map_one' := rfl
    map_add' := QuadraticAlgebra.C_add
    map_mul' := QuadraticAlgebra.C_mul }
  have lift (u : ℚ) (hu : IsIntegral ℤ (C u)) : ∃ n : ℤ, (n : ℚ) = u :=
    IsIntegrallyClosed.isIntegral_iff.mp ((isIntegral_algHom_iff C.toIntAlgHom C.injective).mp hu)
  obtain ⟨a,ha⟩ := lift (2*z.re) (show IsIntegral ℤ _ by
    have he : C (2*z.re) = z + star z := by
      ext <;> simp [C, QuadraticAlgebra.re_star, QuadraticAlgebra.im_star]
      ring
    rw [he]; exact hz.add hstar)
  have he : C z.norm = z * star z := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
  obtain ⟨c,hc⟩ := lift z.norm (by rw [he]; exact hz.mul hstar)
  rw [QuadraticAlgebra.norm_def] at hc
  obtain ⟨b,hb⟩ := integral_square_den hq.out (v := 2*z.im) (m := 4*c - a^2)
    (by push_cast; rw [ha,hc]; ring)
  have hi : a^2 + (q : ℤ) * b^2 = 4*c := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [ha, hb]
    nlinarith
  obtain ⟨⟨x,hx⟩, ⟨y,hy⟩⟩ := even_coords (by simpa using hm) hi
  refine ⟨x,y,?_,?_⟩
  · rw [hx] at ha
    push_cast at ha
    linarith
  · rw [hy] at hb
    push_cast at hb
    linarith

end OMA

namespace OMA

open scoped QuadraticAlgebra

instance (q : ℕ) [Fact q.Prime] : NumberField (ImaginaryField q) where

def orderMap (q : ℕ) : Zsqrtd (-(q : ℤ)) →+* ImaginaryField q where
  toFun z := ⟨z.re, z.im⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  map_mul' _ _ := by ext <;> simp

private theorem orderMap_integral (q : ℕ) (z : Zsqrtd (-(q : ℤ))) :
    IsIntegral ℤ (orderMap q z) := by
  let u : ImaginaryField q := QuadraticAlgebra.omega
  have hu : IsIntegral ℤ u := by
    apply IsIntegral.of_pow (show 0 < 2 by decide)
    have he : u ^ 2 = ((-(q : ℤ)) : ImaginaryField q) := by
      ext <;> simp [u, pow_two]
    rw [he]
    exact isIntegral_intCast ..
  have he : orderMap q z = (z.re : ImaginaryField q) + (z.im : ImaginaryField q) * u := by
    ext <;> simp [orderMap, u]
  rw [he]
  exact (isIntegral_intCast ..).add ((isIntegral_intCast ..).mul hu)

def orderMapIntegers (q : ℕ) [Fact q.Prime] :
    Zsqrtd (-(q : ℤ)) →+* NumberField.RingOfIntegers (ImaginaryField q) where
  toFun z := ⟨orderMap q z, orderMap_integral q z⟩
  map_zero' := Subtype.ext (map_zero _)
  map_one' := Subtype.ext (map_one _)
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_mul' _ _ := Subtype.ext (map_mul _ _ _)

noncomputable def orderEquiv (q : ℕ) [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Zsqrtd (-(q : ℤ)) ≃+* NumberField.RingOfIntegers (ImaginaryField q) := by
  apply RingEquiv.ofBijective (orderMapIntegers q)
  constructor
  · intro z w he
    have h : orderMap q z = orderMap q w := congrArg Subtype.val he
    exact Zsqrtd.ext (Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.re h))
      (Int.cast_injective (α := ℚ) (congrArg QuadraticAlgebra.im h))
  · intro z
    obtain ⟨x,y,hx,hy⟩ := integral_coordinates hm z.val z.property
    exact ⟨⟨x,y⟩, Subtype.ext (QuadraticAlgebra.ext_iff.mpr ⟨hx,hy⟩)⟩

end OMA

namespace OMA

theorem norm_one_quotient {q : ℕ} [Fact q.Prime] (z : ImaginaryField q)
    (hz : z * star z = 1) : ∃ b : ImaginaryField q, b ≠ 0 ∧ b / star b = z := by
  by_cases he : z = -1
  · subst z
    let b : ImaginaryField q := QuadraticAlgebra.omega
    have hne : b ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg QuadraticAlgebra.im h)
    have hconj : star b = -b := by ext <;> simp [b]
    exact ⟨b, hne, by rw [hconj]; simp [hne]⟩
  · have hne : 1 + z ≠ 0 := by intro h; apply he; linear_combination h
    refine ⟨1+z, hne, (div_eq_iff (star_ne_zero.mpr hne)).2 ?_⟩
    simp only [star_add, star_one, mul_add, mul_one, hz, add_comm]

end OMA

namespace OMA

def representedSplits (q : ℕ) : Set ℕ :=
  squarefreeSupport (splitPrimes q) ∩ {n | 0 < n ∧ Erdos1081.IsSumOfTwoSquarefull n}

private lemma mass_mono {A B : Set ℕ} (h : A ⊆ B) {s : ℝ} (hs : 1 < s) :
    mass A s ≤ mass B s := by
  apply (termOn_summable A hs).tsum_le_tsum _ (termOn_summable B hs)
  intro n
  by_cases hn : n ∈ A
  · simp [termOn, hn, h hn]
  · simpa [termOn, hn] using termOn_nonneg B s n

theorem solution_of_two_estimates
    (lower : ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ) ^ (-(1 : ℝ) / 4) / 20 ≤ Real.sqrt (s-1) * mass (representedSplits q) s)
    (upper : ∀ q, GoodPrime q → ∃ K > (0 : ℝ), ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.sqrt (s-1) * mass (squarefreeSupport (splitPrimes q)) s ≤ K) :
    Erdos1081Goal := by
  refine solution_of_family representedSplits (fun _ _ _ h ↦ h.2) lower ?_
  intro q r hq hr hn
  obtain ⟨K,hK,hb⟩ := upper q hq
  have H := negligible_shared_support (split_difference_large hq hr hn.symm) hK hb
  apply squeeze_zero' _ _ H
  · exact Eventually.of_forall fun s ↦ mul_nonneg (Real.sqrt_nonneg _) (tsum_nonneg (termOn_nonneg _ _))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    apply mass_mono _ hs
    intro n h
    exact ⟨h.1.1.1, fun p hp hd ↦ ⟨h.1.1.2 p hp hd, h.2.1.2 p hp hd⟩⟩

end OMA

namespace OMA

private lemma local_factor_bound {t : ℝ} (ht : 0 ≤ t) (ht' : t < 1)
    (w : ℂ) (hw : ‖w‖ ≤ 1) (P : Prop) [Decidable P] (h : P → w = 1) :
    (1 + (if P then t else 0)) ^ 2 ≤ ‖(1 - (t : ℂ))⁻¹‖ * ‖(1 - w * t)⁻¹‖ := by
  have h1 : 0 < 1-t := by linarith
  have hnorm : ‖(1 : ℂ) - t‖ = 1-t := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg h1.le]
  rw [norm_inv, norm_inv, hnorm, ← mul_inv]
  by_cases hp : P
  · rw [if_pos hp, h hp, one_mul, hnorm]
    rw [← one_div]
    apply (le_div_iff₀ (by positivity : 0 < (1-t)*(1-t))).2
    nlinarith [sq_nonneg t, mul_nonneg (sq_nonneg t) (show 0 ≤ 2-t^2 by nlinarith [mul_nonneg h1.le (show 0 ≤ 1+t by linarith)])]
  · rw [if_neg hp, add_zero, one_pow]
    have hle : ‖(1 : ℂ) - w * t‖ ≤ 1+t := calc
      _ ≤ ‖(1 : ℂ)‖ + ‖w * t‖ := norm_sub_le ..
      _ ≤ _ := by rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]; nlinarith
    have hn : ‖w * (t : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht]
      nlinarith [mul_nonneg (sub_nonneg.mpr hw) ht]
    have hpos : 0 < ‖(1 : ℂ) - w * t‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (fun he ↦ by rw [← he, norm_one] at hn; exact hn.false))
    apply (one_le_inv₀ (mul_pos h1 hpos)).2
    nlinarith [mul_le_mul_of_nonneg_left hle h1.le, sq_nonneg t]

private theorem support_mass_sq_bound {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N)
    (S : Set ℕ) (hS : ∀ p : Nat.Primes, p.val ∈ S → χ p = 1) {s : ℝ} (hs : 1 < s) :
    mass (squarefreeSupport S) s ^ 2 ≤ ‖riemannZeta s‖ * ‖χ.LFunction s‖ := by
  classical
  have hs' : 1 < (s : ℂ).re := hs
  have H := (support_euler_product S hs).mul (support_euler_product S hs)
  have H' := (riemannZeta_eulerProduct_hasProd hs').norm.mul (χ.LSeries_eulerProduct_hasProd hs').norm
  rw [χ.LFunction_eq_LSeries hs', pow_two]
  apply le_of_tendsto_of_tendsto' H H'
  intro F
  apply Finset.prod_le_prod
  · intro p _
    exact mul_self_nonneg _
  · intro p _
    let t := (p.val : ℝ)^(-s)
    have ht : 0 < t := Real.rpow_pos_of_pos (by exact_mod_cast p.prop.pos) _
    have ht' : t < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast p.prop.one_lt) (by linarith)
    have hl := local_factor_bound ht.le ht' (χ p) (χ.norm_le_one _) (p.val ∈ S) (hS p)
    simpa only [t, termOn, Set.indicator, pow_two, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_neg, Complex.ofReal_natCast] using hl

private theorem upper_of_character {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) (hne : χ ≠ 1)
    (S : Set ℕ) (hS : ∀ p : Nat.Primes, p.val ∈ S → χ p = 1) :
    ∃ K > (0 : ℝ), ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.sqrt (s-1) * mass (squarefreeSupport S) s ≤ K := by
  have hcast : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) :=
    Complex.continuous_ofReal.continuousWithinAt.tendsto_nhdsWithin fun _ h ↦ by simpa using ne_of_gt h
  have hz := (riemannZeta_residue_one.comp hcast).norm
  have hL : ContinuousAt (fun s : ℝ ↦ χ.LFunction (s : ℂ)) 1 :=
    (χ.differentiable_LFunction hne).continuous.continuousAt.comp Complex.continuous_ofReal.continuousAt
  have hl := (hL.norm.continuousWithinAt (s := Set.Ioi 1)).tendsto
  let M := 2 * (‖χ.LFunction 1‖ + 1)
  have hm : 0 < M := by dsimp [M]; positivity
  refine ⟨Real.sqrt M, Real.sqrt_pos.mpr hm, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hz.eventually_lt_const (show ‖(1 : ℂ)‖ < (2 : ℝ) by simp),
    hl.eventually_lt_const (show ‖χ.LFunction ((1 : ℝ) : ℂ)‖ < ‖χ.LFunction 1‖+1 by simp)] with s hs hz' hl'
  have hp := sub_pos.mpr (Set.mem_Ioi.mp hs)
  have hzn : (s-1)*‖riemannZeta s‖ < 2 := by
    simpa [Function.comp_def, norm_mul, ← Complex.ofReal_sub, ← Complex.ofReal_one,
      Real.norm_of_nonneg hp.le] using hz'
  have hk := mul_le_mul_of_nonneg_left (support_mass_sq_bound χ S hS hs) hp.le
  have hb := mul_le_mul hzn.le hl'.le (norm_nonneg _) (by norm_num : 0 ≤ (2 : ℝ))
  apply Real.le_sqrt_of_sq_le
  rw [mul_pow, Real.sq_sqrt hp.le]
  dsimp [M]
  nlinarith

end OMA

namespace OMA

noncomputable def splitCharacter (q : ℕ) [Fact q.Prime] : DirichletCharacter ℂ (4*q) :=
  (DirichletCharacter.changeLevel (dvd_mul_right 4 q) ZMod.χ₄ *
    DirichletCharacter.changeLevel (dvd_mul_left q 4) (quadraticChar (ZMod q))).ringHomComp
    (Int.castRingHom ℂ)

private lemma splitCharacter_apply {q : ℕ} [Fact q.Prime] (z : ℤ) (hz : IsCoprime z (4*q : ℕ)) :
    splitCharacter q z = ((ZMod.χ₄ z * legendreSym q z : ℤ) : ℂ) := by
  simp only [splitCharacter, MulChar.ringHomComp_apply, MulChar.mul_apply,
    DirichletCharacter.changeLevel_eq_cast_of_dvd' _ _ hz, legendreSym, Int.coe_castRingHom]

theorem split_mass_upper {q : ℕ} (hq : GoodPrime q) :
    ∃ K > (0 : ℝ), ∀ᶠ s in 𝓝[>] (1 : ℝ),
      Real.sqrt (s-1) * mass (squarefreeSupport (splitPrimes q)) s ≤ K := by
  let : Fact q.Prime := ⟨hq.1⟩
  have hq₂ : q ≠ 2 := by rintro rfl; exact (by decide : (2 : ZMod 8) ≠ 5) hq.2
  have hq₈ : q % 8 = 5 := by simpa only [ZMod.val_natCast, show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  have hq₄ : q % 4 = 1 := by omega
  refine upper_of_character (splitCharacter q) ?_ (splitPrimes q) ?_
  · intro he
    have h := splitCharacter_apply (q := q) (-1) (isCoprime_one_left.neg_left)
    rw [legendreSym.at_neg_one hq₂, ZMod.χ₄_nat_one_mod_four hq₄, he] at h
    norm_num [MulChar.one_apply (isUnit_one.neg : IsUnit (-1 : ZMod (4*q))),
      show ZMod.χ₄ (-1 : ZMod 4) = -1 from rfl] at h
  · intro p hp
    let : Fact p.val.Prime := ⟨p.prop⟩
    obtain ⟨_, hp₂, hpq, h⟩ := hp
    have hc₂ := (Nat.coprime_primes p.prop Nat.prime_two).2 hp₂
    have hc : p.val.Coprime (4*q) := Nat.coprime_mul_iff_right.2
      ⟨hc₂.pow_right 2, (Nat.coprime_primes p.prop hq.1).2 hpq⟩
    have hh := splitCharacter_apply (q := q) p.val hc.isCoprime
    rw [Int.cast_natCast] at hh
    rw [hh]
    rw [legendreSym.at_neg hp₂, legendreSym.quadratic_reciprocity_one_mod_four hq₄ hp₂] at h
    exact_mod_cast h

theorem solution_of_represented_lower
    (lower : ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ) ^ (-(1 : ℝ) / 4) / 20 ≤ Real.sqrt (s-1) * mass (representedSplits q) s) :
    Erdos1081Goal := solution_of_two_estimates lower (fun _ ↦ split_mass_upper)

end OMA

namespace OMA

theorem orderMap_absNorm {q : ℕ} [Fact q.Prime] (z : Zsqrtd (-(q : ℤ))) :
    Ideal.absNorm (Ideal.span {orderMapIntegers q z}) = z.norm.natAbs := by
  rw [Ideal.absNorm_span_singleton]
  congr 1
  apply Int.cast_injective (α := ℚ)
  rw [Algebra.coe_norm_int]
  have hn : Algebra.norm ℚ (orderMap q z) = (orderMap q z).norm := by
    unfold ImaginaryField
    exact QuadraticAlgebra.det_toLinearMap_eq_norm _
  change Algebra.norm ℚ (orderMap q z) = _
  rw [hn, imaginary_norm, QuadraticAlgebra.norm_def]
  change (z.re : ℚ) * z.re + 0 * z.re * z.im - -(q : ℚ) * z.im * z.im = _
  push_cast
  ring

theorem positive_generators_injective {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {x y : Zsqrtd (-(q : ℤ))} (hx : 0 < x.re) (hy : 0 < y.re)
    (he : Ideal.span {orderMapIntegers q x} = Ideal.span {orderMapIntegers q y}) : x = y := by
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.mp he
  let e := orderEquiv q hm
  have h : x * (e.symm u) = y := by
    apply e.injective
    rw [map_mul, e.apply_symm_apply]
    exact hu
  have hunit := imaginary_units (Fact.out : q.Prime).one_lt (e.symm u) (u.isUnit.map e.symm)
  rcases hunit with h₁ | h₁
  · simpa [h₁] using h
  · rw [h₁, mul_neg, mul_one] at h
    have hh : -x.re = y.re := congrArg Zsqrtd.re h
    omega

end OMA

namespace OMA

theorem norm_one_mod_four {q : ℕ} (hq : (q : ZMod 4) = 1) (z : Zsqrtd (-(q : ℤ)))
    (hz : Odd z.norm) : (z.norm : ZMod 4) = 1 := by
  let f := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)
  have htwo : (z.norm : ZMod 2) = 1 := by
    obtain ⟨k,hk⟩ := hz
    rw [hk]
    push_cast
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul, zero_add]
  have hcast : (z.norm : ZMod 4) = (z.re : ZMod 4)^2 + (z.im : ZMod 4)^2 := by
    rw [imaginary_norm]
    push_cast
    simp [hq]
  have hf : f (z.norm : ZMod 4) = 1 := by simpa using htwo
  rw [hcast] at hf ⊢
  exact (show ∀ x y : ZMod 4, f (x^2+y^2) = 1 → x^2+y^2 = 1 by decide) _ _ hf

theorem witness_norm_residue {q : ℕ} (hq : GoodPrime q) :
    (q+1)/2 % 4 = 3 ∧ ((q+1)/2).Coprime (2*q) := by
  have h : q % 8 = 5 := by simpa only [ZMod.val_natCast, show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  constructor
  · omega
  · rw [Nat.coprime_mul_iff_right]
    constructor
    · exact Nat.coprime_two_right.mpr (by rw [Nat.odd_iff]; omega)
    · apply (hq.1.coprime_iff_not_dvd.mpr _).symm
      intro hd
      have hpos : 0 < (q+1)/2 := by omega
      have := Nat.le_of_dvd hpos hd
      omega

end OMA

namespace OMA

open NumberField in
private theorem rectangle_count {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) (k : ℕ) :
    (Nat.sqrt q * k) * k ≤ Nat.card
      {I : Ideal (RingOfIntegers (ImaginaryField q)) // I.absNorm ≤ 2*q*k^2} := by
  let pt (p : Fin (Nat.sqrt q*k) × Fin k) : Zsqrtd (-(q : ℤ)) :=
    ⟨(p.1.val + 1 : ℕ), (p.2.val + 1 : ℕ)⟩
  have hnorm (p) : (pt p).norm.natAbs ≤ 2*q*k^2 := by
    have he : (pt p).norm = (((p.1.val + 1)^2 + q*(p.2.val + 1)^2 : ℕ) : ℤ) := by
      rw [imaginary_norm]
      dsimp [pt]
    rw [he, Int.natAbs_natCast]
    have hu := Nat.pow_le_pow_left (show p.1.val+1 ≤ Nat.sqrt q*k from p.1.isLt) 2
    have hv := Nat.pow_le_pow_left (show p.2.val+1 ≤ k from p.2.isLt) 2
    have hsq := Nat.sqrt_le q
    nlinarith [Nat.mul_le_mul_right (k*k) hsq, Nat.mul_le_mul_left q hv]
  let f (p : Fin (Nat.sqrt q*k) × Fin k) :
      {I : Ideal (RingOfIntegers (ImaginaryField q)) // I.absNorm ≤ 2*q*k^2} :=
    ⟨Ideal.span {orderMapIntegers q (pt p)}, by simpa only [orderMap_absNorm] using hnorm p⟩
  have : Finite {I : Ideal (RingOfIntegers (ImaginaryField q)) // I.absNorm ≤ 2*q*k^2} :=
    Ideal.finite_setOfPred_absNorm_le _
  have hf : Function.Injective f := by
    intro p r he
    have hh := positive_generators_injective hm (x := pt p) (y := pt r)
      (by dsimp [pt]; positivity) (by dsimp [pt]; positivity) (congrArg Subtype.val he)
    apply Prod.ext <;> apply Fin.ext
    · have h := congrArg Zsqrtd.re hh
      simpa [pt] using h
    · have h := congrArg Zsqrtd.im hh
      simpa [pt] using h
  simpa using Nat.card_le_card_of_injective f hf

open NumberField in
theorem residue_lower {q : ℕ} [hq : Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    (Nat.sqrt q : ℝ) / (2*q) ≤ dedekindZeta_residue (ImaginaryField q) := by
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.out.pos
  let T (k : ℕ) : ℝ := (2*q)*(k : ℝ)^2
  have ht : Tendsto T atTop atTop := by
    exact (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0)).comp tendsto_natCast_atTop_atTop
      |>.const_mul_atTop (by positivity : 0 < (2*q : ℝ))
  apply ge_of_tendsto ((Ideal.tendsto_norm_le_div_atTop (ImaginaryField q)).comp ht)
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk' : 0 < (k : ℝ) := by exact_mod_cast hk
  have h := rectangle_count hm k
  have he : {I : Ideal (RingOfIntegers (ImaginaryField q)) | (I.absNorm : ℝ) ≤ T k} =
      {I | I.absNorm ≤ 2*q*k^2} := by
    ext I
    dsimp [T]
    norm_cast
  change _ ≤ (Nat.card {I : Ideal (RingOfIntegers (ImaginaryField q)) //
    I ∈ {I : Ideal (RingOfIntegers (ImaginaryField q)) | (I.absNorm : ℝ) ≤ T k}} : ℝ) / T k
  rw [he]
  apply (div_le_div_iff₀ (by positivity) (by dsimp [T]; positivity)).2
  have h' : (Nat.sqrt q : ℝ) * k * k ≤
      (Nat.card {I : Ideal (RingOfIntegers (ImaginaryField q)) // I.absNorm ≤ 2*q*k^2} : ℝ) := by
    exact_mod_cast h
  dsimp [T]
  nlinarith [mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*(q : ℝ) by positivity)]

end OMA

namespace OMA

open NumberField

abbrev Order (q : ℕ) [Fact q.Prime] := RingOfIntegers (ImaginaryField q)

noncomputable def rootMap {q p : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (t : ZMod p) (ht : t*t = -(q : ZMod p)) : Order q →+* ZMod p :=
  (Zsqrtd.lift ⟨t, by simpa using ht⟩).comp (orderEquiv q hm).symm.toRingHom

noncomputable def rootIdeal {q p : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (t : ZMod p) (ht : t*t = -(q : ZMod p)) : Ideal (Order q) := RingHom.ker (rootMap hm t ht)

theorem rootIdeal_prime {q p : ℕ} [Fact q.Prime] [Fact p.Prime] (hm : (q : ZMod 4) = 1)
    (t : ZMod p) (ht : t*t = -(q : ZMod p)) : (rootIdeal hm t ht).IsPrime :=
  RingHom.ker_isPrime _

theorem rootIdeal_norm {q p : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (t : ZMod p) (ht : t*t = -(q : ZMod p)) :
    (rootIdeal hm t ht).absNorm = p := by
  have h : Function.Surjective (rootMap hm t ht) := by
    intro x
    obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
    exact ⟨z, map_intCast ..⟩
  change Nat.card (_ ⧸ RingHom.ker (rootMap hm t ht)) = p
  rw [Nat.card_congr (RingHom.quotientKerEquivOfSurjective h).toEquiv, Nat.card_zmod]

theorem rootIdeal_product {q p : ℕ} [hq : Fact q.Prime] [hp : Fact p.Prime]
    (hm : (q : ZMod 4) = 1) (t : ZMod p) (ht : t*t = -(q : ZMod p)) :
    rootIdeal hm t ht * rootIdeal hm (-t) (by simpa using ht) = Ideal.span {(p : Order q)} := by
  let e := orderEquiv q hm
  let I := rootIdeal hm t ht
  let J := rootIdeal hm (-t) (by simpa using ht)
  let P : Ideal (Order q) := Ideal.span {(p : Order q)}
  have hle : I * J ≤ P := by
    apply Ideal.mul_le.mpr
    intro z hz w hw
    let a := e.symm z
    let b := e.symm w
    change (a.re : ZMod p) + a.im * t = 0 at hz
    change (b.re : ZMod p) + b.im * (-t) = 0 at hw
    have hr : (((a*b).re : ℤ) : ZMod p) = 0 := by
      simp only [Zsqrtd.re_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      linear_combination (b.re : ZMod p) * hz - (a.im : ZMod p)*t*hw -
        (a.im : ZMod p)*(b.im : ZMod p)*ht
    have hi : (((a*b).im : ℤ) : ZMod p) = 0 := by
      simp only [Zsqrtd.im_mul, Int.cast_add, Int.cast_mul]
      linear_combination (b.im : ZMod p)*hz + (a.im : ZMod p)*hw
    obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
    obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
    apply Ideal.mem_span_singleton.mpr
    refine ⟨e ⟨x,y⟩, ?_⟩
    apply e.symm.injective
    rw [map_mul, map_mul, e.symm_apply_apply, map_natCast]
    exact Zsqrtd.ext (by simpa [a,b] using hx) (by simpa [a,b] using hy)
  have hP : P.absNorm = p ^ 2 := by
    have h := orderMap_absNorm (q := q) (p : Zsqrtd (-(q : ℤ)))
    simpa [P, pow_two, Int.natAbs_mul] using h
  obtain ⟨L,hL⟩ := Ideal.dvd_iff_le.mpr hle
  have h := congrArg Ideal.absNorm hL
  rw [map_mul, map_mul, hP, show I.absNorm = p from rootIdeal_norm ..,
    show J.absNorm = p from rootIdeal_norm .., pow_two] at h
  have h' : L.absNorm = 1 := by nlinarith [hp.out.pos, Nat.mul_pos hp.out.pos hp.out.pos]
  rw [Ideal.absNorm_eq_one_iff.mp h', ← Ideal.one_eq_top, mul_one] at hL
  exact hL

end OMA

namespace OMA

open scoped QuadraticAlgebra

theorem inert_prime {q p : ℕ} [Fact q.Prime] [Fact p.Prime] (hm : (q : ZMod 4) = 1)
    (hn : ¬ IsSquare (-(q : ZMod p))) : (Ideal.span {(p : Order q)}).IsPrime := by
  let : Fact (∀ x : ZMod p, x^2 ≠ -(q : ZMod p) + 0*x) :=
    ⟨fun x h ↦ hn ⟨x, by simpa [pow_two] using h.symm⟩⟩
  let g : Zsqrtd (-(q : ℤ)) →+* QuadraticAlgebra (ZMod p) (-(q : ZMod p)) 0 := {
    toFun z := ⟨z.re,z.im⟩
    map_zero' := by ext <;> simp
    map_one' := by ext <;> simp
    map_add' _ _ := by ext <;> simp
    map_mul' _ _ := by ext <;> simp }
  let e := orderEquiv q hm
  let f := g.comp e.symm.toRingHom
  have he : Ideal.span {(p : Order q)} = RingHom.ker f := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker, map_natCast]
      change (p : QuadraticAlgebra (ZMod p) (-(q : ZMod p)) 0) = 0
      ext <;> simp
    · intro z hz
      change g (e.symm z) = 0 at hz
      let a := e.symm z
      have hr : (a.re : ZMod p) = 0 := congrArg QuadraticAlgebra.re hz
      have hi : (a.im : ZMod p) = 0 := congrArg QuadraticAlgebra.im hz
      obtain ⟨x,hx⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hr
      obtain ⟨y,hy⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hi
      apply Ideal.mem_span_singleton.mpr
      refine ⟨e ⟨x,y⟩, e.symm.injective ?_⟩
      rw [map_mul, e.symm_apply_apply, map_natCast]
      exact Zsqrtd.ext (by simpa [a] using hx) (by simpa [a] using hy)
  rw [he]
  exact RingHom.ker_isPrime f

theorem different_rootIdeals {q p : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {t u : ZMod p} (ht : t*t = -(q : ZMod p)) (hu : u*u = -(q : ZMod p)) (hne : u ≠ t) :
    rootIdeal hm t ht ≠ rootIdeal hm u hu := by
  obtain ⟨v,hv⟩ := ZMod.intCast_surjective t
  let z : Zsqrtd (-(q : ℤ)) := ⟨-v,1⟩
  let e := orderEquiv q hm
  have hmem (r : ZMod p) (hr : r*r = -(q : ZMod p)) :
      e z ∈ rootIdeal hm r hr ↔ -t + r = 0 := by
    change Zsqrtd.lift _ (e.symm (e z)) = 0 ↔ _
    rw [e.symm_apply_apply]
    change ((-v : ℤ) : ZMod p) + (1 : ℤ) * r = 0 ↔ _
    simp [hv]
  intro he
  have h : e z ∈ rootIdeal hm t ht := (hmem t ht).2 (neg_add_cancel t)
  rw [he, hmem] at h
  exact hne (by linear_combination h)

end OMA

namespace OMA

private theorem ideal_eq_of_le_of_norm {q : ℕ} [Fact q.Prime] {I J : Ideal (Order q)}
    (h : I ≤ J) (hn : I.absNorm = J.absNorm) (hj : J.absNorm ≠ 0) : I = J := by
  obtain ⟨L,he⟩ := Ideal.dvd_iff_le.mpr h
  rw [he, map_mul] at hn
  have hL : L.absNorm = 1 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hj)
    (by simpa only [mul_one] using hn : J.absNorm * L.absNorm = J.absNorm * 1)
  rwa [Ideal.absNorm_eq_one_iff.mp hL, ← Ideal.one_eq_top, mul_one] at he

theorem ramified_q_principal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    rootIdeal (p := q) hm 0 (by simp) =
      Ideal.span {orderMapIntegers q (Zsqrtd.sqrtd : Zsqrtd (-(q : ℤ)))} := by
  symm
  let e := orderEquiv q hm
  refine ideal_eq_of_le_of_norm ?_ ?_ ?_
  · rw [Ideal.span_singleton_le_iff_mem]
    change Zsqrtd.lift _ (e.symm (e Zsqrtd.sqrtd)) = 0
    rw [e.symm_apply_apply]
    change ((0 : ℤ) : ZMod q) + (1 : ℤ) * (0 : ZMod q) = 0
    simp
  · rw [orderMap_absNorm, rootIdeal_norm, imaginary_norm]
    simp [Zsqrtd.sqrtd]
  · rw [rootIdeal_norm]
    exact (Fact.out : q.Prime).ne_zero

theorem genus_witness {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∃ I : Ideal (Order q), I.absNorm = (q+1)/2 ∧ I.absNorm % 4 = 3 ∧ I.absNorm.Coprime (2*q) := by
  let : Fact q.Prime := ⟨hq.1⟩
  have hh : q%8 = 5 := by
    simpa only [ZMod.val_natCast, show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  have hm : (q : ZMod 4) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    change q%4 = 1
    omega
  have hm₂ : (q : ZMod 2) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    change q%2 = 1
    omega
  let e := orderEquiv q hm
  have hroot : (1 : ZMod 2) * 1 = -(q : ZMod 2) := by rw [hm₂]; decide
  let z : Zsqrtd (-(q : ℤ)) := ⟨1,1⟩
  have hle : Ideal.span {e z} ≤ rootIdeal hm 1 hroot := by
    rw [Ideal.span_singleton_le_iff_mem]
    change Zsqrtd.lift _ (e.symm (e z)) = 0
    rw [e.symm_apply_apply]
    change (1 : ZMod 2) + 1 * 1 = 0
    decide
  obtain ⟨I,he⟩ := Ideal.dvd_iff_le.mpr hle
  have hn := congrArg Ideal.absNorm he
  change Ideal.absNorm (Ideal.span {orderMapIntegers q z}) = _ at hn
  rw [orderMap_absNorm, map_mul, rootIdeal_norm, imaginary_norm] at hn
  have hz : (z.re ^ 2 + (q : ℤ)*z.im ^ 2).natAbs = q+1 := by
    have hz' : z.re ^ 2 + (q : ℤ)*z.im ^ 2 = ((q+1 : ℕ) : ℤ) := by
      simp [z, add_comm]
    rw [hz', Int.natAbs_natCast]
  rw [hz] at hn
  have hi : I.absNorm = (q+1)/2 := by omega
  exact ⟨I, hi, by simpa only [hi] using (witness_norm_residue hq)⟩

end OMA

namespace OMA

theorem dedekind_residue_lower {q : ℕ} [hq : Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    1 / (4 * Real.sqrt q) ≤ NumberField.dedekindZeta_residue (ImaginaryField q) := by
  apply le_trans _ (residue_lower hm)
  have hp : 0 < (q : ℝ) := by exact_mod_cast hq.out.pos
  have hsp := Real.sqrt_pos.2 hp
  have h : (q : ℝ) < ((q.sqrt : ℝ)+1)*((q.sqrt : ℝ)+1) := by exact_mod_cast Nat.lt_succ_sqrt q
  have hk : 1 ≤ q.sqrt := by
    by_contra! he
    have hb := Nat.lt_succ_sqrt q
    have := hq.out.two_le
    simp [show q.sqrt = 0 by omega] at hb
    omega
  have hkr : (1 : ℝ) ≤ q.sqrt := by exact_mod_cast hk
  have hs : Real.sqrt q ≤ 2*(q.sqrt : ℝ) := by
    have hb : Real.sqrt q ≤ (q.sqrt : ℝ) + 1 :=
      (Real.sqrt_le_iff).2 ⟨by positivity, by nlinarith⟩
    linarith
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith [Real.sq_sqrt hp.le, mul_le_mul_of_nonneg_right hs hsp.le]

end OMA

namespace OMA

open scoped nonZeroDivisors

/-- Integral ideals prime to the primes removed from the Euler products. -/
def coprimeIdeals (q : ℕ) [Fact q.Prime] : Submonoid (Ideal (Order q)) where
  carrier := {I | I.absNorm.Coprime (2*q)}
  one_mem' := by simp
  mul_mem' {I J} hI hJ := by
    change (I*J).absNorm.Coprime (2*q)
    rw [map_mul, Nat.coprime_mul_iff_left]
    exact ⟨hI,hJ⟩

private lemma coprimeIdeal_ne_zero {q : ℕ} [Fact q.Prime] (I : coprimeIdeals q) :
    (I : Ideal (Order q)) ≠ 0 := by
  have h : (I : Ideal (Order q)).absNorm.Coprime (2*q) := I.property
  intro he
  simp [he, Nat.Coprime] at h

noncomputable def ordinaryIdealClass (q : ℕ) [Fact q.Prime] :
    coprimeIdeals q →* ClassGroup (Order q) :=
  ClassGroup.mk0.comp {
    toFun := fun I ↦ ⟨I.val, mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero I)⟩
    map_one' := rfl
    map_mul' := fun _ _ ↦ rfl }

/-- Principal integral ideals generated by an element of the conductor order. -/
def conductorPrincipals (q : ℕ) [Fact q.Prime] : Submonoid (coprimeIdeals q) where
  carrier := {I | ∃ z : Zsqrtd (-(q : ℤ)), (q : ℤ) ∣ z.im ∧
    I.val = Ideal.span {orderMapIntegers q z}}
  one_mem' := ⟨1, dvd_zero _, by simp⟩
  mul_mem' := by
    rintro I J ⟨z,hz,hi⟩ ⟨w,hw,hj⟩
    refine ⟨z*w, ?_, ?_⟩
    · rw [Zsqrtd.im_mul]
      exact dvd_add (dvd_mul_of_dvd_right hw _) (dvd_mul_of_dvd_left hz _)
    · rw [Submonoid.coe_mul, hi, hj, map_mul, Ideal.span_singleton_mul_span_singleton]

private def principalCongruence {M : Type*} [CommMonoid M] (P : Submonoid M) : Con M where
  r I J := ∃ a b : P, I * a.val = J * b.val
  iseqv := {
    refl := fun I ↦ ⟨1,1,rfl⟩
    symm := fun ⟨a,b,h⟩ ↦ ⟨b,a,h.symm⟩
    trans := by
      rintro I J K ⟨a,b,h⟩ ⟨c,d,h'⟩
      refine ⟨a*c,b*d,?_⟩
      simp only [Submonoid.coe_mul]
      calc
        _ = (I*a.val)*c.val := by ac_rfl
        _ = (J*c.val)*b.val := by rw [h]; ac_rfl
        _ = _ := by rw [h']; ac_rfl }
  mul' := by
    rintro I J K L ⟨a,b,h⟩ ⟨c,d,h'⟩
    refine ⟨a*c,b*d,?_⟩
    simp only [Submonoid.coe_mul]
    calc
      _ = (I*a.val)*(K*c.val) := by ac_rfl
      _ = _ := by rw [h,h']; ac_rfl

def conductorRelation (q : ℕ) [Fact q.Prime] := principalCongruence (conductorPrincipals q)

abbrev ConductorClass (q : ℕ) [Fact q.Prime] := (conductorRelation q).Quotient

def conductorMk (q : ℕ) [Fact q.Prime] : coprimeIdeals q →* ConductorClass q :=
  (conductorRelation q).mk'

private lemma ordinary_principal {q : ℕ} [Fact q.Prime] (I : coprimeIdeals q) :
    ordinaryIdealClass q I = 1 ↔ I.val.IsPrincipal :=
  ClassGroup.mk0_eq_one_iff _

noncomputable def conductorToOrdinary (q : ℕ) [Fact q.Prime] :
    ConductorClass q →* ClassGroup (Order q) :=
  (conductorRelation q).lift (ordinaryIdealClass q) (by
    rintro I J ⟨a,b,h⟩
    have hp (c : conductorPrincipals q) : ordinaryIdealClass q c.val = 1 := by
      obtain ⟨z,_,hz⟩ := c.property
      exact (ordinary_principal _).2 ⟨_,hz⟩
    simpa only [Con.ker_apply, map_mul, hp, mul_one] using congrArg (ordinaryIdealClass q) h)

private lemma conductorMk_principal {q : ℕ} [Fact q.Prime] (I : coprimeIdeals q)
    (hI : I ∈ conductorPrincipals q) : conductorMk q I = 1 := by
  apply (conductorRelation q).eq.mpr
  exact ⟨1,⟨I,hI⟩, by simp⟩

private lemma generator_re_ne_zero {q : ℕ} [Fact q.Prime] (I : coprimeIdeals q)
    {z : Zsqrtd (-(q : ℤ))} (hz : I.val = Ideal.span {orderMapIntegers q z}) :
    (z.re : ZMod q) ≠ 0 := by
  have hc : I.val.absNorm.Coprime (2*q) := I.property
  rw [hz, orderMap_absNorm, Nat.coprime_mul_iff_right] at hc
  have hnd := ((Fact.out : q.Prime).coprime_iff_not_dvd.mp hc.2.symm)
  intro he
  apply hnd
  have hn : (z.norm : ZMod q) = 0 := by rw [imaginary_norm]; push_cast; simp [he]
  exact_mod_cast Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp hn)

private lemma residueSlope_pow {q : ℕ} [Fact q.Prime] (z : Zsqrtd (-(q : ℤ)))
    (hz : (z.re : ZMod q) ≠ 0) (n : ℕ) :
    ((z^n).re : ZMod q) ≠ 0 ∧ residueSlope (z^n) = n • residueSlope z := by
  induction n with
  | zero => simp [residueSlope]
  | succ n ih =>
    rw [pow_succ, re_mul_mod, residueSlope_mul _ _ ih.1 hz, ih.2, succ_nsmul]
    exact ⟨mul_ne_zero ih.1 hz,rfl⟩

theorem conductor_pow_of_principal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) (h : ordinaryIdealClass q I = 1) :
    conductorMk q I ^ q = 1 := by
  obtain ⟨a,ha⟩ := (ordinary_principal _).1 h
  let e := orderEquiv q hm
  let z := e.symm a
  have hz : I.val = Ideal.span {orderMapIntegers q z} := by
    change I.val = Ideal.span {e (e.symm a)}
    rwa [e.apply_symm_apply]
  have hh := residueSlope_pow z (generator_re_ne_zero I hz) q
  rw [← map_pow]
  apply conductorMk_principal
  refine ⟨z^q,(residueSlope_zero_iff _ hh.1).mp ?_,?_⟩
  · rw [hh.2, nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · rw [SubmonoidClass.coe_pow, hz, map_pow, Ideal.span_singleton_pow]

end OMA

namespace OMA

private lemma conductor_generator {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) (h : ordinaryIdealClass q I = 1) :
    ∃ z : Zsqrtd (-(q : ℤ)), I.val = Ideal.span {orderMapIntegers q z} := by
  obtain ⟨a,ha⟩ := (ordinary_principal _).1 h
  let e := orderEquiv q hm
  refine ⟨e.symm a,?_⟩
  change I.val = Ideal.span {e (e.symm a)}
  rwa [e.apply_symm_apply]

private lemma conductor_isUnit {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (x : ConductorClass q) : IsUnit x := by
  obtain ⟨I,rfl⟩ := (Con.mk'_surjective (c := conductorRelation q)) x
  let h := Nat.card (ClassGroup (Order q))
  have hpos : h ≠ 0 := Nat.card_pos.ne'
  have he : ordinaryIdealClass q (I ^ h) = 1 := by rw [map_pow]; exact pow_card_eq_one'
  have hp := conductor_pow_of_principal hm (I ^ h) he
  rw [map_pow] at hp
  exact (isUnit_pow_iff hpos).mp ((isUnit_pow_iff (Fact.out : q.Prime).ne_zero).mp
    (hp.symm ▸ isUnit_one))

noncomputable abbrev conductorCommGroup {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    CommGroup (ConductorClass q) :=
  commGroupOfIsUnit (conductor_isUnit hm)

private lemma slope_eq_of_spans {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {z w : Zsqrtd (-(q : ℤ))} (h : Ideal.span {orderMapIntegers q z} =
      Ideal.span {orderMapIntegers q w}) : residueSlope z = residueSlope w := by
  obtain ⟨u,hu⟩ := Ideal.span_singleton_eq_span_singleton.mp h
  let e := orderEquiv q hm
  have hz : z * e.symm u = w := e.injective (by rw [map_mul, e.apply_symm_apply]; exact hu)
  rcases imaginary_units (Fact.out : q.Prime).one_lt (e.symm u) (u.isUnit.map e.symm) with h | h
  · simpa [h] using congrArg residueSlope hz
  · rw [h, mul_neg_one] at hz
    rw [← hz]
    simp [residueSlope]

private lemma slope_conductor_congr {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {I J : coprimeIdeals q} {z w : Zsqrtd (-(q : ℤ))}
    (hi : I.val = Ideal.span {orderMapIntegers q z})
    (hj : J.val = Ideal.span {orderMapIntegers q w})
    (he : conductorMk q I = conductorMk q J) : residueSlope z = residueSlope w := by
  obtain ⟨a,b,hab⟩ := (conductorRelation q).eq.mp he
  obtain ⟨c,hc,ha⟩ := a.property
  obtain ⟨d,hd,hb⟩ := b.property
  have hab' := congrArg Subtype.val hab
  change I.val * a.val.val = J.val * b.val.val at hab'
  rw [hi, hj, ha, hb, Ideal.span_singleton_mul_span_singleton,
    Ideal.span_singleton_mul_span_singleton, ← map_mul, ← map_mul] at hab'
  have hc' := generator_re_ne_zero a.val ha
  have hd' := generator_re_ne_zero b.val hb
  simpa only [residueSlope_mul z c (generator_re_ne_zero I hi) hc',
    residueSlope_mul w d (generator_re_ne_zero J hj) hd', (residueSlope_zero_iff c hc').2 hc,
    (residueSlope_zero_iff d hd').2 hd, add_zero] using slope_eq_of_spans hm hab'

section
variable {q : ℕ} [Fact q.Prime] [H : Fact ((q : ZMod 4) = 1)]
noncomputable local instance : CommGroup (ConductorClass q) := conductorCommGroup H.out

private lemma kernel_rep (x : (conductorToOrdinary q).ker) :
    ∃ (I : coprimeIdeals q) (z : Zsqrtd (-(q : ℤ))),
      conductorMk q I = x.val ∧ I.val = Ideal.span {orderMapIntegers q z} := by
  obtain ⟨I,hI⟩ := (Con.mk'_surjective (c := conductorRelation q)) x.val
  have hx : ordinaryIdealClass q I = 1 := by
    change conductorToOrdinary q ((conductorRelation q).mk' I) = 1
    rw [hI]
    exact x.property
  obtain ⟨z,hz⟩ := conductor_generator H.out I hx
  exact ⟨I,z,hI,hz⟩

private noncomputable def kernelGenerator (x : (conductorToOrdinary q).ker) :
    Zsqrtd (-(q : ℤ)) := (kernel_rep (q := q) x).choose_spec.choose

private lemma kernelSlope_spec (x : (conductorToOrdinary q).ker)
    (I : coprimeIdeals q) (z : Zsqrtd (-(q : ℤ))) (hi : conductorMk q I = x.val)
    (hz : I.val = Ideal.span {orderMapIntegers q z}) :
    residueSlope (kernelGenerator (q := q) x) = residueSlope z := by
  obtain ⟨h₁,h₂⟩ := (kernel_rep (q := q) x).choose_spec.choose_spec
  exact slope_conductor_congr H.out h₂ hz (h₁.trans hi.symm)

noncomputable def conductorKernelSlope :
    (conductorToOrdinary q).ker →* Multiplicative (ZMod q) where
  toFun x := Multiplicative.ofAdd (residueSlope (kernelGenerator (q := q) x))
  map_one' := by
    change residueSlope (kernelGenerator (q := q) 1) = 0
    rw [kernelSlope_spec (q := q) 1 1 1 (map_one _) (by simp)]
    simp [residueSlope]
  map_mul' x y := by
    obtain ⟨I,z,hI,hz⟩ := kernel_rep (q := q) x
    obtain ⟨J,w,hJ,hw⟩ := kernel_rep (q := q) y
    change residueSlope (kernelGenerator (q := q) (x*y)) =
      residueSlope (kernelGenerator (q := q) x) + residueSlope (kernelGenerator (q := q) y)
    rw [kernelSlope_spec (q := q) x I z hI hz, kernelSlope_spec (q := q) y J w hJ hw,
      kernelSlope_spec (q := q) (x*y) (I*J) (z*w) (by rw [map_mul,hI,hJ]; rfl)
        (by rw [Submonoid.coe_mul,hz,hw,map_mul,Ideal.span_singleton_mul_span_singleton])]
    exact residueSlope_mul _ _ (generator_re_ne_zero I hz) (generator_re_ne_zero J hw)

theorem conductorKernelSlope_injective : Function.Injective (conductorKernelSlope (q := q)) := by
  apply (injective_iff_map_eq_one _).2
  intro x hx
  obtain ⟨I,z,hi,hz⟩ := kernel_rep (q := q) x
  change residueSlope (kernelGenerator (q := q) x) = 0 at hx
  rw [kernelSlope_spec (q := q) x I z hi hz] at hx
  apply Subtype.ext
  rw [← hi]
  exact conductorMk_principal I ⟨z,(residueSlope_zero_iff z (generator_re_ne_zero I hz)).mp hx,hz⟩

theorem conductor_kernel_card_dvd : Nat.card (conductorToOrdinary q).ker ∣ q := by
  have h := Subgroup.card_dvd_of_injective _ (conductorKernelSlope_injective (q := q))
  simpa only [Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod q) ≃ ZMod q),
    Nat.card_zmod] using h

theorem conductor_finite : Finite (ConductorClass q) := by
  apply (conductorToOrdinary q).finite_iff_finite_ker_range.mpr
  exact ⟨Finite.of_injective _ (conductorKernelSlope_injective (q := q)),inferInstance⟩

end
end OMA

namespace OMA

private noncomputable def normModFour (q : ℕ) [Fact q.Prime] :
    coprimeIdeals q →* (ZMod 4)ˣ where
  toFun I := ZMod.unitOfCoprime I.val.absNorm
    ((show I.val.absNorm.Coprime 2 from (Nat.coprime_mul_iff_right.mp I.property).1).pow_right 2)
  map_one' := Units.ext (by simp)
  map_mul' I J := Units.ext (by simp)

private lemma normModFour_principal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : conductorPrincipals q) : normModFour q I.val = 1 := by
  obtain ⟨z,_,hz⟩ := I.property
  have ho : Odd I.val.val.absNorm :=
    (show I.val.val.absNorm.Coprime 2 from (Nat.coprime_mul_iff_right.mp I.val.property).1).odd_of_right
  rw [hz,orderMap_absNorm] at ho
  apply Units.ext
  change (I.val.val.absNorm : ZMod 4) = 1
  rw [hz,orderMap_absNorm]
  have hn : (z.norm.natAbs : ℤ) = z.norm := by
    rw [Int.natCast_natAbs, abs_of_nonneg]
    rw [imaginary_norm]
    positivity
  rw [← Int.cast_natCast, hn]
  exact norm_one_mod_four hm z (Int.natAbs_odd.mp ho)

noncomputable def conductorGenus {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    ConductorClass q →* (ZMod 4)ˣ :=
  (conductorRelation q).lift (normModFour q) (by
    rintro I J ⟨a,b,h⟩
    simpa only [Con.ker_apply,map_mul,normModFour_principal hm,mul_one] using
      congrArg (normModFour q) h)

theorem conductorGenus_range {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductorCommGroup hm
    Nat.card (conductorGenus hm).range = 2 := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  obtain ⟨I,_,hm4,hc⟩ := genus_witness hq
  let J : coprimeIdeals q := ⟨I,hc⟩
  let f := conductorGenus hm
  have hne : f (conductorMk q J) ≠ 1 := by
    intro he
    have hv := congrArg (fun u : (ZMod 4)ˣ ↦ (u : ZMod 4).val) he
    change (I.absNorm : ZMod 4).val = 1 at hv
    rw [ZMod.val_natCast,hm4] at hv
    contradiction
  have hh : Nontrivial f.range := ⟨⟨f.rangeRestrict (conductorMk q J),1,
    fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  have hu := Nat.card_le_card_of_injective (Subtype.val : f.range → (ZMod 4)ˣ) Subtype.val_injective
  have h₂ : Nat.card (ZMod 4)ˣ = 2 := by rw [Nat.card_eq_fintype_card]; decide
  have hl := Finite.one_lt_card (α := f.range)
  change Nat.card f.range = 2
  omega

end OMA

namespace OMA

theorem conductorMk_eq_one_iff {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) : conductorMk q I = 1 ↔ I ∈ conductorPrincipals q := by
  refine ⟨fun h ↦ ?_,conductorMk_principal I⟩
  have ho : ordinaryIdealClass q I = 1 := by
    change conductorToOrdinary q (conductorMk q I) = 1
    rw [h,map_one]
  obtain ⟨z,hz⟩ := conductor_generator hm I ho
  have hs := slope_conductor_congr hm (J := 1) (w := 1) hz (by simp) h
  refine ⟨z,(residueSlope_zero_iff z (generator_re_ne_zero I hz)).mp ?_,hz⟩
  simpa [residueSlope] using hs

theorem represented_of_conductorMk_eq_one {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) (hI : conductorMk q I = 1)
    {n : ℕ} (hn : 1 < n) (hS : n ∈ squarefreeSupport (splitPrimes q)) (hN : I.val.absNorm = n) :
    n ∈ representedSplits q := by
  obtain ⟨z,hq,hz⟩ := (conductorMk_eq_one_iff hm I).mp hI
  have hr := generator_re_ne_zero I hz
  have hc : ¬ q ∣ n := by
    rw [← hN]
    exact (Fact.out : q.Prime).coprime_iff_not_dvd.mp
      (Nat.coprime_mul_iff_right.mp I.property).2.symm
  rw [hz, orderMap_absNorm] at hN
  refine ⟨hS,by omega,norm_squarefull_of_slope_zero hn hS.1 hc z hr ?_
    ((residueSlope_zero_iff z hr).2 hq)⟩
  rw [← hN,Int.natCast_natAbs,abs_of_nonneg]
  rw [imaginary_norm]
  positivity

theorem conductor_square_criterion {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ _hm : (q : ZMod 4) = 1,
    Nat.card (powMonoidHom (α := ClassGroup (Order q)) 2).ker ≤ 2 →
    ∀ I : coprimeIdeals q, (∃ g : ConductorClass q, g ^ 2 = conductorMk q I) ↔
      I.val.absNorm % 4 = 1 := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm hcard I
  let : Fact ((q : ZMod 4) = 1) := ⟨hm⟩
  let := conductorCommGroup hm
  let := conductor_finite (q := q)
  have hodd : Odd q := hq.1.odd_of_ne_two (by
    rintro rfl
    exact (by decide : (2 : ZMod 8) ≠ 5) hq.2)
  have hk := square_ker_card_le_of_odd_ker (conductorToOrdinary q)
    (hodd.of_dvd_nat (conductor_kernel_card_dvd (q := q)))
  have H := square_range_eq_genus_kernel (conductorGenus hm) (conductorGenus_range hq hm)
    (hk.trans hcard)
  change conductorMk q I ∈ (powMonoidHom (α := ConductorClass q) 2).range ↔ _
  rw [H, MonoidHom.mem_ker, Units.ext_iff]
  change (I.val.absNorm : ZMod 4) = 1 ↔ _
  rw [← (ZMod.val_injective (n := 4)).eq_iff, ZMod.val_natCast]
  rfl

end OMA

namespace OMA

noncomputable def orderConjugation {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Order q ≃+* Order q :=
  (orderEquiv q hm).symm.trans (starRingAut.trans (orderEquiv q hm))

noncomputable def conjugateIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Ideal (Order q) →+* Ideal (Order q) :=
  Ideal.mapHom (orderConjugation hm).toRingHom

theorem conjugate_span {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) (z : Order q) :
    conjugateIdeal hm (Ideal.span {z}) = Ideal.span {orderConjugation hm z} := by
  change Ideal.map _ _ = _
  rw [Ideal.map_span, Set.image_singleton]
  rfl

theorem conjugate_rootIdeal {q p : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (t : ZMod p) (ht : t*t = -(q : ZMod p)) :
    conjugateIdeal hm (rootIdeal hm t ht) = rootIdeal hm (-t) (by simpa using ht) := by
  let e := orderEquiv q hm
  have H (z : Zsqrtd (-(q : ℤ))) :
      e (star z) ∈ rootIdeal hm (-t) (by simpa using ht) ↔ e z ∈ rootIdeal hm t ht := by
    change Zsqrtd.lift _ (e.symm (e (star z))) = 0 ↔ Zsqrtd.lift _ (e.symm (e z)) = 0
    rw [e.symm_apply_apply, e.symm_apply_apply]
    change ((star z).re : ZMod p) + (star z).im * (-t) = 0 ↔ (z.re : ZMod p) + z.im * t = 0
    simp
  ext x
  change x ∈ Ideal.map _ _ ↔ _
  rw [Ideal.mem_map_iff_of_surjective (orderConjugation hm).toRingHom (orderConjugation hm).surjective]
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,rfl⟩ := e.surjective x
    change e (star (e.symm (e z))) ∈ _
    rw [e.symm_apply_apply]
    exact (H z).2 hx
  · intro hx
    obtain ⟨z,rfl⟩ := e.surjective x
    refine ⟨e (star z),(H (star z)).1 (by simpa using hx),?_⟩
    change e (star (e.symm (e (star z)))) = e z
    rw [e.symm_apply_apply,star_star]

private theorem rootIdeal_is_prime_element {q p : ℕ} [Fact q.Prime] [hp : Fact p.Prime]
    (hm : (q : ZMod 4) = 1) (t : ZMod p) (ht : t*t = -(q : ZMod p)) :
    Prime (rootIdeal hm t ht) := by
  apply (Ideal.prime_iff_isPrime _).2 (rootIdeal_prime hm t ht)
  intro he
  have h := rootIdeal_norm hm t ht
  rw [he, Ideal.absNorm_bot] at h
  exact hp.out.ne_zero h.symm

theorem primeIdeal_cases {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (P : Ideal (Order q)) (hP : Prime P) :
    (∃ p : ℕ, p.Prime ∧ P = Ideal.span {(p : Order q)}) ∨
    ∃ (p : ℕ) (_ : p.Prime) (t : ZMod p) (ht : t*t = -(q : ZMod p)), P = rootIdeal hm t ht := by
  have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
  obtain ⟨p,_,_,hp,hprime,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
  let : Fact p.Prime := ⟨hprime⟩
  have hd : P ∣ Ideal.span {(p : Order q)} :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hp)
  by_cases hs : IsSquare (-(q : ZMod p))
  · obtain ⟨t,ht⟩ := hs
    rw [← rootIdeal_product hm t ht.symm] at hd
    rcases hP.dvd_mul.mp hd with h | h
    · exact Or.inr ⟨p,hprime,t,ht.symm,associated_iff_eq.mp
        (hP.associated_of_dvd (rootIdeal_is_prime_element ..) h)⟩
    · exact Or.inr ⟨p,hprime,-t,by simpa using ht.symm,associated_iff_eq.mp
        (hP.associated_of_dvd (rootIdeal_is_prime_element ..) h)⟩
  · have hne : Ideal.span {(p : Order q)} ≠ 0 := by
      exact fun h ↦ hprime.ne_zero (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
    exact Or.inl ⟨p,hprime,associated_iff_eq.mp
      (hP.associated_of_dvd ((Ideal.prime_iff_isPrime hne).2 (inert_prime hm hs)) hd)⟩

theorem mul_conjugateIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : Ideal (Order q)) : I * conjugateIdeal hm I = Ideal.span {(I.absNorm : Order q)} := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp
  | h₂ I hu =>
    obtain rfl : I = ⊤ := by simpa using hu
    simp [← Ideal.one_eq_top]
  | h₃ I P _ hP ih =>
    have hp : P * conjugateIdeal hm P = Ideal.span {(P.absNorm : Order q)} := by
      rcases primeIdeal_cases hm P hP with ⟨p,_,rfl⟩ | ⟨p,hp,t,ht,rfl⟩
      · have h := orderMap_absNorm (q := q) (p : Zsqrtd (-(q : ℤ)))
        simp only [map_natCast] at h
        have hn : (p : Zsqrtd (-(q : ℤ))).norm.natAbs = p*p := by
          simp [imaginary_norm,pow_two,Int.natAbs_mul]
        rw [conjugate_span,map_natCast,Ideal.span_singleton_mul_span_singleton,h,hn,Nat.cast_mul]
      · let : Fact p.Prime := ⟨hp⟩
        rw [conjugate_rootIdeal,rootIdeal_product,rootIdeal_norm]
    rw [map_mul,map_mul,Nat.cast_mul,← Ideal.span_singleton_mul_span_singleton,← hp,← ih]
    ac_rfl

end OMA

namespace OMA

open scoped nonZeroDivisors

private lemma orderConjugation_twice {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (a : Order q) : orderConjugation hm (orderConjugation hm a) = a := by
  let e := orderEquiv q hm
  change e (star (e.symm (e (star (e.symm a))))) = a
  rw [e.symm_apply_apply, star_star, e.apply_symm_apply]

private lemma norm_mul_orderConjugation {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (a : Order q) : a * orderConjugation hm a =
      ((Ideal.span {a} : Ideal (Order q)).absNorm : Order q) := by
  let e := orderEquiv q hm
  obtain ⟨z,rfl⟩ := e.surjective a
  change e z * e (star (e.symm (e z))) = _
  rw [e.symm_apply_apply, ← map_mul, ← Zsqrtd.norm_eq_mul_conj, map_intCast]
  have hnon : 0 ≤ z.norm := by rw [imaginary_norm]; positivity
  change _ = ((Ideal.span {orderMapIntegers q z}).absNorm : Order q)
  rw [orderMap_absNorm]
  simpa only [Int.cast_natCast] using congrArg (fun i : ℤ ↦ (i : Order q))
    (show z.norm = (z.norm.natAbs : ℤ) by rw [Int.natCast_natAbs,abs_of_nonneg hnon])

theorem invariant_rep_of_square_one {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : (Ideal (Order q))⁰) (hi : ClassGroup.mk0 I ^ 2 = 1) :
    ∃ J : (Ideal (Order q))⁰, ClassGroup.mk0 J = ClassGroup.mk0 I ∧
      conjugateIdeal hm J.val = J.val := by
  rw [← map_pow] at hi
  obtain ⟨a,ha⟩ := (ClassGroup.mk0_eq_one_iff _).mp hi
  change I.val ^ 2 = Ideal.span {a} at ha
  let n : Order q := I.val.absNorm
  let C := orderConjugation hm
  let B := conjugateIdeal hm I.val
  have hI : I.val ≠ 0 := nonZeroDivisors.coe_ne_zero I
  have ha₀ : a ≠ 0 := by
    intro he
    apply pow_ne_zero 2 hI
    simpa [he] using ha
  have hnorm : a * C a = n^2 := by
    rw [norm_mul_orderConjugation, ← ha, map_pow, Nat.cast_pow]
  have hprod : I.val * B = Ideal.span {n} := mul_conjugateIdeal hm I.val
  have heq : Ideal.span {a} * B = Ideal.span {n} * I.val := by
    rw [← ha, ← hprod, pow_two]
    ac_rfl
  by_cases hx : n + C a = 0
  · have ha' : a = -n := by
      have H := congrArg C hx
      rw [map_add,map_zero, orderConjugation_twice] at H
      have hc : C n = n := map_natCast C _
      rw [hc] at H
      exact eq_neg_of_add_eq_zero_right H
    refine ⟨I,rfl,?_⟩
    have he : Ideal.span {a} = Ideal.span {n} := by rw [ha']; simp
    rw [← he] at heq
    exact (Ideal.span_singleton_mul_right_inj ha₀).mp heq
  · let d := n + C a
    let D : (Ideal (Order q))⁰ := ⟨Ideal.span {d},
      mem_nonZeroDivisors_of_ne_zero (fun h ↦ hx (Ideal.span_singleton_eq_bot.mp h))⟩
    refine ⟨D * I,?_,?_⟩
    · have hd : ClassGroup.mk0 D = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨d,rfl⟩
      rw [map_mul,hd,one_mul]
    · change conjugateIdeal hm (Ideal.span {d} * I.val) = Ideal.span {d} * I.val
      rw [map_mul,conjugate_span]
      change Ideal.span {C d} * B = Ideal.span {d} * I.val
      apply (Ideal.span_singleton_mul_right_inj ha₀).mp
      have hc : C d = n+a := by
        change C (n+C a) = _
        rw [map_add,orderConjugation_twice, show C n = n from map_natCast C _]
      have he : (C d)*n = a*d := by
        rw [hc]
        dsimp only [d]
        linear_combination -hnorm
      calc
        _ = Ideal.span {C d} * (Ideal.span {a} * B) := by ac_rfl
        _ = (Ideal.span {C d} * Ideal.span {n}) * I.val := by rw [heq]; ac_rfl
        _ = _ := by rw [Ideal.span_singleton_mul_span_singleton,he,
                        ← Ideal.span_singleton_mul_span_singleton,mul_assoc]

end OMA

namespace OMA

private lemma root_at_two {q : ℕ} (hm : (q : ZMod 4) = 1) :
    (1 : ZMod 2)*1 = -(q : ZMod 2) := by
  have h : (q : ZMod 2) = 1 := by
    simpa using congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hm
  rw [h]
  decide

noncomputable def primeAboveTwo {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Ideal (Order q) := rootIdeal hm 1 (root_at_two hm)

theorem primeAboveTwo_sq {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    primeAboveTwo hm ^ 2 = Ideal.span {(2 : Order q)} := by
  simpa only [primeAboveTwo, Nat.cast_ofNat, pow_two, show -(1 : ZMod 2) = 1 from rfl] using
    rootIdeal_product hm 1 (root_at_two hm)

private lemma invariant_divisor {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {J : Ideal (Order q)} (hJ : conjugateIdeal hm J = J)
    {P : Ideal (Order q)} (hP : Prime P) (hd : P ∣ J) :
    ∃ D : Ideal (Order q), D ∣ J ∧ 1 < D.absNorm ∧ conjugateIdeal hm D = D ∧
      (D.IsPrincipal ∨ D = primeAboveTwo hm) := by
  have rational (p : ℕ) (hp : p.Prime) (hd : Ideal.span {(p : Order q)} ∣ J) :
      ∃ D : Ideal (Order q), D ∣ J ∧ 1 < D.absNorm ∧ conjugateIdeal hm D = D ∧
        (D.IsPrincipal ∨ D = primeAboveTwo hm) := by
    refine ⟨_,hd,?_,by rw [conjugate_span,map_natCast],Or.inl ⟨p,rfl⟩⟩
    have h := orderMap_absNorm (q := q) (p : Zsqrtd (-(q : ℤ)))
    rw [map_natCast] at h
    rw [h]
    simpa [imaginary_norm,pow_two,Int.natAbs_mul] using
      (one_lt_mul_of_lt_of_le hp.one_lt hp.one_lt.le)
  rcases primeIdeal_cases hm P hP with ⟨p,hp,rfl⟩ | ⟨p,hp,t,ht,rfl⟩
  · exact rational p hp hd
  · let : Fact p.Prime := ⟨hp⟩
    by_cases he : -t = t
    · refine ⟨_,hd,by rw [rootIdeal_norm]; exact hp.one_lt,?_,?_⟩
      · simp only [conjugate_rootIdeal, he]
      · by_cases htwo : p = 2
        · subst p
          have ht' : t = 1 := by
            have hu := root_at_two hm
            rw [← hu] at ht
            fin_cases t <;> first | rfl | contradiction
          subst t
          exact Or.inr rfl
        · have h₂ : (2 : ZMod p) ≠ 0 := by
            intro h
            have hdiv := (ZMod.natCast_eq_zero_iff (2 : ℕ) p).mp (by exact_mod_cast h)
            exact htwo ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdiv)
          have hh : (2 : ZMod p)*t = 0 := by linear_combination -he
          obtain rfl : t = 0 := (mul_eq_zero.mp hh).resolve_left h₂
          have hq : (q : ZMod p) = 0 := by simpa using ht.symm
          obtain rfl : p = q := (Nat.prime_dvd_prime_iff_eq hp (Fact.out : q.Prime)).mp
            ((ZMod.natCast_eq_zero_iff ..).mp hq)
          exact Or.inl ⟨_,ramified_q_principal hm⟩
    · have hd' := map_dvd (conjugateIdeal hm) hd
      rw [hJ,conjugate_rootIdeal] at hd'
      apply rational p hp
      rw [← rootIdeal_product hm t ht]
      apply IsRelPrime.mul_dvd _ hd hd'
      apply hP.irreducible.isRelPrime_iff_not_dvd.mpr
      intro hh
      exact different_rootIdeals hm ht (by simpa using ht) he (associated_iff_eq.mp
        (hP.associated_of_dvd (rootIdeal_is_prime_element ..) hh))

theorem invariant_ideal_factor {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (J : Ideal (Order q)) (hj : J ≠ 0) (hJ : conjugateIdeal hm J = J) :
    ∃ (k : ℕ) (a : Order q), J = primeAboveTwo hm ^ k * Ideal.span {a} := by
  induction hn : J.absNorm using Nat.strong_induction_on generalizing J with
  | h n ih =>
    by_cases hu : IsUnit J
    · obtain rfl : J = ⊤ := by simpa using hu
      exact ⟨0,1,by simp⟩
    obtain ⟨P,hP,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor hu hj
    obtain ⟨D,⟨L,rfl⟩,hN,hd,hcase⟩ := invariant_divisor hm hJ
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP) hdiv
    have hD := left_ne_zero_of_mul hj
    have hL := right_ne_zero_of_mul hj
    rw [map_mul,hd] at hJ
    have hLn : 0 < L.absNorm := Nat.pos_of_ne_zero (fun he ↦ hL (Ideal.absNorm_eq_zero_iff.mp he))
    rw [map_mul] at hn
    have hlt : L.absNorm < n := by nlinarith
    obtain ⟨k,a,ha⟩ := ih L.absNorm hlt L hL (mul_left_cancel₀ hD hJ) rfl
    rw [ha]
    rcases hcase with ⟨b,hb⟩ | rfl
    · change D = Ideal.span {b} at hb
      exact ⟨k,b*a,by rw [hb,← Ideal.span_singleton_mul_span_singleton]; ac_rfl⟩
    · exact ⟨k+1,a,by rw [pow_succ']; ac_rfl⟩

end OMA

namespace OMA

open scoped nonZeroDivisors

theorem ordinary_two_torsion_bound {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Nat.card (powMonoidHom (α := ClassGroup (Order q)) 2).ker ≤ 2 := by
  classical
  let D : (Ideal (Order q))⁰ := ⟨primeAboveTwo hm,Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mp
    (by rw [primeAboveTwo,rootIdeal_norm]; decide)⟩
  let d := ClassGroup.mk0 D
  have hd : d^2 = 1 := by
    change ClassGroup.mk0 D ^ 2 = 1
    rw [← map_pow]
    exact (ClassGroup.mk0_eq_one_iff _).mpr ⟨2,primeAboveTwo_sq hm⟩
  let S : Finset (ClassGroup (Order q)) := {1,d}
  have hmem (x : (powMonoidHom (α := ClassGroup (Order q)) 2).ker) : x.val ∈ S := by
    obtain ⟨I,hI⟩ := ClassGroup.mk0_surjective x.val
    have hx : ClassGroup.mk0 I ^ 2 = 1 := hI ▸ x.property
    obtain ⟨J,hJ,hfix⟩ := invariant_rep_of_square_one hm I hx
    obtain ⟨k,a,ha⟩ := invariant_ideal_factor hm J.val (nonZeroDivisors.coe_ne_zero J) hfix
    have hne : Ideal.span {a} ≠ (0 : Ideal (Order q)) :=
      right_ne_zero_of_mul (ha ▸ nonZeroDivisors.coe_ne_zero J)
    let A : (Ideal (Order q))⁰ := ⟨_,mem_nonZeroDivisors_of_ne_zero hne⟩
    have he : J = D ^ k * A := Subtype.ext ha
    have hp : ClassGroup.mk0 A = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨a,rfl⟩
    rw [← hI,← hJ, he,map_mul,map_pow,hp,mul_one]
    change d ^ k ∈ S
    rcases Nat.even_or_odd k with ⟨m,hm'⟩ | ⟨m,hm'⟩
    · rw [show k = 2*m by omega,pow_mul,hd,one_pow]; simp [S]
    · rw [hm',pow_succ,pow_mul,hd,one_pow,one_mul]; simp [S]
  let f (x : (powMonoidHom (α := ClassGroup (Order q)) 2).ker) : S := ⟨x.val,hmem x⟩
  have hu := Nat.card_le_card_of_injective f (fun x y he ↦ Subtype.ext (congrArg (fun v : S ↦ v.val) he))
  have hs : S.card ≤ 2 := le_trans (Finset.card_insert_le ..) (by simp)
  exact hu.trans (by simpa only [Nat.card_eq_fintype_card,Fintype.card_coe] using hs)

end OMA

namespace OMA

open scoped nonZeroDivisors

private lemma ordinaryRange_two {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductorCommGroup hm
    ∀ D : (Ideal (Order q))⁰, D.val = primeAboveTwo hm →
      ClassGroup.mk0 D ∈ (conductorToOrdinary q).range := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  intro D hD
  let z : Zsqrtd (-(q : ℤ)) := ⟨1,1⟩
  let e := orderEquiv q hm
  have hd : D.val ∣ Ideal.span {e z} := by
    rw [hD,Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    change Zsqrtd.lift _ (e.symm (e z)) = 0
    rw [e.symm_apply_apply]
    change ((1 : ℤ) : ZMod 2) + 1 * 1 = 0
    decide
  obtain ⟨J,hJ⟩ := hd
  have hN := congrArg Ideal.absNorm hJ
  change (Ideal.span {orderMapIntegers q z}).absNorm = _ at hN
  rw [orderMap_absNorm,imaginary_norm,hD, map_mul,primeAboveTwo,rootIdeal_norm] at hN
  have hz : z.re^2 + (q : ℤ)*z.im^2 = ((q+1 : ℕ) : ℤ) := by simp [z,add_comm]
  rw [hz,Int.natAbs_natCast] at hN
  have hnorm : J.absNorm = (q+1)/2 := by omega
  let B : coprimeIdeals q := ⟨J,show J.absNorm.Coprime (2*q) by rw [hnorm]; exact (witness_norm_residue hq).2⟩
  let J' : (Ideal (Order q))⁰ := ⟨J,mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero B)⟩
  have hp : ClassGroup.mk0 (D*J') = 1 := (ClassGroup.mk0_eq_one_iff _).mpr ⟨e z,hJ.symm⟩
  rw [map_mul] at hp
  rw [eq_inv_of_mul_eq_one_left hp]
  exact (conductorToOrdinary q).range.inv_mem ⟨conductorMk q B,rfl⟩

theorem conductorToOrdinary_surjective {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    Function.Surjective (conductorToOrdinary q) := by
  let : Fact q.Prime := ⟨hq.1⟩
  have hq8 : q%8 = 5 := by
    simpa only [ZMod.val_natCast, show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  have hm : (q : ZMod 4) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    change q%4 = 1
    omega
  let := conductorCommGroup hm
  let R := (conductorToOrdinary q).range
  have hp (P : Ideal (Order q)) (hP : Prime P) :
      ClassGroup.mk0 ⟨P,mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩ ∈ R := by
    rcases primeIdeal_cases hm P hP with ⟨p,_,he⟩ | ⟨p,hp,t,ht,he⟩
    · rw [(ClassGroup.mk0_eq_one_iff _).mpr ⟨_,he⟩]
      exact R.one_mem
    · by_cases h2 : p = 2
      · subst p
        have hu := root_at_two hm
        rw [← hu] at ht
        have h1 : t = 1 := by fin_cases t <;> first | rfl | contradiction
        subst t
        exact ordinaryRange_two hq hm _ he
      by_cases heq : p = q
      · subst p
        have ht₀ : t = 0 := by simpa using ht
        subst t
        rw [(ClassGroup.mk0_eq_one_iff _).mpr ⟨_,he.trans (ramified_q_principal hm)⟩]
        exact R.one_mem
      have hc : P.absNorm.Coprime (2*q) := by
        rw [he,rootIdeal_norm,Nat.coprime_mul_iff_right]
        exact ⟨(Nat.coprime_primes hp Nat.prime_two).2 h2,(Nat.coprime_primes hp hq.1).2 heq⟩
      exact ⟨conductorMk q ⟨P,hc⟩,rfl⟩
  intro c
  obtain ⟨⟨I,hi⟩,rfl⟩ := ClassGroup.mk0_surjective c
  change ClassGroup.mk0 ⟨I,hi⟩ ∈ R
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (nonZeroDivisors.coe_ne_zero (⟨0,hi⟩ : (Ideal (Order q))⁰) rfl).elim
  | h₂ I hu =>
    rw [(ClassGroup.mk0_eq_one_iff _).mpr ⟨1,by simpa using hu⟩]
    exact R.one_mem
  | h₃ I P hI hP ih =>
    let I' : (Ideal (Order q))⁰ := ⟨I,mem_nonZeroDivisors_of_ne_zero hI⟩
    let P' : (Ideal (Order q))⁰ := ⟨P,mem_nonZeroDivisors_of_ne_zero hP.ne_zero⟩
    change ClassGroup.mk0 (P' * I') ∈ R
    rw [map_mul]
    exact R.mul_mem (hp P hP) (ih I'.property)

end OMA

namespace OMA

private lemma conjugateIdeal_norm {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) : (conjugateIdeal hm I.val).absNorm = I.val.absNorm := by
  let n := I.val.absNorm
  have hh := congrArg Ideal.absNorm (mul_conjugateIdeal hm I.val)
  have he := orderMap_absNorm (q := q) (n : Zsqrtd (-(q : ℤ)))
  rw [map_natCast] at he
  have hn : (n : Zsqrtd (-(q : ℤ))).norm.natAbs = n*n := by
    simp [imaginary_norm,pow_two,Int.natAbs_mul]
  rw [map_mul, he, hn] at hh
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero
    (fun h ↦ coprimeIdeal_ne_zero I (Ideal.absNorm_eq_zero_iff.mp h))) hh

noncomputable def conjugateCoprimeIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) : coprimeIdeals q :=
  ⟨conjugateIdeal hm I.val,show (conjugateIdeal hm I.val).absNorm.Coprime (2*q) by
    rw [conjugateIdeal_norm]; exact I.property⟩

theorem conjugateCoprimeIdeal_class {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (I : coprimeIdeals q) :
    letI := conductorCommGroup hm
    conductorMk q (conjugateCoprimeIdeal hm I) = (conductorMk q I)⁻¹ := by
  let := conductorCommGroup hm
  apply eq_inv_of_mul_eq_one_right
  rw [← map_mul]
  refine conductorMk_principal _ ⟨(I.val.absNorm : ℕ),dvd_zero _,?_⟩
  rw [map_natCast]
  exact mul_conjugateIdeal hm I.val

private lemma split_ideal_exists {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {p : ℕ} (hp : p ∈ splitPrimes q) : ∃ I : coprimeIdeals q, I.val.absNorm = p := by
  obtain ⟨hprime,h2,hq,hs⟩ := hp
  let : Fact p.Prime := ⟨hprime⟩
  have he : IsSquare (-(q : ZMod p)) := by
    by_contra hn
    have h : ¬ IsSquare ((-(q : ℤ) : ℤ) : ZMod p) := by simpa using hn
    have h' := (legendreSym.eq_neg_one_iff p).mpr h
    omega
  obtain ⟨t,ht⟩ := he
  have hc : p.Coprime (2*q) := Nat.coprime_mul_iff_right.mpr
    ⟨(Nat.coprime_primes hprime Nat.prime_two).2 h2,
    (Nat.coprime_primes hprime (Fact.out : q.Prime)).2 hq⟩
  exact ⟨⟨rootIdeal hm t ht.symm,show (rootIdeal hm t ht.symm).absNorm.Coprime (2*q) by
    rwa [rootIdeal_norm]⟩,rootIdeal_norm ..⟩

noncomputable def splitIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) (p : ℕ) :
    coprimeIdeals q := by
  classical
  exact if hp : p ∈ splitPrimes q then (split_ideal_exists hm hp).choose else 1

theorem splitIdeal_norm {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {p : ℕ} (hp : p ∈ splitPrimes q) : (splitIdeal hm p).val.absNorm = p := by
  simpa only [splitIdeal,dif_pos hp] using (split_ideal_exists hm hp).choose_spec

theorem represented_of_many_classes {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (n : ℕ), 1 < n → n ∈ squarefreeSupport (splitPrimes q) →
    n % 4 = 1 →
    (letI := conductorCommGroup hm
     ∀ b : ConductorClass q, ∃ E ⊆ n.primeFactors, Nat.card (ConductorClass q) ≤ E.card ∧
      ∀ p ∈ E, conductorMk q (splitIdeal hm p) = b ∨ conductorMk q (splitIdeal hm p) = b⁻¹) →
    n ∈ representedSplits q := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm n hn hs hm4
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  intro hE
  let I := splitIdeal hm
  let g (p : ℕ) := conductorMk q (I p)
  have hp (p : ℕ) (h : p ∈ n.primeFactors) : (I p).val.absNorm = p :=
    splitIdeal_norm hm (hs.2 p (Nat.mem_primeFactors.mp h).1 (Nat.mem_primeFactors.mp h).2.1)
  have hprod (F : ℕ → coprimeIdeals q)
      (hf : ∀ p ∈ n.primeFactors, (F p).val.absNorm = p) :
      (∏ p ∈ n.primeFactors, F p).val.absNorm = n := by
    rw [Submonoid.coe_finsetProd,map_prod,Finset.prod_congr rfl hf,Nat.prod_primeFactors_of_squarefree hs.1]
  obtain ⟨b,hb⟩ := (conductor_square_criterion hq hm (ordinary_two_torsion_bound hm)
    (∏ p ∈ n.primeFactors, I p)).2 (by rwa [hprod _ hp])
  rw [map_prod] at hb
  obtain ⟨E,he,hcard,heb⟩ := hE b
  obtain ⟨f,hf,h1⟩ := choose_conjugates n.primeFactors E g b hb.symm he hcard heb
  let F (p : ℕ) := if f p = g p then I p else conjugateCoprimeIdeal hm (I p)
  have hclass (p : ℕ) : conductorMk q (F p) = f p := by
    dsimp only [F]
    split_ifs with h
    · exact h.symm
    · exact (conjugateCoprimeIdeal_class hm (I p)).trans ((hf p).resolve_left h).symm
  apply represented_of_conductorMk_eq_one hm (∏ p ∈ n.primeFactors, F p) _ hn hs
  · apply hprod
    intro p hp'
    dsimp only [F]
    split_ifs
    · exact hp p hp'
    · exact (conjugateIdeal_norm hm (I p)).trans (hp p hp')
  · simpa only [map_prod,hclass] using h1

end OMA

namespace OMA

private lemma finite_squarefree_mass (P : Finset ℕ) (hp : ∀ p ∈ P, p.Prime) (T : Set ℕ)
    {s : ℝ} (hs : 1 < s) :
    ∑ F ∈ P.powerset, termOn T s (∏ p ∈ F,p) ≤ mass T s := by
  classical
  let f (F : Finset ℕ) := ∏ p ∈ F,p
  have hinj : Set.InjOn f (↑P.powerset) := by
    intro A ha B hb he
    have h₁ := Nat.primeFactors_prod (fun p h ↦ hp p (Finset.mem_powerset.mp ha h))
    have h₂ := Nat.primeFactors_prod (fun p h ↦ hp p (Finset.mem_powerset.mp hb h))
    exact h₁.symm.trans ((congrArg Nat.primeFactors he).trans h₂)
  change ∑ F ∈ P.powerset, termOn T s (f F) ≤ _
  rw [← Finset.sum_image hinj]
  exact (termOn_summable T hs).sum_le_tsum _ fun n _ ↦ termOn_nonneg _ _ _

private lemma prod_split_mem {q : ℕ} {F : Finset ℕ} (hF : ∀ p ∈ F,p ∈ splitPrimes q) :
    (∏ p ∈ F,p) ∈ squarefreeSupport (splitPrimes q) := by
  have hp (p) (h : p ∈ F) := (hF p h).choose
  have hsq : Squarefree (∏ p ∈ F,p) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp' r hr' hne ↦ ?_)
      (fun p h ↦ (hp p h).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp p hp') (hp r hr')).2 hne)
  refine ⟨hsq,fun p hprime hd ↦ hF _ ?_⟩
  rw [← Nat.primeFactors_prod hp]
  exact Nat.mem_primeFactors.mpr ⟨hprime,hd,hsq.ne_zero⟩

/-- Finite squarefree products with too few primes from one class account for all
losses from the positive-sign sum. -/
theorem finite_represented_estimate {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductorCommGroup hm
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ (P : Finset ℕ) (E : ConductorClass q → Finset ℕ) (s : ℝ), 1 < s →
    (∀ p ∈ P,p ∈ splitPrimes q) →
    (∀ b, E b ⊆ P) →
    (∀ b, ∀ p ∈ E b, conductorMk q (splitIdeal hm p) = b ∨ conductorMk q (splitIdeal hm p) = b⁻¹) →
    (∏ p ∈ P,(1 + (p : ℝ)^(-s))) / 2 ≤ mass (representedSplits q) s +
      ∑ b : ConductorClass q, 2 ^ Nat.card (ConductorClass q) *
        ((∏ p ∈ P,(1 + (p : ℝ)^(-s))) * Real.exp (-(∑ p ∈ E b,(p : ℝ)^(-s)) / 4)) := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro P E s hs hP hE hclass
  let w (p : ℕ) := (p : ℝ)^(-s)
  let σ (p : ℕ) : ℝ := (ZMod.χ₄ (p : ZMod 4) : ℤ)
  let h := Nat.card (ConductorClass q)
  let bad (b : ConductorClass q) (F : Finset ℕ) := (F ∩ E b).card ≤ h
  have hn (p : ℕ) : 0 ≤ w p := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hw (p) (hp : p ∈ P) : w p ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
    (by exact_mod_cast (hP p hp).choose.one_lt.le) (by linarith)
  have hsign (p) (hp : p ∈ P) : σ p = 1 ∨ σ p = -1 := by
    obtain ⟨hprime,h2,_,_⟩ := hP p hp
    have ho := Nat.odd_iff.mp (hprime.odd_of_ne_two h2)
    dsimp only [σ]
    rw [ZMod.χ₄_nat_eq_if_mod_four,if_neg (by omega)]
    split <;> norm_num
  have weight (F : Finset ℕ) : (∏ p ∈ F,w p) = ((∏ p ∈ F,p : ℕ) : ℝ)^(-s) := by
    rw [Nat.cast_prod,← Real.finsetProd_rpow F _ (fun _ _ ↦ Nat.cast_nonneg _)]
  have cover (F : Finset ℕ) (hF : F ⊆ P) (hsig : ∏ p ∈ F, σ p = 1) :
      (∏ p ∈ F,p) ∈ representedSplits q ∨ ∃ b, bad b F := by
    by_contra! hh
    have hpf : ∀ p ∈ F,p.Prime := fun p hp ↦ (hP p (hF hp)).choose
    have he := Nat.primeFactors_prod hpf
    have hmem := prod_split_mem (fun p hp ↦ hP p (hF hp))
    apply hh.1
    apply represented_of_many_classes hq hm _ _ hmem
    · have hχ : ZMod.χ₄ ((∏ p ∈ F,p : ℕ) : ZMod 4) = 1 := by
        rw [Nat.cast_prod,map_prod]
        dsimp only [σ] at hsig
        exact_mod_cast hsig
      rw [ZMod.χ₄_nat_eq_if_mod_four] at hχ
      split_ifs at hχ <;> omega
    · intro b
      exact ⟨F ∩ E b,by rw [he]; exact Finset.inter_subset_left,
        (lt_of_not_ge (hh.2 b)).le,fun p hp ↦ hclass b p (Finset.mem_inter.mp hp).2⟩
    · have hpos : 0 < ∏ p ∈ F,p := Finset.prod_pos fun p hp ↦ (hpf p hp).pos
      by_contra! hsmall
      rw [show (∏ p ∈ F,p) = 1 by omega, Nat.primeFactors_one] at he
      have hz := hh.2 1
      simp [bad,← he] at hz
  have point (F : Finset ℕ) (hF : F ∈ P.powerset) :
      (if ∏ p ∈ F, σ p = 1 then ∏ p ∈ F,w p else 0) ≤ termOn (representedSplits q) s (∏ p ∈ F,p) +
        ∑ b : ConductorClass q, if bad b F then ∏ p ∈ F,w p else 0 := by
    have hnn (b : ConductorClass q) : 0 ≤ if bad b F then ∏ p ∈ F,w p else 0 := by
      split
      · exact Finset.prod_nonneg fun p _ ↦ hn p
      · exact le_rfl
    split_ifs with hχ
    · rcases cover F (Finset.mem_powerset.mp hF) hχ with hrep | ⟨b,hb⟩
      · rw [termOn,Set.indicator_of_mem hrep,← weight]
        exact le_add_of_nonneg_right (Finset.sum_nonneg (fun b _ ↦ hnn b))
      · have hle := Finset.single_le_sum (f := fun b ↦ if bad b F then ∏ p ∈ F,w p else 0)
          (fun b _ ↦ hnn b) (Finset.mem_univ b)
        rw [if_pos hb] at hle
        exact le_add_of_nonneg_of_le (termOn_nonneg _ _ _) hle
    · exact add_nonneg (termOn_nonneg _ _ _) (Finset.sum_nonneg fun b _ ↦ hnn b)
  have first := positive_sign_weight P w σ hw (fun p _ ↦ hn p) hsign
  rw [Finset.sum_filter] at first
  apply first.trans ((Finset.sum_le_sum point).trans _)
  rw [Finset.sum_add_distrib,Finset.sum_comm (s := P.powerset)]
  apply add_le_add (finite_squarefree_mass P (fun p hp ↦ (hP p hp).choose) _ hs)
  apply Finset.sum_le_sum
  intro b _
  have H := few_marked_bound P (E b) w hn (fun p hp ↦ hw p (hE b hp)) h
  simpa only [Finset.sum_filter,Finset.inter_eq_right.mpr (hE b)] using H

end OMA

namespace OMA

/-- Large finite sums of reciprocal split primes, with either choice of conjugate at a prime. -/
def classReciprocalsUnbounded {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) : Prop :=
  letI := conductorCommGroup hm
  ∀ b : ConductorClass q, ∀ B : ℝ, ∃ E : Finset ℕ,
    (∀ p ∈ E, p ∈ splitPrimes q ∧
      (conductorMk q (splitIdeal hm p) = b ∨ conductorMk q (splitIdeal hm p) = b⁻¹)) ∧
    B < ∑ p ∈ E, (p : ℝ)⁻¹

theorem eventual_represented_fraction {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1, classReciprocalsUnbounded hm →
    ∀ᶠ s in 𝓝[>] (1 : ℝ), (2/5 : ℝ) * mass (squarefreeSupport (splitPrimes q)) s ≤
      mass (representedSplits q) s := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm hdiv
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  let h := Nat.card (ConductorClass q)
  let C : ℝ := 10 * h * 2^h
  have hpos : 0 < (h : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hc : 0 < C := by dsimp only [C]; positivity
  let B := 4 * Real.log C
  choose E hE hsum using (fun b ↦ hdiv b B)
  have hcont (b : ConductorClass q) :
      ∀ᶠ s in 𝓝[>] (1 : ℝ), B < ∑ p ∈ E b,(p : ℝ)^(-s) := by
    have H : ContinuousAt (fun s : ℝ ↦ ∑ p ∈ E b,(p : ℝ)^(-s)) 1 :=
      (continuous_finsetSum (E b) fun (p : ℕ) hp ↦ (Real.continuous_const_rpow
        (by exact_mod_cast (hE b p hp).1.choose.ne_zero : (p : ℝ) ≠ 0)).comp continuous_neg).continuousAt
    exact H.continuousWithinAt.eventually_const_lt (by simpa only [Real.rpow_neg_one] using hsum b)
  filter_upwards [eventually_all.mpr hcont,self_mem_nhdsWithin] with s hs hs1
  let pilot : Finset Nat.Primes := (Finset.univ.biUnion E).subtype Nat.Prime |>.map
    ⟨fun p ↦ ⟨p.val,p.property⟩,fun _ _ he ↦ Subtype.ext (congrArg Subtype.val he)⟩
  have hevent : ∀ᶠ U : Finset Nat.Primes in atTop,
      (2/5 : ℝ) * (∏ p ∈ U, (1 + termOn (splitPrimes q) s p)) ≤ mass (representedSplits q) s := by
    filter_upwards [eventually_ge_atTop pilot] with U hU
    let P := (U.image (fun p : Nat.Primes ↦ p.val)).filter (· ∈ splitPrimes q)
    have hP (p) (hp : p ∈ P) := (Finset.mem_filter.mp hp).2
    have hEP (b) : E b ⊆ P := by
      intro p hp
      have hh := (hE b p hp).1
      let p' : Nat.Primes := ⟨p,hh.choose⟩
      have hp' : p' ∈ pilot := by
        simp only [pilot,Finset.mem_map,Finset.mem_subtype]
        exact ⟨p',Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,hp⟩,rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨p',hU hp',rfl⟩,hh⟩
    have he := finite_represented_estimate hq hm P E s hs1 hP hEP
      (fun b p hp ↦ (hE b p hp).2)
    let W := ∏ p ∈ P,(1 + (p : ℝ)^(-s))
    have hW : 0 ≤ W := Finset.prod_nonneg fun _ _ ↦ by positivity
    have hbd : ∑ b : ConductorClass q, 2^h * (W * Real.exp (-(∑ p ∈ E b,(p : ℝ)^(-s))/4)) ≤
        W / 10 := by
      calc
        _ ≤ ∑ _b : ConductorClass q, 2^h * (W * C⁻¹) := by
          gcongr with b
          rw [← Real.exp_log hc, ← Real.exp_neg]
          apply Real.exp_le_exp.mpr
          have hh := hs b
          dsimp only [B] at hh
          linarith
        _ = _ := by
          simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul]
          change (h : ℝ)*(2^h*(W*C⁻¹)) = W/10
          dsimp only [C]
          field_simp
    have hprod : ∏ p ∈ U,(1 + termOn (splitPrimes q) s p) = W := by
      dsimp only [W,P]
      rw [Finset.prod_filter, Finset.prod_image (f := fun p : ℕ ↦ if p ∈ splitPrimes q then 1 + (p : ℝ)^(-s) else 1) (show Set.InjOn (fun x : Nat.Primes ↦ x.val) _ from Subtype.val_injective.injOn)]
      apply Finset.prod_congr rfl
      intro p hp
      by_cases h : p.val ∈ splitPrimes q <;> simp [termOn,h]
    rw [hprod]
    change W/2 ≤ _ + _ at he
    linarith
  exact le_of_tendsto (tendsto_const_nhds.mul (support_euler_product (splitPrimes q) hs1)) hevent

end OMA

namespace OMA

theorem represented_lower_of_class_primes_and_euler_comparison
    (hclasses : ∀ q, ∀ hq : GoodPrime q, letI : Fact q.Prime := ⟨hq.1⟩
      ∀ hm : (q : ZMod 4) = 1, classReciprocalsUnbounded hm)
    (heuler : ∀ q, ∀ hq : GoodPrime q, letI : Fact q.Prime := ⟨hq.1⟩
      ∀ᶠ (s : ℝ) in 𝓝[>] (1 : ℝ), ‖NumberField.dedekindZeta (ImaginaryField q) s‖ ≤
        10 * mass (squarefreeSupport (splitPrimes q)) s ^ 2) :
    ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ)^(-(1 : ℝ)/4)/20 ≤ Real.sqrt (s-1)*mass (representedSplits q) s := by
  intro q hq
  let : Fact q.Prime := ⟨hq.1⟩
  have hq8 : q%8 = 5 := by
    simpa only [ZMod.val_natCast,show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  have hm : (q : ZMod 4) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    change q%4 = 1
    omega
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq.1.pos
  have hsq := Real.sqrt_pos.mpr hqpos
  have h₁ : 1 / (5 * Real.sqrt q) < NumberField.dedekindZeta_residue (ImaginaryField q) :=
    lt_of_lt_of_le (by apply one_div_lt_one_div_of_lt <;> linarith) (dedekind_residue_lower hm)
  have H := (NumberField.tendsto_sub_one_mul_dedekindZeta_nhdsGT (ImaginaryField q)).norm
  rw [Complex.norm_real,Real.norm_of_nonneg (NumberField.dedekindZeta_residue_pos _).le] at H
  have hpow : ((q : ℝ)^(-(1 : ℝ)/4))^2 = (Real.sqrt q)⁻¹ := by
    rw [← Real.rpow_mul_natCast hqpos.le, ← Real.rpow_neg_one,Real.sqrt_eq_rpow,
      ← Real.rpow_mul hqpos.le]
    norm_num
  filter_upwards [H.eventually_const_lt h₁,heuler q hq,
    eventual_represented_fraction hq hm (hclasses q hq hm),self_mem_nhdsWithin] with s hz he hr hs
  have hs' : 0 < s-1 := sub_pos.mpr hs
  have hnorm : ‖(s : ℂ)-1‖ = s-1 := by
    rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hs'.le]
  rw [norm_mul,hnorm] at hz
  let D := mass (squarefreeSupport (splitPrimes q)) s
  have hd : 0 ≤ D := tsum_nonneg (termOn_nonneg _ _)
  have hlow : (q : ℝ)^(-(1 : ℝ)/4)/8 ≤ Real.sqrt (s-1)*D := by
    have hbound := mul_le_mul_of_nonneg_left he hs'.le
    have ht : (Real.sqrt (s-1)*D)^2 = (s-1)*D^2 := by rw [mul_pow,Real.sq_sqrt hs'.le]
    have h₅ : 1 / (5 * Real.sqrt q) = (Real.sqrt q)⁻¹ / 5 := by ring
    rw [h₅] at hz
    have hlt : ((q : ℝ)^(-(1 : ℝ)/4)/8)^2 ≤ (Real.sqrt (s-1)*D)^2 := by
      rw [div_pow,hpow,ht]
      change (s-1)*‖NumberField.dedekindZeta (ImaginaryField q) s‖ ≤ (s-1)*(10*D^2) at hbound
      nlinarith [inv_pos.mpr hsq]
    exact (sq_le_sq₀ (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hd)).mp hlt
  have hh := mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg (s-1))
  change Real.sqrt (s-1)*((2/5)*D) ≤ _ at hh
  linarith

end OMA

namespace OMA

private lemma finite_euler_majorant {M κ : Type*} [CommMonoid M] [Fintype κ]
    (w : M →* ℝ) (g : κ → M) (F : Finset M)
    (hf : ∀ x ∈ F,x ∈ Submonoid.closure (Set.range g))
    (hn : ∀ i,0 ≤ w (g i)) (hlt : ∀ i,w (g i) < 1) :
    ∑ x ∈ F,w x ≤ ∏ i,(1-w (g i))⁻¹ := by
  classical
  choose a ha using fun x : F ↦ Submonoid.exists_of_mem_closure_range g x.val (hf x x.property)
  let t (i : κ) := F.attach.image (fun x ↦ a x i)
  let f (x : F) (i : κ) : t i := ⟨a x i,Finset.mem_image.mpr ⟨x,Finset.mem_attach _ _,rfl⟩⟩
  have hinj : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    rw [ha x,ha y]
    exact Finset.prod_congr rfl fun i _ ↦ congrArg (g i ^ ·) (congrArg Subtype.val (congrFun he i))
  let W (v : ∀ i, t i) := ∏ i, w (g i) ^ (v i).val
  have hW (v) : 0 ≤ W v := Finset.prod_nonneg fun i _ ↦ pow_nonneg (hn i) _
  have hsum : ∑ x ∈ F,w x = ∑ x : F, W (f x) := by
    rw [← Finset.sum_coe_sort]
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [W,f]
    conv_lhs => rw [ha x,map_prod]
    simp only [map_pow]
  rw [hsum,← Finset.sum_image hinj.injOn]
  calc
    _ ≤ ∑ v : ∀ i,t i, W v := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun v _ _ ↦ hW v
    _ = ∏ i, ∑ k : t i, w (g i) ^ k.val :=
      (Fintype.prod_sum (fun (i : κ) (k : t i) ↦ w (g i)^k.val)).symm
    _ ≤ _ := by
      refine Finset.prod_le_prod (fun i _ ↦ Finset.sum_nonneg fun _ _ ↦ pow_nonneg (hn i) _) ?_
      intro i _
      rw [Finset.sum_coe_sort]
      have H := hasSum_geometric_of_lt_one (hn i) (hlt i)
      exact H.tsum_eq ▸ H.summable.sum_le_tsum _ (fun _ _ ↦ pow_nonneg (hn i) _)

private noncomputable def normWeight {q : ℕ} [Fact q.Prime] (s : ℝ) : Ideal (Order q) →* ℝ where
  toFun I := (I.absNorm : ℝ)^(-s)
  map_one' := by simp
  map_mul' I J := by simp [Real.mul_rpow]

end OMA

namespace OMA

open scoped Classical in
private theorem quadratic_local_generators {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (p : Nat.Primes) : ∃ g : Bool → Ideal (Order q),
    (∀ P : Ideal (Order q), Prime P → (p.val : Order q) ∈ P → P ∈ Set.range g) ∧
    (g false).absNorm = (if p.val ∈ splitPrimes q ∨ p.val = 2 ∨ p.val = q then p.val else p.val^2) ∧
    (g true).absNorm = (if p.val ∈ splitPrimes q then p.val else p.val^2) := by
  classical
  let : Fact p.val.Prime := ⟨p.prop⟩
  let R := Ideal.span {(p.val : Order q)}
  have hR : R.absNorm = p.val^2 := by
    have H := orderMap_absNorm (q := q) (p.val : Zsqrtd (-(q : ℤ)))
    simpa [R,imaginary_norm,pow_two,Int.natAbs_mul] using H
  have hd {P : Ideal (Order q)} (h : (p.val : Order q) ∈ P) : P ∣ R :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr h)
  by_cases hs : IsSquare (-(q : ZMod p.val))
  · obtain ⟨t,ht⟩ := hs
    let A := rootIdeal hm t ht.symm
    let B := rootIdeal hm (-t) (by simpa using ht.symm)
    have H {P : Ideal (Order q)} (hP : Prime P) (hp : (p.val : Order q) ∈ P) : P = A ∨ P = B := by
      have h := hd hp
      change P ∣ Ideal.span {(p.val : Order q)} at h
      rw [← rootIdeal_product hm t ht.symm] at h
      exact (hP.dvd_mul.mp h).imp
        (fun h ↦ associated_iff_eq.mp (hP.associated_of_dvd (rootIdeal_is_prime_element ..) h))
        (fun h ↦ associated_iff_eq.mp (hP.associated_of_dvd (rootIdeal_is_prime_element ..) h))
    by_cases hbad : p.val = 2 ∨ p.val = q
    · have hns : p.val ∉ splitPrimes q := fun ⟨_,h₂,hq,_⟩ ↦ hbad.elim h₂ hq
      have he : -t = t := by
        rcases hbad with h | h
        · have hc : (2 : ZMod p.val) = 0 := by rw [← Nat.cast_ofNat,← h,ZMod.natCast_self]
          linear_combination -(t*hc)
        · have hh : (q : ZMod p.val) = 0 := by rw [← h,ZMod.natCast_self]
          have ht₀ : t = 0 := by
            rw [hh,neg_zero,eq_comm] at ht
            exact (mul_self_eq_zero.mp ht)
          simp [ht₀]
      refine ⟨fun b ↦ if b then R else A,fun P hP hp ↦ ⟨false,?_⟩,?_,?_⟩
      · rcases H hP hp with rfl | rfl
        · rfl
        · simp [B,A,he]
      · simp [A,hbad,rootIdeal_norm]
      · simp [hns,hR]
    · push Not at hbad
      have hc : (-(q : ℤ) : ZMod p.val) ≠ 0 := by
        simp only [Int.cast_natCast,neg_ne_zero]
        exact fun h ↦ hbad.2 ((Nat.prime_dvd_prime_iff_eq p.prop (Fact.out : q.Prime)).mp
          ((ZMod.natCast_eq_zero_iff ..).mp h))
      have hsplit : p.val ∈ splitPrimes q := ⟨p.prop,hbad.1,hbad.2,
        (legendreSym.eq_one_iff p.val (by simpa only [Int.cast_neg] using hc)).mpr (by simpa using (show IsSquare (-(q : ZMod p.val)) from ⟨t,ht⟩))⟩
      refine ⟨fun b ↦ if b then B else A,fun P hP hp ↦ (H hP hp).elim
        (fun h ↦ ⟨false,h.symm⟩) (fun h ↦ ⟨true,h.symm⟩),?_,?_⟩ <;> simp [A,B,hsplit,rootIdeal_norm]
  · have hsplit : p.val ∉ splitPrimes q := by
      rintro ⟨_,_,_,hh⟩
      have hn : ¬ IsSquare ((-(q : ℤ) : ℤ) : ZMod p.val) := by simpa using hs
      have hh' := (legendreSym.eq_neg_one_iff p.val).mpr hn
      omega
    have h₂ : p.val ≠ 2 := by
      rintro h
      obtain ⟨p,hp⟩ := p
      obtain rfl : p = 2 := h
      exact hs ⟨1,(root_at_two hm).symm⟩
    have hq : p.val ≠ q := by
      intro h
      apply hs
      exact ⟨0,by rw [← h,ZMod.natCast_self]; simp⟩
    have hR₀ : R ≠ 0 := fun h ↦ p.prop.ne_zero (Nat.cast_eq_zero.mp (Ideal.span_singleton_eq_bot.mp h))
    have hprime := (Ideal.prime_iff_isPrime hR₀).mpr (inert_prime hm hs)
    refine ⟨fun _ ↦ R,fun P hP hp ↦ ⟨false,(associated_iff_eq.mp (hP.associated_of_dvd hprime (hd hp))).symm⟩,
      ?_,?_⟩ <;> simp [hR,hsplit,h₂,hq]

end OMA

namespace OMA

private lemma eventually_generated {q : ℕ} [Fact q.Prime]
    (g : Nat.Primes → Bool → Ideal (Order q))
    (hg : ∀ p : Nat.Primes, ∀ P : Ideal (Order q), Prime P → (p.val : Order q) ∈ P → P ∈ Set.range (g p))
    (I : Ideal (Order q)) (hi : I ≠ 0) :
    ∀ᶠ U : Finset Nat.Primes in atTop,
      I ∈ Submonoid.closure (Set.range fun i : U × Bool ↦ g i.1.val i.2) := by
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (hi rfl).elim
  | h₂ I hu =>
    obtain rfl : I = 1 := by simpa only [Ideal.isUnit_iff,Ideal.one_eq_top] using hu
    exact Eventually.of_forall fun U ↦ Submonoid.one_mem _
  | h₃ I P hI hP ih =>
    have := (Ideal.isPrime_of_prime hP).isMaximal hP.ne_zero
    obtain ⟨p,_,_,hp,hprime,_⟩ := Ideal.exists_prime_and_absNorm_eq_pow P
    let p' : Nat.Primes := ⟨p,hprime⟩
    obtain ⟨b,hb⟩ := hg p' P hP hp
    filter_upwards [ih hI,eventually_finset_mem_atTop p'] with U hU hmem
    exact Submonoid.mul_mem _ (Submonoid.subset_closure ⟨(⟨p',hmem⟩,b),hb⟩) hU

private lemma zeta_two_prod :
    HasProd (fun p : Nat.Primes ↦ (1 - ((p.val : ℝ)^2)⁻¹)⁻¹) ‖riemannZeta 2‖ := by
  have H := (riemannZeta_eulerProduct_hasProd (s := 2) (by norm_num)).norm
  convert H using 2 with p
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hx : ((p.val : ℝ)^2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
  rw [norm_inv,show (-(2 : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num,Complex.cpow_intCast]
  simp only [zpow_neg,zpow_ofNat]
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr hx.le)]

private lemma zeta_two_norm_le : ‖riemannZeta 2‖ ≤ 2 := by
  rw [riemannZeta_two, norm_div,norm_pow,Complex.norm_real,Real.norm_of_nonneg Real.pi_pos.le]
  norm_num
  nlinarith [Real.pi_lt_d2, Real.pi_pos]

open scoped Classical in
private lemma prime_factor_geometric {q : ℕ} [Fact q.Prime] (p : Nat.Primes)
    (g : Bool → Ideal (Order q))
    (hA : (g false).absNorm = (if p.val ∈ splitPrimes q ∨ p.val = 2 ∨ p.val = q then p.val else p.val^2))
    (hB : (g true).absNorm = (if p.val ∈ splitPrimes q then p.val else p.val^2))
    {s : ℝ} (hs : 1 < s) :
    ∏ b : Bool,(1 - normWeight (q := q) s (g b))⁻¹ ≤
      (if p.val = 2 ∨ p.val = q then (3/2 : ℝ) else 1) *
      ((1+termOn (splitPrimes q) s p) * (1 - ((p.val : ℝ)^2)⁻¹)⁻¹)^2 := by
  classical
  let x := (p.val : ℝ)^(-s)
  have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
  have hx : 0 < x := Real.rpow_pos_of_pos (by linarith) _
  have hx' : x < 1 := Real.rpow_lt_one_of_one_lt_of_neg hp (by linarith)
  have hhalf : x ≤ 1/2 := calc
    x ≤ (p.val : ℝ)^(-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hp.le (by linarith)
    _ ≤ _ := by rw [Real.rpow_neg_one,← one_div]; gcongr; exact_mod_cast p.prop.two_le
  have h₀ : x^2 < 1 := by nlinarith [mul_pos hx (sub_pos.mpr hx')]
  have hU : ((p.val : ℝ)^2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr (by nlinarith)
  have hsq : x^2 ≤ ((p.val : ℝ)^2)⁻¹ := by
    rw [← inv_pow]
    apply pow_le_pow_left₀ hx.le
    simpa only [Real.rpow_neg_one] using
      Real.rpow_le_rpow_of_exponent_le hp.le (show -s ≤ -(1 : ℝ) by linarith)
  have hden : (1-x^2)⁻¹ ≤ (1-((p.val : ℝ)^2)⁻¹)⁻¹ :=
    inv_anti₀ (sub_pos.mpr hU) (sub_le_sub_left hsq _)
  have hfactor : (1-x)⁻¹ = (1+x)*(1-x^2)⁻¹ := by
    field_simp [sub_ne_zero.mpr hx'.ne',sub_ne_zero.mpr h₀.ne']
    ring
  have hpow : (((p.val^2 : ℕ) : ℝ))^(-s) = x^2 := by
    change ((p.val ^ 2 : ℕ) : ℝ)^(-s) = ((p.val : ℝ)^(-s))^2
    rw [Nat.cast_pow,← Real.rpow_natCast_mul (Nat.cast_nonneg _),← Real.rpow_mul_natCast (Nat.cast_nonneg _),mul_comm]
  rw [Fintype.prod_bool]
  change (1 - ((g true).absNorm : ℝ)^(-s))⁻¹ * (1 - ((g false).absNorm : ℝ)^(-s))⁻¹ ≤ _
  rw [hA,hB]
  by_cases h : p.val ∈ splitPrimes q
  · obtain ⟨_,h₂,hq,_⟩ := id h
    simp only [h,true_or,if_true,h₂,hq,or_self,if_false,one_mul,termOn,Set.indicator_of_mem]
    change (1-x)⁻¹ * (1-x)⁻¹ ≤ ((1+x)*(1-((p.val : ℝ)^2)⁻¹)⁻¹)^2
    rw [← pow_two,hfactor]
    gcongr
  · simp only [h,false_or,if_false,termOn,Set.indicator_of_notMem h,add_zero,one_mul,hpow]
    by_cases hb : p.val = 2 ∨ p.val = q
    · rw [if_pos hb,if_pos hb]
      change (1-x^2)⁻¹ * (1-x)⁻¹ ≤ _
      rw [hfactor]
      calc
        _ = (1+x)*((1-x^2)⁻¹)^2 := by ring
        _ ≤ _ := by gcongr; linarith
    · simp only [hb,if_false,one_mul,hpow]
      rw [← pow_two]
      gcongr

end OMA

namespace OMA

private theorem ideal_sum_euler_bound {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {s : ℝ} (hs : 1 < s) (F : Finset (Ideal (Order q))) (hf : ∀ I ∈ F,I ≠ 0) :
    ∑ I ∈ F,(I.absNorm : ℝ)^(-s) ≤ 10 * mass (squarefreeSupport (splitPrimes q)) s ^ 2 := by
  classical
  choose g hg hA hB using quadratic_local_generators hm
  let w := normWeight (q := q) s
  let r (p : Nat.Primes) := (1 - ((p.val : ℝ)^2)⁻¹)⁻¹
  let v (p : Nat.Primes) := 1 + termOn (splitPrimes q) s p
  have hn (p : Nat.Primes) (b) : 0 ≤ w (g p b) := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hlt (p : Nat.Primes) (b) : w (g p b) < 1 := by
    apply Real.rpow_lt_one_of_one_lt_of_neg _ (by linarith)
    have hp := p.prop.one_lt
    exact_mod_cast (show 1 < (g p b).absNorm by
      cases b <;> first | rw [hA] | rw [hB]
      all_goals split <;> nlinarith)
  have hr (p : Nat.Primes) : 0 ≤ r p := by
    have hp : 1 < (p.val : ℝ) := by exact_mod_cast p.prop.one_lt
    exact inv_nonneg.mpr (sub_nonneg.mpr ((inv_le_one₀ (by positivity)).mpr (by nlinarith)))
  have hv (p : Nat.Primes) : 0 ≤ v p := by dsimp [v]; linarith [termOn_nonneg (splitPrimes q) s p.val]
  have main : ∀ᶠ U : Finset Nat.Primes in atTop, ∑ I ∈ F,w I ≤
      (3/2 : ℝ)^2 * (∏ p ∈ U,v p * r p)^2 := by
    have H (I) (hI : I ∈ F) := eventually_generated g hg I (hf _ hI)
    filter_upwards [(eventually_all_finset F).2 H] with U hU
    have hEuler := finite_euler_majorant w (fun i : U × Bool ↦ g i.1.val i.2) F hU
      (fun i ↦ hn _ _) (fun i ↦ hlt _ _)
    rw [Fintype.prod_prod_type] at hEuler
    let B (p : Nat.Primes) : Prop := p.val = 2 ∨ p.val = q
    have hbad : ∏ p ∈ U, (if B p then (3/2 : ℝ) else 1) ≤ (3/2 : ℝ)^2 := by
      rw [← Finset.prod_filter,Finset.prod_const]
      apply pow_le_pow_right₀ (by norm_num)
      let two : Nat.Primes := ⟨2,Nat.prime_two⟩
      let qq : Nat.Primes := ⟨q,Fact.out⟩
      have hsub : U.filter B ⊆ {two,qq} := by
        intro p hp
        rcases (Finset.mem_filter.mp hp).2 with h | h
        · exact Finset.mem_insert.mpr (Or.inl (Subtype.ext h))
        · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Subtype.ext h))
      exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le ..).trans (by simp))
    calc
      ∑ I ∈ F,w I ≤ _ := hEuler
      _ = ∏ p ∈ U, ∏ b : Bool,(1-w (g p b))⁻¹ :=
        Finset.prod_coe_sort U (fun p ↦ ∏ b : Bool,(1-w (g p b))⁻¹)
      _ ≤ ∏ p ∈ U, (if B p then (3/2 : ℝ) else 1) * (v p * r p)^2 := by
        apply Finset.prod_le_prod
        · intro p _
          exact Finset.prod_nonneg fun b _ ↦ inv_nonneg.mpr (sub_nonneg.mpr (hlt p b).le)
        · intro p _
          exact prime_factor_geometric p (g p) (hA p) (hB p) hs
      _ ≤ _ := by
        rw [Finset.prod_mul_distrib,Finset.prod_pow]
        exact mul_le_mul_of_nonneg_right hbad (sq_nonneg _)
  have hlim : Tendsto (fun U : Finset Nat.Primes ↦ ∏ p ∈ U,v p*r p) atTop
      (𝓝 (mass (squarefreeSupport (splitPrimes q)) s * ‖riemannZeta 2‖)) :=
    (support_euler_product (splitPrimes q) hs).mul zeta_two_prod
  have H := le_of_tendsto_of_tendsto tendsto_const_nhds (tendsto_const_nhds.mul (hlim.pow 2)) main
  change ∑ I ∈ F,w I ≤ _
  apply H.trans
  rw [mul_pow]
  have hZ := zeta_two_norm_le
  nlinarith [sq_nonneg (mass (squarefreeSupport (splitPrimes q)) s),
    mul_nonneg (sq_nonneg (mass (squarefreeSupport (splitPrimes q)) s))
      (show 0 ≤ 4 - ‖riemannZeta 2‖^2 by nlinarith [norm_nonneg (riemannZeta 2)])]

end OMA

namespace OMA

theorem dedekind_euler_comparison {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {s : ℝ} (hs : 1 < s) : ‖NumberField.dedekindZeta (ImaginaryField q) s‖ ≤
      10 * mass (squarefreeSupport (splitPrimes q)) s ^ 2 := by
  classical
  let c (n : ℕ) := Nat.card {I : Ideal (Order q) // I.absNorm = n}
  let f := LSeries.term (fun n ↦ (c n : ℂ)) (s : ℂ)
  change ‖∑' n,f n‖ ≤ _
  by_cases hsum : Summable f
  · apply le_of_tendsto hsum.hasSum.norm
    apply Eventually.of_forall
    intro F
    apply (norm_sum_le ..).trans
    let A (n : ℕ) := (Ideal.finite_setOfPred_absNorm_eq (S := Order q) n).toFinset
    have ha {I : Ideal (Order q)} {n : ℕ} : I ∈ A n ↔ I.absNorm = n := Set.Finite.mem_toFinset _
    have hcard (n) : (A n).card = c n := by
      exact (Nat.card_eq_card_finite_toFinset (Ideal.finite_setOfPred_absNorm_eq (S := Order q) n)).symm
    let U := (F.erase 0).biUnion A
    have hU : ∀ I ∈ U,I ≠ 0 := by
      intro I hi he
      obtain ⟨n,hn,hI⟩ := Finset.mem_biUnion.mp hi
      exact (Finset.mem_erase.mp hn).1 ((ha.mp hI).symm.trans (by simp [he]))
    have H := ideal_sum_euler_bound hm hs U hU
    apply le_trans _ H
    apply le_of_eq
    change ∑ n ∈ F,‖f n‖ = ∑ I ∈ (F.erase 0).biUnion A,_
    rw [Finset.sum_biUnion]
    · have hzero : ∑ n ∈ F,‖f n‖ = ∑ n ∈ F.erase 0,‖f n‖ := by
        by_cases h : 0 ∈ F
        · simpa [f] using (Finset.sum_erase_add F (fun n ↦ ‖f n‖) h).symm
        · rw [Finset.erase_eq_of_notMem h]
      rw [hzero]
      apply Finset.sum_congr rfl
      intro n hn
      have hn₀ := (Finset.mem_erase.mp hn).1
      have he : ∑ I ∈ A n,(I.absNorm : ℝ)^(-s) = (c n : ℝ)*(n : ℝ)^(-s) := by
        rw [Finset.sum_congr rfl (fun I (hI : I ∈ A n) ↦ congrArg (fun m : ℕ ↦ (m : ℝ)^(-s)) (ha.mp hI)),
          Finset.sum_const,hcard,nsmul_eq_mul]
      rw [he]
      simp only [f,LSeries.term_of_ne_zero hn₀,norm_mul,norm_inv,Complex.norm_natCast,Complex.norm_cpow_real,
        Real.rpow_neg (Nat.cast_nonneg n),div_eq_mul_inv]
    · intro a _ b _ hne
      exact Finset.disjoint_left.mpr fun I h₁ h₂ ↦ hne ((ha.mp h₁).symm.trans (ha.mp h₂))
  · rw [tsum_eq_zero_of_not_summable hsum,norm_zero]
    positivity

theorem represented_lower_of_class_reciprocals
    (hclasses : ∀ q, ∀ hq : GoodPrime q, letI : Fact q.Prime := ⟨hq.1⟩
      ∀ hm : (q : ZMod 4) = 1, classReciprocalsUnbounded hm) :
    ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ)^(-(1 : ℝ)/4)/20 ≤ Real.sqrt (s-1)*mass (representedSplits q) s := by
  apply represented_lower_of_class_primes_and_euler_comparison hclasses
  intro q hq
  let : Fact q.Prime := ⟨hq.1⟩
  have hq8 : q%8 = 5 := by
    simpa only [ZMod.val_natCast,show (5 : ZMod 8).val = 5 from rfl] using congrArg ZMod.val hq.2
  have hm : (q : ZMod 4) = 1 := by
    apply ZMod.val_injective
    rw [ZMod.val_natCast]
    change q%4 = 1
    omega
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact dedekind_euler_comparison hm hs

theorem solution_of_class_reciprocals
    (hclasses : ∀ q, ∀ hq : GoodPrime q, letI : Fact q.Prime := ⟨hq.1⟩
      ∀ hm : (q : ZMod 4) = 1, classReciprocalsUnbounded hm) :
    Erdos1081Goal :=
  solution_of_represented_lower (represented_lower_of_class_reciprocals hclasses)

end OMA

namespace OMA

/-- Lattice points whose principal ideal can be divided by the fixed ideal. Each
pair of opposite generators contributes its representative of positive real part. -/
def conductorPoints {q : ℕ} [Fact q.Prime] (B : coprimeIdeals q) (T : ℕ) :=
  {z : Zsqrtd (-(q : ℤ)) // 0 < z.re ∧ (q : ℤ) ∣ z.im ∧ orderMapIntegers q z ∈ B.val ∧
    z.norm.natAbs.Coprime (2*q) ∧ z.norm.natAbs ≤ B.val.absNorm*T}

def conductorIdealsInClass {q : ℕ} [Fact q.Prime] (B : coprimeIdeals q) (T : ℕ) :=
  {I : coprimeIdeals q // conductorMk q B * conductorMk q I = 1 ∧ I.val.absNorm ≤ T}

private lemma positive_conductor_generator {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B I : coprimeIdeals q) (hI : conductorMk q B * conductorMk q I = 1) :
    ∃ z : Zsqrtd (-(q : ℤ)), 0 < z.re ∧ (q : ℤ) ∣ z.im ∧
      B.val*I.val = Ideal.span {orderMapIntegers q z} := by
  rw [← map_mul] at hI
  obtain ⟨z,hi,hz⟩ := (conductorMk_eq_one_iff hm _).1 hI
  have hne := generator_re_ne_zero _ hz
  by_cases hr : 0 < z.re
  · exact ⟨z,hr,hi,hz⟩
  · have h₀ : z.re ≠ 0 := by rintro he; exact hne (by rw [he,Int.cast_zero])
    refine ⟨-z,by change 0 < -z.re; omega, dvd_neg.mpr hi,?_⟩
    rw [map_neg,Ideal.span_singleton_neg]
    exact hz

noncomputable def conductorPointOfIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {B : coprimeIdeals q} {T : ℕ} (I : conductorIdealsInClass B T) :
    conductorPoints B T := by
  let h := positive_conductor_generator hm B I.val I.property.1
  refine ⟨h.choose,h.choose_spec.1,h.choose_spec.2.1,?_⟩
  have hz := h.choose_spec.2.2
  have hN := congrArg Ideal.absNorm hz
  rw [map_mul,orderMap_absNorm] at hN
  refine ⟨?_,?_,?_⟩
  · apply (Ideal.span_singleton_le_iff_mem _).mp
    rw [← hz]
    exact Ideal.mul_le_left
  · rw [← hN]
    exact Nat.coprime_mul_iff_left.mpr ⟨B.property,I.val.property⟩
  · rw [← hN]
    exact Nat.mul_le_mul_left _ I.property.2

theorem conductorPointOfIdeal_spec {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {B : coprimeIdeals q} {T : ℕ} (I : conductorIdealsInClass B T) :
    B.val * I.val.val = Ideal.span {orderMapIntegers q (conductorPointOfIdeal hm I).val} :=
  (positive_conductor_generator hm B I.val I.property.1).choose_spec.2.2

noncomputable def conductorCountingEquiv {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (T : ℕ) : conductorIdealsInClass B T ≃ conductorPoints B T := by
  apply Equiv.ofBijective (conductorPointOfIdeal hm)
  constructor
  · intro I J he
    apply Subtype.ext
    apply Subtype.ext
    apply mul_left_cancel₀ (coprimeIdeal_ne_zero B)
    rw [conductorPointOfIdeal_spec hm I,conductorPointOfIdeal_spec hm J,he]
  · rintro ⟨z,hpos,hy,hmem,hcop,hsize⟩
    have hd : B.val ∣ Ideal.span {orderMapIntegers q z} :=
      Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
    obtain ⟨I,hI⟩ := hd
    have hn := congrArg Ideal.absNorm hI
    rw [orderMap_absNorm,map_mul] at hn
    rw [hn] at hcop hsize
    let J : coprimeIdeals q := ⟨I,(Nat.coprime_mul_iff_left.mp hcop).2⟩
    have hBJ : conductorMk q B * conductorMk q J = 1 := by
      rw [← map_mul]
      exact conductorMk_principal _ ⟨z,hy,hI.symm⟩
    have hB : 0 < B.val.absNorm := Nat.pos_of_ne_zero fun h ↦ coprimeIdeal_ne_zero B
      (Ideal.absNorm_eq_zero_iff.mp h)
    let A : conductorIdealsInClass B T := ⟨J,hBJ,Nat.le_of_mul_le_mul_left hsize hB⟩
    refine ⟨A,Subtype.ext (positive_generators_injective hm (conductorPointOfIdeal hm A).property.1
      hpos ?_)⟩
    exact (conductorPointOfIdeal_spec hm A).symm.trans hI.symm

end OMA

namespace OMA

private lemma index_inf_of_coprime {A : Type*} [AddCommGroup A] (L M : AddSubgroup A)
    (hl : L.index ≠ 0) (hm : M.index ≠ 0) (hc : L.index.Coprime M.index) :
    (L ⊓ M).index = L.index * M.index := by
  apply le_antisymm (AddSubgroup.index_inf_le ..)
  apply Nat.le_of_dvd (Nat.pos_of_ne_zero (AddSubgroup.index_inf_ne_zero hl hm))
  exact hc.mul_dvd_of_dvd_of_dvd (AddSubgroup.index_dvd_of_le inf_le_left)
    (AddSubgroup.index_dvd_of_le inf_le_right)

private noncomputable def imMod {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Order q →+ ZMod q :=
  AddMonoidHom.comp {
    toFun := fun z : Zsqrtd (-(q : ℤ)) ↦ (z.im : ZMod q)
    map_zero' := by simp
    map_add' := by simp } (orderEquiv q hm).symm.toAddMonoidHom

private noncomputable def coordsMod {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Order q →+ ZMod q × ZMod q :=
  AddMonoidHom.comp {
    toFun := fun z : Zsqrtd (-(q : ℤ)) ↦ ((z.re : ZMod q),(z.im : ZMod q))
    map_zero' := by simp
    map_add' := by intros; ext <;> simp } (orderEquiv q hm).symm.toAddMonoidHom

private noncomputable def parityMod {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Order q →+ ZMod 2 :=
  AddMonoidHom.comp {
    toFun := fun z : Zsqrtd (-(q : ℤ)) ↦ (z.re : ZMod 2)+z.im
    map_zero' := by simp
    map_add' := by intros; simp; abel } (orderEquiv q hm).symm.toAddMonoidHom

private lemma index_ker_of_onto {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (hf : Function.Surjective f) : f.ker.index = Nat.card B := by
  rw [AddSubgroup.index_ker,f.range_eq_top_of_surjective hf]
  exact Nat.card_congr AddSubgroup.topEquiv.toEquiv

noncomputable def conductorLattice {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) : AddSubgroup (Order q) := B.val.toAddSubgroup ⊓ (imMod hm).ker

theorem conductorLattice_index {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) : (conductorLattice hm B).index = B.val.absNorm * q := by
  let e := orderEquiv q hm
  have him : (imMod hm).ker.index = q := by
    rw [index_ker_of_onto, Nat.card_zmod]
    intro r
    refine ⟨e ⟨0,r.val⟩,?_⟩
    change ((e.symm (e _)).im : ZMod q) = r
    rw [e.symm_apply_apply]
    change ((r.val : ℤ) : ZMod q) = r
    simp
  have hc := (Nat.coprime_mul_iff_right.mp B.property).2
  unfold conductorLattice
  rw [index_inf_of_coprime,← Ideal.absNorm_eq_index,him]
  · exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero B))
  · rw [him]; exact (Fact.out : q.Prime).ne_zero
  · simpa only [← Ideal.absNorm_eq_index,him] using hc

noncomputable def conductorLatticeAtQ {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) : AddSubgroup (Order q) := B.val.toAddSubgroup ⊓ (coordsMod hm).ker

theorem conductorLatticeAtQ_index {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) : (conductorLatticeAtQ hm B).index = B.val.absNorm * q^2 := by
  let e := orderEquiv q hm
  have hq : (coordsMod hm).ker.index = q^2 := by
    rw [index_ker_of_onto,Nat.card_prod,Nat.card_zmod,pow_two]
    rintro ⟨r,s⟩
    refine ⟨e ⟨r.val,s.val⟩,?_⟩
    change (((e.symm (e _)).re : ZMod q),((e.symm (e _)).im : ZMod q)) = _
    rw [e.symm_apply_apply]
    change (((r.val : ℤ) : ZMod q),((s.val : ℤ) : ZMod q)) = (r,s)
    simp
  have hc := (Nat.coprime_mul_iff_right.mp B.property).2
  unfold conductorLatticeAtQ
  rw [index_inf_of_coprime,← Ideal.absNorm_eq_index,hq]
  · exact Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr (mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero B))
  · rw [hq]; exact pow_ne_zero 2 (Fact.out : q.Prime).ne_zero
  · rw [← Ideal.absNorm_eq_index,hq]; exact hc.pow_right 2

theorem lattice_parity_index {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (hodd : Odd L.index) :
    (L ⊓ (parityMod hm).ker).index = L.index * 2 := by
  let e := orderEquiv q hm
  have he : (parityMod hm).ker.index = 2 := by
    rw [index_ker_of_onto,Nat.card_zmod]
    intro r
    refine ⟨e ⟨r.val,0⟩,?_⟩
    change ((e.symm (e _)).re : ZMod 2)+(e.symm (e _)).im = _
    simp [e.symm_apply_apply]
  rw [index_inf_of_coprime,he]
  · obtain ⟨k,hk⟩ := hodd; omega
  · rw [he]; decide
  · rw [he]; exact hodd.coprime_two_right

end OMA

namespace OMA

open scoped Pointwise

/-- The lattice points in a disk are counted by the areas of their translates of
a fundamental domain. The radius error is at most the domain's norm bound. -/
theorem lattice_disk_sandwich (L : AddSubgroup ℂ) {S : Set ℂ}
    (hS : IsAddFundamentalDomain L S volume) {D R : ℝ} (hD : 0 ≤ D) (hR : D ≤ R)
    (hb : ∀ z ∈ S, ‖z‖ ≤ D) (F : Finset L) (hF : ∀ z : L, z ∈ F ↔ ‖(z : ℂ)‖ ≤ R) :
    (R-D)^2 * Real.pi ≤ (F.card : ℝ)*volume.real S ∧
      (F.card : ℝ)*volume.real S ≤ (R+D)^2 * Real.pi := by
  classical
  let U := ⋃ z ∈ F,z +ᵥ S
  have outer : U ⊆ Metric.closedBall 0 (R+D) := by
    intro x hx
    obtain ⟨z,hz,y,hy,rfl⟩ := Set.mem_iUnion₂.mp hx
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_add_le (z : ℂ) y).trans (add_le_add ((hF z).mp hz) (hb y hy))
  have inner : Metric.closedBall 0 (R-D) ≤ᵐ[volume] U := by
    filter_upwards [hS.ae_covers] with x hx
    intro h
    obtain ⟨z,hz⟩ := hx
    change x ∈ Metric.closedBall (0 : ℂ) (R-D) at h
    have hx' : ‖x‖ ≤ R-D := by simpa [Metric.mem_closedBall] using h
    have hy := hb _ hz
    change ‖(z : ℂ)+x‖ ≤ D at hy
    have hz' : ‖(z : ℂ)‖ ≤ R := by
      have hi := norm_sub_le ((z : ℂ)+x) x
      rw [add_sub_cancel_right] at hi
      linarith
    apply Set.mem_iUnion₂.mpr
    refine ⟨-z,(hF _).mpr (by simpa using hz'),z +ᵥ x,hz,?_⟩
    change -(z : ℂ) + ((z : ℂ)+x) = x
    simp
  have area (r : ℝ) (hr : 0 ≤ r) : volume.real (Metric.closedBall (0 : ℂ) r) = r^2 * Real.pi := by
    simp [MeasureTheory.measureReal_def,Complex.volume_closedBall,hr]
  have hball (r : ℝ) : volume (Metric.closedBall (0 : ℂ) r) ≠ ⊤ := by
    rw [Complex.volume_closedBall]; finiteness
  have hfinite : volume S ≠ ⊤ := by
    apply ne_top_of_le_ne_top (hball D)
    exact measure_mono fun x hx ↦ by simpa [Metric.mem_closedBall] using hb x hx
  have har : volume.real U = (F.card : ℝ)*volume.real S := by
    change volume.real (⋃ z ∈ F,z +ᵥ S) = _
    rw [measureReal_biUnion_finset₀ (fun _ _ _ _ h ↦ hS.aedisjoint h)
      (fun z _ ↦ hS.nullMeasurableSet_vadd z) (fun z _ ↦ by rwa [measure_vadd])]
    simp [MeasureTheory.measureReal_def,measure_vadd]
  rw [← har,← area _ (sub_nonneg.mpr hR),← area _ (by linarith)]
  refine ⟨ENNReal.toReal_mono ?_ (measure_mono_ae inner),measureReal_mono outer (hball _)⟩
  exact ne_top_of_le_ne_top (hball _) (measure_mono outer)

end OMA

namespace OMA

noncomputable def complexCoordinate {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Order q →+ ℂ :=
  AddMonoidHom.comp {
    toFun := fun z : Zsqrtd (-(q : ℤ)) ↦ ⟨z.re,Real.sqrt q * z.im⟩
    map_zero' := by apply Complex.ext <;> simp
    map_add' := by intros; apply Complex.ext <;> simp [mul_add] } (orderEquiv q hm).symm.toAddMonoidHom

private lemma complexCoordinate_one {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    complexCoordinate hm 1 = 1 := by
  change (⟨((orderEquiv q hm).symm 1).re,_⟩ : ℂ) = _
  apply Complex.ext <;> simp

theorem complexCoordinate_sq {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) (a : Order q) :
    ‖complexCoordinate hm a‖^2 = ((orderEquiv q hm).symm a).norm := by
  let z := (orderEquiv q hm).symm a
  rw [Complex.sq_norm,Complex.normSq_apply,imaginary_norm]
  change (z.re : ℝ)*z.re + (Real.sqrt q*z.im)*(Real.sqrt q*z.im) = _
  push_cast
  nlinarith only [show (Real.sqrt q)^2 = q from Real.sq_sqrt (Nat.cast_nonneg q),
    congrArg (fun x : ℝ ↦ x*(z.im : ℝ)^2) (Real.sq_sqrt (Nat.cast_nonneg q))]

theorem complexCoordinate_injective {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    Function.Injective (complexCoordinate hm) := by
  intro a b he
  apply (orderEquiv q hm).symm.injective
  apply Zsqrtd.ext
  · have h := congrArg Complex.re he
    change (((orderEquiv q hm).symm a).re : ℝ) = (((orderEquiv q hm).symm b).re : ℝ) at h
    exact_mod_cast h
  · have hi := congrArg Complex.im he
    change Real.sqrt q * _ = Real.sqrt q * _ at hi
    exact_mod_cast mul_left_cancel₀ (Real.sqrt_pos.mpr
      (by exact_mod_cast (Fact.out : q.Prime).pos)).ne' hi

noncomputable def complexLattice {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) : Submodule ℤ ℂ := (L.map (complexCoordinate hm)).toIntSubmodule

noncomputable instance complexLattice_discrete {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) : DiscreteTopology (complexLattice hm L) := by
  classical
  apply discreteTopology_iff_isOpen_singleton_zero.mpr
  suffices h : Metric.ball (0 : complexLattice hm L) 1 = {0} by rw [← h]; exact Metric.isOpen_ball
  ext x
  rw [Metric.mem_ball,dist_zero_right,Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_,fun h ↦ by simp [h]⟩
  obtain ⟨a,_,ha⟩ := x.property
  have hnorm := complexCoordinate_sq hm a
  rw [ha] at hnorm
  have hh : ‖(x : ℂ)‖ < 1 := h
  have hlt : (((orderEquiv q hm).symm a).norm : ℝ) < 1 := by nlinarith [norm_nonneg (x : ℂ)]
  have hlt' : ((orderEquiv q hm).symm a).norm < 1 := by exact_mod_cast hlt
  have hle : 0 ≤ ((orderEquiv q hm).symm a).norm := by rw [imaginary_norm]; positivity
  have he : ((orderEquiv q hm).symm a).norm = 0 := by omega
  rw [he,Int.cast_zero,sq_eq_zero_iff,norm_eq_zero] at hnorm
  exact Subtype.ext hnorm

theorem complexLattice_full {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (hL : L.index ≠ 0) : IsZLattice ℝ (complexLattice hm L) := by
  constructor
  let f := complexCoordinate hm
  let V := Submodule.span ℝ (complexLattice hm L : Set ℂ)
  have all (x : Order q) : f x ∈ V := by
    have hi : (L.index : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL
    apply (V.smul_mem_iff hi).mp
    rw [Nat.cast_smul_eq_nsmul,← map_nsmul]
    exact Submodule.subset_span ⟨L.index • x,L.nsmul_index_mem x,rfl⟩
  have h1 : (1 : ℂ) ∈ V := complexCoordinate_one hm ▸ all 1
  let z : Zsqrtd (-(q : ℤ)) := ⟨0,1⟩
  have him := all ((orderEquiv q hm) z)
  have hroot : f ((orderEquiv q hm) z) = Real.sqrt q • Complex.I := by
    change (⟨((orderEquiv q hm).symm ((orderEquiv q hm) z)).re,_⟩ : ℂ) = _
    apply Complex.ext <;> simp [z]
  rw [hroot] at him
  have hI := (V.smul_mem_iff (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : q.Prime).pos)).ne').mp him
  apply top_unique
  intro x _
  have he : x.re • (1 : ℂ) + x.im • Complex.I = x := by apply Complex.ext <;> simp
  exact he ▸ V.add_mem (V.smul_mem _ h1) (V.smul_mem _ hI)

end OMA

namespace OMA

/-- A disk count for a plane lattice with error proportional to its radius. -/
theorem lattice_disk_count_error (L : Submodule ℤ ℂ) [DiscreteTopology L] [IsZLattice ℝ L] :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      |(Nat.card {z : L // ‖(z : ℂ)‖^2 ≤ T} : ℝ) -
        Real.pi * T / ZLattice.covolume L| ≤ K * Real.sqrt T := by
  classical
  let b := Module.Free.chooseBasis ℤ L
  let S := ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ)
  have hS : IsAddFundamentalDomain L.toAddSubgroup S volume :=
    ZLattice.isAddFundamentalDomain b volume
  obtain ⟨d,hd⟩ := isBounded_iff_forall_norm_le.mp (ZSpan.fundamentalDomain_isBounded (b.ofZLatticeBasis ℝ))
  let D := max 1 d
  have hD : 1 ≤ D := le_max_left .. 
  have hDom (x : ℂ) (h : x ∈ S) : ‖x‖ ≤ D := (hd x h).trans (le_max_right ..)
  let V := ZLattice.covolume L
  have hv : 0 < V := ZLattice.covolume_pos L volume
  have hvol : volume.real S = V := (ZLattice.covolume_eq_measure_fundamentalDomain L volume hS).symm
  refine ⟨3*Real.pi*D/V,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (D^2)] with T hT
  have hT₀ := (sq_nonneg D).trans hT
  let R := Real.sqrt T
  have hR : D ≤ R := (Real.le_sqrt (by linarith) hT₀).mpr hT
  have hfin : {z : L | ‖(z : ℂ)‖^2 ≤ T}.Finite := by
    have hbounded : Bornology.IsBounded (Metric.closedBall (0 : ℂ) R) := Metric.isBounded_closedBall
    have hset : (Metric.closedBall (0 : ℂ) R ∩ (L.toAddSubgroup : Set ℂ)).Finite :=
      Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete hbounded inferInstance
    apply (hset.preimage Subtype.val_injective.injOn).subset
    intro x hx
    refine ⟨?_,x.property⟩
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (Real.le_sqrt (norm_nonneg _) hT₀).mpr hx
  let F := hfin.toFinset
  have hF (z : L.toAddSubgroup) : z ∈ F ↔ ‖(z : ℂ)‖ ≤ R := by
    rw [Set.Finite.mem_toFinset]
    exact (Real.le_sqrt (norm_nonneg _) hT₀).symm
  obtain ⟨hl,hu⟩ := lattice_disk_sandwich L.toAddSubgroup hS (by linarith : 0 ≤ D) hR hDom F hF
  rw [hvol] at hl hu
  have hk : Nat.card {z : L // ‖(z : ℂ)‖^2 ≤ T} = F.card := Nat.card_eq_card_finite_toFinset hfin
  rw [hk]
  change |(F.card : ℝ) - Real.pi*T/V| ≤ 3*Real.pi*D/V*R
  have hsq : R^2 = T := Real.sq_sqrt hT₀
  have hh : 0 ≤ (R-D)*D*Real.pi :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hR) (by linarith)) Real.pi_pos.le
  rw [abs_le]
  constructor <;> field_simp <;>
    nlinarith [mul_nonneg (sq_nonneg D) Real.pi_pos.le, congrArg (· * Real.pi) hsq]

end OMA

namespace OMA

private lemma complexLattice_covolume {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (hL : L.index ≠ 0) :
    ZLattice.covolume (complexLattice hm L) =
      ZLattice.covolume (complexLattice hm ⊤) * L.index := by
  let := complexLattice_full hm L hL
  let := complexLattice_full hm ⊤ (by simp)
  have hh : complexLattice hm L ≤ complexLattice hm ⊤ := AddSubgroup.map_mono le_top
  have h := ZLattice.covolume_div_covolume_eq_relIndex' _ _ hh
  change _ = (((L.map (complexCoordinate hm)).relIndex ((⊤ : AddSubgroup (Order q)).map
    (complexCoordinate hm)) : ℕ) : ℝ) at h
  rw [AddSubgroup.relIndex_map_map_of_injective _ _ (complexCoordinate_injective hm),
    AddSubgroup.relIndex_top_right] at h
  rw [mul_comm]
  exact (div_eq_iff (ZLattice.covolume_pos _ volume).ne').mp h

noncomputable def sublatticeCount {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (T : ℝ) : ℕ :=
  Nat.card {a : L // (((orderEquiv q hm).symm a.val).norm : ℝ) ≤ T}

theorem sublattice_count_error {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (hL : L.index ≠ 0) :
    ∃ K > (0 : ℝ), ∀ᶠ T : ℝ in atTop,
      |(sublatticeCount hm L T : ℝ) -
        Real.pi*T/(ZLattice.covolume (complexLattice hm ⊤)*L.index)| ≤ K*Real.sqrt T := by
  let := complexLattice_full hm L hL
  let e : L ≃ complexLattice hm L := Equiv.ofBijective
    (fun a ↦ ⟨complexCoordinate hm a.val,⟨a.val,a.property,rfl⟩⟩) ⟨
    fun a b he ↦ Subtype.ext (complexCoordinate_injective hm (congrArg Subtype.val he)),
    fun ⟨_,a,ha,h⟩ ↦ ⟨⟨a,ha⟩,Subtype.ext h⟩⟩
  have H (T : ℝ) : sublatticeCount hm L T =
      Nat.card {z : complexLattice hm L // ‖(z : ℂ)‖^2 ≤ T} := by
    refine Nat.card_congr (e.subtypeEquiv fun a ↦ ?_)
    change _ ≤ T ↔ ‖complexCoordinate hm a.val‖^2 ≤ T
    rw [complexCoordinate_sq]
  simpa only [← H,complexLattice_covolume hm L hL] using lattice_disk_count_error (complexLattice hm L)

end OMA

namespace OMA

private lemma norm_coprime_coords {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (z : Zsqrtd (-(q : ℤ))) : z.norm.natAbs.Coprime (2*q) ↔
      (z.re : ZMod 2)+z.im ≠ 0 ∧ (z.re : ZMod q) ≠ 0 := by
  have hq₂ : (q : ZMod 2) = 1 := by
    simpa using congrArg (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)) hm
  have hq : (z.norm : ZMod q) = (z.re : ZMod q)^2 := by rw [imaginary_norm]; push_cast; simp
  have h₂ : (z.norm : ZMod 2) = (z.re : ZMod 2) + z.im := by
    rw [imaginary_norm]; push_cast
    rw [hq₂,one_mul]
    exact (show ∀ a b : ZMod 2,a^2+b^2=a+b by decide) _ _
  have hd (p : ℕ) (hp : p.Prime) : z.norm.natAbs.Coprime p ↔ (z.norm : ZMod p) ≠ 0 := by
    rw [Nat.coprime_comm,hp.coprime_iff_not_dvd,ne_eq,ZMod.intCast_zmod_eq_zero_iff_dvd,
      ← Int.natAbs_dvd_natAbs,Int.natAbs_natCast]
  rw [Nat.coprime_mul_iff_right,hd 2 Nat.prime_two,hd q (Fact.out : q.Prime),h₂,hq,pow_ne_zero_iff (by decide : 2 ≠ 0)]

private noncomputable def elementsInDisk {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (T : ℕ) : Finset (Order q) := by
  classical
  apply Set.Finite.toFinset (s := {x | ((orderEquiv q hm).symm x).norm.natAbs ≤ T})
  let L := complexLattice hm ⊤
  let : DiscreteTopology L.toAddSubgroup := complexLattice_discrete hm ⊤
  have h := Metric.finite_isBounded_inter_isClosed (s := (L.toAddSubgroup : Set ℂ))
    DiscreteTopology.isDiscrete (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := Real.sqrt T)) inferInstance
  apply (h.preimage (complexCoordinate_injective hm).injOn).subset
  intro a ha
  refine ⟨?_,⟨a,AddSubgroup.mem_top _,rfl⟩⟩
  rw [Metric.mem_closedBall,dist_zero_right,Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg _),complexCoordinate_sq]
  have h' : ((orderEquiv q hm).symm a).norm ≤ (T : ℤ) :=
    Int.le_natAbs.trans (by exact_mod_cast ha)
  exact_mod_cast h'

private lemma disk_mem {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (T : ℕ) (a : Order q) : a ∈ elementsInDisk hm T ↔ ((orderEquiv q hm).symm a).norm.natAbs ≤ T :=
  Set.Finite.mem_toFinset _

private lemma disk_subgroup_card {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (L : AddSubgroup (Order q)) (T : ℕ) :
    open scoped Classical in
    ((elementsInDisk hm T).filter (· ∈ L)).card = sublatticeCount hm L T := by
  classical
  let F := (elementsInDisk hm T).filter (· ∈ L)
  change F.card = _
  rw [← Fintype.card_coe,← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  have H (a : Order q) : ((orderEquiv q hm).symm a).norm.natAbs ≤ T ↔
      (((orderEquiv q hm).symm a).norm : ℝ) ≤ T := by
    have hh : (((orderEquiv q hm).symm a).norm.natAbs : ℤ) = ((orderEquiv q hm).symm a).norm := by
      rw [Int.natCast_natAbs,Zsqrtd.abs_norm (by simp)]
    exact_mod_cast (show ((((orderEquiv q hm).symm a).norm.natAbs : ℕ) : ℤ) ≤ T ↔
      ((orderEquiv q hm).symm a).norm ≤ T by rw [hh])
  refine {
    toFun := fun a ↦ ⟨⟨a.val,(Finset.mem_filter.mp a.property).2⟩,
      (H _).mp ((disk_mem hm T _).mp (Finset.mem_filter.mp a.property).1)⟩
    invFun := fun a ↦ ⟨a.val.val,Finset.mem_filter.mpr ⟨(disk_mem hm T _).mpr
      ((H _).mpr a.property),a.val.property⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

end OMA

namespace OMA

open scoped Classical in
private noncomputable def admissibleElements {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (T : ℕ) : Finset (Order q) :=
  (elementsInDisk hm (B.val.absNorm*T)).filter
    (fun a ↦ a ∈ conductorLattice hm B ∧ a ∉ (parityMod hm).ker ∧ a ∉ (coordsMod hm).ker)

private lemma admissible_iff {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (T : ℕ) (z : Zsqrtd (-(q : ℤ))) :
    orderEquiv q hm z ∈ admissibleElements hm B T ↔
      (q : ℤ) ∣ z.im ∧ orderMapIntegers q z ∈ B.val ∧ z.norm.natAbs.Coprime (2*q) ∧
      z.norm.natAbs ≤ B.val.absNorm*T := by
  let e := orderEquiv q hm
  change e z ∈ _ ↔ _
  simp only [admissibleElements,Finset.mem_filter,disk_mem,norm_coprime_coords hm]
  change _ ∧ ((e z ∈ B.val) ∧ ((e.symm (e z)).im : ZMod q) = 0) ∧
    ((e.symm (e z)).re : ZMod 2)+(e.symm (e z)).im ≠ 0 ∧
    ¬ ((((e.symm (e z)).re : ZMod q),((e.symm (e z)).im : ZMod q)) = 0) ↔ _
  simp only [e.symm_apply_apply,Prod.ext_iff,Prod.fst_zero,Prod.snd_zero]
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  change _ ↔ _ ∧ e z ∈ B.val ∧ _
  rw [show (orderEquiv q hm).symm (e z) = z from e.symm_apply_apply z]
  tauto

open scoped Classical in
private theorem admissible_count {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (T : ℕ) :
    (admissibleElements hm B T).card = 2 * Nat.card (conductorIdealsInClass B T) := by
  classical
  let e := orderEquiv q hm
  let F := admissibleElements hm B T
  let P := F.filter fun a ↦ 0 < (e.symm a).re
  have hneg (a : Order q) (h : a ∈ F) : -a ∈ F := by
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [← map_neg]
    obtain ⟨h₁,h₂,h₃,h₄⟩ := (admissible_iff hm B T z).mp h
    exact (admissible_iff hm B T (-z)).mpr
      ⟨by simpa using h₁,by simpa using h₂,by simpa only [Zsqrtd.norm_neg] using h₃,
        by simpa only [Zsqrtd.norm_neg] using h₄⟩
  have hne (a : Order q) (h : a ∈ F) : (e.symm a).re ≠ 0 := by
    obtain ⟨z,rfl⟩ := e.surjective a
    rw [e.symm_apply_apply]
    have hc := ((norm_coprime_coords hm z).mp ((admissible_iff hm B T z).mp h).2.2.1).2
    exact fun h ↦ hc (by simp [h])
  have hsplit := Finset.card_filter_add_card_filter_not (s := F) (fun a ↦ 0 < (e.symm a).re)
  have hsym : (F.filter (fun a ↦ ¬ 0 < (e.symm a).re)).card = P.card := by
    refine Finset.card_bij' (fun a _ ↦ -a) (fun a _ ↦ -a) ?_ ?_ (fun a _ ↦ neg_neg a) (fun a _ ↦ neg_neg a)
    · intro a ha
      obtain ⟨hf,hl⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      exact ⟨hneg a hf,by rw [map_neg]; change 0 < -(e.symm a).re; have := hne a hf; omega⟩
    · intro a ha
      obtain ⟨hf,hl⟩ := Finset.mem_filter.mp ha
      apply Finset.mem_filter.mpr
      exact ⟨hneg a hf,by rw [map_neg]; change ¬ 0 < -(e.symm a).re; omega⟩
  have eqv : P ≃ conductorPoints B T := {
    toFun := fun a ↦ ⟨e.symm a.val,(Finset.mem_filter.mp a.property).2,
      (admissible_iff hm B T _).mp (by rw [e.apply_symm_apply]; exact (Finset.mem_filter.mp a.property).1)⟩
    invFun := fun z ↦ ⟨e z.val,Finset.mem_filter.mpr ⟨(admissible_iff hm B T z.val).mpr z.property.2,
      by rw [e.symm_apply_apply]; exact z.property.1⟩⟩
    left_inv := fun _ ↦ Subtype.ext (e.apply_symm_apply _)
    right_inv := fun _ ↦ Subtype.ext (e.symm_apply_apply _) }
  have hcard := Nat.card_congr (eqv.trans (conductorCountingEquiv hm B T).symm)
  rw [Nat.card_eq_finsetCard] at hcard
  change P.card + _ = F.card at hsplit
  change P.card = Nat.card (conductorIdealsInClass B T) at hcard
  change F.card = _
  calc
    F.card = P.card + (F.filter (fun a ↦ ¬ 0 < (e.symm a).re)).card := hsplit.symm
    _ = _ := by rw [hsym,hcard,two_mul]

theorem conductor_lattice_sieve {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (T : ℕ) :
    let L := conductorLattice hm B
    let M := conductorLatticeAtQ hm B
    let H := (parityMod hm).ker
    let X : ℝ := B.val.absNorm*T
    (2 : ℝ) * Nat.card (conductorIdealsInClass B T) =
      (sublatticeCount hm L X : ℝ) - sublatticeCount hm M X -
      sublatticeCount hm (L ⊓ H) X + sublatticeCount hm (M ⊓ H) X := by
  classical
  let L := conductorLattice hm B
  let M := conductorLatticeAtQ hm B
  let H := (parityMod hm).ker
  let W := elementsInDisk hm (B.val.absNorm*T)
  have hML : M ≤ L := fun x hx ↦ ⟨hx.1,congrArg Prod.snd hx.2⟩
  have hh : (admissibleElements hm B T).card + (W.filter (· ∈ M)).card +
      (W.filter (· ∈ L ⊓ H)).card =
      (W.filter (· ∈ L)).card + (W.filter (· ∈ M ⊓ H)).card := by
    change (W.filter _).card + _ + _ = _
    simp only [Finset.card_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    have hiff : a ∈ L → (a ∈ (coordsMod hm).ker ↔ a ∈ M) :=
      fun h ↦ ⟨fun hc ↦ ⟨h.1,hc⟩,fun h ↦ h.2⟩
    change (if a ∈ L ∧ a ∉ H ∧ a ∉ (coordsMod hm).ker then 1 else 0) + _ + _ = _
    have hMLa : a ∈ M → a ∈ L := fun h ↦ hML h
    simp only [AddSubgroup.mem_inf]
    by_cases hl : a ∈ L <;> by_cases hm' : a ∈ M <;> by_cases hh : a ∈ H <;>
      simp_all
  rw [admissible_count] at hh
  simp only [W,disk_subgroup_card] at hh
  dsimp only
  exact_mod_cast (show (2 : ℤ)*Nat.card (conductorIdealsInClass B T) =
    (sublatticeCount hm L (B.val.absNorm*T : ℕ) : ℤ) - sublatticeCount hm M (B.val.absNorm*T : ℕ) -
    sublatticeCount hm (L ⊓ H) (B.val.absNorm*T : ℕ) + sublatticeCount hm (M ⊓ H) (B.val.absNorm*T : ℕ)
    by omega)

end OMA

namespace OMA

noncomputable def conductorDensity {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) : ℝ :=
  Real.pi * ((q : ℝ)-1) / (4 * ZLattice.covolume (complexLattice hm ⊤) * (q : ℝ)^2)

theorem conductorDensity_pos {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1) :
    0 < conductorDensity hm := by
  let := complexLattice_full hm ⊤ (by simp)
  have hv := ZLattice.covolume_pos (complexLattice hm ⊤) volume
  have hq : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  dsimp [conductorDensity]
  positivity

/-- The main term for integral ideals in a conductor class is independent of its
representative. The error constant can depend on the representative. -/
theorem conductor_class_count {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (B : coprimeIdeals q), ∃ K > (0 : ℝ),
    ∀ᶠ n : ℕ in atTop, |(Nat.card (conductorIdealsInClass B n) : ℝ) -
      conductorDensity hm*n| ≤ K*Real.sqrt n := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm B
  let L := conductorLattice hm B
  let M := conductorLatticeAtQ hm B
  let H := (parityMod hm).ker
  let V := ZLattice.covolume (complexLattice hm ⊤)
  let := complexLattice_full hm ⊤ (by simp)
  have hv : 0 < V := ZLattice.covolume_pos _ _
  let N := B.val.absNorm
  have hN : 0 < N := Nat.pos_of_ne_zero (fun h ↦ coprimeIdeal_ne_zero B (Ideal.absNorm_eq_zero_iff.mp h))
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hqN : 0 < q := hq.1.pos
  have hq' : 0 < (q : ℝ) := by exact_mod_cast hq.1.pos
  have ho : Odd N := (Nat.coprime_mul_iff_right.mp B.property).1.odd_of_right
  have hoq : Odd q := hq.1.odd_of_ne_two (fun he ↦ by subst q; exact (by decide : (2 : ZMod 8) ≠ 5) hq.2)
  have iL : L.index = N*q := conductorLattice_index hm B
  have iM : M.index = N*q^2 := conductorLatticeAtQ_index hm B
  have iLH : (L ⊓ H).index = N*q*2 := by
    rw [lattice_parity_index,iL]
    rw [iL]; exact ho.mul hoq
  have iMH : (M ⊓ H).index = N*q^2*2 := by
    rw [lattice_parity_index,iM]
    rw [iM]; exact ho.mul hoq.pow
  let X (n : ℕ) : ℝ := (N : ℝ)*n
  have ht : Tendsto X atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hN'
  have count (A : AddSubgroup (Order q)) (hA : A.index ≠ 0) :
      ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop, |(sublatticeCount hm A (X n) : ℝ) -
        Real.pi*(X n)/(V*A.index)| ≤ K*Real.sqrt n := by
    obtain ⟨K,hK,he⟩ := sublattice_count_error hm A hA
    refine ⟨K*Real.sqrt N,by positivity,?_⟩
    filter_upwards [ht.eventually he] with n hn
    simpa only [X,Real.sqrt_mul hN'.le,mul_assoc] using hn
  obtain ⟨a,ha,h₁⟩ := count L (by rw [iL]; exact Nat.mul_ne_zero hN.ne' hq.1.ne_zero)
  obtain ⟨b,hb,h₂⟩ := count M (by rw [iM]; positivity)
  obtain ⟨c,hc,h₃⟩ := count (L ⊓ H) (by rw [iLH]; positivity)
  obtain ⟨d,hd,h₄⟩ := count (M ⊓ H) (by rw [iMH]; positivity)
  refine ⟨(a+b+c+d)/2,by positivity,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄] with n h₁ h₂ h₃ h₄
  rw [iL] at h₁
  rw [iM] at h₂
  rw [iLH] at h₃
  rw [iMH] at h₄
  push_cast at h₁ h₂ h₃ h₄
  have hsieve := conductor_lattice_sieve hm B n
  change 2*(Nat.card (conductorIdealsInClass B n) : ℝ) =
    (sublatticeCount hm L (X n) : ℝ) - sublatticeCount hm M (X n) -
      sublatticeCount hm (L ⊓ H) (X n) + sublatticeCount hm (M ⊓ H) (X n) at hsieve
  have hmain : Real.pi*X n/(V*((N : ℝ)*q)) - Real.pi*X n/(V*((N : ℝ)*q^2)) -
      Real.pi*X n/(V*((N : ℝ)*q*2)) + Real.pi*X n/(V*((N : ℝ)*q^2*2)) =
      2*conductorDensity hm*n := by
    change _ = 2*(Real.pi*((q : ℝ)-1)/(4*V*q^2))*n
    dsimp only [X]
    field_simp
    ring
  rw [abs_le] at *
  constructor <;> nlinarith only [h₁.1,h₁.2,h₂.1,h₂.2,h₃.1,h₃.2,h₄.1,h₄.2,hmain,hsieve]

end OMA

namespace OMA

abbrev ClassIdeals {q : ℕ} [Fact q.Prime] (C : ConductorClass q) :=
  {I : coprimeIdeals q // conductorMk q I = C}

noncomputable def classIdealNorm {q : ℕ} [Fact q.Prime] {C : ConductorClass q} (I : ClassIdeals C) : ℕ :=
  I.val.val.absNorm

noncomputable def classCoefficient {q : ℕ} [Fact q.Prime] (C : ConductorClass q) (n : ℕ) : ℕ :=
  Nat.card {I : ClassIdeals C // classIdealNorm I = n}

private lemma classNorm_finite {q : ℕ} [Fact q.Prime] (C : ConductorClass q) (n : ℕ) :
    {I : ClassIdeals C | classIdealNorm I = n}.Finite := by
  let f (I : ClassIdeals C) := I.val.val
  have hf : Function.Injective f := fun _ _ he ↦ Subtype.ext (Subtype.ext he)
  exact (Ideal.finite_setOfPred_absNorm_eq n).preimage hf.injOn

theorem classCoefficient_sum {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (B : coprimeIdeals q) (n : ℕ) :
    letI := conductorCommGroup hm
    ∑ k ∈ Finset.Icc 1 n,classCoefficient (conductorMk q B)⁻¹ k =
      Nat.card (conductorIdealsInClass B n) := by
  classical
  let := conductorCommGroup hm
  let C := (conductorMk q B)⁻¹
  rw [show (fun k ↦ classCoefficient C k) = (fun k ↦ Nat.card
    {I : ClassIdeals C // classIdealNorm I = k}) from rfl]
  rw [← Finset.card_preimage_eq_sum_card_image_eq (fun k _ ↦ classNorm_finite C k)]
  apply Nat.card_congr
  refine {
    toFun := fun a ↦ ⟨a.val.val,by rw [a.val.property]; exact mul_inv_cancel _,
      (Finset.mem_Icc.mp a.property).2⟩
    invFun := fun a ↦ ⟨⟨a.val,eq_inv_of_mul_eq_one_right a.property.1⟩,Finset.mem_Icc.mpr ⟨
      Nat.pos_of_ne_zero (fun h ↦ coprimeIdeal_ne_zero a.val (Ideal.absNorm_eq_zero_iff.mp h)),a.property.2⟩⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }

theorem classCoefficient_estimate {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (C : ConductorClass q), ∃ K > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      |(∑ k ∈ Finset.Icc 1 n,(classCoefficient C k : ℝ)) - conductorDensity hm*n| ≤ K*Real.sqrt n := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm C
  let := conductorCommGroup hm
  obtain ⟨B,hB⟩ := Con.mk'_surjective (c := conductorRelation q) C⁻¹
  change conductorMk q B = C⁻¹ at hB
  have he : (conductorMk q B)⁻¹ = C := by simp [hB]
  simpa only [← Nat.cast_sum,← he, classCoefficient_sum hm B] using conductor_class_count hq hm B

theorem classCoefficient_mean {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (C : ConductorClass q),
    Tendsto (fun n : ℕ ↦ (∑ k ∈ Finset.Icc 1 n,(classCoefficient C k : ℝ)) / n)
      atTop (𝓝 (conductorDensity hm)) := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm C
  obtain ⟨K,hK,h⟩ := classCoefficient_estimate hq hm C
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hbig := ((Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop (K/ε))
  filter_upwards [h,hbig,eventually_gt_atTop (0 : ℕ)] with n hn hn' hn₀
  have hpos : 0 < (n : ℝ) := by exact_mod_cast hn₀
  have hs := Real.sqrt_pos.mpr hpos
  have hb := (div_lt_iff₀ hε).mp hn'
  rw [Real.dist_eq,div_sub' hpos.ne', abs_div,abs_of_pos hpos,div_lt_iff₀ hpos]
  rw [mul_comm (n : ℝ) (conductorDensity hm)]
  apply lt_of_le_of_lt hn
  change K < Real.sqrt n * ε at hb
  nlinarith [mul_lt_mul_of_pos_right hb hs,congrArg (ε * ·) (Real.sq_sqrt hpos.le)]

theorem classSeries_residue {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (C : ConductorClass q),
    Tendsto (fun s : ℝ ↦ (s-1) * LSeries (fun n ↦ (classCoefficient C n : ℂ)) s)
      (𝓝[>] 1) (𝓝 (conductorDensity hm : ℂ)) := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm C
  apply LSeries_tendsto_sub_mul_nhds_one_of_tendsto_sum_div_and_nonneg
    (fun n ↦ (classCoefficient C n : ℝ)) _ (fun n ↦ Nat.cast_nonneg _)
  exact classCoefficient_mean hq hm C

end OMA

namespace OMA

noncomputable def classWeightedCoeff {q : ℕ} [Fact q.Prime] [Fintype (ConductorClass q)]
    (w : ConductorClass q → ℂ) (n : ℕ) : ℂ :=
  ∑ C, w C * classCoefficient C n

theorem zero_sum_class_bound {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1),
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ w : ConductorClass q → ℂ, ∑ C,w C = 0 →
    (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,classWeightedCoeff w k) =O[atTop]
      fun n ↦ (n : ℝ)^(1/2 : ℝ) := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro w hw
  choose K hK hbound using classCoefficient_estimate hq hm
  apply Asymptotics.IsBigO.of_bound (∑ C, ‖w C‖ * K C)
  filter_upwards [eventually_all.mpr hbound] with n hn
  have hz : (∑ C,w C * ((conductorDensity hm*n : ℝ) : ℂ)) = 0 := by rw [← Finset.sum_mul,hw,zero_mul]
  simp only [classWeightedCoeff,Finset.sum_comm (s := Finset.Icc 1 n),← Finset.mul_sum]
  rw [← sub_zero (∑ C,_),← hz,← Finset.sum_sub_distrib]
  simp only [← mul_sub]
  apply (norm_sum_le ..).trans
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),← Real.sqrt_eq_rpow,
    Finset.sum_mul]
  apply Finset.sum_le_sum
  intro C _
  rw [norm_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sum, ← Complex.ofReal_sub,
    Complex.norm_real,Real.norm_eq_abs] using hn C

private noncomputable def cutPartialSum (f : ℕ → ℂ) (t : ℝ) : ℂ :=
  (Set.Ioi (1 : ℝ)).indicator (fun x ↦ ∑ k ∈ Finset.Icc 1 ⌊x⌋₊, f k) t

private theorem cutPartialSum_local (f : ℕ → ℂ) :
    LocallyIntegrableOn (cutPartialSum f) (Set.Ioi 0) := by
  intro x hx
  let u := x+1
  refine ⟨Set.Ioo (x-1) u,nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith) (by dsimp [u]; linarith)),?_⟩
  have hm : Measurable (cutPartialSum f) :=
    ((measurable_of_countable (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,f k)).comp
      Nat.measurable_floor).indicator measurableSet_Ioi
  apply Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 1 ⌊u⌋₊, ‖f k‖)
    (measure_Ioo_lt_top.ne) hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  by_cases h : t ∈ Set.Ioi (1 : ℝ)
  · rw [cutPartialSum,Set.indicator_of_mem h]
    apply (norm_sum_le ..).trans
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.floor_mono ht.2.le))
      (fun _ _ _ ↦ norm_nonneg _)
  · rw [cutPartialSum,Set.indicator_of_notMem h,norm_zero]
    exact Finset.sum_nonneg fun _ _ ↦ norm_nonneg _

noncomputable def abelContinuation (f : ℕ → ℂ) (s : ℂ) : ℂ :=
  s * mellin (cutPartialSum f) (-s)

theorem abelContinuation_differentiable {f : ℕ → ℂ}
    (hf : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,f k) =O[atTop] fun n ↦ (n : ℝ)^(1/2 : ℝ))
    {s : ℂ} (hs : 1/2 < s.re) : DifferentiableAt ℂ (abelContinuation f) s := by
  have htop : cutPartialSum f =O[atTop] fun t : ℝ ↦ t^(1/2 : ℝ) := by
    have H := (hf.comp_tendsto (tendsto_nat_floor_atTop (α := ℝ))).trans <|
      isEquivalent_nat_floor.isBigO.rpow (by norm_num : 0 ≤ (1/2 : ℝ)) (eventually_ge_atTop 0)
    apply H.congr' _ (EventuallyEq.refl _ _)
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    simp [cutPartialSum,ht]
  have hbot : cutPartialSum f =O[𝓝[>] (0 : ℝ)] fun t ↦ t^(-(-s.re-1)) := by
    apply Asymptotics.IsBigO.of_bound 0
    filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
    simp [cutPartialSum,not_lt.mpr ht.2]
  have hd := mellin_differentiableAt_of_isBigO_rpow (a := -(1/2 : ℝ)) (s := -s)
    (cutPartialSum_local f) (by simpa using htop) (by simpa using hs) hbot (by simp)
  exact differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)

theorem abelContinuation_eq_LSeries {f : ℕ → ℂ}
    (hf : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n,f k) =O[atTop] fun n ↦ (n : ℝ)^(1/2 : ℝ))
    {s : ℂ} (hs : 1 < s.re) (hsum : LSeriesSummable f s) : abelContinuation f s = LSeries f s := by
  rw [LSeries_eq_mul_integral f (by norm_num : 0 ≤ (1/2 : ℝ)) (by linarith) hsum hf,abelContinuation,mellin]
  congr 1
  simp only [cutPartialSum,smul_eq_mul,← Set.indicator_mul_right (Set.Ioi (1 : ℝ))
    (fun t : ℝ ↦ (t : ℂ)^(-s-1)) (fun t : ℝ ↦ ∑ k ∈ Finset.Icc 1 ⌊t⌋₊,f k)]
  rw [integral_indicator measurableSet_Ioi,Measure.restrict_restrict measurableSet_Ioi,
    Set.inter_eq_left.mpr (Set.Ioi_subset_Ioi zero_le_one)]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x _
  rw [show -s-1 = -(s+1) by ring]
  exact mul_comm ..

end OMA

namespace OMA

theorem classCoefficient_summable {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (_hm : (q : ZMod 4) = 1) (C : ConductorClass q) (s : ℂ), 1 < s.re →
      LSeriesSummable (fun n ↦ (classCoefficient C n : ℂ)) s := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm C s hs
  apply LSeriesSummable_of_sum_norm_bigO_and_nonneg (f := fun n ↦ (classCoefficient C n : ℝ))
    _ (fun _ ↦ Nat.cast_nonneg _) zero_le_one hs
  apply isBigO_atTop_natCast_rpow_of_tendsto_div_rpow
  simpa using classCoefficient_mean hq hm C

/-- The class-character series with cancelling main term agrees on its half-plane
of absolute convergence with a holomorphic continuation to real part above one half. -/
theorem classWeighted_continuation {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ w : ConductorClass q → ℂ, ∑ C,w C = 0 →
      (∀ s : ℂ, 1/2 < s.re → DifferentiableAt ℂ (abelContinuation (classWeightedCoeff w)) s) ∧
      ∀ s : ℂ, 1 < s.re → abelContinuation (classWeightedCoeff w) s = LSeries (classWeightedCoeff w) s := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro w hw
  have hbound := zero_sum_class_bound hq hm w hw
  refine ⟨fun s hs ↦ abelContinuation_differentiable hbound hs,fun s hs ↦
    abelContinuation_eq_LSeries hbound hs ?_⟩
  have H := LSeriesSummable.sum (S := Finset.univ)
    (fun C _ ↦ (classCoefficient_summable hq hm C s hs).smul (w C))
  convert H using 1
  ext n
  simp [classWeightedCoeff,Finset.sum_apply]

end OMA

namespace OMA

abbrev ConductorPrime {q : ℕ} [Fact q.Prime] := {P : coprimeIdeals q // Prime P.val}

private lemma factor_good {q : ℕ} [Fact q.Prime] (P J : coprimeIdeals q)
    (h : P.val ∣ J.val) : ∃ I : coprimeIdeals q,P * I = J := by
  obtain ⟨I,hi⟩ := h
  have hc : J.val.absNorm.Coprime (2*q) := J.property
  rw [hi,map_mul,Nat.coprime_mul_iff_left] at hc
  exact ⟨⟨I,hc.2⟩,Subtype.ext hi.symm⟩

private lemma exists_conductor_prime {q : ℕ} [Fact q.Prime] (J : coprimeIdeals q) (hj : J ≠ 1) :
    ∃ P : ConductorPrime (q := q),P.val.val ∣ J.val := by
  have h : ¬ IsUnit J.val := fun hu ↦ hj (Subtype.ext (by simpa [Ideal.isUnit_iff,Ideal.one_eq_top] using hu))
  obtain ⟨P,hp,hdiv⟩ := WfDvdMonoid.exists_irreducible_factor h (coprimeIdeal_ne_zero J)
  obtain ⟨I,hi⟩ := hdiv
  have hc : J.val.absNorm.Coprime (2*q) := J.property
  rw [hi,map_mul,Nat.coprime_mul_iff_left] at hc
  exact ⟨⟨⟨P,hc.1⟩,UniqueFactorizationMonoid.irreducible_iff_prime.mp hp⟩,I,hi⟩

private def avoidsIdealPrimes {q : ℕ} [Fact q.Prime] (F : Finset (ConductorPrime (q := q))) :
    Set (coprimeIdeals q) := {I | ∀ P ∈ F, ¬ P.val.val ∣ I.val}

open scoped Classical in
private theorem conductor_sieve_step {q : ℕ} [Fact q.Prime] (f : coprimeIdeals q →* ℂ)
    (hs : Summable (fun I ↦ f I)) (F : Finset (ConductorPrime (q := q)))
    (P : ConductorPrime (q := q)) (hp : P ∉ F) :
    ∑' I,(avoidsIdealPrimes (insert P F)).indicator f I =
      (1-f P.val) * ∑' I,(avoidsIdealPrimes F).indicator f I := by
  classical
  let A := avoidsIdealPrimes F
  let B := avoidsIdealPrimes (insert P F)
  let D : Set (coprimeIdeals q) := {I | I ∈ A ∧ P.val.val ∣ I.val}
  have hAB (I) : I ∈ B ↔ I ∈ A ∧ ¬ P.val.val ∣ I.val := by
    simp only [A,B,avoidsIdealPrimes,Set.mem_ofPred_eq,Finset.forall_mem_insert,and_comm]
  have he (I) : I ∈ A ↔ P.val * I ∈ A := by
    change (∀ x ∈ F,_) ↔ ∀ x ∈ F, ¬ x.val.val ∣ P.val.val * I.val
    refine ⟨fun h x hx hdiv ↦ ?_,fun h x hx hd ↦ h x hx (dvd_mul_of_dvd_right hd _)⟩
    rcases x.property.dvd_mul.mp hdiv with hd | hd
    · have hxP : x = P := Subtype.ext (Subtype.ext (associated_iff_eq.mp
        (x.property.associated_of_dvd P.property hd)))
      exact hp (hxP ▸ hx)
    · exact h x hx hd
  have hinj : Function.Injective (fun I : coprimeIdeals q ↦ P.val * I) := by
    intro a b h
    exact Subtype.ext (mul_left_cancel₀ (coprimeIdeal_ne_zero P.val) (congrArg Subtype.val h))
  have supp : Function.support (D.indicator f) ⊆ Set.range (fun I ↦ P.val * I) := by
    intro I hi
    by_contra hn
    have hD : I ∉ D := fun h ↦ hn (factor_good _ _ h.2)
    exact hi (Set.indicator_of_notMem hD _)
  have hm : ∑' I,D.indicator f I = f P.val * ∑' I,A.indicator f I := by
    rw [← hinj.tsum_eq supp,← tsum_mul_left]
    apply tsum_congr
    intro I
    by_cases h : I ∈ A
    · have h' : P.val * I ∈ D := ⟨(he I).mp h,dvd_mul_right ..⟩
      simp [h',h,map_mul]
    · have h' : P.val * I ∉ D := fun hd ↦ h ((he I).mpr hd.1)
      simp [h',h]
  have hsplit (I) : A.indicator f I = B.indicator f I + D.indicator f I := by
    by_cases h : I ∈ A <;> by_cases hp : P.val.val ∣ I.val <;> simp [Set.indicator,hAB,D,h,hp]
  have ha := tsum_congr (L := .unconditional _) hsplit
  rw [(hs.indicator B).tsum_add (hs.indicator D),hm] at ha
  change ∑' I,B.indicator f I = (1-f P.val) * ∑' I,A.indicator f I
  linear_combination -ha

theorem conductorEulerProduct {q : ℕ} [Fact q.Prime] (f : coprimeIdeals q →* ℂ)
    (hs : Summable (fun I ↦ ‖f I‖)) :
    HasProd (fun P : ConductorPrime (q := q) ↦ (1-f P.val)⁻¹) (∑' I,f I) := by
  classical
  let u (F : Finset (ConductorPrime (q := q))) (I : coprimeIdeals q) := (avoidsIdealPrimes F).indicator f I
  have hpt (I : coprimeIdeals q) : Tendsto (fun F ↦ u F I) atTop (𝓝 (if I = 1 then 1 else 0)) := by
    by_cases h : I = 1
    · subst I
      have hmem (F : Finset (ConductorPrime (q := q))) : 1 ∈ avoidsIdealPrimes F := by
        intro P _ hd
        exact P.property.not_dvd_one hd
      simp [u,hmem]
    · obtain ⟨P,hP⟩ := exists_conductor_prime I h
      rw [if_neg h]
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_finset_mem_atTop P] with F hF
      exact (Set.indicator_of_notMem (fun hh : I ∈ avoidsIdealPrimes F ↦ hh P hF hP) _).symm
  have hlim := tendsto_tsum_of_dominated_convergence hs hpt (Eventually.of_forall
    (fun F I ↦ norm_indicator_le_norm_self (s := avoidsIdealPrimes F) f I))
  have hone : (∑' I : coprimeIdeals q, if I = 1 then (1 : ℂ) else 0) = 1 := by
    rw [tsum_eq_single 1 (fun i hi ↦ if_neg hi),if_pos rfl]
  rw [hone] at hlim
  have hfinite (F : Finset (ConductorPrime (q := q))) :
      ∑' I,u F I = (∏ P ∈ F,(1-f P.val)) * ∑' I,f I := by
    induction F using Finset.induction_on with
    | empty => simp [u,avoidsIdealPrimes]
    | @insert P F hP ih =>
      rw [Finset.prod_insert hP,mul_assoc,← ih]
      exact conductor_sieve_step f hs.of_norm _ _ hP
  have H := (tendsto_const_nhds (x := ∑' I,f I)).div hlim one_ne_zero
  have hne : ∀ᶠ F in atTop,(∑' I,u F I) ≠ 0 := hlim.eventually_ne one_ne_zero
  rw [div_one] at H
  apply H.congr'
  filter_upwards [hne] with F hn
  change (∑' I,f I) / (∑' I,u F I) = _
  rw [hfinite] at hn ⊢
  rw [Finset.prod_inv_distrib]
  field_simp [left_ne_zero_of_mul hn,right_ne_zero_of_mul hn]

end OMA

namespace OMA

theorem conductor_unique_quadratic {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1),
    letI := conductorCommGroup hm
    ∀ χ : ConductorClass q →* ℂ, χ ≠ 1 → χ^2 = 1 → ∀ x,
      χ x = if conductorGenus hm x = 1 then 1 else -1 := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  intro χ hn hs
  have ho : Odd q := hq.1.odd_of_ne_two (fun h ↦ by subst q; exact (by decide : (2 : ZMod 8) ≠ 5) hq.2)
  have hcard := square_ker_card_le_of_odd_ker (conductorToOrdinary q)
    (ho.of_dvd_nat (conductor_kernel_card_dvd (q := q) (H := ⟨hm⟩)))
  have hker := square_range_eq_genus_kernel (conductorGenus hm) (conductorGenus_range hq hm)
    (hcard.trans (ordinary_two_torsion_bound hm))
  have hv (x) : χ x ^ 2 = 1 := by simpa using DFunLike.congr_fun hs x
  have H (x) (hx : conductorGenus hm x = 1) : χ x = 1 := by
    have h : x ∈ (conductorGenus hm).ker := hx
    rw [← hker] at h
    obtain ⟨y,hy⟩ := h
    rw [← hy, powMonoidHom_apply,map_pow,hv]
  obtain ⟨y,hy⟩ : ∃ y,χ y ≠ 1 := by
    by_contra! h
    exact hn (MonoidHom.ext h)
  have hyg : conductorGenus hm y ≠ 1 := fun h ↦ hy (H y h)
  have hy' := (sq_eq_one_iff.mp (hv y)).resolve_left hy
  intro x
  split_ifs with hx
  · exact H _ hx
  · have he : conductorGenus hm x = conductorGenus hm y :=
      (show ∀ a b : (ZMod 4)ˣ, a ≠ 1 → b ≠ 1 → a = b by decide) _ _ hx hyg
    have hxy := H (x/y) (by rw [map_div,he,div_self'])
    rw [map_div,hy'] at hxy
    exact (div_eq_one_iff_eq (by norm_num : (-1 : ℂ) ≠ 0)).mp hxy

end OMA

namespace OMA

private theorem goodIdealWeight_summable {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    {s : ℝ} (hs : 1 < s) :
    Summable (fun I : coprimeIdeals q ↦ (I.val.absNorm : ℝ)^(-s)) := by
  classical
  apply summable_of_sum_le (c := 10 * mass (squarefreeSupport (splitPrimes q)) s ^ 2)
    (fun _ ↦ by positivity)
  intro F
  have he := ideal_sum_euler_bound hm hs (F.image Subtype.val) (by
    rintro _ hi; obtain ⟨I,_,rfl⟩ := Finset.mem_image.mp hi; exact coprimeIdeal_ne_zero I)
  simpa only [Finset.sum_image (f := fun I : Ideal (Order q) ↦ (I.absNorm : ℝ)^(-s))
    Subtype.val_injective.injOn] using he

private theorem norm_character_one {G : Type*} [Group G] [Finite G] (χ : G →* ℂ) (x : G) :
    ‖χ x‖ = 1 := by
  have he := congrArg (fun g ↦ ‖χ g‖) (pow_card_eq_one' (x := x))
  simp only [map_pow,norm_pow,map_one,norm_one] at he
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one Nat.card_pos.ne').mp (he.trans (one_pow _).symm)

noncomputable def heckeTerm {q : ℕ} [Fact q.Prime] (χ : ConductorClass q →* ℂ) (s : ℝ) :
    coprimeIdeals q →* ℂ :=
  (χ.comp (conductorMk q)) * (Complex.ofRealHom.toMonoidHom.comp
    ((normWeight (q := q) s).comp (coprimeIdeals q).subtype))

noncomputable def heckeSeries {q : ℕ} [Fact q.Prime] (χ : ConductorClass q →* ℂ) (s : ℝ) : ℂ :=
  ∑' I,heckeTerm χ s I

theorem heckeEulerProduct {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (χ : ConductorClass q →* ℂ) {s : ℝ} (hs : 1 < s) :
    HasProd (fun P : ConductorPrime (q := q) ↦ (1-heckeTerm χ s P.val)⁻¹) (heckeSeries χ s) := by
  let : Fact ((q : ZMod 4) = 1) := ⟨hm⟩
  let := conductorCommGroup hm
  let := conductor_finite (q := q)
  apply conductorEulerProduct
  apply (goodIdealWeight_summable hm hs).congr
  intro I
  change _ = ‖χ (conductorMk q I) * ((I.val.absNorm : ℝ)^(-s) : ℝ)‖
  rw [norm_mul,norm_character_one,one_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity)]

theorem heckeSeries_eq_classSeries {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ (χ : ConductorClass q →* ℂ) (s : ℝ), 1 < s →
      heckeSeries χ s = LSeries (classWeightedCoeff χ) s := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro χ s hs
  let W (I : coprimeIdeals q) : ℝ := (I.val.absNorm : ℝ)^(-s)
  have H : Summable W := goodIdealWeight_summable hm hs
  have ht : Summable (fun I ↦ heckeTerm χ s I) := H.of_norm_bounded fun I ↦ by
    change ‖χ (conductorMk q I) * (W I : ℂ)‖ ≤ W I
    rw [norm_mul,norm_character_one,one_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [W]; positivity)]
  have hclass (C : ConductorClass q) :
      ∑' I : ClassIdeals C, (W I.val : ℂ) = LSeries (fun n ↦ (classCoefficient C n : ℂ)) s := by
    have hsum : Summable (fun I : ClassIdeals C ↦ (W I.val : ℂ)) :=
      Complex.ofRealCLM.summable (H.subtype _)
    have hf := hsum.hasSum.tsum_fiberwise classIdealNorm
    refine hf.tsum_eq.symm.trans (tsum_congr fun n ↦ ?_)
    let U := {I : ClassIdeals C // classIdealNorm I = n}
    let : Finite U := classNorm_finite C n
    let : Fintype U := Fintype.ofFinite _
    change ∑' I : U, (W I.val.val : ℂ) = _
    have he (I : U) : W I.val.val = (n : ℝ)^(-s) := congrArg (fun k : ℕ ↦ (k : ℝ)^(-s)) I.property
    rw [tsum_congr fun I ↦ congrArg Complex.ofReal (he I),tsum_fintype,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,← Nat.card_eq_fintype_card]
    rw [LSeries.term_of_ne_zero' (by exact_mod_cast (by linarith : s ≠ 0))]
    change (classCoefficient C n : ℂ) * _ = _
    rw [Real.rpow_neg (Nat.cast_nonneg _),Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_natCast,div_eq_mul_inv]
  have he := ht.hasSum.tsum_fiberwise (conductorMk q)
  rw [heckeSeries,← he.tsum_eq,tsum_fintype]
  have hg : classWeightedCoeff (χ : ConductorClass q → ℂ) =
      ∑ C : ConductorClass q, χ C • (fun n ↦ (classCoefficient C n : ℂ)) := by
    funext n; simp [classWeightedCoeff]
  rw [hg,LSeries_sum (fun C _ ↦ (classCoefficient_summable hq hm C s hs).smul _)]
  apply Finset.sum_congr rfl
  intro C _
  rw [LSeries_smul,← hclass,← tsum_mul_left]
  change ∑' I : ClassIdeals C, _ = ∑' I : ClassIdeals C, _
  apply tsum_congr
  intro I
  change χ (conductorMk q I.val) * _ = _
  rw [I.property]
  rfl

end OMA

namespace OMA

open Complex in
private lemma log_factor_positive {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    0 ≤ 3 * (-log (1-a)).re + 4 * (-log (1-a*z)).re + (-log (1-a*z^2)).re := by
  have h₀ : ‖(a : ℂ)‖ < 1 := by simpa [Complex.norm_of_nonneg ha,abs_of_nonneg ha] using ha'
  have h₁ : ‖(a : ℂ)*z‖ < 1 := by rwa [norm_mul,hz,mul_one]
  have h₂ : ‖(a : ℂ)*z^2‖ < 1 := by rwa [norm_mul,norm_pow,hz,one_pow,mul_one]
  rw [← (((hasSum_re (hasSum_taylorSeries_neg_log h₀)).mul_left 3).add
    ((hasSum_re (hasSum_taylorSeries_neg_log h₁)).mul_left 4) |>.add
    (hasSum_re (hasSum_taylorSeries_neg_log h₂))).tsum_eq]
  apply tsum_nonneg
  intro n
  simp only [← ofReal_pow,div_natCast_re,ofReal_re,mul_pow,mul_re,ofReal_im,zero_mul,sub_zero]
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  · simp only [← mul_div_assoc,← add_div]
    refine div_nonneg ?_ n.cast_nonneg
    rw [← pow_mul,pow_mul',sq,mul_re,← sq,← sq,← sq_norm_sub_sq_re,norm_pow,hz]
    simp only [one_pow]
    nlinarith [show 0 ≤ 2*a^n*((z^n).re+1)^2 by positivity]

private lemma modulus_factor_positive {a : ℝ} (ha : 0 ≤ a) (ha' : a < 1)
    {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖(1-(a : ℂ))⁻¹‖^3 * ‖(1-(a : ℂ)*z)⁻¹‖^4 * ‖(1-(a : ℂ)*z^2)⁻¹‖ := by
  let u := 1-(a : ℂ)
  let v := 1-(a : ℂ)*z
  let w := 1-(a : ℂ)*z^2
  have hnorm (x : ℂ) (hx : ‖x‖ < 1) : 1-x ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ by rw [← h,norm_one] at hx; exact hx.false
  have hu : u ≠ 0 := hnorm _ (by simpa [Complex.norm_of_nonneg ha,abs_of_nonneg ha] using ha')
  have hv : v ≠ 0 := hnorm _ (by simpa [norm_mul,hz,Complex.norm_of_nonneg ha,abs_of_nonneg ha] using ha')
  have hw : w ≠ 0 := hnorm _ (by simpa [norm_mul,norm_pow,hz,Complex.norm_of_nonneg ha,abs_of_nonneg ha] using ha')
  have h := Real.one_le_exp_iff.mpr (log_factor_positive ha ha' hz)
  change 1 ≤ Real.exp (3*(-Complex.log u).re + 4*(-Complex.log v).re + (-Complex.log w).re) at h
  change 1 ≤ ‖u⁻¹‖^3 * ‖v⁻¹‖^4 * ‖w⁻¹‖
  rw [Real.exp_add,Real.exp_add,show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
    show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,Real.exp_nat_mul,Real.exp_nat_mul,
    ← Complex.norm_exp,← Complex.norm_exp,← Complex.norm_exp] at h
  simpa only [Complex.exp_neg,Complex.exp_log hu,Complex.exp_log hv,Complex.exp_log hw] using h

theorem hecke_three_four_one {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (χ : ConductorClass q →* ℂ) {s : ℝ} (hs : 1 < s) :
    1 ≤ ‖heckeSeries (q := q) 1 s‖^3 * ‖heckeSeries χ s‖^4 * ‖heckeSeries (χ^2) s‖ := by
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  have H := (((heckeEulerProduct hm 1 hs).norm.pow 3).mul ((heckeEulerProduct hm χ hs).norm.pow 4)).mul
    (heckeEulerProduct hm (χ^2) hs).norm
  apply ge_of_tendsto H
  apply Eventually.of_forall
  intro F
  apply Finset.one_le_prod
  intro p _
  let a := (p.val.val.absNorm : ℝ)^(-s)
  let z := χ (conductorMk q p.val)
  have hn : 1 < p.val.val.absNorm := by
    have h₁ := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
      (mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero p.val))
    have h₂ : p.val.val.absNorm ≠ 1 := fun h ↦ p.property.not_isUnit
      (by simpa [Ideal.isUnit_iff] using Ideal.absNorm_eq_one_iff.mp h)
    omega
  have h := modulus_factor_positive (a := a) (by dsimp [a]; positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (by linarith))
    (norm_character_one χ (conductorMk q p.val))
  change 1 ≤ ‖(1 - (1 : ℂ)*a)⁻¹‖^3 * ‖(1-z*a)⁻¹‖^4 * ‖(1-z^2*a)⁻¹‖
  simpa only [one_mul,mul_comm (a : ℂ)] using h

end OMA

namespace OMA

private lemma character_sum_zero {G : Type*} [Group G] [Fintype G] (χ : G →* ℂ) (hn : χ ≠ 1) :
    ∑ x,χ x = 0 := by
  obtain ⟨y,hy⟩ : ∃ y,χ y ≠ 1 := by by_contra! h; exact hn (MonoidHom.ext h)
  have h : ∑ x,χ (y*x) = ∑ x,χ x :=
    Fintype.sum_bijective _ (Group.mulLeft_bijective y) _ _ fun _ ↦ rfl
  simp only [map_mul,← Finset.mul_sum] at h
  exact eq_zero_of_mul_eq_self_left hy h

private lemma hecke_total_residue {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    Tendsto (fun s : ℝ ↦ ((s : ℂ)-1)*heckeSeries (q := q) 1 s) (𝓝[>] 1)
      (𝓝 ((Nat.card (ConductorClass q) : ℂ)*conductorDensity hm)) := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  have hh := tendsto_finsetSum Finset.univ (fun C _ ↦ classSeries_residue hq hm C)
  simp only [Finset.sum_const,Finset.card_univ,← Nat.card_eq_fintype_card,nsmul_eq_mul] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [heckeSeries_eq_classSeries hq hm 1 s hs,← Finset.mul_sum]
  congr 1
  have he : classWeightedCoeff (1 : ConductorClass q →* ℂ) =
      ∑ C : ConductorClass q, (fun n ↦ (classCoefficient C n : ℂ)) := by
    funext n; simp [classWeightedCoeff]
  rw [he,LSeries_sum (fun C _ ↦ classCoefficient_summable hq hm C s hs)]

private theorem hecke_slope_at_zero {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ χ : ConductorClass q →* ℂ, χ ≠ 1 → abelContinuation (classWeightedCoeff χ) 1 = 0 →
    Tendsto (fun s : ℝ ↦ heckeSeries χ s / ((s : ℂ)-1)) (𝓝[>] 1)
      (𝓝 (deriv (abelContinuation (classWeightedCoeff χ)) 1)) := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro χ hne hzero
  let A (ψ : ConductorClass q →* ℂ) := abelContinuation (classWeightedCoeff ψ)
  have hyp (ψ : ConductorClass q →* ℂ) (hψ : ψ ≠ 1) :=
    classWeighted_continuation hq hm ψ (character_sum_zero ψ hψ)
  have hone : (1/2 : ℝ) < (1 : ℂ).re := by norm_num
  have hd := (hyp χ hne).1 1 hone
  have ht : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hs : s ≠ (1 : ℝ))
  have h₁ : Tendsto (fun s : ℝ ↦ heckeSeries χ s / ((s : ℂ)-1)) (𝓝[>] 1)
      (𝓝 (deriv (A χ) 1)) := by
    apply (hd.hasDerivAt.tendsto_slope.comp ht).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    change slope (A χ) 1 (s : ℂ) = _
    rw [slope_def_field,show A χ 1 = 0 from hzero,sub_zero]
    dsimp only [A]
    rw [(hyp χ hne).2 s hs,heckeSeries_eq_classSeries hq hm χ s hs]
  exact h₁

theorem hecke_nonreal_nonvanishing {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ χ : ConductorClass q →* ℂ, χ^2 ≠ 1 → abelContinuation (classWeightedCoeff χ) 1 ≠ 0 := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro χ hχ hzero
  let A (ψ : ConductorClass q →* ℂ) := abelContinuation (classWeightedCoeff ψ)
  have hyp (ψ : ConductorClass q →* ℂ) (hψ : ψ ≠ 1) :=
    classWeighted_continuation hq hm ψ (character_sum_zero ψ hψ)
  have hne : χ ≠ 1 := fun he ↦ hχ (by simp [he])
  have hone : (1/2 : ℝ) < (1 : ℂ).re := by norm_num
  have ht : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝[≠] 1) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with s hs
    change (s : ℂ) ≠ 1
    exact_mod_cast (ne_of_gt hs : s ≠ (1 : ℝ))
  have h₁ := hecke_slope_at_zero hq hm χ hne hzero
  have h₂ : Tendsto (heckeSeries (χ^2)) (𝓝[>] (1 : ℝ)) (𝓝 (A (χ^2) 1)) := by
    apply (((hyp (χ^2) hχ).1 1 hone).continuousAt.tendsto.comp (ht.mono_right nhdsWithin_le_nhds)).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact ((hyp (χ^2) hχ).2 s hs).trans (heckeSeries_eq_classSeries hq hm _ s hs).symm
  have hx : Tendsto (fun s : ℝ ↦ (s : ℂ)-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (ht.mono_right nhdsWithin_le_nhds).sub_const (1 : ℂ)
  have hlim := ((((hecke_total_residue hq hm).pow 3).mul (h₁.pow 4)).mul h₂).mul hx
  rw [mul_zero] at hlim
  have H : Tendsto (fun s : ℝ ↦ heckeSeries (q := q) 1 s ^ 3 * heckeSeries χ s ^ 4 *
      heckeSeries (χ^2) s) (𝓝[>] 1) (𝓝 0) := by
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hz : (s : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hs))
    change (((s : ℂ)-1)*_)^3 * (_/((s : ℂ)-1))^4 * _ * ((s : ℂ)-1) = _
    field_simp
  have hk := ge_of_tendsto H.norm (show ∀ᶠ s in 𝓝[>] (1 : ℝ), (1 : ℝ) ≤
      ‖heckeSeries (q := q) 1 s ^ 3 * heckeSeries χ s ^ 4 * heckeSeries (χ^2) s‖ by
    filter_upwards [self_mem_nhdsWithin] with s hs
    simpa only [norm_mul,norm_pow] using hecke_three_four_one hm χ hs)
  norm_num at hk

end OMA

namespace OMA

private lemma conductorPrime_one_lt {q : ℕ} [Fact q.Prime] (P : ConductorPrime (q := q)) :
    1 < P.val.val.absNorm := by
  have h₁ := Ideal.absNorm_ne_zero_iff_mem_nonZeroDivisors.mpr
    (mem_nonZeroDivisors_of_ne_zero (coprimeIdeal_ne_zero P.val))
  have h₂ : P.val.val.absNorm ≠ 1 := fun h ↦ P.property.not_isUnit
    (by simpa [Ideal.isUnit_iff] using Ideal.absNorm_eq_one_iff.mp h)
  omega

private noncomputable def splitPrimeIdeal {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (p : Nat.Primes) (hp : p.val ∈ splitPrimes q) : ConductorPrime (q := q) :=
  ⟨splitIdeal hm p.val,(Ideal.prime_iff_isPrime (coprimeIdeal_ne_zero _)).mpr
    (Ideal.isPrime_of_irreducible_absNorm ((splitIdeal_norm hm hp).symm ▸ p.prop))⟩

private theorem abundant_quadratic_kernel {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (hm : (q : ZMod 4) = 1) (B : ℝ), ∃ E : Finset (ConductorPrime (q := q)),
      (∀ P ∈ E, conductorGenus hm (conductorMk q P.val) = 1) ∧
      B < ∑ P ∈ E,(P.val.val.absNorm : ℝ)⁻¹ := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm B
  have hq₂ : q ≠ 2 := by rintro rfl; exact (by decide : (2 : ZMod 8) ≠ 5) hq.2
  have hc : Nat.Coprime 4 q := ((Nat.coprime_primes Nat.prime_two hq.1).2 hq₂.symm).pow_left 2
  let e := ZMod.chineseRemainder hc
  obtain ⟨F,hF,hB⟩ := large_prime_class (1 : ZMod (4*q)) isUnit_one B
  have hpair (p : F) : (p.val.val : ZMod 4) = 1 ∧ (p.val.val : ZMod q) = 1 := by
    have h := congrArg e (hF p.val p.property)
    rw [map_natCast,map_one] at h
    exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩
  have hsplit (p : F) : p.val.val ∈ splitPrimes q := by
    have h := (hpair p).2
    have hn : p.val.val ≠ q := by intro he; simp [he] at h
    exact (split_criterion hq₂ p.val (hpair p).1 hn).mpr (by rw [h,map_one])
  let f (p : F) := splitPrimeIdeal hm p.val (hsplit p)
  have hnorm (p : F) : (f p).val.val.absNorm = p.val.val := splitIdeal_norm hm (hsplit p)
  have hinj : Function.Injective f := fun a b h ↦ Subtype.ext (Subtype.ext
    ((hnorm a).symm.trans ((congrArg (fun P : ConductorPrime (q := q) ↦ P.val.val.absNorm) h).trans (hnorm b))))
  refine ⟨Finset.univ.image f,?_,?_⟩
  · intro P hP
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp hP
    apply Units.ext
    change ((f p).val.val.absNorm : ZMod 4) = 1
    rw [hnorm]
    exact (hpair p).1
  · rw [Finset.sum_image hinj.injOn]
    simp_rw [hnorm]
    exact (Finset.sum_coe_sort F (fun p : Nat.Primes ↦ (p.val : ℝ)⁻¹)) ▸ hB

private theorem hecke_quadratic_product_lower {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (χ : ConductorClass q →* ℂ) (hχ : χ^2 = 1) (E : Finset (ConductorPrime (q := q)))
    (hE : ∀ P ∈ E,χ (conductorMk q P.val) = 1) {s : ℝ} (hs : 1 < s) :
    1 + ∑ P ∈ E,(P.val.val.absNorm : ℝ)^(-s) ≤
      ‖heckeSeries (q := q) 1 s‖ * ‖heckeSeries χ s‖ := by
  classical
  let w (P : ConductorPrime (q := q)) := (P.val.val.absNorm : ℝ)^(-s)
  let f (P : ConductorPrime (q := q)) := ‖(1-heckeTerm (1 : ConductorClass q →* ℂ) s P.val)⁻¹‖ *
    ‖(1-heckeTerm χ s P.val)⁻¹‖
  have local_bound (P : ConductorPrime (q := q)) :
      (if P ∈ E then 1+w P else 1) ≤ f P := by
    have ha : 0 ≤ w P := by dsimp [w]; positivity
    have hb : w P < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast conductorPrime_one_lt P) (by linarith)
    have hz : χ (conductorMk q P.val) ^ 2 = 1 := by simpa using DFunLike.congr_fun hχ (conductorMk q P.val)
    change _ ≤ ‖(1-(1 : ℂ)*(w P))⁻¹‖ * ‖(1-χ (conductorMk q P.val)*(w P))⁻¹‖
    rw [one_mul]
    rcases sq_eq_one_iff.mp hz with he | he
    · rw [he,one_mul,← Complex.ofReal_one,← Complex.ofReal_sub,norm_inv,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hb.le)]
      have hh : 1+w P ≤ (1-w P)⁻¹ := by
        rw [inv_eq_one_div,le_div_iff₀ (sub_pos.mpr hb)]; nlinarith [sq_nonneg (w P)]
      have h₁ : 1 ≤ (1-w P)⁻¹ := by linarith
      split <;> nlinarith [mul_nonneg ((sub_nonneg.mpr h₁)) (inv_nonneg.mpr (sub_nonneg.mpr hb.le))]
    · have hn : P ∉ E := fun h ↦ (by norm_num : (1 : ℂ) ≠ -1) ((hE _ h).symm.trans he)
      rw [if_neg hn,he,neg_one_mul,sub_neg_eq_add,← Complex.ofReal_one,← Complex.ofReal_sub,
        ← Complex.ofReal_add,norm_inv,norm_inv,Complex.norm_real,Complex.norm_real,
        Real.norm_of_nonneg (sub_nonneg.mpr hb.le),Real.norm_of_nonneg (by linarith),← mul_inv]
      rw [inv_eq_one_div,le_div_iff₀ (mul_pos (sub_pos.mpr hb) (by linarith))]
      nlinarith [sq_nonneg (w P)]
  apply ge_of_tendsto (((heckeEulerProduct hm 1 hs).norm).mul (heckeEulerProduct hm χ hs).norm)
  filter_upwards [eventually_ge_atTop E] with F hF
  calc
    _ ≤ ∏ P ∈ E,(1+w P) := one_add_sum_le_prod E w (fun P ↦ by dsimp [w]; positivity)
    _ = ∏ P ∈ F,(if P ∈ E then 1+w P else 1) := by rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr hF]
    _ ≤ ∏ P ∈ F,f P := Finset.prod_le_prod (fun P _ ↦ by split <;> first | exact zero_le_one | exact add_nonneg zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)) (fun P _ ↦ local_bound P)

end OMA

namespace OMA

theorem hecke_nonvanishing {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductor_finite (q := q) (H := ⟨hm⟩)
    letI := Fintype.ofFinite (ConductorClass q)
    ∀ χ : ConductorClass q →* ℂ, χ ≠ 1 → abelContinuation (classWeightedCoeff χ) 1 ≠ 0 := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro χ hn hz
  by_cases hχ : χ^2 = 1
  · have hh := ((hecke_total_residue hq hm).mul (hecke_slope_at_zero hq hm χ hn hz)).norm
    let M := ‖(Nat.card (ConductorClass q) : ℂ)*conductorDensity hm *
      deriv (abelContinuation (classWeightedCoeff χ)) 1‖+1
    have hlt := hh.eventually_lt_const (show _ < M by dsimp [M]; linarith)
    obtain ⟨E,hE,hB⟩ := abundant_quadratic_kernel hq hm M
    have hcont : ContinuousAt (fun s : ℝ ↦ ∑ P ∈ E,(P.val.val.absNorm : ℝ)^(-s)) 1 := by
      apply Continuous.continuousAt
      exact continuous_finsetSum E fun P _ ↦ (Real.continuous_const_rpow
        (by exact_mod_cast ((Nat.zero_lt_of_lt (conductorPrime_one_lt P)).ne') : (P.val.val.absNorm : ℝ) ≠ 0)).comp continuous_neg
    have hl := hcont.continuousWithinAt (s := Set.Ioi 1) |>.eventually_const_lt
      (show M < ∑ P ∈ E,(P.val.val.absNorm : ℝ)^(-(1 : ℝ)) by simpa only [Real.rpow_neg_one] using hB)
    obtain ⟨s,hl,hs,hs₁⟩ := (hl.and (hlt.and self_mem_nhdsWithin)).exists
    have hsx : 1 < s := hs₁
    have hne : (s : ℂ)-1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (ne_of_gt hsx))
    change ‖(((s : ℂ)-1)*heckeSeries (q := q) 1 s)*(heckeSeries χ s/((s : ℂ)-1))‖ < M at hs
    rw [show (((s : ℂ)-1)*heckeSeries (q := q) 1 s)*(heckeSeries χ s/((s : ℂ)-1)) =
      heckeSeries (q := q) 1 s * heckeSeries χ s by field_simp,norm_mul] at hs
    have lower := hecke_quadratic_product_lower hm χ hχ E (fun P h ↦
      (conductor_unique_quadratic hq hm χ hn hχ _).trans (if_pos (hE _ h))) hsx
    linarith
  · exact hecke_nonreal_nonvanishing hq hm χ hχ hz

end OMA

namespace OMA

noncomputable def primeClassSeries {q : ℕ} [Fact q.Prime] (χ : ConductorClass q →* ℂ) (s : ℝ) : ℂ :=
  ∑' P : ConductorPrime (q := q), heckeTerm χ s P.val

theorem log_hecke_prime_error {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (χ : ConductorClass q →* ℂ) {s : ℝ} (hs : 1 < s) :
    |Real.log ‖heckeSeries χ s‖ - (primeClassSeries χ s).re| ≤
      ∑' P : ConductorPrime (q := q),(P.val.val.absNorm : ℝ)^(-(2 : ℝ)) := by
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let W (t : ℝ) (P : ConductorPrime (q := q)) := (P.val.val.absNorm : ℝ)^(-t)
  let z (P : ConductorPrime (q := q)) := heckeTerm χ s P.val
  let l (P : ConductorPrime (q := q)) := Complex.log (1-z P)⁻¹
  have hW {t : ℝ} (ht : 1 < t) : Summable (W t) :=
    (goodIdealWeight_summable hm ht).subtype _
  have hz (P) : ‖z P‖ = W s P := by
    change ‖χ (conductorMk q P.val) * ((W s P : ℝ) : ℂ)‖ = W s P
    rw [norm_mul,norm_character_one,one_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [W]; positivity)]
  have hzsum : Summable (fun P ↦ ‖z P‖) := (hW hs).congr fun P ↦ (hz P).symm
  have hp (P : ConductorPrime (q := q)) : 1 < (P.val.val.absNorm : ℝ) := by exact_mod_cast conductorPrime_one_lt P
  have hhalf (P) : ‖z P‖ ≤ 1/2 := by
    rw [hz]
    calc
      W s P ≤ (P.val.val.absNorm : ℝ)^(-(1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le (hp P).le (by linarith)
      _ ≤ 1/2 := by rw [Real.rpow_neg_one,inv_eq_one_div]; gcongr; exact_mod_cast conductorPrime_one_lt P
  have hsq (P) : ‖z P‖^2 ≤ W 2 P := by
    rw [hz]
    dsimp only [W]
    rw [← Real.rpow_mul_natCast (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le (hp P).le
    norm_num; linarith
  have err (P) : ‖l P-z P‖ ≤ W 2 P := by
    have h := Complex.norm_log_one_sub_inv_sub_self_le ((hhalf P).trans_lt (by norm_num))
    have h₂ : (1-‖z P‖)⁻¹ ≤ 2 := by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith [hhalf P])]
      linarith [hhalf P]
    exact h.trans (le_trans (by nlinarith [mul_le_mul_of_nonneg_left h₂ (sq_nonneg ‖z P‖)] :
      ‖z P‖^2 * (1-‖z P‖)⁻¹ / 2 ≤ ‖z P‖^2) (hsq P))
  have hnorm := (hW (t := 2) (by norm_num)).of_nonneg_of_le (fun P ↦ norm_nonneg (l P-z P)) err
  have hl : Summable l := (hnorm.of_norm.add hzsum.of_norm).congr fun P ↦ sub_add_cancel _ _
  have hne (P) : 1-z P ≠ 0 := sub_ne_zero.mpr fun he ↦ by
    have ht := hhalf P; rw [← he,norm_one] at ht; norm_num at ht
  have he : Complex.exp (∑' P,l P) = heckeSeries χ s := by
    apply (hl.hasSum.cexp.congr_fun (g := fun P ↦ (1-z P)⁻¹) (fun P ↦ ?_)).unique (heckeEulerProduct hm χ hs)
    exact (Complex.exp_log (inv_ne_zero (hne P))).symm
  rw [← he,Complex.norm_exp,Real.log_exp]
  change |(∑' P,l P).re - (∑' P,z P).re| ≤ _
  rw [← Complex.sub_re,← hl.tsum_sub hzsum.of_norm]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hnorm).trans
    (hnorm.tsum_le_tsum err (hW (by norm_num))))

end OMA

namespace OMA

private theorem hecke_prime_bounded {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ (_hm : (q : ZMod 4) = 1) (χ : ConductorClass q →* ℂ), χ ≠ 1 →
      ∃ B : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), |(primeClassSeries χ s).re| ≤ B := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm χ hχ
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  let a := abelContinuation (classWeightedCoeff χ) 1
  have ha : a ≠ 0 := hecke_nonvanishing hq hm χ hχ
  have hyp := classWeighted_continuation hq hm χ (character_sum_zero χ hχ)
  have ht : Tendsto (heckeSeries χ) (𝓝[>] (1 : ℝ)) (𝓝 a) := by
    have hcast : Tendsto (fun s : ℝ ↦ (s : ℂ)) (𝓝[>] 1) (𝓝 1) :=
      Complex.continuous_ofReal.continuousWithinAt.tendsto
    apply (((hyp.1 1 (by norm_num)).continuousAt.tendsto).comp hcast).congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hyp.2 s hs).trans (heckeSeries_eq_classSeries hq hm χ s hs).symm
  have hh := (ht.norm.log (norm_ne_zero_iff.mpr ha)).abs
  let K := ∑' P : ConductorPrime (q := q),(P.val.val.absNorm : ℝ)^(-(2 : ℝ))
  refine ⟨|Real.log ‖a‖|+1+K,?_⟩
  filter_upwards [hh.eventually_lt_const (show |Real.log ‖a‖| < |Real.log ‖a‖|+1 by linarith),
    self_mem_nhdsWithin] with s hs hs'
  have he := log_hecke_prime_error hm χ hs'
  change |Real.log ‖heckeSeries χ s‖| < _ at hs
  change |_ - _| ≤ K at he
  exact le_trans (by simpa [sub_add_cancel] using
    (abs_sub_le ((primeClassSeries χ s).re) (Real.log ‖heckeSeries χ s‖) 0))
    (by rw [abs_sub_comm] at he; linarith)

private theorem principal_prime_unbounded {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ _hm : (q : ZMod 4) = 1,
    Tendsto (fun s ↦ (primeClassSeries (q := q) 1 s).re) (𝓝[>] (1 : ℝ)) atTop := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let C := ‖(Nat.card (ConductorClass q) : ℂ)*conductorDensity hm‖
  have hC : 0 < C := norm_pos_iff.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
    (Complex.ofReal_ne_zero.mpr (conductorDensity_pos hm).ne'))
  let K := ∑' P : ConductorPrime (q := q),(P.val.val.absNorm : ℝ)^(-(2 : ℝ))
  apply tendsto_atTop.mpr
  intro B
  have h₁ := (hecke_total_residue hq hm).norm.eventually_const_lt (show C/2 < C by linarith)
  have ht : Tendsto (fun s : ℝ ↦ (s-1)*Real.exp (B+K)) (𝓝[>] 1) (𝓝 0) := by
    have h : ContinuousAt (fun s : ℝ ↦ (s-1)*Real.exp (B+K)) 1 := by fun_prop
    simpa using h.continuousWithinAt (s := Set.Ioi 1) |>.tendsto
  filter_upwards [h₁,ht.eventually_lt_const (half_pos hC),self_mem_nhdsWithin] with s h₁ h₂ hs
  have hp : 0 < s-1 := sub_pos.mpr hs
  have he : ‖(s : ℂ)-1‖ = s-1 := by rw [← Complex.ofReal_one,← Complex.ofReal_sub,Complex.norm_real,Real.norm_of_nonneg hp.le]
  change C/2 < ‖((s : ℂ)-1)*heckeSeries (q := q) 1 s‖ at h₁
  rw [norm_mul,he] at h₁
  have hx := lt_of_mul_lt_mul_left (h₂.trans h₁) hp.le
  have hl := Real.log_lt_log (Real.exp_pos _) hx
  rw [Real.log_exp] at hl
  have herr := log_hecke_prime_error hm (1 : ConductorClass q →* ℂ) hs
  change |_ - _| ≤ K at herr
  linarith [(abs_le.mp herr).2]

private theorem real_character_orthogonality {A : Type*} [AddCommGroup A] [Fintype A]
    [DecidableEq A] (b x : A) :
    2*∑ χ : AddChar A ℂ,(χ b).re*(χ x).re =
      (if x = b then (Fintype.card A : ℝ) else 0) + (if x = -b then (Fintype.card A : ℝ) else 0) := by
  classical
  have local_eq (χ : AddChar A ℂ) : 2*((χ b).re*(χ x).re) = (χ (x + -b)).re + (χ (x+b)).re := by
    rw [χ.map_add_eq_mul,χ.map_add_eq_mul,χ.map_neg_eq_conj,Complex.mul_re,Complex.mul_re,
      Complex.conj_re,Complex.conj_im]
    ring
  rw [Finset.mul_sum,Finset.sum_congr rfl (fun χ _ ↦ local_eq χ),Finset.sum_add_distrib,
    ← Complex.re_sum,← Complex.re_sum,AddChar.sum_apply_eq_ite,AddChar.sum_apply_eq_ite]
  by_cases h : x = b <;> by_cases h' : x = -b <;>
    simp [← sub_eq_add_neg,sub_eq_zero,add_eq_zero_iff_eq_neg,h,h',apply_ite Complex.re]

end OMA

namespace OMA

theorem large_symmetric_prime_ideals {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductorCommGroup hm
    ∀ (b : ConductorClass q) (B : ℝ), ∃ E : Finset (ConductorPrime (q := q)),
      (∀ P ∈ E, conductorMk q P.val = b ∨ conductorMk q P.val = b⁻¹) ∧
      B < ∑ P ∈ E,(P.val.val.absNorm : ℝ)⁻¹ := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  let := conductor_finite (q := q) (H := ⟨hm⟩)
  let := Fintype.ofFinite (ConductorClass q)
  intro b B
  by_contra! H
  let A := Additive (ConductorClass q)
  let X := AddChar A ℂ
  let u (χ : X) := (χ (Additive.ofMul b)).re
  let T (s : ℝ) := ∑ χ : X,u χ*(primeClassSeries χ.toMonoidHom s).re
  let h : ℝ := Fintype.card A
  let tag (P : ConductorPrime (q := q)) := conductorMk q P.val = b ∨ conductorMk q P.val = b⁻¹
  have Hu (χ : X) : |u χ| ≤ 1 := (Complex.abs_re_le_norm _).trans_eq (χ.norm_apply _)
  have bound (s : ℝ) (hs : 1 < s) : T s ≤ h*B := by
    let W (P : ConductorPrime (q := q)) := (P.val.val.absNorm : ℝ)^(-s)
    have HW (χ : X) : Summable (fun P : ConductorPrime (q := q) ↦ heckeTerm χ.toMonoidHom s P.val) := by
      apply ((goodIdealWeight_summable hm hs).subtype _).of_norm_bounded
      intro P
      change ‖χ (Additive.ofMul (conductorMk q P.val)) * (W P : ℂ)‖ ≤ W P
      rw [norm_mul,χ.norm_apply,one_mul,Complex.norm_real,Real.norm_of_nonneg (by dsimp [W]; positivity)]
    have ht := tendsto_finsetSum (Finset.univ : Finset X) (fun χ _ ↦
      (Complex.hasSum_re (HW χ).hasSum).const_mul (u χ))
    apply le_of_tendsto ht
    apply Eventually.of_forall
    intro F
    change ∑ χ : X, u χ * ∑ P ∈ F, (heckeTerm χ.toMonoidHom s P.val).re ≤ _
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have point (P : ConductorPrime (q := q)) :
        ∑ χ : X,u χ*(heckeTerm χ.toMonoidHom s P.val).re ≤
        h*(if tag P then (P.val.val.absNorm : ℝ)⁻¹ else 0) := by
      let x := Additive.ofMul (conductorMk q P.val)
      have he (χ : X) : (heckeTerm χ.toMonoidHom s P.val).re = (χ x).re * W P := by
        change (χ x * (W P : ℂ)).re = _
        simp
      simp_rw [he,← mul_assoc,← Finset.sum_mul]
      have ho := real_character_orthogonality (Additive.ofMul b) x
      change 2*∑ χ : X,u χ*(χ x).re = (if conductorMk q P.val = b then h else 0) +
        (if conductorMk q P.val = b⁻¹ then h else 0) at ho
      have hn : 0 ≤ h := by dsimp [h]; positivity
      have ha : 0 ≤ W P := by dsimp [W]; positivity
      have hle : W P ≤ (P.val.val.absNorm : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one]
        exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (conductorPrime_one_lt P).le) (by linarith)
      by_cases hp : tag P
      · rw [if_pos hp]
        apply mul_le_mul _ hle ha hn
        split_ifs at ho <;> linarith
      · have h₁ : conductorMk q P.val ≠ b := fun he ↦ hp (Or.inl he)
        have h₂ : conductorMk q P.val ≠ b⁻¹ := fun he ↦ hp (Or.inr he)
        rw [if_neg h₁,if_neg h₂] at ho
        rw [if_neg hp,show (∑ χ : X,u χ*(χ x).re) = 0 by linarith,zero_mul,mul_zero]
    calc
      _ ≤ ∑ P ∈ F,h*(if tag P then (P.val.val.absNorm : ℝ)⁻¹ else 0) := Finset.sum_le_sum (fun P _ ↦ point P)
      _ ≤ _ := by
        rw [← Finset.mul_sum,← Finset.sum_filter]
        exact mul_le_mul_of_nonneg_left (H _ fun P hp ↦ (Finset.mem_filter.mp hp).2) (by dsimp [h]; positivity)
  have hb (χ : X) : ∃ k : ℝ, ∀ᶠ s in 𝓝[>] (1 : ℝ), χ ≠ 0 →
      -(u χ*(primeClassSeries χ.toMonoidHom s).re) ≤ k := by
    by_cases hz : χ = 0
    · exact ⟨0,Eventually.of_forall fun _ hn ↦ (hn hz).elim⟩
    have hn : χ.toMonoidHom ≠ 1 := fun he ↦ hz (AddChar.toMonoidHomEquiv.injective (he.trans rfl))
    obtain ⟨k,hk⟩ := hecke_prime_bounded hq hm χ.toMonoidHom hn
    refine ⟨k,?_⟩
    filter_upwards [hk] with s hs _
    calc
      _ ≤ |u χ*(primeClassSeries χ.toMonoidHom s).re| := neg_le_abs _
      _ ≤ k := by rw [abs_mul]; exact (mul_le_mul_of_nonneg_right (Hu χ) (abs_nonneg _)).trans (by simpa using hs)
  choose k hk using hb
  let F := (Finset.univ : Finset X).erase 0
  have hlarge := (principal_prime_unbounded hq hm).eventually_gt_atTop (h*B + ∑ χ ∈ F,k χ)
  obtain ⟨s,hs,hk',hs₁⟩ := (hlarge.and ((eventually_all.mpr hk).and self_mem_nhdsWithin)).exists
  have hsmall := bound s hs₁
  change ∑ χ : X,u χ*(primeClassSeries χ.toMonoidHom s).re ≤ h*B at hsmall
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : X))] at hsmall
  have h0 : u (0 : X) = 1 := rfl
  rw [h0,one_mul] at hsmall
  change ∑ χ ∈ F,u χ*(primeClassSeries χ.toMonoidHom s).re + (primeClassSeries (q := q) 1 s).re ≤ _ at hsmall
  have hlow := Finset.sum_le_sum (s := F) (fun χ hχ ↦ hk' χ (Finset.mem_erase.mp hχ).1)
  rw [Finset.sum_neg_distrib] at hlow
  linarith

end OMA

namespace OMA

private theorem conductor_prime_cases {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (P : ConductorPrime (q := q)) :
    (∃ p : ℕ, P.val.val = Ideal.span {(p : Order q)} ∧ P.val.val.absNorm = p^2) ∨
    (P.val.val.absNorm ∈ splitPrimes q ∧
      (P.val = splitIdeal hm P.val.val.absNorm ∨
       P.val = conjugateCoprimeIdeal hm (splitIdeal hm P.val.val.absNorm))) := by
  rcases primeIdeal_cases hm _ P.property with ⟨p,_,he⟩ | ⟨p,hp,t,ht,he⟩
  · refine Or.inl ⟨p,he,?_⟩
    rw [he]
    simpa [imaginary_norm,pow_two,Int.natAbs_mul] using orderMap_absNorm (q := q) (p : Zsqrtd (-(q : ℤ)))
  · let : Fact p.Prime := ⟨hp⟩
    have hn : P.val.val.absNorm = p := he ▸ rootIdeal_norm hm t ht
    have hc : p.Coprime (2*q) := hn ▸ P.val.property
    have h2 := (Nat.coprime_primes hp Nat.prime_two).mp (Nat.coprime_mul_iff_right.mp hc).1
    have hq := (Nat.coprime_primes hp (Fact.out : q.Prime)).mp (Nat.coprime_mul_iff_right.mp hc).2
    have hz : ((-(q : ℤ)) : ZMod p) ≠ 0 := by
      simp only [Int.cast_natCast,neg_ne_zero]
      exact fun h ↦ hq ((Nat.prime_dvd_prime_iff_eq hp (Fact.out : q.Prime)).mp ((ZMod.natCast_eq_zero_iff ..).mp h))
    have hsplit : p ∈ splitPrimes q := ⟨hp,h2,hq,(legendreSym.eq_one_iff p (by simpa only [Int.cast_neg] using hz)).mpr
      (by simpa using (show IsSquare (-(q : ZMod p)) from ⟨t,ht.symm⟩))⟩
    apply Or.inr
    rw [hn]
    refine ⟨hsplit,?_⟩
    let I := splitIdeal hm p
    let J := conjugateCoprimeIdeal hm I
    have hi : I.val.absNorm = p := splitIdeal_norm hm hsplit
    have hj : J.val.absNorm = p := (conjugateIdeal_norm hm I).trans hi
    have hpI : Prime I.val := (Ideal.prime_iff_isPrime (coprimeIdeal_ne_zero I)).mpr
      (Ideal.isPrime_of_irreducible_absNorm (hi.symm ▸ hp))
    have hpJ : Prime J.val := (Ideal.prime_iff_isPrime (coprimeIdeal_ne_zero J)).mpr
      (Ideal.isPrime_of_irreducible_absNorm (hj.symm ▸ hp))
    have hd : P.val.val ∣ I.val*J.val := by
      change P.val.val ∣ I.val*conjugateIdeal hm I.val
      rw [mul_conjugateIdeal,hi,← hn,← mul_conjugateIdeal hm P.val.val]
      exact dvd_mul_right ..
    exact (P.property.dvd_mul.mp hd).imp
      (fun h ↦ Subtype.ext (associated_iff_eq.mp (P.property.associated_of_dvd hpI h)))
      (fun h ↦ Subtype.ext (associated_iff_eq.mp (P.property.associated_of_dvd hpJ h)))

open scoped Classical in
private theorem conductor_prime_transfer {q : ℕ} [Fact q.Prime] (hm : (q : ZMod 4) = 1)
    (F : Finset (ConductorPrime (q := q))) :
    let N (P : ConductorPrime (q := q)) := P.val.val.absNorm
    let E := (F.image N).filter (· ∈ splitPrimes q)
    (∑ P ∈ F,(N P : ℝ)⁻¹) ≤
    2*(∑ p ∈ E,(p : ℝ)⁻¹) + ∑' n : ℕ,((n : ℝ)^2)⁻¹ := by
  classical
  intro N E
  let D := F.filter (fun P ↦ N P ∈ splitPrimes q)
  let U := F.filter (fun P ↦ N P ∉ splitPrimes q)
  have splitCase (P) (hp : N P ∈ splitPrimes q) : P.val = splitIdeal hm (N P) ∨
      P.val = conjugateCoprimeIdeal hm (splitIdeal hm (N P)) := by
    rcases conductor_prime_cases hm P with ⟨p,_,hn⟩ | he
    · exact (Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2) (hn ▸ hp.choose)).elim
    · exact he.2
  have maps : ∀ P ∈ D,N P ∈ E := fun P hp ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem N (Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2⟩
  have hD : ∑ P ∈ D,(N P : ℝ)⁻¹ ≤ 2 * ∑ p ∈ E,(p : ℝ)⁻¹ := by
    rw [← Finset.sum_fiberwise_of_maps_to maps,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro p _
    let fiber := D.filter (fun P ↦ N P = p)
    let pair : Finset (coprimeIdeals q) := {splitIdeal hm p,conjugateCoprimeIdeal hm (splitIdeal hm p)}
    have sub : fiber.image Subtype.val ⊆ pair := by
      intro I hi
      obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨hd,he⟩ := Finset.mem_filter.mp hP
      have hh := splitCase P (Finset.mem_filter.mp hd).2
      rw [he] at hh
      simpa only [pair,Finset.mem_insert,Finset.mem_singleton] using hh
    have hcard : fiber.card ≤ 2 := calc
      _ = (fiber.image Subtype.val).card := (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ pair.card := Finset.card_le_card sub
      _ ≤ 2 := (Finset.card_insert_le ..).trans (by simp)
    change ∑ P ∈ fiber,(N P : ℝ)⁻¹ ≤ _
    rw [Finset.sum_congr rfl (g := fun _ ↦ (p : ℝ)⁻¹) (fun P hP ↦ by rw [(Finset.mem_filter.mp hP).2]),
      Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
  have rat (P : U) : ∃ p : ℕ, P.val.val.val = Ideal.span {(p : Order q)} ∧ N P.val = p^2 :=
    (conductor_prime_cases hm P.val).resolve_right fun h ↦ (Finset.mem_filter.mp P.property).2 h.1
  choose p hspan hnorm using rat
  have hinj : Function.Injective p := by
    intro a b hab
    exact Subtype.ext (Subtype.ext (Subtype.ext ((hspan a).trans ((hab ▸ hspan b).symm))))
  have hU : ∑ P ∈ U,(N P : ℝ)⁻¹ ≤ ∑' n : ℕ,((n : ℝ)^2)⁻¹ := by
    rw [← Finset.sum_coe_sort]
    calc
      _ = ∑ P : U,((p P : ℝ)^2)⁻¹ := Finset.sum_congr rfl fun P _ ↦ by rw [hnorm,Nat.cast_pow]
      _ = ∑ n ∈ Finset.univ.image p,((n : ℝ)^2)⁻¹ := (Finset.sum_image
        (f := fun n : ℕ ↦ ((n : ℝ)^2)⁻¹) (s := Finset.univ) hinj.injOn).symm
      _ ≤ _ := (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).sum_le_tsum _ fun n _ ↦ by positivity
  have hsum := Finset.sum_filter_add_sum_filter_not F (fun P ↦ N P ∈ splitPrimes q) (fun P ↦ (N P : ℝ)⁻¹)
  rw [← hsum]
  exact add_le_add hD hU

theorem class_reciprocals_unbounded {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1, classReciprocalsUnbounded hm := by
  classical
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  intro b B
  let K := ∑' n : ℕ,((n : ℝ)^2)⁻¹
  obtain ⟨F,hF,hl⟩ := large_symmetric_prime_ideals hq hm b (2*B+K)
  let N (P : ConductorPrime (q := q)) := P.val.val.absNorm
  let E := (F.image N).filter (· ∈ splitPrimes q)
  refine ⟨E,?_,?_⟩
  · intro p hp
    obtain ⟨ha,hp⟩ := Finset.mem_filter.mp hp
    obtain ⟨P,hP,rfl⟩ := Finset.mem_image.mp ha
    refine ⟨hp,?_⟩
    rcases conductor_prime_cases hm P with ⟨p,_,hn⟩ | ⟨_,hI⟩
    · exact (Nat.Prime.not_prime_pow (x := p) (by decide : 2 ≤ 2) (hn ▸ hp.choose)).elim
    · have hc := hF P hP
      change conductorMk q (splitIdeal hm (P.val.val.absNorm)) = b ∨ _ = b⁻¹
      rcases hI with he | he
      · rwa [he] at hc
      · rw [he,conjugateCoprimeIdeal_class] at hc
        exact hc.elim (fun h ↦ Or.inr (inv_eq_iff_eq_inv.mp h)) (fun h ↦ Or.inl (inv_injective h))
  · have he := conductor_prime_transfer hm F
    change ∑ P ∈ F,(N P : ℝ)⁻¹ ≤ 2*∑ p ∈ E,(p : ℝ)⁻¹ + K at he
    change 2*B+K < ∑ P ∈ F,(N P : ℝ)⁻¹ at hl
    linarith

/-- The split rational primes in a conductor class, with either orientation,
have divergent reciprocal mass as the exponent decreases to one. -/
theorem split_class_mass_tendsto {q : ℕ} (hq : GoodPrime q) :
    letI : Fact q.Prime := ⟨hq.1⟩
    ∀ hm : (q : ZMod 4) = 1,
    letI := conductorCommGroup hm
    ∀ b : ConductorClass q, Tendsto (mass {p | p ∈ splitPrimes q ∧
      (conductorMk q (splitIdeal hm p) = b ∨ conductorMk q (splitIdeal hm p) = b⁻¹)})
      (𝓝[>] (1 : ℝ)) atTop := by
  let : Fact q.Prime := ⟨hq.1⟩
  intro hm
  let := conductorCommGroup hm
  intro b
  let S := {p | p ∈ splitPrimes q ∧
    (conductorMk q (splitIdeal hm p) = b ∨ conductorMk q (splitIdeal hm p) = b⁻¹)}
  apply tendsto_atTop.mpr
  intro B
  obtain ⟨E,hE,hB⟩ := class_reciprocals_unbounded hq hm b B
  have hcont : ContinuousAt (fun s : ℝ ↦ ∑ p ∈ E,(p : ℝ)^(-s)) 1 :=
    (continuous_finsetSum E fun p hp ↦ (Real.continuous_const_rpow
      (by exact_mod_cast (hE p hp).1.choose.ne_zero : (p : ℝ) ≠ 0)).comp continuous_neg).continuousAt
  have hlim := hcont.continuousWithinAt (s := Set.Ioi 1) |>.eventually_const_lt
    (show B < ∑ p ∈ E,(p : ℝ)^(-(1 : ℝ)) by simpa only [Real.rpow_neg_one] using hB)
  filter_upwards [hlim,self_mem_nhdsWithin] with s hs hs₁
  apply hs.le.trans
  calc
    _ = ∑ p ∈ E,termOn S s p := Finset.sum_congr rfl fun p hp ↦ by
      rw [termOn,Set.indicator_of_mem (s := S) (hE p hp)]
    _ ≤ _ := (termOn_summable S hs₁).sum_le_tsum E (fun p _ ↦ termOn_nonneg S s p)

theorem represented_lower : ∀ q, GoodPrime q → ∀ᶠ s in 𝓝[>] (1 : ℝ),
      (q : ℝ)^(-(1 : ℝ)/4)/20 ≤ Real.sqrt (s-1)*mass (representedSplits q) s :=
  represented_lower_of_class_reciprocals (fun _ hq ↦ class_reciprocals_unbounded hq)

end OMA

theorem OMA.solution : type_of% @Erdos1081.erdos_1081 :=
  OMA.solution_of_represented_lower OMA.represented_lower
