import FormalConjectures.Wikipedia.ArtinPrimitiveRootsConjecture
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Substantive Reduction of Artin's Conjecture on Primitive Roots, Part II (`ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii.R1`)

Credit: @Cameron-Lyons (incorporating sieve and dyadic estimate techniques from merged Apache-2.0
conditional Artin proofs by @pyaf and @marcusbuffett in `open-math-agents`)

This file establishes Hooley's four-regime multiplicative-order sieve and inclusion–exclusion
decomposition for the unconditional second half of Artin's conjecture on primitive roots:

1. **Arithmetic non-degeneracy of Artin bases (`artin_base_nondegenerate`, `non_div_primes_hasDensity_one`)**:
   under `a = a_0 * b ^ 2`, `∀ n m, m ≠ 1 → a ≠ n ^ m`, `Squarefree a_0`, and `¬ a_0 ≡ 1 [ZMOD 4]`,
   proves unconditionally that `a ≠ 0`, `a ≠ 1`, `a ≠ -1`, `2 ≤ a.natAbs`, `b ≠ 0`, `a_0 ≠ 0`,
   `a_0 ≠ 1`, and that `{p | p.Prime ∧ (a : ZMod p) ≠ 0}` has relative density `1` in the primes.
2. **Lucas prime-index primitive-root criterion (`generator_iff`)**:
   `orderOf (a : ZMod p) = p - 1 ↔ (a : ZMod p) ≠ 0 ∧ ∀ q : Nat.Primes, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1`.
3. **Inclusion–exclusion complement sieve & convergent Artin Euler product (`relative_complement_sieve`,
   `artin_prod_limit`, `relative_sieve`)**:
   deduces finite Euler-product complementary densities `∏ q ∈ P, (1 - 1 / (q * (q - 1)))` from
   joint Kummer splitting densities, proves convergence of the infinite product to `ArtinConstant`,
   and proves passage from finite-sieve densities plus asymptotic tail bounds to `Set.HasDensity`.
4. **Chebyshev prime-counting lower bound & small-prime elimination (`prime_counting_lower`,
   `sqrt_primes_card_le`)**:
   proves `(x : ℝ) * (log 2 / 2) ≤ x.primeCounting * log x` eventually via `Chebyshev.pi_ge` and
   shows that primes `p ≤ √x` have vanishing relative density in `{p | p.Prime}`.
5. **Hooley's unconditional large-index bound (`largeIndexPrimes_card`, `largeRange_bound`,
   `largeRange_relative`)**:
   proves unconditionally via prime divisors of `∏_{1 ≤ m ≤ M} |a^m - 1|` (`M = ⌊√x / (log x)^2⌋`)
   that primes `p ≤ x` obstructed by any index prime `q > √x * (log x)^2` have cardinality
   `O(x / (log x)^4) = o(π(x))`.
6. **Dyadic Chebyshev reciprocal-prime estimate & Brun–Titchmarsh intermediate-range reduction
   (`sum_inv_primes_dyadic_le`, `sum_inv_primes_le`, `middle_range_estimate`)**:
   proves `∑_{√x/(log x)^5 < q ≤ √x*(log x)^2} 1/q ≤ 384 * log(log x) / log x` via
   `Chebyshev.theta_le_log4_mul_x` and shows that any linear Brun–Titchmarsh upper bound on
   `π(x; q, 1)` forces the entire intermediate range `√x / (log x)^5 < q ≤ √x * (log x)^2` to be
   `O(x log(log x) / (log x)^2) = o(π(x))`.

This reduces `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii` to three canonical,
mathematically independent inputs:
- `H1`: Kummer–Chebotarev joint splitting density at finite sets of primes (known unconditionally),
- `H2`: Brun–Titchmarsh upper bound for primes `p ≡ 1 (mod q)` (known unconditionally),
- `H3`: Hooley's transitional prime-index tail `q ≤ √x / (log x)^5` (open unconditional core).
-/

namespace OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1

open Finset Set Real Filter Topology ArtinPrimitiveRootsConjecture
open scoped Classical

/- ### Section 1: Arithmetic non-degeneracy of Artin bases -/

theorem artin_base_nondegenerate {a a_0 b : ℤ} (ha : a = a_0 * b ^ 2)
    (ha' : ∀ n m, m ≠ 1 → a ≠ n ^ m) (ha_0' : ¬a_0 ≡ 1 [ZMOD 4]) :
    a ≠ 0 ∧ a ≠ 1 ∧ a ≠ -1 ∧ 2 ≤ a.natAbs ∧ b ≠ 0 ∧ a_0 ≠ 0 ∧ a_0 ≠ 1 := by
  have h0 : a ≠ 0 := by
    have h := ha' 0 2 (by decide)
    norm_num at h
    exact h
  have h1 : a ≠ 1 := by
    have h := ha' 1 2 (by decide)
    norm_num at h
    exact h
  have hm1 : a ≠ -1 := by
    have h := ha' (-1) 3 (by decide)
    norm_num at h
    exact h
  have habs_pos : 0 < a.natAbs := Int.natAbs_pos.mpr h0
  have habs_ne_one : a.natAbs ≠ 1 := by
    intro heq
    rcases Int.natAbs_eq_iff.mp heq with rfl | rfl
    · exact h1 rfl
    · exact hm1 rfl
  have habs_ge2 : 2 ≤ a.natAbs := by omega
  have hb0 : b ≠ 0 := by
    rintro rfl
    simp at ha
    exact h0 ha
  have ha0_ne0 : a_0 ≠ 0 := by
    rintro rfl
    simp at ha
    exact h0 ha
  have ha0_ne1 : a_0 ≠ 1 := by
    rintro rfl
    exact ha_0' (Int.ModEq.refl 1)
  exact ⟨h0, h1, hm1, habs_ge2, hb0, ha0_ne0, ha0_ne1⟩

/- ### Section 2: Multiplicative-order prime-divisor criterion -/

theorem generator_iff (p : ℕ) (a : ℤ) (hp : p.Prime) :
    orderOf (a : ZMod p) = p - 1 ↔
      (a : ZMod p) ≠ 0 ∧ ∀ q : Nat.Primes, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have pp : 0 < p - 1 := by
    have := hp.two_le
    omega
  constructor
  · intro h
    have ha : (a : ZMod p) ≠ 0 := by
      intro hz
      rw [hz, orderOf_zero] at h
      omega
    refine ⟨ha, ?_⟩
    intro q hd hpow
    have divides := orderOf_dvd_of_pow_eq_one hpow
    rw [h] at divides
    exact (Nat.not_le_of_gt (Nat.div_lt_self pp q.property.one_lt))
      (Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd pp hd) q.property.pos) divides)
  · rintro ⟨nz, good⟩
    exact orderOf_eq_of_pow_and_pow_div_prime pp (ZMod.pow_card_sub_one_eq_one nz)
      (fun q hq => good ⟨q, hq⟩)

/- ### Section 3: Relative density algebra, inclusion–exclusion sieve, and Artin product -/

lemma pd_mono {A B R : Set ℕ} (h : A ⊆ B) (N : ℕ) :
    A.partialDensity R N ≤ B.partialDensity R N := by
  unfold Set.partialDensity
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact_mod_cast Set.ncard_le_ncard
    (Set.inter_subset_inter_left _ (Set.inter_subset_inter_left R h))
    ((Set.finite_Iio N).subset Set.inter_subset_right)

lemma pd_union (A B R : Set ℕ) (N : ℕ) :
    (A ∪ B).partialDensity R N ≤ A.partialDensity R N + B.partialDensity R N := by
  unfold Set.partialDensity
  simp only [Set.union_inter_distrib_right, ← add_div, ← Nat.cast_add]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_union_le _ _) (Nat.cast_nonneg _)

theorem relative_density_diff {S_set T_set R : Set ℕ} {s t : ℝ}
    (hTS : T_set ⊆ S_set) (hS : S_set.HasDensity s R) (hT : T_set.HasDensity t R) :
    (S_set \ T_set).HasDensity (s - t) R := by
  unfold Set.HasDensity at *
  refine (hS.sub hT).congr' (Eventually.of_forall fun b => ?_)
  dsimp [Set.partialDensity]
  have hcut : ((S_set \ T_set) ∩ R) ∩ Set.Iio b =
      ((S_set ∩ R) ∩ Set.Iio b) \ ((T_set ∩ R) ∩ Set.Iio b) := by
    ext n
    simp only [Set.mem_inter_iff, Set.mem_sdiff]
    tauto
  have hsub : (T_set ∩ R) ∩ Set.Iio b ⊆ (S_set ∩ R) ∩ Set.Iio b :=
    fun _ hn => ⟨⟨hTS hn.1.1, hn.1.2⟩, hn.2⟩
  have hfinite : ((S_set ∩ R) ∩ Set.Iio b).Finite :=
    (Set.finite_Iio b).subset Set.inter_subset_right
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hsub hfinite
  have hreal : ((((S_set ∩ R) ∩ Set.Iio b) \ ((T_set ∩ R) ∩ Set.Iio b)).ncard : ℝ) +
      ((((T_set ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) =
      ((((S_set ∩ R) ∩ Set.Iio b).ncard : ℕ) : ℝ) := by exact_mod_cast hcard
  rw [hcut, ← sub_div]
  congr 1
  exact (eq_sub_of_add_eq hreal).symm

theorem non_div_primes_hasDensity_one {a : ℤ} (ha : a ≠ 0) :
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0}.HasDensity 1 {p | p.Prime} := by
  have hPrime_univ : ({p : ℕ | p.Prime}).HasDensity 1 {p | p.Prime} := by
    rw [Set.HasDensity]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 2] with b hb
    dsimp [Set.partialDensity]
    rw [Set.inter_self]
    have hne : (({p : ℕ | p.Prime} ∩ Set.Iio b).ncard : ℝ) ≠ 0 := by
      have h2 : 2 ∈ {p : ℕ | p.Prime} ∩ Set.Iio b := ⟨Nat.prime_two, hb⟩
      have hfin : ({p : ℕ | p.Prime} ∩ Set.Iio b).Finite :=
        (Set.finite_Iio b).subset Set.inter_subset_right
      exact Nat.cast_ne_zero.mpr ((Set.ncard_pos hfin).mpr ⟨2, h2⟩).ne'
    exact (div_self hne).symm
  let Bad : Set ℕ := {p : ℕ | p.Prime ∧ (a : ZMod p) = 0}
  have hBad_fin : Bad.Finite := by
    refine a.natAbs.primeFactors.finite_toSet.subset fun p hp => ?_
    rw [Finset.mem_coe, Nat.mem_primeFactors]
    refine ⟨hp.1, ?_, Int.natAbs_ne_zero.mpr ha⟩
    have hdvd_int : (p : ℤ) ∣ a := (ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp hp.2
    exact Int.natAbs_dvd_natAbs.mpr hdvd_int
  have hBad_zero : Bad.HasDensity 0 {p | p.Prime} :=
    Nat.hasDensity_zero_of_finite_of_infinite hBad_fin Nat.infinite_setOfPred_prime
  have hsub : Bad ⊆ {p : ℕ | p.Prime} := fun _ hp => hp.1
  have hdiff := relative_density_diff hsub hPrime_univ hBad_zero
  rw [sub_zero] at hdiff
  have heq : {p : ℕ | p.Prime} \ Bad = {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0} := by
    ext p
    simp only [Bad, Set.mem_sdiff, Set.mem_ofPred_eq, not_and]
    exact ⟨fun ⟨hp, hnz⟩ => ⟨hp, hnz hp⟩, fun ⟨hp, hnz⟩ => ⟨hp, fun _ => hnz⟩⟩
  rwa [heq] at hdiff

theorem relative_complement_sieve (R : Set ℕ) (E : Nat.Primes → ℕ → Prop)
    (w : Nat.Primes → ℝ) (P : Finset Nat.Primes) :
    ∀ (A : Set ℕ) (c : ℝ),
      (∀ Q ⊆ P, {n ∈ A | ∀ q ∈ Q, E q n}.HasDensity (c * ∏ q ∈ Q, w q) R) →
      {n ∈ A | ∀ q ∈ P, ¬ E q n}.HasDensity (c * ∏ q ∈ P, (1 - w q)) R := by
  induction P using Finset.induction_on with
  | empty =>
    intro A c h
    simpa using h ∅ (Finset.empty_subset _)
  | insert q P hq ih =>
    intro A c h
    have hA := ih A c (fun Q hQP => h Q (hQP.trans (Finset.subset_insert q P)))
    let B : Set ℕ := {n ∈ A | E q n}
    have hB := ih B (c * w q) (by
      intro Q hQP
      have hqQ : q ∉ Q := fun hq' => hq (hQP hq')
      have hEq : {n ∈ A | ∀ r ∈ insert q Q, E r n} =
          {n ∈ B | ∀ r ∈ Q, E r n} := by
        ext n
        simp only [B, Set.mem_ofPred_eq, Finset.forall_mem_insert]
        tauto
      have hj := h (insert q Q) (Finset.insert_subset_insert q hQP)
      rw [hEq, Finset.prod_insert hqQ, ← mul_assoc] at hj
      exact hj)
    have hsub : {n ∈ B | ∀ r ∈ P, ¬ E r n} ⊆ {n ∈ A | ∀ r ∈ P, ¬ E r n} :=
      fun _ hn => ⟨hn.1.1, hn.2⟩
    have hd := relative_density_diff hsub hA hB
    have hEq : {n ∈ A | ∀ r ∈ P, ¬ E r n} \ {n ∈ B | ∀ r ∈ P, ¬ E r n} =
        {n ∈ A | ∀ r ∈ insert q P, ¬ E r n} := by
      ext n
      simp only [B, Set.mem_sdiff, Set.mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
    rw [hEq] at hd
    rw [Finset.prod_insert hq]
    convert hd using 1
    ring

theorem artin_prod_limit :
    HasProd (fun q : Nat.Primes => 1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))) ArtinConstant := by
  rw [ArtinConstant]
  let w : Nat.Primes → ℝ := fun q => 1 / ((q.val : ℝ) * (q.val - 1 : ℝ))
  have sq : Summable (fun q : Nat.Primes => ((q.val : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Subtype.val_injective
  have sw : Summable w := by
    apply (sq.mul_left 2).of_norm_bounded
    intro q
    have two : (2 : ℝ) ≤ q.val := by exact_mod_cast q.property.two_le
    have pos : 0 < (q.val : ℝ) := by linarith
    have sub : 0 < (q.val : ℝ) - 1 := by linarith
    simp only [w, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg zero_le_one (mul_nonneg pos.le sub.le)), ← div_eq_mul_inv]
    rw [div_le_div_iff₀ (mul_pos pos sub) (pow_pos pos 2)]
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr two)]
  have hs := Real.multipliable_one_add_of_summable sw.neg
  apply Multipliable.hasProd
  simpa only [w, sub_eq_add_neg, Pi.neg_apply] using hs

theorem relative_sieve {ι : Type*} (R S_set : Set ℕ) (F T : ι → Set ℕ) (L : Filter ι) [L.NeBot]
    (d : ι → ℝ) (D : ℝ) (sub : ∀ i, S_set ⊆ F i) (miss : ∀ i, F i ⊆ S_set ∪ T i)
    (approx : ∀ i, (F i).HasDensity (d i) R) (lim : Tendsto d L (𝓝 D))
    (tail : ∀ ε > (0 : ℝ), ∀ᶠ i in L, ∀ᶠ N : ℕ in atTop, (T i).partialDensity R N < ε) :
    S_set.HasDensity D R := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  have pos : 0 < ε / 3 := by positivity
  obtain ⟨i, hi, ht⟩ := ((Metric.tendsto_nhds.mp lim _ pos).and (tail _ pos)).exists
  have near := Metric.tendsto_nhds.mp (approx i) _ pos
  filter_upwards [near, ht] with N hn htail
  have low := (pd_mono (R := R) (miss i) N).trans (pd_union S_set (T i) R N)
  have high := pd_mono (R := R) (sub i) N
  rw [Real.dist_eq, abs_lt] at hi hn ⊢
  change -(ε / 3) < (F i).partialDensity R N - d i ∧ (F i).partialDensity R N - d i < ε / 3 at hn
  change -ε < S_set.partialDensity R N - D ∧ S_set.partialDensity R N - D < ε
  constructor <;> linarith

/- ### Section 4: Chebyshev prime-counting lower bound & small primes (`p ≤ √x`) -/

theorem prime_counting_lower :
    ∀ᶠ x : ℕ in atTop, (x : ℝ) * (Real.log 2 / 2) ≤ (x.primeCounting : ℝ) * Real.log x := by
  have hc : 0 < Real.log 2 / 4 := by positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))
  filter_upwards [ht.eventually (Real.isLittleO_log_id_atTop.bound hc), eventually_gt_atTop 1]
    with x hb hx
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have h := (div_le_iff₀ (Real.log_pos hx')).mp (Chebyshev.pi_ge x)
  change ‖Real.log ((x : ℝ) + 1)‖ ≤ (Real.log 2 / 4) * ‖(x : ℝ) + 1‖ at hb
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (x : ℝ) + 1 by positivity)] at hb
  have hh := (le_abs_self _).trans hb
  nlinarith [mul_nonneg (sub_nonneg.mpr hx'.le) (Real.log_nonneg (by norm_num : 1 ≤ (2 : ℝ)))]

lemma sqrt_primes_card_le (x : ℕ) :
    (((Finset.Icc 1 ⌊Real.sqrt (x : ℝ)⌋₊).card : ℕ) : ℝ) ≤ Real.sqrt (x : ℝ) := by
  simp only [Nat.card_Icc, add_tsub_cancel_right]
  exact Nat.floor_le (Real.sqrt_nonneg _)

/- ### Section 5: Hooley's unconditional large-index bound (`q > √x * (log x)^2`) -/

theorem largeIndexPrimes_card (a : ℤ) (ha : 1 < a.natAbs) (M : ℕ) (S_fin : Finset ℕ)
    (hS : ∀ p ∈ S_fin, p.Prime ∧ ∃ m ∈ Finset.Icc 1 M, (a : ZMod p) ^ m = 1) :
    2 ^ S_fin.card ≤ (2 * a.natAbs) ^ (M * M) := by
  classical
  let N := ∏ m ∈ Finset.Icc 1 M, (a ^ m - 1).natAbs
  have hNz : 0 < N := by
    apply Finset.prod_pos
    intro m hm
    apply Int.natAbs_pos.mpr
    intro he
    have hh := congrArg Int.natAbs (sub_eq_zero.mp he)
    rw [Int.natAbs_pow] at hh
    exact (one_lt_pow₀ ha (by have := (Finset.mem_Icc.mp hm).1; omega)).ne' hh
  have hs : S_fin ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hpp, m, hm, hpow⟩ := hS p hp
    apply Nat.mem_primeFactors.mpr
    refine ⟨hpp, ?_, hNz.ne'⟩
    apply dvd_trans _ (Finset.dvd_prod_of_mem _ hm)
    have hz : ((a ^ m - 1 : ℤ) : ZMod p) = 0 := by
      push_cast
      rw [hpow, sub_self]
    exact_mod_cast (Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz))
  calc
    2 ^ S_fin.card = ∏ _ ∈ S_fin, 2 := by simp
    _ ≤ ∏ p ∈ S_fin, p := Finset.prod_le_prod' (fun p hp => (hS p hp).1.two_le)
    _ ≤ ∏ p ∈ N.primeFactors, p := Finset.prod_le_prod_of_subset_of_one_le' hs
        (fun p hp _ => (Nat.mem_primeFactors.mp hp).1.one_le)
    _ ≤ N := Nat.le_of_dvd hNz (Nat.prod_primeFactors_dvd N)
    _ ≤ ∏ _ ∈ Finset.Icc 1 M, (2 * a.natAbs) ^ M := by
      apply Finset.prod_le_prod'
      intro m hm
      obtain ⟨hm1, hmM⟩ := Finset.mem_Icc.mp hm
      have ham : 1 ≤ a.natAbs ^ m := Nat.one_le_pow _ _ (by omega)
      calc
        (a ^ m - 1).natAbs ≤ a.natAbs ^ m + 1 := by
          simpa [Int.natAbs_pow] using Int.natAbs_sub_le (a ^ m) 1
        _ ≤ 2 ^ m * a.natAbs ^ m := by
          have ht : 2 ≤ (2 : ℕ) ^ m := by
            simpa using (Nat.pow_le_pow_right (by decide : 0 < 2) hm1)
          nlinarith
        _ = (2 * a.natAbs) ^ m := (mul_pow ..).symm
        _ ≤ (2 * a.natAbs) ^ M := Nat.pow_le_pow_right (by omega) hmM
    _ = (2 * a.natAbs) ^ (M * M) := by simp [← pow_mul]

theorem largeRange_bound (a : ℤ) (ha : 1 < a.natAbs) {x : ℕ} (hx : 1 < x) :
    (((x.primesLE.filter (fun p : ℕ =>
        ∃ q : Nat.Primes, Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 < q.val ∧
          q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)).card : ℕ) : ℝ) * Real.log 2 ≤
      (x : ℝ) / (Real.log (x : ℝ)) ^ 4 * Real.log (2 * (a.natAbs : ℝ)) := by
  let L_fin := x.primesLE.filter (fun p : ℕ =>
    ∃ q : Nat.Primes, Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 < q.val ∧
      q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
  let M := ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2⌋₊
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hroot := Real.sqrt_pos.mpr (zero_lt_one.trans hx')
  have hf := largeIndexPrimes_card a ha M L_fin (by
    intro p hp
    obtain ⟨hp, q, hq, hd, he⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
    have hm : 0 < p - 1 := Nat.sub_pos_of_lt hprime.one_lt
    let m := (p - 1) / q.val
    refine ⟨hprime, m, Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm hd) q.property.pos, ?_⟩, he⟩
    apply Nat.le_floor
    have hmx : (m : ℝ) * q.val ≤ x := by
      exact_mod_cast (Nat.div_mul_cancel hd).le.trans (Nat.sub_le _ _ |>.trans hle)
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hmt := (mul_le_mul_of_nonneg_left hq.le hm0).trans hmx
    apply (le_div_iff₀ (sq_pos_of_pos hl)).mpr
    apply le_of_mul_le_mul_right _ hroot
    calc
      (m : ℝ) * (Real.log (x : ℝ)) ^ 2 * Real.sqrt (x : ℝ)
          = (m : ℝ) * (Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2) := by ring
      _ ≤ (x : ℝ) := hmt
      _ = Real.sqrt (x : ℝ) * Real.sqrt (x : ℝ) := (Real.mul_self_sqrt (by positivity)).symm)
  have hf' : (2 : ℝ) ^ L_fin.card ≤ (2 * (a.natAbs : ℝ)) ^ (M * M) := by exact_mod_cast hf
  have hh := Real.log_le_log (by positivity) hf'
  rw [Real.log_pow, Real.log_pow] at hh
  apply hh.trans
  have ha' : 1 < (a.natAbs : ℝ) := by exact_mod_cast ha
  apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by linarith))
  rw [Nat.cast_mul]
  have hM : (M : ℝ) ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := Nat.floor_le (by positivity)
  calc
    (M : ℝ) * M ≤ (Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
        (Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 2) :=
      mul_self_le_mul_self (Nat.cast_nonneg _) hM
    _ = (x : ℝ) / (Real.log (x : ℝ)) ^ 4 := by
      rw [div_mul_div_comm, Real.mul_self_sqrt (by positivity)]
      ring

theorem largeRange_relative (a : ℤ) (ha : 1 < a.natAbs) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ x : ℕ in atTop,
      (((x.primesLE.filter (fun p : ℕ =>
          ∃ q : Nat.Primes, Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 < q.val ∧
            q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)).card : ℕ) : ℝ) /
        (x.primeCounting : ℝ) < ε := by
  let A := Real.log (2 * (a.natAbs : ℝ))
  let c := Real.log 2 / 2
  have hc : 0 < c := by dsimp [c]; positivity
  have hL := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hlim : Tendsto (fun n : ℕ => A / (Real.log (n : ℝ)) ^ 3) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp hL)
  filter_upwards [prime_counting_lower, eventually_gt_atTop 1,
    hlim.eventually_lt_const (mul_pos (mul_pos hε hc) (Real.log_pos (by norm_num : 1 < (2 : ℝ))))]
    with x hp hx ht
  have hx' : 1 < (x : ℝ) := by exact_mod_cast hx
  have hl := Real.log_pos hx'
  have hpc : 0 < (x.primeCounting : ℝ) := by
    by_contra! hn
    exact (mul_pos (zero_lt_one.trans hx') hc).not_ge
      (hp.trans (mul_nonpos_of_nonpos_of_nonneg hn hl.le))
  rw [div_lt_iff₀ hpc]
  apply (mul_lt_mul_iff_left₀ (mul_pos hl (Real.log_pos (by norm_num : 1 < (2 : ℝ))))).mp
  have h3 := (div_lt_iff₀ (pow_pos hl 3)).mp ht
  have h4 := (le_div_iff₀ (pow_pos hl 4)).mp (by
    simpa only [div_mul_eq_mul_div] using largeRange_bound a ha hx)
  have ht' := mul_lt_mul_of_pos_left h3 (zero_lt_one.trans hx')
  have hscaled :
      (((x.primesLE.filter (fun p : ℕ =>
          ∃ q : Nat.Primes, Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2 < q.val ∧
            q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)).card : ℕ) : ℝ) *
        Real.log 2 * Real.log (x : ℝ) < (x : ℝ) * c * ε * Real.log 2 := by
    apply (mul_lt_mul_iff_left₀ (pow_pos hl 3)).mp
    nlinarith only [h4, ht']
  have hp' := mul_le_mul_of_nonneg_right hp (show 0 ≤ ε * Real.log 2 by positivity)
  dsimp [c] at hscaled
  nlinarith only [hscaled, hp']

/- ### Section 6: Dyadic Chebyshev reciprocal-prime bound & Brun–Titchmarsh middle range -/

lemma sum_inv_primes_dyadic_le {B : ℝ} (hB : 2 ≤ B) :
    ∑ q ∈ (Finset.Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      2 * Real.log 4 / Real.log B := by
  have hB0 : 0 < B := by linarith
  have hlogB : 0 < Real.log B := Real.log_pos (by linarith)
  let Q := (Finset.Ioc ⌊B⌋₊ ⌊2 * B⌋₊).filter Nat.Prime
  have hgt : ∀ q ∈ Q, B < q := fun q hq => by
    simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hq
    exact (Nat.floor_lt hB0.le).mp hq.1.1
  have hcard : (Q.card : ℝ) * Real.log B ≤ 2 * B * Real.log 4 := by
    have hθ : ∑ q ∈ Q, Real.log q ≤ Chebyshev.theta (2 * B) := by
      rw [Chebyshev.theta]
      apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        simp only [Q, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
        exact ⟨⟨by omega, hq.1.2⟩, hq.2⟩
      · intro q _ _
        exact Real.log_natCast_nonneg q
    have hle : (Q.card : ℝ) * Real.log B ≤ ∑ q ∈ Q, Real.log q := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun q hq => Real.log_le_log hB0 (hgt q hq).le
    have := Chebyshev.theta_le_log4_mul_x (x := 2 * B) (by linarith)
    linarith
  calc
    ∑ q ∈ Q, (q : ℝ)⁻¹ ≤ ∑ _q ∈ Q, B⁻¹ :=
      Finset.sum_le_sum fun q hq => inv_anti₀ hB0 (hgt q hq).le
    _ = Q.card * B⁻¹ := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * Real.log 4 / Real.log B := by
      rw [le_div_iff₀ hlogB]
      calc
        (Q.card : ℝ) * B⁻¹ * Real.log B = (Q.card * Real.log B) * B⁻¹ := by ring
        _ ≤ (2 * B * Real.log 4) * B⁻¹ := by gcongr
        _ = 2 * Real.log 4 := by field_simp

lemma sum_inv_primes_le {A : ℝ} (hA : 2 ≤ A) (J : ℕ) :
    ∑ q ∈ (Finset.Ioc ⌊A⌋₊ ⌊A * 2 ^ J⌋₊).filter Nat.Prime, (q : ℝ)⁻¹ ≤
      J * (2 * Real.log 4 / Real.log A) := by
  have hlogA : 0 < Real.log A := Real.log_pos (by linarith)
  induction J with
  | zero => simp
  | succ J ih =>
    have hAJ : A ≤ A * 2 ^ J := le_mul_of_one_le_right (by linarith) (one_le_pow₀ (by norm_num))
    have hmono1 : ⌊A⌋₊ ≤ ⌊A * 2 ^ J⌋₊ := Nat.floor_mono hAJ
    have hmono2 : ⌊A * 2 ^ J⌋₊ ≤ ⌊A * 2 ^ (J + 1)⌋₊ := Nat.floor_mono (by
      rw [pow_succ]
      nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) J])
    rw [Finset.sum_filter, ← Finset.sum_Ioc_consecutive _ hmono1 hmono2,
      ← Finset.sum_filter, ← Finset.sum_filter]
    have hblock := sum_inv_primes_dyadic_le (B := A * 2 ^ J) (by linarith)
    have h2 : 2 * (A * 2 ^ J) = A * 2 ^ (J + 1) := by ring
    rw [h2] at hblock
    have hlog : 2 * Real.log 4 / Real.log (A * 2 ^ J) ≤ 2 * Real.log 4 / Real.log A := by
      have h4 : 0 ≤ 2 * Real.log 4 := by positivity
      exact div_le_div_of_nonneg_left h4 hlogA (Real.log_le_log (by linarith) hAJ)
    push_cast
    linarith

theorem middle_range_estimate {C_BT : ℝ} (hC : 0 < C_BT) {x : ℕ} (hx : 4096 ≤ Real.log (x : ℝ))
    (bt : ∀ (q x : ℕ), q.Prime → (q : ℝ) < x →
      (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
        C_BT * (x : ℝ) / ((q - 1 : ℝ) * Real.log ((x : ℝ) / q))) :
    ∑ q ∈ (Finset.Ioc ⌊Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 5⌋₊
        ⌊Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2⌋₊).filter Nat.Prime,
      (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
      3072 * C_BT * (x : ℝ) * Real.log (Real.log (x : ℝ)) / (Real.log (x : ℝ)) ^ 2 := by
  let L := Real.log (x : ℝ)
  let l := Real.log L
  let lowerCut := Real.sqrt (x : ℝ) / L ^ 5
  let upperCut := Real.sqrt (x : ℝ) * L ^ 2
  let midQs := (Finset.Ioc ⌊lowerCut⌋₊ ⌊upperCut⌋₊).filter Nat.Prime
  have hL : 4096 ≤ L := hx
  have hLp : 0 < L := by linarith
  have hx0 : 0 < (x : ℝ) := by
    rcases Nat.eq_zero_or_pos x with rfl | h
    · norm_num at hx
    · exact_mod_cast h
  have hl1 : 1 ≤ l := by
    change 1 ≤ Real.log L
    rw [← Real.log_exp 1]
    apply Real.log_le_log (Real.exp_pos _)
    linarith [Real.exp_one_lt_d9]
  have hsmall : l ≤ L / 32 := by
    have he := Real.log_le_rpow_div hLp.le (by norm_num : (0 : ℝ) < 1 / 2)
    rw [← Real.sqrt_eq_rpow] at he
    have hs : 64 ≤ Real.sqrt L := (Real.le_sqrt (by norm_num) hLp.le).mpr (by linarith)
    dsimp [l]
    nlinarith [Real.sq_sqrt hLp.le]
  have hlow : L / 4 ≤ Real.log lowerCut := by
    rw [ Real.log_div (Real.sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',
      Real.log_sqrt hx0.le, Real.log_pow]
    change L / 4 ≤ L / 2 - 5 * l
    linarith
  have hA : 2 ≤ lowerCut := by
    have hp : 0 < lowerCut := div_pos (Real.sqrt_pos.mpr hx0) (pow_pos hLp _)
    apply (Real.log_le_log_iff (by norm_num) hp).mp
    linarith [Real.log_two_lt_d9]
  let J := ⌈7 * l / Real.log 2⌉₊
  have hlog2 := Real.log_two_gt_d9
  have hJ1 : 7 * l / Real.log 2 ≤ (J : ℝ) := Nat.le_ceil _
  have hc : upperCut ≤ lowerCut * 2 ^ J := by
    have hpow : L ^ 7 ≤ (2 : ℝ) ^ J := by
      rw [← Real.rpow_natCast L, Real.rpow_def_of_pos hLp,
        ← Real.rpow_natCast 2, Real.rpow_def_of_pos (by norm_num), Real.exp_le_exp]
      rw [div_le_iff₀ (by linarith)] at hJ1
      change l * 7 ≤ Real.log 2 * J
      linarith
    change Real.sqrt (x : ℝ) * L ^ 2 ≤ Real.sqrt (x : ℝ) / L ^ 5 * 2 ^ J
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hLp 5)]
    calc
      Real.sqrt (x : ℝ) * L ^ 2 * L ^ 5 = Real.sqrt (x : ℝ) * L ^ 7 := by ring
      _ ≤ Real.sqrt (x : ℝ) * 2 ^ J := mul_le_mul_of_nonneg_left hpow (Real.sqrt_nonneg _)
  have hJ : (J : ℝ) ≤ 16 * l := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 7 * l / Real.log 2 by positivity)
    have h' : 7 * l / Real.log 2 ≤ 15 * l := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith [mul_nonneg (by linarith : 0 ≤ l) (sub_nonneg.mpr (le_of_lt hlog2))]
    change (⌈7 * l / Real.log 2⌉₊ : ℝ) ≤ _
    linarith
  have hsum : ∑ q ∈ midQs, (q : ℝ)⁻¹ ≤ 384 * l / L := by
    apply le_trans (b := ∑ q ∈ (Finset.Ioc ⌊lowerCut⌋₊ ⌊lowerCut * 2 ^ J⌋₊).filter Nat.Prime, (q : ℝ)⁻¹)
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro q hq
        simp only [midQs, Finset.mem_filter, Finset.mem_Ioc] at hq ⊢
        exact ⟨⟨hq.1.1, hq.1.2.trans (Nat.floor_mono hc)⟩, hq.2⟩
      · intros; positivity
    apply (sum_inv_primes_le hA J).trans
    calc
      (J : ℝ) * (2 * Real.log 4 / Real.log lowerCut)
          ≤ (16 * l) * (2 * 3 / (L / 4)) := by
            have h4 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
            have : 0 < Real.log lowerCut := by linarith
            have : 0 < Real.log 4 := by positivity
            gcongr; first | positivity | linarith
      _ = 384 * l / L := by ring
  have hpoint (q : ℕ) (hq : q ∈ midQs) :
      (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
        8 * C_BT * (x : ℝ) / L * (q : ℝ)⁻¹ := by
    obtain ⟨hqI, hqp⟩ := Finset.mem_filter.mp hq
    have hqp0 : 0 < (q : ℝ) := by exact_mod_cast hqp.pos
    have hqu : (q : ℝ) ≤ upperCut :=
      (Nat.le_floor_iff (by dsimp [upperCut]; positivity)).mp (Finset.mem_Ioc.mp hqI).2
    have hrel := Real.log_le_log hqp0 hqu
    rw [Real.log_mul (Real.sqrt_pos.mpr hx0).ne' (pow_pos hLp _).ne',
      Real.log_pow, Real.log_sqrt hx0.le] at hrel
    have hrat : L / 4 ≤ Real.log ((x : ℝ) / q) := by
      rw [Real.log_div hx0.ne' hqp0.ne']
      change Real.log (q : ℝ) ≤ L / 2 + 2 * l at hrel
      change L / 4 ≤ L - Real.log (q : ℝ)
      linarith
    have hqx : (q : ℝ) < x :=
      (one_lt_div hqp0).mp ((Real.log_pos_iff (by positivity)).mp
        (by linarith : 0 < Real.log ((x : ℝ) / q)))
    have hq_sub : (q : ℝ) / 2 ≤ (q : ℝ) - 1 := by
      have h2 : (2 : ℝ) ≤ q := by exact_mod_cast hqp.two_le
      linarith
    have hq1_pos : 0 < (q : ℝ) - 1 := by linarith
    apply (bt q x hqp hqx).trans
    calc
      C_BT * (x : ℝ) / ((q - 1 : ℝ) * Real.log ((x : ℝ) / q))
          ≤ C_BT * (x : ℝ) / (((q : ℝ) / 2) * (L / 4)) := by gcongr
      _ = 8 * C_BT * (x : ℝ) / L * (q : ℝ)⁻¹ := by field_simp; ring
  apply (Finset.sum_le_sum hpoint).trans
  rw [← Finset.mul_sum]
  apply (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 8 * C_BT * (x : ℝ) / L)).trans
  change (8 * C_BT * (x : ℝ) / L) * (384 * l / L) ≤ 3072 * C_BT * (x : ℝ) * l / L ^ 2
  apply le_of_eq
  ring

/- ### Section 7: Canonical three-way reduction (`H1`, `H2`, `H3`) and `main` -/

/-- **Kummer–Chebotarev joint splitting density (known unconditionally)**:
for a non-power integer `a = a_0 * b ^ 2` with `Squarefree a_0` and `a_0 ≢ 1 (mod 4)`, the Kummer
extensions `ℚ(ζ_k, a^{1/k})` (`k = ∏_{q ∈ Q} q`) have exact degree `k φ(k)`, so the simultaneous
splitting conditions `q ∣ p - 1 ∧ a^{(p-1)/q} ≡ 1 (mod p)` for `q ∈ Q` have relative prime
density `∏_{q ∈ Q} 1 / (q (q - 1))`. -/
def H1 : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → (∀ n m, m ≠ 1 → a ≠ n ^ m) →
    Squarefree a_0 → ¬a_0 ≡ 1 [ZMOD 4] → ∀ Q : Finset Nat.Primes,
    {p : ℕ | (p.Prime ∧ (a : ZMod p) ≠ 0) ∧
      ∀ q ∈ Q, q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1}.HasDensity
      (∏ q ∈ Q, (1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) {p | p.Prime}

/-- **Brun–Titchmarsh prime-in-AP upper bound for `p ≡ 1 (mod q)` (known unconditionally)**:
there is an absolute constant `C > 0` such that for every prime modulus `q < x`, the number of
primes `p ≤ x` congruent to `1` modulo `q` is at most `C * x / ((q - 1) * log (x / q))`. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ (q x : ℕ), q.Prime → (q : ℝ) < x →
    (((Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])).card : ℝ) ≤
      C * (x : ℝ) / ((q - 1 : ℝ) * Real.log ((x : ℝ) / q))

/-- **Hooley's transitional prime-index tail `q ≤ √x / (log x)^5` (open unconditional core)**:
for a non-power integer `a = a_0 * b ^ 2` with `2 ≤ a.natAbs`, `Squarefree a_0`, and
`a_0 ≢ 1 (mod 4)`, the proportion of primes `√x < p ≤ x` admitting a prime divisor `q ∉ P` of
`p - 1` with `q ≤ √x / (log x)^5` and `a^{(p-1)/q} ≡ 1 (mod p)` vanishes uniformly as
`P → ∞` and `x → ∞`. -/
def H3 : Prop :=
  ∀ (a a_0 b : ℤ), a = a_0 * b ^ 2 → 2 ≤ a.natAbs → (∀ n m, m ≠ 1 → a ≠ n ^ m) →
    Squarefree a_0 → ¬a_0 ≡ 1 [ZMOD 4] →
    ∀ ε : ℝ, 0 < ε →
    ∀ᶠ P : Finset Nat.Primes in Filter.atTop, ∀ᶠ x : ℕ in Filter.atTop,
      (((x.primesLE.filter (fun p : ℕ =>
          Real.sqrt (x : ℝ) < (p : ℝ) ∧ (a : ZMod p) ≠ 0 ∧
          ∃ q : Nat.Primes, q ∉ P ∧
            (q.val : ℝ) ≤ Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 5 ∧
            q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)).card : ℕ) : ℝ) /
        (x.primeCounting : ℝ) < ε

theorem main : H1 → H2 → H3 → type_of% @ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.ii := by
  intro hJoint hBT hSmallTail a a_0 b ha ha' ha_0 ha_0'
  obtain ⟨_, _, _, habs_ge2, _, _, _⟩ := artin_base_nondegenerate ha ha' ha_0'
  have habs_gt1 : 1 < a.natAbs := by omega
  obtain ⟨C_BT, hC_BT, hBT_le⟩ := hBT
  let F : Finset Nat.Primes → Set ℕ := fun P =>
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∀ q ∈ P, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1}
  let badSet : Finset Nat.Primes → Set ℕ := fun P =>
    {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∃ q : Nat.Primes, q ∉ P ∧ q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1}
  have hFiniteSieve : ∀ P : Finset Nat.Primes,
      (F P).HasDensity (∏ q ∈ P, (1 - 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))) {p | p.Prime} := by
    intro P
    have hs := relative_complement_sieve {p | p.Prime}
      (fun q p => q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
      (fun q => 1 / ((q.val : ℝ) * (q.val - 1 : ℝ)))
      P {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0} 1
      (fun Q _ => by simpa using hJoint a a_0 b ha ha' ha_0 ha_0' Q)
    simpa only [F, one_mul, Set.mem_ofPred_eq, not_and, and_assoc] using hs
  have hTail : ∀ ε > (0 : ℝ), ∀ᶠ P : Finset Nat.Primes in atTop, ∀ᶠ b_lim : ℕ in atTop,
      (badSet P).partialDensity {p | p.Prime} b_lim < ε := by
    intro ε hε
    let c := Real.log 2 / 2
    have hc : 0 < c := by dsimp [c]; positivity
    let η := ε * c / 5
    have hη : 0 < η := by dsimp [η]; positivity
    filter_upwards [hSmallTail a a_0 b ha habs_ge2 ha' ha_0 ha_0' (ε / 5) (by positivity)] with P hP
    have hNat := tendsto_natCast_atTop_atTop (R := ℝ)
    have hL := Real.tendsto_log_atTop.comp hNat
    have hm := hL.eventually
      (Real.isLittleO_log_id_atTop.bound (show 0 < η / (3072 * C_BT) by positivity))
    have hs := hNat.eventually ((isLittleO_log_rpow_atTop (by norm_num : 0 < (1 / 2 : ℝ))).bound hη)
    have hEv_x : ∀ᶠ x : ℕ in atTop,
        (((x.primesLE.filter (fun p => p ∈ badSet P)).card : ℕ) : ℝ) / (x.primeCounting : ℝ) < ε := by
      filter_upwards [hP, prime_counting_lower, largeRange_relative a habs_gt1 (ε / 5) (by positivity),
        hm, hs, hL.eventually_ge_atTop 4096, eventually_ge_atTop 2]
        with x hsmall hcount hlarge hmid hsqrt hx hx2
      change 4096 ≤ Real.log (x : ℝ) at hx
      have hx0 : 0 < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
      have hl : 0 < Real.log (x : ℝ) := by linarith
      have hπ : 0 < (x.primeCounting : ℝ) := by
        change (x : ℝ) * c ≤ (x.primeCounting : ℝ) * Real.log (x : ℝ) at hcount
        by_contra! h
        exact (mul_pos hx0 hc).not_ge (hcount.trans (mul_nonpos_of_nonpos_of_nonneg h hl.le))
      let lowerCut := Real.sqrt (x : ℝ) / (Real.log (x : ℝ)) ^ 5
      let upperCut := Real.sqrt (x : ℝ) * (Real.log (x : ℝ)) ^ 2
      let S_sqrt := Finset.Icc 1 ⌊Real.sqrt (x : ℝ)⌋₊
      let T_small := x.primesLE.filter (fun p : ℕ =>
        Real.sqrt (x : ℝ) < (p : ℝ) ∧ (a : ZMod p) ≠ 0 ∧
        ∃ q : Nat.Primes, q ∉ P ∧ (q.val : ℝ) ≤ lowerCut ∧
          q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
      let midQs := (Finset.Ioc ⌊lowerCut⌋₊ ⌊upperCut⌋₊).filter Nat.Prime
      let ap : ℕ → Finset ℕ := fun q =>
        (Finset.range (x + 1)).filter (fun p => p.Prime ∧ p ≡ 1 [MOD q])
      let B_mid := midQs.biUnion ap
      let L_large := x.primesLE.filter (fun p : ℕ =>
        ∃ q : Nat.Primes, upperCut < q.val ∧
          q.val ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q.val) = 1)
      have hsub_bad : x.primesLE.filter (fun p => p ∈ badSet P) ⊆
          S_sqrt ∪ T_small ∪ B_mid ∪ L_large := by
        intro p hp
        obtain ⟨hpx, _, hanz, q, hqP, hd, hw⟩ := Finset.mem_filter.mp hp
        have hp' : p.Prime := (Nat.mem_primesLE.mp hpx).2
        simp only [Finset.mem_union]
        by_cases hs_le : (p : ℝ) ≤ Real.sqrt (x : ℝ)
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_Icc.mpr ⟨hp'.pos, Nat.le_floor hs_le⟩)))
        by_cases hl_le : (q.val : ℝ) ≤ lowerCut
        · exact Or.inl (Or.inl (Or.inr
            (Finset.mem_filter.mpr ⟨hpx, lt_of_not_ge hs_le, hanz, q, hqP, hl_le, hd, hw⟩)))
        by_cases hu_le : (q.val : ℝ) ≤ upperCut
        · refine Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨q.val, ?_, ?_⟩))
          · refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨?_, Nat.le_floor hu_le⟩, q.property⟩
            exact (Nat.floor_lt (by dsimp [lowerCut]; positivity)).mpr (lt_of_not_ge hl_le)
          · refine Finset.mem_filter.mpr
              ⟨Finset.mem_range.mpr (by have := (Nat.mem_primesLE.mp hpx).1; omega),
                hp', ((Nat.modEq_iff_dvd' hp'.one_lt.le).mpr hd).symm⟩
        · exact Or.inr (Finset.mem_filter.mpr ⟨hpx, q, lt_of_not_ge hu_le, hd, hw⟩)
      have hcard_nat : (x.primesLE.filter (fun p => p ∈ badSet P)).card ≤
          S_sqrt.card + T_small.card + ∑ q ∈ midQs, (ap q).card + L_large.card := by
        have hU := Finset.card_le_card hsub_bad
        have hB : B_mid.card ≤ ∑ q ∈ midQs, (ap q).card := Finset.card_biUnion_le
        have := Finset.card_union_le (S_sqrt ∪ T_small ∪ B_mid) L_large
        have := Finset.card_union_le (S_sqrt ∪ T_small) B_mid
        have := Finset.card_union_le S_sqrt T_small
        omega
      have hcard_real : (((x.primesLE.filter (fun p => p ∈ badSet P)).card : ℕ) : ℝ) ≤
          Real.sqrt (x : ℝ) + T_small.card + ∑ q ∈ midQs, ((ap q).card : ℝ) + L_large.card := by
        apply (Nat.cast_le (α := ℝ).mpr hcard_nat).trans
        push_cast
        gcongr
        exact sqrt_primes_card_le x
      rw [div_lt_iff₀ hπ] at hsmall hlarge ⊢
      change ((T_small.card : ℕ) : ℝ) < ε / 5 * (x.primeCounting : ℝ) at hsmall
      change ((L_large.card : ℕ) : ℝ) < ε / 5 * (x.primeCounting : ℝ) at hlarge
      change ‖Real.log (Real.log (x : ℝ))‖ ≤ η / (3072 * C_BT) * ‖Real.log (x : ℝ)‖ at hmid
      rw [Real.norm_of_nonneg hl.le] at hmid
      have hmid' := (le_abs_self _).trans hmid
      change ‖Real.log (x : ℝ)‖ ≤ η * ‖(x : ℝ) ^ (1 / 2 : ℝ)‖ at hsqrt
      rw [← Real.sqrt_eq_rpow, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hl.le] at hsqrt
      have hs' := mul_le_mul_of_nonneg_left hsqrt (Real.sqrt_nonneg (x : ℝ))
      have hsr : Real.sqrt (x : ℝ) * Real.log (x : ℝ) ≤ η * x := by
        nlinarith [Real.sq_sqrt hx0.le]
      have hBT_mid : ∑ q ∈ midQs, ((ap q).card : ℝ) ≤
          3072 * C_BT * (x : ℝ) * Real.log (Real.log (x : ℝ)) / (Real.log (x : ℝ)) ^ 2 :=
        middle_range_estimate hC_BT hx hBT_le
      have hmidBound : (∑ q ∈ midQs, ((ap q).card : ℝ)) * Real.log (x : ℝ) ≤ η * x := by
        have h1 : (∑ q ∈ midQs, ((ap q).card : ℝ)) * (Real.log (x : ℝ)) ^ 2 ≤
            3072 * C_BT * (x : ℝ) * Real.log (Real.log (x : ℝ)) :=
          (le_div_iff₀ (sq_pos_of_pos hl)).mp hBT_mid
        have h2 : 3072 * C_BT * (x : ℝ) * Real.log (Real.log (x : ℝ)) ≤
            3072 * C_BT * (x : ℝ) * (η / (3072 * C_BT) * Real.log (x : ℝ)) :=
          mul_le_mul_of_nonneg_left hmid' (by positivity)
        have h3 : 3072 * C_BT * (x : ℝ) * (η / (3072 * C_BT) * Real.log (x : ℝ)) =
            (η * (x : ℝ)) * Real.log (x : ℝ) := by
          have hne : 3072 * C_BT ≠ 0 := (mul_pos (by norm_num) hC_BT).ne'
          calc
            3072 * C_BT * (x : ℝ) * (η / (3072 * C_BT) * Real.log (x : ℝ))
                = ((3072 * C_BT) * (η / (3072 * C_BT))) * (x : ℝ) * Real.log (x : ℝ) := by ring
            _ = (η * (x : ℝ)) * Real.log (x : ℝ) := by rw [mul_div_cancel₀ η hne]
        have h4 : ((∑ q ∈ midQs, ((ap q).card : ℝ)) * Real.log (x : ℝ)) * Real.log (x : ℝ) ≤
            (η * (x : ℝ)) * Real.log (x : ℝ) := by
          calc
            ((∑ q ∈ midQs, ((ap q).card : ℝ)) * Real.log (x : ℝ)) * Real.log (x : ℝ)
                = (∑ q ∈ midQs, ((ap q).card : ℝ)) * (Real.log (x : ℝ)) ^ 2 := by ring
            _ ≤ 3072 * C_BT * (x : ℝ) * Real.log (Real.log (x : ℝ)) := h1
            _ ≤ 3072 * C_BT * (x : ℝ) * (η / (3072 * C_BT) * Real.log (x : ℝ)) := h2
            _ = (η * (x : ℝ)) * Real.log (x : ℝ) := h3
        exact le_of_mul_le_mul_right h4 hl
      have hc' := mul_le_mul_of_nonneg_left hcount (show 0 ≤ (2 / 5 : ℝ) * ε by positivity)
      have hb := mul_le_mul_of_nonneg_right hcard_real hl.le
      apply (mul_lt_mul_iff_left₀ hl).mp
      dsimp [η, c] at hsr hmidBound hc'
      nlinarith only [hb, hsr, hmidBound, hc',
        mul_lt_mul_of_pos_right hsmall hl,
        mul_lt_mul_of_pos_right hlarge hl,
        mul_pos (mul_pos hε hπ) hl]
    obtain ⟨N, hN⟩ := eventually_atTop.mp hEv_x
    apply eventually_atTop.mpr
    refine ⟨N + 1, ?_⟩
    intro b_lim hb_lim
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show b_lim ≠ 0 by omega)
    have hden : ({p : ℕ | p.Prime} ∩ Set.Iio (n + 1)) = (n.primesLE : Set ℕ) := by
      ext p
      simp [Nat.mem_primesLE, and_comm]
    have hnum : (badSet P ∩ {p : ℕ | p.Prime}) ∩ Set.Iio (n + 1) =
        (n.primesLE.filter (fun p => p ∈ badSet P) : Set ℕ) := by
      ext p
      simp only [Finset.mem_coe, Finset.mem_filter, Nat.mem_primesLE,
        Set.mem_inter_iff, Set.mem_Iio, Set.mem_ofPred_eq, Nat.lt_succ_iff]
      tauto
    change (badSet P).partialDensity {p | p.Prime} (n + 1) < ε
    rw [Set.partialDensity, hden, hnum, Set.ncard_coe_finset, Set.ncard_coe_finset,
      Nat.primesLE_card_eq_primeCounting]
    exact hN n (by omega)
  apply relative_sieve {p : ℕ | p.Prime} (S a) F badSet atTop _ _ _ _
    hFiniteSieve artin_prod_limit hTail
  · intro P p hp
    obtain ⟨hp, gen⟩ := hp
    obtain ⟨nz, criterion⟩ := (generator_iff p a hp).mp gen
    exact ⟨hp, nz, fun q _ => criterion q⟩
  · intro P p hp
    obtain ⟨hp, nz, small⟩ := hp
    by_cases h : ∀ q : Nat.Primes, q.val ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q.val) ≠ 1
    · exact Or.inl ⟨hp, (generator_iff p a hp).mpr ⟨nz, h⟩⟩
    · push Not at h
      obtain ⟨q, hd, he⟩ := h
      exact Or.inr ⟨hp, nz, q, fun mem => small q mem hd he, hd, he⟩

end OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_ii_R1
