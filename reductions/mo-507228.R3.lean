import OMAStatements.S_mo_507228
import Mathlib

/-!
For the LCM problem, prime powers of k! give the least possible sum,
which is at most the proposed exponential threshold. Thus it remains
to propagate attainable sums to their successors only for k ≥ 5.
Finite covers with periods 240 and 288 settle k = 3 and k = 4. For products,
a single eventual backwards translation of ANY positive step is
enough in dimension three: the multiples of 2d³+1 occur explicitly,
and (2d³+1)n is n plus a nonnegative multiple of d.
-/
namespace OMA.R_mo_507228_R3
open OMA.S_mo_507228
open scoped BigOperators

private theorem sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    (∑ i ∈ s, (f i - 1)) ≤ (∏ i ∈ s, f i) - 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    have hf' : ∀ j ∈ s, 0 < f j := fun j hj => hf j (Finset.mem_insert_of_mem hj)
    have hp : 0 < ∏ j ∈ s, f j := Finset.prod_pos hf'
    have hlocal (x y : ℕ) (hx : 0 < x) (hy : 0 < y) :
        x - 1 + (y - 1) ≤ x * y - 1 := by
      obtain ⟨x, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hx.ne'
      obtain ⟨y, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hy.ne'
      simp [Nat.succ_mul, Nat.mul_succ]
    rw [Finset.sum_insert hi, Finset.prod_insert hi]
    exact (Nat.add_le_add_left (ih hf') _).trans
      (hlocal _ _ (hf i (Finset.mem_insert_self _ _)) hp)

/-- The cost of any selected prime powers of a positive integer is at most the
integer minus one, even when the selection contains primes absent from it. -/
theorem prime_cost_le (s : Finset ℕ) (n : ℕ) (hn : 0 < n) :
    (∑ p ∈ s, (p ^ n.factorization p - 1)) ≤ n - 1 := by
  have hrestrict : (∑ p ∈ s ∩ n.primeFactors, (p ^ n.factorization p - 1)) =
      ∑ p ∈ s, (p ^ n.factorization p - 1) := by
    apply Finset.sum_subset Finset.inter_subset_left
    intro p hps hp
    have hz : p ∉ n.primeFactors := fun h => hp (Finset.mem_inter.mpr ⟨hps, h⟩)
    have he : n.factorization p = 0 := Finsupp.notMem_support_iff.mp hz
    simp [he]
  rw [← hrestrict]
  calc
    _ ≤ ∑ p ∈ n.primeFactors, (p ^ n.factorization p - 1) :=
      Finset.sum_le_sum_of_subset Finset.inter_subset_right
    _ ≤ (∏ p ∈ n.primeFactors, p ^ n.factorization p) - 1 :=
      sum_cost_le_product _ _ fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos _
    _ = n - 1 := by rw [← Nat.prod_primeFactors_pow_factorization hn.ne']

/-- Every full prime-power factor of a divisor of the lcm occurs in one summand.
Charging the factors to those summands gives the sharpened additive lower bound. -/
theorem lcm_cost_lower {k N : ℕ} (a : Fin k → ℕ) (hN : 0 < N) (ha : ∀ i, 0 < a i)
    (hd : N ∣ Finset.univ.lcm a) :
    k + ∑ p ∈ N.primeFactors, (p ^ N.factorization p - 1) ≤ ∑ i, a i := by
  classical
  have hne : ∀ i ∈ (Finset.univ : Finset (Fin k)), a i ≠ 0 := fun i _ => (ha i).ne'
  have hcm : Finset.univ.lcm a ≠ 0 := Finset.lcm_ne_zero_iff.mpr hne
  have hpow (p : ℕ) (hp : p ∈ N.primeFactors) :
      p ^ N.factorization p - 1 ≤ ∑ i, (p ^ (a i).factorization p - 1) := by
    have ht : 0 < N.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
    have hval : N.factorization p ≤ Finset.univ.sup (fun i => (a i).factorization p) := by
      rw [← Finset.factorization_lcm hne]
      exact (Nat.factorization_le_iff_dvd hN.ne' hcm).mpr hd p
    obtain ⟨i, hi, hmax⟩ := (Finset.le_sup_iff ht).mp hval
    exact (Nat.sub_le_sub_right (Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos hmax) 1).trans
      (Finset.single_le_sum (fun j _ => Nat.zero_le (p ^ (a j).factorization p - 1)) hi)
  have hcost : (∑ p ∈ N.primeFactors, (p ^ N.factorization p - 1)) ≤ ∑ i, (a i - 1) := calc
    _ ≤ ∑ p ∈ N.primeFactors, ∑ i, (p ^ (a i).factorization p - 1) := Finset.sum_le_sum hpow
    _ = ∑ i, ∑ p ∈ N.primeFactors, (p ^ (a i).factorization p - 1) := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun i _ => prime_cost_le _ _ (ha i)
  have hsum : (∑ i, (a i - 1)) + k = ∑ i, a i := calc
    _ = ∑ i, ((a i - 1) + 1) := by simp [Finset.sum_add_distrib]
    _ = _ := Finset.sum_congr rfl fun i _ => by have := ha i; omega
  omega

theorem factorial_dvd_run (k r : ℕ) : k.factorial ∣ ∏ i : Fin k, (r + (i : ℕ)) := by
  rw [Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
  exact r.factorial_dvd_ascFactorial k

theorem factorial_run_one (k : ℕ) : (∏ i : Fin k, (1 + (i : ℕ))) = k.factorial := by
  rw [Fin.prod_univ_eq_prod_range (fun i => 1 + i), ← Nat.ascFactorial_eq_prod_range,
    Nat.one_ascFactorial]

theorem factorial_primeFactors_card_le (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have hsub : k.factorial.primeFactors ⊆ Finset.Icc 1 k := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Finset.mem_Icc.mpr ⟨hprime.pos, hprime.dvd_factorial.mp hd⟩
  simpa using Finset.card_le_card hsub

/-- Use one slot for each full prime power of k!, and fill the remaining slots with ones. -/
theorem sumWithLcm_threshold (k : ℕ) : OMA.S_mo_507228.sumWithLcm k ((k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1))) := by
  classical
  let P := k.factorial.primeFactors
  let q (p : P) : ℕ := (p : ℕ) ^ k.factorial.factorization p
  have hq (p : P) : 0 < q p := pow_pos (Nat.prime_of_mem_primeFactors p.2).pos _
  have hbound : P.card ≤ k := factorial_primeFactors_card_le k
  let m := k - P.card
  let e : (P ⊕ Fin m) ≃ Fin k := Fintype.equivOfCardEq (by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_fin]
    dsimp [m]
    omega)
  let w : P ⊕ Fin m → ℕ := Sum.elim q (fun _ => 1)
  have hw (z : P ⊕ Fin m) : 0 < w z := by
    cases z with
    | inl p => exact hq p
    | inr i => exact Nat.zero_lt_one
  have hcop : Pairwise (fun u v => Nat.Coprime (w u) (w v)) := by
    intro u v huv
    cases u with
    | inl p =>
      cases v with
      | inl p' =>
        exact Nat.pairwise_coprime_pow_primeFactors_factorization
          (fun hp => huv (congrArg Sum.inl hp))
      | inr j => exact Nat.coprime_one_right _
    | inr i => exact Nat.coprime_one_left _
  refine ⟨1, Nat.zero_lt_one, fun i => w (e.symm i), fun i => hw _, ?_, ?_⟩
  · rw [e.symm.sum_comp w, Fintype.sum_sum_type]
    change (∑ p : P, q p) + (∑ _ : Fin m, 1) = (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1))
    have hsum : (∑ p : P, q p) = P.card + ∑ p : P, (q p - 1) := by
      calc
        _ = ∑ p : P, (1 + (q p - 1)) := Finset.sum_congr rfl fun p _ => by
          have := hq p
          omega
        _ = _ := by simp [Finset.sum_add_distrib]
    rw [hsum]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, Nat.mul_one]
    change P.card + (∑ p : P, ((p : ℕ) ^ k.factorial.factorization p - 1)) + (k - P.card) =
      k + ∑ p ∈ P, (p ^ k.factorial.factorization p - 1)
    rw [Finset.sum_coe_sort P (fun p : ℕ => p ^ k.factorial.factorization p - 1)]
    omega
  · rw [Finset.lcm_eq_prod (fun i _ j _ h => hcop (e.symm.injective.ne h)),
      e.symm.prod_comp w, Fintype.prod_sum_type, factorial_run_one]
    simpa [w, q, P] using (Nat.prod_primeFactors_coe_pow_factorization (Nat.factorial_ne_zero k)).symm

/-- The displayed sum is the least integer having a representation of the required kind. -/
theorem isLeast_sumWithLcm (k : ℕ) :
    IsLeast {n : ℕ | OMA.S_mo_507228.sumWithLcm k n} ((k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1))) := by
  refine ⟨sumWithLcm_threshold k, ?_⟩
  rintro n ⟨r, _, x, hx, rfl, hlcm⟩
  exact lcm_cost_lower x (Nat.factorial_pos k) hx (hlcm.symm ▸ factorial_dvd_run k r)

private theorem odd_le_three_pow (a : ℕ) : 2 * a + 1 ≤ 3 ^ a := by
  induction a with
  | zero => decide
  | succ a ih => rw [pow_succ]; omega

private theorem odd_prime_power_le (k p : ℕ) (hp : p.Prime) (hodd : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3 ^ (k / 2) := by
  obtain ⟨a, ha⟩ := hp.odd_of_ne_two hodd
  have hp1 : p - 1 = 2 * a := by omega
  have hv := (Nat.sub_one_mul_factorization_factorial (n := k) hp).le.trans
    (Nat.sub_le _ _)
  rw [hp1, Nat.mul_assoc] at hv
  have hab : a * k.factorial.factorization p ≤ k / 2 := by omega
  calc
    p ^ k.factorial.factorization p ≤ (3 ^ a) ^ k.factorial.factorization p :=
      Nat.pow_le_pow_left (by simpa [ha] using odd_le_three_pow a) _
    _ = 3 ^ (a * k.factorial.factorization p) := (pow_mul _ _ _).symm
    _ ≤ 3 ^ (k / 2) := Nat.pow_le_pow_right (by decide) hab

private theorem two_exponent_lt {k : ℕ} (hk : 0 < k) :
    k.factorial.factorization 2 < k := by
  have hlast := Nat.getLast_digit_ne_zero 2 hk.ne'
  have hsum := List.le_sum_of_mem (List.getLast_mem (l := Nat.digits 2 k) (Nat.digits_ne_nil_iff_ne_zero.mpr hk.ne'))
  have hleg := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at hleg
  omega

private theorem threshold_le_crude {k : ℕ} (hk : 2 ≤ k) :
    (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ k + (2 ^ (k-1) - 1) + k * 3 ^ (k/2) := by
  let S := k.factorial.primeFactors
  have hp2 : 2 ∈ S := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, Nat.prime_two.dvd_factorial.mpr hk, Nat.factorial_ne_zero k⟩
  have hsub : S.erase 2 ⊆ Finset.Icc 1 k := by
    intro p hp
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hp).2
    exact Finset.mem_Icc.mpr ⟨hprime.pos, hprime.dvd_factorial.mp hd⟩
  have hcard : (S.erase 2).card ≤ k := by simpa using Finset.card_le_card hsub
  have hsum : (∑ p ∈ S.erase 2, (p ^ k.factorial.factorization p - 1)) ≤
      k * 3 ^ (k / 2) := calc
    _ ≤ ∑ _p ∈ S.erase 2, 3 ^ (k / 2) := Finset.sum_le_sum fun p hp => by
      obtain ⟨hne, hs⟩ := Finset.mem_erase.mp hp
      exact (Nat.sub_le _ _).trans
        (odd_prime_power_le k p (Nat.prime_of_mem_primeFactors hs) hne)
    _ = (S.erase 2).card * 3 ^ (k / 2) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hcard
  have h2 : 2 ^ k.factorial.factorization 2 ≤ 2 ^ (k-1) :=
    Nat.pow_le_pow_right (by decide) (by have := two_exponent_lt (k := k) (by omega); omega)
  have hsplit := Finset.sum_erase_add S (fun p => p ^ k.factorial.factorization p - 1) hp2
  change k + (∑ p ∈ S, (p ^ k.factorial.factorization p - 1)) ≤ _
  omega

private theorem grow_two (k : ℕ) (hk : 32 ≤ k) :
    k * 3 ^ (k / 2) + k + 1 ≤ 2 ^ (k - 1) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hs : k < 34
    · interval_cases k <;> decide
    · let m := k - 2
      have hm : k = m + 2 := by dsimp [m]; omega
      have hb := ih m (by omega) (by omega)
      rw [hm]
      rw [show (m + 2) / 2 = m / 2 + 1 by omega, pow_succ]
      rw [show m + 2 - 1 = (m - 1) + 2 by omega, pow_add]
      have hc : 3 * (m + 2) ≤ 4 * m := by omega
      have hx := Nat.mul_le_mul_right (3 ^ (m/2)) hc
      nlinarith only [hx, hb, show 2 ≤ m by omega]

private theorem threshold_eq_boundedCost (k : ℕ) : (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) = (k + ∑ p ∈ (Finset.range (k + 1)).filter Nat.Prime, (p ^ (∑ i ∈ Finset.Ico 1 (Nat.log p k + 1), k / p ^ i) - 1)) := by
  have hset : k.factorial.primeFactors = (Finset.range (k+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_filter,
      Finset.mem_range, Nat.lt_succ_iff]
    exact ⟨fun ⟨hp,hd,_⟩ => ⟨hp.dvd_factorial.mp hd, hp⟩,
      fun ⟨hle,hp⟩ => ⟨hp, hp.dvd_factorial.mpr hle, k.factorial_ne_zero⟩⟩
  rw [hset]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Nat.factorization_factorial (Finset.mem_filter.mp hp).2 (Nat.lt_succ_self _)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem threshold_small_checked :
    ∀ k : Fin 32, 3 ≤ k.val → (k.val + ∑ p ∈ (Finset.range (k.val + 1)).filter Nat.Prime, (p ^ (∑ i ∈ Finset.Ico 1 (Nat.log p k.val + 1), k.val / p ^ i) - 1)) ≤ 2 ^ k.val - 2 := by
  decide +kernel

/-- The least possible LCM-sum never exceeds the exponential bound in Sun's question. -/
theorem threshold_le_two_pow_sub_two {k : ℕ} (hk : 3 ≤ k) :
    (k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤ 2 ^ k - 2 := by
  by_cases hsmall : k < 32
  · rw [threshold_eq_boundedCost]
    exact threshold_small_checked ⟨k,hsmall⟩ hk
  · have hlarge := grow_two k (by omega)
    have hcrude := threshold_le_crude (k := k) (by omega)
    have hp : 2 ^ k = 2 ^ (k-1) * 2 := by
      conv_lhs => rw [show k = (k-1) + 1 by omega, pow_succ]
    have hpos : 0 < (2 : ℕ) ^ (k-1) := by positivity
    omega

private theorem sum_doubleAt {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (∑ t, (if t = i then f t + f t else f t)) = (∑ t, f t) + f i := by
  have step (t : Fin k) : (if t = i then f t + f t else f t) = f t + (if t = i then f t else 0) := by
    by_cases h : t = i <;> simp [h]
  simp_rw [step]
  rw [Finset.sum_add_distrib]
  simp

private theorem prod_doubleAt {k : ℕ} (f : Fin k → ℕ) (i : Fin k) :
    (∏ t, (if t = i then f t + f t else f t)) = (∏ t, f t) * 2 := by
  have step (t : Fin k) : (if t = i then f t + f t else f t) = f t * (if t = i then 2 else 1) := by
    by_cases h : t = i <;> simp [h, Nat.mul_two]
  simp_rw [step]
  rw [Finset.prod_mul_distrib]
  simp

private theorem twice_sum_consecutive (k r : ℕ) :
    2 * (∑ t : Fin k, (r + t.val)) = 2 * k * r + k * (k - 1) := by
  have h := Finset.sum_range_id_mul_two k
  rw [← Fin.sum_univ_eq_sum_range (fun i => i) k] at h
  calc
    2 * (∑ t : Fin k, (r + t.val)) = 2 * (k * r + ∑ t : Fin k, t.val) := by
      simp [Finset.sum_add_distrib]
    _ = _ := by
      rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 2 (∑ t : Fin k, t.val), h]

/-- Halving one even factor and doubling a different one preserves the consecutive product
and gives the required sum under the displayed linear constraint. -/
theorem sumWithProduct_of_transfer {k n r : ℕ} (hr : 0 < r) (i j : Fin k) (hij : i ≠ j)
    (heven : Even (r + i.val))
    (hn : 2 * n + i.val = (2 * k + 1) * r + k * (k - 1) + 2 * j.val) :
    OMA.S_mo_507228.sumWithProduct k n := by
  obtain ⟨u, hu⟩ := heven
  let f (t : Fin k) : ℕ := if t = i then u else r + t.val
  have fi : f i = u := by simp [f]
  have fj : f j = r + j.val := by simp [f, hij.symm]
  have original : (fun t => if t = i then f t + f t else f t) = fun t => r + t.val := by
    funext t
    by_cases h : t = i
    · subst t
      simpa [fi] using hu.symm
    · simp [f, h]
  refine ⟨r, hr, (fun t => if t = j then f t + f t else f t), ?_, ?_, ?_⟩
  · have hpos (t : Fin k) : 0 < f t := by
      by_cases h : t = i
      · rw [h, fi]
        omega
      · simp only [f, if_neg h]
        omega
    intro t
    have hp := hpos t
    change 0 < (if t = j then f t + f t else f t)
    split <;> omega
  · have hs := sum_doubleAt f i
    rw [original, fi] at hs
    change (∑ t : Fin k, (r + t.val)) = (∑ t, f t) + u at hs
    have hsum := twice_sum_consecutive k r
    rw [sum_doubleAt, fj]
    rw [Nat.add_mul, Nat.one_mul] at hn
    clear fi fj original
    omega
  · rw [prod_doubleAt, ← prod_doubleAt f i, original]

/-- Halving one even entry and doubling another realizes every sufficiently large sum
    for a consecutive block of length at least four. -/
theorem product_parameters (k n : ℕ) (hk : 4 ≤ k)
    (hn : k * (k - 1) / 2 + 2 * k ≤ n) :
    ∃ r : ℕ, 0 < r ∧ ∃ i j : Fin k, i ≠ j ∧ Even (r + i.val) ∧
      2 * n + i.val = (2 * k + 1) * r + k * (k - 1) + 2 * j.val := by
  let c := k * (k - 1) / 2
  let x := (n - c) % (2 * k + 1)
  let t := (n - c) / (2 * k + 1)
  have hx : x < 2 * k + 1 := Nat.mod_lt _ (by omega)
  have hq : x + (2 * k + 1) * t = n - c := Nat.mod_add_div _ _
  change c + 2 * k ≤ n at hn
  have hdecomp : n = c + x + (2 * k + 1) * t := by omega
  have hc : 2 * c = k * (k - 1) := Nat.mul_div_cancel' k.even_mul_pred_self.two_dvd
  have hb : 2 * n = (2 * k + 1) * (2 * t) + k * (k - 1) + 2 * x := by
    calc
      2 * n = 2 * (c + x + (2 * k + 1) * t) := congrArg (2 * ·) hdecomp
      _ = (2 * k + 1) * (2 * t) + 2 * c + 2 * x := by ring
      _ = _ := by rw [hc]
  have htpos (hx' : x < 2 * k) : 0 < t := by
    by_cases hz : t = 0
    · rw [hz, mul_zero, add_zero] at hdecomp
      omega
    · exact Nat.pos_of_ne_zero hz
  by_cases hx0 : x = 0
  · have ht := htpos (by omega)
    refine ⟨2 * t, by omega, ⟨2, by omega⟩, ⟨1, by omega⟩,
      fun h => (by decide : (2 : ℕ) ≠ 1) (congrArg Fin.val h),
      ⟨t + 1, by dsimp; omega⟩, ?_⟩
    change 2 * n + 2 = _ + 2 * 1
    rw [hb, hx0]
  by_cases hxlast : x = 2 * k
  · refine ⟨2 * t + 2, by omega, ⟨2, by omega⟩, ⟨0, by omega⟩,
      fun h => (by decide : (2 : ℕ) ≠ 0) (congrArg Fin.val h),
      ⟨t + 2, by dsimp; omega⟩, ?_⟩
    change 2 * n + 2 = _ + 2 * 0
    rw [hb, hxlast]
    ring
  by_cases hxgap : x = k + 1
  · refine ⟨2 * t + 1, by omega, ⟨3, by omega⟩, ⟨2, by omega⟩,
      fun h => (by decide : (3 : ℕ) ≠ 2) (congrArg Fin.val h),
      ⟨t + 2, by dsimp; omega⟩, ?_⟩
    change 2 * n + 3 = _ + 2 * 2
    rw [hb, hxgap]
    ring
  by_cases hxsmall : x < k
  · have ht := htpos (by omega)
    refine ⟨2 * t, by omega, ⟨0, by omega⟩, ⟨x, hxsmall⟩, ?_,
      ⟨t, by dsimp; omega⟩, ?_⟩
    · intro h
      exact hx0 (congrArg Fin.val h).symm
    · simpa using hb
  · have hsub : k + (x - k) = x := by omega
    refine ⟨2 * t + 1, by omega, ⟨1, by omega⟩, ⟨x - k, by omega⟩, ?_,
      ⟨t + 1, by dsimp; omega⟩, ?_⟩
    · intro h
      have heq : 1 = x - k := congrArg Fin.val h
      omega
    · change 2 * n + 1 = _ + 2 * (x - k)
      rw [hb, ← hsub]
      rw [Nat.add_sub_cancel_left]
      ring

private theorem product_three_witness {n : ℕ} (r a b c : ℕ)
    (hr : 0 < r) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hs : a + b + c = n) (hp : a * b * c = r * (r + 1) * (r + 2)) :
    OMA.S_mo_507228.sumWithProduct 3 n := by
  refine ⟨r, hr, ![a, b, c], ?_, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  · simpa [Fin.sum_univ_succ, Nat.add_assoc] using hs
  · simpa [Fin.prod_univ_succ, Nat.mul_assoc] using hp

/-- Moving two equal factors outwards from the middle term gives a whole progression. -/
theorem three_product_symmetric (d t : ℕ) (hd : 0 < d) (ht : 0 < t) (hsize : 1 < d ^ 2 * t) :
    OMA.S_mo_507228.sumWithProduct 3 ((2 * d ^ 3 + 1) * t) := by
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero (show d ^ 2 * t ≠ 0 by omega)
  change d ^ 2 * t = r + 1 at hr
  have hpos : 0 < r := by omega
  refine product_three_witness r (d * r) t (d * (r + 2)) hpos (by positivity) ht
    (by positivity) ?_ ?_
  · calc
      d * r + t + d * (r + 2) = 2 * d * (r + 1) + t := by ring
      _ = (2 * d ^ 3 + 1) * t := by rw [← hr]; ring
  · calc
      d * r * t * (d * (r + 2)) = r * (d ^ 2 * t) * (r + 2) := by ring
      _ = r * (r + 1) * (r + 2) := by rw [hr]


private theorem product_tail_three (shift : ∃ d B : ℕ, 0 < d ∧ ∀ n : ℕ, B ≤ n →
  sumWithProduct 3 (n + d) → sumWithProduct 3 n) :
    ∃ B : ℕ, 0 < B ∧ ∀ n : ℕ, B ≤ n → sumWithProduct 3 n := by
  obtain ⟨d, b, hd, step⟩ := shift
  refine ⟨max b 2, by omega, ?_⟩
  intro n hn
  have retreat (j : ℕ) : sumWithProduct 3 (n + j * d) → sumWithProduct 3 n := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact fun h => ih (step _ (by omega) h)
  apply retreat (2 * d ^ 2 * n)
  rw [show n + 2 * d ^ 2 * n * d = (2 * d ^ 3 + 1) * n by ring]
  apply three_product_symmetric d n hd (by omega)
  have hp : 1 ≤ d ^ 2 := Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ hd.ne')
  have := Nat.mul_le_mul_right n hp
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem sumWithLcm_three_of_six_le (n : ℕ) (hn : 6 ≤ n) : OMA.S_mo_507228.sumWithLcm 3 n := by
  let cofactorTest (r a b c : ℕ) : Prop :=
    a ∣ (r + 1) * (r + 2) ∧ b ∣ r * (r + 2) ∧ c ∣ r * (r + 1) ∧
      (¬2 * a ∣ (r + 1) * (r + 2) ∨ ¬2 * b ∣ r * (r + 2) ∨ ¬2 * c ∣ r * (r + 1))


  have dvd_whole {u c B : ℕ} (h : c ∣ B) : c * u ∣ u * B := by
    obtain ⟨w, rfl⟩ := h
    exact ⟨w, by ring⟩

  have cofactor_dvd {u c L d B : ℕ} (hu : 0 < u) (hc : c * u ∣ L)
      (h : u * B = L * d) : c * d ∣ B := by
    obtain ⟨w, hw⟩ := hc
    refine ⟨w, Nat.eq_of_mul_eq_mul_left hu ?_⟩
    rw [h, hw]
    ring


  have three_of_cofactorTest {r a b c : ℕ} (hr : 0 < r)
      (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (h : cofactorTest r a b c) :
      OMA.S_mo_507228.sumWithLcm 3 (a * r + b * (r + 1) + c * (r + 2)) := by
    obtain ⟨h₀, h₁, h₂, hodd⟩ := h
    let x : Fin 3 → ℕ := ![a * r, b * (r + 1), c * (r + 2)]
    let F := r * (r + 1) * (r + 2)
    let L := Finset.univ.lcm x
    have upper : L ∣ F := by
      apply Finset.lcm_dvd
      intro i _
      fin_cases i
      · simpa [F, x, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using dvd_whole (u := r) h₀
      · simpa [F, x, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using dvd_whole (u := r+1) h₁
      · simpa [F, x, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using dvd_whole (u := r+2) h₂
    obtain ⟨d, hd⟩ := upper
    have divides (i : Fin 3) : x i ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    have hA : a*d ∣ (r+1)*(r+2) := cofactor_dvd hr (divides 0) (by simpa [F, mul_assoc] using hd)
    have hB : b*d ∣ r*(r+2) := cofactor_dvd (by omega) (divides 1)
      (by simpa [F, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd)
    have hC : c*d ∣ r*(r+1) := cofactor_dvd (by omega) (divides 2)
      (by simpa [F, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hd)
    have dA : d ∣ (r+1)*(r+2) := dvd_trans (dvd_mul_left d a) hA
    have dB : d ∣ r*(r+2) := dvd_trans (dvd_mul_left d b) hB
    have dC : d ∣ r*(r+1) := dvd_trans (dvd_mul_left d c) hC
    have diff : (r+1)*(r+2) + r*(r+1) = 2*(r*(r+2)) + 2 := by ring
    have dsum := dvd_add dA dC
    rw [diff] at dsum
    have dTwo : d ∣ 2 := (Nat.dvd_add_right (dvd_trans dB (dvd_mul_left _ 2))).mp dsum
    have done : d = 1 := by
      rcases (Nat.dvd_prime Nat.prime_two).mp dTwo with hi | hi
      · exact hi
      · subst d
        rcases hodd with h | h | h <;> simp_all [mul_comm]
    refine ⟨r, hr, x, ?_, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact Nat.mul_pos ha hr
      · exact Nat.mul_pos hb (by omega)
      · exact Nat.mul_pos hc (by omega)
    · simp [Fin.sum_univ_three, x]
    · have final : F = L := by simpa [done] using hd
      simpa [Fin.prod_univ_three, F, L] using final.symm

  have cofactorTest_congr {r s a b c : ℕ} (H : r ≡ s [MOD 24])
      (ha : 2*a ∣ 24) (hb : 2*b ∣ 24) (hc : 2*c ∣ 24) :
      cofactorTest s a b c → cofactorTest r a b c := by
    have h₀ := (H.add_right 1).mul (H.add_right 2)
    have h₁ := H.mul (H.add_right 2)
    have h₂ := H.mul (H.add_right 1)
    dsimp only [cofactorTest]
    rw [h₀.dvd_iff (dvd_trans (dvd_mul_left a 2) ha), h₁.dvd_iff (dvd_trans (dvd_mul_left b 2) hb),
      h₂.dvd_iff (dvd_trans (dvd_mul_left c 2) hc), h₀.dvd_iff ha, h₁.dvd_iff hb, h₂.dvd_iff hc]
    exact id

  -- Each row records (period of the block start, first start, a, b, c).
  let LcmRay := ℕ × ℕ × ℕ × ℕ × ℕ

  let start (R : LcmRay) := R.2.2.1*R.2.1 + R.2.2.2.1*(R.2.1+1) + R.2.2.2.2*(R.2.1+2)
  let step (R : LcmRay) := R.1*(R.2.2.1+R.2.2.2.1+R.2.2.2.2)
  let hits (R : LcmRay) (n : ℕ) : Prop := (start R) ≤ n ∧ (step R) ∣ n - (start R)

  let valid (R : LcmRay) : Prop :=
    0 < R.2.1 ∧ 0 < R.2.2.1 ∧ 0 < R.2.2.2.1 ∧ 0 < R.2.2.2.2 ∧
      2*R.2.2.1 ∣ 24 ∧ 2*R.2.2.2.1 ∣ 24 ∧ 2*R.2.2.2.2 ∣ 24 ∧ (step R) ∣ 240 ∧
        ∀ j : Fin 24, cofactorTest (R.2.1 + R.1*j.val) R.2.2.1 R.2.2.2.1 R.2.2.2.2

  have reaches {R : LcmRay} (H : (valid R)) {n : ℕ} (hn : (hits R) n) (q : ℕ) :
      OMA.S_mo_507228.sumWithLcm 3 (n + 240*q) := by
    obtain ⟨hfirst, ha, hb, hc, h₂a, h₂b, h₂c, hstep, htest⟩ := H
    obtain ⟨hstart, u, hu⟩ := hn
    obtain ⟨v, hv⟩ := hstep
    let t := u + v*q
    let r := R.2.1 + R.1*t
    have hcong : r ≡ R.2.1 + R.1*(t%24) [MOD 24] :=
      ((Nat.mod_modEq t 24).symm.mul_left R.1).add_left R.2.1
    have hgood := cofactorTest_congr hcong h₂a h₂b h₂c (htest ⟨t%24, Nat.mod_lt _ (by decide)⟩)
    have main := three_of_cofactorTest (r := r) (by dsimp [r]; omega) ha hb hc hgood
    have hsmall : n = (start R) + (step R)*u := by omega
    convert main using 1
    rw [hsmall, hv]
    dsimp [start, step, r, t]
    ring


  let lcmRays : List LcmRay :=
    [⟨2,1,1,1,1⟩, ⟨2,1,2,1,1⟩, ⟨2,1,1,1,2⟩, ⟨2,1,2,1,2⟩,
     ⟨4,2,1,1,2⟩, ⟨4,4,2,1,1⟩, ⟨6,1,3,1,1⟩, ⟨4,2,1,2,2⟩,
     ⟨6,3,1,1,3⟩, ⟨4,4,2,2,1⟩, ⟨6,5,3,1,1⟩, ⟨6,5,1,1,3⟩,
     ⟨6,1,6,1,1⟩, ⟨4,3,4,1,1⟩, ⟨4,3,1,1,4⟩, ⟨6,3,1,1,6⟩,
     ⟨6,5,6,1,1⟩, ⟨6,5,1,1,6⟩, ⟨12,2,6,2,2⟩, ⟨12,2,2,2,6⟩,
     ⟨12,4,6,2,2⟩, ⟨12,6,2,2,6⟩, ⟨12,8,6,2,2⟩, ⟨12,8,2,2,6⟩,
     ⟨12,10,6,2,2⟩, ⟨12,12,2,2,6⟩]

  have rays_valid : ∀ R ∈ lcmRays, (valid R) := by decide +kernel
  have rays_cover_small : ∀ j : Fin 8, ∃ R ∈ lcmRays, (hits R) (6+j.val) := by decide +kernel
  have rays_cover_period : ∀ j : Fin 240, ∃ R ∈ lcmRays, (hits R) (15+j.val) := by decide +kernel
  by_cases hsmall : n < 14
  · obtain ⟨R, hm, hhit⟩ := rays_cover_small ⟨n-6, by omega⟩
    have h := reaches (rays_valid R hm) hhit 0
    simpa [Nat.add_sub_of_le hn] using h
  by_cases hex : n = 14
  · subst n
    refine ⟨1, by decide, ![2,6,6], ?_, ?_, ?_⟩ <;> decide
  · let j : Fin 240 := ⟨(n-15)%240, Nat.mod_lt _ (by decide)⟩
    obtain ⟨R, hm, hhit⟩ := rays_cover_period j
    have h := reaches (rays_valid R hm) hhit ((n-15)/240)
    have eq : 15 + j.val + 240*((n-15)/240) = n := by dsimp [j]; omega
    rwa [eq] at h

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem sumWithLcm_four_of_thirteen_le (n : ℕ) (hn : 13 ≤ n) : OMA.S_mo_507228.sumWithLcm 4 n := by
  let fourCofactor (r : ℕ) : Fin 4 → ℕ :=
    ![(r+1)*(r+2)*(r+3), r*(r+2)*(r+3), r*(r+1)*(r+3), r*(r+1)*(r+2)]

  let fourTest (r : ℕ) (c : Fin 4 → ℕ) : Prop :=
    (∀ i, c i ∣ fourCofactor r i) ∧
      (∃ i, ¬ 2 * c i ∣ fourCofactor r i) ∧ (∃ i, ¬ 3 * c i ∣ fourCofactor r i)


  have fourCofactor_divisor {u c L q B : ℕ} (hu : 0 < u)
      (hc : c * u ∣ L) (h : u * B = L * q) : c * q ∣ B := by
    obtain ⟨w, hw⟩ := hc
    refine ⟨w, Nat.eq_of_mul_eq_mul_left hu ?_⟩
    rw [h, hw]
    ring

  let fourSum (r : ℕ) (c : Fin 4 → ℕ) : ℕ :=
    c 0*r + c 1*(r+1) + c 2*(r+2) + c 3*(r+3)


  have four_of_test {r : ℕ} {c : Fin 4 → ℕ} (hr : 0 < r) (hc : ∀ i, 0 < c i)
      (h : fourTest r c) : OMA.S_mo_507228.sumWithLcm 4 (fourSum r c) := by
    obtain ⟨hdiv, htwo, hthree⟩ := h
    let x (i : Fin 4) := c i * (r+i.val)
    let F := r*(r+1)*(r+2)*(r+3)
    let L := Finset.univ.lcm x
    have hF (i : Fin 4) : (r+i.val) * fourCofactor r i = F := by
      fin_cases i <;> dsimp [fourCofactor, F] <;> ring
    have upper : L ∣ F := by
      apply Finset.lcm_dvd
      intro i _
      rw [← hF i]
      simpa only [x, mul_comm (c i)] using Nat.mul_dvd_mul_left (r+i.val) (hdiv i)
    obtain ⟨q, hq⟩ := upper
    have hco (i : Fin 4) : c i * q ∣ fourCofactor r i :=
      fourCofactor_divisor (u := r+i.val) (L := L) (by omega)
        (Finset.dvd_lcm (f := x) (Finset.mem_univ i)) ((hF i).trans hq)
    have hd (i : Fin 4) : q ∣ fourCofactor r i :=
      (dvd_mul_left q (c i)).trans (hco i)
    have diff : fourCofactor r 0 + 3 * fourCofactor r 2 =
        3 * fourCofactor r 1 + fourCofactor r 3 + 6 := by
      dsimp [fourCofactor]
      ring
    have hsum := dvd_add (hd 0) ((hd 2).trans (dvd_mul_left _ 3))
    rw [diff] at hsum
    have h6 : q ∣ 6 := (Nat.dvd_add_right (dvd_add ((hd 1).trans (dvd_mul_left _ 3)) (hd 3))).mp hsum
    have avoid (p : ℕ) (hex : ∃ i, ¬ p * c i ∣ fourCofactor r i) : ¬ p ∣ q := by
      intro hp
      obtain ⟨i, hi⟩ := hex
      apply hi
      rw [mul_comm p]
      exact (Nat.mul_dvd_mul_left (c i) hp).trans (hco i)
    have h₂ := avoid 2 htwo
    have h₃ := avoid 3 hthree
    have hone : q = 1 := by
      have hle := Nat.le_of_dvd (by decide : 0 < 6) h6
      interval_cases q <;> first
      | rfl
      | exact False.elim (h₂ (by decide))
      | exact False.elim (h₃ (by decide))
      | norm_num at h6
    refine ⟨r, hr, x, ?_, ?_, ?_⟩
    · exact fun i => Nat.mul_pos (hc i) (by omega)
    · simp [Fin.sum_univ_four, x, fourSum]
    · have final : F = L := by simpa [hone] using hq
      simpa [Fin.prod_univ_four, F, L] using final.symm

  have fourTest_congr {r s m : ℕ} {c : Fin 4 → ℕ} (H : r ≡ s [MOD m])
      (hm : ∀ i, 6 * c i ∣ m) (ht : fourTest s c) : fourTest r c := by
    have HB (i : Fin 4) : fourCofactor r i ≡ fourCofactor s i [MOD m] := by
      fin_cases i
      · exact ((H.add_right 1).mul (H.add_right 2)).mul (H.add_right 3)
      · exact (H.mul (H.add_right 2)).mul (H.add_right 3)
      · exact (H.mul (H.add_right 1)).mul (H.add_right 3)
      · exact (H.mul (H.add_right 1)).mul (H.add_right 2)
    obtain ⟨hdiv, htwo, hthree⟩ := ht
    refine ⟨fun i => ((HB i).dvd_iff ((dvd_mul_left _ 6).trans (hm i))).mpr (hdiv i), ?_, ?_⟩
    · obtain ⟨i, hi⟩ := htwo
      exact ⟨i, fun h => hi (((HB i).dvd_iff ((Nat.mul_dvd_mul_right
        (by decide : 2 ∣ 6) (c i)).trans (hm i))).mp h)⟩
    · obtain ⟨i, hi⟩ := hthree
      exact ⟨i, fun h => hi (((HB i).dvd_iff ((Nat.mul_dvd_mul_right
        (by decide : 3 ∣ 6) (c i)).trans (hm i))).mp h)⟩

  -- Each row records (cycle length, period, first start, a, b, c, d).
  let FourRay := ℕ × ℕ × ℕ × ℕ × ℕ × ℕ × ℕ

  let coeff (R : FourRay) : Fin 4 → ℕ := ![R.2.2.2.1,R.2.2.2.2.1,R.2.2.2.2.2.1,R.2.2.2.2.2.2]
  let start (R : FourRay) := fourSum R.2.2.1 (coeff R)
  let step (R : FourRay) := R.2.1 * (R.2.2.2.1+R.2.2.2.2.1+R.2.2.2.2.2.1+R.2.2.2.2.2.2)
  let hits (R : FourRay) (n : ℕ) : Prop := (start R) ≤ n ∧ (step R) ∣ n - (start R)

  let valid (R : FourRay) : Prop :=
    0 < R.2.2.1 ∧ 0 < R.1 ∧ (∀ i, 0 < (coeff R) i) ∧
      (∀ i, 6 * (coeff R) i ∣ R.2.1 * R.1) ∧ (step R) ∣ 288 ∧
      ∀ j : Fin R.1, fourTest (R.2.2.1 + R.2.1 * j.val) (coeff R)

  have reaches {R : FourRay} (h : (valid R)) {n : ℕ} (hhit : (hits R) n) (q : ℕ) :
      OMA.S_mo_507228.sumWithLcm 4 (n + 288*q) := by
    obtain ⟨hfirst, hcycle, hpos, hmod, hstep, htest⟩ := h
    obtain ⟨hstart, u, hu⟩ := hhit
    obtain ⟨v, hv⟩ := hstep
    let t := u + v*q
    let r := R.2.2.1 + R.2.1*t
    have hcong : r ≡ R.2.2.1 + R.2.1*(t%R.1) [MOD R.2.1*R.1] :=
      ((Nat.mod_modEq t _).symm.mul_left' R.2.1).add_left R.2.2.1
    have hcert := fourTest_congr hcong hmod (htest ⟨t%R.1, Nat.mod_lt _ hcycle⟩)
    have main := four_of_test (r := r) (by dsimp [r]; omega) hpos hcert
    have heq : n = (start R) + (step R)*u := by omega
    convert main using 1
    rw [heq, hv]
    dsimp [start, step, coeff, fourSum, r, t]
    ring


  let fourRays : List FourRay :=
    [⟨36,1,1,6,2,2,6⟩, ⟨4,3,1,2,2,2,2⟩, ⟨4,3,2,2,2,2,2⟩,
     ⟨18,2,1,3,2,1,6⟩, ⟨18,2,2,6,1,2,3⟩, ⟨6,6,1,3,2,1,2⟩,
     ⟨12,3,1,6,2,2,2⟩, ⟨6,6,2,2,1,2,3⟩, ⟨12,3,1,6,6,2,2⟩,
     ⟨9,4,1,3,1,2,6⟩, ⟨12,3,1,2,2,2,6⟩, ⟨18,4,2,3,4,2,3⟩,
     ⟨6,6,4,2,3,2,1⟩, ⟨6,6,4,2,1,2,3⟩, ⟨9,4,2,3,1,2,6⟩,
     ⟨12,3,2,2,2,2,6⟩, ⟨9,4,3,6,2,1,3⟩, ⟨6,6,5,3,2,1,2⟩,
     ⟨6,6,5,1,2,3,2⟩, ⟨18,4,3,3,2,4,3⟩, ⟨9,4,4,6,2,1,3⟩,
     ⟨12,3,2,2,2,6,6⟩, ⟨1,12,1,2,1,1,2⟩, ⟨2,12,1,4,1,1,2⟩,
     ⟨3,12,1,2,3,1,2⟩, ⟨1,12,4,2,1,1,2⟩, ⟨1,12,5,2,1,1,2⟩,
     ⟨36,4,1,3,1,8,6⟩, ⟨1,12,8,2,1,1,2⟩, ⟨18,4,2,3,1,2,12⟩,
     ⟨2,12,1,1,1,4,2⟩, ⟨3,12,2,3,2,2,1⟩, ⟨3,12,2,1,2,2,3⟩,
     ⟨3,12,4,2,3,1,2⟩, ⟨3,12,7,3,2,2,1⟩, ⟨9,8,4,3,2,4,3⟩,
     ⟨3,12,7,1,2,2,3⟩, ⟨2,12,8,2,4,1,1⟩, ⟨2,12,8,2,1,1,4⟩,
     ⟨2,12,10,1,4,2,1⟩, ⟨6,12,1,3,3,4,2⟩, ⟨3,12,1,1,3,2,6⟩,
     ⟨3,12,4,6,3,1,2⟩, ⟨6,12,4,6,1,1,4⟩, ⟨6,12,5,4,1,1,6⟩,
     ⟨3,12,5,2,1,3,6⟩, ⟨6,12,7,1,6,4,1⟩, ⟨3,12,8,6,2,3,1⟩,
     ⟨3,12,10,3,6,2,1⟩, ⟨4,12,10,1,8,2,1⟩, ⟨4,12,11,1,2,8,1⟩,
     ⟨3,12,11,1,2,6,3⟩, ⟨2,6,1,1,2,1,2⟩, ⟨3,12,1,1,3,2,2⟩,
     ⟨6,6,1,3,6,1,2⟩, ⟨2,12,2,1,4,2,1⟩, ⟨3,12,4,2,2,1,3⟩,
     ⟨6,6,2,2,1,6,3⟩, ⟨18,4,2,12,1,2,3⟩, ⟨3,12,5,3,1,2,2⟩,
     ⟨2,12,7,1,2,4,1⟩, ⟨2,12,4,2,2,4,4⟩, ⟨2,12,5,4,4,2,2⟩,
     ⟨3,12,8,2,2,3,1⟩, ⟨3,12,10,1,3,2,2⟩, ⟨18,4,3,3,2,1,12⟩,
     ⟨3,12,11,2,2,3,1⟩]

  have fourRays_valid : ∀ R ∈ fourRays, (valid R) := by decide +kernel

  have fourRays_small : ∀ j : Fin 7, ∃ R ∈ fourRays, (hits R) (15+j.val) := by decide +kernel

  have fourRays_period : ∀ j : Fin 288, ∃ R ∈ fourRays, (hits R) (23+j.val) := by decide +kernel
  by_cases h13 : n = 13
  · subst n
    refine ⟨1, by decide, ![1,1,3,8], ?_, ?_, ?_⟩ <;> decide
  by_cases h14 : n = 14
  · subst n
    refine ⟨1, by decide, ![1,2,3,8], ?_, ?_, ?_⟩ <;> decide
  by_cases h22 : n = 22
  · subst n
    refine ⟨1, by decide, ![4,4,6,8], ?_, ?_, ?_⟩ <;> decide
  by_cases hsmall : n < 22
  · obtain ⟨R, hm, hhit⟩ := fourRays_small ⟨n-15, by omega⟩
    have h := reaches (fourRays_valid R hm) hhit 0
    simpa [Nat.add_sub_of_le (show 15 ≤ n by omega)] using h
  · let j : Fin 288 := ⟨(n-23)%288, Nat.mod_lt _ (by decide)⟩
    obtain ⟨R, hm, hhit⟩ := fourRays_period j
    have h := reaches (fourRays_valid R hm) hhit ((n-23)/288)
    have heq : 23+j.val+288*((n-23)/288) = n := by dsimp [j]; omega
    rwa [heq] at h

def H1 : Prop := ∀ k n : ℕ, 5 ≤ k → sumWithLcm k n → sumWithLcm k (n + 1)

def H2 : Prop := ∃ d B : ℕ, 0 < d ∧ ∀ n : ℕ, B ≤ n →
  sumWithProduct 3 (n + d) → sumWithProduct 3 n

theorem main : H1 → H2 → type_of% @OMA.S_mo_507228.main := by
  intro successor shift k hk
  let t := k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)
  have least : IsLeast {n : ℕ | sumWithLcm k n} t := isLeast_sumWithLcm k
  have all (n : ℕ) (hn : t ≤ n) : sumWithLcm k n := by
    induction n, hn using Nat.le_induction with
    | base => exact least.1
    | succ n _ ih =>
      by_cases h : 5 ≤ k
      · exact successor k n h ih
      · have cases : k = 3 ∨ k = 4 := by omega
        rcases cases with rfl | rfl
        · apply sumWithLcm_three_of_six_le
          have lower := least.2 ih
          have hmin : t = 6 := by decide +kernel
          rw [hmin] at lower
          omega
        · apply sumWithLcm_four_of_thirteen_le
          have lower := least.2 ih
          have hmin : t = 13 := by decide +kernel
          rw [hmin] at lower
          omega
  refine ⟨fun n h => all n ((threshold_le_two_pow_sub_two hk).trans h),
    ⟨t, by dsimp [t]; omega, fun n => ⟨fun h => least.2 h, all n⟩⟩, ?_⟩
  by_cases h : k = 3
  · subst k
    exact product_tail_three shift
  · refine ⟨k * (k - 1) / 2 + 2 * k, by omega, ?_⟩
    intro n hn
    obtain ⟨r, hr, i, j, hij, he, eq⟩ := product_parameters k n (by omega) hn
    exact sumWithProduct_of_transfer hr i j hij he eq

end OMA.R_mo_507228_R3
