import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1
import Mathlib

/-! For every prime `q ≥ 7` the set in the step is empty, so only `q = 3` and `q = 5` remain.
Reason: when `q ≠ 3`, every prime of `S` other than `3` is `1` modulo `3`; each odd prime `r ≠ q`
dividing some `1 + p` lies in `S`, and no prime divides two different `1 + p`. Choosing for each
prime its least odd child gives disjoint increasing chains with `p ≥ 2 c - 1` at every step, so
the reciprocals of all primes outside `3, 7, 13, 31, 61, 103, 127, 487, 823` are bounded by
`∑ 2 / (x - 1)` over the chain bottoms: primes `2 ^ v * q ^ k - 1`, whose exponents obey a parity
condition modulo `3` (a geometric sum below `2/25` for `q ≥ 11`, `q ≠ 13`, below `13/108` for
`q = 13`, and below `5/54` for `q = 7`, where the pair `(1, 1)` is the listed prime `13`), and the
parents of the eight listed primes, which are forced far out by congruences modulo `6`. Checking
all membership patterns of those eight primes shows `∏ (1 + 1/p)` stays below the value
`2^(a+1) q^e / ((1 + 2^a)(1 + q^e))` forced by the equation.
The chain decomposition, the parity count and the special bounds for `7` and `13` are due to
@ZenithRains, who wrote them out in the discussion of this reduction. -/

-- Reduction Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2.R2 of step Erdos1052.erdos_1052.R2.H2.R1.H2.R1.H1.R1.H2
-- Credit: @goncalomsdias

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2

open Finset

/-- A product of distinct primes is not divisible by the square of a prime. -/
lemma not_sq_dvd_prod (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (r : ℕ) (hr : r.Prime) :
    ¬ r * r ∣ ∏ z ∈ S, z := by
  intro h
  have h1 : r ∣ ∏ z ∈ S, z := dvd_trans (dvd_mul_right r r) h
  obtain ⟨z, hz, hzr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h1
  have hz' : r = z := (Nat.prime_dvd_prime_iff_eq hr (hS z hz)).mp hzr
  subst hz'
  rw [← Finset.mul_prod_erase S (fun z => z) hz] at h
  have h2 : r ∣ ∏ z ∈ S.erase r, z := Nat.dvd_of_mul_dvd_mul_left hr.pos h
  obtain ⟨w, hw, hwr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h2
  have hwS := Finset.mem_erase.mp hw
  exact hwS.1 ((Nat.prime_dvd_prime_iff_eq hr (hS w hwS.2)).mp hwr).symm

lemma closure_mem {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p r : ℕ} (hp : p ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q) (hd : r ∣ 1 + p) :
    r ∈ S := by
  have h1 : r ∣ ∏ p ∈ S, (1 + p) := dvd_trans hd (Finset.dvd_prod_of_mem (fun p => 1 + p) hp)
  have h2 : r ∣ 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p := by rw [← hE]; exact dvd_mul_of_dvd_right h1 _
  rcases (hr.dvd_mul).mp h2 with h | h
  · rcases (hr.dvd_mul).mp h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) hr2
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h)) hrq
  · obtain ⟨z, hz, hzr⟩ := (hr.prime.dvd_finsetProd_iff _).mp h
    rw [(Nat.prime_dvd_prime_iff_eq hr (hS z hz)).mp hzr]; exact hz

lemma single_supplier {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    {p p' r : ℕ} (hp : p ∈ S) (hp' : p' ∈ S) (hr : r.Prime) (hr2 : r ≠ 2) (hrq : r ≠ q)
    (hd : r ∣ 1 + p) (hd' : r ∣ 1 + p') : p = p' := by
  by_contra hne
  have h9 : r * r ∣ ∏ z ∈ S, (1 + z) := by
    rw [← Finset.mul_prod_erase S (fun z => 1 + z) hp]
    exact mul_dvd_mul hd (dvd_trans hd' (Finset.dvd_prod_of_mem (fun z => 1 + z)
      (Finset.mem_erase.mpr ⟨fun h => hne h.symm, hp'⟩)))
  have hR : r * r ∣ 2 ^ (a + 1) * q ^ e * ∏ z ∈ S, z := by
    rw [← hE]; exact dvd_mul_of_dvd_right h9 _
  have hnd : ¬ r ∣ 2 ^ (a + 1) * q ^ e := by
    intro h
    rcases (hr.dvd_mul).mp h with h | h
    · exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h))
    · exact hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow h))
  have hco : Nat.Coprime (r * r) (2 ^ (a + 1) * q ^ e) :=
    Nat.Coprime.mul_left ((hr.coprime_iff_not_dvd).mpr hnd) ((hr.coprime_iff_not_dvd).mpr hnd)
  exact not_sq_dvd_prod S hS r hr (hco.dvd_of_dvd_mul_left hR)

lemma ratio_eq {q e a : ℕ} {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    ∏ p ∈ S, (1 + 1 / (p : ℚ)) =
      ((2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e) / ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) := by
  have hpos : ∀ p ∈ S, (p : ℚ) ≠ 0 := fun p hp => by exact_mod_cast (hS p hp).ne_zero
  have h1 : ∏ p ∈ S, (1 + 1 / (p : ℚ)) = (∏ p ∈ S, (1 + (p : ℚ))) / ∏ p ∈ S, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have := hpos p hp
    field_simp
    ring
  have hEq : ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) * ∏ p ∈ S, (1 + (p : ℚ)) =
      (2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e * ∏ p ∈ S, (p : ℚ) := by
    have h := congrArg (fun n : ℕ => (n : ℚ)) hE
    push_cast at h
    exact h
  have hP : (∏ p ∈ S, (p : ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr hpos
  have hD : ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) ≠ 0 := by positivity
  rw [h1, div_eq_div_iff hP hD]
  linear_combination hEq

/-- For nonnegative `x i` with sum below one, `∏ (1 + x i) ≤ 1 / (1 - ∑ x i)`. -/
lemma prod_one_add_le {ι : Type*} (s : Finset ι) (x : ι → ℚ) (hx : ∀ i ∈ s, 0 ≤ x i)
    (hs : ∑ i ∈ s, x i < 1) : (∏ i ∈ s, (1 + x i)) * (1 - ∑ i ∈ s, x i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha] at *
    have hxa : 0 ≤ x a := hx a (Finset.mem_insert_self a s)
    have hxs : ∀ i ∈ s, 0 ≤ x i := fun i hi => hx i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg hxs
    have ih' := ih hxs (by linarith)
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg (fun i hi => by linarith [hxs i hi])
    nlinarith [mul_nonneg hP (mul_nonneg hxa (add_nonneg hxa hsum))]

lemma geomIco (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (m n : ℕ) :
    ∑ i ∈ Finset.Ico m n, x ^ i ≤ x ^ m / (1 - x) := by
  rw [Finset.sum_Ico_eq_sum_range]
  have h1 : ∑ k ∈ Finset.range (n - m), x ^ (m + k) = x ^ m * ∑ k ∈ Finset.range (n - m), x ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun k _ => pow_add x m k)
  rw [h1]
  have h2 := mul_neg_geom_sum x (n - m)
  have hpos : 0 < 1 - x := by linarith
  have h3 : ∑ k ∈ Finset.range (n - m), x ^ k ≤ 1 / (1 - x) := by
    rw [le_div_iff₀ hpos]
    have : (1 : ℚ) - x ^ (n - m) ≤ 1 := by linarith [pow_nonneg hx0 (n - m)]
    linarith [h2]
  calc x ^ m * ∑ k ∈ Finset.range (n - m), x ^ k ≤ x ^ m * (1 / (1 - x)) :=
        mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 m)
    _ = x ^ m / (1 - x) := by ring

lemma leaf_form {q p : ℕ} (hq2 : q ≠ 2)
    (hleaf : ∀ r, r.Prime → r ∣ 1 + p → r = 2 ∨ r = q) :
    1 + p = 2 ^ (1 + p).factorization 2 * q ^ (1 + p).factorization q := by
  have hn : 1 + p ≠ 0 := by omega
  have hsupp : (1 + p).factorization.support ⊆ ({2, q} : Finset ℕ) := by
    intro r hr
    rw [Nat.support_factorization] at hr
    have h := Nat.mem_primeFactors.mp hr
    rcases hleaf r h.1 h.2.1 with h | h <;> simp [h]
  have h := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod_of_support_subset _ hsupp _ (by intros; simp)] at h
  rw [Finset.prod_pair hq2.symm] at h
  exact h.symm


/-- Potential inequality: charge every element of `I` to its child `c x`. -/
lemma potential (Q I : Finset ℕ) (c : ℕ → ℕ) (hIQ : I ⊆ Q) (hcQ : ∀ x ∈ I, c x ∈ Q)
    (hinj : Set.InjOn c (I : Set ℕ)) (hge : ∀ x ∈ I, 2 * c x ≤ 1 + x) (h2 : ∀ x ∈ Q, 2 ≤ x) :
    ∑ x ∈ Q, (1 / (x : ℚ)) ≤ ∑ x ∈ Q \ I, (2 / ((x : ℚ) - 1)) := by
  classical
  have hCQ : I.image c ⊆ Q := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact hcQ x hx
  have e1 := Finset.sum_sdiff (f := fun x : ℕ => (1 / (x : ℚ))) hCQ
  have e2 : ∑ y ∈ I.image c, (1 / (y : ℚ)) = ∑ x ∈ I, (1 / ((c x : ℕ) : ℚ)) :=
    Finset.sum_image (f := fun y : ℕ => (1 / (y : ℚ))) hinj
  have e3 : ∑ y ∈ I.image c, (2 / ((y : ℚ) - 1)) = ∑ x ∈ I, (2 / (((c x : ℕ) : ℚ) - 1)) :=
    Finset.sum_image (f := fun y : ℕ => (2 / ((y : ℚ) - 1))) hinj
  have e4 := Finset.sum_sdiff (f := fun x : ℕ => (2 / ((x : ℚ) - 1))) hCQ
  have e5 := Finset.sum_sdiff (f := fun x : ℕ => (2 / ((x : ℚ) - 1))) hIQ
  have t1 : ∑ x ∈ I, (1 / ((c x : ℕ) : ℚ)) ≤
      ∑ x ∈ I, (2 / (((c x : ℕ) : ℚ) - 1) - 2 / ((x : ℚ) - 1)) := by
    apply Finset.sum_le_sum
    intro x hx
    have hc2 : (2 : ℚ) ≤ ((c x : ℕ) : ℚ) := by exact_mod_cast h2 (c x) (hcQ x hx)
    have hx2 : (2 : ℚ) * ((c x : ℕ) : ℚ) ≤ 1 + (x : ℚ) := by exact_mod_cast hge x hx
    have a : 2 / ((x : ℚ) - 1) ≤ 1 / (((c x : ℕ) : ℚ) - 1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
    have b : 1 / ((c x : ℕ) : ℚ) ≤ 1 / (((c x : ℕ) : ℚ) - 1) :=
      one_div_le_one_div_of_le (by linarith) (by linarith)
    have d : 2 / (((c x : ℕ) : ℚ) - 1) = 1 / (((c x : ℕ) : ℚ) - 1) + 1 / (((c x : ℕ) : ℚ) - 1) := by
      ring
    linarith
  have t2 : ∑ y ∈ Q \ I.image c, (1 / (y : ℚ)) ≤ ∑ y ∈ Q \ I.image c, (2 / ((y : ℚ) - 1)) := by
    apply Finset.sum_le_sum
    intro y hy
    have hy2 : (2 : ℚ) ≤ (y : ℚ) := by exact_mod_cast h2 y (Finset.mem_sdiff.mp hy).1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  rw [Finset.sum_sub_distrib] at t1
  linarith


/-- Geometric sum over one residue class modulo 2. -/
lemma geomPar (x : ℚ) (hx0 : 0 ≤ x) (hx1 : x < 1) (r N : ℕ) :
    ∑ v ∈ (Finset.range N).filter (fun v => r ≤ v ∧ v % 2 = r % 2), x ^ v ≤ x ^ r / (1 - x ^ 2) := by
  classical
  have hsub : (Finset.range N).filter (fun v => r ≤ v ∧ v % 2 = r % 2) ⊆
      (Finset.range N).image (fun i => 2 * i + r) := by
    intro v hv
    obtain ⟨hvN, hrv, hpar⟩ := Finset.mem_filter.mp hv
    rw [Finset.mem_range] at hvN
    exact Finset.mem_image.mpr ⟨(v - r) / 2, Finset.mem_range.mpr (by omega), by omega⟩
  have hinj : Set.InjOn (fun i => 2 * i + r) (Finset.range N : Set ℕ) := by
    intro i _ j _ h
    simp only at h
    omega
  have hx2 : x ^ 2 < 1 := by nlinarith
  have hx20 : 0 ≤ x ^ 2 := by positivity
  have hpos : 0 < 1 - x ^ 2 := by linarith
  have h2 := mul_neg_geom_sum (x ^ 2) N
  have h3 : ∑ i ∈ Finset.range N, (x ^ 2) ^ i ≤ 1 / (1 - x ^ 2) := by
    rw [le_div_iff₀ hpos]
    have : (1 : ℚ) - (x ^ 2) ^ N ≤ 1 := by linarith [pow_nonneg hx20 N]
    linarith [h2]
  calc ∑ v ∈ (Finset.range N).filter (fun v => r ≤ v ∧ v % 2 = r % 2), x ^ v
      ≤ ∑ v ∈ (Finset.range N).image (fun i => 2 * i + r), x ^ v :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun v _ _ => pow_nonneg hx0 v)
    _ = ∑ i ∈ Finset.range N, x ^ (2 * i + r) := Finset.sum_image hinj
    _ = x ^ r * ∑ i ∈ Finset.range N, (x ^ 2) ^ i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ => by rw [pow_add, pow_mul]; ring)
    _ ≤ x ^ r * (1 / (1 - x ^ 2)) := mul_le_mul_of_nonneg_left h3 (pow_nonneg hx0 r)
    _ = x ^ r / (1 - x ^ 2) := by ring

lemma sumOddAny {q : ℕ} (hq : 19 ≤ q) (V : ℕ) :
    ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1),
      2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 ≤ 2 / 25 := by
  classical
  have hqq : (19 : ℚ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hb1 : (1 / (q : ℚ)) < 1 := by rw [div_lt_one hq0]; linarith
  set O := (Finset.range V).filter (fun v => 1 ≤ v ∧ v % 2 = 1 % 2) with hO
  have hsub : (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1) ⊆
      O ×ˢ Finset.Ico 1 V := by
    intro x hx
    obtain ⟨hx1, hpar⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hk⟩ := Finset.mem_product.mp hx1
    rw [Finset.mem_Ico] at hv
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.2, hv.1, by omega⟩, hk⟩
  have gO := geomPar (1 / 2 : ℚ) (by norm_num) (by norm_num) 1 V
  have gK := geomIco (1 / (q : ℚ)) (by positivity) hb1 1 V
  have gO' : ∑ v ∈ O, (1 / 2 : ℚ) ^ v ≤ 2 / 3 := by rw [hO]; norm_num at gO ⊢; linarith
  have gK' : ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k ≤ 1 / ((q : ℚ) - 1) := by
    refine le_trans gK ?_
    rw [pow_one, div_le_div_iff₀ (by linarith [hb1]) hq1]
    have : (1 / (q : ℚ)) * q = 1 := by field_simp
    nlinarith
  have nO : 0 ≤ ∑ v ∈ O, (1 / 2 : ℚ) ^ v := Finset.sum_nonneg (fun _ _ => by positivity)
  have nK : 0 ≤ ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : (0 : ℚ) ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) := by positivity
  calc ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1),
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2
      ≤ ∑ x ∈ O ×ˢ Finset.Ico 1 V,
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    _ = 2 * (q : ℚ) / ((q : ℚ) - 1) *
        ((∑ v ∈ O, (1 / 2 : ℚ) ^ v) * ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        ring
    _ ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul gO' gK' nK (by norm_num)) hC
    _ ≤ 2 / 25 := by
        have e : 2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) - 1))) =
            4 * (q : ℚ) / (3 * ((q : ℚ) - 1) ^ 2) := by
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [mul_nonneg (sub_nonneg.mpr hqq) (sub_nonneg.mpr hqq)]

lemma sumOddSum {q : ℕ} (hq : 11 ≤ q) (V : ℕ) :
    ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => (x.1 + x.2) % 2 = 1),
      2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 ≤ 2 / 25 := by
  classical
  have hqq : (11 : ℚ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hb0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
  have hb1 : (1 / (q : ℚ)) < 1 := by rw [div_lt_one hq0]; linarith
  set O := (Finset.range V).filter (fun v => 1 ≤ v ∧ v % 2 = 1 % 2) with hO
  set E := (Finset.range V).filter (fun v => 2 ≤ v ∧ v % 2 = 2 % 2) with hE
  have hsub : (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => (x.1 + x.2) % 2 = 1) ⊆
      (O ×ˢ E) ∪ (E ×ˢ O) := by
    intro x hx
    obtain ⟨hx1, hpar⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hk⟩ := Finset.mem_product.mp hx1
    rw [Finset.mem_Ico] at hv hk
    rw [Finset.mem_union]
    by_cases hv2 : x.1 % 2 = 1
    · left
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.2, hv.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.2, by omega, by omega⟩⟩
    · right
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.2, by omega, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk.2, hk.1, by omega⟩⟩
  have hdisj : Disjoint (O ×ˢ E) (E ×ˢ O) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [hO, hE, Finset.mem_product, Finset.mem_filter] at h1 h2
    omega
  have aO := geomPar (1 / 2 : ℚ) (by norm_num) (by norm_num) 1 V
  have aE := geomPar (1 / 2 : ℚ) (by norm_num) (by norm_num) 2 V
  have bO := geomPar (1 / (q : ℚ)) hb0 hb1 1 V
  have bE := geomPar (1 / (q : ℚ)) hb0 hb1 2 V
  have aO' : ∑ v ∈ O, (1 / 2 : ℚ) ^ v ≤ 2 / 3 := by rw [hO]; norm_num at aO ⊢; linarith
  have aE' : ∑ v ∈ E, (1 / 2 : ℚ) ^ v ≤ 1 / 3 := by rw [hE]; norm_num at aE ⊢; linarith
  have hqq2 : (0 : ℚ) < (q : ℚ) ^ 2 - 1 := by nlinarith
  have bO' : ∑ k ∈ O, (1 / (q : ℚ)) ^ k ≤ (q : ℚ) / ((q : ℚ) ^ 2 - 1) := by
    rw [hO]
    refine le_trans bO (le_of_eq ?_)
    field_simp
  have bE' : ∑ k ∈ E, (1 / (q : ℚ)) ^ k ≤ 1 / ((q : ℚ) ^ 2 - 1) := by
    rw [hE]
    refine le_trans bE (le_of_eq ?_)
    field_simp
  have nn : ∀ s : Finset ℕ, ∀ y : ℚ, 0 ≤ y → 0 ≤ ∑ v ∈ s, y ^ v :=
    fun s y hy => Finset.sum_nonneg (fun _ _ => pow_nonneg hy _)
  have hC : (0 : ℚ) ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) := by positivity
  have prodsum : ∀ s t : Finset ℕ, ∑ x ∈ s ×ˢ t,
      2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 =
      2 * (q : ℚ) / ((q : ℚ) - 1) * ((∑ v ∈ s, (1 / 2 : ℚ) ^ v) * ∑ k ∈ t, (1 / (q : ℚ)) ^ k) := by
    intro s t
    rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro v _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro k _
    ring
  have t1 := mul_le_mul aO' bE' (nn E _ hb0) (by norm_num)
  have t2 := mul_le_mul aE' bO' (nn O _ hb0) (by norm_num)
  calc ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => (x.1 + x.2) % 2 = 1),
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2
      ≤ ∑ x ∈ (O ×ˢ E) ∪ (E ×ˢ O),
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    _ = 2 * (q : ℚ) / ((q : ℚ) - 1) * ((∑ v ∈ O, (1 / 2 : ℚ) ^ v) * ∑ k ∈ E, (1 / (q : ℚ)) ^ k) +
        2 * (q : ℚ) / ((q : ℚ) - 1) * ((∑ v ∈ E, (1 / 2 : ℚ) ^ v) * ∑ k ∈ O, (1 / (q : ℚ)) ^ k) := by
        rw [Finset.sum_union hdisj, prodsum, prodsum]
    _ ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) ^ 2 - 1))) +
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 3 * ((q : ℚ) / ((q : ℚ) ^ 2 - 1))) :=
        add_le_add (mul_le_mul_of_nonneg_left t1 hC) (mul_le_mul_of_nonneg_left t2 hC)
    _ ≤ 2 / 25 := by
        have e : 2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) ^ 2 - 1))) +
            2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 3 * ((q : ℚ) / ((q : ℚ) ^ 2 - 1))) =
            2 * (q : ℚ) * ((q : ℚ) + 2) / (3 * ((q : ℚ) - 1) * ((q : ℚ) ^ 2 - 1)) := by
          field_simp
          ring
        rw [e, div_le_div_iff₀ (by positivity) (by norm_num)]
        have ht : (0 : ℚ) ≤ (q : ℚ) - 11 := by linarith
        nlinarith [mul_nonneg ht ht, mul_nonneg (mul_nonneg ht ht) ht]

lemma pow_mod3_two (b v : ℕ) (hb : b % 3 = 2) : b ^ v % 3 = if v % 2 = 0 then 1 else 2 := by
  induction v with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.mul_mod, ih, hb]
    split_ifs <;> omega

lemma pow_mod3_one (b v : ℕ) (hb : b % 3 = 1) : b ^ v % 3 = 1 := by
  rw [Nat.pow_mod, hb]; simp
lemma leaf_gen {q : ℕ} (hq : 7 ≤ q) (Lf : Finset ℕ) (par : ℕ → ℕ → Prop) (B : ℚ)
    [DecidablePred fun x : ℕ × ℕ => par x.1 x.2]
    (hsum : ∀ V : ℕ, ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => par x.1 x.2),
      2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 ≤ B)
    (hform : ∀ x ∈ Lf, ∃ v k : ℕ, (1 ≤ v ∧ (k = 0 → 13 ≤ v) ∧ (1 ≤ k → par v k)) ∧
      1 + x = 2 ^ v * q ^ k) :
    ∑ x ∈ Lf, (2 / ((x : ℚ) - 1)) ≤ 1 / 1024 + B := by
  classical
  choose! v k hvk0 using hform
  have hvk : ∀ p ∈ Lf, 1 ≤ v p ∧ (k p = 0 → 13 ≤ v p) ∧ 1 + p = 2 ^ v p * q ^ k p :=
    fun p hp => ⟨(hvk0 p hp).1.1, (hvk0 p hp).1.2.1, (hvk0 p hp).2⟩
  have hpar : ∀ p ∈ Lf, 1 ≤ k p → par (v p) (k p) := fun p hp => (hvk0 p hp).1.2.2
  set V : ℕ := Lf.sup id + 2 with hV
  have hqq : (7 : ℚ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by linarith
  have hple : ∀ p ∈ Lf, p ≤ Lf.sup id := fun p hp => Finset.le_sup (f := id) hp
  have hvV : ∀ p ∈ Lf, v p < V := by
    intro p hp
    have h1 : 2 ^ v p ≤ 1 + p := by
      rw [(hvk p hp).2.2]; exact Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
    have h2 : v p < 2 ^ v p := Nat.lt_two_pow_self
    have := hple p hp
    omega
  have hkV : ∀ p ∈ Lf, k p < V := by
    intro p hp
    have h1 : q ^ k p ≤ 1 + p := by
      rw [(hvk p hp).2.2]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by norm_num))
    have h2 : k p < q ^ k p := Nat.lt_pow_self (by omega)
    have := hple p hp
    omega
  let h : ℕ × ℕ → ℚ := fun x =>
    if x.2 = 0 then 4 * (1 / 2 : ℚ) ^ x.1
    else 2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2
  have hh0 : ∀ x, 0 ≤ h x := by
    intro x
    simp only [h]
    split_ifs
    · positivity
    · have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
      positivity
  have hterm : ∀ p ∈ Lf, (2 / ((p : ℚ) - 1)) ≤ h (v p, k p) := by
    intro p hp
    obtain ⟨hv1, hk0, heq⟩ := hvk p hp
    have he : (1 : ℚ) + (p : ℚ) = (2 : ℚ) ^ v p * (q : ℚ) ^ k p := by
      have := congrArg (fun n : ℕ => (n : ℚ)) heq
      push_cast at this; exact this
    have hpm : (p : ℚ) - 1 = (2 : ℚ) ^ v p * (q : ℚ) ^ k p - 2 := by linarith
    have h2v : (2 : ℚ) ≤ (2 : ℚ) ^ v p := by
      calc (2 : ℚ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v p := pow_le_pow_right₀ (by norm_num) hv1
    by_cases hk : k p = 0
    · have hv13 := hk0 hk
      have h13 : (2 : ℚ) ^ 13 ≤ (2 : ℚ) ^ v p := pow_le_pow_right₀ (by norm_num) hv13
      simp only [h, hk, if_true]
      rw [hpm, hk, pow_zero, mul_one, one_div, inv_pow, ← div_eq_mul_inv,
        div_le_div_iff₀ (by norm_num at h13; linarith) (by positivity)]
      norm_num at h13
      linarith
    · have hk1 : 1 ≤ k p := by omega
      have hqk : (q : ℚ) ≤ (q : ℚ) ^ k p := by
        calc (q : ℚ) = (q : ℚ) ^ 1 := by ring
          _ ≤ (q : ℚ) ^ k p := pow_le_pow_right₀ (by linarith) hk1
      have hN : 2 * (q : ℚ) ≤ (2 : ℚ) ^ v p * (q : ℚ) ^ k p := by
        have := mul_le_mul h2v hqk (by linarith) (by positivity)
        linarith
      simp only [h, hk, if_false]
      have hval : 2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ v p * (1 / (q : ℚ)) ^ k p =
          2 * (q : ℚ) / (((q : ℚ) - 1) * ((2 : ℚ) ^ v p * (q : ℚ) ^ k p)) := by
        rw [one_div, one_div, inv_pow, inv_pow]
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        field_simp
      rw [hval, hpm, div_le_div_iff₀ (by linarith) (by
        have : (0 : ℚ) < (q : ℚ) - 1 := by linarith
        positivity)]
      nlinarith
  have hinj : Set.InjOn (fun p => (v p, k p)) (Lf : Set ℕ) := by
    intro p hp p' hp' heq
    have e1 : v p = v p' := congrArg Prod.fst heq
    have e2 : k p = k p' := congrArg Prod.snd heq
    have a1 := (hvk p hp).2.2
    have a2 := (hvk p' hp').2.2
    rw [e1, e2] at a1
    omega
  set B1 : Finset (ℕ × ℕ) := Finset.Ico 13 V ×ˢ ({0} : Finset ℕ) with hB1
  set B2 : Finset (ℕ × ℕ) :=
    (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => par x.1 x.2) with hB2
  have hsub : Lf.image (fun p => (v p, k p)) ⊆ B1 ∪ B2 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hv1, hk0, -⟩ := hvk p hp
    have hvlt := hvV p hp
    have hklt := hkV p hp
    rw [Finset.mem_union]
    by_cases hk : k p = 0
    · left
      rw [hB1, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton]
      exact ⟨⟨hk0 hk, hvlt⟩, hk⟩
    · right
      rw [hB2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_Ico]
      exact ⟨⟨⟨hv1, hvlt⟩, by omega, hklt⟩, hpar p hp (by omega)⟩
  have hdisj : Disjoint B1 B2 := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [hB1, Finset.mem_product, Finset.mem_Ico, Finset.mem_singleton] at h1
    simp only [hB2, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico] at h2
    omega
  have hx2 : (1 / (q : ℚ)) < 1 := by rw [div_lt_one hq0]; linarith
  have s1 : ∑ x ∈ B1, h x ≤ 1 / 1024 := by
    rw [hB1, Finset.sum_product]
    have : ∀ a ∈ Finset.Ico 13 V, ∑ b ∈ ({0} : Finset ℕ), h (a, b) = 4 * (1 / 2 : ℚ) ^ a := by
      intro a _; simp [h]
    rw [Finset.sum_congr rfl this, ← Finset.mul_sum]
    have g := geomIco (1 / 2 : ℚ) (by norm_num) (by norm_num) 13 V
    norm_num at g ⊢
    linarith
  have s2 : ∑ x ∈ B2, h x ≤ B := by
    refine le_trans (le_of_eq ?_) (hsum V)
    rw [hB2]
    apply Finset.sum_congr rfl
    intro x hx
    have hx2' := (Finset.mem_Ico.mp (Finset.mem_product.mp (Finset.mem_filter.mp hx).1).2).1
    have hx0 : x.2 ≠ 0 := by omega
    simp only [h, hx0, if_false]
  calc ∑ p ∈ Lf, (2 / ((p : ℚ) - 1)) ≤ ∑ p ∈ Lf, h (v p, k p) := Finset.sum_le_sum hterm
    _ = ∑ x ∈ Lf.image (fun p => (v p, k p)), h x := (Finset.sum_image hinj).symm
    _ ≤ ∑ x ∈ B1 ∪ B2, h x := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hh0 x)
    _ = ∑ x ∈ B1, h x + ∑ x ∈ B2, h x := Finset.sum_union hdisj
    _ ≤ 1 / 1024 + B := add_le_add s1 s2

lemma sumOddAnyG {q : ℕ} (hq : 2 ≤ q) (V : ℕ) :
    ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1),
      2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 ≤
      2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) - 1))) := by
  classical
  have hqq : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℚ) < q := by linarith
  have hq1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hb1 : (1 / (q : ℚ)) < 1 := by rw [div_lt_one hq0]; linarith
  set O := (Finset.range V).filter (fun v => 1 ≤ v ∧ v % 2 = 1 % 2) with hO
  have hsub : (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1) ⊆
      O ×ˢ Finset.Ico 1 V := by
    intro x hx
    obtain ⟨hx1, hpar⟩ := Finset.mem_filter.mp hx
    obtain ⟨hv, hk⟩ := Finset.mem_product.mp hx1
    rw [Finset.mem_Ico] at hv
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hv.2, hv.1, by omega⟩, hk⟩
  have gO := geomPar (1 / 2 : ℚ) (by norm_num) (by norm_num) 1 V
  have gK := geomIco (1 / (q : ℚ)) (by positivity) hb1 1 V
  have gO' : ∑ v ∈ O, (1 / 2 : ℚ) ^ v ≤ 2 / 3 := by rw [hO]; norm_num at gO ⊢; linarith
  have gK' : ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k ≤ 1 / ((q : ℚ) - 1) := by
    refine le_trans gK ?_
    rw [pow_one, div_le_div_iff₀ (by linarith [hb1]) hq1]
    have : (1 / (q : ℚ)) * q = 1 := by field_simp
    nlinarith
  have nO : 0 ≤ ∑ v ∈ O, (1 / 2 : ℚ) ^ v := Finset.sum_nonneg (fun _ _ => by positivity)
  have nK : 0 ≤ ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k :=
    Finset.sum_nonneg (fun _ _ => by positivity)
  have hC : (0 : ℚ) ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) := by positivity
  calc ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1),
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2
      ≤ ∑ x ∈ O ×ˢ Finset.Ico 1 V,
        2 * (q : ℚ) / ((q : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / (q : ℚ)) ^ x.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => by positivity)
    _ = 2 * (q : ℚ) / ((q : ℚ) - 1) *
        ((∑ v ∈ O, (1 / 2 : ℚ) ^ v) * ∑ k ∈ Finset.Ico 1 V, (1 / (q : ℚ)) ^ k) := by
        rw [Finset.sum_product, Finset.sum_mul_sum, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro v _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k _
        ring
    _ ≤ 2 * (q : ℚ) / ((q : ℚ) - 1) * (2 / 3 * (1 / ((q : ℚ) - 1))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul gO' gK' nK (by norm_num)) hC

/-- For `q = 7` the pair `(1, 1)` (the prime `13`) is left out. -/
lemma sumOdd7 (V : ℕ) :
    ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter
        (fun x => x.1 % 2 = 1 ∧ ¬ (x.1 = 1 ∧ x.2 = 1)),
      2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / ((7 : ℕ) : ℚ)) ^ x.2 ≤
      5 / 54 := by
  classical
  have hG := sumOddAnyG (q := 7) (by norm_num) V
  have hG' : ∑ x ∈ (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1),
      2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 * (1 / ((7 : ℕ) : ℚ)) ^ x.2 ≤
      7 / 27 := le_trans hG (by norm_num)
  by_cases hV : 1 < V
  · have hmem : ((1, 1) : ℕ × ℕ) ∈
        (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1) := by
      rw [Finset.mem_filter, Finset.mem_product, Finset.mem_Ico]
      exact ⟨⟨⟨le_refl 1, hV⟩, ⟨le_refl 1, hV⟩⟩, rfl⟩
    have hsub : (Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter
        (fun x => x.1 % 2 = 1 ∧ ¬ (x.1 = 1 ∧ x.2 = 1)) ⊆
        ((Finset.Ico 1 V ×ˢ Finset.Ico 1 V).filter (fun x => x.1 % 2 = 1)).erase (1, 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_filter.mpr ⟨hx.1, hx.2.1⟩⟩
      intro h
      exact hx.2.2 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun x : ℕ × ℕ => 2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 *
        (1 / ((7 : ℕ) : ℚ)) ^ x.2) (fun x _ _ => by positivity)
    have h2 := Finset.sum_erase_eq_sub
      (f := fun x : ℕ × ℕ => 2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (1 / 2 : ℚ) ^ x.1 *
        (1 / ((7 : ℕ) : ℚ)) ^ x.2) hmem
    have h3 : 2 * ((7 : ℕ) : ℚ) / (((7 : ℕ) : ℚ) - 1) * (1 / 2 : ℚ) ^ (1 : ℕ) *
        (1 / ((7 : ℕ) : ℚ)) ^ (1 : ℕ) = 1 / 6 := by norm_num
    simp only [] at h1 h2
    rw [h3] at h2
    linarith
  · have hE : Finset.Ico 1 V = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hE, Finset.empty_product, Finset.filter_empty, Finset.sum_empty]
    norm_num

lemma ratio_lowerG {q e a : ℕ} (Y : ℚ) (hY0 : 0 < Y) (hY : Y ≤ (q : ℚ) ^ e) (ha : 5 ≤ a) :
    (2 : ℚ) * (32 / 33) * (Y / (Y + 1)) ≤
      ((2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e) / ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)) := by
  have hx : (32 : ℚ) ≤ (2 : ℚ) ^ a := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) ha
    norm_num at h; exact h
  have hy0 : (0 : ℚ) < (q : ℚ) ^ e := by linarith
  have a2 : Y / (Y + 1) * (1 + (q : ℚ) ^ e) ≤ (q : ℚ) ^ e := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
    nlinarith
  have hc0 : 0 ≤ Y / (Y + 1) := (div_pos hY0 (by linarith)).le
  obtain ⟨c, hc⟩ : ∃ c : ℚ, c = Y / (Y + 1) := ⟨_, rfl⟩
  rw [← hc] at a2 hc0 ⊢
  rw [le_div_iff₀ (by positivity)]
  have e1 : (2 : ℚ) ^ (a + 1) = 2 * (2 : ℚ) ^ a := by rw [pow_succ]; ring
  rw [e1]
  have a1 : (32 / 33 : ℚ) * (1 + (2 : ℚ) ^ a) ≤ (2 : ℚ) ^ a := by linarith
  have a3 := mul_le_mul a1 a2 (mul_nonneg hc0 (by positivity)) (by positivity)
  linarith

lemma finish (R L PQ XQ U1 U2 U3 w1 w2 w3 u1 u2 u3 : ℚ) (hL : 0 ≤ L) (hPQ0 : 0 ≤ PQ)
    (hPX : PQ * (1 - XQ) ≤ 1)
    (hX : XQ ≤ R + (U1 + U2 + U3)) (h1 : U1 ≤ u1) (h2 : U2 ≤ u2) (h3 : U3 ≤ u3)
    (hw : 0 ≤ w1 * w2 * w3)
    (hl : L ≤ 4 / 3 * (w1 * w2 * w3) * PQ)
    (hnum : 4 / 3 * (w1 * w2 * w3) < L * (1 - R - u1 - u2 - u3)) : False := by
  have hD : 0 < 1 - R - u1 - u2 - u3 := by
    by_contra hcon
    have hcon' : 1 - R - u1 - u2 - u3 ≤ 0 := not_lt.mp hcon
    have : L * (1 - R - u1 - u2 - u3) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hL hcon'
    linarith
  have h4 : PQ * (1 - R - u1 - u2 - u3) ≤ 1 := by
    have : PQ * (1 - R - u1 - u2 - u3) ≤ PQ * (1 - XQ) :=
      mul_le_mul_of_nonneg_left (by linarith) hPQ0
    linarith
  have h5 := mul_le_mul_of_nonneg_right hl hD.le
  have h6 : 4 / 3 * (w1 * w2 * w3) * PQ * (1 - R - u1 - u2 - u3) ≤
      4 / 3 * (w1 * w2 * w3) := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : (0 : ℚ) ≤ 4 / 3 * (w1 * w2 * w3))
    linarith
  linarith

/-- A sum over a set with at most one element, all of whose elements are at least `LB`. -/
lemma fiber_le (F : Finset ℕ) (LB : ℕ) (hLB : 2 ≤ LB) (hcard : ∀ x ∈ F, ∀ y ∈ F, x = y)
    (hge : ∀ x ∈ F, LB ≤ x) : ∑ x ∈ F, (2 / ((x : ℚ) - 1)) ≤ 2 / ((LB : ℚ) - 1) := by
  have hL : (2 : ℚ) ≤ (LB : ℚ) := by exact_mod_cast hLB
  rcases F.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · rw [h, Finset.sum_empty]; apply div_nonneg <;> linarith
  · have hF : F = {x} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hx, fun y hy => hcard y hy x hx⟩
    rw [hF, Finset.sum_singleton]
    have : (LB : ℚ) ≤ (x : ℚ) := by exact_mod_cast hge x hx
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

set_option maxHeartbeats 1600000 in
/-- The chain argument with the leaf bound `R` and the lower bound `L` for the ratio left as
parameters. -/
theorem core {q e a : ℕ} {S : Finset ℕ} (R L : ℚ) (hq : q.Prime) (hq2 : q ≠ 2)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) (h3S : 3 ∈ S) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p)
    (hR : R ≤ 1 / 2) (hL : 0 ≤ L)
    (hl : L ≤ ((2 : ℚ) ^ (a + 1) * (q : ℚ) ^ e) / ((1 + (2 : ℚ) ^ a) * (1 + (q : ℚ) ^ e)))
    (hleafH : ∀ Lf : Finset ℕ, (∀ x ∈ Lf, x ∉ ({7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ) ∧
      (x % 3 = 1 ∧ 1 ≤ (1 + x).factorization 2 ∧
        ((1 + x).factorization q = 0 → 13 ≤ (1 + x).factorization 2) ∧
        1 + x = 2 ^ (1 + x).factorization 2 * q ^ (1 + x).factorization q)) →
      ∑ x ∈ Lf, (2 / ((x : ℚ) - 1)) ≤ R)
    (hnum : 4 / 3 * (((if 7 ∈ S then 1 + 1 / ((7 : ℕ) : ℚ) else 1) * (if 13 ∈ S then 1 + 1 / ((13 : ℕ) : ℚ) else 1) *
          (if 103 ∈ S then 1 + 1 / ((103 : ℕ) : ℚ) else 1) * (if 823 ∈ S then 1 + 1 / ((823 : ℕ) : ℚ) else 1)) *
        ((if 31 ∈ S then 1 + 1 / ((31 : ℕ) : ℚ) else 1) * (if 61 ∈ S then 1 + 1 / ((61 : ℕ) : ℚ) else 1) *
          (if 487 ∈ S then 1 + 1 / ((487 : ℕ) : ℚ) else 1)) * (if 127 ∈ S then 1 + 1 / ((127 : ℕ) : ℚ) else 1)) <
      L * (1 - R -
        ((if 7 ∈ S ∧ 13 ∉ S then (2 : ℚ) / 96 else 0) + (if 13 ∈ S ∧ 103 ∉ S then (2 : ℚ) / 180 else 0) +
          (if 103 ∈ S ∧ 823 ∉ S then (2 : ℚ) / 1440 else 0) + (if 823 ∈ S then (2 : ℚ) / 6582 else 0)) -
        ((if 31 ∈ S ∧ 61 ∉ S then (2 : ℚ) / 432 else 0) + (if 61 ∈ S ∧ 487 ∉ S then (2 : ℚ) / 852 else 0) +
          (if 487 ∈ S then (2 : ℚ) / 6816 else 0)) - (if 127 ∈ S then (2 : ℚ) / 1776 else 0))) :
    False := by
  classical
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have hoddS : ∀ p ∈ S, p % 2 = 1 := by
    intro p hp
    rcases (hSp p hp).eq_two_or_odd with h | h
    · exact absurd h (hS p hp).2.1
    · exact h
  have hm1 : ∀ p ∈ S, p ≠ 3 → p % 3 = 1 := by
    intro p hp hp3
    have h2 := hmod p hp
    have h0 : p % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact hp3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (hSp p hp)).mp hd).symm
    omega
  let Int : ℕ → Prop := fun p => ∃ r, r.Prime ∧ r ≠ 2 ∧ r ≠ q ∧ r ∣ 1 + p
  let c : ℕ → ℕ := fun p => if h : Int p then Nat.find h else 0
  have hc : ∀ p, Int p → (c p).Prime ∧ c p ≠ 2 ∧ c p ≠ q ∧ c p ∣ 1 + p := by
    intro p h
    have : c p = Nat.find h := by simp only [c, dif_pos h]
    rw [this]; exact Nat.find_spec h
  have hcS : ∀ p ∈ S, Int p → c p ∈ S := fun p hp h =>
    closure_mem hq hSp hE hp (hc p h).1 (hc p h).2.1 (hc p h).2.2.1 (hc p h).2.2.2
  have hc3 : ∀ p ∈ S, Int p → c p ≠ 3 := by
    intro p hp h h3
    have hd := (hc p h).2.2.2
    rw [h3] at hd
    have := hmod p hp
    omega
  have hc2 : ∀ p ∈ S, Int p → 2 * c p ≤ 1 + p := by
    intro p hp h
    obtain ⟨hcp, hcne2, -, k, hk⟩ := hc p h
    have hpodd := hoddS p hp
    have hcodd : c p % 2 = 1 := by
      rcases hcp.eq_two_or_odd with h' | h'
      · exact absurd h' hcne2
      · exact h'
    have hk1 : k ≠ 1 := by
      intro h1; rw [h1, Nat.mul_one] at hk; omega
    have hk0 : k ≠ 0 := by
      intro h0; rw [h0, Nat.mul_zero] at hk; omega
    have hk2 : 2 ≤ k := by omega
    calc 2 * c p = c p * 2 := by ring
      _ ≤ c p * k := Nat.mul_le_mul_left _ hk2
      _ = 1 + p := hk.symm
  have hcinj : ∀ p ∈ S, ∀ p' ∈ S, Int p → Int p' → c p = c p' → p = p' := by
    intro p hp p' hp' h h' heq
    exact single_supplier hq hSp hE hp hp' (hc p h).1 (hc p h).2.1
      (hc p h).2.2.1 (hc p h).2.2.2 (heq ▸ (hc p' h').2.2.2)
  -- the partition of S
  set A : Finset ℕ := ({7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ) with hA
  set Q : Finset ℕ := S.filter (fun p => p ≠ 3 ∧ p ∉ A) with hQ
  have hQmem : ∀ x, x ∈ Q ↔ x ∈ S ∧ x ≠ 3 ∧ x ∉ A := fun x => by
    rw [hQ, Finset.mem_filter]
  set I : Finset ℕ := Q.filter (fun x => Int x ∧ c x ∈ Q) with hI
  have hpot := potential Q I c (Finset.filter_subset _ _)
    (fun x hx => (Finset.mem_filter.mp hx).2.2)
    (by
      intro x hx y hy heq
      have hx' := Finset.mem_filter.mp (Finset.mem_coe.mp hx)
      have hy' := Finset.mem_filter.mp (Finset.mem_coe.mp hy)
      exact hcinj x ((hQmem x).mp hx'.1).1 y ((hQmem y).mp hy'.1).1 hx'.2.1 hy'.2.1 heq)
    (fun x hx => by
      have hx' := Finset.mem_filter.mp hx
      exact hc2 x ((hQmem x).mp hx'.1).1 hx'.2.1)
    (fun x hx => (hSp x ((hQmem x).mp hx).1).two_le)
  -- split the remaining set into leaves and parents of elements of A
  set QL : Finset ℕ := (Q \ I).filter (fun x => ¬ Int x) with hQL
  set QA : Finset ℕ := (Q \ I).filter (fun x => Int x) with hQAd
  have hsplit : ∑ x ∈ QA, (2 / ((x : ℚ) - 1)) + ∑ x ∈ QL, (2 / ((x : ℚ) - 1)) =
      ∑ x ∈ Q \ I, (2 / ((x : ℚ) - 1)) := Finset.sum_filter_add_sum_filter_not (Q \ I) Int _
  have hQLmem : ∀ x ∈ QL, x ∈ S ∧ x ≠ 3 ∧ x ∉ A ∧ ¬ Int x := by
    intro x hx
    obtain ⟨hxQI, hnI⟩ := Finset.mem_filter.mp hx
    have hxQ := (Finset.mem_sdiff.mp hxQI).1
    exact ⟨((hQmem x).mp hxQ).1, ((hQmem x).mp hxQ).2.1, ((hQmem x).mp hxQ).2.2, hnI⟩
  have hQAmem : ∀ x ∈ QA, x ∈ S ∧ x ≠ 3 ∧ x ∉ A ∧ Int x ∧ c x ∈ A := by
    intro x hx
    obtain ⟨hxQI, hI'⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxQ, hxnI⟩ := Finset.mem_sdiff.mp hxQI
    have hxS := ((hQmem x).mp hxQ).1
    refine ⟨hxS, ((hQmem x).mp hxQ).2.1, ((hQmem x).mp hxQ).2.2, hI', ?_⟩
    by_contra hcA
    apply hxnI
    rw [hI, Finset.mem_filter]
    exact ⟨hxQ, hI', (hQmem (c x)).mpr ⟨hcS x hxS hI', hc3 x hxS hI', hcA⟩⟩
  have hleafform : ∀ x ∈ QL, x % 3 = 1 ∧ 1 ≤ (1 + x).factorization 2 ∧
      ((1 + x).factorization q = 0 → 13 ≤ (1 + x).factorization 2) ∧
      1 + x = 2 ^ (1 + x).factorization 2 * q ^ (1 + x).factorization q := by
    intro x hx
    obtain ⟨hxS, hx3, hxA, hnI⟩ := hQLmem x hx
    have hall : ∀ r, r.Prime → r ∣ 1 + x → r = 2 ∨ r = q := by
      intro r hr hd
      by_contra hcon
      have hcon' := not_or.mp hcon
      exact hnI ⟨r, hr, hcon'.1, hcon'.2, hd⟩
    have hxodd := hoddS x hxS
    have h2 : 2 ∣ 1 + x := by omega
    have hform := leaf_form hq2 hall
    refine ⟨hm1 x hxS hx3, Nat.Prime.factorization_pos_of_dvd Nat.prime_two (by omega) h2, ?_,
      hform⟩
    intro hk
    rw [hk, pow_zero, Nat.mul_one] at hform
    by_contra hlt
    have hv12 : (1 + x).factorization 2 ≤ 12 := by omega
    have hxp := hSp x hxS
    have hmem : x ∈ ({0, 1, 3, 7, 15, 31, 63, 127, 255, 511, 1023, 2047, 4095} : Finset ℕ) := by
      generalize (1 + x).factorization 2 = v at hform hv12
      interval_cases v <;> simp at hform <;> simp <;> omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
    · exact hx3 rfl
    · exact hxA (by decide)
    · exact absurd hxp (by norm_num)
    · exact hxA (by decide)
    · exact absurd hxp (by norm_num)
    · exact hxA (by decide)
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
  have hleaf : ∑ x ∈ QL, (2 / ((x : ℚ) - 1)) ≤ R :=
    hleafH QL (fun x hx => ⟨(hQLmem x hx).2.2.1, hleafform x hx⟩)
  -- fibres over the elements of A
  have hfib : ∑ a ∈ A, ∑ x ∈ QA.filter (fun x => c x = a), (2 / ((x : ℚ) - 1)) =
      ∑ x ∈ QA, (2 / ((x : ℚ) - 1)) :=
    Finset.sum_fiberwise_of_maps_to (fun x hx => (hQAmem x hx).2.2.2.2) _
  have hfibmem : ∀ a x, x ∈ QA.filter (fun x => c x = a) →
      x ∈ S ∧ x ∉ A ∧ x % 3 = 1 ∧ x % 2 = 1 ∧ x.Prime ∧ a ∣ 1 + x ∧ Int x ∧ c x = a := by
    intro a x hx
    obtain ⟨hxQA, hca⟩ := Finset.mem_filter.mp hx
    obtain ⟨hxS, hx3, hxA, hI', -⟩ := hQAmem x hxQA
    exact ⟨hxS, hxA, hm1 x hxS hx3, hoddS x hxS, hSp x hxS, hca ▸ (hc x hI').2.2.2, hI', hca⟩
  have hfibone : ∀ a, ∀ x ∈ QA.filter (fun x => c x = a), ∀ y ∈ QA.filter (fun x => c x = a),
      x = y := by
    intro a x hx y hy
    obtain ⟨hxS, -, -, -, -, -, hIx, hcx⟩ := hfibmem a x hx
    obtain ⟨hyS, -, -, -, -, -, hIy, hcy⟩ := hfibmem a y hy
    exact hcinj x hxS y hyS hIx hIy (hcx.trans hcy.symm)
  have hfibS : ∀ a, a ∉ S → QA.filter (fun x => c x = a) = ∅ := by
    intro a haS
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxS, -, -, -, -, -, hIx, hcx⟩ := hfibmem a x hx
    exact haS (hcx ▸ hcS x hxS hIx)
  have hfibnext : ∀ a n : ℕ, a.Prime → a ≠ 2 → a ≠ q → n ∈ S → n ∈ A → a ∣ 1 + n →
      QA.filter (fun x => c x = a) = ∅ := by
    intro a n hap ha2 haq hnS hnA hdn
    rw [Finset.eq_empty_iff_forall_notMem]
    intro x hx
    obtain ⟨hxS, hxA, -, -, -, hdx, -, -⟩ := hfibmem a x hx
    have := single_supplier hq hSp hE hxS hnS hap ha2 haq hdx hdn
    exact hxA (this ▸ hnA)
  set F : ℕ → ℚ := fun a => ∑ x ∈ QA.filter (fun x => c x = a), (2 / ((x : ℚ) - 1)) with hF
  have hF0 : ∀ a, QA.filter (fun x => c x = a) = ∅ → F a = 0 := by
    intro a h; simp only [hF, h, Finset.sum_empty]
  have hFnn : ∀ a, 0 ≤ F a := by
    intro a
    apply Finset.sum_nonneg
    intro x hx
    obtain ⟨hxS, -, -, -, hxp, -, -, -⟩ := hfibmem a x hx
    have : (2 : ℚ) ≤ (x : ℚ) := by exact_mod_cast hxp.two_le
    apply div_nonneg <;> linarith
  have hF7 : F 7 ≤ 2 / ((97 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 97 (by norm_num) (hfibone 7)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 7 x hx
    by_contra hlt
    have : x = 13 ∨ x = 55 := by omega
    rcases this with rfl | rfl
    · exact hxA (by decide)
    · exact absurd hxp (by norm_num)
  have hF13 : F 13 ≤ 2 / ((181 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 181 (by norm_num) (hfibone 13)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 13 x hx
    by_contra hlt
    have : x = 25 ∨ x = 103 := by omega
    rcases this with rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact hxA (by decide)
  have hF103 : F 103 ≤ 2 / ((1441 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 1441 (by norm_num) (hfibone 103)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 103 x hx
    by_contra hlt
    have : x = 205 ∨ x = 823 := by omega
    rcases this with rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact hxA (by decide)
  have hF823 : F 823 ≤ 2 / ((6583 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 6583 (by norm_num) (hfibone 823)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 823 x hx
    by_contra hlt
    have : x = 1645 := by omega
    rw [this] at hxp
    exact absurd hxp (by norm_num)
  have hF31 : F 31 ≤ 2 / ((433 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 433 (by norm_num) (hfibone 31)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 31 x hx
    by_contra hlt
    have : x = 61 ∨ x = 247 := by omega
    rcases this with rfl | rfl
    · exact hxA (by decide)
    · exact absurd hxp (by norm_num)
  have hF61 : F 61 ≤ 2 / ((853 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 853 (by norm_num) (hfibone 61)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 61 x hx
    by_contra hlt
    have : x = 121 ∨ x = 487 := by omega
    rcases this with rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact hxA (by decide)
  have hF487 : F 487 ≤ 2 / ((6817 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 6817 (by norm_num) (hfibone 487)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 487 x hx
    by_contra hlt
    have : x = 973 ∨ x = 3895 := by omega
    rcases this with rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
  have hF127 : F 127 ≤ 2 / ((1777 : ℕ) - 1 : ℚ) := by
    apply fiber_le _ 1777 (by norm_num) (hfibone 127)
    intro x hx
    obtain ⟨-, hxA, h3, h2, hxp, hd, -, -⟩ := hfibmem 127 x hx
    by_contra hlt
    have : x = 253 ∨ x = 1015 := by omega
    rcases this with rfl | rfl
    · exact absurd hxp (by norm_num)
    · exact absurd hxp (by norm_num)
  have hQAsum : ∑ x ∈ QA, (2 / ((x : ℚ) - 1)) =
      (F 7 + F 13 + F 103 + F 823) + (F 31 + F 61 + F 487) + F 127 := by
    rw [← hfib, hA]
    simp only [hF]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  -- bounds for the fibres in terms of which listed primes are present
  have b7 : F 7 ≤ (if 7 ∈ S ∧ 13 ∉ S then (2 : ℚ) / 96 else 0) := by
    by_cases m : 7 ∈ S
    · by_cases n : 13 ∈ S
      · rw [if_neg (fun h => h.2 n), hF0 7 (hfibnext 7 13 (by norm_num) (by norm_num)
          (hS 7 m).2.2 n (by decide) (by norm_num))]
      · rw [if_pos ⟨m, n⟩]
        norm_num at hF7 ⊢
        linarith
    · rw [if_neg (fun h => m h.1), hF0 7 (hfibS 7 m)]
  have b13 : F 13 ≤ (if 13 ∈ S ∧ 103 ∉ S then (2 : ℚ) / 180 else 0) := by
    by_cases m : 13 ∈ S
    · by_cases n : 103 ∈ S
      · rw [if_neg (fun h => h.2 n), hF0 13 (hfibnext 13 103 (by norm_num) (by norm_num)
          (hS 13 m).2.2 n (by decide) (by norm_num))]
      · rw [if_pos ⟨m, n⟩]
        norm_num at hF13 ⊢
        linarith
    · rw [if_neg (fun h => m h.1), hF0 13 (hfibS 13 m)]
  have b103 : F 103 ≤ (if 103 ∈ S ∧ 823 ∉ S then (2 : ℚ) / 1440 else 0) := by
    by_cases m : 103 ∈ S
    · by_cases n : 823 ∈ S
      · rw [if_neg (fun h => h.2 n), hF0 103 (hfibnext 103 823 (by norm_num) (by norm_num)
          (hS 103 m).2.2 n (by decide) (by norm_num))]
      · rw [if_pos ⟨m, n⟩]
        norm_num at hF103 ⊢
        linarith
    · rw [if_neg (fun h => m h.1), hF0 103 (hfibS 103 m)]
  have b823 : F 823 ≤ (if 823 ∈ S then (2 : ℚ) / 6582 else 0) := by
    by_cases m : 823 ∈ S
    · rw [if_pos m]
      norm_num at hF823 ⊢
      linarith
    · rw [if_neg m, hF0 823 (hfibS 823 m)]
  have b31 : F 31 ≤ (if 31 ∈ S ∧ 61 ∉ S then (2 : ℚ) / 432 else 0) := by
    by_cases m : 31 ∈ S
    · by_cases n : 61 ∈ S
      · rw [if_neg (fun h => h.2 n), hF0 31 (hfibnext 31 61 (by norm_num) (by norm_num)
          (hS 31 m).2.2 n (by decide) (by norm_num))]
      · rw [if_pos ⟨m, n⟩]
        norm_num at hF31 ⊢
        linarith
    · rw [if_neg (fun h => m h.1), hF0 31 (hfibS 31 m)]
  have b61 : F 61 ≤ (if 61 ∈ S ∧ 487 ∉ S then (2 : ℚ) / 852 else 0) := by
    by_cases m : 61 ∈ S
    · by_cases n : 487 ∈ S
      · rw [if_neg (fun h => h.2 n), hF0 61 (hfibnext 61 487 (by norm_num) (by norm_num)
          (hS 61 m).2.2 n (by decide) (by norm_num))]
      · rw [if_pos ⟨m, n⟩]
        norm_num at hF61 ⊢
        linarith
    · rw [if_neg (fun h => m h.1), hF0 61 (hfibS 61 m)]
  have b487 : F 487 ≤ (if 487 ∈ S then (2 : ℚ) / 6816 else 0) := by
    by_cases m : 487 ∈ S
    · rw [if_pos m]
      norm_num at hF487 ⊢
      linarith
    · rw [if_neg m, hF0 487 (hfibS 487 m)]
  have b127 : F 127 ≤ (if 127 ∈ S then (2 : ℚ) / 1776 else 0) := by
    by_cases m : 127 ∈ S
    · rw [if_pos m]
      norm_num at hF127 ⊢
      linarith
    · rw [if_neg m, hF0 127 (hfibS 127 m)]
  set g : ℕ → ℚ := fun a => if a ∈ S then 1 + 1 / (a : ℚ) else 1 with hg
  have hg0 : ∀ a, 0 ≤ g a := by
    intro a
    simp only [hg]
    split_ifs
    · positivity
    · norm_num
  -- the product over S
  have hr := ratio_eq hSp hE
  have hf1 : ∀ p : ℕ, (1 : ℚ) ≤ 1 + 1 / (p : ℚ) := fun p => by
    have : (0 : ℚ) ≤ 1 / (p : ℚ) := by positivity
    linarith
  have hprod := Finset.prod_filter_mul_prod_filter_not S
    (fun p => p ∈ ({3, 7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ)) (fun p => 1 + 1 / (p : ℚ))
  have hQeq : S.filter (fun p => p ∉ ({3, 7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ)) = Q := by
    ext p
    rw [hQ, Finset.mem_filter, Finset.mem_filter, hA]
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
  have hAeq : S.filter (fun p => p ∈ ({3, 7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ)) =
      ({3, 7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ).filter (fun p => p ∈ S) := by
    ext p
    rw [Finset.mem_filter, Finset.mem_filter]
    exact and_comm
  have hAprod : ∏ p ∈ S.filter (fun p => p ∈ ({3, 7, 13, 31, 61, 103, 127, 487, 823} : Finset ℕ)),
      (1 + 1 / (p : ℚ)) = 4 / 3 * ((g 7 * g 13 * g 103 * g 823) * (g 31 * g 61 * g 487) * g 127) := by
    rw [hAeq, Finset.prod_filter]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide),
      Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
    have e3 : (1 : ℚ) + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
    simp only [hg]
    rw [if_pos h3S, e3]
    ring
  rw [hQeq, hAprod] at hprod
  have hPQ0 : 0 ≤ ∏ p ∈ Q, (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg (fun p _ => by linarith [hf1 p])
  have hXbound : ∑ x ∈ Q, (1 / (x : ℚ)) ≤ R +
      ((F 7 + F 13 + F 103 + F 823) + (F 31 + F 61 + F 487) + F 127) := by
    rw [← hQAsum]
    linarith
  have hl' : L ≤
      4 / 3 * ((g 7 * g 13 * g 103 * g 823) * (g 31 * g 61 * g 487) * g 127) *
        ∏ p ∈ Q, (1 + 1 / (p : ℚ)) := by
    rw [hprod, hr]; exact hl
  have hX1 : ∑ x ∈ Q, (1 / (x : ℚ)) < 1 := by
    have e7 : F 7 ≤ 2 / 96 := le_trans b7 (by split_ifs <;> norm_num)
    have e13 : F 13 ≤ 2 / 180 := le_trans b13 (by split_ifs <;> norm_num)
    have e103 : F 103 ≤ 2 / 1440 := le_trans b103 (by split_ifs <;> norm_num)
    have e823 : F 823 ≤ 2 / 6582 := le_trans b823 (by split_ifs <;> norm_num)
    have e31 : F 31 ≤ 2 / 432 := le_trans b31 (by split_ifs <;> norm_num)
    have e61 : F 61 ≤ 2 / 852 := le_trans b61 (by split_ifs <;> norm_num)
    have e487 : F 487 ≤ 2 / 6816 := le_trans b487 (by split_ifs <;> norm_num)
    have e127 : F 127 ≤ 2 / 1776 := le_trans b127 (by split_ifs <;> norm_num)
    linarith
  have hPX := prod_one_add_le Q (fun x => 1 / (x : ℚ)) (fun x _ => by positivity) hX1
  refine finish R L _ _ _ _ _ (g 7 * g 13 * g 103 * g 823) (g 31 * g 61 * g 487) (g 127) _ _ _ hL hPQ0 hPX
    hXbound (add_le_add (add_le_add (add_le_add b7 b13) b103) b823)
    (add_le_add (add_le_add b31 b61) b487) b127
    (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (hg0 7) (hg0 13)) (hg0 103))
      (hg0 823)) (mul_nonneg (mul_nonneg (hg0 31) (hg0 61)) (hg0 487))) (hg0 127))
    hl' ?_
  exact hnum

set_option maxHeartbeats 1600000 in
theorem no_solution11 {q e a : ℕ} {S : Finset ℕ} (hq : q.Prime) (hq11 : 11 ≤ q) (hq13 : q ≠ 13)
    (he : 2 ≤ e) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) (h3S : 3 ∈ S) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + q ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * q ^ e * ∏ p ∈ S, p) :
    False := by
  classical
  have hq1 : (11 : ℚ) ≤ q := by exact_mod_cast hq11
  have hy : (121 : ℚ) ≤ (q : ℚ) ^ e := by
    calc (121 : ℚ) = 11 ^ 2 := by norm_num
      _ ≤ (q : ℚ) ^ 2 := by gcongr
      _ ≤ (q : ℚ) ^ e := pow_le_pow_right₀ (by linarith) he
  have hq3cases : q % 3 = 2 ∨ (q % 3 = 1 ∧ 19 ≤ q) := by
    have h0 : q % 3 ≠ 0 := by
      intro h0
      have hd : 3 ∣ q := Nat.dvd_of_mod_eq_zero h0
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp hd
      omega
    by_cases h2 : q % 3 = 2
    · left; exact h2
    · right
      refine ⟨by omega, ?_⟩
      by_contra hlt
      have hlt' : q < 19 := by omega
      interval_cases q <;> first | omega | (exact absurd hq (by norm_num))
  refine core (1 / 1024 + 2 / 25) (2 * (32 / 33) * (121 / (121 + 1))) hq (by omega) hS h3S hmod hE
    (by norm_num) (by norm_num) (ratio_lowerG 121 (by norm_num) hy ha) ?_ ?_
  · intro Lf hLf
    rcases hq3cases with hq32 | ⟨hq31', hq19⟩
    · apply leaf_gen (by omega : 7 ≤ q) Lf (fun v k => (v + k) % 2 = 1) (2 / 25) (sumOddSum hq11)
      intro x hx
      obtain ⟨hxA, hx1, hv1, hk0, heq⟩ := hLf x hx
      refine ⟨_, _, ⟨hv1, hk0, ?_⟩, heq⟩
      intro hk1
      have h : (1 + x) % 3 =
          (2 ^ (1 + x).factorization 2 * q ^ (1 + x).factorization q) % 3 :=
        congrArg (fun n => n % 3) heq
      rw [Nat.mul_mod, pow_mod3_two 2 _ rfl, pow_mod3_two q _ hq32] at h
      split_ifs at h <;> omega
    · apply leaf_gen (by omega : 7 ≤ q) Lf (fun v _ => v % 2 = 1) (2 / 25) (sumOddAny hq19)
      intro x hx
      obtain ⟨hxA, hx1, hv1, hk0, heq⟩ := hLf x hx
      refine ⟨_, _, ⟨hv1, hk0, ?_⟩, heq⟩
      intro hk1
      have h : (1 + x) % 3 =
          (2 ^ (1 + x).factorization 2 * q ^ (1 + x).factorization q) % 3 :=
        congrArg (fun n => n % 3) heq
      rw [Nat.mul_mod, pow_mod3_two 2 _ rfl, pow_mod3_one q _ hq31'] at h
      split_ifs at h <;> omega
  · by_cases m7 : 7 ∈ S <;>
    by_cases m13 : 13 ∈ S <;>
    by_cases m103 : 103 ∈ S <;>
    by_cases m823 : 823 ∈ S <;>
    by_cases m31 : 31 ∈ S <;>
    by_cases m61 : 61 ∈ S <;>
    by_cases m487 : 487 ∈ S <;>
    by_cases m127 : 127 ∈ S <;>
    simp only [m7, m13, m103, m823, m31, m61, m487, m127, if_true, if_false, and_self, and_true,
      and_false, not_true_eq_false, not_false_eq_true] <;>
    norm_num

set_option maxHeartbeats 1600000 in
theorem no_solution13 {e a : ℕ} {S : Finset ℕ} (he : 2 ≤ e) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 13) (h3S : 3 ∈ S) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + 13 ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * 13 ^ e * ∏ p ∈ S, p) :
    False := by
  classical
  have hy : (169 : ℚ) ≤ ((13 : ℕ) : ℚ) ^ e := by
    calc (169 : ℚ) = ((13 : ℕ) : ℚ) ^ 2 := by norm_num
      _ ≤ ((13 : ℕ) : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
  have m13 : 13 ∉ S := fun h => (hS 13 h).2.2 rfl
  refine core (q := 13) (1 / 1024 + 13 / 108) (2 * (32 / 33) * (169 / (169 + 1))) (by norm_num)
    (by norm_num) hS h3S hmod hE
    (by norm_num) (by norm_num) (ratio_lowerG 169 (by norm_num) hy ha) ?_ ?_
  · intro Lf hLf
    apply leaf_gen (by norm_num : 7 ≤ 13) Lf (fun v _ => v % 2 = 1) (13 / 108) (fun V => le_trans (sumOddAnyG (q := 13) (by norm_num) V) (by norm_num))
    intro x hx
    obtain ⟨hxA, hx1, hv1, hk0, heq⟩ := hLf x hx
    refine ⟨_, _, ⟨hv1, hk0, ?_⟩, heq⟩
    intro hk1
    have h : (1 + x) % 3 =
        (2 ^ (1 + x).factorization 2 * 13 ^ (1 + x).factorization 13) % 3 :=
      congrArg (fun n => n % 3) heq
    rw [Nat.mul_mod, pow_mod3_two 2 _ rfl, pow_mod3_one 13 _ rfl] at h
    split_ifs at h <;> omega
  · by_cases m7 : 7 ∈ S <;>
    by_cases m103 : 103 ∈ S <;>
    by_cases m823 : 823 ∈ S <;>
    by_cases m31 : 31 ∈ S <;>
    by_cases m61 : 61 ∈ S <;>
    by_cases m487 : 487 ∈ S <;>
    by_cases m127 : 127 ∈ S <;>
    simp only [m7, m13, m103, m823, m31, m61, m487, m127, if_true, if_false, and_self, and_true,
      and_false, not_true_eq_false, not_false_eq_true] <;>
    norm_num

set_option maxHeartbeats 1600000 in
theorem no_solution7 {e a : ℕ} {S : Finset ℕ} (he : 2 ≤ e) (ha : 5 ≤ a)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 7) (h3S : 3 ∈ S) (hmod : ∀ p ∈ S, p % 3 ≠ 2)
    (hE : (1 + 2 ^ a) * (1 + 7 ^ e) * ∏ p ∈ S, (1 + p) = 2 ^ (a + 1) * 7 ^ e * ∏ p ∈ S, p) :
    False := by
  classical
  have hy : (49 : ℚ) ≤ ((7 : ℕ) : ℚ) ^ e := by
    calc (49 : ℚ) = ((7 : ℕ) : ℚ) ^ 2 := by norm_num
      _ ≤ ((7 : ℕ) : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
  have m7 : 7 ∉ S := fun h => (hS 7 h).2.2 rfl
  refine core (q := 7) (1 / 1024 + 5 / 54) (2 * (32 / 33) * (49 / (49 + 1))) (by norm_num)
    (by norm_num) hS h3S hmod hE
    (by norm_num) (by norm_num) (ratio_lowerG 49 (by norm_num) hy ha) ?_ ?_
  · intro Lf hLf
    apply leaf_gen (by norm_num : 7 ≤ 7) Lf (fun v k => v % 2 = 1 ∧ ¬ (v = 1 ∧ k = 1)) (5 / 54) sumOdd7
    intro x hx
    obtain ⟨hxA, hx1, hv1, hk0, heq⟩ := hLf x hx
    refine ⟨_, _, ⟨hv1, hk0, ?_⟩, heq⟩
    intro hk1
    have h : (1 + x) % 3 =
        (2 ^ (1 + x).factorization 2 * 7 ^ (1 + x).factorization 7) % 3 :=
      congrArg (fun n => n % 3) heq
    rw [Nat.mul_mod, pow_mod3_two 2 _ rfl, pow_mod3_one 7 _ rfl] at h
    refine ⟨by split_ifs at h <;> omega, ?_⟩
    rintro ⟨hv, hk⟩
    rw [hv, hk] at heq
    have hx13 : x = 13 := by omega
    exact hxA (by rw [hx13]; decide)
  · by_cases m13 : 13 ∈ S <;>
    by_cases m103 : 103 ∈ S <;>
    by_cases m823 : 823 ∈ S <;>
    by_cases m31 : 31 ∈ S <;>
    by_cases m61 : 61 ∈ S <;>
    by_cases m487 : 487 ∈ S <;>
    by_cases m127 : 127 ∈ S <;>
    simp only [m7, m13, m103, m823, m31, m61, m487, m127, if_true, if_false, and_self, and_true,
      and_false, not_true_eq_false, not_false_eq_true] <;>
    norm_num

-- The step for the prime 3.
def H1 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q = 3 →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

-- The step for the prime 5.
def H2 : Prop :=
  ∀ q e : ℕ, q.Prime → q ≠ 2 → 2 ≤ e → Even e → q ^ e ≠ 9 →
    (1 + q ^ e) % 4 = 2 →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + q ^ e) →
    q = 5 →
    {a : ℕ | 5 ≤ a ∧ Odd a ∧
      (q ≠ 3 → ¬ 3 ∣ a ∧
        (a.primeFactors.filter (fun d => d % 6 = 5)).card ≤ (if q % 3 = 2 then 1 else 0)) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ r ^ 2 ∣ 1 + 2 ^ a) ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → ¬ (r ∣ 1 + 2 ^ a ∧ r ∣ 1 + q ^ e)) ∧
      ∃ S : Finset ℕ, 4 ≤ S.card ∧
        S ⊆ Finset.Icc 3 ((1 + 2 ^ a) * (1 + q ^ e)) ∧
        (∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ q) ∧
        (S.filter (fun p => p % 3 = 2)).card ≤ (if q = 3 then e else 1) ∧
        (q ≠ 3 → 3 ∈ S ∧ ∀ p ∈ S, p % 3 ≠ 2) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + 2 ^ a → r ∈ S) ∧
        (∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q → r ∣ 1 + q ^ e → r ∈ S) ∧
        (1 + 2 ^ a) * (1 + q ^ e) * (∏ p ∈ S, (1 + p)) =
          2 ^ (a + 1) * q ^ e * (∏ p ∈ S, p)}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 q e hq hq2 he hev h9 h4 hsq
  by_cases hq3 : q = 3
  · exact h1 q e hq hq2 he hev h9 h4 hsq hq3
  by_cases hq5 : q = 5
  · exact h2 q e hq hq2 he hev h9 h4 hsq hq5
  refine Set.Finite.subset Set.finite_empty ?_
  intro a ha
  exfalso
  obtain ⟨ha5, -, -, -, -, S, -, -, hS, -, h3S, -, -, hE⟩ := ha
  by_cases hq7 : q = 7
  · subst hq7
    exact no_solution7 he ha5 hS (h3S hq3).1 (h3S hq3).2 hE
  by_cases hq13 : q = 13
  · subst hq13
    exact no_solution13 he ha5 hS (h3S hq3).1 (h3S hq3).2 hE
  have hq11 : 11 ≤ q := by
    by_contra hlt
    have hlt' : q < 11 := by omega
    interval_cases q <;> first | omega | (exact absurd hq (by norm_num))
  exact no_solution11 hq hq11 hq13 he ha5 hS (h3S hq3).1 (h3S hq3).2 hE

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R1_H1_R1_H2_R2
