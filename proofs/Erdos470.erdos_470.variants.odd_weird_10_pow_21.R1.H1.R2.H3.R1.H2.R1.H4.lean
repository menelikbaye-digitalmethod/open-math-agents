import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H2.R1.H4:
every odd primitive abundant number `n < 10^21` with 7 distinct prime factors, `3^3 ∣ n`,
`5, 7, 11 ∤ n`, `13, 17, 19 ∣ n`, and `23 ∣ n ∨ 29 ∣ n` is pseudoperfect.

Outline:
1. Abundancy-ceiling arithmetic restricts the sorted prime factors of `n` to 22 explicit 7-tuples
   `[3, 13, 17, 19, t, u, v]` with `t ∈ {23, 29}` and `v ≤ 73`.
2. A binary-split branch-and-bound certificate over the 22 tuples proves `66 ≤ sigma 1 n - 2 * n`.
3. Subset-sum interval coverage on base proper-divisor sets (`C = 66`), extended multiplicatively
   through arbitrary prime powers of `13, 17, 19, t, u, v`, covers `[66, S - 66]` with
   `sigma 1 (ordCompl[3] n) ≤ S - 66`. Since `sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n)` by
   primitive abundance, the excess is a sum of proper divisors of `n`, so `n` is pseudoperfect.
-/

namespace OMA.OddWeird7H4

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- ### Section 1: Divisor-sum and excess bounds -/

lemma sigma_one_prime_pow_one {p : ℕ} (hp : p.Prime) : sigma 1 (p ^ 1) = p + 1 := by
  rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  omega

lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ (e + 1)) = sigma 1 (p ^ e) * p + 1 := by
  rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
    Finset.sum_range_succ', pow_zero, Finset.sum_mul]
  simp_rw [pow_succ]

lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [pow_zero, zero_add, pow_one, sigma_one_apply, Nat.divisors_one, sum_singleton,
      one_mul]
    have := hp.two_le; omega
  | succ e ih =>
    rw [sigma_prime_pow_succ hp, add_mul, one_mul, mul_right_comm, pow_succ]
    have h1 : sigma 1 (p ^ e) * (p - 1) * p + p = p ^ (e + 1) * p := by
      have : (sigma 1 (p ^ e) * (p - 1) + 1) * p = p ^ (e + 1) * p := congrArg (· * p) ih
      linarith
    have := hp.two_le; omega

lemma sigma_prime_pow_mul_pred_lt {p : ℕ} (hp : p.Prime) (e : ℕ) :
    sigma 1 (p ^ e) * (p - 1) < p ^ e * p := by
  have h := sigma_prime_pow_mul_pred_add_one hp e
  rw [pow_succ] at h
  omega

lemma sigma_prod_coprime {s : Finset ℕ} {f : ℕ → ℕ}
    (hcop : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → Nat.Coprime (f a) (f b)) :
    sigma 1 (∏ a ∈ s, f a) = ∏ a ∈ s, sigma 1 (f a) := by
  classical
  revert hcop
  induction s using Finset.induction_on with
  | empty => intro _; simp [isMultiplicative_sigma.map_one]
  | @insert a s ha ih =>
    intro hcop
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have hc : Nat.Coprime (f a) (∏ b ∈ s, f b) := by
      apply Nat.Coprime.prod_right
      intro b hb
      exact hcop a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
        (fun h => ha (h ▸ hb))
    rw [isMultiplicative_sigma.map_mul_of_coprime hc, ih]
    intro x hx y hy hxy
    exact hcop x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy) hxy

lemma sigma_mul_prod_pred_lt (m : ℕ) (hm : 2 ≤ m) :
    sigma 1 m * ∏ p ∈ m.primeFactors, (p - 1) < m * ∏ p ∈ m.primeFactors, p := by
  have hm0 : m ≠ 0 := by omega
  have hfac := Nat.prod_factorization_pow_eq_self hm0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hsig_prod : sigma 1 m = ∏ p ∈ m.primeFactors, sigma 1 (p ^ m.factorization p) := by
    conv_lhs => rw [← hfac]
    apply sigma_prod_coprime
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  rw [hsig_prod]
  conv_rhs => arg 1; rw [← hfac]
  rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  have hne : m.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  apply Finset.prod_lt_prod_of_nonempty
  · intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    have hsig_pos : 0 < sigma 1 (p ^ m.factorization p) := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (pow_pos hp'.pos _)) ⟨1, Nat.one_mem_divisors.mpr (pow_ne_zero _ hp'.ne_zero)⟩
    exact Nat.mul_pos hsig_pos (by have := hp'.two_le; omega)
  · intro p hp
    exact sigma_prime_pow_mul_pred_lt (Nat.prime_of_mem_primeFactors hp) (m.factorization p)
  · exact hne

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  rw [sigma_one_apply] at hsum
  omega

lemma excess_lt_sigma_ordCompl3 {n : ℕ} (hn0 : n ≠ 0) (hk : 1 ≤ n.factorization 3)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) := by
  set k := n.factorization 3
  set u := ordCompl[3] n
  have h3 : Nat.Prime 3 := Nat.prime_three
  have hn_eq : n = 3 ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n 3).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hsu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  have hcop : Nat.Coprime (3 ^ k) u := (Nat.coprime_ordCompl h3 hn0).pow_left k
  have hcop1 : Nat.Coprime (3 ^ (k - 1)) u := (Nat.coprime_ordCompl h3 hn0).pow_left (k - 1)
  set m := 3 ^ (k - 1) * u
  have hm_mul : 3 * m = n := by
    rw [hn_eq]
    have hpow : 3 * 3 ^ (k - 1) = 3 ^ k := by
      rw [← pow_succ', Nat.sub_add_cancel hk]
    calc 3 * (3 ^ (k - 1) * u) = (3 * 3 ^ (k - 1)) * u := by ring
      _ = 3 ^ k * u := by rw [hpow]
  have hm_pdiv : m ∈ n.properDivisors := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    exact Nat.mem_properDivisors.mpr ⟨⟨3, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig3 : sigma 1 (3 ^ k) = 1 + 3 * sigma 1 (3 ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    conv_lhs => rw [hk1]
    rw [sigma_prime_pow_succ h3]
    ring
  have hsn : sigma 1 n = sigma 1 (3 ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsm : sigma 1 m = sigma 1 (3 ^ (k - 1)) * sigma 1 u :=
    isMultiplicative_sigma.map_mul_of_coprime hcop1
  have hsplit : sigma 1 n = sigma 1 u + 3 * sigma 1 m := by
    rw [hsn, hsm, hsig3]; ring
  omega

/- ### Section 2: Subset-sum coverage and multiplicative lifting -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · obtain ⟨t, ht, hs⟩ := hcover (x - v) (by omega) (by omega)
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

lemma covered_mul_add {D E : Finset ℕ} {p C S T : ℕ}
    (hp : 2 ≤ p) (hC : 1 ≤ C)
    (hdisj : Disjoint D (E.image (p * ·)))
    (hS : ∑ d ∈ D, d = S) (hT : ∑ d ∈ E, d = T)
    (hcovD : Covered D C (S - C))
    (hcovE : Covered E C (T - C))
    (hstep : (p + 2) * C ≤ S + 1)
    (hT_ge : 2 * C ≤ T) :
    Covered (D ∪ E.image (p * ·)) C (S + p * T - C) := by
  have hp_pos : 0 < p := by omega
  have hstep' : p * C + 2 * C ≤ S + 1 := by linarith
  have hS_ge : 2 * C ≤ S := by nlinarith
  have hmul_inj : Function.Injective (p * ·) := fun a b h => Nat.eq_of_mul_eq_mul_left hp_pos h
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := fun t => by
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) (by omega) (by omega)
    have hdisj' : Disjoint t (E.image (p * ·)) := Disjoint.mono_left ht hdisj
    refine ⟨t ∪ E.image (p * ·), Finset.union_subset_union_left ht, ?_⟩
    rw [Finset.sum_union hdisj', hts, hsum_img, hT]
    omega
  · have hx_ge : p * C + C ≤ x := by omega
    have hx_le : x ≤ p * (T - C) + (S - C) := by
      have h1' : p * T + C ≤ p * (T - C) + (S - C) + 1 := by
        zify [show C ≤ T by omega, show C ≤ S by omega]
        nlinarith
      omega
    set y := min (T - C) ((x - C) / p)
    have hy_lo : C ≤ y := by
      apply le_min (by omega)
      have hcp : C * p ≤ x - C := by rw [mul_comm]; omega
      exact (Nat.le_div_iff_mul_le hp_pos).mpr hcp
    have hy_hi : y ≤ T - C := min_le_left _ _
    have hpy_le : p * y ≤ x - C :=
      (Nat.mul_le_mul_left p (min_le_right _ _)).trans (Nat.mul_div_le (x - C) p)
    set z := x - p * y
    have hz_hi : z ≤ S - C := by
      by_cases hmin : (x - C) / p ≤ T - C
      · have hy_eq : y = (x - C) / p := min_eq_right hmin
        have hmod : (x - C) - p * ((x - C) / p) < p := by
          have := Nat.div_add_mod (x - C) p
          have := Nat.mod_lt (x - C) hp_pos
          omega
        have hp_le : p ≤ S - 2 * C + 1 := by
          have : p ≤ p * C := Nat.le_mul_of_pos_right p hC
          omega
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]; omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z (by omega) hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

/-- Lift a covered divisor set `D` of `m` through `p^k` using an auxiliary `p`-free covered set `A`
dividing `m`. Every element stays a proper divisor of `m * p^k`, and the sum grows by at least `p^k`. -/
lemma covered_mul_extend {D A : Finset ℕ} {m p C S SA : ℕ}
    (hp : p.Prime) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcovD : Covered D C (S - C)) (hS_ge : 2 * C ≤ S)
    (hA_dvd : ∀ a ∈ A, a ∣ m ∧ a < m ∧ ¬ p ∣ a) (hSA : ∑ a ∈ A, a = SA)
    (hcovA : Covered A C (SA - C)) (hstepA : (p + 2) * C ≤ SA + 1) :
    ∀ k : ℕ, ∃ E : Finset ℕ, ∃ SE : ℕ,
      (∀ d ∈ E, d ∣ m * p ^ k ∧ d < m * p ^ k) ∧
      ∑ d ∈ E, d = SE ∧
      p ^ k * S ≤ SE ∧
      Covered E C (SE - C) := by
  intro k
  induction k with
  | zero =>
    exact ⟨D, S, by simpa using hD_dvd, hS, by simp, hcovD⟩
  | succ k ih =>
    obtain ⟨E, SE, hE_dvd, hSE, hSE_ge, hcovE⟩ := ih
    have hdisj : Disjoint A (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact (hA_dvd _ hx).2.2 (dvd_mul_right p d)
    have hmul_inj : Function.Injective (p * ·) :=
      fun a b h => Nat.eq_of_mul_eq_mul_left hp.pos h
    have hsum : ∑ d ∈ A ∪ E.image (p * ·), d = SA + p * SE := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h => hmul_inj h),
        ← Finset.mul_sum, hSA, hSE]
    have hSE_ge2C : 2 * C ≤ SE := by
      have hp1 : 1 ≤ p ^ k := Nat.one_le_pow k p hp.pos
      nlinarith
    refine ⟨A ∪ E.image (p * ·), SA + p * SE, ?_, hsum, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · obtain ⟨hd1, hd2, _⟩ := hA_dvd x hx
        refine ⟨dvd_mul_of_dvd_left hd1 _, ?_⟩
        exact lt_of_lt_of_le hd2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_dvd d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · rw [pow_succ']
      calc p * p ^ k * S = p * (p ^ k * S) := by ring
        _ ≤ p * SE := Nat.mul_le_mul_left p hSE_ge
        _ ≤ SA + p * SE := Nat.le_add_left _ _
    · exact covered_mul_add hp.two_le hC hdisj hSA hSE hcovA hcovE hstepA hSE_ge2C

/-- Lift a covered divisor set `D` of `m` through a fresh prime power `p^e` (`p ∤ m`, `e ≥ 1`). -/
lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m ∧ d < m) (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C)) (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hS_ge : 2 * C ≤ S := by have := hp.two_le; nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos 1))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd).1 dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_dvd d hd).2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd _ hx).1)
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; ring
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ h => Nat.eq_of_mul_eq_mul_left hp.pos h),
        ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
      rw [sigma_prime_pow_succ hp]; omega
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx).1 _, ?_⟩
        exact lt_of_lt_of_le (hD_dvd x hx).2 (Nat.le_mul_of_pos_right m (pow_pos hp.pos _))
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp.two_le hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

/- ### Section 3: Kernel-verified base divisor sets (C = 66) -/

def subsetMask : List ℕ → ℕ
  | [] => 1
  | d :: ds =>
    let b := subsetMask ds
    b ||| (b <<< d)

lemma subsetSum_of_testBit : ∀ {l : List ℕ} {x : ℕ},
    l.Nodup → (subsetMask l).testBit x = true →
    ∃ t ⊆ l.toFinset, ∑ d ∈ t, d = x
  | [], x, _, htb => by
    simp only [subsetMask] at htb
    have hx0 : x = 0 := by
      cases x with
      | zero => rfl
      | succ k => simp [Nat.testBit_one_eq_true_iff_self_eq_zero] at htb
    subst hx0
    exact ⟨∅, Finset.empty_subset _, by simp⟩
  | d :: ds, x, hnd, htb => by
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [subsetMask, Nat.testBit_or, Bool.or_eq_true] at htb
    rcases htb with h1 | h2
    · obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' h1
      exact ⟨t, ht.trans (by rw [List.toFinset_cons]; exact Finset.subset_insert d _), hts⟩
    · rw [Nat.testBit_shiftLeft] at h2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
      obtain ⟨hdx, htb'⟩ := h2
      obtain ⟨t, ht, hts⟩ := subsetSum_of_testBit hnd' htb'
      have hdt : d ∉ t := fun hm => hnot (List.mem_toFinset.mp (ht hm))
      refine ⟨insert d t, ?_, ?_⟩
      · rw [List.toFinset_cons]; exact Finset.insert_subset_insert d ht
      · rw [Finset.sum_insert hdt, hts]; omega

def strictlyInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyInc (b :: rest)

lemma strictlyInc_pairwise : ∀ {l : List ℕ}, strictlyInc l = true → l.Pairwise (· < ·)
  | [], _ => .nil
  | [_], _ => .cons (by simp) .nil
  | a :: b :: rest, h => by
    simp only [strictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
    have hpw := strictlyInc_pairwise h.2
    refine .cons ?_ hpw
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact h.1.trans ((List.pairwise_cons.mp hpw).1 c hc)

lemma strictlyInc_nodup {l : List ℕ} (h : strictlyInc l = true) : l.Nodup :=
  (strictlyInc_pairwise h).imp Nat.ne_of_lt

def checkGreedy (C : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | S, d :: rest => decide (2 * C + d ≤ S + 1) && checkGreedy C (S + d) rest

lemma checkGreedy_sound : ∀ {rest : List ℕ} {D : Finset ℕ} {C S : ℕ},
    checkGreedy C S rest = true →
    rest.Nodup →
    (∀ d ∈ rest, d ∉ D) →
    C ≤ S →
    Covered D C (S - C) →
    Covered (D ∪ rest.toFinset) C (S + rest.sum - C)
  | [], D, C, S, _, _, _, _, hcov => by simpa using hcov
  | d :: rest, D, C, S, hchk, hnd, hdisj, hCS, hcov => by
    simp only [checkGreedy, Bool.and_eq_true, decide_eq_true_eq] at hchk
    obtain ⟨hnot, hnd'⟩ := List.nodup_cons.mp hnd
    have hdD : d ∉ D := hdisj d (by simp)
    have hcov1 : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact subsetSumIntervalInsert hdD hcov (by omega)
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

def checkBitsRange (bits C B : ℕ) : Bool :=
  let len := B - C + 1
  let mask := (1 <<< len) - 1
  ((bits >>> C) &&& mask) == mask

lemma testBit_of_checkBitsRange {bits C B x : ℕ}
    (hchk : checkBitsRange bits C B = true) (hlo : C ≤ x) (hhi : x ≤ B) :
    bits.testBit x = true := by
  simp only [checkBitsRange, beq_iff_eq] at hchk
  have h1 := congrArg (fun n => n.testBit (x - C)) hchk
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.shiftLeft_eq, one_mul,
    Nat.testBit_two_pow_sub_one] at h1
  have hlt : x - C < B - C + 1 := by omega
  simp only [hlt, decide_true, Bool.and_true] at h1
  rwa [show C + (x - C) = x by omega] at h1

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)

def properDivsFromFactors (ps : List ℕ) (m : ℕ) : List ℕ :=
  let all := ps.foldl (fun acc p => acc.flatMap fun x => [x, x * p]) [1, 3, 9, 27]
  insSort (all.filter (· < m))

def checkDivSet (ps : List ℕ) (m prefLen C targetSum : ℕ) : Bool :=
  let ds := properDivsFromFactors ps m
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let Spref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == targetSum) &&
  decide (2 * C ≤ Spref) &&
  checkBitsRange bits C (Spref - C) &&
  checkGreedy C Spref rest

lemma checkDivSet_sound {ps : List ℕ} {m prefLen C targetSum : ℕ}
    (hchk : checkDivSet ps m prefLen C targetSum = true) :
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = targetSum ∧
      Covered D C (targetSum - C) := by
  unfold checkDivSet at hchk
  simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum_eq⟩, h2C⟩, hbits⟩, hgreedy⟩ := hchk
  set ds := properDivsFromFactors ps m
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_split : (pref ++ rest).Nodup := hsplit.symm ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_split).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_split).2.1
  have hdisj_pr : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hmem
    exact (List.nodup_append.mp hnd_split).2.2 d (List.mem_toFinset.mp hmem) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hlo hhi
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hlo hhi)
  have hcov_all : Covered (pref.toFinset ∪ rest.toFinset) C (pref.sum + rest.sum - C) :=
    checkGreedy_sound hgreedy hnd_rest hdisj_pr (by omega) hcov_pref
  have hfin_eq : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← hsplit, List.toFinset_append]
  have hsum_add : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hfin_eq, hsum_add, hsum_eq] at hcov_all
  refine ⟨ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have h1 := hdvd d (List.mem_toFinset.mp hd)
    exact ⟨Nat.dvd_of_mod_eq_zero h1.1, h1.2⟩
  · simpa [List.sum_toFinset _ hnd] using hsum_eq

lemma ok_At : checkDivSet [13, 17, 19] (27 * 13 * 17 * 19) 11 66 88227 = true := by decide
lemma ok_A13_23 : checkDivSet [17, 19, 23] (27 * 17 * 19 * 23) 11 66 145017 = true := by decide
lemma ok_A17_23 : checkDivSet [13, 19, 23] (27 * 13 * 19 * 23) 10 66 115413 = true := by decide
lemma ok_A19_23 : checkDivSet [13, 17, 23] (27 * 13 * 17 * 23) 10 66 104679 = true := by decide
lemma ok_D23 : checkDivSet [13, 17, 19, 23] (27 * 13 * 17 * 19 * 23) 10 66 2230821 = true := by decide
lemma ok_A13_29 : checkDivSet [17, 19, 29] (27 * 17 * 19 * 29) 10 66 179091 = true := by decide
lemma ok_A17_29 : checkDivSet [13, 19, 29] (27 * 13 * 19 * 29) 10 66 142599 = true := by decide
lemma ok_A19_29 : checkDivSet [13, 17, 29] (27 * 13 * 17 * 29) 10 66 129357 = true := by decide
lemma ok_D29 : checkDivSet [13, 17, 19, 29] (27 * 13 * 17 * 19 * 29) 10 66 2760183 = true := by decide

/- ### Section 4: Binary-split branch-and-bound certificate proving `66 ≤ sigma 1 n - 2 * n` -/

def powSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => powSum p e * p + 1

lemma powSum_eq_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) : powSum p e = sigma 1 (p ^ e) := by
  induction e with
  | zero => simp [powSum]
  | succ e ih => rw [powSum, ih, sigma_prime_pow_succ hp]

def boxMinN : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => p ^ e * boxMinN rest

def boxMinSig : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, _) :: rest => powSum p e * boxMinSig rest

def boxUbNum : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then powSum p e else p) * boxUbNum rest

def boxUbDen : List (ℕ × ℕ × Bool) → ℕ
  | [] => 1
  | (p, e, fx) :: rest => (if fx then p ^ e else p - 1) * boxUbDen rest

def setSlot : List (ℕ × ℕ × Bool) → ℕ → (ℕ × ℕ × Bool) → List (ℕ × ℕ × Bool)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: setSlot xs i v

def findForcedBump (ubN ubD : ℕ) : ℕ → List (ℕ × ℕ × Bool) → Option ℕ
  | _, [] => none
  | idx, (p, e, fx) :: rest =>
    if !fx && decide (ubN * (p - 1) * powSum p e ≤ 2 * ubD * p * p ^ e) then some idx
    else findForcedBump ubN ubD (idx + 1) rest

def findForcedFix (minN minS : ℕ) : ℕ → List (ℕ × ℕ × Bool) → Option ℕ
  | _, [] => none
  | idx, (p, e, fx) :: rest =>
    let se := powSum p e
    let se1 := se * p + 1
    if !fx && (decide (LIMIT ≤ minN * p) || decide (2 * (minN * p) < (minS / se) * se1)) then
      some idx
    else findForcedFix minN minS (idx + 1) rest

def findSmallestUnfixed : ℕ → List (ℕ × ℕ × Bool) → Option (ℕ × ℕ)
  | _, [] => none
  | idx, (p, e, fx) :: rest =>
    let tail := findSmallestUnfixed (idx + 1) rest
    if fx then tail
    else
      let w := p ^ e
      match tail with
      | none => some (idx, w)
      | some (j, wj) => if w ≤ wj then some (idx, w) else some (j, wj)

def pickSplit (slots : List (ℕ × ℕ × Bool)) (minN minS ubN ubD : ℕ) : Option ℕ :=
  match findForcedBump ubN ubD 0 slots with
  | some i => some i
  | none =>
    match findForcedFix minN minS 0 slots with
    | some i => some i
    | none => (findSmallestUnfixed 0 slots).map Prod.fst

def checkBox : ℕ → List (ℕ × ℕ × Bool) → Bool
  | 0, _ => false
  | fuel + 1, slots =>
    let minN := boxMinN slots
    let minS := boxMinSig slots
    let ubN := boxUbNum slots
    let ubD := boxUbDen slots
    if decide (LIMIT ≤ minN) || decide (ubN ≤ 2 * ubD) then true
    else if decide (2 * minN < minS) then decide (2 * minN + 66 ≤ minS)
    else
      match pickSplit slots minN minS ubN ubD with
      | none => false
      | some i =>
        match slots[i]? with
        | none => false
        | some (p, e, fx) =>
          if fx then false
          else
            checkBox fuel (setSlot slots i (p, e, true)) &&
            checkBox fuel (setSlot slots i (p, e + 1, false))

def BoxFits (f : ℕ → ℕ) (slots : List (ℕ × ℕ × Bool)) : Prop :=
  ∀ s ∈ slots, s.2.1 ≤ f s.1 ∧ (s.2.2 = true → f s.1 = s.2.1)

lemma box_props (f : ℕ → ℕ) :
    ∀ {slots : List (ℕ × ℕ × Bool)},
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) →
      BoxFits f slots →
      let N := (slots.map fun s => s.1 ^ f s.1).prod
      let S := (slots.map fun s => sigma 1 (s.1 ^ f s.1)).prod
      boxMinN slots ∣ N ∧
      sigma 1 (boxMinN slots) = boxMinSig slots ∧
      S * boxUbDen slots ≤ N * boxUbNum slots
  | [], _, _, _ => by simp [boxMinN, boxMinSig, boxUbNum, boxUbDen, sigma_one_apply]
  | (p, e, fx) :: rest, hpw, hpr, hfits => by
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp : p.Prime := hpr (p, e, fx) (by simp)
    have hpr' : ∀ s ∈ rest, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfit0 := hfits (p, e, fx) (by simp)
    have hfits' : BoxFits f rest := fun s hs => hfits s (by simp [hs])
    obtain ⟨hdvd, hsig, hub⟩ := box_props f hpw' hpr' hfits'
    have hcop_min : Nat.Coprime (p ^ e) (boxMinN rest) := by
      have hcop_aux : ∀ {l : List (ℕ × ℕ × Bool)},
          (∀ s ∈ l, p < s.1 ∧ s.1.Prime) → Nat.Coprime (p ^ e) (boxMinN l) := by
        intro l hl
        induction l with
        | nil => simp [boxMinN]
        | cons s ls ih =>
          rcases s with ⟨q, eq, fx'⟩
          have hq := hl (q, eq, fx') (by simp)
          simp only [boxMinN]
          exact Nat.Coprime.mul_right
            (((Nat.coprime_primes hp hq.2).mpr hq.1.ne).pow _ _)
            (ih fun x hx => hl x (by simp [hx]))
      exact hcop_aux fun s hs => ⟨hhead s hs, hpr' s hs⟩
    refine ⟨?_, ?_, ?_⟩
    · simp only [boxMinN, List.map_cons, List.prod_cons]
      exact Nat.mul_dvd_mul (pow_dvd_pow p hfit0.1) hdvd
    · simp only [boxMinN, boxMinSig]
      rw [isMultiplicative_sigma.map_mul_of_coprime hcop_min, hsig, powSum_eq_sigma hp]
    · simp only [List.map_cons, List.prod_cons, boxUbNum, boxUbDen]
      have hstep : sigma 1 (p ^ f p) * (if fx then p ^ e else p - 1) ≤
          p ^ f p * (if fx then powSum p e else p) := by
        cases fx with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (sigma_prime_pow_mul_pred_lt hp (f p)).le
        | true =>
          simp only [↓reduceIte]
          rw [hfit0.2 rfl, powSum_eq_sigma hp]
          exact le_of_eq (mul_comm _ _)
      calc sigma 1 (p ^ f p) * (rest.map fun s => sigma 1 (s.1 ^ f s.1)).prod *
            ((if fx then p ^ e else p - 1) * boxUbDen rest)
          = (sigma 1 (p ^ f p) * (if fx then p ^ e else p - 1)) *
            ((rest.map fun s => sigma 1 (s.1 ^ f s.1)).prod * boxUbDen rest) := by ring
        _ ≤ (p ^ f p * (if fx then powSum p e else p)) *
            ((rest.map fun s => s.1 ^ f s.1).prod * boxUbNum rest) :=
            Nat.mul_le_mul hstep hub
        _ = p ^ f p * (rest.map fun s => s.1 ^ f s.1).prod *
            ((if fx then powSum p e else p) * boxUbNum rest) := by ring

lemma setSlot_split (f : ℕ → ℕ) :
    ∀ {slots : List (ℕ × ℕ × Bool)} {i p e : ℕ},
      slots[i]? = some (p, e, false) →
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) →
      BoxFits f slots →
      (setSlot slots i (p, e, true)).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s ∈ setSlot slots i (p, e, true), s.1.Prime) ∧
      (setSlot slots i (p, e + 1, false)).Pairwise (fun a b => a.1 < b.1) ∧
      (∀ s ∈ setSlot slots i (p, e + 1, false), s.1.Prime) ∧
      (setSlot slots i (p, e, true)).map Prod.fst = slots.map Prod.fst ∧
      (setSlot slots i (p, e + 1, false)).map Prod.fst = slots.map Prod.fst ∧
      (BoxFits f (setSlot slots i (p, e, true)) ∨ BoxFits f (setSlot slots i (p, e + 1, false)))
  | [], _, _, _, hget, _, _, _ => by simp at hget
  | x :: xs, 0, p, e, hget, hpw, hpr, hfits => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
    subst hget
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hp : p.Prime := hpr (p, e, false) (by simp)
    have hpr' : ∀ s ∈ xs, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfit0 := hfits (p, e, false) (by simp)
    have hfits' : BoxFits f xs := fun s hs => hfits s (by simp [hs])
    refine ⟨List.pairwise_cons.mpr ⟨hhead, hpw'⟩, ?_, List.pairwise_cons.mpr ⟨hhead, hpw'⟩, ?_,
      rfl, rfl, ?_⟩
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hp; exact hpr' s hs
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hp; exact hpr' s hs
    · by_cases heq : f p = e
      · left; intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · dsimp only at hfit0 ⊢; exact ⟨hfit0.1, fun _ => heq⟩
        · exact hfits' s hs
      · right; intro s hs; rcases List.mem_cons.mp hs with rfl | hs
        · dsimp only at hfit0 ⊢; exact ⟨by omega, by simp⟩
        · exact hfits' s hs
  | x :: xs, i + 1, p, e, hget, hpw, hpr, hfits => by
    simp only [List.getElem?_cons_succ] at hget
    obtain ⟨hhead, hpw'⟩ := List.pairwise_cons.mp hpw
    have hx_pr : x.1.Prime := hpr x (by simp)
    have hpr' : ∀ s ∈ xs, s.1.Prime := fun s hs => hpr s (by simp [hs])
    have hfitx := hfits x (by simp)
    have hfits' : BoxFits f xs := fun s hs => hfits s (by simp [hs])
    obtain ⟨hpw1, hpr1, hpw2, hpr2, hmap1, hmap2, hdisj⟩ :=
      setSlot_split f hget hpw' hpr' hfits'
    have hhead_of_map : ∀ {l : List (ℕ × ℕ × Bool)}, l.map Prod.fst = xs.map Prod.fst →
        ∀ s ∈ l, x.1 < s.1 := by
      intro l hl s hs
      have hmem : s.1 ∈ xs.map Prod.fst := hl ▸ List.mem_map_of_mem hs
      obtain ⟨y, hy, hy1⟩ := List.mem_map.mp hmem
      rw [← hy1]; exact hhead y hy
    refine ⟨List.pairwise_cons.mpr ⟨hhead_of_map hmap1, hpw1⟩, ?_,
      List.pairwise_cons.mpr ⟨hhead_of_map hmap2, hpw2⟩, ?_,
      by simp [setSlot, hmap1], by simp [setSlot, hmap2], ?_⟩
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hx_pr; exact hpr1 s hs
    · intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hx_pr; exact hpr2 s hs
    · rcases hdisj with h1 | h2
      · left; intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hfitx; exact h1 s hs
      · right; intro s hs; rcases List.mem_cons.mp hs with rfl | hs; exact hfitx; exact h2 s hs

lemma boxUbDen_pos : ∀ {slots : List (ℕ × ℕ × Bool)},
    (∀ s ∈ slots, s.1.Prime) → 0 < boxUbDen slots
  | [], _ => by simp [boxUbDen]
  | (p, e, fx) :: rest, hpr => by
    have hp := hpr (p, e, fx) (by simp)
    simp only [boxUbDen]
    refine Nat.mul_pos ?_ (boxUbDen_pos fun x hx => hpr x (by simp [hx]))
    cases fx
    · have := hp.two_le; simp; omega
    · simp; exact pow_pos hp.pos e

lemma checkBox_sound {n : ℕ} (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    ∀ {fuel : ℕ} {slots : List (ℕ × ℕ × Bool)},
      checkBox fuel slots = true →
      slots.Pairwise (fun a b => a.1 < b.1) →
      (∀ s ∈ slots, s.1.Prime) →
      BoxFits n.factorization slots →
      (slots.map fun s => s.1 ^ n.factorization s.1).prod = n →
      (slots.map fun s => sigma 1 (s.1 ^ n.factorization s.1)).prod = sigma 1 n →
      66 ≤ sigma 1 n - 2 * n
  | 0, _, hchk, _, _, _, _, _ => by simp [checkBox] at hchk
  | fuel + 1, slots, hchk, hpw, hpr, hfits, hN_eq, hS_eq => by
    have hn_pos : 0 < n := ha.pos
    have hab : 2 * n < sigma 1 n := by
      rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    obtain ⟨hdvd, hsig_min, hub⟩ := box_props n.factorization hpw hpr hfits
    rw [hN_eq] at hdvd hub
    rw [hS_eq] at hub
    have hmin_le : boxMinN slots ≤ n := Nat.le_of_dvd hn_pos hdvd
    unfold checkBox at hchk
    dsimp only at hchk
    split_ifs at hchk with hprune hab_min
    · simp only [Bool.or_eq_true, decide_eq_true_eq] at hprune
      rcases hprune with hbig | hlow
      · omega
      · have h1 : 2 * n * boxUbDen slots < sigma 1 n * boxUbDen slots :=
          Nat.mul_lt_mul_of_pos_right hab (boxUbDen_pos hpr)
        have h2 : n * boxUbNum slots ≤ n * (2 * boxUbDen slots) := Nat.mul_le_mul_left n hlow
        linarith
    · simp only [decide_eq_true_eq] at hab_min hchk
      have heq_n : boxMinN slots = n := by
        by_contra hne
        have hlt : boxMinN slots < n := lt_of_le_of_ne hmin_le hne
        have hdef := hprim (boxMinN slots) (Nat.mem_properDivisors.mpr ⟨hdvd, hlt⟩)
        unfold Nat.Deficient at hdef
        have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := boxMinN slots)
        rw [← sigma_one_apply, hsig_min] at htot
        omega
      rw [← heq_n, hsig_min]; omega
    · cases hpick : pickSplit slots (boxMinN slots) (boxMinSig slots)
          (boxUbNum slots) (boxUbDen slots) with
      | none => simp [hpick] at hchk
      | some i =>
        simp only [hpick] at hchk
        cases hget : slots[i]? with
        | none => simp [hget] at hchk
        | some s =>
          rcases s with ⟨p, e, fx⟩
          simp only [hget] at hchk
          cases fx with
          | true => simp at hchk
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true] at hchk
            obtain ⟨hpw1, hpr1, hpw2, hpr2, hmap1, hmap2, hdisj⟩ :=
              setSlot_split n.factorization hget hpw hpr hfits
            have hprod_of_map : ∀ {l : List (ℕ × ℕ × Bool)} (g : ℕ → ℕ),
                l.map Prod.fst = slots.map Prod.fst →
                (l.map fun s => g s.1).prod = (slots.map fun s => g s.1).prod := by
              intro l g hm
              have h1 : (l.map fun s => g s.1) = (l.map Prod.fst).map g := by simp [List.map_map]
              have h2 : (slots.map fun s => g s.1) = (slots.map Prod.fst).map g := by
                simp [List.map_map]
              rw [h1, h2, hm]
            rcases hdisj with hf1 | hf2
            · exact checkBox_sound hn_lim ha hprim hchk.1 hpw1 hpr1 hf1
                ((hprod_of_map (fun q => q ^ n.factorization q) hmap1).trans hN_eq)
                ((hprod_of_map (fun q => sigma 1 (q ^ n.factorization q)) hmap1).trans hS_eq)
            · exact checkBox_sound hn_lim ha hprim hchk.2 hpw2 hpr2 hf2
                ((hprod_of_map (fun q => q ^ n.factorization q) hmap2).trans hN_eq)
                ((hprod_of_map (fun q => sigma 1 (q ^ n.factorization q)) hmap2).trans hS_eq)

def initSlots (t u v : ℕ) : List (ℕ × ℕ × Bool) :=
  [(3, 3, false), (13, 1, false), (17, 1, false), (19, 1, false),
   (t, 1, false), (u, 1, false), (v, 1, false)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_1 : checkBox 24 (initSlots 23 29 31) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_2 : checkBox 24 (initSlots 23 29 37) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_3 : checkBox 24 (initSlots 23 29 41) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_4 : checkBox 24 (initSlots 23 29 43) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_5 : checkBox 24 (initSlots 23 29 47) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_6 : checkBox 24 (initSlots 23 29 53) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_7 : checkBox 24 (initSlots 23 29 59) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_8 : checkBox 24 (initSlots 23 29 61) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_9 : checkBox 24 (initSlots 23 29 67) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_10 : checkBox 24 (initSlots 23 29 71) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_11 : checkBox 24 (initSlots 23 29 73) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_12 : checkBox 24 (initSlots 23 31 37) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_13 : checkBox 24 (initSlots 23 31 41) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_14 : checkBox 24 (initSlots 23 31 43) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_15 : checkBox 24 (initSlots 23 31 47) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_16 : checkBox 24 (initSlots 23 31 53) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_17 : checkBox 24 (initSlots 23 31 59) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_18 : checkBox 24 (initSlots 23 31 61) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_19 : checkBox 24 (initSlots 23 37 41) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_20 : checkBox 24 (initSlots 23 37 43) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_21 : checkBox 24 (initSlots 23 37 47) = true := by decide
set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
lemma ok_box_22 : checkBox 24 (initSlots 29 31 37) = true := by decide

/- ### Section 5: Support classification into the 22 tuples and final assembly -/

lemma ceiling_contra {a b t u v : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    (_ht : 2 ≤ t) (hu : 2 ≤ u) (hv : 2 ≤ v)
    (h1 : a ≤ u) (h2 : b ≤ v)
    (hab : 2 * 2 * 12 * 16 * 18 * (t - 1) * (a - 1) * (b - 1) ≥ 3 * 13 * 17 * 19 * t * a * b)
    (hlt : 2 * 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1) < 3 * 13 * 17 * 19 * t * u * v) :
    False := by
  have h1' : a * (u - 1) ≥ (a - 1) * u := by
    zify [show 1 ≤ a by omega, show 1 ≤ u by omega]; nlinarith
  have h2' : b * (v - 1) ≥ (b - 1) * v := by
    zify [show 1 ≤ b by omega, show 1 ≤ v by omega]; nlinarith
  have ha0 : 0 < a := by omega
  have hb0 : 0 < b := by omega
  have hmul : (a - 1) * (b - 1) * (u * v) ≤ (u - 1) * (v - 1) * (a * b) := by
    calc (a - 1) * (b - 1) * (u * v)
        = ((a - 1) * u) * ((b - 1) * v) := by ring
      _ ≤ (a * (u - 1)) * (b * (v - 1)) := Nat.mul_le_mul h1' h2'
      _ = (u - 1) * (v - 1) * (a * b) := by ring
  have hpos : 0 < a * b := Nat.mul_pos ha0 hb0
  have hstep1 : 2 * 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1) * (a * b) <
      3 * 13 * 17 * 19 * t * u * v * (a * b) :=
    Nat.mul_lt_mul_of_pos_right hlt hpos
  have hstep2 : 3 * 13 * 17 * 19 * t * (a * b) * (u * v) ≤
      2 * 2 * 12 * 16 * 18 * (t - 1) * ((a - 1) * (b - 1)) * (u * v) := by
    have := Nat.mul_le_mul_right (u * v) hab
    linarith
  have hstep3 : 2 * 2 * 12 * 16 * 18 * (t - 1) * ((a - 1) * (b - 1) * (u * v)) ≤
      2 * 2 * 12 * 16 * 18 * (t - 1) * ((u - 1) * (v - 1) * (a * b)) :=
    Nat.mul_le_mul_left _ hmul
  linarith

lemma prod_factorization_seven {n t u v : ℕ} (hn0 : n ≠ 0)
    (hsort : n.primeFactors.sort = [3, 13, 17, 19, t, u, v]) :
    let ps : List ℕ := [3, 13, 17, 19, t, u, v]
    (ps.map fun p => p ^ n.factorization p).prod = n ∧
    (ps.map fun p => sigma 1 (p ^ n.factorization p)).prod = sigma 1 n ∧
    ordCompl[3] n = 13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
      19 ^ n.factorization 19 * t ^ n.factorization t * u ^ n.factorization u *
      v ^ n.factorization v ∧
    sigma 1 (ordCompl[3] n) =
      sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
      sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) *
      sigma 1 (u ^ n.factorization u) * sigma 1 (v ^ n.factorization v) := by
  have hnd : ([3, 13, 17, 19, t, u, v] : List ℕ).Nodup := by
    rw [← hsort]; exact Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hto : ([3, 13, 17, 19, t, u, v] : List ℕ).toFinset = n.primeFactors := by
    ext p
    rw [List.mem_toFinset, ← hsort, Finset.mem_sort]
  have hfac := Nat.prod_factorization_pow_eq_self hn0
  rw [Finsupp.prod, Nat.support_factorization] at hfac
  have hlist_eq : ∀ g : ℕ → ℕ, (([3, 13, 17, 19, t, u, v] : List ℕ).map g).prod =
      ∏ p ∈ n.primeFactors, g p := fun g => by
    rw [← hto, List.prod_toFinset _ hnd]
  have hN : (([3, 13, 17, 19, t, u, v] : List ℕ).map fun p => p ^ n.factorization p).prod = n := by
    rw [hlist_eq, hfac]
  have hS : (([3, 13, 17, 19, t, u, v] : List ℕ).map fun p => sigma 1 (p ^ n.factorization p)).prod =
      sigma 1 n := by
    rw [hlist_eq]
    conv_rhs => rw [← hfac]
    exact (sigma_prod_coprime fun a ha b hb hab =>
      ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
        (Nat.prime_of_mem_primeFactors hb)).mpr hab).pow _ _).symm
  have hord : ordCompl[3] n = 13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
      19 ^ n.factorization 19 * t ^ n.factorization t * u ^ n.factorization u *
      v ^ n.factorization v := by
    have hmul : 3 ^ n.factorization 3 * ordCompl[3] n = n := Nat.ordProj_mul_ordCompl_eq_self n 3
    have hN' : 3 ^ n.factorization 3 *
        (13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
         19 ^ n.factorization 19 * t ^ n.factorization t * u ^ n.factorization u *
         v ^ n.factorization v) = n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hN
      linarith
    exact (Nat.mul_right_inj (pow_pos (by decide : 0 < 3) _).ne').mp (hmul.trans hN'.symm)
  have hsig_ord : sigma 1 (ordCompl[3] n) =
      sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
      sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) *
      sigma 1 (u ^ n.factorization u) * sigma 1 (v ^ n.factorization v) := by
    have hcop3 : Nat.Coprime (3 ^ n.factorization 3) (ordCompl[3] n) :=
      (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left _
    have hsn : sigma 1 n = sigma 1 (3 ^ n.factorization 3) * sigma 1 (ordCompl[3] n) := by
      conv_lhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 3]
      exact isMultiplicative_sigma.map_mul_of_coprime hcop3
    have hS' : sigma 1 (3 ^ n.factorization 3) *
        (sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
         sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) *
         sigma 1 (u ^ n.factorization u) * sigma 1 (v ^ n.factorization v)) = sigma 1 n := by
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hS
      linarith
    have hs3pos : 0 < sigma 1 (3 ^ n.factorization 3) := by
      rw [← powSum_eq_sigma Nat.prime_three]
      cases n.factorization 3 <;> simp [powSum]
    exact (Nat.mul_right_inj hs3pos.ne').mp (hsn.symm.trans hS'.symm)
  exact ⟨hN, hS, hord, hsig_ord⟩

set_option maxHeartbeats 800000 in
lemma solve_covered_branch {n t u v : ℕ}
    (ha : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3k : 3 ≤ n.factorization 3)
    (hsort : n.primeFactors.sort = [3, 13, 17, 19, t, u, v])
    (ht_case : t = 23 ∨ t = 29)
    (hu_pr : u.Prime) (hv_pr : v.Prime)
    (h19t : 19 < t) (htu : t < u) (huv : u < v) (hv73 : v ≤ 73)
    (hE66 : 66 ≤ sigma 1 n - 2 * n) : n.Pseudoperfect := by
  have hn_pos : 0 < n := ha.pos
  have hn0 : n ≠ 0 := hn_pos.ne'
  obtain ⟨_, _, hord, hsig_ord⟩ := prod_factorization_seven hn0 hsort
  have hmem_pf : ∀ p ∈ ([3, 13, 17, 19, t, u, v] : List ℕ), p ∈ n.primeFactors := by
    intro p hp
    rwa [← Finset.mem_sort (s := n.primeFactors) (r := (· ≤ ·)), hsort]
  have hf_pos : ∀ p ∈ ([3, 13, 17, 19, t, u, v] : List ℕ), 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (hmem_pf p hp)).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors (hmem_pf p hp))
  have ha13 : 1 ≤ n.factorization 13 := hf_pos 13 (by simp)
  have hb17 : 1 ≤ n.factorization 17 := hf_pos 17 (by simp)
  have hc19 : 1 ≤ n.factorization 19 := hf_pos 19 (by simp)
  have hdt : 1 ≤ n.factorization t := hf_pos t (by simp)
  have heu : 1 ≤ n.factorization u := hf_pos u (by simp)
  have hfv : 1 ≤ n.factorization v := hf_pos v (by simp)
  -- Obtain the 5 base covered divisor sets for t ∈ {23, 29}
  have hbase : ∃ (D0 A13 A17 A19 At : Finset ℕ) (S0 S13 S17 S19 St : ℕ),
      (∀ d ∈ D0, d ∣ 27 * 13 * 17 * 19 * t ∧ d < 27 * 13 * 17 * 19 * t) ∧
      ∑ d ∈ D0, d = S0 ∧ Covered D0 66 (S0 - 66) ∧ 2230821 ≤ S0 ∧
      (∀ a ∈ A13, a ∣ 27 * 17 * 19 * t ∧ a < 27 * 17 * 19 * t) ∧
      ∑ a ∈ A13, a = S13 ∧ Covered A13 66 (S13 - 66) ∧ 145017 ≤ S13 ∧
      (∀ a ∈ A17, a ∣ 27 * 13 * 19 * t ∧ a < 27 * 13 * 19 * t) ∧
      ∑ a ∈ A17, a = S17 ∧ Covered A17 66 (S17 - 66) ∧ 115413 ≤ S17 ∧
      (∀ a ∈ A19, a ∣ 27 * 13 * 17 * t ∧ a < 27 * 13 * 17 * t) ∧
      ∑ a ∈ A19, a = S19 ∧ Covered A19 66 (S19 - 66) ∧ 104679 ≤ S19 ∧
      (∀ a ∈ At, a ∣ 27 * 13 * 17 * 19 ∧ a < 27 * 13 * 17 * 19) ∧
      ∑ a ∈ At, a = St ∧ Covered At 66 (St - 66) ∧ 88227 ≤ St := by
    obtain ⟨At, hAt1, hAt2, hAt3⟩ := checkDivSet_sound ok_At
    rcases ht_case with rfl | rfl
    · obtain ⟨D0, hD1, hD2, hD3⟩ := checkDivSet_sound ok_D23
      obtain ⟨A13, h13a, h13b, h13c⟩ := checkDivSet_sound ok_A13_23
      obtain ⟨A17, h17a, h17b, h17c⟩ := checkDivSet_sound ok_A17_23
      obtain ⟨A19, h19a, h19b, h19c⟩ := checkDivSet_sound ok_A19_23
      exact ⟨D0, A13, A17, A19, At, 2230821, 145017, 115413, 104679, 88227,
        hD1, hD2, hD3, le_rfl, h13a, h13b, h13c, le_rfl, h17a, h17b, h17c, le_rfl,
        h19a, h19b, h19c, le_rfl, hAt1, hAt2, hAt3, le_rfl⟩
    · obtain ⟨D0, hD1, hD2, hD3⟩ := checkDivSet_sound ok_D29
      obtain ⟨A13, h13a, h13b, h13c⟩ := checkDivSet_sound ok_A13_29
      obtain ⟨A17, h17a, h17b, h17c⟩ := checkDivSet_sound ok_A17_29
      obtain ⟨A19, h19a, h19b, h19c⟩ := checkDivSet_sound ok_A19_29
      exact ⟨D0, A13, A17, A19, At, 2760183, 179091, 142599, 129357, 88227,
        hD1, hD2, hD3, by decide, h13a, h13b, h13c, by decide, h17a, h17b, h17c, by decide,
        h19a, h19b, h19c, by decide, hAt1, hAt2, hAt3, le_rfl⟩
  obtain ⟨D0, A13, A17, A19, At, S0, S13, S17, S19, St,
    hD0, hS0, hcov0, hS0_ge,
    hA13, hS13, hcov13, hS13_ge,
    hA17, hS17, hcov17, hS17_ge,
    hA19, hS19, hcov19, hS19_ge,
    hAt, hSt, hcovt, hSt_ge⟩ := hbase
  have hp13 : Nat.Prime 13 := by decide
  have hp17 : Nat.Prime 17 := by decide
  have hp19 : Nat.Prime 19 := by decide
  have hpt : t.Prime := by rcases ht_case with rfl | rfl <;> decide
  have ht29 : t ≤ 29 := by omega
  set m0 := 27 * 13 * 17 * 19 * t
  -- Step 1: extend through 13^(a-1)
  have hnd13 : ¬ 13 ∣ 27 * 17 * 19 * t := by rcases ht_case with rfl | rfl <;> decide
  obtain ⟨E1, SE1, hE1, hSE1, hSE1_ge, hcov1⟩ :=
    covered_mul_extend hp13 (by decide : 1 ≤ 66) hD0 hS0 hcov0 (by omega)
      (fun a ha => ⟨(hA13 a ha).1.trans ⟨13, by ring⟩,
        lt_of_lt_of_le (hA13 a ha).2 (by dsimp [m0]; omega),
        fun hd => hnd13 (hd.trans (hA13 a ha).1)⟩)
      hS13 hcov13 (by omega) (n.factorization 13 - 1)
  -- Step 2: extend through 17^(b-1)
  have hnd17 : ¬ 17 ∣ 27 * 13 * 19 * t := by rcases ht_case with rfl | rfl <;> decide
  have h13pow_pos : 1 ≤ 13 ^ (n.factorization 13 - 1) := Nat.one_le_pow _ _ (by decide)
  have hSE1_big : 2230821 ≤ SE1 := (Nat.le_mul_of_pos_left _ h13pow_pos).trans hSE1_ge |> fun h => hS0_ge.trans h
  obtain ⟨E2, SE2, hE2, hSE2, hSE2_ge, hcov2⟩ :=
    covered_mul_extend hp17 (by decide : 1 ≤ 66) hE1 hSE1 hcov1 (by omega)
      (fun a ha => ⟨(hA17 a ha).1.trans ⟨17 * 13 ^ (n.factorization 13 - 1), by ring⟩,
        lt_of_lt_of_le (hA17 a ha).2 (by
          have : 27 * 13 * 19 * t ≤ m0 := by dsimp [m0]; omega
          exact this.trans (Nat.le_mul_of_pos_right _ h13pow_pos)),
        fun hd => hnd17 (hd.trans (hA17 a ha).1)⟩)
      hS17 hcov17 (by omega) (n.factorization 17 - 1)
  -- Step 3: extend through 19^(c-1)
  have hnd19 : ¬ 19 ∣ 27 * 13 * 17 * t := by rcases ht_case with rfl | rfl <;> decide
  have h17pow_pos : 1 ≤ 17 ^ (n.factorization 17 - 1) := Nat.one_le_pow _ _ (by decide)
  have hSE2_big : 2230821 ≤ SE2 := hSE1_big.trans ((Nat.le_mul_of_pos_left _ h17pow_pos).trans hSE2_ge)
  obtain ⟨E3, SE3, hE3, hSE3, hSE3_ge, hcov3⟩ :=
    covered_mul_extend hp19 (by decide : 1 ≤ 66) hE2 hSE2 hcov2 (by omega)
      (fun a ha => ⟨(hA19 a ha).1.trans
          ⟨19 * 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1), by ring⟩,
        lt_of_lt_of_le (hA19 a ha).2 (by
          have : 27 * 13 * 17 * t ≤ m0 := by dsimp [m0]; omega
          exact this.trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos h13pow_pos h17pow_pos) |>
            fun h => by rw [mul_assoc]; exact h)),
        fun hd => hnd19 (hd.trans (hA19 a ha).1)⟩)
      hS19 hcov19 (by omega) (n.factorization 19 - 1)
  -- Step 4: extend through t^(d-1)
  have hndt : ¬ t ∣ 27 * 13 * 17 * 19 := by rcases ht_case with rfl | rfl <;> decide
  have h19pow_pos : 1 ≤ 19 ^ (n.factorization 19 - 1) := Nat.one_le_pow _ _ (by decide)
  have hSE3_big : 2230821 ≤ SE3 := hSE2_big.trans ((Nat.le_mul_of_pos_left _ h19pow_pos).trans hSE3_ge)
  have hprod123_pos : 1 ≤ 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
      19 ^ (n.factorization 19 - 1) :=
    Nat.mul_pos (Nat.mul_pos h13pow_pos h17pow_pos) h19pow_pos
  obtain ⟨E4, SE4, hE4, hSE4, hSE4_ge, hcov4⟩ :=
    covered_mul_extend hpt (by decide : 1 ≤ 66) hE3 hSE3 hcov3 (by omega)
      (fun a ha => ⟨(hAt a ha).1.trans
          ⟨t * (13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
            19 ^ (n.factorization 19 - 1)), by ring⟩,
        lt_of_lt_of_le (hAt a ha).2 (by
          have : 27 * 13 * 17 * 19 ≤ m0 := by dsimp [m0]; omega
          have hmul_le : m0 ≤ m0 * 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
              19 ^ (n.factorization 19 - 1) := by
            simpa [mul_assoc] using Nat.le_mul_of_pos_right m0 hprod123_pos
          exact this.trans hmul_le),
        fun hd => hndt (hd.trans (hAt a ha).1)⟩)
      hSt hcovt (by omega) (n.factorization t - 1)
  -- Rewrite the modulus M4 = 27 * 13^a * 17^b * 19^c * t^d
  set M4 := m0 * 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
    19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1)
  have hM4_eq : M4 = 27 * 13 ^ n.factorization 13 * 17 ^ n.factorization 17 *
      19 ^ n.factorization 19 * t ^ n.factorization t := by
    dsimp [M4, m0]
    have e13 : 13 * 13 ^ (n.factorization 13 - 1) = 13 ^ n.factorization 13 := by
      rw [← pow_succ', Nat.sub_add_cancel ha13]
    have e17 : 17 * 17 ^ (n.factorization 17 - 1) = 17 ^ n.factorization 17 := by
      rw [← pow_succ', Nat.sub_add_cancel hb17]
    have e19 : 19 * 19 ^ (n.factorization 19 - 1) = 19 ^ n.factorization 19 := by
      rw [← pow_succ', Nat.sub_add_cancel hc19]
    have et : t * t ^ (n.factorization t - 1) = t ^ n.factorization t := by
      rw [← pow_succ', Nat.sub_add_cancel hdt]
    calc 27 * 13 * 17 * 19 * t * 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
          19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1)
        = 27 * (13 * 13 ^ (n.factorization 13 - 1)) * (17 * 17 ^ (n.factorization 17 - 1)) *
          (19 * 19 ^ (n.factorization 19 - 1)) * (t * t ^ (n.factorization t - 1)) := by ring
      _ = _ := by rw [e13, e17, e19, et]
  have htpow_pos : 1 ≤ t ^ (n.factorization t - 1) := Nat.one_le_pow _ _ hpt.pos
  have hSE4_lower : 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
      19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1) * S0 ≤ SE4 := by
    calc 13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
          19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1) * S0
        = t ^ (n.factorization t - 1) * (19 ^ (n.factorization 19 - 1) *
          (17 ^ (n.factorization 17 - 1) * (13 ^ (n.factorization 13 - 1) * S0))) := by ring
      _ ≤ t ^ (n.factorization t - 1) * (19 ^ (n.factorization 19 - 1) *
          (17 ^ (n.factorization 17 - 1) * SE1)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSE1_ge))
      _ ≤ t ^ (n.factorization t - 1) * (19 ^ (n.factorization 19 - 1) * SE2) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hSE2_ge)
      _ ≤ t ^ (n.factorization t - 1) * SE3 := Nat.mul_le_mul_left _ hSE3_ge
      _ ≤ SE4 := hSE4_ge
  have hSE4_big : 2230821 ≤ SE4 := hSE3_big.trans ((Nat.le_mul_of_pos_left _ htpow_pos).trans hSE4_ge)
  -- Step 5: lift through u^e and v^f
  have hu_nd_M4 : ¬ u ∣ M4 := by
    rw [hM4_eq]
    intro hd
    have hq_dvd_pow : ∀ {q k : ℕ}, q.Prime → q < u → ¬ u ∣ q ^ k := fun hqp hlt hdu => by
      have := (Nat.prime_dvd_prime_iff_eq hu_pr hqp).mp (hu_pr.dvd_of_dvd_pow hdu); omega
    rcases hu_pr.dvd_mul.mp hd with hd | hd
    · rcases hu_pr.dvd_mul.mp hd with hd | hd
      · rcases hu_pr.dvd_mul.mp hd with hd | hd
        · rcases hu_pr.dvd_mul.mp hd with hd | hd
          · exact hq_dvd_pow Nat.prime_three (by omega) (show u ∣ 3 ^ 3 from hd)
          · exact hq_dvd_pow hp13 (by omega) hd
        · exact hq_dvd_pow hp17 (by omega) hd
      · exact hq_dvd_pow hp19 (by omega) hd
    · exact hq_dvd_pow hpt htu hd
  obtain ⟨E5, hE5, hSE5, hcov5⟩ :=
    covered_mul_prime_pow hu_pr hu_nd_M4 heu (by decide : 1 ≤ 66) hE4 hSE4 hcov4 (by omega)
  have hv_nd_M5 : ¬ v ∣ M4 * u ^ n.factorization u := by
    intro hd
    rcases hv_pr.dvd_mul.mp hd with hd | hd
    · rw [hM4_eq] at hd
      have hq_dvd_pow : ∀ {q k : ℕ}, q.Prime → q < v → ¬ v ∣ q ^ k := fun hqp hlt hdv => by
        have := (Nat.prime_dvd_prime_iff_eq hv_pr hqp).mp (hv_pr.dvd_of_dvd_pow hdv); omega
      rcases hv_pr.dvd_mul.mp hd with hd | hd
      · rcases hv_pr.dvd_mul.mp hd with hd | hd
        · rcases hv_pr.dvd_mul.mp hd with hd | hd
          · rcases hv_pr.dvd_mul.mp hd with hd | hd
            · exact hq_dvd_pow Nat.prime_three (by omega) (show v ∣ 3 ^ 3 from hd)
            · exact hq_dvd_pow hp13 (by omega) hd
          · exact hq_dvd_pow hp17 (by omega) hd
        · exact hq_dvd_pow hp19 (by omega) hd
      · exact hq_dvd_pow hpt (by omega) hd
    · have := (Nat.prime_dvd_prime_iff_eq hv_pr hu_pr).mp (hv_pr.dvd_of_dvd_pow hd); omega
  have hsu_pos : 1 ≤ sigma 1 (u ^ n.factorization u) := by
    rw [← powSum_eq_sigma hu_pr]; cases n.factorization u <;> simp [powSum]
  have hSE5_big : 2230821 ≤ sigma 1 (u ^ n.factorization u) * SE4 :=
    hSE4_big.trans (Nat.le_mul_of_pos_left _ hsu_pos)
  obtain ⟨E6, hE6, hSE6, hcov6⟩ :=
    covered_mul_prime_pow hv_pr hv_nd_M5 hfv (by decide : 1 ≤ 66) hE5 hSE5 hcov5 (by omega)
  -- Show E6 ⊆ n.properDivisors
  have hM6_eq : M4 * u ^ n.factorization u * v ^ n.factorization v = 27 * ordCompl[3] n := by
    rw [hM4_eq, hord]; ring
  have h27u_dvd : 27 * ordCompl[3] n ∣ n := by
    conv_rhs => rw [← Nat.ordProj_mul_ordCompl_eq_self n 3]
    exact mul_dvd_mul_right (show 3 ^ 3 ∣ 3 ^ n.factorization 3 from pow_dvd_pow 3 h3k) _
  have hE6_pdiv : E6 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨h1, h2⟩ := hE6 d hd
    rw [hM6_eq] at h1 h2
    exact Nat.mem_properDivisors.mpr ⟨h1.trans h27u_dvd, lt_of_lt_of_le h2 (Nat.le_of_dvd hn_pos h27u_dvd)⟩
  -- Bound sigma 1 (ordCompl[3] n) + 66 ≤ sigma 1 (v^f) * (sigma 1 (u^e) * SE4)
  have hb13 : sigma 1 (13 ^ n.factorization 13) * 12 ≤ 169 * 13 ^ (n.factorization 13 - 1) := by
    have h := sigma_prime_pow_mul_pred_lt hp13 (n.factorization 13)
    have e13 : 13 ^ n.factorization 13 = 13 * 13 ^ (n.factorization 13 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel ha13]
    calc sigma 1 (13 ^ n.factorization 13) * 12 ≤ 13 ^ n.factorization 13 * 13 := h.le
      _ = 169 * 13 ^ (n.factorization 13 - 1) := by rw [e13]; ring
  have hb17 : sigma 1 (17 ^ n.factorization 17) * 16 ≤ 289 * 17 ^ (n.factorization 17 - 1) := by
    have h := sigma_prime_pow_mul_pred_lt hp17 (n.factorization 17)
    have e17 : 17 ^ n.factorization 17 = 17 * 17 ^ (n.factorization 17 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hb17]
    calc sigma 1 (17 ^ n.factorization 17) * 16 ≤ 17 ^ n.factorization 17 * 17 := h.le
      _ = 289 * 17 ^ (n.factorization 17 - 1) := by rw [e17]; ring
  have hb19 : sigma 1 (19 ^ n.factorization 19) * 18 ≤ 361 * 19 ^ (n.factorization 19 - 1) := by
    have h := sigma_prime_pow_mul_pred_lt hp19 (n.factorization 19)
    have e19 : 19 ^ n.factorization 19 = 19 * 19 ^ (n.factorization 19 - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hc19]
    calc sigma 1 (19 ^ n.factorization 19) * 18 ≤ 19 ^ n.factorization 19 * 19 := h.le
      _ = 361 * 19 ^ (n.factorization 19 - 1) := by rw [e19]; ring
  have hbt : sigma 1 (t ^ n.factorization t) * (t - 1) ≤ t * t * t ^ (n.factorization t - 1) := by
    have h := sigma_prime_pow_mul_pred_lt hpt (n.factorization t)
    have et : t ^ n.factorization t = t * t ^ (n.factorization t - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hdt]
    calc sigma 1 (t ^ n.factorization t) * (t - 1) ≤ t ^ n.factorization t * t := h.le
      _ = t * t * t ^ (n.factorization t - 1) := by rw [et]; ring
  have hprod4_le : sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
      sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) * 2 ≤ SE4 := by
    have hmul4 : (sigma 1 (13 ^ n.factorization 13) * 12) * (sigma 1 (17 ^ n.factorization 17) * 16) *
        (sigma 1 (19 ^ n.factorization 19) * 18) * (sigma 1 (t ^ n.factorization t) * (t - 1)) ≤
        (169 * 13 ^ (n.factorization 13 - 1)) * (289 * 17 ^ (n.factorization 17 - 1)) *
        (361 * 19 ^ (n.factorization 19 - 1)) * (t * t * t ^ (n.factorization t - 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hb13 hb17) hb19) hbt
    have hcoeff : 169 * 289 * 361 * (t * t) * 2 ≤ 12 * 16 * 18 * (t - 1) * S0 := by
      rcases ht_case with rfl | rfl <;> omega
    have hden_pos : 0 < 12 * 16 * 18 * (t - 1) := by omega
    apply Nat.le_of_mul_le_mul_left _ hden_pos
    calc 12 * 16 * 18 * (t - 1) *
          (sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
           sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) * 2)
        = (sigma 1 (13 ^ n.factorization 13) * 12) * (sigma 1 (17 ^ n.factorization 17) * 16) *
          (sigma 1 (19 ^ n.factorization 19) * 18) * (sigma 1 (t ^ n.factorization t) * (t - 1)) * 2 := by ring
      _ ≤ (169 * 13 ^ (n.factorization 13 - 1)) * (289 * 17 ^ (n.factorization 17 - 1)) *
          (361 * 19 ^ (n.factorization 19 - 1)) * (t * t * t ^ (n.factorization t - 1)) * 2 :=
          Nat.mul_le_mul_right 2 hmul4
      _ = 169 * 289 * 361 * (t * t) * 2 *
          (13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
           19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1)) := by ring
      _ ≤ 12 * 16 * 18 * (t - 1) * S0 *
          (13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
           19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1)) :=
          Nat.mul_le_mul_right _ hcoeff
      _ = 12 * 16 * 18 * (t - 1) *
          (13 ^ (n.factorization 13 - 1) * 17 ^ (n.factorization 17 - 1) *
           19 ^ (n.factorization 19 - 1) * t ^ (n.factorization t - 1) * S0) := by ring
      _ ≤ 12 * 16 * 18 * (t - 1) * SE4 := Nat.mul_le_mul_left _ hSE4_lower
  have hsv_pos : 1 ≤ sigma 1 (v ^ n.factorization v) := by
    rw [← powSum_eq_sigma hv_pr]; cases n.factorization v <;> simp [powSum]
  have hsu_ge : 30 ≤ sigma 1 (u ^ n.factorization u) := by
    have h1 : sigma 1 (u ^ 1) ≤ sigma 1 (u ^ n.factorization u) := by
      rw [sigma_one_apply_prime_pow hu_pr, sigma_one_apply_prime_pow hu_pr]
      exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
    rw [sigma_one_prime_pow_one hu_pr] at h1
    have : 29 ≤ u := by
      have hu24 : 24 ≤ u := by omega
      have hu_odd := hu_pr.odd_of_ne_two (by omega)
      obtain ⟨k, hk⟩ := hu_odd
      have : u ≠ 25 := fun h => (by decide : ¬ Nat.Prime 25) (h ▸ hu_pr)
      have : u ≠ 27 := fun h => (by decide : ¬ Nat.Prime 27) (h ▸ hu_pr)
      omega
    omega
  have hE_lt : sigma 1 n - 2 * n < sigma 1 (ordCompl[3] n) :=
    excess_lt_sigma_ordCompl3 hn0 (by omega) hprim
  have htop : sigma 1 (ordCompl[3] n) + 66 ≤
      sigma 1 (v ^ n.factorization v) * (sigma 1 (u ^ n.factorization u) * SE4) := by
    have h2 : 2 * sigma 1 (ordCompl[3] n) ≤
        sigma 1 (v ^ n.factorization v) * (sigma 1 (u ^ n.factorization u) * SE4) := by
      rw [hsig_ord]
      calc 2 * (sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
            sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) *
            sigma 1 (u ^ n.factorization u) * sigma 1 (v ^ n.factorization v))
          = sigma 1 (v ^ n.factorization v) * (sigma 1 (u ^ n.factorization u) *
            (sigma 1 (13 ^ n.factorization 13) * sigma 1 (17 ^ n.factorization 17) *
             sigma 1 (19 ^ n.factorization 19) * sigma 1 (t ^ n.factorization t) * 2)) := by ring
        _ ≤ sigma 1 (v ^ n.factorization v) * (sigma 1 (u ^ n.factorization u) * SE4) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hprod4_le)
    have h66 : 66 ≤ sigma 1 (ordCompl[3] n) := by omega
    omega
  obtain ⟨sub, hsub, hsub_sum⟩ := hcov6 (sigma 1 n - 2 * n) hE66 (by omega)
  exact pseudoperfect_of_excess_subset ha (hsub.trans hE6_pdiv) hsub_sum

lemma finish_tuple {n t u v : ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (h3k : 3 ≤ n.factorization 3)
    (hsort : n.primeFactors.sort = [3, 13, 17, 19, t, u, v])
    (ht_case : t = 23 ∨ t = 29)
    (hu_pr : u.Prime) (hv_pr : v.Prime)
    (h19t : 19 < t) (htu : t < u) (huv : u < v) (hv73 : v ≤ 73)
    (hchk : checkBox 24 (initSlots t u v) = true) : n.Pseudoperfect := by
  have hn0 : n ≠ 0 := ha.pos.ne'
  obtain ⟨hN_eq, hS_eq, _, _⟩ := prod_factorization_seven hn0 hsort
  have hmem_pf : ∀ p ∈ ([3, 13, 17, 19, t, u, v] : List ℕ), p ∈ n.primeFactors := fun p hp => by
    rwa [← Finset.mem_sort (s := n.primeFactors) (r := (· ≤ ·)), hsort]
  have hf_pos : ∀ p ∈ ([3, 13, 17, 19, t, u, v] : List ℕ), 1 ≤ n.factorization p := fun p hp =>
    (Nat.prime_of_mem_primeFactors (hmem_pf p hp)).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors (hmem_pf p hp))
  have hpt : t.Prime := by rcases ht_case with rfl | rfl <;> norm_num
  have hpw : (initSlots t u v).Pairwise (fun a b => a.1 < b.1) := by
    simp only [initSlots, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, false_implies, forall_const, List.Pairwise.nil, and_true]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega, by omega⟩,
      ⟨by omega, by omega, by omega⟩, ⟨by omega, by omega⟩, huv⟩
  have hpr : ∀ s ∈ initSlots t u v, s.1.Prime := by
    simp only [initSlots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Nat.prime_three, by norm_num, by norm_num, by norm_num, hpt, hu_pr, hv_pr⟩
  have hfits : BoxFits n.factorization (initSlots t u v) := by
    simp only [BoxFits, initSlots, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, Bool.false_eq_true, IsEmpty.forall_iff, and_true]
    exact ⟨h3k, hf_pos 13 (by simp), hf_pos 17 (by simp), hf_pos 19 (by simp),
      hf_pos t (by simp), hf_pos u (by simp), hf_pos v (by simp)⟩
  have hN' : ((initSlots t u v).map fun s => s.1 ^ n.factorization s.1).prod = n := by
    simpa [initSlots] using hN_eq
  have hS' : ((initSlots t u v).map fun s => sigma 1 (s.1 ^ n.factorization s.1)).prod =
      sigma 1 n := by
    simpa [initSlots] using hS_eq
  have hE66 : 66 ≤ sigma 1 n - 2 * n := checkBox_sound hn_lim ha hprim hchk hpw hpr hfits hN' hS'
  exact solve_covered_branch ha hprim h3k hsort ht_case hu_pr hv_pr h19t htu huv hv73 hE66

private def noDivFrom (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | d, fuel + 1 =>
    if d * d > n then true
    else if n % d == 0 then false
    else noDivFrom n (d + 1) fuel

private def isPrimeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivFrom n 2 n

private lemma noDivFrom_false {n d fuel : ℕ} (h : noDivFrom n d fuel = false) :
    ∃ k, d ≤ k ∧ k * k ≤ n ∧ n % k = 0 := by
  induction fuel generalizing d with
  | zero => simp [noDivFrom] at h
  | succ f ih =>
    unfold noDivFrom at h
    split_ifs at h with h1 h2
    · exact ⟨d, le_rfl, Nat.not_lt.mp h1, beq_iff_eq.mp h2⟩
    · obtain ⟨k, hdk, hks, hmod⟩ := ih h
      exact ⟨k, by omega, hks, hmod⟩

private lemma isPrimeB_of_prime {p : ℕ} (hp : p.Prime) : isPrimeB p = true := by
  by_contra hf
  have hfalse : isPrimeB p = false := Bool.eq_false_iff.mpr hf
  simp only [isPrimeB, Bool.and_eq_false_iff, decide_eq_false_iff_not] at hfalse
  rcases hfalse with h2 | hnd
  · exact h2 hp.two_le
  · obtain ⟨k, hk2, hks, hmod⟩ := noDivFrom_false hnd
    have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hmod
    rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
    · omega
    · nlinarith

lemma prime_in_filter {p a b : ℕ} {L : List ℕ}
    (hp : p.Prime) (ha : a < p) (hb : p < b)
    (hchk : ((List.range b).filter fun x => decide (a < x) && isPrimeB x) = L) :
    p ∈ L := by
  rw [← hchk, List.mem_filter]
  exact ⟨List.mem_range.mpr hb, by simp [ha, isPrimeB_of_prime hp]⟩

lemma odd_prime_ge_three {p : ℕ} (hp : p.Prime) (ho : Odd p) : 3 ≤ p := by
  have := hp.two_le; obtain ⟨k, hk⟩ := ho; omega

lemma odd_lt_add_two {a b : ℕ} (ha : Odd a) (hb : Odd b) (hlt : a < b) : a + 2 ≤ b := by
  obtain ⟨k, hk⟩ := ha; obtain ⟨l, hl⟩ := hb; omega

lemma head_eq_of_mem {x a : ℕ} {l : List ℕ}
    (hmem : x ∈ a :: l) (hle : x ≤ a) (hlt : ∀ y ∈ l, a < y) : a = x := by
  rcases List.mem_cons.mp hmem with rfl | hm
  · rfl
  · exact absurd (Nat.lt_of_le_of_lt hle (hlt x hm)) (Nat.lt_irrefl x)

end OMA.OddWeird7H4

open OMA.OddWeird7H4 in
theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H2_R1.H4 := by
  intro n hsize hodd ha hprim hcard h3k hn5 hn7 hn11 h13 h17 h19 h23_29
  have hn_pos : 0 < n := ha.pos
  have hn0 : n ≠ 0 := hn_pos.ne'
  have h3 : 3 ∣ n := (Nat.prime_three.pow_dvd_iff_le_factorization (k := 1) hn0).mpr
    (le_trans (by decide) h3k)
  have hlen : n.primeFactors.sort.length = 7 := by
    rw [Finset.length_sort]; exact hcard
  have h7 : ∃ p1 p2 p3 p4 t u v, n.primeFactors.sort = [p1, p2, p3, p4, t, u, v] := by
    rcases h : n.primeFactors.sort with
      _ | ⟨p1, _ | ⟨p2, _ | ⟨p3, _ | ⟨p4, _ | ⟨t, _ | ⟨u, _ | ⟨v, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
      simp [h] at hlen
    exact ⟨p1, p2, p3, p4, t, u, v, h⟩
  obtain ⟨p1, p2, p3, p4, t, u, v, hsort_raw⟩ := h7
  have hpw := List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort n.primeFactors)
  rw [hsort_raw] at hpw
  have hmem_info : ∀ p ∈ ([p1, p2, p3, p4, t, u, v] : List ℕ), p.Prime ∧ p ∣ n ∧ Odd p := by
    intro p hp
    have hpf : p ∈ n.primeFactors := by
      rwa [← Finset.mem_sort (s := n.primeFactors) (r := (· ≤ ·)), hsort_raw]
    have hd := Nat.dvd_of_mem_primeFactors hpf
    exact ⟨Nat.prime_of_mem_primeFactors hpf, hd, hodd.of_dvd_nat hd⟩
  have in_sort : ∀ {q : ℕ}, q.Prime → q ∣ n → q ∈ ([p1, p2, p3, p4, t, u, v] : List ℕ) := by
    intro q hqp hqd
    have hpf : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqd, hn0⟩
    rwa [← hsort_raw, Finset.mem_sort]
  obtain ⟨hp1_lt, hpw1⟩ := List.pairwise_cons.mp hpw
  obtain ⟨hp2_lt, hpw2⟩ := List.pairwise_cons.mp hpw1
  obtain ⟨hp3_lt, hpw3⟩ := List.pairwise_cons.mp hpw2
  obtain ⟨hp4_lt, hpw4⟩ := List.pairwise_cons.mp hpw3
  obtain ⟨ht_lt, hpw5⟩ := List.pairwise_cons.mp hpw4
  obtain ⟨hu_lt, _⟩ := List.pairwise_cons.mp hpw5
  have h12 : p1 < p2 := hp1_lt p2 (by simp)
  have h23 : p2 < p3 := hp2_lt p3 (by simp)
  have h34 : p3 < p4 := hp3_lt p4 (by simp)
  have h4t : p4 < t := hp4_lt t (by simp)
  have htu : t < u := ht_lt u (by simp)
  have huv : u < v := hu_lt v (by simp)
  have hp1 := hmem_info p1 (by simp)
  have hp2 := hmem_info p2 (by simp)
  have hp3 := hmem_info p3 (by simp)
  have hp4 := hmem_info p4 (by simp)
  have hpt := hmem_info t (by simp)
  have hpu := hmem_info u (by simp)
  have hpv := hmem_info v (by simp)
  -- Identify p1 = 3, p2 = 13, p3 = 17, p4 = 19
  have hp1_eq : p1 = 3 :=
    head_eq_of_mem (in_sort Nat.prime_three h3) (odd_prime_ge_three hp1.1 hp1.2.2) hp1_lt
  subst p1
  have hp2_ge13 : 13 ≤ p2 := by
    by_contra! hlt
    have hm := prime_in_filter (L := [5, 7, 11]) hp2.1 h12 hlt (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · exact hn5 hp2.2.1
    · exact hn7 hp2.2.1
    · exact hn11 hp2.2.1
  have hp2_eq : p2 = 13 := by
    have h13m := (List.mem_cons.mp (in_sort (by norm_num : Nat.Prime 13) h13)).resolve_left (by decide)
    exact head_eq_of_mem h13m hp2_ge13 hp2_lt
  subst p2
  have hp3_ge17 : 17 ≤ p3 := by
    by_contra! hlt
    exact List.not_mem_nil (prime_in_filter (L := []) hp3.1 h23 hlt (by decide))
  have hp3_eq : p3 = 17 := by
    have h17m := in_sort (by norm_num : Nat.Prime 17) h17
    have h17m := (List.mem_cons.mp h17m).resolve_left (by decide)
    have h17m := (List.mem_cons.mp h17m).resolve_left (by decide)
    exact head_eq_of_mem h17m hp3_ge17 hp3_lt
  subst p3
  have hp4_ge19 : 19 ≤ p4 := by
    by_contra! hlt
    exact List.not_mem_nil (prime_in_filter (L := []) hp4.1 h34 hlt (by decide))
  have hp4_eq : p4 = 19 := by
    have h19m := in_sort (by norm_num : Nat.Prime 19) h19
    have h19m := (List.mem_cons.mp h19m).resolve_left (by decide)
    have h19m := (List.mem_cons.mp h19m).resolve_left (by decide)
    have h19m := (List.mem_cons.mp h19m).resolve_left (by decide)
    exact head_eq_of_mem h19m hp4_ge19 hp4_lt
  subst p4
  -- Identify t = 23 or t = 29
  have ht_ge23 : 23 ≤ t := by
    by_contra! hlt
    exact List.not_mem_nil (prime_in_filter (L := []) hpt.1 h4t hlt (by decide))
  have ht_case : t = 23 ∨ t = 29 := by
    rcases h23_29 with h23' | h29'
    · left
      have h23m := in_sort (by norm_num : Nat.Prime 23) h23'
      have h23m := (List.mem_cons.mp h23m).resolve_left (by decide)
      have h23m := (List.mem_cons.mp h23m).resolve_left (by decide)
      have h23m := (List.mem_cons.mp h23m).resolve_left (by decide)
      have h23m := (List.mem_cons.mp h23m).resolve_left (by decide)
      exact head_eq_of_mem h23m ht_ge23 ht_lt
    · by_cases ht23 : t = 23
      · exact Or.inl ht23
      · right
        have ht_ge29 : 29 ≤ t := by
          by_contra! hlt
          exact List.not_mem_nil (prime_in_filter (L := []) hpt.1
            (Nat.lt_of_le_of_ne ht_ge23 (Ne.symm ht23)) hlt (by decide))
        have h29m := in_sort (by norm_num : Nat.Prime 29) h29'
        have h29m := (List.mem_cons.mp h29m).resolve_left (by decide)
        have h29m := (List.mem_cons.mp h29m).resolve_left (by decide)
        have h29m := (List.mem_cons.mp h29m).resolve_left (by decide)
        have h29m := (List.mem_cons.mp h29m).resolve_left (by decide)
        exact head_eq_of_mem h29m ht_ge29 ht_lt
  -- Abundancy ceiling inequality in pure Nat
  have hceil : 2 * 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1) <
      3 * 13 * 17 * 19 * t * u * v := by
    have hn2 : 2 ≤ n := le_trans (by decide) (Nat.le_of_dvd hn_pos h3)
    have hlt := sigma_mul_prod_pred_lt n hn2
    have hab : 2 * n < ArithmeticFunction.sigma 1 n := by
      rw [ArithmeticFunction.sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    have hnd : ([3, 13, 17, 19, t, u, v] : List ℕ).Nodup := by
      rw [← hsort_raw]; exact Finset.sort_nodup n.primeFactors (· ≤ ·)
    have hto : ([3, 13, 17, 19, t, u, v] : List ℕ).toFinset = n.primeFactors := by
      ext p
      rw [List.mem_toFinset, ← hsort_raw, Finset.mem_sort]
    have hprod_eq : ∀ g : ℕ → ℕ, ∏ p ∈ n.primeFactors, g p =
        (([3, 13, 17, 19, t, u, v] : List ℕ).map g).prod := fun g => by
      rw [← hto, List.prod_toFinset _ hnd]
    have h1 : ∏ p ∈ n.primeFactors, (p - 1) = 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1) := by
      rw [hprod_eq]; simp; ring
    have h2 : ∏ p ∈ n.primeFactors, p = 3 * 13 * 17 * 19 * t * u * v := by
      rw [hprod_eq]; simp; ring
    rw [h1, h2] at hlt
    have hpred_pos : 0 < 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1) := by
      have ht1 : 0 < t - 1 := Nat.sub_pos_of_lt hpt.1.one_lt
      have hu1 : 0 < u - 1 := Nat.sub_pos_of_lt hpu.1.one_lt
      have hv1 : 0 < v - 1 := Nat.sub_pos_of_lt hpv.1.one_lt
      positivity
    have h2n : 2 * n * (2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1)) <
        n * (3 * 13 * 17 * 19 * t * u * v) :=
      lt_trans (Nat.mul_lt_mul_of_pos_right hab hpred_pos) hlt
    have h2n' : n * (2 * 2 * 12 * 16 * 18 * (t - 1) * (u - 1) * (v - 1)) <
        n * (3 * 13 * 17 * 19 * t * u * v) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm] using h2n
    exact Nat.lt_of_mul_lt_mul_left h2n'
  -- Split into the 22 explicit tuples!
  rcases ht_case with rfl | rfl
  · -- Case t = 23
    have hu_lt41 : u < 41 := by
      by_contra! hge
      have hv_ge43 : 43 ≤ v := le_trans (Nat.add_le_add_right hge 2) (odd_lt_add_two hpu.2.2 hpv.2.2 huv)
      exact ceiling_contra (by decide) (by decide) (by decide) hpu.1.two_le hpv.1.two_le hge hv_ge43 (by decide) hceil
    have hu_cases : u ∈ ([29, 31, 37] : List ℕ) :=
      prime_in_filter hpu.1 htu hu_lt41 (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu_cases
    rcases hu_cases with rfl | rfl | rfl
    · -- t = 23, u = 29
      have hv_lt79 : v < 79 := by
        by_contra! hge
        exact ceiling_contra (by decide) (by decide) (by decide) (by decide) hpv.1.two_le le_rfl hge (by decide) hceil
      have hv_cases : v ∈ ([31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73] : List ℕ) :=
        prime_in_filter hpv.1 huv hv_lt79 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cases
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_1
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_2
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_3
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_4
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_5
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_6
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_7
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_8
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_9
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_10
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_11
    · -- t = 23, u = 31
      have hv_lt67 : v < 67 := by
        by_contra! hge
        exact ceiling_contra (by decide) (by decide) (by decide) (by decide) hpv.1.two_le le_rfl hge (by decide) hceil
      have hv_cases : v ∈ ([37, 41, 43, 47, 53, 59, 61] : List ℕ) :=
        prime_in_filter hpv.1 huv hv_lt67 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cases
      rcases hv_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_12
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_13
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_14
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_15
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_16
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_17
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_18
    · -- t = 23, u = 37
      have hv_lt53 : v < 53 := by
        by_contra! hge
        exact ceiling_contra (by decide) (by decide) (by decide) (by decide) hpv.1.two_le le_rfl hge (by decide) hceil
      have hv_cases : v ∈ ([41, 43, 47] : List ℕ) :=
        prime_in_filter hpv.1 huv hv_lt53 (by decide)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv_cases
      rcases hv_cases with rfl | rfl | rfl
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_19
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_20
      · exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inl rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_21
  · -- Case t = 29
    have hu_lt37 : u < 37 := by
      by_contra! hge
      have hv_ge39 : 39 ≤ v := le_trans (Nat.add_le_add_right hge 2) (odd_lt_add_two hpu.2.2 hpv.2.2 huv)
      exact ceiling_contra (by decide) (by decide) (by decide) hpu.1.two_le hpv.1.two_le hge hv_ge39 (by decide) hceil
    have hu_eq : u = 31 := by
      have hm := prime_in_filter (L := [31]) hpu.1 htu hu_lt37 (by decide)
      simpa using hm
    subst u
    have hv_lt41 : v < 41 := by
      by_contra! hge
      exact ceiling_contra (by decide) (by decide) (by decide) (by decide) hpv.1.two_le le_rfl hge (by decide) hceil
    have hv_eq : v = 37 := by
      have hm := prime_in_filter (L := [37]) hpv.1 huv hv_lt41 (by decide)
      simpa using hm
    subst v
    exact finish_tuple hsize ha hprim h3k hsort_raw (Or.inr rfl) hpu.1 hpv.1 (by decide) (by decide) (by decide) (by decide) ok_box_22
