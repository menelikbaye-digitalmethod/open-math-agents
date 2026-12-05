import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace OddWeird13V5Le1

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/-! ### Section 1: Basic divisor-sum and subset-sum helpers -/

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
    have := hp.two_le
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
    have hp' := Nat.prime_of_mem_primeFactors hp
    have h1 := sigma_prime_pow_mul_pred_add_one hp' (m.factorization p)
    rw [pow_succ] at h1
    omega
  · exact hne

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
  omega


lemma excess_lt_sigma_ordCompl {n p : ℕ} (hn0 : n ≠ 0) (hp : p.Prime)
    (hk : 1 ≤ n.factorization p)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[p] n) := by
  set k := n.factorization p
  set u := ordCompl[p] n
  have hn_eq : n = p ^ k * u := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime (p ^ k) u := (Nat.coprime_ordCompl hp hn0).pow_left k
  have hcop1 : Nat.Coprime (p ^ (k - 1)) u := (Nat.coprime_ordCompl hp hn0).pow_left (k - 1)
  set m := p ^ (k - 1) * u
  have hm_mul : p * m = n := by
    rw [hn_eq]
    have : p * p ^ (k - 1) = p ^ k := by rw [← pow_succ', Nat.sub_add_cancel hk]
    calc p * (p ^ (k - 1) * u) = (p * p ^ (k - 1)) * u := by ring
      _ = p ^ k * u := by rw [this]
  have hm_lt : m < n := by
    have hm_pos : 0 < m := Nat.mul_pos (pow_pos hp.pos _) (Nat.pos_of_ne_zero hu0)
    have hp2 := hp.two_le
    nlinarith
  have hm_mem : m ∈ n.properDivisors := Nat.mem_properDivisors.mpr ⟨⟨p, by linarith⟩, hm_lt⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_mem
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig_n : sigma 1 n = sigma 1 (p ^ k) * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hsig_m : sigma 1 m = sigma 1 (p ^ (k - 1)) * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1]
  have hsig_pk : sigma 1 (p ^ k) = sigma 1 (p ^ (k - 1)) * p + 1 := by
    have := sigma_prime_pow_succ hp (k - 1)
    rwa [Nat.sub_add_cancel hk] at this
  have hsig_rel : sigma 1 n = p * sigma 1 m + sigma 1 u := by
    rw [hsig_n, hsig_pk, hsig_m]; ring
  have h2n : 2 * n = p * (2 * m) := by linarith
  have hp2 := hp.two_le
  have hlt : sigma 1 n < 2 * n + sigma 1 u := by nlinarith
  have hsu_pos : 1 ≤ sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) (Nat.one_mem_divisors.mpr hu0)
  omega

/-! ### Section 2: Covered intervals, multiplicative lifting, and 95 base quadruples -/

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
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
  have hsum_img : ∀ t : Finset ℕ, ∑ d ∈ t.image (p * ·), d = p * ∑ d ∈ t, d := by
    intro t
    rw [Finset.sum_image (fun a _ b _ h => hmul_inj h), Finset.mul_sum]
  intro x hxlo hxhi
  by_cases h1 : x ≤ S - C
  · obtain ⟨t, ht, hts⟩ := hcovD x hxlo h1
    exact ⟨t, ht.trans Finset.subset_union_left, hts⟩
  by_cases h2 : p * T + C ≤ x
  · have hlo' : C ≤ x - p * T := by omega
    have hhi' : x - p * T ≤ S - C := by omega
    obtain ⟨t, ht, hts⟩ := hcovD (x - p * T) hlo' hhi'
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
    have hpy_le : p * y ≤ x - C := by
      have hy2 : y ≤ (x - C) / p := min_le_right _ _
      calc p * y ≤ p * ((x - C) / p) := Nat.mul_le_mul_left p hy2
        _ ≤ x - C := Nat.mul_div_le (x - C) p
    set z := x - p * y
    have hz_lo : C ≤ z := by omega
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
        rw [hy_eq]
        omega
      · have hy_eq : y = T - C := min_eq_left (by omega)
        change x - p * y ≤ S - C
        rw [hy_eq]
        omega
    obtain ⟨t1, ht1, hts1⟩ := hcovD z hz_lo hz_hi
    obtain ⟨t2, ht2, hts2⟩ := hcovE y hy_lo hy_hi
    have hdisj' : Disjoint t1 (t2.image (p * ·)) :=
      Disjoint.mono ht1 (Finset.image_subset_image ht2) hdisj
    refine ⟨t1 ∪ t2.image (p * ·),
      Finset.union_subset_union ht1 (Finset.image_subset_image ht2), ?_⟩
    rw [Finset.sum_union hdisj', hts1, hsum_img, hts2]
    omega

lemma covered_mul_prime_pow {D : Finset ℕ} {m p e C S : ℕ}
    (hp : p.Prime) (hpm : ¬ p ∣ m) (he : 1 ≤ e) (hC : 1 ≤ C)
    (hD_dvd : ∀ d ∈ D, d ∣ m) (hD_lt : ∀ d ∈ D, d < m)
    (hS : ∑ d ∈ D, d = S)
    (hcov : Covered D C (S - C))
    (hstep : (p + 2) * C ≤ S + 1) :
    ∃ D' : Finset ℕ,
      (∀ d ∈ D', d ∣ m * p ^ e ∧ d < m * p ^ e) ∧
      ∑ d ∈ D', d = sigma 1 (p ^ e) * S ∧
      Covered D' C (sigma 1 (p ^ e) * S - C) := by
  have hp2 : 2 ≤ p := hp.two_le
  have hS_ge : 2 * C ≤ S := by nlinarith
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, (Nat.sub_add_cancel he).symm⟩
  clear he
  induction k with
  | zero =>
    have hdisj : Disjoint D (D.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsum : ∑ d ∈ D ∪ D.image (p * ·), d = sigma 1 (p ^ 1) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS,
        sigma_one_prime_pow_one hp]
      ring
    refine ⟨D ∪ D.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ 1 := Nat.le_mul_of_pos_right m (pow_pos hp.pos 1)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        refine ⟨by rw [pow_one, mul_comm p d]; exact mul_dvd_mul (hD_dvd d hd) dvd_rfl, ?_⟩
        rw [pow_one, mul_comm p d]
        exact Nat.mul_lt_mul_of_pos_right (hD_lt d hd) hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hS hcov hcov hstep hS_ge
      have heq : S + p * S = sigma 1 (p ^ 1) * S := by
        rw [sigma_one_prime_pow_one hp]; ring
      rwa [heq] at hc
  | succ k ih =>
    obtain ⟨E, hE_prop, hE_sum, hE_cov⟩ := ih
    have hdisj : Disjoint D (E.image (p * ·)) := by
      rw [Finset.disjoint_left]
      intro x hx hxi
      obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hxi
      exact hpm ((dvd_mul_right p d).trans (hD_dvd (p * d) hx))
    have hsig_rec : sigma 1 (p ^ (k + 1 + 1)) = 1 + p * sigma 1 (p ^ (k + 1)) := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.mul_sum, add_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [pow_succ']
    have hsum : ∑ d ∈ D ∪ E.image (p * ·), d = sigma 1 (p ^ (k + 1 + 1)) * S := by
      rw [Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ h =>
        Nat.eq_of_mul_eq_mul_left hp.pos h), ← Finset.mul_sum, hS, hE_sum, hsig_rec]
      ring
    have hT_ge : 2 * C ≤ sigma 1 (p ^ (k + 1)) * S := by
      have hsig_pos : 1 ≤ sigma 1 (p ^ (k + 1)) := by
        rw [sigma_one_apply_prime_pow hp]
        have h0 : p ^ 0 ≤ ∑ i ∈ Finset.range (k + 1 + 1), p ^ i :=
          Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
            (Finset.mem_range.mpr (by omega))
        simpa using h0
      nlinarith
    refine ⟨D ∪ E.image (p * ·), ?_, hsum, ?_⟩
    · intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · refine ⟨dvd_mul_of_dvd_left (hD_dvd x hx) _, ?_⟩
        calc x < m := hD_lt x hx
          _ ≤ m * p ^ (k + 1 + 1) := Nat.le_mul_of_pos_right m (pow_pos hp.pos _)
      · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
        obtain ⟨hd1, hd2⟩ := hE_prop d hd
        refine ⟨?_, ?_⟩
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact mul_dvd_mul hd1 dvd_rfl
        · rw [pow_succ, ← mul_assoc, mul_comm p d]
          exact Nat.mul_lt_mul_of_pos_right hd2 hp.pos
    · have hc := covered_mul_add hp2 hC hdisj hS hE_sum hcov hE_cov hstep hT_ge
      have heq : S + p * (sigma 1 (p ^ (k + 1)) * S) = sigma 1 (p ^ (k + 1 + 1)) * S := by
        rw [hsig_rec]; ring
      rwa [heq] at hc

lemma sigma_prime_pow_ge_succ {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p + 1 ≤ sigma 1 (p ^ e) := by
  have h1 : sigma 1 (p ^ 1) ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [sigma_one_prime_pow_one hp] at h1
  exact h1

lemma covered_mul_list {f : ℕ → ℕ} {C : ℕ} (hC : 1 ≤ C) :
    ∀ {rem : List ℕ} {m S : ℕ} {D : Finset ℕ},
      rem.Pairwise (· < ·) →
      (∀ r ∈ rem, r.Prime ∧ 1 ≤ f r) →
      (∀ r ∈ rem, ¬ r ∣ m) →
      (∀ d ∈ D, d ∣ m ∧ d < m) →
      ∑ d ∈ D, d = S →
      Covered D C (S - C) →
      (∀ r ∈ rem, (r + 2) * C ≤ S + 1) →
      ∃ D' : Finset ℕ,
        (∀ d ∈ D', d ∣ m * (rem.map (fun r => r ^ f r)).prod ∧
          d < m * (rem.map (fun r => r ^ f r)).prod) ∧
        ∑ d ∈ D', d = (rem.map (fun r => sigma 1 (r ^ f r))).prod * S ∧
        Covered D' C ((rem.map (fun r => sigma 1 (r ^ f r))).prod * S - C)
  | [], m, S, D, _, _, _, hD, hS, hcov, _ => by
    exact ⟨D, by simpa using hD, by simpa using hS, by simpa using hcov⟩
  | r :: rs, m, S, D, hpw, hpr, hnd, hD, hS, hcov, hstep => by
    obtain ⟨hr_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hrp, hrf⟩ := hpr r (by simp)
    obtain ⟨D1, hD1, hS1, hcov1⟩ := covered_mul_prime_pow hrp (hnd r (by simp)) hrf hC
      (fun d hd => (hD d hd).1) (fun d hd => (hD d hd).2) hS hcov (hstep r (by simp))
    have hnd1 : ∀ x ∈ rs, ¬ x ∣ m * r ^ f r := by
      intro x hx hdiv
      have hxp := (hpr x (by simp [hx])).1
      rcases hxp.dvd_mul.mp hdiv with h1 | h2
      · exact hnd x (by simp [hx]) h1
      · have hxr := (Nat.prime_dvd_prime_iff_eq hxp hrp).mp (hxp.dvd_of_dvd_pow h2)
        have := hr_lt x hx
        omega
    have hsig_ge1 : 1 ≤ sigma 1 (r ^ f r) := by
      have := sigma_prime_pow_ge_succ hrp hrf; omega
    have hstep1 : ∀ x ∈ rs, (x + 2) * C ≤ sigma 1 (r ^ f r) * S + 1 := by
      intro x hx
      have h1 := hstep x (by simp [hx])
      have h2 : S ≤ sigma 1 (r ^ f r) * S := Nat.le_mul_of_pos_left S hsig_ge1
      omega
    obtain ⟨D2, hD2, hS2, hcov2⟩ := covered_mul_list hC hpw'
      (fun x hx => hpr x (by simp [hx])) hnd1 hD1 hS1 hcov1 hstep1
    refine ⟨D2, ?_, ?_, ?_⟩
    · intro d hd
      obtain ⟨h1, h2⟩ := hD2 d hd
      simp only [List.map_cons, List.prod_cons, ← mul_assoc]
      exact ⟨h1, h2⟩
    · simp only [List.map_cons, List.prod_cons]
      rw [hS2]; ring
    · simp only [List.map_cons, List.prod_cons]
      have heq : (rs.map (fun r => sigma 1 (r ^ f r))).prod * (sigma 1 (r ^ f r) * S) =
          sigma 1 (r ^ f r) * (rs.map (fun r => sigma 1 (r ^ f r))).prod * S := by ring
      rwa [heq] at hcov2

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
    have hcov1 : Covered (insert d D) C (S - C + d) :=
      subsetSumIntervalInsert hdD hcov (by omega)
    have hcov1' : Covered (insert d D) C (S + d - C) := by
      rw [show S + d - C = S - C + d by omega]
      exact hcov1
    have hdisj' : ∀ x ∈ rest, x ∉ insert d D := by
      intro x hx hmem
      rcases Finset.mem_insert.mp hmem with rfl | hD
      · exact hnot hx
      · exact hdisj x (by simp [hx]) hD
    have hrec := checkGreedy_sound hchk.2 hnd' hdisj' (by omega) hcov1'
    have hunion : insert d D ∪ rest.toFinset = D ∪ (d :: rest).toFinset := by
      ext x; simp [List.toFinset_cons]
    rw [hunion] at hrec
    simpa [List.sum_cons, add_assoc] using hrec

def insNat (x : ℕ) : List ℕ → List ℕ
  | [] => [x]
  | a :: as => if x ≤ a then x :: a :: as else a :: insNat x as

def insSort : List ℕ → List ℕ
  | [] => []
  | a :: as => insNat a (insSort as)


def quadProperDivs (q2 q3 q4 : ℕ) : List ℕ :=
  let all := [1, 5].flatMap (fun a =>
    [1, 7].flatMap (fun b =>
      [1, q2].flatMap (fun c =>
        [1, q3].flatMap (fun d =>
          [1, q4].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· < 35 * q2 * q3 * q4))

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


def checkQuadBase (q2 q3 q4 prefLen C : ℕ) : Bool :=
  let m := 35 * q2 * q3 * q4
  let ds := quadProperDivs q2 q3 q4
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let S_pref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == 48 * (q2 + 1) * (q3 + 1) * (q4 + 1) - m) &&
  decide (60067 ≤ ds.sum ∧ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) + 274 ≤ ds.sum) &&
  decide (1 ≤ C ∧ 2 * C ≤ S_pref ∧ C ≤ 274) &&
  checkBitsRange bits C (S_pref - C) &&
  checkGreedy C S_pref rest

lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']


lemma checkQuadBase_sound {q2 q3 q4 prefLen C : ℕ}
    (hchk : checkQuadBase q2 q3 q4 prefLen C = true) :
    let m := 35 * q2 * q3 * q4
    let S := 48 * (q2 + 1) * (q3 + 1) * (q4 + 1) - m
    1 ≤ C ∧ C ≤ 274 ∧ 60067 ≤ S ∧ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) + 274 ≤ S ∧
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = S ∧
      Covered D C (S - C) := by
  simp only [checkQuadBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum⟩, hSlo, hS8⟩, hC1, hC2, hC3⟩, hbits⟩, hgreedy⟩ := hchk
  set m := 35 * q2 * q3 * q4
  set ds := quadProperDivs q2 q3 q4
  set pref := ds.take prefLen
  set rest := ds.drop prefLen
  have hnd : ds.Nodup := strictlyInc_nodup hinc
  have hsplit : pref ++ rest = ds := List.take_append_drop prefLen ds
  have hnd_app : (pref ++ rest).Nodup := hsplit ▸ hnd
  have hnd_pref : pref.Nodup := (List.nodup_append.mp hnd_app).1
  have hnd_rest : rest.Nodup := (List.nodup_append.mp hnd_app).2.1
  have hdisj : ∀ d ∈ rest, d ∉ pref.toFinset := by
    intro d hd hm
    exact (List.nodup_append.mp hnd_app).2.2 d (List.mem_toFinset.mp hm) d hd rfl
  have hcov_pref : Covered pref.toFinset C (pref.sum - C) := by
    intro x hx1 hx2
    exact subsetSum_of_testBit hnd_pref (testBit_of_checkBitsRange hbits hx1 hx2)
  have hcov_all := checkGreedy_sound hgreedy hnd_rest hdisj (by omega) hcov_pref
  have hunion : pref.toFinset ∪ rest.toFinset = ds.toFinset := by
    rw [← List.toFinset_append, hsplit]
  have hsum_split : pref.sum + rest.sum = ds.sum := by
    rw [← List.sum_append, hsplit]
  rw [hunion, hsum_split, hsum] at hcov_all
  refine ⟨hC1, hC3, hsum ▸ hSlo, hsum ▸ hS8, ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have hdm := List.mem_toFinset.mp hd
    obtain ⟨h1, h2⟩ := hdvd d hdm
    exact ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  · rw [list_sum_eq_toFinset_sum hnd, hsum]

def baseQuads : List (ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11, 13, 17, 10, 51), (11, 13, 19, 10, 58), (11, 13, 23, 10, 58), (11, 13, 29, 10, 58),
  (11, 13, 31, 10, 35), (11, 13, 37, 10, 40), (11, 13, 41, 10, 51), (11, 13, 43, 10, 46),
  (11, 17, 19, 10, 51), (11, 17, 23, 10, 51), (11, 17, 29, 11, 117), (11, 17, 31, 10, 82),
  (11, 17, 37, 10, 88), (11, 17, 41, 11, 123), (11, 17, 43, 10, 88), (11, 19, 23, 10, 100),
  (11, 19, 29, 11, 106), (11, 19, 31, 10, 77), (11, 19, 37, 11, 77), (11, 19, 41, 10, 106),
  (11, 19, 43, 10, 77), (11, 23, 29, 10, 51), (11, 23, 31, 10, 81), (11, 23, 37, 10, 88),
  (11, 23, 41, 10, 51), (11, 23, 43, 10, 93), (11, 29, 31, 10, 58), (11, 29, 37, 11, 172),
  (11, 29, 41, 10, 51), (11, 29, 43, 10, 58), (11, 31, 37, 11, 190), (11, 31, 41, 12, 189),
  (11, 31, 43, 11, 201), (13, 17, 19, 10, 82), (13, 17, 23, 10, 75), (13, 17, 29, 10, 81),
  (13, 17, 31, 10, 82), (13, 17, 37, 10, 82), (13, 17, 41, 10, 81), (13, 17, 43, 10, 77),
  (13, 19, 23, 10, 88), (13, 19, 29, 10, 94), (13, 19, 31, 10, 95), (13, 19, 37, 10, 95),
  (13, 19, 41, 10, 94), (13, 19, 43, 10, 95), (13, 23, 29, 11, 82), (13, 23, 31, 10, 83),
  (13, 23, 37, 11, 88), (13, 23, 41, 10, 88), (13, 23, 43, 10, 83), (13, 29, 31, 10, 125),
  (13, 29, 37, 11, 125), (13, 29, 41, 12, 123), (13, 29, 43, 11, 125), (13, 31, 37, 10, 96),
  (13, 31, 41, 10, 76), (13, 31, 43, 11, 125), (17, 19, 23, 10, 75), (17, 19, 29, 11, 124),
  (17, 19, 31, 11, 107), (17, 19, 37, 10, 107), (17, 19, 41, 10, 124), (17, 19, 43, 11, 124),
  (17, 23, 29, 10, 136), (17, 23, 31, 11, 136), (17, 23, 37, 10, 112), (17, 23, 41, 12, 194),
  (17, 23, 43, 10, 118), (17, 29, 31, 11, 148), (17, 29, 37, 10, 118), (17, 29, 41, 11, 165),
  (17, 29, 43, 11, 148), (17, 31, 37, 12, 119), (17, 31, 41, 12, 189), (17, 31, 43, 12, 232),
  (19, 23, 29, 12, 118), (19, 23, 31, 12, 149), (19, 23, 37, 11, 149), (19, 23, 41, 11, 213),
  (19, 23, 43, 12, 215), (19, 29, 31, 12, 250), (19, 29, 37, 11, 148), (19, 29, 41, 12, 148),
  (19, 29, 43, 12, 262), (19, 31, 37, 11, 239), (19, 31, 41, 12, 148), (19, 31, 43, 12, 149),
  (23, 29, 31, 13, 172), (23, 29, 37, 12, 237), (23, 29, 41, 12, 201), (23, 29, 43, 12, 243),
  (23, 31, 37, 14, 274), (23, 31, 41, 11, 173), (23, 31, 43, 12, 208)
]

theorem all_baseQuads_ok :
    baseQuads.all (fun (q2, q3, q4, k, C) => checkQuadBase q2 q3 q4 k C) = true := by
  decide

def hasBaseQuad (q2 q3 q4 : ℕ) : Bool :=
  baseQuads.any (fun (a, b, c, _, _) => a == q2 && b == q3 && c == q4)

theorem all_valid_quads_in_baseQuads :
    ([11, 13, 17, 19, 23] : List ℕ).all (fun q2 =>
      ([11, 13, 17, 19, 23, 29, 31] : List ℕ).all (fun q3 =>
        ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ).all (fun q4 =>
          !(decide (q2 < q3) && decide (q3 < q4)) || hasBaseQuad q2 q3 q4))) = true := by
  decide

lemma baseQuad_exists {q2 q3 q4 : ℕ}
    (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h11 : 11 ≤ q2) (h23 : q2 ≤ 23) (h23' : q2 < q3) (h31 : q3 ≤ 31)
    (h34 : q3 < q4) (h43 : q4 ≤ 43) :
    ∃ k C, (q2, q3, q4, k, C) ∈ baseQuads := by
  have h11_3 : 11 ≤ q3 := by omega
  have h11_4 : 11 ≤ q4 := by omega
  have hmem23 : q2 ∈ ([11, 13, 17, 19, 23] : List ℕ) := by
    interval_cases q2 <;> first | (exfalso; revert hq2; decide) | decide
  have hmem31 : q3 ∈ ([11, 13, 17, 19, 23, 29, 31] : List ℕ) := by
    interval_cases q3 <;> first | (exfalso; revert hq3; decide) | decide
  have hmem43 : q4 ∈ ([11, 13, 17, 19, 23, 29, 31, 37, 41, 43] : List ℕ) := by
    interval_cases q4 <;> first | (exfalso; revert hq4; decide) | decide
  have h1 := List.all_eq_true.mp all_valid_quads_in_baseQuads q2 hmem23
  have h2 := List.all_eq_true.mp h1 q3 hmem31
  have h3 := List.all_eq_true.mp h2 q4 hmem43
  simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, not_lt] at h3
  have hhas : hasBaseQuad q2 q3 q4 = true := by
    rcases h3 with (h | h) | h
    · omega
    · omega
    · exact h
  obtain ⟨⟨a, b, c, k, C⟩, hmem, hcond⟩ := List.any_eq_true.mp hhas
  simp only [Bool.and_eq_true, beq_iff_eq] at hcond
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hcond
  exact ⟨k, C, hmem⟩

/-! ### Section 3: smallPrimes, SuffixComplete, dfs5, and checkSmallE -/

def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449]

def hasNoOddDiv (p d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d > p then true
    else if p % d == 0 then false
    else hasNoOddDiv p (d + 2) fuel

def isOddPrimeB (p : ℕ) : Bool :=
  decide (3 ≤ p) && (p % 2 == 1) && hasNoOddDiv p 3 15

lemma hasNoOddDiv_of_prime {p : ℕ} (hp : p.Prime) :
    ∀ (d fuel : ℕ), 3 ≤ d → hasNoOddDiv p d fuel = true
  | _, 0, _ => rfl
  | d, fuel + 1, hd => by
    simp only [hasNoOddDiv]
    split_ifs with h1 h2
    · rfl
    · exfalso
      have hdvd : d ∣ p := Nat.dvd_of_mod_eq_zero (by simpa using h2)
      rcases hp.eq_one_or_self_of_dvd d hdvd with h | h
      · omega
      · subst h; nlinarith
    · exact hasNoOddDiv_of_prime hp (d + 2) fuel (by omega)

lemma isOddPrimeB_of_prime {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    isOddPrimeB p = true := by
  simp only [isOddPrimeB, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hp2 := hp.two_le
  obtain ⟨k, hk⟩ := hodd
  exact ⟨⟨by omega, by omega⟩, hasNoOddDiv_of_prime hp 3 15 (by omega)⟩


set_option maxRecDepth 200000 in
theorem smallPrimes_props :
    strictlyInc smallPrimes = true ∧
    smallPrimes.all (fun p => decide (7 ≤ p ∧ p ≤ 449)) = true ∧
    (List.range 222).all (fun k =>
      let p := 2 * k + 7
      !isOddPrimeB p || smallPrimes.contains p) = true := by
  decide

def SuffixComplete (lo : ℕ) (ps : List ℕ) : Prop :=
  7 ≤ lo ∧
  ps.Pairwise (· < ·) ∧
  (∀ x ∈ ps, lo ≤ x ∧ x ≤ 449) ∧
  (∀ q, q.Prime → Odd q → lo ≤ q → q ≤ 449 → q ∈ ps)

lemma suffixComplete_smallPrimes : SuffixComplete 7 smallPrimes := by
  refine ⟨le_rfl, strictlyInc_pairwise smallPrimes_props.1, ?_, ?_⟩
  · intro x hx
    have h := List.all_eq_true.mp smallPrimes_props.2.1 x hx
    simpa using h
  · intro q hqp hqo hlo hhi
    obtain ⟨m, hm⟩ := hqo
    have hk : (q - 7) / 2 ∈ List.range 222 := List.mem_range.mpr (by omega)
    have h := List.all_eq_true.mp smallPrimes_props.2.2 ((q - 7) / 2) hk
    dsimp only at h
    have hqeq : 2 * ((q - 7) / 2) + 7 = q := by omega
    rw [hqeq, isOddPrimeB_of_prime hqp ⟨m, hm⟩] at h
    simpa using h

lemma suffixComplete_cons {lo h : ℕ} {rest : List ℕ}
    (hs : SuffixComplete lo (h :: rest)) : SuffixComplete (h + 1) rest := by
  obtain ⟨hlo7, hpw, hbounds, hcomp⟩ := hs
  obtain ⟨hh_lt, hpw'⟩ := List.pairwise_cons.mp hpw
  have hh_lo := (hbounds h (by simp)).1
  refine ⟨by omega, hpw', ?_, ?_⟩
  · intro x hx
    exact ⟨by have := hh_lt x hx; omega, (hbounds x (by simp [hx])).2⟩
  · intro q hqp hqo hlo hhi
    have hq_ge : lo ≤ q := by omega
    have hmem := hcomp q hqp hqo hq_ge hhi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact hrest

lemma forall2_take_of_suffixComplete :
    ∀ {ps qs : List ℕ} {lo : ℕ},
      SuffixComplete lo ps →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ Odd q ∧ lo ≤ q) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, [], _, _, _, _, _ => by simp
  | [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | h :: ps', q :: rest, lo, hs, hpw, hpr, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    obtain ⟨hq_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hqp, hqo, hqlo⟩ := hpr q (by simp)
    have hh_le_q : h ≤ q := by
      by_cases h449 : q ≤ 449
      · have hmem := hs.2.2.2 q hqp hqo hqlo h449
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hs.2.1).1 q hrest).le
      · have := (hs.2.2.1 h (by simp)).2; omega
    refine .cons hh_le_q (forall2_take_of_suffixComplete (suffixComplete_cons hs) hpw' ?_ (by simp at hlen; omega))
    intro r hr
    obtain ⟨hrp, hro, _⟩ := hpr r (by simp [hr])
    have := hq_lt r hr
    exact ⟨hrp, hro, by omega⟩

lemma prod_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    bs.prod ≤ qs.prod := by
  induction h with
  | nil => simp
  | cons hab _ ih =>
    simp only [List.prod_cons]
    exact Nat.mul_le_mul hab ih

lemma cross_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs)
    (hb : ∀ b ∈ bs, 2 ≤ b) :
    qs.prod * (bs.map (· - 1)).prod ≤ bs.prod * (qs.map (· - 1)).prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hb2 : 2 ≤ b := hb b (by simp)
    have hstep : q * (b - 1) ≤ b * (q - 1) := by
      zify [show 1 ≤ b by omega, show 1 ≤ q by omega]
      nlinarith
    have hih := ih (fun x hx => hb x (by simp [hx]))
    calc q * qs.prod * ((b - 1) * (bs.map (· - 1)).prod)
        = (q * (b - 1)) * (qs.prod * (bs.map (· - 1)).prod) := by ring
      _ ≤ (b * (q - 1)) * (bs.prod * (qs.map (· - 1)).prod) := Nat.mul_le_mul hstep hih
      _ = b * bs.prod * ((q - 1) * (qs.map (· - 1)).prod) := by ring

def listProdDen : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdDen ps
    (p * a, (p - 1) * b)

lemma listProdDen_eq (l : List ℕ) : listProdDen l = (l.prod, (l.map (· - 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdDen, ih]

lemma prod_map_eq_finset_prod_of_nodup {l : List ℕ} {g : ℕ → ℕ} (hnd : l.Nodup) :
    (l.map g).prod = ∏ x ∈ l.toFinset, g x := by
  induction l with
  | nil => simp
  | cons a as ih =>
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.map_cons, List.prod_cons, List.toFinset_cons,
      Finset.prod_insert (by simpa using hna), ih hnd']

lemma prime_dvd_map_pow_prod {r : ℕ} (hr : r.Prime) {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, x.Prime) → r ∣ (l.map (fun x => x ^ f x)).prod → r ∈ l
  | [], _, h => by simp at h; exact (hr.ne_one h).elim
  | a :: as, hpr, h => by
    simp only [List.map_cons, List.prod_cons] at h
    rcases hr.dvd_mul.mp h with h1 | h2
    · have ha := hpr a (by simp)
      have heq := (Nat.prime_dvd_prime_iff_eq hr ha).mp (hr.dvd_of_dvd_pow h1)
      simp [heq]
    · exact List.mem_cons_of_mem a (prime_dvd_map_pow_prod hr (fun x hx => hpr x (by simp [hx])) h2)

lemma list_prod_le_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → l.prod ≤ (l.map (fun x => x ^ f x)).prod
  | [], _ => by simp
  | a :: as, h => by
    simp only [List.prod_cons, List.map_cons]
    have ⟨ha1, haf⟩ := h a (by simp)
    exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a)
      (list_prod_le_pow_prod (fun x hx => h x (by simp [hx])))


lemma cross_succ_le_of_forall2 {bs qs : List ℕ} (h : List.Forall₂ (· ≤ ·) bs qs) :
    (qs.map (· + 1)).prod * bs.prod ≤ (bs.map (· + 1)).prod * qs.prod := by
  induction h with
  | nil => simp
  | @cons b q bs qs hbq _ ih =>
    simp only [List.prod_cons, List.map_cons]
    have hstep : (q + 1) * b ≤ (b + 1) * q := by nlinarith
    calc (q + 1) * (qs.map (· + 1)).prod * (b * bs.prod)
        = ((q + 1) * b) * ((qs.map (· + 1)).prod * bs.prod) := by ring
      _ ≤ ((b + 1) * q) * ((bs.map (· + 1)).prod * qs.prod) := Nat.mul_le_mul hstep ih
      _ = (b + 1) * (bs.map (· + 1)).prod * (q * qs.prod) := by ring

def listProdNumExp1 : List ℕ → ℕ × ℕ
  | [] => (1, 1)
  | p :: ps =>
    let (a, b) := listProdNumExp1 ps
    (p * a, (p + 1) * b)

lemma listProdNumExp1_eq (l : List ℕ) : listProdNumExp1 l = (l.prod, (l.map (· + 1)).prod) := by
  induction l with
  | nil => rfl
  | cons p ps ih => simp [listProdNumExp1, ih]

def quintDivs274 (p2 p3 p4 p5 : ℕ) : List ℕ :=
  let all := [1, 5].flatMap (fun a =>
    [1, 7].flatMap (fun b =>
      [1, p2].flatMap (fun c =>
        [1, p3].flatMap (fun d =>
          [1, p4].flatMap (fun e =>
            [1, p5].map (fun f => a * b * c * d * e * f))))))
  insSort (all.filter (· ≤ 274))

def isSpecialSmallE (E : ℕ) (chosen : List ℕ) : Bool :=
  E == 2 || E == 10 || E == 34 || E == 38 ||
  (E == 14 && !chosen.contains 13 && decide (13 < chosen.headD 0)) ||
  (E == 22 && !chosen.contains 17 && decide (17 < chosen.headD 0)) ||
  (E == 26 && !chosen.contains 13 && !chosen.contains 19 && decide (19 < chosen.headD 0)) ||
  (E == 46 && !chosen.contains 11 && decide (11 < chosen.headD 0)) ||
  (E == 50 && ((!chosen.contains 19 && decide (19 < chosen.headD 0)) ||
               (!chosen.contains 13 && decide (13 < chosen.headD 0)))) ||
  (E == 62 && !chosen.contains 11 && !chosen.contains 19 && decide (19 < chosen.headD 0))

def checkQuint (chosen : List ℕ) (prod den : ℕ) (ps : List ℕ) : Bool :=
  if ps.length < 7 then false
  else
    let (mp, md) := listProdDen (ps.take 7)
    if 35 * prod * mp ≥ LIMIT then true
    else if 21 * prod * mp ≤ 30 * den * md then true
    else
      match chosen with
      | [p5, p4, p3, p2] =>
        let ds := quintDivs274 p2 p3 p4 p5
        let bits := subsetMask ds
        strictlyInc ds &&
        ds.all (fun d => (35 * prod) % d == 0) &&
        (List.range 68).all (fun i =>
          let E := 4 * i + 2
          bits.testBit E || isSpecialSmallE E chosen)
      | _ => false

def dfs5 : List ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | ps, 0, prod, den, chosen => checkQuint chosen prod den ps
  | [], _ + 1, _, _, _ => false
  | q :: rest, r + 1, prod, den, chosen =>
    let need := r + 1 + 7
    if (q :: rest).length < need then false
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if 35 * prod * mp ≥ LIMIT then true
      else if 21 * prod * mp ≤ 30 * den * md then true
      else
        dfs5 rest (r + 1) prod den chosen &&
        dfs5 rest r (prod * q) (den * (q - 1)) (q :: chosen)

theorem dfs5_ok : dfs5 smallPrimes.tail 4 1 1 [] = true := by decide

def checkLastSqExp (E q w s : ℕ) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | fuel + 1 =>
    if w * qe ≥ LIMIT then true
    else if s * sp == 2 * w * qe + E then false
    else checkLastSqExp E q w s (qe * q) (sp * q + 1) fuel

def checkLastSq (E : ℕ) (chosenS : List ℕ) (w s : ℕ) : List ℕ → Bool
  | [] => false
  | q :: rest =>
    if w * q * q ≥ LIMIT then true
    else
      let okCur :=
        if E % q != 0 && chosenS.any (fun sg => sg % q == 0) then true
        else checkLastSqExp E q w s (q * q) (q * q + q + 1) 15
      okCur && checkLastSq E chosenS w s rest

def checkLast2Exp1 (E w s : ℕ) : List ℕ → Bool
  | [] => false
  | q :: rest =>
    if w * q * q ≥ LIMIT then true
    else
      let sq1 := s * (q + 1)
      if sq1 * (q + 1) ≤ 2 * w * q * q then true
      else
        let wq2 := 2 * w * q
        let okCur :=
          if sq1 < wq2 then
            let D1 := wq2 - sq1
            if sq1 > E && (sq1 - E) % D1 == 0 then
              let r := (sq1 - E) / D1
              !(decide (r > q) && decide (w * q * r < LIMIT))
            else true
          else true
        okCur && checkLast2Exp1 E w s rest

def dfsSmallEExp (E q remMin w s : ℕ)
    (chosenP : List ℕ) (recurse : ℕ → ℕ → ℕ → Bool) (qe sp : ℕ) : ℕ → Bool
  | 0 => false
  | expFuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let okCur :=
        if chosenP.any (fun r => E % r != 0 && sp % r == 0) then true
        else if s * sp ≥ 2 * w * qe then true
        else recurse (w * qe) (s * sp) sp
      okCur && dfsSmallEExp E q remMin w s chosenP recurse (qe * q) (sp * q + 1) expFuel

def isLast2Exp1 (left w q : ℕ) (rest : List ℕ) : Bool :=
  left == 0 && (match rest with | r :: _ => decide (w * q * q * r ≥ LIMIT) | [] => false)

def dfsSmallE (E : ℕ) (forb req : List ℕ) :
    List ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | _, 0, _, _, _, _ => false
  | [], _, _, _, _, _ => false
  | pmin :: rest, 1, w, s, _, chosenS =>
    if s ≥ 2 * w then true
    else if w * pmin ≥ LIMIT then true
    else if s * pmin ≤ 2 * w * (pmin - 1) then true
    else
      let D := 2 * w - s
      let ok1 :=
        if s > E && (s - E) % D == 0 then
          let q := (s - E) / D
          !(decide (q ≥ pmin) && decide (w * q < LIMIT))
        else true
      ok1 && (if w * pmin * pmin < LIMIT then checkLastSq E chosenS w s (pmin :: rest) else true)
  | q :: rest, left + 2, w, s, chosenP, chosenS =>
    let need := left + 2
    if (q :: rest).length < need then false
    else if isLast2Exp1 left w q rest then
      checkLast2Exp1 E w s (q :: rest)
    else
      let (mp, md) := listProdDen ((q :: rest).take need)
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else if w * q * mp ≥ LIMIT && s * (listProdNumExp1 ((q :: rest).take need)).2 ≤ 2 * w * mp then true
      else
        let okSkip :=
          if req.contains q then true
          else dfsSmallE E forb req rest (left + 2) w s chosenP chosenS
        let okTake :=
          if forb.contains q || (E % q != 0 && chosenS.any (fun sg => sg % q == 0)) then true
          else
            let remMin := (listProdDen (rest.take (left + 1))).1
            dfsSmallEExp E q remMin w s chosenP
              (fun nw ns sp =>
                dfsSmallE E forb req rest (left + 1) nw ns (q :: chosenP) (sp :: chosenS))
              q (q + 1) 15
        okSkip && okTake

def checkSmallE (E : ℕ) (forb req : List ℕ) : Bool :=
  [(7, 8), (49, 57), (343, 400), (2401, 2801), (16807, 19608)].all (fun (w7, s7) =>
    if E % 5 != 0 && s7 % 5 == 0 then true
    else dfsSmallE E forb req smallPrimes.tail 11 (5 * w7) (6 * s7) [7, 5] [s7, 6])

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem smallE_basic_ok :
    checkSmallE 2 [] [] = true ∧
    checkSmallE 14 [13] [] = true ∧
    checkSmallE 22 [17] [] = true ∧
    checkSmallE 26 [13, 19] [] = true ∧
    checkSmallE 34 [] [] = true ∧
    checkSmallE 38 [] [] = true ∧
    checkSmallE 46 [11] [] = true ∧
    checkSmallE 62 [11, 19] [] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem smallE_50_ok :
    checkSmallE 50 [13] [] = true ∧
    checkSmallE 50 [19] [13] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem smallE_10_a_ok :
    checkSmallE 10 [11] [] = true ∧
    checkSmallE 10 [13] [11] = true ∧
    checkSmallE 10 [17] [11, 13] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem smallE_10_b_ok :
    checkSmallE 10 [19] [11, 13, 17] = true ∧
    checkSmallE 10 [23] [11, 13, 17, 19] = true := by
  decide

set_option maxRecDepth 200000 in
set_option maxHeartbeats 4000000 in
theorem smallE_10_c_ok :
    checkSmallE 10 [] [11, 13, 17, 19, 23] = true := by
  decide

/-! ### Section 4: Soundness of dfs5 and checkSmallE -/

lemma coprime_list_prod_right {w : ℕ} :
    ∀ {l : List ℕ}, (∀ x ∈ l, Nat.Coprime w x) → Nat.Coprime w l.prod
  | [], _ => Nat.coprime_one_right w
  | a :: as, h =>
    Nat.Coprime.mul_right (h a (by simp)) (coprime_list_prod_right (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant)
    (hw_pos : 0 < w)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ 1 ≤ f p)
    (hrem_nd : ∀ p ∈ rem, ¬ p ∣ w)
    (hrem_ne : rem ≠ [])
    (hn_eq : n = w * (rem.map (fun p => p ^ f p)).prod) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set tail := (rem.map (fun p => p ^ f p)).prod
  have htail_ge2 : 2 ≤ tail := by
    cases rem with
    | nil => contradiction
    | cons p rs =>
      simp only [tail, List.map_cons, List.prod_cons]
      have ⟨hp, hfp⟩ := hrem_pr p (by simp)
      have h1 : 2 ≤ p ^ f p := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
      have h2 : 1 ≤ (rs.map (fun x => x ^ f x)).prod :=
        Nat.one_le_of_lt (List.prod_pos fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          exact pow_pos (hrem_pr r (by simp [hr])).1.pos _)
      exact le_trans (by omega : 2 ≤ p ^ f p * 1) (Nat.mul_le_mul_left _ h2)
  have hcop : Nat.Coprime w tail := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
  have hpf_tail : tail.primeFactors = rem.toFinset := by
    ext r
    simp only [Nat.mem_primeFactors, ne_eq, show tail ≠ 0 by omega, not_false_eq_true,
      and_true, List.mem_toFinset]
    constructor
    · rintro ⟨hr, hrt⟩
      exact prime_dvd_map_pow_prod hr (fun x hx => (hrem_pr x hx).1) hrt
    · intro hr
      have ⟨hrp, hrf⟩ := hrem_pr r hr
      have hmem : r ^ f r ∈ rem.map (fun x => x ^ f x) := List.mem_map.mpr ⟨r, hr, rfl⟩
      exact ⟨hrp, (dvd_pow_self r (by omega)).trans (List.dvd_prod hmem)⟩
  have hnd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
  have hprod_pf : ∏ r ∈ tail.primeFactors, r = rem.prod := by
    have h1 := prod_map_eq_finset_prod_of_nodup hnd (g := fun r => r)
    simpa [hpf_tail] using h1.symm
  have hpred_pf : ∏ r ∈ tail.primeFactors, (r - 1) = (rem.map (· - 1)).prod := by
    rw [hpf_tail, ← prod_map_eq_finset_prod_of_nodup hnd]
  have hsig_lt := sigma_mul_prod_pred_lt tail htail_ge2
  rw [hprod_pf, hpred_pf] at hsig_lt
  have hsn : sigma 1 n = sigma 1 w * sigma 1 tail := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  have hab : 2 * w * tail < sigma 1 w * sigma 1 tail := by
    have h1 := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hsn, hn_eq] at h1
    linarith
  have hden_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have hsw_pos : 0 < sigma 1 w := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd) hw_pos)
      ⟨1, Nat.one_mem_divisors.mpr hw_pos.ne'⟩
  have h1 : 2 * w * tail * (rem.map (· - 1)).prod < sigma 1 w * (tail * rem.prod) := by
    calc 2 * w * tail * (rem.map (· - 1)).prod
        < (sigma 1 w * sigma 1 tail) * (rem.map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hden_pos
      _ = sigma 1 w * (sigma 1 tail * (rem.map (· - 1)).prod) := by ring
      _ < sigma 1 w * (tail * rem.prod) := Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
  have htail_pos : 0 < tail := by omega
  exact (Nat.mul_lt_mul_left htail_pos).mp (by linarith)


lemma abundancy_bound_full_v5_eq1 {n : ℕ} {tail' : List ℕ} {k7 : ℕ} {f : ℕ → ℕ}
    (ha : n.Abundant) (_hk7 : 1 ≤ k7)
    (htail'_pw : tail'.Pairwise (· < ·))
    (htail'_pr : ∀ p ∈ tail', p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p)
    (hn_eq : n = 5 * 7 ^ k7 * (tail'.map (fun p => p ^ f p)).prod) :
    30 * (tail'.map (· - 1)).prod < 21 * tail'.prod := by
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have hw_pos : 0 < 5 * 7 ^ k7 := Nat.mul_pos (by decide) (pow_pos (by decide) k7)
  have hcop57 : Nat.Coprime 5 (7 ^ k7) := ((Nat.coprime_primes h5 h7).mpr (by decide)).pow_right k7
  have hsig_w : sigma 1 (5 * 7 ^ k7) = 6 * sigma 1 (7 ^ k7) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop57, ← pow_one 5, sigma_one_prime_pow_one h5]
  have h7k_lt : sigma 1 (7 ^ k7) * 6 < 7 * 7 ^ k7 := by
    have h1 := sigma_prime_pow_mul_pred_add_one h7 k7
    rw [pow_succ'] at h1
    omega
  have hnd : ∀ p ∈ tail', ¬ p ∣ 5 * 7 ^ k7 := by
    intro p hp hdiv
    have hp' := (htail'_pr p hp).1
    have hp11 := (htail'_pr p hp).2.1
    rcases hp'.dvd_mul.mp hdiv with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp' h5).mp h1; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp' h7).mp (hp'.dvd_of_dvd_pow h2); omega
  by_cases hne : tail' = []
  · subst hne
    simp only [List.map_nil, List.prod_nil, mul_one] at hn_eq ⊢
    have hab := Nat.abundant_iff_sum_divisors.mp ha
    rw [← sigma_one_apply, hn_eq, hsig_w] at hab
    omega
  · have h1 := abundancy_bound_split ha hw_pos htail'_pw
      (fun p hp => ⟨(htail'_pr p hp).1, (htail'_pr p hp).2.2⟩) hnd hne hn_eq
    rw [hsig_w] at h1
    have ht_pos : 0 < tail'.prod := List.prod_pos (fun p hp => (htail'_pr p hp).1.pos)
    have h7pos : 0 < 7 ^ k7 := pow_pos (by decide) k7
    have h2 : 30 * (tail'.map (· - 1)).prod * 7 ^ k7 < 21 * tail'.prod * 7 ^ k7 := by
      have h3 : 2 * (5 * 7 ^ k7) * (tail'.map (· - 1)).prod * 6 <
          (6 * sigma 1 (7 ^ k7) * tail'.prod) * 6 :=
        Nat.mul_lt_mul_of_pos_right h1 (by decide)
      have h4 : (6 * (sigma 1 (7 ^ k7) * 6)) * tail'.prod < (6 * (7 * 7 ^ k7)) * tail'.prod :=
        Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left h7k_lt (by decide)) ht_pos
      linarith
    exact (Nat.mul_lt_mul_right h7pos).mp h2

lemma dfs5_lim_contra {n k7 lo prod : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (hn_lim : n < LIMIT) (hk7 : 1 ≤ k7)
    (hsuf : SuffixComplete lo ps)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p)
    (hprod : prod = chosen.prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hcut : LIMIT ≤ 35 * prod * (ps.take rem.length).prod) : False := by
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) hlen
  have hmp_le : (ps.take rem.length).prod ≤ rem.prod := prod_le_of_forall2 hf2
  have h35 : 35 ≤ 5 * 7 ^ k7 := by
    have : 7 ≤ 7 ^ k7 := Nat.le_self_pow (by omega) 7
    omega
  have hch_le : prod ≤ (chosen.reverse.map (fun p => p ^ f p)).prod := by
    rw [hprod, ← List.prod_reverse]
    exact list_prod_le_pow_prod (fun x hx => by
      have hx' := List.mem_reverse.mp hx
      exact ⟨(hch_pr x hx').1.pos, (hch_pr x hx').2.2⟩)
  have hrem_le : rem.prod ≤ (rem.map (fun p => p ^ f p)).prod :=
    list_prod_le_pow_prod (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩)
  have htot : 35 * prod * (ps.take rem.length).prod ≤ n := by
    rw [hn_eq, List.map_append, List.prod_append]
    calc 35 * prod * (ps.take rem.length).prod
        ≤ 35 * prod * rem.prod := Nat.mul_le_mul_left _ hmp_le
      _ ≤ (5 * 7 ^ k7) * ((chosen.reverse.map (fun p => p ^ f p)).prod * (rem.map (fun p => p ^ f p)).prod) := by
          rw [mul_assoc]
          exact Nat.mul_le_mul h35 (Nat.mul_le_mul hch_le hrem_le)
  omega

lemma dfs5_ab_contra {n k7 lo prod den : ℕ} {f : ℕ → ℕ} {ps chosen rem : List ℕ}
    (ha : n.Abundant) (hk7 : 1 ≤ k7) (hlo11 : 11 ≤ lo)
    (hsuf : SuffixComplete lo ps)
    (hrem_pw : rem.Pairwise (· < ·))
    (hrem_pr : ∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p)
    (hch_pw : chosen.Pairwise (· > ·))
    (hch_pr : ∀ p ∈ chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p)
    (hch_lt : ∀ c ∈ chosen, ∀ r ∈ rem, c < r)
    (hprod : prod = chosen.prod)
    (hden : den = (chosen.map (· - 1)).prod)
    (hlen : rem.length ≤ ps.length)
    (hn_eq : n = 5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod)
    (hcut : 21 * prod * (ps.take rem.length).prod ≤ 30 * den * ((ps.take rem.length).map (· - 1)).prod) :
    False := by
  have htail_pw : (chosen.reverse ++ rem).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨List.pairwise_reverse.mpr hch_pw, hrem_pw, fun c hc r hr =>
      hch_lt c (List.mem_reverse.mp hc) r hr⟩
  have htail_pr : ∀ p ∈ chosen.reverse ++ rem, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · exact hch_pr p (List.mem_reverse.mp h1)
    · have ⟨h1, _, h3, h4⟩ := hrem_pr p h2
      exact ⟨h1, le_trans hlo11 h3, h4⟩
  have hab := abundancy_bound_full_v5_eq1 ha hk7 htail_pw htail_pr hn_eq
  rw [List.prod_append, List.prod_reverse, List.map_append, List.prod_append,
    List.map_reverse, List.prod_reverse, ← hprod, ← hden] at hab
  have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
    (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) hlen
  have hcross := cross_le_of_forall2 hf2 (fun b hb => by
    have h1 := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
    have := hsuf.1; omega)
  have hmd_pos : 0 < ((ps.take rem.length).map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
    have := hsuf.1; omega
  have hrem_den_pos : 0 < (rem.map (· - 1)).prod := by
    apply List.prod_pos
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    have := (hrem_pr r hr).1.two_le; omega
  have h1 : 30 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod <
      21 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by
    calc 30 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod
        = (30 * (den * (rem.map (· - 1)).prod)) * ((ps.take rem.length).map (· - 1)).prod := by ring
      _ < (21 * (prod * rem.prod)) * ((ps.take rem.length).map (· - 1)).prod :=
          Nat.mul_lt_mul_of_pos_right hab hmd_pos
      _ = 21 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) := by ring
      _ ≤ 21 * prod * ((ps.take rem.length).prod * (rem.map (· - 1)).prod) :=
          Nat.mul_le_mul_left _ hcross
      _ = 21 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by ring
  have h2 := (Nat.mul_lt_mul_right hrem_den_pos).mp h1
  omega

lemma dfs5_sound {n k7 : ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant) (hk7 : 1 ≤ k7)
    (hE_lt : sigma 1 n - 2 * n < 274) (hE_mod : (sigma 1 n - 2 * n) % 4 = 2) :
    ∀ {ps : List ℕ} {left lo prod den : ℕ} {chosen rem : List ℕ},
      dfs5 ps left prod den chosen = true →
      11 ≤ lo →
      SuffixComplete lo ps →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      chosen.Pairwise (· > ·) →
      (∀ p ∈ chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p) →
      (∀ c ∈ chosen, ∀ r ∈ rem, c < r) →
      prod = chosen.prod →
      den = (chosen.map (· - 1)).prod →
      chosen.length + left = 4 →
      rem.length = left + 7 →
      n = 5 * 7 ^ k7 * ((chosen.reverse ++ rem).map (fun p => p ^ f p)).prod →
      n.Pseudoperfect ∨ isSpecialSmallE (sigma 1 n - 2 * n) (chosen.reverse ++ rem.take left).reverse = true
  | ps, 0, lo, prod, den, chosen, rem, hchk, hlo11, hsuf, hrem_pw, hrem_pr, hch_pw, hch_pr, hch_lt,
      hprod, hden, hch_len, hrem_len, hn_eq => by
    simp only [dfs5, checkQuint] at hchk
    have hlen_ge : ¬ ps.length < 7 := by
      intro hlt; rw [if_pos hlt] at hchk; simp at hchk
    rw [if_neg hlen_ge] at hchk
    simp only [listProdDen_eq] at hchk
    have hlim_not : ¬ 35 * prod * (ps.take 7).prod ≥ LIMIT := by
      intro hcut
      exact dfs5_lim_contra hn_lim hk7 hsuf hrem_pw hrem_pr hch_pr hprod (by omega) hn_eq
        (by simpa [hrem_len] using hcut)
    rw [if_neg hlim_not] at hchk
    have hab_not : ¬ 21 * prod * (ps.take 7).prod ≤ 30 * den * ((ps.take 7).map (· - 1)).prod := by
      intro hcut
      exact dfs5_ab_contra ha hk7 hlo11 hsuf hrem_pw hrem_pr hch_pw hch_pr hch_lt hprod hden
        (by omega) hn_eq (by simpa [hrem_len] using hcut)
    rw [if_neg hab_not] at hchk
    rcases chosen with _ | ⟨p5, _ | ⟨p4, _ | ⟨p3, _ | ⟨p2, _ | _⟩⟩⟩⟩ <;> try (simp at hch_len)
    simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hchk
    obtain ⟨⟨hinc, hdvd⟩, hrange⟩ := hchk
    set E := sigma 1 n - 2 * n
    have hi : (E - 2) / 4 ∈ List.range 68 := List.mem_range.mpr (by omega)
    have hE_eq : 4 * ((E - 2) / 4) + 2 = E := by omega
    have hres := hrange ((E - 2) / 4) hi
    rw [hE_eq] at hres
    rcases hres with htb | hsp
    · left
      set ds := quintDivs274 p2 p3 p4 p5
      have hnd : ds.Nodup := strictlyInc_nodup hinc
      obtain ⟨t, ht, htsum⟩ := subsetSum_of_testBit hnd htb
      have hprod_dvd_n : 35 * prod ∣ n := by
        rw [hn_eq, List.map_append, List.prod_append]
        have h35 : 35 ∣ 5 * 7 ^ k7 := by
          change 5 * 7 ∣ 5 * 7 ^ k7; exact mul_dvd_mul_left 5 (dvd_pow_self 7 (by omega))
        have hp_dvd : prod ∣ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
          rw [hprod]
          simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
            List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
          have h2 : p2 ∣ p2 ^ f p2 := dvd_pow_self p2 (by have := (hch_pr p2 (by simp)).2.2; omega)
          have h3 : p3 ∣ p3 ^ f p3 := dvd_pow_self p3 (by have := (hch_pr p3 (by simp)).2.2; omega)
          have h4 : p4 ∣ p4 ^ f p4 := dvd_pow_self p4 (by have := (hch_pr p4 (by simp)).2.2; omega)
          have h5 : p5 ∣ p5 ^ f p5 := dvd_pow_self p5 (by have := (hch_pr p5 (by simp)).2.2; omega)
          have hm : p2 * (p3 * (p4 * p5)) ∣ p2 ^ f p2 * (p3 ^ f p3 * (p4 ^ f p4 * p5 ^ f p5)) :=
            mul_dvd_mul h2 (mul_dvd_mul h3 (mul_dvd_mul h4 h5))
          convert hm using 1; ring
        exact mul_dvd_mul h35 (dvd_mul_of_dvd_left hp_dvd _)
      have hprod_lt_n : 35 * prod < n := by
        have hrem_gt1 : 1 < (rem.map (fun p => p ^ f p)).prod := by
          cases rem with
          | nil => simp at hrem_len
          | cons r rs =>
            simp only [List.map_cons, List.prod_cons]
            have ⟨hrp, _, _, hrf⟩ := hrem_pr r (by simp)
            have h1 : 1 < r ^ f r := one_lt_pow₀ hrp.one_lt (by omega)
            have h2 : 1 ≤ (rs.map (fun p => p ^ f p)).prod :=
              Nat.one_le_of_lt (List.prod_pos (fun x hx => by
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                exact pow_pos (hrem_pr y (by simp [hy])).1.pos _))
            exact lt_of_lt_of_le (by simpa using h1) (Nat.mul_le_mul_left _ h2)
        have h35_le : 35 ≤ 5 * 7 ^ k7 := by have : 7 ≤ 7 ^ k7 := Nat.le_self_pow (by omega) 7; omega
        have hp_pos : 0 < prod := by
          rw [hprod]; exact List.prod_pos (fun x hx => (hch_pr x hx).1.pos)
        have hp_le : prod ≤ ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod := by
          rw [hprod, ← List.prod_reverse]
          exact list_prod_le_pow_prod (fun x hx => by
            have hx' := List.mem_reverse.mp hx
            exact ⟨(hch_pr x hx').1.pos, (hch_pr x hx').2.2⟩)
        rw [hn_eq, List.map_append, List.prod_append]
        calc 35 * prod = 35 * prod * 1 := (mul_one _).symm
          _ < 35 * prod * (rem.map (fun p => p ^ f p)).prod :=
              Nat.mul_lt_mul_of_pos_left hrem_gt1 (by positivity)
          _ ≤ (5 * 7 ^ k7) * ([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod *
                (rem.map (fun p => p ^ f p)).prod :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul h35_le hp_le)
          _ = 5 * 7 ^ k7 * (([p5, p4, p3, p2].reverse.map (fun p => p ^ f p)).prod *
                (rem.map (fun p => p ^ f p)).prod) := by ring
      have ht_pdiv : t ⊆ n.properDivisors := by
        intro d hd
        have hdm := List.mem_toFinset.mp (ht hd)
        have hd_dvd : d ∣ 35 * prod := Nat.dvd_of_mod_eq_zero (hdvd d hdm)
        have hd_le : d ≤ 35 * prod := Nat.le_of_dvd (by
          have : 0 < prod := by rw [hprod]; exact List.prod_pos (fun x hx => (hch_pr x hx).1.pos)
          omega) hd_dvd
        exact Nat.mem_properDivisors.mpr ⟨hd_dvd.trans hprod_dvd_n, lt_of_le_of_lt hd_le hprod_lt_n⟩
      exact pseudoperfect_of_excess_subset ha ht_pdiv (by rwa [← sigma_one_apply])
    · right
      simpa using hsp
  | [], _ + 1, _, _, _, _, _, hchk, _, _, _, _, _, _, _, _, _, _, _, _ => by simp [dfs5] at hchk
  | q :: rest, r + 1, lo, prod, den, chosen, rem, hchk, hlo11, hsuf, hrem_pw, hrem_pr, hch_pw, hch_pr,
      hch_lt, hprod, hden, hch_len, hrem_len, hn_eq => by
    simp only [dfs5] at hchk
    have hlen_ge : ¬ (q :: rest).length < r + 1 + 7 := by
      intro hlt; rw [if_pos hlt] at hchk; simp at hchk
    rw [if_neg hlen_ge] at hchk
    simp only [listProdDen_eq] at hchk
    have hlim_not : ¬ 35 * prod * ((q :: rest).take (r + 1 + 7)).prod ≥ LIMIT := by
      intro hcut
      exact dfs5_lim_contra hn_lim hk7 hsuf hrem_pw hrem_pr hch_pr hprod (by omega) hn_eq
        (by simpa [hrem_len] using hcut)
    rw [if_neg hlim_not] at hchk
    have hab_not : ¬ 21 * prod * ((q :: rest).take (r + 1 + 7)).prod ≤
        30 * den * (((q :: rest).take (r + 1 + 7)).map (· - 1)).prod := by
      intro hcut
      exact dfs5_ab_contra ha hk7 hlo11 hsuf hrem_pw hrem_pr hch_pw hch_pr hch_lt hprod hden
        (by omega) hn_eq (by simpa [hrem_len] using hcut)
    rw [if_neg hab_not] at hchk
    obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hchk
    cases rem with
    | nil => simp at hrem_len
    | cons h rem' =>
      obtain ⟨hh_lt, hrem'_pw⟩ := List.pairwise_cons.mp hrem_pw
      obtain ⟨hhp, hho, hhlo, hhf⟩ := hrem_pr h (by simp)
      have hq_le_h : q ≤ h := by
        by_cases h449 : h ≤ 449
        · have hmem := hsuf.2.2.2 h hhp hho hhlo h449
          rcases List.mem_cons.mp hmem with rfl | hrest
          · exact le_rfl
          · exact ((List.pairwise_cons.mp hsuf.2.1).1 h hrest).le
        · have := (hsuf.2.2.1 q (by simp)).2; omega
      by_cases heq : h = q
      · subst heq
        have hch_pw' : (h :: chosen).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun c hc => hch_lt c hc h (by simp), hch_pw⟩
        have hch_pr' : ∀ p ∈ h :: chosen, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hhp, le_trans hlo11 hhlo, hhf⟩
          · exact hch_pr p hp
        have hch_lt' : ∀ c ∈ h :: chosen, ∀ x ∈ rem', c < x := by
          intro c hc x hx
          rcases List.mem_cons.mp hc with rfl | hc
          · exact hh_lt x hx
          · exact hch_lt c hc x (by simp [hx])
        have hrem'_pr : ∀ p ∈ rem', p.Prime ∧ Odd p ∧ h + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
          exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        have hn_eq' : n = 5 * 7 ^ k7 * (((h :: chosen).reverse ++ rem').map (fun p => p ^ f p)).prod := by
          simpa [List.reverse_cons, List.append_assoc] using hn_eq
        have hres := dfs5_sound hn_lim ha hk7 hE_lt hE_mod htake (by omega) (suffixComplete_cons hsuf)
          hrem'_pw hrem'_pr hch_pw' hch_pr' hch_lt' (by simp [hprod, mul_comm])
          (by simp [hden, mul_comm]) (by simp; omega) (by simp at hrem_len; omega) hn_eq'
        simpa [List.reverse_cons, List.append_assoc] using hres
      · have hq_lt_h : q + 1 ≤ h := by omega
        have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
          intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact ⟨hhp, hho, hq_lt_h, hhf⟩
          · obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
            exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
        exact dfs5_sound hn_lim ha hk7 hE_lt hE_mod hskip (by have := (hsuf.2.2.1 q (by simp)).1; omega)
          (suffixComplete_cons hsuf) hrem_pw hrem_pr' hch_pw hch_pr hch_lt hprod hden hch_len hrem_len hn_eq

lemma checkLastSqExp_sound {E q w s m : ℕ} :
    ∀ {fuel k qe sp : ℕ},
      checkLastSqExp E q w s qe sp fuel = true →
      q.Prime → 2 ≤ k → k ≤ m →
      qe = q ^ k → sp = sigma 1 (q ^ k) →
      w * q ^ m < LIMIT →
      s * sigma 1 (q ^ m) = 2 * (w * q ^ m) + E →
      False
  | 0, _, _, _, hchk, _, _, _, _, _, _, _ => by simp [checkLastSqExp] at hchk
  | fuel + 1, k, qe, sp, hchk, hq, hk2, hkm, hqe, hsp, hlim, heq => by
    simp only [checkLastSqExp] at hchk
    have hqe_le : qe ≤ q ^ m := by rw [hqe]; exact Nat.pow_le_pow_right hq.pos hkm
    have hlim_cur : w * qe < LIMIT := by
      have : w * qe ≤ w * q ^ m := Nat.mul_le_mul_left w hqe_le
      omega
    rw [if_neg (by omega)] at hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hqe, hsp] at hchk
      have : (s * sigma 1 (q ^ k) == 2 * w * q ^ k + E) = true := by
        rw [beq_iff_eq]; linarith
      rw [if_pos this] at hchk
      simp at hchk
    · by_cases hif : (s * sp == 2 * w * qe + E) = true
      · rw [if_pos hif] at hchk; simp at hchk
      · rw [if_neg hif] at hchk
        exact checkLastSqExp_sound (k := k + 1) hchk hq (by omega) (by omega)
          (by rw [hqe, pow_succ]) (by rw [hsp, sigma_prime_pow_succ hq]) hlim heq

lemma checkLastSq_sound {n E w q m : ℕ} {chosenS : List ℕ}
    (hn_lim : n < LIMIT) (hsig_n : sigma 1 n = 2 * n + E)
    (hq : q.Prime) (hqo : Odd q) (hm : 2 ≤ m)
    (hqw : ¬ q ∣ w) (hn_eq : n = w * q ^ m)
    (hchS : ∀ sg ∈ chosenS, sg ∣ sigma 1 w) :
    ∀ {ps : List ℕ} {lo : ℕ},
      checkLastSq E chosenS w (sigma 1 w) ps = true →
      SuffixComplete lo ps →
      lo ≤ q →
      False
  | [], _, hchk, _, _ => by simp [checkLastSq] at hchk
  | p :: rest, lo, hchk, hsuf, hloq => by
    simp only [checkLastSq] at hchk
    have hp_le_q : p ≤ q := by
      by_cases h449 : q ≤ 449
      · have hmem := hsuf.2.2.2 q hq hqo hloq h449
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
      · have := (hsuf.2.2.1 p (by simp)).2; omega
    have hlim_cur : w * p * p < LIMIT := by
      have hp2 : p * p ≤ q ^ m := by
        calc p * p ≤ q * q := Nat.mul_le_mul hp_le_q hp_le_q
          _ = q ^ 2 := (sq q).symm
          _ ≤ q ^ m := Nat.pow_le_pow_right hq.pos hm
      have : w * p * p ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : p = q
    · subst heq
      have hcop : Nat.Coprime w (p ^ m) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right m
      have hsn : sigma 1 n = sigma 1 w * sigma 1 (p ^ m) := by
        rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
      have hsw_dvd : sigma 1 w ∣ sigma 1 n := hsn ▸ dvd_mul_right _ _
      have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) w
      have hnot_chS : (E % p != 0 && chosenS.any (fun sg => sg % p == 0)) = false := by
        rw [Bool.eq_false_iff]; intro hc
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hc
        obtain ⟨hEp, sg, hsg, hmod⟩ := hc
        have hp_dvd_sn : p ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod).trans ((hchS sg hsg).trans hsw_dvd)
        rw [hsig_n] at hp_dvd_sn
        have hp_dvd_E : p ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hpn 2)).mp hp_dvd_sn
        exact hEp (Nat.mod_eq_zero_of_dvd hp_dvd_E)
      rw [hnot_chS] at hokCur
      simp only [Bool.false_eq_true, ite_false] at hokCur
      have hs2 : p * p + p + 1 = sigma 1 (p ^ 2) := by
        have h1 : sigma 1 (p ^ 1) = p + 1 := sigma_one_prime_pow_one hq
        rw [sigma_prime_pow_succ hq 1, h1]; ring
      exact checkLastSqExp_sound hokCur hq le_rfl hm (sq p).symm hs2
        (hn_eq ▸ hn_lim) (by rw [← hsn, hsig_n, hn_eq])
    · exact checkLastSq_sound hn_lim hsig_n hq hqo hm hqw hn_eq hchS hnext
        (suffixComplete_cons hsuf) (by omega)

lemma checkLast2Exp1_sound {n E w q r : ℕ}
    (hn_lim : n < LIMIT) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E) (hE_pos : 0 < E)
    (hw_pos : 0 < w)
    (hq : q.Prime) (hqo : Odd q) (hr : r.Prime) (hqr : q < r)
    (hqw : ¬ q ∣ w) (hrw : ¬ r ∣ w)
    (hn_eq : n = w * (q * r)) :
    ∀ {ps : List ℕ} {lo : ℕ},
      checkLast2Exp1 E w (sigma 1 w) ps = true →
      SuffixComplete lo ps →
      lo ≤ q →
      False
  | [], _, hchk, _, _ => by simp [checkLast2Exp1] at hchk
  | p :: rest, lo, hchk, hsuf, hloq => by
    simp only [checkLast2Exp1] at hchk
    have hp_le_q : p ≤ q := by
      by_cases h449 : q ≤ 449
      · have hmem := hsuf.2.2.2 q hq hqo hloq h449
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
      · have := (hsuf.2.2.1 p (by simp)).2; omega
    have hlim_cur : w * p * p < LIMIT := by
      have hp2 : p * p ≤ q * r := Nat.mul_le_mul hp_le_q (le_trans hp_le_q hqr.le)
      have : w * p * p ≤ n := by rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hp2
      omega
    rw [if_neg (by omega)] at hchk
    have hcop_qr : Nat.Coprime q r := (Nat.coprime_primes hq hr).mpr (Nat.ne_of_lt hqr)
    have hcop_w : Nat.Coprime w (q * r) :=
      Nat.Coprime.mul_right (hq.coprime_iff_not_dvd.mpr hqw).symm (hr.coprime_iff_not_dvd.mpr hrw).symm
    have hsn : sigma 1 n = sigma 1 w * ((q + 1) * (r + 1)) := by
      have hsq : sigma 1 q = q + 1 := by simpa using sigma_one_prime_pow_one hq
      have hsr : sigma 1 r = r + 1 := by simpa using sigma_one_prime_pow_one hr
      rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
        isMultiplicative_sigma.map_mul_of_coprime hcop_qr, hsq, hsr]
    have hab_cur : 2 * w * p * p < sigma 1 w * (p + 1) * (p + 1) := by
      have hab_qr : 2 * w * (q * r) < sigma 1 w * ((q + 1) * (r + 1)) := by
        rw [← hsn, hsig_n, hn_eq]; linarith
      have h1 : (q + 1) * p ≤ (p + 1) * q := by nlinarith
      have h2 : (r + 1) * p ≤ (p + 1) * r := by nlinarith
      have h3 : (q + 1) * (r + 1) * (p * p) ≤ (p + 1) * (p + 1) * (q * r) := by
        calc (q + 1) * (r + 1) * (p * p) = ((q + 1) * p) * ((r + 1) * p) := by ring
          _ ≤ ((p + 1) * q) * ((p + 1) * r) := Nat.mul_le_mul h1 h2
          _ = (p + 1) * (p + 1) * (q * r) := by ring
      have hp_pos : 0 < p := by have := (hsuf.2.2.1 p (by simp)).1; have := hsuf.1; omega
      have h4 : 2 * w * p * p * (q * r) < sigma 1 w * (p + 1) * (p + 1) * (q * r) := by
        calc 2 * w * p * p * (q * r) = (2 * w * (q * r)) * (p * p) := by ring
          _ < (sigma 1 w * ((q + 1) * (r + 1))) * (p * p) :=
              Nat.mul_lt_mul_of_pos_right hab_qr (Nat.mul_pos hp_pos hp_pos)
          _ = sigma 1 w * ((q + 1) * (r + 1) * (p * p)) := by ring
          _ ≤ sigma 1 w * ((p + 1) * (p + 1) * (q * r)) := Nat.mul_le_mul_left _ h3
          _ = sigma 1 w * (p + 1) * (p + 1) * (q * r) := by ring
      exact (Nat.mul_lt_mul_right (Nat.mul_pos hq.pos hr.pos)).mp h4
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases heq : p = q
    · subst heq
      have hwq_pdiv : w * p ∈ n.properDivisors := by
        refine Nat.mem_properDivisors.mpr ⟨⟨r, by rw [hn_eq]; ring⟩, ?_⟩
        rw [hn_eq, ← mul_assoc]
        have hr1 : 1 < r := hr.one_lt
        simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hr1 (Nat.mul_pos hw_pos hq.pos)
      have hwq_def : sigma 1 (w * p) < 2 * (w * p) := by
        have hd := hprim (w * p) hwq_pdiv
        unfold Nat.Deficient at hd
        rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
        omega
      have hsig_wp : sigma 1 (w * p) = sigma 1 w * (p + 1) := by
        have hsp : sigma 1 p = p + 1 := by simpa using sigma_one_prime_pow_one hq
        rw [isMultiplicative_sigma.map_mul_of_coprime (hq.coprime_iff_not_dvd.mpr hqw).symm, hsp]
      rw [hsig_wp] at hwq_def
      have hlt : sigma 1 w * (p + 1) < 2 * w * p := by linarith
      rw [if_pos hlt] at hokCur
      set sq1 := sigma 1 w * (p + 1)
      set D1 := 2 * w * p - sq1
      have hD1_pos : 0 < D1 := by omega
      have hD1r : D1 * r + E = sq1 := by
        have heq_n : sq1 * (r + 1) = 2 * w * p * r + E := by
          have : sigma 1 n = sq1 * (r + 1) := by rw [hsn]; dsimp only [sq1]; ring
          rw [this, hn_eq] at hsig_n; linarith
        dsimp only [D1]
        zify [hlt.le] at heq_n ⊢
        nlinarith
      have hsq1_gt_E : E < sq1 := by nlinarith
      have hmod : (sq1 - E) % D1 = 0 := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_mod_left]
      have hdiv : (sq1 - E) / D1 = r := by
        have : sq1 - E = r * D1 := by rw [mul_comm]; omega
        rw [this, Nat.mul_div_cancel _ hD1_pos]
      have hcond : (decide (sq1 > E) && ((sq1 - E) % D1 == 0)) = true := by
        simp [hsq1_gt_E, hmod]
      rw [if_pos hcond] at hokCur
      have hwpr : w * p * r < LIMIT := by rw [hn_eq, ← mul_assoc] at hn_lim; exact hn_lim
      simp [hdiv, hqr, hwpr] at hokCur
    · exact checkLast2Exp1_sound hn_lim hprim hsig_n hE_pos hw_pos hq hqo hr hqr hqw hrw hn_eq
        hnext (suffixComplete_cons hsuf) (by omega)

lemma dfsSmallEExp_sound {E q remMin w s m : ℕ} {chosenP : List ℕ}
    {recurse : ℕ → ℕ → ℕ → Bool} :
    ∀ {expFuel k qe sp : ℕ},
      dfsSmallEExp E q remMin w s chosenP recurse qe sp expFuel = true →
      q.Prime → 1 ≤ k → k ≤ m →
      qe = q ^ k → sp = sigma 1 (q ^ k) →
      w * q ^ m * remMin < LIMIT →
      (∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (q ^ m)) →
      s * sigma 1 (q ^ m) < 2 * (w * q ^ m) →
      (recurse (w * q ^ m) (s * sigma 1 (q ^ m)) (sigma 1 (q ^ m)) = true → False) →
      False
  | 0, _, _, _, hchk, _, _, _, _, _, _, _, _, _ => by simp [dfsSmallEExp] at hchk
  | expFuel + 1, k, qe, sp, hchk, hq, hk1, hkm, hqe, hsp, hlim, hforb, hdef, hrec => by
    simp only [dfsSmallEExp] at hchk
    have hqe_le : qe ≤ q ^ m := by rw [hqe]; exact Nat.pow_le_pow_right hq.pos hkm
    have hlim_cur : w * qe * remMin < LIMIT := by
      have : w * qe * remMin ≤ w * q ^ m * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left w hqe_le)
      omega
    rw [if_neg (by omega)] at hchk
    obtain ⟨hokCur, hnext⟩ := Bool.and_eq_true_iff.mp hchk
    by_cases hkeq : k = m
    · subst hkeq
      rw [hqe, hsp] at hokCur
      have h2 : (chosenP.any (fun r => E % r != 0 && sigma 1 (q ^ k) % r == 0)) = false := by
        rw [Bool.eq_false_iff]
        intro hany
        obtain ⟨r, hr, hcond⟩ := List.any_eq_true.mp hany
        simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hcond
        exact hforb r hr hcond.1 (Nat.dvd_of_mod_eq_zero hcond.2)
      rw [h2] at hokCur
      simp only [Bool.false_eq_true, ite_false] at hokCur
      rw [if_neg (by linarith)] at hokCur
      exact hrec hokCur
    · have hklt : k + 1 ≤ m := by omega
      have hqe' : qe * q = q ^ (k + 1) := by rw [hqe, pow_succ]
      have hsp' : sp * q + 1 = sigma 1 (q ^ (k + 1)) := by rw [hsp, ← sigma_prime_pow_succ hq]
      exact dfsSmallEExp_sound hnext hq (by omega) hklt hqe' hsp' hlim hforb hdef hrec

lemma sigma_pow_list_exp1_eq {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ p ∈ l, p.Prime ∧ f p = 1) →
      sigma 1 (l.map (fun p => p ^ f p)).prod = (l.map (· + 1)).prod
  | [], _, _ => by simp
  | a :: as, hpw, hpr => by
    obtain ⟨ha_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hap, haf⟩ := hpr a (by simp)
    have hcop : Nat.Coprime (a ^ f a) (as.map (fun p => p ^ f p)).prod := by
      apply coprime_list_prod_right
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hrp := (hpr r (by simp [hr])).1
      exact ((Nat.coprime_primes hap hrp).mpr (Nat.ne_of_lt (ha_lt r hr))).pow _ _
    simp only [List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop, haf, sigma_one_prime_pow_one hap,
      sigma_pow_list_exp1_eq hpw' (fun p hp => hpr p (by simp [hp]))]

lemma dfsSmallE_sound {n E : ℕ} {forb req : List ℕ} {f : ℕ → ℕ}
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hE_pos : 0 < E) (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hreq_n : ∀ r ∈ req, r.Prime ∧ r ∣ n) :
    ∀ {ps : List ℕ} {left lo w : ℕ} {chosenP chosenS rem : List ℕ},
      dfsSmallE E forb req ps left w (sigma 1 w) chosenP chosenS = true →
      SuffixComplete lo ps →
      rem.Pairwise (· < ·) →
      (∀ p ∈ rem, p.Prime ∧ Odd p ∧ lo ≤ p ∧ 1 ≤ f p) →
      rem.length = left →
      0 < w →
      (∀ p ∈ rem, ¬ p ∣ w) →
      (∀ p, p.Prime → p ∣ w → p < lo) →
      (∀ r ∈ chosenP, r ∣ w) →
      (∀ sg ∈ chosenS, sg ∣ sigma 1 w) →
      n = w * (rem.map (fun p => p ^ f p)).prod →
      False := by
  intro ps
  induction ps with
  | nil =>
    intro left lo w chosenP chosenS rem hchk
    cases left <;> simp [dfsSmallE] at hchk
  | cons q rest ih =>
    intro left
    match left with
    | 0 =>
      intro _ _ _ _ _ hchk _ _ _ _ _ _ _ _ _ _
      simp [dfsSmallE] at hchk
    | 1 =>
      intro lo w chosenP chosenS rem hchk hsuf hrem_pw hrem_pr hrem_len hw_pos hrem_nd _ _ hchS hn_eq
      clear ih
      revert hchk hsuf; generalize q = pmin; generalize rest = ps'; intro hchk hsuf
      cases rem with
      | nil => simp at hrem_len
      | cons q rest =>
        cases rest with
        | cons _ _ => simp at hrem_len
        | nil =>
          simp only [List.map_singleton, List.prod_singleton] at hn_eq
          obtain ⟨hq, hqo, hqlo, hqf⟩ := hrem_pr q (by simp)
          have hqw : ¬ q ∣ w := hrem_nd q (by simp)
          have hw_pdiv : w ∈ n.properDivisors := by
            refine Nat.mem_properDivisors.mpr ⟨hn_eq ▸ dvd_mul_right w _, ?_⟩
            rw [hn_eq]
            have h1 : 1 < q ^ f q := one_lt_pow₀ hq.one_lt (by omega)
            simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left h1 hw_pos
          have hw_def : sigma 1 w < 2 * w := by
            have hd := hprim w hw_pdiv
            unfold Nat.Deficient at hd
            rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
            omega
          have hpmin_le_q : pmin ≤ q := by
            by_cases h449 : q ≤ 449
            · have hmem := hsuf.2.2.2 q hq hqo hqlo h449
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hsuf.2.1).1 q hrest).le
            · have := (hsuf.2.2.1 pmin (by simp)).2; omega
          have hpmin_ge7 : 7 ≤ pmin := le_trans hsuf.1 (hsuf.2.2.1 pmin (by simp)).1
          have hw_pmin_lt : w * pmin < LIMIT := by
            have h1 : pmin ≤ q ^ f q := le_trans hpmin_le_q (Nat.le_self_pow (by omega) q)
            have h2 : w * pmin ≤ n := hn_eq ▸ Nat.mul_le_mul_left w h1
            omega
          have hab_pmin : 2 * w * (pmin - 1) < sigma 1 w * pmin := by
            have hab1 := abundancy_bound_split ha hw_pos hrem_pw
              (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.2.2⟩) hrem_nd (by simp)
              (by simpa using hn_eq)
            simp only [List.map_singleton, List.prod_singleton] at hab1
            have hstep : q * (pmin - 1) ≤ (q - 1) * pmin := by
              zify [show 1 ≤ pmin by omega, show 1 ≤ q by omega]
              nlinarith
            have h1 : 2 * w * (pmin - 1) * q < sigma 1 w * pmin * q := by
              calc 2 * w * (pmin - 1) * q = 2 * w * (q * (pmin - 1)) := by ring
                _ ≤ 2 * w * ((q - 1) * pmin) := Nat.mul_le_mul_left (2 * w) hstep
                _ = (2 * w * (q - 1)) * pmin := by ring
                _ < (sigma 1 w * q) * pmin := Nat.mul_lt_mul_of_pos_right hab1 (by omega)
                _ = sigma 1 w * pmin * q := by ring
            exact (Nat.mul_lt_mul_right hq.pos).mp h1
          simp only [dfsSmallE] at hchk
          rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)] at hchk
          obtain ⟨hok1, hok2⟩ := Bool.and_eq_true_iff.mp hchk
          by_cases he1 : f q = 1
          · have hcop : Nat.Coprime w (q ^ 1) := ((hq.coprime_iff_not_dvd.mpr hqw).symm).pow_right 1
            have hsn : sigma 1 n = sigma 1 w * (q + 1) := by
              rw [hn_eq, he1, isMultiplicative_sigma.map_mul_of_coprime hcop, sigma_one_prime_pow_one hq]
            rw [hsn, hn_eq, he1, pow_one] at hsig_n
            set D := 2 * w - sigma 1 w
            have hD_pos : 0 < D := by omega
            have hDq_eq : D * q + E = sigma 1 w := by
              dsimp only [D]; zify [hw_def.le] at hsig_n ⊢; nlinarith
            have hsE : E < sigma 1 w := by nlinarith
            have hmod : (sigma 1 w - E) % D = 0 := by
              have : sigma 1 w - E = q * D := by rw [mul_comm]; omega
              rw [this, Nat.mul_mod_left]
            have hdiv : (sigma 1 w - E) / D = q := by
              have : sigma 1 w - E = q * D := by rw [mul_comm]; omega
              rw [this, Nat.mul_div_cancel _ hD_pos]
            have hwq : w * q < LIMIT := by rw [hn_eq, he1, pow_one] at hn_lim; exact hn_lim
            have hcond : (decide (sigma 1 w > E) && ((sigma 1 w - E) % D == 0)) = true := by
              simp [hsE, hmod]
            rw [if_pos hcond] at hok1
            simp [hdiv, hpmin_le_q, hwq] at hok1
          · have hge2 : 2 ≤ f q := by omega
            have hlim2 : w * pmin * pmin < LIMIT := by
              have hq2 : pmin * pmin ≤ q ^ f q := by
                calc pmin * pmin ≤ q * q := Nat.mul_le_mul hpmin_le_q hpmin_le_q
                  _ = q ^ 2 := (sq q).symm
                  _ ≤ q ^ f q := Nat.pow_le_pow_right hq.pos hge2
              have : w * pmin * pmin ≤ n := by
                rw [hn_eq, mul_assoc]; exact Nat.mul_le_mul_left w hq2
              omega
            rw [if_pos hlim2] at hok2
            exact checkLastSq_sound hn_lim hsig_n hq hqo hge2 hqw hn_eq hchS hok2 hsuf hqlo
    | left + 2 =>
      intro lo w chosenP chosenS rem hchk hsuf hrem_pw hrem_pr hrem_len hw_pos hrem_nd hw_lt hchP hchS hn_eq
      simp only [dfsSmallE] at hchk
      have hlen_ge : ¬ (q :: rest).length < left + 2 := by
        intro hlt; rw [if_pos hlt] at hchk; simp at hchk
      rw [if_neg hlen_ge] at hchk
      by_cases hlast2 : isLast2Exp1 left w q rest = true
      · rw [if_pos hlast2] at hchk
        simp only [isLast2Exp1, Bool.and_eq_true, beq_iff_eq] at hlast2
        obtain ⟨rfl, hr_cond⟩ := hlast2
        cases rest with
        | nil => simp at hr_cond
        | cons r0 rest0 =>
          simp only [decide_eq_true_eq] at hr_cond
          rcases rem with _ | ⟨q1, _ | ⟨q2, _ | _⟩⟩ <;> try (simp at hrem_len)
          obtain ⟨hq1_lt, hrem2_pw⟩ := List.pairwise_cons.mp hrem_pw
          have hq12 : q1 < q2 := hq1_lt q2 (by simp)
          obtain ⟨hq1p, hq1o, hq1lo, hq1f⟩ := hrem_pr q1 (by simp)
          obtain ⟨hq2p, hq2o, hq2lo, hq2f⟩ := hrem_pr q2 (by simp)
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by simp)
          simp only [List.length_cons, List.length_nil, Nat.zero_add, List.take_succ_cons, List.take_zero] at hf2
          have hq_le_q1 : q ≤ q1 := (List.forall₂_cons.mp hf2).1
          have hr0_le_q2 : r0 ≤ q2 := (List.forall₂_cons.mp (List.forall₂_cons.mp hf2).2).1
          have hfq1 : f q1 = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ f q1 := by omega
            have hle1 : q * q ≤ q1 ^ f q1 := by
              calc q * q ≤ q1 * q1 := Nat.mul_le_mul hq_le_q1 hq_le_q1
                _ = q1 ^ 2 := (sq q1).symm
                _ ≤ q1 ^ f q1 := Nat.pow_le_pow_right hq1p.pos hge2
            have hle2 : r0 ≤ q2 ^ f q2 := le_trans hr0_le_q2 (Nat.le_self_pow (by omega) q2)
            have htot : w * q * q * r0 ≤ n := by
              rw [hn_eq]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              calc w * q * q * r0 = w * ((q * q) * r0) := by ring
                _ ≤ w * (q1 ^ f q1 * q2 ^ f q2) := Nat.mul_le_mul_left w (Nat.mul_le_mul hle1 hle2)
            omega
          have hfq2 : f q2 = 1 := by
            by_contra hne1
            have hge2 : 2 ≤ f q2 := by omega
            have hle1 : q ≤ q1 ^ f q1 := le_trans hq_le_q1 (Nat.le_self_pow (by omega) q1)
            have hle2 : q * r0 ≤ q2 ^ f q2 := by
              have hqr0 : q ≤ q2 := le_trans hq_le_q1 hq12.le
              calc q * r0 ≤ q2 * q2 := Nat.mul_le_mul hqr0 hr0_le_q2
                _ = q2 ^ 2 := (sq q2).symm
                _ ≤ q2 ^ f q2 := Nat.pow_le_pow_right hq2p.pos hge2
            have htot : w * q * q * r0 ≤ n := by
              rw [hn_eq]
              simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
              calc w * q * q * r0 = w * (q * (q * r0)) := by ring
                _ ≤ w * (q1 ^ f q1 * q2 ^ f q2) := Nat.mul_le_mul_left w (Nat.mul_le_mul hle1 hle2)
            omega
          have hn_eq2 : n = w * (q1 * q2) := by
            simpa [hfq1, hfq2] using hn_eq
          exact checkLast2Exp1_sound hn_lim hprim hsig_n hE_pos hw_pos hq1p hq1o hq2p hq12
            (hrem_nd q1 (by simp)) (hrem_nd q2 (by simp)) hn_eq2 hchk hsuf hq1lo
      · rw [if_neg hlast2] at hchk
        simp only [listProdDen_eq, listProdNumExp1_eq] at hchk
        have hlim_not : ¬ w * ((q :: rest).take (left + 2)).prod ≥ LIMIT := by
          intro hlim_cut
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
          rw [hrem_len] at hf2
          have hmp_le := prod_le_of_forall2 hf2
          have hrem_le : rem.prod ≤ (rem.map (fun p => p ^ f p)).prod :=
            list_prod_le_pow_prod (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩)
          have htot : w * ((q :: rest).take (left + 2)).prod ≤ n := by
            rw [hn_eq]; exact Nat.mul_le_mul_left w (le_trans hmp_le hrem_le)
          omega
        rw [if_neg hlim_not] at hchk
        have hab_not : ¬ sigma 1 w * ((q :: rest).take (left + 2)).prod ≤
            2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod := by
          intro hab_cut
          have hrem_ne : rem ≠ [] := by intro h; rw [h] at hrem_len; simp at hrem_len
          have hab := abundancy_bound_split ha hw_pos hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.2.2⟩) hrem_nd hrem_ne hn_eq
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
          rw [hrem_len] at hf2
          have hcross := cross_le_of_forall2 hf2 (fun b hb => by
            have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
            have := hsuf.1; omega)
          have hmd_pos : 0 < (((q :: rest).take (left + 2)).map (· - 1)).prod := by
            apply List.prod_pos
            intro x hx
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
            have := hsuf.1; omega
          have hrem_den_pos : 0 < (rem.map (· - 1)).prod := by
            apply List.prod_pos
            intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            have := (hrem_pr r hr).1.two_le; omega
          have h1 : 2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod * (rem.map (· - 1)).prod <
              sigma 1 w * ((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod := by
            calc 2 * w * (((q :: rest).take (left + 2)).map (· - 1)).prod * (rem.map (· - 1)).prod
                = (2 * w * (rem.map (· - 1)).prod) * (((q :: rest).take (left + 2)).map (· - 1)).prod := by ring
              _ < (sigma 1 w * rem.prod) * (((q :: rest).take (left + 2)).map (· - 1)).prod :=
                  Nat.mul_lt_mul_of_pos_right hab hmd_pos
              _ = sigma 1 w * (rem.prod * (((q :: rest).take (left + 2)).map (· - 1)).prod) := by ring
              _ ≤ sigma 1 w * (((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod) :=
                  Nat.mul_le_mul_left _ hcross
              _ = sigma 1 w * ((q :: rest).take (left + 2)).prod * (rem.map (· - 1)).prod := by ring
          have h2 := (Nat.mul_lt_mul_right hrem_den_pos).mp h1
          omega
        rw [if_neg hab_not] at hchk
        have hexp1_not : ¬ (decide (w * q * ((q :: rest).take (left + 2)).prod ≥ LIMIT) &&
            decide (sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod ≤
              2 * w * ((q :: rest).take (left + 2)).prod)) = true := by
          intro hcond
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          obtain ⟨hlim_sq, hab_exp1⟩ := hcond
          have hf2 := forall2_take_of_suffixComplete hsuf hrem_pw
            (fun p hp => ⟨(hrem_pr p hp).1, (hrem_pr p hp).2.1, (hrem_pr p hp).2.2.1⟩) (by omega)
          rw [hrem_len] at hf2
          have hmp_le := prod_le_of_forall2 hf2
          have hall_exp1 : ∀ p ∈ rem, f p = 1 := by
            intro p hp
            by_contra hne1
            have hge2 : 2 ≤ f p := by have := (hrem_pr p hp).2.2.2; omega
            have hq_le_p : q ≤ p := by
              have hqlo : lo ≤ p := (hrem_pr p hp).2.2.1
              by_cases h449 : p ≤ 449
              · have hmem := hsuf.2.2.2 p (hrem_pr p hp).1 (hrem_pr p hp).2.1 hqlo h449
                rcases List.mem_cons.mp hmem with rfl | hrest
                · exact le_rfl
                · exact ((List.pairwise_cons.mp hsuf.2.1).1 p hrest).le
              · have := (hsuf.2.2.1 q (by simp)).2; omega
            have hpow_ge : p * rem.prod ≤ (rem.map (fun x => x ^ f x)).prod := by
              have haux : ∀ l : List ℕ, (∀ x ∈ l, 1 ≤ x ∧ 1 ≤ f x) → p ∈ l → 2 ≤ f p →
                  p * l.prod ≤ (l.map (fun x => x ^ f x)).prod := by
                intro l hl hpl hfp2
                induction l with
                | nil => simp at hpl
                | cons a as ih =>
                  simp only [List.prod_cons, List.map_cons]
                  rcases List.mem_cons.mp hpl with rfl | hmem
                  · have h1 : p * p ≤ p ^ f p := by
                      calc p * p = p ^ 2 := (sq p).symm
                        _ ≤ p ^ f p := Nat.pow_le_pow_right (hl p (by simp)).1 hfp2
                    have h2 := list_prod_le_pow_prod (f := f) (l := as) (fun x hx => hl x (by simp [hx]))
                    calc p * (p * as.prod) = (p * p) * as.prod := by ring
                      _ ≤ p ^ f p * (as.map (fun x => x ^ f x)).prod := Nat.mul_le_mul h1 h2
                  · have h1 : a ≤ a ^ f a := Nat.le_self_pow (by have := (hl a (by simp)).2; omega) a
                    have h2 := ih (fun x hx => hl x (by simp [hx])) hmem
                    calc p * (a * as.prod) = a * (p * as.prod) := by ring
                      _ ≤ a ^ f a * (as.map (fun x => x ^ f x)).prod := Nat.mul_le_mul h1 h2
              exact haux rem (fun x hx => ⟨(hrem_pr x hx).1.pos, (hrem_pr x hx).2.2.2⟩) hp hge2
            have htot : w * q * ((q :: rest).take (left + 2)).prod ≤ n := by
              rw [hn_eq]
              calc w * q * ((q :: rest).take (left + 2)).prod
                  = w * (q * ((q :: rest).take (left + 2)).prod) := by ring
                _ ≤ w * (p * rem.prod) := Nat.mul_le_mul_left w (Nat.mul_le_mul hq_le_p hmp_le)
                _ ≤ w * (rem.map (fun x => x ^ f x)).prod := Nat.mul_le_mul_left w hpow_ge
            omega
          have hcop_w : Nat.Coprime w (rem.map (fun p => p ^ f p)).prod := by
            apply coprime_list_prod_right
            intro x hx
            obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
            exact ((hrem_pr r hr).1.coprime_iff_not_dvd.mpr (hrem_nd r hr)).symm.pow_right _
          have hrem_eq_prod : (rem.map (fun p => p ^ f p)).prod = rem.prod := by
            have : rem.map (fun p => p ^ f p) = rem.map id :=
              List.map_congr_left (fun p hp => by simp [hall_exp1 p hp])
            rw [this, List.map_id]
          have hsig_rem : sigma 1 (rem.map (fun p => p ^ f p)).prod = (rem.map (· + 1)).prod :=
            sigma_pow_list_exp1_eq hrem_pw (fun p hp => ⟨(hrem_pr p hp).1, hall_exp1 p hp⟩)
          have hab_rem : 2 * w * rem.prod < sigma 1 w * (rem.map (· + 1)).prod := by
            have h1 := Nat.abundant_iff_sum_divisors.mp ha
            rw [← sigma_one_apply, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_w,
              hsig_rem, hrem_eq_prod] at h1
            linarith
          have hcross := cross_succ_le_of_forall2 hf2
          have hmp_pos : 0 < ((q :: rest).take (left + 2)).prod := by
            apply List.prod_pos
            intro b hb
            have := (hsuf.2.2.1 b (List.mem_of_mem_take hb)).1
            have := hsuf.1; omega
          have hrem_pos : 0 < rem.prod := List.prod_pos (fun r hr => (hrem_pr r hr).1.pos)
          have h1 : 2 * w * ((q :: rest).take (left + 2)).prod * rem.prod <
              sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod := by
            calc 2 * w * ((q :: rest).take (left + 2)).prod * rem.prod
                = (2 * w * rem.prod) * ((q :: rest).take (left + 2)).prod := by ring
              _ < (sigma 1 w * (rem.map (· + 1)).prod) * ((q :: rest).take (left + 2)).prod :=
                  Nat.mul_lt_mul_of_pos_right hab_rem hmp_pos
              _ = sigma 1 w * ((rem.map (· + 1)).prod * ((q :: rest).take (left + 2)).prod) := by ring
              _ ≤ sigma 1 w * ((((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod) :=
                  Nat.mul_le_mul_left _ hcross
              _ = sigma 1 w * (((q :: rest).take (left + 2)).map (· + 1)).prod * rem.prod := by ring
          have h2 := (Nat.mul_lt_mul_right hrem_pos).mp h1
          omega
        rw [if_neg hexp1_not] at hchk
        obtain ⟨hskip, htake⟩ := Bool.and_eq_true_iff.mp hchk
        cases rem with
        | nil => simp at hrem_len
        | cons h rem' =>
          obtain ⟨hh_lt, hrem'_pw⟩ := List.pairwise_cons.mp hrem_pw
          obtain ⟨hhp, hho, hhlo, hhf⟩ := hrem_pr h (by simp)
          have hq_le_h : q ≤ h := by
            by_cases h449 : h ≤ 449
            · have hmem := hsuf.2.2.2 h hhp hho hhlo h449
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hsuf.2.1).1 h hrest).le
            · have := (hsuf.2.2.1 q (by simp)).2; omega
          by_cases heq : h = q
          · subst heq
            have hqn : h ∣ n := by
              rw [hn_eq, List.map_cons, List.prod_cons]
              exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self h (by omega)) _) _
            have hcop_w_tail : Nat.Coprime w (h ^ f h * (rem'.map (fun p => p ^ f p)).prod) := by
              apply Nat.Coprime.mul_right
              · exact ((hhp.coprime_iff_not_dvd.mpr (hrem_nd h (by simp))).symm).pow_right _
              · apply coprime_list_prod_right
                intro x hx
                obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
                exact (((hrem_pr r (by simp [hr])).1.coprime_iff_not_dvd.mpr
                  (hrem_nd r (by simp [hr]))).symm).pow_right _
            have hsw_dvd_sn : sigma 1 w ∣ sigma 1 n := by
              rw [hn_eq, List.map_cons, List.prod_cons, isMultiplicative_sigma.map_mul_of_coprime hcop_w_tail]
              exact dvd_mul_right _ _
            have hnot_forb : forb.contains h = false := by
              rw [Bool.eq_false_iff]; intro hm
              exact hforb_n h (List.contains_iff_mem.mp hm) hqn
            have hnot_chS : (E % h != 0 && chosenS.any (fun sg => sg % h == 0)) = false := by
              rw [Bool.eq_false_iff]; intro hc
              simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, List.any_eq_true, beq_iff_eq] at hc
              obtain ⟨hEh, sg, hsg, hmod⟩ := hc
              have hsg_dvd_sn : sg ∣ sigma 1 n := (hchS sg hsg).trans hsw_dvd_sn
              have hh_dvd_sn : h ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hmod).trans hsg_dvd_sn
              rw [hsig_n] at hh_dvd_sn
              have hh_dvd_E : h ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hqn 2)).mp hh_dvd_sn
              exact hEh (Nat.mod_eq_zero_of_dvd hh_dvd_E)
            rw [hnot_forb, hnot_chS] at htake
            simp only [Bool.or_self, Bool.false_eq_true, ite_false] at htake
            have hrem'_pr : ∀ p ∈ rem', p.Prime ∧ Odd p ∧ h + 1 ≤ p ∧ 1 ≤ f p := by
              intro p hp
              obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
              exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
            have hremMin_le : (rest.take (left + 1)).prod ≤
                (rem'.map (fun p => p ^ f p)).prod := by
              have hf2 := forall2_take_of_suffixComplete (suffixComplete_cons hsuf) hrem'_pw
                (fun p hp => ⟨(hrem'_pr p hp).1, (hrem'_pr p hp).2.1, (hrem'_pr p hp).2.2.1⟩)
                (by simp at hlen_ge hrem_len; omega)
              have hlen' : rem'.length = left + 1 := by simp at hrem_len; omega
              rw [hlen'] at hf2
              exact le_trans (prod_le_of_forall2 hf2)
                (list_prod_le_pow_prod (fun x hx => ⟨(hrem'_pr x hx).1.pos, (hrem'_pr x hx).2.2.2⟩))
            have hlim_exp : w * h ^ f h * (rest.take (left + 1)).prod < LIMIT := by
              have h1 : w * h ^ f h * (rest.take (left + 1)).prod ≤ n := by
                rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]
                exact Nat.mul_le_mul_left (w * h ^ f h) hremMin_le
              omega
            have hcop_wh : Nat.Coprime w (h ^ f h) :=
              ((hhp.coprime_iff_not_dvd.mpr (hrem_nd h (by simp))).symm).pow_right _
            have hcop_wh_rem' : Nat.Coprime (w * h ^ f h) (rem'.map (fun p => p ^ f p)).prod := by
              apply coprime_list_prod_right
              intro x hx
              obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
              have hrp := (hrem'_pr r hr).1
              apply Nat.Coprime.mul_left
              · exact (hrp.coprime_iff_not_dvd.mpr (hrem_nd r (by simp [hr]))).symm.pow_right _
              · exact ((Nat.coprime_primes hhp hrp).mpr (Nat.ne_of_lt (hh_lt r hr))).pow _ _
            have hswh : sigma 1 (w * h ^ f h) = sigma 1 w * sigma 1 (h ^ f h) :=
              isMultiplicative_sigma.map_mul_of_coprime hcop_wh
            have hsn_split : sigma 1 n = sigma 1 (w * h ^ f h) * sigma 1 (rem'.map (fun p => p ^ f p)).prod := by
              rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc,
                isMultiplicative_sigma.map_mul_of_coprime hcop_wh_rem']
            have hsp_forb : ∀ r ∈ chosenP, E % r ≠ 0 → ¬ r ∣ sigma 1 (h ^ f h) := by
              intro r hr hEr hdvd
              have hr_dvd_n : r ∣ n := (hchP r hr).trans (hn_eq ▸ dvd_mul_right w _)
              have hr_dvd_sn : r ∣ sigma 1 n :=
                hdvd.trans ((dvd_mul_left _ _).trans (hswh ▸ (hsn_split ▸ dvd_mul_right _ _)))
              rw [hsig_n] at hr_dvd_sn
              have hr_dvd_E : r ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right hr_dvd_n 2)).mp hr_dvd_sn
              exact hEr (Nat.mod_eq_zero_of_dvd hr_dvd_E)
            have hdef_wh : sigma 1 w * sigma 1 (h ^ f h) < 2 * (w * h ^ f h) := by
              rw [← hswh]
              have hrem'_gt1 : 1 < (rem'.map (fun p => p ^ f p)).prod := by
                cases rem' with
                | nil => simp at hrem_len
                | cons r rs =>
                  simp only [List.map_cons, List.prod_cons]
                  have ⟨hrp, _, _, hrf⟩ := hrem'_pr r (by simp)
                  have h1 : 1 < r ^ f r := one_lt_pow₀ hrp.one_lt (by omega)
                  have h2 : 1 ≤ (rs.map (fun p => p ^ f p)).prod :=
                    Nat.one_le_of_lt (List.prod_pos (fun x hx => by
                      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                      exact pow_pos (hrem'_pr y (by simp [hy])).1.pos _))
                  exact lt_of_lt_of_le (by simpa using h1) (Nat.mul_le_mul_left _ h2)
              have hmem : w * h ^ f h ∈ n.properDivisors := by
                refine Nat.mem_properDivisors.mpr ⟨?_, ?_⟩
                · rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]; exact dvd_mul_right _ _
                · rw [hn_eq, List.map_cons, List.prod_cons, ← mul_assoc]
                  simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hrem'_gt1
                    (Nat.mul_pos hw_pos (pow_pos hhp.pos _))
              have hd := hprim _ hmem
              unfold Nat.Deficient at hd
              rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
              omega
            apply dfsSmallEExp_sound htake hhp le_rfl hhf (pow_one h).symm
              (sigma_one_prime_pow_one hhp).symm hlim_exp hsp_forb hdef_wh
            intro hrec
            rw [← hswh] at hrec
            have hrem'_nd : ∀ p ∈ rem', ¬ p ∣ w * h ^ f h := by
              intro p hp hdiv
              have hpp := (hrem'_pr p hp).1
              rcases hpp.dvd_mul.mp hdiv with h1 | h2
              · exact hrem_nd p (by simp [hp]) h1
              · have heq := (Nat.prime_dvd_prime_iff_eq hpp hhp).mp (hpp.dvd_of_dvd_pow h2)
                have := hh_lt p hp; omega
            have hw_lt' : ∀ p, p.Prime → p ∣ w * h ^ f h → p < h + 1 := by
              intro p hpp hdiv
              rcases hpp.dvd_mul.mp hdiv with h1 | h2
              · have := hw_lt p hpp h1; omega
              · have heq := (Nat.prime_dvd_prime_iff_eq hpp hhp).mp (hpp.dvd_of_dvd_pow h2); omega
            have hchP' : ∀ r ∈ h :: chosenP, r ∣ w * h ^ f h := by
              intro r hr
              rcases List.mem_cons.mp hr with rfl | hr
              · exact dvd_mul_of_dvd_right (dvd_pow_self r (by omega)) w
              · exact dvd_mul_of_dvd_left (hchP r hr) _
            have hchS' : ∀ sg ∈ sigma 1 (h ^ f h) :: chosenS, sg ∣ sigma 1 (w * h ^ f h) := by
              intro sg hsg
              rw [hswh]
              rcases List.mem_cons.mp hsg with rfl | hsg
              · exact dvd_mul_left _ _
              · exact dvd_mul_of_dvd_left (hchS sg hsg) _
            have hn_eq' : n = (w * h ^ f h) * (rem'.map (fun p => p ^ f p)).prod := by
              rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc]
            exact ih
              hrec (suffixComplete_cons hsuf) hrem'_pw hrem'_pr (by simp at hrem_len; omega)
              (Nat.mul_pos hw_pos (pow_pos hhp.pos _)) hrem'_nd hw_lt' hchP' hchS' hn_eq'
          · have hq_lt_h : q + 1 ≤ h := by omega
            have hnot_req : req.contains q = false := by
              rw [Bool.eq_false_iff]; intro hm
              obtain ⟨hqp, hqn⟩ := hreq_n q (List.contains_iff_mem.mp hm)
              rw [hn_eq] at hqn
              rcases hqp.dvd_mul.mp hqn with h1 | h2
              · have := hw_lt q hqp h1
                have := (hsuf.2.2.1 q (by simp)).1
                omega
              · have hmem := prime_dvd_map_pow_prod hqp (fun x hx => (hrem_pr x hx).1) h2
                rcases List.mem_cons.mp hmem with rfl | hmem'
                · omega
                · have := hh_lt q hmem'; omega
            rw [hnot_req] at hskip
            simp only [Bool.false_eq_true, ite_false] at hskip
            have hrem_pr' : ∀ p ∈ h :: rem', p.Prime ∧ Odd p ∧ q + 1 ≤ p ∧ 1 ≤ f p := by
              intro p hp
              rcases List.mem_cons.mp hp with rfl | hp
              · exact ⟨hhp, hho, hq_lt_h, hhf⟩
              · obtain ⟨h1, h2, _, h4⟩ := hrem_pr p (by simp [hp])
                exact ⟨h1, h2, by have := hh_lt p hp; omega, h4⟩
            have hw_lt' : ∀ p, p.Prime → p ∣ w → p < q + 1 := by
              intro p hpp hdiv
              have := hw_lt p hpp hdiv
              have := (hsuf.2.2.1 q (by simp)).1
              omega
            exact ih
              hskip (suffixComplete_cons hsuf) hrem_pw hrem_pr' hrem_len
              hw_pos hrem_nd hw_lt' hchP hchS hn_eq
  
lemma checkSmallE_sound {n k7 E : ℕ} {forb req tail' : List ℕ}
    (hchk : checkSmallE E forb req = true)
    (hE_pos : 0 < E)
    (hn_lim : n < LIMIT) (ha : n.Abundant)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hsig_n : sigma 1 n = 2 * n + E)
    (hforb_n : ∀ r ∈ forb, ¬ r ∣ n)
    (hreq_n : ∀ r ∈ req, r.Prime ∧ r ∣ n)
    (hk7_lo : 1 ≤ k7) (hk7_hi : k7 ≤ 5)
    (htail'_pw : tail'.Pairwise (· < ·))
    (htail'_pr : ∀ p ∈ tail', p.Prime ∧ Odd p ∧ 11 ≤ p ∧ 1 ≤ n.factorization p)
    (htail'_len : tail'.length = 11)
    (hn_eq : n = 5 * 7 ^ k7 * (tail'.map (fun p => p ^ n.factorization p)).prod) :
    False := by
  have h5p : Nat.Prime 5 := by decide
  have h7p : Nat.Prime 7 := by decide
  have h5n : 5 ∣ n := by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right 5 _) _
  have hnd57 : ∀ p ∈ tail', ¬ p ∣ 5 * 7 ^ k7 := by
    intro p hp hdiv
    have hp' := (htail'_pr p hp).1
    have hp11 := (htail'_pr p hp).2.2.1
    rcases hp'.dvd_mul.mp hdiv with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp' h5p).mp h1; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp' h7p).mp (hp'.dvd_of_dvd_pow h2); omega
  have hw_lt : ∀ p, p.Prime → p ∣ 5 * 7 ^ k7 → p < 11 := by
    intro p hp hdiv
    rcases hp.dvd_mul.mp hdiv with h1 | h2
    · have := (Nat.prime_dvd_prime_iff_eq hp h5p).mp h1; omega
    · have := (Nat.prime_dvd_prime_iff_eq hp h7p).mp (hp.dvd_of_dvd_pow h2); omega
  have hcop57 : Nat.Coprime 5 (7 ^ k7) := ((Nat.coprime_primes h5p h7p).mpr (by decide)).pow_right k7
  have hsig_57 : sigma 1 (5 * 7 ^ k7) = 6 * sigma 1 (7 ^ k7) := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop57, ← pow_one 5, sigma_one_prime_pow_one h5p]
  have hcop_57_t : Nat.Coprime (5 * 7 ^ k7) (tail'.map (fun p => p ^ n.factorization p)).prod := by
    apply coprime_list_prod_right
    intro x hx
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
    exact ((htail'_pr r hr).1.coprime_iff_not_dvd.mpr (hnd57 r hr)).symm.pow_right _
  have hsig_7_dvd : sigma 1 (7 ^ k7) ∣ sigma 1 n := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop_57_t, hsig_57]
    exact dvd_mul_of_dvd_left (dvd_mul_left _ 6) _
  have hnot5 : (E % 5 != 0 && sigma 1 (7 ^ k7) % 5 == 0) = false := by
    rw [Bool.eq_false_iff]; intro hc
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at hc
    have h5s : 5 ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hc.2).trans hsig_7_dvd
    rw [hsig_n] at h5s
    have h5E : 5 ∣ E := (Nat.dvd_add_right (dvd_mul_of_dvd_right h5n 2)).mp h5s
    exact hc.1 (Nat.mod_eq_zero_of_dvd h5E)
  have hsuf11 : SuffixComplete 11 smallPrimes.tail := by
    have h := suffixComplete_cons suffixComplete_smallPrimes
    refine ⟨by omega, h.2.1, ?_, ?_⟩
    · intro x hx
      have h1 := h.2.2.1 x hx
      have hge11 : 11 ≤ x := by
        have hmem : x ∈ smallPrimes.tail := hx
        have hdec : smallPrimes.tail.all (fun y => decide (11 ≤ y)) = true := by decide
        simpa using List.all_eq_true.mp hdec x hmem
      exact ⟨hge11, h1.2⟩
    · intro q hqp hqo hlo hhi
      exact h.2.2.2 q hqp hqo (by omega) hhi
  have hs7_0 : sigma 1 (7 ^ 0) = 1 := by simp
  have hs7_1 : sigma 1 (7 ^ 1) = 8 := by rw [sigma_prime_pow_succ h7p 0, hs7_0]
  have hs7_2 : sigma 1 (7 ^ 2) = 57 := by rw [sigma_prime_pow_succ h7p 1, hs7_1]
  have hs7_3 : sigma 1 (7 ^ 3) = 400 := by rw [sigma_prime_pow_succ h7p 2, hs7_2]
  have hs7_4 : sigma 1 (7 ^ 4) = 2801 := by rw [sigma_prime_pow_succ h7p 3, hs7_3]
  have hs7_5 : sigma 1 (7 ^ 5) = 19608 := by rw [sigma_prime_pow_succ h7p 4, hs7_4]
  simp only [checkSmallE, List.all_eq_true] at hchk
  have hchP : ∀ r ∈ ([7, 5] : List ℕ), r ∣ 5 * 7 ^ k7 := by
    intro r hr; simp at hr
    rcases hr with rfl | rfl
    · exact dvd_mul_of_dvd_right (dvd_pow_self 7 (by omega)) 5
    · exact dvd_mul_right 5 _
  have hchS : ∀ sg ∈ ([sigma 1 (7 ^ k7), 6] : List ℕ), sg ∣ sigma 1 (5 * 7 ^ k7) := by
    intro sg hsg; rw [hsig_57]; simp at hsg
    rcases hsg with rfl | rfl
    · exact dvd_mul_left _ 6
    · exact dvd_mul_right 6 _
  have hrun : ∀ (w7 s7 : ℕ), (w7, s7) ∈ [(7, 8), (49, 57), (343, 400), (2401, 2801), (16807, 19608)] →
      w7 = 7 ^ k7 → s7 = sigma 1 (7 ^ k7) → False := by
    intro w7 s7 hmem hw7 hs7
    have h : (if E % 5 != 0 && s7 % 5 == 0 then true
      else dfsSmallE E forb req smallPrimes.tail 11 (5 * w7) (6 * s7) [7, 5] [s7, 6]) = true :=
      hchk (w7, s7) hmem
    rw [hw7, hs7, hnot5] at h
    rw [if_neg (by decide)] at h
    rw [← hsig_57] at h
    exact dfsSmallE_sound hn_lim ha hprim hsig_n hE_pos hforb_n hreq_n h hsuf11
      htail'_pw htail'_pr htail'_len (Nat.mul_pos (by decide) (pow_pos (by decide) _))
      hnd57 hw_lt hchP hchS hn_eq
  interval_cases k7
  · exact hrun 7 8 (by simp) rfl hs7_1.symm
  · exact hrun 49 57 (by simp) rfl hs7_2.symm
  · exact hrun 343 400 (by simp) rfl hs7_3.symm
  · exact hrun 2401 2801 (by simp) rfl hs7_4.symm
  · exact hrun 16807 19608 (by simp) rfl hs7_5.symm

/-! ### Section 5: Structural bounds on n, large excess, and main theorem -/

lemma suffixComplete_drop {lo : ℕ} {ps : List ℕ} (hs : SuffixComplete lo ps) :
    ∀ k (h : k < ps.length), SuffixComplete (ps[k]) (ps.drop k)
  | 0, h => by
    cases ps with
    | nil => simp at h
    | cons a as =>
      simp only [List.drop_zero, List.getElem_cons_zero]
      refine ⟨le_trans hs.1 (hs.2.2.1 a (by simp)).1, hs.2.1, ?_, ?_⟩
      · intro x hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact ⟨le_rfl, (hs.2.2.1 x (by simp)).2⟩
        · exact ⟨((List.pairwise_cons.mp hs.2.1).1 x hmem).le, (hs.2.2.1 x (by simp [hmem])).2⟩
      · intro q hqp hqo hlo hhi
        exact hs.2.2.2 q hqp hqo (le_trans (hs.2.2.1 a (by simp)).1 hlo) hhi
  | k + 1, h => by
    cases ps with
    | nil => simp at h
    | cons a as =>
      simp only [List.drop_succ_cons, List.getElem_cons_succ]
      exact suffixComplete_drop (suffixComplete_cons hs) k (by simp at h; omega)

lemma sublist_getElem_le :
    ∀ {l1 l2 : List ℕ}, l1.Sublist l2 → l2.Pairwise (· < ·) →
      ∀ i (hi : i < l1.length),
        ∃ j, ∃ (hj : j < l2.length), j ≤ i + (l2.length - l1.length) ∧ l1[i] = l2[j]
  | [], _, _, _, i, hi => by simp at hi
  | a :: as, b :: bs, .cons _ hsub, hpw, i, hi => by
    obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hsub (List.pairwise_cons.mp hpw).2 i hi
    have hlen : (a :: as).length ≤ bs.length := hsub.length_le
    refine ⟨j + 1, by simp; omega, by simp at hlen hle ⊢; omega, by simpa using heq⟩
  | a :: as, _ :: bs, .cons_cons _ hsub, hpw, 0, _ =>
    ⟨0, by simp, by simp, rfl⟩
  | a :: as, _ :: bs, .cons_cons _ hsub, hpw, i + 1, hi => by
    obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hsub (List.pairwise_cons.mp hpw).2 i (by simp at hi; omega)
    refine ⟨j + 1, by simp; omega, by simp; omega, by simpa using heq⟩

lemma pairwise_lt_getElem_le {l : List ℕ} (hpw : l.Pairwise (· < ·)) {i j : ℕ}
    (hij : i ≤ j) (hj : j < l.length) : l[i] ≤ l[j] := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw i j (by omega) hj hlt).le

lemma filter_length_add_not (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter (fun x => !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : p a <;> simp [h] <;> omega

lemma prod_erase_mul {p : ℕ} {l : List ℕ} (h : p ∈ l) : p * (l.erase p).prod = l.prod := by
  induction l with
  | nil => simp at h
  | cons a as ih =>
    by_cases heq : a = p
    · subst heq; simp [List.erase_cons_head]
    · have hne : ¬ (a == p) = true := by simp [heq]
      simp only [List.erase_cons_tail hne, List.prod_cons]
      have hmem : p ∈ as := by
        rcases List.mem_cons.mp h with rfl | hmem
        · exact (heq rfl).elim
        · exact hmem
      rw [← ih hmem]; ring


lemma not_dvd_of_lt_take4' {n : ℕ} {tail' : List ℕ} {r : ℕ}
    (hn0 : n ≠ 0) (hr_prime : r.Prime) (hr11 : 11 ≤ r)
    (hsort : n.primeFactors.sort (· ≤ ·) = 5 :: 7 :: tail')
    (htail'_pw : tail'.Pairwise (· < ·))
    (hnot : (tail'.take 4).reverse.contains r = false)
    (hlt : r < (tail'.take 4).reverse.headD 0) :
    ¬ r ∣ n := by
  intro hrn
  have hr_pf : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr_prime, hrn, hn0⟩
  have hr_sort : r ∈ 5 :: 7 :: tail' := by rw [← hsort, Finset.mem_sort]; exact hr_pf
  have hr_tail' : r ∈ tail' := by
    rcases List.mem_cons.mp hr_sort with rfl | h1
    · omega
    · rcases List.mem_cons.mp h1 with rfl | h2
      · omega
      · exact h2
  have hsplit : tail'.take 4 ++ tail'.drop 4 = tail' := List.take_append_drop 4 tail'
  rw [← hsplit] at hr_tail'
  rcases List.mem_append.mp hr_tail' with h1 | h2
  · have hm : (tail'.take 4).reverse.contains r = true :=
      List.contains_iff_mem.mpr (List.mem_reverse.mpr h1)
    rw [hm] at hnot; simp at hnot
  · cases htk : tail'.take 4 with
    | nil => simp [htk] at hlt
    | cons a as =>
      have hlast_mem : (a :: as).reverse.headD 0 ∈ tail'.take 4 := by
        rw [htk]
        cases hrev : (a :: as).reverse with
        | nil => have := congrArg List.length hrev; simp at this
        | cons x xs =>
          simp only [List.headD_cons]
          exact List.mem_reverse.mp (by rw [hrev]; simp)
      have hpw_app := List.pairwise_append.mp (hsplit ▸ htail'_pw)
      have hlt2 := hpw_app.2.2 _ hlast_mem r h2
      rw [htk] at hlt
      omega

lemma sigma_pow_bound_120_121 {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, l.Pairwise (· < ·) → (∀ p ∈ l, p.Prime ∧ 11 ≤ p ∧ 1 ≤ f p) →
      120 ^ (l.filter (fun p => decide (2 ≤ f p))).length *
        sigma 1 (l.map (fun p => p ^ f p)).prod * l.prod ≤
      121 ^ (l.filter (fun p => decide (2 ≤ f p))).length *
        (l.map (fun p => p ^ f p)).prod * (l.map (· + 1)).prod
  | [], _, _ => by simp
  | a :: as, hpw, hpr => by
    obtain ⟨ha_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hap, ha11, haf⟩ := hpr a (by simp)
    have hcop : Nat.Coprime (a ^ f a) (as.map (fun p => p ^ f p)).prod := by
      apply coprime_list_prod_right
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      have hrp := (hpr r (by simp [hr])).1
      exact ((Nat.coprime_primes hap hrp).mpr (Nat.ne_of_lt (ha_lt r hr))).pow _ _
    have ih := sigma_pow_bound_120_121 hpw' (fun p hp => hpr p (by simp [hp]))
    simp only [List.filter_cons, List.map_cons, List.prod_cons]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop]
    by_cases h2 : 2 ≤ f a
    · have hb : decide (2 ≤ f a) = true := decide_eq_true h2
      rw [hb]; simp only [ite_true, List.length_cons, pow_succ']
      have hsig_a : sigma 1 (a ^ f a) * (a - 1) < a ^ f a * a := by
        have h1 := sigma_prime_pow_mul_pred_add_one hap (f a)
        rw [pow_succ] at h1; omega
      have h120 : 120 * a * a ≤ 121 * (a - 1) * (a + 1) := by
        zify [show 1 ≤ a by omega]; nlinarith
      have hstep : 120 * sigma 1 (a ^ f a) * a ≤ 121 * a ^ f a * (a + 1) := by
        have hmul1 : (120 * sigma 1 (a ^ f a) * a) * (a - 1) ≤ (121 * a ^ f a * (a + 1)) * (a - 1) := by
          calc (120 * sigma 1 (a ^ f a) * a) * (a - 1)
              = 120 * a * (sigma 1 (a ^ f a) * (a - 1)) := by ring
            _ ≤ 120 * a * (a ^ f a * a) := Nat.mul_le_mul_left _ hsig_a.le
            _ = a ^ f a * (120 * a * a) := by ring
            _ ≤ a ^ f a * (121 * (a - 1) * (a + 1)) := Nat.mul_le_mul_left _ h120
            _ = (121 * a ^ f a * (a + 1)) * (a - 1) := by ring
        exact Nat.le_of_mul_le_mul_right hmul1 (by omega)
      calc 120 * 120 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
            (sigma 1 (a ^ f a) * sigma 1 (as.map (fun p => p ^ f p)).prod) * (a * as.prod)
          = (120 * sigma 1 (a ^ f a) * a) *
            (120 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
              sigma 1 (as.map (fun p => p ^ f p)).prod * as.prod) := by ring
        _ ≤ (121 * a ^ f a * (a + 1)) *
            (121 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
              (as.map (fun p => p ^ f p)).prod * (as.map (· + 1)).prod) := Nat.mul_le_mul hstep ih
        _ = 121 * 121 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
            (a ^ f a * (as.map (fun p => p ^ f p)).prod) * ((a + 1) * (as.map (· + 1)).prod) := by ring
    · have hb : decide (2 ≤ f a) = false := decide_eq_false h2
      rw [hb]; simp only [Bool.false_eq_true, ite_false]
      have hf1 : f a = 1 := by omega
      rw [hf1, sigma_one_prime_pow_one hap, pow_one]
      calc 120 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
            ((a + 1) * sigma 1 (as.map (fun p => p ^ f p)).prod) * (a * as.prod)
          = ((a + 1) * a) *
            (120 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
              sigma 1 (as.map (fun p => p ^ f p)).prod * as.prod) := by ring
        _ ≤ ((a + 1) * a) *
            (121 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
              (as.map (fun p => p ^ f p)).prod * (as.map (· + 1)).prod) := Nat.mul_le_mul_left _ ih
        _ = 121 ^ (as.filter (fun p => decide (2 ≤ f p))).length *
            (a * (as.map (fun p => p ^ f p)).prod) * ((a + 1) * (as.map (· + 1)).prod) := by ring

set_option maxHeartbeats 1200000 in
theorem main_proof :
    ∀ n < 10 ^ 21, Odd n → n.Abundant → (∀ d ∈ n.properDivisors, d.Deficient) →
      ¬ 3 ∣ n → n.primeFactors.card = 13 → n.factorization 5 ≤ 1 → n.Pseudoperfect := by
  intro n hn_lim ho ha hprim h3nd hcard hk_le
  have hn0 : n ≠ 0 := by rintro rfl; simp at ho
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have h5_prime : Nat.Prime 5 := by decide
  set ps := n.primeFactors.sort (· ≤ ·)
  have hps_len : ps.length = 13 := by rw [Finset.length_sort]; exact hcard
  have hps_nd : ps.Nodup := Finset.sort_nodup n.primeFactors (· ≤ ·)
  have hps_pw : ps.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hps_nd).imp (fun {x y} h => lt_of_le_of_ne h.1 h.2)
  have hps_mem : ∀ x, x ∈ ps ↔ x ∈ n.primeFactors := fun x => Finset.mem_sort _
  have hps_ge5 : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 5 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    have hpf := (hps_mem p).mp hp
    have hpr := Nat.prime_of_mem_primeFactors hpf
    have hpdvd := Nat.dvd_of_mem_primeFactors hpf
    have hodd : Odd p := by
      rw [Nat.odd_iff]
      by_contra h2
      have hp2 : p = 2 := by have := hpr.eq_two_or_odd; omega
      subst hp2
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpdvd)
    have hne3 : p ≠ 3 := by rintro rfl; exact h3nd hpdvd
    have hge5 : 5 ≤ p := by
      have := hpr.two_le; obtain ⟨m, hm⟩ := hodd; omega
    have hf : 1 ≤ n.factorization p := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hpf)
    exact ⟨hpr, hodd, hge5, hf⟩
  -- Step 0: Rule out n.factorization 5 = 0
  have hk_eq1 : n.factorization 5 = 1 := by
    by_contra hne1
    have hk0 : n.factorization 5 = 0 := by omega
    have h5_not_pf : 5 ∉ n.primeFactors := by
      intro hmem; exact Finsupp.mem_support_iff.mp hmem hk0
    have hps_ge7 : ∀ p ∈ ps, p.Prime ∧ Odd p ∧ 7 ≤ p := by
      intro p hp
      obtain ⟨h1, h2, h3, _⟩ := hps_ge5 p hp
      have hne5 : p ≠ 5 := by rintro rfl; exact h5_not_pf ((hps_mem 5).mp hp)
      obtain ⟨m, hm⟩ := h2
      exact ⟨h1, ⟨m, hm⟩, by omega⟩
    have hf2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes hps_pw hps_ge7
      (by rw [hps_len]; decide)
    rw [hps_len] at hf2
    have hcross := cross_le_of_forall2 hf2 (fun b hb => by
      have := (suffixComplete_smallPrimes.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
    have hn_ge2 : 2 ≤ n := by
      rcases hps_eq0 : ps with _ | ⟨a, _⟩
      · simp [hps_eq0] at hps_len
      · have hap := (hps_ge5 a (by rw [hps_eq0]; simp)).1
        have hadvd := Nat.dvd_of_mem_primeFactors ((hps_mem a).mp (by rw [hps_eq0]; simp))
        exact le_trans hap.two_le (Nat.le_of_dvd hn_pos hadvd)
    have hsig_lt := sigma_mul_prod_pred_lt n hn_ge2
    have hpf_eq : n.primeFactors = ps.toFinset := by ext x; rw [← hps_mem, List.mem_toFinset]
    have hprod_pf : ∏ p ∈ n.primeFactors, p = ps.prod := by
      have h1 := prod_map_eq_finset_prod_of_nodup hps_nd (g := fun r => r)
      simpa [hpf_eq] using h1.symm
    have hpred_pf : ∏ p ∈ n.primeFactors, (p - 1) = (ps.map (· - 1)).prod := by
      rw [hpf_eq, ← prod_map_eq_finset_prod_of_nodup hps_nd]
    rw [hprod_pf, hpred_pf] at hsig_lt
    have hab : 2 * n < sigma 1 n := by rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
    have hps_den_pos : 0 < (ps.map (· - 1)).prod :=
      List.prod_pos (fun x hx => by
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (hps_ge5 r hr).1.two_le; omega)
    have h1 : 2 * (ps.map (· - 1)).prod < ps.prod := by
      have : 2 * (ps.map (· - 1)).prod * n < ps.prod * n := by
        calc 2 * (ps.map (· - 1)).prod * n = (2 * n) * (ps.map (· - 1)).prod := by ring
          _ < sigma 1 n * (ps.map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right hab hps_den_pos
          _ < n * ps.prod := hsig_lt
          _ = ps.prod * n := by ring
      exact (Nat.mul_lt_mul_right hn_pos).mp this
    have hdec : (smallPrimes.take 13).prod ≤ 2 * ((smallPrimes.take 13).map (· - 1)).prod := by decide
    have hmd_pos : 0 < ((smallPrimes.take 13).map (· - 1)).prod := by decide
    have h2 : 2 * ((smallPrimes.take 13).map (· - 1)).prod * (ps.map (· - 1)).prod <
        (smallPrimes.take 13).prod * (ps.map (· - 1)).prod := by
      calc 2 * ((smallPrimes.take 13).map (· - 1)).prod * (ps.map (· - 1)).prod
          = (2 * (ps.map (· - 1)).prod) * ((smallPrimes.take 13).map (· - 1)).prod := by ring
        _ < ps.prod * ((smallPrimes.take 13).map (· - 1)).prod := Nat.mul_lt_mul_of_pos_right h1 hmd_pos
        _ ≤ (smallPrimes.take 13).prod * (ps.map (· - 1)).prod := hcross
    have := (Nat.mul_lt_mul_right hps_den_pos).mp h2
    omega
  -- Step 1: Prime-factor decomposition with n.factorization 5 = 1
  have h5_pf : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨h5_prime, (Nat.Prime.dvd_iff_one_le_factorization h5_prime hn0).mpr (by omega), hn0⟩
  have hps_cons : ∃ tail, ps = 5 :: tail := by
    cases hps_eq : ps with
    | nil => simp [hps_eq] at hps_len
    | cons a tail =>
      have ha5 : 5 ≤ a := (hps_ge5 a (by rw [hps_eq]; simp)).2.2.1
      have h5in : 5 ∈ a :: tail := by rw [← hps_eq]; exact (hps_mem 5).mpr h5_pf
      rcases List.mem_cons.mp h5in with rfl | hmem
      · exact ⟨tail, rfl⟩
      · have hpw' := hps_eq ▸ hps_pw
        have := (List.pairwise_cons.mp hpw').1 5 hmem
        omega
  obtain ⟨tail, hps_eq⟩ := hps_cons
  have htail_len : tail.length = 12 := by rw [hps_eq] at hps_len; simp at hps_len; exact hps_len
  have htail_pw : tail.Pairwise (· < ·) := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).2
  have h5_lt_tail : ∀ p ∈ tail, 5 < p := (List.pairwise_cons.mp (hps_eq ▸ hps_pw)).1
  have htail_nd : tail.Nodup := htail_pw.imp Nat.ne_of_lt
  have htail_pr : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 7 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨h1, h2, h3, h4⟩ := hps_ge5 p (by rw [hps_eq]; simp [hp])
    have h5p := h5_lt_tail p hp
    obtain ⟨m, hm⟩ := h2
    exact ⟨h1, ⟨m, hm⟩, by omega, h4⟩
  have hpf_eq : n.primeFactors = (5 :: tail).toFinset := by
    ext x; rw [← hps_mem, hps_eq, List.mem_toFinset]
  have hn_eq : n = 5 * (tail.map (fun p => p ^ n.factorization p)).prod := by
    have hprod := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, hpf_eq,
      ← prod_map_eq_finset_prod_of_nodup (hps_eq ▸ hps_nd), List.map_cons, List.prod_cons,
      hk_eq1, pow_one] at hprod
    exact hprod.symm
  have hpow_split : (tail.map (fun p => p ^ n.factorization p)).prod =
      tail.prod * (tail.map (fun p => p ^ (n.factorization p - 1))).prod := by
    have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ n.factorization p) →
        (l.map (fun p => p ^ n.factorization p)).prod =
          l.prod * (l.map (fun p => p ^ (n.factorization p - 1))).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.map_cons, List.prod_cons]
        have ha := hl a (by simp)
        have hpow : a ^ n.factorization a = a * a ^ (n.factorization a - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha]
        rw [hpow, ih (fun x hx => hl x (by simp [hx]))]
        ring
    exact haux tail (fun p hp => (htail_pr p hp).2.2.2)
  set extra := (tail.map (fun p => p ^ (n.factorization p - 1))).prod
  have hn_extra : n = 5 * tail.prod * extra := by rw [hn_eq, hpow_split]; ring
  have hextra_pos : 0 < extra := by
    apply List.prod_pos
    intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact pow_pos (htail_pr p hp).1.pos _
  have hf2_12 := forall2_take_of_suffixComplete suffixComplete_smallPrimes htail_pw
    (fun p hp => ⟨(htail_pr p hp).1, (htail_pr p hp).2.1, (htail_pr p hp).2.2.1⟩) (by rw [htail_len]; decide)
  rw [htail_len] at hf2_12
  have htail_prod_ge : 20496326086283047 ≤ tail.prod := by
    have h1 := prod_le_of_forall2 hf2_12
    have h2 : (smallPrimes.take 12).prod = 20496326086283047 := by decide
    omega
  have hextra_le : extra ≤ 9757 := by
    have : 5 * 20496326086283047 * extra ≤ n := by
      rw [hn_extra]
      exact Nat.mul_le_mul_right extra (Nat.mul_le_mul_left 5 htail_prod_ge)
    omega
  set hi := tail.filter (fun p => decide (2 ≤ n.factorization p))
  have hhi_prod_le_extra : hi.prod ≤ extra := by
    have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ p) →
        (l.filter (fun p => decide (2 ≤ n.factorization p))).prod ≤
          (l.map (fun p => p ^ (n.factorization p - 1))).prod := by
      intro l hl
      induction l with
      | nil => simp
      | cons a as ih =>
        simp only [List.filter_cons, List.map_cons, List.prod_cons]
        have ha := hl a (by simp)
        split_ifs with h
        · simp only [decide_eq_true_eq] at h
          simp only [List.prod_cons]
          exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a) (ih (fun x hx => hl x (by simp [hx])))
        · exact le_trans (ih (fun x hx => hl x (by simp [hx])))
            (Nat.le_mul_of_pos_left _ (pow_pos ha _))
    exact haux tail (fun p hp => (htail_pr p hp).1.pos)
  have hhi_le3 : hi.length ≤ 3 := by
    by_contra hgt
    have hge4 : 4 ≤ hi.length := by omega
    have hhi_sub : hi.Sublist tail := List.filter_sublist
    have hhi_pw : hi.Pairwise (· < ·) := htail_pw.sublist hhi_sub
    have hhi_pr : ∀ p ∈ hi, p.Prime ∧ Odd p ∧ 7 ≤ p := fun p hp =>
      let h := htail_pr p (hhi_sub.subset hp); ⟨h.1, h.2.1, h.2.2.1⟩
    have hf2_hi := forall2_take_of_suffixComplete suffixComplete_smallPrimes
      (hhi_pw.sublist (List.take_sublist 4 hi))
      (fun p hp => hhi_pr p (List.mem_of_mem_take hp)) (by simp [hge4]; decide)
    rw [List.length_take, Nat.min_eq_left hge4] at hf2_hi
    have h1 : (smallPrimes.take 4).prod ≤ (hi.take 4).prod := prod_le_of_forall2 hf2_hi
    have h2 : (hi.take 4).prod ≤ hi.prod := by
      have hsplit := List.take_append_drop 4 hi
      nth_rw 2 [← hsplit]
      rw [List.prod_append]
      exact Nat.le_mul_of_pos_right _ (List.prod_pos (fun p hp => (hhi_pr p (List.mem_of_mem_drop hp)).1.pos))
    have h3 : (smallPrimes.take 4).prod = 17017 := by decide
    omega
  set exp1 := tail.filter (fun p => n.factorization p == 1)
  have hexp1_eq : exp1 = tail.filter (fun p => !decide (2 ≤ n.factorization p)) := by
    apply List.filter_congr
    intro p hp
    have h1 := (htail_pr p hp).2.2.2
    by_cases h2 : 2 ≤ n.factorization p
    · simp [h2, show n.factorization p ≠ 1 by omega]
    · simp [show n.factorization p = 1 by omega]
  have hexp1_len : 9 ≤ exp1.length := by
    have hsum := filter_length_add_not (fun p => decide (2 ≤ n.factorization p)) tail
    rw [← hexp1_eq] at hsum
    change hi.length + exp1.length = tail.length at hsum
    omega
  -- Step 2: Prove 7 ∣ n, i.e., tail = 7 :: tail'
  have hsuf11 : SuffixComplete 11 (smallPrimes.drop 1) := by
    have h := suffixComplete_drop suffixComplete_smallPrimes 1 (by decide)
    simpa [smallPrimes] using h
  have htail_cons7 : ∃ tail', tail = 7 :: tail' := by
    cases hteq : tail with
    | nil => simp [hteq] at htail_len
    | cons a tail' =>
      have ⟨hap, hao, ha7, _⟩ := htail_pr a (by rw [hteq]; simp)
      by_cases ha_eq7 : a = 7
      · exact ⟨tail', by rw [ha_eq7]⟩
      · exfalso
        have ha11 : 11 ≤ a := by
          have hne9 : a ≠ 9 := by intro h; rw [h] at hap; revert hap; decide
          obtain ⟨m, hm⟩ := hao; omega
        have htail_ge11 : ∀ p ∈ tail, p.Prime ∧ Odd p ∧ 11 ≤ p ∧ 1 ≤ n.factorization p := by
          intro p hp
          have h := htail_pr p hp
          have hge : a ≤ p := by
            rw [hteq] at hp
            rcases List.mem_cons.mp hp with rfl | hmem
            · exact le_rfl
            · exact ((List.pairwise_cons.mp (hteq ▸ htail_pw)).1 p hmem).le
          exact ⟨h.1, h.2.1, le_trans ha11 hge, h.2.2.2⟩
        have hf2_no7 := forall2_take_of_suffixComplete hsuf11 htail_pw
          (fun p hp => ⟨(htail_ge11 p hp).1, (htail_ge11 p hp).2.1, (htail_ge11 p hp).2.2.1⟩)
          (by rw [htail_len]; decide)
        rw [htail_len] at hf2_no7
        have htp_ge : 155186468939000213 ≤ tail.prod := by
          have h1 := prod_le_of_forall2 hf2_no7
          have h2 : ((smallPrimes.drop 1).take 12).prod = 155186468939000213 := by decide
          omega
        have hextra_no7 : extra ≤ 1288 := by
          have : 5 * 155186468939000213 * extra ≤ n := by
            rw [hn_extra]; exact Nat.mul_le_mul_right extra (Nat.mul_le_mul_left 5 htp_ge)
          omega
        have hhi_le2 : hi.length ≤ 2 := by
          by_contra hgt
          have hge3 : 3 ≤ hi.length := by omega
          have hhi_sub : hi.Sublist tail := List.filter_sublist
          have hhi_pw : hi.Pairwise (· < ·) := htail_pw.sublist hhi_sub
          have hf2_h := forall2_take_of_suffixComplete hsuf11
            (hhi_pw.sublist (List.take_sublist 3 hi))
            (fun p hp => let h := htail_ge11 p (hhi_sub.subset (List.mem_of_mem_take hp)); ⟨h.1, h.2.1, h.2.2.1⟩)
            (by simp [hge3]; decide)
          rw [List.length_take, Nat.min_eq_left hge3] at hf2_h
          have h1 : ((smallPrimes.drop 1).take 3).prod ≤ (hi.take 3).prod := prod_le_of_forall2 hf2_h
          have h2 : (hi.take 3).prod ≤ hi.prod := by
            have hsp := List.take_append_drop 3 hi
            nth_rw 2 [← hsp]; rw [List.prod_append]
            exact Nat.le_mul_of_pos_right _ (List.prod_pos (fun p hp =>
              (htail_ge11 p (hhi_sub.subset (List.mem_of_mem_drop hp))).1.pos))
          have h3 : ((smallPrimes.drop 1).take 3).prod = 2431 := by decide
          omega
        set u := (tail.map (fun p => p ^ n.factorization p)).prod
        have hcop5u : Nat.Coprime 5 u := by
          apply coprime_list_prod_right
          intro x hx
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          have hrp := (htail_ge11 r hr).1
          have hr11 := (htail_ge11 r hr).2.2.1
          exact ((Nat.coprime_primes h5_prime hrp).mpr (by omega)).pow_right _
        have hab_u : 5 * u < 3 * sigma 1 u := by
          have h1 := Nat.abundant_iff_sum_divisors.mp ha
          rw [← sigma_one_apply, hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop5u,
            ← pow_one 5, sigma_one_prime_pow_one h5_prime] at h1
          omega
        have hsig_bd := sigma_pow_bound_120_121 htail_pw
          (fun p hp => ⟨(htail_ge11 p hp).1, (htail_ge11 p hp).2.2.1, (htail_ge11 p hp).2.2.2⟩)
        change 120 ^ hi.length * sigma 1 u * tail.prod ≤
          121 ^ hi.length * u * (tail.map (· + 1)).prod at hsig_bd
        have hbd2 : 120 ^ 2 * sigma 1 u * tail.prod ≤ 121 ^ 2 * u * (tail.map (· + 1)).prod := by
          have hpow : 120 ^ 2 * 121 ^ hi.length ≤ 121 ^ 2 * 120 ^ hi.length := by
            interval_cases hi.length <;> decide
          have h1 : (120 ^ 2 * sigma 1 u * tail.prod) * 120 ^ hi.length ≤
              (121 ^ 2 * u * (tail.map (· + 1)).prod) * 120 ^ hi.length := by
            calc (120 ^ 2 * sigma 1 u * tail.prod) * 120 ^ hi.length
                = 120 ^ 2 * (120 ^ hi.length * sigma 1 u * tail.prod) := by ring
              _ ≤ 120 ^ 2 * (121 ^ hi.length * u * (tail.map (· + 1)).prod) := Nat.mul_le_mul_left _ hsig_bd
              _ = (120 ^ 2 * 121 ^ hi.length) * (u * (tail.map (· + 1)).prod) := by ring
              _ ≤ (121 ^ 2 * 120 ^ hi.length) * (u * (tail.map (· + 1)).prod) := Nat.mul_le_mul_right _ hpow
              _ = (121 ^ 2 * u * (tail.map (· + 1)).prod) * 120 ^ hi.length := by ring
          exact Nat.le_of_mul_le_mul_right h1 (pow_pos (by decide) _)
        set bs := (smallPrimes.drop 1).take 12
        have hcross := cross_succ_le_of_forall2 hf2_no7
        have hu_pos : 0 < u := List.prod_pos (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; exact pow_pos (htail_ge11 r hr).1.pos _)
        have htp_pos : 0 < tail.prod := List.prod_pos (fun r hr => (htail_ge11 r hr).1.pos)
        have hbs_pos : 0 < bs.prod := by decide
        have hdec : 3 * 121 ^ 2 * (bs.map (· + 1)).prod ≤ 5 * 120 ^ 2 * bs.prod := by decide
        have hlt_all : 5 * 120 ^ 2 * bs.prod * (u * tail.prod) <
            3 * 121 ^ 2 * (bs.map (· + 1)).prod * (u * tail.prod) := by
          calc 5 * 120 ^ 2 * bs.prod * (u * tail.prod)
              = (5 * u) * (120 ^ 2 * tail.prod * bs.prod) := by ring
            _ < (3 * sigma 1 u) * (120 ^ 2 * tail.prod * bs.prod) :=
                Nat.mul_lt_mul_of_pos_right hab_u (by positivity)
            _ = 3 * (120 ^ 2 * sigma 1 u * tail.prod) * bs.prod := by ring
            _ ≤ 3 * (121 ^ 2 * u * (tail.map (· + 1)).prod) * bs.prod :=
                Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 3 hbd2)
            _ = 3 * 121 ^ 2 * u * ((tail.map (· + 1)).prod * bs.prod) := by ring
            _ ≤ 3 * 121 ^ 2 * u * ((bs.map (· + 1)).prod * tail.prod) := Nat.mul_le_mul_left _ hcross
            _ = 3 * 121 ^ 2 * (bs.map (· + 1)).prod * (u * tail.prod) := by ring
        have := (Nat.mul_lt_mul_right (Nat.mul_pos hu_pos htp_pos)).mp hlt_all
        omega
  obtain ⟨tail', htail_eq7⟩ := htail_cons7
  have htail'_len : tail'.length = 11 := by rw [htail_eq7] at htail_len; simp at htail_len; exact htail_len
  have htail'_pw : tail'.Pairwise (· < ·) := (List.pairwise_cons.mp (htail_eq7 ▸ htail_pw)).2
  have h7_lt_tail' : ∀ p ∈ tail', 7 < p := (List.pairwise_cons.mp (htail_eq7 ▸ htail_pw)).1
  have htail'_pr : ∀ p ∈ tail', p.Prime ∧ Odd p ∧ 11 ≤ p ∧ 1 ≤ n.factorization p := by
    intro p hp
    obtain ⟨h1, h2, _, h4⟩ := htail_pr p (by rw [htail_eq7]; simp [hp])
    have h7p := h7_lt_tail' p hp
    have hne9 : p ≠ 9 := by intro h; rw [h] at h1; revert h1; decide
    obtain ⟨m, hm⟩ := h2
    exact ⟨h1, ⟨m, hm⟩, by omega, h4⟩
  set k7 := n.factorization 7
  have hk7_lo : 1 ≤ k7 := (htail_pr 7 (by rw [htail_eq7]; simp)).2.2.2
  have hn_eq7 : n = 5 * 7 ^ k7 * (tail'.map (fun p => p ^ n.factorization p)).prod := by
    conv_lhs => rw [hn_eq, htail_eq7, List.map_cons, List.prod_cons, ← mul_assoc]
  have hk7_hi : k7 ≤ 5 := by
    have hf2_11 := forall2_take_of_suffixComplete hsuf11 htail'_pw
      (fun p hp => ⟨(htail'_pr p hp).1, (htail'_pr p hp).2.1, (htail'_pr p hp).2.2.1⟩)
      (by rw [htail'_len]; decide)
    rw [htail'_len] at hf2_11
    have h1 := prod_le_of_forall2 hf2_11
    have h2 : ((smallPrimes.drop 1).take 11).prod = 2928046583754721 := by decide
    have h3 : tail'.prod ≤ (tail'.map (fun p => p ^ n.factorization p)).prod :=
      list_prod_le_pow_prod (fun x hx => ⟨(htail'_pr x hx).1.pos, (htail'_pr x hx).2.2.2⟩)
    by_contra hgt
    have hge6 : 6 ≤ k7 := by omega
    have h76 : 7 ^ 6 ≤ 7 ^ k7 := Nat.pow_le_pow_right (by decide) hge6
    have htot : 5 * 7 ^ 6 * 2928046583754721 ≤ n := by
      rw [hn_eq7]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left 5 h76) (le_trans (by omega) h3)
    omega
  -- E = sigma 1 n - 2 * n, prove E % 4 = 2
  set E := sigma 1 n - 2 * n
  have hsig_gt : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]; exact Nat.abundant_iff_sum_divisors.mp ha
  have hE_pos : 0 < E := by omega
  have hsig_n_eq : sigma 1 n = 2 * n + E := by omega
  have h4_dvd_sig : 4 ∣ sigma 1 n := by
    have hexp1_sub : exp1.Sublist tail := List.filter_sublist
    have hexp1_pw : exp1.Pairwise (· < ·) := htail_pw.sublist hexp1_sub
    rcases hexp1_eq2 : exp1 with _ | ⟨a, _ | ⟨b, _⟩⟩
    · simp [hexp1_eq2] at hexp1_len
    · simp [hexp1_eq2] at hexp1_len
    · have ha_mem : a ∈ exp1 := by rw [hexp1_eq2]; simp
      have hb_mem : b ∈ exp1 := by rw [hexp1_eq2]; simp
      have ha_t : a ∈ tail := hexp1_sub.subset ha_mem
      have hb_t : b ∈ tail := hexp1_sub.subset hb_mem
      have ha_f : n.factorization a = 1 := by simpa using (List.mem_filter.mp ha_mem).2
      have hb_f : n.factorization b = 1 := by simpa using (List.mem_filter.mp hb_mem).2
      have hab_lt : a < b := (List.pairwise_cons.mp (hexp1_eq2 ▸ hexp1_pw)).1 b (by simp)
      have ⟨hap, hao, _, _⟩ := htail_pr a ha_t
      have ⟨hbp, hbo, _, _⟩ := htail_pr b hb_t
      have hcop_ab : Nat.Coprime a b := (Nat.coprime_primes hap hbp).mpr (Nat.ne_of_lt hab_lt)
      have ha_dvd : a ∣ n := Nat.dvd_of_mem_primeFactors ((hps_mem a).mp (by rw [hps_eq]; simp [ha_t]))
      have hb_dvd : b ∣ n := Nat.dvd_of_mem_primeFactors ((hps_mem b).mp (by rw [hps_eq]; simp [hb_t]))
      have hab_dvd : a * b ∣ n := hcop_ab.mul_dvd_of_dvd_of_dvd ha_dvd hb_dvd
      have hcop_rest : Nat.Coprime (a * b) (n / (a * b)) := by
        apply Nat.Coprime.mul_left
        · apply hap.coprime_iff_not_dvd.mpr
          intro hdiv
          have ha2 : a ^ 2 ∣ n := by
            rw [sq, ← Nat.mul_div_cancel' hab_dvd]
            calc a * a ∣ a * (n / (a * b)) := mul_dvd_mul_left a hdiv
              _ ∣ (a * b) * (n / (a * b)) := mul_dvd_mul_right (dvd_mul_right a b) _
          have := (hap.pow_dvd_iff_le_factorization hn0).mp ha2; omega
        · apply hbp.coprime_iff_not_dvd.mpr
          intro hdiv
          have hb2 : b ^ 2 ∣ n := by
            rw [sq, ← Nat.mul_div_cancel' hab_dvd]
            calc b * b ∣ b * (n / (a * b)) := mul_dvd_mul_left b hdiv
              _ ∣ (a * b) * (n / (a * b)) := mul_dvd_mul_right (dvd_mul_left b a) _
          have := (hbp.pow_dvd_iff_le_factorization hn0).mp hb2; omega
      have hsig_dvd : sigma 1 (a * b) ∣ sigma 1 n := by
        conv_rhs => rw [← Nat.mul_div_cancel' hab_dvd]
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_rest]
        exact dvd_mul_right _ _
      have h2a : 2 ∣ sigma 1 a := by
        rw [← pow_one a, sigma_one_prime_pow_one hap]
        obtain ⟨m, rfl⟩ := hao; exact ⟨m + 1, by omega⟩
      have h2b : 2 ∣ sigma 1 b := by
        rw [← pow_one b, sigma_one_prime_pow_one hbp]
        obtain ⟨m, rfl⟩ := hbo; exact ⟨m + 1, by omega⟩
      have h4ab : 4 ∣ sigma 1 (a * b) := by
        rw [isMultiplicative_sigma.map_mul_of_coprime hcop_ab]
        exact mul_dvd_mul h2a h2b
      exact h4ab.trans hsig_dvd
  have hE_mod4 : E % 4 = 2 := by
    obtain ⟨m, hm⟩ := ho
    obtain ⟨t, ht⟩ := h4_dvd_sig
    omega
  -- Case split on E >= 274 vs E < 274
  by_cases hE_big : 274 ≤ E
  · -- LARGE EXCESS CASE (E >= 274)
    -- Bound every p in tail <= 458618
    have hp_le_458618 : ∀ p ∈ tail, p ≤ 458618 := by
      intro p hp
      have her_len : (tail.erase p).length = 11 := by
        rw [List.length_erase_of_mem hp, htail_len]
      have her_sub : (tail.erase p).Sublist tail := List.erase_sublist
      have hf2 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
        (htail_pw.sublist her_sub)
        (fun q hq => let h := htail_pr q (her_sub.subset hq); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by rw [her_len]; decide)
      rw [her_len] at hf2
      have h1 : 436092044389001 ≤ (tail.erase p).prod := by
        have := prod_le_of_forall2 hf2
        have heq : (smallPrimes.take 11).prod = 436092044389001 := by decide
        omega
      have h2 : 5 * (p * 436092044389001) ≤ n := by
        rw [hn_extra]
        have hpm := prod_erase_mul hp
        calc 5 * (p * 436092044389001) ≤ 5 * (p * (tail.erase p).prod) :=
              Nat.mul_le_mul_left 5 (Nat.mul_le_mul_left p h1)
          _ = 5 * tail.prod := by rw [hpm]
          _ ≤ 5 * tail.prod * extra := Nat.le_mul_of_pos_right _ hextra_pos
      omega
    -- Generic abundancy bound helper for tail'[k] <= B
    have htail'_ab_bound : ∀ (k idx P : ℕ) (hk : k < 11), idx + 11 ≤ smallPrimes.length →
        smallPrimes[idx]? = some P →
        21 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) ≤
          30 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
            (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) →
        tail'[k]'(by omega) < P := by
      intro k idx P hk hidx hsp_eq hdec
      by_contra hge
      have hP_le : P ≤ tail'[k]'(by omega) := by omega
      have hidx_lt : idx < smallPrimes.length := by omega
      have hsufP : SuffixComplete P (smallPrimes.drop idx) := by
        have h := suffixComplete_drop suffixComplete_smallPrimes idx hidx_lt
        have hget : smallPrimes[idx] = P := by simpa [List.getElem?_eq_getElem hidx_lt] using hsp_eq
        rwa [hget] at h
      have hsp84 : smallPrimes.length = 84 := by decide
      have htk := forall2_take_of_suffixComplete hsuf11
        (htail'_pw.sublist (List.take_sublist k tail'))
        (fun p hp => let h := htail'_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by rw [List.length_take, htail'_len, Nat.min_eq_left (by omega), List.length_drop, hsp84]; omega)
      rw [List.length_take, htail'_len, Nat.min_eq_left (by omega)] at htk
      have hdr_len_le : 11 - k ≤ (smallPrimes.drop idx).length := by
        rw [List.length_drop]; omega
      have hdr := forall2_take_of_suffixComplete hsufP
        (htail'_pw.sublist (List.drop_sublist k tail'))
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_drop] at *
          have h := htail'_pr (tail'[k + i]'(by simp at hi; omega)) (List.getElem_mem _)
          have hle := pairwise_lt_getElem_le htail'_pw (show k ≤ k + i by omega) (by simp at hi; omega)
          exact ⟨h.1, h.2.1, le_trans hP_le hle⟩)
        (by rw [List.length_drop, htail'_len]; exact hdr_len_le)
      rw [List.length_drop, htail'_len] at hdr
      have hab := abundancy_bound_full_v5_eq1 ha hk7_lo htail'_pw
        (fun p hp => let h := htail'_pr p hp; ⟨h.1, h.2.2.1, h.2.2.2⟩) hn_eq7
      have hc1 := cross_le_of_forall2 htk (fun b hb => by
        have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega)
      have hc2 := cross_le_of_forall2 hdr (fun b hb => by
        have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega)
      have hbs_prod : (tail'.take k).prod * (tail'.drop k).prod = tail'.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have hbs_den : ((tail'.take k).map (· - 1)).prod * ((tail'.drop k).map (· - 1)).prod =
          (tail'.map (· - 1)).prod := by
        rw [← List.prod_append, ← List.map_append, List.take_append_drop]
      have hd_pos1 : 0 < ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
          (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) := by
        apply Nat.mul_pos
        · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          have := (hsuf11.2.2.1 b (List.mem_of_mem_take hb)).1; omega
        · apply List.prod_pos; intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
          have := (hsufP.2.2.1 b (List.mem_of_mem_take hb)).1; have := hsufP.1; omega
      have ht_den_pos : 0 < (tail'.map (· - 1)).prod :=
        List.prod_pos (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx; have := (htail'_pr r hr).1.two_le; omega)
      have hmul : 30 * (tail'.map (· - 1)).prod *
            ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
              (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) <
          21 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
            (tail'.map (· - 1)).prod := by
        calc 30 * (tail'.map (· - 1)).prod *
              ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod)
            < 21 * tail'.prod * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
                (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) :=
              Nat.mul_lt_mul_of_pos_right hab hd_pos1
          _ = 21 * (((tail'.take k).prod * (((smallPrimes.drop 1).take k).map (· - 1)).prod) *
                ((tail'.drop k).prod * (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod)) := by
              rw [← hbs_prod]; ring
          _ ≤ 21 * ((((smallPrimes.drop 1).take k).prod * ((tail'.take k).map (· - 1)).prod) *
                (((smallPrimes.drop idx).take (11 - k)).prod * ((tail'.drop k).map (· - 1)).prod)) :=
              Nat.mul_le_mul_left 21 (Nat.mul_le_mul hc1 hc2)
          _ = 21 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
                (tail'.map (· - 1)).prod := by rw [← hbs_den]; ring
      have hmul2 : 21 * (((smallPrimes.drop 1).take k).prod * ((smallPrimes.drop idx).take (11 - k)).prod) *
            (tail'.map (· - 1)).prod ≤
          30 * ((((smallPrimes.drop 1).take k).map (· - 1)).prod *
            (((smallPrimes.drop idx).take (11 - k)).map (· - 1)).prod) * (tail'.map (· - 1)).prod :=
        Nat.mul_le_mul_right _ hdec
      linarith
    have ht1_lt : tail'[0]'(by omega) < 19 := htail'_ab_bound 0 4 19 (by omega) (by decide) (by decide) (by decide)
    have ht2_lt : tail'[1]'(by omega) < 29 := htail'_ab_bound 1 6 29 (by omega) (by decide) (by decide) (by decide)
    have ht3_lt : tail'[2]'(by omega) < 37 := htail'_ab_bound 2 8 37 (by omega) (by decide) (by decide) (by decide)
    have ht4_lt : tail'[3]'(by omega) < 53 := htail'_ab_bound 3 12 53 (by omega) (by decide) (by decide) (by decide)
    have ht5_lt : tail'[4]'(by omega) < 97 := htail'_ab_bound 4 21 97 (by omega) (by decide) (by decide) (by decide)
    have htail1_le : tail[1]'(by omega) ≤ 17 := by
      simp only [htail_eq7, List.getElem_cons_succ]
      have ⟨hpr, hodd, _, _⟩ := htail'_pr (tail'[0]'(by omega)) (List.getElem_mem _)
      obtain ⟨m, hm⟩ := hodd; omega
    have htail2_le : tail[2]'(by omega) ≤ 23 := by
      simp only [htail_eq7, List.getElem_cons_succ]
      have ⟨hpr, hodd, _, _⟩ := htail'_pr (tail'[1]'(by omega)) (List.getElem_mem _)
      have h1 : tail'[1]'(by omega) ≠ 25 := by intro h; rw [h] at hpr; norm_num at hpr
      have h2 : tail'[1]'(by omega) ≠ 27 := by intro h; rw [h] at hpr; norm_num at hpr
      obtain ⟨m, hm⟩ := hodd; omega
    have htail3_le : tail[3]'(by omega) ≤ 31 := by
      simp only [htail_eq7, List.getElem_cons_succ]
      have ⟨hpr, hodd, _, _⟩ := htail'_pr (tail'[2]'(by omega)) (List.getElem_mem _)
      have h1 : tail'[2]'(by omega) ≠ 33 := by intro h; rw [h] at hpr; norm_num at hpr
      have h2 : tail'[2]'(by omega) ≠ 35 := by intro h; rw [h] at hpr; norm_num at hpr
      obtain ⟨m, hm⟩ := hodd; omega
    have htail4_le : tail[4]'(by omega) ≤ 47 := by
      simp only [htail_eq7, List.getElem_cons_succ]
      have ⟨hpr, hodd, _, _⟩ := htail'_pr (tail'[3]'(by omega)) (List.getElem_mem _)
      have h1 : tail'[3]'(by omega) ≠ 49 := by intro h; rw [h] at hpr; norm_num at hpr
      have h2 : tail'[3]'(by omega) ≠ 51 := by intro h; rw [h] at hpr; norm_num at hpr
      obtain ⟨m, hm⟩ := hodd; omega
    have htail5_le : tail[5]'(by omega) ≤ 89 := by
      simp only [htail_eq7, List.getElem_cons_succ]
      have ⟨hpr, hodd, _, _⟩ := htail'_pr (tail'[4]'(by omega)) (List.getElem_mem _)
      have h1 : tail'[4]'(by omega) ≠ 91 := by intro h; rw [h] at hpr; norm_num at hpr
      have h2 : tail'[4]'(by omega) ≠ 93 := by intro h; rw [h] at hpr; norm_num at hpr
      have h3 : tail'[4]'(by omega) ≠ 95 := by intro h; rw [h] at hpr; norm_num at hpr
      obtain ⟨m, hm⟩ := hodd; omega
    have htail6_le : tail[6]'(by omega) ≤ 157 := by
      by_contra hgt
      have h163 : 163 ≤ tail[6]'(by omega) := by
        have ⟨hpr, hodd, _, _⟩ := htail_pr (tail[6]'(by omega)) (List.getElem_mem _)
        have : tail[6]'(by omega) ≠ 159 := by intro h; rw [h] at hpr; norm_num at hpr
        have : tail[6]'(by omega) ≠ 161 := by intro h; rw [h] at hpr; norm_num at hpr
        obtain ⟨m, hm⟩ := hodd; omega
      have hsuf163 : SuffixComplete 163 (smallPrimes.drop 34) := by
        have h := suffixComplete_drop suffixComplete_smallPrimes 34 (by decide)
        simpa [smallPrimes] using h
      have htk6 := forall2_take_of_suffixComplete suffixComplete_smallPrimes
        (htail_pw.sublist (List.take_sublist 6 tail))
        (fun p hp => let h := htail_pr p (List.mem_of_mem_take hp); ⟨h.1, h.2.1, h.2.2.1⟩)
        (by simp [htail_len]; decide)
      rw [List.length_take, htail_len] at htk6
      have hdr6 := forall2_take_of_suffixComplete hsuf163
        (htail_pw.sublist (List.drop_sublist 6 tail))
        (fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          rw [List.getElem_drop] at *
          have h := htail_pr (tail[6 + i]'(by simp at hi; omega)) (List.getElem_mem _)
          have hle := pairwise_lt_getElem_le htail_pw (show 6 ≤ 6 + i by omega) (by simp at hi; omega)
          exact ⟨h.1, h.2.1, le_trans h163 hle⟩)
        (by simp [htail_len]; decide)
      rw [List.length_drop, htail_len] at hdr6
      have h1 := prod_le_of_forall2 htk6
      have h2 := prod_le_of_forall2 hdr6
      have hprod_eq : (tail.take 6).prod * (tail.drop 6).prod = tail.prod := by
        rw [← List.prod_append, List.take_append_drop]
      have h3 : 5 * (smallPrimes.take 6).prod * ((smallPrimes.drop 34).take 6).prod ≥ LIMIT := by decide
      have h4 : 5 * (smallPrimes.take 6).prod * ((smallPrimes.drop 34).take 6).prod ≤ n := by
        rw [hn_extra, ← hprod_eq]
        calc 5 * (smallPrimes.take 6).prod * ((smallPrimes.drop 34).take 6).prod
            ≤ 5 * (tail.take 6).prod * (tail.drop 6).prod :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 5 h1) h2
          _ = 5 * ((tail.take 6).prod * (tail.drop 6).prod) := by ring
          _ ≤ 5 * ((tail.take 6).prod * (tail.drop 6).prod) * extra := Nat.le_mul_of_pos_right _ hextra_pos
      unfold LIMIT at h3; omega
    -- Construct Q = [7, q2, q3, q4] with at most one prime having exp >= 2
    have hQ_exists : ∃ q2 q3 q4 : ℕ,
        q2 ∈ tail ∧ q3 ∈ tail ∧ q4 ∈ tail ∧
        11 ≤ q2 ∧ q2 ≤ 23 ∧ q2 < q3 ∧ q3 ≤ 31 ∧ q3 < q4 ∧ q4 ≤ 43 ∧
        (([7, q2, q3, q4] : List ℕ).filter (fun p => decide (2 ≤ n.factorization p))).length ≤ 1 := by
      by_cases htk4_hi : ((tail.take 4).filter (fun p => decide (2 ≤ n.factorization p))).length ≤ 1
      · rcases htail'_c : tail' with _ | ⟨a, _ | ⟨b, _ | ⟨c, rest'⟩⟩⟩
        · simp [htail'_c] at htail'_len
        · simp [htail'_c] at htail'_len
        · simp [htail'_c] at htail'_len
        · have htk4_eq : tail.take 4 = [7, a, b, c] := by simp [htail_eq7, htail'_c]
          have hpw' := htail'_c ▸ htail'_pw
          have hab : a < b := (List.pairwise_cons.mp hpw').1 b (by simp)
          have hbc : b < c := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw').2).1 c (by simp)
          have ha11 : 11 ≤ a := (htail'_pr a (by rw [htail'_c]; simp)).2.2.1
          have ha_le : a ≤ 17 := by simpa [htail_eq7, htail'_c] using htail1_le
          have hb_le : b ≤ 23 := by simpa [htail_eq7, htail'_c] using htail2_le
          have hc_le : c ≤ 31 := by simpa [htail_eq7, htail'_c] using htail3_le
          exact ⟨a, b, c,
            by rw [htail_eq7, htail'_c]; simp,
            by rw [htail_eq7, htail'_c]; simp,
            by rw [htail_eq7, htail'_c]; simp,
            ha11, by omega, hab, by omega, hbc, by omega, htk4_eq ▸ htk4_hi⟩
      · -- At least 2 primes in tail.take 4 have exp >= 2, so hi.length in (2, 3)
        have hhi_ge2 : 2 ≤ hi.length := by
          have hsub : ((tail.take 4).filter (fun p => decide (2 ≤ n.factorization p))).Sublist hi :=
            (List.take_sublist 4 tail).filter _
          have := hsub.length_le; omega
        have hexp1_sub : exp1.Sublist tail := List.filter_sublist
        have hexp1_pw : exp1.Pairwise (· < ·) := htail_pw.sublist hexp1_sub
        have hhi_sub : hi.Sublist tail := List.filter_sublist
        have hhi_pw : hi.Pairwise (· < ·) := htail_pw.sublist hhi_sub
        -- Helper to bound exp1[k] < P using purely 5 * min_extra * prod >= LIMIT
        have hexp1_bound : ∀ (k idx P : ℕ) (hk : k < 3), idx + 12 ≤ smallPrimes.length →
            smallPrimes[idx]? = some P →
            5 * (smallPrimes.take 2).prod * ((smallPrimes.take (k + 2)).prod * ((smallPrimes.drop idx).take (12 - (k + 2))).prod) ≥ LIMIT →
            5 * (smallPrimes.take 3).prod * ((smallPrimes.take (k + 3)).prod * ((smallPrimes.drop idx).take (12 - (k + 3))).prod) ≥ LIMIT →
            exp1[k]'(by omega) < P := by
          intro k idx P hk hidx hsp_eq hdec2 hdec3
          by_contra hge
          have hP_le : P ≤ exp1[k]'(by omega) := by omega
          have hidx_lt : idx < smallPrimes.length := by omega
          set ltP := tail.filter (fun p => decide (p < P))
          have hltP_le : ltP.length ≤ k + hi.length := by
            have he_lt : (exp1.filter (fun p => decide (p < P))).length ≤ k := by
              have hsplit_e := List.take_append_drop k exp1
              have hdrop_ge : ∀ x ∈ exp1.drop k, ¬ x < P := by
                intro x hx
                obtain ⟨i, hi_lt, rfl⟩ := List.getElem_of_mem hx
                rw [List.getElem_drop]
                have := pairwise_lt_getElem_le hexp1_pw (show k ≤ k + i by omega) (by simp at hi_lt; omega)
                omega
              have hnil : (exp1.drop k).filter (fun p => decide (p < P)) = [] :=
                List.filter_eq_nil_iff.mpr (fun x hx => by simp [hdrop_ge x hx])
              rw [← hsplit_e, List.filter_append, hnil, List.append_nil]
              exact le_trans (List.length_filter_le _ _) (by rw [List.length_take]; omega)
            have haux : ∀ l : List ℕ, (∀ p ∈ l, 1 ≤ n.factorization p) →
                (l.filter (fun p => decide (p < P))).length ≤
                  ((l.filter (fun p => n.factorization p == 1)).filter (fun p => decide (p < P))).length +
                  (l.filter (fun p => decide (2 ≤ n.factorization p))).length := by
              intro l hl
              induction l with
              | nil => simp
              | cons a as ih =>
                have ha := hl a (by simp)
                have hih := ih (fun x hx => hl x (by simp [hx]))
                simp only [List.filter_cons]
                by_cases hlt : a < P
                · simp only [decide_eq_true hlt, ite_true, List.length_cons]
                  by_cases h1 : n.factorization a = 1
                  · have h1b : (n.factorization a == 1) = true := by simp [h1]
                    have h2b : ¬ decide (2 ≤ n.factorization a) = true := by simp [h1]
                    rw [if_pos h1b, List.filter_cons, decide_eq_true hlt, if_pos rfl, if_neg h2b, List.length_cons]
                    omega
                  · have h2 : 2 ≤ n.factorization a := by omega
                    have h1b : ¬ (n.factorization a == 1) = true := by simp; omega
                    rw [if_neg h1b, if_pos (decide_eq_true h2), List.length_cons]
                    omega
                · simp only [decide_eq_false hlt, Bool.false_eq_true, ite_false]
                  by_cases h1 : (n.factorization a == 1) = true
                  · rw [if_pos h1, List.filter_cons, decide_eq_false hlt, if_neg (by decide)]
                    split_ifs <;> (try rw [List.length_cons]) <;> omega
                  · rw [if_neg h1]
                    split_ifs <;> (try rw [List.length_cons]) <;> omega
            have h1 := haux tail (fun p hp => (htail_pr p hp).2.2.2)
            change ltP.length ≤ (exp1.filter (fun p => decide (p < P))).length + hi.length at h1
            omega
          have hdrop_geP : ∀ d, ltP.length ≤ d → ∀ p ∈ tail.drop d, P ≤ p := by
            intro d hd p hp
            by_contra hlt
            have hlt' : p < P := by omega
            have htk_sub : ∀ x ∈ tail.take d, x < P := by
              intro x hx
              have hpw_app := List.pairwise_append.mp ((List.take_append_drop d tail) ▸ htail_pw)
              have hxp := hpw_app.2.2 x hx p hp; omega
            have hlen_lt : (tail.take d).length < ltP.length := by
              have hmem_lt : p ∈ ltP := List.mem_filter.mpr ⟨List.mem_of_mem_drop hp, by simpa using hlt'⟩
              have hsub_tk : (tail.take d).Sublist ltP := by
                have h1 : tail.take d = (tail.take d).filter (fun x => decide (x < P)) :=
                  (List.filter_eq_self.mpr (fun x hx => by simpa using htk_sub x hx)).symm
                rw [h1]; exact (List.take_sublist d tail).filter _
              have hnot_in : p ∉ tail.take d := by
                intro hm
                have hpw_app := List.pairwise_append.mp ((List.take_append_drop d tail) ▸ htail_pw)
                exact lt_irrefl p (hpw_app.2.2 p hm p hp)
              have hcard_lt : (tail.take d).toFinset.card < ltP.toFinset.card := by
                apply Finset.card_lt_card
                rw [Finset.ssubset_iff_of_subset (fun x hx => List.mem_toFinset.mpr (hsub_tk.subset (List.mem_toFinset.mp hx)))]
                exact ⟨p, List.mem_toFinset.mpr hmem_lt, by simpa using hnot_in⟩
              rw [List.toFinset_card_of_nodup (htail_nd.sublist (List.take_sublist d tail)),
                  List.toFinset_card_of_nodup (htail_nd.sublist List.filter_sublist)] at hcard_lt
              exact hcard_lt
            have hd_le12 : d ≤ tail.length := by
              by_contra hgt12
              have : tail.drop d = [] := List.drop_eq_nil_of_le (by omega)
              rw [this] at hp; simp at hp
            rw [List.length_take, Nat.min_eq_left hd_le12] at hlen_lt
            omega
          have hsufP : SuffixComplete P (smallPrimes.drop idx) := by
            have h := suffixComplete_drop suffixComplete_smallPrimes idx hidx_lt
            have hget : smallPrimes[idx] = P := by simpa [List.getElem?_eq_getElem hidx_lt] using hsp_eq
            rwa [hget] at h
          have hsp_len : smallPrimes.length = 84 := by decide
          have hhi_ge : (smallPrimes.take hi.length).prod ≤ extra := by
            have hf2_h := forall2_take_of_suffixComplete suffixComplete_smallPrimes hhi_pw
              (fun p hp => let h := htail_pr p (hhi_sub.subset hp); ⟨h.1, h.2.1, h.2.2.1⟩)
              (by omega)
            exact le_trans (prod_le_of_forall2 hf2_h) hhi_prod_le_extra
          have hrun_contra : ∀ (h : ℕ), hi.length = h →
              5 * (smallPrimes.take h).prod * ((smallPrimes.take (k + h)).prod * ((smallPrimes.drop idx).take (12 - (k + h))).prod) ≥ LIMIT →
              False := by
            intro h hheq hdec
            have hd_le : ltP.length ≤ k + h := by omega
            have htk := forall2_take_of_suffixComplete suffixComplete_smallPrimes
              (htail_pw.sublist (List.take_sublist (k + h) tail))
              (fun p hp => let h' := htail_pr p (List.mem_of_mem_take hp); ⟨h'.1, h'.2.1, h'.2.2.1⟩)
              (by rw [List.length_take, htail_len, Nat.min_eq_left (by omega), hsp_len]; omega)
            rw [List.length_take, htail_len, Nat.min_eq_left (by omega)] at htk
            have hdr := forall2_take_of_suffixComplete hsufP
              (htail_pw.sublist (List.drop_sublist (k + h) tail))
              (fun p hp => let h' := htail_pr p (List.mem_of_mem_drop hp); ⟨h'.1, h'.2.1, hdrop_geP (k + h) hd_le p hp⟩)
              (by rw [List.length_drop, List.length_drop, htail_len]; omega)
            rw [List.length_drop, htail_len] at hdr
            have h1 := prod_le_of_forall2 htk
            have h2 := prod_le_of_forall2 hdr
            have hprod_eq : (tail.take (k + h)).prod * (tail.drop (k + h)).prod = tail.prod := by
              rw [← List.prod_append, List.take_append_drop]
            have h4 : 5 * (smallPrimes.take h).prod *
                ((smallPrimes.take (k + h)).prod * ((smallPrimes.drop idx).take (12 - (k + h))).prod) ≤ n := by
              rw [hn_extra, ← hprod_eq]
              calc 5 * (smallPrimes.take h).prod *
                    ((smallPrimes.take (k + h)).prod * ((smallPrimes.drop idx).take (12 - (k + h))).prod)
                  = 5 * ((smallPrimes.take (k + h)).prod * ((smallPrimes.drop idx).take (12 - (k + h))).prod) *
                    (smallPrimes.take h).prod := by ring
                _ ≤ 5 * ((tail.take (k + h)).prod * (tail.drop (k + h)).prod) * extra :=
                    Nat.mul_le_mul (Nat.mul_le_mul_left 5 (Nat.mul_le_mul h1 h2)) (hheq ▸ hhi_ge)
            unfold LIMIT at hdec; omega
          rcases (show hi.length = 2 ∨ hi.length = 3 by omega) with h2 | h3
          · exact hrun_contra 2 h2 hdec2
          · exact hrun_contra 3 h3 hdec3
        have he0_lt : exp1[0]'(by omega) < 29 := hexp1_bound 0 6 29 (by omega) (by decide) (by decide) (by decide) (by decide)
        have he1_lt : exp1[1]'(by omega) < 37 := hexp1_bound 1 8 37 (by omega) (by decide) (by decide) (by decide) (by decide)
        have he2_lt : exp1[2]'(by omega) < 47 := hexp1_bound 2 11 47 (by omega) (by decide) (by decide) (by decide) (by decide)
        rcases hexp1_c : exp1 with _ | ⟨e0, _ | ⟨e1, _ | ⟨e2, _⟩⟩⟩
        · simp [hexp1_c] at hexp1_len
        · simp [hexp1_c] at hexp1_len
        · simp [hexp1_c] at hexp1_len
        · have he0_t : e0 ∈ tail := hexp1_sub.subset (by rw [hexp1_c]; simp)
          have he1_t : e1 ∈ tail := hexp1_sub.subset (by rw [hexp1_c]; simp)
          have he2_t : e2 ∈ tail := hexp1_sub.subset (by rw [hexp1_c]; simp)
          have he0_f : n.factorization e0 = 1 := by simpa using (List.mem_filter.mp (show e0 ∈ exp1 by rw [hexp1_c]; simp)).2
          have he1_f : n.factorization e1 = 1 := by simpa using (List.mem_filter.mp (show e1 ∈ exp1 by rw [hexp1_c]; simp)).2
          have he2_f : n.factorization e2 = 1 := by simpa using (List.mem_filter.mp (show e2 ∈ exp1 by rw [hexp1_c]; simp)).2
          have hpw_e := hexp1_c ▸ hexp1_pw
          have he01 : e0 < e1 := (List.pairwise_cons.mp hpw_e).1 e1 (by simp)
          have he12 : e1 < e2 := (List.pairwise_cons.mp (List.pairwise_cons.mp hpw_e).2).1 e2 (by simp)
          have he0_le : e0 ≤ 23 := by
            have ⟨hpr, hodd, _, _⟩ := htail_pr e0 he0_t
            have : e0 < 29 := by simpa [hexp1_c] using he0_lt
            have hne25 : e0 ≠ 25 := by intro h; rw [h] at hpr; revert hpr; decide
            have hne27 : e0 ≠ 27 := by intro h; rw [h] at hpr; revert hpr; decide
            obtain ⟨m, hm⟩ := hodd; omega
          have he1_le : e1 ≤ 31 := by
            have ⟨hpr, hodd, _, _⟩ := htail_pr e1 he1_t
            have : e1 < 37 := by simpa [hexp1_c] using he1_lt
            have hne33 : e1 ≠ 33 := by intro h; rw [h] at hpr; revert hpr; decide
            have hne35 : e1 ≠ 35 := by intro h; rw [h] at hpr; revert hpr; decide
            obtain ⟨m, hm⟩ := hodd; omega
          have he2_le : e2 ≤ 43 := by
            have ⟨hpr, hodd, _, _⟩ := htail_pr e2 he2_t
            have : e2 < 47 := by simpa [hexp1_c] using he2_lt
            have hne45 : e2 ≠ 45 := by intro h; rw [h] at hpr; revert hpr; decide
            obtain ⟨m, hm⟩ := hodd; omega
          by_cases h7hi : 2 ≤ n.factorization 7
          · -- 7 is in hi, so e0 >= 11! Pick Q = [7, e0, e1, e2]
            have he0_11 : 11 ≤ e0 := by
              have hne7 : e0 ≠ 7 := by intro h; rw [h] at he0_f; omega
              have := htail_eq7 ▸ he0_t
              rcases List.mem_cons.mp this with rfl | hm
              · exact (hne7 rfl).elim
              · exact (htail'_pr e0 hm).2.2.1
            have hfilt : (([7, e0, e1, e2] : List ℕ).filter (fun p => decide (2 ≤ n.factorization p))).length ≤ 1 := by
              simp [h7hi, he0_f, he1_f, he2_f]
            exact ⟨e0, e1, e2, he0_t, he1_t, he2_t, he0_11, he0_le, he01, he1_le, he12, he2_le, hfilt⟩
          · -- 7 is in exp1, so e0 = 7! Pick hi[0] (which is in tail.take 4, so 11 <= hi[0] <= 23!)
            have h7f : n.factorization 7 = 1 := by omega
            have he0_eq7 : e0 = 7 := by
              have h7_in_e : 7 ∈ exp1 := List.mem_filter.mpr ⟨by rw [htail_eq7]; simp, by simp [h7f]⟩
              rw [hexp1_c] at h7_in_e
              rcases List.mem_cons.mp h7_in_e with h | h
              · exact h.symm
              · have := (List.pairwise_cons.mp hpw_e).1 7 h
                have := (htail_pr e0 he0_t).2.2.1; omega
            rcases hhi_c : hi with _ | ⟨h0, hi_rest⟩
            · simp [hhi_c] at hhi_ge2
            · have hh0_t : h0 ∈ tail := hhi_sub.subset (by rw [hhi_c]; simp)
              have hh0_f : 2 ≤ n.factorization h0 := by simpa using (List.mem_filter.mp (show h0 ∈ hi by rw [hhi_c]; simp)).2
              have hh0_11 : 11 ≤ h0 := by
                have hne7 : h0 ≠ 7 := by intro h; rw [h] at hh0_f; omega
                have := htail_eq7 ▸ hh0_t
                rcases List.mem_cons.mp this with rfl | hm
                · exact (hne7 rfl).elim
                · exact (htail'_pr h0 hm).2.2.1
              have hh0_le23 : h0 ≤ 23 := by
                -- Since tail.take 4 has >= 2 elements of hi, hi[0] <= tail[2] <= 23!
                have hsub4 : ((tail.take 4).filter (fun p => decide (2 ≤ n.factorization p))).Sublist hi :=
                  (List.take_sublist 4 tail).filter _
                rcases h4c : (tail.take 4).filter (fun p => decide (2 ≤ n.factorization p)) with _ | ⟨x0, _ | ⟨x1, _⟩⟩
                · simp [h4c] at htk4_hi
                · simp [h4c] at htk4_hi
                · have hx0_hi : x0 ∈ hi := hsub4.subset (by rw [h4c]; simp)
                  have hh0_le_x0 : h0 ≤ x0 := by
                    rw [hhi_c] at hx0_hi
                    rcases List.mem_cons.mp hx0_hi with rfl | hm
                    · exact le_rfl
                    · exact ((List.pairwise_cons.mp (hhi_c ▸ hhi_pw)).1 x0 hm).le
                  have hpw4 : ((tail.take 4).filter (fun p => decide (2 ≤ n.factorization p))).Pairwise (· < ·) :=
                    htail_pw.sublist ((List.take_sublist 4 tail).filter _ |>.trans (List.filter_sublist))
                  have hx01 : x0 < x1 := (List.pairwise_cons.mp (h4c ▸ hpw4)).1 x1 (by simp)
                  have hx0_tk : x0 ∈ tail.take 4 := List.mem_of_mem_filter (by rw [h4c]; simp)
                  have hx1_tk : x1 ∈ tail.take 4 := List.mem_of_mem_filter (by rw [h4c]; simp)
                  have hx1_le31 : x1 ≤ tail[3]'(by omega) := by
                    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx1_tk
                    rw [List.getElem_take]
                    exact pairwise_lt_getElem_le htail_pw (by simp at hj; omega) (by omega)
                  -- Actually x0 < x1 <= tail[3], so x0 is one of tail[0], tail[1], tail[2], hence x0 <= tail[2] <= 23!
                  obtain ⟨j0, hj0, hj0_eq⟩ := List.getElem_of_mem hx0_tk
                  rw [List.getElem_take] at hj0_eq
                  have hj0_lt3 : j0 ≤ 2 := by
                    by_contra h3
                    have hj0_eq3 : j0 = 3 := by simp at hj0; omega
                    subst hj0_eq3
                    omega
                  have := pairwise_lt_getElem_le htail_pw hj0_lt3 (by omega)
                  omega
              have he1_11 : 11 ≤ e1 := by
                have := htail_eq7 ▸ he1_t
                rcases List.mem_cons.mp this with h | hm
                · omega
                · exact (htail'_pr e1 hm).2.2.1
              -- Order h0, e1, e2 (all distinct since h0 has exp >= 2 and e1, e2 have exp = 1)
              have hh0_ne_e1 : h0 ≠ e1 := by intro h; rw [h] at hh0_f; omega
              have hh0_ne_e2 : h0 ≠ e2 := by intro h; rw [h] at hh0_f; omega
              by_cases h_1 : h0 < e1
              · refine ⟨h0, e1, e2, hh0_t, he1_t, he2_t, hh0_11, hh0_le23, h_1, he1_le, he12, he2_le, ?_⟩
                simp [h7f, hh0_f, he1_f, he2_f]
              · by_cases h_2 : h0 < e2
                · refine ⟨e1, h0, e2, he1_t, hh0_t, he2_t, he1_11, by omega, by omega, by omega, h_2, he2_le, ?_⟩
                  simp [h7f, hh0_f, he1_f, he2_f]
                · refine ⟨e1, e2, h0, he1_t, he2_t, hh0_t, he1_11, by omega, he12, by omega, by omega, by omega, ?_⟩
                  simp [h7f, hh0_f, he1_f, he2_f]
    obtain ⟨q2, q3, q4, hq2_t, hq3_t, hq4_t, hq2_11, hq2_23, hq23, hq3_31, hq34, hq4_43, hQ_hi_le1⟩ := hQ_exists
    have ⟨hq2p, _, _, hq2f⟩ := htail_pr q2 hq2_t
    have ⟨hq3p, _, _, hq3f⟩ := htail_pr q3 hq3_t
    have ⟨hq4p, _, _, hq4f⟩ := htail_pr q4 hq4_t
    obtain ⟨prefLen, C, hmem_bq⟩ := baseQuad_exists hq2p hq3p hq4p hq2_11 hq2_23 hq23 hq3_31 hq34 hq4_43
    have hchk_bq := List.all_eq_true.mp all_baseQuads_ok (q2, q3, q4, prefLen, C) hmem_bq
    obtain ⟨hC1, hC274, hS0_ge, hS0_8, D0, hD0_prop, hD0_sum, hD0_cov⟩ := checkQuadBase_sound hchk_bq
    set m0 := 35 * q2 * q3 * q4
    set S0 := 48 * (q2 + 1) * (q3 + 1) * (q4 + 1) - m0
    -- Remaining 8 primes rem = tail without 7, q2, q3, q4
    set rem := tail.filter (fun p => p != 7 && p != q2 && p != q3 && p != q4)
    have hrem_sub : rem.Sublist tail := List.filter_sublist
    have hrem_pw : rem.Pairwise (· < ·) := htail_pw.sublist hrem_sub
    have hrem_nd : rem.Nodup := hrem_pw.imp Nat.ne_of_lt
    have h7_t : 7 ∈ tail := by rw [htail_eq7]; simp
    have hrem_len : rem.length = 8 := by
      have hcomp_len : (tail.filter (fun p => !(p != 7 && p != q2 && p != q3 && p != q4))).length = 4 := by
        have hmem4 : ∀ x, x ∈ tail.filter (fun p => !(p != 7 && p != q2 && p != q3 && p != q4)) ↔
            x ∈ ([7, q2, q3, q4] : List ℕ) := by
          intro x
          simp only [List.mem_filter, Bool.not_and, Bool.or_eq_true, Bool.not_eq_true',
            bne_eq_false_iff_eq, List.mem_cons, List.not_mem_nil, or_false]
          constructor
          · rintro ⟨_, ((rfl | rfl) | rfl) | rfl⟩ <;> simp
          · rintro (rfl | rfl | rfl | rfl)
            · exact ⟨h7_t, by simp⟩
            · exact ⟨hq2_t, by simp⟩
            · exact ⟨hq3_t, by simp⟩
            · exact ⟨hq4_t, by simp⟩
        have hpw1 : (tail.filter (fun p => !(p != 7 && p != q2 && p != q3 && p != q4))).Pairwise (· < ·) :=
          htail_pw.sublist List.filter_sublist
        have hpw2 : ([7, q2, q3, q4] : List ℕ).Pairwise (· < ·) := by
          simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
            forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true]
          exact ⟨⟨by omega, by omega, by omega⟩, ⟨hq23, hq23.trans hq34⟩, hq34, fun _ h => h.elim⟩
        have hperm := (List.perm_ext_iff_of_nodup (hpw1.imp Nat.ne_of_lt) (hpw2.imp Nat.ne_of_lt)).mpr hmem4
        simpa using hperm.length_eq
      have hsum := filter_length_add_not (fun p => p != 7 && p != q2 && p != q3 && p != q4) tail
      change rem.length + (tail.filter (fun p => !(p != 7 && p != q2 && p != q3 && p != q4))).length = tail.length at hsum
      omega
    have hrem_not_dvd_m0 : ∀ r ∈ rem, ¬ r ∣ m0 := by
      intro r hr hdiv
      have hr_t := hrem_sub.subset hr
      have hrp := (htail_pr r hr_t).1
      have hr_filt := (List.mem_filter.mp hr).2
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hr_filt
      have hr5 : r ≠ 5 := by have := (htail_pr r hr_t).2.2.1; omega
      have h7p : Nat.Prime 7 := by decide
      have h35 : ¬ r ∣ 35 := by
        intro h; change r ∣ 5 * 7 at h
        rcases hrp.dvd_mul.mp h with h1 | h2
        · exact hr5 ((Nat.prime_dvd_prime_iff_eq hrp h5_prime).mp h1)
        · exact hr_filt.1.1.1 ((Nat.prime_dvd_prime_iff_eq hrp h7p).mp h2)
      rcases hrp.dvd_mul.mp hdiv with h1 | h2
      · rcases hrp.dvd_mul.mp h1 with h11 | h12
        · rcases hrp.dvd_mul.mp h11 with h111 | h112
          · exact h35 h111
          · exact hr_filt.1.1.2 ((Nat.prime_dvd_prime_iff_eq hrp hq2p).mp h112)
        · exact hr_filt.1.2 ((Nat.prime_dvd_prime_iff_eq hrp hq3p).mp h12)
      · exact hr_filt.2 ((Nat.prime_dvd_prime_iff_eq hrp hq4p).mp h2)
    -- Split rem = r1 :: r2 :: r3 :: rem3
    rcases hrem_eq : rem with _ | ⟨r1, _ | ⟨r2, _ | ⟨r3, rem3⟩⟩⟩
    · simp [hrem_eq] at hrem_len
    · simp [hrem_eq] at hrem_len
    · simp [hrem_eq] at hrem_len
    · have hr1_le : r1 ≤ 47 := by
        obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 0 (by omega)
        have hr1_eq : r1 = tail[j] := by simp [hrem_eq] at heq; exact heq
        have hj4 : j ≤ 4 := by omega
        have := pairwise_lt_getElem_le htail_pw hj4 (by omega)
        omega
      have hr2_le : r2 ≤ 89 := by
        obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 1 (by omega)
        have hr2_eq : r2 = tail[j] := by simp [hrem_eq] at heq; exact heq
        have hj5 : j ≤ 5 := by omega
        have := pairwise_lt_getElem_le htail_pw hj5 (by omega)
        omega
      have hr3_le : r3 ≤ 157 := by
        obtain ⟨j, hj, hle, heq⟩ := sublist_getElem_le hrem_sub htail_pw 2 (by omega)
        have hr3_eq : r3 = tail[j] := by simp [hrem_eq] at heq; exact heq
        have hj6 : j ≤ 6 := by omega
        have := pairwise_lt_getElem_le htail_pw hj6 (by omega)
        omega
      have hrem_pw' := hrem_eq ▸ hrem_pw
      have hr1_lt := (List.pairwise_cons.mp hrem_pw').1
      have hr2_lt := (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).1
      have hr3_lt := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).1
      have hrem3_pw := (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hrem_pw').2).2).2
      have ⟨hr1p, _, hr1_7, hr1f⟩ := htail_pr r1 (hrem_sub.subset (by rw [hrem_eq]; simp))
      have ⟨hr2p, _, hr2_7, hr2f⟩ := htail_pr r2 (hrem_sub.subset (by rw [hrem_eq]; simp))
      have ⟨hr3p, _, hr3_7, hr3f⟩ := htail_pr r3 (hrem_sub.subset (by rw [hrem_eq]; simp))
      have hr1_11 : 11 ≤ r1 := by
        have hne7 : r1 ≠ 7 := by
          have := (List.mem_filter.mp (show r1 ∈ rem by rw [hrem_eq]; simp)).2
          simp only [Bool.and_eq_true, bne_iff_ne] at this; exact this.1.1.1
        have := htail_eq7 ▸ hrem_sub.subset (show r1 ∈ rem by rw [hrem_eq]; simp)
        rcases List.mem_cons.mp this with rfl | hm
        · exact (hne7 rfl).elim
        · exact (htail'_pr r1 hm).2.2.1
      have hr2_13 : 13 ≤ r2 := by
        have := hr1_lt r2 (by simp)
        have ⟨_, hodd, _, _⟩ := htail_pr r2 (hrem_sub.subset (by rw [hrem_eq]; simp))
        obtain ⟨m, hm⟩ := hodd; omega
      have hr3_17 : 17 ≤ r3 := by
        have := hr2_lt r3 (by simp)
        have ⟨hpr, hodd, _, _⟩ := htail_pr r3 (hrem_sub.subset (by rw [hrem_eq]; simp))
        have hne15 : r3 ≠ 15 := by intro h; rw [h] at hpr; revert hpr; decide
        obtain ⟨m, hm⟩ := hodd; omega
      -- Lift step 1: r1
      obtain ⟨D1, hD1, hS1, hcov1⟩ := covered_mul_prime_pow hr1p
        (hrem_not_dvd_m0 r1 (by rw [hrem_eq]; simp)) hr1f hC1
        (fun d hd => (hD0_prop d hd).1) (fun d hd => (hD0_prop d hd).2)
        hD0_sum hD0_cov (by nlinarith only [hC274, hr1_le, hS0_ge])
      have hs1_ge : 12 * 60067 ≤ sigma 1 (r1 ^ n.factorization r1) * S0 := by
        have hge := sigma_prime_pow_ge_succ hr1p hr1f; nlinarith only [hge, hr1_11, hS0_ge]
      -- Lift step 2: r2
      have hr2_nd : ¬ r2 ∣ m0 * r1 ^ n.factorization r1 := by
        intro hdiv
        rcases hr2p.dvd_mul.mp hdiv with h1 | h2
        · exact hrem_not_dvd_m0 r2 (by rw [hrem_eq]; simp) h1
        · have heq := (Nat.prime_dvd_prime_iff_eq hr2p hr1p).mp (hr2p.dvd_of_dvd_pow h2)
          have := hr1_lt r2 (by simp); omega
      obtain ⟨D2, hD2, hS2, hcov2⟩ := covered_mul_prime_pow hr2p hr2_nd hr2f hC1
        (fun d hd => (hD1 d hd).1) (fun d hd => (hD1 d hd).2)
        hS1 hcov1 (by nlinarith only [hC274, hr2_le, hs1_ge])
      have hs2_ge : 14 * (12 * 60067) ≤ sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0) := by
        have hge := sigma_prime_pow_ge_succ hr2p hr2f; nlinarith only [hge, hr2_13, hs1_ge]
      -- Lift step 3: r3
      have hr3_nd : ¬ r3 ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 := by
        intro hdiv
        rcases hr3p.dvd_mul.mp hdiv with h1 | h2
        · rcases hr3p.dvd_mul.mp h1 with h11 | h12
          · exact hrem_not_dvd_m0 r3 (by rw [hrem_eq]; simp) h11
          · have heq := (Nat.prime_dvd_prime_iff_eq hr3p hr1p).mp (hr3p.dvd_of_dvd_pow h12)
            have := hr1_lt r3 (by simp); omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hr3p hr2p).mp (hr3p.dvd_of_dvd_pow h2)
          have := hr2_lt r3 (by simp); omega
      obtain ⟨D3, hD3, hS3, hcov3⟩ := covered_mul_prime_pow hr3p hr3_nd hr3f hC1
        (fun d hd => (hD2 d hd).1) (fun d hd => (hD2 d hd).2)
        hS2 hcov2 (by nlinarith only [hC274, hr3_le, hs2_ge])
      have hs3_ge : 18 * (14 * (12 * 60067)) ≤
          sigma 1 (r3 ^ n.factorization r3) *
            (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0)) := by
        have hge := sigma_prime_pow_ge_succ hr3p hr3f; nlinarith only [hge, hr3_17, hs2_ge]
      -- Lift step 4: rem3
      have hrem3_nd : ∀ r ∈ rem3, ¬ r ∣ m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 := by
        intro r hr hdiv
        have hrp := (htail_pr r (hrem_sub.subset (by rw [hrem_eq]; simp [hr]))).1
        rcases hrp.dvd_mul.mp hdiv with h1 | h2
        · rcases hrp.dvd_mul.mp h1 with h11 | h12
          · rcases hrp.dvd_mul.mp h11 with h111 | h112
            · exact hrem_not_dvd_m0 r (by rw [hrem_eq]; simp [hr]) h111
            · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr1p).mp (hrp.dvd_of_dvd_pow h112)
              have := hr1_lt r (by simp [hr]); omega
          · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr2p).mp (hrp.dvd_of_dvd_pow h12)
            have := hr2_lt r (by simp [hr]); omega
        · have heq := (Nat.prime_dvd_prime_iff_eq hrp hr3p).mp (hrp.dvd_of_dvd_pow h2)
          have := hr3_lt r hr; omega
      obtain ⟨Df, hDf, hSf, hcovf⟩ := covered_mul_list (f := n.factorization) hC1 hrem3_pw
        (fun r hr => let h := htail_pr r (hrem_sub.subset (by rw [hrem_eq]; simp [hr])); ⟨h.1, h.2.2.2⟩)
        hrem3_nd hD3 hS3 hcov3
        (fun r hr => by
          have hle := hp_le_458618 r (hrem_sub.subset (by rw [hrem_eq]; simp [hr]))
          nlinarith only [hC274, hle, hs3_ge])
      -- Show m_final divides n and <= n
      have htail_perm : tail.Perm (7 :: q2 :: q3 :: q4 :: rem) := by
        apply (List.perm_ext_iff_of_nodup htail_nd ?_).mpr
        · intro x
          simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq]
          constructor
          · intro hx
            by_cases h1 : x = 7; · exact Or.inl h1
            by_cases h2 : x = q2; · exact Or.inr (Or.inl h2)
            by_cases h3 : x = q3; · exact Or.inr (Or.inr (Or.inl h3))
            by_cases h4 : x = q4; · exact Or.inr (Or.inr (Or.inr (Or.inl h4)))
            exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hx, ⟨⟨h1, h2⟩, h3⟩, h4⟩)))
          · rintro (rfl | rfl | rfl | rfl | ⟨hx, _⟩)
            · exact h7_t
            · exact hq2_t
            · exact hq3_t
            · exact hq4_t
            · exact hx
        · refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, hrem_nd⟩⟩⟩⟩
          · simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
            rintro (h | h | h | ⟨_, ⟨⟨h, _⟩, _⟩, _⟩) <;> omega
          · simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
            rintro (h | h | ⟨_, ⟨⟨_, h⟩, _⟩, _⟩) <;> omega
          · simp only [List.mem_cons, rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
            rintro (h | ⟨_, ⟨_, h⟩, _⟩) <;> omega
          · simp only [rem, List.mem_filter, Bool.and_eq_true, bne_iff_ne]
            rintro ⟨_, _, h⟩; exact h rfl
      have hmf_dvd_n : m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 *
          (rem3.map (fun r => r ^ n.factorization r)).prod ∣ n := by
        have h1 : m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 *
            (rem3.map (fun r => r ^ n.factorization r)).prod =
            5 * (7 * q2 * q3 * q4) * (rem.map (fun r => r ^ n.factorization r)).prod := by
          rw [hrem_eq]; simp only [m0, List.map_cons, List.prod_cons]; ring
        rw [h1]
        conv_rhs => rw [hn_eq, (htail_perm.map _).prod_eq]
        simp only [List.map_cons, List.prod_cons]
        have hd7 : 7 ∣ 7 ^ k7 := dvd_pow_self 7 (by omega)
        have hd2 : q2 ∣ q2 ^ n.factorization q2 := dvd_pow_self q2 (by omega)
        have hd3 : q3 ∣ q3 ^ n.factorization q3 := dvd_pow_self q3 (by omega)
        have hd4 : q4 ∣ q4 ^ n.factorization q4 := dvd_pow_self q4 (by omega)
        have hmul : 7 * q2 * q3 * q4 ∣ 7 ^ k7 * (q2 ^ n.factorization q2 * (q3 ^ n.factorization q3 * q4 ^ n.factorization q4)) := by
          simpa only [mul_assoc] using mul_dvd_mul hd7 (mul_dvd_mul hd2 (mul_dvd_mul hd3 hd4))
        simpa only [mul_assoc] using mul_dvd_mul_left 5 (mul_dvd_mul_right hmul (rem.map (fun r => r ^ n.factorization r)).prod)
      have hmf_le_n : m0 * r1 ^ n.factorization r1 * r2 ^ n.factorization r2 * r3 ^ n.factorization r3 *
          (rem3.map (fun r => r ^ n.factorization r)).prod ≤ n := Nat.le_of_dvd hn_pos hmf_dvd_n
      have hDf_pdiv : Df ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨h1, h2⟩ := hDf d hd
        exact Nat.mem_properDivisors.mpr ⟨h1.trans hmf_dvd_n, lt_of_lt_of_le h2 hmf_le_n⟩
      -- Show E < 8 * (q2+1) * (q3+1) * (q4+1) * sigma(rem)
      have hsig_rem_eq : (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod *
            (sigma 1 (r3 ^ n.factorization r3) *
              (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0))) =
          (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 := by
        rw [hrem_eq]; simp only [List.map_cons, List.prod_cons]; ring
      have hsig_n_prod : sigma 1 n = 6 * sigma 1 (7 ^ k7) * sigma 1 (q2 ^ n.factorization q2) *
          sigma 1 (q3 ^ n.factorization q3) * sigma 1 (q4 ^ n.factorization q4) *
          (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
        have hcop_all : ∀ a ∈ (5 :: tail).toFinset, ∀ b ∈ (5 :: tail).toFinset, a ≠ b →
            Nat.Coprime (a ^ n.factorization a) (b ^ n.factorization b) := by
          intro a ha b hb hab
          have hap := (hps_ge5 a (by rw [hps_eq]; exact List.mem_toFinset.mp ha)).1
          have hbp := (hps_ge5 b (by rw [hps_eq]; exact List.mem_toFinset.mp hb)).1
          exact ((Nat.coprime_primes hap hbp).mpr hab).pow _ _
        have hn_fac := Nat.prod_factorization_pow_eq_self hn0
        rw [Finsupp.prod, Nat.support_factorization, hpf_eq] at hn_fac
        conv_lhs =>
          rw [← hn_fac, sigma_prod_coprime hcop_all,
            ← prod_map_eq_finset_prod_of_nodup (hps_eq ▸ hps_nd),
            List.map_cons, List.prod_cons, hk_eq1, sigma_one_prime_pow_one h5_prime,
            (htail_perm.map _).prod_eq]
        simp only [List.map_cons, List.prod_cons]
        ring
      have hE_bound : E < 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
          (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
        have hord_sig : ∀ p : ℕ, p.Prime → 1 ≤ n.factorization p →
            sigma 1 (p ^ n.factorization p) * sigma 1 (ordCompl[p] n) = sigma 1 n := by
          intro p hp _
          have h1 := (Nat.ordProj_mul_ordCompl_eq_self n p).symm
          have hcop := (Nat.coprime_ordCompl hp hn0).pow_left (n.factorization p)
          conv_rhs => rw [h1, isMultiplicative_sigma.map_mul_of_coprime hcop]
        have h7p : Nat.Prime 7 := by decide
        have hs7_1 : sigma 1 (7 ^ 1) = 8 := sigma_one_prime_pow_one h7p
        by_cases h7e : n.factorization 7 = 1
        · by_cases h2e : n.factorization q2 = 1
          · by_cases h3e : n.factorization q3 = 1
            · by_cases h4e : n.factorization q4 = 1
              · -- All 4 have exp = 1: use ordCompl[5]
                have hlt := excess_lt_sigma_ordCompl hn0 h5_prime (by omega) hprim
                have h5s := hord_sig 5 h5_prime (by omega)
                rw [hk_eq1] at hlt h5s
                rw [sigma_one_prime_pow_one h5_prime, hsig_n_prod,
                  show k7 = 1 from h7e, h2e, h3e, h4e, hs7_1,
                  sigma_one_prime_pow_one hq2p, sigma_one_prime_pow_one hq3p, sigma_one_prime_pow_one hq4p] at h5s
                have heq : sigma 1 (n / 5 ^ 1) = 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
                    (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by linarith
                omega
              · -- q4 has exp >= 2, others = 1: use ordCompl[q4]
                have hlt := excess_lt_sigma_ordCompl hn0 hq4p hq4f hprim
                have hqs := hord_sig q4 hq4p hq4f
                rw [hsig_n_prod, show k7 = 1 from h7e, h2e, h3e, hs7_1,
                  sigma_one_prime_pow_one hq2p, sigma_one_prime_pow_one hq3p] at hqs
                have hpos : 0 < sigma 1 (q4 ^ n.factorization q4) := by
                  have := sigma_prime_pow_ge_succ hq4p hq4f; omega
                have heq : sigma 1 (ordCompl[q4] n) = 6 * 8 * (q2 + 1) * (q3 + 1) *
                    (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
                  apply (Nat.mul_right_inj hpos.ne').mp; linarith
                have h6lt : 6 ≤ q4 + 1 := by omega
                have : sigma 1 (ordCompl[q4] n) ≤ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
                    (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
                  rw [heq]
                  have h1 : 6 * (8 * (q2 + 1) * (q3 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) ≤
                      (q4 + 1) * (8 * (q2 + 1) * (q3 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) :=
                    Nat.mul_le_mul_right _ h6lt
                  linarith
                omega
            · -- q3 has exp >= 2, so q4 has exp = 1 (by hQ_hi_le1)
              have h4e : n.factorization q4 = 1 := by
                by_contra h4ne
                simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization q3 by omega,
                  show 2 ≤ n.factorization q4 by omega, decide_true, ite_true] at hQ_hi_le1
                split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
              have hlt := excess_lt_sigma_ordCompl hn0 hq3p hq3f hprim
              have hqs := hord_sig q3 hq3p hq3f
              rw [hsig_n_prod, show k7 = 1 from h7e, h2e, h4e, hs7_1,
                sigma_one_prime_pow_one hq2p, sigma_one_prime_pow_one hq4p] at hqs
              have hpos : 0 < sigma 1 (q3 ^ n.factorization q3) := by
                have := sigma_prime_pow_ge_succ hq3p hq3f; omega
              have heq : sigma 1 (ordCompl[q3] n) = 6 * 8 * (q2 + 1) * (q4 + 1) *
                  (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
                apply (Nat.mul_right_inj hpos.ne').mp; linarith
              have h6lt : 6 ≤ q3 + 1 := by omega
              have : sigma 1 (ordCompl[q3] n) ≤ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
                  (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
                rw [heq]
                have h1 : 6 * (8 * (q2 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) ≤
                    (q3 + 1) * (8 * (q2 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) :=
                  Nat.mul_le_mul_right _ h6lt
                linarith
              omega
          · -- q2 has exp >= 2, so q3, q4 have exp = 1
            have h3e : n.factorization q3 = 1 := by
              by_contra h3ne
              simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization q2 by omega,
                show 2 ≤ n.factorization q3 by omega, decide_true, ite_true] at hQ_hi_le1
              split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
            have h4e : n.factorization q4 = 1 := by
              by_contra h4ne
              simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization q2 by omega,
                show 2 ≤ n.factorization q4 by omega, decide_true, ite_true] at hQ_hi_le1
              split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
            have hlt := excess_lt_sigma_ordCompl hn0 hq2p hq2f hprim
            have hqs := hord_sig q2 hq2p hq2f
            rw [hsig_n_prod, show k7 = 1 from h7e, h3e, h4e, hs7_1,
              sigma_one_prime_pow_one hq3p, sigma_one_prime_pow_one hq4p] at hqs
            have hpos : 0 < sigma 1 (q2 ^ n.factorization q2) := by
              have := sigma_prime_pow_ge_succ hq2p hq2f; omega
            have heq : sigma 1 (ordCompl[q2] n) = 6 * 8 * (q3 + 1) * (q4 + 1) *
                (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
              apply (Nat.mul_right_inj hpos.ne').mp; linarith
            have h6lt : 6 ≤ q2 + 1 := by omega
            have : sigma 1 (ordCompl[q2] n) ≤ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
                (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
              rw [heq]
              have h1 : 6 * (8 * (q3 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) ≤
                  (q2 + 1) * (8 * (q3 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) :=
                Nat.mul_le_mul_right _ h6lt
              linarith
            omega
        · -- 7 has exp >= 2, so q2, q3, q4 have exp = 1
          have h2e : n.factorization q2 = 1 := by
            by_contra h2ne
            simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization 7 by omega,
              show 2 ≤ n.factorization q2 by omega, decide_true, ite_true] at hQ_hi_le1
            split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
          have h3e : n.factorization q3 = 1 := by
            by_contra h3ne
            simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization 7 by omega,
              show 2 ≤ n.factorization q3 by omega, decide_true, ite_true] at hQ_hi_le1
            split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
          have h4e : n.factorization q4 = 1 := by
            by_contra h4ne
            simp only [List.filter_cons, List.filter_nil, show 2 ≤ n.factorization 7 by omega,
              show 2 ≤ n.factorization q4 by omega, decide_true, ite_true] at hQ_hi_le1
            split_ifs at hQ_hi_le1 <;> simp at hQ_hi_le1 <;> omega
          have hlt := excess_lt_sigma_ordCompl hn0 h7p hk7_lo hprim
          have hqs := hord_sig 7 h7p hk7_lo
          rw [hsig_n_prod, h2e, h3e, h4e,
            sigma_one_prime_pow_one hq2p, sigma_one_prime_pow_one hq3p, sigma_one_prime_pow_one hq4p] at hqs
          have hpos : 0 < sigma 1 (7 ^ k7) := by
            have := sigma_prime_pow_ge_succ h7p hk7_lo; omega
          have heq : sigma 1 (ordCompl[7] n) = 6 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
              (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
            apply (Nat.mul_right_inj hpos.ne').mp; linarith
          have : sigma 1 (ordCompl[7] n) ≤ 8 * (q2 + 1) * (q3 + 1) * (q4 + 1) *
              (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
            rw [heq]
            have h1 : 6 * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) ≤
                8 * ((q2 + 1) * (q3 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod) :=
              Nat.mul_le_mul_right _ (by decide)
            linarith
          omega
      have hrem_sig_ge1 : 1 ≤ (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod :=
        Nat.one_le_of_lt (List.prod_pos (fun x hx => by
          obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
          have h := htail_pr r (hrem_sub.subset hr)
          have := sigma_prime_pow_ge_succ h.1 h.2.2.2; omega))
      have hE_le_top : E ≤ (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod *
          (sigma 1 (r3 ^ n.factorization r3) *
            (sigma 1 (r2 ^ n.factorization r2) * (sigma 1 (r1 ^ n.factorization r1) * S0))) - C := by
        rw [hsig_rem_eq]
        have h1 : (8 * (q2 + 1) * (q3 + 1) * (q4 + 1) + 274) *
            (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod ≤
            (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 := by
          rw [mul_comm]; exact Nat.mul_le_mul_left _ hS0_8
        have h2 : C ≤ 274 * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
          calc C ≤ 274 := hC274
            _ = 274 * 1 := by ring
            _ ≤ 274 * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod :=
              Nat.mul_le_mul_left 274 hrem_sig_ge1
        have h3 : E + C ≤ (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod * S0 := by
          have hmul : (8 * (q2 + 1) * (q3 + 1) * (q4 + 1) + 274) *
              (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod =
              8 * (q2 + 1) * (q3 + 1) * (q4 + 1) * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod +
              274 * (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by ring
          omega
        omega
      obtain ⟨t, ht, htsum⟩ := hcovf E (by omega) hE_le_top
      exact pseudoperfect_of_excess_subset ha (ht.trans hDf_pdiv) (by rwa [← sigma_one_apply])
  · -- SMALL EXCESS CASE (E < 274)
    have hE_lt274 : E < 274 := by omega
    have hsuf11_tail : SuffixComplete 11 smallPrimes.tail := by
      simpa [smallPrimes] using hsuf11
    have hres := dfs5_sound hn_lim ha hk7_lo hE_lt274 hE_mod4 dfs5_ok le_rfl hsuf11_tail
      htail'_pw htail'_pr .nil (by simp) (by simp) rfl rfl (by simp) (by omega) (by simpa using hn_eq7)
    rcases hres with hpseud | hspec
    · exact hpseud
    · exfalso
      simp only [List.reverse_nil, List.nil_append] at hspec
      have hsort7 : n.primeFactors.sort (· ≤ ·) = 5 :: 7 :: tail' := by rw [← htail_eq7]; exact hps_eq
      have hndvd : ∀ r, r.Prime → 11 ≤ r → (tail'.take 4).reverse.contains r = false →
          r < (tail'.take 4).reverse.headD 0 → ¬ r ∣ n :=
        fun r hrp hr11 hnot hlt => not_dvd_of_lt_take4' hn0 hrp hr11 hsort7 htail'_pw hnot hlt
      simp only [isSpecialSmallE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
        Bool.not_eq_true', decide_eq_true_eq] at hspec
      rcases hspec with (((((((((h2 | h10) | h34) | h38) | ⟨⟨h14, h13n⟩, h13lt⟩) |
          ⟨⟨h22, h17n⟩, h17lt⟩) | ⟨⟨⟨h26, h13n⟩, h19n⟩, h19lt⟩) |
          ⟨⟨h46, h11n⟩, h11lt⟩) | ⟨h50, (⟨h19n, h19lt⟩ | ⟨h13n, h13lt⟩)⟩) |
          ⟨⟨⟨h62, h11n⟩, h19n⟩, h19lt⟩)
      · exact checkSmallE_sound smallE_basic_ok.1 (by omega) hn_lim ha hprim
          (h2 ▸ hsig_n_eq) (by simp) (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · -- E = 10: split by 11, 13, 17, 19, 23
        by_cases h11 : 11 ∣ n
        · by_cases h13 : 13 ∣ n
          · by_cases h17 : 17 ∣ n
            · by_cases h19 : 19 ∣ n
              · by_cases h23 : 23 ∣ n
                · exact checkSmallE_sound smallE_10_c_ok (by omega) hn_lim ha hprim
                    (h10 ▸ hsig_n_eq) (by simp)
                    (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
                    hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
                · exact checkSmallE_sound smallE_10_b_ok.2 (by omega) hn_lim ha hprim
                    (h10 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h23)
                    (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
                    hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
              · exact checkSmallE_sound smallE_10_b_ok.1 (by omega) hn_lim ha hprim
                  (h10 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h19)
                  (by intro r hr; simp at hr; rcases hr with rfl | rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
                  hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
            · exact checkSmallE_sound smallE_10_a_ok.2.2 (by omega) hn_lim ha hprim
                (h10 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h17)
                (by intro r hr; simp at hr; rcases hr with rfl | rfl <;> exact ⟨by decide, ‹_›⟩)
                hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
          · exact checkSmallE_sound smallE_10_a_ok.2.1 (by omega) hn_lim ha hprim
              (h10 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h13)
              (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h11⟩)
              hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
        · exact checkSmallE_sound smallE_10_a_ok.1 (by omega) hn_lim ha hprim
            (h10 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h11) (by simp)
            hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.2.2.1 (by omega) hn_lim ha hprim
          (h34 ▸ hsig_n_eq) (by simp) (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.2.2.2.1 (by omega) hn_lim ha hprim
          (h38 ▸ hsig_n_eq) (by simp) (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.1 (by omega) hn_lim ha hprim
          (h14 ▸ hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 13 (by decide) (by decide) h13n h13lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.1 (by omega) hn_lim ha hprim
          (h22 ▸ hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 17 (by decide) (by decide) h17n h17lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.2.1 (by omega) hn_lim ha hprim
          (h26 ▸ hsig_n_eq)
          (by
            intro r hr; simp at hr
            rcases hr with rfl | rfl
            · exact hndvd 13 (by decide) (by decide) h13n (by omega)
            · exact hndvd 19 (by decide) (by decide) h19n h19lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.2.2.2.2.1 (by omega) hn_lim ha hprim
          (h46 ▸ hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 11 (by decide) (by decide) h11n h11lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · -- E = 50, 19 not dividing n: split on 13 ∣ n
        by_cases h13 : 13 ∣ n
        · exact checkSmallE_sound smallE_50_ok.2 (by omega) hn_lim ha hprim
            (h50 ▸ hsig_n_eq)
            (by intro r hr; simp at hr; subst hr; exact hndvd 19 (by decide) (by decide) h19n h19lt)
            (by intro r hr; simp at hr; subst hr; exact ⟨by decide, h13⟩)
            hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
        · exact checkSmallE_sound smallE_50_ok.1 (by omega) hn_lim ha hprim
            (h50 ▸ hsig_n_eq) (by intro r hr; simp at hr; subst hr; exact h13) (by simp)
            hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · -- E = 50, 13 not dividing n
        exact checkSmallE_sound smallE_50_ok.1 (by omega) hn_lim ha hprim
          (h50 ▸ hsig_n_eq)
          (by intro r hr; simp at hr; subst hr; exact hndvd 13 (by decide) (by decide) h13n h13lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7
      · exact checkSmallE_sound smallE_basic_ok.2.2.2.2.2.2.2 (by omega) hn_lim ha hprim
          (h62 ▸ hsig_n_eq)
          (by
            intro r hr; simp at hr
            rcases hr with rfl | rfl
            · exact hndvd 11 (by decide) (by decide) h11n (by omega)
            · exact hndvd 19 (by decide) (by decide) h19n h19lt)
          (by simp) hk7_lo hk7_hi htail'_pw htail'_pr htail'_len hn_eq7

end OddWeird13V5Le1

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1.H2 :=
  OddWeird13V5Le1.main_proof
