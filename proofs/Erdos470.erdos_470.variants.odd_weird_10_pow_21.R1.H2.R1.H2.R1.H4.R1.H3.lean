import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Proof of Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H4.R1.H3:
every odd primitive abundant number below 10^21 coprime to 3 with 13 distinct prime factors
and 5^2 exactly dividing it is pseudoperfect. -/

namespace OddWeird13V5Eq2

open Finset ArithmeticFunction

def LIMIT : ℕ := 10 ^ 21

/- Section 1: Basic divisor-sum and subset-sum helpers -/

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

lemma sigma_prime_pow_ge_succ {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e) :
    p + 1 ≤ sigma 1 (p ^ e) := by
  have h1 : sigma 1 (p ^ 1) ≤ sigma 1 (p ^ e) := by
    rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
  rw [sigma_one_prime_pow_one hp] at h1
  exact h1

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

lemma excess_lt_sigma_ordCompl5 {n : ℕ} (hn0 : n ≠ 0) (hk : n.factorization 5 = 2)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) :
    sigma 1 n - 2 * n < sigma 1 (ordCompl[5] n) := by
  set u := ordCompl[5] n
  have h5 : Nat.Prime 5 := by decide
  have hn_eq : n = 25 * u := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self n 5).symm
    change n = 5 ^ n.factorization 5 * u at h
    rw [hk] at h
    exact h
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop2 : Nat.Coprime 25 u := by
    have := (Nat.coprime_ordCompl h5 hn0).pow_left 2
    simpa using this
  have hcop1 : Nat.Coprime 5 u := Nat.coprime_ordCompl h5 hn0
  set m := 5 * u
  have hm_mul : 5 * m = n := by rw [hn_eq]; ring
  have hm_pos : 0 < m := by
    have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
    omega
  have hm_pdiv : m ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨⟨5, by omega⟩, by omega⟩
  have hm_def : sigma 1 m < 2 * m := by
    have hd := hprim m hm_pdiv
    unfold Nat.Deficient at hd
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hsig25 : sigma 1 25 = 31 := by decide
  have hsig5 : sigma 1 5 = 6 := by decide
  have hsn : sigma 1 n = 31 * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop2, hsig25]
  have hsm : sigma 1 m = 6 * sigma 1 u := by
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop1, hsig5]
  have hsigu_pos : 0 < sigma 1 u := by
    rw [sigma_one_apply]
    exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
      (Nat.pos_of_ne_zero hu0)) ⟨1, Nat.one_mem_divisors.mpr hu0⟩
  omega

/- Section 2: Covered intervals, multiplicative lifting, and 390 base quads -/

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

def quadBaseProperDivs (q1 q2 q3 q4 : ℕ) : List ℕ :=
  let all := [1, 5, 25].flatMap (fun a =>
    [1, q1].flatMap (fun b =>
      [1, q2].flatMap (fun c =>
        [1, q3].flatMap (fun d =>
          [1, q4].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· < 25 * q1 * q2 * q3 * q4))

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

def checkQuadBase (q1 q2 q3 q4 prefLen C : ℕ) : Bool :=
  let m := 25 * q1 * q2 * q3 * q4
  let ds := quadBaseProperDivs q1 q2 q3 q4
  let pref := ds.take prefLen
  let rest := ds.drop prefLen
  let S_pref := pref.sum
  let bits := subsetMask pref
  strictlyInc ds &&
  ds.all (fun d => m % d == 0 && decide (d < m)) &&
  (ds.sum == 31 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) - m) &&
  decide (324527 ≤ ds.sum ∧ 6 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) ≤ ds.sum) &&
  decide (1 ≤ C ∧ 2 * C ≤ S_pref ∧ C ≤ 630) &&
  checkBitsRange bits C (S_pref - C) &&
  checkGreedy C S_pref rest

lemma list_sum_eq_toFinset_sum : ∀ {l : List ℕ}, l.Nodup → ∑ d ∈ l.toFinset, d = l.sum
  | [], _ => by simp
  | a :: as, hnd => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    rw [List.toFinset_cons, Finset.sum_insert (by simpa using hna), List.sum_cons,
      list_sum_eq_toFinset_sum hnd']

lemma checkQuadBase_sound {q1 q2 q3 q4 prefLen C : ℕ}
    (hchk : checkQuadBase q1 q2 q3 q4 prefLen C = true) :
    let m := 25 * q1 * q2 * q3 * q4
    let S := 31 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) - m
    1 ≤ C ∧ C ≤ 630 ∧ 324527 ≤ S ∧ 6 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) ≤ S ∧
    ∃ D : Finset ℕ,
      (∀ d ∈ D, d ∣ m ∧ d < m) ∧
      ∑ d ∈ D, d = S ∧
      Covered D C (S - C) := by
  simp only [checkQuadBase, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hchk
  obtain ⟨⟨⟨⟨⟨⟨hinc, hdvd⟩, hsum⟩, hSlo, hS6⟩, hC1, hC2, hC3⟩, hbits⟩, hgreedy⟩ := hchk
  set m := 25 * q1 * q2 * q3 * q4
  set ds := quadBaseProperDivs q1 q2 q3 q4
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
  refine ⟨hC1, hC3, hsum ▸ hSlo, hsum ▸ hS6, ds.toFinset, ?_, ?_, hcov_all⟩
  · intro d hd
    have hdm := List.mem_toFinset.mp hd
    obtain ⟨h1, h2⟩ := hdvd d hdm
    exact ⟨Nat.dvd_of_mod_eq_zero h1, h2⟩
  · rw [list_sum_eq_toFinset_sum hnd, hsum]

def baseQuads1 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7, 11, 13, 17, 8, 28), (7, 11, 13, 19, 9, 35), (7, 11, 13, 23, 8, 28), (7, 11, 13, 29, 9, 29),
  (7, 11, 13, 31, 8, 35), (7, 11, 13, 37, 8, 35), (7, 11, 13, 41, 9, 35), (7, 11, 13, 43, 10, 35),
  (7, 11, 13, 47, 9, 35), (7, 11, 17, 19, 9, 40), (7, 11, 17, 23, 9, 28), (7, 11, 17, 29, 9, 40),
  (7, 11, 17, 31, 9, 46), (7, 11, 17, 37, 8, 40), (7, 11, 17, 41, 9, 46), (7, 11, 17, 43, 9, 46),
  (7, 11, 17, 47, 9, 46), (7, 11, 19, 23, 7, 23), (7, 11, 19, 29, 9, 40), (7, 11, 19, 31, 8, 35),
  (7, 11, 19, 37, 8, 40), (7, 11, 19, 41, 10, 70), (7, 11, 19, 43, 10, 65), (7, 11, 19, 47, 10, 70),
  (7, 11, 23, 29, 9, 51), (7, 11, 23, 31, 9, 46), (7, 11, 23, 37, 9, 58), (7, 11, 23, 41, 9, 51),
  (7, 11, 23, 43, 9, 58), (7, 11, 23, 47, 9, 58), (7, 11, 29, 31, 8, 29), (7, 11, 29, 37, 9, 58),
  (7, 11, 29, 41, 9, 51), (7, 11, 29, 43, 9, 58), (7, 11, 29, 47, 9, 58), (7, 11, 31, 37, 8, 35),
  (7, 11, 31, 41, 11, 71), (7, 11, 31, 43, 11, 71), (7, 11, 31, 47, 9, 46), (7, 11, 37, 41, 8, 40),
  (7, 11, 37, 43, 12, 65), (7, 11, 37, 47, 9, 58), (7, 11, 41, 43, 11, 71), (7, 11, 41, 47, 12, 153),
  (7, 13, 17, 19, 9, 35), (7, 13, 17, 23, 10, 35), (7, 13, 17, 29, 8, 29), (7, 13, 17, 31, 8, 35),
  (7, 13, 17, 37, 8, 35), (7, 13, 17, 41, 10, 76), (7, 13, 17, 43, 8, 35), (7, 13, 17, 47, 10, 76),
  (7, 13, 19, 23, 9, 35), (7, 13, 19, 29, 7, 29), (7, 13, 19, 31, 8, 35), (7, 13, 19, 37, 9, 35),
  (7, 13, 19, 41, 8, 35), (7, 13, 19, 43, 9, 35), (7, 13, 19, 47, 10, 77), (7, 13, 23, 29, 8, 28),
  (7, 13, 23, 31, 8, 35), (7, 13, 23, 37, 9, 53), (7, 13, 23, 41, 10, 76), (7, 13, 23, 43, 9, 53),
  (7, 13, 23, 47, 10, 58), (7, 13, 29, 31, 11, 89), (7, 13, 29, 37, 9, 53), (7, 13, 29, 41, 11, 94),
  (7, 13, 29, 43, 9, 59), (7, 13, 29, 47, 9, 64), (7, 13, 31, 37, 9, 60), (7, 13, 31, 41, 9, 59),
  (7, 13, 31, 43, 9, 60), (7, 13, 31, 47, 9, 59), (7, 13, 37, 41, 9, 65), (7, 13, 37, 43, 9, 60),
  (7, 13, 37, 47, 10, 65), (7, 13, 41, 43, 9, 59)
]

theorem baseQuads1_ok :
    baseQuads1.all (fun (q1, q2, q3, q4, k, C) => checkQuadBase q1 q2 q3 q4 k C) = true := by
  decide

def baseQuads2 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (7, 13, 41, 47, 10, 76), (7, 17, 19, 23, 9, 40), (7, 17, 19, 29, 10, 100), (7, 17, 19, 31, 11, 107),
  (7, 17, 19, 37, 10, 47), (7, 17, 19, 41, 10, 76), (7, 17, 19, 43, 10, 107), (7, 17, 19, 47, 10, 82),
  (7, 17, 23, 29, 9, 45), (7, 17, 23, 31, 9, 52), (7, 17, 23, 37, 11, 100), (7, 17, 23, 41, 11, 63),
  (7, 17, 23, 43, 10, 95), (7, 17, 23, 47, 10, 75), (7, 17, 29, 31, 11, 131), (7, 17, 29, 37, 10, 101),
  (7, 17, 29, 41, 10, 105), (7, 17, 29, 43, 10, 100), (7, 17, 29, 47, 10, 76), (7, 17, 31, 37, 11, 113),
  (7, 17, 31, 41, 10, 88), (7, 17, 31, 43, 11, 131), (7, 17, 31, 47, 10, 76), (7, 17, 37, 41, 11, 113),
  (7, 17, 37, 43, 10, 100), (7, 17, 37, 47, 10, 82), (7, 17, 41, 43, 11, 148), (7, 17, 41, 47, 10, 76),
  (7, 19, 23, 29, 10, 106), (7, 19, 23, 31, 11, 130), (7, 19, 23, 37, 10, 114), (7, 19, 23, 41, 11, 118),
  (7, 19, 23, 43, 10, 113), (7, 19, 23, 47, 10, 94), (7, 19, 29, 31, 10, 107), (7, 19, 29, 37, 10, 113),
  (7, 19, 29, 41, 11, 124), (7, 19, 29, 43, 10, 119), (7, 19, 29, 47, 10, 111), (7, 19, 31, 37, 9, 54),
  (7, 19, 31, 41, 10, 95), (7, 19, 31, 43, 11, 149), (7, 19, 31, 47, 11, 125), (7, 19, 37, 41, 11, 113),
  (7, 19, 37, 43, 10, 72), (7, 19, 37, 47, 11, 119), (7, 19, 41, 43, 11, 119), (7, 19, 41, 47, 12, 118),
  (7, 23, 29, 31, 11, 167), (7, 23, 29, 37, 11, 143), (7, 23, 29, 41, 11, 87), (7, 23, 29, 43, 11, 155),
  (7, 23, 29, 47, 11, 155), (7, 23, 31, 37, 11, 150), (7, 23, 31, 41, 11, 166), (7, 23, 31, 43, 11, 150),
  (7, 23, 31, 47, 11, 166), (7, 23, 37, 41, 11, 173), (7, 23, 37, 43, 11, 173), (7, 23, 37, 47, 10, 135),
  (7, 23, 41, 43, 11, 178), (7, 23, 41, 47, 11, 166), (7, 29, 31, 37, 12, 174), (7, 29, 31, 41, 11, 173),
  (7, 29, 31, 43, 11, 174), (7, 29, 31, 47, 11, 170), (7, 29, 37, 41, 13, 203), (7, 29, 37, 43, 13, 340),
  (7, 29, 37, 47, 12, 232), (7, 29, 41, 43, 13, 203), (7, 29, 41, 47, 13, 203), (11, 13, 17, 19, 10, 65),
  (11, 13, 17, 23, 10, 76), (11, 13, 17, 29, 8, 33), (11, 13, 17, 31, 9, 64), (11, 13, 17, 37, 9, 65),
  (11, 13, 17, 41, 9, 63), (11, 13, 17, 43, 11, 76)
]

theorem baseQuads2_ok :
    baseQuads2.all (fun (q1, q2, q3, q4, k, C) => checkQuadBase q1 q2 q3 q4 k C) = true := by
  decide

def baseQuads3 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11, 13, 17, 47, 9, 63), (11, 13, 19, 23, 9, 52), (11, 13, 19, 29, 9, 53), (11, 13, 19, 31, 9, 60),
  (11, 13, 19, 37, 9, 65), (11, 13, 19, 41, 9, 65), (11, 13, 19, 43, 9, 65), (11, 13, 19, 47, 9, 52),
  (11, 13, 23, 29, 10, 88), (11, 13, 23, 31, 11, 64), (11, 13, 23, 37, 9, 59), (11, 13, 23, 41, 10, 88),
  (11, 13, 23, 43, 11, 76), (11, 13, 23, 47, 8, 58), (11, 13, 29, 31, 11, 148), (11, 13, 29, 37, 11, 154),
  (11, 13, 29, 41, 11, 130), (11, 13, 29, 43, 11, 76), (11, 13, 29, 47, 11, 76), (11, 13, 31, 37, 10, 89),
  (11, 13, 31, 41, 12, 184), (11, 13, 31, 43, 11, 65), (11, 13, 31, 47, 9, 52), (11, 13, 37, 41, 11, 166),
  (11, 13, 37, 43, 10, 101), (11, 13, 37, 47, 9, 58), (11, 13, 41, 43, 11, 172), (11, 13, 41, 47, 13, 189),
  (11, 17, 19, 23, 10, 94), (11, 17, 19, 29, 10, 95), (11, 17, 19, 31, 10, 95), (11, 17, 19, 37, 11, 95),
  (11, 17, 19, 41, 11, 88), (11, 17, 19, 43, 11, 95), (11, 17, 19, 47, 11, 94), (11, 17, 23, 29, 9, 51),
  (11, 17, 23, 31, 11, 106), (11, 17, 23, 37, 11, 185), (11, 17, 23, 41, 9, 69), (11, 17, 23, 43, 12, 203),
  (11, 17, 23, 47, 9, 75), (11, 17, 29, 31, 11, 155), (11, 17, 29, 37, 11, 161), (11, 17, 29, 41, 11, 165),
  (11, 17, 29, 43, 10, 94), (11, 17, 29, 47, 10, 80), (11, 17, 31, 37, 12, 138), (11, 17, 31, 41, 12, 196),
  (11, 17, 31, 43, 12, 180), (11, 17, 31, 47, 12, 238), (11, 17, 37, 41, 11, 173), (11, 17, 37, 43, 11, 180),
  (11, 17, 37, 47, 11, 185), (11, 17, 41, 43, 12, 197), (11, 17, 41, 47, 13, 256), (11, 19, 23, 29, 11, 118),
  (11, 19, 23, 31, 10, 94), (11, 19, 23, 37, 10, 89), (11, 19, 23, 41, 11, 118), (11, 19, 23, 43, 9, 77),
  (11, 19, 23, 47, 11, 118), (11, 19, 29, 31, 12, 184), (11, 19, 29, 37, 10, 114), (11, 19, 29, 41, 12, 214),
  (11, 19, 29, 43, 10, 95), (11, 19, 29, 47, 11, 124), (11, 19, 31, 37, 12, 90), (11, 19, 31, 41, 12, 220),
  (11, 19, 31, 43, 12, 209), (11, 19, 31, 47, 12, 225), (11, 19, 37, 41, 11, 220), (11, 19, 37, 43, 12, 299),
  (11, 19, 37, 47, 12, 220), (11, 19, 41, 43, 11, 202), (11, 19, 41, 47, 12, 249), (11, 23, 29, 31, 11, 166),
  (11, 23, 29, 37, 11, 167), (11, 23, 29, 41, 12, 189)
]

theorem baseQuads3_ok :
    baseQuads3.all (fun (q1, q2, q3, q4, k, C) => checkQuadBase q1 q2 q3 q4 k C) = true := by
  decide

def baseQuads4 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (11, 23, 29, 43, 11, 178), (11, 23, 29, 47, 12, 268), (11, 23, 31, 37, 12, 174), (11, 23, 31, 41, 11, 166),
  (11, 23, 31, 43, 12, 317), (11, 23, 31, 47, 11, 166), (11, 23, 37, 41, 11, 204), (11, 23, 37, 43, 12, 204),
  (11, 23, 37, 47, 11, 185), (11, 23, 41, 43, 11, 209), (11, 23, 41, 47, 13, 274), (11, 29, 31, 37, 12, 174),
  (11, 29, 31, 41, 13, 425), (11, 29, 31, 43, 13, 209), (11, 29, 31, 47, 13, 195), (11, 29, 37, 41, 12, 210),
  (11, 29, 37, 43, 13, 370), (11, 29, 37, 47, 12, 196), (11, 29, 41, 43, 11, 239), (11, 29, 41, 47, 12, 244),
  (13, 17, 19, 23, 10, 93), (13, 17, 19, 29, 10, 94), (13, 17, 19, 31, 9, 78), (13, 17, 19, 37, 9, 78),
  (13, 17, 19, 41, 13, 275), (13, 17, 19, 43, 12, 275), (13, 17, 19, 47, 11, 94), (13, 17, 23, 29, 10, 98),
  (13, 17, 23, 31, 10, 82), (13, 17, 23, 37, 11, 118), (13, 17, 23, 41, 13, 274), (13, 17, 23, 43, 11, 118),
  (13, 17, 23, 47, 11, 98), (13, 17, 29, 31, 11, 167), (13, 17, 29, 37, 11, 144), (13, 17, 29, 41, 12, 208),
  (13, 17, 29, 43, 12, 226), (13, 17, 29, 47, 12, 243), (13, 17, 31, 37, 10, 106), (13, 17, 31, 41, 10, 106),
  (13, 17, 31, 43, 12, 262), (13, 17, 31, 47, 12, 232), (13, 17, 37, 41, 12, 238), (13, 17, 37, 43, 11, 215),
  (13, 17, 37, 47, 10, 106), (13, 17, 41, 43, 12, 256), (13, 17, 41, 47, 12, 251), (13, 19, 23, 29, 10, 112),
  (13, 19, 23, 31, 11, 131), (13, 19, 23, 37, 11, 112), (13, 19, 23, 41, 12, 118), (13, 19, 23, 43, 12, 275),
  (13, 19, 23, 47, 13, 335), (13, 19, 29, 31, 12, 173), (13, 19, 29, 37, 12, 263), (13, 19, 29, 41, 12, 148),
  (13, 19, 29, 43, 11, 137), (13, 19, 29, 47, 12, 136), (13, 19, 31, 37, 12, 233), (13, 19, 31, 41, 12, 209),
  (13, 19, 31, 43, 11, 168), (13, 19, 31, 47, 12, 243), (13, 19, 37, 41, 11, 214), (13, 19, 37, 43, 12, 263),
  (13, 19, 37, 47, 11, 220), (13, 19, 41, 43, 11, 214), (13, 19, 41, 47, 11, 196), (13, 23, 29, 31, 11, 112),
  (13, 23, 29, 37, 10, 112), (13, 23, 29, 41, 11, 111), (13, 23, 29, 43, 9, 77), (13, 23, 29, 47, 12, 244),
  (13, 23, 31, 37, 11, 168), (13, 23, 31, 41, 10, 124), (13, 23, 31, 43, 11, 167), (13, 23, 31, 47, 11, 124),
  (13, 23, 37, 41, 12, 226), (13, 23, 37, 43, 11, 193)
]

theorem baseQuads4_ok :
    baseQuads4.all (fun (q1, q2, q3, q4, k, C) => checkQuadBase q1 q2 q3 q4 k C) = true := by
  decide

def baseQuads5 : List (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) :=
[
  (13, 23, 37, 47, 12, 268), (13, 23, 41, 43, 12, 256), (13, 23, 41, 47, 14, 538), (13, 29, 31, 37, 11, 179),
  (13, 29, 31, 41, 12, 209), (13, 29, 31, 43, 12, 305), (13, 29, 31, 47, 13, 389), (13, 29, 37, 41, 13, 400),
  (13, 29, 37, 43, 12, 210), (13, 29, 37, 47, 11, 203), (13, 29, 41, 43, 12, 239), (13, 29, 41, 47, 12, 375),
  (17, 19, 23, 29, 11, 107), (17, 19, 23, 31, 10, 107), (17, 19, 23, 37, 10, 107), (17, 19, 23, 41, 12, 215),
  (17, 19, 23, 43, 13, 430), (17, 19, 23, 47, 13, 335), (17, 19, 29, 31, 13, 364), (17, 19, 29, 37, 11, 107),
  (17, 19, 29, 41, 10, 124), (17, 19, 29, 43, 11, 124), (17, 19, 29, 47, 13, 316), (17, 19, 31, 37, 11, 125),
  (17, 19, 31, 41, 12, 196), (17, 19, 31, 43, 12, 245), (17, 19, 31, 47, 12, 202), (17, 19, 37, 41, 12, 220),
  (17, 19, 37, 43, 12, 256), (17, 19, 37, 47, 10, 125), (17, 19, 41, 43, 11, 209), (17, 19, 41, 47, 12, 304),
  (17, 23, 29, 31, 13, 154), (17, 23, 29, 37, 11, 136), (17, 23, 29, 41, 13, 166), (17, 23, 29, 43, 13, 209),
  (17, 23, 29, 47, 13, 298), (17, 23, 31, 37, 13, 376), (17, 23, 31, 41, 13, 208), (17, 23, 31, 43, 13, 383),
  (17, 23, 31, 47, 13, 214), (17, 23, 37, 41, 12, 221), (17, 23, 37, 43, 13, 395), (17, 23, 37, 47, 12, 221),
  (17, 23, 41, 43, 13, 220), (17, 23, 41, 47, 13, 310), (17, 29, 31, 37, 13, 436), (17, 29, 31, 41, 12, 196),
  (17, 29, 31, 43, 13, 385), (17, 29, 31, 47, 13, 389), (17, 29, 37, 41, 14, 592), (17, 29, 37, 43, 13, 210),
  (17, 29, 37, 47, 12, 207), (17, 29, 41, 43, 12, 227), (17, 29, 41, 47, 12, 255), (19, 23, 29, 31, 13, 137),
  (19, 23, 29, 37, 14, 574), (19, 23, 29, 41, 13, 478), (19, 23, 29, 43, 13, 465), (19, 23, 29, 47, 13, 484),
  (19, 23, 31, 37, 13, 430), (19, 23, 31, 41, 12, 154), (19, 23, 31, 43, 12, 154), (19, 23, 31, 47, 13, 484),
  (19, 23, 37, 41, 12, 245), (19, 23, 37, 43, 13, 490), (19, 23, 37, 47, 12, 269), (19, 23, 41, 43, 13, 238),
  (19, 23, 41, 47, 13, 497), (19, 29, 31, 37, 12, 179), (19, 29, 31, 41, 14, 569), (19, 29, 31, 43, 12, 179),
  (19, 29, 31, 47, 13, 575), (19, 29, 37, 41, 14, 629), (19, 29, 37, 43, 12, 204), (19, 29, 37, 47, 15, 574),
  (19, 29, 41, 43, 13, 227), (19, 29, 41, 47, 15, 575)
]

theorem baseQuads5_ok :
    baseQuads5.all (fun (q1, q2, q3, q4, k, C) => checkQuadBase q1 q2 q3 q4 k C) = true := by
  decide

def primes47 : List ℕ := [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]

def hasQuad (q1 q2 q3 q4 : ℕ) : Bool :=
  let f : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Bool := fun (a, b, c, d, _, _) =>
    a == q1 && b == q2 && c == q3 && d == q4
  baseQuads1.any f || baseQuads2.any f || baseQuads3.any f || baseQuads4.any f || baseQuads5.any f

def allBaseQuadsCovered : Bool :=
  primes47.all fun q1 =>
    primes47.all fun q2 =>
      primes47.all fun q3 =>
        primes47.all fun q4 =>
          !(decide (q1 ≤ 19 ∧ q2 ≤ 29 ∧ q3 ≤ 41 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4)) ||
          hasQuad q1 q2 q3 q4

theorem allBaseQuadsCovered_ok : allBaseQuadsCovered = true := by decide

lemma mem_primes47_of_prime {q : ℕ} (hq : q.Prime) (h7 : 7 ≤ q) (h47 : q ≤ 47) :
    q ∈ primes47 := by
  interval_cases q <;> first | (exfalso; revert hq; decide) | decide

lemma baseQuad_exists {q1 q2 q3 q4 : ℕ}
    (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime) (hq4 : q4.Prime)
    (h7 : 7 ≤ q1) (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (h1 : q1 ≤ 19) (h2 : q2 ≤ 29) (h3 : q3 ≤ 41) (h4 : q4 ≤ 47) :
    ∃ k C, checkQuadBase q1 q2 q3 q4 k C = true := by
  have hm1 := mem_primes47_of_prime hq1 h7 (by omega)
  have hm2 := mem_primes47_of_prime hq2 (by omega) (by omega)
  have hm3 := mem_primes47_of_prime hq3 (by omega) (by omega)
  have hm4 := mem_primes47_of_prime hq4 (by omega) h4
  have hcov0 : (primes47.all fun q1 => primes47.all fun q2 => primes47.all fun q3 =>
      primes47.all fun q4 =>
        !(decide (q1 ≤ 19 ∧ q2 ≤ 29 ∧ q3 ≤ 41 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4)) ||
        hasQuad q1 q2 q3 q4) = true := allBaseQuadsCovered_ok
  have hcov := List.all_eq_true.mp hcov0 q1 hm1
  have hcov := List.all_eq_true.mp hcov q2 hm2
  have hcov := List.all_eq_true.mp hcov q3 hm3
  have hcov := List.all_eq_true.mp hcov q4 hm4
  have hcond : decide (q1 ≤ 19 ∧ q2 ≤ 29 ∧ q3 ≤ 41 ∧ q1 < q2 ∧ q2 < q3 ∧ q3 < q4) = true := by
    simp [h1, h2, h3, h12, h23, h34]
  rw [hcond] at hcov
  simp only [Bool.not_true, Bool.false_or, hasQuad, Bool.or_eq_true, List.any_eq_true] at hcov
  rcases hcov with (((⟨⟨a, b, c, d, k, C⟩, hmem, heq⟩ | ⟨⟨a, b, c, d, k, C⟩, hmem, heq⟩) |
    ⟨⟨a, b, c, d, k, C⟩, hmem, heq⟩) | ⟨⟨a, b, c, d, k, C⟩, hmem, heq⟩) |
    ⟨⟨a, b, c, d, k, C⟩, hmem, heq⟩
  · dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact ⟨k, C, List.all_eq_true.mp baseQuads1_ok (a, b, c, d, k, C) hmem⟩
  · dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact ⟨k, C, List.all_eq_true.mp baseQuads2_ok (a, b, c, d, k, C) hmem⟩
  · dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact ⟨k, C, List.all_eq_true.mp baseQuads3_ok (a, b, c, d, k, C) hmem⟩
  · dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact ⟨k, C, List.all_eq_true.mp baseQuads4_ok (a, b, c, d, k, C) hmem⟩
  · dsimp only at heq
    simp only [Bool.and_eq_true, beq_iff_eq] at heq
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := heq
    exact ⟨k, C, List.all_eq_true.mp baseQuads5_ok (a, b, c, d, k, C) hmem⟩

/- Section 3: smallPrimes, SuffixCompleteForb, dfs4, and dfsSmallE -/

def smallPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83,
   89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167,
   173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257,
   263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359]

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

theorem smallPrimes_props :
    strictlyInc smallPrimes = true ∧
    smallPrimes.all (fun p => decide (7 ≤ p ∧ p ≤ 359)) = true ∧
    (List.range 177).all (fun k =>
      let p := 2 * k + 7
      !isOddPrimeB p || smallPrimes.contains p) = true := by
  decide

def SuffixCompleteForb (forb : List ℕ) (lo : ℕ) (ps : List ℕ) : Prop :=
  7 ≤ lo ∧
  ps.Pairwise (· < ·) ∧
  (∀ x ∈ ps, lo ≤ x ∧ x ≤ 359 ∧ x ∉ forb) ∧
  (∀ q, q.Prime → Odd q → q ∉ forb → lo ≤ q → q ≤ 359 → q ∈ ps)

lemma suffixCompleteForb_filter (forb : List ℕ) :
    SuffixCompleteForb forb 7 (smallPrimes.filter (fun p => !forb.contains p)) := by
  have hpw : smallPrimes.Pairwise (· < ·) := strictlyInc_pairwise smallPrimes_props.1
  refine ⟨le_rfl, hpw.filter _, ?_, ?_⟩
  · intro x hx
    rw [List.mem_filter] at hx
    have h := List.all_eq_true.mp smallPrimes_props.2.1 x hx.1
    simp only [decide_eq_true_eq] at h
    have hnf : x ∉ forb := by
      intro hmem
      have hc : forb.contains x = true := List.contains_iff_mem.mpr hmem
      have h2 := hx.2
      rw [hc] at h2
      exact Bool.noConfusion h2
    exact ⟨h.1, h.2, hnf⟩
  · intro q hqp hqo hnf hlo hhi
    rw [List.mem_filter]
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hm⟩ := hqo
      have hk : (q - 7) / 2 ∈ List.range 177 := List.mem_range.mpr (by omega)
      have h := List.all_eq_true.mp smallPrimes_props.2.2 ((q - 7) / 2) hk
      dsimp only at h
      have hqeq : 2 * ((q - 7) / 2) + 7 = q := by omega
      rw [hqeq, isOddPrimeB_of_prime hqp ⟨m, hm⟩] at h
      simpa using h
    · simp [List.contains_iff_mem, hnf]

lemma suffixCompleteForb_smallPrimes : SuffixCompleteForb [] 7 smallPrimes := by
  have h := suffixCompleteForb_filter []
  simpa using h

lemma suffixCompleteForb_cons {forb : List ℕ} {lo h : ℕ} {rest : List ℕ}
    (hs : SuffixCompleteForb forb lo (h :: rest)) : SuffixCompleteForb forb (h + 1) rest := by
  obtain ⟨hlo7, hpw, hbounds, hcomp⟩ := hs
  obtain ⟨hh_lt, hpw'⟩ := List.pairwise_cons.mp hpw
  have hh_lo := (hbounds h (by simp)).1
  refine ⟨by omega, hpw', ?_, ?_⟩
  · intro x hx
    exact ⟨by have := hh_lt x hx; omega, (hbounds x (by simp [hx])).2⟩
  · intro q hqp hqo hnf hlo hhi
    have hq_ge : lo ≤ q := by omega
    have hmem := hcomp q hqp hqo hnf hq_ge hhi
    rcases List.mem_cons.mp hmem with rfl | hrest
    · omega
    · exact hrest

lemma forall2_take_of_suffixCompleteForb :
    ∀ {forb ps qs : List ℕ} {lo : ℕ},
      SuffixCompleteForb forb lo ps →
      qs.Pairwise (· < ·) →
      (∀ q ∈ qs, q.Prime ∧ Odd q ∧ q ∉ forb ∧ lo ≤ q) →
      qs.length ≤ ps.length →
      List.Forall₂ (· ≤ ·) (ps.take qs.length) qs
  | _, _, [], _, _, _, _, _ => by simp
  | _, [], _ :: _, _, _, _, _, hlen => by simp at hlen
  | forb, h :: ps', q :: rest, lo, hs, hpw, hpr, hlen => by
    simp only [List.length_cons, List.take_succ_cons]
    obtain ⟨hq_lt, hpw'⟩ := List.pairwise_cons.mp hpw
    obtain ⟨hqp, hqo, hqnf, hqlo⟩ := hpr q (by simp)
    have hh_le_q : h ≤ q := by
      by_cases h359 : q ≤ 359
      · have hmem := hs.2.2.2 q hqp hqo hqnf hqlo h359
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hs.2.1).1 q hrest).le
      · have := (hs.2.2.1 h (by simp)).2.1; omega
    refine .cons hh_le_q (forall2_take_of_suffixCompleteForb (suffixCompleteForb_cons hs) hpw' ?_ (by simp at hlen; omega))
    intro r hr
    obtain ⟨hrp, hro, hrnf, _⟩ := hpr r (by simp [hr])
    have := hq_lt r hr
    exact ⟨hrp, hro, hrnf, by omega⟩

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

def quadDivs630 (p2 p3 p4 p5 : ℕ) : List ℕ :=
  let all := [1, 5, 25].flatMap (fun a =>
    [1, p2].flatMap (fun b =>
      [1, p3].flatMap (fun c =>
        [1, p4].flatMap (fun d =>
          [1, p5].map (fun e => a * b * c * d * e)))))
  insSort (all.filter (· ≤ 630))

def isSpecialSmallE (E : ℕ) (chosen : List ℕ) : Bool :=
  E == 2 || E == 10 || E == 22 || E == 34 ||
  (E == 14 && !chosen.contains 13 && decide (13 < chosen.headD 0)) ||
  (E == 50 && !chosen.contains 13 && !chosen.contains 17 && !chosen.contains 19 &&
    decide (19 < chosen.headD 0))

def checkQuad (chosen : List ℕ) (prod den : ℕ) (ps : List ℕ) : Bool :=
  if ps.length < 8 then false
  else
    let (mp, md) := listProdDen (ps.take 8)
    if 25 * prod * mp ≥ LIMIT then true
    else if 31 * prod * mp ≤ 50 * den * md then true
    else
      match chosen with
      | [p5, p4, p3, p2] =>
        let ds := quadDivs630 p2 p3 p4 p5
        let bits := subsetMask ds
        strictlyInc ds &&
        ds.all (fun d => (25 * prod) % d == 0) &&
        (List.range 158).all (fun i =>
          let E := 4 * i + 2
          bits.testBit E || isSpecialSmallE E chosen)
      | _ => false

def dfs4 : ℕ → List ℕ → ℕ → ℕ → List ℕ → Bool
  | 0, chosen, prod, den, ps => checkQuad chosen prod den ps
  | left + 1, chosen, prod, den, ps =>
    if ps.length < left + 1 + 8 then false
    else
      let (mp, md) := listProdDen (ps.take (left + 1 + 8))
      if 25 * prod * mp ≥ LIMIT then true
      else if 31 * prod * mp ≤ 50 * den * md then true
      else
        match ps with
        | [] => false
        | p :: rest =>
          dfs4 left (p :: chosen) (prod * p) (den * (p - 1)) rest &&
          dfs4 (left + 1) chosen prod den rest

theorem dfs4_ok : dfs4 4 [] 1 1 smallPrimes = true := by decide

def count5 (x : ℕ) : ℕ :=
  if x % 5 != 0 then 0
  else if x % 25 != 0 then 1
  else 2

lemma pow_five_count5_dvd (x : ℕ) : 5 ^ count5 x ∣ x := by
  unfold count5
  split_ifs with h1 h2
  · simp
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq, not_not] at h1
    simpa using Nat.dvd_of_mod_eq_zero h1
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq, not_not] at h2
    simpa using Nat.dvd_of_mod_eq_zero h2

lemma not_pow_five_succ_count5_dvd {E : ℕ} (h25 : E % 25 ≠ 0) :
    ¬ 5 ^ (count5 E + 1) ∣ E := by
  unfold count5
  split_ifs with h1 h2
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq] at h1
    intro hd; exact h1 (Nat.mod_eq_zero_of_dvd (by simpa using hd))
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq] at h2
    intro hd; exact h2 (Nat.mod_eq_zero_of_dvd (by simpa using hd))
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq, not_not] at h2
    exact absurd h2 h25

lemma count5_le_one_of_mod25_ne {E : ℕ} (h25 : E % 25 ≠ 0) : count5 E ≤ 1 := by
  unfold count5
  split_ifs with h1 h2
  · omega
  · omega
  · simp only [bne_iff_ne, ne_eq, beq_iff_eq, not_not] at h2
    exact absurd h2 h25

def dfsSmallELastExp (E w s p : ℕ) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | qe, se, fuel + 1 =>
    if w * qe ≥ LIMIT then true
    else
      decide (s * se ≠ 2 * w * qe + E) &&
      dfsSmallELastExp E w s p (qe * p) (se * p + 1) fuel

def dfsSmallELastList (E w s : ℕ) : List ℕ → Bool
  | [] => true
  | p :: rest =>
    if w * p * p ≥ LIMIT then true
    else
      dfsSmallELastExp E w s p (p * p) (1 + p + p * p) 15 &&
      dfsSmallELastList E w s rest

def dfsSmallEExp (v5E : ℕ) (useV5 : Bool) (w s v5 p remMin : ℕ) (chosen : List ℕ)
    (cont : ℕ → ℕ → ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | _, _, 0 => false
  | qe, se, fuel + 1 =>
    if w * qe * remMin ≥ LIMIT then true
    else
      let nv5 := v5 + count5 se
      let branchOk :=
        if (useV5 && v5E < nv5) || chosen.any (fun q => se % q == 0) then true
        else cont (w * qe) (s * se) nv5
      branchOk && dfsSmallEExp v5E useV5 w s v5 p remMin chosen cont (qe * p) (se * p + 1) fuel

def dfsSmallE (E v5E : ℕ) (useV5 : Bool) : List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → Bool
  | _, 0, _, _, _, _ => false
  | ps, 1, w, s, v5, chosen =>
    if s ≥ 2 * w then true
    else if w * 360 * 360 < LIMIT then false
    else
      let diff := 2 * w - s
      let ok1 :=
        if E < s && (s - E) % diff == 0 then
          let p := (s - E) / diff
          let minP := ps.headD 360
          if minP ≤ p && w * p < LIMIT &&
             !(E % p != 0 && s % p == 0) &&
             !chosen.any (fun q => (p + 1) % q == 0) &&
             (!useV5 || v5 + count5 (p + 1) ≤ v5E) then false
          else true
        else true
      ok1 && dfsSmallELastList E w s ps
  | [], _ + 2, _, _, _, _ => false
  | p :: rest, need + 2, w, s, v5, chosen =>
    if s ≥ 2 * w then true
    else if (p :: rest).length < need + 2 then false
    else
      let (mp, md) := listProdDen ((p :: rest).take (need + 2))
      if w * mp ≥ LIMIT then true
      else if s * mp ≤ 2 * w * md then true
      else
        let pickOk :=
          if E % p != 0 && s % p == 0 then true
          else
            let newChosen := if E % p != 0 then p :: chosen else chosen
            let remMin := (rest.take (need + 1)).prod
            dfsSmallEExp v5E useV5 w s v5 p remMin chosen
              (fun w' s' nv5 => dfsSmallE E v5E useV5 rest (need + 1) w' s' nv5 newChosen)
              p (p + 1) 15
        pickOk && dfsSmallE E v5E useV5 rest (need + 2) w s v5 chosen

def checkSmallE (E : ℕ) (forb : List ℕ) : Bool :=
  dfsSmallE E (count5 E) (E % 25 != 0) (smallPrimes.filter (fun p => !forb.contains p)) 12 25 31 0 []

theorem smallE_2_ok : checkSmallE 2 [] = true := by decide
theorem smallE_10_ok : checkSmallE 10 [] = true := by decide
theorem smallE_14_ok : checkSmallE 14 [13] = true := by decide
theorem smallE_22_ok : checkSmallE 22 [] = true := by decide
theorem smallE_34_ok : checkSmallE 34 [] = true := by decide
theorem smallE_50_ok : checkSmallE 50 [13, 17, 19] = true := by decide

/- Section 4: Soundness of dfs4 and dfsSmallE -/

lemma mem_primeFactors_map_pow_prod {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, l.Nodup → (∀ r ∈ l, r.Prime ∧ 1 ≤ f r) →
      ((l.map (fun r => r ^ f r)).prod).primeFactors = l.toFinset
  | [], _, _ => by simp
  | a :: as, hnd, hpr => by
    obtain ⟨hna, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨hap, haf⟩ := hpr a (by simp)
    have hrest_ne : (as.map (fun r => r ^ f r)).prod ≠ 0 := by
      intro h0
      rw [List.prod_eq_zero_iff] at h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact pow_ne_zero _ (hpr x (by simp [hx])).1.ne_zero hx0
    have ha_ne : a ^ f a ≠ 0 := pow_ne_zero _ hap.ne_zero
    rw [List.map_cons, List.prod_cons, Nat.primeFactors_mul ha_ne hrest_ne,
      Nat.primeFactors_pow a (by omega), hap.primeFactors,
      mem_primeFactors_map_pow_prod hnd' (fun r hr => hpr r (by simp [hr])),
      List.toFinset_cons]
    ext x; simp

lemma coprime_map_pow_prod {w : ℕ} {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ r ∈ l, r.Prime) → (∀ r ∈ l, ¬ r ∣ w) →
      Nat.Coprime w (l.map (fun r => r ^ f r)).prod
  | [], _, _ => by simp
  | a :: as, hpr, hnd => by
    rw [List.map_cons, List.prod_cons]
    have ha : a.Prime := hpr a (by simp)
    have hc1 : Nat.Coprime w (a ^ f a) :=
      ((ha.coprime_iff_not_dvd.mpr (hnd a (by simp))).symm).pow_right _
    exact hc1.mul_right (coprime_map_pow_prod (fun r hr => hpr r (by simp [hr]))
      (fun r hr => hnd r (by simp [hr])))

lemma list_prod_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < l.prod
  | [], _ => by simp
  | a :: as, h => by
    rw [List.prod_cons]
    exact Nat.mul_pos (h a (by simp)) (list_prod_pos (l := as) (fun x hx => h x (by simp [hx])))

lemma abundancy_bound_full {n : ℕ} {tail : List ℕ}
    (hn0 : n ≠ 0) (hk : n.factorization 5 = 2) (ha : n.Abundant)
    (hpw : tail.Pairwise (· < ·)) (hne : tail ≠ [])
    (hset : tail.toFinset = n.primeFactors.erase 5) :
    50 * (tail.map (· - 1)).prod < 31 * tail.prod := by
  have h5 : Nat.Prime 5 := by decide
  set u := ordCompl[5] n
  have hn_eq : n = 25 * u := by
    have h := (Nat.ordProj_mul_ordCompl_eq_self n 5).symm
    change n = 5 ^ n.factorization 5 * u at h
    rw [hk] at h
    exact h
  have hu0 : u ≠ 0 := by intro h; rw [h, mul_zero] at hn_eq; exact hn0 hn_eq
  have hcop : Nat.Coprime 25 u := by
    have := (Nat.coprime_ordCompl h5 hn0).pow_left 2
    simpa using this
  have hupf : u.primeFactors = tail.toFinset := by
    rw [hset]
    ext p
    simp only [Nat.mem_primeFactors, Finset.mem_erase, ne_eq]
    constructor
    · rintro ⟨hp, hpu, _⟩
      have hp5 : p ≠ 5 := by
        intro rfl
        exact Nat.not_dvd_ordCompl h5 hn0 hpu
      exact ⟨hp5, hp, hpu.trans (by rw [hn_eq]; exact dvd_mul_left u 25), hn0⟩
    · rintro ⟨hp5, hp, hpn, _⟩
      refine ⟨hp, ?_, hu0⟩
      rw [hn_eq] at hpn
      have hcop_p : Nat.Coprime p 25 := by
        have : Nat.Coprime p 5 := (Nat.coprime_primes hp h5).mpr hp5
        simpa [show (5 : ℕ) ^ 2 = 25 by norm_num] using this.pow_right 2
      exact (hcop_p.dvd_mul_left).mp hpn
  have hu2 : 2 ≤ u := by
    cases htail : tail with
    | nil => exact absurd htail hne
    | cons p ps =>
      have hp_mem : p ∈ u.primeFactors := by rw [hupf, htail]; simp
      have hp_pr := Nat.prime_of_mem_primeFactors hp_mem
      have hp_dvd := Nat.dvd_of_mem_primeFactors hp_mem
      exact hp_pr.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hp_dvd)
  have hsig_lt := sigma_mul_prod_pred_lt u hu2
  have hnd : tail.Nodup := hpw.imp Nat.ne_of_lt
  rw [hupf, ← prod_map_eq_finset_prod_of_nodup hnd, ← prod_map_eq_finset_prod_of_nodup hnd] at hsig_lt
  simp only [List.map_id'] at hsig_lt
  have hsig25 : sigma 1 25 = 31 := by decide
  have hsn : sigma 1 n = 31 * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, hsig25]
  have hab : 2 * n < sigma 1 n := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp ha
  have h1 : 50 * u * (tail.map (· - 1)).prod < 31 * sigma 1 u * (tail.map (· - 1)).prod := by
    have hpos : 0 < (tail.map (· - 1)).prod := by
      apply list_prod_pos
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have hp_mem : p ∈ u.primeFactors := by rw [hupf]; exact List.mem_toFinset.mpr hp
      have := (Nat.prime_of_mem_primeFactors hp_mem).two_le
      omega
    have h50 : 50 * u < 31 * sigma 1 u := by omega
    exact Nat.mul_lt_mul_of_pos_right h50 hpos
  have h2 : 31 * sigma 1 u * (tail.map (· - 1)).prod < 31 * u * tail.prod := by
    have : 31 * (sigma 1 u * (tail.map (· - 1)).prod) < 31 * (u * tail.prod) :=
      Nat.mul_lt_mul_of_pos_left hsig_lt (by omega)
    linarith
  have h3 : u * (50 * (tail.map (· - 1)).prod) < u * (31 * tail.prod) := by linarith
  exact Nat.lt_of_mul_lt_mul_left h3

lemma abundancy_bound_split {n w : ℕ} {rem : List ℕ} {f : ℕ → ℕ}
    (hw0 : w ≠ 0) (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ r ∈ rem, r.Prime ∧ 1 ≤ f r)
    (hndw : ∀ r ∈ rem, ¬ r ∣ w)
    (hn_eq : n = w * (rem.map (fun r => r ^ f r)).prod)
    (hab : 2 * n < sigma 1 n) :
    2 * w * (rem.map (· - 1)).prod < sigma 1 w * rem.prod := by
  set u := (rem.map (fun r => r ^ f r)).prod
  have hcop : Nat.Coprime w u :=
    coprime_map_pow_prod (fun r hr => (hpr r hr).1) hndw
  have hsn : sigma 1 n = sigma 1 w * sigma 1 u := by
    rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop]
  cases hrem : rem with
  | nil =>
    have hu1 : u = 1 := by simp [u, hrem]
    rw [hu1, mul_one] at hn_eq
    rw [hu1, isMultiplicative_sigma.map_one, mul_one] at hsn
    simp only [List.map_nil, List.prod_nil, mul_one]
    omega
  | cons r rs =>
    have hnd : rem.Nodup := hpw.imp Nat.ne_of_lt
    have hupf : u.primeFactors = rem.toFinset := mem_primeFactors_map_pow_prod hnd hpr
    have hu0 : u ≠ 0 := by
      intro h0
      rw [List.prod_eq_zero_iff] at h0
      obtain ⟨x, hx, hx0⟩ := List.mem_map.mp h0
      exact pow_ne_zero _ (hpr x hx).1.ne_zero hx0
    have hu2 : 2 ≤ u := by
      have hr_mem : r ∈ u.primeFactors := by rw [hupf, hrem]; simp
      have hr_pr := Nat.prime_of_mem_primeFactors hr_mem
      have hr_dvd := Nat.dvd_of_mem_primeFactors hr_mem
      exact hr_pr.two_le.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) hr_dvd)
    have hsig_lt := sigma_mul_prod_pred_lt u hu2
    rw [hupf, ← prod_map_eq_finset_prod_of_nodup hnd, ← prod_map_eq_finset_prod_of_nodup hnd] at hsig_lt
    simp only [List.map_id'] at hsig_lt
    have hsw_pos : 0 < sigma 1 w := by
      rw [sigma_one_apply]
      exact Finset.sum_pos (fun d hd => Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd)
        (Nat.pos_of_ne_zero hw0)) ⟨1, Nat.one_mem_divisors.mpr hw0⟩
    have hpos_pred : 0 < (rem.map (· - 1)).prod := by
      apply list_prod_pos
      intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      have := (hpr p hp).1.two_le
      omega
    have h1 : 2 * w * u * (rem.map (· - 1)).prod < sigma 1 w * sigma 1 u * (rem.map (· - 1)).prod := by
      have : 2 * w * u < sigma 1 w * sigma 1 u := by
        rw [mul_assoc, ← hn_eq, ← hsn]; exact hab
      exact Nat.mul_lt_mul_of_pos_right this hpos_pred
    have h2 : sigma 1 w * sigma 1 u * (rem.map (· - 1)).prod < sigma 1 w * u * rem.prod := by
      have : sigma 1 w * (sigma 1 u * (rem.map (· - 1)).prod) < sigma 1 w * (u * rem.prod) :=
        Nat.mul_lt_mul_of_pos_left hsig_lt hsw_pos
      linarith
    have h3 : u * (2 * w * (rem.map (· - 1)).prod) < u * (sigma 1 w * rem.prod) := by linarith
    rw [← hrem]
    exact Nat.lt_of_mul_lt_mul_left h3

lemma prod_append_eq {a b : List ℕ} : (a ++ b).prod = a.prod * b.prod := List.prod_append

lemma prod_reverse_eq (l : List ℕ) : l.reverse.prod = l.prod := List.prod_reverse l

lemma prod_map_reverse_eq (l : List ℕ) (g : ℕ → ℕ) : (l.reverse.map g).prod = (l.map g).prod := by
  rw [List.map_reverse, List.prod_reverse]

lemma dfs4_lim_contra {chosen rem ps : List ℕ} {lo prod : ℕ}
    (hsuf : SuffixCompleteForb [] lo ps)
    (hprod : prod = chosen.prod)
    (hlen : rem.length ≤ ps.length)
    (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ r ∈ rem, r.Prime ∧ Odd r ∧ lo ≤ r)
    (hlim : 25 * prod * (ps.take rem.length).prod ≥ LIMIT)
    (hbound : 25 * (chosen.reverse ++ rem).prod < LIMIT) : False := by
  have hf2 : List.Forall₂ (· ≤ ·) (ps.take rem.length) rem :=
    forall2_take_of_suffixCompleteForb hsuf hpw (fun r hr => by
      obtain ⟨h1, h2, h3⟩ := hpr r hr; exact ⟨h1, h2, by simp, h3⟩) hlen
  have hple := prod_le_of_forall2 hf2
  rw [List.prod_append, List.prod_reverse, ← hprod, ← mul_assoc] at hbound
  have : 25 * prod * (ps.take rem.length).prod ≤ 25 * prod * rem.prod :=
    Nat.mul_le_mul_left (25 * prod) hple
  omega

lemma dfs4_ab_contra {chosen rem ps : List ℕ} {lo prod den : ℕ}
    (hsuf : SuffixCompleteForb [] lo ps)
    (hprod : prod = chosen.prod)
    (hden : den = (chosen.map (· - 1)).prod)
    (hch_pos : ∀ c ∈ chosen, 2 ≤ c)
    (hlen : rem.length ≤ ps.length)
    (hpw : rem.Pairwise (· < ·))
    (hpr : ∀ r ∈ rem, r.Prime ∧ Odd r ∧ lo ≤ r)
    (hab_prune : 31 * prod * (ps.take rem.length).prod ≤
      50 * den * ((ps.take rem.length).map (· - 1)).prod)
    (hab : 50 * ((chosen.reverse ++ rem).map (· - 1)).prod <
      31 * (chosen.reverse ++ rem).prod) : False := by
  have hf2 : List.Forall₂ (· ≤ ·) (ps.take rem.length) rem :=
    forall2_take_of_suffixCompleteForb hsuf hpw (fun r hr => by
      obtain ⟨h1, h2, h3⟩ := hpr r hr; exact ⟨h1, h2, by simp, h3⟩) hlen
  have hbs2 : ∀ b ∈ ps.take rem.length, 2 ≤ b := by
    intro b hb
    have hmem := List.mem_of_mem_take hb
    have := (hsuf.2.2.1 b hmem).1
    have := hsuf.1
    omega
  have hcross := cross_le_of_forall2 hf2 hbs2
  rw [List.map_append, List.prod_append, List.prod_append, prod_map_reverse_eq,
    List.prod_reverse, ← hprod, ← hden] at hab
  have hden_pos : 0 < den := by
    rw [hden]; apply list_prod_pos
    intro x hx
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx
    have := hch_pos c hc; omega
  have hbs_pos : 0 < (ps.take rem.length).prod := by
    apply list_prod_pos
    intro x hx; have := hbs2 x hx; omega
  have h2 : 31 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod ≤
      50 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod :=
    Nat.mul_le_mul_right _ hab_prune
  have h4 : 31 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) ≤
      31 * prod * ((ps.take rem.length).prod * (rem.map (· - 1)).prod) :=
    Nat.mul_le_mul_left _ hcross
  have h5 : (50 * (den * (rem.map (· - 1)).prod)) * ((ps.take rem.length).map (· - 1)).prod <
      (31 * (prod * rem.prod)) * ((ps.take rem.length).map (· - 1)).prod := by
    have hbs_pred_pos : 0 < ((ps.take rem.length).map (· - 1)).prod := by
      apply list_prod_pos
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have := hbs2 b hb; omega
    exact Nat.mul_lt_mul_of_pos_right hab hbs_pred_pos
  have h5' : 50 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod <
      31 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) := by
    have hl : 50 * den * ((ps.take rem.length).map (· - 1)).prod * (rem.map (· - 1)).prod =
        (50 * (den * (rem.map (· - 1)).prod)) * ((ps.take rem.length).map (· - 1)).prod := by ring
    have hr : 31 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) =
        (31 * (prod * rem.prod)) * ((ps.take rem.length).map (· - 1)).prod := by ring
    rw [hl, hr]; exact h5
  have h4' : 31 * prod * (rem.prod * ((ps.take rem.length).map (· - 1)).prod) ≤
      31 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by
    have hr : 31 * prod * ((ps.take rem.length).prod * (rem.map (· - 1)).prod) =
        31 * prod * (ps.take rem.length).prod * (rem.map (· - 1)).prod := by ring
    rw [← hr]; exact h4
  exact lt_irrefl _ ((h5'.trans_le h4').trans_le h2)

lemma not_mem_tail_of_checkQuad {chosen rem : List ℕ} {q : ℕ}
    (hpw : (chosen.reverse ++ rem).Pairwise (· < ·))
    (hnot : chosen.contains q = false)
    (hlt : q < chosen.headD 0) :
    q ∉ chosen.reverse ++ rem := by
  intro hmem
  rcases List.mem_append.mp hmem with h1 | h2
  · rw [List.mem_reverse] at h1
    have : chosen.contains q = true := List.contains_iff_mem.mpr h1
    rw [this] at hnot; exact Bool.noConfusion hnot
  · cases hch : chosen with
    | nil => simp [hch] at hlt
    | cons p5 rest =>
      rw [hch] at hlt hpw
      simp only [List.headD_cons] at hlt
      have hp5_in : p5 ∈ (p5 :: rest).reverse := by simp
      have hpw_app := List.pairwise_append.mp hpw
      have hp5_lt := hpw_app.2.2 p5 hp5_in q h2
      omega

lemma dfs4_sound {n E : ℕ} (ha : n.Abundant)
    (hE_eq : E = ∑ d ∈ n.divisors, d - 2 * n)
    (hE_mod : E % 4 = 2) (hE_le : E ≤ 630) :
    ∀ {left lo prod den : ℕ} {chosen rem ps : List ℕ},
      dfs4 left chosen prod den ps = true →
      SuffixCompleteForb [] lo ps →
      rem.length = left + 8 →
      chosen.length + left = 4 →
      prod = chosen.prod →
      den = (chosen.map (· - 1)).prod →
      (chosen.reverse ++ rem).Pairwise (· < ·) →
      (∀ p ∈ chosen.reverse ++ rem, p.Prime ∧ Odd p ∧ 7 ≤ p) →
      (∀ r ∈ rem, lo ≤ r) →
      25 * (chosen.reverse ++ rem).prod < LIMIT →
      50 * ((chosen.reverse ++ rem).map (· - 1)).prod < 31 * (chosen.reverse ++ rem).prod →
      25 * (chosen.reverse ++ rem).prod ∣ n →
      25 * (chosen.reverse ++ rem).prod ≤ n →
      n.Pseudoperfect ∨
        (E = 2 ∨ E = 10 ∨ E = 22 ∨ E = 34 ∨
         (E = 14 ∧ 13 ∉ chosen.reverse ++ rem) ∨
         (E = 50 ∧ 13 ∉ chosen.reverse ++ rem ∧ 17 ∉ chosen.reverse ++ rem ∧
           19 ∉ chosen.reverse ++ rem))
  | 0, lo, prod, den, chosen, rem, ps, hchk, hsuf, hrem_len, hch_len, hprod, hden,
    hpw, hpr, hrem_lo, hlim, hab, hdvd_n, hle_n => by
    simp only [dfs4, checkQuad] at hchk
    have hps_ge : 8 ≤ ps.length := by
      by_contra hlt
      have : ps.length < 8 := by omega
      simp [this] at hchk
    simp only [show ¬ (ps.length < 8) by omega, ↓reduceIte, listProdDen_eq] at hchk
    have hrem_pw : rem.Pairwise (· < ·) := (List.pairwise_append.mp hpw).2.1
    have hrem_pr : ∀ r ∈ rem, r.Prime ∧ Odd r ∧ lo ≤ r := by
      intro r hr
      have h1 := hpr r (List.mem_append_right _ hr)
      exact ⟨h1.1, h1.2.1, hrem_lo r hr⟩
    have hch2 : ∀ c ∈ chosen, 2 ≤ c := by
      intro c hc
      have := (hpr c (List.mem_append_left _ (List.mem_reverse.mpr hc))).1.two_le
      omega
    by_cases h1 : 25 * prod * (ps.take 8).prod ≥ LIMIT
    · exfalso
      exact dfs4_lim_contra hsuf hprod (by omega) hrem_pw hrem_pr (by simpa [hrem_len] using h1) hlim
    simp only [h1, ↓reduceIte] at hchk
    by_cases h2 : 31 * prod * (ps.take 8).prod ≤ 50 * den * ((ps.take 8).map (· - 1)).prod
    · exfalso
      exact dfs4_ab_contra hsuf hprod hden hch2 (by omega) hrem_pw hrem_pr
        (by simpa [hrem_len] using h2) hab
    simp only [h2, ↓reduceIte] at hchk
    match hch_eq : chosen with
    | [p5, p4, p3, p2] =>
      dsimp only at hchk
      simp only [Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hchk
      obtain ⟨⟨hinc, hds_dvd⟩, hall⟩ := hchk
      have hi_mem : (E - 2) / 4 ∈ List.range 158 := List.mem_range.mpr (by omega)
      have hE_chk := hall ((E - 2) / 4) hi_mem
      have hE_rew : 4 * ((E - 2) / 4) + 2 = E := by omega
      rw [hE_rew] at hE_chk
      rcases hE_chk with hbit | hspec
      · left
        have hnd := strictlyInc_nodup hinc
        obtain ⟨t, ht_sub, ht_sum⟩ := subsetSum_of_testBit hnd hbit
        refine pseudoperfect_of_excess_subset ha ?_ (by rw [ht_sum, hE_eq])
        intro d hd
        have hd_mem := List.mem_toFinset.mp (ht_sub hd)
        have hd_dvd_m : d ∣ 25 * prod := Nat.dvd_of_mod_eq_zero (hds_dvd d hd_mem)
        have hm_dvd_n : 25 * prod ∣ n := by
          have : 25 * prod ∣ 25 * ([p5, p4, p3, p2].reverse ++ rem).prod := by
            rw [List.prod_append, List.prod_reverse, ← hprod, ← mul_assoc]
            exact dvd_mul_right _ _
          exact this.trans hdvd_n
        have hd_le630 : d ≤ 630 := by
          -- every element of quadDivs630 is ≤ 630
          have hmem_sort : ∀ {x : ℕ} {l : List ℕ}, x ∈ insSort l → x ∈ l := by
            intro x l
            induction l with
            | nil => simp [insSort]
            | cons a as ih =>
              simp only [insSort]
              have hins : ∀ {y : ℕ} {ys : List ℕ}, x ∈ insNat y ys → x = y ∨ x ∈ ys := by
                intro y ys
                induction ys with
                | nil => simp [insNat]
                | cons b bs ih2 =>
                  simp only [insNat]
                  split_ifs
                  · simp
                  · intro hm
                    rcases List.mem_cons.mp hm with rfl | hm2
                    · exact Or.inr List.mem_cons_self
                    · rcases ih2 hm2 with rfl | hm3
                      · exact Or.inl rfl
                      · exact Or.inr (List.mem_cons_of_mem _ hm3)
              intro hm
              rcases hins hm with rfl | hm2
              · exact List.mem_cons_self
              · exact List.mem_cons_of_mem _ (ih hm2)
          have hfilt := hmem_sort hd_mem
          rw [List.mem_filter] at hfilt
          exact of_decide_eq_true hfilt.2
        have hprod_ge : 7 * 7 * 7 * 7 ≤ prod := by
          rw [hprod]
          have hp5 := (hpr p5 (by simp)).2.2
          have hp4 := (hpr p4 (by simp)).2.2
          have hp3 := (hpr p3 (by simp)).2.2
          have hp2 := (hpr p2 (by simp)).2.2
          simp only [List.prod_cons, List.prod_nil, mul_one]
          have h12 := Nat.mul_le_mul (Nat.mul_le_mul hp5 hp4) (Nat.mul_le_mul hp3 hp2)
          simpa [mul_assoc] using h12
        have hrem_pos : 1 ≤ rem.prod := by
          have : 0 < rem.prod := by
            apply list_prod_pos
            intro r hr; exact (hrem_pr r hr).1.pos
          omega
        have hn_ge : 25 * prod ≤ n := by
          have : 25 * prod ≤ 25 * ([p5, p4, p3, p2].reverse ++ rem).prod := by
            rw [List.prod_append, List.prod_reverse, ← hprod, ← mul_assoc]
            exact Nat.le_mul_of_pos_right _ hrem_pos
          omega
        exact Nat.mem_properDivisors.mpr ⟨hd_dvd_m.trans hm_dvd_n, by omega⟩
      · right
        simp only [isSpecialSmallE, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
          Bool.not_eq_true', decide_eq_true_eq] at hspec
        rcases hspec with ((((rfl | rfl) | rfl) | rfl) | ⟨⟨rfl, h13⟩, hlt13⟩) |
          ⟨⟨⟨⟨rfl, h13⟩, h17⟩, h19⟩, hlt19⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, ?_⟩))))
          exact not_mem_tail_of_checkQuad hpw h13 hlt13
        · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, ?_, ?_, ?_⟩))))
          · exact not_mem_tail_of_checkQuad hpw h13 (by omega)
          · exact not_mem_tail_of_checkQuad hpw h17 (by omega)
          · exact not_mem_tail_of_checkQuad hpw h19 hlt19
    | [] | [_] | [_, _] | [_, _, _] | _ :: _ :: _ :: _ :: _ :: _ =>
      simp at hch_len
  | left + 1, lo, prod, den, chosen, rem, ps, hchk, hsuf, hrem_len, hch_len, hprod, hden,
    hpw, hpr, hrem_lo, hlim, hab, hdvd_n, hle_n => by
    unfold dfs4 at hchk
    dsimp only at hchk
    have hps_ge : left + 1 + 8 ≤ ps.length := by
      by_contra hlt
      have : ps.length < left + 1 + 8 := by omega
      simp [this] at hchk
    simp only [show ¬ (ps.length < left + 1 + 8) by omega, ↓reduceIte, listProdDen_eq] at hchk
    have hrem_pw : rem.Pairwise (· < ·) := (List.pairwise_append.mp hpw).2.1
    have hrem_pr : ∀ r ∈ rem, r.Prime ∧ Odd r ∧ lo ≤ r := by
      intro r hr
      have h1 := hpr r (List.mem_append_right _ hr)
      exact ⟨h1.1, h1.2.1, hrem_lo r hr⟩
    have hch2 : ∀ c ∈ chosen, 2 ≤ c := by
      intro c hc
      have := (hpr c (List.mem_append_left _ (List.mem_reverse.mpr hc))).1.two_le
      omega
    by_cases h1 : 25 * prod * (ps.take (left + 1 + 8)).prod ≥ LIMIT
    · exfalso
      exact dfs4_lim_contra hsuf hprod (by omega) hrem_pw hrem_pr (by simpa [hrem_len] using h1) hlim
    simp only [h1, ↓reduceIte] at hchk
    by_cases h2 : 31 * prod * (ps.take (left + 1 + 8)).prod ≤
        50 * den * ((ps.take (left + 1 + 8)).map (· - 1)).prod
    · exfalso
      exact dfs4_ab_contra hsuf hprod hden hch2 (by omega) hrem_pw hrem_pr
        (by simpa [hrem_len] using h2) hab
    simp only [h2, ↓reduceIte] at hchk
    cases hps_eq : ps with
    | nil => simp [hps_eq] at hchk
    | cons p rest =>
      rw [hps_eq] at hchk hsuf
      simp only [Bool.and_eq_true] at hchk
      cases hrem_eq : rem with
      | nil => simp [hrem_eq] at hrem_len
      | cons r rs =>
        rw [hrem_eq] at hrem_len hrem_pw hrem_pr hrem_lo hpw hpr hlim hab hdvd_n hle_n
        have hr_info := hrem_pr r (by simp)
        have hp_le_r : p ≤ r := by
          by_cases h359 : r ≤ 359
          · have hmem := hsuf.2.2.2 r hr_info.1 hr_info.2.1 (by simp) hr_info.2.2 h359
            rcases List.mem_cons.mp hmem with rfl | hrest
            · exact le_rfl
            · exact ((List.pairwise_cons.mp hsuf.2.1).1 r hrest).le
          · have := (hsuf.2.2.1 p (by simp)).2.1; omega
        by_cases hpr_eq : p = r
        · subst hpr_eq
          have hrew : (p :: chosen).reverse ++ rs = chosen.reverse ++ (p :: rs) := by simp
          have hrec := dfs4_sound ha hE_eq hE_mod hE_le hchk.1 (suffixCompleteForb_cons hsuf)
            (by simp at hrem_len; omega) (by simp; omega)
            (by simp [hprod, mul_comm]) (by simp [hden, mul_comm])
            (by rwa [hrew]) (by rwa [hrew])
            (fun x hx => by have := (List.pairwise_cons.mp hrem_pw).1 x hx; omega)
            (by rwa [hrew]) (by rwa [hrew]) (by rwa [hrew]) (by rwa [hrew])
          rwa [hrew] at hrec
        · have hp_lt_r : p < r := by omega
          exact dfs4_sound ha hE_eq hE_mod hE_le hchk.2 (suffixCompleteForb_cons hsuf)
            hrem_len hch_len hprod hden hpw hpr
            (fun x hx => by
              rcases List.mem_cons.mp hx with rfl | hx'
              · omega
              · have := (List.pairwise_cons.mp hrem_pw).1 x hx'; omega)
            hlim hab hdvd_n hle_n

lemma dfsSmallELastExp_sound {E w s p : ℕ} (hp : p.Prime) (hw_pos : 0 < w) :
    ∀ {fuel e : ℕ},
      dfsSmallELastExp E w s p (p ^ e) (sigma 1 (p ^ e)) fuel = true →
      ∀ {k : ℕ}, e ≤ k → w * p ^ k < LIMIT → s * sigma 1 (p ^ k) ≠ 2 * w * p ^ k + E
  | 0, _, hchk, _, _, _ => by simp [dfsSmallELastExp] at hchk
  | fuel + 1, e, hchk, k, hek, hlt => by
    simp only [dfsSmallELastExp] at hchk
    by_cases hlim : w * p ^ e ≥ LIMIT
    · have : w * p ^ e ≤ w * p ^ k := Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hek)
      omega
    simp only [hlim, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hchk
    by_cases hke : k = e
    · subst hke; exact hchk.1
    · have hrec := hchk.2
      rw [← pow_succ, ← sigma_prime_pow_succ hp e] at hrec
      exact dfsSmallELastExp_sound hp hw_pos hrec (by omega) hlt

lemma dfsSmallELastList_sound {E w s p k : ℕ} (hp : p.Prime) (hw_pos : 0 < w)
    (hk2 : 2 ≤ k) (hlt : w * p ^ k < LIMIT) :
    ∀ {ps : List ℕ},
      dfsSmallELastList E w s ps = true →
      ps.Pairwise (· < ·) →
      p ∈ ps →
      s * sigma 1 (p ^ k) ≠ 2 * w * p ^ k + E
  | [], _, _, hmem => by simp at hmem
  | q :: rest, hchk, hpw, hmem => by
    simp only [dfsSmallELastList] at hchk
    by_cases hlim : w * q * q ≥ LIMIT
    · have hqp : q ≤ p := by
        rcases List.mem_cons.mp hmem with rfl | hr
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hpw).1 p hr).le
      have h1 : w * q * q ≤ w * p * p := by
        calc w * q * q = w * (q * q) := by ring
          _ ≤ w * (p * p) := Nat.mul_le_mul_left w (Nat.mul_le_mul hqp hqp)
          _ = w * p * p := by ring
      have h2 : p * p ≤ p ^ k := by
        rw [← pow_two]
        exact Nat.pow_le_pow_right hp.pos hk2
      have h3 : w * p * p ≤ w * p ^ k := by
        rw [mul_assoc]; exact Nat.mul_le_mul_left w h2
      omega
    simp only [hlim, ↓reduceIte, Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with rfl | hr
    · have h1 : p * p = p ^ 2 := by ring
      have h2 : 1 + p + p * p = sigma 1 (p ^ 2) := by
        rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_one]
        ring
      have hchk1 := hchk.1
      rw [h2, h1] at hchk1
      exact dfsSmallELastExp_sound hp hw_pos hchk1 hk2 hlt
    · exact dfsSmallELastList_sound hp hw_pos hk2 hlt hchk.2 (List.pairwise_cons.mp hpw).2 hr

lemma dvd_excess_of_dvd_n_and_sigma {n E d : ℕ} (hE : sigma 1 n = 2 * n + E)
    (hdn : d ∣ n) (hds : d ∣ sigma 1 n) : d ∣ E := by
  have hd2n : d ∣ 2 * n := dvd_mul_of_dvd_right hdn 2
  rw [hE] at hds
  exact (Nat.dvd_add_right hd2n).mp hds

lemma dfsSmallEExp_sound {n E v5E w s v5 p remMin : ℕ} {useV5 : Bool} {chosen : List ℕ}
    {cont : ℕ → ℕ → ℕ → Bool}
    (hp : p.Prime) (hE : sigma 1 n = 2 * n + E) (h25n : 25 ∣ n)
    (hv5E : v5E = count5 E) (huseV5 : useV5 = decide (E % 25 ≠ 0))
    (hv5_dvd : 5 ^ v5 ∣ s) (hchosen : ∀ q ∈ chosen, q ∣ w ∧ E % q ≠ 0)
    (hw_dvd : w ∣ n) (hs_dvd : s ∣ sigma 1 n) :
    ∀ {fuel e : ℕ},
      dfsSmallEExp v5E useV5 w s v5 p remMin chosen cont (p ^ e) (sigma 1 (p ^ e)) fuel = true →
      ∀ {k : ℕ}, e ≤ k →
      w * p ^ k * remMin < LIMIT →
      sigma 1 (p ^ k) ∣ sigma 1 n →
      s * sigma 1 (p ^ k) ∣ sigma 1 n →
      cont (w * p ^ k) (s * sigma 1 (p ^ k)) (v5 + count5 (sigma 1 (p ^ k))) = true
  | 0, _, hchk, _, _, _, _, _ => by simp [dfsSmallEExp] at hchk
  | fuel + 1, e, hchk, k, hek, hlt, hse_dvd, hsse_dvd => by
    simp only [dfsSmallEExp] at hchk
    by_cases hlim : w * p ^ e * remMin ≥ LIMIT
    · have : w * p ^ e * remMin ≤ w * p ^ k * remMin :=
        Nat.mul_le_mul_right remMin (Nat.mul_le_mul_left w (Nat.pow_le_pow_right hp.pos hek))
      omega
    simp only [hlim, ↓reduceIte, Bool.and_eq_true] at hchk
    by_cases hke : k = e
    · subst hke
      have hbr := hchk.1
      split_ifs at hbr with hprune
      · exfalso
        simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true,
          beq_iff_eq] at hprune
        rcases hprune with ⟨hu5, hgt⟩ | ⟨q, hq_mem, hq_mod⟩
        · rw [huseV5, decide_eq_true_eq] at hu5
          have h5_le : count5 E + 1 ≤ v5 + count5 (sigma 1 (p ^ k)) := by omega
          have h5_dvd_prod : 5 ^ (v5 + count5 (sigma 1 (p ^ k))) ∣ s * sigma 1 (p ^ k) := by
            rw [pow_add]; exact mul_dvd_mul hv5_dvd (pow_five_count5_dvd _)
          have h5_dvd_sig : 5 ^ (count5 E + 1) ∣ sigma 1 n :=
            (Nat.pow_dvd_pow 5 h5_le).trans (h5_dvd_prod.trans hsse_dvd)
          have h5_le2 : count5 E + 1 ≤ 2 := by
            have := count5_le_one_of_mod25_ne hu5; omega
          have h5_dvd_n : 5 ^ (count5 E + 1) ∣ n :=
            ((Nat.pow_dvd_pow 5 h5_le2).trans (by norm_num)).trans h25n
          exact not_pow_five_succ_count5_dvd hu5
            (dvd_excess_of_dvd_n_and_sigma hE h5_dvd_n h5_dvd_sig)
        · obtain ⟨hqw, hqE⟩ := hchosen q hq_mem
          have hq_dvd_sig : q ∣ sigma 1 n := (Nat.dvd_of_mod_eq_zero hq_mod).trans hse_dvd
          have hq_dvd_E := dvd_excess_of_dvd_n_and_sigma hE (hqw.trans hw_dvd) hq_dvd_sig
          exact hqE (Nat.mod_eq_zero_of_dvd hq_dvd_E)
      · exact hbr
    · have hrec := hchk.2
      rw [← pow_succ, ← sigma_prime_pow_succ hp e] at hrec
      exact dfsSmallEExp_sound hp hE h25n hv5E huseV5 hv5_dvd hchosen hw_dvd hs_dvd
        hrec (by omega) hlt hse_dvd hsse_dvd

lemma dfsSmallE_sound_cons_one {n E v5E : ℕ} {useV5 : Bool} {forb : List ℕ} {f : ℕ → ℕ}
    (hE : sigma 1 n = 2 * n + E) (hE_pos : 0 < E) (h25n : 25 ∣ n)
    (hv5E : v5E = count5 E) (huseV5 : useV5 = decide (E % 25 ≠ 0))
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hn_lt : n < LIMIT)
    {p : ℕ} {rest : List ℕ} {lo w s v5 : ℕ} {chosen rem : List ℕ}
    (hchk : dfsSmallE E v5E useV5 (p :: rest) 1 w s v5 chosen = true)
    (hsuf : SuffixCompleteForb forb lo (p :: rest))
    (hrem_len : rem.length = 1)
    (hrem_pr : ∀ r ∈ rem, r.Prime ∧ Odd r ∧ r ∉ forb ∧ lo ≤ r ∧ 1 ≤ f r)
    (hrem_nd : ∀ r ∈ rem, ¬ r ∣ w)
    (hn_eq : n = w * (rem.map (fun r => r ^ f r)).prod)
    (hs_eq : s = sigma 1 w)
    (hw_pos : 0 < w)
    (hv5_dvd : 5 ^ v5 ∣ s)
    (hchosen : ∀ q ∈ chosen, q ∣ w ∧ E % q ≠ 0) :
    False := by
  simp only [dfsSmallE] at hchk
  cases hrem_eq : rem with
  | nil => simp [hrem_eq] at hrem_len
  | cons r rs =>
    have hrs : rs = [] := by
      rw [hrem_eq] at hrem_len
      simp at hrem_len; exact hrem_len
    subst hrs
    rw [hrem_eq] at hn_eq hrem_pr hrem_nd
    simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn_eq
    obtain ⟨hr, hro, hrnf, hrlo, hrf⟩ := hrem_pr r (by simp)
    have hcop : Nat.Coprime w (r ^ f r) :=
      ((hr.coprime_iff_not_dvd.mpr (hrem_nd r (by simp))).symm).pow_right _
    have hsn : sigma 1 n = s * sigma 1 (r ^ f r) := by
      rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, hs_eq]
    have hw_pdiv : w ∈ n.properDivisors := by
      refine Nat.mem_properDivisors.mpr ⟨⟨r ^ f r, hn_eq⟩, ?_⟩
      have hr2 : 2 ≤ r ^ f r := hr.two_le.trans (Nat.le_self_pow (by omega) r)
      have : w * 2 ≤ w * r ^ f r := Nat.mul_le_mul_left w hr2
      omega
    have hw_def : s < 2 * w := by
      have hd := hprim w hw_pdiv
      unfold Nat.Deficient at hd
      rw [hs_eq, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
      omega
    simp only [show ¬ (s ≥ 2 * w) by omega, ↓reduceIte] at hchk
    have hw360 : LIMIT ≤ w * 360 * 360 := by
      by_contra hlt
      simp [show w * 360 * 360 < LIMIT by omega] at hchk
    simp only [show ¬ (w * 360 * 360 < LIMIT) by omega, ↓reduceIte, Bool.and_eq_true] at hchk
    have hp_le_r : p ≤ r := by
      by_cases h359 : r ≤ 359
      · have hmem := hsuf.2.2.2 r hr hro hrnf hrlo h359
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact le_rfl
        · exact ((List.pairwise_cons.mp hsuf.2.1).1 r hrest).le
      · have := (hsuf.2.2.1 p (by simp)).2.1; omega
    by_cases hf1 : f r = 1
    · have hchk1 := hchk.1
      rw [hf1, pow_one] at hn_eq
      rw [hf1, sigma_one_prime_pow_one hr] at hsn
      have hsr_eq : s * r + s = 2 * (w * r) + E := by
        have h1 : s * (r + 1) = 2 * (w * r) + E := by rw [← hsn, ← hn_eq]; omega
        rw [Nat.mul_add, mul_one] at h1; exact h1
      have hsr_le : s * r ≤ 2 * (w * r) := by
        rw [← mul_assoc]; exact Nat.mul_le_mul_right r (by omega)
      have hdiff_eq : (2 * w - s) * r = s - E := by
        rw [Nat.sub_mul, mul_assoc]; omega
      have hEs : E < s := by
        have : 0 < (2 * w - s) * r := Nat.mul_pos (by omega) hr.pos
        omega
      have hmod0 : (s - E) % (2 * w - s) = 0 := by
        rw [← hdiff_eq, Nat.mul_mod_right]
      have hdiv_eq : (s - E) / (2 * w - s) = r := by
        rw [← hdiff_eq, Nat.mul_div_cancel_left r (by omega)]
      have hnot_sr : ¬ (E % r ≠ 0 ∧ s % r = 0) := by
        rintro ⟨hEr, hsr⟩
        have hrn : r ∣ n := by rw [hn_eq]; exact dvd_mul_left r w
        have hrsig : r ∣ sigma 1 n := by rw [hsn]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hsr) _
        exact hEr (Nat.mod_eq_zero_of_dvd (dvd_excess_of_dvd_n_and_sigma hE hrn hrsig))
      have hnot_ch : ∀ q ∈ chosen, (r + 1) % q ≠ 0 := by
        intro q hq hmod
        obtain ⟨hqw, hqE⟩ := hchosen q hq
        have hqn : q ∣ n := hqw.trans (by rw [hn_eq]; exact dvd_mul_right w r)
        have hqs : q ∣ sigma 1 n := by rw [hsn]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) _
        exact hqE (Nat.mod_eq_zero_of_dvd (dvd_excess_of_dvd_n_and_sigma hE hqn hqs))
      have hv5_ok : useV5 = false ∨ v5 + count5 (r + 1) ≤ v5E := by
        by_cases hu : useV5 = false
        · exact Or.inl hu
        · right
          have hu' : E % 25 ≠ 0 := by
            have : useV5 = true := by cases useV5 <;> simp_all
            rw [huseV5, decide_eq_true_eq] at this; exact this
          by_contra hgt
          have h5_le : count5 E + 1 ≤ v5 + count5 (r + 1) := by omega
          have h5_sig : 5 ^ (count5 E + 1) ∣ sigma 1 n := by
            rw [hsn]
            exact (Nat.pow_dvd_pow 5 h5_le).trans
              (by rw [pow_add]; exact mul_dvd_mul hv5_dvd (pow_five_count5_dvd _))
          have h5_n : 5 ^ (count5 E + 1) ∣ n :=
            ((Nat.pow_dvd_pow 5 (show count5 E + 1 ≤ 2 by have := count5_le_one_of_mod25_ne hu'; omega)).trans
              (by norm_num)).trans h25n
          exact not_pow_five_succ_count5_dvd hu'
            (dvd_excess_of_dvd_n_and_sigma hE h5_n h5_sig)
      have hwr_lt : w * r < LIMIT := by omega
      have hcond1 : (decide (E < s) && ((s - E) % (2 * w - s) == 0)) = true := by
        simp [hEs, hmod0]
      have hcond2 : (decide (p ≤ r) && decide (w * r < LIMIT) &&
          !(decide (E % r ≠ 0) && (s % r == 0)) &&
          !chosen.any (fun q => (r + 1) % q == 0) &&
          (!useV5 || decide (v5 + count5 (r + 1) ≤ v5E))) = true := by
        simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
          List.any_eq_false, Bool.or_eq_true, beq_iff_eq]
        refine ⟨⟨⟨⟨hp_le_r, hwr_lt⟩, ?_⟩, fun q hq => hnot_ch q hq⟩, ?_⟩
        · by_cases hEr : E % r = 0
          · exact Or.inl (not_not.mpr hEr)
          · exact Or.inr (fun hsr => hnot_sr ⟨hEr, hsr⟩)
        · rcases hv5_ok with hu | hle
          · exact Or.inl hu
          · exact Or.inr hle
      simp only [List.headD_cons] at hchk1
      rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq] using hcond1)] at hchk1
      simp only [hdiv_eq] at hchk1
      rw [if_pos (by simpa using hcond2)] at hchk1
      exact Bool.noConfusion hchk1
    · have hf2 : 2 ≤ f r := by omega
      have hr_le359 : r ≤ 359 := by
        by_contra hgt
        have h360 : 360 ≤ r := by omega
        have h1 : w * 360 * 360 ≤ w * r * r := by
          calc w * 360 * 360 = w * (360 * 360) := by ring
            _ ≤ w * (r * r) := Nat.mul_le_mul_left w (Nat.mul_le_mul h360 h360)
            _ = w * r * r := by ring
        have h2 : w * r * r ≤ w * r ^ f r := by
          rw [mul_assoc]
          exact Nat.mul_le_mul_left w (by rw [← pow_two]; exact Nat.pow_le_pow_right hr.pos hf2)
        omega
      have hr_mem : r ∈ p :: rest := hsuf.2.2.2 r hr hro hrnf hrlo hr_le359
      have hne := dfsSmallELastList_sound hr hw_pos hf2 (by omega) hchk.2 hsuf.2.1 hr_mem
      exact hne (by rw [← hsn, mul_assoc, ← hn_eq]; exact hE)

lemma dfsSmallE_sound {n E v5E : ℕ} {useV5 : Bool} {forb : List ℕ} {f : ℕ → ℕ}
    (hE : sigma 1 n = 2 * n + E) (hE_pos : 0 < E) (h25n : 25 ∣ n)
    (hv5E : v5E = count5 E) (huseV5 : useV5 = decide (E % 25 ≠ 0))
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hn_lt : n < LIMIT) :
    ∀ {ps : List ℕ} {lo need w s v5 : ℕ} {chosen rem : List ℕ},
      dfsSmallE E v5E useV5 ps need w s v5 chosen = true →
      SuffixCompleteForb forb lo ps →
      rem.length = need →
      rem.Pairwise (· < ·) →
      (∀ r ∈ rem, r.Prime ∧ Odd r ∧ r ∉ forb ∧ lo ≤ r ∧ 1 ≤ f r) →
      (∀ r ∈ rem, ¬ r ∣ w) →
      n = w * (rem.map (fun r => r ^ f r)).prod →
      s = sigma 1 w →
      0 < w →
      5 ^ v5 ∣ s →
      (∀ q ∈ chosen, q ∣ w ∧ E % q ≠ 0) →
      False := by
  intro ps
  induction ps with
  | nil =>
    intro lo need w s v5 chosen rem hchk hsuf hrem_len hrem_pw hrem_pr hrem_nd hn_eq hs_eq hw_pos hv5_dvd hchosen
    cases need with
    | zero => simp [dfsSmallE] at hchk
    | succ need' =>
      cases need' with
      | zero =>
        simp only [dfsSmallE] at hchk
        cases hrem_eq : rem with
        | nil => simp [hrem_eq] at hrem_len
        | cons p rs =>
          have hrs : rs = [] := by
            rw [hrem_eq] at hrem_len
            simp at hrem_len; exact hrem_len
          subst hrs
          rw [hrem_eq] at hn_eq hrem_pr hrem_nd
          simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at hn_eq
          obtain ⟨hp, hpo, hpnf, hplo, hpf⟩ := hrem_pr p (by simp)
          have hcop : Nat.Coprime w (p ^ f p) :=
            ((hp.coprime_iff_not_dvd.mpr (hrem_nd p (by simp))).symm).pow_right _
          have hsn : sigma 1 n = s * sigma 1 (p ^ f p) := by
            rw [hn_eq, isMultiplicative_sigma.map_mul_of_coprime hcop, hs_eq]
          have hw_pdiv : w ∈ n.properDivisors := by
            refine Nat.mem_properDivisors.mpr ⟨⟨p ^ f p, hn_eq⟩, ?_⟩
            have hp2 : 2 ≤ p ^ f p := hp.two_le.trans (Nat.le_self_pow (by omega) p)
            nlinarith
          have hw_def : s < 2 * w := by
            have hd := hprim w hw_pdiv
            unfold Nat.Deficient at hd
            rw [hs_eq, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
            omega
          simp only [show ¬ (s ≥ 2 * w) by omega, ↓reduceIte] at hchk
          have hw360 : LIMIT ≤ w * 360 * 360 := by
            by_contra hlt
            simp [show w * 360 * 360 < LIMIT by omega] at hchk
          simp only [show ¬ (w * 360 * 360 < LIMIT) by omega, ↓reduceIte,
            dfsSmallELastList, Bool.and_true] at hchk
          have hp_gt359 : 360 ≤ p := by
            by_contra hle
            have hmem := hsuf.2.2.2 p hp hpo hpnf hplo (by omega)
            simp at hmem
          by_cases hf1 : f p = 1
          · rw [hf1, pow_one] at hn_eq
            rw [hf1, sigma_one_prime_pow_one hp] at hsn
            have hsp_eq : s * p + s = 2 * (w * p) + E := by
              have h1 : s * (p + 1) = 2 * (w * p) + E := by rw [← hsn, ← hn_eq]; omega
              rw [Nat.mul_add, mul_one] at h1; exact h1
            have hsp_le : s * p ≤ 2 * (w * p) := by
              rw [← mul_assoc]; exact Nat.mul_le_mul_right p (by omega)
            have hdiff_eq : (2 * w - s) * p = s - E := by
              rw [Nat.sub_mul, mul_assoc]; omega
            have hEs : E < s := by
              have : 0 < (2 * w - s) * p := Nat.mul_pos (by omega) hp.pos
              omega
            have hmod0 : (s - E) % (2 * w - s) = 0 := by
              rw [← hdiff_eq, Nat.mul_mod_right]
            have hdiv_eq : (s - E) / (2 * w - s) = p := by
              rw [← hdiff_eq, Nat.mul_div_cancel_left p (by omega)]
            have hnot_sp : ¬ (E % p ≠ 0 ∧ s % p = 0) := by
              rintro ⟨hEp, hsp⟩
              have hpn : p ∣ n := by rw [hn_eq]; exact dvd_mul_left p w
              have hps : p ∣ sigma 1 n := by rw [hsn]; exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hsp) _
              exact hEp (Nat.mod_eq_zero_of_dvd (dvd_excess_of_dvd_n_and_sigma hE hpn hps))
            have hnot_ch : ∀ q ∈ chosen, (p + 1) % q ≠ 0 := by
              intro q hq hmod
              obtain ⟨hqw, hqE⟩ := hchosen q hq
              have hqn : q ∣ n := hqw.trans (by rw [hn_eq]; exact dvd_mul_right w p)
              have hqs : q ∣ sigma 1 n := by rw [hsn]; exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero hmod) _
              exact hqE (Nat.mod_eq_zero_of_dvd (dvd_excess_of_dvd_n_and_sigma hE hqn hqs))
            have hv5_ok : useV5 = false ∨ v5 + count5 (p + 1) ≤ v5E := by
              by_cases hu : useV5 = false
              · exact Or.inl hu
              · right
                have hu' : E % 25 ≠ 0 := by
                  have : useV5 = true := by cases useV5 <;> simp_all
                  rw [huseV5, decide_eq_true_eq] at this; exact this
                by_contra hgt
                have h5_le : count5 E + 1 ≤ v5 + count5 (p + 1) := by omega
                have h5_sig : 5 ^ (count5 E + 1) ∣ sigma 1 n := by
                  rw [hsn]
                  exact (Nat.pow_dvd_pow 5 h5_le).trans
                    (by rw [pow_add]; exact mul_dvd_mul hv5_dvd (pow_five_count5_dvd _))
                have h5_n : 5 ^ (count5 E + 1) ∣ n :=
                  ((Nat.pow_dvd_pow 5 (show count5 E + 1 ≤ 2 by have := count5_le_one_of_mod25_ne hu'; omega)).trans
                    (by norm_num)).trans h25n
                exact not_pow_five_succ_count5_dvd hu'
                  (dvd_excess_of_dvd_n_and_sigma hE h5_n h5_sig)
            have hwp_lt : w * p < LIMIT := by omega
            have hcond1 : (decide (E < s) && ((s - E) % (2 * w - s) == 0)) = true := by
              simp [hEs, hmod0]
            have hcond2 : (decide (360 ≤ p) && decide (w * p < LIMIT) &&
                !(decide (E % p ≠ 0) && (s % p == 0)) &&
                !chosen.any (fun q => (p + 1) % q == 0) &&
                (!useV5 || decide (v5 + count5 (p + 1) ≤ v5E))) = true := by
              simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
                Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne,
                List.any_eq_false, Bool.or_eq_true, beq_iff_eq]
              refine ⟨⟨⟨⟨hp_gt359, hwp_lt⟩, ?_⟩, fun q hq => hnot_ch q hq⟩, ?_⟩
              · by_cases hEp : E % p = 0
                · exact Or.inl (not_not.mpr hEp)
                · exact Or.inr (fun hsp => hnot_sp ⟨hEp, hsp⟩)
              · rcases hv5_ok with hu | hle
                · exact Or.inl hu
                · exact Or.inr hle
            simp only [List.headD_nil] at hchk
            rw [if_pos (by simpa [Bool.and_eq_true, beq_iff_eq] using hcond1)] at hchk
            simp only [hdiv_eq] at hchk
            rw [if_pos (by simpa using hcond2)] at hchk
            exact Bool.noConfusion hchk
          · have hf2 : 2 ≤ f p := by omega
            have h1 : w * 360 * 360 ≤ w * p * p := by
              calc w * 360 * 360 = w * (360 * 360) := by ring
                _ ≤ w * (p * p) := Nat.mul_le_mul_left w (Nat.mul_le_mul hp_gt359 hp_gt359)
                _ = w * p * p := by ring
            have h2 : w * p * p ≤ w * p ^ f p := by
              rw [mul_assoc]
              exact Nat.mul_le_mul_left w (by rw [← pow_two]; exact Nat.pow_le_pow_right hp.pos hf2)
            omega
      | succ need'' => simp [dfsSmallE] at hchk
  | cons p rest ih =>
    intro lo need w s v5 chosen rem hchk hsuf hrem_len hrem_pw hrem_pr hrem_nd hn_eq hs_eq hw_pos hv5_dvd hchosen
    cases need with
    | zero => simp [dfsSmallE] at hchk
    | succ need' =>
      cases need' with
      | zero =>
        exact dfsSmallE_sound_cons_one hE hE_pos h25n hv5E huseV5 hprim hn_lt
          hchk hsuf hrem_len hrem_pr hrem_nd hn_eq hs_eq hw_pos hv5_dvd hchosen
      | succ need'' =>
        simp only [dfsSmallE] at hchk
        have hw_pdiv : w ∈ n.properDivisors := by
          refine Nat.mem_properDivisors.mpr ⟨⟨(rem.map (fun r => r ^ f r)).prod, hn_eq⟩, ?_⟩
          cases hrem_eq : rem with
          | nil => simp [hrem_eq] at hrem_len
          | cons r rs =>
            rw [hrem_eq] at hrem_pr
            have hr2 : 2 ≤ r ^ f r := (hrem_pr r (by simp)).1.two_le.trans
              (Nat.le_self_pow (by have := (hrem_pr r (by simp)).2.2.2.2; omega) r)
            have hrs_pos : 1 ≤ (rs.map (fun x => x ^ f x)).prod := by
              have : 0 < (rs.map (fun x => x ^ f x)).prod := by
                apply list_prod_pos
                intro x hx
                obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
                exact pow_pos (hrem_pr y (by simp [hy])).1.pos _
              omega
            rw [hn_eq, hrem_eq, List.map_cons, List.prod_cons]
            have h2 : 2 ≤ r ^ f r * (rs.map (fun x => x ^ f x)).prod := by
              have := Nat.mul_le_mul hr2 hrs_pos; omega
            have h3 : w * 2 ≤ w * (r ^ f r * (rs.map (fun x => x ^ f x)).prod) :=
              Nat.mul_le_mul_left w h2
            omega
        have hw_def : s < 2 * w := by
          have hd := hprim w hw_pdiv
          unfold Nat.Deficient at hd
          rw [hs_eq, sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
          omega
        simp only [show ¬ (s ≥ 2 * w) by omega, ↓reduceIte] at hchk
        have hps_ge : need'' + 2 ≤ (p :: rest).length := by
          by_contra hlt
          simp only [show (p :: rest).length < need'' + 2 by omega, ↓reduceIte] at hchk
          exact Bool.noConfusion hchk
        simp only [show ¬ ((p :: rest).length < need'' + 2) by omega, ↓reduceIte, listProdDen_eq] at hchk
        have hf2 : List.Forall₂ (· ≤ ·) ((p :: rest).take (need'' + 2)) rem := by
          rw [← hrem_len]
          exact forall2_take_of_suffixCompleteForb hsuf hrem_pw
            (fun r hr => by obtain ⟨h1, h2, h3, h4, _⟩ := hrem_pr r hr; exact ⟨h1, h2, h3, h4⟩)
            (by omega)
        have hple := prod_le_of_forall2 hf2
        have hpow_le : rem.prod ≤ (rem.map (fun r => r ^ f r)).prod :=
          list_prod_le_pow_prod (fun r hr => ⟨(hrem_pr r hr).1.pos, (hrem_pr r hr).2.2.2.2⟩)
        have hnot_lim : ¬ (w * ((p :: rest).take (need'' + 2)).prod ≥ LIMIT) := by
          have : w * ((p :: rest).take (need'' + 2)).prod ≤ w * (rem.map (fun r => r ^ f r)).prod :=
            Nat.mul_le_mul_left w (hple.trans hpow_le)
          omega
        simp only [hnot_lim, ↓reduceIte] at hchk
        have hbs2 : ∀ b ∈ (p :: rest).take (need'' + 2), 2 ≤ b := by
          intro b hb
          have hmem := List.mem_of_mem_take hb
          have := (hsuf.2.2.1 b hmem).1
          have := hsuf.1
          omega
        have hcross := cross_le_of_forall2 hf2 hbs2
        have hab_sp := abundancy_bound_split (by omega) hrem_pw
          (fun r hr => ⟨(hrem_pr r hr).1, (hrem_pr r hr).2.2.2.2⟩)
          hrem_nd hn_eq (by omega)
        rw [← hs_eq] at hab_sp
        have hnot_ab : ¬ (s * ((p :: rest).take (need'' + 2)).prod ≤
            2 * w * (((p :: rest).take (need'' + 2)).map (· - 1)).prod) := by
          intro hab_le
          have hbs_pred_pos : 0 < (((p :: rest).take (need'' + 2)).map (· - 1)).prod := by
            apply list_prod_pos
            intro x hx
            obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
            have := hbs2 b hb; omega
          have h1 : 2 * w * (rem.map (· - 1)).prod * (((p :: rest).take (need'' + 2)).map (· - 1)).prod <
              s * rem.prod * (((p :: rest).take (need'' + 2)).map (· - 1)).prod :=
            Nat.mul_lt_mul_of_pos_right hab_sp hbs_pred_pos
          have h2 : s * (rem.prod * (((p :: rest).take (need'' + 2)).map (· - 1)).prod) ≤
              s * (((p :: rest).take (need'' + 2)).prod * (rem.map (· - 1)).prod) :=
            Nat.mul_le_mul_left s hcross
          have h3 : s * ((p :: rest).take (need'' + 2)).prod * (rem.map (· - 1)).prod ≤
              2 * w * (((p :: rest).take (need'' + 2)).map (· - 1)).prod * (rem.map (· - 1)).prod :=
            Nat.mul_le_mul_right _ hab_le
          nlinarith
        simp only [hnot_ab, ↓reduceIte, Bool.and_eq_true] at hchk
        cases hrem_eq : rem with
        | nil => simp [hrem_eq] at hrem_len
        | cons r rs =>
          rw [hrem_eq] at hrem_len hrem_pw hrem_pr hrem_nd hn_eq
          obtain ⟨hr, hro, hrnf, hrlo, hrf⟩ := hrem_pr r (by simp)
          have hp_le_r : p ≤ r := by
            by_cases h359 : r ≤ 359
            · have hmem := hsuf.2.2.2 r hr hro hrnf hrlo h359
              rcases List.mem_cons.mp hmem with rfl | hrest
              · exact le_rfl
              · exact ((List.pairwise_cons.mp hsuf.2.1).1 r hrest).le
            · have := (hsuf.2.2.1 p (by simp)).2.1; omega
          by_cases hpr_eq : p = r
          · subst hpr_eq
            have hpick := hchk.1
            have hcop_w : Nat.Coprime w (p ^ f p * (rs.map (fun x => x ^ f x)).prod) := by
              have h := coprime_map_pow_prod (f := f) (fun x hx => (hrem_pr x hx).1) hrem_nd
              simpa only [List.map_cons, List.prod_cons] using h
            have hcop_p_rs : Nat.Coprime (p ^ f p) (rs.map (fun x => x ^ f x)).prod := by
              apply coprime_map_pow_prod (fun x hx => (hrem_pr x (by simp [hx])).1)
              intro x hx hdvd
              have hxp := (hrem_pr x (by simp [hx])).1
              have heq := (Nat.prime_dvd_prime_iff_eq hxp hr).mp (hxp.dvd_of_dvd_pow hdvd)
              have := (List.pairwise_cons.mp hrem_pw).1 x hx
              omega
            have hcop_wp : Nat.Coprime w (p ^ f p) :=
              ((hr.coprime_iff_not_dvd.mpr (hrem_nd p (by simp))).symm).pow_right _
            have hsn : sigma 1 n = s * sigma 1 (p ^ f p) * sigma 1 (rs.map (fun x => x ^ f x)).prod := by
              rw [hn_eq, List.map_cons, List.prod_cons,
                isMultiplicative_sigma.map_mul_of_coprime hcop_w,
                isMultiplicative_sigma.map_mul_of_coprime hcop_p_rs, hs_eq, mul_assoc]
            have hnot_sp : ¬ (E % p ≠ 0 ∧ s % p = 0) := by
              rintro ⟨hEp, hsp⟩
              have hpn : p ∣ n := by
                rw [hn_eq, List.map_cons, List.prod_cons]
                exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _) _
              have hps : p ∣ sigma 1 n := by
                rw [hsn]
                exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hsp) _) _
              exact hEp (Nat.mod_eq_zero_of_dvd (dvd_excess_of_dvd_n_and_sigma hE hpn hps))
            have hcond_sp : (decide (E % p ≠ 0) && (s % p == 0)) = false := by
              simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
              by_cases hEp : E % p = 0
              · exact Or.inl (not_not.mpr hEp)
              · exact Or.inr (fun hsp => hnot_sp ⟨hEp, hsp⟩)
            rw [if_neg (by simpa using hcond_sp)] at hpick
            have hrs_len : rs.length = need'' + 1 := by simp at hrem_len; omega
            have hrs_pw := (List.pairwise_cons.mp hrem_pw).2
            have hrs_pr : ∀ x ∈ rs, x.Prime ∧ Odd x ∧ x ∉ forb ∧ p + 1 ≤ x ∧ 1 ≤ f x := by
              intro x hx
              obtain ⟨h1, h2, h3, _, h5⟩ := hrem_pr x (by simp [hx])
              have := (List.pairwise_cons.mp hrem_pw).1 x hx
              exact ⟨h1, h2, h3, by omega, h5⟩
            have hf2_rs : List.Forall₂ (· ≤ ·) (rest.take (need'' + 1)) rs := by
              rw [← hrs_len]
              exact forall2_take_of_suffixCompleteForb (suffixCompleteForb_cons hsuf) hrs_pw
                (fun x hx => by obtain ⟨h1, h2, h3, h4, _⟩ := hrs_pr x hx; exact ⟨h1, h2, h3, h4⟩)
                (by simp at hps_ge; omega)
            have hremMin_le : (rest.take (need'' + 1)).prod ≤ (rs.map (fun x => x ^ f x)).prod :=
              (prod_le_of_forall2 hf2_rs).trans
                (list_prod_le_pow_prod (fun x hx => ⟨(hrs_pr x hx).1.pos, (hrs_pr x hx).2.2.2.2⟩))
            have hlt_exp : w * p ^ f p * (rest.take (need'' + 1)).prod < LIMIT := by
              have : w * p ^ f p * (rest.take (need'' + 1)).prod ≤
                  w * p ^ f p * (rs.map (fun x => x ^ f x)).prod :=
                Nat.mul_le_mul_left _ hremMin_le
              rw [List.map_cons, List.prod_cons, ← mul_assoc] at hn_eq
              omega
            have hw_dvd_n : w ∣ n := by rw [hn_eq]; exact dvd_mul_right _ _
            have hs_dvd_sig : s ∣ sigma 1 n := by
              rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
            have hse_dvd_sig : sigma 1 (p ^ f p) ∣ sigma 1 n := by
              rw [hsn]; exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _
            have hsse_dvd_sig : s * sigma 1 (p ^ f p) ∣ sigma 1 n := by
              rw [hsn]; exact dvd_mul_right _ _
            have hpick' : dfsSmallEExp v5E useV5 w s v5 p (rest.take (need'' + 1)).prod chosen
                (fun w' s' nv5 => dfsSmallE E v5E useV5 rest (need'' + 1) w' s' nv5
                  (if E % p != 0 then p :: chosen else chosen))
                (p ^ 1) (sigma 1 (p ^ 1)) 15 = true := by
              rw [sigma_one_prime_pow_one hr, pow_one]
              exact hpick
            have hcont := dfsSmallEExp_sound hr hE h25n hv5E huseV5 hv5_dvd hchosen
              hw_dvd_n hs_dvd_sig hpick' hrf hlt_exp hse_dvd_sig hsse_dvd_sig
            have hnd_wp : ∀ x ∈ rs, ¬ x ∣ w * p ^ f p := by
              intro x hx hdvd
              have hxp := (hrs_pr x hx).1
              rcases hxp.dvd_mul.mp hdvd with h1 | h2
              · exact hrem_nd x (by simp [hx]) h1
              · have heq := (Nat.prime_dvd_prime_iff_eq hxp hr).mp (hxp.dvd_of_dvd_pow h2)
                have := (List.pairwise_cons.mp hrem_pw).1 x hx
                omega
            have hs_wp : s * sigma 1 (p ^ f p) = sigma 1 (w * p ^ f p) := by
              rw [isMultiplicative_sigma.map_mul_of_coprime hcop_wp, hs_eq]
            have hchosen' : ∀ q ∈ (if E % p != 0 then p :: chosen else chosen),
                q ∣ w * p ^ f p ∧ E % q ≠ 0 := by
              intro q hq
              split_ifs at hq with hEp
              · rcases List.mem_cons.mp hq with rfl | hq'
                · simp only [bne_iff_ne, ne_eq] at hEp
                  exact ⟨dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) w, hEp⟩
                · obtain ⟨hqw, hqE⟩ := hchosen q hq'
                  exact ⟨dvd_mul_of_dvd_left hqw _, hqE⟩
              · obtain ⟨hqw, hqE⟩ := hchosen q hq
                exact ⟨dvd_mul_of_dvd_left hqw _, hqE⟩
            exact ih hcont (suffixCompleteForb_cons hsuf) hrs_len hrs_pw hrs_pr hnd_wp
              (by rw [hn_eq, List.map_cons, List.prod_cons, mul_assoc]) hs_wp
              (Nat.mul_pos hw_pos (pow_pos hr.pos _))
              (by rw [pow_add]; exact mul_dvd_mul hv5_dvd (pow_five_count5_dvd _))
              hchosen'
          · have hp_lt_r : p < r := by omega
            exact ih hchk.2 (suffixCompleteForb_cons hsuf) hrem_len hrem_pw
              (fun x hx => by
                obtain ⟨h1, h2, h3, _, h5⟩ := hrem_pr x hx
                rcases List.mem_cons.mp hx with rfl | hx'
                · exact ⟨h1, h2, h3, by omega, h5⟩
                · have := (List.pairwise_cons.mp hrem_pw).1 x hx'
                  exact ⟨h1, h2, h3, by omega, h5⟩)
              hrem_nd hn_eq hs_eq hw_pos hv5_dvd hchosen

lemma checkSmallE_sound {n E : ℕ} {forb : List ℕ} {tail : List ℕ}
    (hchk : checkSmallE E forb = true)
    (hE : sigma 1 n = 2 * n + E) (hE_pos : 0 < E)
    (hk : n.factorization 5 = 2)
    (hprim : ∀ d ∈ n.properDivisors, d.Deficient) (hn_lt : n < LIMIT)
    (htail_len : tail.length = 12) (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r ∧ 1 ≤ n.factorization r)
    (htail_nf : ∀ r ∈ tail, r ∉ forb)
    (hn_eq : n = 25 * (tail.map (fun r => r ^ n.factorization r)).prod) :
    False := by
  have h25n : 25 ∣ n := by rw [hn_eq]; exact dvd_mul_right 25 _
  have hnd25 : ∀ r ∈ tail, ¬ r ∣ 25 := by
    intro r hr hdvd
    have hrp := (htail_pr r hr).1
    have h7 := (htail_pr r hr).2.2.1
    have h52 : r ∣ 5 ^ 2 := by simpa using hdvd
    have : r ∣ 5 := hrp.dvd_of_dvd_pow h52
    have : r ≤ 5 := Nat.le_of_dvd (by omega) this
    omega
  have hsig25 : (31 : ℕ) = sigma 1 25 := by decide
  exact dfsSmallE_sound hE hE_pos h25n rfl
    (by by_cases h : E % 25 = 0 <;> simp [h]) hprim hn_lt hchk
    (suffixCompleteForb_filter forb) htail_len htail_pw
    (fun r hr => by
      obtain ⟨h1, h2, h3, h4⟩ := htail_pr r hr
      exact ⟨h1, h2, htail_nf r hr, h3, h4⟩)
    hnd25 hn_eq hsig25 (by omega) (by simp) (by simp)

/- Section 5: Structural bounds and main_proof -/

lemma list_prod_filter_split (l : List ℕ) (P : ℕ → Bool) :
    l.prod = (l.filter P).prod * (l.filter (fun x => !P x)).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : P a <;> simp [List.filter_cons, h, ih] <;> ring

lemma list_map_prod_filter_split (l : List ℕ) (P : ℕ → Bool) (g : ℕ → ℕ) :
    (l.map g).prod = ((l.filter P).map g).prod * ((l.filter (fun x => !P x)).map g).prod := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : P a <;> simp [List.filter_cons, h, ih] <;> ring

lemma list_length_filter_split (l : List ℕ) (P : ℕ → Bool) :
    l.length = (l.filter P).length + (l.filter (fun x => !P x)).length := by
  induction l with
  | nil => simp
  | cons a as ih =>
    cases h : P a <;> simp [List.filter_cons, h] <;> omega

lemma suffixComplete_drop :
    ∀ {lo : ℕ} {ps : List ℕ} (j : ℕ),
      SuffixCompleteForb [] lo ps →
      ∀ (hj : j < ps.length), SuffixCompleteForb [] (ps[j]'hj) (ps.drop j)
  | lo, [], j, _, hj => by simp at hj
  | lo, h :: rest, 0, hs, _ => by
    simp only [List.getElem_cons_zero, List.drop_zero]
    obtain ⟨hlo7, hpw, hbounds, hcomp⟩ := hs
    have hh := (hbounds h (by simp)).1
    refine ⟨by omega, hpw, ?_, ?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ⟨le_rfl, (hbounds x (by simp)).2⟩
      · have := (List.pairwise_cons.mp hpw).1 x hx'
        exact ⟨by omega, (hbounds x (by simp [hx'])).2⟩
    · intro q hqp hqo hnf hlo' hhi
      exact hcomp q hqp hqo hnf (by omega) hhi
  | lo, h :: rest, j + 1, hs, hj => by
    simp only [List.getElem_cons_succ, List.drop_succ_cons]
    exact suffixComplete_drop j (suffixCompleteForb_cons hs) (by simp at hj; omega)

lemma forall2_of_getElem {a b : List ℕ} (hlen : a.length = b.length)
    (h : ∀ (i : ℕ) (hi : i < a.length), a[i]'hi ≤ b[i]'(hlen ▸ hi)) :
    List.Forall₂ (· ≤ ·) a b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      refine .cons (h 0 (by simp)) (ih (by simp at hlen; omega) ?_)
      intro i hi
      exact h (i + 1) (by simp; omega)

lemma pairwise_lt_getElem_le {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i ≤ j) :
    l[i]'hi ≤ l[j]'hj := by
  rcases eq_or_lt_of_le hij with rfl | hlt
  · exact le_rfl
  · exact (List.pairwise_iff_getElem.mp hpw i j hi hj hlt).le

lemma forall2_le_trans : ∀ {a b c : List ℕ},
    List.Forall₂ (· ≤ ·) a b → List.Forall₂ (· ≤ ·) b c → List.Forall₂ (· ≤ ·) a c
  | [], [], [], .nil, .nil => .nil
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => .cons (h1.trans h2) (forall2_le_trans t1 t2)

lemma forall2_le_append : ∀ {a1 b1 a2 b2 : List ℕ},
    List.Forall₂ (· ≤ ·) a1 b1 → List.Forall₂ (· ≤ ·) a2 b2 →
    List.Forall₂ (· ≤ ·) (a1 ++ a2) (b1 ++ b2)
  | [], [], _, _, .nil, h2 => h2
  | _ :: _, _ :: _, _, _, .cons h1 t1, h2 => .cons h1 (forall2_le_append t1 h2)

lemma split_tail_bounds {tail : List ℕ} {j m : ℕ}
    (htail_len : tail.length = 12) (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r)
    (hj : j < smallPrimes.length)
    (hmj : m ≤ j) (hm12 : m ≤ 12) (hbound : j + 12 ≤ smallPrimes.length)
    (hfilt_le : (tail.filter (fun p => decide (p < smallPrimes[j]'hj))).length ≤ m) :
    let bs := smallPrimes.take m ++ (smallPrimes.drop j).take (12 - m)
    bs.prod ≤ tail.prod ∧
    tail.prod * (bs.map (· - 1)).prod ≤ bs.prod * (tail.map (· - 1)).prod := by
  intro bs
  set Q := smallPrimes[j]'hj
  set ltQ := tail.filter (fun p => decide (p < Q))
  set geQ := tail.filter (fun p => !decide (p < Q))
  set m0 := ltQ.length
  have hlen_sum : m0 + geQ.length = 12 := by
    have hsp := list_length_filter_split tail (fun p => decide (p < Q))
    change tail.length = m0 + geQ.length at hsp
    omega
  have hgeQ_len : geQ.length = 12 - m0 := by omega
  have hltQ_pw : ltQ.Pairwise (· < ·) := htail_pw.filter _
  have hgeQ_pw : geQ.Pairwise (· < ·) := htail_pw.filter _
  have hf_lt : List.Forall₂ (· ≤ ·) (smallPrimes.take m0) ltQ :=
    forall2_take_of_suffixCompleteForb suffixCompleteForb_smallPrimes hltQ_pw
      (fun r hr => by
        have h1 := htail_pr r (List.mem_of_mem_filter hr)
        exact ⟨h1.1, h1.2.1, by simp, h1.2.2⟩)
      (by omega)
  have hsuf_drop := suffixComplete_drop j suffixCompleteForb_smallPrimes hj
  have hf_ge : List.Forall₂ (· ≤ ·) ((smallPrimes.drop j).take (12 - m0)) geQ := by
    rw [← hgeQ_len]
    exact forall2_take_of_suffixCompleteForb hsuf_drop hgeQ_pw
      (fun r hr => by
        rw [List.mem_filter] at hr
        have h1 := htail_pr r hr.1
        have hQle : Q ≤ r := by
          have := hr.2
          simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
          omega
        exact ⟨h1.1, h1.2.1, by simp, hQle⟩)
      (by simp; omega)
  set bs0 := smallPrimes.take m0 ++ (smallPrimes.drop j).take (12 - m0)
  have hf_bs0 : List.Forall₂ (· ≤ ·) bs0 (ltQ ++ geQ) := forall2_le_append hf_lt hf_ge
  have hpw_sp : smallPrimes.Pairwise (· < ·) := strictlyInc_pairwise smallPrimes_props.1
  have hbs_len : bs.length = 12 := by
    simp [bs, List.length_append, List.length_take, List.length_drop]; omega
  have hbs0_len : bs0.length = 12 := by
    simp [bs0, List.length_append, List.length_take, List.length_drop]; omega
  have hf_bs : List.Forall₂ (· ≤ ·) bs bs0 := by
    apply forall2_of_getElem (by omega)
    intro i hi
    have hi12 : i < 12 := by omega
    have hsp_get_bs : bs[i]'hi =
        if h : i < m then smallPrimes[i]'(by omega)
        else smallPrimes[j + (i - m)]'(by omega) := by
      by_cases h : i < m
      · simp only [h, ↓reduceDIte, bs]
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · simp only [h, ↓reduceDIte, bs]
        rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    have hsp_get_bs0 : bs0[i]'(by omega) =
        if h : i < m0 then smallPrimes[i]'(by omega)
        else smallPrimes[j + (i - m0)]'(by omega) := by
      by_cases h : i < m0
      · simp only [h, ↓reduceDIte, bs0]
        rw [List.getElem_append_left (by simp; omega), List.getElem_take]
      · simp only [h, ↓reduceDIte, bs0]
        rw [List.getElem_append_right (by simp; omega), List.getElem_take, List.getElem_drop]
        congr 1; simp; omega
    rw [hsp_get_bs, hsp_get_bs0]
    split_ifs with h1 h2 h3
    · exact le_rfl
    · exact pairwise_lt_getElem_le hpw_sp (by omega) (by omega) (by omega)
    · omega
    · exact pairwise_lt_getElem_le hpw_sp (by omega) (by omega) (by omega)
  have hf_all : List.Forall₂ (· ≤ ·) bs (ltQ ++ geQ) := forall2_le_trans hf_bs hf_bs0
  have hbs2 : ∀ b ∈ bs, 2 ≤ b := by
    intro b hb
    have hmem : b ∈ smallPrimes := by
      rcases List.mem_append.mp hb with h1 | h2
      · exact List.mem_of_mem_take h1
      · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
    have h := List.all_eq_true.mp smallPrimes_props.2.1 b hmem
    simp only [decide_eq_true_eq] at h
    omega
  have hprod := prod_le_of_forall2 hf_all
  have hcross := cross_le_of_forall2 hf_all hbs2
  have htail_prod : (ltQ ++ geQ).prod = tail.prod := by
    rw [List.prod_append, ← list_prod_filter_split]
  have htail_pred : ((ltQ ++ geQ).map (· - 1)).prod = (tail.map (· - 1)).prod := by
    rw [List.map_append, List.prod_append, ← list_map_prod_filter_split]
  rw [htail_prod] at hprod hcross
  rw [htail_pred] at hcross
  exact ⟨hprod, hcross⟩

lemma count_lt_of_getElem_ge {l : List ℕ} (hpw : l.Pairwise (· < ·))
    {k Q : ℕ} (hk : k < l.length) (hge : Q ≤ l[k]'hk) :
    (l.filter (fun p => decide (p < Q))).length ≤ k := by
  have hsub : l.filter (fun p => decide (p < Q)) ⊆ l.take k := by
    intro x hx
    rw [List.mem_filter] at hx
    have hx_lt : x < Q := of_decide_eq_true hx.2
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx.1
    have hik : i < k := by
      by_contra hge_i
      have hle := pairwise_lt_getElem_le hpw hk hi (by omega)
      omega
    exact List.mem_iff_getElem.mpr ⟨i, by simp; omega, by rw [List.getElem_take]⟩
  have hnd : (l.filter (fun p => decide (p < Q))).Nodup := (hpw.imp Nat.ne_of_lt).filter _
  have hcard := Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
  rw [List.toFinset_card_of_nodup hnd, List.toFinset_card_of_nodup ((hpw.imp Nat.ne_of_lt).take)] at hcard
  simp only [List.length_take] at hcard
  omega

lemma qk_lt_bound {n extra : ℕ} {tail exp1 hi : List ℕ} {k j : ℕ}
    (hn_lt : n < LIMIT) (hn_extra : n = 25 * tail.prod * extra)
    (hab : 50 * (tail.map (· - 1)).prod < 31 * tail.prod)
    (htail_len : tail.length = 12) (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r)
    (hexp1_def : exp1 = tail.filter (fun p => decide (n.factorization p = 1)))
    (hhi_def : hi = tail.filter (fun p => !decide (n.factorization p = 1)))
    (hhi_le3 : hi.length ≤ 3)
    (hhi_dvd_extra : hi.prod ≤ extra)
    (hk_len : k < exp1.length)
    (hj : j < smallPrimes.length)
    (hkj : k + 3 ≤ j) (hk12 : k + 3 ≤ 12) (hbound : j + 12 ≤ smallPrimes.length)
    (hcases : ∀ h ≤ 3,
      let bs := smallPrimes.take (k + h) ++ (smallPrimes.drop j).take (12 - (k + h))
      LIMIT ≤ 25 * bs.prod * (smallPrimes.take h).prod ∨
      31 * bs.prod ≤ 50 * (bs.map (· - 1)).prod) :
    exp1[k]'hk_len < smallPrimes[j]'hj := by
  by_contra hge
  push_neg at hge
  set Q := smallPrimes[j]'hj
  have hexp1_pw : exp1.Pairwise (· < ·) := hexp1_def ▸ htail_pw.filter _
  have hexp1_lt_le : (exp1.filter (fun p => decide (p < Q))).length ≤ k :=
    count_lt_of_getElem_ge hexp1_pw hk_len hge
  set hi_lt := hi.filter (fun p => decide (p < Q))
  set h := hi_lt.length
  have hh_le3 : h ≤ 3 := (List.length_filter_le _ _).trans hhi_le3
  have htail_lt_le : (tail.filter (fun p => decide (p < Q))).length ≤ k + h := by
    have hsplit := list_length_filter_split (tail.filter (fun p => decide (p < Q)))
      (fun p => decide (n.factorization p = 1))
    have h1 : (tail.filter (fun p => decide (p < Q))).filter (fun p => decide (n.factorization p = 1)) =
        exp1.filter (fun p => decide (p < Q)) := by
      rw [hexp1_def, List.filter_filter, List.filter_filter]
      congr 1; ext x; exact Bool.and_comm _ _
    have h2 : (tail.filter (fun p => decide (p < Q))).filter (fun p => !decide (n.factorization p = 1)) =
        hi_lt := by
      simp only [hi_lt, hhi_def, List.filter_filter]
      congr 1; ext x; exact Bool.and_comm _ _
    rw [h1, h2] at hsplit
    omega
  have hhi_lt_pw : hi_lt.Pairwise (· < ·) := (hhi_def ▸ htail_pw.filter _).filter _
  have hf_hi : List.Forall₂ (· ≤ ·) (smallPrimes.take h) hi_lt :=
    forall2_take_of_suffixCompleteForb suffixCompleteForb_smallPrimes hhi_lt_pw
      (fun r hr => by
        have h1 := htail_pr r (List.mem_of_mem_filter (hhi_def ▸ List.mem_of_mem_filter hr))
        exact ⟨h1.1, h1.2.1, by simp, h1.2.2⟩)
      (by have : 3 ≤ smallPrimes.length := by decide
          omega)
  have hhi_prod_ge : (smallPrimes.take h).prod ≤ extra := by
    have h1 := prod_le_of_forall2 hf_hi
    have h2 : hi_lt.prod ≤ hi.prod := by
      rw [list_prod_filter_split hi (fun p => decide (p < Q))]
      have hpos : 1 ≤ (hi.filter (fun p => !decide (p < Q))).prod := by
        have : 0 < (hi.filter (fun p => !decide (p < Q))).prod := by
          apply list_prod_pos
          intro r hr
          exact (htail_pr r (List.mem_of_mem_filter (hhi_def ▸ List.mem_of_mem_filter hr))).1.pos
        omega
      exact Nat.le_mul_of_pos_right _ hpos
    exact (h1.trans h2).trans hhi_dvd_extra
  obtain ⟨hprod_le, hcross_le⟩ := split_tail_bounds htail_len htail_pw htail_pr hj
    (by omega) (by omega) (by omega) htail_lt_le
  rcases hcases h hh_le3 with hlim | hab_le
  · have : 25 * (smallPrimes.take (k + h) ++ (smallPrimes.drop j).take (12 - (k + h))).prod *
        (smallPrimes.take h).prod ≤ 25 * tail.prod * extra :=
      Nat.mul_le_mul (Nat.mul_le_mul_left 25 hprod_le) hhi_prod_ge
    omega
  · set bs := smallPrimes.take (k + h) ++ (smallPrimes.drop j).take (12 - (k + h))
    have hbs_pred_pos : 0 < (bs.map (· - 1)).prod := by
      apply list_prod_pos
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hmem : b ∈ smallPrimes := by
        rcases List.mem_append.mp hb with h1 | h2
        · exact List.mem_of_mem_take h1
        · exact List.mem_of_mem_drop (List.mem_of_mem_take h2)
      have h := List.all_eq_true.mp smallPrimes_props.2.1 b hmem
      simp only [decide_eq_true_eq] at h
      omega
    have h1 : 50 * (tail.map (· - 1)).prod * (bs.map (· - 1)).prod <
        31 * tail.prod * (bs.map (· - 1)).prod :=
      Nat.mul_lt_mul_of_pos_right hab hbs_pred_pos
    have h2 : 31 * (tail.prod * (bs.map (· - 1)).prod) ≤
        31 * (bs.prod * (tail.map (· - 1)).prod) :=
      Nat.mul_le_mul_left 31 hcross_le
    have h3 : 31 * bs.prod * (tail.map (· - 1)).prod ≤
        50 * (bs.map (· - 1)).prod * (tail.map (· - 1)).prod :=
      Nat.mul_le_mul_right _ hab_le
    nlinarith

theorem q1_cases_ok :
    (List.range 4).all (fun h =>
      let bs := smallPrimes.take (0 + h) ++ (smallPrimes.drop 5).take (12 - (0 + h))
      decide (LIMIT ≤ 25 * bs.prod * (smallPrimes.take h).prod ∨
        31 * bs.prod ≤ 50 * (bs.map (· - 1)).prod)) = true := by decide

theorem q2_cases_ok :
    (List.range 4).all (fun h =>
      let bs := smallPrimes.take (1 + h) ++ (smallPrimes.drop 7).take (12 - (1 + h))
      decide (LIMIT ≤ 25 * bs.prod * (smallPrimes.take h).prod ∨
        31 * bs.prod ≤ 50 * (bs.map (· - 1)).prod)) = true := by decide

theorem q3_cases_ok :
    (List.range 4).all (fun h =>
      let bs := smallPrimes.take (2 + h) ++ (smallPrimes.drop 10).take (12 - (2 + h))
      decide (LIMIT ≤ 25 * bs.prod * (smallPrimes.take h).prod ∨
        31 * bs.prod ≤ 50 * (bs.map (· - 1)).prod)) = true := by decide

theorem q4_cases_ok :
    (List.range 4).all (fun h =>
      let bs := smallPrimes.take (3 + h) ++ (smallPrimes.drop 12).take (12 - (3 + h))
      decide (LIMIT ≤ 25 * bs.prod * (smallPrimes.take h).prod ∨
        31 * bs.prod ≤ 50 * (bs.map (· - 1)).prod)) = true := by decide

theorem tail6_bound_ok :
    LIMIT ≤ 25 * (smallPrimes.take 6 ++ (smallPrimes.drop 27).take 6).prod := by decide

lemma prod_map_pow_eq_prod_mul_extra {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ r ∈ l, 1 ≤ f r) →
      (l.map (fun r => r ^ f r)).prod = l.prod * (l.map (fun r => r ^ (f r - 1))).prod
  | [], _ => by simp
  | a :: as, h => by
    have ha := h a (by simp)
    have ih := prod_map_pow_eq_prod_mul_extra (l := as) (fun r hr => h r (by simp [hr]))
    simp only [List.map_cons, List.prod_cons]
    have hpow : a ^ f a = a * a ^ (f a - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel ha]
    rw [hpow, ih]; ring

lemma hi_prod_le_extra' {f : ℕ → ℕ} :
    ∀ {l : List ℕ}, (∀ r ∈ l, 1 ≤ r ∧ 1 ≤ f r) →
      (l.filter (fun p => !decide (f p = 1))).prod ≤ (l.map (fun r => r ^ (f r - 1))).prod
  | [], _ => by simp
  | a :: as, h => by
    have ⟨ha1, haf⟩ := h a (by simp)
    have ih := hi_prod_le_extra' (l := as) (fun r hr => h r (by simp [hr]))
    by_cases hf : f a = 1
    · simp only [List.filter_cons, hf, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.map_cons, List.prod_cons, Nat.sub_self, pow_zero, one_mul]
      exact ih
    · simp only [List.filter_cons, hf, decide_false, Bool.not_false, ↓reduceIte,
        List.map_cons, List.prod_cons]
      have hfa2 : 1 ≤ f a - 1 := by omega
      exact Nat.mul_le_mul (Nat.le_self_pow (by omega) a) ih

lemma prime_le_of_lt {q a b : ℕ} (hq : q.Prime) (hlt : q < b)
    (hno : ∀ x ∈ List.range b, a < x → ¬ x.Prime) : q ≤ a := by
  by_contra hgt
  exact hno q (List.mem_range.mpr hlt) (by omega) hq

lemma four_dvd_sigma_of_two_exp1 {n : ℕ} {tail exp1 : List ℕ}
    (hn_eq : n = 25 * (tail.map (fun r => r ^ n.factorization r)).prod)
    (htail_pw : tail.Pairwise (· < ·))
    (htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r ∧ 1 ≤ n.factorization r)
    (hexp1_def : exp1 = tail.filter (fun p => decide (n.factorization p = 1)))
    (h2 : 2 ≤ exp1.length) :
    4 ∣ sigma 1 n := by
  have hcop25 : Nat.Coprime 25 (tail.map (fun r => r ^ n.factorization r)).prod := by
    apply coprime_map_pow_prod (fun r hr => (htail_pr r hr).1)
    intro r hr hdvd
    have hrp := (htail_pr r hr).1
    have h7 := (htail_pr r hr).2.2.1
    have h52 : r ∣ 5 ^ 2 := by simpa using hdvd
    have : r ∣ 5 := hrp.dvd_of_dvd_pow h52
    have : r ≤ 5 := Nat.le_of_dvd (by omega) this
    omega
  have hnd : tail.Nodup := htail_pw.imp Nat.ne_of_lt
  have hsn : sigma 1 n = 31 * (tail.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
    conv_lhs => rw [hn_eq]
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop25, show sigma 1 25 = 31 by decide]
    congr 1
    rw [prod_map_eq_finset_prod_of_nodup hnd, prod_map_eq_finset_prod_of_nodup hnd]
    apply sigma_prod_coprime
    intro a ha b hb hab
    have hap := (htail_pr a (List.mem_toFinset.mp ha)).1
    have hbp := (htail_pr b (List.mem_toFinset.mp hb)).1
    exact ((Nat.coprime_primes hap hbp).mpr hab).pow _ _
  have hsplit := list_map_prod_filter_split tail (fun p => decide (n.factorization p = 1))
    (fun r => sigma 1 (r ^ n.factorization r))
  rw [← hexp1_def] at hsplit
  rw [hsn, hsplit]
  apply dvd_mul_of_dvd_right
  apply dvd_mul_of_dvd_left
  cases hexp : exp1 with
  | nil => simp [hexp] at h2
  | cons q1 rest =>
    cases hrest : rest with
    | nil => simp [hexp, hrest] at h2
    | cons q2 rs =>
      simp only [List.map_cons, List.prod_cons]
      have hq1_mem : q1 ∈ exp1 := by rw [hexp]; simp
      have hq2_mem : q2 ∈ exp1 := by rw [hexp, hrest]; simp
      rw [hexp1_def, List.mem_filter] at hq1_mem hq2_mem
      have hq1_f : n.factorization q1 = 1 := of_decide_eq_true hq1_mem.2
      have hq2_f : n.factorization q2 = 1 := of_decide_eq_true hq2_mem.2
      have hq1_info := htail_pr q1 hq1_mem.1
      have hq2_info := htail_pr q2 hq2_mem.1
      rw [hq1_f, hq2_f, sigma_one_prime_pow_one hq1_info.1, sigma_one_prime_pow_one hq2_info.1]
      obtain ⟨a, ha⟩ := hq1_info.2.1
      obtain ⟨b, hb⟩ := hq2_info.2.1
      have h2q1 : 2 ∣ q1 + 1 := ⟨a + 1, by omega⟩
      have h2q2 : 2 ∣ q2 + 1 := ⟨b + 1, by omega⟩
      have h4 : 4 ∣ (q1 + 1) * (q2 + 1) := by
        simpa [show (4 : ℕ) = 2 * 2 by norm_num] using mul_dvd_mul h2q1 h2q2
      rw [← mul_assoc]
      exact dvd_mul_of_dvd_left h4 _

lemma main_proof_large_E_finish
    {n : ℕ} (hn0 : n ≠ 0) (hk5 : n.factorization 5 = 2)
    (hab : n.Abundant) (hprim : ∀ d ∈ n.properDivisors, d.Deficient)
    (hn_lt : n < 10 ^ 21)
    {tail : List ℕ} (htail_len : tail.length = 12)
    (htail_pw : tail.Pairwise (· < ·)) (htail_nd : tail.Nodup)
    (htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r ∧ 1 ≤ n.factorization r)
    (hn_eq : n = 25 * (tail.map (fun r => r ^ n.factorization r)).prod)
    (h25prod : 25 * tail.prod ≤ n)
    (hp_le91723 : ∀ p ∈ tail, p ≤ 91723)
    (hE_ge : 630 ≤ sigma 1 n - 2 * n)
    {q1 q2 q3 q4 : ℕ}
    (hq1_mem : q1 ∈ tail) (hq2_mem : q2 ∈ tail) (hq3_mem : q3 ∈ tail) (hq4_mem : q4 ∈ tail)
    (hq1_f : n.factorization q1 = 1) (hq2_f : n.factorization q2 = 1)
    (hq3_f : n.factorization q3 = 1) (hq4_f : n.factorization q4 = 1)
    (h12 : q1 < q2) (h23 : q2 < q3) (h34 : q3 < q4)
    (hq1_le19 : q1 ≤ 19) (hq2_le29 : q2 ≤ 29) (hq3_le41 : q3 ≤ 41) (hq4_le47 : q4 ≤ 47) :
    n.Pseudoperfect := by
  have hq1_p := (htail_pr q1 hq1_mem).1
  have hq2_p := (htail_pr q2 hq2_mem).1
  have hq3_p := (htail_pr q3 hq3_mem).1
  have hq4_p := (htail_pr q4 hq4_mem).1
  set E := sigma 1 n - 2 * n
  have hE_eq : E = (∑ d ∈ n.divisors, d) - 2 * n := by
    simp only [E, sigma_one_apply]
  obtain ⟨prefLen, C, hchk_qb⟩ := baseQuad_exists hq1_p hq2_p hq3_p hq4_p
    (htail_pr q1 hq1_mem).2.2.1 h12 h23 h34 hq1_le19 hq2_le29 hq3_le41 hq4_le47
  obtain ⟨hC1, hC630, hS0_lo, hS0_6, D0, hD0_prop, hD0_sum, hD0_cov⟩ := checkQuadBase_sound hchk_qb
  set m0 := 25 * q1 * q2 * q3 * q4
  set S0 := 31 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) - m0
  change 324527 ≤ S0 at hS0_lo
  change 6 * (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) ≤ S0 at hS0_6
  change ∀ d ∈ D0, d ∣ m0 ∧ d < m0 at hD0_prop
  change ∑ d ∈ D0, d = S0 at hD0_sum
  change Covered D0 C (S0 - C) at hD0_cov
  set rem := tail.filter (fun p => p != q1 && p != q2 && p != q3 && p != q4)
  have hrem_pw : rem.Pairwise (· < ·) := htail_pw.filter _
  have hrem_nd : rem.Nodup := htail_nd.filter _
  have hrem_len : rem.length = 8 := by
    have hfin_rem : rem.toFinset = tail.toFinset \ {q1, q2, q3, q4} := by
      ext x
      simp only [rem, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hsub_q : ({q1, q2, q3, q4} : Finset ℕ) ⊆ tail.toFinset := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact List.mem_toFinset.mpr ‹_›
    have hcard_q : ({q1, q2, q3, q4} : Finset ℕ).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
    have hcard_rem : rem.toFinset.card = 8 := by
      have hsum := Finset.card_sdiff_add_card_eq_card hsub_q
      rw [← hfin_rem, hcard_q, List.toFinset_card_of_nodup htail_nd, htail_len] at hsum
      omega
    rw [List.toFinset_card_of_nodup hrem_nd] at hcard_rem
    exact hcard_rem
  have hrem_pr : ∀ r ∈ rem, r.Prime ∧ 1 ≤ n.factorization r := by
    intro r hr
    have h := htail_pr r (List.mem_of_mem_filter hr)
    exact ⟨h.1, h.2.2.2⟩
  have hrem_nd0 : ∀ r ∈ rem, ¬ r ∣ m0 := by
    intro r hr hdvd
    rw [List.mem_filter] at hr
    have hrp := (htail_pr r hr.1).1
    have hr7 := (htail_pr r hr.1).2.2.1
    have hne := hr.2
    simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hne
    obtain ⟨⟨⟨hn1, hn2⟩, hn3⟩, hn4⟩ := hne
    have hdiv_step : r ∣ 25 ∨ r ∣ q1 ∨ r ∣ q2 ∨ r ∣ q3 ∨ r ∣ q4 := by
      rcases hrp.dvd_mul.mp hdvd with h1 | h4
      · rcases hrp.dvd_mul.mp h1 with h2 | h3
        · rcases hrp.dvd_mul.mp h2 with h5 | h6
          · rcases hrp.dvd_mul.mp h5 with h7 | h8
            · exact Or.inl h7
            · exact Or.inr (Or.inl h8)
          · exact Or.inr (Or.inr (Or.inl h6))
        · exact Or.inr (Or.inr (Or.inr (Or.inl h3)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h4)))
    rcases hdiv_step with h | h | h | h | h
    · have h52 : r ∣ 5 ^ 2 := by simpa using h
      have : r ∣ 5 := hrp.dvd_of_dvd_pow h52
      have : r ≤ 5 := Nat.le_of_dvd (by omega) this
      omega
    · exact hn1 ((Nat.prime_dvd_prime_iff_eq hrp hq1_p).mp h)
    · exact hn2 ((Nat.prime_dvd_prime_iff_eq hrp hq2_p).mp h)
    · exact hn3 ((Nat.prime_dvd_prime_iff_eq hrp hq3_p).mp h)
    · exact hn4 ((Nat.prime_dvd_prime_iff_eq hrp hq4_p).mp h)
  have hfin_split : tail.toFinset = {q1, q2, q3, q4} ∪ rem.toFinset := by
    ext x
    simp only [rem, List.mem_toFinset, List.mem_filter, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton, Bool.and_eq_true, bne_iff_ne, ne_eq]
    constructor
    · intro hx
      by_cases h1 : x = q1
      · exact Or.inl (Or.inl h1)
      by_cases h2 : x = q2
      · exact Or.inl (Or.inr (Or.inl h2))
      by_cases h3 : x = q3
      · exact Or.inl (Or.inr (Or.inr (Or.inl h3)))
      by_cases h4 : x = q4
      · exact Or.inl (Or.inr (Or.inr (Or.inr h4)))
      exact Or.inr ⟨hx, ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩⟩
    · rintro ((rfl | rfl | rfl | rfl) | ⟨hx, _⟩)
      · exact hq1_mem
      · exact hq2_mem
      · exact hq3_mem
      · exact hq4_mem
      · exact hx
  have hdisj_q : Disjoint ({q1, q2, q3, q4} : Finset ℕ) rem.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx hxr
    simp only [rem, List.mem_toFinset, List.mem_filter, Bool.and_eq_true, bne_iff_ne, ne_eq] at hxr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> tauto
  match hrem_eq : rem with
  | r1 :: r2 :: r3 :: rem3 =>
    have hpw_r : (r1 :: r2 :: r3 :: rem3).Pairwise (· < ·) := hrem_pw
    obtain ⟨hr1_lt, hpw_r2⟩ := List.pairwise_cons.mp hpw_r
    obtain ⟨hr2_lt, hpw_r3⟩ := List.pairwise_cons.mp hpw_r2
    obtain ⟨hr3_lt, hpw_rem3⟩ := List.pairwise_cons.mp hpw_r3
    have hr3_lt127 : r3 < 127 := by
      by_contra hge
      have hge' : 127 ≤ r3 := by omega
      have hrem_ge_len : 6 ≤ (rem.filter (fun p => !decide (p < 127))).length := by
        have hsub : (r3 :: rem3) ⊆ rem.filter (fun p => !decide (p < 127)) := by
          intro x hx
          rw [List.mem_filter]
          refine ⟨by rw [hrem_eq]; simp [hx], ?_⟩
          simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact hge'
          · have := hr3_lt x hx'; omega
        have hnd3 : (r3 :: rem3).Nodup := hpw_r3.imp Nat.ne_of_lt
        have hrem_fnd : (rem.filter (fun p => !decide (p < 127))).Nodup := (htail_nd.filter _).filter _
        have hcard := Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
        rw [List.toFinset_card_of_nodup hnd3,
          List.toFinset_card_of_nodup hrem_fnd] at hcard
        simp only [List.length_cons] at hrem_len hcard
        omega
      have htail_ge_len : 6 ≤ (tail.filter (fun p => !decide (p < 127))).length := by
        have hsub : rem.filter (fun p => !decide (p < 127)) ⊆
            tail.filter (fun p => !decide (p < 127)) := by
          intro x hx
          rw [List.mem_filter] at hx ⊢
          exact ⟨List.mem_of_mem_filter hx.1, hx.2⟩
        have hrem_fnd : (rem.filter (fun p => !decide (p < 127))).Nodup := (htail_nd.filter _).filter _
        have hcard := Finset.card_le_card (fun x hx => List.mem_toFinset.mpr (hsub (List.mem_toFinset.mp hx)))
        rw [List.toFinset_card_of_nodup hrem_fnd,
          List.toFinset_card_of_nodup (htail_nd.filter _)] at hcard
        omega
      have htail_lt_le6 : (tail.filter (fun p => decide (p < 127))).length ≤ 6 := by
        have := list_length_filter_split tail (fun p => decide (p < 127))
        omega
      have hsp27 : smallPrimes[27]'(by decide) = 127 := by decide
      have hbd := (split_tail_bounds htail_len htail_pw
        (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
        (j := 27) (m := 6) (by decide) (by omega) (by omega) (by decide)
        (by simpa [hsp27] using htail_lt_le6)).1
      have hlim : 10 ^ 21 ≤ 25 * (smallPrimes.take 6 ++ (smallPrimes.drop 27).take 6).prod := tail6_bound_ok
      have : 25 * (smallPrimes.take 6 ++ (smallPrimes.drop 27).take 6).prod ≤ 25 * tail.prod :=
        Nat.mul_le_mul_left 25 hbd
      omega
    have hr1_lt_r2 : r1 < r2 := hr1_lt r2 (by simp)
    have hr2_lt_r3 : r2 < r3 := hr2_lt r3 (by simp)
    have hstep3 : ∀ r ∈ [r1, r2, r3], (r + 2) * C ≤ S0 + 1 := by
      intro r hr
      have hr_le : r ≤ 126 := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl <;> omega
      have hmul : (r + 2) * C ≤ 128 * 630 := Nat.mul_le_mul (by omega) hC630
      omega
    have hpw3 : ([r1, r2, r3] : List ℕ).Pairwise (· < ·) := by
      simp; omega
    have hpr3 : ∀ r ∈ [r1, r2, r3], r.Prime ∧ 1 ≤ n.factorization r := by
      intro r hr
      exact hrem_pr r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    have hnd3 : ∀ r ∈ [r1, r2, r3], ¬ r ∣ m0 := by
      intro r hr
      exact hrem_nd0 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl <;> simp)
    obtain ⟨D3, hD3_prop, hD3_sum, hD3_cov⟩ := covered_mul_list (f := n.factorization) hC1
      hpw3 hpr3 hnd3 hD0_prop hD0_sum hD0_cov hstep3
    set P3 := ([r1, r2, r3].map (fun r => r ^ n.factorization r)).prod
    set Sig3 := ([r1, r2, r3].map (fun r => sigma 1 (r ^ n.factorization r))).prod
    have hSig3_ge : 8 * 8 * 8 ≤ Sig3 := by
      simp only [Sig3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      have h1 : 8 ≤ sigma 1 (r1 ^ n.factorization r1) := by
        have := sigma_prime_pow_ge_succ (hpr3 r1 (by simp)).1 (hpr3 r1 (by simp)).2
        have := (htail_pr r1 (List.mem_of_mem_filter (show r1 ∈ rem by rw [hrem_eq]; simp))).2.2.1
        omega
      have h2 : 8 ≤ sigma 1 (r2 ^ n.factorization r2) := by
        have := sigma_prime_pow_ge_succ (hpr3 r2 (by simp)).1 (hpr3 r2 (by simp)).2
        have := (htail_pr r2 (List.mem_of_mem_filter (show r2 ∈ rem by rw [hrem_eq]; simp))).2.2.1
        omega
      have h3 : 8 ≤ sigma 1 (r3 ^ n.factorization r3) := by
        have := sigma_prime_pow_ge_succ (hpr3 r3 (by simp)).1 (hpr3 r3 (by simp)).2
        have := (htail_pr r3 (List.mem_of_mem_filter (show r3 ∈ rem by rw [hrem_eq]; simp))).2.2.1
        omega
      have h123 := Nat.mul_le_mul h1 (Nat.mul_le_mul h2 h3)
      simpa [mul_assoc] using h123
    have hstep_rem3 : ∀ r ∈ rem3, (r + 2) * C ≤ Sig3 * S0 + 1 := by
      intro r hr
      have hr_le : r ≤ 91723 := hp_le91723 r (List.mem_of_mem_filter (show r ∈ rem by rw [hrem_eq]; simp [hr]))
      have h1 : (r + 2) * C ≤ 91725 * 630 := Nat.mul_le_mul (by omega) hC630
      have h2 : 8 * 8 * 8 * 324527 ≤ Sig3 * S0 := Nat.mul_le_mul hSig3_ge hS0_lo
      omega
    have hnd_rem3 : ∀ r ∈ rem3, ¬ r ∣ m0 * P3 := by
      intro r hr hdvd
      have hrp := (hrem_pr r (by simp [hr])).1
      rcases hrp.dvd_mul.mp hdvd with h1 | h2
      · exact hrem_nd0 r (by simp [hr]) h1
      · have hmem3 := prime_dvd_map_pow_prod hrp (fun x hx => (hpr3 x hx).1) h2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem3
        rcases hmem3 with rfl | rfl | rfl
        · have := hr1_lt r (by simp [hr]); omega
        · have := hr2_lt r (by simp [hr]); omega
        · have := hr3_lt r hr; omega
    obtain ⟨Df, hDf_prop, hDf_sum, hDf_cov⟩ := covered_mul_list (f := n.factorization) hC1
      hpw_rem3 (fun r hr => hrem_pr r (by simp [hr]))
      hnd_rem3 hD3_prop hD3_sum hD3_cov hstep_rem3
    set u := ordCompl[5] n
    have hn_25u : n = 25 * u := by
      have h := (Nat.ordProj_mul_ordCompl_eq_self n 5).symm
      change n = 5 ^ n.factorization 5 * u at h
      rw [hk5] at h
      exact h
    have hu_eq : u = (tail.map (fun r => r ^ n.factorization r)).prod := by
      have : 25 * u = 25 * (tail.map (fun r => r ^ n.factorization r)).prod := by
        rw [← hn_25u]; exact hn_eq
      exact Nat.eq_of_mul_eq_mul_left (by omega) this
    have hm_final_eq : m0 * P3 * (rem3.map (fun r => r ^ n.factorization r)).prod = n := by
      have hP3_rem3 : P3 * (rem3.map (fun r => r ^ n.factorization r)).prod =
          (rem.map (fun r => r ^ n.factorization r)).prod := by
        rw [hrem_eq]; simp only [P3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
      rw [mul_assoc, hP3_rem3]
      have hu_split : (tail.map (fun r => r ^ n.factorization r)).prod =
          q1 * q2 * q3 * q4 * (rem.map (fun r => r ^ n.factorization r)).prod := by
        rw [prod_map_eq_finset_prod_of_nodup htail_nd, hfin_split,
          Finset.prod_union hdisj_q,
          Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega),
          Finset.prod_insert (by simp; omega),
          Finset.prod_singleton,
          hq1_f, hq2_f, hq3_f, hq4_f, pow_one, pow_one, pow_one, pow_one,
          hrem_eq, prod_map_eq_finset_prod_of_nodup hrem_nd]
        ring
      conv_rhs => rw [hn_eq]
      rw [hu_split]
      simp only [m0]; ring
    have hsig_u_eq : sigma 1 u = (q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1) *
        Sig3 * (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
      have hSig_rem : Sig3 * (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod =
          (rem.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
        rw [hrem_eq]; simp only [Sig3, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]; ring
      rw [mul_assoc, hSig_rem, hu_eq, prod_map_eq_finset_prod_of_nodup htail_nd]
      rw [sigma_prod_coprime (fun a ha b hb hab =>
        ((Nat.coprime_primes (htail_pr a (List.mem_toFinset.mp ha)).1
          (htail_pr b (List.mem_toFinset.mp hb)).1).mpr hab).pow _ _)]
      rw [hfin_split, Finset.prod_union hdisj_q,
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_insert (by simp; omega),
        Finset.prod_singleton,
        hq1_f, hq2_f, hq3_f, hq4_f,
        sigma_one_prime_pow_one hq1_p, sigma_one_prime_pow_one hq2_p,
        sigma_one_prime_pow_one hq3_p, sigma_one_prime_pow_one hq4_p,
        hrem_eq, prod_map_eq_finset_prod_of_nodup hrem_nd]
      ring
    have hS_final_ge : 6 * sigma 1 u ≤
        (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod * (Sig3 * S0) := by
      rw [hsig_u_eq]
      have h1 : 6 * ((q1 + 1) * (q2 + 1) * (q3 + 1) * (q4 + 1)) * Sig3 *
          (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod ≤
          S0 * Sig3 * (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod := by
        apply Nat.mul_le_mul_right
        apply Nat.mul_le_mul_right
        simpa [mul_assoc] using hS0_6
      simpa [mul_assoc, mul_comm, mul_left_comm] using h1
    have hE_lt_sigu : E < sigma 1 u := excess_lt_sigma_ordCompl5 hn0 hk5 hprim
    have hE_hi : E ≤ (rem3.map (fun r => sigma 1 (r ^ n.factorization r))).prod * (Sig3 * S0) - C := by
      omega
    obtain ⟨t, ht_sub, ht_sum⟩ := hDf_cov E (by omega) hE_hi
    refine pseudoperfect_of_excess_subset hab ?_ (by rw [ht_sum, hE_eq])
    intro d hd
    obtain ⟨hd1, hd2⟩ := hDf_prop d (ht_sub hd)
    rw [hm_final_eq] at hd1 hd2
    exact Nat.mem_properDivisors.mpr ⟨hd1, hd2⟩
  | [] | [_] | [_, _] => simp at hrem_len

theorem main_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1.H3 := by
  intro n hn_lt hodd hab hprim h3nd hcard hk5
  have hsig_gt : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp hab
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0; simp at hsig_gt
  have hn0 : n ≠ 0 := by omega
  have h5_mem : 5 ∈ n.primeFactors := by
    rw [Nat.mem_primeFactors]
    refine ⟨by decide, ?_, hn0⟩
    have h52 : 5 ^ 2 ∣ n := by rw [← hk5]; exact Nat.ordProj_dvd n 5
    exact (dvd_pow_self 5 (by omega)).trans h52
  set s := n.primeFactors.erase 5
  have hs_card : s.card = 12 := by
    rw [Finset.card_erase_of_mem h5_mem, hcard]
  set tail := s.sort (· ≤ ·)
  have htail_len : tail.length = 12 := by
    rw [Finset.length_sort, hs_card]
  have htail_nd : tail.Nodup := Finset.sort_nodup s (· ≤ ·)
  have htail_sorted : tail.Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have htail_pw : tail.Pairwise (· < ·) :=
    (htail_sorted.and htail_nd).imp (fun h => lt_of_le_of_ne h.1 h.2)
  have htail_set : tail.toFinset = s := by
    ext x; simp [tail]
  have htail_pr : ∀ r ∈ tail, r.Prime ∧ Odd r ∧ 7 ≤ r ∧ 1 ≤ n.factorization r := by
    intro r hr
    have hrm : r ∈ s := by rw [← htail_set]; exact List.mem_toFinset.mpr hr
    have hr5 : r ≠ 5 := (Finset.mem_erase.mp hrm).1
    have hrpf : r ∈ n.primeFactors := (Finset.mem_erase.mp hrm).2
    have hrp := Nat.prime_of_mem_primeFactors hrpf
    have hrdvd := Nat.dvd_of_mem_primeFactors hrpf
    have hrodd : Odd r := by
      rcases hrp.eq_two_or_odd with rfl | hmod
      · exfalso
        obtain ⟨k, hk⟩ := hodd
        obtain ⟨m, hm⟩ := hrdvd
        omega
      · exact Nat.odd_iff.mpr hmod
    have hr3 : r ≠ 3 := fun h => h3nd (h ▸ hrdvd)
    have hr2 : r ≠ 2 := fun h => by
      obtain ⟨k, hk⟩ := hrodd; omega
    have hr7 : 7 ≤ r := by
      have := hrp.two_le
      by_contra hlt
      interval_cases r <;> first | omega | (exfalso; revert hrp; decide)
    have hrf : 1 ≤ n.factorization r := by
      have : n.factorization r ≠ 0 := Finsupp.mem_support_iff.mp (Nat.support_factorization n ▸ hrpf)
      omega
    exact ⟨hrp, hrodd, hr7, hrf⟩
  have hn_eq : n = 25 * (tail.map (fun r => r ^ n.factorization r)).prod := by
    have hfac := Nat.prod_factorization_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization] at hfac
    rw [← Finset.mul_prod_erase _ _ h5_mem, hk5] at hfac
    change 25 * ∏ x ∈ s, x ^ n.factorization x = n at hfac
    rw [← htail_set, ← prod_map_eq_finset_prod_of_nodup htail_nd] at hfac
    exact hfac.symm
  have htail_ne : tail ≠ [] := by
    intro h; rw [h] at htail_len; simp at htail_len
  have hab_full : 50 * (tail.map (· - 1)).prod < 31 * tail.prod :=
    abundancy_bound_full hn0 hk5 hab htail_pw htail_ne htail_set
  set extra := (tail.map (fun r => r ^ (n.factorization r - 1))).prod
  have hn_extra : n = 25 * tail.prod * extra := by
    conv_lhs => rw [hn_eq]
    rw [prod_map_pow_eq_prod_mul_extra (fun r hr => (htail_pr r hr).2.2.2), mul_assoc]
  have hextra_pos : 1 ≤ extra := by
    have : 0 < extra := by
      apply list_prod_pos
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact pow_pos (htail_pr r hr).1.pos _
    omega
  have h25tail_le : 25 * tail.prod ≤ n := by
    rw [hn_extra]; exact Nat.le_mul_of_pos_right _ hextra_pos
  have h25tail_dvd : 25 * tail.prod ∣ n := by
    rw [hn_extra]; exact dvd_mul_right _ _
  have h25tail_lt : 25 * tail.prod < LIMIT := by
    change 25 * tail.prod < 10 ^ 21; omega
  have hf2_12 : List.Forall₂ (· ≤ ·) (smallPrimes.take 12) tail := by
    rw [← htail_len]
    exact forall2_take_of_suffixCompleteForb suffixCompleteForb_smallPrimes htail_pw
      (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, by simp, h3⟩)
      (by
        have hsp : smallPrimes.length = 69 := by decide
        omega)
  have htail_prod_ge : 20496326086283047 ≤ tail.prod := by
    have h1 := prod_le_of_forall2 hf2_12
    have h2 : (smallPrimes.take 12).prod = 20496326086283047 := by decide
    omega
  have hextra_le : extra ≤ 1951 := by
    have : 25 * 20496326086283047 * extra ≤ n := by
      rw [hn_extra]
      exact Nat.mul_le_mul_right extra (Nat.mul_le_mul_left 25 htail_prod_ge)
    have : LIMIT = 10 ^ 21 := rfl
    omega
  set exp1 := tail.filter (fun p => decide (n.factorization p = 1))
  set hi := tail.filter (fun p => !decide (n.factorization p = 1))
  have hhi_dvd_extra : hi.prod ≤ extra :=
    hi_prod_le_extra' (fun r hr => ⟨(htail_pr r hr).1.pos, (htail_pr r hr).2.2.2⟩)
  have hhi_le3 : hi.length ≤ 3 := by
    by_contra hgt
    have h4 : 4 ≤ hi.length := by omega
    have hhi_pw : hi.Pairwise (· < ·) := htail_pw.filter _
    have hf_hi : List.Forall₂ (· ≤ ·) (smallPrimes.take hi.length) hi :=
      forall2_take_of_suffixCompleteForb suffixCompleteForb_smallPrimes hhi_pw
        (fun r hr => by
          obtain ⟨h1, h2, h3, _⟩ := htail_pr r (List.mem_of_mem_filter hr)
          exact ⟨h1, h2, by simp, h3⟩)
        (by
          have : hi.length ≤ 12 := (List.length_filter_le _ _).trans (by omega)
          have : 12 ≤ smallPrimes.length := by decide
          omega)
    have hprod_hi := prod_le_of_forall2 hf_hi
    have h4_le : (smallPrimes.take 4).prod ≤ (smallPrimes.take hi.length).prod := by
      have htake : smallPrimes.take 4 ++ (smallPrimes.drop 4).take (hi.length - 4) =
          smallPrimes.take hi.length := by
        rw [← List.take_add, Nat.add_sub_cancel' h4]
      rw [← htake, List.prod_append]
      have hpos : 1 ≤ ((smallPrimes.drop 4).take (hi.length - 4)).prod := by
        have : 0 < ((smallPrimes.drop 4).take (hi.length - 4)).prod := by
          apply list_prod_pos
          intro x hx
          have hm := List.mem_of_mem_drop (List.mem_of_mem_take hx)
          have h := List.all_eq_true.mp smallPrimes_props.2.1 x hm
          simp only [decide_eq_true_eq] at h; omega
        omega
      exact Nat.le_mul_of_pos_right _ hpos
    have h17017 : (smallPrimes.take 4).prod = 17017 := by decide
    omega
  have hexp1_ge9 : 9 ≤ exp1.length := by
    have hsp := list_length_filter_split tail (fun p => decide (n.factorization p = 1))
    change tail.length = exp1.length + hi.length at hsp
    omega
  set E := sigma 1 n - 2 * n
  have hE_eq : E = ∑ d ∈ n.divisors, d - 2 * n := by simp only [E, sigma_one_apply]
  have hE_pos : 0 < E := by omega
  have hsig_eq : sigma 1 n = 2 * n + E := by omega
  have h4_sig : 4 ∣ sigma 1 n :=
    four_dvd_sigma_of_two_exp1 hn_eq htail_pw htail_pr rfl (show 2 ≤ exp1.length by omega)
  have hE_mod4 : E % 4 = 2 := by
    obtain ⟨a, ha⟩ := h4_sig
    obtain ⟨b, hb⟩ := hodd
    omega
  by_cases hE_small : E ≤ 630
  · have hres := dfs4_sound hab hE_eq hE_mod4 hE_small dfs4_ok suffixCompleteForb_smallPrimes
      htail_len (by simp) rfl rfl (by simpa using htail_pw)
      (by simpa using fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
      (fun r hr => (htail_pr r hr).2.2.1) (by simpa using h25tail_lt)
      (by simpa using hab_full) (by simpa using h25tail_dvd) (by simpa using h25tail_le)
    simp only [List.reverse_nil, List.nil_append] at hres
    rcases hres with hpp | (h2 | h10 | h22 | h34 | ⟨h14, h13⟩ | ⟨h50, h13, h17, h19⟩)
    · exact hpp
    · exfalso; rw [h2] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_2_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (by simp) hn_eq
    · exfalso; rw [h10] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_10_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (by simp) hn_eq
    · exfalso; rw [h22] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_22_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (by simp) hn_eq
    · exfalso; rw [h34] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_34_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (by simp) hn_eq
    · exfalso; rw [h14] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_14_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (fun r hr hmem => by simp only [List.mem_singleton] at hmem; exact h13 (hmem ▸ hr)) hn_eq
    · exfalso; rw [h50] at hsig_eq hE_pos
      exact checkSmallE_sound smallE_50_ok hsig_eq hE_pos hk5 hprim hn_lt htail_len htail_pw
        htail_pr (fun r hr hmem => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact h13 hr
          · exact h17 hr
          · exact h19 hr) hn_eq
  · have hE_ge630 : 630 ≤ E := by omega
    have hp_le91723 : ∀ p ∈ tail, p ≤ 91723 := by
      intro p hp
      set rest := tail.filter (fun x => x != p)
      have hrest_pw : rest.Pairwise (· < ·) := htail_pw.filter _
      have hsub_p : tail.filter (fun x => x == p) = [p] := by
        have hnd_f : (tail.filter (fun x => x == p)).Nodup := htail_nd.filter _
        have hmem_f : p ∈ tail.filter (fun x => x == p) := List.mem_filter.mpr ⟨hp, by simp⟩
        cases hf : tail.filter (fun x => x == p) with
        | nil => rw [hf] at hmem_f; simp at hmem_f
        | cons a as =>
          have ha_mem : a ∈ tail.filter (fun x => x == p) := by rw [hf]; simp
          have ha : a = p := by simpa using (List.mem_filter.mp ha_mem).2
          subst ha
          cases has : as with
          | nil => rfl
          | cons b bs =>
            have hb_mem : b ∈ tail.filter (fun x => x == a) := by rw [hf, has]; simp
            have hb : b = a := by simpa using (List.mem_filter.mp hb_mem).2
            rw [hf, has, hb] at hnd_f
            simp at hnd_f
      have hrest_eq : rest = tail.filter (fun x => !(x == p)) := by
        simp only [rest]; congr 1
      have hrest_len : rest.length = 11 := by
        have hsp := list_length_filter_split tail (fun x => x == p)
        rw [hsub_p] at hsp
        rw [hrest_eq]; simp at hsp; omega
      have hf11 : List.Forall₂ (· ≤ ·) (smallPrimes.take 11) rest := by
        rw [← hrest_len]
        exact forall2_take_of_suffixCompleteForb suffixCompleteForb_smallPrimes hrest_pw
          (fun r hr => by
            obtain ⟨h1, h2, h3, _⟩ := htail_pr r (List.mem_of_mem_filter hr)
            exact ⟨h1, h2, by simp, h3⟩)
          (by
            have hsp : smallPrimes.length = 69 := by decide
            omega)
      have hrest_ge : 436092044389001 ≤ rest.prod := by
        have h1 := prod_le_of_forall2 hf11
        have h2 : (smallPrimes.take 11).prod = 436092044389001 := by decide
        omega
      have hprod_split : tail.prod = p * rest.prod := by
        have hsp := list_prod_filter_split tail (fun x => x == p)
        rw [hsub_p, ← hrest_eq] at hsp
        simpa using hsp
      have : 25 * (p * 436092044389001) ≤ 25 * tail.prod := by
        rw [hprod_split]
        exact Nat.mul_le_mul_left 25 (Nat.mul_le_mul_left p hrest_ge)
      have : LIMIT = 10 ^ 21 := rfl
      omega
    have hq1_lt : exp1[0]'(by omega) < 23 := by
      have h := qk_lt_bound (k := 0) (j := 5) hn_lt hn_extra hab_full htail_len htail_pw
        (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
        rfl rfl hhi_le3 hhi_dvd_extra (show 0 < exp1.length by omega) (by decide) (by omega) (by omega)
        (by decide) (fun h hh => by
          have := List.all_eq_true.mp q1_cases_ok h (List.mem_range.mpr (by omega))
          simpa using this)
      simpa [smallPrimes] using h
    have hq2_lt : exp1[1]'(by omega) < 31 := by
      have h := qk_lt_bound (k := 1) (j := 7) hn_lt hn_extra hab_full htail_len htail_pw
        (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
        rfl rfl hhi_le3 hhi_dvd_extra (show 1 < exp1.length by omega) (by decide) (by omega) (by omega)
        (by decide) (fun h hh => by
          have := List.all_eq_true.mp q2_cases_ok h (List.mem_range.mpr (by omega))
          simpa using this)
      simpa [smallPrimes] using h
    have hq3_lt : exp1[2]'(by omega) < 43 := by
      have h := qk_lt_bound (k := 2) (j := 10) hn_lt hn_extra hab_full htail_len htail_pw
        (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
        rfl rfl hhi_le3 hhi_dvd_extra (show 2 < exp1.length by omega) (by decide) (by omega) (by omega)
        (by decide) (fun h hh => by
          have := List.all_eq_true.mp q3_cases_ok h (List.mem_range.mpr (by omega))
          simpa using this)
      simpa [smallPrimes] using h
    have hq4_lt : exp1[3]'(by omega) < 53 := by
      have h := qk_lt_bound (k := 3) (j := 12) hn_lt hn_extra hab_full htail_len htail_pw
        (fun r hr => by obtain ⟨h1, h2, h3, _⟩ := htail_pr r hr; exact ⟨h1, h2, h3⟩)
        rfl rfl hhi_le3 hhi_dvd_extra (show 3 < exp1.length by omega) (by decide) (by omega) (by omega)
        (by decide) (fun h hh => by
          have := List.all_eq_true.mp q4_cases_ok h (List.mem_range.mpr (by omega))
          simpa using this)
      simpa [smallPrimes] using h
    set q1 := exp1[0]'(by omega)
    set q2 := exp1[1]'(by omega)
    set q3 := exp1[2]'(by omega)
    set q4 := exp1[3]'(by omega)
    have hexp1_pw : exp1.Pairwise (· < ·) := htail_pw.filter _
    have h12 : q1 < q2 := List.pairwise_iff_getElem.mp hexp1_pw 0 1 (by omega) (by omega) (by omega)
    have h23 : q2 < q3 := List.pairwise_iff_getElem.mp hexp1_pw 1 2 (by omega) (by omega) (by omega)
    have h34 : q3 < q4 := List.pairwise_iff_getElem.mp hexp1_pw 2 3 (by omega) (by omega) (by omega)
    have hq1_in : q1 ∈ exp1 := List.getElem_mem (l := exp1) (n := 0) (by omega)
    have hq2_in : q2 ∈ exp1 := List.getElem_mem (l := exp1) (n := 1) (by omega)
    have hq3_in : q3 ∈ exp1 := List.getElem_mem (l := exp1) (n := 2) (by omega)
    have hq4_in : q4 ∈ exp1 := List.getElem_mem (l := exp1) (n := 3) (by omega)
    have hq1_mem : q1 ∈ tail := List.mem_of_mem_filter hq1_in
    have hq2_mem : q2 ∈ tail := List.mem_of_mem_filter hq2_in
    have hq3_mem : q3 ∈ tail := List.mem_of_mem_filter hq3_in
    have hq4_mem : q4 ∈ tail := List.mem_of_mem_filter hq4_in
    have hq1_f : n.factorization q1 = 1 := of_decide_eq_true (List.mem_filter.mp hq1_in).2
    have hq2_f : n.factorization q2 = 1 := of_decide_eq_true (List.mem_filter.mp hq2_in).2
    have hq3_f : n.factorization q3 = 1 := of_decide_eq_true (List.mem_filter.mp hq3_in).2
    have hq4_f : n.factorization q4 = 1 := of_decide_eq_true (List.mem_filter.mp hq4_in).2
    have hq1_p := (htail_pr q1 hq1_mem).1
    have hq2_p := (htail_pr q2 hq2_mem).1
    have hq3_p := (htail_pr q3 hq3_mem).1
    have hq4_p := (htail_pr q4 hq4_mem).1
    have hq1_le19 : q1 ≤ 19 := prime_le_of_lt hq1_p hq1_lt (by decide)
    have hq2_le29 : q2 ≤ 29 := prime_le_of_lt hq2_p hq2_lt (by decide)
    have hq3_le41 : q3 ≤ 41 := prime_le_of_lt hq3_p hq3_lt (by decide)
    have hq4_le47 : q4 ≤ 47 := prime_le_of_lt hq4_p hq4_lt (by decide)
    exact main_proof_large_E_finish hn0 hk5 hab hprim hn_lt htail_len htail_pw htail_nd htail_pr
      hn_eq h25tail_le hp_le91723 (by omega) hq1_mem hq2_mem hq3_mem hq4_mem
      hq1_f hq2_f hq3_f hq4_f h12 h23 h34 hq1_le19 hq2_le29 hq3_le41 hq4_le47

end OddWeird13V5Eq2

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H2_R1_H2_R1_H4_R1.H3 :=
  OddWeird13V5Eq2.main_proof
