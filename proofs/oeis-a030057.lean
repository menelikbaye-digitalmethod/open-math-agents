import OMAStatements.S_oeis_a030057

-- Problem: OEIS A030057: Coleman's conjecture (every highly abundant number != 3, 10 is practical)
-- Upstream: formal-conjectures statements/oeis-a030057.lean:0 (declaration OMA.S_oeis_a030057.main)
-- Credit: Daniel Whorlow (@draonbioetl)

namespace OMA.P_oeis_a030057

open Finset
open OMA.S_oeis_a030057 (sigma IsHighlyAbundant IsPractical)

private def covers (m B : ℕ) : Prop :=
  ∀ x ≤ B, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ i ∈ s, i = x

private def partLt (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (· < p), q ^ n.factorization q

private def partGt (n p : ℕ) : ℕ :=
  ∏ q ∈ n.primeFactors.filter (p < ·), q ^ n.factorization q

private def stewart (n : ℕ) : Prop :=
  0 < n ∧ ∀ p, p.Prime → p ∣ n → p ≤ sigma (partLt n p) + 1

private lemma le_sigma {n : ℕ} (hn : 0 < n) : n ≤ sigma n := by
  unfold sigma
  exact Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _)
    (Nat.mem_divisors.mpr ⟨dvd_rfl, hn.ne'⟩)

private lemma one_le_sigma {n : ℕ} (hn : 0 < n) : 1 ≤ sigma n :=
  le_trans hn (le_sigma hn)

private lemma sigma_mul_ge {x y : ℕ} (hy : 0 < y) : y * sigma x ≤ sigma (x * y) := by
  by_cases hx : x = 0
  · subst hx; simp [sigma]
  unfold sigma
  rw [Finset.mul_sum]
  have hsub : x.divisors.image (fun d => y * d) ⊆ (x * y).divisors := by
    intro a ha
    rcases Finset.mem_image.mp ha with ⟨d, hd, rfl⟩
    have hd1 := (Nat.mem_divisors.mp hd).1
    refine Nat.mem_divisors.mpr ⟨?_, mul_ne_zero hx hy.ne'⟩
    rw [mul_comm y d]
    exact mul_dvd_mul_right hd1 y
  calc ∑ d ∈ x.divisors, y * d
      = ∑ a ∈ x.divisors.image (fun d => y * d), a := by
          rw [Finset.sum_image]
          intro a _ b _ hab
          exact mul_left_cancel₀ hy.ne' hab
    _ ≤ ∑ a ∈ (x * y).divisors, a := Finset.sum_le_sum_of_subset hsub

private lemma gcd_mul_gcd_eq_of_dvd_mul {d a b : ℕ} (h : Nat.Coprime a b) (hd : d ∣ a * b) :
    Nat.gcd d a * Nat.gcd d b = d := by
  have h1 : Nat.gcd d a ∣ d := Nat.gcd_dvd_left d a
  have h2 : Nat.gcd d b ∣ d := Nat.gcd_dvd_left d b
  have hcop : Nat.Coprime (Nat.gcd d a) (Nat.gcd d b) :=
    (h.coprime_dvd_left (Nat.gcd_dvd_right d a)).coprime_dvd_right (Nat.gcd_dvd_right d b)
  have hdvd1 : Nat.gcd d a * Nat.gcd d b ∣ d := hcop.mul_dvd_of_dvd_of_dvd h1 h2
  have hdvd2 : d ∣ Nat.gcd d a * Nat.gcd d b := by
    rw [← Nat.gcd_mul_left, ← Nat.gcd_mul_right, ← Nat.gcd_mul_right]
    exact Nat.dvd_gcd (Nat.dvd_gcd (dvd_mul_right d d) (dvd_mul_left d a))
      (Nat.dvd_gcd (dvd_mul_right d b) hd)
  exact Nat.dvd_antisymm hdvd1 hdvd2

private lemma sigma_mul_of_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    sigma (a * b) = sigma a * sigma b := by
  by_cases ha : a = 0
  · subst ha; simp [sigma]
  by_cases hb : b = 0
  · subst hb; simp [sigma]
  unfold sigma
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  symm
  refine Finset.sum_nbij (fun p : ℕ × ℕ => p.1 * p.2) ?_ ?_ ?_ ?_
  · intro ⟨x, y⟩ hxy
    simp only [Finset.mem_product, Nat.mem_divisors] at hxy ⊢
    exact ⟨mul_dvd_mul hxy.1.1 hxy.2.1, mul_ne_zero ha hb⟩
  · intro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ heq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hx₁ : x₁ ∣ a := (Nat.mem_divisors.mp h₁'.1).1
    have hy₁ : y₁ ∣ b := (Nat.mem_divisors.mp h₁'.2).1
    have hx₂ : x₂ ∣ a := (Nat.mem_divisors.mp h₂'.1).1
    have hy₂ : y₂ ∣ b := (Nat.mem_divisors.mp h₂'.2).1
    have hcop12 : Nat.Coprime x₁ y₂ := (h.coprime_dvd_left hx₁).coprime_dvd_right hy₂
    have hcop21 : Nat.Coprime x₂ y₁ := (h.coprime_dvd_left hx₂).coprime_dvd_right hy₁
    have hx12 : x₁ ∣ x₂ := hcop12.dvd_of_dvd_mul_right ⟨y₁, by linarith⟩
    have hx21 : x₂ ∣ x₁ := hcop21.dvd_of_dvd_mul_right ⟨y₂, by linarith⟩
    have hx : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos hx₁ (Nat.pos_of_ne_zero ha)
    have hy : y₁ = y₂ := mul_left_cancel₀ hxpos.ne' (by simpa [hx] using heq)
    exact Prod.ext hx hy
  · intro d hd
    have hd1 : d ∣ a * b := (Nat.mem_divisors.mp hd).1
    refine ⟨(Nat.gcd d a, Nat.gcd d b), ?_, ?_⟩
    · exact Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d a, ha⟩,
         Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d b, hb⟩⟩
    · exact gcd_mul_gcd_eq_of_dvd_mul h hd1
  · intro _ _; rfl

private lemma sigma_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma (p ^ k) = ∑ i ∈ Finset.range (k + 1), p ^ i := by
  unfold sigma
  rw [Nat.divisors_prime_pow hp, Finset.sum_map]
  rfl

private lemma sigma_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    sigma (p ^ (k + 1)) = p * sigma (p ^ k) + 1 := by
  rw [sigma_prime_pow hp (k + 1), sigma_prime_pow hp k]
  rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ']

private lemma sigma_prime_pow_le_mul {p : ℕ} (hp : p.Prime) (e : ℕ) (he : 1 ≤ e) :
    sigma (p ^ e) ≤ (p + 1) * sigma (p ^ (e - 1)) := by
  have heq : e = (e - 1) + 1 := by omega
  conv_lhs => rw [heq]
  rw [sigma_prime_pow_succ hp (e - 1)]
  have h1 : 1 ≤ sigma (p ^ (e - 1)) := one_le_sigma (pow_pos hp.pos _)
  nlinarith

private lemma sigma_two_pow (k : ℕ) : sigma (2 ^ k) + 1 = 2 ^ (k + 1) := by
  rw [sigma_prime_pow Nat.prime_two]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    omega

private lemma sigma_ge_add_one {n : ℕ} (hn : 1 < n) : n + 1 ≤ sigma n := by
  unfold sigma
  have h1 : (1 : ℕ) ∈ n.divisors := Nat.mem_divisors.mpr ⟨one_dvd n, by omega⟩
  have hn' : n ∈ n.divisors := Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
  have hsub : ({1, n} : Finset ℕ) ⊆ n.divisors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hne : (1 : ℕ) ≠ n := by omega
  calc n + 1 = 1 + n := by omega
    _ = ∑ d ∈ ({1, n} : Finset ℕ), d := by rw [Finset.sum_pair hne]
    _ ≤ ∑ d ∈ n.divisors, d := Finset.sum_le_sum_of_subset hsub

private lemma geom_sum_mul_pred (p k : ℕ) (hp : 1 ≤ p) :
    (p - 1) * (∑ i ∈ Finset.range (k + 1), p ^ i) + 1 = p ^ (k + 1) := by
  induction k with
  | zero => simp; omega
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add]
    have h1 : (p - 1) * p ^ (k + 1) + 1 * p ^ (k + 1) = (p - 1 + 1) * p ^ (k + 1) := by ring
    rw [one_mul, Nat.sub_add_cancel hp] at h1
    have h2 : p ^ (k + 1 + 1) = p * p ^ (k + 1) := by ring
    omega

private lemma covers_one : covers 1 1 := by
  intro x hx
  interval_cases x
  · exact ⟨∅, Finset.empty_subset _, by simp⟩
  · exact ⟨{1}, by simp, by simp⟩

private lemma covers_mul_prime_pow {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hnd : ¬ p ∣ m)
    (hcov : covers m (sigma m)) (hle : p ≤ sigma m + 1) (e : ℕ) :
    covers (m * p ^ e) (sigma (m * p ^ e)) := by
  induction e with
  | zero => simpa using hcov
  | succ e ih =>
    have hcop_e : Nat.Coprime m (p ^ e) := (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right e
    have hcop_e1 : Nat.Coprime m (p ^ (e + 1)) :=
      (hp.coprime_iff_not_dvd.mpr hnd).symm.pow_right (e + 1)
    have hsig_e : sigma (m * p ^ e) = sigma m * sigma (p ^ e) := sigma_mul_of_coprime hcop_e
    have hsig_e1 : sigma (m * p ^ (e + 1)) = sigma (m * p ^ e) + p ^ (e + 1) * sigma m := by
      rw [sigma_mul_of_coprime hcop_e1, hsig_e, sigma_prime_pow hp (e + 1), sigma_prime_pow hp e,
        Finset.sum_range_succ, mul_add, mul_comm (sigma m) (p ^ (e + 1))]
    have hpe1_le : p ^ (e + 1) ≤ sigma (m * p ^ e) + 1 := by
      rw [hsig_e, sigma_prime_pow hp e]
      have h1 : (p - 1) * (∑ i ∈ Finset.range (e + 1), p ^ i) ≤
          sigma m * (∑ i ∈ Finset.range (e + 1), p ^ i) :=
        Nat.mul_le_mul_right _ (by omega)
      have h2 := geom_sum_mul_pred p e hp.one_lt.le
      omega
    intro x hx
    rw [hsig_e1] at hx
    let q := min (sigma m) (x / p ^ (e + 1))
    let r := x - q * p ^ (e + 1)
    have hpe_pos : 0 < p ^ (e + 1) := pow_pos hp.pos _
    have hq_le : q ≤ sigma m := min_le_left _ _
    have hqp_le : q * p ^ (e + 1) ≤ x := by
      calc q * p ^ (e + 1) ≤ (x / p ^ (e + 1)) * p ^ (e + 1) :=
            Nat.mul_le_mul_right _ (min_le_right _ _)
        _ ≤ x := Nat.div_mul_le_self x _
    have hr_le : r ≤ sigma (m * p ^ e) := by
      by_cases hdiv : x / p ^ (e + 1) ≤ sigma m
      · have hqeq : q = x / p ^ (e + 1) := min_eq_right hdiv
        have hdm := Nat.div_add_mod x (p ^ (e + 1))
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * (x / p ^ (e + 1)) := by rw [hqeq, mul_comm]
        have hreq : r = x % p ^ (e + 1) := by
          change x - q * p ^ (e + 1) = x % p ^ (e + 1)
          omega
        rw [hreq]
        have hlt := Nat.mod_lt x hpe_pos
        omega
      · have hqeq : q = sigma m := min_eq_left (by omega)
        have hqm : q * p ^ (e + 1) = p ^ (e + 1) * sigma m := by rw [hqeq, mul_comm]
        change x - q * p ^ (e + 1) ≤ sigma (m * p ^ e)
        omega
    obtain ⟨sq, hsq_sub, hsq_sum⟩ := hcov q hq_le
    obtain ⟨sr, hsr_sub, hsr_sum⟩ := ih r hr_le
    let sq' := sq.image (fun d => d * p ^ (e + 1))
    have hdisj : Disjoint sq' sr := by
      rw [Finset.disjoint_left]
      intro a ha1 ha2
      simp only [sq', Finset.mem_image] at ha1
      obtain ⟨d, _, rfl⟩ := ha1
      have hdvd : d * p ^ (e + 1) ∣ m * p ^ e := (Nat.mem_divisors.mp (hsr_sub ha2)).1
      have hpe1_dvd : p ^ (e + 1) ∣ m * p ^ e := dvd_trans (dvd_mul_left _ _) hdvd
      have : p ^ (e + 1) ∣ p ^ e := hcop_e1.symm.dvd_of_dvd_mul_left hpe1_dvd
      have hle' := Nat.le_of_dvd (pow_pos hp.pos e) this
      have hlt' : p ^ e < p ^ (e + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self e)
      omega
    refine ⟨sq' ∪ sr, ?_, ?_⟩
    · intro a ha
      rw [Finset.mem_union] at ha
      rcases ha with ha | ha
      · simp only [sq', Finset.mem_image] at ha
        obtain ⟨d, hd, rfl⟩ := ha
        have hd' := (Nat.mem_divisors.mp (hsq_sub hd)).1
        exact Nat.mem_divisors.mpr ⟨mul_dvd_mul_right hd' _, mul_ne_zero hm.ne' hpe_pos.ne'⟩
      · have hd' := (Nat.mem_divisors.mp (hsr_sub ha)).1
        have hpow : p ^ e ∣ p ^ (e + 1) := pow_dvd_pow p (Nat.le_succ e)
        exact Nat.mem_divisors.mpr
          ⟨dvd_trans hd' (mul_dvd_mul_left m hpow), mul_ne_zero hm.ne' hpe_pos.ne'⟩
    · rw [Finset.sum_union hdisj]
      have hsum_sq' : ∑ i ∈ sq', i = q * p ^ (e + 1) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_mul, hsq_sum]
        · intro a _ b _ hab
          exact mul_right_cancel₀ hpe_pos.ne' hab
      rw [hsum_sq', hsr_sum]
      change q * p ^ (e + 1) + (x - q * p ^ (e + 1)) = x
      omega

private lemma prod_primeFactors_eq_self {n : ℕ} (hn : 0 < n) :
    ∏ q ∈ n.primeFactors, q ^ n.factorization q = n := by
  have h := Nat.prod_factorization_pow_eq_self hn.ne'
  rwa [Finsupp.prod, Nat.support_factorization] at h

private lemma finset_prod_pos_nat {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, 0 < f x) : 0 < ∏ x ∈ s, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact mul_pos (hf a (Finset.mem_insert_self a s))
      (ih (fun x hx => hf x (Finset.mem_insert_of_mem hx)))

private lemma prime_dvd_finset_prod {α : Type*} [DecidableEq α] {p : ℕ} (hp : p.Prime)
    (s : Finset α) (f : α → ℕ) (hdvd : p ∣ ∏ x ∈ s, f x) : ∃ x ∈ s, p ∣ f x := by
  induction s using Finset.induction_on with
  | empty =>
    simp at hdvd
    exact absurd hdvd hp.ne_one
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at hdvd
    rcases hp.dvd_mul.mp hdvd with h | h
    · exact ⟨a, Finset.mem_insert_self a s, h⟩
    · obtain ⟨x, hx, hfx⟩ := ih h
      exact ⟨x, Finset.mem_insert_of_mem hx, hfx⟩

private lemma partLt_dvd (n p : ℕ) (hn : 0 < n) : partLt n p ∣ n := by
  unfold partLt
  conv_rhs => rw [← prod_primeFactors_eq_self hn]
  exact Finset.prod_dvd_prod_of_subset (n.primeFactors.filter (· < p)) n.primeFactors
    (fun q => q ^ n.factorization q) (Finset.filter_subset _ _)

private lemma partLt_pos (n p : ℕ) : 0 < partLt n p := by
  unfold partLt
  apply finset_prod_pos_nat
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

private lemma partGt_pos (n p : ℕ) : 0 < partGt n p := by
  unfold partGt
  apply finset_prod_pos_nat
  intro q hq
  have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  exact pow_pos hqp.pos _

private lemma prime_lt_of_dvd_partLt {n p q : ℕ} (hq : q.Prime) (hd : q ∣ partLt n p) : q < p := by
  obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hq _ _ hd
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hqr)
  omega

private lemma prime_gt_of_dvd_partGt {n p q : ℕ} (hq : q.Prime) (hd : q ∣ partGt n p) : p < q := by
  obtain ⟨r, hr, hqr⟩ := prime_dvd_finset_prod hq _ _ hd
  have hr' := Finset.mem_filter.mp hr
  have hrp := Nat.prime_of_mem_primeFactors hr'.1
  have := (Nat.prime_dvd_prime_iff_eq hq hrp).mp (hq.dvd_of_dvd_pow hqr)
  omega

private lemma coprime_of_prime_bounds {a b c : ℕ}
    (ha : ∀ q, q.Prime → q ∣ a → q < c)
    (hb : ∀ q, q.Prime → q ∣ b → c ≤ q) : Nat.Coprime a b := by
  by_contra hnc
  have hne : Nat.gcd a b ≠ 1 := hnc
  let q := (Nat.gcd a b).minFac
  have hqp : q.Prime := Nat.minFac_prime hne
  have hqd : q ∣ Nat.gcd a b := Nat.minFac_dvd _
  have hqa := ha q hqp (dvd_trans hqd (Nat.gcd_dvd_left a b))
  have hqb := hb q hqp (dvd_trans hqd (Nat.gcd_dvd_right a b))
  omega

private lemma split_at_prime {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpn : p ∣ n) :
    n = partLt n p * p ^ n.factorization p * partGt n p := by
  have hp_mem : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.ne'⟩
  have hprod := prod_primeFactors_eq_self hn
  have hpart : n.primeFactors =
      (n.primeFactors.filter (· < p) ∪ {p}) ∪ n.primeFactors.filter (p < ·) := by
    ext q
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · intro hq
      rcases lt_trichotomy q p with hlt | rfl | hgt
      · exact Or.inl (Or.inl ⟨hq, hlt⟩)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hq, hgt⟩
    · rintro ((⟨hq, _⟩ | rfl) | ⟨hq, _⟩)
      · exact hq
      · exact hp_mem
      · exact hq
  have hd1 : Disjoint (n.primeFactors.filter (· < p)) {p} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hd2 : Disjoint (n.primeFactors.filter (· < p) ∪ {p}) (n.primeFactors.filter (p < ·)) := by
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_singleton] at hq1 hq2
    rcases hq1 with ⟨_, hlt⟩ | rfl <;> omega
  conv_lhs =>
    rw [← hprod, hpart, Finset.prod_union hd2, Finset.prod_union hd1, Finset.prod_singleton]
  rfl

private lemma stewart_covers : ∀ k n : ℕ, n.primeFactors.card = k → stewart n → covers n (sigma n) := by
  intro k
  induction k with
  | zero =>
    intro n hcard ⟨hn, _⟩
    have hemp : n.primeFactors = ∅ := Finset.card_eq_zero.mp hcard
    have hn1 : n = 1 := by
      have hprod := prod_primeFactors_eq_self hn
      rw [hemp, Finset.prod_empty] at hprod
      exact hprod.symm
    subst hn1
    simpa [sigma] using covers_one
  | succ k ih =>
    intro n hcard ⟨hn, hst⟩
    have hne : n.primeFactors.Nonempty := Finset.card_pos.mp (by omega)
    let p := n.primeFactors.max' hne
    have hp_mem : p ∈ n.primeFactors := Finset.max'_mem _ hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    let m := partLt n p
    have hm_pos : 0 < m := partLt_pos n p
    have hfilt : n.primeFactors.filter (· < p) = n.primeFactors.erase p := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · intro ⟨hq, hlt⟩; exact ⟨hlt.ne, hq⟩
      · intro ⟨hne', hq⟩; exact ⟨hq, lt_of_le_of_ne (Finset.le_max' _ q hq) hne'⟩
    have hn_eq : n = m * p ^ n.factorization p := by
      have hprod := prod_primeFactors_eq_self hn
      rw [← Finset.mul_prod_erase _ _ hp_mem, mul_comm] at hprod
      dsimp only [m, partLt]
      rw [hfilt]
      exact hprod.symm
    have hnd : ¬ p ∣ m := fun hdvd => absurd (prime_lt_of_dvd_partLt hp hdvd) (lt_irrefl p)
    have hm_pf : m.primeFactors = n.primeFactors.erase p := by
      ext q
      simp only [Nat.mem_primeFactors, Finset.mem_erase]
      constructor
      · intro ⟨hq, hqm, _⟩
        have hqn : q ∣ n := dvd_trans hqm (partLt_dvd n p hn)
        have hqne : q ≠ p := by rintro rfl; exact hnd hqm
        exact ⟨hqne, hq, hqn, hn.ne'⟩
      · intro ⟨hqne, hq, hqn, _⟩
        have hqmem : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqn, hn.ne'⟩
        have hq_in : q ∈ n.primeFactors.erase p := Finset.mem_erase.mpr ⟨hqne, hqmem⟩
        have hfac : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
        have hqm : q ∣ m := by
          dsimp only [m, partLt]
          rw [hfilt]
          exact dvd_trans (dvd_pow_self q hfac.ne') (Finset.dvd_prod_of_mem _ hq_in)
        exact ⟨hq, hqm, hm_pos.ne'⟩
    have hm_card : m.primeFactors.card = k := by
      rw [hm_pf, Finset.card_erase_of_mem hp_mem, hcard]; simp
    have hm_fac : ∀ q ∈ m.primeFactors, m.factorization q = n.factorization q := by
      intro q hq
      have hq' := Finset.mem_erase.mp (hm_pf ▸ hq)
      have hqn : n.factorization q = (m * p ^ n.factorization p).factorization q :=
        congrArg (fun t => t.factorization q) hn_eq
      rw [Nat.factorization_mul hm_pos.ne' (pow_pos hp.pos _).ne'] at hqn
      have hqp0 : (p ^ n.factorization p).factorization q = 0 := by
        rw [Nat.Prime.factorization_pow hp]
        simp [hq'.1.symm]
      simp only [Finsupp.coe_add, Pi.add_apply, hqp0, add_zero] at hqn
      exact hqn.symm
    have hm_stewart : stewart m := by
      refine ⟨hm_pos, fun q hq hqm => ?_⟩
      have hqmem : q ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqm, hm_pos.ne'⟩
      have hq_er := Finset.mem_erase.mp (hm_pf ▸ hqmem)
      have hq_lt : q < p := lt_of_le_of_ne (Finset.le_max' _ q hq_er.2) hq_er.1
      have hpart_eq : partLt m q = partLt n q := by
        unfold partLt
        have hset : m.primeFactors.filter (· < q) = n.primeFactors.filter (· < q) := by
          rw [hm_pf]
          ext r
          simp only [Finset.mem_filter, Finset.mem_erase]
          constructor
          · intro ⟨⟨_, hr⟩, hlt⟩; exact ⟨hr, hlt⟩
          · intro ⟨hr, hlt⟩; exact ⟨⟨by omega, hr⟩, hlt⟩
        rw [hset]
        apply Finset.prod_congr rfl
        intro r hr
        have hr_m : r ∈ m.primeFactors := (Finset.mem_filter.mp (hset ▸ hr)).1
        rw [hm_fac r hr_m]
      rw [hpart_eq]
      exact hst q hq (dvd_trans hqm (partLt_dvd n p hn))
    have hm_cov : covers m (sigma m) := ih m hm_card hm_stewart
    have hple : p ≤ sigma m + 1 := hst p hp hp_dvd
    rw [hn_eq]
    exact covers_mul_prime_pow hm_pos hp hnd hm_cov hple (n.factorization p)

private lemma stewart_practical {n : ℕ} (h : stewart n) : IsPractical n := by
  refine ⟨h.1, fun k _ hk => ?_⟩
  obtain ⟨s, hs, hsum⟩ := stewart_covers n.primeFactors.card n rfl h k (le_trans hk (le_sigma h.1))
  exact ⟨s, Finset.mem_powerset.mpr hs, hsum⟩

private lemma contra_of_replace {n p k : ℕ} (hha : IsHighlyAbundant n) (hp : p.Prime)
    (hpn : p ∣ n) (hk_pos : 0 < k) (hk_lt : k < p)
    (hsig : (p + 1) * sigma (partLt n p) ≤ sigma (partLt n p * k)) : False := by
  have hn := hha.1
  let A := partLt n p
  let e := n.factorization p
  let B := partGt n p
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd hp hn.ne' hpn
  have hA_pos : 0 < A := partLt_pos n p
  have hB_pos : 0 < B := partGt_pos n p
  have hn_eq : n = A * p ^ e * B := split_at_prime hn hp hpn
  let m := A * k * p ^ (e - 1) * B
  have hm_pos : 0 < m := mul_pos (mul_pos (mul_pos hA_pos hk_pos) (pow_pos hp.pos _)) hB_pos
  have hm_lt : m < n := by
    have hpe : p ^ e = p * p ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    have h1 : A * k * p ^ (e - 1) < A * p * p ^ (e - 1) :=
      Nat.mul_lt_mul_of_pos_right (Nat.mul_lt_mul_of_pos_left hk_lt hA_pos) (pow_pos hp.pos _)
    have h2 : A * k * p ^ (e - 1) * B < A * p * p ^ (e - 1) * B :=
      Nat.mul_lt_mul_of_pos_right h1 hB_pos
    rw [hn_eq, hpe]
    have : A * (p * p ^ (e - 1)) * B = A * p * p ^ (e - 1) * B := by ring
    omega
  have hcop_Ap : Nat.Coprime A (p ^ e) := by
    apply coprime_of_prime_bounds (c := p)
    · intro q hq hd; exact prime_lt_of_dvd_partLt hq hd
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd)
      omega
  have hcop_ApB : Nat.Coprime (A * p ^ e) B := by
    apply coprime_of_prime_bounds (c := p + 1)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have := prime_lt_of_dvd_partLt hq h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h2); omega
    · intro q hq hd
      have := prime_gt_of_dvd_partGt hq hd; omega
  have hcop_Akp : Nat.Coprime (A * k) (p ^ (e - 1)) := by
    apply coprime_of_prime_bounds (c := p)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · exact prime_lt_of_dvd_partLt hq h1
      · exact lt_of_le_of_lt (Nat.le_of_dvd hk_pos h2) hk_lt
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hd); omega
  have hcop_AkpB : Nat.Coprime (A * k * p ^ (e - 1)) B := by
    apply coprime_of_prime_bounds (c := p + 1)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h12 | h3
      · rcases hq.dvd_mul.mp h12 with h1 | h2
        · have := prime_lt_of_dvd_partLt hq h1; omega
        · have := Nat.le_of_dvd hk_pos h2; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h3); omega
    · intro q hq hd
      have := prime_gt_of_dvd_partGt hq hd; omega
  have hsig_n : sigma n = sigma A * sigma (p ^ e) * sigma B := by
    rw [hn_eq, sigma_mul_of_coprime hcop_ApB, sigma_mul_of_coprime hcop_Ap]
  have hsig_m : sigma m = sigma (A * k) * sigma (p ^ (e - 1)) * sigma B := by
    dsimp only [m]
    rw [sigma_mul_of_coprime hcop_AkpB, sigma_mul_of_coprime hcop_Akp]
  have hpe_le : sigma (p ^ e) ≤ (p + 1) * sigma (p ^ (e - 1)) := sigma_prime_pow_le_mul hp e he
  have hsig_ge : sigma n ≤ sigma m := by
    rw [hsig_n, hsig_m]
    apply Nat.mul_le_mul_right
    calc sigma A * sigma (p ^ e)
        ≤ sigma A * ((p + 1) * sigma (p ^ (e - 1))) := Nat.mul_le_mul_left _ hpe_le
      _ = ((p + 1) * sigma A) * sigma (p ^ (e - 1)) := by ring
      _ ≤ sigma (A * k) * sigma (p ^ (e - 1)) := Nat.mul_le_mul_right _ hsig
  have hlt := hha.2 m hm_pos hm_lt
  omega

private lemma split_two_pow {x : ℕ} (hx : 0 < x) :
    ∃ a u : ℕ, 0 < u ∧ ¬ 2 ∣ u ∧ x = 2 ^ a * u := by
  let a := x.factorization 2
  have h2dvd : 2 ^ a ∣ x := Nat.ordProj_dvd x 2
  let u := x / 2 ^ a
  have hx_eq : x = 2 ^ a * u := (Nat.mul_div_cancel' h2dvd).symm
  have hu_pos : 0 < u := by
    by_contra h0
    have hu0 : u = 0 := Nat.eq_zero_of_not_pos (fun h => h0 h)
    have : x = 0 := by rw [hx_eq, hu0, mul_zero]
    omega
  have hu_odd : ¬ 2 ∣ u := by
    intro h2u
    have hpow : 2 ^ (a + 1) ∣ x := by
      rw [hx_eq, pow_succ]
      exact mul_dvd_mul_left (2 ^ a) h2u
    have hle := Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hx.ne' |>.mp hpow
    omega
  exact ⟨a, u, hu_pos, hu_odd, hx_eq⟩

private lemma exists_good_k {A p : ℕ} (hA : 0 < A) (hp : p.Prime) (hgap : sigma A + 2 ≤ p)
    (hne13 : ¬ (A = 1 ∧ p = 3)) (hne25 : ¬ (A = 2 ∧ p = 5)) :
    ∃ k : ℕ, 0 < k ∧ k < p ∧ (p + 1) * sigma A ≤ sigma (A * k) := by
  obtain ⟨a, Aodd, hAo_pos, hAo_odd, hA_eq⟩ := split_two_pow hA
  by_cases ha0 : a = 0
  · have hp5 : 5 ≤ p := by
      have hp2 : p ≠ 2 := by have := one_le_sigma hA; omega
      have hp3 : p ≠ 3 := by
        intro hp3
        have hs1 : sigma A ≤ 1 := by omega
        have hA1 : A ≤ 1 := le_trans (le_sigma hA) hs1
        exact hne13 ⟨by omega, hp3⟩
      have hp4 : p ≠ 4 := by intro h; rw [h] at hp; exact absurd hp (by decide)
      omega
    have hk_pos : 0 < p - 1 := by omega
    obtain ⟨b, u, hu_pos, hu_odd, hk_eq⟩ := split_two_pow hk_pos
    have hb1 : 1 ≤ b := by
      by_contra h0
      have hb0 : b = 0 := by omega
      rw [hb0, pow_zero, one_mul] at hk_eq
      have h2k : 2 ∣ p - 1 := by
        rcases hp.eq_two_or_odd with rfl | hodd
        · omega
        · omega
      rw [hk_eq] at h2k
      exact hu_odd h2k
    have hcop : Nat.Coprime (2 ^ b) (A * u) := by
      have hA_odd : ¬ 2 ∣ A := by rw [hA_eq, ha0, pow_zero, one_mul]; exact hAo_odd
      have h2Au : ¬ 2 ∣ A * u := by
        intro hd
        rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
        · exact hA_odd h1
        · exact hu_odd h2
      exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2Au).pow_left b
    refine ⟨p - 1, hk_pos, by omega, ?_⟩
    have hAk : A * (p - 1) = 2 ^ b * (A * u) := by rw [hk_eq]; ring
    rw [hAk, sigma_mul_of_coprime hcop]
    have hsig2b : sigma (2 ^ b) = 2 ^ (b + 1) - 1 := by
      have := sigma_two_pow b; omega
    have hge_Au : u * sigma A ≤ sigma (A * u) := sigma_mul_ge hu_pos
    have h2b_ge : 2 ≤ 2 ^ b := by
      calc 2 = 2 ^ 1 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
    have hbu_ge : 2 ≤ (2 ^ b - 1) * u := by
      by_cases hb2 : 2 ≤ b
      · have h4 : 4 ≤ 2 ^ b := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
        calc 2 ≤ 3 * 1 := by decide
          _ ≤ (2 ^ b - 1) * u := Nat.mul_le_mul (by omega) hu_pos
      · have hb1' : b = 1 := by omega
        rw [hb1'] at hk_eq
        have hu3 : 3 ≤ u := by
          have : 2 ≤ u := by omega
          have : u ≠ 2 := by intro h; rw [h] at hu_odd; exact hu_odd (by decide)
          omega
        rw [hb1']; omega
    have hfac : p + 1 ≤ (2 ^ (b + 1) - 1) * u := by
      have h2bp1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [pow_succ']
      have hsub : (2 ^ (b + 1) - 1) * u = 2 ^ b * u + (2 ^ b - 1) * u := by
        rw [h2bp1]
        zify [show 1 ≤ 2 * 2 ^ b by omega, show 1 ≤ 2 ^ b by omega]
        ring
      omega
    calc (p + 1) * sigma A
        ≤ ((2 ^ (b + 1) - 1) * u) * sigma A := Nat.mul_le_mul_right _ hfac
      _ = (2 ^ (b + 1) - 1) * (u * sigma A) := by ring
      _ ≤ sigma (2 ^ b) * sigma (A * u) := by
          rw [hsig2b]; exact Nat.mul_le_mul_left _ hge_Au
  · have ha1 : 1 ≤ a := by omega
    by_cases hAo1 : 1 < Aodd
    · have hAo3 : 3 ≤ Aodd := by
        have : Aodd ≠ 2 := by intro h; rw [h] at hAo_odd; exact hAo_odd (by decide)
        omega
      have hsigAo : 4 ≤ sigma Aodd := by
        have := sigma_ge_add_one hAo1; omega
      have hcopA : Nat.Coprime (2 ^ a) Aodd :=
        (Nat.prime_two.coprime_iff_not_dvd.mpr hAo_odd).pow_left a
      have hsigA : sigma A = sigma (2 ^ a) * sigma Aodd := by
        rw [hA_eq, sigma_mul_of_coprime hcopA]
      have hsig2a : sigma (2 ^ a) + 1 = 2 ^ (a + 1) := sigma_two_pow a
      have hp_ge : 14 ≤ p := by
        have : 3 ≤ sigma (2 ^ a) := by
          have : 4 ≤ 2 ^ (a + 1) := by
            calc 4 = 2 ^ 2 := by decide
              _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        nlinarith
      have hk_pos : 0 < p - 1 := by omega
      obtain ⟨b, u, hu_pos, hu_odd, hk_eq⟩ := split_two_pow hk_pos
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hk_eq
        have h2k : 2 ∣ p - 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · omega
        rw [hk_eq] at h2k
        exact hu_odd h2k
      have hcopAk : Nat.Coprime (2 ^ (a + b)) (Aodd * u) := by
        have h2Au : ¬ 2 ∣ Aodd * u := by
          intro hd
          rcases Nat.prime_two.dvd_mul.mp hd with h1 | h2
          · exact hAo_odd h1
          · exact hu_odd h2
        exact (Nat.prime_two.coprime_iff_not_dvd.mpr h2Au).pow_left (a + b)
      refine ⟨p - 1, hk_pos, by omega, ?_⟩
      have hAk : A * (p - 1) = 2 ^ (a + b) * (Aodd * u) := by
        rw [hA_eq, hk_eq, pow_add]; ring
      rw [hAk, sigma_mul_of_coprime hcopAk, hsigA]
      have hge_Au : u * sigma Aodd ≤ sigma (Aodd * u) := sigma_mul_ge hu_pos
      have hsig2ab : sigma (2 ^ (a + b)) + 1 = 2 ^ (a + b + 1) := sigma_two_pow (a + b)
      have h2ab : 2 ^ (a + b + 1) = 2 ^ b * 2 ^ (a + 1) := by
        rw [show a + b + 1 = b + (a + 1) by omega, pow_add]
      have h2b_ge : 2 ≤ 2 ^ b := by
        calc 2 = 2 ^ 1 := by decide
          _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
      have h2a1_ge : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have h4sig : 4 * (2 ^ (a + 1) - 1) < 2 ^ b * u := by
        have : sigma (2 ^ a) * 4 ≤ sigma (2 ^ a) * sigma Aodd := Nat.mul_le_mul_left _ hsigAo
        omega
      have hmain_ineq : (p + 1) * sigma (2 ^ a) ≤ sigma (2 ^ (a + b)) * u := by
        have hp1 : p + 1 = 2 ^ b * u + 2 := by omega
        rw [hp1]
        zify [show 1 ≤ 2 ^ (a + 1) by omega, show 1 ≤ 2 ^ (a + b + 1) by omega] at hsig2a hsig2ab h4sig ⊢
        have h1 : (sigma (2 ^ a) : ℤ) = (2 ^ (a + 1) : ℤ) - 1 := by omega
        have h2 : (sigma (2 ^ (a + b)) : ℤ) = (2 ^ (a + b + 1) : ℤ) - 1 := by omega
        have h3 : (2 ^ (a + b + 1) : ℤ) = (2 ^ b : ℤ) * (2 ^ (a + 1) : ℤ) := by exact_mod_cast h2ab
        rw [h1, h2, h3]
        nlinarith
      calc (p + 1) * (sigma (2 ^ a) * sigma Aodd)
          = ((p + 1) * sigma (2 ^ a)) * sigma Aodd := by ring
        _ ≤ (sigma (2 ^ (a + b)) * u) * sigma Aodd := Nat.mul_le_mul_right _ hmain_ineq
        _ = sigma (2 ^ (a + b)) * (u * sigma Aodd) := by ring
        _ ≤ sigma (2 ^ (a + b)) * sigma (Aodd * u) := Nat.mul_le_mul_left _ hge_Au
    · have hAo_eq : Aodd = 1 := by omega
      have hA_pow : A = 2 ^ a := by rw [hA_eq, hAo_eq, mul_one]
      have hsigA : sigma A + 1 = 2 ^ (a + 1) := by rw [hA_pow]; exact sigma_two_pow a
      have h2a1_ge : 4 ≤ 2 ^ (a + 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
      have hp5 : 5 ≤ p := by omega
      have hk_pos : 0 < p - 1 := by omega
      obtain ⟨b, u, hu_pos, hu_odd, hk_eq⟩ := split_two_pow hk_pos
      have hb1 : 1 ≤ b := by
        by_contra h0
        have hb0 : b = 0 := by omega
        rw [hb0, pow_zero, one_mul] at hk_eq
        have h2k : 2 ∣ p - 1 := by
          rcases hp.eq_two_or_odd with rfl | hodd
          · omega
          · omega
        rw [hk_eq] at h2k
        exact hu_odd h2k
      by_cases hu1 : 1 < u
      · refine ⟨p - 1, hk_pos, by omega, ?_⟩
        have hcop : Nat.Coprime (2 ^ (a + b)) u :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr hu_odd).pow_left (a + b)
        have hAk : A * (p - 1) = 2 ^ (a + b) * u := by rw [hA_pow, hk_eq, pow_add]; ring
        rw [hAk, sigma_mul_of_coprime hcop]
        have hsig_u : u + 1 ≤ sigma u := sigma_ge_add_one hu1
        have hsig2ab : sigma (2 ^ (a + b)) + 1 = 2 ^ (a + b + 1) := sigma_two_pow (a + b)
        have h2ab : 2 ^ (a + b + 1) = 2 ^ b * 2 ^ (a + 1) := by
          rw [show a + b + 1 = b + (a + 1) by omega, pow_add]
        have h2b_ge : 2 ≤ 2 ^ b := by
          calc 2 = 2 ^ 1 := by decide
            _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb1
        have hmain : (p + 1) * sigma A ≤ sigma (2 ^ (a + b)) * (u + 1) := by
          have hp1 : p + 1 = 2 ^ b * u + 2 := by omega
          rw [hp1]
          zify [show 1 ≤ 2 ^ (a + 1) by omega, show 1 ≤ 2 ^ (a + b + 1) by omega] at hsigA hsig2ab ⊢
          have h1 : (sigma A : ℤ) = (2 ^ (a + 1) : ℤ) - 1 := by omega
          have h2 : (sigma (2 ^ (a + b)) : ℤ) = (2 ^ (a + b + 1) : ℤ) - 1 := by omega
          have h3 : (2 ^ (a + b + 1) : ℤ) = (2 ^ b : ℤ) * (2 ^ (a + 1) : ℤ) := by exact_mod_cast h2ab
          rw [h1, h2, h3]
          nlinarith
        exact le_trans hmain (Nat.mul_le_mul_left _ hsig_u)
      · have hu_eq : u = 1 := by omega
        have hp_eq : p = 2 ^ b + 1 := by rw [hu_eq, mul_one] at hk_eq; omega
        have hb_ge2 : 2 ≤ b := by
          by_contra hlt
          have : b = 1 := by omega
          rw [this] at hp_eq; omega
        by_cases hb2 : b = 2
        · have hp5' : p = 5 := by rw [hb2] at hp_eq; omega
          have ha1' : a = 1 := by
            by_contra hne
            have ha2 : 2 ≤ a := by omega
            have : 8 ≤ 2 ^ (a + 1) := by
              calc 8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ (a + 1) := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          rw [ha1'] at hA_pow
          exact absurd ⟨by simpa using hA_pow, hp5'⟩ hne25
        · have hb3 : 3 ≤ b := by omega
          have hb_even : 2 ∣ b := by
            by_contra hodd
            have hmod : 2 ^ b % 3 = 2 := by
              have hrem : b % 2 = 1 := by omega
              have h2k : ∀ m : ℕ, 2 ^ (2 * m + 1) % 3 = 2 := by
                intro m
                induction m with
                | zero => decide
                | succ m ih =>
                  rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]
                  omega
              have := h2k (b / 2)
              rw [show 2 * (b / 2) + 1 = b by omega] at this
              exact this
            have h3p : 3 ∣ p := by rw [hp_eq]; omega
            have h3eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h3p
            have : 8 ≤ 2 ^ b := by
              calc 8 = 2 ^ 3 := by decide
                _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb3
            omega
          have hb4 : 4 ≤ b := by omega
          let k := p - 2
          have hk_eq' : k = 2 ^ b - 1 := by dsimp only [k]; omega
          have h2b_ge : 16 ≤ 2 ^ b := by
            calc 16 = 2 ^ 4 := by decide
              _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb4
          have hk15 : 15 ≤ k := by omega
          have h3k : 3 ∣ k := by
            obtain ⟨m, rfl⟩ := hb_even
            have hmod : ∀ m : ℕ, 2 ^ (2 * m) % 3 = 1 := by
              intro m
              induction m with
              | zero => decide
              | succ m ih =>
                rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add]; omega
            have := hmod m
            omega
          have hk_odd : ¬ 2 ∣ k := by
            rw [hk_eq']
            have h2dvd : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
            omega
          have hcop : Nat.Coprime A k := by
            rw [hA_pow]
            exact (Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd).pow_left a
          refine ⟨k, by omega, by omega, ?_⟩
          rw [sigma_mul_of_coprime hcop, mul_comm (sigma A) (sigma k)]
          apply Nat.mul_le_mul_right
          let v := k / 3
          have h3v : 3 * v = k := Nat.mul_div_cancel' h3k
          have hv5 : 5 ≤ v := by omega
          have hS_sub : ({1, 3, v, k} : Finset ℕ) ⊆ k.divisors := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl | rfl
            · exact Nat.mem_divisors.mpr ⟨one_dvd k, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨h3k, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨⟨3, by omega⟩, by omega⟩
            · exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
          have hsum_S : ∑ d ∈ ({1, 3, v, k} : Finset ℕ), d = 1 + 3 + v + k := by
            rw [Finset.sum_insert (by simp; omega), Finset.sum_insert (by simp; omega),
              Finset.sum_insert (by simp; omega), Finset.sum_singleton]
            ring
          have hsig_k : 1 + 3 + v + k ≤ sigma k := by
            rw [← hsum_S]
            exact Finset.sum_le_sum_of_subset hS_sub
          omega

private lemma no_odd_ha_gt_3 {n : ℕ} (hha : IsHighlyAbundant n) (hne3 : n ≠ 3)
    (h3n : 3 ∣ n) (hA1 : partLt n 3 = 1) : False := by
  have hn := hha.1
  let e := n.factorization 3
  let B := partGt n 3
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd Nat.prime_three hn.ne' h3n
  have hB_pos : 0 < B := partGt_pos n 3
  have hn_eq : n = 3 ^ e * B := by
    have := split_at_prime hn Nat.prime_three h3n
    rwa [hA1, one_mul] at this
  have hcop3B : Nat.Coprime (3 ^ e) B := by
    apply coprime_of_prime_bounds (c := 4)
    · intro q hq hd
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow hd); omega
    · intro q hq hd
      have := prime_gt_of_dvd_partGt hq hd; omega
  by_cases he2 : 2 ≤ e
  · let m := 8 * 3 ^ (e - 2) * B
    have hm_pos : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) hB_pos
    have h3e : 3 ^ e = 9 * 3 ^ (e - 2) := by
      conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add]
      ring
    have hm_lt : m < n := by
      rw [hn_eq, h3e]
      dsimp only [m]
      nlinarith [pow_pos (by decide : 0 < 3) (e - 2)]
    have hcop8 : Nat.Coprime 8 (3 ^ (e - 2)) := (by decide : Nat.Coprime 8 3).pow_right _
    have hcop8B : Nat.Coprime (8 * 3 ^ (e - 2)) B := by
      apply coprime_of_prime_bounds (c := 4)
      · intro q hq hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · have : q ∣ 2 ^ 3 := h1
          have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow this)
          omega
        · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp (hq.dvd_of_dvd_pow h2)
          omega
      · intro q hq hd; have := prime_gt_of_dvd_partGt hq hd; omega
    have hsig8 : sigma 8 = 15 := by decide
    have hsig3e : sigma (3 ^ e) ≤ 13 * sigma (3 ^ (e - 2)) := by
      have h1 := sigma_prime_pow_succ Nat.prime_three (e - 1)
      have h2 := sigma_prime_pow_succ Nat.prime_three (e - 2)
      rw [show e - 1 + 1 = e by omega] at h1
      rw [show e - 2 + 1 = e - 1 by omega] at h2
      have hpos := one_le_sigma (pow_pos (by decide : 0 < 3) (e - 2))
      omega
    have hsig_ge : sigma n ≤ sigma m := by
      rw [hn_eq, sigma_mul_of_coprime hcop3B]
      dsimp only [m]
      rw [sigma_mul_of_coprime hcop8B, sigma_mul_of_coprime hcop8, hsig8]
      exact Nat.mul_le_mul_right _ (by omega)
    have hlt := hha.2 m hm_pos hm_lt
    omega
  · have he1 : e = 1 := by omega
    rw [he1, pow_one] at hn_eq
    have hB1 : 1 < B := by omega
    let q := B.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqB : q ∣ B := Nat.minFac_dvd B
    have hq_gt3 : 3 < q := prime_gt_of_dvd_partGt hq hqB
    have hq_ge5 : 5 ≤ q := by
      have : q ≠ 4 := by intro h; rw [h] at hq; exact absurd hq (by decide)
      omega
    have hqn : q ∣ n := dvd_trans hqB (by rw [hn_eq]; exact dvd_mul_left B 3)
    have hpart_q : partLt n q = 3 := by
      have hset : n.primeFactors.filter (· < q) = {3} := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_singleton]
        constructor
        · intro ⟨⟨hrp, hrn, _⟩, hrlt⟩
          rw [hn_eq] at hrn
          rcases hrp.dvd_mul.mp hrn with h3 | hB
          · exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_three).mp h3
          · have hmin := Nat.minFac_le_of_dvd hrp.two_le hB
            omega
        · rintro rfl
          exact ⟨⟨Nat.prime_three, h3n, hn.ne'⟩, hq_gt3⟩
      have he1' : n.factorization 3 = 1 := he1
      unfold partLt
      rw [hset, Finset.prod_singleton, he1', pow_one]
    by_cases hq5 : q = 5
    · let f := n.factorization 5
      let B' := partGt n 5
      have h5n : 5 ∣ n := hq5 ▸ hqn
      have hf : 1 ≤ f := Nat.Prime.factorization_pos_of_dvd (by decide) hn.ne' h5n
      have hB'_pos : 0 < B' := partGt_pos n 5
      have hpart_5 : partLt n 5 = 3 := hq5 ▸ hpart_q
      have hn_eq5 : n = 3 * 5 ^ f * B' := by
        have := split_at_prime hn (by decide : Nat.Prime 5) h5n
        rwa [hpart_5] at this
      let m := 12 * 5 ^ (f - 1) * B'
      have hm_pos : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) hB'_pos
      have h5f : 5 ^ f = 5 * 5 ^ (f - 1) := by
        conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
      have hm_lt : m < n := by
        rw [hn_eq5, h5f]
        dsimp only [m]
        nlinarith [pow_pos (by decide : 0 < 5) (f - 1)]
      have hcop35 : Nat.Coprime 3 (5 ^ f) := (by decide : Nat.Coprime 3 5).pow_right f
      have hcop35B : Nat.Coprime (3 * 5 ^ f) B' := by
        apply coprime_of_prime_bounds (c := 6)
        · intro r hr hd
          rcases hr.dvd_mul.mp hd with h1 | h2
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h1; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
              (hr.dvd_of_dvd_pow h2); omega
        · intro r hr hd; have := prime_gt_of_dvd_partGt hr hd; omega
      have hcop125 : Nat.Coprime 12 (5 ^ (f - 1)) := (by decide : Nat.Coprime 12 5).pow_right _
      have hcop125B : Nat.Coprime (12 * 5 ^ (f - 1)) B' := by
        apply coprime_of_prime_bounds (c := 6)
        · intro r hr hd
          rcases hr.dvd_mul.mp hd with h1 | h2
          · have : r ∣ 2 ^ 2 * 3 := h1
            rcases hr.dvd_mul.mp this with h2' | h3'
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2'); omega
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3'; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp
              (hr.dvd_of_dvd_pow h2); omega
        · intro r hr hd; have := prime_gt_of_dvd_partGt hr hd; omega
      have hsig3 : sigma 3 = 4 := by decide
      have hsig12 : sigma 12 = 28 := by decide
      have hsig5f := sigma_prime_pow_le_mul (by decide : Nat.Prime 5) f hf
      have hsig_ge : sigma n ≤ sigma m := by
        rw [hn_eq5, sigma_mul_of_coprime hcop35B, sigma_mul_of_coprime hcop35, hsig3]
        dsimp only [m]
        rw [sigma_mul_of_coprime hcop125B, sigma_mul_of_coprime hcop125, hsig12]
        apply Nat.mul_le_mul_right
        omega
      have hlt := hha.2 m hm_pos hm_lt
      omega
    · have hq7 : 7 ≤ q := by
        have : q ≠ 6 := by intro h; rw [h] at hq; exact absurd hq (by decide)
        omega
      have hsig3 : sigma 3 = 4 := by decide
      obtain ⟨k, hk_pos, hk_lt, hksig⟩ := exists_good_k (A := 3) (p := q) (by decide) hq
        (by omega) (by omega) (by omega)
      rw [← hpart_q] at hksig
      exact contra_of_replace hha hq hqn hk_pos hk_lt hksig

private lemma no_10_ha_gt_10 {n : ℕ} (hha : IsHighlyAbundant n) (hne10 : n ≠ 10)
    (h5n : 5 ∣ n) (hA2 : partLt n 5 = 2) : False := by
  have hn := hha.1
  let e := n.factorization 5
  let B := partGt n 5
  have h5p : Nat.Prime 5 := by decide
  have he : 1 ≤ e := Nat.Prime.factorization_pos_of_dvd h5p hn.ne' h5n
  have hB_pos : 0 < B := partGt_pos n 5
  have hn_eq : n = 2 * 5 ^ e * B := by
    have := split_at_prime hn h5p h5n
    rwa [hA2] at this
  have hcop25 : Nat.Coprime 2 (5 ^ e) := (by decide : Nat.Coprime 2 5).pow_right e
  have hcop25B : Nat.Coprime (2 * 5 ^ e) B := by
    apply coprime_of_prime_bounds (c := 6)
    · intro q hq hd
      rcases hq.dvd_mul.mp hd with h1 | h2
      · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h1; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq h5p).mp (hq.dvd_of_dvd_pow h2); omega
    · intro q hq hd; have := prime_gt_of_dvd_partGt hq hd; omega
  by_cases he2 : 2 ≤ e
  · let m := 48 * 5 ^ (e - 2) * B
    have hm_pos : 0 < m := mul_pos (mul_pos (by decide) (pow_pos (by decide) _)) hB_pos
    have h5e : 5 ^ e = 25 * 5 ^ (e - 2) := by
      conv_lhs => rw [show e = (e - 2) + 2 by omega, pow_add]
      ring
    have hm_lt : m < n := by
      rw [hn_eq, h5e]
      dsimp only [m]
      nlinarith [pow_pos (by decide : 0 < 5) (e - 2)]
    have hcop48 : Nat.Coprime 48 (5 ^ (e - 2)) := (by decide : Nat.Coprime 48 5).pow_right _
    have hcop48B : Nat.Coprime (48 * 5 ^ (e - 2)) B := by
      apply coprime_of_prime_bounds (c := 6)
      · intro q hq hd
        rcases hq.dvd_mul.mp hd with h1 | h2
        · have : q ∣ 2 ^ 4 * 3 := h1
          rcases hq.dvd_mul.mp this with h2' | h3'
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow h2'); omega
          · have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp h3'; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq h5p).mp (hq.dvd_of_dvd_pow h2); omega
      · intro q hq hd; have := prime_gt_of_dvd_partGt hq hd; omega
    have hsig2 : sigma 2 = 3 := by decide
    have hsig48 : sigma 48 = 124 := by decide
    have hsig5e : sigma (5 ^ e) ≤ 31 * sigma (5 ^ (e - 2)) := by
      have h1 := sigma_prime_pow_succ h5p (e - 1)
      have h2 := sigma_prime_pow_succ h5p (e - 2)
      rw [show e - 1 + 1 = e by omega] at h1
      rw [show e - 2 + 1 = e - 1 by omega] at h2
      have hpos := one_le_sigma (pow_pos (by decide : 0 < 5) (e - 2))
      omega
    have hsig_ge : sigma n ≤ sigma m := by
      rw [hn_eq, sigma_mul_of_coprime hcop25B, sigma_mul_of_coprime hcop25, hsig2]
      dsimp only [m]
      rw [sigma_mul_of_coprime hcop48B, sigma_mul_of_coprime hcop48, hsig48]
      apply Nat.mul_le_mul_right
      omega
    have hlt := hha.2 m hm_pos hm_lt
    omega
  · have he1 : e = 1 := by omega
    rw [he1, pow_one] at hn_eq
    have hB1 : 1 < B := by omega
    let q := B.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqB : q ∣ B := Nat.minFac_dvd B
    have hq_gt5 : 5 < q := prime_gt_of_dvd_partGt hq hqB
    have hq7 : 7 ≤ q := by
      have : q ≠ 6 := by intro h; rw [h] at hq; exact absurd hq (by decide)
      omega
    have hqn : q ∣ n := dvd_trans hqB (by rw [hn_eq]; exact dvd_mul_left B (2 * 5))
    have hpart_q : partLt n q = 10 := by
      have hset : n.primeFactors.filter (· < q) = {2, 5} := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_primeFactors, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro ⟨⟨hrp, hrn, _⟩, hrlt⟩
          rw [hn_eq] at hrn
          rcases hrp.dvd_mul.mp hrn with h10 | hB
          · rcases hrp.dvd_mul.mp h10 with h2 | h5
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).mp h2)
            · exact Or.inr ((Nat.prime_dvd_prime_iff_eq hrp h5p).mp h5)
          · have hmin := Nat.minFac_le_of_dvd hrp.two_le hB
            omega
        · rintro (rfl | rfl)
          · exact ⟨⟨Nat.prime_two, by rw [hn_eq]; exact dvd_mul_of_dvd_left (dvd_mul_right 2 5) B,
              hn.ne'⟩, by omega⟩
          · exact ⟨⟨h5p, h5n, hn.ne'⟩, hq_gt5⟩
      have hfac2 : n.factorization 2 = 1 := by
        have h21 : (2 * 5).factorization 2 = 1 := by
          rw [Nat.factorization_mul (by decide) (by decide)]
          simp [Nat.Prime.factorization_self Nat.prime_two,
            Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 5)]
        have hB2 : B.factorization 2 = 0 :=
          Nat.factorization_eq_zero_of_not_dvd (fun h => by have := prime_gt_of_dvd_partGt Nat.prime_two h; omega)
        rw [hn_eq, Nat.factorization_mul (by decide) hB_pos.ne']
        simp only [Finsupp.coe_add, Pi.add_apply, h21, hB2, add_zero]
      have he1' : n.factorization 5 = 1 := he1
      unfold partLt
      rw [hset, Finset.prod_pair (by decide), hfac2, he1']
      decide
    let f := n.factorization q
    let B' := partGt n q
    have hf : 1 ≤ f := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
    have hB'_pos : 0 < B' := partGt_pos n q
    have hn_eqq : n = 10 * q ^ f * B' := by
      have := split_at_prime hn hq hqn
      rwa [hpart_q] at this
    have hcop10q : Nat.Coprime 10 (q ^ f) := by
      apply coprime_of_prime_bounds (c := 6)
      · intro r hr hd
        have : r ∣ 2 * 5 := hd
        rcases hr.dvd_mul.mp this with h2 | h5
        · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr h5p).mp h5; omega
      · intro r hr hd
        have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd); omega
    have hcop10qB : Nat.Coprime (10 * q ^ f) B' := by
      apply coprime_of_prime_bounds (c := q + 1)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h10 | hqf
        · have : r ∣ 2 * 5 := h10
          rcases hr.dvd_mul.mp this with h2 | h5
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h2; omega
          · have := (Nat.prime_dvd_prime_iff_eq hr h5p).mp h5; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqf); omega
      · intro r hr hd; have := prime_gt_of_dvd_partGt hr hd; omega
    have hsig10 : sigma 10 = 18 := by decide
    have hsigqf := sigma_prime_pow_le_mul hq f hf
    let t := (10 * q - 1) / 12
    have h12t_lt : 12 * t < 10 * q := by dsimp only [t]; omega
    have ht_lt_q : t < q := by omega
    have ht_pos : 0 < t := by dsimp only [t]; omega
    let m := (12 * t) * q ^ (f - 1) * B'
    have hm_pos : 0 < m := mul_pos (mul_pos (mul_pos (by decide) ht_pos) (pow_pos hq.pos _)) hB'_pos
    have hqf_eq : q ^ f = q * q ^ (f - 1) := by
      conv_lhs => rw [show f = (f - 1) + 1 by omega, pow_succ']
    have hm_lt : m < n := by
      rw [hn_eqq, hqf_eq]
      dsimp only [m]
      have h1 : 12 * t * q ^ (f - 1) < 10 * q * q ^ (f - 1) :=
        Nat.mul_lt_mul_of_pos_right h12t_lt (pow_pos hq.pos _)
      have h2 := Nat.mul_lt_mul_of_pos_right h1 hB'_pos
      have : 10 * (q * q ^ (f - 1)) * B' = 10 * q * q ^ (f - 1) * B' := by ring
      omega
    have hcop12tq : Nat.Coprime (12 * t) (q ^ (f - 1)) := by
      apply coprime_of_prime_bounds (c := q)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h12 | ht
        · have : r ∣ 2 ^ 2 * 3 := h12
          rcases hr.dvd_mul.mp this with h2 | h3
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2); omega
          · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3; omega
        · exact lt_of_le_of_lt (Nat.le_of_dvd ht_pos ht) ht_lt_q
      · intro r hr hd
        have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hd); omega
    have hcop12tqB : Nat.Coprime (12 * t * q ^ (f - 1)) B' := by
      apply coprime_of_prime_bounds (c := q + 1)
      · intro r hr hd
        rcases hr.dvd_mul.mp hd with h12t | hqf
        · rcases hr.dvd_mul.mp h12t with h12 | ht
          · have : r ∣ 2 ^ 2 * 3 := h12
            rcases hr.dvd_mul.mp this with h2 | h3
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h2); omega
            · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp h3; omega
          · have := Nat.le_of_dvd ht_pos ht; omega
        · have := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hqf); omega
      · intro r hr hd; have := prime_gt_of_dvd_partGt hr hd; omega
    have hsig12t_ge : 18 * (q + 1) ≤ sigma (12 * t) := by
      by_cases hq7' : q = 7
      · have h12t60 : 12 * t = 60 := by dsimp only [t]; omega
        rw [h12t60, hq7']
        decide
      · have hq9 : 9 ≤ q := by
          have : q ≠ 8 := by intro h; rw [h] at hq; exact absurd hq (by decide)
          omega
        have h12t_lb : 10 * q - 12 ≤ 12 * t := by dsimp only [t]; omega
        have hsig12 : sigma 12 = 28 := by decide
        have hge : t * sigma 12 ≤ sigma (12 * t) := sigma_mul_ge ht_pos
        rw [hsig12] at hge
        omega
    have hsig_ge : sigma n ≤ sigma m := by
      rw [hn_eqq, sigma_mul_of_coprime hcop10qB, sigma_mul_of_coprime hcop10q, hsig10]
      dsimp only [m]
      rw [sigma_mul_of_coprime hcop12tqB, sigma_mul_of_coprime hcop12tq]
      apply Nat.mul_le_mul_right
      calc 18 * sigma (q ^ f)
          ≤ 18 * ((q + 1) * sigma (q ^ (f - 1))) := Nat.mul_le_mul_left _ hsigqf
        _ = (18 * (q + 1)) * sigma (q ^ (f - 1)) := by ring
        _ ≤ sigma (12 * t) * sigma (q ^ (f - 1)) := Nat.mul_le_mul_right _ hsig12t_ge
    have hlt := hha.2 m hm_pos hm_lt
    omega

theorem main :
    ∀ n : ℕ, IsHighlyAbundant n → n ≠ 3 → n ≠ 10 → IsPractical n := by
  intro n hha hne3 hne10
  by_contra hnp
  have hnst : ¬ stewart n := fun hst => hnp (stewart_practical hst)
  unfold stewart at hnst
  push Not at hnst
  obtain ⟨p, hp, hpn, hgap⟩ := hnst hha.1
  by_cases h13 : partLt n p = 1 ∧ p = 3
  · exact no_odd_ha_gt_3 hha hne3 (h13.2 ▸ hpn) (h13.2 ▸ h13.1)
  · by_cases h25 : partLt n p = 2 ∧ p = 5
    · exact no_10_ha_gt_10 hha hne10 (h25.2 ▸ hpn) (h25.2 ▸ h25.1)
    · obtain ⟨k, hk_pos, hk_lt, hksig⟩ :=
        exists_good_k (partLt_pos n p) hp (by omega) h13 h25
      exact contra_of_replace hha hp hpn hk_pos hk_lt hksig

end OMA.P_oeis_a030057

theorem OMA.solution : type_of% @OMA.S_oeis_a030057.main :=
  OMA.P_oeis_a030057.main
