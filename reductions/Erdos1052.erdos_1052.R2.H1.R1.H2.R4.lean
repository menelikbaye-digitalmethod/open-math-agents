import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1

/-!
# Core-complexity decomposition of the simple-shift contribution to the repeated odd core

Reduction of `Erdos1052.erdos_1052.R2.H1.R1.H2` (uniform bound on `gcd(c, prod_{p in S} (p + 1))`
for unitary perfect numbers `n` with at least four simple odd prime factors).

Credit: @Narden91.

We decompose by the cardinality of the repeated odd prime set `R` of `n` and prove unconditionally:
1. Exact 2-adic budget bound `S.card + R.card <= n.factorization 2 + 1`, yielding
   `4 <= n.factorization 2` when `R.card = 1` and `5 <= n.factorization 2` when `2 <= R.card`.
2. Empty repeated core (`R.card = 0`): `c = 1`, so `gcd(c, prod_{p in S} (p + 1)) = 1`.
3. Single repeated odd prime (`R = {q}`, `c = q ^ k` with `k >= 2`):
   - Exact `q`-adic valuation conservation:
     `(2 ^ a + 1).factorization q + sum_{p in S} (p + 1).factorization q = k`.
   - Exact collapse of the simple-shift gcd to a single prime power:
     `gcd(c, prod_{p in S} (p + 1)) = q ^ (sum_{p in S} (p + 1).factorization q)`.
   - Odd-squarefreeness of `1 + q ^ k` and forced simple-prime membership plus seed exclusion
     `r in S` and `not (r | 2 ^ a + 1)` for every odd prime `r | 1 + q ^ k`.
4. Multi-prime repeated odd core (`2 <= R.card`):
   - Strengthened 2-adic lower bound `5 <= n.factorization 2`.
   - Exact stripping of powers of 2, Mersenne primes, and core-coprime shifts from the gcd,
     reducing `gcd(c, prod_{p in S} (p + 1))` to
     `gcd(c, prod_{p in S, not Coprime c (ordCompl[2] (p + 1))} ordCompl[2] (p + 1))`.

This reduces the target to two structurally distinct regimes:
- `H1`: single repeated odd prime power (`R = {q}`) with exact `q`-adic conservation and
  odd-squarefreeness constraints.
- `H2`: multi-prime repeated odd core (`2 <= R.card`, `5 <= n.factorization 2`) with
  core-coupled odd-part shifts.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R2

private lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

private lemma factorization_prod_primes {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (r : ℕ) :
    (∏ p ∈ S, p).factorization r = if r ∈ S then 1 else 0 := by
  rw [factorization_prod_apply S (fun p => p) (fun p hp => (hS p hp).ne_zero) r]
  have hcongr : ∑ p ∈ S, p.factorization r = ∑ p ∈ S, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hS p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq S r (fun _ => (1 : ℕ))]

private lemma prod_one_add_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [← sum_udiv_eq_prod hpos.ne']
  exact hsum

private lemma two_adic_budget {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card +
      (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)).card ≤
      n.factorization 2 + 1 := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let T := n.primeFactors.erase 2
  have hpos : 0 < n := hn.2
  have hbal := prod_one_add_eq_two_mul hn
  have hT_eq : T = S ∪ R := by
    ext p
    simp only [T, S, R, Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
    tauto
  have hdisj : Disjoint S R := by
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    exact (Finset.mem_filter.mp hq).2.2 (Finset.mem_filter.mp hp).2.2
  have hcard : S.card + R.card = T.card := by
    rw [hT_eq, Finset.card_union_of_disjoint hdisj]
  have hdvd : (∏ p ∈ T, (1 + p ^ n.factorization p)) ∣ 2 * n := by
    rw [← hbal]
    exact Finset.prod_dvd_prod_of_subset T n.primeFactors _ (Finset.erase_subset 2 _)
  have hTne : (∏ p ∈ T, (1 + p ^ n.factorization p)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p _ => by positivity
  have h2n : 2 * n ≠ 0 := by omega
  have hle_fac := (Nat.factorization_le_iff_dvd hTne h2n).mpr hdvd 2
  have hrhs : (2 * n).factorization 2 = n.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hlhs : T.card ≤ (∏ p ∈ T, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [factorization_prod_apply T (fun p => 1 + p ^ n.factorization p)
      (fun p _ => by positivity) 2]
    calc
      T.card = ∑ _p ∈ T, 1 := by simp
      _ ≤ ∑ p ∈ T, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_mem : p ∈ n.primeFactors := Finset.mem_of_mem_erase hp
        have hp_ne2 : p ≠ 2 := (Finset.mem_erase.mp hp).1
        have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
        have hodd : Odd (p ^ n.factorization p) := (hp_prime.odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨m, hm⟩ := hodd
          exact ⟨m + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  change S.card + R.card ≤ n.factorization 2 + 1
  omega

private lemma single_core_balance {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let k := n.factorization q
    q.Prime ∧ q ≠ 2 ∧ 2 ≤ k ∧
    (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let a := n.factorization 2
  let k := n.factorization q
  have hpos : 0 < n := hn.2
  have hqR : q ∈ R := by
    change q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    rw [hR]
    exact Finset.mem_singleton_self q
  obtain ⟨hq_pf, hq_ne2, hq_ne1⟩ := Finset.mem_filter.mp hqR
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors hq_pf
  have hq_pos : 1 ≤ k := hq_prime.factorization_pos_of_dvd hpos.ne'
    (Nat.dvd_of_mem_primeFactors hq_pf)
  have hk2 : 2 ≤ k := by omega
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hpf_eq : n.primeFactors = insert 2 (insert q S) := by
    ext p
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization p = 1
        · exact Or.inr (Or.inr ⟨hp, h2, h1⟩)
        · have hpR : p ∈ R := Finset.mem_filter.mpr ⟨hp, h2, h1⟩
          have hpq : p = q := Finset.mem_singleton.mp (hR ▸ hpR)
          exact Or.inr (Or.inl hpq)
    · rintro (rfl | rfl | ⟨hp, -, -⟩)
      · exact h2_pf
      · exact hq_pf
      · exact hp
  have h2_not_mem : 2 ∉ insert q S := by
    simp only [Finset.mem_insert, S, Finset.mem_filter]
    rintro (h | ⟨-, h, -⟩)
    · exact hq_ne2 h.symm
    · exact h rfl
  have hq_not_mem : q ∉ S := by
    simp only [S, Finset.mem_filter]
    rintro ⟨-, -, h1⟩
    exact hq_ne1 h1
  have hbal := prod_one_add_eq_two_mul hn
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_self hpos.ne').symm
  have hS_prod : ∏ p ∈ S, p ^ n.factorization p = ∏ p ∈ S, p := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hS_shift : ∏ p ∈ S, (1 + p ^ n.factorization p) = ∏ p ∈ S, (p + 1) := by
    refine Finset.prod_congr rfl fun p hp => ?_
    rw [(Finset.mem_filter.mp hp).2.2, pow_one, add_comm]
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_shift] at hbal
  rw [hpf_eq, Finset.prod_insert h2_not_mem, Finset.prod_insert hq_not_mem, hS_prod] at hn_eq
  refine ⟨hq_prime, hq_ne2, hk2, ?_⟩
  have hbal' : (1 + 2 ^ a) * ((1 + q ^ k) * ∏ p ∈ S, (p + 1)) =
      2 * (2 ^ a * (q ^ k * ∏ p ∈ S, p)) :=
    hbal.trans (congrArg (2 * ·) hn_eq)
  change (2 ^ a + 1) * (1 + q ^ k) * ∏ p ∈ S, (p + 1) =
      2 ^ (a + 1) * q ^ k * ∏ p ∈ S, p
  rw [add_comm (2 ^ a) 1, pow_succ]
  linarith

private lemma single_core_valuations {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let a := n.factorization 2
    let k := n.factorization q
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) ∧
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let a := n.factorization 2
  let k := n.factorization q
  obtain ⟨hq_prime, hq_ne2, hk2, hbal⟩ := single_core_balance hn hR ha
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hq_not_S : q ∉ S := by
    intro hqS
    have h1 := (Finset.mem_filter.mp hqS).2.2
    omega
  have hne1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hne2 : 1 + q ^ k ≠ 0 := by positivity
  have hne3 : (∏ p ∈ S, (p + 1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hne4 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne5 : q ^ k ≠ 0 := pow_ne_zero _ hq_prime.ne_zero
  have hne6 : (∏ p ∈ S, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hS_prime p hp).ne_zero
  have hval_eq : ∀ r : ℕ,
      (2 ^ a + 1).factorization r + (1 + q ^ k).factorization r +
        ∑ p ∈ S, (p + 1).factorization r =
      (2 ^ (a + 1)).factorization r + (q ^ k).factorization r +
        (∏ p ∈ S, p).factorization r := by
    intro r
    have h := congrArg (fun m : ℕ => m.factorization r) hbal
    rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2,
      Nat.factorization_mul (mul_ne_zero hne4 hne5) hne6,
      Nat.factorization_mul hne4 hne5,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      factorization_prod_apply S (fun p => p + 1) (fun _ _ => by positivity) r] at h
    exact h
  have hq_not_dvd_shift : ¬ q ∣ 1 + q ^ k := by
    intro hd
    have hq_dvd_pow : q ∣ q ^ k := dvd_pow_self q (by omega)
    exact hq_prime.not_dvd_one ((Nat.dvd_add_iff_left hq_dvd_pow).mpr hd)
  have hq_bal : (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k := by
    have hv := hval_eq q
    rw [Nat.factorization_eq_zero_of_not_dvd hq_not_dvd_shift, add_zero,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hq_ne2, zero_add,
      hq_prime.factorization_pow, Finsupp.single_eq_same,
      factorization_prod_primes hS_prime q, if_neg hq_not_S, add_zero] at hv
    exact hv
  have hodd_bal : ∀ r : ℕ, r.Prime → r ≠ 2 → r ≠ q →
      (2 ^ a + 1).factorization r + (1 + q ^ k).factorization r +
        ∑ p ∈ S, (p + 1).factorization r = if r ∈ S then 1 else 0 := by
    intro r _ hr2 hrq
    have hv := hval_eq r
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr2, zero_add,
      hq_prime.factorization_pow, Finsupp.single_eq_of_ne hrq, zero_add,
      factorization_prod_primes hS_prime r] at hv
    exact hv
  refine ⟨hq_bal, ?_, ?_⟩
  · intro r hr hr2 hsq
    have hrq : r ≠ q := by
      rintro rfl
      exact hq_not_dvd_shift ((dvd_pow_self r (by norm_num : 2 ≠ 0)).trans hsq)
    have h2le : 2 ≤ (1 + q ^ k).factorization r := by
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) hne2).mpr hsq r
      rw [hr.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    have hv := hodd_bal r hr hr2 hrq
    split_ifs at hv <;> omega
  · intro r hr hr2 hrdvd
    have hrq : r ≠ q := by
      rintro rfl
      exact hq_not_dvd_shift hrdvd
    have h1le : 1 ≤ (1 + q ^ k).factorization r :=
      (hr.dvd_iff_one_le_factorization hne2).mp hrdvd
    have hv := hodd_bal r hr hr2 hrq
    have hrS : r ∈ S := by
      by_contra hnot
      rw [if_neg hnot] at hv
      omega
    rw [if_pos hrS] at hv
    have hzero : (2 ^ a + 1).factorization r = 0 := by omega
    refine ⟨hrS, fun hd => ?_⟩
    have := (hr.dvd_iff_one_le_factorization hne1).mp hd
    omega

private lemma gcd_single_core_eq {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hR : n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) = {q})
    (ha : 1 ≤ n.factorization 2) :
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    Nat.gcd c (∏ p ∈ S, (p + 1)) = q ^ (∑ p ∈ S, (p + 1).factorization q) := by
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  let P := ∏ p ∈ S, (p + 1)
  obtain ⟨hq_prime, -, -, -⟩ := single_core_balance hn hR ha
  obtain ⟨hq_bal, -, -⟩ := single_core_valuations hn hR ha
  have hc_eq : c = q ^ n.factorization q := by
    change (∏ p ∈ R, p ^ n.factorization p) = q ^ n.factorization q
    rw [show R = {q} from hR, Finset.prod_singleton]
  have hc_ne : c ≠ 0 := by rw [hc_eq]; exact pow_ne_zero _ hq_prime.ne_zero
  have hP_ne : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hg_ne : Nat.gcd c P ≠ 0 := (Nat.gcd_pos_of_pos_left P (Nat.pos_of_ne_zero hc_ne)).ne'
  have he_ne : q ^ (∑ p ∈ S, (p + 1).factorization q) ≠ 0 := pow_ne_zero _ hq_prime.ne_zero
  refine Nat.eq_of_factorization_eq hg_ne he_ne fun r => ?_
  rw [Nat.factorization_gcd hc_ne hP_ne, Finsupp.inf_apply, hc_eq,
    hq_prime.factorization_pow, hq_prime.factorization_pow]
  by_cases hr : r = q
  · subst hr
    rw [Finsupp.single_eq_same, Finsupp.single_eq_same,
      factorization_prod_apply S (fun p => p + 1) (fun _ _ => by positivity) r]
    change (2 ^ n.factorization 2 + 1).factorization r + ∑ p ∈ S, (p + 1).factorization r =
        n.factorization r at hq_bal
    exact Nat.min_eq_right (by omega)
  · rw [Finsupp.single_eq_of_ne hr, Finsupp.single_eq_of_ne hr, Nat.zero_min]

private lemma gcd_odd_strip_coprime {c : ℕ} (hc_odd : Odd c) (S : Finset ℕ) :
    Nat.gcd c (∏ p ∈ S, (p + 1)) =
      Nat.gcd c (∏ p ∈ S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1))),
        ordCompl[2] (p + 1)) := by
  have hsplit : ∏ p ∈ S, (p + 1) =
      (∏ p ∈ S, ordProj[2] (p + 1)) * ∏ p ∈ S, ordCompl[2] (p + 1) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun p _ => (Nat.ordProj_mul_ordCompl_eq_self (p + 1) 2).symm
  have hcop2 : Nat.Coprime c (∏ p ∈ S, ordProj[2] (p + 1)) := by
    refine Nat.Coprime.prod_right fun p _ => ?_
    exact (Nat.coprime_two_right.mpr hc_odd).pow_right _
  rw [hsplit, Nat.gcd_comm c, hcop2.symm.gcd_mul_left_cancel, Nat.gcd_comm]
  have hpart := (Finset.prod_filter_mul_prod_filter_not S
    (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1))) (fun p => ordCompl[2] (p + 1))).symm
  rw [hpart]
  have hcop_rest : Nat.Coprime c
      (∏ p ∈ S.filter (fun p => ¬ ¬ Nat.Coprime c (ordCompl[2] (p + 1))),
        ordCompl[2] (p + 1)) := by
    refine Nat.Coprime.prod_right fun p hp => ?_
    exact not_not.mp (Finset.mem_filter.mp hp).2
  rw [Nat.gcd_comm c, hcop_rest.symm.gcd_mul_right_cancel, Nat.gcd_comm]

/-- Single repeated odd prime regime: when `n` has a unique repeated odd prime `q`
(with `1 + q ^ k` odd-squarefree and exact `q`-adic conservation), uniformly bound the
simple-shift `q`-power `q ^ (∑ p ∈ S, (p + 1).factorization q)`. -/
def H1 : Prop :=
  ∃ B₁ : ℕ, ∀ n q : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let k := n.factorization q
    4 ≤ S.card → R = {q} → 4 ≤ a → q.Prime → q ≠ 2 → 2 ≤ k →
    (∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ^ 2 ∣ 1 + q ^ k) →
    (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ 1 + q ^ k → r ∈ S ∧ ¬ r ∣ 2 ^ a + 1) →
    (2 ^ a + 1).factorization q + ∑ p ∈ S, (p + 1).factorization q = k →
    q ^ (∑ p ∈ S, (p + 1).factorization q) ≤ B₁

/-- Multi-prime repeated odd core regime: when `n` has at least two distinct repeated odd
primes (forcing `5 ≤ n.factorization 2`), uniformly bound the core-coupled odd-part shift gcd. -/
def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    Nat.gcd c (∏ p ∈ S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1))),
      ordCompl[2] (p + 1)) ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨B₁, hB₁⟩ := h1
  obtain ⟨B₂, hB₂⟩ := h2
  refine ⟨max 1 (max B₁ B₂), fun n hn hS4 => ?_⟩
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  let c := ∏ p ∈ R, p ^ n.factorization p
  change 4 ≤ S.card at hS4
  change Nat.gcd c (∏ p ∈ S, (p + 1)) ≤ max 1 (max B₁ B₂)
  have hbud : S.card + R.card ≤ n.factorization 2 + 1 := two_adic_budget hn
  by_cases hR0 : R.card = 0
  · have hRemp : R = ∅ := Finset.card_eq_zero.mp hR0
    have hc1 : c = 1 := by simp [c, hRemp]
    rw [hc1, Nat.gcd_one_left]
    exact le_max_left 1 _
  · by_cases hR1 : R.card = 1
    · obtain ⟨q, hRq⟩ := Finset.card_eq_one.mp hR1
      have ha4 : 4 ≤ n.factorization 2 := by omega
      obtain ⟨hq_prime, hq_ne2, hk2, -⟩ := single_core_balance hn hRq (by omega)
      obtain ⟨hq_bal, hsqfree, hforced⟩ := single_core_valuations hn hRq (by omega)
      have hgcd_eq := gcd_single_core_eq hn hRq (by omega)
      change Nat.gcd c (∏ p ∈ S, (p + 1)) = q ^ (∑ p ∈ S, (p + 1).factorization q) at hgcd_eq
      rw [hgcd_eq]
      exact (hB₁ n q hn hS4 hRq ha4 hq_prime hq_ne2 hk2 hsqfree hforced hq_bal).trans
        ((le_max_left B₁ B₂).trans (le_max_right 1 _))
    · have hR2 : 2 ≤ R.card := by omega
      have ha5 : 5 ≤ n.factorization 2 := by omega
      have hc_odd : Odd c := by
        dsimp only [c]
        exact Finset.prod_induction _ Odd (fun _ _ ha hb => ha.mul hb) odd_one fun p hp => by
          obtain ⟨hp_pf, hp_ne2, -⟩ := Finset.mem_filter.mp hp
          exact ((Nat.prime_of_mem_primeFactors hp_pf).odd_of_ne_two hp_ne2).pow
      rw [gcd_odd_strip_coprime hc_odd S]
      exact (hB₂ n hn hS4 hR2 ha5).trans ((le_max_right B₁ B₂).trans (le_max_right 1 _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4
