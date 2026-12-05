import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1

/-!
# Seed-kernel coprimality dichotomy for the non-admissible family of Erdos 1052 R1.H2.R1.H1

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H1` (uniform bound on `padicValNat 2 n` over
unitary perfect numbers whose repeated odd prime set `S` is not admissible).

Credit: @Narden91.

Let `a = padicValNat 2 n` and `S = {p | p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n}` be the repeated odd prime
set of `n`, with repeated odd core `c = ∏ z ∈ S, z ^ n.factorization z` and simple odd prime set
`P = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)`.
We prove unconditionally inside `main`:
1. `1 ≤ a` (Subbarao-Warren Theorem 1) and `S.Nonempty` (from `¬ Squarefree (n / 2 ^ a)`).
2. Unitary balance equation split into seed, repeated core, and simple odd primes:
   `(2 ^ a + 1) * (∏ z ∈ S, (1 + z ^ v_z)) * (∏ p ∈ P, (1 + p))
      = 2 ^ (a + 1) * c * (∏ p ∈ P, p)`.
3. Exact non-core odd-prime valuation law: for every odd prime `r ∉ S`,
   `(2 ^ a + 1).factorization r + (∏ z ∈ S, (1 + z ^ v_z)).factorization r +
      ∑ p ∈ P, (1 + p).factorization r = if r ∈ P then 1 else 0`.
4. Exact seed-kernel coprimality dichotomy on `∃ z ∈ S, z ∣ 2 ^ a + 1`:
   - `H1` (seed-coupled kernel): some repeated odd prime `z ∈ S` divides `2 ^ a + 1`, which
     unconditionally forces `Even (orderOf (2 : ZMod z))`, `d ∣ a`, and `Odd (a / d)` for the
     half-order `d = orderOf (2 : ZMod z) / 2` (with `0 < d`).
   - `H2` (seed-decoupled kernel): no `z ∈ S` divides `2 ^ a + 1` (`Nat.Coprime c (2 ^ a + 1)`),
     which unconditionally forces:
     (i) `Squarefree (2 ^ a + 1)`,
     (ii) every prime dividing `2 ^ a + 1` is a simple odd prime of `n` (`n.factorization p = 1`),
     (iii) `c ∣ (∏ z ∈ S, (1 + z ^ n.factorization z)) * (∏ p ∈ P, (1 + p))`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3

open scoped BigOperators
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1

private lemma factorization_prod_apply {α : Type*} (s : Finset α) (f : α → ℕ)
    (hf : ∀ x ∈ s, f x ≠ 0) (q : ℕ) :
    (∏ x ∈ s, f x).factorization q = ∑ x ∈ s, (f x).factorization q := by
  rw [Nat.factorization_prod hf, Finsupp.finsetSum_apply]

private lemma factorization_prod_primes {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (r : ℕ) :
    (∏ p ∈ P, p).factorization r = if r ∈ P then 1 else 0 := by
  rw [factorization_prod_apply P (fun p => p) (fun p hp => (hP p hp).ne_zero) r]
  have hcongr : ∑ p ∈ P, p.factorization r = ∑ p ∈ P, if r = p then 1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [(hP p hp).factorization, Finsupp.single_apply]
    by_cases h : p = r
    · subst h; simp
    · simp [h, Ne.symm h]
  rw [hcongr, Finset.sum_ite_eq P r (fun _ => (1 : ℕ))]

private lemma even_of_isUnitaryPerfect {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    1 ≤ padicValNat 2 n := by
  have hpos : 0 < n := hn.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hfac_eq : n.factorization 2 = padicValNat 2 n :=
    Nat.factorization_def n Nat.prime_two
  by_contra h0
  have hf2 : n.factorization 2 = 0 := by omega
  have h2_not_dvd : ¬ 2 ∣ n := by
    intro hd
    have := (Nat.prime_two.dvd_iff_one_le_factorization hpos.ne').mp hd
    omega
  have h2_not_pf : 2 ∉ n.primeFactors := fun h => h2_not_dvd (Nat.dvd_of_mem_primeFactors h)
  have hne : n ≠ 1 := by
    rintro rfl
    simp [Erdos1052.IsUnitaryPerfect, Erdos1052.properUnitaryDivisors] at hn
  have hpf_ne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hcard1 : 1 ≤ n.primeFactors.card := Finset.card_pos.mpr hpf_ne
  have hv_lhs : n.primeFactors.card ≤
      (∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p)).factorization 2 := by
    rw [factorization_prod_apply n.primeFactors (fun p => 1 + p ^ n.factorization p)
      (fun _ _ => by positivity) 2]
    calc
      n.primeFactors.card = ∑ _p ∈ n.primeFactors, 1 := by simp
      _ ≤ ∑ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization 2 := by
        refine Finset.sum_le_sum fun p hp => ?_
        have hp_ne2 : p ≠ 2 := fun h2 => h2_not_pf (h2 ▸ hp)
        have hodd : Odd (p ^ n.factorization p) :=
          ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp_ne2).pow
        have heven : 2 ∣ 1 + p ^ n.factorization p := by
          obtain ⟨t, ht⟩ := hodd
          exact ⟨t + 1, by omega⟩
        exact (Nat.prime_two.dvd_iff_one_le_factorization (by positivity)).mp heven
  have hv_rhs : (2 * n).factorization 2 = 1 := by
    rw [Nat.factorization_mul two_ne_zero hpos.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, hf2, add_zero]
  rw [hbal, hv_rhs] at hv_lhs
  have hcard_eq1 : n.primeFactors.card = 1 := by omega
  obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcard_eq1
  have hn_eq : n = q ^ n.factorization q := by
    have hself := (prod_primeFactors_pow_self hpos.ne').symm
    rw [hq_eq, Finset.prod_singleton] at hself
    exact hself
  rw [hq_eq, Finset.prod_singleton, ← hn_eq] at hbal
  omega

private lemma half_order_of_dvd_two_pow_add_one {a z : ℕ} (ha : 0 < a) (hz : z.Prime)
    (hz2 : z ≠ 2) (hdvd : z ∣ 2 ^ a + 1) :
    let d := orderOf (2 : ZMod z) / 2
    0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ a ∧ Odd (a / d) := by
  let : Fact z.Prime := ⟨hz⟩
  let k := orderOf (2 : ZMod z)
  have h2ne : (2 : ZMod z) ≠ 0 := by
    intro h
    have hzd : z ∣ 2 := (ZMod.natCast_eq_zero_iff 2 z).mp (by simpa using h)
    exact hz2 (((Nat.dvd_prime Nat.prime_two).mp hzd).resolve_left hz.ne_one)
  have hneg1 : (-1 : ZMod z) ≠ 1 := by
    intro h
    apply h2ne
    linear_combination -h
  have hpow : (2 : ZMod z) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ z).mpr hdvd
    push_cast at h0
    linear_combination h0
  have hdbl : k ∣ 2 * a := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 a, pow_mul, hpow]
    norm_num)
  have hndvd : ¬ k ∣ a := fun h => hneg1 (hpow.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have hkpos : 0 < k := Nat.pos_of_dvd_of_pos hdbl (by omega)
  have hkeven : Even k := by
    by_contra hnot
    have hcop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hnot)
    exact hndvd (hcop.dvd_of_dvd_mul_left hdbl)
  let d := k / 2
  have hkd : k = 2 * d := by obtain ⟨u, hu⟩ := hkeven; dsimp [d]; omega
  have hdpos : 0 < d := by omega
  have hda : d ∣ a := by
    rw [hkd] at hdbl
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hdbl
  have hqodd : Odd (a / d) := by
    by_contra hnot
    obtain ⟨t, ht⟩ := Nat.not_odd_iff_even.mp hnot
    have haeq : a = k * t := by
      have hmul := Nat.mul_div_cancel' hda
      rw [ht] at hmul
      rw [hkd, ← hmul]
      ring
    exact hndvd ⟨t, haeq⟩
  exact ⟨hdpos, hkeven, hda, hqodd⟩

private lemma split_unitary_balance {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    let a := padicValNat 2 n
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let c := ∏ z ∈ S, z ^ n.factorization z
    let σ := ∏ z ∈ S, (1 + z ^ n.factorization z)
    (2 ^ a + 1) * σ * ∏ p ∈ P, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ P, p := by
  let a := padicValNat 2 n
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let c := ∏ z ∈ S, z ^ n.factorization z
  let σ := ∏ z ∈ S, (1 + z ^ n.factorization z)
  have hpos : 0 < n := hn.2
  have ha1 : 1 ≤ a := even_of_isUnitaryPerfect hn
  have hfac2 : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2_pf : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hS_eq : S = n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) := by
    ext p
    rw [hS, Finset.mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨hp, hp2, hsq⟩
      have hdvd : p ∣ n := (dvd_pow_self p two_ne_zero).trans hsq
      have h2le : 2 ≤ n.factorization p := (hp.pow_dvd_iff_le_factorization hpos.ne').mp hsq
      exact ⟨⟨hp, hdvd, hpos.ne'⟩, hp2, by omega⟩
    · rintro ⟨⟨hp, hdvd, _⟩, hp2, hne1⟩
      have h1le : 1 ≤ n.factorization p := hp.factorization_pos_of_dvd hpos.ne' hdvd
      have h2le : 2 ≤ n.factorization p := by omega
      exact ⟨hp, hp2, (hp.pow_dvd_iff_le_factorization hpos.ne').mpr h2le⟩
  have hpf_eq : n.primeFactors = insert 2 (S ∪ P) := by
    ext p
    rw [Finset.mem_insert, Finset.mem_union, hS_eq, Finset.mem_filter, Finset.mem_filter]
    constructor
    · intro hp
      by_cases h2 : p = 2
      · exact Or.inl h2
      · by_cases h1 : n.factorization p = 1
        · exact Or.inr (Or.inr ⟨hp, h2, h1⟩)
        · exact Or.inr (Or.inl ⟨hp, h2, h1⟩)
    · rintro (rfl | ⟨hp, -, -⟩ | ⟨hp, -, -⟩)
      · exact h2_pf
      · exact hp
      · exact hp
  have h2_not : 2 ∉ S ∪ P := by
    rw [Finset.mem_union, hS_eq, Finset.mem_filter, Finset.mem_filter]
    rintro (⟨-, h, -⟩ | ⟨-, h, -⟩) <;> exact h rfl
  have hdisj : Disjoint S P := by
    rw [hS_eq]
    refine Finset.disjoint_left.mpr fun p h1 h2 => ?_
    exact (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.2
  have hbal : ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
    obtain ⟨_, hsum⟩ := sum_udiv_of_isUnitaryPerfect hn
    rw [← sum_udiv_eq_prod hpos.ne']
    exact hsum
  have hn_eq : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (prod_primeFactors_pow_self hpos.ne').symm
  have hP_prod : ∏ p ∈ P, p ^ n.factorization p = ∏ p ∈ P, p :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  have hP_shift : ∏ p ∈ P, (1 + p ^ n.factorization p) = ∏ p ∈ P, (1 + p) :=
    Finset.prod_congr rfl fun p hp => by rw [(Finset.mem_filter.mp hp).2.2, pow_one]
  rw [hpf_eq, Finset.prod_insert h2_not, Finset.prod_union hdisj, hP_shift, hfac2] at hbal
  rw [hpf_eq, Finset.prod_insert h2_not, Finset.prod_union hdisj, hP_prod, hfac2] at hn_eq
  have hbal' : (1 + 2 ^ a) * (σ * ∏ p ∈ P, (1 + p)) = 2 * (2 ^ a * (c * ∏ p ∈ P, p)) :=
    hbal.trans (congrArg (2 * ·) hn_eq)
  change (2 ^ a + 1) * σ * ∏ p ∈ P, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ P, p
  rw [add_comm (2 ^ a) 1, pow_succ]
  linarith

private lemma seed_decoupled_properties {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hdec : ∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) :
    let a := padicValNat 2 n
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let c := ∏ z ∈ S, z ^ n.factorization z
    let σ := ∏ z ∈ S, (1 + z ^ n.factorization z)
    Squarefree (2 ^ a + 1) ∧
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ a + 1 → n.factorization p = 1) ∧
    c ∣ σ * ∏ p ∈ P, (1 + p) := by
  let a := padicValNat 2 n
  let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let c := ∏ z ∈ S, z ^ n.factorization z
  let σ := ∏ z ∈ S, (1 + z ^ n.factorization z)
  have ha1 : 1 ≤ a := even_of_isUnitaryPerfect hn
  have hbal := split_unitary_balance hn hS
  change (2 ^ a + 1) * σ * ∏ p ∈ P, (1 + p) = 2 ^ (a + 1) * c * ∏ p ∈ P, p at hbal
  have hS_prime : ∀ z ∈ S, z.Prime := fun z hz => ((hS z).mp hz).1
  have hP_prime : ∀ p ∈ P, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1
  have hcop : Nat.Coprime c (2 ^ a + 1) := by
    refine Nat.Coprime.prod_left fun z hz => ?_
    exact ((hS_prime z hz).coprime_iff_not_dvd.mpr (hdec z hz)).pow_left _
  have h2_ndvd_seed : ¬ 2 ∣ 2 ^ a + 1 := by
    intro hd
    have h2pow : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_iff_right h2pow).mpr hd)
  have hne1 : 2 ^ a + 1 ≠ 0 := by positivity
  have hne2 : σ ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hne3 : (∏ p ∈ P, (1 + p)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by positivity
  have hne4 : 2 ^ (a + 1) ≠ 0 := pow_ne_zero _ two_ne_zero
  have hne5 : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun z hz => pow_ne_zero _ (hS_prime z hz).ne_zero
  have hne6 : (∏ p ∈ P, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => (hP_prime p hp).ne_zero
  have hval_noncore : ∀ r : ℕ, r.Prime → r ≠ 2 → ¬ r ∣ c →
      (2 ^ a + 1).factorization r + σ.factorization r + ∑ p ∈ P, (1 + p).factorization r =
        if r ∈ P then 1 else 0 := by
    intro r _ hr2 hrc
    have h := congrArg (fun m : ℕ => m.factorization r) hbal
    rw [Nat.factorization_mul (mul_ne_zero hne1 hne2) hne3,
      Nat.factorization_mul hne1 hne2,
      Nat.factorization_mul (mul_ne_zero hne4 hne5) hne6,
      Nat.factorization_mul hne4 hne5,
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      factorization_prod_apply P (fun p => 1 + p) (fun _ _ => by positivity) r,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hr2, zero_add,
      Nat.factorization_eq_zero_of_not_dvd hrc, zero_add,
      factorization_prod_primes hP_prime r] at h
    exact h
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.squarefree_iff_prime_squarefree]
    intro r hr hsq
    have hr_dvd : r ∣ 2 ^ a + 1 := (dvd_mul_right r r).trans hsq
    have hr2 : r ≠ 2 := fun h2 => h2_ndvd_seed (h2 ▸ hr_dvd)
    have hrc : ¬ r ∣ c := fun hd => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hr_dvd)
    have hsq' : r ^ 2 ∣ 2 ^ a + 1 := by simpa [pow_two] using hsq
    have h2le : 2 ≤ (2 ^ a + 1).factorization r := by
      have hle := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hr.ne_zero) hne1).mpr hsq' r
      rw [hr.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    have hv := hval_noncore r hr hr2 hrc
    split_ifs at hv <;> omega
  · intro r hr hr_dvd
    have hr2 : r ≠ 2 := by
      rintro rfl
      exact h2_ndvd_seed hr_dvd
    have hrc : ¬ r ∣ c := fun hd => hr.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd hr_dvd)
    have h1le : 1 ≤ (2 ^ a + 1).factorization r :=
      (hr.dvd_iff_one_le_factorization hne1).mp hr_dvd
    have hv := hval_noncore r hr hr2 hrc
    have hrP : r ∈ P := by
      by_contra hnot
      rw [if_neg hnot] at hv
      omega
    exact (Finset.mem_filter.mp hrP).2.2
  · have hdvd_all : c ∣ (2 ^ a + 1) * (σ * ∏ p ∈ P, (1 + p)) := by
      have hmul : (2 ^ a + 1) * (σ * ∏ p ∈ P, (1 + p)) = 2 ^ (a + 1) * c * ∏ p ∈ P, p := by
        simpa [mul_assoc] using hbal
      rw [hmul]
      exact ⟨2 ^ (a + 1) * ∏ p ∈ P, p, by ring⟩
    exact hcop.dvd_of_dvd_mul_left hdvd_all

/-- Seed-coupled non-admissible family: some repeated odd prime `z ∈ S` divides `2 ^ a + 1`,
forcing even multiplicative order `orderOf (2 : ZMod z)` with odd quotient `a / (ord / 2)`. -/
def H1 : Prop :=
  ∃ A₁ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1 ∧
      let d := orderOf (2 : ZMod z) / 2
      0 < d ∧ Even (orderOf (2 : ZMod z)) ∧ d ∣ padicValNat 2 n ∧
        Odd (padicValNat 2 n / d)) →
    padicValNat 2 n ≤ A₁

/-- Seed-decoupled non-admissible family: no repeated odd prime `z ∈ S` divides `2 ^ a + 1`,
unconditionally forcing `Squarefree (2 ^ a + 1)`, every prime of `2 ^ a + 1` simple in `n`, and
`c ∣ σ*(c) * ∏_{p ∈ P} (1 + p)`. -/
def H2 : Prop :=
  ∃ A₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    (∀ z ∈ S, ¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    Squarefree (2 ^ padicValNat 2 n + 1) →
    (∀ p : ℕ, p.Prime → p ∣ 2 ^ padicValNat 2 n + 1 → n.factorization p = 1) →
    (∏ z ∈ S, z ^ n.factorization z) ∣
      (∏ z ∈ S, (1 + z ^ n.factorization z)) *
        (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p)) →
    padicValNat 2 n ≤ A₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨A₁, hA₁⟩ := h1
  obtain ⟨A₂, hA₂⟩ := h2
  refine ⟨max A₁ A₂, fun n hn hnsq S hS hnot => ?_⟩
  have ha1 : 1 ≤ padicValNat 2 n := even_of_isUnitaryPerfect hn
  by_cases hseed : ∃ z ∈ S, z ∣ 2 ^ padicValNat 2 n + 1
  · obtain ⟨z, hzS, hzdvd⟩ := hseed
    obtain ⟨hz_prime, hz_ne2, -⟩ := (hS z).mp hzS
    obtain ⟨hd0, hord_ev, hda, hqodd⟩ :=
      half_order_of_dvd_two_pow_add_one (by omega) hz_prime hz_ne2 hzdvd
    exact (hA₁ n hn hnsq S hS hnot ⟨z, hzS, hzdvd, hd0, hord_ev, hda, hqodd⟩).trans
      (le_max_left _ _)
  · push Not at hseed
    obtain ⟨hsq, hsimp, hdvd⟩ := seed_decoupled_properties hn hS hseed
    exact (hA₂ n hn hnsq S hS hnot hseed hsq hsimp hdvd).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R3
