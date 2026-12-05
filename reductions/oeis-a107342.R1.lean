import OMAStatements.S_oeis_a107342

-- Reduction oeis-a107342.R1 of A107342: Semiprimes with semiprime digits (digits 4, 6, 9 only).
-- Credit: @perturbedmuffin
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a107342_R1

open Filter OMA.S_oeis_a107342
open scoped Topology

private lemma sumModThreeEqCountFour (digits : List ℕ)
    (hdigits : ∀ d ∈ digits, d = 4 ∨ d = 6 ∨ d = 9) :
    digits.sum % 3 = digits.count 4 % 3 := by
  induction digits with
  | nil => rfl
  | cons d tail ih =>
    have htail := ih (fun x hx => hdigits x (List.mem_cons_of_mem _ hx))
    rcases hdigits d (List.mem_cons_self ..) with rfl | rfl | rfl <;>
      simp only [List.sum_cons, List.count_cons] <;>
      norm_num <;> omega

private lemma semiprimeCofactor {n q : ℕ} (hn : 0 < n)
    (hlen : n.primeFactorsList.length = 2) (hq : q.Prime) (hqn : q ∣ n) :
    ∃ p : ℕ, p.Prime ∧ n = q * p := by
  obtain ⟨a, b, hab⟩ := List.length_eq_two.mp hlen
  have ha : a ∈ n.primeFactorsList := by simp [hab]
  have hb : b ∈ n.primeFactorsList := by simp [hab]
  have hqmem : q ∈ n.primeFactorsList := (Nat.mem_primeFactorsList hn.ne').mpr ⟨hq, hqn⟩
  have hprod := Nat.prod_primeFactorsList hn.ne'
  rw [hab] at hprod hqmem
  simp at hprod hqmem
  rcases hqmem with rfl | rfl
  · exact ⟨b, Nat.prime_of_mem_primeFactorsList hb, hprod.symm⟩
  · exact ⟨a, Nat.prime_of_mem_primeFactorsList ha, by rw [← hprod, Nat.mul_comm]⟩

private lemma badHasSmallFactor {n : ℕ} (hn : 0 < n)
    (ht : n.primeFactorsList.length = 2 ∧ ∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9)
    (hg : ¬ (n % 10 = 9 ∧ (Nat.digits 10 n).count 4 % 3 ≠ 0)) :
    ∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = 3 * p) := by
  by_cases hlast : n % 10 = 9
  · have hcount : (Nat.digits 10 n).count 4 % 3 = 0 := by
      by_contra h
      exact hg ⟨hlast, h⟩
    have hmods := (Nat.modEq_three_digits_sum n).trans
      (sumModThreeEqCountFour _ ht.2 : (Nat.digits 10 n).sum ≡
        (Nat.digits 10 n).count 4 [MOD 3])
    change n % 3 = (Nat.digits 10 n).count 4 % 3 at hmods
    have h3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (hmods.trans hcount)
    obtain ⟨p, hp, rfl⟩ := semiprimeCofactor hn ht.1 Nat.prime_three h3
    exact ⟨p, hp, Or.inr rfl⟩
  · have hmem : n % 10 ∈ Nat.digits 10 n := by
      rw [Nat.digits_eq_cons_digits_div (by decide) hn.ne']
      exact List.mem_cons_self ..
    have h2 : 2 ∣ n := by
      rcases ht.2 _ hmem with h4 | h6 | h9 <;> omega
    obtain ⟨p, hp, rfl⟩ := semiprimeCofactor hn ht.1 Nat.prime_two h2
    exact ⟨p, hp, Or.inl rfl⟩

private lemma ratioTendsToZero
    (a b : ℕ → ℕ) (ha : Monotone a) (hb : Monotone b)
    (hupper : ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
      (a (10 ^ m) : ℝ) ≤ C * (3 : ℝ) ^ m / (m : ℝ))
    (hlower : ∀ K : ℝ, 0 < K → ∀ᶠ m : ℕ in atTop,
      K * (3 : ℝ) ^ m / (m : ℝ) ≤ (b (10 ^ m) : ℝ)) :
    Tendsto (fun n => (a n : ℝ) / (b n : ℝ)) atTop (𝓝 0) := by
  obtain ⟨C, hC, hupper⟩ := hupper
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let K := (3 * C + 1) / ε
  have hK : 0 < K := by
    dsimp [K]
    positivity
  have hεK : ε * K = 3 * C + 1 := by
    dsimp [K]
    field_simp
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlower K hK)
  filter_upwards [eventually_ge_atTop ((10 : ℕ) ^ max M 1)] with n hn
  let m := Nat.log 10 n
  have hm : max M 1 ≤ m := Nat.le_log_of_pow_le (by decide) hn
  have hm₁ : 1 ≤ m := (le_max_right M 1).trans hm
  have hmreal : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hn₀ : n ≠ 0 := Nat.ne_of_gt ((pow_pos (by decide : 0 < (10 : ℕ)) _).trans_le hn)
  have hpow : 10 ^ m ≤ n := Nat.pow_log_le_self 10 hn₀
  have hsucc : n ≤ 10 ^ (m + 1) := (Nat.lt_pow_succ_log_self (by decide : 1 < (10 : ℕ)) n).le
  let r := (3 : ℝ) ^ m / (m : ℝ)
  have hr : 0 < r := by
    dsimp [r]
    positivity
  have haN : (a n : ℝ) ≤ 3 * C * r := calc
    (a n : ℝ) ≤ (a (10 ^ (m + 1)) : ℝ) := by exact_mod_cast ha hsucc
    _ ≤ C * (3 : ℝ) ^ (m + 1) / ((m + 1 : ℕ) : ℝ) := hupper (m + 1) (by omega)
    _ ≤ C * (3 : ℝ) ^ (m + 1) / (m : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hmreal (by exact_mod_cast Nat.le_succ m)
    _ = 3 * C * r := by
      rw [pow_succ]
      dsimp [r]
      ring
  have hbN : K * r ≤ (b n : ℝ) := calc
    K * r = K * (3 : ℝ) ^ m / (m : ℝ) := by simp [r, mul_div_assoc]
    _ ≤ (b (10 ^ m) : ℝ) := hM m ((le_max_left M 1).trans hm)
    _ ≤ (b n : ℝ) := by exact_mod_cast hb hpow
  have hbpos : 0 < (b n : ℝ) := (mul_pos hK hr).trans_le hbN
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  apply (div_lt_iff₀ hbpos).mpr
  calc
    (a n : ℝ) ≤ 3 * C * r := haN
    _ < (3 * C + 1) * r := mul_lt_mul_of_pos_right (by linarith) hr
    _ = ε * (K * r) := by rw [← mul_assoc, hεK]
    _ ≤ ε * (b n : ℝ) := mul_le_mul_of_nonneg_left hbN hε.le

/-- Upper sieve bound for the digit-restricted doubles and triples of primes. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m : ℕ, 1 ≤ m →
    (Set.ncard {n : ℕ | 1 ≤ n ∧ n ≤ 10 ^ m ∧
      (∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9) ∧
      ∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = 3 * p)} : ℝ) ≤ C * 3 ^ m / (m : ℝ)

/-- Lower bound for the total count, beyond the scale for a fixed prime factor. -/
def H2 : Prop :=
  ∀ K : ℝ, 0 < K → ∀ᶠ m : ℕ in atTop,
    K * 3 ^ m / (m : ℝ) ≤ (countTerms (10 ^ m) : ℝ)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a107342.main := by
  classical
  intro ⟨C, hC, hsieve⟩ hlower
  let badSet (N : ℕ) := (Finset.Icc 1 N).filter (fun n => IsTerm n ∧ ¬ Good n)
  let bad (N : ℕ) := (badSet N).card
  have hpartition (N : ℕ) : countGood N + bad N = countTerms N := by
    have heq := Finset.card_filter_add_card_filter_not
      (s := (Finset.Icc 1 N).filter (fun n => IsTerm n)) (fun n => Good n)
    simpa [countTerms, countGood, bad, badSet, Finset.filter_filter, and_comm] using heq
  have hmonoBad : Monotone bad := by
    intro M N hMN
    apply Finset.card_le_card
    intro n hn
    simp only [badSet, Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hMN⟩, hn.2⟩
  have hmonoTerms : Monotone countTerms := by
    intro M N hMN
    apply Finset.card_le_card
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans hMN⟩, hn.2⟩
  have hupper (m : ℕ) (hm : 1 ≤ m) :
      (bad (10 ^ m) : ℝ) ≤ C * 3 ^ m / (m : ℝ) := by
    have hsub : (↑(badSet (10 ^ m)) : Set ℕ) ⊆ {n : ℕ | 1 ≤ n ∧ n ≤ 10 ^ m ∧
        (∀ d ∈ Nat.digits 10 n, d = 4 ∨ d = 6 ∨ d = 9) ∧
        ∃ p : ℕ, p.Prime ∧ (n = 2 * p ∨ n = 3 * p)} := by
      intro n hn
      simp only [Finset.mem_coe, badSet, Finset.mem_filter, Finset.mem_Icc] at hn
      exact ⟨hn.1.1, hn.1.2, hn.2.1.2, badHasSmallFactor hn.1.1 hn.2.1 hn.2.2⟩
    have hcard := Set.ncard_le_ncard hsub ((Set.finite_le_nat (10 ^ m)).subset fun _ hn => hn.2.1)
    rw [Set.ncard_coe_finset] at hcard
    exact (show (bad (10 ^ m) : ℝ) ≤ _ by exact_mod_cast hcard).trans (hsieve m hm)
  have hbad : Tendsto (fun N => (bad N : ℝ) / (countTerms N : ℝ)) atTop (𝓝 0) :=
    ratioTendsToZero bad countTerms hmonoBad hmonoTerms
      ⟨C, hC, hupper⟩ hlower
  have hgood : Tendsto (fun N => 1 - (bad N : ℝ) / (countTerms N : ℝ)) atTop (𝓝 1) := by
    have hone : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    simpa using hone.sub hbad
  apply hgood.congr'
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hlower 1 zero_lt_one)
  let m := max M 1
  have hm : 0 < (m : ℝ) := by exact_mod_cast (le_max_right M 1 : 1 ≤ m)
  have hstart : (0 : ℝ) < countTerms (10 ^ m) :=
    lt_of_lt_of_le (by positivity) (hM m (le_max_left M 1))
  filter_upwards [eventually_ge_atTop (10 ^ m)] with N hN
  have hpos : 0 < countTerms N := (by exact_mod_cast hstart : 0 < countTerms (10 ^ m)) |>.trans_le
    (hmonoTerms hN)
  have hne : (countTerms N : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have heq : (countGood N : ℝ) + (bad N : ℝ) = (countTerms N : ℝ) := by
    exact_mod_cast hpartition N
  rw [← div_self hne, ← sub_div]
  rw [show (countTerms N : ℝ) - (bad N : ℝ) = (countGood N : ℝ) by linarith]

end OMA.R_oeis_a107342_R1
