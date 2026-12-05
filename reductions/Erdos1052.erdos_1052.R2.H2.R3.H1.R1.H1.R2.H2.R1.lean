import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2.R1 of step Erdos1052.erdos_1052.R2.H2.R3.H1.R1.H1.R2.H2
-- Credit: @tsik2011-dev

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1

open scoped BigOperators Classical

/-- No prime strictly above 3 dividing 2^d + 1 for d ≥ 1 has a pure power-of-two successor. -/
theorem no_mersenne_seed_gt_three {d p : ℕ} (hd : 0 < d) (hp : p.Prime) (hp3 : 3 < p)
    (hseed : p ∣ 2 ^ d + 1) : 1 < ordCompl[2] (1 + p) := by
  have hm_pos : 0 < ordCompl[2] (1 + p) := Nat.ordCompl_pos 2 (by omega)
  by_contra! hle
  have hm1 : ordCompl[2] (1 + p) = 1 := by omega
  have hmul : ordProj[2] (1 + p) * ordCompl[2] (1 + p) = 1 + p :=
    Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
  rw [hm1, mul_one] at hmul
  let k := (1 + p).factorization 2
  have hk_eq : 2 ^ k = 1 + p := hmul
  have hk3 : 3 ≤ k := by
    by_contra! hk2
    interval_cases k <;> omega
  let : Fact p.Prime := ⟨hp⟩
  have hp_ne2 : p ≠ 2 := by omega
  have hn2 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp_ne2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd2)
  have hdiff : (-1 : ZMod p) ≠ 1 := by
    intro h
    apply hn2
    linear_combination -h
  have hz : (2 : ZMod p) ^ d = -1 := by
    have he := (ZMod.natCast_eq_zero_iff (2 ^ d + 1) p).mpr hseed
    push_cast at he
    linear_combination he
  let r := orderOf (2 : ZMod p)
  have hdbl : r ∣ 2 * d := orderOf_dvd_of_pow_eq_one (by
    rw [Nat.mul_comm 2 d, pow_mul, hz]
    norm_num)
  have hn : ¬ r ∣ d := fun h => hdiff (hz.symm.trans (orderOf_dvd_iff_pow_eq_one.mp h))
  have heven_r : Even r := by
    by_contra hodd
    have cop := Nat.coprime_two_right.mpr (Nat.not_even_iff_odd.mp hodd)
    exact hn (cop.dvd_of_dvd_mul_left hdbl)
  have hpow_k : (2 : ZMod p) ^ k = 1 := by
    have hcast : ((2 ^ k : ℕ) : ZMod p) = ((1 + p : ℕ) : ZMod p) := congrArg Nat.cast hk_eq
    push_cast at hcast
    rw [ZMod.natCast_self, add_zero] at hcast
    exact hcast
  have hr_dvd_k : r ∣ k := orderOf_dvd_of_pow_eq_one hpow_k
  obtain ⟨u, hu⟩ := heven_r
  obtain ⟨v, hv⟩ := hr_dvd_k
  have hk_even : k = 2 * (u * v) := by
    rw [hv, hu]
    ring
  have huv2 : 2 ≤ u * v := by
    by_contra! huv1
    have hkl2 : k ≤ 2 := by nlinarith
    omega
  have hsq : 1 + p = (2 ^ (u * v)) ^ 2 := by
    rw [← hk_eq, hk_even, pow_mul']
  have h2uv : 4 ≤ 2 ^ (u * v) := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (u * v) := Nat.pow_le_pow_right (by norm_num) huv2
  have hfac : p = (2 ^ (u * v) - 1) * (2 ^ (u * v) + 1) := by
    zify [show 1 ≤ 2 ^ (u * v) by omega, hp.pos.le] at hsq ⊢
    linarith
  rcases hp.eq_one_or_self_of_dvd (2 ^ (u * v) - 1) ⟨2 ^ (u * v) + 1, hfac⟩ with h1 | hself
  · omega
  · nlinarith

/-- Valuation of a product of distinct primes. -/
theorem support_val {S : Finset ℕ} (hp : ∀ r ∈ S, r.Prime) (g : ℕ) :
    (∏ r ∈ S, r).factorization g = if g ∈ S then 1 else 0 := by
  classical
  rw [Nat.factorization_prod (fun r hr => (hp r hr).ne_zero), Finsupp.finsetSum_apply]
  rw [Finset.sum_congr rfl (fun r hr => by rw [(hp r hr).factorization, Finsupp.single_apply])]
  exact Finset.sum_ite_eq' S g _

/-- Total g-adic valuation available on the right-hand side of the unitary balance. -/
theorem rhs_odd_val {c a g : ℕ} {S : Finset ℕ} (hc : 0 < c) (hp : ∀ r ∈ S, r.Prime)
    (h2 : g ≠ 2) :
    ((2 * (2 ^ a * c)) * ∏ r ∈ S, r).factorization g =
      c.factorization g + (if g ∈ S then 1 else 0) := by
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  rw [Nat.factorization_mul (by positivity) hpos.ne', Finsupp.add_apply,
    Nat.factorization_mul (by decide : 2 ≠ 0) (by positivity), Finsupp.add_apply,
    Nat.factorization_mul (by positivity) hc.ne', Finsupp.add_apply,
    Nat.prime_two.factorization_pow, Nat.prime_two.factorization,
    Finsupp.single_eq_of_ne h2, Finsupp.single_eq_of_ne h2, support_val hp]
  simp only [zero_add]

/-- Each odd prime divides 1 + r for at most c.factorization g + 1 primes r in S. -/
theorem shift_budget {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    {g : ℕ} (hg : g.Prime) (h2 : g ≠ 2) :
    (S.filter (fun r => g ∣ 1 + r)).card ≤ c.factorization g + 1 := by
  have hn : ∀ p : ℕ, 1 + p ≠ 0 := by omega
  have hprod : (∏ p ∈ S, (1 + p)) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    rw [← hbal]
    exact dvd_mul_left _ _
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hd := (Nat.factorization_le_iff_dvd
    (Finset.prod_ne_zero_iff.mpr (fun r _ => hn r)) (by positivity)).2 hprod g
  rw [Nat.factorization_prod (fun r _ => hn r), Finsupp.finsetSum_apply,
    rhs_odd_val hc hp h2] at hd
  have hsum : (S.filter (fun r => g ∣ 1 + r)).card ≤ ∑ r ∈ S, (1 + r).factorization g := by
    rw [Finset.card_filter]
    apply Finset.sum_le_sum
    intro r _
    split_ifs with h
    · exact hg.factorization_pos_of_dvd (hn r) h
    · exact Nat.zero_le _
  have hite : (if g ∈ S then 1 else 0) ≤ 1 := by split_ifs <;> omega
  omega

/-- Every odd prime divisor of 1 + r above c belongs to S and divides 1 + r only to the first power. -/
theorem shift_above_core {c a r g : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ q ∈ S, q.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (hr : r ∈ S) (hg : g.Prime) (h2 : g ≠ 2) (hcq : c < g) (hd : g ∣ 1 + r) :
    g ∈ S ∧ ¬ g ^ 2 ∣ 1 + r := by
  have hnot_c : ¬ g ∣ c := fun h => (Nat.le_of_dvd hc h).not_gt hcq
  have hc_fac : c.factorization g = 0 := Nat.factorization_eq_zero_of_not_dvd hnot_c
  have hdiv_rhs : (1 + r) ∣ (2 * (2 ^ a * c)) * (∏ p ∈ S, p) := by
    have h1 : (1 + r) ∣ ∏ p ∈ S, (1 + p) := Finset.dvd_prod_of_mem (fun p : ℕ => 1 + p) hr
    have h2' := dvd_mul_of_dvd_right h1
      (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p))
    rwa [hbal] at h2'
  have hpos : 0 < ∏ r ∈ S, r := Finset.prod_pos (fun r h => (hp r h).pos)
  have hval := (Nat.factorization_le_iff_dvd (by omega) (by positivity)).2 hdiv_rhs g
  rw [rhs_odd_val hc hp h2, hc_fac, zero_add] at hval
  have hpos1 : 1 ≤ (1 + r).factorization g := hg.factorization_pos_of_dvd (by omega) hd
  have hgS : g ∈ S := by
    by_contra hgS
    rw [if_neg hgS] at hval
    omega
  refine ⟨hgS, ?_⟩
  intro hsq
  have h2le := (Nat.factorization_le_iff_dvd (pow_ne_zero 2 hg.ne_zero) (by omega)).2 hsq g
  rw [hg.factorization_pow, Finsupp.single_eq_same] at h2le
  rw [if_pos hgS] at hval
  omega

/-- Finite cutoff sieve: the subset of S whose successor has an odd prime factor ≤ M is bounded in terms of c and M. -/
theorem cutoff_sieve_bound {c a : ℕ} {S : Finset ℕ} (hc : 0 < c)
    (hp : ∀ r ∈ S, r.Prime)
    (hbal : (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * (∏ p ∈ S, p))
    (M : ℕ) :
    (S.filter (fun p => ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≤ M ∧ q ∣ 1 + p)).card ≤
      ∑ q ∈ (Finset.Icc 3 M).filter Nat.Prime, (c.factorization q + 1) := by
  let P := (Finset.Icc 3 M).filter Nat.Prime
  have hsub : S.filter (fun p => ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≤ M ∧ q ∣ 1 + p) ⊆
      P.biUnion (fun q => S.filter (fun p => q ∣ 1 + p)) := by
    intro p hp_mem
    obtain ⟨hpS, q, hq, hq2, hqM, hqp⟩ := Finset.mem_filter.mp hp_mem
    have hq3 : 3 ≤ q := by
      have := hq.two_le
      omega
    exact Finset.mem_biUnion.mpr ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq3, hqM⟩, hq⟩,
      Finset.mem_filter.mpr ⟨hpS, hqp⟩⟩
  calc
    (S.filter (fun p => ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≤ M ∧ q ∣ 1 + p)).card
      ≤ (P.biUnion (fun q => S.filter (fun p => q ∣ 1 + p))).card := Finset.card_le_card hsub
    _ ≤ ∑ q ∈ P, (S.filter (fun p => q ∣ 1 + p)).card := Finset.card_biUnion_le
    _ ≤ ∑ q ∈ P, (c.factorization q + 1) := by
      apply Finset.sum_le_sum
      intro q hqP
      obtain ⟨hqIcc, hq⟩ := Finset.mem_filter.mp hqP
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp hqIcc).1
      exact shift_budget hc hp hbal hq (by omega)

/-- An integer m > 1 whose prime factors all lie in S above T without squares is either a single prime in S above T or divisible by two distinct primes in S above T. -/
theorem prime_or_fork_of_squarefree_support {S : Finset ℕ} {T m : ℕ} (hm : 1 < m)
    (hsupp : ∀ q : ℕ, q.Prime → q ∣ m → T < q ∧ q ∈ S ∧ ¬ q ^ 2 ∣ m) :
    (m ∈ S ∧ T < m) ∨ ∃ q ∈ S, ∃ r ∈ S, T < q ∧ q < r ∧ q * r ∣ m := by
  by_cases hmp : m.Prime
  · obtain ⟨hTm, hmS, _⟩ := hsupp m hmp dvd_rfl
    exact Or.inl ⟨hmS, hTm⟩
  · let q := m.minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqm : q ∣ m := Nat.minFac_dvd m
    obtain ⟨n, hmn⟩ := hqm
    have hn1 : 1 < n := by
      rcases eq_or_ne n 0 with rfl | hn0
      · rw [mul_zero] at hmn
        omega
      · rcases eq_or_ne n 1 with rfl | hn1
        · rw [mul_one] at hmn
          exact False.elim (hmp (hmn ▸ hq))
        · omega
    let r := n.minFac
    have hr : r.Prime := Nat.minFac_prime (by omega)
    have hrn : r ∣ n := Nat.minFac_dvd n
    have hrm : r ∣ m := by
      rw [hmn]
      exact dvd_mul_of_dvd_right hrn q
    obtain ⟨hTq, hqS, hq_nosq⟩ := hsupp q hq ⟨n, hmn⟩
    obtain ⟨hTr, hrS, _⟩ := hsupp r hr hrm
    have hqr_dvd : q * r ∣ m := by
      rw [hmn]
      exact Nat.mul_dvd_mul_left q hrn
    have hne : q ≠ r := by
      intro heq
      rw [← heq, ← sq] at hqr_dvd
      exact hq_nosq hqr_dvd
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr ⟨q, hqS, r, hrS, hTq, hlt, hqr_dvd⟩
    · refine Or.inr ⟨r, hrS, q, hqS, hTr, hgt, ?_⟩
      rwa [mul_comm]

/-- Bound imprimitive seed primes > 3 in S whose successor has prime odd part in S above a threshold. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => 3 < p ∧ (∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
        2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1) ∧
        ordCompl[2] (1 + p) ∈ S ∧ T < ordCompl[2] (1 + p))).card ≤ K

/-- Bound imprimitive seed primes > 3 in S whose successor forks into two primes of S above a threshold. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ T K : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
      5 ≤ a → 1 < ordCompl[2] a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
      (S.filter (fun p => 3 < p ∧ (∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
        2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1) ∧
        ∃ q ∈ S, ∃ r ∈ S, T < q ∧ q < r ∧ q * r ∣ 1 + p)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2.H2 := by
  intro h1 h2 c hc hpow
  obtain ⟨T₁, K₁, hK₁⟩ := h1 c hc hpow
  obtain ⟨T₂, K₂, hK₂⟩ := h2 c hc hpow
  let M := max c (max T₁ T₂)
  let C := ∑ q ∈ (Finset.Icc 3 M).filter Nat.Prime, (c.factorization q + 1)
  refine ⟨1 + C + K₁ + K₂, ?_⟩
  intro a S b u ha hodd_part hcard hsub hprime hbal
  let A := S.filter (fun p => ∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
    2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1)
  let B3 := S.filter (fun p => p = 3)
  let B₀ := S.filter (fun p => ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≤ M ∧ q ∣ 1 + p)
  let B₁ := S.filter (fun p => 3 < p ∧ (∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
    2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1) ∧
    ordCompl[2] (1 + p) ∈ S ∧ T₁ < ordCompl[2] (1 + p))
  let B₂ := S.filter (fun p => 3 < p ∧ (∃ d, d ∣ a ∧ d < a ∧ Odd (a / d) ∧
    2 * d ∣ p - 1 ∧ ¬ p ∣ a / d ∧ ¬ p ^ 2 ∣ 2 ^ d + 1 ∧ p ∣ 2 ^ d + 1) ∧
    ∃ q ∈ S, ∃ r ∈ S, T₂ < q ∧ q < r ∧ q * r ∣ 1 + p)
  have hcover : A ⊆ B3 ∪ B₀ ∪ B₁ ∪ B₂ := by
    intro p hpA
    obtain ⟨hpS, hEx⟩ := Finset.mem_filter.mp hpA
    have hp3 : 3 ≤ p := (Finset.mem_Icc.mp (hsub hpS)).1
    rcases eq_or_lt_of_le hp3 with rfl | hp_gt3
    · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
        (Finset.mem_union.mpr (Or.inl (Finset.mem_filter.mpr ⟨hpS, rfl⟩))))))
    · by_cases hsmall : ∃ q, q.Prime ∧ q ≠ 2 ∧ q ≤ M ∧ q ∣ 1 + p
      · exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inl
          (Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr ⟨hpS, hsmall⟩))))))
      · push Not at hsmall
        have hEx' := hEx
        obtain ⟨d, hda, _, _, _, _, _, hpd⟩ := hEx'
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hda (by omega)
        have hm_gt1 : 1 < ordCompl[2] (1 + p) :=
          no_mersenne_seed_gt_three hd_pos (hprime p hpS).1 hp_gt3 hpd
        have hsupp : ∀ q : ℕ, q.Prime → q ∣ ordCompl[2] (1 + p) →
            max T₁ T₂ < q ∧ q ∈ S ∧ ¬ q ^ 2 ∣ ordCompl[2] (1 + p) := by
          intro q hq hqm
          have hnot2 : ¬ 2 ∣ ordCompl[2] (1 + p) :=
            Nat.not_dvd_ordCompl (by norm_num) (by omega)
          have hq2 : q ≠ 2 := fun heq => hnot2 (heq ▸ hqm)
          have hqp : q ∣ 1 + p := hqm.trans (Nat.ordCompl_dvd (1 + p) 2)
          have hMq : M < q := by
            by_contra! hle
            exact hsmall q hq hq2 hle hqp
          have hcq : c < q := (le_max_left c (max T₁ T₂)).trans_lt hMq
          have hTq : max T₁ T₂ < q := (le_max_right c (max T₁ T₂)).trans_lt hMq
          obtain ⟨hqS, hnosq_p⟩ := shift_above_core hc.pos (fun r hr => (hprime r hr).1)
            hbal hpS hq hq2 hcq hqp
          refine ⟨hTq, hqS, ?_⟩
          intro hsq_m
          exact hnosq_p (hsq_m.trans (Nat.ordCompl_dvd (1 + p) 2))
        rcases prime_or_fork_of_squarefree_support hm_gt1 hsupp with ⟨hmS, hTm⟩ | ⟨q, hqS, r, hrS, hTq, hqr, hqr_m⟩
        · have hT₁m : T₁ < ordCompl[2] (1 + p) := (le_max_left T₁ T₂).trans_lt hTm
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr
            (Finset.mem_filter.mpr ⟨hpS, hp_gt3, hEx, hmS, hT₁m⟩))))
        · have hT₂q : T₂ < q := (le_max_right T₁ T₂).trans_lt hTq
          have hqr_p : q * r ∣ 1 + p := hqr_m.trans (Nat.ordCompl_dvd (1 + p) 2)
          exact Finset.mem_union.mpr (Or.inr (Finset.mem_filter.mpr
            ⟨hpS, hp_gt3, hEx, q, hqS, r, hrS, hT₂q, hqr, hqr_p⟩))
  have hc3 : B3.card ≤ 1 := by
    have hsub3 : B3 ⊆ ({3} : Finset ℕ) := by
      intro p hp
      obtain ⟨_, rfl⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_singleton_self 3
    exact (Finset.card_le_card hsub3).trans (by simp)
  have hc0 : B₀.card ≤ C := cutoff_sieve_bound hc.pos (fun r hr => (hprime r hr).1) hbal M
  have hc1 : B₁.card ≤ K₁ := hK₁ a S ha hodd_part hcard hsub hprime hbal
  have hc2 : B₂.card ≤ K₂ := hK₂ a S ha hodd_part hcard hsub hprime hbal
  calc
    A.card ≤ (B3 ∪ B₀ ∪ B₁ ∪ B₂).card := Finset.card_le_card hcover
    _ ≤ (B3 ∪ B₀ ∪ B₁).card + B₂.card := Finset.card_union_le _ _
    _ ≤ (B3 ∪ B₀).card + B₁.card + B₂.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    _ ≤ B3.card + B₀.card + B₁.card + B₂.card := by
      have := Finset.card_union_le B3 B₀
      omega
    _ ≤ 1 + C + K₁ + K₂ := by omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H1_R1_H1_R2_H2_R1
