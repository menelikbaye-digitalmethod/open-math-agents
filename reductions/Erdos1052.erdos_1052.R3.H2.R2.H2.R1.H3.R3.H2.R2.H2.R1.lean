import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2

-- Reduction Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R2.H2.R1 of step Erdos1052.erdos_1052.R3.H2.R2.H2.R1.H3.R3.H2.R2.H2
-- Credit: @muhuuh

/-!
# Three or four odd prime factors are closed by the abundancy bound

Let `n` be unitary perfect, `a = v₂(n)` and `m = n / 2 ^ a` the odd part. Unitary perfection
reads `(1 + 2 ^ a) * ∏ (1 + p ^ e) = 2 ^ (a + 1) * ∏ p ^ e` over the prime powers `p ^ e`
exactly dividing `m`.

PROVED BELOW, no hypothesis needed: if `m` has at most four distinct prime factors then
`a ≤ 8`. Each factor satisfies `1 + p ^ e ≤ p ^ e * (1 + 1 / p)`, and for at most four distinct
odd primes `∏ (1 + 1 / p) ≤ (4/3)(6/5)(8/7)(12/11) = 2304 / 1155` (the primes outside
`{3, 5, 7, 11}` are at least `13`, so each contributes at most `14 / 13`, which is below the
factor of any missing member of `{3, 5, 7, 11}`). Hence `1155 * 2 ^ (a + 1) ≤ 2304 * (1 + 2 ^ a)`,
that is `6 * 2 ^ a ≤ 2304`, so `2 ^ a ≤ 384` and `a ≤ 8`.

This closes the step's cases with three or four odd prime factors (the parent's `H1` covers at
most two). What is left, for non-squarefree odd parts:

* `H1`: five to eight distinct odd prime factors. A bounded number of prime factors, the setting
  of the finiteness theorem of Subbarao and Warren (and of Wall's result that a unitary perfect
  number other than the five known ones has at least nine odd prime factors).
* `H2`: at least nine distinct odd prime factors (the open core).
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2_H2_R1

open Finset

/-- Five to eight distinct odd prime factors, non-squarefree odd part. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ n.factorization 2) →
    5 ≤ (n / 2 ^ n.factorization 2).primeFactors.card →
    (n / 2 ^ n.factorization 2).primeFactors.card ≤ 8 →
    n.factorization 2 ≤ A

/-- At least nine distinct odd prime factors, non-squarefree odd part. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ n.factorization 2) →
    9 ≤ (n / 2 ^ n.factorization 2).primeFactors.card →
    n.factorization 2 ≤ A

/-- A prime other than `2, 3, 5, 7, 11` is at least `13`. -/
theorem ge_thirteen {p : ℕ} (hp : p.Prime) (h2 : p ≠ 2)
    (hQ : p ∉ ({3, 5, 7, 11} : Finset ℕ)) : 13 ≤ p := by
  by_contra h
  push_neg at h
  have h2le := hp.two_le
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hQ
  interval_cases p <;> first | omega | (norm_num at hp) | simp_all

/-- The abundancy of at most four distinct odd primes. -/
theorem prod_le_of_card_le_four (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (hcard : T.card ≤ 4) :
    ∏ p ∈ T, (1 + 1 / (p : ℚ)) ≤ 2304 / 1155 := by
  set Q : Finset ℕ := {3, 5, 7, 11} with hQdef
  have hQcard : Q.card = 4 := by rw [hQdef]; decide
  have hQprod : ∏ p ∈ Q, (1 + 1 / (p : ℚ)) = 2304 / 1155 := by
    rw [hQdef]; norm_num [Finset.prod_insert, Finset.prod_singleton]
  have hnonneg : ∀ p : ℕ, (0 : ℚ) ≤ 1 + 1 / (p : ℚ) := fun p => by positivity
  -- elements of `T \ Q` contribute at most `14 / 13`
  have hout : ∏ p ∈ T \ Q, (1 + 1 / (p : ℚ)) ≤ (14 / 13 : ℚ) ^ (T \ Q).card := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun p _ => hnonneg p)
    intro p hp
    obtain ⟨hpT, hpQ⟩ := Finset.mem_sdiff.mp hp
    have h13 : (13 : ℚ) ≤ p := by exact_mod_cast ge_thirteen (hT p hpT).1 (hT p hpT).2 hpQ
    have hpos : (0 : ℚ) < p := by linarith
    have : 1 / (p : ℚ) ≤ 1 / 13 := one_div_le_one_div_of_le (by norm_num) h13
    linarith
  -- members of `Q` contribute at least `14 / 13`
  have hin : (14 / 13 : ℚ) ^ (Q \ T).card ≤ ∏ p ∈ Q \ T, (1 + 1 / (p : ℚ)) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod (fun _ _ => by norm_num)
    intro p hp
    have hpQ := (Finset.mem_sdiff.mp hp).1
    rw [hQdef] at hpQ
    simp only [Finset.mem_insert, Finset.mem_singleton] at hpQ
    rcases hpQ with rfl | rfl | rfl | rfl <;> norm_num
  have hc1 := Finset.card_sdiff_add_card_inter T Q
  have hc2 := Finset.card_sdiff_add_card_inter Q T
  rw [Finset.inter_comm Q T] at hc2
  have hle : (T \ Q).card ≤ (Q \ T).card := by omega
  have hpow : (14 / 13 : ℚ) ^ (T \ Q).card ≤ (14 / 13 : ℚ) ^ (Q \ T).card :=
    pow_le_pow_right₀ (by norm_num) hle
  rw [← Finset.prod_inter_mul_prod_diff T Q, ← hQprod, ← Finset.prod_inter_mul_prod_diff Q T,
    Finset.inter_comm Q T]
  apply mul_le_mul_of_nonneg_left (hout.trans (hpow.trans hin))
  exact Finset.prod_nonneg (fun p _ => hnonneg p)

/-- One factor: `1 + p ^ e ≤ p ^ e * (1 + 1 / p)` for `p ≥ 1` and `e ≥ 1`. -/
theorem factor_le (p e : ℕ) (hp : 1 ≤ p) (he : 1 ≤ e) :
    (1 + (p : ℚ) ^ e) ≤ (p : ℚ) ^ e * (1 + 1 / (p : ℚ)) := by
  obtain ⟨k, rfl⟩ : ∃ k, e = k + 1 := ⟨e - 1, by omega⟩
  have hp' : (1 : ℚ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℚ) ≠ 0 := by positivity
  have hk : (1 : ℚ) ≤ (p : ℚ) ^ k := one_le_pow₀ hp'
  have : (p : ℚ) ^ (k + 1) * (1 + 1 / (p : ℚ)) = (p : ℚ) ^ (k + 1) + (p : ℚ) ^ k := by
    calc (p : ℚ) ^ (k + 1) * (1 + 1 / (p : ℚ))
        = (p : ℚ) ^ (k + 1) + (p : ℚ) ^ k * ((p : ℚ) * (1 / (p : ℚ))) := by ring
      _ = (p : ℚ) ^ (k + 1) + (p : ℚ) ^ k := by rw [mul_one_div_cancel hp0, mul_one]
  rw [this]
  linarith

/-- At most four odd prime factors force `v₂(n) ≤ 8`. -/
theorem small_case (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n)
    (h4 : (n / 2 ^ n.factorization 2).primeFactors.card ≤ 4) :
    n.factorization 2 ≤ 8 := by
  classical
  have hn0 : n ≠ 0 := hn.2.ne'
  set a := n.factorization 2 with ha
  set m := n / 2 ^ a with hm
  set T := n.primeFactors.erase 2 with hTdef
  have hform := OMA.R_Erdos1052_erdos_1052_R3_H2_R2.ucnt1052_formula n hn
  by_contra hbig
  push_neg at hbig
  have h2n : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]
    omega
  have hsplit : (1 + 2 ^ a) * ∏ p ∈ T, (1 + p ^ n.factorization p) = 2 * n := by
    rw [← hform, ← Finset.mul_prod_erase n.primeFactors _ h2n]
  have hnprod : 2 ^ a * ∏ p ∈ T, p ^ n.factorization p = n := by
    have h := Nat.factorization_prod_pow_eq_self hn0
    rw [Finsupp.prod, Nat.support_factorization, ← Finset.mul_prod_erase n.primeFactors _ h2n] at h
    exact h
  have hnm : 2 ^ a * m = n := Nat.ordProj_mul_ordCompl_eq_self n 2
  have hTm : ∏ p ∈ T, p ^ n.factorization p = m := by
    have hpos : 0 < 2 ^ a := by positivity
    exact Nat.eq_of_mul_eq_mul_left hpos (hnprod.trans hnm.symm)
  have hm0 : m ≠ 0 := by
    intro h; rw [h, mul_zero] at hnm; exact hn0 hnm.symm
  -- `T` sits inside the prime factors of the odd part
  have hTsub : T ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨hp2, hpn⟩ := Finset.mem_erase.mp hp
    have hpp := Nat.prime_of_mem_primeFactors hpn
    have hpd : p ∣ 2 ^ a * m := by rw [hnm]; exact Nat.dvd_of_mem_primeFactors hpn
    have hcop : Nat.Coprime p (2 ^ a) :=
      Nat.Coprime.pow_right _ ((Nat.coprime_primes hpp Nat.prime_two).mpr hp2)
    exact Nat.mem_primeFactors.mpr ⟨hpp, hcop.dvd_of_dvd_mul_left hpd, hm0⟩
  have hTcard : T.card ≤ 4 := (Finset.card_le_card hTsub).trans h4
  have hTprime : ∀ p ∈ T, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors (Finset.mem_erase.mp hp).2, (Finset.mem_erase.mp hp).1⟩
  have hTexp : ∀ p ∈ T, 1 ≤ n.factorization p := fun p hp => by
    have hpn := (Finset.mem_erase.mp hp).2
    exact (Nat.prime_of_mem_primeFactors hpn).factorization_pos_of_dvd hn0
      (Nat.dvd_of_mem_primeFactors hpn)
  -- the rational bound
  have hbound : ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p) ≤
      (∏ p ∈ T, (p : ℚ) ^ n.factorization p) * (2304 / 1155) := by
    calc ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p)
        ≤ ∏ p ∈ T, ((p : ℚ) ^ n.factorization p * (1 + 1 / (p : ℚ))) := by
          apply Finset.prod_le_prod (fun p _ => by positivity)
          intro p hp
          exact factor_le p _ (hTprime p hp).1.one_lt.le (hTexp p hp)
      _ = (∏ p ∈ T, (p : ℚ) ^ n.factorization p) * ∏ p ∈ T, (1 + 1 / (p : ℚ)) :=
          Finset.prod_mul_distrib
      _ ≤ (∏ p ∈ T, (p : ℚ) ^ n.factorization p) * (2304 / 1155) :=
          mul_le_mul_of_nonneg_left (prod_le_of_card_le_four T hTprime hTcard)
            (Finset.prod_nonneg (fun p _ => by positivity))
  have hsplitQ : (1 + (2 : ℚ) ^ a) * ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p) =
      2 * ((2 : ℚ) ^ a * ∏ p ∈ T, (p : ℚ) ^ n.factorization p) := by
    have h := congrArg (fun x : ℕ => (x : ℚ)) (hsplit.trans (congrArg (2 * ·) hnprod.symm))
    push_cast at h
    exact h
  set M : ℚ := ∏ p ∈ T, (p : ℚ) ^ n.factorization p with hM
  set P : ℚ := ∏ p ∈ T, (1 + (p : ℚ) ^ n.factorization p) with hP
  set x : ℚ := (2 : ℚ) ^ a with hx
  have hMpos : 0 < M := by
    rw [hM]; exact Finset.prod_pos (fun p hp => by
      have := (hTprime p hp).1.pos; positivity)
  have hx512 : (512 : ℚ) ≤ x := by
    rw [hx]
    calc (512 : ℚ) = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) hbig
  have hx0 : 0 ≤ 1 + x := by linarith
  have key : 2 * (x * M) ≤ (1 + x) * (M * (2304 / 1155)) := by
    rw [← hsplitQ]; exact mul_le_mul_of_nonneg_left hbound hx0
  nlinarith [mul_le_mul_of_nonneg_left hx512 hMpos.le]

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max 8 (max A1 A2), fun n hn hnsq hcard => ?_⟩
  by_cases h4 : (n / 2 ^ n.factorization 2).primeFactors.card ≤ 4
  · exact (small_case n hn h4).trans (le_max_left _ _)
  by_cases h8 : (n / 2 ^ n.factorization 2).primeFactors.card ≤ 8
  · exact (h1 n hn hnsq (by omega) h8).trans
      ((le_max_left A1 A2).trans (le_max_right _ _))
  · exact (h2 n hn hnsq (by omega)).trans
      ((le_max_right A1 A2).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R1_H3_R3_H2_R2_H2_R1
