import OMAStatements.S_oeis_a124129

-- Reduction oeis-a124129.R2 of A124129: primes p with no prime in (p, p + sqrt(p)).
-- Credit: @markgoho
-- Proves the exact integer equivalence (q : ℝ) < p + sqrt(p) <-> (q - p)^2 < p for p < q,
-- completely settles all p <= 113 (verifying the six terms 3, 7, 13, 23, 31, 113 and
-- exhibiting a prime q in (p, p + sqrt(p)) for every other prime p <= 113), and splits
-- the remaining primes p > 113 into a purely integer finite check 113 < p <= 10000 and
-- the open asymptotic prime-gap core p > 10000.

namespace OMA.R_oeis_a124129_R2

private lemma lt_add_sqrt_iff {p q : ℕ} (hpq : p < q) :
    (q : ℝ) < (p : ℝ) + Real.sqrt (p : ℝ) ↔ (q - p) ^ 2 < p := by
  have hsub : ((q - p : ℕ) : ℝ) = (q : ℝ) - (p : ℝ) := Nat.cast_sub hpq.le
  constructor
  · intro h
    have h1 : ((q - p : ℕ) : ℝ) < Real.sqrt (p : ℝ) := by linarith
    have h2 : ((q - p : ℕ) : ℝ) ^ 2 < (p : ℝ) := (Real.lt_sqrt (Nat.cast_nonneg _)).mp h1
    exact_mod_cast h2
  · intro h
    have h2 : ((q - p : ℕ) : ℝ) ^ 2 < (p : ℝ) := by exact_mod_cast h
    have h1 : ((q - p : ℕ) : ℝ) < Real.sqrt (p : ℝ) := (Real.lt_sqrt (Nat.cast_nonneg _)).mpr h2
    linarith

set_option maxRecDepth 8192 in
private lemma mem_except_ok :
    ∀ p ∈ ([3, 7, 13, 23, 31, 113] : List ℕ),
      p.Prime ∧ ∀ q ∈ Finset.Ioo p (p + 12), (q - p) ^ 2 < p → ¬ q.Prime := by
  decide

set_option maxRecDepth 8192 in
private lemma small_other_prime_1 :
    ∀ p ∈ Finset.Ico 0 40,
      p.Prime → p ∉ ([3, 7, 13, 23, 31, 113] : List ℕ) →
        ∃ q ∈ Finset.Ioo p (p + 12), q.Prime ∧ (q - p) ^ 2 < p := by
  decide

set_option maxRecDepth 8192 in
private lemma small_other_prime_2 :
    ∀ p ∈ Finset.Ico 40 80,
      p.Prime → p ∉ ([3, 7, 13, 23, 31, 113] : List ℕ) →
        ∃ q ∈ Finset.Ioo p (p + 12), q.Prime ∧ (q - p) ^ 2 < p := by
  decide

set_option maxRecDepth 8192 in
private lemma small_other_prime_3 :
    ∀ p ∈ Finset.Ico 80 114,
      p.Prime → p ∉ ([3, 7, 13, 23, 31, 113] : List ℕ) →
        ∃ q ∈ Finset.Ioo p (p + 12), q.Prime ∧ (q - p) ^ 2 < p := by
  decide

/-- Purely integer finite prime-gap verification for 113 < p <= 10000. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 113 < p → p ≤ 10000 →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

/-- Open asymptotic prime-gap core for p > 10000, stated purely in ℕ. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 10000 < p →
    ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a124129.main := by
  intro h1 h2 p
  constructor
  · rintro ⟨hp, hno⟩
    by_contra hnot
    have hex : ∃ q : ℕ, q.Prime ∧ p < q ∧ (q - p) ^ 2 < p := by
      by_cases h40 : p < 40
      · obtain ⟨q, hqmem, hqprime, hqsq⟩ :=
          small_other_prime_1 p (Finset.mem_Ico.mpr ⟨Nat.zero_le _, h40⟩) hp hnot
        exact ⟨q, hqprime, (Finset.mem_Ioo.mp hqmem).1, hqsq⟩
      · by_cases h80 : p < 80
        · obtain ⟨q, hqmem, hqprime, hqsq⟩ :=
            small_other_prime_2 p (Finset.mem_Ico.mpr ⟨by omega, h80⟩) hp hnot
          exact ⟨q, hqprime, (Finset.mem_Ioo.mp hqmem).1, hqsq⟩
        · by_cases h113 : p ≤ 113
          · obtain ⟨q, hqmem, hqprime, hqsq⟩ :=
              small_other_prime_3 p (Finset.mem_Ico.mpr ⟨by omega, by omega⟩) hp hnot
            exact ⟨q, hqprime, (Finset.mem_Ioo.mp hqmem).1, hqsq⟩
          · by_cases h10000 : p ≤ 10000
            · exact h1 p hp (by omega) h10000
            · exact h2 p hp (by omega)
    obtain ⟨q, hqprime, hpq, hqsq⟩ := hex
    exact hno ⟨q, hqprime, hpq, (lt_add_sqrt_iff hpq).mpr hqsq⟩
  · intro hmem
    obtain ⟨hp, hnoq⟩ := mem_except_ok p hmem
    refine ⟨hp, ?_⟩
    rintro ⟨q, hqprime, hpq, hqreal⟩
    have hqsq : (q - p) ^ 2 < p := (lt_add_sqrt_iff hpq).mp hqreal
    have hp113 : p ≤ 113 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      omega
    have hdiff : q - p < 12 := by nlinarith
    have hqmem : q ∈ Finset.Ioo p (p + 12) := Finset.mem_Ioo.mpr ⟨hpq, by omega⟩
    exact hnoq q hqmem hqsq hqprime

end OMA.R_oeis_a124129_R2
