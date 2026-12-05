import OMAStatements.S_oeis_a342172

-- Reduction oeis-a342172.R1 of A342172: uniqueness of the most frequent prime signature.
-- Credit: @perturbedmuffin

namespace OMA.R_oeis_a342172_R1

open OMA.S_oeis_a342172

-- Each occurring nonsquarefree signature loses to some squarefree signature.
def H1 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∀ T : Multiset ℕ, T.sum < n → 0 < count n T →
    (∃ e ∈ T, 1 < e) → ∃ k < n, count n T < count n (Multiset.replicate k 1)

-- The counts of squarefree integers have a unique maximizing number of prime factors.
def H2 : Prop :=
  ∀ n : ℕ, 5 ≤ n → ∃ k < n, ∀ l < n, l ≠ k →
    count n (Multiset.replicate l 1) < count n (Multiset.replicate k 1)

lemma count_pos_iff {n : ℕ} {T : Multiset ℕ} :
    0 < count n T ↔
      ∃ m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1), sig m = T := by
  rw [count, Finset.card_pos]
  simp only [Finset.Nonempty, Finset.mem_filter]

lemma sum_sig_le_size {n m : ℕ} (hm : m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1)) :
    (sig m).sum < n := by
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
  have hm0 : m ≠ 0 := ne_of_gt ((pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hlo)
  have hpow : 2 ^ (sig m).sum ≤ m := by
    change 2 ^ (∑ p ∈ m.primeFactors, m.factorization p) ≤ m
    rw [← Finset.prod_pow_eq_pow_sum]
    calc
      (∏ p ∈ m.primeFactors, 2 ^ m.factorization p) ≤
          ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
        Finset.prod_le_prod' fun p hp =>
          Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _
      _ = m := Nat.prod_factorization_pow_eq_self hm0
  have htop : m < (2 : ℕ) ^ n := by
    have hp : 0 < (2 : ℕ) ^ n := pow_pos (by decide) _
    omega
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < (2 : ℕ))).mp (hpow.trans_lt htop)

lemma exponent_pos {m e : ℕ} (he : e ∈ sig m) : 0 < e := by
  obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp he
  exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)

lemma initial_case (n : ℕ) (hn : 1 ≤ n) (hsmall : n < 5) :
    ∃ S : Multiset ℕ, ∀ T : Multiset ℕ, T ≠ S → count n T < count n S := by
  suffices ∃ S : Multiset ℕ, 0 < count n S ∧
      ∀ m ∈ Finset.Icc (2 ^ (n - 1)) (2 ^ n - 1),
        sig m = S ∨ count n (sig m) < count n S by
    obtain ⟨S, hpos, h⟩ := this
    refine ⟨S, fun T hTS => ?_⟩
    by_cases hT : 0 < count n T
    · obtain ⟨m, hm, rfl⟩ := count_pos_iff.mp hT
      exact (h m hm).resolve_left hTS
    · omega
  interval_cases n
  · refine ⟨Multiset.replicate 0 1, by decide +kernel, ?_⟩
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    norm_num at hlo hhi
    interval_cases m <;> decide +kernel
  · refine ⟨Multiset.replicate 1 1, by decide +kernel, ?_⟩
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    norm_num at hlo hhi
    interval_cases m <;> decide +kernel
  · refine ⟨Multiset.replicate 1 1, by decide +kernel, ?_⟩
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    norm_num at hlo hhi
    interval_cases m <;> decide +kernel
  · refine ⟨Multiset.replicate 2 1, by decide +kernel, ?_⟩
    intro m hm
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    norm_num at hlo hhi
    interval_cases m <;> decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a342172.main := by
  intro dominance mode n hn
  by_cases hsmall : n < 5
  · exact initial_case n hn hsmall
  have hn5 : 5 ≤ n := by omega
  obtain ⟨k, hk, hmode⟩ := mode n hn5
  have hpos : 0 < count n (Multiset.replicate k 1) := by
    by_cases h0 : 0 = k
    · exact (Nat.zero_le _).trans_lt (hmode 1 (by omega) (by omega))
    · exact (Nat.zero_le _).trans_lt (hmode 0 (by omega) h0)
  refine ⟨Multiset.replicate k 1, fun T hT => ?_⟩
  by_cases hTpos : 0 < count n T
  · obtain ⟨m, hm, hmT⟩ := count_pos_iff.mp hTpos
    have hsum : T.sum < n := hmT ▸ sum_sig_le_size hm
    by_cases hlarge : ∃ e ∈ T, 1 < e
    · obtain ⟨l, hl, hlt⟩ := dominance n hn5 T hsum hTpos hlarge
      by_cases hlk : l = k
      · exact hlk ▸ hlt
      · exact hlt.trans (hmode l hl hlk)
    · have hrep : T = Multiset.replicate T.card 1 := Multiset.eq_replicate_of_mem (by
        intro e he
        have hepos : 0 < e := exponent_pos (hmT.symm ▸ he)
        have hle : e ≤ 1 := le_of_not_gt fun h => hlarge ⟨e, he, h⟩
        omega)
      have hcard : T.card < n := by
        rw [hrep] at hsum
        simpa using hsum
      have hdiff : T.card ≠ k := fun he => hT (he ▸ hrep)
      calc
        count n T = count n (Multiset.replicate T.card 1) := congrArg (count n) hrep
        _ < count n (Multiset.replicate k 1) := hmode T.card hcard hdiff
  · omega

end OMA.R_oeis_a342172_R1
