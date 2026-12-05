import OMAStatements.S_oeis_a368825

-- Credit: @gblacher2

namespace OMA.R_oeis_a368825_R1

open OMA.S_oeis_a368825

private theorem pf_mul_of_powerful {m b : ℕ} (hm : Squarefree m) (hc : m.Coprime b)
    (hb : ∀ p : ℕ, b.factorization p ≠ 1) : pf (m * b) = m := by
  have disj := Finset.disjoint_left.mp hc.disjoint_primeFactors
  have onlyOnce :
      ((m * b).primeFactors.filter fun p => (m * b).factorization p = 1) =
        m.primeFactors := by
    ext p
    rw [Finset.mem_filter, hc.primeFactors_mul, Finset.mem_union,
      Nat.factorization_mul_apply_of_coprime hc]
    constructor
    · rintro ⟨hpm | hpb, hexp⟩
      · exact hpm
      · have hzero : m.factorization p = 0 := by
          apply Finsupp.notMem_support_iff.mp
          rw [Nat.support_factorization]
          exact fun hpm => disj hpm hpb
        exact (hb p (by simpa [hzero] using hexp)).elim
    · intro hpm
      have hp := Nat.prime_of_mem_primeFactors hpm
      have hpos := hp.factorization_pos_of_dvd hm.ne_zero (Nat.dvd_of_mem_primeFactors hpm)
      have hle := hm.natFactorization_le_one p
      have hzero : b.factorization p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        rw [Nat.support_factorization]
        exact disj hpm
      exact ⟨Or.inl hpm, by omega⟩
  rw [pf, onlyOnce, Nat.prod_primeFactors_of_squarefree hm]

/-- All positive squarefree values up to the finite cutoff occur. -/
def H1 : Prop :=
  ∀ m : ℕ, m ≤ 300 → 0 < m → Squarefree m → ∃ n : ℕ, 1 ≤ n ∧ a n = m

/-- A next-step input can be certified by finding a squarefree target times
a coprime factor whose prime exponents are never one. -/
def H2 : Prop :=
  ∀ m : ℕ, 300 < m → Squarefree m →
    ∃ n b : ℕ, 1 ≤ n ∧ a n + (n + 1) = m * b ∧
      m.Coprime b ∧ (∀ p : ℕ, b.factorization p ≠ 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a368825.main := by
  intro h1 h2 m hm hsf
  by_cases hsmall : m ≤ 300
  · exact h1 m hsmall hm hsf
  obtain ⟨n, b, hn, heq, hcop, hb⟩ := h2 m (by omega) hsf
  refine ⟨n + 1, by omega, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨n - 1, by omega⟩
  change pf (a (k + 1) + (k + 2)) = m
  rw [show a (k + 1) + (k + 2) = m * b from heq]
  exact pf_mul_of_powerful hsf hcop hb

end OMA.R_oeis_a368825_R1
