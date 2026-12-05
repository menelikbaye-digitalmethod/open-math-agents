import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2

-- Credit: @ryansolves
namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1

/-- Bound odd primes whose square occurs in a single component shift. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors,
      p ^ 2 ∣ 1 + q ^ n.factorization q → p ≤ A

/-- Bound odd common prime divisors of two distinct component shifts. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 → ∀ q ∈ n.primeFactors, ∀ r ∈ n.primeFactors,
      q ≠ r → p ∣ 1 + q ^ n.factorization q → p ∣ 1 + r ^ n.factorization r → p ≤ B

private theorem square_sources {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℕ)
    (h : p ^ 2 ∣ ∏ q ∈ s, f q) :
    (∃ q ∈ s, p ^ 2 ∣ f q) ∨
    (∃ q ∈ s, ∃ r ∈ s, q ≠ r ∧ p ∣ f q ∧ p ∣ f r) := by
  have hd : p ∣ p ^ 2 := ⟨p, by ring⟩
  obtain ⟨q, hq, hqp⟩ := (hp.prime.dvd_finsetProd_iff f).mp (hd.trans h)
  by_cases hr : ∃ r ∈ s.erase q, p ∣ f r
  · obtain ⟨r, hr, hrp⟩ := hr
    obtain ⟨hrq, hrs⟩ := Finset.mem_erase.mp hr
    exact Or.inr ⟨q, hq, r, hrs, Ne.symm hrq, hqp, hrp⟩
  · have hc : p.Coprime (∏ r ∈ s.erase q, f r) :=
      hp.coprime_iff_not_dvd.mpr (fun d => hr ((hp.prime.dvd_finsetProd_iff f).mp d))
    have hh : p ^ 2 ∣ (∏ r ∈ s.erase q, f r) * f q := by
      rwa [Finset.prod_erase_mul _ _ hq]
    exact Or.inl ⟨q, hq, (hc.pow_left 2).dvd_of_dvd_mul_left hh⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let M := max A B + 1
  refine ⟨M ^ M, fun n hn hcard => ?_⟩
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  rw [OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne'] at hsum
  let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
  have hb : ∀ p ∈ S, p < M := by
    intro p hp
    obtain ⟨hpf, hodd, he⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primeFactors hpf
    have hval := hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpf)
    have hsq : p ^ 2 ∣ n := (hprime.pow_dvd_iff_le_factorization hpos.ne').mpr (by omega)
    have hs : p ^ 2 ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [hsum]
      exact dvd_mul_of_dvd_right hsq 2
    rcases square_sources hprime _ _ hs with ⟨q, hq, h⟩ | ⟨q, hq, r, hr, hne, h1, h2⟩
    · exact Nat.lt_succ_of_le ((hA n hn hcard p hprime hodd q hq h).trans (le_max_left A B))
    · exact Nat.lt_succ_of_le ((hB n hn hcard p hprime hodd q hq r hr hne h1 h2).trans
        (le_max_right A B))
  have hsub : S ⊆ Finset.range M := fun p hp => Finset.mem_range.mpr (hb p hp)
  calc
    (∏ p ∈ S, p) ≤ ∏ _p ∈ S, M := Finset.prod_le_prod' (fun p hp => (hb p hp).le)
    _ = M ^ S.card := by simp
    _ ≤ M ^ M := Nat.pow_le_pow_right (Nat.zero_lt_succ _) (by simpa using Finset.card_le_card hsub)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R1
