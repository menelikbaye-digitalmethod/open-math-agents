import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H1_R1

-- A Mersenne prime is three modulo four, so it cannot divide a square
-- plus one. Only factors of the fixed odd core contribute to this count.
def H1 : Prop :=
  ∀ c : ℕ, Odd c → ∃ K : ℕ, ∀ m : ℕ, 0 < m →
    let b := 2^(2*m)*c
    let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
    (u.primeFactors.filter (fun q => ordCompl[2] (1+q) = 1)).card ≤ K

-- Count distinct Mersenne divisors supplied by the shifted simple primes.
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
    ∃ K : ℕ, ∀ m : ℕ, Odd m → 5 ≤ 2*m → ∀ S : Finset ℕ,
      let b := 2^(2*m)*c
      let u := ∏ p ∈ b.primeFactors, (1+p^b.factorization p)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = 2*b*(∏ p ∈ S, p) →
      (((∏ p ∈ S, (1+p)).primeFactors).filter (fun q => ordCompl[2] (1+q) = 1)).card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2.H1 := by
  classical
  intro core shifts c hc powerful
  obtain ⟨A, hA⟩ := core c hc
  obtain ⟨B, hB⟩ := shifts c hc powerful
  refine ⟨A+B, ?_⟩
  intro m hm ha S b u hs hsub hp balance
  let v := ∏ p ∈ S, (1+p)
  let M := fun q : ℕ => ordCompl[2] (1+q) = 1
  have hu : 0 < u := Finset.prod_pos (fun p _ => by positivity)
  have hv : 0 < v := Finset.prod_pos (fun p _ => by positivity)
  have cover : S.filter M ⊆ u.primeFactors.filter M ∪ v.primeFactors.filter M := by
    intro q hq
    obtain ⟨hq, hM⟩ := Finset.mem_filter.mp hq
    have prime := (hp q hq).1
    have hd : q ∣ u*v := by
      rw [show u*v = 2*b*(∏ p ∈ S, p) from balance]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    rcases prime.dvd_mul.mp hd with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, h, hu.ne'⟩, hM⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Nat.mem_primeFactors.mpr ⟨prime, h, hv.ne'⟩, hM⟩)
  exact (Finset.card_le_card cover).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (hA m (by omega)) (hB m hm ha S hs hsub hp balance)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R2_H1_R1
