import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2

-- Reduction Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R10.H1.R2.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2

/-- An odd Mersenne prime larger than three cannot divide a binary power plus one. -/
def H1 : Prop :=
  ∀ q a : ℕ, q.Prime → 3 < q → ordCompl[2] (q+1) = 1 → ¬ q ∣ 2^a+1

/-- Count shifted primes receiving at least one Mersenne divisor. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    (P.filter fun r => ∃ q ∈ P, ordCompl[2] (q+1) = 1 ∧ q ∣ r+1).card ≤ B

/-- Bound the multiplicity of distinct Mersenne divisors at a single shifted prime. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ (a : ℕ) (P : Finset ℕ), 5 ≤ a →
    (∀ q ∈ P, q.Prime ∧ q ∉ ({2,3,5,19,23,137,139,151,547,4831,9661} : Finset ℕ)) →
    (2^a+1)*2^21*(∏ q ∈ P, (q+1)) = 2^(a+1)*1565001*(∏ q ∈ P, q) →
    ∀ r ∈ P, (P.filter fun q => ordCompl[2] (q+1) = 1 ∧ q ∣ r+1).card ≤ K

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2.H1 := by
  classical
  rintro avoid ⟨B, parents⟩ ⟨K, fibers⟩
  refine ⟨B*K, ?_⟩
  intro a P ha hp E
  let R := P.filter fun r => ∃ q ∈ P, ordCompl[2] (q+1) = 1 ∧ q ∣ r+1
  let F := fun r : ℕ => P.filter fun q => ordCompl[2] (q+1) = 1 ∧ q ∣ r+1
  have cover : (P.filter fun q => ordCompl[2] (q+1) = 1) ⊆ R.biUnion F := by
    intro q h
    obtain ⟨hq,hm⟩ := Finset.mem_filter.mp h
    obtain ⟨pq,ex⟩ := hp q hq
    have ne2 : q ≠ 2 := fun e => ex (by simp [e])
    have ne3 : q ≠ 3 := fun e => ex (by simp [e])
    have low := pq.two_le
    have d : q ∣ (2^a+1)*2^21*(∏ r ∈ P, (r+1)) := by
      rw [E]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hq) _
    have dn : ¬ q ∣ (2:ℕ)^21 := fun u => ne2
      ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_two).mp (pq.dvd_of_dvd_pow u))
    have dp := (pq.dvd_mul.mp d).resolve_left (fun u =>
      (pq.dvd_mul.mp u).elim (avoid q a pq (by omega) hm) dn)
    obtain ⟨r,hr,dr⟩ := (Prime.dvd_finsetProd_iff pq.prime (fun r : ℕ => r+1)).mp dp
    exact Finset.mem_biUnion.mpr ⟨r, Finset.mem_filter.mpr ⟨hr,q,hq,hm,dr⟩,
      Finset.mem_filter.mpr ⟨hq,hm,dr⟩⟩
  exact (Finset.card_le_card cover).trans ((Finset.card_biUnion_le_card_mul R F K
    (fun r hr => fibers a P ha hp E r (Finset.mem_filter.mp hr).1)).trans
    (Nat.mul_le_mul_right K (parents a P ha hp E)))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H1_R2_H1_R2
