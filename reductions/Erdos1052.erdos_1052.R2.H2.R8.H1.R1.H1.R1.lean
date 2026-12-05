import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1

/-! Size and reciprocal-product bounds for supports meeting the seed twice. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R1

/-- Bound the size of the whole support when two distinct support primes
occur in the seed of an admissible balance. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ m : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (∃ p ∈ S, ∃ q ∈ S, p < q ∧ p*q ∣ 2^a+1) → S.card ≤ m

/-- A fixed product of a bounded number of reciprocal shifts has bounded
denominators. For fixed length the sorted denominator tuples form an
antichain under coordinatewise comparison. -/
def H2 : Prop :=
  ∀ A B m : ℕ, 0 < A → 0 < B → ∃ X : ℕ, ∀ x : ℕ, ∀ S : Finset ℕ,
    0 < x → (∀ p ∈ S, 0 < p) → S.card ≤ m →
    (x+1)*A*(∏ p ∈ S, (1+p)) = x*B*(∏ p ∈ S, p) → x ≤ X

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1.H1 := by
  intro size bound c hc hfac hexc
  obtain ⟨m, hm⟩ := size c hc hfac hexc
  let C := ∏ p ∈ c.primeFactors, (1+p^c.factorization p)
  have hC : 0 < C := Finset.prod_pos fun p _ => by positivity
  obtain ⟨X, hX⟩ := bound C (2*c) m hC (Nat.mul_pos (by decide) hc.pos)
  refine ⟨X+1, ?_⟩
  intro a S
  dsimp only
  intro ha hs hsub hpr E p hp q hq hlt hpd hqd
  have hcop := (Nat.coprime_primes (hpr p hp).1 (hpr q hq).1).mpr hlt.ne
  have hcard := hm a S ha hs hsub hpr E ⟨p,hp,q,hq,hlt,hcop.mul_dvd_of_dvd_of_dvd hpd hqd⟩
  rw [Core42255027.sigma_power_two_times (by omega : 0 < a) hc hc.pos.ne'] at E
  have hx := hX (2^a) S (by positivity) (fun r hr => (hpr r hr).1.pos) hcard
    (by simpa only [C, mul_left_comm, mul_assoc, mul_comm] using E)
  exact (Nat.le_of_dvd (by positivity) hpd).trans (Nat.add_le_add_right hx 1)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R1_H1_R1
