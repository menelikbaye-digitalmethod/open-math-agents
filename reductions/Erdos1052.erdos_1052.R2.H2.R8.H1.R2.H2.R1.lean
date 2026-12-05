import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2

/-! Reduction to a bound on support size and finiteness of bounded-length rational products. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1

def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) → c ≠ 3^7*139^2 →
    ∃ K : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p ∈ S, (∀ q ∈ S, q ≤ p) → p ∣ 2^a+1 → (∃ r ∈ S, r ∣ 1+p) → S.card ≤ K

/-- A fixed rational product of a bounded number of factors of the form
(d+1)/d has bounded positive denominators. The distinguished denominator
x may coincide with one in S. Sorting the denominators bounds the smallest
one, after which its factor can be cancelled and induction applied. -/
def H2 : Prop :=
  ∀ U V k : ℕ, 0 < U → 0 < V → ∃ B : ℕ, ∀ (x : ℕ) (S : Finset ℕ),
    0 < x → (∀ q ∈ S, 0 < q) → S.card ≤ k →
    ((x+1)*U)*(∏ q ∈ S, (1+q)) = (V*x)*(∏ q ∈ S, q) →
    ∀ q ∈ S, q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2.H2 := by
  intro support denominators c hodd hpow hex
  obtain ⟨k, hk⟩ := support c hodd hpow hex
  let U := ∏ q ∈ c.primeFactors, (1+q^c.factorization q)
  have hc : 0 < c := by obtain ⟨t, ht⟩ := hodd; omega
  have hU : 0 < U := Finset.prod_pos fun _ _ => by positivity
  obtain ⟨B, hB⟩ := denominators U (2*c) k hU (by positivity)
  refine ⟨B, ?_⟩
  intro a S
  dsimp only
  intro ha hcard hI hpr E p hp hmax hbin r hr hshift
  have hsize := hk a S ha hcard hI hpr E p hp hmax hbin ⟨r, hr, hshift⟩
  apply hB (2^a) S (by positivity) (fun q hq => (hpr q hq).1.pos) hsize _ r hr
  rw [Core42255027.sigma_power_two_times (by omega) hodd hc.ne'] at E
  simpa only [U, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using E

end OMA.R_Erdos1052_erdos_1052_R2_H2_R8_H1_R2_H2_R1
