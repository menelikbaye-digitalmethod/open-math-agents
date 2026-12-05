import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1

/-- A least factor above the core belongs to S. Each such factor congruent
to two modulo three consumes a factor of three through its own shift. -/
def H1 : Prop :=
  ∀ (a c : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) →
    let T := S.image (fun p => (ordCompl[2] (1+p)).minFac)
    (T.filter (fun q => ¬ (q ∈ S ∧ q % 3 = 1))).card ≤
      c + c.factorization 3 + 5

/-- Bound the number of primes of residue one inside the completion that
occur as the first odd divisor of a shift. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.filter (fun q => q % 3 = 1 ∧
        ∃ p ∈ S, (ordCompl[2] (1+p)).minFac = q)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2.H2 := by
  classical
  intro budget internal c hc powerful
  obtain ⟨B, hb⟩ := internal c hc powerful
  refine ⟨B + (c + c.factorization 3 + 5), ?_⟩
  intro a ha restriction five S b u card sub primes bal
  have dvd : (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) := by
    rw [show 2^(a+1)*c = 2*(2^a*c) by rw [pow_succ]; ac_rfl, ← bal]
    exact dvd_mul_left _ _
  let T := S.image (fun p => (ordCompl[2] (1+p)).minFac)
  let P := fun q : ℕ => q ∈ S ∧ q % 3 = 1
  have hext := budget a c S hc.pos (fun p hp => (primes p hp).1) dvd
  have hint := hb a ha restriction five S card sub primes bal
  have incl : T.filter P ⊆ S.filter (fun q => q % 3 = 1 ∧
      ∃ p ∈ S, (ordCompl[2] (1+p)).minFac = q) := by
    intro q hq
    obtain ⟨ht, hs, hr⟩ := Finset.mem_filter.mp hq
    exact Finset.mem_filter.mpr ⟨hs, hr, Finset.mem_image.mp ht⟩
  change T.card ≤ _
  rw [← Finset.card_filter_add_card_filter_not (s := T) P]
  exact Nat.add_le_add ((Finset.card_le_card incl).trans hint) hext

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2_H2_R1
