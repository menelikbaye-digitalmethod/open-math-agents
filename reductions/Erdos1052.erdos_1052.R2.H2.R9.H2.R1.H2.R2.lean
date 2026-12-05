import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2

/-- Above the core, two shifts cannot draw on the same prime: its
valuation on the right of the balance equation is at most one. -/
def H1 : Prop :=
  ∀ (a c : ℕ) (S : Finset ℕ), 0 < c → (∀ p ∈ S, p.Prime) →
    (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) →
    let f := fun p : ℕ => (ordCompl[2] (1+p)).minFac
    Set.InjOn f (↑(S.filter (fun p => max 2 c < f p)) : Set ℕ)

/-- Uniformly bound the number of distinct least odd factors of shifts. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      (S.image (fun p => (ordCompl[2] (1+p)).minFac)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1.H2 := by
  intro unique support c hc powerful
  obtain ⟨N, bound⟩ := support c hc powerful
  let B := max (max 2 c) N
  refine ⟨B, ?_⟩
  intro a ha restriction five S b u card sub primes bal
  let f := fun p : ℕ => (ordCompl[2] (1+p)).minFac
  let T := S.filter (fun p => B < f p)
  have dvd : (∏ p ∈ S, (1+p)) ∣ 2^(a+1)*c*(∏ p ∈ S, p) := by
    rw [show 2^(a+1)*c = 2*(2^a*c) by rw [pow_succ]; ac_rfl, ← bal]
    exact dvd_mul_left _ _
  have inj := unique a c S hc.pos (fun p hp => (primes p hp).1) dvd
  have smaller : T ⊆ S.filter (fun p => max 2 c < f p) := by
    intro p hp
    obtain ⟨hs, hgt⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hs, lt_of_le_of_lt (le_max_left _ _) hgt⟩
  have hinj : Set.InjOn f (↑T : Set ℕ) := inj.mono smaller
  change T.card ≤ B
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ S))).trans
    ((bound a ha restriction five S card sub primes bal).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H2_R2
