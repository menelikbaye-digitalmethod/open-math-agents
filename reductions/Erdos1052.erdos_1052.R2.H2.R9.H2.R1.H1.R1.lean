import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1

/-! Cover the Mersenne primes in a balanced completion by the divisors of each
left-hand factor. The size of the cover and the size of each fiber give a product bound. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R1

/-- Bound the number of distinct supply factors hit by Mersenne primes. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ((insert u (S.image (fun q => 1+q))).filter
        (fun n => ∃ p ∈ S, ordCompl[2] (1+p) = 1 ∧ p ∣ n)).card ≤ B

/-- Bound the number of distinct Mersenne divisors supplied by any one factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, Odd a → (c = 3^7*139^2 → ∀ q ∈ a.primeFactors, 43 < q) →
      5 ≤ a → ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1 + q^b.factorization q)
      4 ≤ S.card → S ⊆ Finset.Icc 3 u → (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*(∏ p ∈ S, p) →
      ∀ n ∈ insert u (S.image (fun q => 1+q)),
        (S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ p ∣ n)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1.H1 := by
  classical
  intro h₁ h₂ c hc hpow
  obtain ⟨A, hA⟩ := h₁ c hc hpow
  obtain ⟨B, hB⟩ := h₂ c hc hpow
  refine ⟨A*B, ?_⟩
  intro a ha hr hmin S b u hcard hsub hp bal
  let D := insert u (S.image (fun q => 1+q))
  let T := D.filter (fun n => ∃ p ∈ S, ordCompl[2] (1+p) = 1 ∧ p ∣ n)
  let F := fun n : ℕ => S.filter (fun p => ordCompl[2] (1+p) = 1 ∧ p ∣ n)
  have hT : T.card ≤ A := hA a ha hr hmin S hcard hsub hp bal
  have hF : ∀ n ∈ D, (F n).card ≤ B := hB a ha hr hmin S hcard hsub hp bal
  have cover : S.filter (fun p => ordCompl[2] (1+p) = 1) ⊆ T.biUnion F := by
    intro p h
    obtain ⟨hs, hm⟩ := Finset.mem_filter.mp h
    have prime := (hp p hs).1
    have hd : p ∣ u * ∏ q ∈ S, (1+q) := by
      rw [bal]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hs) _
    have witness : ∃ n ∈ D, p ∣ n := by
      rcases prime.dvd_mul.mp hd with hu | hprod
      · exact ⟨u, Finset.mem_insert_self _ _, hu⟩
      · obtain ⟨q, hq, hdq⟩ := (prime.prime.dvd_finsetProd_iff (fun q : ℕ => 1+q)).mp hprod
        exact ⟨1+q, Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hq), hdq⟩
    obtain ⟨n, hn, hd'⟩ := witness
    exact Finset.mem_biUnion.mpr ⟨n, Finset.mem_filter.mpr ⟨hn, p, hs, hm, hd'⟩,
      Finset.mem_filter.mpr ⟨hs, hm, hd'⟩⟩
  calc
    _ ≤ (T.biUnion F).card := Finset.card_le_card cover
    _ ≤ ∑ n ∈ T, (F n).card := Finset.card_biUnion_le
    _ ≤ ∑ _n ∈ T, B := Finset.sum_le_sum fun n hn => hF n (Finset.mem_filter.mp hn).1
    _ = T.card * B := by simp
    _ ≤ A * B := Nat.mul_le_mul_right _ hT

end OMA.R_Erdos1052_erdos_1052_R2_H2_R9_H2_R1_H1_R1
