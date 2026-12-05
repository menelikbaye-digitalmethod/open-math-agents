import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3

/-! A second moment estimate controls the valuation mass above a fixed cutoff. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1

/-- A divisor of a binary power plus one cannot be a prime congruent to seven modulo eight. -/
def H1 : Prop :=
  ∀ a p : ℕ, p.Prime → p ∣ 2^a+1 → (1+p).factorization 2 ≤ 2

/-- A uniform second moment bound for the shifts outside the binary factor. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) → c ≠ 3^7*139^2 →
    ∃ C : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬p ∣ b) →
      u*(∏ p ∈ S, (1+p)) = (2*b)*∏ p ∈ S,p →
      (∑ p ∈ S.filter (fun p => ¬p ∣ 2^a+1), ((1+p).factorization 2)^2) ≤
        C * ∑ p ∈ S, (1+p).factorization 2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3.H1 := by
  classical
  intro roots moment c hc hp he
  obtain ⟨C, hC⟩ := moment c hc hp he
  let k := 2*C+2
  refine ⟨k, ?_⟩
  intro a S b u ha hs hi hprime hbal
  let v := fun p : ℕ => (1+p).factorization 2
  let T := S.filter (fun p => k < v p)
  let L := S.filter (fun p => v p ≤ k)
  have hsub : T ⊆ S.filter (fun p => ¬p ∣ 2^a+1) := by
    intro p h
    obtain ⟨hm, hv⟩ := Finset.mem_filter.mp h
    refine Finset.mem_filter.mpr ⟨hm, fun hd => ?_⟩
    have hb := roots a p (hprime p hm).1 hd
    change k < (1+p).factorization 2 at hv
    dsimp [k] at hv
    omega
  have bound : k * (∑ p ∈ T, v p) ≤ C * ∑ p ∈ S, v p := calc
    _ = ∑ p ∈ T, k*v p := Finset.mul_sum ..
    _ ≤ ∑ p ∈ T, (v p)^2 := Finset.sum_le_sum fun p h => by
      rw [pow_two]
      exact Nat.mul_le_mul_right _ (Nat.le_of_lt (Finset.mem_filter.mp h).2)
    _ ≤ ∑ p ∈ S.filter (fun p => ¬p ∣ 2^a+1), (v p)^2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (by intros; omega)
    _ ≤ _ := hC a S ha hs hi hprime hbal
  have split : (∑ p ∈ L, v p) + (∑ p ∈ T, v p) = ∑ p ∈ S, v p := by
    simpa [L,T,not_le] using
      (Finset.sum_filter_add_sum_filter_not S (fun p => v p ≤ k) v)
  change (∑ p ∈ S, v p) ≤ 2 * ∑ p ∈ L, v p
  rw [← split] at bound ⊢
  dsimp [k] at bound
  by_contra! bad
  have h := Nat.mul_le_mul_left C (show (∑ p ∈ L, v p) ≤ ∑ p ∈ T, v p by omega)
  rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_add] at bound
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R10_H2_R3_H1_R1
