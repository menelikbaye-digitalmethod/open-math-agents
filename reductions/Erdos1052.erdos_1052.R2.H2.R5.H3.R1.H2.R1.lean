import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1

/-- In a squarefree prime product each prime absent from the second factor
belongs to the first. Removing its power of two leaves exactly these primes
when the odd part is coprime to the core. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (a c x y : ℕ), 0 < x → 0 < c →
    (∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 * c) →
    x * y = 2 ^ a * c * ∏ q ∈ S, q →
    (ordCompl[2] x).Coprime c →
    ordCompl[2] x = ∏ q ∈ S.filter (fun q => ¬ q ∣ y), q

/-- Delete one shift from the left side of the balance. If the missing
support primes account for its entire odd part and all exceed three,
one of them is bounded in terms of the core. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = 2 * b * ∏ q ∈ S, q →
      4 ∣ a → ∀ p ∈ S,
      let T := S.filter (fun q => ¬ q ∣ u * ∏ r ∈ S.erase p, (1 + r))
      T.Nonempty → (∀ q ∈ T, 5 ≤ q) →
      ordCompl[2] (1 + p) = ∏ q ∈ T, q → ∃ q ∈ T, q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1.H2 := by
  classical
  intro factor bound c hc powerful
  obtain ⟨B, hB⟩ := bound c hc powerful
  refine ⟨(Finset.Icc 5 (max B c)).filter Nat.Prime, ?_, ?_⟩
  · intro q hq
    obtain ⟨hr, prime⟩ := Finset.mem_filter.mp hq
    exact ⟨prime, (Finset.mem_Icc.mp hr).1⟩
  intro a S b u ha _large _interval primes balance four p hp nontrivial noThree
  let d := ordCompl[2] (1 + p)
  have lower (q : ℕ) (prime : q.Prime) (hd : q ∣ d) : 5 ≤ q := by
    have h2 := Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0)
    have h₁ := prime.two_le
    have h₄ : q ≠ 4 := by rintro rfl; exact (by decide : ¬ Nat.Prime 4) prime
    change ¬ 2 ∣ d at h2
    change ¬ 3 ∣ d at noThree
    by_contra! h
    have : q = 2 ∨ q = 3 := by omega
    rcases this with rfl | rfl
    · exact h2 hd
    · exact noThree hd
  suffices ∃ q, q.Prime ∧ q ∣ d ∧ q ≤ max B c by
    obtain ⟨q, prime, hd, hq⟩ := this
    exact ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨lower q prime hd, hq⟩, prime⟩, hd⟩
  by_cases hcop : d.Coprime c
  · let y := u * ∏ r ∈ S.erase p, (1 + r)
    let T := S.filter (fun q => ¬ q ∣ y)
    have hs (q : ℕ) (hq : q ∈ S) : q.Prime ∧ ¬ q ∣ 2 * c := by
      refine ⟨(primes q hq).1, fun h => (primes q hq).2 (h.trans ?_)⟩
      exact mul_dvd_mul_right (dvd_pow_self 2 (by omega : a ≠ 0)) c
    have he : (1 + p) * y = 2 ^ (a+1) * c * ∏ q ∈ S, q := by
      calc
        (1 + p) * y = u * ((1 + p) * ∏ r ∈ S.erase p, (1 + r)) := by dsimp [y]; ac_rfl
        _ = u * (∏ r ∈ S, (1 + r)) := by rw [Finset.mul_prod_erase _ _ hp]
        _ = _ := by rw [balance, pow_succ]; dsimp [b]; ac_rfl
    have ht : d = ∏ q ∈ T, q := factor S (a+1) c (1+p) y (by omega) hc.pos hs he hcop
    have hne : T.Nonempty := by
      by_contra! h
      exact nontrivial (by simpa [h] using ht)
    have dvdOfMem (q : ℕ) (hq : q ∈ T) : q ∣ d := by
      rw [ht]
      exact Finset.dvd_prod_of_mem id hq
    have primeOfMem (q : ℕ) (hq : q ∈ T) := (hs q (Finset.mem_filter.mp hq).1).1
    obtain ⟨q, hq, small⟩ := hB a S ha _large _interval primes balance four p hp hne
      (fun q hq => lower q (primeOfMem q hq) (dvdOfMem q hq)) ht
    exact ⟨q, primeOfMem q hq, dvdOfMem q hq, small.trans (le_max_left _ _)⟩
  · obtain ⟨q, prime, hd, hqc⟩ := Nat.Prime.not_coprime_iff_dvd.mp hcop
    exact ⟨q, prime, hd, (Nat.le_of_dvd hc.pos hqc).trans (le_max_right _ _)⟩

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H3_R1_H2_R1
