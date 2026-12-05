import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2

/-! Bound the two nonzero residue classes separately and apply bounded-cardinality finiteness. -/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H2_R1

/- The three-adic budget controls the other nonzero residue class. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∀ B p : ℕ, p.Prime → p % 6 = 1 → ∃ N : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬ q ∣ b) →
      u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q →
      Odd a → (∀ q ∈ a.primeFactors, q ≤ B) → ¬ p ∣ 2 ^ a + 1 → p ∣ a →
      (S.filter (fun q => q % 3 = 1)).card ≤ N

/- With a fixed number of factors, the abundancy equation bounds the
exponent. Along an escaping subsequence each ordered prime coordinate
can be made constant or divergent. The finite coordinates then attain
the limiting ratio, while the two-power factor makes every term larger. -/
def H2 : Prop :=
  ∀ c N : ℕ, Odd c → ∃ A : ℕ, ∀ (a : ℕ) (S : Finset ℕ),
    let b := 2 ^ a * c
    let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
    0 < a → S.card ≤ N → (∀ q ∈ S, q.Prime) →
    u * (∏ q ∈ S, (1 + q)) = (2 * b) * ∏ q ∈ S, q → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2.H2 := by
  classical
  intro hcount hfinite c hc powerful B p hp h6
  obtain ⟨N, hN⟩ := hcount c hc powerful B p hp h6
  obtain ⟨A, hA⟩ := hfinite c (N + c.factorization 3 + 1) hc
  refine ⟨A, ?_⟩
  intro a S b u ha hcard hsub hpr E ho hsmooth hseed hd
  have hpdiv : p ∣ a := (dvd_pow_self p (Nat.succ_ne_zero A)).trans hd
  have hones := hN a S ha hcard hsub hpr E ho hsmooth hseed hpdiv
  let T := S.filter (fun q => q % 3 = 2)
  have primes : ∀ q ∈ S, q.Prime := fun q hq => (hpr q hq).1
  have ht := FixedCoreBudget.residue_budget ho hc.pos.ne' primes
    (FixedCoreBudget.seed_dvd_u ho.pos hc) E (show T ⊆ S from Finset.filter_subset _ _)
    (fun q hq => (Finset.mem_filter.mp hq).2)
  have htwo : T.card ≤ c.factorization 3 := by split_ifs at ht <;> omega
  let U := S.filter (fun q => q % 3 = 1)
  have cover : S ⊆ insert 3 (U ∪ T) := by
    intro q hq
    by_cases h : 3 ∣ q
    · have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (primes q hq)).mp h
      simp [← he]
    · have hr : q % 3 = 1 ∨ q % 3 = 2 := by omega
      rcases hr with hr | hr <;> simp [U, T, hq, hr]
  have hsize := (Finset.card_le_card cover).trans (Finset.card_insert_le _ _)
  have hunion := Finset.card_union_le U T
  change U.card ≤ N at hones
  have hab := hA a S ho.pos (by omega) primes E
  have hpow := Nat.le_of_dvd ho.pos hd
  have hbig := Nat.lt_pow_self hp.one_lt (n := A + 1)
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H1_R2_H2_R1
