import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1

/-!
# Quadratic-Residue Parity Splitting for Mod-`p` Source Count (`R2.H1.R2.H2.R1.H1.R2`)

Split the prime-power sources `q ≠ p` with `p ∣ 1 + q ^ (n.factorization q % (p - 1))`
according to the parity of the reduced exponent `r = n.factorization q % (p - 1)`:
- If `Even r`, then `-1` is a quadratic residue modulo `p`, forcing `p % 4 = 1`.
- Thus even-residue sources can occur only for primes `p ≡ 1 [MOD 4]`, separating the
  odd-residue source count from the `p % 4 = 1` even-residue source count.

We split `OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1` into:
1. `H1` (Euler's `-1` square criterion): for an odd prime `p` and even `r`, `p ∣ 1 + q ^ r`
   implies `p % 4 = 1`.
2. `H2`: combined uniform bound on odd-residue sources and (when `p % 4 = 1`) even-residue sources.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2

/-- Euler's quadratic-residue obstruction: an even-exponent shift `1 + q ^ r` has only `1 mod 4` odd prime divisors. -/
def H1 : Prop :=
  ∀ p q r : ℕ, p.Prime → p ≠ 2 → Even r → p ∣ 1 + q ^ r → p % 4 = 1

/-- Combined bound on odd-residue sources and (for `p ≡ 1 [MOD 4]`) even-residue sources. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ p : ℕ, p.Prime → p ≠ 2 →
      (n.primeFactors.filter (fun q => q ≠ p ∧
        Odd (n.factorization q % (p - 1)) ∧
        p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card +
      (if p % 4 = 1 then
        (n.primeFactors.filter (fun q => q ≠ p ∧
          Even (n.factorization q % (p - 1)) ∧
          p ∣ 1 + q ^ (n.factorization q % (p - 1)))).card
       else 0) ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1.H1 := by
  classical
  intro h1 h2
  obtain ⟨K, hK⟩ := h2
  refine ⟨K, fun n hn hcard p hp hodd => ?_⟩
  let S := n.primeFactors.filter (fun q => q ≠ p ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  let Sodd := n.primeFactors.filter (fun q => q ≠ p ∧
    Odd (n.factorization q % (p - 1)) ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  let Seven := n.primeFactors.filter (fun q => q ≠ p ∧
    Even (n.factorization q % (p - 1)) ∧ p ∣ 1 + q ^ (n.factorization q % (p - 1)))
  have hsub : S ⊆ Sodd ∪ Seven := by
    intro q hq
    obtain ⟨hqn, hqp, hdvd⟩ := Finset.mem_filter.mp hq
    rw [Finset.mem_union]
    rcases Nat.even_or_odd (n.factorization q % (p - 1)) with hev | hod
    · exact Or.inr (Finset.mem_filter.mpr ⟨hqn, hqp, hev, hdvd⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hqn, hqp, hod, hdvd⟩)
  have hcard_le : S.card ≤ Sodd.card + Seven.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Sodd Seven)
  have hbound := hK n hn (by convert hcard) p hp hodd
  by_cases hp4 : p % 4 = 1
  · simp only [hp4, ↓reduceIte] at hbound
    exact hcard_le.trans (by convert hbound)
  · have hSeven_empty : Seven = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro q hq
      obtain ⟨_, _, hev, hdvd⟩ := Finset.mem_filter.mp hq
      exact hp4 (h1 p q (n.factorization q % (p - 1)) hp hodd hev hdvd)
    rw [hSeven_empty, Finset.card_empty, add_zero] at hcard_le
    simp only [hp4, ↓reduceIte, add_zero] at hbound
    exact hcard_le.trans (by convert hbound)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H2_R1_H1_R2
