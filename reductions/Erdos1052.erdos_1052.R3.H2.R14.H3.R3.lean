import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14

-- Credit: @bennybuoy
namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3

-- The half-order divides the exponent with odd quotient. Half-order one
-- would force the odd prime P to divide r + 1, impossible for r ≤ P.
def H1 : Prop :=
  ∀ P r e : ℕ, P.Prime → r.Prime → r ≠ 2 → r ≤ P → 2 ≤ e →
    P ∣ 1 + r ^ e → ∃ d k : ℕ, 2 ≤ d ∧
      orderOf (r : ZMod P) = 2 * d ∧ e = d * (2 * k + 1)

-- The open estimate concerns the number of components in the presence
-- of an exact prime power whose exponent realizes this half-order.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n P r d k : ℕ, Erdos1052.IsUnitaryPerfect n →
    P ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ P) →
    r ∈ n.primeFactors → r ≠ 2 → 2 ≤ d →
    orderOf (r : ZMod P) = 2 * d → n.factorization r = d * (2 * k + 1) →
    n.primeFactors.card ≤ B

-- Bounded-component finiteness of Subbarao and Warren.
def H3 : Prop :=
  ∀ B : ℕ, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card ≤ B}.Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14.H3 := by
  classical
  intro hord hcount hfinite
  obtain ⟨B, hB⟩ := hcount
  let S := (hfinite B).toFinset
  refine ⟨S.sup (padicValNat 2), ?_⟩
  intro n P r hn hP hmax hr hr2 he hdvd
  obtain ⟨d, k, hd, ho, heq⟩ := hord P r _ (Nat.prime_of_mem_primeFactors hP)
    (Nat.prime_of_mem_primeFactors hr) hr2 (hmax r hr) he hdvd
  apply Finset.le_sup (f := padicValNat 2)
  exact (hfinite B).mem_toFinset.mpr ⟨hn, hB n P r d k hn hP hmax hr hr2 hd ho heq⟩

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H3_R3
