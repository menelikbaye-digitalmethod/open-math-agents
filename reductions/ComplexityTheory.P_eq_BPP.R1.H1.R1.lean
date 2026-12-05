import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1

-- Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1 of step ComplexityTheory.P_eq_BPP.R1.H1.
-- The PRG-fooling hypothesis splits by whether the randomness polynomial is constant
-- or growing. Constant randomness is handled by full enumeration of the fixed finite
-- sample space. Growing randomness is the open derandomization core. Each H becomes
-- its own step once this file is accepted. Proving all of them closes the step.

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1

/-- Fooling with constant randomness: when the randomness polynomial takes a fixed
finite sample space, full enumeration gives an exact pseudorandom generator. -/
def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    p.natDegree = 0 →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

/-- Fooling with growing randomness: when the randomness polynomial is nonconstant,
some polynomial-size pseudorandom generator still fools every polynomial-time test. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    0 < p.natDegree →
    ComplexityTheory.IsPolyTime R →
    ∃ (q : Polynomial ℕ) (G : (List Bool × ℕ) → List Bool),
      ComplexityTheory.IsPolyTime G ∧
      ∀ x : List Bool,
        0 < q.eval x.length ∧
        (∀ i < q.eval x.length,
          (G (List.replicate x.length false, i)).length = p.eval x.length) ∧
        |(((Finset.range (q.eval x.length)).filter
            fun i => R (x, G (List.replicate x.length false, i)) = true).card : ℚ) /
            ((q.eval x.length : ℕ) : ℚ) -
         ((Finset.univ.filter
            fun r : Fin (p.eval x.length) → Bool => R (x, List.ofFn r) = true).card : ℚ) /
            (2 : ℚ) ^ (p.eval x.length)| < (1 : ℚ) / 6

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1.H1 := by
  intro h1 h2 p R hR
  by_cases hc : p.natDegree = 0
  · exact h1 p R hc hR
  · exact h2 p R (Nat.pos_of_ne_zero hc) hR

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1
