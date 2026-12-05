import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1

/-!
# Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H2.R1:
linear vs higher-degree randomness polynomials

The parent asks for a polynomial-time PRG that fools every polynomial-time
test when the randomness polynomial is nonconstant. That family splits into
the linear case `natDegree = 1` (H1) and the higher-degree case
`natDegree ≥ 2` (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    p.natDegree = 1 →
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

def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    2 ≤ p.natDegree →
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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H2 := by
  intro hlin hrest p R hdeg hR
  have : p.natDegree = 1 ∨ 2 ≤ p.natDegree := by omega
  rcases this with h | h
  · exact hlin p R h hR
  · exact hrest p R h hR

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H2_R1
