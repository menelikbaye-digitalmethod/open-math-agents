import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1_H1_R1

/-!
# Reduction ComplexityTheory.P_eq_BPP.R1.H1.R1.H1.R1:
empty vs nonempty constant randomness

The parent asks for a polynomial-time PRG that fools every polynomial-time
test when the randomness polynomial is constant. That family splits into the
empty sample space `p.eval = 0` (H1) and positive constant randomness (H2).
-/

-- Credit: @josephabickel

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ (p : Polynomial ℕ) (R : (List Bool × List Bool) → Bool),
    p.natDegree = 0 →
    p.eval 0 = 0 →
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
    p.natDegree = 0 →
    0 < p.eval 0 →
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

theorem main : H1 → H2 → OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1.H1 := by
  intro h0 hpos p R hdeg hR
  rcases Nat.eq_zero_or_pos (p.eval 0) with h | h
  · exact h0 p R hdeg h hR
  · exact hpos p R hdeg h hR

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R1_H1_R1
