import Mathlib

namespace OMA.S_oeis_a398446

def avoids1324 {n : ℕ} (w : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ w i < w k ∧ w k < w j ∧ w j < w l

/-- M entries precede the maximum; d entries follow it. -/
noncomputable def diagonal (M d : ℕ) : ℕ :=
  Nat.card {w : Equiv.Perm (Fin (M+d+1)) // avoids1324 w ∧
    w ⟨M, by omega⟩ = Fin.last (M+d)}

noncomputable def avoiderCount (d : ℕ) : ℕ :=
  Nat.card {w : Equiv.Perm (Fin d) // avoids1324 w}

def Statement : Prop := ∀ d : ℕ, 1 ≤ d → ∃ p q : Polynomial ℚ,
  (∀ M : ℕ, (diagonal M d : ℚ) = p.eval (M:ℚ)*Nat.centralBinom M + q.eval (M:ℚ)*4^M) ∧
  p.natDegree = d-1 ∧ p.leadingCoeff = 1/(d.factorial:ℚ) ∧
  (d=1 → q=0) ∧
  (2 ≤ d → q.natDegree=d-2 ∧ q.leadingCoeff=(d.choose 2:ℚ)/(d.factorial:ℚ) ∧
    p.eval 0-q.eval 0=1 ∧ p.eval 0+q.eval 0=(avoiderCount d:ℚ))

theorem main : Statement := by sorry

end OMA.S_oeis_a398446
