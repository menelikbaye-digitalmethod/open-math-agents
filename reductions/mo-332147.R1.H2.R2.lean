import OMAReductions.R_mo_332147_R1

-- Credit: @witeg4
namespace OMA.R_mo_332147_R1_H2_R2

/-- The quadratic-reciprocity and square-offset witness tests. -/
def H1 : Prop := ∀ n p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) →
  (((p%8=5 ∨ p%8=7) ∧ ∃ s : ℕ, 0<s ∧ 2*n=p+s^2) ∨ ∃ u, Odd u ∧ (∃ s : ℕ, 0<s ∧ (n=u*s^2 ∨ n=2*u*s^2)) ∧ p%8=7 ∧ u ∣ p+1) →
  jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2*(n : ℤ)) p = 1

/-- A prime in the class -1 modulo 8u, for each of the 508 odd squarefree u. -/
def H2 : Prop := ∀ u : ℕ, Odd u → Squarefree u → u ≤ 1249 →
  ∀ n : ℕ, 1000000 ≤ n → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ p%8=7 ∧ u ∣ p+1

/-- Inputs outside the covered large square classes with no square-offset witness. -/
def H3 : Prop := ∀ n : ℕ, (n<1000000 ∨ ¬(∃ u : ℕ, Odd u ∧ Squarefree u ∧ u ≤ 1249 ∧ (∃ s : ℕ, 0<s ∧ (n=u*s^2 ∨ n=2*u*s^2)))) → (¬∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ ((p%8=5 ∨ p%8=7) ∧ ∃ s : ℕ, 0<s ∧ 2*n=p+s^2)) → ((6<n → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (-(n : ℤ)) p = -1) ∧ (5<n → ¬IsSquare (2*n) → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (2*(n : ℤ)) p = 1))

theorem main : H1 → H2 → H3 → OMA.R_mo_332147_R1.H2 := by
  intro signs progression residual
  have every (n : ℕ) : ((6<n → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (-(n : ℤ)) p = -1) ∧ (5<n → ¬IsSquare (2*n) → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (2*(n : ℤ)) p = 1)) := by
    have finish (p : ℕ) (hp : (p.Prime ∧ n<p ∧ p<2*n))
        (hs : jacobiSym (-(n : ℤ)) p = -1 ∧ jacobiSym (2*(n : ℤ)) p = 1) : ((6<n → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (-(n : ℤ)) p = -1) ∧ (5<n → ¬IsSquare (2*n) → ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ jacobiSym (2*(n : ℤ)) p = 1)) :=
      ⟨fun _ => ⟨p,hp,hs.1⟩,fun _ _ => ⟨p,hp,hs.2⟩⟩
    by_cases hoff : ∃ p : ℕ, (p.Prime ∧ n<p ∧ p<2*n) ∧ ((p%8=5 ∨ p%8=7) ∧ ∃ s : ℕ, 0<s ∧ 2*n=p+s^2)
    · obtain ⟨p,hp,hs⟩ := hoff
      exact finish p hp (signs n p hp (Or.inl hs))
    by_cases h : n<1000000 ∨ ¬(∃ u : ℕ, Odd u ∧ Squarefree u ∧ u ≤ 1249 ∧ (∃ s : ℕ, 0<s ∧ (n=u*s^2 ∨ n=2*u*s^2)))
    · exact residual n h hoff
    push_neg at h
    obtain ⟨u,hu,hfree,hub,hs⟩ := h.2
    obtain ⟨p,hp,h8,hd⟩ := progression u hu hfree hub n h.1
    exact finish p hp (signs n p hp (Or.inr ⟨u,hu,hs,h8,hd⟩))
  constructor
  · intro n hn
    obtain ⟨p,⟨hpp,hlo,hhi⟩,hs⟩ := (every n).1 hn
    exact ⟨p,hpp,hlo,hhi,hs⟩
  · intro n hn ns
    obtain ⟨p,⟨hpp,hlo,hhi⟩,hs⟩ := (every n).2 hn ns
    exact ⟨p,hpp,hlo,hhi,hs⟩

end OMA.R_mo_332147_R1_H2_R2
