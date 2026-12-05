import OMAStatements.S_oeis_a292389

open OMA.S_oeis_a292389

namespace OMA.R_oeis_a292389_R1

/-- A greedy sequence exists, and failure to return to 2 infinitely often
forces a recurring odd prime whose XOR move to 2 has already been used. -/
def H1 : Prop :=
  ∃ a : ℕ → ℕ, FollowsRule a ∧
    (¬ Set.Infinite {n : ℕ | partialXor a (n+1) = 2} →
      ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (∃ i, a i = Nat.xor p 2) ∧
        Set.Infinite {n : ℕ | partialXor a (n+1) = p})

/-- If returns to 2 stop, each odd prime with a used return move
occurs only finitely often. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a →
    ¬ Set.Infinite {n : ℕ | partialXor a (n+1) = 2} →
      ∀ p : ℕ, p.Prime → p ≠ 2 → (∃ i, a i = Nat.xor p 2) →
        {n : ℕ | partialXor a (n+1) = p}.Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292389.main := by
  rintro ⟨a, ha, hforced⟩ hfinite
  refine ⟨a, ha, ?_⟩
  by_contra h
  obtain ⟨p, hp, hp2, hused, hmany⟩ := hforced h
  exact hmany (hfinite a ha h p hp hp2 hused)

end OMA.R_oeis_a292389_R1
