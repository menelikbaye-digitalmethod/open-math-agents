import OMAStatements.S_oeis_a288694

-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288694

theorem P : ∀ a b, step (a ++ false :: true :: b) = step (a ++ [false]) ++ step (true :: b)
  | [], _ => rfl
  | [x], _ => by cases x <;> rfl
  | x :: y :: r, b => by cases x <;> cases y <;> simp [step, P r] <;> simpa [step] using P (true :: r) b

theorem T : ∀ k, ∃ a b c, w (k+1) = false :: true :: a ++ [false] ∧
    step (w (k+1)) = false :: true :: b ++ [false] ∧ w (k+3) = false :: true :: c ++ [false] ∧
    w (k+4) = w (k+3) ++ true :: a ++ [false]
  | 0 => ⟨[true], [true, false], [true, false, false], rfl, rfl, rfl, rfl⟩
  | k+1 => by
    obtain ⟨a, b, c, h, i, j, l⟩ := T k
    have g : step (w (k+3)) = w (k+4) := rfl
    have p := P (false :: true :: c) (a ++ [false])
    refine ⟨b, c, c ++ false :: true :: a, i, j, by simp [*], ?_⟩
    show step (w (k+4)) = _
    simp_all [step]

theorem M : ∀ n, ((w n).length : ℤ) = A288429 n
  | 0 | 1 | 2 | 3 | 4 => rfl
  | k+5 => by
    obtain ⟨a, -, -, h, -, -, i⟩ := T k
    obtain ⟨b, -, -, j, -, -, l⟩ := T (k+1)
    rw [A288429, ← M (k+4), ← M (k+3), ← M (k+2), ← M (k+1)]
    simp [Nat.add_assoc, *]
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288694.main := M
