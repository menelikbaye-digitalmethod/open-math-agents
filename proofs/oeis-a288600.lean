import OMAStatements.S_oeis_a288600
import Mathlib

-- Credit: ＠zanperko (Žan Perko), shorter proof

open OMA.S_oeis_a288600

def r (s : List ℕ) := s.flatMap fun | 0 => [true] | 1 => [true, false] | _ => [true, false, false]

def g (s : List ℕ) := s.flatMap fun | 0 => [0] | 1 => [2, 0] | _ => [2, 1]

def S : ℕ → List ℕ | 0 => [1, 0] | n+1 => g (S n)

theorem h (s) : rewrite (r s) = r (g s) ∧ rewrite (false :: r s) = false :: r (g s) := by
  induction s with
  | nil => decide
  | cons x s ih => rcases s with _ | ⟨_ | _ | _, s⟩ <;> rcases x with _ | _ | _ <;> simp_all [r, g, rewrite]

theorem l (s) : (r (g (g (g s)))).length + (r s).length = 2 * (r (g (g s))).length := by
  induction s with
  | nil => rfl
  | cons x s ih => rcases x with _ | _ | _ <;> simp [r, g] at * <;> omega

theorem e : ∀ n, word (n+1) = false :: r (S n)
  | 0 => rfl
  | n+1 => (congrArg rewrite (e n)).trans (h _).2

theorem R : ∀ n, ((word n).length : ℤ) = reference n
  | 0 | 1 | 2 | 3 => by decide
  | n+4 => by
    rw [reference, ← R (n+3), ← R (n+1)]
    have := l (S n)
    simp only [e, S, List.length_cons] at *
    omega

theorem OMA.solution : type_of% @OMA.S_oeis_a288600.main := R
