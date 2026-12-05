import OMAStatements.S_oeis_a288665

namespace A9

open OMA.S_oeis_a288665

/-- Each block expands to a word: none is 00, some false is 0110, some true is 010. -/
def e : Option Bool → List Bool
  | none => [false, false]
  | some false => [false, true, true, false]
  | some true => [false, true, false]

/-- What one scan pass does to each block. -/
def s : Option Bool → List (Option Bool)
  | none => [some false]
  | some false => [some true, none]
  | some true => [none, none]

theorem h1 : ∀ l : List (Option Bool), scan (l.flatMap e) = (l.flatMap s).flatMap e
  | [] => rfl
  | none :: l | some false :: l | some true :: l => by simp [e, s, scan, h1 l]

theorem h2 : ∀ l : List (Option Bool), ((((l.flatMap s).flatMap s).flatMap s).flatMap e).length
    = ((l.flatMap s).flatMap e).length + 2 * (l.flatMap e).length
  | [] => rfl
  | none :: l | some false :: l | some true :: l => by
    have := h2 l
    simp [e, s] at *
    omega

def b : ℕ → List (Option Bool)
  | 0 => [none]
  | n + 1 => (b n).flatMap s

theorem w (n : ℕ) : word n = (b n).flatMap e := by
  induction n <;> simp_all [word, b, e, h1]

theorem k : ∀ n, (word n).length = a288668 n
  | 0 | 1 | 2 => by decide
  | n + 3 => by
    rw [a288668, ← k n, ← k (n + 1)]
    simp only [w]
    exact h2 _

end A9

theorem OMA.solution : type_of% @OMA.S_oeis_a288665.main := by
  exact A9.k
