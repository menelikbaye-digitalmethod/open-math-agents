import Mathlib

namespace OMA.S_oeis_a398793

def odd (x : ℤ) : ℕ := if x % 2 = 0 then 0 else 1

def step (c x : ℤ) : ℤ := if x % 2 = 0 then x / 2 else (3*x+c) / 2

def trace (c : ℤ) : ℕ → ℤ → ℤ × ℕ
  | 0, x => (x, 0)
  | n+1, x =>
    let t := trace c n (step c x)
    (t.1, t.2 + odd x)

def merged (c : ℤ) (n : ℕ) (r : ℤ) : Prop :=
  trace c n r = trace c n (r+1)

noncomputable def newClasses (c : ℤ) (n : ℕ) : ℕ := by
  classical
  exact (Finset.univ.filter fun r : Fin (2^(n+1)) =>
    merged c (n+1) r.val ∧ ¬ merged c n ((r.val % 2^n : ℕ) : ℤ)).card

/-- Changing the odd step from (3x+1)/2 to (3x-1)/2 preserves the
number of residue classes which are new at each level. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → newClasses 1 n = newClasses (-1) n := by
  sorry

end OMA.S_oeis_a398793
