import Mathlib

/-!
# Explicit description of the boundary of (p+1,q+1)-biregular trees

Source: https://mathoverflow.net/questions/489732
Credit: @marcusbuffett

Root a biregular tree at a vertex of degree p+1. A boundary point is
represented by its unique ray from the root. Once the children of each
vertex are labelled, the boundary is the space of digit sequences with
p+1 choices first, then q, then p, then q, and so on. The criterion is
independent of any coprimality assumption on p and q.
-/

namespace OMA.S_mo_489732

def digitCount (p q : ℕ) : ℕ → ℕ
  | 0 => p + 1
  | n + 1 => if n % 2 = 0 then q else p

/-- The levels of a rooted tree, with an edge from each child to its parent. -/
structure RootedLevels (p q : ℕ) where
  Level : ℕ → Type
  root : Level 0
  parent : (n : ℕ) → Level (n + 1) → Level n
  child : (n : ℕ) → (v : Level n) →
    Fin (digitCount p q n) ≃ {w : Level (n + 1) // parent n w = v}

/-- Rooted geodesic rays, represented by the vertex at every level. -/
def Ray {p q : ℕ} (T : RootedLevels p q) :=
  {a : (n : ℕ) → T.Level n // a 0 = T.root ∧ ∀ n, T.parent n (a (n + 1)) = a n}

theorem main :
  ∀ (p q : ℕ) (T : RootedLevels p q),
    ∃ e : Ray T ≃ ((n : ℕ) → Fin (digitCount p q n)),
      ∀ (a : Ray T) n, (T.child n (a.1 n) (e a n)).1 = a.1 (n + 1) := by
  sorry

end OMA.S_mo_489732
