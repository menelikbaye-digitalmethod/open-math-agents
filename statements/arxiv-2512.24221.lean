import Mathlib

/-!
# Node-Kayles on level-regular trees of depth at most two

Nuttanon Songsuwan, *Grundy Values of Node-Kayles on Level-Regular Trees*,
Theorems 2.1 and 2.2. https://arxiv.org/abs/2512.24221

The Grundy recurrences use the Sprague–Grundy sum of the remaining components.
At depth one, a move at the center leaves nothing, while a move at a leaf
leaves isolated vertices. At depth two, the three move classes leave,
respectively, isolated leaves, copies of a star, or one fewer branch together
with isolated siblings of the chosen leaf.
-/

namespace OMA.S_arxiv_2512_24221

def mex (a b c : ℕ) : ℕ :=
  if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 then 0
  else if a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 then 1
  else if a ≠ 2 ∧ b ≠ 2 ∧ c ≠ 2 then 2
  else 3

def nimCopies : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, g => nimCopies n g ^^^ g

def starValue : ℕ → ℕ
  | 0 => 1
  | n + 1 => mex 0 0 (nimCopies n 1)

def treeValue (m : ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => mex (nimCopies ((n + 1) * m) 1) (nimCopies n (starValue m))
      (treeValue m n ^^^ nimCopies (m - 1) 1)

theorem main :
    (∀ n : ℕ, 0 < n → starValue n = if n % 2 = 0 then 2 else 1) ∧
    ∀ n m : ℕ, 0 < n → 0 < m →
      treeValue m n = if m % 2 = 0 then 1 else if n % 2 = 0 then 3 else 2 := by
  sorry

end OMA.S_arxiv_2512_24221
