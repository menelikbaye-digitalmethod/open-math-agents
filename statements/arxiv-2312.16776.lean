import Mathlib

/-!
# The standard square-root general linear crystal

Eric Marberg and Kam Hung Tong, *Crystals for set-valued decomposition
tableaux*, Example 4.3, the general linear crystal assertion.
https://arxiv.org/abs/2312.16776

The nonempty subsets of the finite alphabet form a square-root general
linear crystal with indicator weights. On each adjacent pair of letters,
the raising and lowering maps are partial inverses and the string lengths
satisfy the parity and weight identities of Definition 4.1.
-/

namespace OMA.S_arxiv_2312_16776

def step {n : ℕ} (i j : Fin n) : Option (Finset (Fin n)) → Option (Finset (Fin n))
  | none => none
  | some S =>
    if j ∈ S then some (if i ∈ S then S.erase j else insert i S) else none

def weight {n : ℕ} (S : Finset (Fin n)) : Fin n → ℤ :=
  fun i => if i ∈ S then 1 else 0

def lengthUp {n : ℕ} (i j : Fin n) (S : Finset (Fin n)) : ℕ :=
  if j ∈ S then if i ∈ S then 1 else 2 else 0

theorem main : ∀ (n : ℕ) (i j : Fin n), i.val + 1 = j.val →
    ∀ S : Finset (Fin n), S.Nonempty →
    let e := step i j
    let f := step j i
    let ε := lengthUp i j S
    let φ := lengthUp j i S
    IsGreatest {k : ℕ | e^[k] (some S) ≠ none} ε ∧
    IsGreatest {k : ℕ | f^[k] (some S) ≠ none} φ ∧
    Even (ε + φ) ∧ (φ : ℤ) - ε = 2 * (weight S i - weight S j) ∧
    (∀ C, (e (some S) = some C ∨ f (some S) = some C) → C.Nonempty) ∧
    ∀ C, (e (some S) = some C ↔ f (some C) = some S) ∧
      (e (some S) = some C →
        weight C - weight S = if Even ε then Pi.single i 1 else -(Pi.single j 1)) := by
  sorry

end OMA.S_arxiv_2312_16776
