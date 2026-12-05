import Mathlib

/-!
Source: https://mathoverflow.net/questions/96057. All binary sums, including
the equality of the two sums, are in the stated field of two elements.
For each row assignment, compute the majority choice for each column.
Test this assignment and each of its one-column flips, retaining only those
with the correct parity. The theorem certifies that the best score among
these at most 2^m (n+1) candidates is globally optimal.
-/

namespace OMA.S_mo_96057

def hits {m n : ℕ} (D : Matrix (Fin m) (Fin n) (ZMod 2))
    (r : Fin m → ZMod 2) (j : Fin n) (b : ZMod 2) : ℕ :=
  (Finset.univ.filter fun i => r i + b = D i j).card

def majority {m n : ℕ} (D : Matrix (Fin m) (Fin n) (ZMod 2))
    (r : Fin m → ZMod 2) (j : Fin n) : ZMod 2 :=
  if hits D r j 0 ≤ hits D r j 1 then 1 else 0

def flip {n : ℕ} (c : Fin n → ZMod 2) (j k : Fin n) : ZMod 2 :=
  c k + if k = j then 1 else 0

def score {m n : ℕ} (D : Matrix (Fin m) (Fin n) (ZMod 2))
    (r : Fin m → ZMod 2) (c : Fin n → ZMod 2) : ℕ := ∑ j, hits D r j (c j)

theorem main : ∀ (m n : ℕ) (D : Matrix (Fin m) (Fin n) (ZMod 2)), Odd m → Odd n →
    (∃ s : ZMod 2, (∀ i, ∑ j, D i j = s) ∧ (∀ j, ∑ i, D i j = s)) →
    ∃ (r : Fin m → ZMod 2) (c : Fin n → ZMod 2),
      (∑ i, r i) = ∑ j, c j ∧
      (c = majority D r ∨ ∃ j, c = flip (majority D r) j) ∧
      ∀ (u : Fin m → ZMod 2) (v : Fin n → ZMod 2),
        (∑ i, u i) = ∑ j, v j → score D u v ≤ score D r c := by sorry

end OMA.S_mo_96057
