import Mathlib

namespace OMA.S_arxiv_2109_09928

/-- The number of strict ascents among the entries before position `i`. -/
noncomputable def prefixAscents {n : ℕ} (w : Fin n → Fin (n + 1)) (i : Fin n) : ℕ :=
  {j : ℕ | ∃ h : j + 1 < i.val,
    w ⟨j, by omega⟩ < w ⟨j + 1, by omega⟩}.ncard

def IsAscentSequence {n : ℕ} (w : Fin n → Fin (n + 1)) : Prop :=
  ∀ i : Fin n,
    if i.val = 0 then (w i).val = 0 else (w i).val ≤ 1 + prefixAscents w i

def Avoids201 {n : ℕ} (w : Fin n → Fin (n + 1)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (w j < w k ∧ w k < w i)

noncomputable def countAvoiders (n : ℕ) : ℤ :=
  ({w : Fin n → Fin (n + 1) | IsAscentSequence w ∧ Avoids201 w}.ncard : ℤ)

/-- Equations (22)–(23) of Guttmann and Kotěsovec give the predicted
recurrence and initial values of the 201-avoiding ascent sequence counts.
Source: https://arxiv.org/html/2109.09928 -/
theorem main :
    countAvoiders 0 = 1 ∧ countAvoiders 1 = 1 ∧ countAvoiders 2 = 2 ∧
    countAvoiders 3 = 5 ∧ countAvoiders 4 = 15 ∧
    ∀ n : ℕ, let t : ℤ := n
      (2*t^2 + t) * countAvoiders n +
      (6*t^2 + 45*t + 60) * countAvoiders (n + 1) -
      (34*t^2 + 263*t + 480) * countAvoiders (n + 2) +
      (44*t^2 + 421*t + 984) * countAvoiders (n + 3) -
      (20*t^2 + 235*t + 684) * countAvoiders (n + 4) +
      (2*t^2 + 31*t + 120) * countAvoiders (n + 5) = 0 := by
  sorry

end OMA.S_arxiv_2109_09928
