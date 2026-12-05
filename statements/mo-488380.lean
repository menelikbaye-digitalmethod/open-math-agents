import Mathlib

/-!
# Enumeration of antistandard Young tableaux in English notation

Source: https://mathoverflow.net/questions/488380
Credit: @romechenko

Each state records how many cells in each row have already received the
smallest labels. An upper prefix can extend through a column only if
all lower rows containing that column have filled it. The recurrence
counts paths of valid prefix states. Rectangles also have a hook product
by reversing the order of the rows.
-/

namespace OMA.S_mo_488380

open scoped BigOperators

abbrev Cell {r : ℕ} (width : Fin r → ℕ) := Σ i : Fin r, Fin (width i)

def IsAntistandard {r : ℕ} {width : Fin r → ℕ}
    (T : Cell width ≃ Fin (∑ i, width i)) : Prop :=
  (∀ a b : Cell width, a.1 = b.1 → a.2.val < b.2.val → T a < T b) ∧
  (∀ a b : Cell width, a.1 < b.1 → a.2.val = b.2.val → T b < T a)

noncomputable def tableauCount {r : ℕ} (width : Fin r → ℕ) : ℕ :=
  Nat.card {T : Cell width ≃ Fin (∑ i, width i) // IsAntistandard T}

def ValidPrefix {r : ℕ} (width pref : Fin r → ℕ) : Prop :=
  (∀ i, pref i ≤ width i) ∧
  ∀ i j, i < j → min (pref i) (width j) ≤ pref j

noncomputable def prefixWays {r : ℕ} (width : Fin r → ℕ) :
    ℕ → (Fin r → ℕ) → ℕ
  | 0, pref => by
      classical
      exact if pref = 0 then 1 else 0
  | k + 1, pref => by
      classical
      exact if ValidPrefix width pref then
        ∑ i : Fin r, if 0 < pref i then
          prefixWays width k (Function.update pref i (pref i - 1))
        else 0
      else 0

theorem main :
    (∀ (r : ℕ) (width : Fin r → ℕ), Antitone width →
      tableauCount width = prefixWays width (∑ i, width i) width) ∧
    (∀ r c : ℕ,
      tableauCount (fun _ : Fin r => c) *
        (∏ i : Fin r, ∏ j : Fin c, (r + c - (i.val + j.val + 1))) =
          (r * c).factorial) := by
  sorry

end OMA.S_mo_488380
