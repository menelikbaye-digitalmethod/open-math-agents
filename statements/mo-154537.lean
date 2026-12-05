import Mathlib

/-! # Upper bound for the product of Schubert cycles
https://mathoverflow.net/questions/154537

We use the Littlewood–Richardson rule as a combinatorial model of Schubert product support. A tableau is encoded by placing its numbered copies of each letter bijectively on the skew boxes. The ballot condition pairs every copy of a successor letter with a distinct earlier copy of its predecessor in the row reading word. This is equivalent to the prefix count inequalities (one may number copies in reading order). The finite Grassmannian keeps precisely final shapes of width at most `N-r`.
-/
namespace OMA.S_mo_154537

abbrev Shape (r : ℕ) := {p : Fin r → ℕ // Antitone p}
def Boxes {r : ℕ} (a d : Shape r) := {p : Fin r × ℕ // a.val p.1 ≤ p.2 ∧ p.2 < d.val p.1}
abbrev Copies {r : ℕ} (b : Shape r) := (i : Fin r) × Fin (b.val i)

def LR {r : ℕ} (a b d : Shape r) : Prop :=
  (∀ i, a.val i ≤ d.val i) ∧ ∃ e : Copies b ≃ Boxes a d,
    (∀ x y, (e x).val.1 = (e y).val.1 → (e x).val.2 < (e y).val.2 → x.1 ≤ y.1) ∧
    (∀ x y, (e x).val.1 < (e y).val.1 → (e x).val.2 = (e y).val.2 → x.1 < y.1) ∧
    (∀ (i j : Fin r) (h : i.val + 1 = j.val) (k : Fin (b.val j)),
      let t : Fin (b.val i) := ⟨k.val, lt_of_lt_of_le k.isLt (b.property (by omega : i ≤ j))⟩
      let u := (e ⟨i,t⟩).val
      let v := (e ⟨j,k⟩).val
      u.1 < v.1 ∨ (u.1 = v.1 ∧ v.2 < u.2))

def Support {r : ℕ} (a : Shape r) : List (Shape r) → Shape r → Prop
  | [], d => d = a
  | b :: bs, d => ∃ t, LR a b t ∧ Support t bs d

/-- A product with any finite number of factors survives in ambient dimension rank plus the sum of their first parts. In particular this bounds the least such dimension for two factors. -/
theorem main : ∀ (r : ℕ) (hr : 0 < r) (a : Shape r) (bs : List (Shape r)),
    ∃ d : Shape r, Support a bs d ∧
      r + d.val ⟨0,hr⟩ ≤ r + a.val ⟨0,hr⟩ + (bs.map (fun p => p.val ⟨0,hr⟩)).sum := by sorry
end OMA.S_mo_154537
