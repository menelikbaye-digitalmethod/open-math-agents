import Mathlib

namespace OMA.S_mo_426574

/-- A downward path of length m lists the m vertices strictly below its top vertex. -/
def DownPath {V : Type} (parent : V → V) (v : V) {m : ℕ} (p : Fin (m + 1) → V) : Prop :=
  p 0 = v ∧ ∀ i : Fin m, parent (p i.succ) = p i.castSucc

/--
A connected upward graph with one possible parent per vertex, finite downward
heights, and branches of every shorter length. Its labels are the downward
height, a set whose parent's value is its powerset, and the set of heights of
its strict ancestors. Working with a total parent is equivalent here: a root
in a connected graph of this kind would bound all downward heights.

https://mathoverflow.net/questions/426574
Formalized by @s66lem.
-/
theorem main :
    ∃ (V : Type) (parent : V → V) (height : V → ℕ) (value : V → ZFSet.{0})
      (separation : V → Set ℕ),
      Function.Injective (fun v => (height v, value v, separation v)) ∧
      (∀ v w, ∃ i j : ℕ, (parent^[i]) v = (parent^[j]) w) ∧
      (∀ v i, 0 < i → (parent^[i]) v ≠ v) ∧
      (∀ v m (p : Fin (m + 1) → V), DownPath parent v p → m ≤ height v) ∧
      (∀ v, ∃ p : Fin (height v + 1) → V, DownPath parent v p) ∧
      (∀ v, ∃ paths : (m : Fin (height v)) → Fin (m.val + 1) → V,
        (∀ m, DownPath parent v (paths m)) ∧
        ∀ m n, m ≠ n → ∀ (i : Fin (m.val + 1)) (j : Fin (n.val + 1)),
          0 < i.val → 0 < j.val → paths m i ≠ paths n j) ∧
      (∀ n, ∃ v, height v = n) ∧
      (∀ v, value (parent v) = (value v).powerset) ∧
      (∀ v n, n ∈ separation v ↔ ∃ i : ℕ, 0 < i ∧ height ((parent^[i]) v) = n) := by sorry

end OMA.S_mo_426574
