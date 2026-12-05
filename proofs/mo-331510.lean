import OMAStatements.S_mo_331510

namespace OMA.P_mo_331510

open SimpleGraph

/-- Colour `x`: `A a` is joined to `B (2a)` and `B (2a+1)`. -/
def rx : ℤ ⊕ ℤ → ℤ ⊕ ℤ → Prop
  | .inl a, .inr b => b / 2 = a
  | _, _ => False

/-- Colour `y`: `A a` is joined to `B ((4-a)/2)`. -/
def ry : ℤ ⊕ ℤ → ℤ ⊕ ℤ → Prop
  | .inl a, .inr b => (4 - a) / 2 = b
  | _, _ => False

def X : SimpleGraph (ℤ ⊕ ℤ) := .fromRel rx
def Y : SimpleGraph (ℤ ⊕ ℤ) := .fromRel ry

theorem reachA (a : ℤ) : (X ⊔ Y).Reachable (.inl a) (.inl 0) := by
  have e1 : (X ⊔ Y).Adj (.inl 1) (.inr 1) := by simp [X, Y, rx, ry]
  have e2 : (X ⊔ Y).Adj (.inr 1) (.inl 0) := by simp [X, Y, rx, ry]
  induction h : a.natAbs using Nat.strong_induction_on generalizing a with
  | _ n ih =>
    by_cases ha : a.natAbs ≤ 1
    · have : a = -1 ∨ a = 0 ∨ a = 1 := by omega
      rcases this with rfl | rfl | rfl
      · have e3 : (X ⊔ Y).Adj (.inl (-1)) (.inr 2) := by simp [X, Y, rx, ry]
        have e4 : (X ⊔ Y).Adj (.inr 2) (.inl 1) := by simp [X, Y, rx, ry]
        exact e3.reachable.trans (e4.reachable.trans (e1.reachable.trans e2.reachable))
      · rfl
      · exact e1.reachable.trans e2.reachable
    · have h1 : (X ⊔ Y).Adj (.inl a) (.inr ((4 - a) / 2)) := by simp [X, Y, rx, ry]
      have h2 : (X ⊔ Y).Adj (.inr ((4 - a) / 2)) (.inl ((4 - a) / 2 / 2)) := by
        simp [X, Y, rx, ry]
      exact h1.reachable.trans (h2.reachable.trans (ih _ (by omega) _ rfl))

end OMA.P_mo_331510

open OMA.P_mo_331510 SimpleGraph in
theorem OMA.solution : type_of% @OMA.S_mo_331510.main := by
  refine ⟨ℤ ⊕ ℤ, X ⊔ Y, X, {v | v.isLeft}, 2, 1, 1, 2, le_sup_left, ?_, by norm_num,
    by norm_num, by norm_num, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · rintro (a | a) (b | b) h <;> simp [X, Y, rx, ry] at h ⊢
  · rintro (a | a) h
    · constructor
      · rw [show X.neighborSet (.inl a) = {.inr (2 * a), .inr (2 * a + 1)} by
          ext (c | b) <;> simp [X, rx]; omega, Set.encard_pair (by simp)]
        rfl
      · rw [show ((X ⊔ Y) \ X).neighborSet (.inl a) = {.inr ((4 - a) / 2)} by
          ext (c | b) <;> simp [X, Y, rx, ry]; omega, Set.encard_singleton]
        rfl
    · simp at h
  · rintro (a | a) h
    · simp at h
    · constructor
      · rw [show X.neighborSet (.inr a) = {.inl (a / 2)} by
          ext (c | b) <;> simp [X, rx]; omega, Set.encard_singleton]
        rfl
      · rw [show ((X ⊔ Y) \ X).neighborSet (.inr a) = {.inl (4 - 2 * a), .inl (3 - 2 * a)} by
          ext (c | b) <;> simp [X, Y, rx, ry]; omega, Set.encard_pair (by simp)]
        rfl
  · have hB (b : ℤ) : (X ⊔ Y).Reachable (.inr b) (.inl 0) :=
      (show (X ⊔ Y).Adj (.inr b) (.inl (b / 2)) by simp [X, Y, rx, ry]).reachable.trans
        (reachA _)
    have hv : ∀ v, (X ⊔ Y).Reachable v (.inl 0) := by
      rintro (a | b)
      · exact reachA a
      · exact hB b
    exact (connected_iff _).2 ⟨fun u v => (hv u).trans (hv v).symm, ⟨.inl 0⟩⟩
  · intro h
    have e1 : (X ⊔ Y).Adj (.inl 0) (.inr 2) := by simp [X, Y, rx, ry]
    have e2 : (X ⊔ Y).Adj (.inr 2) (.inl 1) := by simp [X, Y, rx, ry]
    have e3 : (X ⊔ Y).Adj (.inl 1) (.inr 1) := by simp [X, Y, rx, ry]
    have e4 : (X ⊔ Y).Adj (.inr 1) (.inl 0) := by simp [X, Y, rx, ry]
    exact h (Walk.cons e1 (Walk.cons e2 (Walk.cons e3 (Walk.cons e4 Walk.nil))))
      (by simp [Walk.cons_isCycle_iff, Walk.cons_isPath_iff])
