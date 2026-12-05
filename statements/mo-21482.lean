import Mathlib

open scoped BigOperators

namespace OMA.S_mo_21482

abbrev UpperEntry (n : ℕ) := {e : Fin n × Fin n // e.1 < e.2}

def entryWidth {n : ℕ} (e : UpperEntry n) : ℕ := e.1.2.val - e.1.1.val

def upperCarry {R : Type*} [Ring R] {n : ℕ} (x : UpperEntry n → R)
    (e : UpperEntry n) (y : (e' : UpperEntry n) → entryWidth e' < entryWidth e → R) : R :=
  ∑ k : Fin n, if h₁ : e.1.1 < k then
    if h₂ : k < e.1.2 then
      x ⟨(e.1.1,k),h₁⟩ * y ⟨(k,e.1.2),h₂⟩ (by
        have h₁' : e.1.1.val < k.val := h₁
        have h₂' : k.val < e.1.2.val := h₂
        change e.1.2.val - k.val < e.1.2.val - e.1.1.val
        omega)
    else 0
  else 0

def upperMul {R : Type*} [Ring R] {n : ℕ} (x y : UpperEntry n → R) (e : UpperEntry n) : R :=
  x e + y e + upperCarry x e (fun e' _ => y e')

def rightRelated {R : Type*} [Ring R] (H : Subring R) (n : ℕ)
    (x y : UpperEntry n → R) : Prop :=
  ∃ h : UpperEntry n → H, y = upperMul x (fun e => (h e : R))

theorem main : ∀ (R : Type*) [Ring R] [TopologicalSpace R] [IsTopologicalRing R]
    [LocallyCompactSpace R] (H : Subring R) [CompactSpace (R ⧸ H.toAddSubgroup)],
    ∃ K : Set R, IsCompact K ∧
      (∀ a : R, ∃ h : H, a + (h : R) ∈ K) ∧
      ∀ n : ℕ,
        (∀ x : UpperEntry n → R, ∃ h : UpperEntry n → H,
          ∀ e, upperMul x (fun j => (h j : R)) e ∈ K) ∧
        CompactSpace (Quot (rightRelated H n)) ∧
        CompactSpace (UpperEntry n → R ⧸ H.toAddSubgroup) := by
  sorry

end OMA.S_mo_21482
