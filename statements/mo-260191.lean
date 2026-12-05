import Mathlib
namespace OMA.S_mo_260191

abbrev Rel {v m : Nat} (r : Fin (m + 1) → Fin v → Fin v → Bool)
    (i : Fin (m + 1)) (x y : Fin v) : Prop := r i x y = true

abbrev Inc {v b : Nat} (q : Fin b → Fin v → Bool) (t : Fin b) (x : Fin v) : Prop :=
  q t x = true

def relCount {v m : Nat} (r : Fin (m + 1) → Fin v → Fin v → Bool)
    (i j : Fin (m + 1)) (x z : Fin v) : Nat :=
  (Finset.univ.filter (fun y : Fin v => Rel r i x y ∧ Rel r j y z)).card

def pairCount {v b : Nat} (q : Fin b → Fin v → Bool)
    (x y : Fin v) : Nat :=
  (Finset.univ.filter (fun t : Fin b => Inc q t x ∧ Inc q t y)).card

def IsAssociationScheme {v m : Nat}
    (r : Fin (m + 1) → Fin v → Fin v → Bool) : Prop :=
  (∀ x y : Fin v, Rel r 0 x y ↔ x = y) ∧
  (∀ i : Fin (m + 1), ∃ j : Fin (m + 1), ∀ x y : Fin v,
    Rel r i x y ↔ Rel r j y x) ∧
  (∀ x y : Fin v, ∃! i : Fin (m + 1), Rel r i x y) ∧
  (∀ i : Fin (m + 1), ∃ x y : Fin v, Rel r i x y) ∧
  (∀ i j k : Fin (m + 1), ∀ x z : Fin v, Rel r k x z →
    ∀ x' z' : Fin v, Rel r k x' z' → relCount r i j x z = relCount r i j x' z')

def IsPBIBD {v b m : Nat}
    (r : Fin (m + 1) → Fin v → Fin v → Bool)
    (q : Fin b → Fin v → Bool) (lambda : Fin (m + 1) → Nat) : Prop :=
  (2 ≤ v) ∧
  (∀ t : Fin b, (Finset.univ.filter (fun x : Fin v => Inc q t x)).card = 2) ∧
  (∀ x : Fin v, (Finset.univ.filter (fun t : Fin b => Inc q t x)).card = 2) ∧
  (∀ i : Fin (m + 1), ∀ x y : Fin v, Rel r i x y → pairCount q x y = lambda i) ∧
  (2 < v)

/-- A generalization of PBIBDs: a genuine finite nonsymmetric PBIBD exists.
Thus symmetry is not necessary for the notion to have examples.
Source: https://mathoverflow.net/questions/260191 -/
theorem main :
  ∃ (v b m : Nat)
    (r : Fin (m + 1) → Fin v → Fin v → Bool)
    (q : Fin b → Fin v → Bool) (lambda : Fin (m + 1) → Nat),
    IsAssociationScheme r ∧ IsPBIBD r q lambda ∧
      (∃ i : Fin (m + 1), ∃ x y : Fin v,
        Rel r i x y ∧ ¬ Rel r i y x) := by sorry
end OMA.S_mo_260191
