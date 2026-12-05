import Mathlib

/-!
# Idealness of $k$-wise intersecting families

Source: https://arxiv.org/abs/1912.00614 (Ahmad Abdi, Gérard Cornuéjols, Tony Huynh, and
Dabeen Lee, Math. Program. 192 (2022), 29–50).
Credit: @pmcao

Setting of the source. Let `C` be a clutter (an antichain of subsets, so no member contains
another distinct member) over a finite ground set `Fin m`.
* `C` is `$k$-wise intersecting` if `C` is nonempty, every `k` (not necessarily distinct)
  members of `C` share a common element, and no single element of `Fin m` belongs to all
  members of `C`.
* `C` is `ideal` if its set-covering polyhedron
    `Q(C) = {x ∈ ℝ^m | (∀ e, 0 ≤ x_e) ∧ (∀ S ∈ C, 1 ≤ ∑_{e ∈ S} x_e)}`
  is integral, meaning every extreme point of `Q(C)` has integer coordinates.

Conjecture (Abdi, Cornuéjols, Huynh, and Lee, Conjecture 1.4 / Abstract):
  For some integer `k ≥ 4`, every `k`-wise intersecting clutter is non-ideal.
-/

namespace OMA.S_arxiv_1912_00614

/-- A clutter on `Fin m` is a family of subsets none of which is contained in another. -/
def IsClutter {m : ℕ} (C : Finset (Finset (Fin m))) : Prop :=
  IsAntichain (· ⊆ ·) (C : Set (Finset (Fin m)))

/-- A clutter `C` on `Fin m` is `k`-wise intersecting if it is nonempty, every `k` members
(with repetition allowed, i.e., every subcollection of size at most `k`) have a common element,
and no element of `Fin m` belongs to every member of `C`. -/
def IsKWiseIntersecting {m : ℕ} (k : ℕ) (C : Finset (Finset (Fin m))) : Prop :=
  C.Nonempty ∧
    (∀ F : Fin k → Finset (Fin m), (∀ i, F i ∈ C) → ∃ e : Fin m, ∀ i, e ∈ F i) ∧
    ¬ ∃ e : Fin m, ∀ S ∈ C, e ∈ S

/-- The set-covering polyhedron `Q(C) = {x ≥ 0 : ∑_{e ∈ S} x_e ≥ 1 ∀ S ∈ C}`. -/
def coveringPolyhedron {m : ℕ} (C : Finset (Finset (Fin m))) : Set (Fin m → ℝ) :=
  {x | (∀ e, 0 ≤ x e) ∧ ∀ S ∈ C, (1 : ℝ) ≤ ∑ e ∈ S, x e}

/-- A clutter is ideal if every extreme point of its covering polyhedron is integral. -/
def IsIdealClutter {m : ℕ} (C : Finset (Finset (Fin m))) : Prop :=
  IsClutter C ∧
    ∀ x ∈ (coveringPolyhedron C).extremePoints ℝ, ∀ e : Fin m, ∃ z : ℤ, x e = z

theorem main :
    ∃ k : ℕ, 4 ≤ k ∧
      ∀ (m : ℕ) (C : Finset (Finset (Fin m))),
        IsClutter C → IsKWiseIntersecting k C → ¬ IsIdealClutter C := by
  sorry

end OMA.S_arxiv_1912_00614
