import Mathlib

/-!
# Continuous motion of a planar double maze

Source: https://mathoverflow.net/questions/485163 (Robert Wegner, CC BY-SA)
Credit: @pq321

We use the planar track model in Jeffery Mensah's comments. Each plate has
a pin off its own groove. A pose (u,x) acts on z by x + u*(z-p), where p
is the moving pin and u has norm one. The fixed pin is q. The theorem gives
a contact-space criterion for arbitrary grooves, and a finite intersection
graph test for grooves assembled from finitely many inverse-radius branches.
-/

namespace OMA.S_mo_485163
open Set

abbrev Pair := ℂ × ℂ

noncomputable def contacts (p q : ℂ) (s : Pair) : Pair :=
  (s.2, p + (q - s.2) / s.1)

noncomputable def pose (p q : ℂ) (c : Pair) : Pair :=
  ((q - c.1) / (c.2 - p), c.1)

def legal (p q : ℂ) (A B : Set ℂ) : Set Pair :=
  {s | ‖s.1‖ = 1 ∧ (contacts p q s).1 ∈ A ∧ (contacts p q s).2 ∈ B}

def matching (p q : ℂ) (A B : Set ℂ) : Set Pair :=
  {c | c.1 ∈ A ∧ c.2 ∈ B ∧ ‖q - c.1‖ = ‖c.2 - p‖}

/-- A piece of track described by a continuous position at each radius. -/
structure Branch (pin : ℂ) where
  lo : ℝ
  hi : ℝ
  positive : 0 < lo
  loc : ℝ → ℂ
  cont : ContinuousOn loc (Icc lo hi)
  radial : ∀ r ∈ Icc lo hi, ‖loc r - pin‖ = r

def groove {ι : Type*} {p : ℂ} (F : ι → Branch p) : Set ℂ :=
  ⋃ i, (F i).loc '' Icc (F i).lo (F i).hi

def cell {ι κ : Type*} {p q : ℂ} (F : ι → Branch q) (G : κ → Branch p)
    (k : ι × κ) : Set Pair :=
  (fun r ↦ ((F k.1).loc r, (G k.2).loc r)) ''
    (Icc (F k.1).lo (F k.1).hi ∩ Icc (G k.2).lo (G k.2).hi)

theorem main :
    (∀ (p q : ℂ) (A B : Set ℂ) (a b : Pair), p ∉ B → q ∉ A →
      a ∈ matching p q A B → b ∈ matching p q A B →
      (JoinedIn (legal p q A B) (pose p q a) (pose p q b) ↔
       JoinedIn (matching p q A B) a b)) ∧
    (∀ (n m : ℕ) (p q : ℂ) (F : Fin n → Branch q) (G : Fin m → Branch p)
       (a b : Pair) (i j : Fin n × Fin m), a ∈ cell F G i → b ∈ cell F G j →
      (JoinedIn (legal p q (groove F) (groove G)) (pose p q a) (pose p q b) ↔
       Relation.ReflTransGen (fun h k ↦ (cell F G h ∩ cell F G k).Nonempty) i j)) := by
  sorry

end OMA.S_mo_485163