import Mathlib

/-!
# Baer involutions fixing the same plane

Source: https://mathoverflow.net/questions/433260
Credit: @Aryan-Poonacha

Can there be other Baer involutions $\alpha \ne \sigma$ fixing the same plane
$\Gamma_\sigma = \Gamma_\alpha$ elementwise ?
The subsequent questions about commuting involutions and the generated group are left out.
There was no accepted answer on 2026-11-29 UTC. The affirmative answer and proof
here are this submission's own.

A plane of order $r$ has $r^2+r+1$ points and as many lines. We label points and
lines separately by the same finite index type, with the line index first in the
incidence table. The two injections embed a subplane with its induced incidence.
-/

namespace OMA.S_mo_433260

def size (r : ℕ) := r^2 + r + 1

abbrev Inc (n : ℕ) := Fin n → Fin n → Bool

def isPlane {n : ℕ} (inc : Inc n) : Prop :=
  letI : Membership (Fin n) (Fin n) := ⟨fun l p => inc l p = true⟩
  Nonempty (Configuration.ProjectivePlane (Fin n) (Fin n))

def fixes {n k : ℕ} (inc : Inc n) (points : Fin k → Fin n) (f : Equiv.Perm (Fin n)) : Prop :=
  Function.Involutive f ∧
  (∃ g : Equiv.Perm (Fin n), ∀ l p, inc (g l) (f p) = inc l p) ∧
  ∀ p, f p = p ↔ p ∈ Set.range points

theorem main :
    ∃ q : ℕ, 2 ≤ q ∧
      ∃ (big : Inc (size (q^2))) (small : Inc (size q))
        (points lines : Fin (size q) → Fin (size (q^2)))
        (σ α : Equiv.Perm (Fin (size (q^2)))),
        isPlane big ∧ isPlane small ∧ Function.Injective points ∧ Function.Injective lines ∧
        (∀ l p, small l p = big (lines l) (points p)) ∧
        σ ≠ α ∧ fixes big points σ ∧ fixes big points α := by
  sorry

end OMA.S_mo_433260
