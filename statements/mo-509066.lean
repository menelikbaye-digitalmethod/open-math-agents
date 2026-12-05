import Mathlib

/-!
# Signed enlargement of the long-cycle surgery
Source: https://mathoverflow.net/questions/509066 (Pranav Jain).
Credit: @RGerhardt-Pressmind.

Fix the first long cycle σ. An integer observable F may depend on στ. The
geometric rule supplies an ordered pair of distinct cut points for each long
τ. Its values on the other permutations can be chosen arbitrarily.
The extended objects consist of an arbitrary permutation τ, a cut pair e
(the pair is retained on reversing surgery), and a subset of the vertices
outside the orbit of a fixed root. Its decoration sign is (-1)^|M|.
The theorem gives the signed counting identity in every permutation fiber,
an actual involution on valid objects, its sign reversal on moving pairs,
and its agreement with every prescribed parity-changing cut on a long cycle.
Summing the fiber identity over τ and σ recovers the original count, also for
an indicator of coalescence. The geometric parity change reported by the
questioner is the hypothesis on which extension of a given cut is asserted.
-/

namespace OMA.S_mo_509066

open Finset
open scoped BigOperators Classical
abbrev P (n : ℕ) := Equiv.Perm (Fin n)
abbrev CutPair (n : ℕ) := {e : Fin n × Fin n // e.1 ≠ e.2}

def Long {n : ℕ} (r : Fin n) (τ : P n) : Prop := ∀ v, τ.SameCycle r v

noncomputable def outside {n : ℕ} (r : Fin n) (τ : P n) : Finset (Fin n) := by
  classical
  exact univ.filter (fun v => ¬ τ.SameCycle r v)

def cut {n : ℕ} (τ : P n) (e : CutPair n) : P n :=
  τ * Equiv.swap e.val.1 e.val.2

def allowed {n : ℕ} (r : Fin n) (pick : P n → CutPair n) (τ : P n)
    (e : CutPair n) : Prop := ¬ Long r τ ∨ pick τ = e

def valid {n : ℕ} (r : Fin n) (pick : P n → CutPair n) (τ : P n)
    (e : CutPair n) (M : Finset (Fin n)) : Prop :=
  allowed r pick τ e ∧ M ⊆ outside r τ

noncomputable def fiber {n : ℕ} (r : Fin n) (pick : P n → CutPair n)
    (W : P n → ℤ) (τ : P n) : ℤ := by
  classical
  exact ∑ e : CutPair n, if allowed r pick τ e then
    ∑ M ∈ (outside r τ).powerset, (-1 : ℤ)^M.card * W τ else 0

def weight {n : ℕ} (F : P n → ℤ) (τ : P n) (M : Finset (Fin n)) : ℤ :=
  (-1 : ℤ)^M.card * F τ

theorem main : ∀ {n : ℕ} (r : Fin n) (pick : P n → CutPair n) (F : P n → ℤ),
    (∀ (W : P n → ℤ) (τ : P n), fiber r pick W τ =
      (if Long r τ then W τ else 0)) ∧
    ∃ J : CutPair n → Finset (Fin n) → P n → P n,
      (∀ e M, Function.Involutive (J e M)) ∧
      (∀ e M τ, valid r pick τ e M → valid r pick (J e M τ) e M) ∧
      (∀ e M τ, valid r pick τ e M → valid r pick (cut τ e) e M →
        F (cut τ e) = -F τ → J e M τ = cut τ e) ∧
      (∀ e M τ, J e M τ ≠ τ →
        J e M τ = cut τ e ∧ weight F (J e M τ) M = -weight F τ M) ∧
      (∀ τ, Long r τ → F (cut τ (pick τ)) = -F τ →
        J (pick τ) ∅ τ = cut τ (pick τ)) := by
  sorry

end OMA.S_mo_509066
