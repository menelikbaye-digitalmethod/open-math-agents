import Mathlib

/-!
# Uniform bounds for solutions of polynomial congruences on units

Source: https://mathoverflow.net/questions/293816
Credit: @marcusbuffett

Multiplying each equation by the corresponding unit gives the form used
below. There is no uniform bound in general, even at prime two for the
two crossed coordinate polynomials and right-hand constants one.
An upper bound of one holds for triangular systems in which every
coefficient polynomial evaluates to a unit on the unit tuples.
-/

namespace OMA.S_mo_293816

open MvPolynomial

def solutions {n : ℕ} (p k : ℕ) [Fact p.Prime] (G : Fin n → MvPolynomial (Fin n) ℤ)
    (u : Fin n → ℤ_[p]) : Set (Fin n → (ZMod (p ^ k))ˣ) :=
  {x | ∀ j, eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(x i)) (G j) * ↑(x j) =
    PadicInt.toZModPow k (u j)}

noncomputable def crossed : Fin 2 → MvPolynomial (Fin 2) ℤ :=
  ![X 1, X 0]

theorem main :
    (∀ C : ℕ, letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      ∃ k : ℕ, 0 < k ∧ C < (solutions 2 k crossed (fun _ => 1)).ncard) ∧
    (∀ (n p k : ℕ) [Fact p.Prime] (G : Fin n → MvPolynomial (Fin n) ℤ)
      (u : Fin n → ℤ_[p]),
      (∀ i j, i ∈ (G j).vars → i < j) →
      (∀ (x : Fin n → (ZMod (p ^ k))ˣ) j,
        IsUnit (eval₂ (Int.castRingHom (ZMod (p ^ k))) (fun i => ↑(x i)) (G j))) →
      (solutions p k G u).ncard ≤ 1) := by sorry

end OMA.S_mo_293816
