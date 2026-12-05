import Mathlib

/-!
# Generating all graphs of order four with Collatz iterates

Source: Bernardo Recamán Santos, https://mathoverflow.net/questions/353163.

The four vertex labels are retained under iteration, as the author clarifies
in the comments. The starting values are distinct and positive.
-/

namespace OMA.S_mo_353163

/-- One Collatz step, including the full odd step. -/
def collatzStep (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The common-divisor graph at iteration `t`. -/
def orbitGraph (a : Fin 4 → ℕ) (t : Fin 11) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ 1 < Nat.gcd ((collatzStep^[t.val]) (a i)) ((collatzStep^[t.val]) (a j))
  symm := ⟨fun _ _ h => ⟨Ne.symm h.1, by rw [Nat.gcd_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem main :
    ∃ a : Fin 4 → ℕ,
      Function.Injective a ∧ (∀ i, 0 < a i) ∧
      (∀ i j : Fin 11, i ≠ j → ¬ Nonempty (orbitGraph a i ≃g orbitGraph a j)) ∧
      (∀ G : SimpleGraph (Fin 4), ∃ i : Fin 11, Nonempty (orbitGraph a i ≃g G)) := by
  sorry

end OMA.S_mo_353163
