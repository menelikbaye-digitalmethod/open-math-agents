import OMAStatements.S_mo_334514
import Mathlib

private theorem cancelInGroup {A : Type} [Group A] {a b c : A} (h : a * b = a * c) : b = c := mul_left_cancel h

private theorem impossible (p : ℕ) [Fact p.Prime] (G : Group (PadicInt p))
    (h : ∀ x y : PadicInt p, @Mul.mul _ G.toMul x y = x + y + x * y) : False := by
  have eqn : @Mul.mul _ G.toMul (-1 : PadicInt p) 0 = @Mul.mul _ G.toMul (-1 : PadicInt p) 1 := by
    rw [h, h]; ring
  exact zero_ne_one (@cancelInGroup _ G _ _ _ eqn)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334514.main) := by
  intro h
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨G, hg⟩ := h 2
  exact impossible 2 G hg
