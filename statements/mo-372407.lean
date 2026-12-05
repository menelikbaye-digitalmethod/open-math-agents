import Mathlib

/-! # Extensions of oligomorphic groups
Source: https://mathoverflow.net/questions/372407
-/
namespace OMA.S_mo_372407
/-- A faithful permutation representation with finitely many orbits on distinct tuples. -/
def Oligomorphic (H : Type*) [Group H] : Prop :=
  ∃ ρ : H →* Equiv.Perm ℕ, Function.Injective ρ ∧
    ∀ n : ℕ, ∃ R : Finset (Fin n ↪ ℕ),
      ∀ x : Fin n ↪ ℕ, ∃ y ∈ R, ∃ h : H, ∀ j, x j = ρ h (y j)
/-- A centralizing splitting suffices if the kernel is finite or oligomorphic. -/
theorem main :
    ∀ (K G Q : Type*) [Group K] [Group G] [Group Q]
      [Countable K] [Countable G] [Countable Q]
      (i : K →* G) (p : G →* Q),
      Function.Injective i → Function.Surjective p → i.range = p.ker →
      Oligomorphic Q → (Finite K ∨ Oligomorphic K) →
      (∃ s : Q →* G, p.comp s = MonoidHom.id Q ∧
        ∀ k q, Commute (i k) (s q)) → Oligomorphic G := by
  sorry
end OMA.S_mo_372407
