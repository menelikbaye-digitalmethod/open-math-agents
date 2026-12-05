import Mathlib

/-! # A decision problem from sheaf set theory?
https://mathoverflow.net/questions/353155

Counterinstance to sufficiency for unrestricted sheaf inputs. Use the discrete
space on ℕ and the free term consisting just of its first generator. A sentence
can have any open p as truth value: e.g. take membership of the empty name in
the name having just the empty name with coefficient p. Its forcing at u means
u ≤ p. Thus even a representation of such instances (a single sentence,
sampled at singleton opens) would have to support the following query. No
restriction to effectively presented truth values was imposed.
-/
namespace OMA.S_mo_353155

abbrev Word := List Bool
abbrev O := @TopologicalSpace.Opens ℕ ⊥

def pointOpen (n : ℕ) : O := ⟨{n}, trivial⟩

/-- Not every possible fixed sentence truth value admits even its own decision
algorithm on the canonical codes for singleton test opens. -/
theorem main : ¬ ∀ p : O, ∃ f : Word → Bool, Computable f ∧
  ∀ n : ℕ, (f (List.replicate n true) = true ↔ pointOpen n ≤ p) := by sorry
end OMA.S_mo_353155
