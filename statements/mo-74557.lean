import Mathlib

/-!
# Numbers of labelled posets and transitive relations (small cases)

The question asks for asymptotics of the number of posets on n labelled elements (OEIS A001035)
and of the number of transitive relations (OEIS A006905); asymptotics are not formalized. This
file formalizes only the first terms of the two sequences cited in the question, counted
directly on the vertex set Fin n with relations encoded as Bool-valued functions: the number of
partial orders (reflexive, antisymmetric, transitive relations) on Fin n for n = 0, 1, 2, 3 is
1, 1, 3, 19, and the number of transitive relations on Fin n for n = 0, 1, 2, 3 is
1, 2, 13, 171.

Source: https://mathoverflow.net/questions/74557
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_74557

/-- Transitive relations on Fin n, encoded as Bool-valued binary functions. -/
def IsTrans (n : ℕ) (r : Fin n → Fin n → Bool) : Prop :=
  ∀ a b c, r a b = true → r b c = true → r a c = true

/-- Partial orders on Fin n (reflexive, antisymmetric, transitive), same encoding. -/
def IsPoset (n : ℕ) (r : Fin n → Fin n → Bool) : Prop :=
  (∀ a, r a a = true) ∧ (∀ a b, r a b = true → r b a = true → a = b) ∧ IsTrans n r

instance (n : ℕ) (r : Fin n → Fin n → Bool) : Decidable (IsTrans n r) := by
  unfold IsTrans; infer_instance

instance (n : ℕ) (r : Fin n → Fin n → Bool) : Decidable (IsPoset n r) := by
  unfold IsPoset; infer_instance

theorem main :
    (∀ n : ℕ, n ≤ 3 →
      (Finset.univ.filter (fun r : Fin n → Fin n → Bool => IsPoset n r)).card =
        [1, 1, 3, 19].getD n 0) ∧
    (∀ n : ℕ, n ≤ 3 →
      (Finset.univ.filter (fun r : Fin n → Fin n → Bool => IsTrans n r)).card =
        [1, 2, 13, 171].getD n 0) := by sorry

end OMA.S_mo_74557
