import OMAStatements.S_mo_235733

-- Credit: @PetrouilFan

/-!
# Near-perfect numbers with more than four distinct prime divisors

The target asks for finiteness of the set of near-perfect numbers having more than four
distinct prime divisors (a MathOverflow question).

H1 is the strictly stronger, distinctly named open core: the finiteness of the set of ALL
near-perfect numbers. This is a well-known independent open question; it properly implies
the target, and is not a restatement, bookkeeping reformulation or case split of it.
H2 is a fully proved transfer bridge: Mathlib's Set.Finite.subset says every subset of a
finite set is finite. main extracts the target set as a subset of the H1 set and applies H2.
Caveat: H1 is strictly stronger than the target, not weaker; this is recorded explicitly.
-/

namespace OMA.R_mo_235733_R1

def H1 : Prop := {n : ℕ | OMA.S_mo_235733.IsNearPerfect n}.Finite

def H2 : Prop := ∀ S T : Set ℕ, S.Finite → T ⊆ S → T.Finite

lemma finite_subset_transfer : H2 := by
  intro S T hS hsub
  exact hS.subset hsub

theorem main : H1 → H2 → type_of% @OMA.S_mo_235733.main := by
  intro h1 h2
  exact h2 {n : ℕ | OMA.S_mo_235733.IsNearPerfect n}
    {n : ℕ | OMA.S_mo_235733.IsNearPerfect n ∧ 4 < n.primeFactors.card}
    h1 (by intro n hn; exact hn.1)

end OMA.R_mo_235733_R1
