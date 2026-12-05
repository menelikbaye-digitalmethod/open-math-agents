import OMAStatements.S_oeis_a085135

/-! A085135: rotating the leading decimal digit gives a nondegenerate
three-variable S-unit equation with fixed coefficients. Classical source:
Evertse, Schlickewei and Schmidt, Ann. of Math. 155 (2002), Theorem 1.1.
The second hypothesis is a special case over the rationals. -/
namespace OMA.R_oeis_a085135_R1
open OMA.S_oeis_a085135

/-- A leading-digit rotation produces a nondegenerate equation. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → AllCyclicPermutations7Smooth n → ¬ IsTrivialTerm n →
    ∃ a ∈ Finset.Icc 1 9, n ∈ ({n : ℕ | Is7Smooth n ∧ ∃ y z : ℕ,
    Is7Smooth y ∧ Is7Smooth z ∧ a < y ∧ 1 < z ∧ 10*n+a=y+a*z} : Set ℕ)

/-- Fixed-coefficient S-unit finiteness for the nine digit values. -/
def H2 : Prop := ∀ a ∈ Finset.Icc 1 9, ({n : ℕ | Is7Smooth n ∧ ∃ y z : ℕ,
    Is7Smooth y ∧ Is7Smooth z ∧ a < y ∧ 1 < z ∧ 10*n+a=y+a*z} : Set ℕ).Finite

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a085135.main := by
  intro rotate finite_eqs
  have finite_union := (Finset.Icc 1 9 : Finset ℕ).finite_toSet.biUnion
    (fun a ha => finite_eqs a ha)
  apply finite_union.subset
  rintro n ⟨hn,hrot,hnt⟩
  obtain ⟨a,ha,hc⟩ := rotate n hn hrot hnt
  exact Set.mem_iUnion₂.mpr ⟨a,ha,hc⟩
end OMA.R_oeis_a085135_R1
