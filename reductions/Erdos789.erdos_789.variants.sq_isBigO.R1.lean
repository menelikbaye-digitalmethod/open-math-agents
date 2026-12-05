import FormalConjectures.ErdosProblems.«789»

namespace OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1

/--
Reduces Erdős Problem 789 (`sq_isBigO`), asking whether `√n = O(h(n))`, to a pure-`ℕ`/`ℤ`
uniform quadratic-size extraction statement with disjoint subset-sum separation (eliminating
`subsetSumThreshold`, `sSup`, `ℝ`, `√n`, `IsBigO`, and the `Nonempty` guards).
-/
def H1 : Prop :=
  (∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    ∃ B ⊆ A, A.card ≤ K * B.card ^ 2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card) →
  Asymptotics.IsBigO Filter.atTop
    (fun n : ℕ ↦ Real.sqrt (n : ℝ)) (fun n : ℕ ↦ (Erdos789.subsetSumThreshold n : ℝ))

def H2 : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ A : Finset ℤ, 2 ≤ A.card →
    ∃ B ⊆ A, A.card ≤ K * B.card ^ 2 ∧
      ∀ T ⊆ B, ∀ S ⊆ B, Disjoint T S → ∑ a ∈ T, a = ∑ b ∈ S, b → T.card = S.card

theorem main : H1 → H2 → type_of% @Erdos789.erdos_789.variants.sq_isBigO :=
  fun h1 h2 => h1 h2

end OMA.R_Erdos789_erdos_789_variants_sq_isBigO_R1
