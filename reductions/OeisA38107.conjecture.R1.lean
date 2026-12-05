import FormalConjectures.OEIS.«38107»

/-!
# Frontier-reducer split of OeisA38107.conjecture (template f)

Each H1/H2 is one conjunct of the target under the same quantifiers and hypotheses. The parts are proved independently (none mentions the target or another part); together they give the whole conjunction.
-/
namespace OMA.R_OeisA38107_conjecture_R1

open Filter Asymptotics OeisA38107 Pointwise


def H1 : Prop :=
  ∀ (j k j' k' : ℕ) (hj : 1 < j) (hjk : j ≤ k) (hj' : 1 < j') (hj'k' : j' ≤ k') (h_eq : Int.fract (∑ i ∈ Finset.Icc j k, (1 : ℝ) / (a i : ℝ)) = Int.fract (∑ i ∈ Finset.Icc j' k', (1 : ℝ) / (a i : ℝ))), (j = j')

def H2 : Prop :=
  ∀ (j k j' k' : ℕ) (hj : 1 < j) (hjk : j ≤ k) (hj' : 1 < j') (hj'k' : j' ≤ k') (h_eq : Int.fract (∑ i ∈ Finset.Icc j k, (1 : ℝ) / (a i : ℝ)) = Int.fract (∑ i ∈ Finset.Icc j' k', (1 : ℝ) / (a i : ℝ))), (k = k')

theorem main : H1 → H2 → type_of% @OeisA38107.conjecture := by
  intro h1 h2
  intros
  aesop

end OMA.R_OeisA38107_conjecture_R1
