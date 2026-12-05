import Mathlib

/-! # Factor frequencies for Dekking's two-block word, OEIS A357518

The complement of this word is the difference word in Proposition 11 of
Cassaigne, Espinoza, Rigo and Stipulanti, arXiv:2602.21895. They proved the
existence of factor frequencies from regular Toeplitz structure and obtained
the one-letter frequencies. Here a ternary decomposition computes the exact
mass of each finite factor, including Dekking's length-four predictions.
-/

namespace OMA.S_oeis_a357518

/-- The zero-based form of Dekking's word (OEIS uses offset one).
The first output of each triple is 1; the other two are the complements
of the corresponding input pair. -/
def word (n : Nat) : Bool :=
  if h : n%3=0 then true else !(word (2*(n/3)+(n%3)/2))
termination_by n
decreasing_by omega

def occurs : List Bool → Nat → Bool
  | [],_ => true
  | x::xs,i => decide (word i=x) && occurs xs (i+1)

/-- Count starting positions 0 through N-1, including overlapping factors. -/
def occurrences (w : List Bool) (N : Nat) : Nat :=
  ∑ i ∈ Finset.range N, if occurs w i then 1 else 0

def frequency (w : List Bool) (v : ℝ) : Prop :=
  Filter.Tendsto (fun N : Nat => (occurrences w N : ℝ)/N) Filter.atTop (nhds v)

theorem main : ∃ μ : List Bool → ℝ, (∀ w, frequency w (μ w)) ∧ (∀ w, μ w.reverse=μ w) ∧
    μ [true]=3/5 ∧
    μ [false,false,false,false]=0 ∧ μ [false,false,false,true]=0 ∧
    μ [false,false,true,false]=1/30 ∧ μ [false,false,true,true]=1/15 ∧
    μ [false,true,false,false]=1/30 ∧ μ [false,true,false,true]=1/15 ∧
    μ [false,true,true,false]=2/15 ∧ μ [false,true,true,true]=1/15 := by
  sorry

end OMA.S_oeis_a357518
