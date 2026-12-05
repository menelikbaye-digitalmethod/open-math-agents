import Mathlib

/-!
# What fraction of fractions does Cantor's famous sequence enumerate?

Source: https://mathoverflow.net/questions/362791/what-fraction-of-fractions-does-cantors-famous-sequence-enumerate
Credit: @jacklarmer. The original question is by user112109. Aleksei Kulikov described
the triangle-area prediction in the discussion, and user44191 suggested taking differences
of cumulative counts.

On diagonal s the fractions are a/(s-a), in increasing order of a. The reduced fractions
correspond exactly to the a<s coprime to s. All diagonals here start at s=2, so a=0
is automatically excluded. The first k terms contain several full diagonals and an
initial segment of the next. The displayed strictly positive limit answers the question
of whether any integer interval has limiting ratio zero.
-/

namespace OMA.S_mo_362791

def numerators (s : ℕ) : Finset ℕ :=
  (Finset.range s).filter (fun a ↦ s.Coprime a)

/-- Size of the first j full diagonals, of sums 2 through j+1. -/
def cumulative (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, (i+2).totient

/-- Number of complete diagonals among the first k reduced fractions. -/
def completed (k : ℕ) : ℕ := Nat.findGreatest (fun j ↦ cumulative j ≤ k) k

/-- The original half-open interval n < a/(s-a) ≤ n+1, with positive denominator. -/
def inBand (n s a : ℕ) : Prop := n*(s-a)<a ∧ a≤(n+1)*(s-a)

instance (n s a : ℕ) : Decidable (inBand n s a) := by unfold inBand; infer_instance

def rowCount (n s : ℕ) : ℕ := ((numerators s).filter (inBand n s)).card

def prefixCount (n k : ℕ) : ℕ :=
  let j := completed k
  let next := ((numerators (j+2)).sort (· ≤ ·)).take (k-cumulative j)
  (∑ i ∈ Finset.range j, rowCount n (i+2)) +
    (next.filter (fun a ↦ decide (inBand n (j+2) a))).length

theorem main : ∀ n : ℕ,
    Filter.Tendsto (fun k : ℕ ↦ (prefixCount n k : ℝ) / (prefixCount 0 k : ℝ))
      Filter.atTop (nhds (2 / (((n:ℝ)+1)*((n:ℝ)+2)))) := by
  sorry

end OMA.S_mo_362791
