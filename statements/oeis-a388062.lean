import Mathlib

open Filter

namespace OMA.S_oeis_a388062

/-- A prime tuple is admissible if no prime divides at least one entry of every translate. -/
def admissible (offsets : Finset ℕ) : Prop :=
  ∀ q : ℕ, q.Prime → ∃ a : ℕ, ∀ h ∈ offsets, ¬ q ∣ a + h

open Classical in
noncomputable def tupleCount (offsets : Finset ℕ) (x : ℕ) : ℕ :=
  ((Finset.Icc 1 x).filter fun a => ∀ h ∈ offsets, (a + h).Prime).card

/-- The prime tuple conjecture in the form of its positive leading asymptotic term. -/
def hardyLittlewood : Prop :=
  ∀ offsets : Finset ℕ, admissible offsets →
    ∃ c : ℝ, 0 < c ∧ Tendsto
      (fun x : ℕ => (tupleCount offsets x : ℝ) * (Real.log x) ^ offsets.card / x)
      atTop (nhds c)

/-- The greedy offsets of A135311, indexed from zero. -/
def greedyOffsets (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n : ℕ,
    IsLeast {b : ℕ | a n < b ∧
      admissible (insert b ((Finset.range (n + 1)).image a))} (a (n + 1))

/-- Under the Hardy–Littlewood conjecture, the set of eligible primes defining A388062(n)
is nonempty for each index n, so its least element is nonzero. -/
theorem main : hardyLittlewood → ∃ a : ℕ → ℕ, greedyOffsets a ∧
    ∀ n : ℕ, 0 < n →
      ∃ p : ℕ, p.Prime ∧ (∀ k < n, (p + a k).Prime) ∧ ¬ (p + a n).Prime := by
  sorry

end OMA.S_oeis_a388062
