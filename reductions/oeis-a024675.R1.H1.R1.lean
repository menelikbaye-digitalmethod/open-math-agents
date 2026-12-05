import OMAReductions.R_oeis_a024675_R1

-- Reduction oeis-a024675.R1.H1.R1 of step H1 of oeis-a024675.R1 (the 2-adic balance of
-- A024675).  H1 here is the level-one count of gaps: how often the half-gap is even
-- (gap = 0 mod 4) against how often the mean is even (gap = 2 mod 4).  H2 is the
-- balance of the higher 2-adic valuations.  Each is strictly weaker than the step,
-- and their conjunction is exactly the step.
namespace OMA.R_oeis_a024675_R1_H1_R1

open OMA.S_oeis_a024675

/-- Level one of the 2-adic balance: the indicator sums of `v_2 (d k)` and `v_2 (a k)`. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, min ((d k).factorization 2) 1) ≤
      ∑ k ∈ Finset.Icc 1 n, min ((a k).factorization 2) 1

/-- The higher 2-adic valuations, after the first unit at each index is removed. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    (∑ k ∈ Finset.Icc 1 n, ((d k).factorization 2 - min ((d k).factorization 2) 1)) ≤
      ∑ k ∈ Finset.Icc 1 n, ((a k).factorization 2 - min ((a k).factorization 2) 1)

/-- A valuation is the sum of its level-one part and its residual part. -/
lemma split_sum {f g : ℕ → ℕ} {n : ℕ}
    (hf : (∑ k ∈ Finset.Icc 1 n, min (f k) 1) ≤ (∑ k ∈ Finset.Icc 1 n, min (g k) 1))
    (hg : (∑ k ∈ Finset.Icc 1 n, (f k - min (f k) 1)) ≤
      (∑ k ∈ Finset.Icc 1 n, (g k - min (g k) 1))) :
    (∑ k ∈ Finset.Icc 1 n, f k) ≤ ∑ k ∈ Finset.Icc 1 n, g k := by
  have key : ∀ x : ℕ, min x 1 + (x - min x 1) = x := fun x =>
    Nat.add_sub_cancel' (Nat.min_le_left x 1)
  calc (∑ k ∈ Finset.Icc 1 n, f k)
      = ∑ k ∈ Finset.Icc 1 n, (min (f k) 1 + (f k - min (f k) 1)) := by
        apply Finset.sum_congr rfl
        intro k _
        exact (key (f k)).symm
    _ = (∑ k ∈ Finset.Icc 1 n, min (f k) 1) + ∑ k ∈ Finset.Icc 1 n, (f k - min (f k) 1) :=
        Finset.sum_add_distrib
    _ ≤ (∑ k ∈ Finset.Icc 1 n, min (g k) 1) + ∑ k ∈ Finset.Icc 1 n, (g k - min (g k) 1) :=
        add_le_add hf hg
    _ = ∑ k ∈ Finset.Icc 1 n, g k := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro k _
        exact key (g k)

theorem main : H1 → H2 → OMA.R_oeis_a024675_R1.H1 := by
  intro h1 h2 n hn
  exact split_sum (h1 n hn) (h2 n hn)

end OMA.R_oeis_a024675_R1_H1_R1
