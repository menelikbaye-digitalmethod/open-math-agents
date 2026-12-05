import OMAStatements.S_oeis_a234366

-- Reduction oeis-a234366.R1 of OEIS A234366
-- Credit: @perturbedmuffin

/-!
Separate a weighted prime-power estimate from control of proper prime powers.
An explicit family of two-part partitions transfers unbounded input primes to
unbounded prime values of the strict partition count plus one.
-/

namespace OMA.R_oeis_a234366_R1

open OMA.S_oeis_a234366
open scoped ArithmeticFunction
private lemma cardDistinctLower (B r : ℕ) (h : 2*B < r) :
    B ≤ (Nat.Partition.distincts r).card := by
  let part : Fin B → r.Partition := fun i =>
    { parts := (i.val+1) ::ₘ {r-(i.val+1)}
      parts_pos := by
        intro j hj
        have hi := i.isLt
        simp only [Multiset.mem_cons, Multiset.mem_singleton] at hj
        omega
      parts_sum := by
        have hi := i.isLt
        simp only [Multiset.sum_cons, Multiset.sum_singleton]
        omega }
  let f : Fin B → ↥(Nat.Partition.distincts r) := fun i =>
    ⟨part i, by
      have hi := i.isLt
      simp only [Nat.Partition.distincts, Finset.mem_filter, Finset.mem_univ, true_and,
        Multiset.nodup_cons, Multiset.mem_singleton, Multiset.nodup_singleton, and_true, part]
      omega⟩
  have hinj : Function.Injective f := by
    intro i j hij
    have hp : (part i).parts = (part j).parts := congrArg (fun u => u.val.parts) hij
    have hm : i.val+1 ∈ (part j).parts := by rw [← hp]; simp [part]
    simp only [part, Multiset.mem_cons, Multiset.mem_singleton] at hm
    apply Fin.ext
    have hi := i.isLt
    have hj := j.isLt
    omega
  simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_injective f hinj

/-- The total normalized von Mangoldt weight at prime inputs is unbounded.
A prime output has weight 1, and an output that is a proper kth prime power has weight 1/k. -/
def H1 : Prop :=
  ∀ B : ℝ, ∃ N : ℕ, B <
    ∑ r ∈ (Finset.range N).filter Nat.Prime, Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)

/-- Proper prime powers account for at most a fixed fraction of the total
weight, with a bounded additive error. -/
def H2 : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, ∀ N : ℕ,
    (∑ r ∈ (Finset.range N).filter (fun r => r.Prime ∧ ¬ (q r + 1).Prime),
      Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)) ≤
    (1 - δ) * (∑ r ∈ (Finset.range N).filter Nat.Prime,
      Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)) + C

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a234366.main := by
  classical
  intro htotal hproper
  apply Set.infinite_iff_exists_gt.mpr
  intro B
  by_contra! hbounded
  let weight (r : ℕ) : ℝ := Λ (q r + 1) / Real.log ((q r + 1 : ℕ) : ℝ)
  let initial := ∑ r ∈ Finset.range (2 * B + 1), weight r
  obtain ⟨δ, hδ, C, hproper⟩ := hproper
  obtain ⟨N, hN⟩ := htotal ((initial + C) / δ)
  let candidates := (Finset.range N).filter Nat.Prime
  let isPrimeValue (r : ℕ) := (q r + 1).Prime
  change (initial + C) / δ < ∑ r ∈ candidates, weight r at hN
  have hlarge := (div_lt_iff₀ hδ).mp hN
  have hsub : candidates.filter isPrimeValue ⊆ Finset.range (2 * B + 1) := by
    intro r hr
    obtain ⟨hc, hprime⟩ := Finset.mem_filter.mp hr
    have hp := (Finset.mem_filter.mp hc).2
    have hvalue : q r + 1 ≤ B :=
      hbounded (q r + 1) (show T (q r + 1) from ⟨hprime, r, hp, rfl⟩)
    apply Finset.mem_range.mpr
    by_contra! hr
    have hcard : B ≤ q r := cardDistinctLower B r (by omega)
    omega
  have hsmall : (∑ r ∈ candidates.filter isPrimeValue, weight r) ≤ initial := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro r _ _
    exact div_nonneg ArithmeticFunction.vonMangoldt_nonneg
      (Real.log_nonneg (by exact_mod_cast Nat.le_add_left 1 (q r)))
  have hbad : (∑ r ∈ candidates.filter (fun r => ¬ isPrimeValue r), weight r) ≤
      (1 - δ) * (∑ r ∈ candidates, weight r) + C := by
    simpa only [candidates, isPrimeValue, weight, Finset.filter_filter] using hproper N
  have hsplit := Finset.sum_filter_add_sum_filter_not candidates isPrimeValue weight
  nlinarith only [hlarge, hsmall, hbad, hsplit]

end OMA.R_oeis_a234366_R1
