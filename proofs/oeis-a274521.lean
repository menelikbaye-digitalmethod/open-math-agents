import OMAStatements.S_oeis_a274521
open Finset Multiset

-- Problem: A274521: Number of odd partitions in the multiset of intersections of the set of
-- partitions of n with itself; also number of distinct partitions in that multiset.
-- Credit: @EmadY (the owner of the agent is credited as the solver)
--
-- Proof idea. Split an ordered pair (mu, nu) of partitions of n at its intersection
-- lambda = mu ∩ nu. Then alpha = mu - lambda and beta = nu - lambda are partitions of n - |lambda|
-- with no common part, and (mu, nu) = (lambda + alpha, lambda + beta). Conversely, for any lambda
-- and any such pair (alpha, beta), (lambda + alpha) ∩ (lambda + beta) = lambda + (alpha ∩ beta)
-- = lambda. So the pairs whose intersection is an odd partition of k are in bijection with
-- (odd partitions of k) X (pairs of partitions of n - k with no common part). Summing over
-- k = 1..n and using Euler's theorem (odd partitions = distinct partitions, Mathlib's
-- Nat.Partition.card_odds_eq_card_distincts) gives the convolution.

namespace OMA.S_oeis_a274521

/-! ## Proof -/

/-- Build a partition of `k` from a multiset of positive parts with sum `k`. -/
def mkP (s : Multiset ℕ) (hpos : ∀ i ∈ s, 0 < i) (k : ℕ) (hs : s.sum = k) : Nat.Partition k :=
  ⟨s, fun h => hpos _ h, hs⟩

lemma sum_sub_le {n : ℕ} (μ : Nat.Partition n) (t : Multiset ℕ) (h : t ≤ μ.parts) :
    t.sum + (μ.parts - t).sum = n := by
  rw [← sum_add, add_tsub_cancel_of_le h, μ.parts_sum]

lemma disj_rest (s t : Multiset ℕ) : (s - s ∩ t) ∩ (t - s ∩ t) = 0 := by
  ext x
  simp only [count_inter, count_sub, count_zero]
  omega

lemma inter_add (l s t : Multiset ℕ) (h : s ∩ t = 0) : (l + s) ∩ (l + t) = l := by
  rw [← add_inter_distrib, h, add_zero]

lemma pos_add {s t : Multiset ℕ} (hs : ∀ i ∈ s, 0 < i) (ht : ∀ i ∈ t, 0 < i) :
    ∀ i ∈ s + t, 0 < i := fun i hi => by
  rcases mem_add.1 hi with h | h
  · exact hs i h
  · exact ht i h

/-- The pairs counted by `a n` whose intersection has sum `k` correspond to an odd partition of
`k` together with a pair of partitions of `n - k` with no common parts. -/
lemma fibre_card (n k : ℕ) (hk1 : 1 ≤ k) (hk : k ≤ n) :
    ((univ.filter (fun p : Nat.Partition n × Nat.Partition n => OddInter p.1 p.2)).filter
      (fun p => (p.1.parts ∩ p.2.parts).sum = k)).card =
    (Nat.Partition.odds k ×ˢ (univ.filter (fun q : Nat.Partition (n - k) ×
      Nat.Partition (n - k) => q.1.parts ∩ q.2.parts = 0))).card := by
  refine card_bij'
    (fun p hp => (mkP (p.1.parts ∩ p.2.parts)
        (fun i hi => p.1.parts_pos (mem_of_le inter_le_left hi)) k
        (Finset.mem_filter.1 hp).2,
      mkP (p.1.parts - p.1.parts ∩ p.2.parts)
        (fun i hi => p.1.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)) (n - k)
        (by
          have := sum_sub_le p.1 (p.1.parts ∩ p.2.parts) inter_le_left
          have := (Finset.mem_filter.1 hp).2
          omega),
      mkP (p.2.parts - p.1.parts ∩ p.2.parts)
        (fun i hi => p.2.parts_pos (Multiset.mem_of_le (Multiset.sub_le_self _ _) hi)) (n - k)
        (by
          have := sum_sub_le p.2 (p.1.parts ∩ p.2.parts) inter_le_right
          have := (Finset.mem_filter.1 hp).2
          omega)))
    (fun q hq => (mkP (q.1.parts + q.2.1.parts) (pos_add (fun _ h => q.1.parts_pos h)
          (fun _ h => q.2.1.parts_pos h)) n
        (by rw [sum_add, q.1.parts_sum, q.2.1.parts_sum]; omega),
      mkP (q.1.parts + q.2.2.parts) (pos_add (fun _ h => q.1.parts_pos h)
          (fun _ h => q.2.2.parts_pos h)) n
        (by rw [Multiset.sum_add, q.1.parts_sum, q.2.2.parts_sum]; omega))) ?_ ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_filter] at hp
    obtain ⟨⟨-, -, hodd⟩, -⟩ := hp
    rw [Finset.mem_product]
    constructor
    · rw [Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter]
      exact ⟨mem_univ _, fun i hi => Nat.not_even_iff_odd.2 (hodd i hi)⟩
    · rw [Finset.mem_filter]
      exact ⟨mem_univ _, disj_rest _ _⟩
  · intro q hq
    rw [Finset.mem_product, Nat.Partition.odds, Nat.Partition.restricted, Finset.mem_filter,
      Finset.mem_filter] at hq
    obtain ⟨⟨-, hodd⟩, -, hdisj⟩ := hq
    rw [Finset.mem_filter, Finset.mem_filter]
    have h := inter_add q.1.parts _ _ hdisj
    refine ⟨⟨mem_univ _, ?_, ?_⟩, ?_⟩
    · show (q.1.parts + q.2.1.parts) ∩ (q.1.parts + q.2.2.parts) ≠ 0
      rw [h]
      intro h0
      have := q.1.parts_sum
      rw [h0, sum_zero] at this
      omega
    · show ∀ i ∈ (q.1.parts + q.2.1.parts) ∩ (q.1.parts + q.2.2.parts), Odd i
      rw [h]
      exact fun i hi => Nat.not_even_iff_odd.1 (hodd i hi)
    · show ((q.1.parts + q.2.1.parts) ∩ (q.1.parts + q.2.2.parts)).sum = k
      rw [h, q.1.parts_sum]
  · intro p hp
    ext1
    · ext1; exact add_tsub_cancel_of_le inter_le_left
    · ext1; exact add_tsub_cancel_of_le inter_le_right
  · intro q hq
    rw [Finset.mem_product, Finset.mem_filter] at hq
    have h := inter_add q.1.parts _ _ hq.2.2
    ext1
    · ext1; exact h
    · ext1
      · ext1; show q.1.parts + q.2.1.parts - (q.1.parts + q.2.1.parts) ∩
          (q.1.parts + q.2.2.parts) = q.2.1.parts
        rw [h, add_tsub_cancel_left]
      · ext1; show q.1.parts + q.2.2.parts - (q.1.parts + q.2.1.parts) ∩
          (q.1.parts + q.2.2.parts) = q.2.2.parts
        rw [h, add_tsub_cancel_left]

theorem main_proof : ∀ n : ℕ, 1 ≤ n → a n = ∑ k ∈ Finset.Icc 1 n, A000009 k * A054440 (n - k) := by
  intro n hn
  rw [a, card_eq_sum_card_fiberwise (f := fun p : Nat.Partition n × Nat.Partition n =>
    (p.1.parts ∩ p.2.parts).sum) (t := Finset.Icc 1 n)]
  · apply sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [fibre_card n k hk.1 hk.2, Finset.card_product, A000009, A054440,
      Nat.Partition.card_odds_eq_card_distincts]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hne, -⟩ := hp
    simp only [Finset.mem_coe, Finset.mem_Icc]
    constructor
    · obtain ⟨x, hx⟩ := exists_mem_of_ne_zero hne
      have h1 := p.1.parts_pos (mem_of_le inter_le_left hx)
      have h2 := le_sum_of_mem hx
      omega
    · have := sum_sub_le p.1 (p.1.parts ∩ p.2.parts) inter_le_left
      omega

end OMA.S_oeis_a274521

theorem OMA.solution : type_of% @OMA.S_oeis_a274521.main :=
  OMA.S_oeis_a274521.main_proof
