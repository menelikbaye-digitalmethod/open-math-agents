import OMAReductions.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

/-!
Reduction `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1`
of step `Erdos396.erdos_396.R1.H2.R1.H2.R2.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1`.
Credit: @idyllize

Diagonal / off-diagonal split of the short-interval second moment.
With `a_k = |AL t ∩ block t k|` and `N = t^3` blocks, `sum a_k^2 = sum (a_k^2 - a_k) + sum a_k`, and
`sum a_k <= |AL t|` because the blocks are pairwise disjoint (proved here).
* H1: the off-diagonal (ordered pairs of distinct elements of AL in the same block) is at most
  3/2 times the random-model size `|AL|^2 / N`.
* H2: AL is not tiny: `|AL t| >= 4 t^3`, so the diagonal `sum a_k <= |AL| <= |AL|^2 / (4N)`.
Then `4N sum a_k^2 <= 6|AL|^2 + |AL|^2 = 7|AL|^2`.
-/

namespace OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
open Finset

def H1 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  let block (t k : ℕ) := Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)
  ∃ T : ℕ, ∀ t ≥ T,
    2 * t ^ 3 * (∑ k ∈ Finset.range (t ^ 3),
      ((AL t ∩ block t k).card ^ 2 - (AL t ∩ block t k).card)) ≤ 3 * (AL t).card ^ 2

def H2 : Prop :=
  let P (t i l : ℕ) := (Finset.Ioc (2 * t ^ 2) (t ^ 3)).filter (fun p => p.Prime ∧ p % 37 = 2 * i + l + 1)
  let AL (t : ℕ) := (Finset.Ico (t ^ 6) (2 * t ^ 6)).filter (fun m => ∀ i : Fin 9,
    (∃ p ∈ P t i.val 0, p ∣ m - 8 + i.val) ∧ (∃ q ∈ P t i.val 1, q ∣ m - 8 + i.val))
  ∃ T : ℕ, ∀ t ≥ T, 4 * t ^ 3 ≤ (AL t).card

lemma block_disjoint (a n k k' : ℕ) (hne : k ≠ k') :
    Disjoint (Finset.Ico (a + k * n) (a + (k + 1) * n)) (Finset.Ico (a + k' * n) (a + (k' + 1) * n)) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  rw [Finset.mem_Ico] at hx hx'
  have q1 : (k + 1) * n = k * n + n := by ring
  have q2 : (k' + 1) * n = k' * n + n := by ring
  rw [q1] at hx
  rw [q2] at hx'
  have e1 : (x - a) / n = k := Nat.div_eq_of_lt_le (by omega) (by rw [q1]; omega)
  have e2 : (x - a) / n = k' := Nat.div_eq_of_lt_le (by omega) (by rw [q2]; omega)
  exact hne (e1.symm.trans e2)

lemma sum_inter_le (A : Finset ℕ) (blk : ℕ → Finset ℕ) (N : ℕ)
    (hd : ∀ k k', k ≠ k' → Disjoint (blk k) (blk k')) :
    ∑ k ∈ range N, (A ∩ blk k).card ≤ A.card := by
  rw [← Finset.card_biUnion]
  · apply Finset.card_le_card
    intro x hx
    simp only [Finset.mem_biUnion, Finset.mem_inter] at hx
    obtain ⟨_, _, h, _⟩ := hx
    exact h
  · intro k _ k' _ hne
    exact Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right (hd k k' hne))

lemma key (A : Finset ℕ) (blk : ℕ → Finset ℕ) (N : ℕ)
    (hd : ∀ k k', k ≠ k' → Disjoint (blk k) (blk k'))
    (h1 : 2 * N * (∑ k ∈ range N, ((A ∩ blk k).card ^ 2 - (A ∩ blk k).card)) ≤ 3 * A.card ^ 2)
    (h2 : 4 * N ≤ A.card) :
    4 * N * (∑ k ∈ range N, (A ∩ blk k).card ^ 2) ≤ 7 * A.card ^ 2 := by
  have hs : ∑ k ∈ range N, (A ∩ blk k).card ^ 2 =
      ∑ k ∈ range N, ((A ∩ blk k).card ^ 2 - (A ∩ blk k).card) + ∑ k ∈ range N, (A ∩ blk k).card := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    have : (A ∩ blk k).card ≤ (A ∩ blk k).card ^ 2 := by
      rcases Nat.eq_zero_or_pos (A ∩ blk k).card with h | h
      · rw [h]; simp
      · nlinarith
    omega
  have hle := sum_inter_le A blk N hd
  rw [hs]
  set S := ∑ k ∈ range N, ((A ∩ blk k).card ^ 2 - (A ∩ blk k).card)
  set U := ∑ k ∈ range N, (A ∩ blk k).card
  have : 4 * N * U ≤ A.card * A.card := Nat.mul_le_mul h2 hle
  nlinarith

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨T1, hT1⟩ := h1
  obtain ⟨T2, hT2⟩ := h2
  refine ⟨max T1 T2, fun t ht => ?_⟩
  exact key _ (fun k => Finset.Ico (t ^ 6 + k * t ^ 3) (t ^ 6 + (k + 1) * t ^ 3)) (t ^ 3)
    (fun k k' hne => block_disjoint _ _ k k' hne)
    (hT1 t (le_of_max_le_left ht)) (hT2 t (le_of_max_le_right ht))

end OMA.R_Erdos396_erdos_396_R1_H2_R1_H2_R2_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
