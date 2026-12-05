import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3
import Mathlib

open EuclideanGeometry MvPolynomial Finset
open scoped BigOperators Classical EuclideanGeometry

theorem key {α : Type*} (η : ℝ) (hη : 0 < η) (n : ℕ) (S : Finset ℝ²) (hS : S.card ≤ n)
    (T : Finset α) (π : α → ℝ²) (hπ : ∀ t ∈ T, π t ∈ S)
    (hfib : ∀ p, ((T.filter fun t => π t = p).card : ℝ) ≤ n)
    (hT : η * (n : ℝ) ^ 2 ≤ (T.card : ℝ)) :
    ∃ S1 ⊆ S, (η / 2) * (n : ℝ) ≤ (S1.card : ℝ) ∧
      (η / 2) * (n : ℝ) ^ 2 ≤ ((T.filter (fun t => π t ∈ S1)).card : ℝ) ∧
      ∀ p ∈ S1, (η / 2) * (n : ℝ) ≤ ((T.filter (fun t => π t = p)).card : ℝ) := by
  set c : ℝ² → ℕ := fun p => (T.filter fun t => π t = p).card with hc
  refine ⟨S.filter (fun p => (η / 2) * (n : ℝ) ≤ (c p : ℝ)), Finset.filter_subset _ _, ?_⟩
  set S1 := S.filter (fun p => (η / 2) * (n : ℝ) ≤ (c p : ℝ)) with hS1
  have hsumS : T.card = ∑ p ∈ S, c p :=
    Finset.card_eq_sum_card_fiberwise (f := π) (t := S) hπ
  have hsumS1 : (T.filter (fun t => π t ∈ S1)).card = ∑ p ∈ S1, c p := by
    refine (Finset.card_eq_sum_card_fiberwise (f := π) (s := T.filter (fun t => π t ∈ S1)) (t := S1) (fun t ht => (Finset.mem_filter.1 ht).2)).trans ?_
    apply Finset.sum_congr rfl
    intro p hp
    rw [Finset.filter_filter]
    congr 1
    apply Finset.filter_congr
    intro t _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hp, h⟩
  have hsplit : ∑ p ∈ S, c p = ∑ p ∈ S1, c p + ∑ p ∈ S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ)), c p := by
    rw [hS1]; exact (Finset.sum_filter_add_sum_filter_not S _ _).symm
  have hsmall : ((∑ p ∈ S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ)), c p : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ) ^ 2 := by
    push_cast
    calc ∑ p ∈ S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ)), (c p : ℝ)
        ≤ ∑ p ∈ S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ)), (η / 2) * (n : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          exact le_of_lt (not_le.1 (Finset.mem_filter.1 hp).2)
      _ = ((S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ))).card : ℝ) * ((η / 2) * (n : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) * ((η / 2) * (n : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact_mod_cast (Finset.card_le_card (Finset.filter_subset _ _)).trans hS
      _ = (η / 2) * (n : ℝ) ^ 2 := by ring
  have hbig : (η / 2) * (n : ℝ) ^ 2 ≤ ((T.filter (fun t => π t ∈ S1)).card : ℝ) := by
    rw [hsumS1]
    have h1 : (T.card : ℝ) = ((∑ p ∈ S1, c p : ℕ) : ℝ) + ((∑ p ∈ S.filter (fun p => ¬ (η / 2) * (n : ℝ) ≤ (c p : ℝ)), c p : ℕ) : ℝ) := by
      rw [hsumS, hsplit]; push_cast; ring
    nlinarith
  refine ⟨?_, hbig, ?_⟩
  · rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0; simp
    · have hnr : (0:ℝ) < n := by exact_mod_cast hpos
      have h2 : (S1.card : ℝ) * n ≥ ((∑ p ∈ S1, c p : ℕ) : ℝ) := by
        push_cast
        calc ∑ p ∈ S1, (c p : ℝ) ≤ ∑ p ∈ S1, (n : ℝ) := Finset.sum_le_sum (fun p _ => hfib p)
          _ = (S1.card : ℝ) * n := by rw [Finset.sum_const, nsmul_eq_mul]
      rw [← hsumS1] at h2
      by_contra hlt
      have hlt := not_le.1 hlt
      have : (S1.card : ℝ) * n < (η / 2) * n * n := mul_lt_mul_of_pos_right hlt hnr
      nlinarith
  · intro p hp
    exact (Finset.mem_filter.1 hp).2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R3.H1 := by
  intro η hη n S hS T hinj hT
  apply key η hη n S hS T (fun t => (t.1 : ℝ²)) (fun t _ => t.1.2) _ hT
  intro p
  have : (T.filter fun t => (t.1 : ℝ²) = p).card ≤ S.card := by
    calc (T.filter fun t => (t.1 : ℝ²) = p).card ≤ (Finset.univ : Finset S).card := by
          apply Finset.card_le_card_of_injOn (fun t => t.2.1)
          · intro t _; exact Finset.mem_coe.2 (Finset.mem_univ _)
          · intro t ht t' ht'
            have ht := Finset.mem_filter.1 (Finset.mem_coe.1 ht)
            have ht' := Finset.mem_filter.1 (Finset.mem_coe.1 ht')
            intro heq
            apply hinj ht.1 ht'.1
            show line[ℝ, (t.1 : ℝ²), (t.2.1 : ℝ²)] = line[ℝ, (t'.1 : ℝ²), (t'.2.1 : ℝ²)]
            rw [ht.2, ht'.2]; have heq' : t.2.1 = t'.2.1 := heq; rw [heq']
        _ = S.card := by simp
  exact_mod_cast this.trans hS
