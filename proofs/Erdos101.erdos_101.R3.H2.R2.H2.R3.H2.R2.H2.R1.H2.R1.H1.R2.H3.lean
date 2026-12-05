import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2

-- Step Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1.R2.H3: hypothesis H3 of reduction Erdos101.erdos_101.R3.H2.R2.H2.R3.H2.R2.H2.R1.H2.R1.H1.R2
-- Credit: @ProprietorIvan
-- H3 := ∀ (δ : ℝ), 0 < δ → ∀ (n : ℕ) (S : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)),     S.card ≤ n →     (∑ p ∈ S, (A.filter (fun L => p ∈ L)).card = 4 * A.card) →     (∀ p ∈ S, (A.filter (fun L => p ∈ L)).card ≤ S.card) →     δ * (n : ℝ) ^ 2 ≤ (A.card : ℝ) →     let H := S.filter (fun p => 2 * δ * (n : ℝ) ≤ ((A.filter (fun L => p ∈ L)).card : ℝ))     2 * δ * (n : ℝ) ≤ (H.card : ℝ) ∧     2 * δ * (n : ℝ) ^ 2 ≤ ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ)

open EuclideanGeometry Finset
open scoped EuclideanGeometry Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R1_H1_R2.H3 := by
  classical
  intro δ hδ n S A hSn hsum hdeg hA
  have gen : ∀ (f : ℝ² → ℝ) (t : ℝ), 0 ≤ t → 0 < n → (∀ p ∈ S, f p ≤ (n : ℝ)) →
      2 * (t * (n : ℝ)) ≤ ∑ p ∈ S, f p →
      t ≤ ((S.filter (fun p => t ≤ f p)).card : ℝ) ∧
        t * (n : ℝ) ≤ ∑ p ∈ S.filter (fun p => t ≤ f p), f p := by
    intro f t ht hn hf hs
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsplit := Finset.sum_filter_add_sum_filter_not S (fun p => t ≤ f p) f
    have hlow : ∑ x ∈ S.filter (fun p => ¬ t ≤ f p), f x ≤ t * (n : ℝ) := by
      calc ∑ x ∈ S.filter (fun p => ¬ t ≤ f p), f x
          ≤ ∑ _x ∈ S.filter (fun p => ¬ t ≤ f p), t :=
            Finset.sum_le_sum fun x hx => (not_le.mp (Finset.mem_filter.mp hx).2).le
        _ = ((S.filter (fun p => ¬ t ≤ f p)).card : ℝ) * t := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (n : ℝ) * t := by
            apply mul_le_mul_of_nonneg_right _ ht
            exact_mod_cast (Finset.card_filter_le _ _).trans hSn
        _ = t * (n : ℝ) := mul_comm _ _
    have hhigh : t * (n : ℝ) ≤ ∑ p ∈ S.filter (fun p => t ≤ f p), f p := by linarith
    refine ⟨?_, hhigh⟩
    have hup : ∑ p ∈ S.filter (fun p => t ≤ f p), f p ≤
        ((S.filter (fun p => t ≤ f p)).card : ℝ) * (n : ℝ) := by
      calc ∑ p ∈ S.filter (fun p => t ≤ f p), f p
          ≤ ∑ _p ∈ S.filter (fun p => t ≤ f p), (n : ℝ) :=
            Finset.sum_le_sum fun x hx => hf x (Finset.mem_filter.mp hx).1
        _ = ((S.filter (fun p => t ≤ f p)).card : ℝ) * (n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    exact le_of_mul_le_mul_right (hhigh.trans hup) hn'
  intro H
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨by simp, ?_⟩
    have h0 : (0 : ℝ) ≤ ∑ p ∈ H, ((A.filter (fun L => p ∈ L)).card : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    simpa using h0
  · have hsumR : ∑ p ∈ S, ((A.filter (fun L => p ∈ L)).card : ℝ) = 4 * (A.card : ℝ) := by
      exact_mod_cast hsum
    obtain ⟨g1, g2⟩ := gen (fun p => ((A.filter (fun L => p ∈ L)).card : ℝ)) (2 * δ * (n : ℝ))
      (by positivity) hn (fun p hp => by exact_mod_cast (hdeg p hp).trans hSn)
      (by rw [hsumR]; nlinarith)
    refine ⟨g1, ?_⟩
    calc 2 * δ * (n : ℝ) ^ 2 = 2 * δ * (n : ℝ) * (n : ℝ) := by ring
      _ ≤ _ := g2

