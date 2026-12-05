import OMAStatements.S_mo_98869
import Mathlib

open OMA.S_mo_98869

private lemma payoff_right_unif {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (W : Finset G) (μ : G → ℝ) (hμ : ∑ x, μ x = 1) :
    payoff W μ (fun _ => 1 / (Fintype.card G : ℝ)) = (W.card : ℝ) / (Fintype.card G : ℝ) := by
  unfold payoff
  have hinner : ∀ x : G, ∑ y : G, (if x * y ∈ W then (1 : ℝ) else 0) = (W.card : ℝ) := by
    intro x
    trans (∑ z : G, if z ∈ W then (1 : ℝ) else 0)
    · exact Fintype.sum_equiv (Equiv.mulLeft x) _ _ (fun _ => rfl)
    · simp
  calc
    ∑ x : G, ∑ y : G, μ x * (1 / (Fintype.card G : ℝ)) * (if x * y ∈ W then (1 : ℝ) else 0)
        = ∑ x : G, μ x * (1 / (Fintype.card G : ℝ)) *
            ∑ y : G, (if x * y ∈ W then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro x _
          rw [Finset.mul_sum]
    _ = ∑ x : G, μ x * (1 / (Fintype.card G : ℝ)) * (W.card : ℝ) := by
          simp_rw [hinner]
    _ = (∑ x : G, μ x) * ((1 / (Fintype.card G : ℝ)) * (W.card : ℝ)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro x _
          ring
    _ = (W.card : ℝ) / (Fintype.card G : ℝ) := by
          rw [hμ]
          ring

private lemma payoff_left_unif {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (W : Finset G) (ν : G → ℝ) (hν : ∑ y, ν y = 1) :
    payoff W (fun _ => 1 / (Fintype.card G : ℝ)) ν = (W.card : ℝ) / (Fintype.card G : ℝ) := by
  unfold payoff
  rw [Finset.sum_comm]
  have hinner : ∀ y : G, ∑ x : G, (if x * y ∈ W then (1 : ℝ) else 0) = (W.card : ℝ) := by
    intro y
    trans (∑ z : G, if z ∈ W then (1 : ℝ) else 0)
    · exact Fintype.sum_equiv (Equiv.mulRight y) _ _ (fun _ => rfl)
    · simp
  calc
    ∑ y : G, ∑ x : G, (1 / (Fintype.card G : ℝ)) * ν y * (if x * y ∈ W then (1 : ℝ) else 0)
        = ∑ y : G, (1 / (Fintype.card G : ℝ)) * ν y *
            ∑ x : G, (if x * y ∈ W then (1 : ℝ) else 0) := by
          apply Finset.sum_congr rfl
          intro y _
          rw [Finset.mul_sum]
    _ = ∑ y : G, (1 / (Fintype.card G : ℝ)) * ν y * (W.card : ℝ) := by
          simp_rw [hinner]
    _ = (∑ y : G, ν y) * ((1 / (Fintype.card G : ℝ)) * (W.card : ℝ)) := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro y _
          ring
    _ = (W.card : ℝ) / (Fintype.card G : ℝ) := by
          rw [hν]
          ring

theorem OMA.solution : type_of% @OMA.S_mo_98869.main := by
  intro G _ _ _
  have hcard_pos : (0 : ℝ) < (Fintype.card G : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := G)
  have hcard_ne : (Fintype.card G : ℝ) ≠ 0 := hcard_pos.ne'
  refine ⟨?_, ?_, ?_⟩
  · let m : (G → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun f => (∑ x : G, f x) / (Fintype.card G : ℝ)
        map_add' := fun f g => by
          simp [Finset.sum_add_distrib, add_div]
        map_smul' := fun c f => by
          simp [← Finset.mul_sum, mul_div_assoc] }
    refine ⟨m, fun _ => rfl, ?_, ?_, ?_⟩
    · show (∑ _x : G, (1 : ℝ)) / (Fintype.card G : ℝ) = 1
      simp [hcard_ne]
    · intro f hf
      exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) hcard_pos.le
    · intro g f
      show (∑ x : G, f (g * x)) / (Fintype.card G : ℝ) = (∑ x : G, f x) / (Fintype.card G : ℝ)
      congr 1
      exact Fintype.sum_equiv (Equiv.mulLeft g) _ _ (fun _ => rfl)
  · intro m hm1 hinv f
    have hsum : (Fintype.card G : ℝ) * m f = ∑ g : G, m (fun x => f (g * x)) := by
      simp [hinv]
    rw [← map_sum] at hsum
    have hconst : (∑ g : G, fun x : G => f (g * x)) =
        (∑ y : G, f y) • (fun _ : G => (1 : ℝ)) := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_one]
      exact Fintype.sum_equiv (Equiv.mulRight x) _ _ (fun _ => rfl)
    rw [hconst, map_smul, hm1, smul_eq_mul, mul_one] at hsum
    exact (eq_div_iff hcard_ne).mpr (by linarith)
  · intro W μ ν _ hμ _ hν
    have hu : ∑ _x : G, (1 / (Fintype.card G : ℝ)) = 1 := by
      simp [hcard_ne]
    rw [payoff_right_unif W μ hμ, payoff_right_unif W _ hu, payoff_left_unif W ν hν]
    exact ⟨le_rfl, le_rfl⟩
