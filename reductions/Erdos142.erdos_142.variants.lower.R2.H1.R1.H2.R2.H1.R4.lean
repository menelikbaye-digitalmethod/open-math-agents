import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R4 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1
-- Credit: @midnitefox

/-! Incidence and size conditions for a four-free witness at an arbitrary interval
length. The witness may lose a power of the three-term density in cardinality.
The analytic step is an all-scale consequence of the discrete extraction bound
of Pohoata and Roche-Newton, Proposition 6.7. This extends the exact-extremizer
first-crossing test proposed by @M3r1al in PR #43305. The finite analytic child
has a checked proof; the geometric child is open. The interval bounds use the
first-crossing proof in PR #43156, following @Mapika, PR #37548. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4

open Erdos142 Filter Real
open OMA.R_Erdos142_erdos_142_variants_lower_R2

/-- Large four-free witnesses with a tradeoff between retained size and midpoint incidence. -/
def H1 : Prop :=
  ∃ η α K : ℝ, 0 ≤ η ∧ 0 ≤ α ∧ η+2*sqrt (2*α) < 1/2 ∧ 0 < K ∧
    ∀ᶠ n : ℕ in atTop, ∃ A : Finset ℕ, A.Nonempty ∧ A ⊆ Finset.Icc 1 n ∧
      (A : Set ℕ).IsAPOfLengthFree 4 ∧ (r 4 n : ℝ)*(((r 3 n : ℝ)/n))^η ≤ K*A.card ∧
      (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)) ≤ (2:ℝ)^(α*(logb 2 (1/((r 3 n : ℝ)/n)))^2)

/-- A finite size estimate for any subset meeting the incidence constraint. -/
def H2 : Prop :=
  ∃ L : ℝ, 0 < L ∧ ∀ n : ℕ, 0 < n → ∀ A : Finset ℕ, A.Nonempty →
    A ⊆ Finset.Icc 1 n → ∀ α : ℝ, 0 ≤ α →
    (max (2:ℝ) (((((A ×ˢ A).filter (fun (u,v) => ∃ w ∈ A, u+v=2*w)).card : ℝ)) / A.card)) ≤ (2:ℝ)^(α*(logb 2 (1/((r 3 n : ℝ)/n)))^2) →
    (A.card : ℝ) ≤ L*n*(((r 3 n : ℝ)/n))^(1-2*sqrt (2*α))

theorem r_le_length (k n : ℕ) : r k n ≤ n := by
  apply csSup_le'
  rintro _ ⟨S,h,_,rfl⟩
  simpa using Finset.card_le_card h

theorem r3_positive {n : ℕ} (hn : 0<n) : 0<r 3 n := by
  have hs : ({1} : Finset ℕ) ⊆ Finset.Icc 1 n := by simpa using (show 1≤n by omega)
  have hf := OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1.free_of_noAP
    (V := {1}) (by decide : 1<3) (by
      rintro ⟨a,d,hd,h⟩
      have := h 0 (by decide)
      have := h 1 (by decide)
      simp_all <;> omega)
  have hp : 1 ≤ r 3 n := by simpa using card_le_maxCard hs hf
  omega

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1 := by
  rintro ⟨η,α,K,hη,hα,hgain,hK,cores⟩ ⟨L,hL,bound⟩
  let s := 2*sqrt (2*α)
  refine ⟨1-s-η,K*L,by dsimp [s]; linarith, mul_pos hK hL,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℕ),cores] with n hn core
  obtain ⟨A,ha,hA,_,hsize,hcount⟩ := core
  have hρ : 0 < ((r 3 n : ℝ)/n) := div_pos (by exact_mod_cast r3_positive hn) (by exact_mod_cast hn)
  have hupper : (A.card:ℝ) ≤ L*n*(((r 3 n : ℝ)/n))^(1-s) := bound n hn A ha hA α hα hcount
  have hproduct : (r 4 n : ℝ)*(((r 3 n : ℝ)/n))^η ≤ ((K*L)*n*(((r 3 n : ℝ)/n))^(1-s-η))*(((r 3 n : ℝ)/n))^η := calc
    _ ≤ K*A.card := hsize
    _ ≤ K*(L*n*(((r 3 n : ℝ)/n))^(1-s)) := mul_le_mul_of_nonneg_left hupper hK.le
    _ = _ := by
      rw [mul_assoc ((K*L)*n) _ _, ← Real.rpow_add hρ, sub_add_cancel]
      ring
  exact le_of_mul_le_mul_right hproduct (Real.rpow_pos_of_pos hρ _)

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R4
