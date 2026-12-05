import OMAReductions.R_Erdos101_erdos_101_R22_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R22.H2.R2.H1: a family F of at least eps |S| ^ 2 four-element subsets of S
-- has a subfamily Q of at least eps |S| ^ 2 / 2 members inside a set W of points, each lying in at
-- least eps |S| / 2 members of Q. With theta = eps |S| / 2, among the sets X of points whose removal,
-- together with every member containing one of them, keeps at least |F| - theta |X| members, take
-- one of largest size and put W = S \ X. At least |F| - theta |S| = eps |S| ^ 2 / 2 members remain,
-- each inside W, and a point of W in fewer than theta of them could be added to X.

namespace OMAStepE101PeelHyper

open Finset EuclideanGeometry

/-- Peeling points, where removing a point also removes every element related to it. -/
theorem peelR {T V : Type*} [DecidableEq V] (R : T → V → Prop) [∀ t v, Decidable (R t v)]
    (θ : ℝ) (hθ : 0 ≤ θ) (E : Finset T) (Y : Finset V) :
    ∃ X ⊆ Y, (E.card : ℝ) - θ * Y.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card ∧
      ∀ v ∈ Y \ X,
        θ ≤ (((E.filter (fun t => ∀ v ∈ X, ¬ R t v)).filter (fun t => R t v)).card : ℝ) := by
  have h0 : (∅ : Finset V) ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
      (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
    refine mem_filter.mpr ⟨empty_mem_powerset _, ?_⟩
    have hk : E.filter (fun t => ∀ v ∈ (∅ : Finset V), ¬ R t v) = E :=
      filter_true_of_mem (fun t _ v hv => absurd hv (notMem_empty v))
    rw [hk, card_empty, Nat.cast_zero, mul_zero, sub_zero]
  obtain ⟨X, hXm, hmax⟩ := exists_max_image (Y.powerset.filter (fun X =>
      (E.card : ℝ) - θ * X.card ≤ (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card)) card ⟨∅, h0⟩
  obtain ⟨hXY, hXg⟩ := mem_filter.mp hXm
  rw [mem_powerset] at hXY
  refine ⟨X, hXY, ?_, ?_⟩
  · have hXc : (X.card : ℝ) ≤ Y.card := by exact_mod_cast card_le_card hXY
    have := mul_le_mul_of_nonneg_left hXc hθ
    linarith
  · intro v hv
    by_contra hlt
    push_neg at hlt
    obtain ⟨hvY, hvX⟩ := mem_sdiff.mp hv
    have hins : E.filter (fun t => ∀ w ∈ insert v X, ¬ R t w) =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v) := by
      ext t
      simp only [mem_filter, mem_insert, forall_eq_or_imp]
      tauto
    have hsplit := card_filter_add_card_filter_not
      (s := E.filter (fun t => ∀ w ∈ X, ¬ R t w)) (p := fun t => R t v)
    have hsplitR : (((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => R t v)).card : ℝ) +
        ((E.filter (fun t => ∀ w ∈ X, ¬ R t w)).filter (fun t => ¬ R t v)).card =
        (E.filter (fun t => ∀ w ∈ X, ¬ R t w)).card := by exact_mod_cast hsplit
    have hgood' : insert v X ∈ Y.powerset.filter (fun X => (E.card : ℝ) - θ * X.card ≤
        (E.filter (fun t => ∀ v ∈ X, ¬ R t v)).card) := by
      refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hvY hXY), ?_⟩
      rw [hins, card_insert_of_notMem hvX]
      push_cast
      linarith
    have hle := hmax _ hgood'
    rw [card_insert_of_notMem hvX] at hle
    omega

end OMAStepE101PeelHyper

open EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R22_H2_R2.H1 := by
  intro ε hε S F hF hFc
  obtain ⟨X, hXS, hcard, hdeg⟩ := OMAStepE101PeelHyper.peelR
    (fun (e : Finset ℝ²) (v : ℝ²) => v ∈ e) (ε / 2 * S.card) (by positivity) F S
  refine ⟨S \ X, F.filter (fun e => ∀ v ∈ X, ¬ v ∈ e), Finset.sdiff_subset,
    Finset.filter_subset _ _, ?_, ?_, fun p hp => hdeg p hp⟩
  · intro e he v hv
    obtain ⟨heF, heX⟩ := Finset.mem_filter.mp he
    exact Finset.mem_sdiff.mpr ⟨(Finset.mem_powersetCard.mp (hF heF)).1 hv, fun h => heX v h hv⟩
  · nlinarith
