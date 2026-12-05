import OMAReductions.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R1
import Mathlib
namespace OMAProof84872H1
open EuclideanGeometry
open scoped Classical
theorem main : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R1.H1 := by
  intro ε hε S0 S1 S2 S3 G d01 d02 d03 d12 d13 d23 hG hGcard
  beta_reduce at hG ⊢
  obtain ⟨U, hU⟩ : ∃ U : Finset (ℝ × ℝ), U = S0 ∪ S1 ∪ S2 ∪ S3 := ⟨_, rfl⟩
  rw [← hU] at hGcard ⊢
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (U.card : ℝ) := ⟨_, rfl⟩
  rw [← hn] at hGcard ⊢
  have hn0 : 0 ≤ n := by rw [hn]; exact Nat.cast_nonneg _
  have hS0 : S0 ⊆ U := by rw [hU]; intro x hx; simp [hx]
  have hS1 : S1 ⊆ U := by rw [hU]; intro x hx; simp [hx]
  have hS2 : S2 ⊆ U := by rw [hU]; intro x hx; simp [hx]
  have hS3 : S3 ⊆ U := by rw [hU]; intro x hx; simp [hx]
  let GX : Finset (ℝ × ℝ) → Finset (ℝ × ℝ) :=
    fun X => G.filter (fun l => ∀ p ∈ U, (p.2 = l.1 * p.1 + l.2) → p ∈ X)
  have hGXU : GX U = G := by
    apply Finset.filter_true_of_mem
    intro l _ p hp _; exact hp
  let c0 : ℝ := (G.card : ℝ) - (ε / 2) * n * n
  let s := U.powerset.filter (fun X => c0 ≤ ((GX X).card : ℝ) - (ε / 2) * n * X.card)
  have hUs : U ∈ s := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (le_refl _), ?_⟩
    rw [hGXU, ← hn]
  obtain ⟨X, hXs, hmin⟩ := Finset.exists_min_image s Finset.card ⟨U, hUs⟩
  obtain ⟨hXU', hXΦ⟩ := Finset.mem_filter.mp hXs
  have hXU : X ⊆ U := Finset.mem_powerset.mp hXU'
  have hc0 : (ε / 2) * n ^ 2 ≤ c0 := by
    show (ε / 2) * n ^ 2 ≤ (G.card : ℝ) - (ε / 2) * n * n
    nlinarith
  have hGX_big : (ε / 2) * n ^ 2 ≤ ((GX X).card : ℝ) := by
    have : 0 ≤ (ε / 2) * n * (X.card : ℝ) := by positivity
    linarith
  -- edge property
  have hedge : ∀ l ∈ GX X, ∀ S : Finset (ℝ × ℝ), S ⊆ U →
      (S.filter (fun x => x ∈ X)).filter (fun x : ℝ × ℝ => x.2 = l.1 * x.1 + l.2) = S.filter (fun x : ℝ × ℝ => x.2 = l.1 * x.1 + l.2) := by
    intro l hl S hSU
    have hl' := (Finset.mem_filter.mp hl).2
    rw [Finset.filter_filter]
    apply Finset.filter_congr
    intro p hp
    constructor
    · intro h; exact h.2
    · intro h; exact ⟨hl' p (hSU hp) h, h⟩
  refine ⟨S0.filter (fun x => x ∈ X), S1.filter (fun x => x ∈ X),
    S2.filter (fun x => x ∈ X), S3.filter (fun x => x ∈ X), GX X,
    Finset.filter_subset _ _, Finset.filter_subset _ _, Finset.filter_subset _ _,
    Finset.filter_subset _ _, Finset.filter_subset _ _, hGX_big, ?_, ?_⟩
  · intro l hl
    have hlG : l ∈ G := (Finset.mem_filter.mp hl).1
    obtain ⟨e0, e1, e2, e3⟩ := hG l hlG
    rw [hedge l hl S0 hS0, hedge l hl S1 hS1, hedge l hl S2 hS2, hedge l hl S3 hS3]
    exact ⟨e0, e1, e2, e3⟩
  · intro q hq
    have hqX : q ∈ X := by
      simp only [Finset.mem_union, Finset.mem_filter] at hq
      rcases hq with ((h | h) | h) | h <;> exact h.2
    have hqU : q ∈ U := hXU hqX
    by_contra hdeg
    push_neg at hdeg
    have hsub : (GX X).filter (fun l => ¬ (q.2 = l.1 * q.1 + l.2)) ⊆ GX (X.erase q) := by
      intro l hl
      obtain ⟨hl1, hl2⟩ := Finset.mem_filter.mp hl
      obtain ⟨hlG, hlX⟩ := Finset.mem_filter.mp hl1
      refine Finset.mem_filter.mpr ⟨hlG, fun p hp hinc => ?_⟩
      refine Finset.mem_erase.mpr ⟨?_, hlX p hp hinc⟩
      rintro rfl; exact hl2 hinc
    have hsplit : ((GX X).filter (fun l => (q.2 = l.1 * q.1 + l.2))).card +
        ((GX X).filter (fun l => ¬ (q.2 = l.1 * q.1 + l.2))).card = (GX X).card :=
      Finset.card_filter_add_card_filter_not _
    have hcard1 : (((GX X).filter (fun l => ¬ (q.2 = l.1 * q.1 + l.2))).card : ℝ) ≤ (GX (X.erase q)).card := by
      exact_mod_cast Finset.card_le_card hsub
    have hsplitR : (((GX X).filter (fun l => (q.2 = l.1 * q.1 + l.2))).card : ℝ) +
        (((GX X).filter (fun l => ¬ (q.2 = l.1 * q.1 + l.2))).card : ℝ) = ((GX X).card : ℝ) := by
      exact_mod_cast hsplit
    have hXe : ((X.erase q).card : ℝ) = (X.card : ℝ) - 1 := by
      rw [Finset.card_erase_of_mem hqX]
      have : 1 ≤ X.card := Finset.card_pos.mpr ⟨q, hqX⟩
      push_cast [this]; ring
    have hmem : X.erase q ∈ s := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        ((Finset.erase_subset q X).trans hXU), ?_⟩
      rw [hXe]
      nlinarith
    have := hmin _ hmem
    rw [Finset.card_erase_of_mem hqX] at this
    have : 1 ≤ X.card := Finset.card_pos.mpr ⟨q, hqX⟩
    omega

end OMAProof84872H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R4_H2_R1_H2_R1.H1 := OMAProof84872H1.main
