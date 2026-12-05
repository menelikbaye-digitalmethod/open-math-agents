import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2
import Mathlib

/-!
# Density-to-Ramsey pigeonhole reduction for multicolor van der Waerden bounds (k >= 4)

Reduces the multicolor van der Waerden bound for all `k >= 4`
  `exp (c * (log N) ^ ε) ≤ B * q`
to stretched-exponential AP-free density bounds
  `r k N ≤ C * N * exp (-c * (log N) ^ ε)`,
split into `k = 4` (`H1`) and `k >= 5` (`H2`), via color-class pigeonhole on `[1, N]`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1

open Erdos142 Filter Real

/-- Stretched-exponential 4-AP-free extremal density bound. -/
def H1 : Prop :=
  ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 2 ≤ N → (r 4 N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

/-- Stretched-exponential k-AP-free extremal density bound for all `k >= 5`. -/
def H2 : Prop :=
  ∀ k : ℕ, 5 ≤ k → ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
    ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)

lemma apFree_iff {A : Set ℕ} {k : ℕ} (hk : 1 < k) :
    A.IsAPOfLengthFree k ↔ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k, a + i * d ∈ A := by
  have hk' : (1 : ℕ∞) < (k : ℕ∞) := by exact_mod_cast hk
  constructor
  · rintro hA ⟨a, d, hd, hterms⟩
    let f (i : ℕ) := a + i * d
    let T := (Finset.range k).image f
    have hf : Function.Injective f := fun i j hij =>
      Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel hij)
    have hT : ((T : Finset ℕ) : Set ℕ) = {a + n • d | (n : ℕ) (_ : n < (k : ℕ∞))} := by
      ext x; simp [T, f]
    have hcard : T.card = k := by simp [T, Finset.card_image_of_injective _ hf]
    have hsub : (T : Set ℕ) ⊆ A := by
      intro x hx
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
      exact hterms i (Finset.mem_range.mp hi)
    exact hk'.not_ge (hA _ hsub ⟨a, d, by simp [hcard], hT⟩)
  · intro hno T hsub hT
    obtain ⟨a, d, hcard, hterms⟩ := hT
    have hmem (i : ℕ) (hi : i < k) : a + i * d ∈ T := by
      rw [hterms]; exact ⟨i, by exact_mod_cast hi, by simp⟩
    have hd : 0 < d := by
      by_contra! h
      have he : d = 0 := Nat.eq_zero_of_le_zero h
      have hs : T = {a} := by
        apply Set.Subset.antisymm
        · rw [hterms, he]; rintro _ ⟨i, -, rfl⟩; simp
        · apply Set.singleton_subset_iff.mpr; simpa using hmem 0 (by omega)
      rw [hs] at hcard; exact hk'.ne (by simpa using hcard)
    exact (hno ⟨a, d, hd, fun i hi => hsub (hmem i hi)⟩).elim

lemma vdw_of_density {k : ℕ} (hk : 1 < k)
    (hdens : ∃ C c ε : ℝ, 0 < C ∧ 0 < c ∧ 0 < ε ∧
      ∀ N : ℕ, 2 ≤ N → (r k N : ℝ) ≤ C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) :
    ∃ B c ε : ℝ, 0 < B ∧ 0 < c ∧ 0 < ε ∧
      ∀ N q : ℕ, 2 ≤ N → ∀ f : ℕ → ℕ, (∀ x ∈ Finset.Icc 1 N, f x < q) →
        (¬ ∃ a d : ℕ, 0 < d ∧ ∀ i < k,
          a + i * d ∈ Finset.Icc 1 N ∧ f (a + i * d) = f a) →
        exp (c * log (N : ℝ) ^ ε) ≤ B * q := by
  classical
  obtain ⟨C, c, ε, hC, hc, hε, hbound⟩ := hdens
  refine ⟨C, c, ε, hC, hc, hε, fun N q hN f hfq hno => ?_⟩
  have hcov : Finset.Icc 1 N ⊆ (Finset.range q).biUnion (fun col =>
      (Finset.Icc 1 N).filter (fun x => f x = col)) := by
    intro x hx
    exact Finset.mem_biUnion.mpr ⟨f x, Finset.mem_range.mpr (hfq x hx),
      Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
  have hcol_le : ∀ col ∈ Finset.range q,
      ((Finset.Icc 1 N).filter (fun x => f x = col)).card ≤ r k N := by
    intro col _
    let S := (Finset.Icc 1 N).filter (fun x => f x = col)
    have hSfree : (S : Set ℕ).IsAPOfLengthFree k := by
      rw [apFree_iff hk]
      rintro ⟨a, d, hd, hmem⟩
      refine hno ⟨a, d, hd, fun i hi => ?_⟩
      have hsi := Finset.mem_filter.mp (hmem i hi)
      have hs0 : a ∈ Finset.Icc 1 N ∧ f a = col := by simpa using Finset.mem_filter.mp (hmem 0 (by omega))
      exact ⟨hsi.1, hsi.2.trans hs0.2.symm⟩
    unfold r Set.IsAPOfLengthFree.maxCard
    refine le_csSup ?_ ⟨S, Finset.filter_subset _ _, hSfree, rfl⟩
    refine ⟨N, ?_⟩
    rintro _ ⟨U, hU, -, rfl⟩
    simpa using Finset.card_le_card hU
  have hN_le : N ≤ q * r k N := by
    calc
      N = (Finset.Icc 1 N).card := by simp
      _ ≤ ((Finset.range q).biUnion (fun col =>
            (Finset.Icc 1 N).filter (fun x => f x = col))).card := Finset.card_le_card hcov
      _ ≤ ∑ col ∈ Finset.range q, ((Finset.Icc 1 N).filter (fun x => f x = col)).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _col ∈ Finset.range q, r k N := Finset.sum_le_sum hcol_le
      _ = q * r k N := by simp
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN_leR : (N : ℝ) ≤ (q : ℝ) * (r k N : ℝ) := by exact_mod_cast hN_le
  have hbr := hbound N hN
  have h1 : (N : ℝ) ≤ (q : ℝ) * (C * (N : ℝ) * exp (-c * log (N : ℝ) ^ ε)) :=
    hN_leR.trans (mul_le_mul_of_nonneg_left hbr (Nat.cast_nonneg q))
  have h2 : 1 ≤ C * (q : ℝ) * exp (-c * log (N : ℝ) ^ ε) := by
    have hmul : (N : ℝ) * 1 ≤ (N : ℝ) * (C * (q : ℝ) * exp (-c * log (N : ℝ) ^ ε)) := by linarith
    exact le_of_mul_le_mul_left hmul hN_pos
  have hexp_pos : 0 < exp (c * log (N : ℝ) ^ ε) := exp_pos _
  have hmul := mul_le_mul_of_nonneg_right h2 hexp_pos.le
  have hcancel : exp (-c * log (N : ℝ) ^ ε) * exp (c * log (N : ℝ) ^ ε) = 1 := by
    rw [← exp_add]
    simp
  linarith [show C * (q : ℝ) * exp (-c * log (N : ℝ) ^ ε) * exp (c * log (N : ℝ) ^ ε) = C * (q : ℝ) by
    rw [mul_assoc, hcancel, mul_one]]

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2.H1 := by
  intro h4 h5 k hk
  rcases eq_or_lt_of_le hk with rfl | hk5
  · exact vdw_of_density (by decide) h4
  · exact vdw_of_density (by omega) (h5 k hk5)

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R1
