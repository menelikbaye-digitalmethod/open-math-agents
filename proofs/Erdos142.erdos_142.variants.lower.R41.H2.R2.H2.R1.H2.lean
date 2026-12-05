import OMAReductions.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1
import Mathlib

/-!
# A translate of a progression-free set meets W in its average share

Step H2 of reduction R41.H2.R2.H2.R1 of Erdős 142 (reduction by @bennybuoy): for A, W ⊆ [1, N]
with A free of k-term progressions there is S ⊆ W free of k-term progressions with |A| |W| ≤ 2N
|S|. Elementary averaging.

Proof. among the 2N shifts σ, the sets B_σ of b in [1, N] with b + σ in A + N cover every point of
[1, N] exactly |A| times, so some B_σ ∩ W has at least |A| |W| / (2N) elements (lemma wavg with
the indicator weight of W). B_σ is a translate of a subset of A, so it and its part in W are
progression-free.
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). The lemma `wavg` is from my filing for step lower.R99.H1.R2.H2. `transfer` is new.
-/

section
namespace xl
open Erdos142 Finset
theorem Dp {k : ℕ} (hk : 2 ≤ k) (S : Set ℕ) :
    S.IsAPOfLengthFree k ↔ ∀ a d : ℕ, 0 < d → ¬ (∀ i < k, a + i * d ∈ S) := by
  constructor
  · intro h a d hd yW
    have hinj : Function.Injective (fun i : ℕ => a + i * d) := by
      intro i j hij
      have : i * d = j * d := by simpa using hij
      exact Nat.eq_of_mul_eq_mul_right hd this
    have E0 : Set.IsAPOfLength (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) (k : ℕ∞) := by
      refine ⟨a, d, ?_, ?_⟩
      · show Set.encard _ = _
        rw [Set.encard_coe_eq_coe_finsetCard, card_image_of_injective _ hinj, card_range]
      · ext x
        simp [smul_eq_mul]
    have uI : (((Finset.range k).image (fun i => a + i * d) : Finset ℕ) : Set ℕ) ⊆ S := by
      intro x hx
      simp only [coe_image, coe_range, Set.mem_image, Set.mem_Iio] at hx
      obtain ⟨i, hi, rfl⟩ := hx
      exact yW i hi
    have := h _ uI E0
    have : k ≤ 1 := by exact_mod_cast this
    omega
  · intro h t ht E0
    exfalso
    obtain ⟨a, d, fE, heq⟩ := E0
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd
      have : t = {a} := by
        rw [heq]
        ext x
        simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨n, -, rfl⟩
          rfl
        · rintro rfl
          exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
      rw [this] at fE
      simp at fE
      have : k = 1 := by exact_mod_cast fE.symm
      omega
    · apply h a d hd
      intro i hi
      apply ht
      rw [heq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
end xl
end

namespace OMAWeightedAvg2

open Finset

/-- Weighted averaging over the 2N shifts: for some shift σ the points b of [1, N] with
b + σ ∈ A + N carry at least an |A| / (2N) share of the total weight. -/
theorem wavg (N : ℕ) (A : Finset ℕ) (hN : 0 < N) (hA : A ⊆ Finset.Icc 1 N) (w : ℕ → ℝ) :
    ∃ (s t : ℕ) (B : Finset ℕ), B ⊆ Finset.Icc 1 N ∧
      (∀ b ∈ B, ∃ a ∈ A, b + s = a + t) ∧
      (A.card : ℝ) * (∑ n ∈ Finset.Icc 1 N, w n) ≤ (2 * (N : ℝ)) * ∑ b ∈ B, w b := by
  have key : ∀ b ∈ Finset.Icc 1 N,
      ((Finset.range (2 * N)).filter (fun σ => ∃ a ∈ A, b + σ = a + N)).card = A.card := by
    intro b hb
    have hbb := Finset.mem_Icc.mp hb
    apply Finset.card_bij (fun σ _ => b + σ - N)
    · intro σ hσ
      obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp hσ).2
      rw [show b + σ - N = a by omega]
      exact ha
    · intro σ hσ σ' hσ' h
      obtain ⟨a, ha, e⟩ := (Finset.mem_filter.mp hσ).2
      obtain ⟨a', ha', e'⟩ := (Finset.mem_filter.mp hσ').2
      have h' : b + σ - N = b + σ' - N := h
      omega
    · intro a ha
      have hab := Finset.mem_Icc.mp (hA ha)
      refine ⟨a + N - b, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, a, ha, by omega⟩
      · show b + (a + N - b) - N = a
        omega
  have hsum : ∑ σ ∈ Finset.range (2 * N),
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      = (A.card : ℝ) * ∑ b ∈ Finset.Icc 1 N, w b := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, key b hb, nsmul_eq_mul]
  by_contra h
  have hall : ∀ σ : ℕ, (2 * (N : ℝ)) *
      ∑ b ∈ (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N), w b
      < (A.card : ℝ) * ∑ n ∈ Finset.Icc 1 N, w n := by
    intro σ
    by_contra hσ
    exact h ⟨σ, N, (Finset.Icc 1 N).filter (fun b => ∃ a ∈ A, b + σ = a + N),
      Finset.filter_subset _ _, fun b hb => (Finset.mem_filter.mp hb).2, not_lt.mp hσ⟩
  have hlt := Finset.sum_lt_sum_of_nonempty (s := Finset.range (2 * N))
    (Finset.nonempty_range_iff.mpr (by omega)) (fun σ _ => hall σ)
  rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  push_cast at hlt
  exact lt_irrefl _ hlt

end OMAWeightedAvg2

namespace OMATransfer

/-- A progression-free A ⊆ [1, N] has a translate meeting W ⊆ [1, N] in at least
|A| |W| / (2N) points, and that intersection is progression-free. -/
theorem transfer (N k : ℕ) (A W : Finset ℕ) (hA : A ⊆ Finset.Icc 1 N) (hW : W ⊆ Finset.Icc 1 N)
    (hfree : (A : Set ℕ).IsAPOfLengthFree k) :
    ∃ S : Finset ℕ, S ⊆ W ∧ (S : Set ℕ).IsAPOfLengthFree k ∧
      A.card * W.card ≤ (2 * N) * S.card := by
  classical
  rcases Nat.eq_zero_or_pos N with h0 | hN
  · subst h0
    have hA0 : A = ∅ := Finset.subset_empty.mp (by simpa using hA)
    refine ⟨∅, Finset.empty_subset _, ?_, by simp [hA0]⟩
    intro T hT hAP
    exact hfree T (by
      intro x hx
      exact absurd (hT hx) (by simp)) hAP
  obtain ⟨s, t, B, hB, hBt, hineq⟩ :=
    OMAWeightedAvg2.wavg N A hN hA (fun n => if n ∈ W then (1 : ℝ) else 0)
  have e1 : ∑ n ∈ Finset.Icc 1 N, (if n ∈ W then (1 : ℝ) else 0) = (W.card : ℝ) := by
    rw [Finset.sum_boole]
    congr 2
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hW h, h⟩⟩
  have e2 : ∑ b ∈ B, (if b ∈ W then (1 : ℝ) else 0) = ((B.filter (fun b => b ∈ W)).card : ℝ) := by
    rw [Finset.sum_boole]
  rw [e1, e2] at hineq
  refine ⟨B.filter (fun b => b ∈ W), fun x hx => (Finset.mem_filter.mp hx).2, ?_, ?_⟩
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · intro T _ _
      exact_mod_cast (show k ≤ 1 by omega)
    · rw [xl.Dp hk] at hfree ⊢
      intro a d hd hall
      have hmem : ∀ i < k, a + i * d ∈ B := fun i hi =>
        (Finset.mem_filter.mp (Finset.mem_coe.mp (hall i hi))).1
      obtain ⟨e0, he0, e⟩ := hBt _ (hmem 0 (by omega))
      apply hfree e0 d hd
      intro i hi
      obtain ⟨ei, hei, e'⟩ := hBt _ (hmem i hi)
      have h1 : ei = e0 + i * d := by omega
      rw [← h1]
      exact Finset.mem_coe.mpr hei
  · exact_mod_cast hineq

end OMATransfer

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R41_H2_R2_H2_R1.H2 := by
  intro N k A W hA hW hfree
  exact OMATransfer.transfer N k A W hA hW hfree
