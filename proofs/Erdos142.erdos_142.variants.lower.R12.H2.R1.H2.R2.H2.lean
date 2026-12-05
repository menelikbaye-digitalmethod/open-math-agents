import OMAReductions.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2
import Mathlib

/-!
# Embedding [1, N] into ZMod (q + 1) keeps progression-free sets

Step H2 of reduction R12.H2.R1.H2.R2 of Erdős 142 (reduction by @bennybuoy): for k ≥ 3 and 2N < q
+ 1, the largest k-progression-free subset of [1, N] is no larger than the largest
k-progression-free subset of ZMod (q + 1). An elementary transfer lemma.

Proof. let t ⊆ [1, N] be progression-free; reduction mod q + 1 is injective on it. If its image
contained a progression a + i d, i < k, then d ≠ 0 and the representatives x_i in [1, N] satisfy
x_{i+2} + x_i ≡ 2 x_{i+1} with both sides at most 2N < q + 1, hence with equality. So the x_i form
an integer progression (lemma lin) with nonzero step, and read forwards or backwards it is a
progression of positive step inside t.
-/

/-
Borrowed code: the lemma `xl.Dp` below (a set is progression-free exactly when there are no a and
d > 0 with a + i d in the set for all i < k) is taken unchanged from the merged proof of step
lower.R1.H2.R1.H2 in this repository (first submitted by @adammcarter, current shorter version by
@weizj99). Everything after it is new.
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

namespace OMAEmbed

/-- A sequence with vanishing second differences is an arithmetic progression. -/
theorem lin (k : ℕ) (x : ℕ → ℕ) (hstep : ∀ i, i + 2 < k → x (i + 2) + x i = 2 * x (i + 1)) :
    (x 0 < x 1 → ∀ i < k, x i = x 0 + i * (x 1 - x 0)) ∧
    (x 1 < x 0 → ∀ i < k, x i + i * (x 0 - x 1) = x 0) := by
  constructor
  · intro h
    have hall : ∀ n, n + 1 < k → x n = x 0 + n * (x 1 - x 0) ∧
        x (n + 1) = x 0 + (n + 1) * (x 1 - x 0) := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        simp only [zero_add, one_mul]
        omega
      | succ n ih =>
        intro hn
        obtain ⟨p1, p2⟩ := ih (by omega)
        refine ⟨p2, ?_⟩
        have hs : x (n + 1 + 1) + x n = 2 * x (n + 1) := hstep n hn
        have r1 : (n + 1) * (x 1 - x 0) = n * (x 1 - x 0) + (x 1 - x 0) := by ring
        have r2 : (n + 1 + 1) * (x 1 - x 0) = n * (x 1 - x 0) + (x 1 - x 0) + (x 1 - x 0) := by
          ring
        omega
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact (hall n hi).2
  · intro h
    have hall : ∀ n, n + 1 < k → x n + n * (x 0 - x 1) = x 0 ∧
        x (n + 1) + (n + 1) * (x 0 - x 1) = x 0 := by
      intro n
      induction n with
      | zero =>
        intro _
        refine ⟨by simp, ?_⟩
        simp only [zero_add, one_mul]
        omega
      | succ n ih =>
        intro hn
        obtain ⟨p1, p2⟩ := ih (by omega)
        refine ⟨p2, ?_⟩
        have hs : x (n + 1 + 1) + x n = 2 * x (n + 1) := hstep n hn
        have r1 : (n + 1) * (x 0 - x 1) = n * (x 0 - x 1) + (x 0 - x 1) := by ring
        have r2 : (n + 1 + 1) * (x 0 - x 1) = n * (x 0 - x 1) + (x 0 - x 1) + (x 0 - x 1) := by
          ring
        omega
    intro i hi
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
      exact (hall n hi).2

/-- For 2N < q + 1 the reduction map [1, N] → ZMod (q + 1) sends progression-free sets to
progression-free sets of the same size. -/
theorem embed (k N q : ℕ) (hk : 3 ≤ k) (hq : 2 * N < q + 1) :
    (Finset.Icc 1 N).maxAPFreeCard k ≤ (Finset.univ : Finset (ZMod (q + 1))).maxAPFreeCard k := by
  classical
  unfold Finset.maxAPFreeCard
  apply Finset.sup_le
  intro t ht
  rw [Finset.mem_filter, Finset.mem_powerset] at ht
  obtain ⟨htN, htfree⟩ := ht
  rw [xl.Dp (by omega)] at htfree
  have hinj : Set.InjOn (fun x : ℕ => (x : ZMod (q + 1))) (t : Set ℕ) := by
    intro x hx y hy hxy
    have hx' := Finset.mem_Icc.mp (htN (Finset.mem_coe.mp hx))
    have hy' := Finset.mem_Icc.mp (htN (Finset.mem_coe.mp hy))
    have h := (ZMod.natCast_eq_natCast_iff' x y (q + 1)).mp hxy
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  rw [← Finset.card_image_of_injOn hinj]
  apply Finset.le_sup (f := Finset.card)
  rw [Finset.mem_filter, Finset.mem_powerset]
  refine ⟨Finset.subset_univ _, ?_⟩
  intro T hT hAP
  exfalso
  obtain ⟨a, d, hcard, hTeq⟩ := hAP
  have hd : d ≠ 0 := by
    rintro rfl
    have hT1 : T = {a} := by
      rw [hTeq]
      ext x
      simp only [smul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨n, -, rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (by omega : 0 < k), rfl⟩
    rw [hT1] at hcard
    simp at hcard
    have h1 : k = 1 := by exact_mod_cast hcard.symm
    omega
  have hval : ∀ i : ℕ, i < k → (a + i • d).val ∈ t := by
    intro i hi
    have hmem : a + i • d ∈ T := by
      rw [hTeq]
      exact ⟨i, by exact_mod_cast hi, rfl⟩
    obtain ⟨y, hy, hye⟩ := Finset.mem_image.mp (Finset.mem_coe.mp (hT hmem))
    have hy' := Finset.mem_Icc.mp (htN hy)
    have hye' : (y : ZMod (q + 1)) = a + i • d := hye
    have h1 : (a + i • d).val = y := by
      rw [← hye']
      exact ZMod.val_natCast_of_lt (by omega)
    rw [h1]
    exact hy
  have hcast : ∀ i : ℕ, (((a + i • d).val : ℕ) : ZMod (q + 1)) = a + i • d :=
    fun i => ZMod.natCast_zmod_val _
  have hbd : ∀ i < k, 1 ≤ (a + i • d).val ∧ (a + i • d).val ≤ N :=
    fun i hi => Finset.mem_Icc.mp (htN (hval i hi))
  have hstep : ∀ i, i + 2 < k →
      (a + (i + 2) • d).val + (a + i • d).val = 2 * (a + (i + 1) • d).val := by
    intro i hi
    have h1 := hbd i (by omega)
    have h2 := hbd (i + 1) (by omega)
    have h3 := hbd (i + 2) hi
    have hc : (((a + (i + 2) • d).val + (a + i • d).val : ℕ) : ZMod (q + 1))
        = ((2 * (a + (i + 1) • d).val : ℕ) : ZMod (q + 1)) := by
      rw [Nat.cast_add, Nat.cast_mul, hcast (i + 2), hcast i, hcast (i + 1)]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    have h := (ZMod.natCast_eq_natCast_iff' _ _ (q + 1)).mp hc
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h
    exact h
  obtain ⟨x, hx⟩ : ∃ x : ℕ → ℕ, ∀ i, x i = (a + i • d).val :=
    ⟨fun i => (a + i • d).val, fun i => rfl⟩
  have hxmem : ∀ i < k, x i ∈ t := fun i hi => by
    rw [hx]
    exact hval i hi
  have hxstep : ∀ i, i + 2 < k → x (i + 2) + x i = 2 * x (i + 1) := fun i hi => by
    rw [hx, hx, hx]
    exact hstep i hi
  obtain ⟨L1, L2⟩ := lin k x hxstep
  rcases lt_trichotomy (x 0) (x 1) with h | h | h
  · apply htfree (x 0) (x 1 - x 0) (by omega)
    intro i hi
    rw [← L1 h i hi]
    exact Finset.mem_coe.mpr (hxmem i hi)
  · rw [hx, hx] at h
    have h1 := ZMod.val_injective (q + 1) h
    simp at h1
    exact hd h1
  · apply htfree (x (k - 1)) (x 0 - x 1) (by omega)
    intro i hi
    have e1 := L2 h (k - 1) (by omega)
    have e2 := L2 h (k - 1 - i) (by omega)
    have e3 : (k - 1) * (x 0 - x 1) = (k - 1 - i) * (x 0 - x 1) + i * (x 0 - x 1) := by
      rw [← Nat.add_mul]
      congr 1
      omega
    have e4 : x (k - 1) + i * (x 0 - x 1) = x (k - 1 - i) := by omega
    rw [e4]
    exact Finset.mem_coe.mpr (hxmem (k - 1 - i) (by omega))

end OMAEmbed

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R12_H2_R1_H2_R2.H2 := by
  intro k N q hk hq
  exact OMAEmbed.embed k N q hk hq
