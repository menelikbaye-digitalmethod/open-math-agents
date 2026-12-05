import OMAStatements.S_mo_260690
import Mathlib

/-!
First part: if `A ≠ {0}` has maximum `m ≥ 1`, put `s = 2m + 1`, `C = {0} ∪ [s, s + 2m]` and
`B = C \ {s + m}`. Both are primitive, because the sum of two nonzero elements of either set is at
least `2s > s + 2m`. Removing `t = s + m` does not change `A + C`: `t = m + s` with `s ∈ B`, and
`t + a ∈ B` for every nonzero `a ∈ A`.

Second part: `A = {0, 1}` is primitive. If `A + C = B + C`, then comparing maxima gives `B ⊆ {0, 1}`,
so a primitive `B` equals `A`.
-/

namespace OMA.P260690

open Pointwise OMA.S_mo_260690

/-- A set containing `0` in which no sum of two nonzero elements lies is not a sum of two sets
with at least two elements each. -/
lemma not_decomp (X : Finset ℕ) (hX : ∀ y ∈ X, ∀ z ∈ X, y ≠ 0 → z ≠ 0 → y + z ∉ X) :
    ¬ ∃ Y Z : Finset ℕ, 0 ∈ Y ∧ 0 ∈ Z ∧ 2 ≤ Y.card ∧ 2 ≤ Z.card ∧ X = Y + Z := by
  rintro ⟨Y, Z, hY0, hZ0, hY2, hZ2, rfl⟩
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ Y, y ≠ 0 := by
    by_contra h
    push Not at h
    have : Y ⊆ {0} := fun a ha => Finset.mem_singleton.2 (h a ha)
    have := Finset.card_le_card this
    simp at this; omega
  obtain ⟨z, hz, hz0⟩ : ∃ z ∈ Z, z ≠ 0 := by
    by_contra h
    push Not at h
    have : Z ⊆ {0} := fun a ha => Finset.mem_singleton.2 (h a ha)
    have := Finset.card_le_card this
    simp at this; omega
  have hyX : y ∈ Y + Z := Finset.mem_add.2 ⟨y, hy, 0, hZ0, by simp⟩
  have hzX : z ∈ Y + Z := Finset.mem_add.2 ⟨0, hY0, z, hz, by simp⟩
  exact hX y hyX z hzX hy0 hz0 (Finset.mem_add.2 ⟨y, hy, z, hz, rfl⟩)

/-- The set `{0} ∪ [s, s + L]` minus possibly some points is primitive when `L < s`. -/
lemma prim_of_sub (X : Finset ℕ) (s L : ℕ) (hL : L < s) (h0 : 0 ∈ X) (hs : s ∈ X)
    (hsub : ∀ x ∈ X, x = 0 ∨ (s ≤ x ∧ x ≤ s + L)) : IsPrimitive X := by
  refine ⟨h0, ?_, not_decomp X ?_⟩
  · intro h
    rw [h] at hs
    simp at hs
    omega
  · intro y hy z hz hy0 hz0 hyz
    rcases hsub y hy with h | h
    · exact hy0 h
    rcases hsub z hz with h' | h'
    · exact hz0 h'
    rcases hsub _ hyz with h'' | h''
    · omega
    · omega

lemma part1 (A : Finset ℕ) (hA : IsPrimitive A) :
    ∃ B C : Finset ℕ, IsPrimitive B ∧ IsPrimitive C ∧ B ≠ C ∧ A + B = A + C := by
  obtain ⟨hA0, hA1, -⟩ := hA
  have hne : A.Nonempty := ⟨0, hA0⟩
  set m := A.max' hne with hm
  have hmA : m ∈ A := A.max'_mem hne
  have hle : ∀ a ∈ A, a ≤ m := fun a ha => A.le_max' a ha
  have hm1 : 1 ≤ m := by
    by_contra h
    apply hA1
    ext a
    simp only [Finset.mem_singleton]
    constructor
    · intro ha; have := hle a ha; omega
    · rintro rfl; exact hA0
  set s := 2 * m + 1 with hs
  set C : Finset ℕ := insert 0 (Finset.Icc s (s + 2 * m)) with hC
  set t := s + m with ht
  set B : Finset ℕ := C.erase t with hB
  have memC : ∀ x, x ∈ C ↔ x = 0 ∨ (s ≤ x ∧ x ≤ s + 2 * m) := by
    intro x; simp [hC]
  have memB : ∀ x, x ∈ B ↔ x ≠ t ∧ (x = 0 ∨ (s ≤ x ∧ x ≤ s + 2 * m)) := by
    intro x; rw [hB, Finset.mem_erase, memC]
  refine ⟨B, C, ?_, ?_, ?_, ?_⟩
  · refine prim_of_sub B s (2 * m) (by omega) ?_ ?_ ?_
    · rw [memB]; omega
    · rw [memB]; omega
    · intro x hx; rw [memB] at hx; exact hx.2
  · refine prim_of_sub C s (2 * m) (by omega) ?_ ?_ ?_
    · rw [memC]; omega
    · rw [memC]; omega
    · intro x hx; rwa [memC] at hx
  · intro h
    have : t ∈ C := by rw [memC]; omega
    rw [← h, memB] at this
    exact this.1 rfl
  · apply le_antisymm
    · exact Finset.add_subset_add_left (Finset.erase_subset t C)
    · intro x hx
      obtain ⟨a, ha, c, hc, rfl⟩ := Finset.mem_add.1 hx
      by_cases hct : c = t
      · subst hct
        by_cases ha0 : a = 0
        · subst ha0
          refine Finset.mem_add.2 ⟨m, hmA, s, ?_, by omega⟩
          rw [memB]; omega
        · refine Finset.mem_add.2 ⟨0, hA0, a + t, ?_, by omega⟩
          have := hle a ha
          rw [memB]; omega
      · exact Finset.mem_add.2 ⟨a, ha, c, (Finset.mem_erase.2 ⟨hct, hc⟩), rfl⟩

lemma prim01 : IsPrimitive ({0, 1} : Finset ℕ) := by
  refine ⟨by simp, by decide, not_decomp _ ?_⟩
  intro y hy z hz hy0 hz0 hyz
  simp at hy hz hyz
  omega

lemma part2 : ¬ (∀ A : Finset ℕ, IsPrimitive A →
    ∃ B C : Finset ℕ, IsPrimitive B ∧ IsPrimitive C ∧ A ≠ B ∧ A + C = B + C) := by
  intro h
  obtain ⟨B, C, hB, hC, hne, heq⟩ := h {0, 1} prim01
  obtain ⟨hB0, hB1, -⟩ := hB
  have hCne : C.Nonempty := ⟨0, hC.1⟩
  set M := C.max' hCne
  have hMC : M ∈ C := C.max'_mem hCne
  have hCle : ∀ c ∈ C, c ≤ M := fun c hc => C.le_max' c hc
  -- every element of B is at most 1
  have hBle : ∀ b ∈ B, b ≤ 1 := by
    intro b hb
    have : b + M ∈ ({0, 1} : Finset ℕ) + C := by
      rw [heq]; exact Finset.mem_add.2 ⟨b, hb, M, hMC, rfl⟩
    obtain ⟨a, ha, c, hc, hac⟩ := Finset.mem_add.1 this
    have := hCle c hc
    simp at ha
    omega
  apply hne
  ext x
  constructor
  · intro hx
    simp at hx
    rcases hx with rfl | rfl
    · exact hB0
    · -- B contains a nonzero element, which must be 1
      by_contra h1
      apply hB1
      ext y
      simp only [Finset.mem_singleton]
      constructor
      · intro hy
        have := hBle y hy
        have : y ≠ 1 := fun e => h1 (e ▸ hy)
        omega
      · rintro rfl; exact hB0
  · intro hx
    have := hBle x hx
    simp
    omega

end OMA.P260690

open OMA.P260690 in
theorem OMA.solution : type_of% @OMA.S_mo_260690.main :=
  ⟨part1, part2⟩
