import OMAStatements.S_arxiv_2205_15907
import Mathlib

-- Lemma 2.6 of arXiv:2205.15907. Every x in L is a + b s with a, b in K, and
-- x^2 = a^2 + b^2 δ + 2 a b s. If this lies in K then either 2 a b = 0, giving a = 0 or b = 0,
-- or s itself lies in K and then x does too.

theorem OMA.solution : type_of% @OMA.S_arxiv_2205_15907.main := by
  intro K L _ _ _ h2 δ s hδ hs hgen
  have hinj : Function.Injective (algebraMap K L) := (algebraMap K L).injective
  have hrep : ∀ x : L, ∃ a b : K, x = algebraMap K L a + algebraMap K L b * s := by
    intro x
    have hx : x ∈ Algebra.adjoin K {s} := by rw [hgen]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      rw [Set.mem_singleton_iff] at hx
      exact ⟨0, 1, by simp [hx]⟩
    | algebraMap r => exact ⟨r, 0, by simp⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨a, b, rfl⟩ := ihx
      obtain ⟨c, d, rfl⟩ := ihy
      exact ⟨a + c, b + d, by simp only [map_add]; ring⟩
    | mul x y _ _ ihx ihy =>
      obtain ⟨a, b, rfl⟩ := ihx
      obtain ⟨c, d, rfl⟩ := ihy
      refine ⟨a * c + b * d * δ, a * d + b * c, ?_⟩
      simp only [map_add, map_mul, ← hs]
      ring
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_union]
  constructor
  · rintro ⟨hy, x, -, hx⟩
    obtain ⟨a, b, rfl⟩ := hrep x
    have key : algebraMap K L (2 * a * b) * s = algebraMap K L (y - a ^ 2 - b ^ 2 * δ) := by
      simp only [map_sub, map_mul, map_pow, ← hx, ← hs, map_ofNat]
      ring
    by_cases hab : 2 * a * b = 0
    · rcases mul_eq_zero.mp hab with h | h
      · have ha : a = 0 := by
          rcases mul_eq_zero.mp h with h | h
          · exact absurd h h2
          · exact h
        subst ha
        have hy' : y = δ * b ^ 2 := by
          apply hinj
          rw [← hx]
          simp only [map_zero, zero_add, map_mul, map_pow, ← hs]
          ring
        refine Or.inr ⟨b, ?_, hy'⟩
        rintro rfl
        exact hy (by simpa using hy')
      · subst h
        have hy' : y = a ^ 2 := by
          apply hinj
          rw [← hx]
          simp
        refine Or.inl ⟨a, ?_, hy'⟩
        rintro rfl
        exact hy (by simpa using hy')
    · have hab' : algebraMap K L (2 * a * b) ≠ 0 := by
        rwa [Ne, map_eq_zero]
      have hsK : s = algebraMap K L ((y - a ^ 2 - b ^ 2 * δ) / (2 * a * b)) := by
        rw [map_div₀, eq_div_iff hab', mul_comm, key]
      set c := (y - a ^ 2 - b ^ 2 * δ) / (2 * a * b) with hc
      have hy' : y = (a + b * c) ^ 2 := by
        apply hinj
        rw [← hx, hsK]
        simp only [map_pow, map_add, map_mul]
      refine Or.inl ⟨a + b * c, ?_, hy'⟩
      intro h0
      rw [h0] at hy'
      exact hy (by simpa using hy')
  · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
    · exact ⟨pow_ne_zero 2 ha, algebraMap K L a,
        by rwa [Ne, map_eq_zero], by simp⟩
    · refine ⟨mul_ne_zero hδ (pow_ne_zero 2 ha), algebraMap K L a * s, ?_, ?_⟩
      · refine mul_ne_zero (by rwa [Ne, map_eq_zero]) ?_
        rintro rfl
        apply hδ
        apply hinj
        rw [← hs]
        simp
      · rw [mul_pow, hs, map_mul, map_pow]
        ring
