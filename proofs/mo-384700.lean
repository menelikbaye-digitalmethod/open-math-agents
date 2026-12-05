import OMAStatements.S_mo_384700
import Mathlib

theorem OMA.words_sum : ∀ n : ℕ, ∀ w ∈ OMA.S_mo_384700.words n, w.sum = n
  | 0 => by simp [OMA.S_mo_384700.words]
  | 1 => by simp [OMA.S_mo_384700.words]
  | n + 2 => by
    intro w hw
    simp only [OMA.S_mo_384700.words, List.mem_append, List.mem_map] at hw
    rcases hw with ⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩
    · simp [OMA.words_sum (n+1) v hv]; omega
    · simp [OMA.words_sum n v hv]; omega

theorem OMA.pc_rec (t : ℂ) (n : ℕ) :
    OMA.S_mo_384700.partitionCoeff t (n + 2) =
      (1 - t / ((n : ℂ) + 2) ^ 2) *
        (OMA.S_mo_384700.partitionCoeff t (n + 1) + (1 - t) * OMA.S_mo_384700.partitionCoeff t n) := by
  unfold OMA.S_mo_384700.partitionCoeff
  rw [OMA.S_mo_384700.words]
  simp only [List.map_append, List.map_map, List.sum_append]
  rw [mul_add, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  · congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp, OMA.S_mo_384700.wordWeight, OMA.words_sum (n+1) w hw]
    push_cast
    ring
  · congr 1
    apply List.map_congr_left
    intro w hw
    simp only [Function.comp, OMA.S_mo_384700.wordWeight, OMA.words_sum n w hw]
    push_cast
    ring

theorem OMA.ident (t ρ μ s : ℂ) (ht : t ≠ 1) (h1 : ρ + μ = 1) (h2 : ρ * μ = t - 1)
    (hs : s ^ 2 = t) (n : ℕ) :
    OMA.S_mo_384700.partitionCoeff t n =
        ρ ^ n * OMA.S_mo_384700.heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n ∧
      OMA.S_mo_384700.partitionCoeff t (n + 1) =
        ρ ^ (n + 1) * OMA.S_mo_384700.heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) := by
  have hρ : ρ ≠ 0 := by
    rintro rfl
    apply ht
    linear_combination -h2
  have hμ : μ ≠ 0 := by
    rintro rfl
    apply ht
    linear_combination -h2
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩
    · simp [OMA.S_mo_384700.partitionCoeff, OMA.S_mo_384700.words, OMA.S_mo_384700.wordWeight,
        OMA.S_mo_384700.heunCoeff]
    · simp [OMA.S_mo_384700.partitionCoeff, OMA.S_mo_384700.words, OMA.S_mo_384700.wordWeight,
        OMA.S_mo_384700.heunCoeff]
      field_simp
      linear_combination h2
  | succ n ih =>
    obtain ⟨hA, hB⟩ := ih
    refine ⟨hB, ?_⟩
    show OMA.S_mo_384700.partitionCoeff t (n + 2) =
        ρ ^ (n + 2) * OMA.S_mo_384700.heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 2)
    rw [OMA.pc_rec, hA, hB]
    simp only [OMA.S_mo_384700.heunCoeff]
    set X := OMA.S_mo_384700.heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 (n + 1) with hX
    set Y := OMA.S_mo_384700.heunCoeff (ρ / μ) (-ρ) (2 + s) (2 - s) 1 2 n with hY
    have hN : (n : ℂ) + 2 ≠ 0 := by
      have : ((n + 2 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (show n + 2 ≠ 0 by omega)
      simpa using this
    have hN' : (n : ℂ) + 1 + 1 ≠ 0 := by
      rw [add_assoc]; norm_num; exact hN
    field_simp
    linear_combination (((n : ℂ) + 2) ^ 2 * ρ ^ (n + 2) * X +
        ((n : ℂ) + 2) ^ 2 * ρ ^ (n + 1) * Y * (((n : ℂ) + 2) ^ 2 - t)) * h2 -
      (((n : ℂ) + 2) ^ 2 * ρ ^ (n + 2) * X * (((n : ℂ) + 2) ^ 2 - 1)) * h1 -
      (((n : ℂ) + 2) ^ 2 * ρ ^ (n + 1) * Y * ρ * μ) * hs

theorem OMA.pc_one : ∀ n : ℕ, OMA.S_mo_384700.partitionCoeff 1 (n + 1) = 0
  | 0 => by simp [OMA.S_mo_384700.partitionCoeff, OMA.S_mo_384700.words,
      OMA.S_mo_384700.wordWeight]
  | n + 1 => by
    show OMA.S_mo_384700.partitionCoeff 1 (n + 2) = 0
    rw [OMA.pc_rec, OMA.pc_one n]
    ring

theorem OMA.solution : type_of% @OMA.S_mo_384700.main := by
  refine ⟨?_, ?_⟩
  · intro n
    cases n with
    | zero => simp [OMA.S_mo_384700.partitionCoeff, OMA.S_mo_384700.words,
        OMA.S_mo_384700.wordWeight]
    | succ n => simp [OMA.pc_one n]
  · intro t ρ μ s ht h1 h2 hs n
    exact (OMA.ident t ρ μ s ht h1 h2 hs n).1
