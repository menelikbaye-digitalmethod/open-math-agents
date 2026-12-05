import OMAStatements.S_mo_359368
import Mathlib

open OMA.S_mo_359368

lemma neg_two_mem : (-1 : ℤ) - 1 ∈ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid :=
  Ideal.subset_span ⟨-1, by
    change (-1 : ℤ) ∈ (⊥ : SaturatedSubmonoid ℤ)
    rw [SaturatedSubmonoid.mem_bot_iff]; exact isUnit_one.neg, rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_359368.main := by
  refine ⟨fun R _ => ⟨?_, Submonoid.gc_saturation R⟩, ?_, ?_⟩
  · intro S I
    unfold differences
    rw [Ideal.span_le]
    constructor
    · intro h x hx
      exact h ⟨x, hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      exact h hx
  · intro h
    have h1 := (h ⊥ ⊥).2 bot_le
    have h2 := h1 neg_two_mem
    norm_num at h2
  · intro h
    have h2 : Ideal.span {(2:ℤ)} ≤ differences (⊥ : SaturatedSubmonoid ℤ).toSubmonoid := by
      rw [Ideal.span_singleton_le_iff_mem]
      have := (Ideal.neg_mem_iff _).2 neg_two_mem
      norm_num at this
      exact this
    have h1 := (h _ _).2 h2
    have h3 : (3:ℤ) ∈ (onePlus (Ideal.span {(2:ℤ)})).saturation :=
      Submonoid.le_toSubmonoid_saturation
        (show (3:ℤ) - 1 ∈ Ideal.span {(2:ℤ)} from Ideal.mem_span_singleton.2 ⟨1, by norm_num⟩)
    have h4 := h1 h3
    rw [SaturatedSubmonoid.mem_bot_iff, Int.isUnit_iff] at h4
    omega
