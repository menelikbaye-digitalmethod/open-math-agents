import OMAStatements.S_mo_212334
import Mathlib

open OMA.S_mo_212334

theorem OMA.solution : type_of% @OMA.S_mo_212334.main := by
  intro P Q C I V _ _ _ _ _ _ _ π pts v r Z Line H K Kpull E hr hpts hzero hpos hex hline hK
  dsimp only
  have hc : ∀ c, v c ∈ closure (effectiveCone v) := by
    intro c
    apply subset_closure
    exact ⟨1, fun _ => c, fun _ => 1, fun _ => zero_le_one, by simp⟩
  have hn : ∀ c, 0 ≤ H (v c) := by
    intro c
    by_cases h : ∃ q, ∀ p ∈ pts c, π p = q
    · rw [hzero c h]
    · obtain ⟨d, b, hd, hb, he⟩ := hpos c h
      rw [he]
      exact mul_nonneg (Nat.cast_nonneg _) hb.le
  have hs : ∀ x ∈ closure (effectiveCone v), 0 ≤ H x := by
    apply closure_minimal _ (isClosed_le continuous_const H.continuous_of_finiteDimensional)
    rintro x ⟨n, c, a, ha, rfl⟩
    simp only [Set.mem_setOf_eq, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha j) (hn (c j))
  have iffzero (c : C) : H (v c) = 0 ↔ ∃ q, ∀ p ∈ pts c, π p = q := by
    refine ⟨?_, hzero c⟩
    intro he
    by_contra h
    obtain ⟨d, b, hd, hb, hdg⟩ := hpos c h
    have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
    rw [he] at hdg
    exact (ne_of_gt (mul_pos hd' hb)) hdg.symm
  refine ⟨{x ∈ closure (effectiveCone v) | H x = 0}, ⟨H, hs, rfl⟩, ?_, ?_, ?_⟩
  · rintro x hx y hy ⟨_, h⟩
    change H (x + y) = 0 at h
    rw [map_add] at h
    have hx' := hs x hx
    have hy' := hs y hy
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  · intro c
    exact ⟨fun h => (iffzero c).mp h.2, fun h => ⟨hc c, (iffzero c).mpr h⟩⟩
  · rintro p ⟨i, hi, hz⟩
    obtain ⟨c, h⟩ := hex i p hi hz
    obtain ⟨hp, hπ, hpull, he⟩ := hline i p c h
    refine ⟨c, hp, hπ, ⟨hc c, hzero c ⟨π p, hπ⟩⟩, ?_⟩
    rw [hK i p c h, hpull, he]
    have hi' : (2 : ℝ) ≤ r i := by exact_mod_cast hi
    linarith
