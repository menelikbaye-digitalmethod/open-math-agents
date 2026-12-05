import OMAStatements.S_arxiv_2610_30415
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2610_30415.main := by
  intro N n _hN _ p s hp _hs hsp κ κmax Q
  have hp1 : ∀ i, 0 < p i - 1 := fun i => by linarith [hp i]
  have hκpos : ∀ i, 0 < κ i := fun i => div_pos (by linarith [hsp i]) (hp1 i)
  have hle : ∀ i, κ i ≤ κmax := fun i => Finset.le_sup' κ (Finset.mem_univ i)
  have hmpos : 0 < κmax := lt_of_lt_of_le (hκpos ⟨0, Nat.pos_of_ne_zero (NeZero.ne n)⟩) (hle _)
  have hkey : ∀ i, (p i - 1) * κ i = N - s i * p i := fun i => by
    simp only [κ]; field_simp [(hp1 i).ne']
  have hid : ∀ i, κmax * Q i - N = (p i - 1) * (κmax - κ i) := fun i => by
    have := hkey i
    simp only [Q]
    rw [mul_add, mul_div_cancel₀ _ hmpos.ne']
    linarith
  have hnn : ∀ i, 0 ≤ κmax * Q i - N := fun i => by
    rw [hid i]; exact mul_nonneg (hp1 i).le (by linarith [hle i])
  have heq : ∀ i, (κmax * Q i - N = 0 ↔ κ i = κmax) := fun i => by
    rw [hid i, mul_eq_zero]
    constructor
    · rintro (h | h)
      · exact absurd h (hp1 i).ne'
      · linarith
    · intro h; right; linarith
  have hQ : ∀ i, Q i = (N : ℝ) / κmax ↔ κ i = κmax := fun i => by
    rw [← heq i, eq_div_iff hmpos.ne']
    constructor
    · intro h; rw [mul_comm, h]; ring
    · intro h; linarith [mul_comm (Q i) κmax]
  refine ⟨fun i => ⟨hid i, hnn i, heq i⟩, ⟨?_, ?_⟩, hQ⟩
  · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty κ
    exact ⟨j, (hQ j).2 hj.symm⟩
  · rintro _ ⟨i, rfl⟩
    rw [div_le_iff₀ hmpos]
    linarith [hnn i, mul_comm (Q i) κmax]
