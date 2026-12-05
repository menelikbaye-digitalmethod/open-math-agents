import OMAStatements.S_mo_408863
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_408863.main := by
  intro t u w
  have h1 : (u ^ 2 - t * w) % 2 = 1 → OMA.S_mo_408863.D t u w % 4 = 1 := by
    intro h
    obtain ⟨k, hk⟩ : ∃ k, u ^ 2 - t * w = 2 * k + 1 :=
      ⟨(u ^ 2 - t * w) / 2, by omega⟩
    have e : OMA.S_mo_408863.D t u w
        = 4 * (k ^ 2 + k - u ^ 2 * (u - t) * (u - w)) + 1 := by
      unfold OMA.S_mo_408863.D
      rw [hk]
      ring
    omega
  have h2 : (u ^ 2 - t * w) % 2 = 0 →
      OMA.S_mo_408863.D t u w % 16 = 0 ∨ OMA.S_mo_408863.D t u w % 16 = 4 := by
    intro h
    have h4 : ∃ m, u ^ 2 * (u - t) * (u - w) = 4 * m := by
      rcases Int.even_or_odd u with ⟨a, ha⟩ | hu
      · exact ⟨a ^ 2 * (u - t) * (u - w), by rw [ha]; ring⟩
      · have htw : Odd (t * w) := by
          have h3 : Odd (u ^ 2) := hu.pow
          rw [Int.odd_iff] at h3 ⊢
          omega
        rw [Int.odd_mul] at htw
        obtain ⟨a, ha⟩ := hu.sub_odd htw.1
        obtain ⟨b, hb⟩ := hu.sub_odd htw.2
        exact ⟨u ^ 2 * a * b, by rw [ha, hb]; ring⟩
    obtain ⟨m, hm⟩ := h4
    obtain ⟨k, hk⟩ : ∃ k, u ^ 2 - t * w = 2 * k :=
      ⟨(u ^ 2 - t * w) / 2, by omega⟩
    have e : OMA.S_mo_408863.D t u w = 4 * k ^ 2 - 16 * m := by
      unfold OMA.S_mo_408863.D
      rw [hk]
      linear_combination (-4 : ℤ) * hm
    rcases Int.even_or_odd k with ⟨j, hj⟩ | ⟨j, hj⟩
    · have h5 : k ^ 2 = 4 * j ^ 2 := by rw [hj]; ring
      omega
    · have h5 : k ^ 2 = 4 * (j ^ 2 + j) + 1 := by rw [hj]; ring
      omega
  refine ⟨h1, h2, ?_⟩
  have h6 : (u ^ 2 - t * w) % 2 = 0 ∨ (u ^ 2 - t * w) % 2 = 1 := by omega
  rcases h6 with h | h
  · have := h2 h
    omega
  · have := h1 h
    omega
