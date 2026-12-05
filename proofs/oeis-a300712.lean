import OMAStatements.S_oeis_a300712

open OMA.S_oeis_a300712

namespace A300712Disproof

set_option synthInstance.maxSize 1000000 in
set_option synthInstance.maxHeartbeats 1000000 in
/-- Bounded search behind a(7768) = 1: with y = x - 2m^2, the only solution is (18, 0, 60, 62). -/
theorem search : ∀ x < 89, ∀ m < 7, 2 * m ^ 2 ≤ x →
    ((∃ s < 17, 3 * x = s * s) ∨ (∃ s < 10, x - 2 * m ^ 2 = s * s)) →
    x ^ 2 + (x - 2 * m ^ 2) ^ 2 ≤ 7768 →
    ∀ w < 89, x ^ 2 + (x - 2 * m ^ 2) ^ 2 + w ^ 2 ≤ 7768 →
    7768 ≤ x ^ 2 + (x - 2 * m ^ 2) ^ 2 + 2 * w ^ 2 →
    ∀ z < 63, x ^ 2 + (x - 2 * m ^ 2) ^ 2 + z ^ 2 + w ^ 2 = 7768 →
    x = 18 ∧ m = 3 ∧ z = 60 ∧ w = 62 := by
  decide +kernel

/-- a(7768) = 1: the only quadruple is (18, 0, 60, 62). -/
theorem a_7768 : a 7768 = 1 := by
  unfold a
  rw [Finset.card_eq_one]
  refine ⟨(18, 0, 60, 62), ?_⟩
  ext ⟨x, y, z, w⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_singleton,
    Prod.mk.injEq]
  constructor
  · rintro ⟨-, h, hzw, hsq, m, hm⟩
    have hx : x < 89 := by nlinarith
    have hw : w < 89 := by nlinarith
    have hz2 : z ^ 2 ≤ w ^ 2 := Nat.pow_le_pow_left hzw 2
    have hz : z < 63 := by nlinarith
    have hmx : 2 * m ^ 2 ≤ x := by omega
    have hm7 : m < 7 := by nlinarith
    have hs : (∃ s < 17, 3 * x = s * s) ∨ (∃ s < 10, y = s * s) := by
      rcases hsq with ⟨s, hs⟩ | ⟨s, hs⟩
      · exact Or.inl ⟨s, by nlinarith, hs⟩
      · exact Or.inr ⟨s, by nlinarith, hs⟩
    have hy : y = x - 2 * m ^ 2 := by omega
    subst hy
    obtain ⟨rfl, rfl, rfl, rfl⟩ :=
      search x hx m hm7 hmx hs (by omega) w hw (by omega) (by omega) z hz h
    norm_num
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    exact ⟨by norm_num, by norm_num, by norm_num, Or.inr ⟨0, rfl⟩, 3, by norm_num⟩

end A300712Disproof

/-- The second conjunct fails at n = 7768: a(7768) = 1, but 7768 = 8 * 971 is not 16^k * m
for any listed m. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a300712.main) := by
  intro h
  obtain ⟨k, m, hm, hn⟩ := (h.2 7768).1 A300712Disproof.a_7768
  rcases k with _ | k
  · rw [pow_zero, one_mul] at hn
    subst hn
    simp at hm
  · have h16 : 16 ∣ 7768 := ⟨16 ^ k * m, by rw [hn]; ring⟩
    omega
