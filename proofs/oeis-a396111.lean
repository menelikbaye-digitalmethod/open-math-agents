import OMAStatements.S_oeis_a396111

open OMA.S_oeis_a396111

theorem OMA.solution : type_of% @OMA.S_oeis_a396111.main := by
  refine ⟨fun k => ?_, fun k => (Set.finite_Iic (8 * k)).subset fun n (e : a n = k) => ?_⟩
  · rcases k with _ | j
    · exact ⟨0, rfl⟩
    refine ⟨8 * j + 7, ?_⟩
    rw [a, show (8 * j + 7) ^ 4 = j + 1 + (2 * (8 * j + 7) + 1) *
      (256 * j ^ 3 + 656 * j ^ 2 + 561 * j + 160) by ring,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · have h : 16 * a n ≡ 1 [MOD 2 * n + 1] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      have hz : ((2 * n + 1 : ℕ) : ZMod (2 * n + 1)) = 0 := ZMod.natCast_self _
      push_cast [a, ZMod.natCast_mod] at hz ⊢
      linear_combination ((2 * n - 1) * (4 * n ^ 2 + 1)) * hz
    rw [e] at h
    change n ≤ 8 * k
    by_contra! hn
    have := h.eq_of_lt_of_lt (by omega) (by omega)
    omega
