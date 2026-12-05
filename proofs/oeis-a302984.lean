import OMAStatements.S_oeis_a302984

theorem bn {p m : ℕ} (hp : p.Prime) (hmod : p % 8 = 5 ∨ p % 8 = 7) (h1 : p ∣ m) (h2 : ¬ p ^ 2 ∣ m) (x y : ℕ) : x ^ 2 + 2 * y ^ 2 ≠ m := by
  rintro rfl
  have := Fact.mk hp
  have h := (ZMod.natCast_eq_zero_iff _ p).2 h1
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).1 ⟨x / y, by field_simp; linear_combination -h⟩
    omega
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ p).1 (by simpa [hy] using h : (x : ZMod p) = 0)
  obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hy
  exact h2 ⟨u ^ 2 + 2 * v ^ 2, by rw [hu, hv]; ring⟩

def cs : List ℕ := [5, 7, 13, 23, 29, 37, 53, 61, 149, 181, 197, 263, 359, 773, 829, 1567, 2357, 2677, 25391, 26293, 1417301]

theorem tb : ∀ (z : Fin 33) (w : Fin 30), 2 ^ (z : ℕ) + 5 * 2 ^ (w : ℕ) ≤ 4375339279 →
    (4375339279 - (2 ^ (z : ℕ) + 5 * 2 ^ (w : ℕ))) % 16 ∈ [0, 1, 2, 3, 4, 6, 8, 9, 11, 12] →
    ∃ p ∈ cs, p ∣ 4375339279 - (2 ^ (z : ℕ) + 5 * 2 ^ (w : ℕ)) ∧ ¬ p ^ 2 ∣ 4375339279 - (2 ^ (z : ℕ) + 5 * 2 ^ (w : ℕ)) := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302984.main) := fun claim => by
  obtain ⟨x, y, z, w, h⟩ := claim 4375339279 (by decide)
  have hz : z < 33 := by by_contra! h'; have := Nat.pow_le_pow_right two_pos h'; omega
  have hw : w < 30 := by by_contra! h'; have := Nat.pow_le_pow_right two_pos h'; linarith [Nat.zero_le (x ^ 2 + 2 * y ^ 2 + 2 ^ z)]
  have hr : ∀ i j : Fin 16, ((i : ℕ) ^ 2 + 2 * (j : ℕ) ^ 2) % 16 ∈ [0, 1, 2, 3, 4, 6, 8, 9, 11, 12] := by decide
  obtain ⟨p, hp, h1, h2⟩ := tb ⟨z, hz⟩ ⟨w, hw⟩ (by simp; omega) (by
    rw [show 4375339279 - (2 ^ z + 5 * 2 ^ w) = x ^ 2 + 2 * y ^ 2 by omega]
    exact (((Nat.mod_modEq x 16).pow 2).add (((Nat.mod_modEq y 16).pow 2).mul_left 2)) ▸ hr ⟨x % 16, by omega⟩ ⟨y % 16, by omega⟩)
  simp [cs] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact bn (by norm_num) (by norm_num) h1 h2 x y (by simp; omega)
