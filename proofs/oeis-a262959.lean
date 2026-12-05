import OMAStatements.S_oeis_a262959
namespace A262959

private def disc (x y : ℕ) : ℕ :=
  8 * (9052 - x ^ 4 - y ^ 2) + 1

private theorem nonsquare (x : Fin 10) (y : Fin 96) :
    x.val ^ 4 + y.val ^ 2 ≤ 9052 →
      (Nat.sqrt (disc x.val y.val)) ^ 2 ≠ disc x.val y.val := by
  revert x y
  decide +kernel

private theorem noRep :
    ¬ ∃ x y z : ℕ, 0 < z ∧ 9052 = x ^ 4 + y ^ 2 + z * (z + 1) / 2 := by
  rintro ⟨x, y, z, -, hrep⟩
  have hsum : x ^ 4 + y ^ 2 ≤ 9052 := by omega
  have hx : x < 10 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 4
    norm_num at hpow
    omega
  have hy : y < 96 := by
    by_contra! h
    have hpow := Nat.pow_le_pow_left h 2
    norm_num at hpow
    omega
  have hrem : 9052 - x ^ 4 - y ^ 2 = z * (z + 1) / 2 := by omega
  have hdouble := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self z))
  have hsquare : disc x y = (2 * z + 1) ^ 2 := by
    unfold disc
    rw [hrem]
    nlinarith only [hdouble]
  have h := nonsquare ⟨x, hx⟩ ⟨y, hy⟩ hsum
  aesop
end A262959

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a262959.main) := by
  intro h
  have hmod := h 9052 (by decide) A262959.noRep
  norm_num at hmod
