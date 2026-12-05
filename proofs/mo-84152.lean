import OMAStatements.S_mo_84152
import Mathlib

namespace OMA.S_mo_84152

private lemma no_int_sol (q : ℕ) (a : ℤ) (hq : q.Prime)
    (hna : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ∀ (d : ℕ), 0 < d → ∀ (X Y : ℤ), Y ^ 2 ≠ (q : ℤ) * X ^ 2 + a * (d : ℤ) ^ 2 := by
  have : Fact q.Prime := ⟨hq⟩
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd X Y heq
    have hmod : ((Y : ZMod q)) ^ 2 = (a : ZMod q) * ((d : ZMod q)) ^ 2 := by
      have h1 := congrArg (Int.cast : ℤ → ZMod q) heq
      push_cast at h1
      simpa [ZMod.natCast_self] using h1
    have hd_zero : (d : ZMod q) = 0 := by
      by_contra hne
      apply hna
      refine ⟨(Y : ZMod q) * (d : ZMod q)⁻¹, ?_⟩
      rw [mul_pow, hmod, mul_assoc, ← mul_pow, mul_inv_cancel₀ hne, one_pow, mul_one]
    have hqd : q ∣ d := (ZMod.natCast_eq_zero_iff d q).1 hd_zero
    rcases hqd with ⟨d', hd'⟩
    have hd'_pos : 0 < d' := by
      rcases Nat.eq_zero_or_pos d' with rfl | hpos
      · simp at hd'; omega
      · exact hpos
    have hd'_lt : d' < d := by
      have hq2 : 2 ≤ q := hq.two_le
      nlinarith
    have hY_zero : (Y : ZMod q) = 0 := by
      rw [hd_zero, zero_pow two_ne_zero, mul_zero] at hmod
      exact sq_eq_zero_iff.1 hmod
    have hqY : (q : ℤ) ∣ Y := (ZMod.intCast_zmod_eq_zero_iff_dvd Y q).1 hY_zero
    rcases hqY with ⟨Y', hY'⟩
    have hq_pos : (0 : ℤ) < q := Nat.cast_pos.2 hq.pos
    have h1 : (q : ℤ) * Y' ^ 2 = X ^ 2 + a * (q : ℤ) * (d' : ℤ) ^ 2 := by
      have hsub : (q : ℤ) * ((q : ℤ) * Y' ^ 2) = (q : ℤ) * (X ^ 2 + a * (q : ℤ) * (d' : ℤ) ^ 2) := by
        have : Y ^ 2 = (q : ℤ) * X ^ 2 + a * (d : ℤ) ^ 2 := heq
        rw [hY', hd'] at this
        push_cast at this
        linarith
      exact mul_left_cancel₀ hq_pos.ne' hsub
    have hqX2 : (q : ℤ) ∣ X ^ 2 := by
      refine ⟨Y' ^ 2 - a * (d' : ℤ) ^ 2, ?_⟩
      linarith
    have hX_zero : (X : ZMod q) = 0 := by
      have : ((X : ZMod q)) ^ 2 = 0 := by
        have := (ZMod.intCast_zmod_eq_zero_iff_dvd (X ^ 2) q).2 hqX2
        simpa using this
      exact sq_eq_zero_iff.1 this
    have hqX : (q : ℤ) ∣ X := (ZMod.intCast_zmod_eq_zero_iff_dvd X q).1 hX_zero
    rcases hqX with ⟨X', hX'⟩
    have h2 : Y' ^ 2 = (q : ℤ) * X' ^ 2 + a * (d' : ℤ) ^ 2 := by
      have hsub : (q : ℤ) * Y' ^ 2 = (q : ℤ) * ((q : ℤ) * X' ^ 2 + a * (d' : ℤ) ^ 2) := by
        rw [hX'] at h1
        linarith
      exact mul_left_cancel₀ hq_pos.ne' hsub
    exact ih d' hd'_lt hd'_pos X' Y' h2

private lemma no_rat_sol (q : ℕ) (a : ℤ) (hq : q.Prime)
    (hna : ¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) :
    ¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a := by
  rintro ⟨x, y, hxy⟩
  let d : ℕ := x.den * y.den
  have hd_pos : 0 < d := Nat.mul_pos x.pos y.pos
  let X : ℤ := x.num * (y.den : ℤ)
  let Y : ℤ := y.num * (x.den : ℤ)
  have hx_eq : (d : ℚ) * x = (X : ℚ) := by
    calc (d : ℚ) * x = (y.den : ℚ) * (x * (x.den : ℚ)) := by dsimp only [d]; push_cast; ring
      _ = (y.den : ℚ) * (x.num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (X : ℚ) := by dsimp only [X]; push_cast; ring
  have hy_eq : (d : ℚ) * y = (Y : ℚ) := by
    calc (d : ℚ) * y = (x.den : ℚ) * (y * (y.den : ℚ)) := by dsimp only [d]; push_cast; ring
      _ = (x.den : ℚ) * (y.num : ℚ) := by rw [Rat.mul_den_eq_num]
      _ = (Y : ℚ) := by dsimp only [Y]; push_cast; ring
  have hQ : (Y : ℚ) ^ 2 = (q : ℚ) * (X : ℚ) ^ 2 + (a : ℚ) * (d : ℚ) ^ 2 := by
    rw [← hy_eq, ← hx_eq]
    calc ((d : ℚ) * y) ^ 2 = (d : ℚ) ^ 2 * y ^ 2 := by ring
      _ = (d : ℚ) ^ 2 * ((q : ℚ) * x ^ 2 + (a : ℚ)) := by rw [hxy]
      _ = (q : ℚ) * ((d : ℚ) * x) ^ 2 + (a : ℚ) * (d : ℚ) ^ 2 := by ring
  have hZ : Y ^ 2 = (q : ℤ) * X ^ 2 + a * (d : ℤ) ^ 2 := by
    exact_mod_cast hQ
  exact no_int_sol q a hq hna d hd_pos X Y hZ

private theorem main_proof :
    ∀ (q : ℕ) (a : ℤ), q.Prime → (¬ ∃ t : ZMod q, t ^ 2 = (a : ZMod q)) →
      (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 2 + a) ∧ (¬ ∃ x y : ℚ, y ^ 2 = q * x ^ 4 + a) := by
  intro q a hq hna
  have h1 := no_rat_sol q a hq hna
  refine ⟨h1, ?_⟩
  rintro ⟨x, y, hxy⟩
  apply h1
  refine ⟨x ^ 2, y, ?_⟩
  have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
  rw [hx4]
  exact hxy

end OMA.S_mo_84152

theorem OMA.solution : type_of% @OMA.S_mo_84152.main := OMA.S_mo_84152.main_proof
