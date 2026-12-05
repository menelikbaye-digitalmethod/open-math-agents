import OMAReductions.R_oeis_a270616_R1
import Mathlib.Tactic.NormNum.LegendreSymbol

-- Step H2 of reduction oeis-a270616.R1 (reductions/oeis-a270616.R1.lean)
-- Credit: @julianibarz
namespace OMA.A270616H2

private lemma reduced {p a b c x y : ℤ}
    (ha : 0 < a) (hac : a ≤ c) (hb₁ : -a ≤ 2 * b) (hb₂ : 2 * b ≤ a)
    (hd : a * c - b ^ 2 = 6) (hr : p = a * x ^ 2 + 2 * b * x * y + c * y ^ 2) :
    ∃ u v : ℤ, p = u ^ 2 + 6 * v ^ 2 ∨ p = 2 * u ^ 2 + 3 * v ^ 2 := by
  have hbb : 4 * b ^ 2 ≤ a ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hb₂) (show 0 ≤ a + 2 * b by omega)]
  have haa : a ^ 2 ≤ a * c := by
    nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hac)]
  have hsmall : a < 3 := by
    by_contra! h
    nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ a + 3 by omega)]
  have hae : a = 1 ∨ a = 2 := by omega
  rcases hae with rfl | rfl
  · have hb : b = 0 := by omega
    subst b
    norm_num at hd hr
    exact ⟨x, y, Or.inl (by simpa [hd] using hr)⟩
  · have hb : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl | rfl
    · norm_num at hd
      omega
    · norm_num at hd hr
      have hc : c = 3 := by omega
      exact ⟨x, y, Or.inr (by simpa [hc] using hr)⟩
    · norm_num at hd
      omega

-- A shear centers the middle coefficient. Swapping then decreases the leading coefficient.
lemma represent_of_form (p : ℤ) (N : ℕ) :
    ∀ a b c x y : ℤ, 0 < a → a ≤ (N : ℤ) → a * c - b ^ 2 = 6 →
      p = a * x ^ 2 + 2 * b * x * y + c * y ^ 2 →
      ∃ u v : ℤ, p = u ^ 2 + 6 * v ^ 2 ∨ p = 2 * u ^ 2 + 3 * v ^ 2 := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a b c x y ha hN hd hr
    let t := -((b + a / 2) / a)
    let B := b + a * t
    let C := c + 2 * b * t + a * t ^ 2
    have hB : B = (b + a / 2) % a - a / 2 := by
      have he := Int.emod_add_mul_ediv (b + a / 2) a
      dsimp [B, t]
      rw [mul_neg]
      linarith only [he]
    have hlow : -a ≤ 2 * B := by
      have h := Int.emod_nonneg (b + a / 2) ha.ne'
      omega
    have hhigh : 2 * B ≤ a := by
      have h := Int.emod_lt_of_pos (b + a / 2) ha
      omega
    have hdet : a * C - B ^ 2 = 6 := by
      dsimp [C, B]
      linear_combination hd
    have hrep : p = a * (x - t * y) ^ 2 + 2 * B * (x - t * y) * y + C * y ^ 2 := by
      dsimp [B, C]
      linear_combination hr
    by_cases hAC : a ≤ C
    · exact reduced ha hAC hlow hhigh hdet hrep
    · have hc : 0 < C := by
        by_contra! hn
        have hm := mul_nonpos_of_nonneg_of_nonpos ha.le hn
        linarith only [hm, hdet, sq_nonneg B]
      have hcast : (C.toNat : ℤ) = C := Int.toNat_of_nonneg hc.le
      have hlt : C.toNat < N := by omega
      apply ih C.toNat hlt C B a y (x - t * y) hc hcast.ge
      · simpa only [mul_comm C a] using hdet
      · rw [hrep]
        ring

-- Quadratic reciprocity makes this Jacobi symbol periodic modulo 24.
lemma split_root (p : ℕ) (hp : p.Prime)
    (hr : p % 24 ∈ ({1, 5, 7, 11} : Finset ℕ)) :
    ∃ b c : ℤ, (p : ℤ) * c - b ^ 2 = 6 := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hcases : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hr
  have hodd : Odd p := by
    apply Nat.odd_iff.mpr
    rcases hcases with h | h | h | h <;> omega
  have hj : jacobiSym (-6) p = 1 := by
    rw [jacobiSym.mod_right (-6) hodd]
    change jacobiSym (-6) (p % 24) = 1
    rcases hcases with h | h | h | h <;> rw [h] <;> norm_num
  have hs := ZMod.isSquare_of_jacobiSym_eq_one hj
  obtain ⟨z, hz⟩ := hs
  let b := z.valMinAbs
  have hb : (b : ZMod p) = z := z.coe_valMinAbs
  have hcast : ((b ^ 2 + 6 : ℤ) : ZMod p) = 0 := by
    push_cast
    rw [hb, sq, ← hz]
    ring
  have hd : (p : ℤ) ∣ b ^ 2 + 6 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast
  obtain ⟨c, hc⟩ := hd
  exact ⟨b, c, by linarith only [hc]⟩

end OMA.A270616H2

theorem OMA.solution : OMA.R_oeis_a270616_R1.H2 := by
  intro p hp hr
  obtain ⟨b, c, hd⟩ := OMA.A270616H2.split_root p hp hr
  have hpos : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp.pos
  apply OMA.A270616H2.represent_of_form (p : ℤ) p (p : ℤ) b c 1 0 hpos le_rfl hd
  simp
