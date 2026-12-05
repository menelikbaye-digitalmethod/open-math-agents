import OMAStatements.S_oeis_a295607
import Mathlib

/-!
The constants in the statement are from @NOELOO6's formalization. The cover
records a modulus dividing the candidate and a period of base two modulo it.
The factor 9 handles exponents congruent to 3 modulo 6.
-/

namespace OMA.A295607Proof

open OMA.S_oeis_a295607

/-- Each pair consists of a divisor of the stride and an exponent period. -/
private def cover : Fin 11 → ℕ × ℕ :=
  ![(9, 6), (5, 4), (7, 3), (13, 12), (17, 8), (19, 18), (37, 36),
    (73, 9), (109, 36), (241, 24), (433, 72)]

private theorem coverProperties : ∀ j : Fin 11, let (p, d) := cover j
    p ∣ stride ∧ d ∣ stride ∧ d ∣ 72 ∧ 2 ^ d ≡ 1 [MOD p] := by
  decide

private theorem coverResidues : ∀ r : Fin 75, ∃ j : Fin 11, let (p, d) := cover j
    (2 ^ (r : ℕ) + start ≡ 0 [MOD p]) ∧
    ¬ (2 ^ ((2 ^ (r : ℕ) + start - 1) % d) ≡ 1 [MOD p]) := by
  decide

private theorem pow_period_mod {p d : ℕ} (h : 2 ^ d ≡ 1 [MOD p]) (e : ℕ) :
    2 ^ e ≡ 2 ^ (e % d) [MOD p] := by
  calc
    2 ^ e = 2 ^ (e % d + d * (e / d)) :=
      congrArg (fun t : ℕ => 2 ^ t) (Nat.mod_add_div e d).symm
    _ = 2 ^ (e % d) * (2 ^ d) ^ (e / d) := by rw [pow_add, pow_mul]
    _ ≡ 2 ^ (e % d) [MOD p] := by
      simpa using (Nat.ModEq.refl (2 ^ (e % d))).mul (h.pow (e / d))

private theorem pow_period {p d a b : ℕ} (h : 2 ^ d ≡ 1 [MOD p])
    (hab : a ≡ b [MOD d]) : 2 ^ a ≡ 2 ^ b [MOD p] := by
  have hLeft := pow_period_mod h a
  change a % d = b % d at hab
  rw [hab] at hLeft
  exact hLeft.trans (pow_period_mod h b).symm

/-- Reduce the exponent modulo 72 while preserving the transient for powers modulo 8. -/
private theorem representatives (e : ℕ) :
    ∃ r : Fin 75, e ≡ (r : ℕ) [MOD 72] ∧ 2 ^ e ≡ 2 ^ (r : ℕ) [MOD 72] := by
  by_cases he : e < 3
  · exact ⟨⟨e, by omega⟩, Nat.ModEq.refl _, Nat.ModEq.refl _⟩
  let m := e - 3
  have hm : 3 + m = e := by dsimp [m]; omega
  let r : Fin 75 := ⟨3 + m % 72, by omega⟩
  refine ⟨r, ?_, ?_⟩
  · change e ≡ 3 + m % 72 [MOD 72]
    rw [← hm]
    exact ((Nat.mod_modEq m 72).symm).add_left _
  have hPeriodic : ∀ q : ℕ, 8 * (2 ^ 72) ^ q ≡ 8 [MOD 72] := by
    intro q
    induction q with
    | zero => exact Nat.ModEq.refl _
    | succ q ih =>
      rw [pow_succ, ← mul_assoc]
      exact (ih.mul (Nat.ModEq.refl _)).trans (by decide)
  change 2 ^ e ≡ 2 ^ (3 + m % 72) [MOD 72]
  calc
    2 ^ e = 2 ^ (3 + (m % 72 + 72 * (m / 72))) := by rw [Nat.mod_add_div, hm]
    _ = (8 * (2 ^ 72) ^ (m / 72)) * 2 ^ (m % 72) := by
      rw [pow_add, pow_add, pow_mul, show (2 : ℕ) ^ 3 = 8 by decide]
      ac_rfl
    _ ≡ 8 * 2 ^ (m % 72) [MOD 72] := (hPeriodic _).mul (Nat.ModEq.refl _)
    _ = 2 ^ (3 + m % 72) := by rw [pow_add]; rfl

private theorem noFermat (e i : ℕ) :
    ¬ (2 ^ (2 ^ e + (start + stride * i) - 1) ≡
      1 [MOD (2 ^ e + (start + stride * i))]) := by
  intro h
  obtain ⟨r, hr, hrPow⟩ := representatives e
  obtain ⟨j, hj⟩ := coverResidues r
  have hk := coverProperties j
  rcases hCert : cover j with ⟨pp, dd⟩
  rw [hCert] at hj hk
  rcases hk with ⟨hpStride, hdStride, hdPeriod, hperiod⟩
  rcases hj with ⟨hzero, hfail⟩
  have hperiod72 : 2 ^ 72 ≡ 1 [MOD pp] := by
    obtain ⟨t, ht⟩ := hdPeriod
    rw [ht, pow_mul]
    simpa using hperiod.pow t
  have hOffsetP : start + stride * i ≡ start [MOD pp] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hpStride i)).add_left start)
  have hOffsetD : start + stride * i ≡ start [MOD dd] := by
    simpa using ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hdStride i)).add_left start)
  have hn : pp ∣ 2 ^ e + (start + stride * i) := by
    exact Nat.modEq_zero_iff_dvd.mp (((pow_period hperiod72 hr).add hOffsetP).trans hzero)
  have hstart : 1 ≤ start := by decide
  have hle₁ : 1 ≤ 2 ^ e + (start + stride * i) :=
    hstart.trans ((Nat.le_add_right start (stride * i)).trans (Nat.le_add_left _ _))
  have hle₂ : 1 ≤ 2 ^ (r : ℕ) + start := hstart.trans (Nat.le_add_left _ _)
  have heq := ((hrPow.of_dvd hdPeriod).add hOffsetD).sub_right hle₁ hle₂
  have hAs := pow_period hperiod heq
  have hBs := pow_period_mod hperiod (2 ^ (r : ℕ) + start - 1)
  exact hfail (hBs.symm.trans (hAs.symm.trans (h.of_dvd hn)))

private theorem absent (i n : ℕ) (hn : BaseTwoPseudoprime n) :
    offset n ≠ start + stride * i := by
  intro he
  have hle := Nat.pow_log_le_self 2 (show n ≠ 0 from by have := hn.1; omega)
  have hnEq : n = 2 ^ Nat.log 2 n + (start + stride * i) := by
    unfold offset at he
    omega
  have hF := hn.2.2
  generalize Nat.log 2 n = e at hnEq
  rw [hnEq] at hF
  exact noFermat e i hF

private theorem odd_offset (i : ℕ) : Odd (start + stride * i) := by
  apply Nat.odd_iff.mpr
  simp [Nat.add_mod, Nat.mul_mod, start, stride]

theorem solution : type_of% @OMA.S_oeis_a295607.main := by
  refine ⟨fun i => ⟨odd_offset i, absent i⟩, ?_⟩
  have hinj : Function.Injective (fun i : ℕ => start + stride * i) := by
    intro i j h
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < stride) (Nat.add_left_cancel h)
  apply (Set.infinite_range_of_injective hinj).mono
  rintro d ⟨i, rfl⟩
  have hs : 0 < start := by decide
  exact ⟨hs.trans_le (Nat.le_add_right _ _), odd_offset i, fun n hn => absent i n hn⟩

end OMA.A295607Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a295607.main :=
  OMA.A295607Proof.solution
