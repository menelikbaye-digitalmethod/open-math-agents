import OMAReductions.R_oeis_a235383_R1
import Mathlib

/-!
# Lifting Pisano periods to prime powers

The Fibonacci matrix gives a proof of Wall's prime-power period theorem
(D. D. Wall, *Fibonacci Series Modulo m*, Theorem 5).
-/

open Matrix
open OMA.S_oeis_a235383 OMA.R_oeis_a235383_R1

private def fibStep (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  !![0, 1; 1, 1]

private lemma fibStep_pow (R : Type*) [Ring R] (n : ℕ) :
    fibStep R ^ n =
      !![(Nat.fib (n + 1) : R) - (Nat.fib n : R), (Nat.fib n : R);
         (Nat.fib n : R), (Nat.fib (n + 1) : R)] := by
  induction n with
  | zero => simp [Matrix.one_fin_two]
  | succ n ih =>
    rw [pow_succ, ih, fibStep, Matrix.mul_fin_two]
    simp [Nat.fib_add_two]

/-- The Fibonacci pair returns to its initial value exactly when the matrix is the identity
modulo the modulus. -/
private lemma pisano_dvd_iff_step {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    pisano k ∣ t ↔ fibStep (ZMod k) ^ t = 1 := by
  rw [pisano_dvd_iff hk, fibStep_pow, Matrix.one_fin_two]
  simp only [← ZMod.natCast_eq_natCast_iff, Nat.cast_zero, Nat.cast_one]
  constructor
  · rintro ⟨h₀, h₁⟩
    simp [h₀, h₁]
  · intro h
    exact ⟨by simpa using congrArg (fun M => M 0 1) h,
      by simpa using congrArg (fun M => M 1 1) h⟩

private lemma pisano_dvd_iff_entries {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    pisano k ∣ t ↔ ∀ i j, (k : ℤ) ∣ (fibStep ℤ ^ t - 1) i j := by
  let reduction : Matrix (Fin 2) (Fin 2) ℤ →+* Matrix (Fin 2) (Fin 2) (ZMod k) :=
    (Int.castRingHom (ZMod k)).mapMatrix
  have hmap : reduction (fibStep ℤ) = fibStep (ZMod k) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [reduction, fibStep]
  rw [pisano_dvd_iff_step hk, ← hmap, ← map_pow, ← sub_eq_zero,
    ← map_one reduction, ← map_sub, ← Matrix.ext_iff]
  simp only [reduction, RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom,
    Matrix.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd]

private lemma pisano_dvd_iff_one_add {k t : ℕ} (hk : 1 ≤ k) :
    pisano k ∣ t ↔ ∃ B : Matrix (Fin 2) (Fin 2) ℤ, fibStep ℤ ^ t = 1 + k • B := by
  rw [pisano_dvd_iff_entries hk]
  constructor
  · intro h
    choose b hb using h
    refine ⟨Matrix.of b, (sub_eq_iff_eq_add').mp ?_⟩
    ext i j
    simpa [Matrix.smul_apply, Int.nsmul_eq_mul] using hb i j
  · rintro ⟨B, h⟩
    rw [h, add_sub_cancel_left]
    intro i j
    simpa only [Matrix.smul_apply, Int.nsmul_eq_mul] using
      dvd_mul_right (k : ℤ) (B i j)

private lemma next_period_iff {p n t : ℕ} (hp : 0 < p) {B : Matrix (Fin 2) (Fin 2) ℤ}
    (h : fibStep ℤ ^ t = 1 + p ^ n • B) :
    pisano (p ^ (n + 1)) ∣ t ↔ ∀ i j, (p : ℤ) ∣ B i j := by
  have hnonzero : ((p ^ n : ℕ) : ℤ) ≠ 0 := by positivity
  rw [pisano_dvd_iff_entries (pow_pos hp _), h, add_sub_cancel_left]
  simp only [Matrix.smul_apply, Int.nsmul_eq_mul]
  simp only [pow_succ p n, Nat.cast_mul, mul_dvd_mul_iff_left hnonzero]

private lemma one_add_pow_remainder {R : Type*} [Ring R] (x : R) (n : ℕ) :
    ∃ y : R, (1 + x) ^ n = 1 + n • x + n.choose 2 • x ^ 2 + x ^ 3 * y := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    have hchoose : (n + 1).choose 2 = n + n.choose 2 := by
      rw [show (2 : ℕ) = 1 + 1 by decide, Nat.choose_succ_succ', Nat.choose_one_right]
    refine ⟨(n.choose 2 : R) + y + x * y, ?_⟩
    rw [pow_succ', hy, hchoose]
    simp only [nsmul_eq_mul', Nat.cast_succ, Nat.cast_add]
    noncomm_ring

/-- The linear term of the binomial expansion determines the residue after division by
`p ^ (n + 1)`. -/
private lemma prime_pow_lift {R : Type*} [Ring R] {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : 2 ≤ n ∨ p ≠ 2) (B : R) :
    ∃ C : R, (1 + p ^ n • B) ^ p = 1 + p ^ (n + 1) • (B + p • C) := by
  have h₂ : p ^ (n + 2) ∣ p.choose 2 * (p ^ n) ^ 2 := by
    rw [← pow_mul]
    rcases h with hn₂ | hp₂
    · exact dvd_mul_of_dvd_right (pow_dvd_pow p (by omega)) _
    · obtain ⟨d, hd⟩ := hp.dvd_choose_self (by decide : (2 : ℕ) ≠ 0)
        (lt_of_le_of_ne hp.two_le hp₂.symm)
      rw [hd, mul_right_comm p d, ← pow_succ']
      exact dvd_mul_of_dvd_left (pow_dvd_pow p (by omega)) _
  have h₃ : p ^ (n + 2) ∣ (p ^ n) ^ 3 := by
    rw [← pow_mul]
    exact pow_dvd_pow p (by omega)
  obtain ⟨b, hb⟩ := h₂
  obtain ⟨c, hc⟩ := h₃
  obtain ⟨z, hz⟩ := one_add_pow_remainder (p ^ n • B) p
  refine ⟨b • B ^ 2 + c • (B ^ 3 * z), ?_⟩
  rw [hz]
  simp only [smul_pow, smul_smul, smul_mul_assoc, smul_add, hb, hc,
    ← mul_assoc, ← pow_succ' p n, ← pow_succ p (n + 1), add_assoc]

theorem OMA.solution : OMA.R_oeis_a235383_R1.H2 := by
  intro p hp hdiff e he
  have positive (n : ℕ) : 1 ≤ p ^ n := pow_pos hp.pos n
  -- The second invariant ensures a strict increase in the period at the next power.
  have growth (n : ℕ) :
      pisano (p ^ (n + 1)) = p ^ n * pisano p ∧
        ¬ pisano (p ^ (n + 2)) ∣ p ^ n * pisano p := by
    induction n with
    | zero =>
      simp only [pow_zero, one_mul, zero_add, pow_one]
      refine ⟨trivial, fun h => hdiff (Nat.dvd_antisymm h ?_)⟩
      exact pisano_dvd_of_dvd (positive 2) (dvd_pow_self p (by decide))
    | succ n ih =>
      by_cases hlift : 2 ≤ n + 1 ∨ p ≠ 2
      · let t := p ^ n * pisano p
        have hperiod : pisano (p ^ (n + 1)) ∣ t := by rw [ih.1]
        obtain ⟨B, hB⟩ := (pisano_dvd_iff_one_add (positive (n + 1))).mp hperiod
        obtain ⟨C, hC⟩ := prime_pow_lift hp (Nat.succ_pos n) hlift B
        have hpow : fibStep ℤ ^ (t * p) = 1 + p ^ (n + 2) • (B + p • C) := by
          rw [pow_mul, hB, hC]
        have hnew := (pisano_dvd_iff_one_add (positive (n + 2))).mpr ⟨_, hpow⟩
        have hdiv : t ∣ pisano (p ^ (n + 2)) := by
          rw [show t = pisano (p ^ (n + 1)) from ih.1.symm]
          exact pisano_dvd_of_dvd (positive (n + 2)) (pow_dvd_pow p (by omega))
        have heq : pisano (p ^ (n + 2)) = t * p := by
          obtain ⟨m, hm⟩ := hdiv
          rw [hm] at hnew ⊢
          have ht₀ : t ≠ 0 := (Nat.mul_pos (pow_pos hp.pos _) (pisano_pos hp.pos)).ne'
          rcases (Nat.dvd_prime hp).mp ((mul_dvd_mul_iff_left ht₀).mp hnew) with hm₁ | hmₚ
          · exact (ih.2 (by simp [hm, hm₁, t])).elim
          · rw [hmₚ]
        have ht : p ^ (n + 1) * pisano p = t * p := by
          rw [pow_succ, mul_right_comm]
        change pisano (p ^ (n + 2)) = p ^ (n + 1) * pisano p ∧
          ¬ pisano (p ^ (n + 3)) ∣ p ^ (n + 1) * pisano p
        rw [ht]
        refine ⟨heq, ?_⟩
        intro hbad
        have hBbad := (next_period_iff hp.pos hpow).mp hbad
        apply ih.2
        apply (next_period_iff hp.pos hB).mpr
        intro i j
        have hc : (p : ℤ) ∣ (p • C) i j := by
          simpa only [Matrix.smul_apply, Int.nsmul_eq_mul] using
            dvd_mul_right (p : ℤ) (C i j)
        exact (dvd_add_left hc).mp (by simpa only [Matrix.add_apply] using hBbad i j)
      · have hp₂ : p = 2 := by omega
        have hn : n = 0 := by omega
        subst p
        subst n
        have h₄ : pisano 4 = 6 := small_check (by decide) (by decide) (by decide)
        have h₈ : pisano 8 = 12 := small_check (by decide) (by decide) (by decide)
        norm_num [h₄, h₈, pisano_two]
  obtain ⟨n, rfl⟩ : ∃ n, e = n + 1 := ⟨e - 1, by omega⟩
  simpa using (growth n).1
