import OMAStatements.S_oeis_a301933
import Mathlib

-- Problem: A301933: G.f. A(x) satisfies: A(x) = x*(1 + 4*A(x)*A'(x)) / (1 + A(x)*A'(x)).
-- Upstream: statements/oeis-a301933.lean (declaration OMA.S_oeis_a301933.main)
-- Credit: @sun-jiao (statement and characteristic-two approach noted by @anmolspace)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

section OeisA301933Proof

open PowerSeries

private def qTerm (f : ℕ → ℤ) (m : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (m + 1),
    if i = 0 then 0 else f i * (f (m - i + 1) * ((m - i + 1 : ℕ) : ℤ))

private def nextCoeff (f : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n = 0 then 0
  else if n = 1 then 1
  else
    4 * qTerm f (n - 1) -
      ∑ r ∈ Finset.range (n + 1), if r = 0 ∨ r = n then 0 else f r * qTerm f (n - r)

private def seqUpTo : ℕ → (ℕ → ℤ)
  | 0 => fun _ => 0
  | N + 1 =>
    let prev := seqUpTo N
    fun k => if k = N + 1 then nextCoeff prev (N + 1) else prev k

private def aSeq (n : ℕ) : ℤ := seqUpTo n n

private lemma seqUpTo_stable {k N : ℕ} (h : k ≤ N) : seqUpTo N k = aSeq k := by
  induction N with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk
    rfl
  | succ N ih =>
    by_cases hk : k = N + 1
    · subst hk
      rfl
    · have hle : k ≤ N := by omega
      simp [seqUpTo, hk, ih hle]

private lemma qTerm_congr {f g : ℕ → ℤ} {m : ℕ} (h : ∀ j ≤ m, f j = g j) :
    qTerm f m = qTerm g m := by
  unfold qTerm
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  split_ifs with hi0
  · rfl
  · have h1 : i ≤ m := by omega
    have h2 : m - i + 1 ≤ m := by omega
    rw [h i h1, h (m - i + 1) h2]

private lemma aSeq_zero : aSeq 0 = 0 := rfl

private lemma aSeq_one : aSeq 1 = 1 := rfl

private lemma aSeq_ge_two {n : ℕ} (hn : 2 ≤ n) :
    aSeq n =
      4 * qTerm aSeq (n - 1) -
        ∑ r ∈ Finset.range (n + 1),
          if r = 0 ∨ r = n then 0 else aSeq r * qTerm aSeq (n - r) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : 1 ≤ m := by omega
  have hstep : aSeq (m + 1) = nextCoeff (seqUpTo m) (m + 1) := by
    simp [aSeq, seqUpTo]
  rw [hstep]
  unfold nextCoeff
  have hne0 : m + 1 ≠ 0 := by omega
  have hne1 : m + 1 ≠ 1 := by omega
  rw [if_neg hne0, if_neg hne1]
  have hq : qTerm (seqUpTo m) m = qTerm aSeq m :=
    qTerm_congr fun j hj => seqUpTo_stable hj
  have hsum :
      (∑ r ∈ Finset.range (m + 2),
        if r = 0 ∨ r = m + 1 then 0 else seqUpTo m r * qTerm (seqUpTo m) (m + 1 - r)) =
      ∑ r ∈ Finset.range (m + 2),
        if r = 0 ∨ r = m + 1 then 0 else aSeq r * qTerm aSeq (m + 1 - r) := by
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    split_ifs with hr0
    · rfl
    · push Not at hr0
      have hrle : r ≤ m := by omega
      have hsub : m + 1 - r ≤ m := by omega
      rw [seqUpTo_stable hrle, qTerm_congr fun j hj => seqUpTo_stable (le_trans hj hsub)]
  simpa [hq] using congrArg (4 * qTerm aSeq m - ·) hsum

private lemma qTerm_zero (f : ℕ → ℤ) : qTerm f 0 = 0 := by
  simp [qTerm]

private lemma coeff_mul_deriv_aSeq (m : ℕ) :
    coeff m (mk aSeq * derivative ℤ (mk aSeq)) =
      qTerm aSeq m := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  unfold qTerm
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [PowerSeries.coeff_mk, PowerSeries.coeff_derivative, PowerSeries.coeff_mk]
  split_ifs with hi0
  · subst hi0
    simp [aSeq_zero]
  · rfl

private lemma exists_defines : ∃ A : ℤ⟦X⟧, OMA.S_oeis_a301933.Defines A := by
  let A : ℤ⟦X⟧ := mk aSeq
  refine ⟨A, ?_, ?_, ?_⟩
  · simp [A, aSeq_zero]
  · simp [A, aSeq_one]
  · ext n
    have hmul :
        coeff n (A * (A * derivative ℤ A)) =
          ∑ r ∈ Finset.range (n + 1),
            if r = 0 ∨ r = n then 0 else aSeq r * qTerm aSeq (n - r) := by
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [PowerSeries.coeff_mk, coeff_mul_deriv_aSeq]
      split_ifs with hr
      · rcases hr with rfl | rfl
        · simp [aSeq_zero]
        · simp [qTerm_zero]
      · rfl
    have hlhs :
        coeff n (A * (1 + A * derivative ℤ A)) =
          aSeq n +
            ∑ r ∈ Finset.range (n + 1),
              if r = 0 ∨ r = n then 0 else aSeq r * qTerm aSeq (n - r) := by
      rw [mul_add, mul_one, map_add, PowerSeries.coeff_mk, hmul]
    rw [hlhs]
    rcases n with _ | _ | k
    · simp [aSeq_zero, PowerSeries.coeff_zero_eq_constantCoeff]
    · have hsum1 :
          (∑ r ∈ Finset.range 2,
            if r = 0 ∨ r = 1 then 0 else aSeq r * qTerm aSeq (1 - r)) = 0 := by
        simp [Finset.sum_range_succ]
      have hA0 : PowerSeries.constantCoeff A = 0 := by simp [A, aSeq_zero]
      simp [aSeq_one, PowerSeries.coeff_succ_X_mul, hsum1, hA0]
    · have hn2 : 2 ≤ k + 2 := by omega
      have ha := aSeq_ge_two hn2
      rw [PowerSeries.coeff_succ_X_mul, map_add, PowerSeries.coeff_one,
        if_neg (Nat.succ_ne_zero k), zero_add]
      have h4 :
          coeff (k + 1) (4 * A * derivative ℤ A) =
            4 * qTerm aSeq (k + 1) := by
        rw [mul_assoc]
        change coeff (k + 1)
            (C (4 : ℤ) * (A * derivative ℤ A)) = _
        rw [PowerSeries.coeff_C_mul, coeff_mul_deriv_aSeq]
      rw [h4]
      change aSeq (k + 2) +
          (∑ r ∈ Finset.range (k + 2 + 1),
            if r = 0 ∨ r = k + 2 then 0 else aSeq r * qTerm aSeq (k + 2 - r)) =
        4 * qTerm aSeq (k + 2 - 1)
      linarith

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma ps_zmod2_add_self (f : (ZMod 2)⟦X⟧) : f + f = 0 := by
  ext n
  simpa using zmod2_add_self (coeff n f)

private lemma zmod2_frobenius_id (x : ZMod 2) : frobenius (ZMod 2) 2 x = x := by
  rw [frobenius_def]
  fin_cases x <;> rfl

private lemma map_deriv_zmod2 (A : ℤ⟦X⟧) :
    map (Int.castRingHom (ZMod 2)) (derivative ℤ A) =
      derivative (ZMod 2) (map (Int.castRingHom (ZMod 2)) A) := by
  ext n
  simp [PowerSeries.coeff_derivative]

private lemma deriv_deriv_zmod2 (Y : (ZMod 2)⟦X⟧) :
    derivative (ZMod 2) (derivative (ZMod 2) Y) = 0 := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, map_zero, mul_assoc]
  push_cast
  have hz : (((n : ZMod 2) + 1 + 1) * ((n : ZMod 2) + 1)) = 0 := by
    generalize (n : ZMod 2) = x
    fin_cases x <;> decide
  rw [hz, mul_zero]

private lemma deriv_mul_zmod2 (f g : (ZMod 2)⟦X⟧) :
    derivative (ZMod 2) (f * g) =
      f * derivative (ZMod 2) g + g * derivative (ZMod 2) f := by
  rw [(derivative (ZMod 2)).leibniz f g]
  simp [smul_eq_mul]

private lemma coeff_sq_zmod2 (Y : (ZMod 2)⟦X⟧) (n : ℕ) :
    coeff n (Y ^ 2) = if 2 ∣ n then coeff (n / 2) Y else 0 := by
  have hsq :
      Y ^ 2 =
        map (frobenius (ZMod 2) 2) (PowerSeries.expand 2 two_ne_zero Y) :=
    (MvPowerSeries.map_frobenius_expand 2 two_ne_zero (f := Y)).symm
  rw [hsq, PowerSeries.coeff_map, PowerSeries.coeff_expand, zmod2_frobenius_id]

private lemma coeff_mod2_iff_pow_two (Y : (ZMod 2)⟦X⟧)
    (hY1 : coeff 1 Y = 1) (hYeq : Y = X + Y ^ 2) :
    ∀ n : ℕ, 0 < n → (coeff n Y = 1 ↔ ∃ k : ℕ, n = 2 ^ k) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hn1 : n = 1
    · subst hn1
      simp only [hY1, true_iff]
      exact ⟨0, rfl⟩
    · have hstep : coeff n Y = coeff n (Y ^ 2) := by
        have hc := congrArg (coeff n) hYeq
        simpa [PowerSeries.coeff_X, hn1] using hc
      rw [hstep, coeff_sq_zmod2]
      split_ifs with hdvd
      · obtain ⟨m, rfl⟩ := hdvd
        have hm0 : 0 < m := by omega
        have hmlt : m < 2 * m := by omega
        rw [Nat.mul_div_cancel_left m (by norm_num : 0 < 2), ih m hmlt hm0]
        constructor
        · rintro ⟨k, rfl⟩
          exact ⟨k + 1, by ring⟩
        · rintro ⟨k, hk⟩
          rcases k with _ | k
          · omega
          · exact ⟨k, Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by simpa [pow_succ'] using hk)⟩
      · constructor
        · intro h01
          exact absurd h01 zero_ne_one
        · rintro ⟨k, rfl⟩
          rcases k with _ | k
          · exact False.elim (hn1 rfl)
          · exact False.elim (hdvd ⟨2 ^ k, by ring⟩)

end OeisA301933Proof

open PowerSeries in

theorem OMA.solution : type_of% @OMA.S_oeis_a301933.main := by
  refine ⟨exists_defines, ?_⟩
  intro A hA n hn
  let Y : (ZMod 2)⟦X⟧ := map (Int.castRingHom (ZMod 2)) A
  have hY1 : coeff 1 Y = 1 := by
    simp [Y, hA.2.1]
  have h4 : (map (Int.castRingHom (ZMod 2))) (4 : ℤ⟦X⟧) = 0 := by
    ext m
    change (Int.castRingHom (ZMod 2)) (coeff m (C (4 : ℤ))) = 0
    rw [PowerSeries.coeff_C]
    split_ifs
    · decide
    · simp
  have hYrel : Y * (1 + Y * derivative (ZMod 2) Y) = X := by
    have hm := congrArg (map (Int.castRingHom (ZMod 2))) hA.2.2
    rw [map_mul, map_add, map_one, map_mul, map_deriv_zmod2,
      map_mul, PowerSeries.map_X, map_add, map_one, map_mul, map_mul, h4,
      zero_mul, zero_mul, add_zero, mul_one] at hm
    exact hm
  have hdYY : derivative (ZMod 2) (Y * Y) = 0 := by
    rw [deriv_mul_zmod2, ps_zmod2_add_self]
  have hdterm :
      derivative (ZMod 2) (Y * (Y * derivative (ZMod 2) Y)) = 0 := by
    rw [← mul_assoc, deriv_mul_zmod2, deriv_deriv_zmod2, hdYY, mul_zero, mul_zero, add_zero]
  have hdY : derivative (ZMod 2) Y = 1 := by
    have hd := congrArg (derivative (ZMod 2)) hYrel
    have hlhs :
        derivative (ZMod 2) (Y * (1 + Y * derivative (ZMod 2) Y)) =
          derivative (ZMod 2) Y := by
      rw [mul_add, mul_one, map_add, hdterm, add_zero]
    rw [hlhs, PowerSeries.derivative_X] at hd
    exact hd
  have hYeq : Y = X + Y ^ 2 := by
    have h1 : Y + Y ^ 2 = X := by
      simpa [hdY, mul_add, sq] using hYrel
    calc
      Y = Y + (Y ^ 2 + Y ^ 2) := by rw [ps_zmod2_add_self, add_zero]
      _ = (Y + Y ^ 2) + Y ^ 2 := by ring
      _ = X + Y ^ 2 := by rw [h1]
  have hmapQ :
      map (Int.castRingHom (ZMod 2)) (A * derivative ℤ A) = Y := by
    rw [map_mul, map_deriv_zmod2]
    change Y * derivative (ZMod 2) Y = Y
    rw [hdY, mul_one]
  have hYpow := coeff_mod2_iff_pow_two Y hY1 hYeq n hn
  have hAodd : Odd (coeff (R := ℤ) n A) ↔ ∃ k : ℕ, n = 2 ^ k := by
    rw [← ZMod.intCast_eq_one_iff_odd]
    have hc : ((coeff (R := ℤ) n A : ZMod 2)) = coeff (R := ZMod 2) n Y := by
      simp [Y]
    rw [hc]
    exact hYpow
  have hQodd :
      Odd (coeff (R := ℤ) n (A * derivative ℤ A)) ↔ ∃ k : ℕ, n = 2 ^ k := by
    rw [← ZMod.intCast_eq_one_iff_odd]
    have hc :
        ((coeff (R := ℤ) n (A * derivative ℤ A) : ZMod 2)) =
          coeff (R := ZMod 2) n Y := by
      have hm := congrArg (coeff (R := ZMod 2) n) hmapQ
      rwa [PowerSeries.coeff_map] at hm
    rw [hc]
    exact hYpow
  exact ⟨hAodd, hQodd⟩
