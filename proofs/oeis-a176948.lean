import OMAStatements.S_oeis_a176948

namespace OMA.S_oeis_a176948

private def quad (A B C x : ℤ) : ℤ := A * x ^ 2 + B * x + C

/-- Refine an arithmetic progression so the quadratic has a prime divisor
of multiplicity one throughout it. -/
private theorem refine (A B C x M : ℤ) (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hx : 0 ≤ x) (hM : 0 < M) (hD : B ^ 2 - 4 * A * C ≠ 0) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 < v ∧
      ∀ t : ℤ, ∀ z : ℤ, quad A B C (x + M * (u + v * t)) ≠ z ^ 2 := by
  let D := B ^ 2 - 4 * A * C
  let c := quad A B C x
  let T := M * D ^ 2
  have hc : 0 < c := by
    dsimp [c, quad]
    positivity
  have hT : 0 < T := mul_pos hM (sq_pos_of_ne_zero hD)
  let r := x + c * T
  let E := 2 * A * x + B + A * c * T
  have hE : 0 < E := by
    dsimp [E]
    positivity
  -- The quotient at r is 1 modulo T, so its prime divisors avoid M and D.
  let Q := 1 + T * E
  have hQ : 1 < Q := by
    dsimp [Q]
    linarith [mul_pos hT hE]
  have hQr : quad A B C r = c * Q := by
    dsimp [quad, r, Q, E, c]
    ring
  have hQpos : 0 ≤ Q := by omega
  have hQabs : (Q.natAbs : ℤ) = Q := Int.natAbs_of_nonneg hQpos
  have hQne : Q.natAbs ≠ 1 := by omega
  obtain ⟨p, hp, hpQ⟩ := Nat.exists_prime_and_dvd hQne
  let P : ℤ := p
  have hP : Prime P := Nat.prime_iff_prime_int.mp hp
  have hPpos : 0 < P := by dsimp [P]; exact_mod_cast hp.pos
  have hpQ' : P ∣ Q := Int.natCast_dvd.mpr hpQ
  have hpT : ¬ P ∣ T := by
    intro hh
    apply hP.not_dvd_one
    have hd := dvd_sub hpQ' (dvd_mul_of_dvd_left hh E)
    simpa [Q] using hd
  have hpM : ¬ P ∣ M := fun hh => hpT (dvd_mul_of_dvd_left hh _)
  have hpD : ¬ P ∣ D := by
    intro hh
    apply hpT
    simpa only [T, pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hh D) M
  have hpr : P ∣ quad A B C r := hQr ▸ dvd_mul_of_dvd_right hpQ' c
  have hpder : ¬ P ∣ 2 * A * r + B := by
    intro hh
    apply hpD
    have hsq : P ∣ (2 * A * r + B) ^ 2 := by
      rw [pow_two]
      exact dvd_mul_of_dvd_left hh _
    have hd := dvd_sub hsq (dvd_mul_of_dvd_right hpr (4 * A))
    convert hd using 1 <;> (first | rfl | dsimp [D, quad]; ring)
  let w := c * D ^ 2
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hr : x + M * w = r := by dsimp [w, r, T]; ring
  have finish (u : ℤ) (hu : 0 ≤ u)
      (hdiv : P ∣ quad A B C (x + M * u))
      (hndiv : ¬ P ^ 2 ∣ quad A B C (x + M * u)) :
      ∃ u v : ℤ, 0 ≤ u ∧ 0 < v ∧
        ∀ t : ℤ, ∀ z : ℤ, quad A B C (x + M * (u + v * t)) ≠ z ^ 2 := by
    refine ⟨u, P ^ 2, hu, sq_pos_of_pos hPpos, ?_⟩
    intro t z hz
    let y := x + M * u
    have hdiff : P ^ 2 ∣ quad A B C (x + M * (u + P ^ 2 * t)) - quad A B C y := by
      refine ⟨M * t * (2 * A * y + B + A * M * P ^ 2 * t), ?_⟩
      dsimp [quad, y]
      ring
    rw [hz] at hdiff
    have hzdiv : P ∣ z ^ 2 := by
      have hh := dvd_add ((show P ∣ P ^ 2 by rw [pow_two]; exact dvd_mul_right P P).trans hdiff) hdiv
      convert hh using 1 <;> (first | rfl | ring)
    have hzz : P ∣ z :=
      (hP.dvd_mul.mp (by simpa only [pow_two] using hzdiv)).elim id id
    obtain ⟨j, hj⟩ := hzz
    have hs : P ^ 2 ∣ z ^ 2 := ⟨j ^ 2, by rw [hj]; ring⟩
    apply hndiv
    convert dvd_sub hs hdiff using 1 <;> (first | rfl | ring)
  -- If r is a root modulo P², shifting by M * P makes the value divisible by P exactly once.
  by_cases h : P ^ 2 ∣ quad A B C r
  · have hstep : quad A B C (r + M * P) - quad A B C r =
        P * (M * (2 * A * r + B + A * M * P)) := by
      dsimp [quad]
      ring
    have hdiff : P ∣ quad A B C (r + M * P) - quad A B C r := by
      rw [hstep]
      exact dvd_mul_right _ _
    have hnext : P ∣ quad A B C (r + M * P) := by
      convert dvd_add hdiff hpr using 1 <;> (first | rfl | ring)
    have hnnext : ¬ P ^ 2 ∣ quad A B C (r + M * P) := by
      intro hh
      have hd := dvd_sub hh h
      rw [hstep, pow_two, mul_dvd_mul_iff_left (ne_of_gt hPpos)] at hd
      have he := (hP.dvd_mul.mp hd).resolve_left hpM
      apply hpder
      convert dvd_sub he (dvd_mul_left P (A * M)) using 1 <;> (first | rfl | ring)
    have heq : x + M * (w + P) = r + M * P := by rw [mul_add, ← add_assoc, hr]
    exact finish (w + P) (by positivity) (heq.symm ▸ hnext) (heq.symm ▸ hnnext)
  · exact finish w hw (hr.symm ▸ hpr) (hr.symm ▸ h)


/-- Twice the n-gonal number of index x + 1. -/
private def twice (n : ℕ) (x : ℤ) : ℤ :=
  ((n : ℤ) - 2) * x ^ 2 + (n : ℤ) * x + 2

private theorem avoidEarlier (n : ℕ) (hn : 4 ≤ n) (h6 : n ≠ 6)
    (j : ℕ) (hj : j ≤ n) :
    ∃ x M : ℤ, 0 ≤ x ∧ 0 < M ∧
      ∀ t : ℤ, ∀ k : ℕ, 3 ≤ k → k < j → ∀ z : ℤ,
        4 * ((k : ℤ) - 2) * twice n (x + M * t) + ((k : ℤ) - 4) ^ 2 ≠ z ^ 2 := by
  induction j with
  | zero =>
    exact ⟨0, 1, by norm_num, by norm_num, by omega⟩
  | succ j ih =>
    obtain ⟨x, M, hx, hM, hold⟩ := ih (by omega)
    by_cases h3 : 3 ≤ j
    · let a : ℤ := (n : ℤ) - 2
      let b : ℤ := (j : ℤ) - 2
      have ha : 2 ≤ a := by dsimp [a]; omega
      have hb : 1 ≤ b := by dsimp [b]; omega
      have hab : b < a := by dsimp [a, b]; omega
      have hab4 : a * b ≠ 4 := by
        by_cases h : b = 1
        · rw [h, mul_one]
          dsimp [a]
          omega
        · have hb2 : 2 ≤ b := by omega
          have ha3 : 3 ≤ a := by omega
          nlinarith [mul_nonneg (show 0 ≤ a - 3 by omega) (show 0 ≤ b - 2 by omega)]
      let A := 4 * b * a
      let B := 4 * b * (a + 2)
      let C := (b + 2) ^ 2
      have hdisc : B ^ 2 - 4 * A * C ≠ 0 := by
        have he : B ^ 2 - 4 * A * C = 16 * b * (a - b) * (a * b - 4) := by
          dsimp [A, B, C]
          ring
        rw [he]
        exact mul_ne_zero (by positivity) (sub_ne_zero.mpr hab4)
      obtain ⟨u, v, hu, hv, hnew⟩ :=
        refine A B C x M (by dsimp [A]; positivity) (by dsimp [B]; positivity)
          (by dsimp [C]; positivity) hx hM hdisc
      refine ⟨x + M * u, M * v, by positivity, by positivity, ?_⟩
      intro t k hk hkj z
      have he : x + M * u + M * v * t = x + M * (u + v * t) := by ring
      rw [he]
      by_cases h : k = j
      · subst k
        have he' (y : ℤ) :
            4 * ((j : ℤ) - 2) * twice n y + ((j : ℤ) - 4) ^ 2 = quad A B C y := by
          dsimp [twice, quad, A, B, C, a, b]
          ring
        rw [he']
        exact hnew t z
      · exact hold _ k hk (by omega) z
    · exact ⟨x, M, hx, hM, fun t k hk hkj => hold t k hk (by omega)⟩

end OMA.S_oeis_a176948

open OMA.S_oeis_a176948 in
theorem OMA.solution : type_of% @OMA.S_oeis_a176948.main := by
  intro n hn h6
  obtain ⟨x, M, hx, _, hav⟩ := avoidEarlier n hn h6 n le_rfl
  let m := x.toNat + 1
  have hm : 1 ≤ m := by dsimp [m]; omega
  have hmx : (m : ℤ) = x + 1 := by
    dsimp [m]
    rw [Int.toNat_of_nonneg hx]
  let N := (n - 2) * (m.choose 2) + m
  have hchooseNat : 2 * m.choose 2 = m * (m - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hchoose : 2 * (m.choose 2 : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
    exact_mod_cast hchooseNat
  have hN : 2 * (N : ℤ) = twice n x := by
    dsimp [N, twice]
    push_cast [Nat.cast_sub (show 2 ≤ n by omega)]
    linear_combination ((n : ℤ) - 2) * hchoose +
      (((n : ℤ) - 2) * ((m : ℤ) + x) + 2) * hmx
  refine ⟨N, ⟨m, hm, ?_⟩, ?_⟩
  · rw [hN, hmx]
    dsimp [twice]
    ring
  · intro k hk hkn hG
    obtain ⟨l, _, hl⟩ := hG
    have hs := hav 0 k hk hkn (2 * ((k : ℤ) - 2) * (l : ℤ) - ((k : ℤ) - 4))
    simp only [mul_zero, add_zero] at hs
    apply hs
    rw [← hN, hl]
    ring
