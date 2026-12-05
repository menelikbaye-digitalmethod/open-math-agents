import OMAStatements.S_oeis_a350905
import Mathlib

/-!
OEIS A350905 and A350176: a composite member of the intersection

Credit: @minilozio

The claim fails for `k = (3 ^ m + 1) / 2` with `m = 1064655718296975200 = 2^5 * 5^2 * 11^2 * 17^2 * 1321 * 3851 * 7481`.

Why. Put `a = 3 ^ m`. The single numerical fact used is `3 ^ m % (4 * m * (m - 1)) = 1`
(here `m - 1 = 41 * 1181 * 1871 * 5501 * 2136289`), checked by repeated squaring in the kernel.
Write `a = 2 * L + 1`; then `k = L + 1`, `k - 1 = L`, `k - 2 = L - 1 = 3 * w` with `3 ^ (m - 1) = 2 * w + 1`,
and `L` is a multiple of `2 * m * (m - 1)`. Hence

* `k` divides `a + 1`, so `3 ^ (2 * m) = 1` modulo `k`, and `2 * m` divides `L`: `3 ^ L = 1` modulo `k`;
* `L` divides `a - 1`, so `3 ^ m = 1` modulo `L`, and `m` divides `L`: `3 ^ L = 1` modulo `L`;
* `w` divides `3 ^ (m - 1) - 1` and `m - 1` divides `L`: `3 ^ L = 1` modulo `w`.

The numbers `k`, `L`, `w` are pairwise coprime, so `k * (k - 1) * (k - 2) = 6 * choose k 3` divides
`3 * (3 ^ L - 1) = 3 ^ k - 3`, and both binomial coefficients of the statement are multiples of `choose k 3`.
Finally `k` is composite because `m = 5 * t` and `3 ^ t + 1` divides `3 ^ m + 1`.
-/

/-- Modular exponentiation by repeated squaring, with fuel. -/
def A350905_pm : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, p => 1 % p
  | f + 1, a, e, p =>
    if e = 0 then 1 % p
    else if e % 2 = 0 then A350905_pm f (a * a % p) (e / 2) p
    else a * A350905_pm f (a * a % p) (e / 2) p % p

theorem A350905_pm_spec : ∀ (f a e p : ℕ), e < 2 ^ f → A350905_pm f a e p = a ^ e % p := by
  intro f
  induction f with
  | zero =>
    intro a e p h
    have he : e = 0 := by simpa using h
    subst he
    simp [A350905_pm]
  | succ f ih =>
    intro a e p h
    unfold A350905_pm
    by_cases he : e = 0
    · subst he; simp
    · rw [if_neg he]
      have hlt : e / 2 < 2 ^ f := by
        rw [pow_succ] at h
        omega
      have ih' := ih (a * a % p) (e / 2) p hlt
      have hsq : (a * a % p) ^ (e / 2) % p = (a * a) ^ (e / 2) % p := by
        rw [Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]
      by_cases h2 : e % 2 = 0
      · rw [if_pos h2, ih', hsq]
        have : e = 2 * (e / 2) := by omega
        conv_rhs => rw [this, pow_mul]
        rw [pow_two]
      · rw [if_neg h2, ih', Nat.mul_mod, Nat.mod_mod, hsq, ← Nat.mul_mod]
        have : e = 2 * (e / 2) + 1 := by omega
        conv_rhs => rw [this, pow_succ, pow_mul]
        rw [pow_two, mul_comm]

theorem A350905_six_choose (n : ℕ) : 6 * (n + 2).choose 3 = (n + 2) * (n + 1) * n := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
  simp [Nat.descFactorial_succ, Nat.factorial] at h
  linarith

theorem A350905_key (m t : ℕ) (hm : m = 5 * t) (ht : 0 < t)
    (h : 3 ^ m % (4 * m * (m - 1)) = 1) :
    3 ≤ (3 ^ m + 1) / 2 ∧
    ((3 ^ m + 1) / 2).choose 3 ∣ Nat.choose (3 ^ ((3 ^ m + 1) / 2) - 3) 2 ∧
    ((3 ^ m + 1) / 2).choose 3 ∣ Nat.choose (3 ^ ((3 ^ m + 1) / 2) - 2) 3 ∧
    ¬ Nat.Prime ((3 ^ m + 1) / 2) := by
  have hm5 : 5 ≤ m := by omega
  have ha243 : 243 ≤ 3 ^ m := by
    calc 243 = 3 ^ 5 := by norm_num
      _ ≤ 3 ^ m := Nat.pow_le_pow_right (by norm_num) hm5
  obtain ⟨c, hc⟩ : ∃ c, 3 ^ m = 4 * m * (m - 1) * c + 1 := by
    refine ⟨3 ^ m / (4 * m * (m - 1)), ?_⟩
    have h0 := Nat.div_add_mod (3 ^ m) (4 * m * (m - 1))
    rw [h] at h0
    exact h0.symm
  obtain ⟨L, hL⟩ : ∃ L, L = 2 * m * (m - 1) * c := ⟨_, rfl⟩
  have haL : 3 ^ m = 2 * L + 1 := by rw [hc, hL]; ring
  have hK : (3 ^ m + 1) / 2 = L + 1 := by omega
  rw [hK]
  have hL121 : 121 ≤ L := by omega
  have hpow : 3 ^ m = 3 ^ (m - 1) * 3 := by
    rw [← pow_succ]; congr 1; omega
  obtain ⟨w, hw⟩ : ∃ w, 3 ^ (m - 1) = 2 * w + 1 := ⟨3 ^ (m - 1) / 2, by omega⟩
  have hLw : L = 3 * w + 1 := by omega
  have hLe : L = 2 * (m * (m - 1) * c) := by rw [hL]; ring
  have hwodd : Odd w := ⟨w / 2, by omega⟩
  -- the three congruences 3 ^ L = 1
  have h1K : 3 ^ L ≡ 1 [MOD L + 1] := by
    have e1 : 3 ^ (2 * m) = (L + 1) * (4 * L) + 1 := by
      rw [mul_comm 2 m, pow_mul, haL]; ring
    have h0 : 3 ^ (2 * m) ≡ 1 [MOD L + 1] := by
      rw [e1]; exact Nat.mul_add_mod _ _ _
    have eL : L = 2 * m * ((m - 1) * c) := by rw [hL]; ring
    have h2 := h0.pow ((m - 1) * c)
    rw [← pow_mul, ← eL, one_pow] at h2
    exact h2
  have h1L : 3 ^ L ≡ 1 [MOD L] := by
    have h0 : 3 ^ m ≡ 1 [MOD L] := by
      rw [haL, mul_comm 2 L]; exact Nat.mul_add_mod _ _ _
    have eL : L = m * (2 * (m - 1) * c) := by rw [hL]; ring
    have h2 := h0.pow (2 * (m - 1) * c)
    rw [← pow_mul, ← eL, one_pow] at h2
    exact h2
  have h1w : 3 ^ L ≡ 1 [MOD w] := by
    have h0 : 3 ^ (m - 1) ≡ 1 [MOD w] := by
      rw [hw, mul_comm 2 w]; exact Nat.mul_add_mod _ _ _
    have eL : L = (m - 1) * (2 * m * c) := by rw [hL]; ring
    have h2 := h0.pow (2 * m * c)
    rw [← pow_mul, ← eL, one_pow] at h2
    exact h2
  have hone : 1 ≤ 3 ^ L := Nat.one_le_pow _ _ (by norm_num)
  have dK : L + 1 ∣ 3 ^ L - 1 := (Nat.modEq_iff_dvd' hone).mp h1K.symm
  have dL : L ∣ 3 ^ L - 1 := (Nat.modEq_iff_dvd' hone).mp h1L.symm
  have dw : w ∣ 3 ^ L - 1 := (Nat.modEq_iff_dvd' hone).mp h1w.symm
  -- coprimality
  have cKL : Nat.Coprime (L + 1) L := Nat.coprime_self_add_left.mpr (Nat.coprime_one_left L)
  have cLw : Nat.Coprime L w := by
    rw [hLw, add_comm]
    exact (Nat.coprime_add_mul_right_left 1 w 3).mpr (Nat.coprime_one_left w)
  have cKw : Nat.Coprime (L + 1) w := by
    have e : L + 1 = 2 + 3 * w := by omega
    rw [e]
    exact (Nat.coprime_add_mul_right_left 2 w 3).mpr (Nat.coprime_two_left.mpr hwodd)
  have dall : (L + 1) * L * w ∣ 3 ^ L - 1 :=
    Nat.Coprime.mul_dvd_of_dvd_of_dvd (Nat.Coprime.mul_left cKw cLw)
      (Nat.Coprime.mul_dvd_of_dvd_of_dvd cKL dK dL) dw
  obtain ⟨j, hj⟩ := dall
  obtain ⟨R, hR⟩ : ∃ R, 3 ^ L = R + 1 := ⟨3 ^ L - 1, by omega⟩
  have hRj : R = (L + 1) * L * w * j := by rw [← hj]; omega
  have e3 : 3 ^ (L + 1) - 3 = 3 * R := by rw [pow_succ, hR]; omega
  have e2 : 3 ^ (L + 1) - 2 = 3 * R + 1 := by rw [pow_succ, hR]; omega
  rw [e3, e2]
  have h6 : 6 * (L + 1).choose 3 = (L + 1) * L * (3 * w) := by
    have h6' := A350905_six_choose (3 * w)
    have e : L + 1 = 3 * w + 2 := by omega
    rw [e, h6', hLw]
  obtain ⟨cK, hcK⟩ : ∃ cK, cK = (L + 1).choose 3 := ⟨_, rfl⟩
  rw [← hcK] at h6 ⊢
  have hT : 3 * R = 6 * cK * j := by rw [hRj, h6]; ring
  have hR1 : 1 ≤ R := by
    have : 3 ≤ 3 ^ L := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ L := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  obtain ⟨s, hs⟩ : ∃ s, 3 * R = s + 1 := ⟨3 * R - 1, by omega⟩
  refine ⟨by omega, ?_, ?_, ?_⟩
  · -- choose (3 R) 2
    rw [Nat.choose_two_right, hs, Nat.add_sub_cancel]
    have e : (s + 1) * s / 2 = cK * (3 * j * s) :=
      Nat.div_eq_of_eq_mul_left (by norm_num) (by rw [← hs, hT]; ring)
    rw [e]
    exact Dvd.intro _ rfl
  · -- choose (3 R + 1) 3
    have e : 3 * R + 1 = s + 2 := by omega
    rw [e]
    have h6s := A350905_six_choose s
    have e' : (s + 2).choose 3 = cK * ((s + 2) * j * s) := by
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 6)
      rw [h6s, ← hs, hT]; ring
    rw [e']
    exact Dvd.intro _ rfl
  · -- not prime
    obtain ⟨v, hv⟩ : Odd (3 ^ t) := Odd.pow (by decide)
    have hdiv : 3 ^ t + 1 ∣ (3 ^ t) ^ 5 + 1 ^ 5 :=
      Odd.nat_add_dvd_pow_add_pow (3 ^ t) 1 (by decide)
    have e5 : (3 ^ t) ^ 5 = 3 ^ m := by rw [← pow_mul, hm, mul_comm]
    rw [e5, one_pow, haL, hv] at hdiv
    obtain ⟨x, hx⟩ := hdiv
    have hd : v + 1 ∣ L + 1 := by
      refine ⟨x, ?_⟩
      apply Nat.eq_of_mul_eq_mul_left (by norm_num : 0 < 2)
      rw [← mul_assoc]
      have : 2 * (v + 1) = 2 * v + 1 + 1 := by ring
      rw [this, ← hx]; ring
    have hv3 : 3 ≤ 3 ^ t := by
      calc 3 = 3 ^ 1 := by norm_num
        _ ≤ 3 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    have hlt : 3 ^ t < 3 ^ m := Nat.pow_lt_pow_right (by norm_num) (by omega)
    exact Nat.not_prime_of_dvd_of_lt hd (by omega) (by omega)

theorem A350905_nf :
    3 ^ 1064655718296975200 % (4 * 1064655718296975200 * (1064655718296975200 - 1)) = 1 := by
  rw [← A350905_pm_spec 64 3 1064655718296975200 _ (by norm_num)]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a350905.main) := by
  intro hmain
  have key := A350905_key 1064655718296975200 212931143659395040 (by norm_num) (by norm_num) A350905_nf
  exact key.2.2.2 (hmain _ key.1 key.2.1 key.2.2.1)
