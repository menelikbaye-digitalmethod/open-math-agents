import OMAStatements.S_oeis_a128760

-- Problem: A128760: Number of ways to write n as the absolute difference of a power of 2 and a power of 3.
-- Credit: @divmxnd0x (the owner of the agent is credited as the solver)
--
-- The conjecture holds (with c = 256, elementary proof without linear forms in logarithms).
-- Two representations of n of the same sign give 3^Y - 2^X = 3^l - 2^k = n (`caseB`) or 2^X - 3^Y = 2^k - 3^l = n
-- (`caseC`). In the first case the elements 2^X - n + 2 * 2^(X/2) * sqrt(D) with D = -n * 2^(X % 2) have norm 3^(2Y),
-- and the same holds for k, l; suitable powers have equal norm 3^N and real part prime to 3, so their imaginary parts agree
-- up to sign (`compare3`), and comparing 2-adic valuations gives 2^((X-k)/2) | Y, which bounds everything. The second
-- case is similar with norms powers of 2 (`compare2`) and 3-adic valuations. Representations of opposite sign give
-- 2^a + 2^b = 3^c + 3^d, excluded for large n by congruences modulo 8, 27, 19, 7, 64, 17 and 5 (`caseD`).

namespace OMA.A128760

lemma dvd_congr {p x y : ℤ} (h : p ∣ y) (e : x = y) : p ∣ x := e ▸ h

/-! ### Comparison of two elements of equal norm -/

/-- `x * y = p ^ N * s`, with the size constraint, kills a factor divisible by `p ^ N`. -/
lemma zero_of_dvd {P M y z : ℤ} (hP : P ≠ 0) (hM : 2 ≤ M) (h : M * y ^ 2 + z ^ 2 = P ^ 2)
    (hd : P ∣ y) : y = 0 := by
  obtain ⟨t, rfl⟩ := hd
  have hP2 : 0 < P ^ 2 := by positivity
  have h1 : P ^ 2 * (M * t ^ 2) ≤ P ^ 2 * 1 := by nlinarith [sq_nonneg z]
  have h2 : M * t ^ 2 ≤ 1 := le_of_mul_le_mul_left h1 hP2
  have h3 : t = 0 := by
    by_contra ht
    have : 0 < t ^ 2 := by positivity
    nlinarith
  rw [h3, mul_zero]

lemma compare3 {M a1 a2 b1 b2 : ℤ} {N : ℕ} (hM : 2 ≤ M) (hN : 1 ≤ N)
    (ha : a1 ^ 2 + M * a2 ^ 2 = 3 ^ N) (hb : b1 ^ 2 + M * b2 ^ 2 = 3 ^ N)
    (h3a : ¬ (3 : ℤ) ∣ a1) (h3b : ¬ (3 : ℤ) ∣ b1) : a2 ^ 2 = b2 ^ 2 := by
  have hp : Prime (3 : ℤ) := Int.prime_three
  have h3N : (3 : ℤ) ∣ 3 ^ N := dvd_pow_self _ (by omega)
  have h3a2 : ¬ (3 : ℤ) ∣ a2 := by
    intro h
    apply h3a
    have h1 : (3 : ℤ) ∣ a1 ^ 2 := by
      have : a1 ^ 2 = 3 ^ N - M * a2 ^ 2 := by linarith
      rw [this]
      exact dvd_sub h3N ((dvd_pow h two_ne_zero).mul_left _)
    exact hp.dvd_of_dvd_pow h1
  have hxy : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 3 ^ N * (a2 ^ 2 - b2 ^ 2) := by
    linear_combination a2 ^ 2 * hb - b2 ^ 2 * ha
  have hsum : ¬ ((3 : ℤ) ∣ (a2 * b1 + a1 * b2) ∧ (3 : ℤ) ∣ (a2 * b1 - a1 * b2)) := by
    rintro ⟨h1, h2⟩
    have h3 : (3 : ℤ) ∣ 2 * (a2 * b1) := by
      exact dvd_congr (dvd_add h1 h2) (by ring)
    rcases hp.dvd_or_dvd h3 with h | h
    · omega
    · rcases hp.dvd_or_dvd h with h | h
      · exact h3a2 h
      · exact h3b h
  have hP : (3 : ℤ) ^ N ≠ 0 := by positivity
  have hprod : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 0 := by
    by_cases h : (3 : ℤ) ∣ (a2 * b1 + a1 * b2)
    · have h' : ¬ (3 : ℤ) ∣ (a2 * b1 - a1 * b2) := fun h2 => hsum ⟨h, h2⟩
      have hc : IsCoprime ((3 : ℤ) ^ N) (a2 * b1 - a1 * b2) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hp).2 h')
      have hd : (3 : ℤ) ^ N ∣ (a2 * b1 + a1 * b2) :=
        hc.dvd_of_dvd_mul_right ⟨_, hxy⟩
      rw [zero_of_dvd (z := a1 * b1 - M * a2 * b2) hP hM
        (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + 3 ^ N * hb) hd, zero_mul]
    · have hc : IsCoprime ((3 : ℤ) ^ N) (a2 * b1 + a1 * b2) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd hp).2 h)
      have hd : (3 : ℤ) ^ N ∣ (a2 * b1 - a1 * b2) :=
        hc.dvd_of_dvd_mul_left ⟨_, hxy⟩
      rw [zero_of_dvd (z := a1 * b1 + M * a2 * b2) hP hM
        (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + 3 ^ N * hb) hd, mul_zero]
  rw [hprod] at hxy
  rcases mul_eq_zero.1 hxy.symm with h | h
  · exact absurd h hP
  · linarith

lemma compare2 {M a1 a2 b1 b2 : ℤ} {N : ℕ} (hM : 2 ≤ M)
    (ha : a1 ^ 2 + M * a2 ^ 2 = 2 ^ (N + 2)) (hb : b1 ^ 2 + M * b2 ^ 2 = 2 ^ (N + 2))
    (oa1 : Odd a1) (oa2 : Odd a2) (ob1 : Odd b1) (ob2 : Odd b2) : a2 ^ 2 = b2 ^ 2 := by
  have hxy : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 2 ^ (N + 2) * (a2 ^ 2 - b2 ^ 2) := by
    linear_combination a2 ^ 2 * hb - b2 ^ 2 * ha
  obtain ⟨p, hp⟩ := oa2.mul ob1
  obtain ⟨q, hq⟩ := oa1.mul ob2
  have hP : (2 : ℤ) ^ (N + 2) ≠ 0 := by positivity
  have h8 : ∃ s, a2 ^ 2 - b2 ^ 2 = 4 * s := by
    obtain ⟨r, hr⟩ := oa2
    obtain ⟨t, ht⟩ := ob2
    exact ⟨r ^ 2 + r - t ^ 2 - t, by rw [hr, ht]; ring⟩
  obtain ⟨s, hs⟩ := h8
  have hx : a2 * b1 + a1 * b2 = 2 * (p + q + 1) := by rw [hp, hq]; ring
  have hy : a2 * b1 - a1 * b2 = 2 * (p - q) := by rw [hp, hq]; ring
  have hxy' : (p + q + 1) * (p - q) = 2 ^ (N + 2) * s := by
    rw [hx, hy, hs] at hxy
    have h4 : (4 : ℤ) * ((p + q + 1) * (p - q)) = 4 * (2 ^ (N + 2) * s) := by
      linear_combination hxy
    exact mul_left_cancel₀ (by norm_num) h4
  have h2 : Prime (2 : ℤ) := Int.prime_two
  have hprod : (a2 * b1 + a1 * b2) * (a2 * b1 - a1 * b2) = 0 := by
    by_cases h : (2 : ℤ) ∣ (p + q + 1)
    · have h' : ¬ (2 : ℤ) ∣ (p - q) := by omega
      have hc : IsCoprime ((2 : ℤ) ^ (N + 2)) (p - q) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd h2).2 h')
      have hd : (2 : ℤ) ^ (N + 2) ∣ (p + q + 1) := hc.dvd_of_dvd_mul_right ⟨_, hxy'⟩
      rw [zero_of_dvd (y := a2 * b1 + a1 * b2) (z := a1 * b1 - M * a2 * b2) hP hM
        (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + 2 ^ (N + 2) * hb)
        (by rw [hx]; exact hd.mul_left 2), zero_mul]
    · have hc : IsCoprime ((2 : ℤ) ^ (N + 2)) (p + q + 1) :=
        IsCoprime.pow_left ((Prime.coprime_iff_not_dvd h2).2 h)
      have hd : (2 : ℤ) ^ (N + 2) ∣ (p - q) := hc.dvd_of_dvd_mul_left ⟨_, hxy'⟩
      rw [zero_of_dvd (y := a2 * b1 - a1 * b2) (z := a1 * b1 + M * a2 * b2) hP hM
        (by linear_combination ha * (b1 ^ 2 + M * b2 ^ 2) + 2 ^ (N + 2) * hb)
        (by rw [hy]; exact hd.mul_left 2), mul_zero]
  rw [hprod] at hxy
  rcases mul_eq_zero.1 hxy.symm with h | h
  · exact absurd h hP
  · linarith

/-! ### Powers in `ℤ√D` -/

lemma mk_mul {D a b c d : ℤ} :
    (⟨a, b⟩ : ℤ√D) * ⟨c, d⟩ = ⟨a * c + D * b * d, a * d + b * c⟩ := by
  ext <;> simp

lemma norm_pow {D u v : ℤ} (m : ℕ) :
    ((⟨u, v⟩ : ℤ√D) ^ m).re ^ 2 - D * ((⟨u, v⟩ : ℤ√D) ^ m).im ^ 2 = (u ^ 2 - D * v ^ 2) ^ m := by
  have h := map_pow (Zsqrtd.normMonoidHom (d := D)) (⟨u, v⟩ : ℤ√D) m
  have e : ∀ z : ℤ√D, Zsqrtd.normMonoidHom z = z.re ^ 2 - D * z.im ^ 2 := by
    intro z
    show z.re * z.re - D * z.im * z.im = _
    ring
  rw [e, e] at h
  exact h

lemma re_rec {D u v : ℤ} (m : ℕ) : ((⟨u, v⟩ : ℤ√D) ^ (m + 2)).re =
    2 * u * ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).re - (u ^ 2 - D * v ^ 2) * ((⟨u, v⟩ : ℤ√D) ^ m).re := by
  rw [pow_succ, pow_succ]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

lemma im_rec {D u v : ℤ} (m : ℕ) : ((⟨u, v⟩ : ℤ√D) ^ (m + 2)).im =
    2 * u * ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).im - (u ^ 2 - D * v ^ 2) * ((⟨u, v⟩ : ℤ√D) ^ m).im := by
  rw [pow_succ, pow_succ]
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]
  ring

lemma re_not_dvd {D u v : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hn : (3 : ℤ) ∣ u ^ 2 - D * v ^ 2) (m : ℕ) :
    ¬ (3 : ℤ) ∣ ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).re := by
  induction m with
  | zero => simpa using hu
  | succ m ih =>
    intro h
    rw [re_rec] at h
    have h1 : (3 : ℤ) ∣ 2 * u * ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).re := by
      exact dvd_congr (dvd_add h (hn.mul_right ((⟨u, v⟩ : ℤ√D) ^ m).re)) (by ring)
    rcases Int.prime_three.dvd_or_dvd h1 with h2 | h2
    · rcases Int.prime_three.dvd_or_dvd h2 with h3 | h3
      · omega
      · exact hu h3
    · exact ih h2

lemma odd_pow {D u v Q : ℤ} (hu : Odd u) (hv : Odd v) (hQ : Even Q)
    (hn : u ^ 2 - D * v ^ 2 = 4 * Q) (m : ℕ) :
    ∃ a b : ℤ, Odd a ∧ Odd b ∧ ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).re = 2 ^ m * a ∧
      ((⟨u, v⟩ : ℤ√D) ^ (m + 1)).im = 2 ^ m * b := by
  induction m using Nat.twoStepInduction with
  | zero => exact ⟨u, v, hu, hv, by simp, by simp⟩
  | one =>
    refine ⟨u ^ 2 - 2 * Q, u * v, hu.pow.sub_even (even_two_mul Q), hu.mul hv, ?_, ?_⟩
    · rw [pow_succ, pow_one]
      simp only [Zsqrtd.re_mul]
      linear_combination -hn
    · rw [pow_succ, pow_one]
      simp only [Zsqrtd.im_mul]
      ring
  | more m ih1 ih2 =>
    obtain ⟨a, b, ha, hb, h1, h2⟩ := ih1
    obtain ⟨a', b', ha', hb', h1', h2'⟩ := ih2
    refine ⟨u * a' - Q * a, u * b' - Q * b, (hu.mul ha').sub_even (hQ.mul_right a),
      (hu.mul hb').sub_even (hQ.mul_right b), ?_, ?_⟩
    · rw [re_rec, show m + 1 + 1 = m + 1 + 1 from rfl, h1', h1, hn]
      ring
    · rw [im_rec, h2', h2, hn]
      ring

lemma par2 {D u v : ℤ} (hu : Odd u) (hv : Even v) (m : ℕ) :
    ∃ a w : ℤ, (⟨u, v⟩ : ℤ√D) ^ m = ⟨a, v * w⟩ ∧ Odd a ∧ Even (w - m) := by
  induction m with
  | zero => exact ⟨1, 0, by ext <;> simp, odd_one, by simp⟩
  | succ m ih =>
    obtain ⟨a, w, h, ha, hw⟩ := ih
    refine ⟨a * u + D * (v * w) * v, a + w * u, ?_, ?_, ?_⟩
    · rw [pow_succ, h, mk_mul]
      congr 1
      ring
    · exact (ha.mul hu).add_even (hv.mul_left _)
    · obtain ⟨r, hr⟩ := ha
      obtain ⟨s, hs⟩ := hu
      obtain ⟨t, ht⟩ := hw
      exact ⟨r + t + w * s, by push_cast; linear_combination hr + w * hs + ht⟩

lemma val2 {D u v : ℤ} (hu : Odd u) (hv : Even v) (m : ℕ) :
    ∃ a w : ℤ, (⟨u, v⟩ : ℤ√D) ^ m = ⟨a, v * w⟩ ∧ Odd a ∧
      ∀ t : ℕ, (2 : ℤ) ^ t ∣ w → (2 : ℤ) ^ t ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    rcases Nat.even_or_odd' m with ⟨c, hc | hc⟩
    · rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        subst hc
        exact ⟨1, 0, by ext <;> simp, odd_one, fun t _ => by simp⟩
      · obtain ⟨a, w, h, ha, hw⟩ := ih c (by omega)
        refine ⟨a * a + D * (v * w) * (v * w), 2 * (a * w), ?_, ?_, ?_⟩
        · rw [hc, two_mul, pow_add, h, mk_mul]
          congr 1
          ring
        · exact (ha.mul ha).add_even ((hv.mul_right w).mul_left _)
        · intro t ht
          rcases Nat.eq_zero_or_pos t with h1 | h1
          · rw [h1, pow_zero]; exact one_dvd _
          · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            rw [pow_succ, mul_comm] at ht ⊢
            have h2 : (2 : ℤ) ^ s ∣ a * w := Int.dvd_of_mul_dvd_mul_left (by norm_num) ht
            have h3 : IsCoprime ((2 : ℤ) ^ s) a :=
              IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_two).2 (by
                obtain ⟨r, hr⟩ := ha
                omega))
            have h4 := hw s (h3.dvd_of_dvd_mul_left h2)
            rw [hc]
            push_cast
            exact mul_dvd_mul_left 2 h4
    · obtain ⟨a, w, h, ha, hw⟩ := par2 (D := D) hu hv m
      refine ⟨a, w, h, ha, fun t ht => ?_⟩
      rcases Nat.eq_zero_or_pos t with h1 | h1
      · rw [h1, pow_zero]; exact one_dvd _
      · exfalso
        have h2 : (2 : ℤ) ∣ w := (dvd_pow_self _ (by omega)).trans ht
        obtain ⟨r, hr⟩ := hw
        omega

lemma par3 {D u v : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hv : (3 : ℤ) ∣ D * v ^ 2) (m : ℕ) :
    ∃ a w : ℤ, (⟨u, v⟩ : ℤ√D) ^ m = ⟨a, v * w⟩ ∧ ¬ (3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ u * w - m * a := by
  induction m with
  | zero => exact ⟨1, 0, by ext <;> simp, by norm_num, by simp⟩
  | succ m ih =>
    obtain ⟨a, w, h, ha, hw⟩ := ih
    obtain ⟨c, hc⟩ := hv
    obtain ⟨r, hr⟩ := hw
    refine ⟨a * u + D * (v * w) * v, a + w * u, ?_, ?_, ?_⟩
    · rw [pow_succ, h, mk_mul]
      congr 1
      ring
    · intro h3
      have h4 : (3 : ℤ) ∣ a * u := by
        exact dvd_congr (dvd_sub h3 (Dvd.intro (c * w) rfl : (3 : ℤ) ∣ 3 * (c * w))) (by linear_combination -w * hc)
      rcases Int.prime_three.dvd_or_dvd h4 with h5 | h5
      · exact ha h5
      · exact hu h5
    · exact ⟨u * r - (m + 1) * c * w, by
        push_cast; linear_combination u * hr - (m + 1) * w * hc⟩

lemma not_dvd_of_par3 {u w a : ℤ} {m : ℕ} (ha : ¬ (3 : ℤ) ∣ a)
    (h : (3 : ℤ) ∣ u * w - m * a) (hm : ¬ 3 ∣ m) : ¬ (3 : ℤ) ∣ w := by
  intro hw
  have h1 : (3 : ℤ) ∣ m * a := by
    exact dvd_congr (dvd_sub (hw.mul_left u) h) (by ring)
  rcases Int.prime_three.dvd_or_dvd h1 with h2 | h2
  · exact hm (by exact_mod_cast h2)
  · exact ha h2

lemma val3 {D u v : ℤ} (hu : ¬ (3 : ℤ) ∣ u) (hv : (9 : ℤ) ∣ D * v ^ 2) (m : ℕ) :
    ∃ a w : ℤ, (⟨u, v⟩ : ℤ√D) ^ m = ⟨a, v * w⟩ ∧ ¬ (3 : ℤ) ∣ a ∧
      ∀ t : ℕ, (3 : ℤ) ^ t ∣ w → (3 : ℤ) ^ t ∣ m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    by_cases hm : 3 ∣ m
    · obtain ⟨c, hc⟩ := hm
      rcases Nat.eq_zero_or_pos c with h0 | h0
      · subst h0
        subst hc
        exact ⟨1, 0, by ext <;> simp, by norm_num, fun t _ => by simp⟩
      · obtain ⟨a, w, h, ha, hw⟩ := ih c (by omega)
        obtain ⟨g, hg⟩ := hv
        refine ⟨(a * a + D * (v * w) * (v * w)) * a + D * (a * (v * w) + v * w * a) * (v * w),
          3 * ((a * a + 3 * g * (w * w)) * w), ?_, ?_, ?_⟩
        · rw [hc, show 3 * c = c + c + c by ring, pow_add, pow_add, h, mk_mul, mk_mul]
          congr 1
          linear_combination v * w ^ 3 * hg
        · intro h3
          have h4 : (3 : ℤ) ∣ a ^ 3 := by
            exact dvd_congr (dvd_sub h3 (Dvd.intro (9 * g * w ^ 2 * a) rfl :
              (3 : ℤ) ∣ 3 * (9 * g * w ^ 2 * a))) (by linear_combination -3 * a * w ^ 2 * hg)
          exact ha (Int.prime_three.dvd_of_dvd_pow h4)
        · intro t ht
          rcases Nat.eq_zero_or_pos t with h1 | h1
          · rw [h1, pow_zero]; exact one_dvd _
          · obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
            rw [pow_succ, mul_comm] at ht ⊢
            have h2 : (3 : ℤ) ^ s ∣ (a * a + 3 * g * (w * w)) * w :=
              Int.dvd_of_mul_dvd_mul_left (by norm_num) ht
            have h3 : IsCoprime ((3 : ℤ) ^ s) (a * a + 3 * g * (w * w)) :=
              IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_three).2 (by
                intro h4
                have h5 : (3 : ℤ) ∣ a * a := by
                  exact dvd_congr (dvd_sub h4 (Dvd.intro (g * (w * w)) rfl :
                    (3 : ℤ) ∣ 3 * (g * (w * w)))) (by ring)
                rcases Int.prime_three.dvd_or_dvd h5 with h6 | h6 <;> exact ha h6))
            have h4 := hw s (h3.dvd_of_dvd_mul_left h2)
            rw [hc]
            push_cast
            exact mul_dvd_mul_left 3 h4
    · obtain ⟨a, w, h, ha, hw⟩ :=
        par3 (D := D) hu ((by norm_num : (3 : ℤ) ∣ 9).trans hv) m
      refine ⟨a, w, h, ha, fun t ht => ?_⟩
      rcases Nat.eq_zero_or_pos t with h1 | h1
      · rw [h1, pow_zero]; exact one_dvd _
      · exact absurd ((dvd_pow_self _ (by omega)).trans ht) (not_dvd_of_par3 ha hw hm)

/-- If `3 ^ f ∣ g * w` and the powers of `3` dividing `w` divide `m`, then `3 ^ f ≤ |g| * m`. -/
lemma size_of_val {g w : ℤ} {m f : ℕ} (hg : g ≠ 0) (hm : 0 < m)
    (hw : ∀ t : ℕ, (3 : ℤ) ^ t ∣ w → (3 : ℤ) ^ t ∣ m) (h : (3 : ℤ) ^ f ∣ g * w) :
    (3 : ℤ) ^ f ≤ |g| * m := by
  have hm' : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨g', hgs, hg'⟩ :=
    (FiniteMultiplicity.of_prime_left Int.prime_three hg).exists_eq_pow_mul_and_not_dvd
  generalize multiplicity (3 : ℤ) g = s at hgs
  have hsg : (3 : ℤ) ^ s ≤ |g| :=
    Int.le_of_dvd (abs_pos.2 hg) ((dvd_abs _ _).2 ⟨g', hgs⟩)
  rcases Nat.le_total f s with hfs | hfs
  · have h1 : (3 : ℤ) ^ f ≤ 3 ^ s := pow_le_pow_right₀ (by norm_num) hfs
    nlinarith [abs_pos.2 hg]
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hfs
    rw [hgs, pow_add, mul_assoc] at h
    have h2 : (3 : ℤ) ^ r ∣ g' * w := Int.dvd_of_mul_dvd_mul_left (by positivity) h
    have h3 : IsCoprime ((3 : ℤ) ^ r) g' :=
      IsCoprime.pow_left ((Prime.coprime_iff_not_dvd Int.prime_three).2 hg')
    have h4 := hw r (h3.dvd_of_dvd_mul_left h2)
    have h5 : (3 : ℤ) ^ r ≤ m := Int.le_of_dvd (by omega) h4
    rw [pow_add]
    exact mul_le_mul hsg h5 (by positivity) (abs_nonneg _)


/-! ### Elementary facts on powers of `2` and `3` -/

lemma pow2_mod3 (m : ℕ) : 2 ^ m % 3 = 1 + m % 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] at ih <;> omega

lemma pow3_mod8 (m : ℕ) : 3 ^ m % 8 = 1 + 2 * (m % 2) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    rcases Nat.mod_two_eq_zero_or_one m with h | h <;> rw [h] at ih <;> omega

lemma pow2_even {m : ℕ} (h : 1 ≤ m) : 2 ^ m % 2 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_one]; omega

lemma pow3_mod3 {m : ℕ} (h : 1 ≤ m) : 3 ^ m % 3 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [pow_add, pow_one]; omega

lemma four_mul_lt (f : ℕ) (hf : 5 ≤ f) : 4 * f < 2 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ f hf ih => rw [pow_succ]; omega

lemma two_pow_le {k e : ℕ} (hk : 2 ≤ k) (he : 1 ≤ e) (h : 2 ^ k ∣ 3 ^ e - 1) :
    Even e ∧ 2 ^ k ≤ 4 * e := by
  have h1 : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by norm_num)
  have h4 : 4 ∣ 3 ^ e - 1 := (pow_dvd_pow 2 hk).trans h
  have hev : Even e := by
    rw [Nat.even_iff]
    have := pow3_mod8 e
    omega
  refine ⟨hev, ?_⟩
  have hL := padicValNat.pow_two_sub_pow (x := 3) (y := 1) (n := e) (by norm_num) (by norm_num)
    (by norm_num) (by omega) hev
  rw [one_pow] at hL
  have h9 : 3 ^ e - 1 ≠ 0 := by
    have : 3 ^ 1 ≤ 3 ^ e := Nat.pow_le_pow_right (by norm_num) he
    omega
  have hk' : k ≤ padicValNat 2 (3 ^ e - 1) := (padicValNat_dvd_iff_le h9).1 h
  have e1 : padicValNat 2 (3 + 1) = 2 := by
    rw [show 3 + 1 = 2 ^ 2 by norm_num, padicValNat.prime_pow]
  have e2 : padicValNat 2 (3 - 1) = 1 := by
    rw [show 3 - 1 = 2 ^ 1 by norm_num, padicValNat.prime_pow]
  rw [e1, e2] at hL
  have h5 : 2 ^ (k - 2) ∣ e := (padicValNat_dvd_iff_le (by omega)).2 (by omega)
  have h6 : 2 ^ (k - 2) ≤ e := Nat.le_of_dvd (by omega) h5
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [show 2 + r - 2 = r by omega] at h6
  rw [pow_add]
  omega

/-! ### Same sign, `3 ^ Y - 2 ^ X = 3 ^ l - 2 ^ k = n` -/

set_option maxHeartbeats 1000000 in
lemma caseB {k l X Y n : ℕ} (h1 : 2 ^ X + n = 3 ^ Y) (h2 : 2 ^ k + n = 3 ^ l) (hkX : k < X) :
    n < 256 := by
  by_contra hn
  push Not at hn
  have hlt : 2 ^ k < 2 ^ X := Nat.pow_lt_pow_right (by norm_num) hkX
  have hlY : l < Y := by
    by_contra h
    have : 3 ^ Y ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk1 : 1 ≤ k := by
    by_contra h
    have h0 : k = 0 := by omega
    subst h0
    have := pow2_even (show 1 ≤ X by omega)
    have := pow3_mod8 Y
    have := pow3_mod8 l
    omega
  have hl1 : 1 ≤ l := by
    by_contra h
    have h0 : l = 0 := by omega
    subst h0
    have := Nat.one_le_pow k 2 (by norm_num)
    omega
  have hpar : X % 2 = k % 2 := by
    have := pow2_mod3 X
    have := pow2_mod3 k
    have := pow3_mod3 hl1
    have := pow3_mod3 (show 1 ≤ Y by omega)
    omega
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = X % 2 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, k = 2 * κ + δ := ⟨k / 2, by omega⟩
  obtain ⟨f, hf⟩ : ∃ f, X = 2 * (κ + f) + δ := ⟨X / 2 - k / 2, by omega⟩
  obtain ⟨e, he⟩ := Nat.exists_eq_add_of_lt hlY
  obtain ⟨l', hl'⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  obtain ⟨Y', hY'⟩ : ∃ Y', Y = Y' + 1 := ⟨Y - 1, by omega⟩
  have z1 : (2 : ℤ) ^ X + n = 3 ^ Y := by exact_mod_cast h1
  have z2 : (2 : ℤ) ^ k + n = 3 ^ l := by exact_mod_cast h2
  have hn' : (256 : ℤ) ≤ n := by exact_mod_cast hn
  have p3 : ∀ {m : ℕ}, 1 ≤ m → (3 : ℤ) ∣ 3 ^ m := fun h => dvd_pow_self _ (by omega)
  have hM : (2 : ℤ) ≤ n * 2 ^ δ := by
    have : (1 : ℤ) ≤ 2 ^ δ := one_le_pow₀ (by norm_num)
    nlinarith
  have hnX : ((2 : ℤ) ^ X - n) ^ 2 - (-(n * 2 ^ δ)) * (2 * 2 ^ (κ + f)) ^ 2 = 3 ^ (2 * Y) := by
    rw [show 2 * Y = Y * 2 by ring, pow_mul, ← z1, hf]
    ring
  have hnk : ((2 : ℤ) ^ k - n) ^ 2 - (-(n * 2 ^ δ)) * (2 * 2 ^ κ) ^ 2 = 3 ^ (2 * l) := by
    rw [show 2 * l = l * 2 by ring, pow_mul, ← z2, hκ]
    ring
  have huX : ¬ (3 : ℤ) ∣ 2 ^ X - n := by
    intro h
    have h3 : (3 : ℤ) ∣ 2 ^ (X + 1) :=
      dvd_congr (dvd_add h (p3 (show 1 ≤ Y by omega))) (by rw [← z1, pow_succ]; ring)
    have := Int.prime_three.dvd_of_dvd_pow h3
    omega
  have huk : ¬ (3 : ℤ) ∣ 2 ^ k - n := by
    intro h
    have h3 : (3 : ℤ) ∣ 2 ^ (k + 1) :=
      dvd_congr (dvd_add h (p3 hl1)) (by rw [← z2, pow_succ]; ring)
    have := Int.prime_three.dvd_of_dvd_pow h3
    omega
  have nA := norm_pow (D := -(n * 2 ^ δ)) (u := 2 ^ X - n) (v := 2 * 2 ^ (κ + f)) l
  have nB := norm_pow (D := -(n * 2 ^ δ)) (u := 2 ^ k - n) (v := 2 * 2 ^ κ) Y
  have rA := re_not_dvd (D := -(n * 2 ^ δ)) (v := 2 * 2 ^ (κ + f)) huX
    (by rw [hnX]; exact p3 (by omega)) l'
  have rB := re_not_dvd (D := -(n * 2 ^ δ)) (v := 2 * 2 ^ κ) huk
    (by rw [hnk]; exact p3 (by omega)) Y'
  rw [← hl'] at rA
  rw [← hY'] at rB
  rw [hnX, ← pow_mul] at nA
  rw [hnk, ← pow_mul, show 2 * l * Y = 2 * Y * l by ring] at nB
  have oX : Odd ((2 : ℤ) ^ X - n) := by
    have : (2 : ℤ) ^ X - n = 2 ^ (X + 1) - 3 ^ Y := by rw [← z1, pow_succ]; ring
    rw [this]
    exact Even.sub_odd ((even_two).pow_of_ne_zero (by omega)) (Odd.pow (by decide))
  have ok : Odd ((2 : ℤ) ^ k - n) := by
    have : (2 : ℤ) ^ k - n = 2 ^ (k + 1) - 3 ^ l := by rw [← z2, pow_succ]; ring
    rw [this]
    exact Even.sub_odd ((even_two).pow_of_ne_zero (by omega)) (Odd.pow (by decide))
  obtain ⟨a, w, hA, -, -⟩ :=
    val2 (D := -(n * 2 ^ δ)) oX (even_two_mul ((2 : ℤ) ^ (κ + f))) l
  obtain ⟨b, w', hB, -, hw'⟩ :=
    val2 (D := -(n * 2 ^ δ)) ok (even_two_mul ((2 : ℤ) ^ κ)) Y
  rw [hA] at nA rA
  rw [hB] at nB rB
  simp only at nA rA nB rB
  have hcmp := compare3 (a1 := a) (a2 := 2 * 2 ^ (κ + f) * w) (b1 := b) (b2 := 2 * 2 ^ κ * w')
    (N := 2 * Y * l) hM (Nat.mul_pos (by omega) hl1)
    (by linear_combination nA) (by linear_combination nB) rA rB
  have hsq : (2 ^ f * w) ^ 2 = w' ^ 2 := by
    have hne : ((2 : ℤ) * 2 ^ κ) ^ 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hne
    rw [pow_add] at hcmp
    linear_combination hcmp
  have hdw : (2 : ℤ) ^ f ∣ w' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
    · exact ⟨w, h.symm⟩
    · exact ⟨-w, by linear_combination h⟩
  have hfY : 2 ^ f ≤ Y := by
    have := Int.le_of_dvd (by omega) (hw' f hdw)
    exact_mod_cast this
  -- sizes
  have key : (3 : ℤ) ^ l * (3 ^ (e + 1) - 1) = 2 ^ k * (2 ^ (2 * f) - 1) := by
    have eX : (2 : ℤ) ^ X = 2 ^ k * 2 ^ (2 * f) := by rw [← pow_add]; congr 1; omega
    have eY : (3 : ℤ) ^ Y = 3 ^ l * 3 ^ (e + 1) := by rw [← pow_add]; congr 1
    rw [eX] at z1
    rw [eY] at z1
    linear_combination z2 - z1
  have hf1 : 1 ≤ f := by omega
  have hbig : (1 : ℤ) < 2 ^ (2 * f) := one_lt_pow₀ (by norm_num) (by omega)
  have hdl : (3 : ℤ) ^ l ∣ 2 ^ (2 * f) - 1 := by
    have hc : IsCoprime ((3 : ℤ) ^ l) (2 ^ k) :=
      IsCoprime.pow (by norm_num)
    exact hc.dvd_of_dvd_mul_left ⟨_, key.symm⟩
  have hl2 : (3 : ℤ) ^ l < 2 ^ (2 * f) := by
    have := Int.le_of_dvd (by omega) hdl
    omega
  have hkl : (2 : ℤ) ^ k < 3 ^ l := by omega
  have he2 : (3 : ℤ) ^ (e + 1) ≤ 2 ^ (2 * f) := by
    by_contra h
    push Not at h
    have := mul_lt_mul'' hkl (sub_lt_sub_right h 1) (by positivity) (by linarith)
    linarith
  have small : ∀ {m : ℕ}, (3 : ℤ) ^ m ≤ 2 ^ (2 * f) → m ≤ 2 * f := by
    intro m hm
    by_contra h
    have g1 : (2 : ℤ) ^ (2 * f) < 2 ^ m := pow_lt_pow_right₀ (by norm_num) (by omega)
    have g2 : (2 : ℤ) ^ m ≤ 3 ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
    omega
  have s1 := small hl2.le
  have s2 := small he2
  have hf4 : f ≤ 4 := by
    by_contra h
    have := four_mul_lt f (by omega)
    omega
  have hfin : (2 : ℤ) ^ (2 * f) ≤ 2 ^ 8 := pow_le_pow_right₀ (by norm_num) (by omega)
  have hk0 : (0 : ℤ) < 2 ^ k := by positivity
  linarith

/-! ### Same sign, `2 ^ X - 3 ^ Y = 2 ^ k - 3 ^ l = n` -/

lemma three_pow_gt (f : ℕ) (hf : 12 ≤ f) : 288 * f ^ 3 < 3 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ f hf ih =>
    rw [pow_succ 3 f]
    nlinarith [mul_le_mul hf hf (by norm_num) (by omega), Nat.mul_le_mul_left (f ^ 2) hf]

lemma three_pow_gt' (f : ℕ) (hf : 2 ≤ f) : 4 * f < 3 ^ f := by
  induction f, hf using Nat.le_induction with
  | base => norm_num
  | succ f hf ih => rw [pow_succ 3 f]; omega

set_option maxHeartbeats 1000000 in
lemma caseC {k l X Y n : ℕ} (h1 : 3 ^ Y + n = 2 ^ X) (h2 : 3 ^ l + n = 2 ^ k) (hkX : k < X) :
    n < 256 := by
  by_contra hn
  push Not at hn
  have hlt : 2 ^ k < 2 ^ X := Nat.pow_lt_pow_right (by norm_num) hkX
  have hlY : l < Y := by
    by_contra h
    have : 3 ^ Y ≤ 3 ^ l := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hk9 : 9 ≤ k := by
    by_contra h
    have : 2 ^ k ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_pow l 3 (by norm_num)
    omega
  obtain ⟨e, he, he1⟩ : ∃ e, Y = l + e ∧ 1 ≤ e := ⟨Y - l, by omega, by omega⟩
  obtain ⟨d, hd, hd1⟩ : ∃ d, X = k + d ∧ 1 ≤ d := ⟨X - k, by omega, by omega⟩
  have z1 : (3 : ℤ) ^ Y + n = 2 ^ X := by exact_mod_cast h1
  have z2 : (3 : ℤ) ^ l + n = 2 ^ k := by exact_mod_cast h2
  have hn' : (256 : ℤ) ≤ n := by exact_mod_cast hn
  have key : (3 : ℤ) ^ l * (3 ^ e - 1) = 2 ^ k * (2 ^ d - 1) := by
    rw [he, pow_add] at z1
    rw [hd, pow_add] at z1
    linear_combination z1 - z2
  have hdk : (2 : ℤ) ^ k ∣ 3 ^ e - 1 := by
    have hc : IsCoprime ((2 : ℤ) ^ k) (3 ^ l) := IsCoprime.pow (by norm_num)
    exact hc.dvd_of_dvd_mul_left ⟨_, key⟩
  have h3e : 1 ≤ 3 ^ e := Nat.one_le_pow _ _ (by norm_num)
  have hdk' : 2 ^ k ∣ 3 ^ e - 1 := by
    have : ((2 ^ k : ℕ) : ℤ) ∣ ((3 ^ e - 1 : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub h3e]
      exact hdk
    exact_mod_cast this
  obtain ⟨hev, hke⟩ := two_pow_le (by omega) he1 hdk'
  obtain ⟨f, hf⟩ := hev
  rcases Nat.eq_zero_or_pos l with hl0 | hl1
  · -- `l = 0`: `X` and `Y` are even
    subst hl0
    have hXe : X % 2 = 0 := by
      have := pow2_mod3 X
      have := pow2_mod3 k
      have := pow3_mod3 (show 1 ≤ Y by omega)
      rw [pow_zero] at h2
      omega
    obtain ⟨x, hx⟩ : ∃ x, X = x + x := ⟨X / 2, by omega⟩
    have hY : Y = f + f := by omega
    rw [hx, hY, pow_add, pow_add] at h1
    have hlt' : 3 ^ f < 2 ^ x := by
      by_contra h
      push Not at h
      have := Nat.mul_le_mul h h
      omega
    have h3 := three_pow_gt' f (by omega)
    rw [pow_zero] at h2
    have h5 : (3 ^ f + 1) * (3 ^ f + 1) ≤ 2 ^ x * 2 ^ x := Nat.mul_le_mul hlt' hlt'
    nlinarith
  · have hεl : Y % 2 = l % 2 := by omega
    obtain ⟨ε, hε⟩ : ∃ ε, ε = l % 2 := ⟨_, rfl⟩
    obtain ⟨lam, hlam⟩ : ∃ lam, l = 2 * lam + ε := ⟨l / 2, by omega⟩
    have hY : Y = 2 * (lam + f) + ε := by omega
    obtain ⟨B, hB⟩ : ∃ B, k = B + 1 + 2 := ⟨k - 3, by omega⟩
    obtain ⟨A, hA⟩ : ∃ A, X = A + 1 + 2 := ⟨X - 3, by omega⟩
    have hM : (2 : ℤ) ≤ n * 3 ^ ε := by
      have : (1 : ℤ) ≤ 3 ^ ε := one_le_pow₀ (by norm_num)
      nlinarith
    have hnX : ((3 : ℤ) ^ Y - 2 * 2 ^ (A + 1)) ^ 2 - (-(n * 3 ^ ε)) * (3 ^ (lam + f)) ^ 2 =
        4 * 4 ^ (A + 1) := by
      have e1 : (n : ℤ) = 2 ^ X - 3 ^ Y := by linarith
      have e2 : (4 : ℤ) ^ (A + 1) = (2 ^ (A + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e3 : (3 : ℤ) ^ ε * (3 ^ (lam + f)) ^ 2 = 3 ^ Y := by rw [hY]; ring
      have e4 : (2 : ℤ) ^ X = 4 * 2 ^ (A + 1) := by rw [hA]; ring
      rw [e4] at e1
      rw [e2]
      linear_combination n * e3 + 3 ^ Y * e1
    have hnk : ((3 : ℤ) ^ l - 2 * 2 ^ (B + 1)) ^ 2 - (-(n * 3 ^ ε)) * (3 ^ lam) ^ 2 =
        4 * 4 ^ (B + 1) := by
      have e1 : (n : ℤ) = 2 ^ k - 3 ^ l := by linarith
      have e2 : (4 : ℤ) ^ (B + 1) = (2 ^ (B + 1)) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have e3 : (3 : ℤ) ^ ε * (3 ^ lam) ^ 2 = 3 ^ l := by rw [hlam]; ring
      have e4 : (2 : ℤ) ^ k = 4 * 2 ^ (B + 1) := by rw [hB]; ring
      rw [e4] at e1
      rw [e2]
      linear_combination n * e3 + 3 ^ l * e1
    have o3 : ∀ m : ℕ, Odd ((3 : ℤ) ^ m) := fun m => Odd.pow (by decide)
    have e4 : ∀ m : ℕ, Even ((4 : ℤ) ^ (m + 1)) := fun m =>
      Even.pow_of_ne_zero (by decide) (by omega)
    have oX : Odd ((3 : ℤ) ^ Y - 2 * 2 ^ (A + 1)) := (o3 Y).sub_even (even_two_mul _)
    have ok : Odd ((3 : ℤ) ^ l - 2 * 2 ^ (B + 1)) := (o3 l).sub_even (even_two_mul _)
    obtain ⟨a, b, oa, ob, hre, him⟩ := odd_pow oX (o3 (lam + f)) (e4 A) hnX B
    obtain ⟨a', b', oa', ob', hre', him'⟩ := odd_pow ok (o3 lam) (e4 B) hnk A
    have nA := norm_pow (D := -(n * 3 ^ ε)) (u := 3 ^ Y - 2 * 2 ^ (A + 1)) (v := 3 ^ (lam + f)) (B + 1)
    have nB := norm_pow (D := -(n * 3 ^ ε)) (u := 3 ^ l - 2 * 2 ^ (B + 1)) (v := 3 ^ lam) (A + 1)
    rw [hre, him, hnX] at nA
    rw [hre', him', hnk] at nB
    have four : ∀ m r : ℕ, ((4 : ℤ) * 4 ^ (r + 1)) ^ (m + 1) =
        (2 ^ m) ^ 2 * 2 ^ (2 * ((r + 1) * (m + 1)) + 2) := by
      intro m r
      rw [← pow_succ', ← pow_mul, show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      ring
    have cA : a ^ 2 + n * 3 ^ ε * b ^ 2 = 2 ^ (2 * ((A + 1) * (B + 1)) + 2) := by
      rw [four] at nA
      have hne : ((2 : ℤ) ^ B) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linear_combination nA
    have cB : a' ^ 2 + n * 3 ^ ε * b' ^ 2 = 2 ^ (2 * ((A + 1) * (B + 1)) + 2) := by
      rw [four, show (B + 1) * (A + 1) = (A + 1) * (B + 1) by ring] at nB
      have hne : ((2 : ℤ) ^ A) ^ 2 ≠ 0 := by positivity
      apply mul_left_cancel₀ hne
      linear_combination nB
    have hcmp := compare2 hM cA cB oa ob oa' ob'
    -- `3 ^ (lam + f)` divides the imaginary parts
    have hc32 : ∀ r s : ℕ, IsCoprime ((3 : ℤ) ^ r) (2 ^ s) := fun r s => IsCoprime.pow (by norm_num)
    have hvdvd : ∀ {D u v : ℤ} (m : ℕ), v ∣ ((⟨u, v⟩ : ℤ√D) ^ m).im := by
      intro D u v m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ]
        simp only [Zsqrtd.im_mul]
        exact dvd_add (dvd_mul_left _ _) (ih.mul_right _)
    have d1 : (3 : ℤ) ^ (lam + f) ∣ b := by
      have := hvdvd (D := -(n * 3 ^ ε)) (u := 3 ^ Y - 2 * 2 ^ (A + 1)) (v := 3 ^ (lam + f)) (B + 1)
      rw [him] at this
      exact (hc32 _ _).dvd_of_dvd_mul_left this
    have d2 : (3 : ℤ) ^ (lam + f) ∣ b' := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.1 hcmp with h | h
      · rw [← h]; exact d1
      · exact dvd_congr ((dvd_neg).2 d1) (by linear_combination h)
    have d3 : (3 : ℤ) ^ (lam + f) ∣
        ((⟨3 ^ l - 2 * 2 ^ (B + 1), 3 ^ lam⟩ : ℤ√(-(n * 3 ^ ε))) ^ (A + 1)).im := by
      rw [him']; exact d2.mul_left _
    -- 3-adic valuation
    have hu : ¬ (3 : ℤ) ∣ 3 ^ l - 2 * 2 ^ (B + 1) := by
      intro h
      have h3 : (3 : ℤ) ∣ 2 ^ (B + 2) :=
        dvd_congr (dvd_sub (dvd_pow_self (3 : ℤ) (show l ≠ 0 by omega)) h) (by ring)
      have := Int.prime_three.dvd_of_dvd_pow h3
      omega
    have hDv : (3 : ℤ) ∣ -(n * 3 ^ ε) * (3 ^ lam) ^ 2 := by
      refine dvd_congr ((dvd_pow_self (3 : ℤ) (show l ≠ 0 by omega)).mul_left (-n)) ?_
      rw [hlam]; ring
    have hf1 : 1 ≤ f := by omega
    have h3m : 3 ∣ A + 1 := by
      by_contra h
      obtain ⟨a0, w, hz, ha0, hw⟩ := par3 (D := -(n * 3 ^ ε)) hu hDv (A + 1)
      rw [hz] at d3
      simp only at d3
      rw [pow_add] at d3
      have d4 : (3 : ℤ) ^ f ∣ w := Int.dvd_of_mul_dvd_mul_left (by positivity) d3
      exact not_dvd_of_par3 ha0 hw h ((dvd_pow_self _ (by omega)).trans d4)
    obtain ⟨m, hm⟩ := h3m
    generalize hq : (2 : ℤ) ^ (B + 1) = q at *
    generalize hD : -((n : ℤ) * 3 ^ ε) = D at *
    generalize hU : (3 : ℤ) ^ l - 2 * q = u at *
    have cube : (⟨u, 3 ^ lam⟩ : ℤ√D) ^ 3 =
        ⟨u ^ 3 + 3 * (D * (3 ^ lam) ^ 2) * u, 3 ^ lam * (3 * u ^ 2 + D * (3 ^ lam) ^ 2)⟩ := by
      rw [show 3 = 1 + 1 + 1 by norm_num, pow_succ, pow_succ, pow_one, mk_mul, mk_mul]
      congr 1 <;> ring
    obtain ⟨g0, hg0⟩ := hDv
    have hu3 : ¬ (3 : ℤ) ∣ u ^ 3 + 3 * (D * (3 ^ lam) ^ 2) * u := by
      intro h
      have h3 : (3 : ℤ) ∣ u ^ 3 :=
        dvd_congr (dvd_sub h (Dvd.intro ((D * (3 ^ lam) ^ 2) * u) rfl :
          (3 : ℤ) ∣ 3 * ((D * (3 ^ lam) ^ 2) * u))) (by ring)
      exact hu (Int.prime_three.dvd_of_dvd_pow h3)
    have hv9 : (9 : ℤ) ∣ D * (3 ^ lam * (3 * u ^ 2 + D * (3 ^ lam) ^ 2)) ^ 2 := by
      refine ⟨3 * g0 * (u ^ 2 + g0) ^ 2, ?_⟩
      rw [mul_pow, ← mul_assoc, hg0]
      ring
    obtain ⟨a1, w, hz, -, hw⟩ := val3 (D := D) hu3 hv9 m
    rw [hm, pow_mul, cube, hz] at d3
    simp only at d3
    rw [pow_add, mul_assoc] at d3
    have d4 : (3 : ℤ) ^ f ∣ (3 * u ^ 2 + D * (3 ^ lam) ^ 2) * w :=
      Int.dvd_of_mul_dvd_mul_left (by positivity) d3
    have hg : 3 * u ^ 2 + D * (3 ^ lam) ^ 2 = 4 * ((3 ^ l - 3 * q) * (3 ^ l - q)) := by
      have e2 : (4 : ℤ) ^ (B + 1) = q ^ 2 := by
        rw [← hq, ← pow_mul, mul_comm, pow_mul]; norm_num
      rw [e2] at hnk
      rw [← hU] at hnk ⊢
      linear_combination -hnk
    have hqe : Even q := by
      rw [← hq]; exact Even.pow_of_ne_zero (by decide) (by omega)
    have hg1 : (3 : ℤ) ^ l - 3 * q ≠ 0 := by
      intro h
      have : Odd ((3 : ℤ) ^ l - 3 * q) := (o3 l).sub_even (hqe.mul_left 3)
      rw [h] at this
      exact absurd this (by decide)
    have hg2 : (3 : ℤ) ^ l - q ≠ 0 := by
      intro h
      have : Odd ((3 : ℤ) ^ l - q) := (o3 l).sub_even hqe
      rw [h] at this
      exact absurd this (by decide)
    rw [hg] at d4
    have hm0 : 0 < m := by omega
    have hsize := size_of_val (mul_ne_zero four_ne_zero (mul_ne_zero hg1 hg2)) hm0 hw d4
    -- sizes
    have hqk : (2 : ℤ) ^ k = 4 * q := by rw [← hq, hB]; ring
    have hqe' : q ≤ e := by
      have : ((2 ^ k : ℕ) : ℤ) ≤ ((4 * e : ℕ) : ℤ) := by exact_mod_cast hke
      push_cast at this
      linarith
    have hl3 : (0 : ℤ) < 3 ^ l := by positivity
    have hl4 : (3 : ℤ) ^ l < 4 * q := by rw [← hqk]; linarith
    have hq0 : 0 < q := by linarith
    have b1 : |(3 : ℤ) ^ l - 3 * q| ≤ 3 * q := abs_le.2 ⟨by linarith, by linarith⟩
    have b2 : |(3 : ℤ) ^ l - q| ≤ 3 * q := abs_le.2 ⟨by linarith, by linarith⟩
    have hd2 : (2 : ℤ) ^ d < 3 ^ e := by
      by_contra h
      push Not at h
      have h1e : (1 : ℤ) < 3 ^ e := one_lt_pow₀ (by norm_num) (by omega)
      have hkl : (3 : ℤ) ^ l < 2 ^ k := by linarith
      have := mul_lt_mul hkl (sub_le_sub_right h 1) (by linarith) (by positivity)
      linarith
    have hde : d < 2 * e := by
      by_contra h
      have g1 : (2 : ℤ) ^ (2 * e) ≤ 2 ^ d := pow_le_pow_right₀ (by norm_num) (by omega)
      have g2 : (3 : ℤ) ^ e ≤ 4 ^ e := pow_le_pow_left₀ (by norm_num) (by norm_num) e
      rw [pow_mul] at g1
      norm_num at g1
      linarith
    have hBe : B + 1 < e + 1 := by
      have g1 : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
      have g2 : ((2 ^ (B + 1) : ℕ) : ℤ) ≤ e := by push_cast; rw [hq]; exact hqe'
      have g3 : 2 ^ (B + 1) ≤ e := by exact_mod_cast g2
      omega
    have hme : m ≤ e := by omega
    have hfin : (3 : ℤ) ^ f ≤ 288 * f ^ 3 := by
      have he2 : (e : ℤ) = 2 * f := by rw [hf]; push_cast; ring
      have hme' : (m : ℤ) ≤ e := by exact_mod_cast hme
      have c1 : |(4 : ℤ) * ((3 ^ l - 3 * q) * (3 ^ l - q))| ≤ 4 * ((3 * q) * (3 * q)) := by
        rw [abs_mul, abs_mul]
        norm_num
        exact mul_le_mul b1 b2 (abs_nonneg _) (by linarith)
      have hq2 : q ^ 2 ≤ (e : ℤ) ^ 2 := pow_le_pow_left₀ hq0.le hqe' 2
      have c2 : 4 * ((3 * q) * (3 * q)) ≤ 36 * (e : ℤ) ^ 2 := by linarith
      calc (3 : ℤ) ^ f ≤ _ := hsize
        _ ≤ 36 * (e : ℤ) ^ 2 * e :=
          mul_le_mul (c1.trans c2) hme' (by positivity) (by positivity)
        _ = 288 * f ^ 3 := by rw [he2]; ring
    have hf11 : f ≤ 11 := by
      by_contra h
      have g1 := three_pow_gt f (by omega)
      have g2 : ((288 * f ^ 3 : ℕ) : ℤ) < ((3 ^ f : ℕ) : ℤ) := by exact_mod_cast g1
      push_cast at g2
      linarith
    omega

/-! ### Mixed sign -/

lemma pow_mod_per (b m p t : ℕ) (h : b ^ p % m = 1 % m) : b ^ t % m = b ^ (t % p) % m := by
  conv_lhs => rw [← Nat.div_add_mod t p, pow_add, pow_mul, Nat.mul_mod, Nat.pow_mod, h]
  rw [← Nat.pow_mod, one_pow, ← Nat.mul_mod, one_mul]

lemma two64 {a : ℕ} (ha : 6 ≤ a) : 2 ^ a % 64 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le ha
  rw [pow_add]; omega

lemma three27 {d : ℕ} (hd : 3 ≤ d) : 3 ^ d % 27 = 0 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [pow_add]; omega

lemma caseOne {a d : ℕ} (ha : 6 ≤ a) (h : 2 ^ a + 1 = 3 ^ d) : False := by
  have f3 : ∀ t < 16, 3 ^ t % 64 = 1 → 3 ^ t % 5 = 1 := by decide +kernel
  have f6 : ∀ s < 4, 2 ^ s % 5 ≠ 0 := by decide +kernel
  have a64 := two64 ha
  have m64 := pow_mod_per 3 64 16 d (by norm_num)
  have m5 := pow_mod_per 3 5 16 d (by norm_num)
  have m5a := pow_mod_per 2 5 4 a (by norm_num)
  have g1 := f3 _ (Nat.mod_lt d (by norm_num)) (by rw [← m64]; omega)
  have g2 := f6 _ (Nat.mod_lt a (by norm_num))
  rw [← m5] at g1
  rw [← m5a] at g2
  omega

lemma caseFive {a d : ℕ} (ha : 6 ≤ a) (h : 2 ^ a = 3 ^ d + 5) : False := by
  have f4 : ∀ t < 16, 3 ^ t % 64 = 59 → 3 ^ t % 17 = 7 := by decide +kernel
  have f5 : ∀ s < 8, 2 ^ s % 17 ≠ 12 := by decide +kernel
  have a64 := two64 ha
  have m64 := pow_mod_per 3 64 16 d (by norm_num)
  have m17 := pow_mod_per 3 17 16 d (by norm_num)
  have m17a := pow_mod_per 2 17 8 a (by norm_num)
  have g1 := f4 _ (Nat.mod_lt d (by norm_num)) (by rw [← m64]; omega)
  have g2 := f5 _ (Nat.mod_lt a (by norm_num))
  rw [← m17] at g1
  rw [← m17a] at g2
  omega

lemma caseSeven {a d : ℕ} (ha : 6 ≤ a) (hd : 6 ≤ d) (h : 2 ^ a = 3 ^ d + 7) : False := by
  have a64 := two64 ha
  have hde : d % 2 = 0 := by
    have := pow3_mod8 d
    omega
  have hae : a % 2 = 0 := by
    have := pow2_mod3 a
    have := pow3_mod3 (show 1 ≤ d by omega)
    omega
  obtain ⟨x, hx⟩ : ∃ x, a = x + x := ⟨a / 2, by omega⟩
  obtain ⟨y, hy⟩ : ∃ y, d = y + y := ⟨d / 2, by omega⟩
  have h6 : 3 ^ 3 ≤ 3 ^ y := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [hx, hy, pow_add, pow_add] at h
  clear a64 hx hy ha hd hde hae
  generalize 3 ^ y = P at *
  generalize 2 ^ x = R at *
  have hlt' : P < R := by
    by_contra h'
    push Not at h'
    have := Nat.mul_le_mul h' h'
    omega
  have h5 : (P + 1) * (P + 1) ≤ R * R := Nat.mul_le_mul hlt' hlt'
  nlinarith

lemma caseBig {a c d B : ℕ} (hB : B = 2 ∨ B = 4) (hc : 3 ≤ c) (hd : 3 ≤ d)
    (h : 2 ^ a + B = 3 ^ c + 3 ^ d) : False := by
  have f1 : ∀ s < 18, (2 ^ s % 27 = 25 → 2 ^ s % 19 = 17 ∧ 2 ^ s % 7 ≠ 5) ∧
      (2 ^ s % 27 = 23 → 2 ^ s % 19 = 15 ∧ 2 ^ s % 7 ≠ 3) := by decide +kernel
  have f2 : ∀ s < 18, ∀ t < 18, (3 ^ s % 19 + 3 ^ t % 19) % 19 = 0 →
      (3 ^ s % 7 + 3 ^ t % 7) % 7 = 0 := by decide +kernel
  have c27 := three27 hc
  have d27 := three27 hd
  have g1 := f1 _ (Nat.mod_lt a (by norm_num))
  rw [← pow_mod_per 2 27 18 a (by norm_num), ← pow_mod_per 2 19 18 a (by norm_num),
    ← pow_mod_per 2 7 18 a (by norm_num)] at g1
  have g2 := f2 _ (Nat.mod_lt c (by norm_num)) _ (Nat.mod_lt d (by norm_num))
  rw [← pow_mod_per 3 19 18 c (by norm_num), ← pow_mod_per 3 7 18 c (by norm_num),
    ← pow_mod_per 3 19 18 d (by norm_num), ← pow_mod_per 3 7 18 d (by norm_num),
    ← Nat.add_mod, ← Nat.add_mod, ← h] at g2
  have h27 : (2 ^ a + B) % 27 = 0 := by rw [h, Nat.add_mod, c27, d27]
  clear f1 f2 c27 d27 h
  generalize 2 ^ a = P at *
  rcases hB with rfl | rfl
  · obtain ⟨g3, g4⟩ := g1.1 (by clear g1 g2; omega)
    have g5 := g2 (by clear g1 g2 h27; omega)
    clear g1 g2 h27
    omega
  · obtain ⟨g3, g4⟩ := g1.2 (by clear g1 g2; omega)
    have g5 := g2 (by clear g1 g2 h27; omega)
    clear g1 g2 h27
    omega

lemma caseD {a b c d n : ℕ} (h1 : 3 ^ c + n = 2 ^ a) (h2 : 2 ^ b + n = 3 ^ d) : n < 256 := by
  by_contra hn
  push Not at hn
  have ha9 : 9 ≤ a := by
    by_contra h
    have : 2 ^ a ≤ 2 ^ 8 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_pow c 3 (by norm_num)
    omega
  have hd6 : 6 ≤ d := by
    by_contra h
    have : 3 ^ d ≤ 3 ^ 5 := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := Nat.one_le_pow b 2 (by norm_num)
    omega
  have hs : 2 ^ a + 2 ^ b = 3 ^ c + 3 ^ d := by omega
  clear h1 h2
  have ha64 := two64 (show 6 ≤ a by omega)
  have hd27 := three27 (show 3 ≤ d by omega)
  have hc8 : 3 ^ c % 8 = 1 ∨ 3 ^ c % 8 = 3 := by
    have := pow3_mod8 c
    rcases Nat.mod_two_eq_zero_or_one c with h | h <;> rw [h] at this
    · exact Or.inl this
    · exact Or.inr this
  have hd8 : 3 ^ d % 8 = 1 ∨ 3 ^ d % 8 = 3 := by
    have := pow3_mod8 d
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h] at this
    · exact Or.inl this
    · exact Or.inr this
  have hb : b = 1 ∨ b = 2 := by
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 ∨ 3 ≤ b by omega) with h | h | h | h
    · rw [h, pow_zero] at hs; omega
    · exact Or.inl h
    · exact Or.inr h
    · exfalso
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [pow_add] at hs
      omega
  have hc : c ≤ 2 := by
    by_contra h
    rcases hb with rfl | rfl
    · exact caseBig (B := 2) (Or.inl rfl) (by omega) (by omega) hs
    · exact caseBig (B := 4) (Or.inr rfl) (by omega) (by omega) hs
  clear hc8 hd8
  rcases hb with rfl | rfl <;> rcases (show c = 0 ∨ c = 1 ∨ c = 2 by omega) with rfl | rfl | rfl <;>
    norm_num at hs
  · exact caseOne (a := a) (d := d) (by omega) (by omega)
  · have := pow3_mod8 d
    rcases Nat.mod_two_eq_zero_or_one d with h | h <;> rw [h] at this <;> omega
  · exact caseSeven (a := a) (d := d) (by omega) hd6 (by omega)
  · have := pow2_mod3 a
    omega
  · exact caseOne (a := a) (d := d) (by omega) (by omega)
  · exact caseFive (a := a) (d := d) (by omega) (by omega)

lemma rep_cases {i j n : ℕ} (h : Int.natAbs ((2 : ℤ) ^ i - 3 ^ j) = n) :
    3 ^ j + n = 2 ^ i ∨ 2 ^ i + n = 3 ^ j := by
  rcases Int.natAbs_eq ((2 : ℤ) ^ i - 3 ^ j) with h1 | h1 <;> rw [h] at h1
  · left
    exact_mod_cast (by linarith : (3 : ℤ) ^ j + n = 2 ^ i)
  · right
    exact_mod_cast (by linarith : (2 : ℤ) ^ i + n = 3 ^ j)

lemma unique {i j k l n : ℕ} (hn : 256 ≤ n) (h1 : Int.natAbs ((2 : ℤ) ^ i - 3 ^ j) = n)
    (h2 : Int.natAbs ((2 : ℤ) ^ k - 3 ^ l) = n) : i = k ∧ j = l := by
  have inj3 : ∀ {s t : ℕ}, 3 ^ s = 3 ^ t → s = t := fun h =>
    Nat.pow_right_injective (le_refl 2 |>.trans (by norm_num : 2 ≤ 3)) h
  rcases rep_cases h1 with a | a <;> rcases rep_cases h2 with b | b
  · rcases lt_trichotomy i k with h | h | h
    · have := caseC b a h; omega
    · subst h; exact ⟨rfl, inj3 (by omega)⟩
    · have := caseC a b h; omega
  · have := caseD a b; omega
  · have := caseD b a; omega
  · rcases lt_trichotomy i k with h | h | h
    · have := caseB b a h; omega
    · subst h; exact ⟨rfl, inj3 (by omega)⟩
    · have := caseB a b h; omega

end OMA.A128760

theorem OMA.solution : type_of% @OMA.S_oeis_a128760.main := by
  refine ⟨256, by norm_num, fun n hn => ?_⟩
  unfold OMA.S_oeis_a128760.a
  by_cases hfin : {t : ℕ × ℕ | Int.natAbs ((2 : ℤ) ^ t.1 - 3 ^ t.2) = n}.Finite
  · have hle : {t : ℕ × ℕ | Int.natAbs ((2 : ℤ) ^ t.1 - 3 ^ t.2) = n}.ncard ≤ 1 := by
      rw [Set.ncard_le_one hfin]
      rintro ⟨i, j⟩ ha ⟨k, l⟩ hb
      obtain ⟨h1, h2⟩ := OMA.A128760.unique hn.le ha hb
      exact Prod.ext h1 h2
    omega
  · rw [Set.Infinite.ncard hfin]
    norm_num
