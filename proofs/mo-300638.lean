import OMAStatements.S_mo_300638

-- Problem: Conjectured initial values of Inkeri's primality test for Fermat numbers (mo-300638)
-- Credit: @Coglizer
-- Idea: a n = x^(2n+1) + y^(2n+1) with x = 4 + sqrt 15, x y = 1 (b n: x = 11 + 2 sqrt 30).
-- If F is prime, then in ZMod F we have 6 x = (r + e)^2, so x^((F-1)/2) = (6/F) = -1.
-- Conversely the order of x^(2n+1) over a prime factor q is 2^(2^m), which divides q^2 - 1.

namespace OMA.Inkeri

open OMA.S_mo_300638

/-- Odd-index Lucas terms: `s n = x^(2n+1) + y^(2n+1)` when `x y = 1`, `x + y = t`. -/
lemma seq_formula {R : Type*} [CommRing R] (x y : R) (hxy : x * y = 1) (t : ℤ)
    (ht : x + y = (t : R)) (s : ℕ → ℤ) (h0 : s 0 = t) (h1 : s 1 = t ^ 3 - 3 * t)
    (hrec : ∀ n, s (n + 2) = (t ^ 2 - 2) * s (n + 1) - s n) (n : ℕ) :
    (s n : R) = x ^ (2 * n + 1) + y ^ (2 * n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => rw [h0, ← ht]; ring
  | one =>
    rw [h1]; push_cast; rw [← ht]
    linear_combination (3 * (x + y)) * hxy
  | more n ih1 ih2 =>
    rw [hrec]; push_cast; rw [ih1, ih2, ← ht]
    linear_combination
      (2 * (x ^ 2 * x ^ (2 * n + 1) + y ^ 2 * y ^ (2 * n + 1)) +
        (x * y + 1) * (x ^ (2 * n + 1) + y ^ (2 * n + 1))) * hxy

/-- The squaring series started at `X + Y` with `X Y = 1`. -/
lemma v_formula {R : Type*} [CommRing R] (X Y : R) (hXY : X * Y = 1) (v0 : ℤ)
    (hv : (v0 : R) = X + Y) (i : ℕ) :
    ((v v0 i : ℤ) : R) = X ^ (2 ^ i) + Y ^ (2 ^ i) := by
  induction i with
  | zero => simpa [v] using hv
  | succ i ih =>
    have hP : X ^ (2 ^ i) * Y ^ (2 ^ i) = 1 := by rw [← mul_pow, hXY, one_pow]
    show ((v v0 i ^ 2 - 2 : ℤ) : R) = _
    push_cast
    rw [ih, pow_succ 2 i, pow_mul, pow_mul]
    linear_combination 2 * hP

lemma zero_iff {R : Type*} [CommRing R] (X Y : R) (hXY : X * Y = 1) (N : ℕ) :
    X ^ (2 ^ N) + Y ^ (2 ^ N) = 0 ↔ X ^ (2 ^ (N + 1)) = -1 := by
  have hP : X ^ (2 ^ N) * Y ^ (2 ^ N) = 1 := by rw [← mul_pow, hXY, one_pow]
  rw [pow_succ 2 N, pow_mul]
  constructor
  · intro h
    linear_combination X ^ (2 ^ N) * h - hP
  · intro h
    linear_combination Y ^ (2 ^ N) * h - X ^ (2 ^ N) * hP

lemma ns3 : ¬ IsSquare (2 : ZMod 3) := by
  rintro ⟨c, hc⟩
  revert c
  decide

lemma ns5 : ¬ IsSquare (2 : ZMod 5) := by
  rintro ⟨c, hc⟩
  revert c
  decide

/-- Necessity: if `p = 2^(N+2)+1` is prime (with the residues of a Fermat number), it divides. -/
lemma nec (p : ℕ) [Fact p.Prime] (N : ℕ) (hpN : p = 2 ^ (N + 2) + 1)
    (h8 : p % 8 = 1) (h3 : p % 3 = 2) (h5 : p % 5 = 2)
    (t h k D e : ℤ) (ht : t = 2 * h) (hN : h ^ 2 - k ^ 2 * D = 1)
    (he1 : e ^ 2 + D = 6 * h) (he2 : e = 3 * k)
    (hd : D - e ^ 2 = 6 ∨ D - e ^ 2 = -6) (hD : D = 15 ∨ D = 30)
    (s : ℕ → ℤ) (h0 : s 0 = t) (h1 : s 1 = t ^ 3 - 3 * t)
    (hrec : ∀ n, s (n + 2) = (t ^ 2 - 2) * s (n + 1) - s n) (n : ℕ) :
    (p : ℤ) ∣ v (s n) N := by
  have hpr : p.Prime := Fact.out
  have hp9 : 9 ≤ p := by have := hpr.two_le; omega
  have hpow2 : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by rw [pow_succ 2 (N + 1)]; ring
  have hp2 : p / 2 = 2 ^ (N + 1) := by omega
  have hpm1 : 2 * (p / 2) = p - 1 := by omega
  have hhalf : p / 2 ≠ 0 := by omega
  have hnz : ∀ c : ℕ, 0 < c → c < p → ((c : ℕ) : ZMod p) ≠ 0 := by
    intro c hc1 hc2 hc
    rw [ZMod.natCast_eq_zero_iff] at hc
    exact absurd (Nat.le_of_dvd hc1 hc) (by omega)
  have n2 : (2 : ZMod p) ≠ 0 := by exact_mod_cast hnz 2 (by norm_num) (by omega)
  have n3 : (3 : ZMod p) ≠ 0 := by exact_mod_cast hnz 3 (by norm_num) (by omega)
  have n5 : (5 : ZMod p) ≠ 0 := by exact_mod_cast hnz 5 (by norm_num) (by omega)
  have n6 : (6 : ZMod p) ≠ 0 := by exact_mod_cast hnz 6 (by norm_num) (by omega)
  have e2 : (2 : ZMod p) ^ (p / 2) = 1 :=
    (ZMod.euler_criterion p n2).mp ((ZMod.exists_sq_eq_two_iff (by omega)).mpr (Or.inl h8))
  have e3 : (3 : ZMod p) ^ (p / 2) = -1 := by
    have hns : ¬ IsSquare (((3 : ℕ) : ZMod p)) := by
      have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)]
      have hc : ((p : ℕ) : ZMod 3) = 2 := by rw [← ZMod.natCast_mod, h3]; rfl
      rw [hc]; exact ns3
    rcases ZMod.pow_div_two_eq_neg_one_or_one p n3 with hh | hh
    · exact absurd ((ZMod.euler_criterion p n3).mpr hh) (by simpa using hns)
    · exact hh
  have e5 : (5 : ZMod p) ^ (p / 2) = -1 := by
    have hns : ¬ IsSquare (((5 : ℕ) : ZMod p)) := by
      have : Fact (Nat.Prime 5) := ⟨by norm_num⟩
      rw [ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one (by omega) (by norm_num)]
      have hc : ((p : ℕ) : ZMod 5) = 2 := by rw [← ZMod.natCast_mod, h5]; rfl
      rw [hc]; exact ns5
    rcases ZMod.pow_div_two_eq_neg_one_or_one p n5 with hh | hh
    · exact absurd ((ZMod.euler_criterion p n5).mpr hh) (by simpa using hns)
    · exact hh
  have e6 : (6 : ZMod p) ^ (p / 2) = -1 := by
    have h6 : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [h6, mul_pow, e2, e3]; ring
  have hDp : ((D : ℤ) : ZMod p) ^ (p / 2) = 1 := by
    rcases hD with rfl | rfl
    · have h15 : ((15 : ℤ) : ZMod p) = 3 * 5 := by push_cast; norm_num
      rw [h15, mul_pow, e3, e5]; ring
    · have h30 : ((30 : ℤ) : ZMod p) = 2 * 3 * 5 := by push_cast; norm_num
      rw [h30, mul_pow, mul_pow, e2, e3, e5]; ring
  have hDne : ((D : ℤ) : ZMod p) ≠ 0 := by
    intro hz
    rw [hz, zero_pow hhalf] at hDp
    exact zero_ne_one hDp
  obtain ⟨r, hr⟩ := (ZMod.euler_criterion p hDne).mpr hDp
  have hNc := congrArg (Int.cast : ℤ → ZMod p) hN
  have he1c := congrArg (Int.cast : ℤ → ZMod p) he1
  have he2c := congrArg (Int.cast : ℤ → ZMod p) he2
  push_cast at hNc he1c he2c
  have hxy : ((h : ZMod p) + k * r) * ((h : ZMod p) - k * r) = 1 := by
    linear_combination hNc + (k : ZMod p) ^ 2 * hr
  have hsum : ((h : ZMod p) + k * r) + ((h : ZMod p) - k * r) = ((t : ℤ) : ZMod p) := by
    rw [ht]; push_cast; ring
  have h6x : (6 : ZMod p) * ((h : ZMod p) + k * r) = (r + e) ^ 2 := by
    linear_combination -he1c + hr - 2 * r * he2c
  have hre : r + (e : ZMod p) ≠ 0 := by
    intro hz
    have hre : r = -(e : ZMod p) := eq_neg_of_add_eq_zero_left hz
    apply n6
    rcases hd with hd | hd
    · have hc := congrArg (Int.cast : ℤ → ZMod p) hd
      push_cast at hc
      rw [hr, hre] at hc
      linear_combination -hc
    · have hc := congrArg (Int.cast : ℤ → ZMod p) hd
      push_cast at hc
      rw [hr, hre] at hc
      linear_combination hc
  have hfl : (r + (e : ZMod p)) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hre
  have hxp : ((h : ZMod p) + k * r) ^ (p / 2) = -1 := by
    have h1' : ((6 : ZMod p) * ((h : ZMod p) + k * r)) ^ (p / 2) = 1 := by
      rw [h6x, ← pow_mul, hpm1, hfl]
    rw [mul_pow, e6] at h1'
    linear_combination -h1'
  have hs := seq_formula _ _ hxy t hsum s h0 h1 hrec n
  have hXY : ((h : ZMod p) + k * r) ^ (2 * n + 1) * ((h : ZMod p) - k * r) ^ (2 * n + 1) = 1 := by
    rw [← mul_pow, hxy, one_pow]
  have hv := v_formula _ _ hXY (s n) hs N
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, hv, zero_iff _ _ hXY, ← pow_mul, Nat.mul_comm (2 * n + 1), pow_mul,
    ← hp2, hxp]
  exact Odd.neg_one_pow ⟨n, rfl⟩

/-- Sufficiency: divisibility forces `2^(N+2)+1` to be prime. -/
lemma suf (N w : ℕ) (hw : N + 2 = 2 * w)
    (t h k D : ℤ) (ht : t = 2 * h) (hN : h ^ 2 - k ^ 2 * D = 1)
    (s : ℕ → ℤ) (h0 : s 0 = t) (h1 : s 1 = t ^ 3 - 3 * t)
    (hrec : ∀ n, s (n + 2) = (t ^ 2 - 2) * s (n + 1) - s n) (n : ℕ)
    (hdvd : ((2 ^ (N + 2) + 1 : ℕ) : ℤ) ∣ v (s n) N) :
    (2 ^ (N + 2) + 1).Prime := by
  by_contra hnp
  have hpow2 : 2 ^ (N + 2) = 2 * 2 ^ (N + 1) := by rw [pow_succ 2 (N + 1)]; ring
  have hpos : 0 < 2 ^ (N + 1) := by positivity
  obtain ⟨q, hqdef⟩ : ∃ q, q = (2 ^ (N + 2) + 1).minFac := ⟨_, rfl⟩
  have hq : q.Prime := by rw [hqdef]; exact Nat.minFac_prime (by omega)
  have hqF : q ∣ 2 ^ (N + 2) + 1 := by rw [hqdef]; exact Nat.minFac_dvd _
  have hq2 : q ^ 2 ≤ 2 ^ (N + 2) + 1 := by
    rw [hqdef]; exact Nat.minFac_sq_le_self (by omega) hnp
  have hqne2 : q ≠ 2 := by
    intro h2
    rw [h2] at hqF
    omega
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have : Fact q.Prime := ⟨hq⟩
  have : CharP (AlgebraicClosure (ZMod q)) q :=
    charP_of_injective_algebraMap (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))).injective q
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq ((D : ℤ) : AlgebraicClosure (ZMod q))
    (n := 2) (by norm_num)
  have hNc := congrArg (Int.cast : ℤ → AlgebraicClosure (ZMod q)) hN
  push_cast at hNc
  have hxy : ((h : AlgebraicClosure (ZMod q)) + k * r) * ((h : AlgebraicClosure (ZMod q)) - k * r)
      = 1 := by
    linear_combination hNc - (k : AlgebraicClosure (ZMod q)) ^ 2 * hr
  have hyx : ((h : AlgebraicClosure (ZMod q)) - k * r) * ((h : AlgebraicClosure (ZMod q)) + k * r)
      = 1 := by rw [mul_comm]; exact hxy
  have hsum : ((h : AlgebraicClosure (ZMod q)) + k * r) + ((h : AlgebraicClosure (ZMod q)) - k * r)
      = ((t : ℤ) : AlgebraicClosure (ZMod q)) := by
    rw [ht]; push_cast; ring
  have hvK : ((v (s n) N : ℤ) : AlgebraicClosure (ZMod q)) = 0 :=
    (CharP.intCast_eq_zero_iff (AlgebraicClosure (ZMod q)) q _).mpr
      (dvd_trans (Int.natCast_dvd_natCast.mpr hqF) hdvd)
  have hs := seq_formula _ _ hxy t hsum s h0 h1 hrec n
  have hXY : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ (2 * n + 1) *
      ((h : AlgebraicClosure (ZMod q)) - k * r) ^ (2 * n + 1) = 1 := by
    rw [← mul_pow, hxy, one_pow]
  have hv := v_formula _ _ hXY (s n) hs N
  rw [hvK] at hv
  have hX := (zero_iff _ _ hXY N).mp hv.symm
  have hneg : (-1 : AlgebraicClosure (ZMod q)) ≠ 1 := by
    intro hh
    have h20 : ((2 : ℕ) : AlgebraicClosure (ZMod q)) = 0 := by
      push_cast; linear_combination -hh
    have hd2 := (CharP.cast_eq_zero_iff (AlgebraicClosure (ZMod q)) q 2).mp h20
    have := Nat.le_of_dvd (by norm_num) hd2
    omega
  have hord : orderOf (((h : AlgebraicClosure (ZMod q)) + k * r) ^ (2 * n + 1)) = 2 ^ (N + 1 + 1) := by
    apply orderOf_eq_prime_pow
    · rw [hX]; exact hneg
    · rw [pow_succ 2 (N + 1), pow_mul, hX]; norm_num
  have hfr : ∀ z : ℤ, ((z : ℤ) : AlgebraicClosure (ZMod q)) ^ q = z := by
    intro z
    rw [← frobenius_def, map_intCast]
  have hrq : r ^ q = r ∨ r ^ q = -r := by
    apply eq_or_eq_neg_of_sq_eq_sq
    rw [← pow_mul, Nat.mul_comm q 2, pow_mul, hr, hfr]
  have hxq : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ q = h + k * r ^ q := by
    rw [← frobenius_def, map_add, map_mul, frobenius_def, frobenius_def, frobenius_def, hfr, hfr]
  have hx0 : ((h : AlgebraicClosure (ZMod q)) + k * r) ≠ 0 := left_ne_zero_of_mul_eq_one hxy
  have hxE : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ ((q - 1) * (q + 1)) = 1 := by
    rcases hrq with hc | hc
    · rw [hc] at hxq
      have h1' : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ (q - 1) = 1 := by
        have hqq : q - 1 + 1 = q := by omega
        have h2' : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ (q - 1) * (h + k * r) =
            1 * (h + k * r) := by
          rw [← pow_succ, hqq, hxq, one_mul]
        exact mul_right_cancel₀ hx0 h2'
      rw [pow_mul, h1', one_pow]
    · rw [hc] at hxq
      have h1' : ((h : AlgebraicClosure (ZMod q)) + k * r) ^ (q + 1) = 1 := by
        rw [pow_succ, hxq]
        linear_combination hyx
      rw [Nat.mul_comm (q - 1) (q + 1), pow_mul, h1', one_pow]
  have hXE : (((h : AlgebraicClosure (ZMod q)) + k * r) ^ (2 * n + 1)) ^ ((q - 1) * (q + 1)) = 1 := by
    rw [← pow_mul, Nat.mul_comm (2 * n + 1), pow_mul, hxE, one_pow]
  have hdiv := orderOf_dvd_of_pow_eq_one hXE
  rw [hord] at hdiv
  have hE : (q - 1) * (q + 1) + 1 = q ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, q = j + 1 := ⟨q - 1, by omega⟩
    rw [hj, Nat.add_sub_cancel]; ring
  have hEpos : 0 < (q - 1) * (q + 1) := Nat.mul_pos (by omega) (by omega)
  have hle := Nat.le_of_dvd hEpos hdiv
  have hqsq : q ^ 2 = 2 ^ (N + 2) + 1 := by
    have : N + 1 + 1 = N + 2 := rfl
    rw [this] at hle
    omega
  have hW : 2 ^ (N + 2) = (2 ^ w) ^ 2 := by rw [hw, mul_comm, pow_mul]
  have hW1 : 1 ≤ 2 ^ w := Nat.one_le_two_pow
  rw [hW] at hqsq
  rcases Nat.lt_or_ge (2 ^ w) q with hlt | hge
  · nlinarith
  · nlinarith

lemma gen (t h k D e : ℤ) (ht : t = 2 * h) (hN : h ^ 2 - k ^ 2 * D = 1)
    (he1 : e ^ 2 + D = 6 * h) (he2 : e = 3 * k)
    (hd : D - e ^ 2 = 6 ∨ D - e ^ 2 = -6) (hD : D = 15 ∨ D = 30)
    (s : ℕ → ℤ) (h0 : s 0 = t) (h1 : s 1 = t ^ 3 - 3 * t)
    (hrec : ∀ n, s (n + 2) = (t ^ 2 - 2) * s (n + 1) - s n) (n m : ℕ) (hm : 2 ≤ m) :
    (2 ^ 2 ^ m + 1).Prime ↔ ((2 ^ 2 ^ m + 1 : ℕ) : ℤ) ∣ v (s n) (2 ^ m - 2) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 2 := ⟨m - 2, by omega⟩
  have hc1 : 1 ≤ 2 ^ m' := Nat.one_le_two_pow
  have hm4 : 2 ^ (m' + 2) = 4 * 2 ^ m' := by rw [pow_add]; ring
  obtain ⟨N, hNm⟩ : ∃ N, 2 ^ (m' + 2) = N + 2 := ⟨2 ^ (m' + 2) - 2, by omega⟩
  have hsub : 2 ^ (m' + 2) - 2 = N := by omega
  rw [hsub, hNm]
  constructor
  · intro hp
    have : Fact (2 ^ (N + 2) + 1).Prime := ⟨hp⟩
    have h16 : 2 ^ (N + 2) = 16 ^ (2 ^ m') := by
      rw [← hNm, hm4, pow_mul]; norm_num
    obtain ⟨c, hc⟩ : ∃ c, 2 ^ m' = c + 1 := ⟨2 ^ m' - 1, by omega⟩
    have h8 : (2 ^ (N + 2) + 1) % 8 = 1 := by
      rw [h16, hc, pow_succ]; omega
    have h3 : (2 ^ (N + 2) + 1) % 3 = 2 := by
      rw [h16, Nat.add_mod, Nat.pow_mod]; norm_num
    have h5 : (2 ^ (N + 2) + 1) % 5 = 2 := by
      rw [h16, Nat.add_mod, Nat.pow_mod]; norm_num
    exact nec _ N rfl h8 h3 h5 t h k D e ht hN he1 he2 hd hD s h0 h1 hrec n
  · intro hdvd
    exact suf N (2 * 2 ^ m') (by omega) t h k D ht hN s h0 h1 hrec n hdvd

end OMA.Inkeri

open OMA.S_mo_300638 in
theorem OMA.solution : type_of% @OMA.S_mo_300638.main := by
  intro n m hm
  constructor
  · exact OMA.Inkeri.gen 8 4 1 15 3 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inl rfl) a rfl (by norm_num [a])
      (fun n => by show 62 * a (n + 1) - a n = _; norm_num) n m hm
  · exact OMA.Inkeri.gen 22 11 2 30 6 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (Or.inr rfl) b rfl (by norm_num [b])
      (fun n => by show 482 * b (n + 1) - b n = _; norm_num) n m hm
