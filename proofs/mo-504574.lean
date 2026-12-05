import OMAStatements.S_mo_504574

/-!
A 14-variable polynomial parametrization of SL₂(ℤ), improving both Vaserstein's
46-variable bound and the incumbent 40-variable proof on `main`.
-/

namespace OMA_mo504574

private abbrev Mat (R : Type*) := Matrix (Fin 2) (Fin 2) R

private lemma m2 {R : Type*} {a b c d e f g h : R}
    (h1 : a = e) (h2 : b = f) (h3 : c = g) (h4 : d = h) :
    (!![a, b; c, d] : Mat R) = !![e, f; g, h] := by
  subst_vars; rfl

private lemma m1 {R : Type*} [Zero R] [One R] : (1 : Mat R) = !![1, 0; 0, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma mm {R : Type*} [CommRing R] (a b c d e f g h : R) :
    (!![a, b; c, d] : Mat R) * !![e, f; g, h] =
      !![a * e + b * g, a * f + b * h; c * e + d * g, c * f + d * h] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private lemma map_m {R S : Type*} (g : R → S) (a b c d : R) :
    (!![a, b; c, d] : Mat R).map g = !![g a, g b; g c, g d] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private def up {R : Type*} [CommRing R] (x : R) : Mat R := !![1, x; 0, 1]
private def lo {R : Type*} [CommRing R] (x : R) : Mat R := !![1, 0; x, 1]
private def J {R : Type*} [CommRing R] : Mat R := !![0, -1; 1, 0]
private def Ji {R : Type*} [CommRing R] : Mat R := !![0, 1; -1, 0]

private def P {R : Type*} [CommRing R] (z1 z2 z3 z4 z5 : R) : Mat R :=
  let u := 1 + z1 * z5
  let w := 1 + z4 * z5
  let s := z1 + z4 + z5 * (z1 * z4 - z2 * z3)
  let k := -s * (2 + z5 * s)
  let l := 1 + z5 * k
  !![u * u + l * (z2 * z5) ^ 2, z5 ^ 2 * (u * z3 + l * z2 * w - k);
     u * z3 + l * z2 * w + k, (z3 * z5) ^ 2 + l * w * w]

private def F {R : Type*} [CommRing R] (v : Fin 14 → R) : Mat R :=
  let t := -(v 8 + v 9)
  lo (-2 * v 0) * up (v 0) * lo (-2 * v 0) * up (v 1) * lo (v 2) * up (v 3) *
    P (v 4) (v 10 * t * t) (v 6) (v 5) (v 7) *
    (Ji * P (v 8) (-v 10) (-v 6 * v 7 * v 7) (v 9) t * J) *
    lo (v 11) * up (v 10) * lo (v 12) * up (v 13)

private lemma map_P {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (z1 z2 z3 z4 z5 : R) :
    (P z1 z2 z3 z4 z5).map g = P (g z1) (g z2) (g z3) (g z4) (g z5) := by
  simp only [P, map_m, map_add, map_sub, map_mul, map_neg, map_pow, map_one, map_ofNat]

private lemma map_F {R S : Type*} [CommRing R] [CommRing S] (g : R →+* S) (v : Fin 14 → R) :
    (F v).map g = F (g ∘ v) := by
  simp only [F, lo, up, J, Ji, Matrix.map_mul, map_P, map_m, map_add, map_mul, map_neg,
    map_one, map_zero, map_ofNat, Function.comp_apply]

private lemma det_P_aux (u b c w e k l : ℤ) (hl : l = 1 + e * k)
    (hk : e * k = 1 - (u * w - b * c * e ^ 2) ^ 2) :
    (u * u + l * (b * e) ^ 2) * ((c * e) ^ 2 + l * w * w) -
      e ^ 2 * (u * c + l * b * w - k) * (u * c + l * b * w + k) = 1 := by
  calc _ = l * (u * w - b * c * e ^ 2) ^ 2 + (e * k) ^ 2 := by ring
    _ = 1 := by rw [hl, hk]; ring

private lemma det_P (z1 z2 z3 z4 z5 : ℤ) : (P z1 z2 z3 z4 z5).det = 1 := by
  simp only [P, Matrix.det_fin_two_of]
  apply det_P_aux <;> ring

private lemma det_F (v : Fin 14 → ℤ) : (F v).det = 1 := by
  simp only [F, Matrix.det_mul, det_P, up, lo, J, Ji, Matrix.det_fin_two_of]; ring

private lemma P_hit {z1 z2 z3 z4 z5 : ℤ} (h : z1 + z4 + z5 * (z1 * z4 - z2 * z3) = 0) :
    P z1 z2 z3 z4 z5 =
      !![1 + z1 * z5, z5 ^ 2 * z2; z3, 1 + z4 * z5] *
      !![1 + z1 * z5, z5 ^ 2 * z3; z2, 1 + z4 * z5] := by
  simp only [P, h, neg_zero, zero_mul, add_zero, sub_zero, mm]
  apply m2 <;> ring

private lemma up_add (x y : ℤ) : up x * up y = up (x + y) := by
  simp only [up, mm]; apply m2 <;> ring

private lemma lo_add (x y : ℤ) : lo x * lo y = lo (x + y) := by
  simp only [lo, mm]; apply m2 <;> ring

private lemma up_zero : up (0 : ℤ) = 1 := by rw [m1]; rfl
private lemma lo_zero : lo (0 : ℤ) = 1 := by rw [m1]; rfl

private lemma sign_sw (ε w0 : ℤ) (hε : ε = 1 ∨ ε = -1) :
    let y : ℤ := if ε = 1 then 0 else 1
    lo (-2 * y) * up y * lo (-2 * y) * up (y - w0) = ε • up (-w0) := by
  rcases hε with rfl | rfl
  · simp only [ite_true, lo, up, mm]
    ext i j; fin_cases i <;> fin_cases j <;> simp
  · simp only [show (-1 : ℤ) ≠ 1 by decide, ite_false, lo, up, mm]
    ext i j; fin_cases i <;> fin_cases j <;> simp

private def cheb (tr : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => tr * cheb tr (n + 1) - cheb tr n

private lemma pow_cheb {a b c d : ℤ} (hd : a * d - b * c = 1) (n : ℕ) :
    (!![a, b; c, d] : Mat ℤ) ^ (n + 1) =
      !![a * cheb (a + d) (n + 1) - cheb (a + d) n, b * cheb (a + d) (n + 1);
         c * cheb (a + d) (n + 1), d * cheb (a + d) (n + 1) - cheb (a + d) n] := by
  induction n with
  | zero => simp [cheb]
  | succ n ih =>
    rw [pow_succ, ih, mm]
    apply m2
    · change _ = a * ((a + d) * _ - _) - _; linear_combination -cheb (a + d) (n + 1) * hd
    · change _ = b * ((a + d) * _ - _); ring
    · change _ = c * ((a + d) * _ - _); ring
    · change _ = d * ((a + d) * _ - _) - _; linear_combination -cheb (a + d) (n + 1) * hd

private lemma pow_mod_b (a b c d : ℤ) (n : ℕ) :
    let M : Mat ℤ := !![a, b; c, d]
    (M ^ n) 0 0 ≡ a ^ n [ZMOD b] ∧ (M ^ n) 1 1 ≡ d ^ n [ZMOD b] ∧ b ∣ (M ^ n) 0 1 := by
  induction n with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ n ih =>
    rcases ih with ⟨h0, h1, k, hk⟩
    dsimp only at h0 h1 hk ⊢
    have hmul : ∀ i j, (!![a, b; c, d] ^ (n + 1) : Mat ℤ) i j =
        (!![a, b; c, d] ^ n) i 0 * !![a, b; c, d] 0 j +
        (!![a, b; c, d] ^ n) i 1 * !![a, b; c, d] 1 j := fun i j => by
      rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨?_, ?_, ?_⟩
    · rw [hmul 0 0, pow_succ]
      exact (Int.modEq_iff_dvd.mpr ⟨-(k * c), by dsimp; rw [hk]; ring⟩).trans (h0.mul_right a)
    · rw [hmul 1 1, pow_succ]
      exact (Int.modEq_iff_dvd.mpr ⟨-(!![a, b; c, d] ^ n) 1 0, by dsimp; ring⟩).trans (h1.mul_right d)
    · rw [hmul 0 1]; exact ⟨(!![a, b; c, d] ^ n) 0 0 + k * d, by dsimp; rw [hk]; ring⟩

private lemma pow_mod_c (a b c d : ℤ) (n : ℕ) :
    ((!![a, b; c, d] : Mat ℤ) ^ n) 0 0 ≡ a ^ n [ZMOD c] := by
  have h := (pow_mod_b a c b d n).1
  have ht : Matrix.transpose (!![a, b; c, d] : Mat ℤ) = !![a, c; b, d] := by
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  rwa [← ht, ← Matrix.transpose_pow] at h

private lemma prime_q {a0 b0 c d : ℤ} (hodd : a0 % 2 ≠ 0) (hd : a0 * d - b0 * c = 1) :
    ∃ (q : ℕ) (t0 : ℤ), q.Prime ∧ q % 4 = 3 ∧ (q : ℤ) = c + t0 * a0 := by
  have ha0 : a0 ≠ 0 := by omega
  have hM : 4 * a0.natAbs ≠ 0 := by have := Int.natAbs_ne_zero.mpr ha0; omega
  obtain ⟨m, hm⟩ : ∃ m : ℤ, a0 = 2 * m + 1 := ⟨a0 / 2, by omega⟩
  set k0 := (3 - c) * a0
  set r0 := c + k0 * a0
  have h4 : (4 : ℤ) ∣ r0 - 3 := ⟨(3 - c) * (m * m + m), by dsimp [r0, k0]; rw [hm]; ring⟩
  have hc4 : IsCoprime r0 4 := ⟨-1, (3 - c) * (m * m + m) + 1, by dsimp [r0, k0]; rw [hm]; ring⟩
  have hca : IsCoprime r0 (a0.natAbs : ℤ) := by
    rcases Int.natAbs_eq a0 with h | h
    · exact ⟨-b0, d + b0 * k0, by dsimp [r0]; linear_combination hd - (d + b0 * k0) * h⟩
    · exact ⟨-b0, -(d + b0 * k0), by dsimp [r0]; linear_combination hd - (d + b0 * k0) * h⟩
  have hcop : IsCoprime r0 ((4 * a0.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]; exact hc4.mul_right hca
  obtain ⟨q, _, hqp, hqm⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 hM hcop
  have hsub := Int.modEq_iff_dvd.mp hqm
  have hq4 : q % 4 = 3 := by
    have hq3 : (4 : ℤ) ∣ (q : ℤ) - 3 := by
      rw [show (q : ℤ) - 3 = (r0 - 3) - (r0 - q) by ring]
      exact dvd_sub h4 (dvd_trans ⟨a0.natAbs, by rw [Nat.cast_mul, Nat.cast_ofNat]⟩ hsub)
    rcases hq3 with ⟨s, hs⟩; omega
  have haq : a0 ∣ (q : ℤ) - c := by
    have hda : a0 ∣ ((4 * a0.natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq a0 with h | h
      · exact ⟨4, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
      · exact ⟨-4, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
    rw [show (q : ℤ) - c = (r0 - c) - (r0 - q) by ring]
    exact dvd_sub ⟨k0, by dsimp [r0]; ring⟩ (dvd_trans hda hsub)
  rcases haq with ⟨t0, ht0⟩
  exact ⟨q, t0, hqp, hq4, by linarith⟩

private lemma prime_p {a0 b0 d1 : ℤ} {q : ℕ} (hodd : a0 % 2 ≠ 0) (hq4 : q % 4 = 3)
    (hd : a0 * d1 - b0 * q = 1) :
    ∃ (p : ℕ) (u0 : ℤ), p.Prime ∧ 2 < p ∧ Nat.Coprime (p - 1) ((q - 1) / 2) ∧
      (p : ℤ) = b0 + u0 * a0 := by
  have ha0 : a0 ≠ 0 := by omega
  set m := (q - 1) / 2
  have hqm : q = 2 * m + 1 := by omega
  have hm0 : m ≠ 0 := by omega
  set S := m.primeFactors.filter (fun ℓ => ¬ ℓ ∣ a0.natAbs)
  set K := ∏ ℓ ∈ S, ℓ
  have hK0 : K ≠ 0 := Finset.prod_ne_zero_iff.mpr fun ℓ h =>
    (Nat.mem_primeFactors.mp (Finset.mem_filter.mp h).1).1.ne_zero
  have hKcop : Nat.Coprime K (2 * a0.natAbs) := by
    refine Nat.coprime_prod_left_iff.mpr fun ℓ h => ?_
    have ⟨hf, hna⟩ := Finset.mem_filter.mp h
    have ⟨hℓp, hℓm, _⟩ := Nat.mem_primeFactors.mp hf
    have h2 : ¬ ℓ ∣ 2 := fun h2 => by
      have : ℓ = 2 := le_antisymm (Nat.le_of_dvd (by decide) h2) hℓp.two_le
      subst this; rcases hℓm with ⟨k, hk⟩; omega
    exact (hℓp.coprime_iff_not_dvd.mpr h2).mul_right (hℓp.coprime_iff_not_dvd.mpr hna)
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hKcop.symm
  set s0 : ℤ := if b0 % 2 = 0 then 1 else 0
  set b1 := b0 + s0 * a0
  have hb1 : b1 % 2 ≠ 0 := by by_cases h : b0 % 2 = 0 <;> simp [b1, s0, h]; omega
  have hcb : IsCoprime b1 ((2 * a0.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_mul, Nat.cast_ofNat]
    refine IsCoprime.mul_right ⟨1, -(b1 / 2), by omega⟩ ?_
    rcases Int.natAbs_eq a0 with h | h
    · exact ⟨-q, d1 + q * s0, by dsimp [b1]; linear_combination hd - (d1 + q * s0) * h⟩
    · exact ⟨-q, -(d1 + q * s0), by dsimp [b1]; linear_combination hd - (d1 + q * s0) * h⟩
  set r := 2 * u * ((2 * a0.natAbs : ℕ) : ℤ) + b1 * v * (K : ℤ)
  have hrb : r - b1 = (2 - b1) * u * ((2 * a0.natAbs : ℕ) : ℤ) := by
    dsimp [r]; rw [Nat.cast_mul, Nat.cast_ofNat] at huv; linear_combination b1 * huv
  have hr2 : r - 2 = (b1 - 2) * v * (K : ℤ) := by
    dsimp [r]; rw [Nat.cast_mul, Nat.cast_ofNat] at huv; linear_combination 2 * huv
  have hcr1 : IsCoprime r ((2 * a0.natAbs : ℕ) : ℤ) := by
    obtain ⟨x, y, hxy⟩ := hcb
    exact ⟨x, y - x * ((2 - b1) * u), by linear_combination hxy + x * hrb⟩
  have hcr2 : IsCoprime r (K : ℤ) := by
    have h2K : IsCoprime (2 : ℤ) (K : ℤ) :=
      ⟨u * a0.natAbs, v, by rw [Nat.cast_mul, Nat.cast_ofNat] at huv; linear_combination huv⟩
    obtain ⟨x, y, hxy⟩ := h2K
    exact ⟨x, y - x * ((b1 - 2) * v), by linear_combination hxy + x * hr2⟩
  have hN0 : 2 * a0.natAbs * K ≠ 0 := Nat.mul_ne_zero (by have := Int.natAbs_ne_zero.mpr ha0; omega) hK0
  have hcopN : IsCoprime r ((2 * a0.natAbs * K : ℕ) : ℤ) := by
    rw [Nat.cast_mul]; exact hcr1.mul_right hcr2
  obtain ⟨p, hp2, hpp, hpm⟩ := Nat.forall_exists_prime_gt_and_zmodEq 2 hN0 hcopN
  have hsub := Int.modEq_iff_dvd.mp hpm
  have hap : a0 ∣ (p : ℤ) - b0 := by
    have hda : a0 ∣ ((2 * a0.natAbs : ℕ) : ℤ) := by
      rcases Int.natAbs_eq a0 with h | h
      · exact ⟨2, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
      · exact ⟨-2, by rw [Nat.cast_mul, Nat.cast_ofNat]; linarith⟩
    rw [show (p : ℤ) - b0 = ((r - b1) - (r - p)) + (b1 - b0) by ring]
    exact dvd_add (dvd_sub (dvd_trans hda ⟨(2 - b1) * u, by linarith⟩)
      (dvd_trans (dvd_trans hda ⟨K, by rw [Nat.cast_mul]⟩) hsub)) ⟨s0, by dsimp [b1]; ring⟩
  rcases hap with ⟨u0, hu0⟩
  have hpm_cop : Nat.Coprime (p - 1) m := by
    by_contra hnc
    obtain ⟨ℓ, hℓp, hℓg⟩ := Nat.exists_prime_and_dvd hnc
    have hℓ1 : (ℓ : ℤ) ∣ (p : ℤ) - 1 := by
      rcases dvd_trans hℓg (Nat.gcd_dvd_left _ _) with ⟨k, hk⟩
      exact ⟨k, by have := congrArg Int.ofNat hk; omega⟩
    have hℓm : ℓ ∣ m := dvd_trans hℓg (Nat.gcd_dvd_right _ _)
    have hℓ2 : ℓ ≠ 2 := by rintro rfl; rcases hℓm with ⟨k, hk⟩; omega
    by_cases hℓa : ℓ ∣ a0.natAbs
    · have hℓa0 : (ℓ : ℤ) ∣ a0 := by
        rcases hℓa with ⟨k, hk⟩
        rcases Int.natAbs_eq a0 with h | h
        · exact ⟨k, by rw [h, hk, Nat.cast_mul]⟩
        · exact ⟨-k, by rw [h, hk, Nat.cast_mul]; ring⟩
      have hℓq : (ℓ : ℤ) ∣ (q : ℤ) - 1 := by
        rcases hℓm with ⟨k, hk⟩; exact ⟨2 * k, by rw [hqm, hk]; push_cast; ring⟩
      have hℓb : (ℓ : ℤ) ∣ b0 + 1 := by
        rcases hℓa0 with ⟨ka, hka⟩; rcases hℓq with ⟨kq, hkq⟩
        exact ⟨ka * d1 - b0 * kq, by linear_combination -hd + d1 * hka - b0 * hkq⟩
      have h2d : (ℓ : ℤ) ∣ 2 := by
        rw [show (2 : ℤ) = (p - b0) + (b0 + 1) - (p - 1) by ring]
        exact dvd_sub (dvd_add (dvd_trans hℓa0 ⟨u0, by linarith⟩) hℓb) hℓ1
      have := Int.le_of_dvd (by decide) h2d; have := hℓp.two_le; omega
    · have hℓK : (ℓ : ℤ) ∣ (K : ℤ) := Int.ofNat_dvd.mpr <|
        Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hℓp, hℓm, hm0⟩, hℓa⟩)
      have hℓp2 : (ℓ : ℤ) ∣ (p : ℤ) - 2 := by
        rw [show (p : ℤ) - 2 = (r - 2) - (r - p) by ring]
        exact dvd_sub (dvd_trans hℓK ⟨(b1 - 2) * v, by linarith⟩)
          (dvd_trans hℓK (dvd_trans ⟨((2 * a0.natAbs : ℕ) : ℤ), by rw [Nat.cast_mul]; ring⟩ hsub))
      have h1d : (ℓ : ℤ) ∣ 1 := by
        rw [show (1 : ℤ) = ((p : ℤ) - 1) - ((p : ℤ) - 2) by ring]; exact dvd_sub hℓ1 hℓp2
      have := Int.le_of_dvd (by decide) h1d; have := hℓp.two_le; omega
  exact ⟨p, u0, hpp, hp2, hpm_cop, by linarith⟩

private lemma exists_k {a0 d2 : ℤ} {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hp2 : 2 < p)
    (hq4 : q % 4 = 3) (hcop : Nat.Coprime (p - 1) ((q - 1) / 2))
    (hd : a0 * d2 - (p : ℤ) * q = 1) :
    ∃ (ε : ℤ) (k : ℕ), (ε = 1 ∨ ε = -1) ∧ 1 ≤ k ∧
      (ε * a0) ^ (2 * k) ≡ 1 [ZMOD ε * p] ∧ (ε * a0) ^ (2 * k) ≡ ε * a0 [ZMOD ε * q] := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  set m2 := (q - 1) / 2
  set m1 := (p - 1) / 2
  have hm2o : Odd m2 := Nat.odd_iff.mpr (by omega)
  have hpeq : p - 1 = 2 * m1 := by rcases hp.eq_two_or_odd with rfl | h <;> omega
  have hqa : ((a0 : ℤ) : ZMod q) ≠ 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h; rcases h with ⟨r, hr⟩
    have := Int.le_of_dvd (by decide) (⟨r * d2 - p, by linear_combination -hd + d2 * hr⟩ : (q : ℤ) ∣ 1)
    omega
  have hqpm : ((a0 : ℤ) : ZMod q) ^ m2 = 1 ∨ ((a0 : ℤ) : ZMod q) ^ m2 = -1 :=
    sq_eq_one_iff.mp (by rw [← pow_mul, show m2 * 2 = q - 1 by omega]; exact ZMod.pow_card_sub_one_eq_one hqa)
  set ε : ℤ := if ((a0 : ℤ) : ZMod q) ^ m2 = 1 then 1 else -1
  have hε : ε = 1 ∨ ε = -1 := by by_cases h : ((a0 : ℤ) : ZMod q) ^ m2 = 1 <;> simp [ε, h]
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> ring
  have hqpow : ((ε * a0 : ℤ) : ZMod q) ^ m2 = 1 := by
    by_cases h : ((a0 : ℤ) : ZMod q) ^ m2 = 1
    · rw [show ε = 1 from if_pos h, one_mul]; exact h
    · rw [show ε = -1 from if_neg h, neg_one_mul, Int.cast_neg, hm2o.neg_pow, hqpm.resolve_left h, neg_neg]
  have hpa : ((ε * a0 : ℤ) : ZMod p) ≠ 0 := fun h => by
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h; rcases h with ⟨r, hr⟩
    have := Int.le_of_dvd (by decide)
      (⟨r * (ε * d2) - q, by linear_combination -hd + (ε * d2) * hr - (a0 * d2) * hε2⟩ : (p : ℤ) ∣ 1)
    omega
  have hppow : ((ε * a0 : ℤ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hpa
  have : NeZero m2 := ⟨by omega⟩
  set x : ℕ := ((ZMod.unitOfCoprime (p - 1) hcop)⁻¹ : (ZMod m2)ˣ).val.val + m2
  set k : ℕ := m1 * x
  have hk1 : 1 ≤ k := Nat.mul_pos (by omega) (by dsimp [x]; omega)
  have h2kp : 2 * k = (p - 1) * x := by dsimp [k]; rw [hpeq]; ring
  have h2kq : m2 ∣ 2 * k - 1 := by
    have h1 : (((p - 1) * x : ℕ) : ZMod m2) = 1 := by
      push_cast [x]
      rw [ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime (p - 1) hcop]
      exact Units.mul_inv (ZMod.unitOfCoprime (p - 1) hcop)
    rw [← h2kp] at h1
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega : 1 ≤ 2 * k), h1, Nat.cast_one, sub_self]
  rcases h2kq with ⟨y, hy⟩
  have hmp : (ε * a0) ^ (2 * k) ≡ 1 [ZMOD p] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, Int.cast_one, h2kp, pow_mul, hppow, one_pow]
  have hmq : (ε * a0) ^ (2 * k) ≡ ε * a0 [ZMOD q] := by
    rw [← ZMod.intCast_eq_intCast_iff, Int.cast_pow, show 2 * k = 2 * k - 1 + 1 by omega,
      pow_succ, hy, pow_mul, hqpow, one_pow, one_mul]
  have hsign : ∀ {u v w : ℤ}, u ≡ v [ZMOD w] → u ≡ v [ZMOD ε * w] := fun h => by
    rcases hε with h1 | h1
    · simpa [h1] using h
    · rcases Int.modEq_iff_dvd.mp h with ⟨r, hr⟩
      exact Int.modEq_iff_dvd.mpr ⟨-r, by rw [h1]; linarith⟩
  exact ⟨ε, k, hε, hk1, hsign hmp, hsign hmq⟩

private lemma adj_mul {a b c d : ℤ} (h : a * d - b * c = 1) :
    (!![a, c; b, d] : Mat ℤ) * (Ji * !![a, b; c, d] * J) = 1 := by
  simp only [Ji, J, mm, m1]; apply m2 <;> first | linear_combination h | ring

private lemma mul_adj {a b c d : ℤ} (h : a * d - b * c = 1) :
    (Ji * !![a, c; b, d] * J) * (!![a, b; c, d] : Mat ℤ) = 1 := by
  simp only [Ji, J, mm, m1]; apply m2 <;> first | linear_combination h | ring

private lemma decomp {ta tb tc td : ℤ} {k : ℕ} (hk : 1 ≤ k) (htb : tb ≠ 0)
    (hdet : ta * td - tb * tc = 1) (hp : ta ^ (2 * k) ≡ 1 [ZMOD tb])
    (hq : ta ^ (2 * k) ≡ ta [ZMOD tc]) :
    ∃ t1 t2 x1 x2 u pk sk x8 x9 : ℤ, let t := pk + sk
      up (-t1) * (P x1 (tb * t * t) tc x2 u * (Ji * P (-pk) (-tb) (-tc * u * u) (-sk) t * J) *
        (lo x8 * up tb * lo x9)) * up (-t2) = !![ta, tb; tc, td] := by
  set M : Mat ℤ := !![ta, tb; tc, td]
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  set u := cheb (ta + td) (k' + 1)
  set upv := cheb (ta + td) k'
  set pk := ta * u - upv
  set sk := td * u - upv
  set t := pk + sk
  have hMk : M ^ (k' + 1) = !![pk, tb * u; tc * u, sk] := pow_cheb hdet k'
  have hdetMk : pk * sk - tb * tc * u * u = 1 := by
    have h1 : (M ^ (k' + 1)).det = 1 := by rw [Matrix.det_pow, show M.det = 1 by simp [M, hdet], one_pow]
    rw [hMk, Matrix.det_fin_two_of] at h1; linear_combination h1
  set a2k := pk * pk + tb * tc * u * u
  set d2k := sk * sk + tb * tc * u * u
  have hM2k : M ^ (2 * (k' + 1)) = !![a2k, tb * u * t; tc * u * t, d2k] := by
    rw [two_mul, pow_add, hMk, mm]; apply m2 <;> dsimp [a2k, d2k, t] <;> ring
  have hdet2k : a2k * d2k - tb * tc * u * u * t * t = 1 := by
    dsimp [a2k, d2k, t]; linear_combination (pk * sk - tb * tc * u * u + 1) * hdetMk
  have hupv : upv * upv - (ta + td) * upv * u + u * u = 1 := by
    dsimp [pk, sk] at hdetMk; linear_combination hdetMk - u * u * hdet
  set x1 := (td - ta) * upv + (ta * ta + tb * tc - 1) * u
  set x2 := (ta - td) * upv + (td * td + tb * tc - 1) * u
  have ha1 : 1 + x1 * u = a2k := by dsimp [x1, a2k, pk]; linear_combination -hupv
  have hd1 : 1 + x2 * u = d2k := by dsimp [x2, d2k, sk]; linear_combination -hupv
  have hs1 : x1 + x2 + u * (x1 * x2 - tb * t * t * tc) = 0 := by
    by_cases hu : u = 0
    · dsimp [x1, x2]; rw [hu]; ring
    · apply mul_left_cancel₀ hu; rw [mul_zero]
      linear_combination (1 + x2 * u) * ha1 + a2k * hd1 + hdet2k
  have ha2 : 1 + (-pk) * t = -a2k := by dsimp [a2k, t]; linear_combination -hdetMk
  have hd2 : 1 + (-sk) * t = -d2k := by dsimp [d2k, t]; linear_combination -hdetMk
  have hs2 : (-pk) + (-sk) + t * ((-pk) * (-sk) - (-tb) * (-tc * u * u)) = 0 := by
    dsimp [t]; linear_combination t * hdetMk
  set A1 : Mat ℤ := !![a2k, tb * u * u * t * t; tc, d2k]
  set B1 : Mat ℤ := !![a2k, tb * t * t; tc * u * u, d2k]
  set B1T : Mat ℤ := !![a2k, tc * u * u; tb * t * t, d2k]
  set C1 : Mat ℤ := !![a2k, tb; tc * u * u * t * t, d2k]
  set C1T : Mat ℤ := !![a2k, tc * u * u * t * t; tb, d2k]
  have hP1 : P x1 (tb * t * t) tc x2 u = A1 * B1T := by
    rw [P_hit hs1, ha1, hd1]; congr 1 <;> (apply m2 <;> ring)
  have hP2 : P (-pk) (-tb) (-tc * u * u) (-sk) t = B1 * C1T := by
    rw [P_hit hs2, ha2, hd2]; simp only [B1, C1T, mm]; apply m2 <;> ring
  have hJJ : (J : Mat ℤ) * Ji = 1 := by simp only [J, Ji, mm, m1]; apply m2 <;> ring
  have hA1 : P x1 (tb * t * t) tc x2 u * (Ji * P (-pk) (-tb) (-tc * u * u) (-sk) t * J) * C1 = A1 := by
    rw [hP1, hP2]
    have hsp : Ji * (B1 * C1T) * J = (Ji * B1 * J) * (Ji * C1T * J) := by
      calc Ji * (B1 * C1T) * J = Ji * B1 * (1 : Mat ℤ) * C1T * J := by simp [Matrix.mul_assoc]
        _ = Ji * B1 * (J * Ji) * C1T * J := by rw [hJJ]
        _ = (Ji * B1 * J) * (Ji * C1T * J) := by simp [Matrix.mul_assoc]
    rw [hsp]
    have hB := adj_mul (show a2k * d2k - tb * t * t * (tc * u * u) = 1 by linear_combination hdet2k)
    have hC := mul_adj (show a2k * d2k - tb * (tc * u * u * t * t) = 1 by linear_combination hdet2k)
    calc A1 * B1T * ((Ji * B1 * J) * (Ji * C1T * J)) * C1
        = A1 * (B1T * (Ji * B1 * J)) * ((Ji * C1T * J) * C1) := by simp [Matrix.mul_assoc]
      _ = A1 := by rw [hB, hC, Matrix.mul_one, Matrix.mul_one]
  have hmb := pow_mod_b ta tb tc td (2 * (k' + 1))
  have h00 : (M ^ (2 * (k' + 1))) 0 0 = a2k := by rw [hM2k]; rfl
  have h11 : (M ^ (2 * (k' + 1))) 1 1 = d2k := by rw [hM2k]; rfl
  have ha_tb : a2k ≡ 1 [ZMOD tb] := (h00 ▸ hmb.1).trans hp
  have hd_tb : d2k ≡ 1 [ZMOD tb] := by
    have htad : (ta * td) ^ (2 * (k' + 1)) ≡ 1 [ZMOD tb] := by
      simpa using (Int.modEq_iff_dvd.mpr ⟨-tc, by linear_combination -hdet⟩ : ta * td ≡ 1 [ZMOD tb]).pow (2 * (k' + 1))
    rw [mul_pow] at htad
    exact (h11 ▸ hmb.2.1).trans (by simpa using (hp.symm.mul_right (td ^ (2 * (k' + 1)))).trans htad)
  obtain ⟨x9, hx9⟩ : ∃ x9, a2k = 1 + x9 * tb := by
    rcases Int.modEq_iff_dvd.mp ha_tb.symm with ⟨r, hr⟩; exact ⟨r, by linarith⟩
  obtain ⟨x8, hx8⟩ : ∃ x8, d2k = 1 + x8 * tb := by
    rcases Int.modEq_iff_dvd.mp hd_tb.symm with ⟨s, hs⟩; exact ⟨s, by linarith⟩
  have hC1 : C1 = lo x8 * up tb * lo x9 := by
    have h21 : tc * u * u * t * t = x8 + x9 + x8 * x9 * tb :=
      mul_left_cancel₀ htb (by linear_combination -hdet2k + d2k * hx9 + (1 + x9 * tb) * hx8)
    simp only [C1, lo, up, mm]; apply m2 <;> linarith
  have ha_tc : a2k ≡ ta [ZMOD tc] := (h00 ▸ pow_mod_c ta tb tc td (2 * (k' + 1))).trans hq
  obtain ⟨t1, ht1⟩ : ∃ t1, a2k = ta + t1 * tc := by
    rcases Int.modEq_iff_dvd.mp ha_tc.symm with ⟨r, hr⟩; exact ⟨r, by linarith⟩
  set Minv : Mat ℤ := !![td, -tb; -tc, ta]
  have hMM : M * Minv = 1 := by simp only [M, Minv, mm, m1]; apply m2 <;> first | linear_combination hdet | ring
  set t2 := (Minv * (up (-t1) * A1)) 0 1
  have hQ : Minv * (up (-t1) * A1) = up t2 := by
    have hdetQ : (Minv * (up (-t1) * A1)).det = 1 := by
      rw [Matrix.det_mul, Matrix.det_mul,
        show Minv.det = 1 by simp only [Minv, Matrix.det_fin_two_of]; linear_combination hdet,
        show (up (-t1)).det = 1 by simp [up],
        show A1.det = 1 by simp only [A1, Matrix.det_fin_two_of]; linear_combination hdet2k]
      ring
    have hq00 : (Minv * (up (-t1) * A1)) 0 0 = 1 := by
      simp only [Minv, up, A1, mm, Matrix.of_apply, Matrix.cons_val_zero]; linear_combination hdet + td * ht1
    have hq10 : (Minv * (up (-t1) * A1)) 1 0 = 0 := by
      simp only [Minv, up, A1, mm, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -tc * ht1
    have hq11 : (Minv * (up (-t1) * A1)) 1 1 = 1 := by rw [Matrix.det_fin_two, hq00, hq10] at hdetQ; linarith
    ext i j; fin_cases i <;> fin_cases j
    · exact hq00
    · rfl
    · exact hq10
    · exact hq11
  have hMeq : M = up (-t1) * A1 * up (-t2) := by
    calc M = M * (up t2 * up (-t2)) := by rw [up_add, add_neg_cancel, up_zero, Matrix.mul_one]
      _ = (M * Minv) * (up (-t1) * A1) * up (-t2) := by rw [← hQ]; simp [Matrix.mul_assoc]
      _ = up (-t1) * A1 * up (-t2) := by rw [hMM, Matrix.one_mul]
  exact ⟨t1, t2, x1, x2, u, pk, sk, x8, x9, by dsimp; rw [← hC1, hA1, ← hMeq]⟩

private lemma surj (A : Mat ℤ) (hA : A.det = 1) : ∃ v : Fin 14 → ℤ, F v = A := by
  set a := A 0 0; set b := A 0 1; set c := A 1 0; set d := A 1 1
  have hdetA : a * d - b * c = 1 := by rwa [Matrix.det_fin_two] at hA
  set w0 : ℤ := if a % 2 = 0 then 1 else 0
  set a0 := a + w0 * c; set b0 := b + w0 * d
  have hodd : a0 % 2 ≠ 0 := by
    by_cases ha : a % 2 = 0
    · simp only [a0, w0, ha, ite_true, one_mul]
      have : c % 2 ≠ 0 := fun hc => by
        have h2 : (2 : ℤ) ∣ a * d - b * c := ⟨(a / 2) * d - b * (c / 2), by
          have : a = 2 * (a / 2) := by omega
          have : c = 2 * (c / 2) := by omega
          linear_combination d * ‹a = _› - b * ‹c = _›⟩
        rw [hdetA] at h2; rcases h2 with ⟨r, hr⟩; omega
      omega
    · simp [a0, w0, ha]
  have hd0 : a0 * d - b0 * c = 1 := by dsimp [a0, b0]; linear_combination hdetA
  obtain ⟨q, t0, hqp, hq4, hqeq⟩ := prime_q hodd hd0
  set d1 := d + t0 * b0
  have hd1 : a0 * d1 - b0 * q = 1 := by dsimp [d1]; linear_combination hd0 - b0 * hqeq
  obtain ⟨p, u0, hpp, hp2, hcop, hpeq⟩ := prime_p hodd hq4 hd1
  set d2 := d1 + u0 * q
  have hd2 : a0 * d2 - p * q = 1 := by dsimp [d2]; linear_combination hd1 - q * hpeq
  have hA2 : lo t0 * up w0 * A * up u0 = !![a0, (p : ℤ); (q : ℤ), d2] := by
    rw [Matrix.eta_fin_two A]; simp only [lo, up, mm]
    apply m2
    · dsimp [a0]; ring
    · dsimp [a0, b0] at hpeq; linear_combination -hpeq
    · dsimp [a0] at hqeq; linear_combination -hqeq
    · dsimp [a0, b0, d1, d2]; linear_combination -u0 * hqeq
  obtain ⟨ε, k, hε, hk, hmp, hmq⟩ := exists_k hpp hqp hp2 hq4 hcop hd2
  set ta := ε * a0; set tb := ε * p; set tc := ε * q; set td := ε * d2
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> ring
  have hdetM : ta * td - tb * tc = 1 := by
    dsimp [ta, tb, tc, td]; linear_combination hd2 + (a0 * d2 - p * q) * hε2
  have htb : tb ≠ 0 := by dsimp [tb]; rcases hε with rfl | rfl <;> omega
  obtain ⟨t1, t2, x1, x2, u, pk, sk, x8, x9, hdec⟩ := decomp hk htb hdetM hmp hmq
  set y : ℤ := if ε = 1 then 0 else 1
  refine ⟨![y, y - w0, -t0, -t1, x1, x2, tc, u, -pk, -sk, tb, x8, x9, -t2 - u0], ?_⟩
  have ht : -(-pk + -sk) = pk + sk := by ring
  have hsp : up (-t2 - u0) = up (-t2) * up (-u0) := by rw [up_add, sub_eq_add_neg]
  have hFe : F ![y, y - w0, -t0, -t1, x1, x2, tc, u, -pk, -sk, tb, x8, x9, -t2 - u0] =
      (lo (-2 * y) * up y * lo (-2 * y) * up (y - w0)) * lo (-t0) *
        (up (-t1) * (P x1 (tb * (pk + sk) * (pk + sk)) tc x2 u *
          (Ji * P (-pk) (-tb) (-tc * u * u) (-sk) (pk + sk) * J) *
          (lo x8 * up tb * lo x9)) * up (-t2)) * up (-u0) := by
    change lo (-2 * y) * up y * lo (-2 * y) * up (y - w0) * lo (-t0) * up (-t1) *
      P x1 (tb * -(-pk + -sk) * -(-pk + -sk)) tc x2 u *
      (Ji * P (-pk) (-tb) (-tc * u * u) (-sk) (-(-pk + -sk)) * J) *
      lo x8 * up tb * lo x9 * up (-t2 - u0) = _
    rw [ht, hsp]; simp only [Matrix.mul_assoc]
  have hM : (!![ta, tb; tc, td] : Mat ℤ) = ε • (lo t0 * up w0 * A * up u0) := by
    rw [hA2]; ext i j; fin_cases i <;> fin_cases j <;> rfl
  rw [hFe, sign_sw ε w0 hε, hdec, hM]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε2, one_smul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (lo (-t0)) (lo t0), lo_add, neg_add_cancel, lo_zero, Matrix.one_mul,
    ← Matrix.mul_assoc (up (-w0)) (up w0), up_add, neg_add_cancel, up_zero, Matrix.one_mul,
    up_add, add_neg_cancel, up_zero, Matrix.mul_one]

end OMA_mo504574

theorem OMA.solution : type_of% @OMA.S_mo_504574.main := by
  refine ⟨14, fun i j => OMA_mo504574.F MvPolynomial.X i j, by decide, ?_⟩
  have hev : ∀ x : Fin 14 → ℤ,
      (fun i j => MvPolynomial.eval x (OMA_mo504574.F MvPolynomial.X i j)) = OMA_mo504574.F x := fun x => by
    change (OMA_mo504574.F MvPolynomial.X).map (MvPolynomial.eval x) = _
    rw [OMA_mo504574.map_F]; congr 1; ext k; exact MvPolynomial.eval_X k
  ext A
  simp only [Set.mem_range]
  exact ⟨fun ⟨x, hx⟩ => hx ▸ hev x ▸ OMA_mo504574.det_F x,
    fun hA => let ⟨v, hv⟩ := OMA_mo504574.surj A hA; ⟨v, by rw [hev, hv]⟩⟩
