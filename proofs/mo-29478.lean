import OMAStatements.S_mo_29478

-- Problem: Trigonometry related to Rogers-Ramanujan identities (mo-29478)
-- Upstream: statements/mo-29478.lean (declaration OMA.S_mo_29478.main)
-- Credit: @samuelkahessay
-- Attribution: Question by Wadim Zudilin (https://mathoverflow.net/questions/29478);
--   counterexample triple (n = 4, k = 3, j = 1) proposed by Max Alekseyev;
--   Lean statement formalized by @Aryan-Poonacha (PR #116457);
--   cyclotomic conjugation sign-obstruction idea noted by @mikaeldusenne (desk note #745318).

namespace MO29478Disproof

noncomputable section

open Polynomial OMA.S_mo_29478

private def Pz : ℤ[X] :=
  X ^ 6 - X ^ 5 - 5 * X ^ 4 + 4 * X ^ 3 + 6 * X ^ 2 - 3 * X - 1

private def Pq : ℚ[X] := Pz.map (Int.castRingHom ℚ)

private def f2 : (ZMod 2)[X] := Pz.map (Int.castRingHom (ZMod 2))

private lemma two_eq_zero_poly : (2 : (ZMod 2)[X]) = 0 := by
  rw [← Polynomial.C_ofNat]
  have h : (2 : ZMod 2) = 0 := by decide
  rw [h, map_zero]

private lemma char2_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  calc p + p = 2 * p := by ring
    _ = 0 := by rw [two_eq_zero_poly, zero_mul]

private lemma zmod2_cases (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · left; rfl
  · right; rfl

private lemma f2_eq : f2 = X ^ 6 + X ^ 5 + X ^ 4 + X + 1 := by
  have h2 := two_eq_zero_poly
  have h5 : (5 : (ZMod 2)[X]) = 1 := by
    calc (5 : (ZMod 2)[X]) = 2 * 2 + 1 := by ring
      _ = 1 := by rw [h2]; simp
  have h4 : (4 : (ZMod 2)[X]) = 0 := by
    calc (4 : (ZMod 2)[X]) = 2 * 2 := by ring
      _ = 0 := by rw [h2]; simp
  have h6 : (6 : (ZMod 2)[X]) = 0 := by
    calc (6 : (ZMod 2)[X]) = 2 * 3 := by ring
      _ = 0 := by rw [h2]; simp
  have h3 : (3 : (ZMod 2)[X]) = 1 := by
    calc (3 : (ZMod 2)[X]) = 2 + 1 := by ring
      _ = 1 := by rw [h2]; simp
  have hneg : ∀ p : (ZMod 2)[X], -p = p := fun p =>
    eq_of_sub_eq_zero (by linear_combination -char2_add_self p)
  unfold f2 Pz
  simp only [Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat]
  rw [h5, h4, h6, h3]
  simp only [sub_eq_add_neg, hneg, one_mul, zero_mul, add_zero]

private lemma f2_eval_zero : f2.eval 0 = 1 := by
  rw [f2_eq]; simp

private lemma f2_eval_one : f2.eval 1 = 1 := by
  rw [f2_eq]
  have h : (1 : ZMod 2) ^ 6 + 1 ^ 5 + 1 ^ 4 + 1 + 1 = 1 := by decide
  simpa using h

private lemma f2_natDegree : f2.natDegree = 6 := by
  rw [f2_eq]; compute_degree!

private lemma f2_ne_zero : f2 ≠ 0 := by
  intro h; have := f2_eval_zero; simp [h] at this

private lemma zmod2_poly_eq_sum (g : (ZMod 2)[X]) (hd : g.natDegree ≤ 3) :
    g = C (g.coeff 0) + C (g.coeff 1) * X + C (g.coeff 2) * X ^ 2 + C (g.coeff 3) * X ^ 3 := by
  have h := Polynomial.as_sum_range_C_mul_X_pow' (p := g) (n := 4) (by omega)
  rw [h]
  simp [Finset.sum_range_succ, add_assoc]

private lemma not_dvd_f2_of_deg_le_three (g : (ZMod 2)[X])
    (h1 : 1 ≤ g.natDegree) (h3 : g.natDegree ≤ 3) : ¬ (g ∣ f2) := by
  intro hdvd
  have h0 : g.eval 0 ≠ 0 := by
    intro he
    rcases hdvd with ⟨q, hq⟩
    have := congrArg (fun p => p.eval 0) hq
    simp [f2_eval_zero, he] at this
  have h1e : g.eval 1 ≠ 0 := by
    intro he
    rcases hdvd with ⟨q, hq⟩
    have := congrArg (fun p => p.eval 1) hq
    simp [f2_eval_one, he] at this
  have hg := zmod2_poly_eq_sum g h3
  have hc0 : g.coeff 0 = 1 := by
    have hev : g.eval 0 = g.coeff 0 := by rw [hg]; simp
    rcases zmod2_cases (g.coeff 0) with h | h
    · exact absurd (hev.trans h) h0
    · exact h
  have hc_sum : g.coeff 0 + g.coeff 1 + g.coeff 2 + g.coeff 3 = 1 := by
    have hev : g.eval 1 = g.coeff 0 + g.coeff 1 + g.coeff 2 + g.coeff 3 := by rw [hg]; simp
    rcases zmod2_cases (g.eval 1) with h | h
    · exact absurd h h1e
    · exact hev.symm.trans h
  rcases zmod2_cases (g.coeff 1) with hc1 | hc1 <;>
    rcases zmod2_cases (g.coeff 2) with hc2 | hc2 <;>
    rcases zmod2_cases (g.coeff 3) with hc3 | hc3
  · -- (0, 0, 0): g = 1, contradicts 1 ≤ deg g
    have : g = 1 := by rw [hg, hc0, hc1, hc2, hc3]; simp
    rw [this] at h1; simp at h1
  · -- (0, 0, 1): eval 1 = 0
    rw [hc0, hc1, hc2, hc3] at hc_sum; revert hc_sum; decide
  · -- (0, 1, 0): eval 1 = 0
    rw [hc0, hc1, hc2, hc3] at hc_sum; revert hc_sum; decide
  · -- (0, 1, 1): g = X^3 + X^2 + 1
    have hge : g = X ^ 3 + X ^ 2 + 1 := by rw [hg, hc0, hc1, hc2, hc3]; simp; ring
    have hid : f2 = g * (X ^ 3 + X) + 1 := by
      rw [f2_eq, hge]
      linear_combination -char2_add_self (X ^ 3)
    have hd1 : g ∣ 1 := by
      have : (1 : (ZMod 2)[X]) = f2 - g * (X ^ 3 + X) := by linear_combination -hid
      rw [this]; exact dvd_sub hdvd (dvd_mul_right g _)
    have hle := Polynomial.natDegree_le_of_dvd hd1 one_ne_zero
    simp at hle; omega
  · -- (1, 0, 0): eval 1 = 0
    rw [hc0, hc1, hc2, hc3] at hc_sum; revert hc_sum; decide
  · -- (1, 0, 1): g = X^3 + X + 1
    have hge : g = X ^ 3 + X + 1 := by rw [hg, hc0, hc1, hc2, hc3]; simp; ring
    have hgd : g.natDegree = 3 := by rw [hge]; compute_degree!
    have hid : f2 = g * (X ^ 3 + X ^ 2) + (X ^ 2 + X + 1) := by
      rw [f2_eq, hge]
      linear_combination -char2_add_self (X ^ 3) - char2_add_self (X ^ 2)
    have hdr : g ∣ (X ^ 2 + X + 1) := by
      have : (X ^ 2 + X + 1 : (ZMod 2)[X]) = f2 - g * (X ^ 3 + X ^ 2) := by
        linear_combination -hid
      rw [this]; exact dvd_sub hdvd (dvd_mul_right g _)
    have hrne : (X ^ 2 + X + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro h; have := congrArg (fun p => p.eval 0) h; simp at this
    have hrd : (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 := by compute_degree!
    have hle := Polynomial.natDegree_le_of_dvd hdr hrne
    omega
  · -- (1, 1, 0): g = X^2 + X + 1
    have hge : g = X ^ 2 + X + 1 := by rw [hg, hc0, hc1, hc2, hc3]; simp; ring
    have hgd : g.natDegree = 2 := by rw [hge]; compute_degree!
    have hid : f2 = g * X ^ 4 + (X + 1) := by
      rw [f2_eq, hge]; ring
    have hdr : g ∣ (X + 1) := by
      have : (X + 1 : (ZMod 2)[X]) = f2 - g * X ^ 4 := by linear_combination -hid
      rw [this]; exact dvd_sub hdvd (dvd_mul_right g _)
    have hrne : (X + 1 : (ZMod 2)[X]) ≠ 0 := by
      intro h; have := congrArg (fun p => p.eval 0) h; simp at this
    have hrd : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by compute_degree!
    have hle := Polynomial.natDegree_le_of_dvd hdr hrne
    omega
  · -- (1, 1, 1): eval 1 = 0
    rw [hc0, hc1, hc2, hc3] at hc_sum; revert hc_sum; decide

private lemma f2_irreducible : Irreducible f2 := by
  refine ⟨?_, ?_⟩
  · intro hu
    have h0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [f2_natDegree] at h0; omega
  · intro a b hab
    have ha0 : a ≠ 0 := by rintro rfl; simp [f2_ne_zero] at hab
    have hb0 : b ≠ 0 := by rintro rfl; simp [f2_ne_zero] at hab
    have hdeg : a.natDegree + b.natDegree = 6 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, f2_natDegree]
    by_cases ha : a.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha]
      have hc : a.coeff 0 ≠ 0 := by
        intro h; apply ha0; rw [Polynomial.eq_C_of_natDegree_eq_zero ha, h, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
    · by_cases hb : b.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb]
        have hc : b.coeff 0 ≠ 0 := by
          intro h; apply hb0; rw [Polynomial.eq_C_of_natDegree_eq_zero hb, h, map_zero]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hc)
      · exfalso
        by_cases hle : a.natDegree ≤ 3
        · exact not_dvd_f2_of_deg_le_three a (by omega) hle ⟨b, hab⟩
        · exact not_dvd_f2_of_deg_le_three b (by omega) (by omega) ⟨a, by rw [mul_comm]; exact hab⟩

private lemma Pz_monic : Pz.Monic := by
  unfold Pz; monicity!

private lemma Pq_irreducible : Irreducible Pq := by
  have hirrZ : Irreducible Pz :=
    Polynomial.Monic.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) Pz Pz_monic f2_irreducible
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast Pz_monic.isPrimitive).mp hirrZ

-- Chebyshev-like polynomials u_m(t) = sin(m*θ)/sin(θ) with t = 2 cos(θ)
private def uPoly : ℕ → ℚ[X]
  | 0 => 0
  | 1 => 1
  | m + 2 => X * uPoly (m + 1) - uPoly m

private lemma sin_mul_eq_eval_uPoly (θ : ℝ) :
    ∀ m : ℕ, Real.sin (m * θ) = Polynomial.aeval (2 * Real.cos θ) (uPoly m) * Real.sin θ
  | 0 => by simp [uPoly]
  | 1 => by simp [uPoly]
  | m + 2 => by
    have ih1 := sin_mul_eq_eval_uPoly θ (m + 1)
    have ih0 := sin_mul_eq_eval_uPoly θ m
    have htrig : Real.sin ((m + 2 : ℕ) * θ) + Real.sin (m * θ) =
        2 * Real.cos θ * Real.sin ((m + 1 : ℕ) * θ) := by
      have h1 : ((m + 2 : ℕ) : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ + θ := by push_cast; ring
      have h2 : (m : ℝ) * θ = ((m + 1 : ℕ) : ℝ) * θ - θ := by push_cast; ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp only [uPoly, map_sub, map_mul, Polynomial.aeval_X]
    linear_combination htrig + (2 * Real.cos θ) * ih1 - ih0

private lemma Pq_eval_eq (x : ℝ) :
    Polynomial.aeval x Pq = x ^ 6 - x ^ 5 - 5 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 - 3 * x - 1 := by
  unfold Pq Pz
  simp [Polynomial.aeval_def]

private lemma Pq_root_cos : Polynomial.aeval (2 * Real.cos (Real.pi / 13)) Pq = 0 := by
  set θ := Real.pi / 13
  set t := 2 * Real.cos θ
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by dsimp [θ]; positivity) (by dsimp [θ]; linarith [Real.pi_pos])
  have h76 : Real.sin ((7 : ℕ) * θ) = Real.sin ((6 : ℕ) * θ) := by
    have : (7 : ℕ) * θ = Real.pi - (6 : ℕ) * θ := by dsimp [θ]; ring
    rw [this, Real.sin_pi_sub]
  have h7 := sin_mul_eq_eval_uPoly θ 7
  have h6 := sin_mul_eq_eval_uPoly θ 6
  have heq : Polynomial.aeval t (uPoly 7) = Polynomial.aeval t (uPoly 6) :=
    mul_right_cancel₀ hsin_pos.ne' (h7.symm.trans (h76.trans h6))
  have hdiff : Polynomial.aeval t Pq = Polynomial.aeval t (uPoly 7) - Polynomial.aeval t (uPoly 6) := by
    rw [Pq_eval_eq]
    simp [uPoly]
    ring
  linarith

private lemma exists_real_root_P :
    ∃ r : ℝ, r ∈ Set.Icc (-114 / 100 : ℝ) (-113 / 100) ∧ Polynomial.aeval r Pq = 0 := by
  let g : ℝ → ℝ := fun x => x ^ 6 - x ^ 5 - 5 * x ^ 4 + 4 * x ^ 3 + 6 * x ^ 2 - 3 * x - 1
  have hcont : ContinuousOn g (Set.Icc (-114 / 100 : ℝ) (-113 / 100)) := by
    fun_prop
  have hlo : g (-114 / 100) ≤ 0 := by dsimp [g]; norm_num
  have hhi : 0 ≤ g (-113 / 100) := by dsimp [g]; norm_num
  have h0 : (0 : ℝ) ∈ Set.Icc (g (-114 / 100)) (g (-113 / 100)) := ⟨hlo, hhi⟩
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc (by norm_num : (-114 / 100 : ℝ) ≤ -113 / 100) hcont h0
  exact ⟨r, hr, by rw [Pq_eval_eq]; exact hgr⟩

-- Polynomials in t representing x1 (= x3), x2, and target modulo Pq
private def x1Poly : ℚ[X] := X ^ 3 - 3 * X - 1
private def x2Poly : ℚ[X] := X ^ 5 + X ^ 4 - 4 * X ^ 3 - 4 * X ^ 2 + X + 1
private def tgPoly : ℚ[X] := -X ^ 5 + X ^ 4 + 5 * X ^ 3 - 3 * X ^ 2 - 6 * X

private lemma eval_x1_eq (x : ℝ) :
    Polynomial.aeval x x1Poly = x ^ 3 - 3 * x - 1 := by
  unfold x1Poly; simp [map_ofNat]

private lemma eval_x2_eq (x : ℝ) :
    Polynomial.aeval x x2Poly = x ^ 5 + x ^ 4 - 4 * x ^ 3 - 4 * x ^ 2 + x + 1 := by
  unfold x2Poly; simp [map_ofNat]

private lemma eval_tg_eq (x : ℝ) :
    Polynomial.aeval x tgPoly = -x ^ 5 + x ^ 4 + 5 * x ^ 3 - 3 * x ^ 2 - 6 * x := by
  unfold tgPoly; simp [map_ofNat]

private lemma real_x1_of_root (t : ℝ) (ht : Polynomial.aeval t Pq = 0)
    (h5 : t ^ 4 - 3 * t ^ 2 + 1 ≠ 0) :
    t / (t ^ 4 - 3 * t ^ 2 + 1) = Polynomial.aeval t x1Poly := by
  rw [Pq_eval_eq] at ht
  rw [eval_x1_eq, div_eq_iff h5]
  linear_combination -(t + 1) * ht

private lemma real_x2_of_root (t : ℝ) (ht : Polynomial.aeval t Pq = 0)
    (h4 : t ^ 3 - 2 * t ≠ 0) (h5 : t ^ 4 - 3 * t ^ 2 + 1 ≠ 0) :
    (t * (t ^ 2 - 1)) / ((t ^ 3 - 2 * t) * (t ^ 4 - 3 * t ^ 2 + 1)) = Polynomial.aeval t x2Poly := by
  rw [Pq_eval_eq] at ht
  rw [eval_x2_eq, div_eq_iff (mul_ne_zero h4 h5)]
  linear_combination -(t ^ 6 + 2 * t ^ 5 - 2 * t ^ 4 - 5 * t ^ 3 - t ^ 2 + t) * ht

private lemma real_tg_of_root (t : ℝ) (ht : Polynomial.aeval t Pq = 0)
    (h3 : t ^ 2 - 1 ≠ 0) (h5 : t ^ 4 - 3 * t ^ 2 + 1 ≠ 0) :
    1 - (t * (t ^ 5 - 4 * t ^ 3 + 3 * t)) / ((t ^ 2 - 1) * (t ^ 4 - 3 * t ^ 2 + 1)) =
      Polynomial.aeval t tgPoly := by
  rw [Pq_eval_eq] at ht
  rw [eval_tg_eq]
  have hne := mul_ne_zero h3 h5
  have h : 1 - (-t ^ 5 + t ^ 4 + 5 * t ^ 3 - 3 * t ^ 2 - 6 * t) =
      (t * (t ^ 5 - 4 * t ^ 3 + 3 * t)) / ((t ^ 2 - 1) * (t ^ 4 - 3 * t ^ 2 + 1)) := by
    rw [eq_div_iff hne]
    linear_combination (t ^ 5 - 4 * t ^ 3 - t ^ 2 + 3 * t + 1) * ht
  linarith

private lemma bounds_at_r (r : ℝ) (hr : r ∈ Set.Icc (-114 / 100 : ℝ) (-113 / 100)) :
    0 < Polynomial.aeval r x1Poly ∧ Polynomial.aeval r x1Poly < 1 ∧
    0 < Polynomial.aeval r x2Poly ∧ Polynomial.aeval r x2Poly < 1 ∧
    Polynomial.aeval r tgPoly < 0 := by
  rw [eval_x1_eq, eval_x2_eq, eval_tg_eq]
  set d : ℝ := r + 114 / 100
  have hd0 : 0 ≤ d := by dsimp [d]; linarith [hr.1]
  have hd1 : d ≤ 1 / 100 := by dsimp [d]; linarith [hr.2]
  have hr_eq : r = -114 / 100 + d := by dsimp [d]; ring
  have hd2_0 : 0 ≤ d ^ 2 := by positivity
  have hd2_1 : d ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := pow_le_pow_left₀ hd0 hd1 2
  have hd3_0 : 0 ≤ d ^ 3 := by positivity
  have hd3_1 : d ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hd0 hd1 3
  have hd4_0 : 0 ≤ d ^ 4 := by positivity
  have hd4_1 : d ^ 4 ≤ (1 / 100 : ℝ) ^ 4 := pow_le_pow_left₀ hd0 hd1 4
  have hd5_0 : 0 ≤ d ^ 5 := by positivity
  have hd5_1 : d ^ 5 ≤ (1 / 100 : ℝ) ^ 5 := pow_le_pow_left₀ hd0 hd1 5
  rw [hr_eq]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h : (-114 / 100 + d) ^ 3 - 3 * (-114 / 100 + d) - 1 =
        938456 / 1000000 + 8988 / 10000 * d - 342 / 100 * d ^ 2 + d ^ 3 := by ring
    rw [h]; linarith
  · have h : (-114 / 100 + d) ^ 3 - 3 * (-114 / 100 + d) - 1 =
        938456 / 1000000 + 8988 / 10000 * d - 342 / 100 * d ^ 2 + d ^ 3 := by ring
    rw [h]; linarith
  · have h : (-114 / 100 + d) ^ 5 + (-114 / 100 + d) ^ 4 - 4 * (-114 / 100 + d) ^ 3 -
        4 * (-114 / 100 + d) ^ 2 + (-114 / 100 + d) + 1 =
        3513215776 / 10000000000 - 29565752 / 10000000 * d + 266216 / 100000 * d ^ 2 +
        4436 / 1000 * d ^ 3 - 47 / 10 * d ^ 4 + d ^ 5 := by ring
    rw [h]; linarith
  · have h : (-114 / 100 + d) ^ 5 + (-114 / 100 + d) ^ 4 - 4 * (-114 / 100 + d) ^ 3 -
        4 * (-114 / 100 + d) ^ 2 + (-114 / 100 + d) + 1 =
        3513215776 / 10000000000 - 29565752 / 10000000 * d + 266216 / 100000 * d ^ 2 +
        4436 / 1000 * d ^ 3 - 47 / 10 * d ^ 4 + d ^ 5 := by ring
    rw [h]; linarith
  · have h : -(-114 / 100 + d) ^ 5 + (-114 / 100 + d) ^ 4 + 5 * (-114 / 100 + d) ^ 3 -
        3 * (-114 / 100 + d) ^ 2 - 6 * (-114 / 100 + d) =
        -8521452576 / 10000000000 + 59630232 / 10000000 * d + 251304 / 100000 * d ^ 2 -
        12556 / 1000 * d ^ 3 + 67 / 10 * d ^ 4 - d ^ 5 := by ring
    rw [h]; linarith

-- Abstract factor / outerProd over any CommRing
private def factorR {R : Type*} [CommRing R] {n : ℕ} (x : Idx n → R) (t : Factor n) : R :=
  let p := x t.2.1 * (t.2.2.map x).prod
  if t.1 then 1 + p else 1 - p

private def outerProdR {R : Type*} [CommRing R] {n : ℕ} (x : Idx n → R) (L : List (Factor n)) : R :=
  (L.map (factorR x)).prod

private lemma map_factorR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (x : Idx n → R) (t : Factor n) :
    φ (factorR x t) = factorR (fun i => φ (x i)) t := by
  unfold factorR
  cases t.1 <;> simp [map_add, map_sub, map_mul, map_one, map_list_prod, List.map_map] <;> rfl

private lemma map_outerProdR {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) {n : ℕ}
    (x : Idx n → R) (L : List (Factor n)) :
    φ (outerProdR x L) = outerProdR (fun i => φ (x i)) L := by
  unfold outerProdR
  rw [map_list_prod, List.map_map]
  congr 1
  exact List.map_congr_left (fun t _ => map_factorR φ x t)

private lemma list_prod_pos_lt_one {n : ℕ} (y : Idx n → ℝ)
    (hy0 : ∀ i, 0 < y i) (hy1 : ∀ i, y i < 1) :
    ∀ L : List (Idx n), 0 < (L.map y).prod ∧ (L.map y).prod ≤ 1
  | [] => by simp
  | a :: as => by
    obtain ⟨h0, h1⟩ := list_prod_pos_lt_one y hy0 hy1 as
    simp only [List.map_cons, List.prod_cons]
    refine ⟨mul_pos (hy0 a) h0, ?_⟩
    calc y a * (as.map y).prod ≤ 1 * 1 :=
          mul_le_mul (hy1 a).le h1 h0.le zero_le_one
      _ = 1 := one_mul 1

private lemma outerProdR_pos {n : ℕ} (y : Idx n → ℝ)
    (hy0 : ∀ i, 0 < y i) (hy1 : ∀ i, y i < 1) (L : List (Factor n)) :
    0 < outerProdR y L := by
  unfold outerProdR
  apply List.prod_pos
  intro v hv
  rw [List.mem_map] at hv
  rcases hv with ⟨t, -, rfl⟩
  unfold factorR
  obtain ⟨h0, h1⟩ := list_prod_pos_lt_one y hy0 hy1 t.2.2
  have hp0 : 0 < y t.2.1 * (t.2.2.map y).prod := mul_pos (hy0 t.2.1) h0
  have hp1 : y t.2.1 * (t.2.2.map y).prod < 1 := by
    calc y t.2.1 * (t.2.2.map y).prod ≤ y t.2.1 * 1 := mul_le_mul_of_nonneg_left h1 (hy0 t.2.1).le
      _ = y t.2.1 := mul_one _
      _ < 1 := hy1 t.2.1
  cases t.1 <;> simp <;> linarith

private lemma bracket_pos (m : ℕ) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    0 < bracket 4 3 m := by
  unfold bracket
  have hden : ((4 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) + 1 = 13 := by norm_num
  rw [hden]
  apply Real.sin_pos_of_pos_of_lt_pi
  · have : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    positivity
  · have : (m : ℝ) ≤ 12 := by exact_mod_cast hm12
    nlinarith [Real.pi_pos]

private lemma bracket_eq_uPoly (m : ℕ) :
    bracket 4 3 m = Polynomial.aeval (2 * Real.cos (Real.pi / 13)) (uPoly m) * Real.sin (Real.pi / 13) := by
  unfold bracket
  have h : Real.pi * (m : ℝ) / (((4 : ℕ) : ℝ) * ((3 : ℕ) : ℝ) + 1) = (m : ℕ) * (Real.pi / 13) := by
    push_cast; ring
  rw [h]
  exact sin_mul_eq_eval_uPoly (Real.pi / 13) m

private lemma uPoly_eval_ne_zero (m : ℕ) (hm1 : 1 ≤ m) (hm12 : m ≤ 12) :
    Polynomial.aeval (2 * Real.cos (Real.pi / 13)) (uPoly m) ≠ 0 := by
  intro h
  have hpos := bracket_pos m hm1 hm12
  rw [bracket_eq_uPoly m, h, zero_mul] at hpos
  exact lt_irrefl 0 hpos

private lemma x_eq_eval (i : Idx 4) :
    a (bracket 4 3) 4 3 i.val =
      Polynomial.aeval (2 * Real.cos (Real.pi / 13))
        (if i.val = 2 then x2Poly else x1Poly) := by
  set b := bracket 4 3
  set t := 2 * Real.cos (Real.pi / 13)
  set s := Real.sin (Real.pi / 13)
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hb1 : b 1 ≠ 0 := (bracket_pos 1 (by omega) (by omega)).ne'
  have hb2 : b 2 ≠ 0 := (bracket_pos 2 (by omega) (by omega)).ne'
  have hb3 : b 3 ≠ 0 := (bracket_pos 3 (by omega) (by omega)).ne'
  have hb4 : b 4 ≠ 0 := (bracket_pos 4 (by omega) (by omega)).ne'
  have hb5 : b 5 ≠ 0 := (bracket_pos 5 (by omega) (by omega)).ne'
  have hu2 : Polynomial.aeval t (uPoly 2) = t := by simp [uPoly]
  have hu3 : Polynomial.aeval t (uPoly 3) = t ^ 2 - 1 := by simp [uPoly]; ring
  have hu4 : Polynomial.aeval t (uPoly 4) = t ^ 3 - 2 * t := by simp [uPoly]; ring
  have hu5 : Polynomial.aeval t (uPoly 5) = t ^ 4 - 3 * t ^ 2 + 1 := by simp [uPoly]; ring
  have h5ne : t ^ 4 - 3 * t ^ 2 + 1 ≠ 0 := by rw [← hu5]; exact uPoly_eval_ne_zero 5 (by omega) (by omega)
  have h4ne : t ^ 3 - 2 * t ≠ 0 := by rw [← hu4]; exact uPoly_eval_ne_zero 4 (by omega) (by omega)
  have hb2e : b 2 = t * s := by change bracket 4 3 2 = t * s; rw [bracket_eq_uPoly 2]; exact congrArg (· * s) hu2
  have hb3e : b 3 = (t ^ 2 - 1) * s := by change bracket 4 3 3 = (t ^ 2 - 1) * s; rw [bracket_eq_uPoly 3]; exact congrArg (· * s) hu3
  have hb4e : b 4 = (t ^ 3 - 2 * t) * s := by change bracket 4 3 4 = (t ^ 3 - 2 * t) * s; rw [bracket_eq_uPoly 4]; exact congrArg (· * s) hu4
  have hb5e : b 5 = (t ^ 4 - 3 * t ^ 2 + 1) * s := by change bracket 4 3 5 = (t ^ 4 - 3 * t ^ 2 + 1) * s; rw [bracket_eq_uPoly 5]; exact congrArg (· * s) hu5
  rcases i with ⟨iv, hi1, hi4⟩
  have hcases : iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · simp only [show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have ha : a b 4 3 1 = b 2 / b 5 := by
      unfold a sineFact
      simp [Finset.prod_range_succ]
      field_simp
    rw [ha, hb2e, hb5e, mul_div_mul_right _ _ hs]
    exact real_x1_of_root t Pq_root_cos h5ne
  · simp only [↓reduceIte]
    have ha : a b 4 3 2 = (b 2 * b 3) / (b 4 * b 5) := by
      unfold a sineFact
      simp [Finset.prod_range_succ]
      field_simp
    rw [ha, hb2e, hb3e, hb4e, hb5e]
    have hsimp : (t * s * ((t ^ 2 - 1) * s)) / ((t ^ 3 - 2 * t) * s * ((t ^ 4 - 3 * t ^ 2 + 1) * s)) =
        (t * (t ^ 2 - 1)) / ((t ^ 3 - 2 * t) * (t ^ 4 - 3 * t ^ 2 + 1)) := by
      field_simp
    rw [hsimp]
    exact real_x2_of_root t Pq_root_cos h4ne h5ne
  · simp only [show (3 : ℕ) ≠ 2 by decide, ↓reduceIte]
    have ha : a b 4 3 3 = b 2 / b 5 := by
      unfold a sineFact
      simp [Finset.prod_range_succ]
      field_simp
    rw [ha, hb2e, hb5e, mul_div_mul_right _ _ hs]
    exact real_x1_of_root t Pq_root_cos h5ne

private lemma target_eq_eval :
    target (bracket 4 3) 4 3 1 = Polynomial.aeval (2 * Real.cos (Real.pi / 13)) tgPoly := by
  set b := bracket 4 3
  set t := 2 * Real.cos (Real.pi / 13)
  set s := Real.sin (Real.pi / 13)
  have hs : s ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])).ne'
  have hu2 : Polynomial.aeval t (uPoly 2) = t := by simp [uPoly]
  have hu3 : Polynomial.aeval t (uPoly 3) = t ^ 2 - 1 := by simp [uPoly]; ring
  have hu5 : Polynomial.aeval t (uPoly 5) = t ^ 4 - 3 * t ^ 2 + 1 := by simp [uPoly]; ring
  have hu6 : Polynomial.aeval t (uPoly 6) = t ^ 5 - 4 * t ^ 3 + 3 * t := by simp [uPoly]; ring
  have h3ne : t ^ 2 - 1 ≠ 0 := by rw [← hu3]; exact uPoly_eval_ne_zero 3 (by omega) (by omega)
  have h5ne : t ^ 4 - 3 * t ^ 2 + 1 ≠ 0 := by rw [← hu5]; exact uPoly_eval_ne_zero 5 (by omega) (by omega)
  have hb2e : b 2 = t * s := by change bracket 4 3 2 = t * s; rw [bracket_eq_uPoly 2]; exact congrArg (· * s) hu2
  have hb3e : b 3 = (t ^ 2 - 1) * s := by change bracket 4 3 3 = (t ^ 2 - 1) * s; rw [bracket_eq_uPoly 3]; exact congrArg (· * s) hu3
  have hb5e : b 5 = (t ^ 4 - 3 * t ^ 2 + 1) * s := by change bracket 4 3 5 = (t ^ 4 - 3 * t ^ 2 + 1) * s; rw [bracket_eq_uPoly 5]; exact congrArg (· * s) hu5
  have hb6e : b 6 = (t ^ 5 - 4 * t ^ 3 + 3 * t) * s := by change bracket 4 3 6 = (t ^ 5 - 4 * t ^ 3 + 3 * t) * s; rw [bracket_eq_uPoly 6]; exact congrArg (· * s) hu6
  unfold target
  change 1 - b 2 * b 6 / (b 3 * b 5) = Polynomial.aeval t tgPoly
  rw [hb2e, hb3e, hb5e, hb6e]
  have hsimp : (t * s * ((t ^ 5 - 4 * t ^ 3 + 3 * t) * s)) /
      ((t ^ 2 - 1) * s * ((t ^ 4 - 3 * t ^ 2 + 1) * s)) =
      (t * (t ^ 5 - 4 * t ^ 3 + 3 * t)) / ((t ^ 2 - 1) * (t ^ 4 - 3 * t ^ 2 + 1)) := by
    field_simp
  rw [hsimp]
  exact real_tg_of_root t Pq_root_cos h3ne h5ne

end

end MO29478Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_29478.main) := by
  intro hmain
  have hinst := hmain 4 3 (by decide) (by decide) ⟨1, by decide, by decide⟩
  dsimp only at hinst
  rcases hinst with ⟨P, Q, hQne, heq⟩
  have hmul : OMA.S_mo_29478.target (OMA.S_mo_29478.bracket 4 3) 4 3 1 *
      OMA.S_mo_29478.outerProd (fun i : OMA.S_mo_29478.Idx 4 => OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) Q =
      OMA.S_mo_29478.outerProd (fun i : OMA.S_mo_29478.Idx 4 => OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) P := by
    rw [heq, div_mul_cancel₀ _ hQne]
  have : Fact (Irreducible MO29478Disproof.Pq) := ⟨MO29478Disproof.Pq_irreducible⟩
  let K := AdjoinRoot MO29478Disproof.Pq
  let φ₁ : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ)
    (2 * Real.cos (Real.pi / 13)) MO29478Disproof.Pq_root_cos
  obtain ⟨r, hr_mem, hr_root⟩ := MO29478Disproof.exists_real_root_P
  let φ₂ : K →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) r hr_root
  let xK : OMA.S_mo_29478.Idx 4 → K := fun i =>
    AdjoinRoot.mk MO29478Disproof.Pq (if i.val = 2 then MO29478Disproof.x2Poly else MO29478Disproof.x1Poly)
  let tgK : K := AdjoinRoot.mk MO29478Disproof.Pq MO29478Disproof.tgPoly
  have hφ₁_mk : ∀ p : Polynomial ℚ, φ₁ (AdjoinRoot.mk MO29478Disproof.Pq p) =
      Polynomial.aeval (2 * Real.cos (Real.pi / 13)) p := fun p => by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.lift_mk MO29478Disproof.Pq_root_cos p
  have hφ₂_mk : ∀ p : Polynomial ℚ, φ₂ (AdjoinRoot.mk MO29478Disproof.Pq p) = Polynomial.aeval r p := fun p => by
    rw [Polynomial.aeval_def]
    exact AdjoinRoot.lift_mk hr_root p
  have hx₁ : (fun i : OMA.S_mo_29478.Idx 4 => φ₁ (xK i)) =
      (fun i : OMA.S_mo_29478.Idx 4 => OMA.S_mo_29478.a (OMA.S_mo_29478.bracket 4 3) 4 3 i.val) := by
    funext i
    rw [hφ₁_mk, ← MO29478Disproof.x_eq_eval i]
  have htg₁ : φ₁ tgK = OMA.S_mo_29478.target (OMA.S_mo_29478.bracket 4 3) 4 3 1 := by
    rw [hφ₁_mk, ← MO29478Disproof.target_eq_eval]
  have hK_eq : tgK * MO29478Disproof.outerProdR xK Q = MO29478Disproof.outerProdR xK P := by
    apply φ₁.injective
    rw [map_mul, htg₁, MO29478Disproof.map_outerProdR, MO29478Disproof.map_outerProdR, hx₁]
    exact hmul
  have hR_eq : φ₂ tgK * MO29478Disproof.outerProdR (fun i => φ₂ (xK i)) Q =
      MO29478Disproof.outerProdR (fun i => φ₂ (xK i)) P := by
    have := congrArg φ₂ hK_eq
    simpa only [map_mul, MO29478Disproof.map_outerProdR] using this
  obtain ⟨hx1_pos, hx1_lt, hx2_pos, hx2_lt, htg_neg⟩ := MO29478Disproof.bounds_at_r r hr_mem
  have hy0 : ∀ i : OMA.S_mo_29478.Idx 4, 0 < φ₂ (xK i) := by
    intro i; dsimp only [xK]; rw [hφ₂_mk]
    split_ifs <;> assumption
  have hy1 : ∀ i : OMA.S_mo_29478.Idx 4, φ₂ (xK i) < 1 := by
    intro i; dsimp only [xK]; rw [hφ₂_mk]
    split_ifs <;> assumption
  have hPpos : 0 < MO29478Disproof.outerProdR (fun i => φ₂ (xK i)) P :=
    MO29478Disproof.outerProdR_pos _ hy0 hy1 P
  have hQpos : 0 < MO29478Disproof.outerProdR (fun i => φ₂ (xK i)) Q :=
    MO29478Disproof.outerProdR_pos _ hy0 hy1 Q
  have htg2_neg : φ₂ tgK < 0 := by dsimp only [tgK]; rw [hφ₂_mk]; exact htg_neg
  have hlhs_neg : φ₂ tgK * MO29478Disproof.outerProdR (fun i => φ₂ (xK i)) Q < 0 :=
    mul_neg_of_neg_of_pos htg2_neg hQpos
  linarith
