import OMAStatements.S_mo_225781

/-
Crux (prime removal in the Eisenstein coordinates).
Let E = ℤ[θ] with θ² = θ - 1 and N(a+bθ) = a²+ab+b².
For every natural prime p and every z : E such that p² divides N(z) in ℤ
and p does not divide z in E, there exist λ, z₀ : E with
N(λ) = p and z = λ² z₀.
For a primitive solution, use the step at primes p ≠ 3 dividing the
coordinate sum until the norm has valuation at most one there. The
separate ramified step at 3 uses (1+θ)² = 3θ.
-/

open OMA.S_mo_225781 QuadraticAlgebra

private abbrev E := QuadraticAlgebra ℤ (-1) 1

private theorem en_formula (z : E) : z.norm = z.re ^ 2 + z.re * z.im + z.im ^ 2 := by
  simp [norm_def, pow_two]

private theorem en_nonneg (z : E) : 0 ≤ z.norm := by
  rw [en_formula]
  nlinarith [sq_nonneg (z.re + z.im), sq_nonneg z.re, sq_nonneg z.im]

private theorem en_pos {z : E} (hz : z ≠ 0) : 0 < z.norm := by
  have hn := en_nonneg z
  by_contra! h
  have h0 : z.norm = 0 := le_antisymm h hn
  rw [en_formula] at h0
  have hr : z.re = 0 := by
    by_contra hr
    nlinarith [sq_pos_of_ne_zero hr, sq_nonneg (z.re + z.im), sq_nonneg z.im]
  have hi : z.im = 0 := by
    rw [hr] at h0
    nlinarith
  exact hz (QuadraticAlgebra.ext hr hi)

private theorem en_cast_mul_star (z : E) : (z.norm : E) = z * star z :=
  algebraMap_norm_eq_mul_star z

private def eQuot (z w : E) : E :=
  let v := z * star w
  let N := w.norm
  ⟨(2 * v.re + N) / (2 * N), (2 * v.im + N) / (2 * N)⟩

private theorem round_bound (a n : ℤ) (hn : 0 < n) :
    4 * (a - n * ((2 * a + n) / (2 * n))) ^ 2 ≤ n ^ 2 := by
  have hn' : 0 < 2 * n := by omega
  have h0 := Int.emod_nonneg (2 * a + n) (ne_of_gt hn')
  have h1 := Int.emod_lt_of_pos (2 * a + n) hn'
  have he := Int.emod_add_mul_ediv (2 * a + n) (2 * n)
  let d := (2 * a + n) % (2 * n)
  change 0 ≤ d at h0
  change d < 2 * n at h1
  change d + 2 * n * ((2 * a + n) / (2 * n)) = 2 * a + n at he
  have hr : 2 * (a - n * ((2 * a + n) / (2 * n))) = d - n := by linarith
  have hprod := mul_nonneg h0 (show 0 ≤ 2 * n - d by omega)
  calc
    4 * (a - n * ((2 * a + n) / (2 * n))) ^ 2 =
        (2 * (a - n * ((2 * a + n) / (2 * n)))) ^ 2 := by ring
    _ = (d - n) ^ 2 := by rw [hr]
    _ ≤ n ^ 2 := by nlinarith

private theorem e_remainder_lt (z w : E) (hw : w ≠ 0) :
    (z - w * eQuot z w).norm.natAbs < w.norm.natAbs := by
  let N := w.norm
  let v := z * star w
  let r := z - w * eQuot z w
  have hn : 0 < N := en_pos hw
  have hrel : r * star w = v - (N : E) * eQuot z w := by
    change (z - w * eQuot z w) * star w = _
    rw [sub_mul, mul_right_comm w, ← en_cast_mul_star]
  have hre : (r * star w).re = v.re - N * ((2 * v.re + N) / (2 * N)) := by
    rw [hrel]
    simp [eQuot, v, N]
  have him : (r * star w).im = v.im - N * ((2 * v.im + N) / (2 * N)) := by
    rw [hrel]
    simp [eQuot, v, N]
  have h1 := round_bound v.re N hn
  have h2 := round_bound v.im N hn
  rw [← hre] at h1
  rw [← him] at h2
  have hb : 4 * (r * star w).norm ≤ 3 * N ^ 2 := by
    rw [en_formula]
    nlinarith [sq_nonneg ((r * star w).re - (r * star w).im)]
  rw [map_mul, QuadraticAlgebra.norm_star] at hb
  change 4 * (r.norm * N) ≤ 3 * N ^ 2 at hb
  have hlt : r.norm < N := by
    by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) hn.le, sq_pos_of_pos hn]
  change r.norm.natAbs < N.natAbs
  apply Int.ofNat_lt.mp
  rwa [Int.natAbs_of_nonneg (en_nonneg r), Int.natAbs_of_nonneg hn.le]

private instance : EuclideanDomain E :=
  { QuadraticAlgebra.instCommRing, QuadraticAlgebra.instNontrivial with
    quotient := eQuot
    remainder := fun z w => z - w * eQuot z w
    quotient_zero := by
      intro z
      apply QuadraticAlgebra.ext <;>
        simp [eQuot, QuadraticAlgebra.re_zero, QuadraticAlgebra.im_zero]
    quotient_mul_add_remainder_eq := by
      intro z w
      abel
    r := fun z w => z.norm.natAbs < w.norm.natAbs
    r_wellFounded := (measure (fun z : E => z.norm.natAbs)).wf
    remainder_lt := e_remainder_lt
    mul_left_not_lt := by
      intro a b hb
      rw [map_mul, Int.natAbs_mul]
      exact not_lt_of_ge (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr (ne_of_gt (en_pos hb)))) }

private theorem prime_removal (p : ℕ) (hp : p.Prime) (z : E)
    (hn : (p : ℤ) ^ 2 ∣ z.norm) (hz : ¬ (p : E) ∣ z) :
    ∃ l w : E, l.norm = p ∧ z = l ^ 2 * w := by
  let l := EuclideanDomain.gcd (p : E) z
  have hlz : l ∣ z := EuclideanDomain.gcd_dvd_right _ _
  have hlp : l ∣ (p : E) := EuclideanDomain.gcd_dvd_left _ _
  have hd : (p : E) ∣ z * star z := by
    rw [← en_cast_mul_star]
    obtain ⟨c, hc⟩ := dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0)) hn
    refine ⟨(c : E), ?_⟩
    rw [hc, Int.cast_mul, Int.cast_natCast]
  have hnz : ¬ (p : E) ∣ star z := by
    rintro ⟨v, hv⟩
    exact hz ⟨star v, by simpa [star_mul, mul_comm] using congrArg star hv⟩
  have hlu : ¬ IsUnit l := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hc : IsCoprime (p : E) z := by
      refine ⟨EuclideanDomain.gcdA (p : E) z * v, EuclideanDomain.gcdB (p : E) z * v, ?_⟩
      rw [mul_right_comm, mul_right_comm _ v, ← add_mul]
      convert hv using 2
      rw [mul_comm _ (p : E), mul_comm _ z]
      exact (EuclideanDomain.gcd_eq_gcd_ab _ _).symm
    exact hnz (hc.dvd_of_dvd_mul_left hd)
  have hln : l.norm.natAbs ≠ 1 := by
    intro h
    exact hlu (isUnit_iff_norm_isUnit.mpr (Int.isUnit_iff_natAbs_eq.mpr h))
  obtain ⟨b, hb⟩ := hlp
  have hbu : ¬ IsUnit b := by
    intro hu
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    have hpl : (p : E) ∣ l := ⟨v, by rw [hb, mul_assoc, hv, mul_one]⟩
    exact hz (hpl.trans hlz)
  have hbn : b.norm.natAbs ≠ 1 := by
    intro h
    exact hbu (isUnit_iff_norm_isUnit.mpr (Int.isUnit_iff_natAbs_eq.mpr h))
  have hnorm := congrArg (fun x : E => x.norm.natAbs) hb
  simp only [QuadraticAlgebra.norm_natCast, map_mul, Int.natAbs_mul, Int.natAbs_pow,
    Int.natAbs_natCast] at hnorm
  have hlN : l.norm = (p : ℤ) := by
    have h := (hp.mul_eq_prime_sq_iff hln hbn).mp hnorm.symm
    rw [← Int.natAbs_of_nonneg (en_nonneg l), h.1]
  have hlprim : Prime l := by
    apply irreducible_iff_prime.mp
    refine ⟨hlu, ?_⟩
    intro a b hab
    have h := congrArg (fun z : E => z.norm.natAbs) hab
    simp only [map_mul, Int.natAbs_mul, hlN, Int.natAbs_natCast] at h
    rcases hp.eq_one_or_self_of_dvd _ (Dvd.intro b.norm.natAbs h.symm) with ha | ha
    · exact Or.inl (isUnit_iff_norm_isUnit.mpr (Int.isUnit_iff_natAbs_eq.mpr ha))
    · right
      rw [ha] at h
      have h' : p * 1 = p * b.norm.natAbs := by simpa using h
      exact isUnit_iff_norm_isUnit.mpr
        (Int.isUnit_iff_natAbs_eq.mpr (Nat.eq_of_mul_eq_mul_left hp.pos h').symm)
  obtain ⟨v, hv⟩ := hlz
  have hNN : (p : ℤ) ∣ v.norm := by
    rw [hv, map_mul, hlN, pow_two] at hn
    obtain ⟨c, hc⟩ := hn
    have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
    refine ⟨c, mul_left_cancel₀ hp0 ?_⟩
    simpa only [mul_assoc] using hc
  have hPv : (p : E) ∣ v * star v := by
    rcases hNN with ⟨c, hc⟩
    refine ⟨(c : E), ?_⟩
    rw [← en_cast_mul_star, hc, Int.cast_mul, Int.cast_natCast]
  have hpE : (p : E) = l * star l := by
    rw [← en_cast_mul_star, hlN, Int.cast_natCast]
  rcases hlprim.dvd_mul.mp (dvd_trans ⟨star l, hpE⟩ hPv) with h | h
  · obtain ⟨w, hw⟩ := h
    exact ⟨l, w, hlN, by rw [hv, hw, pow_two, mul_assoc]⟩
  · obtain ⟨w, hw⟩ := h
    have h' : v = star l * star w := by
      simpa [star_mul, mul_comm] using congrArg star hw
    exact (hz ⟨star w, by rw [hv, h', hpE, mul_assoc]⟩).elim

private abbrev Triple := Fin 3 → ℤ

private def coordSum (X : Triple) : ℤ := X 0 + X 1 + X 2

private def enc (X : Triple) : E := ⟨X 0 - X 2, X 2 - X 1⟩

private def recMat (X : Triple) : Matrix (Fin 3) (Fin 3) ℤ :=
  recipe (X 0) (X 0 + X 1 - X 2) (X 1)

private def recEval (X : Triple) (l : E) : Triple :=
  (recMat X).mulVec (parameters l.re l.im)

private theorem recEval_zero (X : Triple) (l : E) :
    recEval X l 0 =
      X 0 * l.re ^ 2 + (X 0 + X 1 - X 2) * (l.re * l.im) + X 1 * l.im ^ 2 := by
  rw [recEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  rfl

private theorem recEval_one (X : Triple) (l : E) :
    recEval X l 1 =
      X 1 * l.re ^ 2 + (-X 0 + X 1 + X 2) * (l.re * l.im) + X 2 * l.im ^ 2 := by
  rw [recEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change X 1 * l.re ^ 2 + (-(X 0 + X 1 - X 2) + 2 * X 1) * (l.re * l.im) +
    (X 0 - (X 0 + X 1 - X 2) + X 1) * l.im ^ 2 = _
  ring

private theorem recEval_two (X : Triple) (l : E) :
    recEval X l 2 =
      X 2 * l.re ^ 2 + (X 0 - X 1 + X 2) * (l.re * l.im) + X 0 * l.im ^ 2 := by
  rw [recEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  change (X 0 - (X 0 + X 1 - X 2) + X 1) * l.re ^ 2 +
    (2 * X 0 - (X 0 + X 1 - X 2)) * (l.re * l.im) + X 0 * l.im ^ 2 = _
  ring

private theorem recEval_sum (X : Triple) (l : E) :
    coordSum (recEval X l) = coordSum X * l.norm := by
  simp only [coordSum, recEval_zero, recEval_one, recEval_two, en_formula]
  ring

private theorem recEval_enc (X : Triple) (l : E) :
    enc (recEval X l) = l ^ 2 * enc X := by
  apply QuadraticAlgebra.ext <;>
    simp [enc, recEval_zero, recEval_one, recEval_two, pow_two] <;> ring

private theorem enc_inj {X Y : Triple} (hs : coordSum X = coordSum Y) (he : enc X = enc Y) : X = Y := by
  have hr := congrArg QuadraticAlgebra.re he
  have hi := congrArg QuadraticAlgebra.im he
  simp only [coordSum] at hs
  change X 0 - X 2 = Y 0 - Y 2 at hr
  change X 2 - X 1 = Y 2 - Y 1 at hi
  funext i
  fin_cases i
  · change X 0 = Y 0
    omega
  · change X 1 = Y 1
    omega
  · change X 2 = Y 2
    omega

private theorem form_enc (A B : ℤ) (X : Triple) :
    (B + 2 * A) * (enc X).norm - (B - A) * coordSum X ^ 2 = 3 * form A B X := by
  simp [form, enc, coordSum, en_formula]
  ring

private theorem sum_sq (A B : ℤ) (X : Triple) :
    (B + 2 * A) * (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2) - B * coordSum X ^ 2 =
      2 * form A B X := by
  simp [form, coordSum]
  ring

private theorem coord_dvd {p : ℤ} {X : Triple}
    (h : p ∣ X 0) (h' : p ∣ X 1) (h'' : p ∣ X 2) (hp : IsPrimitive X) : IsUnit p := by
  have h₁ : p.natAbs ∣ (X 0).natAbs := Int.natAbs_dvd_natAbs.mpr h
  have h₂ : p.natAbs ∣ (X 1).natAbs := Int.natAbs_dvd_natAbs.mpr h'
  have h₃ : p.natAbs ∣ (X 2).natAbs := Int.natAbs_dvd_natAbs.mpr h''
  have hd := Nat.dvd_gcd (Nat.dvd_gcd h₁ h₂) h₃
  change _ ∣ Nat.gcd (Int.gcd (X 0) (X 1)) (X 2).natAbs at hd
  rw [show _ = 1 from hp, Nat.dvd_one] at hd
  exact Int.isUnit_iff_natAbs_eq.mpr hd

private theorem primitive_iff_prime (X : Triple) :
    IsPrimitive X ↔ ∀ p : ℕ, p.Prime → ¬ ∀ i, (p : ℤ) ∣ X i := by
  constructor
  · intro h p hp hd
    have hu := coord_dvd (hd 0) (hd 1) (hd 2) h
    exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp hu)
  · intro h
    by_contra hn
    have hn' : Nat.gcd (Int.gcd (X 0) (X 1)) (X 2).natAbs ≠ 1 := hn
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hn'
    have hd₁ := hpd.trans (Nat.gcd_dvd_left _ _)
    have hd₂ := hpd.trans (Nat.gcd_dvd_right _ _)
    exact h p hp (by
      intro i
      fin_cases i
      · exact Int.natAbs_dvd_natAbs.mp (hd₁.trans (Nat.gcd_dvd_left _ _))
      · exact Int.natAbs_dvd_natAbs.mp (hd₁.trans (Nat.gcd_dvd_right _ _))
      · exact Int.natAbs_dvd_natAbs.mp hd₂)

private theorem recEval_primitive {X : Triple} {l : E} (h : IsPrimitive (recEval X l)) :
    IsPrimitive X ∧ Int.gcd l.re l.im = 1 := by
  rw [primitive_iff_prime] at h
  constructor
  · rw [primitive_iff_prime]
    intro p hp hX
    obtain ⟨x, hx⟩ := hX 0
    obtain ⟨y, hy⟩ := hX 1
    obtain ⟨z, hz⟩ := hX 2
    exact h p hp (by
      intro i
      fin_cases i
      · change (p : ℤ) ∣ recEval X l 0
        rw [recEval_zero, hx, hy, hz]
        exact ⟨x * l.re ^ 2 + (x + y - z) * (l.re * l.im) + y * l.im ^ 2, by ring⟩
      · change (p : ℤ) ∣ recEval X l 1
        rw [recEval_one, hx, hy, hz]
        exact ⟨y * l.re ^ 2 + (-x + y + z) * (l.re * l.im) + z * l.im ^ 2, by ring⟩
      · change (p : ℤ) ∣ recEval X l 2
        rw [recEval_two, hx, hy, hz]
        exact ⟨z * l.re ^ 2 + (x - y + z) * (l.re * l.im) + x * l.im ^ 2, by ring⟩)
  · by_contra hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hg
    have hu : (p : ℤ) ∣ l.re :=
      Int.natAbs_dvd_natAbs.mp (hd.trans (Nat.gcd_dvd_left _ _))
    have hv : (p : ℤ) ∣ l.im :=
      Int.natAbs_dvd_natAbs.mp (hd.trans (Nat.gcd_dvd_right _ _))
    exact h p hp (by
      intro i
      simp only [recEval, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      change (p : ℤ) ∣ _ * l.re ^ 2 + _ * (l.re * l.im) + _ * l.im ^ 2
      apply dvd_add (dvd_add _ _) _
      · exact dvd_mul_of_dvd_right (dvd_pow hu (by decide : 2 ≠ 0)) _
      · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hu _) _
      · exact dvd_mul_of_dvd_right (dvd_pow hv (by decide : 2 ≠ 0)) _)

private def eres (z : E) : ZMod 3 := (z.re : ZMod 3) - (z.im : ZMod 3)

private theorem three_zero : (3 : ZMod 3) = 0 := by decide

private theorem eres_mul (x y : E) : eres (x * y) = eres x * eres y := by
  simp only [eres, re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_one]
  linear_combination three_zero * (-(x.im : ZMod 3) * y.im)

private theorem eres_norm (z : E) : (z.norm : ZMod 3) = eres z ^ 2 := by
  simp only [eres, en_formula, Int.cast_add, Int.cast_mul, Int.cast_pow]
  linear_combination three_zero * ((z.re : ZMod 3) * z.im)

private theorem eres_enc (X : Triple) : eres (enc X) = (coordSum X : ZMod 3) := by
  simp only [eres, enc, coordSum, Int.cast_add, Int.cast_sub]
  linear_combination three_zero * (-(X 2 : ℤ) : ZMod 3)

private theorem three_dvd_norm (z : E) : (3 : ℤ) ∣ z.norm ↔ (3 : ℤ) ∣ z.re - z.im := by
  change ((3 : ℕ) : ℤ) ∣ z.norm ↔ ((3 : ℕ) : ℤ) ∣ z.re - z.im
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3, eres_norm, sq_eq_zero_iff,
    ← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3, Int.cast_sub]
  rfl

private theorem three_dvd_sum_iff (X : Triple) :
    (3 : ℤ) ∣ (enc X).norm ↔ (3 : ℤ) ∣ coordSum X := by
  change ((3 : ℕ) : ℤ) ∣ (enc X).norm ↔ ((3 : ℕ) : ℤ) ∣ coordSum X
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd _ 3, eres_norm, sq_eq_zero_iff, eres_enc,
    ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem nine_dvd_norm {z : E} (h : (9 : ℤ) ∣ z.norm) :
    (3 : ℤ) ∣ z.re ∧ (3 : ℤ) ∣ z.im := by
  obtain ⟨k, hk⟩ := (three_dvd_norm z).mp ((show (3 : ℤ) ∣ 9 by decide).trans h)
  have he : z.norm = 3 * z.im ^ 2 + 9 * (k * z.im + k ^ 2) := by
    rw [en_formula, show z.re = z.im + 3 * k by omega]
    ring
  obtain ⟨c, hc⟩ := h
  have hs : (3 : ℤ) ∣ z.im ^ 2 := by
    refine ⟨c - (k * z.im + k ^ 2), ?_⟩
    rw [he] at hc
    linarith
  have h3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)
  have hb : (3 : ℤ) ∣ z.im := h3.dvd_of_dvd_pow hs
  exact ⟨by rw [show z.re = z.im + 3 * k by omega]; exact dvd_add hb (dvd_mul_right _ _), hb⟩

private theorem norm_scaled (a b : ℤ) (z : E)
    (ha : z.re = 3 * a) (hb : z.im = 3 * b) :
    z.norm = 9 * (a ^ 2 + a * b + b ^ 2) := by
  rw [en_formula, ha, hb]
  ring

private theorem primitive_three {X : Triple} (hp : IsPrimitive X)
    (ht : (9 : ℤ) ∣ coordSum X) (hn : (27 : ℤ) ∣ (enc X).norm) : False := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := nine_dvd_norm ((show (9 : ℤ) ∣ 27 by decide).trans hn)
  obtain ⟨k, hk⟩ := hn
  have hnorm := norm_scaled a b (enc X) ha hb
  have h3 : (3 : ℤ) ∣ (QuadraticAlgebra.mk a b : E).norm := by
    refine ⟨k, ?_⟩
    rw [en_formula]
    change a ^ 2 + a * b + b ^ 2 = 3 * k
    linarith
  obtain ⟨c, hc⟩ := (three_dvd_norm _).mp h3
  change a - b = 3 * c at hc
  change X 0 - X 2 = 3 * a at ha
  change X 2 - X 1 = 3 * b at hb
  obtain ⟨s, hs⟩ := ht
  change X 0 + X 1 + X 2 = 9 * s at hs
  have hu := coord_dvd (p := 3) (X := X) ⟨s - c + a, by omega⟩
    ⟨s - c - b, by omega⟩ ⟨s - c, by omega⟩ hp
  exact (by decide : (3 : ℤ).natAbs ≠ 1) (Int.isUnit_iff_natAbs_eq.mp hu)

private def encDecode (t : ℤ) (z : E) : Triple :=
  let k := (t - z.re + z.im) / 3
  ![k + z.re, k - z.im, k]

private theorem encDecode_enc (t : ℤ) (z : E) : enc (encDecode t z) = z := by
  apply QuadraticAlgebra.ext
  · change (t - z.re + z.im) / 3 + z.re - (t - z.re + z.im) / 3 = z.re
    omega
  · change (t - z.re + z.im) / 3 - ((t - z.re + z.im) / 3 - z.im) = z.im
    omega

private theorem encDecode_sum (t : ℤ) (z : E) (h : (t : ZMod 3) = eres z) :
    coordSum (encDecode t z) = t := by
  have hd : (3 : ℤ) ∣ t - z.re + z.im := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    rw [h, eres]
    ring
  obtain ⟨v,hv⟩ := hd
  change (t - z.re + z.im) / 3 + z.re + ((t - z.re + z.im) / 3 - z.im) +
    (t - z.re + z.im) / 3 = t
  omega

private theorem decode_step {A B : ℤ} {X : Triple} {s : ℤ} {w l : E}
    (hf : form A B X = 0) (hp : IsPrimitive X)
    (ht : coordSum X = s * l.norm) (he : enc X = l ^ 2 * w)
    (hl : l.norm ≠ 0) (hr : (s : ZMod 3) = eres w) :
    ∃ Y : Triple, coordSum Y = s ∧ form A B Y = 0 ∧ IsPrimitive Y ∧ X = recEval Y l := by
  let Y := encDecode s w
  have hYt : coordSum Y = s := encDecode_sum s w hr
  have hYe : enc Y = w := encDecode_enc s w
  have hX : X = recEval Y l := by
    apply enc_inj <;> simp [recEval_sum, recEval_enc, hYt, hYe, ht, he]
  have hform := form_enc A B X
  rw [hf, mul_zero, sub_eq_zero, ht, he, map_mul, map_pow] at hform
  have hYf := form_enc A B Y
  rw [hYt, hYe] at hYf
  have hfactor : l.norm ^ 2 * ((B + 2 * A) * w.norm - (B - A) * s ^ 2) = 0 := by
    linear_combination hform
  exact ⟨Y, hYt, by
    rw [(mul_eq_zero.mp hfactor).resolve_left (pow_ne_zero _ hl)] at hYf
    omega, recEval_primitive (hX ▸ hp) |>.1, hX⟩

private def pval (p : ℕ) (x : ℤ) : ℕ := x.natAbs.factorization p

private theorem pval_mul (p : ℕ) {a b : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    pval p (a * b) = pval p a + pval p b := by
  have ha' : a.natAbs ≠ 0 := by simpa using ha
  have hb' : b.natAbs ≠ 0 := by simpa using hb
  simp [pval, Int.natAbs_mul, Nat.factorization_mul ha' hb']

private theorem pval_dvd {p : ℕ} (hp : p.Prime) (j : ℕ) {x : ℤ} (hx : x ≠ 0) :
    (p : ℤ) ^ j ∣ x ↔ j ≤ pval p x := by
  rw [← Int.natAbs_dvd_natAbs, Int.natAbs_pow, Int.natAbs_natCast]
  exact hp.pow_dvd_iff_le_factorization (by simpa)

private theorem sum_ne_zero (A B : ℤ) (hA : 0 < A) (hB : A < B) {X : Triple}
    (hf : form A B X = 0) (hp : IsPrimitive X) : coordSum X ≠ 0 := by
  intro ht
  have h := sum_sq A B X
  rw [hf, ht] at h
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero] at h
  have hpos : 0 < B + 2 * A := by omega
  have hsq := (mul_eq_zero.mp h).resolve_left (ne_of_gt hpos)
  have h0 : X 0 = 0 := by nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]
  have h1 : X 1 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 2)]
  have h2 : X 2 = 0 := by nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  exact (primitive_iff_prime X).mp hp 2 (by decide) (by
    intro i
    fin_cases i
    · change (2 : ℤ) ∣ X 0
      simp [h0]
    · change (2 : ℤ) ∣ X 1
      simp [h1]
    · change (2 : ℤ) ∣ X 2
      simp [h2])

private theorem norm_ne_zero {A B : ℤ} (hB : A < B) {X : Triple}
    (hf : form A B X = 0) (ht : coordSum X ≠ 0) : (enc X).norm ≠ 0 := by
  intro hn
  have h := form_enc A B X
  rw [hf, hn] at h
  simp only [mul_zero, zero_sub, neg_eq_zero] at h
  exact (mul_ne_zero (show B - A ≠ 0 by omega) (pow_ne_zero _ ht)) h

private theorem pval_form (p : ℕ) {A B : ℤ} (hA : 0 < A) (hB : A < B)
    {X : Triple} (hf : form A B X = 0) (ht : coordSum X ≠ 0) :
    pval p (B + 2 * A) + pval p (enc X).norm = pval p (B - A) + 2 * pval p (coordSum X) := by
  have h := form_enc A B X
  rw [hf, mul_zero, sub_eq_zero, pow_two] at h
  have he := congrArg (pval p) h
  rw [pval_mul _ (by omega) (norm_ne_zero hB hf ht), pval_mul _ (by omega) (mul_ne_zero ht ht),
    pval_mul _ ht ht] at he
  omega

private theorem prime_not_dvd_three {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    ¬ (p : ℤ) ∣ 3 := by
  intro h
  have h' : p ∣ 3 := by exact_mod_cast h
  exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h')

private theorem primitive_enc {X : Triple} (hX : IsPrimitive X) {p : ℕ}
    (hp : p.Prime) (hp3 : p ≠ 3) (ht : (p : ℤ) ∣ coordSum X) :
    ¬ (p : E) ∣ enc X := by
  rintro ⟨z, hz⟩
  have ha : X 0 - X 2 = (p : ℤ) * z.re := by
    simpa [enc] using congrArg QuadraticAlgebra.re hz
  have hb : X 2 - X 1 = (p : ℤ) * z.im := by
    simpa [enc] using congrArg QuadraticAlgebra.im hz
  obtain ⟨s, hs⟩ := ht
  have hpd : (p : ℤ) ∣ 3 * X 2 := by
    refine ⟨s - z.re + z.im, ?_⟩
    rw [mul_add, mul_sub, ← ha, ← hb, ← hs, coordSum]
    ring
  have hc : (p : ℤ) ∣ X 2 :=
    ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp hpd).resolve_left (prime_not_dvd_three hp hp3)
  have h₀ : (p : ℤ) ∣ X 0 := by
    have h := dvd_add (show (p : ℤ) ∣ X 0 - X 2 from ⟨_,ha⟩) hc
    simpa using h
  have h₁ : (p : ℤ) ∣ X 1 := by
    have h := dvd_sub hc (show (p : ℤ) ∣ X 2 - X 1 from ⟨_,hb⟩)
    simpa using h
  exact hp.ne_one (by simpa using Int.isUnit_iff_natAbs_eq.mp (coord_dvd h₀ h₁ hc hX))

private def StepResult (A B : ℤ) (X : Triple) : Prop :=
  ∃ Y : Triple, ∃ l : E, form A B Y = 0 ∧ IsPrimitive Y ∧
    0 < coordSum Y ∧ coordSum Y < coordSum X ∧ X = recEval Y l

private theorem proper_decode_step {A B : ℤ} {X : Triple} {s : ℤ} {w l : E}
    (hf : form A B X = 0) (hp : IsPrimitive X) (htpos : 0 < coordSum X)
    (ht : coordSum X = s * l.norm) (he : enc X = l ^ 2 * w)
    (hl : 1 < l.norm) (hr : (s : ZMod 3) = eres w) : StepResult A B X := by
  have hn : 0 < l.norm := by omega
  obtain ⟨Y, hYt, hYf, hYp, hYX⟩ := decode_step hf hp ht he (ne_of_gt hn) hr
  have hs : 0 < s := by
    by_contra! h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h hn.le)) (ht ▸ htpos)
  refine ⟨Y, l, hYf, hYp, hYt.symm ▸ hs, ?_, hYX⟩
  rw [hYt, ht]
  simpa using mul_lt_mul_of_pos_left hl hs

private theorem split_step {A B : ℤ} {X : Triple} {p : ℕ}
    (hf : form A B X = 0) (hX : IsPrimitive X) (htpos : 0 < coordSum X)
    (hp : p.Prime) (hp3 : p ≠ 3) (ht : (p : ℤ) ∣ coordSum X)
    (hn : (p : ℤ) ^ 2 ∣ (enc X).norm) : StepResult A B X := by
  obtain ⟨l, w, hl, hw⟩ := prime_removal p hp (enc X) hn (primitive_enc hX hp hp3 ht)
  obtain ⟨s, hs⟩ := ht
  have hs' : coordSum X = s * l.norm := by rw [hl, mul_comm, hs]
  have hp₀ : (p : ZMod 3) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff p 3).mp h
    have he := (Nat.prime_dvd_prime_iff_eq (show Nat.Prime 3 by decide) hp).mp hd
    exact hp3 he.symm
  have h1 : 1 < l.norm := by rw [hl]; exact_mod_cast hp.one_lt
  refine proper_decode_step hf hX htpos hs' hw h1 ?_
  have he := congrArg eres hw
  rw [eres_enc, pow_two, eres_mul, eres_mul, ← pow_two, ← eres_norm, hl, hs,
    Int.cast_mul, Int.cast_natCast] at he
  exact mul_left_cancel₀ hp₀ he

private theorem ramified_step {A B : ℤ} {X : Triple}
    (hA : 0 < A) (hB : A < B) (hf : form A B X = 0)
    (hp : IsPrimitive X) (htpos : 0 < coordSum X)
    (heq : pval 3 (B + 2 * A) = pval 3 (B - A))
    (ht : (3 : ℤ) ∣ coordSum X) : StepResult A B X := by
  have h3 : Nat.Prime 3 := by decide
  have ht0 := ne_of_gt htpos
  have hn0 := norm_ne_zero hB hf ht0
  have hv := pval_form 3 hA hB hf ht0
  have hvn : pval 3 (enc X).norm = 2 * pval 3 (coordSum X) := by omega
  have htval : 1 ≤ pval 3 (coordSum X) := (pval_dvd h3 1 ht0).mp (by simpa using ht)
  have hn9 : (9 : ℤ) ∣ (enc X).norm := (pval_dvd h3 2 hn0).mpr (by omega)
  have ht9 : ¬ (9 : ℤ) ∣ coordSum X := by
    intro hd
    have hx : 2 ≤ pval 3 (coordSum X) := (pval_dvd h3 2 ht0).mp hd
    exact primitive_three hp hd ((pval_dvd h3 3 hn0).mpr (by omega))
  have htval' : pval 3 (coordSum X) = 1 := by
    by_contra h
    exact ht9 ((pval_dvd h3 2 ht0).mpr (by omega))
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := nine_dvd_norm hn9
  obtain ⟨s,hs⟩ := ht
  let l : E := ⟨1,1⟩
  let w : E := ⟨a+b,-a⟩
  have hl : l.norm = 3 := by norm_num [en_formula, l]
  have he : enc X = l ^ 2 * w := by
    apply QuadraticAlgebra.ext
    · have h' : (l ^ 2 * w).re = 3 * a := by simp [l, w, pow_two]
      exact ha.trans h'.symm
    · have h' : (l ^ 2 * w).im = 3 * b := by
        simp [l, w, pow_two]
        ring
      exact hb.trans h'.symm
  have ha' : X 0 - X 2 = 3 * a := ha
  have hb' : X 2 - X 1 = 3 * b := hb
  have hs' : X 0 + X 1 + X 2 = 3 * s := hs
  have hsn : ¬ (3 : ℤ) ∣ s := by
    rintro ⟨c,hc⟩
    exact ht9 ⟨c, by omega⟩
  have hab : ¬ (3 : ℤ) ∣ a - b := by
    intro hd
    obtain ⟨c,hc⟩ := (three_dvd_norm (⟨a,b⟩ : E)).mpr hd
    rw [en_formula] at hc
    change a ^ 2 + a * b + b ^ 2 = 3 * c at hc
    have hn : (27 : ℤ) ∣ (enc X).norm := ⟨c, by rw [norm_scaled a b _ ha hb, hc]; ring⟩
    have hnv : 3 ≤ pval 3 (enc X).norm := (pval_dvd h3 3 hn0).mp hn
    omega
  have hsn' : ¬ (3 : ℤ) ∣ s - (a - b) := by
    rintro ⟨c,hc⟩
    have hu := coord_dvd (X := X) (p := 3) ⟨c+a, by omega⟩ ⟨c-b, by omega⟩
      ⟨c, by omega⟩ hp
    exact (by decide : (3 : ℤ).natAbs ≠ 1) (Int.isUnit_iff_natAbs_eq.mp hu)
  have hsZ : (s : ZMod 3) ≠ 0 := fun h => hsn ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
  have habZ : ((a-b : ℤ) : ZMod 3) ≠ 0 := fun h =>
    hab ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp h)
  have hsabZ : (s : ZMod 3) ≠ ((a-b : ℤ) : ZMod 3) := by
    intro h
    exact hsn' ((ZMod.intCast_eq_intCast_iff_dvd_sub (a-b) s 3).mp h.symm)
  have hzmod : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 → x ≠ y → x = -y := by decide
  have hr : (s : ZMod 3) = eres w := by
    rw [hzmod _ _ hsZ habZ hsabZ]
    simp only [eres, w, Int.cast_sub, Int.cast_add, Int.cast_neg]
    linear_combination three_zero * (-(a : ZMod 3))
  exact proper_decode_step hf hp htpos (by rw [hl, hs, mul_comm]) he (by rw [hl]; decide) hr

private def Terminal (A B : ℤ) (X : Triple) : Prop :=
  (∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ coordSum X → ¬ (p : ℤ) ^ 2 ∣ (enc X).norm) ∧
  (pval 3 (B + 2 * A) = pval 3 (B - A) → ¬ (3 : ℤ) ∣ coordSum X)

private theorem terminal_step {A B : ℤ} (hA : 0 < A) (hB : A < B) {X : Triple}
    (hf : form A B X = 0) (hp : IsPrimitive X) (ht : 0 < coordSum X)
    (h : ¬ Terminal A B X) : StepResult A B X := by
  classical
  by_cases hs : ∀ p : ℕ, p.Prime → p ≠ 3 → (p : ℤ) ∣ coordSum X →
      ¬ (p : ℤ) ^ 2 ∣ (enc X).norm
  · have h' : ¬ (pval 3 (B + 2 * A) = pval 3 (B - A) → ¬ (3 : ℤ) ∣ coordSum X) :=
      fun hr => h ⟨hs,hr⟩
    push Not at h'
    exact ramified_step hA hB hf hp ht h'.1 h'.2
  · push Not at hs
    obtain ⟨p,hp',hp3,ht',hn⟩ := hs
    exact split_step hf hp ht hp' hp3 ht' hn

private theorem val_split_zero {A B : ℤ} (hA : 0 < A) (hB : A < B)
    (hg : Int.gcd A B = 1) {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) :
    pval p (B - A) = 0 ∨ pval p (B + 2 * A) = 0 := by
  by_contra! h
  have hm : (p : ℤ) ∣ B - A := by
    simpa using (pval_dvd hp 1 (show B - A ≠ 0 by omega)).mpr (by omega)
  have hd : (p : ℤ) ∣ B + 2 * A := by
    simpa using (pval_dvd hp 1 (show B + 2 * A ≠ 0 by omega)).mpr (by omega)
  have ha : (p : ℤ) ∣ A := by
    have h₁ : (p : ℤ) ∣ 3 * A := by
      rw [show 3 * A = (B + 2 * A) - (B - A) by ring]
      exact dvd_sub hd hm
    exact ((Nat.prime_iff_prime_int.mp hp).dvd_mul.mp h₁).resolve_left (prime_not_dvd_three hp hp3)
  have hb : (p : ℤ) ∣ B := by simpa using dvd_add hm ha
  have hp1 : p ∣ 1 := by
    rw [← hg]
    exact Nat.dvd_gcd (by simpa using Int.natAbs_dvd_natAbs.mpr ha)
      (by simpa using Int.natAbs_dvd_natAbs.mpr hb)
  exact hp.ne_one (Nat.dvd_one.mp hp1)

private theorem terminal_val_split {A B : ℤ} {X : Triple} {p : ℕ}
    (hf : form A B X = 0) (hB : A < B) (hX : Terminal A B X)
    (ht : coordSum X ≠ 0) (hp : p.Prime) (hp3 : p ≠ 3) :
    pval p (coordSum X) = 0 ∨ pval p (enc X).norm ≤ 1 := by
  by_contra! h
  have hd : (p : ℤ) ∣ coordSum X := by
    simpa using (pval_dvd hp 1 ht).mpr (by omega)
  have he := (pval_dvd hp 2 (norm_ne_zero hB hf ht)).mpr (by omega)
  exact hX.1 p hp hp3 hd he

private theorem val_three {A B : ℤ} {X : Triple} (hB : A < B) (hf : form A B X = 0)
    (hX : IsPrimitive X) (ht : coordSum X ≠ 0) :
    (pval 3 (coordSum X) = 0 ↔ pval 3 (enc X).norm = 0) ∧
    (2 ≤ pval 3 (coordSum X) → pval 3 (enc X).norm ≤ 2) := by
  have h3 : Nat.Prime 3 := by decide
  have hn := norm_ne_zero hB hf ht
  have h₁ : (3 : ℤ) ∣ coordSum X ↔ 1 ≤ pval 3 (coordSum X) := by
    simpa using pval_dvd h3 1 ht
  have h₂ : (3 : ℤ) ∣ (enc X).norm ↔ 1 ≤ pval 3 (enc X).norm := by
    simpa using pval_dvd h3 1 hn
  have he := three_dvd_sum_iff X
  rw [h₁,h₂] at he
  refine ⟨by omega, ?_⟩
  intro h
  by_contra! hn'
  exact primitive_three hX ((pval_dvd h3 2 ht).mpr h) ((pval_dvd h3 3 hn).mpr hn')

private theorem terminal_sum {A B : ℤ} (hA : 0 < A) (hB : A < B) (hg : Int.gcd A B = 1)
    {X Y : Triple}
    (hX : form A B X = 0) (hY : form A B Y = 0)
    (hpX : IsPrimitive X) (hpY : IsPrimitive Y)
    (htX : 0 < coordSum X) (htY : 0 < coordSum Y)
    (hTX : Terminal A B X) (hTY : Terminal A B Y) : coordSum X = coordSum Y := by
  have hX0 := ne_of_gt htX
  have hY0 := ne_of_gt htY
  have hXN : (coordSum X).natAbs ≠ 0 := by simpa using hX0
  have hYN : (coordSum Y).natAbs ≠ 0 := by simpa using hY0
  have hab := Nat.eq_of_factorization_eq hXN hYN (fun p => by
    change pval p (coordSum X) = pval p (coordSum Y)
    have hEqX := pval_form p hA hB hX hX0
    have hEqY := pval_form p hA hB hY hY0
    by_cases hp : p.Prime
    · by_cases h3 : p = 3
      · subst p
        have ⟨hx₁,hx₂⟩ := val_three hB hX hpX hX0
        have ⟨hy₁,hy₂⟩ := val_three hB hY hpY hY0
        by_cases heq : pval 3 (B + 2 * A) = pval 3 (B - A)
        · have hlX : ¬ 1 ≤ pval 3 (coordSum X) := by
            simpa using fun (h : 1 ≤ pval 3 (coordSum X)) =>
              hTX.2 heq (by simpa using (pval_dvd hp 1 hX0).mpr h)
          have hlY : ¬ 1 ≤ pval 3 (coordSum Y) := by
            simpa using fun (h : 1 ≤ pval 3 (coordSum Y)) =>
              hTY.2 heq (by simpa using (pval_dvd hp 1 hY0).mpr h)
          omega
        · omega
      · have hx := terminal_val_split hX hB hTX hX0 hp h3
        have hy := terminal_val_split hY hB hTY hY0 hp h3
        have hz := val_split_zero hA hB hg hp h3
        omega
    · simp [pval, Nat.factorization_eq_zero_of_not_prime _ hp])
  have he := congrArg (fun n : ℕ => (n : ℤ)) hab
  simpa [Int.natAbs_of_nonneg htX.le, Int.natAbs_of_nonneg htY.le] using he

private theorem recEval_comp (X : Triple) (l m : E) :
    recEval (recEval X l) m = recEval X (m * l) := by
  apply enc_inj
  · simp only [recEval_sum, map_mul]
    ring
  · simp only [recEval_enc, mul_pow]
    ring

private theorem recEval_unit (X : Triple) : recEval X 1 = X := by
  apply enc_inj
  · simp [recEval_sum]
  · simp [recEval_enc]

private theorem descend (A B : ℤ) (hA : 0 < A) (hB : A < B) (X : Triple) :
    form A B X = 0 → IsPrimitive X → 0 < coordSum X →
    ∃ Y : Triple, ∃ l : E, form A B Y = 0 ∧ IsPrimitive Y ∧
      0 < coordSum Y ∧ Terminal A B Y ∧ X = recEval Y l := by
  classical
  induction X using (measure (fun X : Triple => (coordSum X).natAbs)).wf.induction with
  | h X ih =>
    intro hf hp ht
    by_cases hT : Terminal A B X
    · exact ⟨X, 1, hf, hp, ht, hT, (recEval_unit X).symm⟩
    · obtain ⟨Y, l, hYf, hYp, hYt, hlt, hY⟩ := terminal_step hA hB hf hp ht hT
      have hm : (measure (fun X : Triple => (coordSum X).natAbs)).rel Y X := by
        change (coordSum Y).natAbs < (coordSum X).natAbs
        apply Int.ofNat_lt.mp
        rwa [Int.natAbs_of_nonneg hYt.le, Int.natAbs_of_nonneg ht.le]
      obtain ⟨Z, m, hZf, hZp, hZt, hZT, hZ⟩ := ih Y hm hYf hYp hYt
      exact ⟨Z, l * m, hZf, hZp, hZt, hZT, by rw [hY, hZ, recEval_comp]⟩

private def eshift (l : E) : E := ⟨-l.im, l.re+l.im⟩

private def rotPerm : Equiv.Perm (Fin 3) :=
  (Equiv.swap 0 1).trans (Equiv.swap 1 2)

private theorem recEval_shift (X : Triple) (l : E) (i : Fin 3) :
    recEval X l i = recEval X (eshift l) (rotPerm i) := by
  fin_cases i
  · change recEval X l 0 = recEval X (eshift l) 2
    simp only [recEval_zero, recEval_two, eshift]
    ring
  · change recEval X l 1 = recEval X (eshift l) 0
    simp only [recEval_one, recEval_zero, eshift]
    ring
  · change recEval X l 2 = recEval X (eshift l) 1
    simp only [recEval_one, recEval_two, eshift]
    ring

private theorem recEval_neg (X : Triple) (l : E) : recEval X (-l) = recEval X l := by
  apply enc_inj
  · simp [recEval_sum]
  · simp [recEval_enc]

private def SameSign (l : E) : Prop :=
  (0 ≤ l.re ∧ 0 ≤ l.im) ∨ (l.re ≤ 0 ∧ l.im ≤ 0)

private theorem orient_signed (X : Triple) (l : E) (h : SameSign l) :
    ∃ q : E, 0 ≤ q.re ∧ 0 ≤ q.im ∧ recEval X l = recEval X q := by
  rcases h with h | h
  · exact ⟨l,h.1,h.2,rfl⟩
  · exact ⟨-l, by simpa using h.1, by simpa using h.2, (recEval_neg X l).symm⟩

private theorem orient (X : Triple) (l : E) :
    ∃ q : E, 0 ≤ q.re ∧ 0 ≤ q.im ∧ ∃ σ : Equiv.Perm (Fin 3),
      ∀ i, recEval X l i = recEval X q (σ i) := by
  have h : SameSign l ∨ SameSign (eshift l) ∨ SameSign (eshift (eshift l)) := by
    simp only [SameSign, eshift]
    omega
  rcases h with h | h | h
  · obtain ⟨q,hq₁,hq₂,he⟩ := orient_signed X l h
    exact ⟨q,hq₁,hq₂,Equiv.refl _,congrFun he⟩
  · obtain ⟨q,hq₁,hq₂,he⟩ := orient_signed X (eshift l) h
    exact ⟨q,hq₁,hq₂,rotPerm,fun i => (recEval_shift X l i).trans (congrFun he _)⟩
  · obtain ⟨q,hq₁,hq₂,he⟩ := orient_signed X (eshift (eshift l)) h
    refine ⟨q,hq₁,hq₂,rotPerm.trans rotPerm,fun i => ?_⟩
    exact (recEval_shift X l i).trans ((recEval_shift X (eshift l) _).trans (congrFun he _))

private theorem positive_sum {A B : ℤ} (hA : 0 < A) (hB : A < B) {X : Triple}
    (hf : form A B X = 0) (hp : IsPrimitive X) :
    ∃ Y : Triple, form A B Y = 0 ∧ IsPrimitive Y ∧ 0 < coordSum Y ∧
      ∃ e : ℤ, (e = 1 ∨ e = -1) ∧ ∀ i, X i = e * Y i := by
  by_cases ht : 0 < coordSum X
  · exact ⟨X,hf,hp,ht,1,Or.inl rfl,fun i => (one_mul (X i)).symm⟩
  · let Y : Triple := fun i => -X i
    have h0 := sum_ne_zero A B hA hB hf hp
    have hYt : 0 < coordSum Y := by
      have he : coordSum Y = -coordSum X := by simp [coordSum,Y]; ring
      omega
    have hYf : form A B Y = 0 := by
      simp [Y,form] at hf ⊢
      linear_combination hf
    have hYp : IsPrimitive Y := by simpa [Y,IsPrimitive,Int.gcd] using hp
    exact ⟨Y,hYf,hYp,hYt,-1,Or.inr rfl,fun i => by simp [Y]⟩

private def hessPair (A B x y z u v w : ℤ) : ℤ :=
  (x * (2 * A) + y * (-B) + z * (-B)) * u +
  (x * (-B) + y * (2 * A) + z * (-B)) * v +
  (x * (-B) + y * (-B) + z * (2 * A)) * w

private theorem recMat_hessian (A B : ℤ) (X : Triple) (hf : form A B X = 0) :
    (recMat X).transpose * formHessian A B * recMat X =
      ((B - A) * coordSum X ^ 2) • modelHessian := by
  let a := X 0
  let b := X 0 + X 1 - X 2
  let c := X 1
  let d := a - b + c
  apply Matrix.ext
  intro i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j
  · change hessPair A B a c d a c d = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf
  · change hessPair A B a c d b (-b + 2 * c) (2 * a - b) = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf
  · change hessPair A B a c d c d a = ((B - A) * coordSum X ^ 2) * (-1)
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (-1) * hf
  · change hessPair A B b (-b + 2 * c) (2 * a - b) a c d = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf
  · change hessPair A B b (-b + 2 * c) (2 * a - b) b (-b + 2 * c) (2 * a - b) = ((B - A) * coordSum X ^ 2) * 2
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (8) * hf
  · change hessPair A B b (-b + 2 * c) (2 * a - b) c d a = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf
  · change hessPair A B c d a a c d = ((B - A) * coordSum X ^ 2) * (-1)
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (-1) * hf
  · change hessPair A B c d a b (-b + 2 * c) (2 * a - b) = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf
  · change hessPair A B c d a c d a = ((B - A) * coordSum X ^ 2) * 0
    dsimp [hessPair, coordSum, a, b, c, d]
    dsimp [form] at hf
    linear_combination (2) * hf

private theorem bounded_coords {A B L : ℤ} (hA : 0 < A) (hB : A < B)
    (hL : 0 < L) {X : Triple} (hf : form A B X = 0) (ht : coordSum X = L) (i : Fin 3) :
    X i ∈ Finset.Icc (-L) L := by
  have h := sum_sq A B X
  rw [hf, ht, mul_zero, sub_eq_zero] at h
  have hd : 0 < B + 2 * A := by omega
  have hb : X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 ≤ L ^ 2 := by
    by_contra! hh
    nlinarith [mul_pos hd (sub_pos.mpr hh), mul_nonneg hA.le (sq_nonneg L)]
  have hs : X i ^ 2 ≤ L ^ 2 := by
    fin_cases i
    · change X 0 ^ 2 ≤ L ^ 2
      nlinarith [sq_nonneg (X 1), sq_nonneg (X 2)]
    · change X 1 ^ 2 ≤ L ^ 2
      nlinarith [sq_nonneg (X 0), sq_nonneg (X 2)]
    · change X 2 ^ 2 ≤ L ^ 2
      nlinarith [sq_nonneg (X 0), sq_nonneg (X 1)]
  have ha := sq_le_sq.mp hs
  rw [abs_of_pos hL] at ha
  exact Finset.mem_Icc.mpr (abs_le.mp ha)

theorem OMA.solution : type_of% @OMA.S_mo_225781.main := by
  classical
  intro A B hA hB hg _ _
  by_cases hex : ∃ X : Triple, form A B X = 0 ∧ IsPrimitive X
  · obtain ⟨X₀,hX₀,hp₀⟩ := hex
    obtain ⟨X₁,hX₁,hp₁,ht₁,-⟩ := positive_sum hA hB hX₀ hp₀
    obtain ⟨Y₀,_,hY₀,hq₀,ht₀,hT₀,-⟩ := descend A B hA hB X₁ hX₁ hp₁ ht₁
    let L := coordSum Y₀
    let I := Finset.Icc (-L) L
    let Bounded : Finset Triple := (Finset.univ : Finset (Fin 3 → ↥I)).image fun X i => (X i).val
    let Bases := Bounded.filter fun X => coordSum X = L ∧ form A B X = 0
    let recipes := Bases.image recMat
    let n := (B - A) * L ^ 2
    have hn : n ≠ 0 := mul_ne_zero (by omega) (pow_ne_zero _ (ne_of_gt ht₀))
    refine ⟨n, hn, recipes, ?_, ?_⟩
    · intro R hR
      obtain ⟨Y,hY,rfl⟩ := Finset.mem_image.mp hR
      obtain ⟨_,hYt,hYf⟩ := Finset.mem_filter.mp hY
      refine ⟨⟨Y 0,Y 0 + Y 1 - Y 2,Y 1,rfl⟩, ?_⟩
      simpa [n, hYt] using recMat_hessian A B Y hYf
    · intro X hX hp _ _
      obtain ⟨X',hX',hp',ht',e,he,hsgn⟩ := positive_sum hA hB hX hp
      obtain ⟨Y,l,hYf,hYp,hYt,hYT,hYX⟩ := descend A B hA hB X' hX' hp' ht'
      have hYL : coordSum Y = L := terminal_sum hA hB hg hYf hY₀ hYp hq₀ hYt ht₀ hYT hT₀
      have hYmem : Y ∈ Bounded := by
        let Z : Fin 3 → ↥I := fun i => ⟨Y i, bounded_coords hA hB ht₀ hYf hYL i⟩
        exact Finset.mem_image.mpr ⟨Z,Finset.mem_univ _,rfl⟩
      have hR : recMat Y ∈ recipes :=
        Finset.mem_image.mpr ⟨Y,Finset.mem_filter.mpr ⟨hYmem,hYL,hYf⟩,rfl⟩
      obtain ⟨q,hqu,hqv,σ,hσ⟩ := orient Y l
      have hrepr : ∀ i, X' i = recEval Y q (σ i) := fun i => (congrFun hYX i).trans (hσ i)
      have hpq : IsPrimitive (recEval Y q) := by
        apply (primitive_iff_prime _).mpr
        intro p hp hpd
        exact (primitive_iff_prime _).mp hp' p hp (fun i => by rw [hrepr i]; exact hpd _)
      exact ⟨recMat Y,hR,q.re,q.im,hqu,hqv,(recEval_primitive hpq).2,σ,e,he,
        fun i => (hsgn i).trans (congrArg (e * ·) (hrepr i))⟩
  · refine ⟨1, by decide, ∅, by simp, ?_⟩
    intro X hX hp _ _
    exact (hex ⟨X,hX,hp⟩).elim
