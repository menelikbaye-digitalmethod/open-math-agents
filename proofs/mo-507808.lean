import OMAStatements.S_mo_507808

namespace MO507808Disproof

open Polynomial

private lemma char2_add_self {R : Type*} [Ring R] [CharP R 2] (x : R) : x + x = 0 := by
  have h2 : (2 : R) = 0 := by exact_mod_cast CharP.cast_eq_zero R 2
  rw [← two_mul, h2, zero_mul]

private lemma alg_char2_add_self {K A : Type*} [CommRing K] [CharP K 2] [Ring A] [Algebra K A]
    (x : A) : x + x = 0 := by
  have h2K : (2 : K) = 0 := by exact_mod_cast CharP.cast_eq_zero K 2
  have h2 : (2 : A) = 0 := by
    rw [← map_ofNat (algebraMap K A) 2, h2K, map_zero]
  rw [← two_mul, h2, zero_mul]

private lemma char2_add_sq {K A : Type*} [CommRing K] [CharP K 2] [CommRing A] [Algebra K A]
    (x y : A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h2 := alg_char2_add_self (K := K) (x * y)
  calc (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
    _ = x ^ 2 + 0 + y ^ 2 := by rw [h2]
    _ = x ^ 2 + y ^ 2 := by rw [add_zero]

private lemma char2_sub_eq_add {R : Type*} [Ring R] [CharP R 2] (x y : R) : x - y = x + y := by
  have h : -y = y := neg_eq_of_add_eq_zero_right (char2_add_self y)
  rw [sub_eq_add_neg, h]

private lemma poly_sq_coeff_even {R : Type*} [CommRing R] [CharP R 2] (p : Polynomial R) (k : ℕ) :
    (p ^ 2).coeff (2 * k) = (p.coeff k) ^ 2 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq (K := R), Polynomial.coeff_add, Polynomial.coeff_add, hp, hq,
      char2_add_sq (K := R)]
  | monomial n a =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    by_cases h : n = k
    · subst h; simp [mul_comm]
    · have h2 : n * 2 ≠ 2 * k := by omega
      simp [h, h2]

private lemma poly_sq_coeff_odd {R : Type*} [CommRing R] [CharP R 2] (p : Polynomial R) (k : ℕ) :
    (p ^ 2).coeff (2 * k + 1) = 0 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [char2_add_sq (K := R), Polynomial.coeff_add, hp, hq, add_zero]
  | monomial n a =>
    rw [Polynomial.monomial_pow, Polynomial.coeff_monomial]
    have h2 : n * 2 ≠ 2 * k + 1 := by omega
    simp [h2]

private lemma ps_sq_coeff_even {R : Type*} [CommRing R] [CharP R 2] (p : PowerSeries R) (k : ℕ) :
    PowerSeries.coeff (2 * k) (p ^ 2) = (PowerSeries.coeff k p) ^ 2 := by
  let q : Polynomial R := ∑ i ∈ Finset.range (k + 1), Polynomial.monomial i (PowerSeries.coeff i p)
  let r : PowerSeries R := PowerSeries.mk (fun j => PowerSeries.coeff (j + (k + 1)) p)
  have hq_coeff : ∀ n, q.coeff n = if n < k + 1 then PowerSeries.coeff n p else 0 := by
    intro n
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finset.sum_ite_eq',
      Finset.mem_range]
  have hp_eq : p = (q : PowerSeries R) + PowerSeries.X ^ (k + 1) * r := by
    ext n
    rw [map_add, Polynomial.coeff_coe, hq_coeff n, PowerSeries.coeff_X_pow_mul']
    by_cases hn : n < k + 1
    · have hnot : ¬ k + 1 ≤ n := by omega
      simp [hn, hnot]
    · have hle : k + 1 ≤ n := by omega
      simp [hn, hle, r, Nat.sub_add_cancel hle]
  have hp2 : p ^ 2 = ((q ^ 2 : Polynomial R) : PowerSeries R) +
      PowerSeries.X ^ (2 * k + 2) * r ^ 2 := by
    rw [hp_eq, char2_add_sq (K := R), Polynomial.coe_pow, mul_pow, ← pow_mul]
    have hmul : (k + 1) * 2 = 2 * k + 2 := by omega
    rw [hmul]
  rw [hp2, map_add, Polynomial.coeff_coe, poly_sq_coeff_even, hq_coeff k,
    if_pos (Nat.lt_succ_self k), PowerSeries.coeff_X_pow_mul']
  have hlt : ¬ 2 * k + 2 ≤ 2 * k := by omega
  simp [hlt]

abbrev P0 : Type := Polynomial (ZMod 2)
abbrev P1 : Type := Polynomial P0
abbrev F2 : Type := FractionRing P1

private noncomputable instance : CharP F2 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective P1 F2) 2

private noncomputable def aP1 : P1 := Polynomial.C (Polynomial.X : P0)
private noncomputable def a2 : F2 := algebraMap P1 F2 aP1
private noncomputable def b2 : F2 := algebraMap P1 F2 (Polynomial.X : P1)

private lemma poly_quad2_zero_P0 (p q : P0)
    (h : p ^ 2 + Polynomial.X * q ^ 2 = 0) : p = 0 ∧ q = 0 := by
  constructor
  · apply Polynomial.ext; intro k
    have hk := congrArg (fun r : P0 => r.coeff (2 * k)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, poly_sq_coeff_even] at hk
    have hxq : (Polynomial.X * q ^ 2).coeff (2 * k) = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, Polynomial.coeff_X_mul]
        exact poly_sq_coeff_odd q m
    rw [hxq, add_zero] at hk
    exact sq_eq_zero_iff.mp hk
  · apply Polynomial.ext; intro k
    have hk := congrArg (fun r : P0 => r.coeff (2 * k + 1)) h
    simp only [Polynomial.coeff_add, Polynomial.coeff_zero, poly_sq_coeff_odd, zero_add,
      Polynomial.coeff_X_mul, poly_sq_coeff_even] at hk
    exact sq_eq_zero_iff.mp hk

private lemma poly_quad4_zero_P1 (p q r s : P1)
    (h : p ^ 2 + aP1 * q ^ 2 + Polynomial.X * (r ^ 2 + aP1 * s ^ 2) = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have hpq : ∀ k, p.coeff k = 0 ∧ q.coeff k = 0 := by
    intro k
    have hk := congrArg (fun t : P1 => t.coeff (2 * k)) h
    simp only [aP1, Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
      poly_sq_coeff_even] at hk
    have hx0 : (Polynomial.X * (r ^ 2 + Polynomial.C (Polynomial.X : P0) * s ^ 2)).coeff (2 * k) = 0 := by
      cases k with
      | zero => simp
      | succ m =>
        have : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
        rw [this, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
          poly_sq_coeff_odd, poly_sq_coeff_odd, mul_zero, add_zero]
    rw [hx0, add_zero] at hk
    exact poly_quad2_zero_P0 (p.coeff k) (q.coeff k) hk
  have hrs : ∀ k, r.coeff k = 0 ∧ s.coeff k = 0 := by
    intro k
    have hk := congrArg (fun t : P1 => t.coeff (2 * k + 1)) h
    simp only [aP1, Polynomial.coeff_add, Polynomial.coeff_zero, Polynomial.coeff_C_mul,
      poly_sq_coeff_odd, mul_zero, add_zero, zero_add, Polynomial.coeff_X_mul,
      poly_sq_coeff_even] at hk
    exact poly_quad2_zero_P0 (r.coeff k) (s.coeff k) hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply Polynomial.ext; intro k; simpa using (hpq k).1
  · apply Polynomial.ext; intro k; simpa using (hpq k).2
  · apply Polynomial.ext; intro k; simpa using (hrs k).1
  · apply Polynomial.ext; intro k; simpa using (hrs k).2

private lemma quad4_eq_zero_F2 (u v w z : F2)
    (h : u ^ 2 + a2 * v ^ 2 + b2 * w ^ 2 + a2 * b2 * z ^ 2 = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 ∧ z = 0 := by
  obtain ⟨⟨nu, du⟩, hu⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P1) u
  obtain ⟨⟨nv, dv⟩, hv⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P1) v
  obtain ⟨⟨nw, dw⟩, hw⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P1) w
  obtain ⟨⟨nz, dz⟩, hz⟩ := IsLocalization.mk'_surjective (nonZeroDivisors P1) z
  have hdu : algebraMap P1 F2 (du : P1) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors du.2
  have hdv : algebraMap P1 F2 (dv : P1) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors dv.2
  have hdw : algebraMap P1 F2 (dw : P1) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors dw.2
  have hdz : algebraMap P1 F2 (dz : P1) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors dz.2
  have hu' : algebraMap P1 F2 (du : P1) * u = algebraMap P1 F2 nu := by
    rw [← hu]; exact IsLocalization.mk'_spec' F2 nu du
  have hv' : algebraMap P1 F2 (dv : P1) * v = algebraMap P1 F2 nv := by
    rw [← hv]; exact IsLocalization.mk'_spec' F2 nv dv
  have hw' : algebraMap P1 F2 (dw : P1) * w = algebraMap P1 F2 nw := by
    rw [← hw]; exact IsLocalization.mk'_spec' F2 nw dw
  have hz' : algebraMap P1 F2 (dz : P1) * z = algebraMap P1 F2 nz := by
    rw [← hz]; exact IsLocalization.mk'_spec' F2 nz dz
  set P : P1 := nu * (dv : P1) * (dw : P1) * (dz : P1)
  set Q : P1 := nv * (du : P1) * (dw : P1) * (dz : P1)
  set W : P1 := nw * (du : P1) * (dv : P1) * (dz : P1)
  set Z : P1 := nz * (du : P1) * (dv : P1) * (dw : P1)
  set D : F2 := algebraMap P1 F2 (du : P1) * algebraMap P1 F2 (dv : P1) *
                algebraMap P1 F2 (dw : P1) * algebraMap P1 F2 (dz : P1)
  have heq : algebraMap P1 F2
      (P ^ 2 + aP1 * Q ^ 2 + Polynomial.X * (W ^ 2 + aP1 * Z ^ 2)) = 0 := by
    have hmul : D ^ 2 * (u ^ 2 + a2 * v ^ 2 + b2 * w ^ 2 + a2 * b2 * z ^ 2) = 0 := by
      rw [h, mul_zero]
    have hP : algebraMap P1 F2 P = u * D := by
      simp only [P, D, map_mul]; rw [← hu']; ring
    have hQ : algebraMap P1 F2 Q = v * D := by
      simp only [Q, D, map_mul]; rw [← hv']; ring
    have hW : algebraMap P1 F2 W = w * D := by
      simp only [W, D, map_mul]; rw [← hw']; ring
    have hZ : algebraMap P1 F2 Z = z * D := by
      simp only [Z, D, map_mul]; rw [← hz']; ring
    simp only [map_add, map_mul, map_pow]
    rw [hP, hQ, hW, hZ]
    have ha : algebraMap P1 F2 aP1 = a2 := rfl
    have hb : algebraMap P1 F2 (Polynomial.X : P1) = b2 := rfl
    rw [ha, hb]
    calc (u * D) ^ 2 + a2 * (v * D) ^ 2 + b2 * ((w * D) ^ 2 + a2 * (z * D) ^ 2)
        = D ^ 2 * (u ^ 2 + a2 * v ^ 2 + b2 * w ^ 2 + a2 * b2 * z ^ 2) := by ring
      _ = 0 := hmul
  have hpoly : P ^ 2 + aP1 * Q ^ 2 + Polynomial.X * (W ^ 2 + aP1 * Z ^ 2) = 0 :=
    IsFractionRing.injective P1 F2 (by rw [heq, map_zero])
  obtain ⟨hP0, hQ0, hW0, hZ0⟩ := poly_quad4_zero_P1 P Q W Z hpoly
  have hdu0 : (du : P1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp du.2
  have hdv0 : (dv : P1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp dv.2
  have hdw0 : (dw : P1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp dw.2
  have hdz0 : (dz : P1) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp dz.2
  have hnu : nu = 0 := by
    have : nu * ((dv : P1) * (dw : P1) * (dz : P1)) = 0 := by
      calc nu * ((dv : P1) * (dw : P1) * (dz : P1)) = P := by simp only [P]; ring
        _ = 0 := hP0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hdv0 hdw0) hdz0)
  have hnv : nv = 0 := by
    have : nv * ((du : P1) * (dw : P1) * (dz : P1)) = 0 := by
      calc nv * ((du : P1) * (dw : P1) * (dz : P1)) = Q := by simp only [Q]; ring
        _ = 0 := hQ0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hdu0 hdw0) hdz0)
  have hnw : nw = 0 := by
    have : nw * ((du : P1) * (dv : P1) * (dz : P1)) = 0 := by
      calc nw * ((du : P1) * (dv : P1) * (dz : P1)) = W := by simp only [W]; ring
        _ = 0 := hW0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hdu0 hdv0) hdz0)
  have hnz : nz = 0 := by
    have : nz * ((du : P1) * (dv : P1) * (dw : P1)) = 0 := by
      calc nz * ((du : P1) * (dv : P1) * (dw : P1)) = Z := by simp only [Z]; ring
        _ = 0 := hZ0
    exact (mul_eq_zero.mp this).resolve_right (mul_ne_zero (mul_ne_zero hdu0 hdv0) hdw0)
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp (by rw [hu', hnu, map_zero])).resolve_left hdu
  · exact (mul_eq_zero.mp (by rw [hv', hnv, map_zero])).resolve_left hdv
  · exact (mul_eq_zero.mp (by rw [hw', hnw, map_zero])).resolve_left hdw
  · exact (mul_eq_zero.mp (by rw [hz', hnz, map_zero])).resolve_left hdz

abbrev R0 : Type := PowerSeries F2

private noncomputable instance : CharP R0 2 :=
  charP_of_injective_ringHom (PowerSeries.C_injective (R := F2)) 2

private lemma quad4_eq_zero_R0 (p q r s : R0)
    (h : p ^ 2 + PowerSeries.C a2 * q ^ 2 + PowerSeries.C b2 * r ^ 2 +
      PowerSeries.C (a2 * b2) * s ^ 2 = 0) :
    p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := by
  have hall : ∀ k, PowerSeries.coeff k p = 0 ∧ PowerSeries.coeff k q = 0 ∧
      PowerSeries.coeff k r = 0 ∧ PowerSeries.coeff k s = 0 := by
    intro k
    have hk := congrArg (PowerSeries.coeff (2 * k)) h
    simp only [map_add, map_zero, PowerSeries.coeff_C_mul, ps_sq_coeff_even] at hk
    exact quad4_eq_zero_F2 _ _ _ _ hk
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext k; simp [(hall k).1]
  · ext k; simp [(hall k).2.1]
  · ext k; simp [(hall k).2.2.1]
  · ext k; simp [(hall k).2.2.2]

private noncomputable def delta : R0 :=
  PowerSeries.C a2 * (PowerSeries.X : R0) ^ 2 + PowerSeries.C b2

structure MyR : Type where
  fst : R0
  snd : R0

namespace MyR

private lemma ext {x y : MyR} (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  cases x; cases y; congr

private noncomputable instance : Zero MyR := ⟨⟨0, 0⟩⟩
private noncomputable instance : One MyR := ⟨⟨1, 0⟩⟩
private noncomputable instance : Add MyR := ⟨fun x y => ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
private noncomputable instance : Neg MyR := ⟨fun x => ⟨-x.fst, -x.snd⟩⟩
private noncomputable instance : Sub MyR := ⟨fun x y => ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
private noncomputable instance : Mul MyR :=
  ⟨fun x y => ⟨x.fst * y.fst + delta * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩

@[simp] private lemma zero_fst : (0 : MyR).fst = 0 := rfl
@[simp] private lemma zero_snd : (0 : MyR).snd = 0 := rfl
@[simp] private lemma one_fst : (1 : MyR).fst = 1 := rfl
@[simp] private lemma one_snd : (1 : MyR).snd = 0 := rfl
@[simp] private lemma add_fst (x y : MyR) : (x + y).fst = x.fst + y.fst := rfl
@[simp] private lemma add_snd (x y : MyR) : (x + y).snd = x.snd + y.snd := rfl
@[simp] private lemma neg_fst (x : MyR) : (-x).fst = -x.fst := rfl
@[simp] private lemma neg_snd (x : MyR) : (-x).snd = -x.snd := rfl
@[simp] private lemma sub_fst (x y : MyR) : (x - y).fst = x.fst - y.fst := rfl
@[simp] private lemma sub_snd (x y : MyR) : (x - y).snd = x.snd - y.snd := rfl
@[simp] private lemma mul_fst (x y : MyR) :
    (x * y).fst = x.fst * y.fst + delta * x.snd * y.snd := rfl
@[simp] private lemma mul_snd (x y : MyR) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private noncomputable instance : CommRing MyR where
  add_assoc a b c := by apply MyR.ext <;> exact add_assoc _ _ _
  zero_add a := by apply MyR.ext <;> exact zero_add _
  add_zero a := by apply MyR.ext <;> exact add_zero _
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by apply MyR.ext <;> exact neg_add_cancel _
  add_comm a b := by apply MyR.ext <;> exact add_comm _ _
  left_distrib a b c := by apply MyR.ext <;> simp <;> ring
  right_distrib a b c := by apply MyR.ext <;> simp <;> ring
  zero_mul a := by apply MyR.ext <;> simp
  mul_zero a := by apply MyR.ext <;> simp
  mul_assoc a b c := by apply MyR.ext <;> simp <;> ring
  one_mul a := by apply MyR.ext <;> simp
  mul_one a := by apply MyR.ext <;> simp
  mul_comm a b := by apply MyR.ext <;> simp <;> ring
  sub_eq_add_neg a b := by apply MyR.ext <;> exact sub_eq_add_neg _ _

private noncomputable def ofR0 : R0 →+* MyR where
  toFun u := ⟨u, 0⟩
  map_one' := rfl
  map_mul' u v := by apply MyR.ext <;> simp
  map_zero' := rfl
  map_add' u v := by apply MyR.ext <;> simp

private lemma ofR0_injective : Function.Injective ofR0 := by
  intro u v h
  exact congrArg MyR.fst h

private noncomputable instance : CharP MyR 2 :=
  charP_of_injective_ringHom ofR0_injective 2

private lemma sq_eq (z : MyR) :
    z ^ 2 = ⟨z.fst ^ 2 + delta * z.snd ^ 2, 0⟩ := by
  rw [sq]
  apply MyR.ext
  · change z.fst * z.fst + delta * z.snd * z.snd = z.fst ^ 2 + delta * z.snd ^ 2
    rw [sq, sq, mul_assoc]
  · change z.fst * z.snd + z.snd * z.fst = 0
    rw [mul_comm z.snd z.fst]
    exact char2_add_self (z.fst * z.snd)

private lemma norm_eq_zero_iff (z : MyR) :
    z.fst ^ 2 + delta * z.snd ^ 2 = 0 ↔ z = 0 := by
  constructor
  · intro h
    have h' : z.fst ^ 2 + PowerSeries.C a2 * (PowerSeries.X * z.snd) ^ 2 +
        PowerSeries.C b2 * z.snd ^ 2 + PowerSeries.C (a2 * b2) * (0 : R0) ^ 2 = 0 := by
      have hring : z.fst ^ 2 + PowerSeries.C a2 * (PowerSeries.X * z.snd) ^ 2 +
          PowerSeries.C b2 * z.snd ^ 2 + PowerSeries.C (a2 * b2) * (0 : R0) ^ 2 =
          z.fst ^ 2 + delta * z.snd ^ 2 := by
        simp only [delta]; ring
      rw [hring, h]
    obtain ⟨h1, _, h3, _⟩ := quad4_eq_zero_R0 _ _ _ _ h'
    apply MyR.ext <;> simp [h1, h3]
  · rintro rfl; simp

private noncomputable instance : Nontrivial MyR :=
  ⟨⟨1, 0, fun h => one_ne_zero (congrArg MyR.fst h)⟩⟩

private noncomputable instance : NoZeroDivisors MyR where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    have hsq : (x * y) ^ 2 = 0 := by rw [hxy, zero_pow two_ne_zero]
    rw [mul_pow, sq_eq, sq_eq] at hsq
    have hfst := congrArg MyR.fst hsq
    simp only [mul_fst, mul_zero, add_zero, zero_fst] at hfst
    rcases mul_eq_zero.mp hfst with hx | hy
    · exact Or.inl ((norm_eq_zero_iff x).mp hx)
    · exact Or.inr ((norm_eq_zero_iff y).mp hy)

private noncomputable instance : IsDomain MyR :=
  NoZeroDivisors.to_isDomain MyR

private noncomputable def yElem : MyR := ofR0 PowerSeries.X
private noncomputable def xElem : MyR := ⟨0, 1⟩

private lemma yElem_pow (n : ℕ) : yElem ^ n = ofR0 (PowerSeries.X ^ n) := by
  rw [yElem, ← map_pow]

private lemma isUnit_of_const_ne_zero (z : MyR)
    (h : PowerSeries.constantCoeff z.fst ≠ 0 ∨ PowerSeries.constantCoeff z.snd ≠ 0) :
    IsUnit z := by
  set w : R0 := z.fst ^ 2 + delta * z.snd ^ 2
  have hw_const : PowerSeries.constantCoeff w ≠ 0 := by
    intro h0
    have hconst : (PowerSeries.constantCoeff z.fst) ^ 2 +
        b2 * (PowerSeries.constantCoeff z.snd) ^ 2 = 0 := by
      have : PowerSeries.constantCoeff w =
          (PowerSeries.constantCoeff z.fst) ^ 2 +
          b2 * (PowerSeries.constantCoeff z.snd) ^ 2 := by
        simp only [w, delta, map_add, map_mul, map_pow, PowerSeries.constantCoeff_C,
          PowerSeries.constantCoeff_X, zero_pow two_ne_zero, mul_zero, zero_add]
      rw [← this, h0]
    have h4 : (PowerSeries.constantCoeff z.fst) ^ 2 + a2 * 0 ^ 2 +
        b2 * (PowerSeries.constantCoeff z.snd) ^ 2 + a2 * b2 * 0 ^ 2 = 0 := by
      have hring : (PowerSeries.constantCoeff z.fst) ^ 2 + a2 * 0 ^ 2 +
          b2 * (PowerSeries.constantCoeff z.snd) ^ 2 + a2 * b2 * 0 ^ 2 =
          (PowerSeries.constantCoeff z.fst) ^ 2 + b2 * (PowerSeries.constantCoeff z.snd) ^ 2 := by
        ring
      rw [hring, hconst]
    obtain ⟨h1, _, h3, _⟩ := quad4_eq_zero_F2 _ _ _ _ h4
    rcases h with h | h <;> exact h (by assumption)
  have hw_unit : IsUnit w := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr hw_const)
  obtain ⟨u, hu⟩ := hw_unit
  refine isUnit_iff_exists_inv.mpr ⟨ofR0 (u⁻¹ : R0ˣ) * z, ?_⟩
  calc z * (ofR0 (u⁻¹ : R0ˣ) * z) = ofR0 (u⁻¹ : R0ˣ) * z ^ 2 := by ring
    _ = ofR0 (u⁻¹ : R0ˣ) * ofR0 w := by rw [sq_eq]; rfl
    _ = ofR0 ((u⁻¹ : R0ˣ) * u) := by rw [← map_mul, hu]
    _ = ofR0 1 := by simp
    _ = 1 := map_one ofR0

private lemma factor_power_series (p : R0) (m : ℕ)
    (h : ∀ k < m, PowerSeries.coeff k p = 0) :
    p = PowerSeries.X ^ m * PowerSeries.mk (fun k => PowerSeries.coeff (k + m) p) := by
  ext n
  by_cases hn : n < m
  · rw [h n hn]
    rw [PowerSeries.coeff_X_pow_mul']
    simp [hn]
  · push Not at hn
    rw [PowerSeries.coeff_X_pow_mul']
    simp [hn, Nat.sub_add_cancel hn]

private lemma eq_yPow_mul_unit (z : MyR) (hz : z ≠ 0) :
    ∃ (n : ℕ) (u : MyR), IsUnit u ∧ z = yElem ^ n * u := by
  have hex : ∃ n : ℕ, PowerSeries.coeff n z.fst ≠ 0 ∨ PowerSeries.coeff n z.snd ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hz
    apply MyR.ext
    · ext n; simp [(hall n).1]
    · ext n; simp [(hall n).2]
  classical
  let m := Nat.find hex
  have hm : PowerSeries.coeff m z.fst ≠ 0 ∨ PowerSeries.coeff m z.snd ≠ 0 :=
    Nat.find_spec hex
  have hlt : ∀ k < m, PowerSeries.coeff k z.fst = 0 ∧ PowerSeries.coeff k z.snd = 0 := by
    intro k hk
    have hnot := Nat.find_min hex hk
    push Not at hnot
    exact hnot
  let u1 : R0 := PowerSeries.mk (fun k => PowerSeries.coeff (k + m) z.fst)
  let u2 : R0 := PowerSeries.mk (fun k => PowerSeries.coeff (k + m) z.snd)
  let u : MyR := ⟨u1, u2⟩
  have hu : IsUnit u := by
    apply isUnit_of_const_ne_zero
    simp only [u, u1, u2, PowerSeries.constantCoeff_mk, zero_add]
    exact hm
  refine ⟨m, u, hu, ?_⟩
  have hf1 := factor_power_series z.fst m (fun k hk => (hlt k hk).1)
  have hf2 := factor_power_series z.snd m (fun k hk => (hlt k hk).2)
  rw [yElem_pow]
  apply MyR.ext
  · change z.fst = PowerSeries.X ^ m * u1 + delta * 0 * u2
    rw [mul_zero, zero_mul, add_zero]
    exact hf1
  · change z.snd = PowerSeries.X ^ m * u2 + 0 * u1
    rw [zero_mul, add_zero]
    exact hf2

private noncomputable instance : IsPrincipalIdealRing MyR := by
  classical
  refine ⟨fun I => ?_⟩
  by_cases hI : I = ⊥
  · refine ⟨0, ?_⟩
    simp [hI]
  · have hex : ∃ n : ℕ, yElem ^ n ∈ I := by
      have hne : ∃ z ∈ I, z ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext z
        simp only [Ideal.mem_bot]
        exact ⟨fun hz => h z hz, fun hz => hz.symm ▸ I.zero_mem⟩
      obtain ⟨z, hzI, hz0⟩ := hne
      obtain ⟨n, u, hu, rfl⟩ := eq_yPow_mul_unit z hz0
      obtain ⟨u', hu'⟩ := hu
      refine ⟨n, ?_⟩
      have : yElem ^ n * (u' : MyR) * (u'⁻¹ : MyRˣ) ∈ I := I.mul_mem_right _ (by rwa [hu'])
      rwa [mul_assoc, Units.mul_inv, mul_one] at this
    let m := Nat.find hex
    have hm : yElem ^ m ∈ I := Nat.find_spec hex
    refine ⟨yElem ^ m, le_antisymm ?_ (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hm))⟩
    intro z hzI
    by_cases hz0 : z = 0
    · rw [hz0]; exact Ideal.zero_mem _
    · obtain ⟨n, u, hu, rfl⟩ := eq_yPow_mul_unit z hz0
      obtain ⟨u', hu'⟩ := hu
      have hyn : yElem ^ n ∈ I := by
        have : yElem ^ n * (u' : MyR) * (u'⁻¹ : MyRˣ) ∈ I := I.mul_mem_right _ (by rwa [hu'])
        rwa [mul_assoc, Units.mul_inv, mul_one] at this
      have hmn : m ≤ n := Nat.find_min' hex hyn
      rw [Ideal.mem_span_singleton]
      refine ⟨yElem ^ (n - m) * u, ?_⟩
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]

private noncomputable instance : UniqueFactorizationMonoid MyR :=
  inferInstance

private noncomputable def embF2 : F2 →+* MyR := ofR0.comp PowerSeries.C

private lemma embF2_injective : Function.Injective embF2 :=
  ofR0_injective.comp (PowerSeries.C_injective (R := F2))

private noncomputable def Ssub : Subring MyR := embF2.range

private lemma Ssub_isField : IsField Ssub where
  exists_pair_ne := ⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩
  mul_comm := mul_comm
  mul_inv_cancel := by
    rintro ⟨x, c, rfl⟩ hne
    have hc : c ≠ 0 := fun h0 => hne (Subtype.ext (by simp [h0]))
    refine ⟨⟨embF2 c⁻¹, ⟨c⁻¹, rfl⟩⟩, Subtype.ext ?_⟩
    show embF2 c * embF2 c⁻¹ = 1
    rw [← map_mul, mul_inv_cancel₀ hc, map_one]

private lemma Ssub_isMaximalSubfield : OMA.S_mo_507808.IsMaximalSubfield Ssub := by
  refine ⟨Ssub_isField, fun T hT hST => le_antisymm ?_ hST⟩
  intro t htT
  let c : F2 := PowerSeries.constantCoeff t.fst
  let d : F2 := PowerSeries.constantCoeff t.snd
  have hcT : embF2 c ∈ T := hST ⟨c, rfl⟩
  let t' : MyR := t - embF2 c
  have ht'T : t' ∈ T := T.sub_mem htT hcT
  have hbdT : embF2 (b2 * d ^ 2) ∈ T := hST ⟨b2 * d ^ 2, rfl⟩
  let z : MyR := t' ^ 2 - embF2 (b2 * d ^ 2)
  have hzT : z ∈ T := T.sub_mem (T.pow_mem ht'T 2) hbdT
  have hz_fst_const : PowerSeries.constantCoeff z.fst = 0 := by
    have ht'fst : PowerSeries.constantCoeff t'.fst = 0 := by
      simp [t', embF2, ofR0, c]
    have ht'snd : PowerSeries.constantCoeff t'.snd = d := by
      simp [t', embF2, ofR0, d]
    have hz_eq : z.fst = t'.fst ^ 2 + delta * t'.snd ^ 2 - PowerSeries.C (b2 * d ^ 2) := by
      change (t' ^ 2).fst - (embF2 (b2 * d ^ 2)).fst = _
      rw [sq_eq]; rfl
    rw [hz_eq, map_sub, map_add, map_mul, map_pow, map_pow, PowerSeries.constantCoeff_C, delta,
      map_add, map_mul, map_pow, PowerSeries.constantCoeff_C, PowerSeries.constantCoeff_C,
      PowerSeries.constantCoeff_X, ht'fst, ht'snd]
    ring
  have hz_snd_const : PowerSeries.constantCoeff z.snd = 0 := by
    simp [z, sq_eq, embF2, ofR0]
  have hz0 : z = 0 := by
    by_contra hne
    have hneT : (⟨z, hzT⟩ : T) ≠ 0 := fun h => hne (congrArg Subtype.val h)
    obtain ⟨w, hw⟩ := hT.mul_inv_cancel hneT
    have hw' : z * (w : MyR) = 1 := congrArg Subtype.val hw
    have hconst := congrArg (fun r : MyR => PowerSeries.constantCoeff r.fst) hw'
    simp only [mul_fst, one_fst, map_add, map_mul, hz_fst_const, hz_snd_const,
      zero_mul, mul_zero, add_zero, map_one] at hconst
    exact zero_ne_one hconst
  have hfst0 : t'.fst ^ 2 + delta * t'.snd ^ 2 - PowerSeries.C (b2 * d ^ 2) = 0 := by
    have := congrArg MyR.fst hz0
    simpa only [z, sub_fst, sq_eq, embF2, ofR0, RingHom.comp_apply, RingHom.coe_mk,
      MonoidHom.coe_mk, OneHom.coe_mk, zero_fst] using this
  have h4 : t'.fst ^ 2 + PowerSeries.C a2 * (PowerSeries.X * t'.snd) ^ 2 +
      PowerSeries.C b2 * (t'.snd + PowerSeries.C d) ^ 2 +
      PowerSeries.C (a2 * b2) * (0 : R0) ^ 2 = 0 := by
    have hsub : t'.fst ^ 2 + delta * t'.snd ^ 2 + PowerSeries.C (b2 * d ^ 2) = 0 := by
      rwa [char2_sub_eq_add] at hfst0
    rw [char2_add_sq (K := R0)]
    have hring : t'.fst ^ 2 + PowerSeries.C a2 * (PowerSeries.X * t'.snd) ^ 2 +
        PowerSeries.C b2 * (t'.snd ^ 2 + PowerSeries.C d ^ 2) +
        PowerSeries.C (a2 * b2) * (0 : R0) ^ 2 =
        t'.fst ^ 2 + delta * t'.snd ^ 2 + PowerSeries.C (b2 * d ^ 2) := by
      simp only [delta, map_mul, map_pow]
      ring
    rw [hring, hsub]
  obtain ⟨ht'1, ht'x, _, _⟩ := quad4_eq_zero_R0 _ _ _ _ h4
  have ht'2 : t'.snd = 0 := (mul_eq_zero.mp ht'x).resolve_left PowerSeries.X_ne_zero
  have ht'0 : t' = 0 := by apply MyR.ext <;> simp [ht'1, ht'2]
  have hteq : t = embF2 c := sub_eq_zero.mp ht'0
  exact ⟨c, hteq.symm⟩

private lemma irreducible_X_sq_sub_C {K : Type*} [Field K] {c : K}
    (h : ∀ r : K, r ^ 2 ≠ c) :
    Irreducible (Polynomial.X ^ 2 - Polynomial.C c) := by
  have hmonic : (Polynomial.X ^ 2 - Polynomial.C c).Monic := by
    apply Polynomial.monic_X_pow_sub
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  have hdeg : (Polynomial.X ^ 2 - Polynomial.C c).natDegree = 2 := by
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hne0 : Polynomial.X ^ 2 - Polynomial.C c ≠ 0 := hmonic.ne_zero
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro p q hpq
    have hp0 : p ≠ 0 := fun h0 => hne0 (by rw [hpq, h0, zero_mul])
    have hq0 : q ≠ 0 := fun h0 => hne0 (by rw [hpq, h0, mul_zero])
    have hdsum : p.natDegree + q.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hp0 hq0, ← hpq, hdeg]
    by_cases hp : p.natDegree = 0
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero hp]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
        intro hc0; apply hp0; rw [Polynomial.eq_C_of_natDegree_eq_zero hp, hc0, map_zero]))
    · by_cases hq : q.natDegree = 0
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq]
        exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by
          intro hc0; apply hq0; rw [Polynomial.eq_C_of_natDegree_eq_zero hq, hc0, map_zero]))
      · exfalso
        have hp1 : p.natDegree = 1 := by omega
        let r : K := -p.coeff 0 / p.coeff 1
        have hlc : p.coeff 1 ≠ 0 := by
          have := Polynomial.leadingCoeff_ne_zero.mpr hp0
          rwa [Polynomial.leadingCoeff, hp1] at this
        have hroot_p : p.eval r = 0 := by
          rw [Polynomial.eq_X_add_C_of_natDegree_le_one (le_of_eq hp1)]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, r]
          field_simp [hlc]
          ring
        have hroot : (Polynomial.X ^ 2 - Polynomial.C c).eval r = 0 := by
          rw [hpq, Polynomial.eval_mul, hroot_p, zero_mul]
        simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C, sub_eq_zero] at hroot
        exact h r hroot

private lemma not_sq_in_K_a :
    let K := FractionRing MyR
    ∀ r : K, r ^ 2 ≠ algebraMap MyR K (embF2 a2) := by
  intro K r hr
  obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors MyR) r
  have hden0 : (den : MyR) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
  have hspec : algebraMap MyR K (den : MyR) * r = algebraMap MyR K num := by
    rw [← hnd]; exact IsLocalization.mk'_spec' K num den
  have heqK : algebraMap MyR K (num ^ 2) = algebraMap MyR K (embF2 a2 * (den : MyR) ^ 2) := by
    simp only [map_mul, map_pow]
    rw [← hspec, mul_pow, hr, mul_comm]
  have heq : num ^ 2 = embF2 a2 * (den : MyR) ^ 2 :=
    IsFractionRing.injective MyR K heqK
  have hfst := congrArg MyR.fst heq
  simp only [sq_eq, mul_fst, embF2, ofR0, RingHom.comp_apply, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, mul_zero, add_zero] at hfst
  have h4 : (num.fst + PowerSeries.C a2 * PowerSeries.X * (den : MyR).snd) ^ 2 +
      PowerSeries.C a2 * (PowerSeries.X * num.snd + (den : MyR).fst) ^ 2 +
      PowerSeries.C b2 * num.snd ^ 2 +
      PowerSeries.C (a2 * b2) * (den : MyR).snd ^ 2 = 0 := by
    rw [char2_add_sq (K := R0), char2_add_sq (K := R0)]
    have hsub : num.fst ^ 2 + delta * num.snd ^ 2 +
        PowerSeries.C a2 * ((den : MyR).fst ^ 2 + delta * (den : MyR).snd ^ 2) = 0 := by
      rw [hfst]; exact char2_add_self _
    have hring : num.fst ^ 2 + (PowerSeries.C a2 * PowerSeries.X * (den : MyR).snd) ^ 2 +
        PowerSeries.C a2 * ((PowerSeries.X * num.snd) ^ 2 + (den : MyR).fst ^ 2) +
        PowerSeries.C b2 * num.snd ^ 2 + PowerSeries.C (a2 * b2) * (den : MyR).snd ^ 2 =
        num.fst ^ 2 + delta * num.snd ^ 2 +
        PowerSeries.C a2 * ((den : MyR).fst ^ 2 + delta * (den : MyR).snd ^ 2) := by
      simp only [delta, map_mul]
      ring
    rw [hring, hsub]
  obtain ⟨_, h2, h3, h4'⟩ := quad4_eq_zero_R0 _ _ _ _ h4
  have hden_fst : (den : MyR).fst = 0 := by
    rw [h3, mul_zero, zero_add] at h2; exact h2
  apply hden0
  apply MyR.ext <;> simp [hden_fst, h4']

private lemma not_sq_in_K_b :
    let K := FractionRing MyR
    ∀ r : K, r ^ 2 ≠ algebraMap MyR K (embF2 b2) := by
  intro K r hr
  obtain ⟨⟨num, den⟩, hnd⟩ := IsLocalization.mk'_surjective (nonZeroDivisors MyR) r
  have hden0 : (den : MyR) ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp den.2
  have hspec : algebraMap MyR K (den : MyR) * r = algebraMap MyR K num := by
    rw [← hnd]; exact IsLocalization.mk'_spec' K num den
  have heqK : algebraMap MyR K (num ^ 2) = algebraMap MyR K (embF2 b2 * (den : MyR) ^ 2) := by
    simp only [map_mul, map_pow]
    rw [← hspec, mul_pow, hr, mul_comm]
  have heq : num ^ 2 = embF2 b2 * (den : MyR) ^ 2 :=
    IsFractionRing.injective MyR K heqK
  have hfst := congrArg MyR.fst heq
  simp only [sq_eq, mul_fst, embF2, ofR0, RingHom.comp_apply, RingHom.coe_mk,
    MonoidHom.coe_mk, OneHom.coe_mk, mul_zero, add_zero] at hfst
  have h4 : (num.fst + PowerSeries.C b2 * (den : MyR).snd) ^ 2 +
      PowerSeries.C a2 * (PowerSeries.X * num.snd) ^ 2 +
      PowerSeries.C b2 * (num.snd + (den : MyR).fst) ^ 2 +
      PowerSeries.C (a2 * b2) * (PowerSeries.X * (den : MyR).snd) ^ 2 = 0 := by
    rw [char2_add_sq (K := R0), char2_add_sq (K := R0)]
    have hsub : num.fst ^ 2 + delta * num.snd ^ 2 +
        PowerSeries.C b2 * ((den : MyR).fst ^ 2 + delta * (den : MyR).snd ^ 2) = 0 := by
      rw [hfst]; exact char2_add_self _
    have hring : num.fst ^ 2 + (PowerSeries.C b2 * (den : MyR).snd) ^ 2 +
        PowerSeries.C a2 * (PowerSeries.X * num.snd) ^ 2 +
        PowerSeries.C b2 * (num.snd ^ 2 + (den : MyR).fst ^ 2) +
        PowerSeries.C (a2 * b2) * (PowerSeries.X * (den : MyR).snd) ^ 2 =
        num.fst ^ 2 + delta * num.snd ^ 2 +
        PowerSeries.C b2 * ((den : MyR).fst ^ 2 + delta * (den : MyR).snd ^ 2) := by
      simp only [delta, map_mul]
      ring
    rw [hring, hsub]
  obtain ⟨_, h2, h3, h4'⟩ := quad4_eq_zero_R0 _ _ _ _ h4
  have hnum_snd : num.snd = 0 := (mul_eq_zero.mp h2).resolve_left PowerSeries.X_ne_zero
  have hden_snd : (den : MyR).snd = 0 := (mul_eq_zero.mp h4').resolve_left PowerSeries.X_ne_zero
  have hden_fst : (den : MyR).fst = 0 := by rw [hnum_snd, zero_add] at h3; exact h3
  apply hden0
  apply MyR.ext <;> simp [hden_fst, hden_snd]

private noncomputable instance : CharP (FractionRing MyR) 2 :=
  charP_of_injective_algebraMap (IsFractionRing.injective MyR (FractionRing MyR)) 2

private noncomputable instance : CharP Ssub 2 :=
  charP_of_injective_ringHom (f := embF2.rangeRestrict)
    (fun _ _ h => embF2_injective (congrArg Subtype.val h)) 2

private noncomputable def aS : Ssub := ⟨embF2 a2, ⟨a2, rfl⟩⟩
private noncomputable def bS : Ssub := ⟨embF2 b2, ⟨b2, rfl⟩⟩
private noncomputable def fPoly : Polynomial Ssub := Polynomial.X ^ 2 - Polynomial.C aS
private noncomputable def gPoly : Polynomial Ssub := Polynomial.X ^ 2 - Polynomial.C bS
private noncomputable def embK : Ssub →+* FractionRing MyR :=
  (algebraMap MyR (FractionRing MyR)).comp Ssub.subtype

private abbrev MyK : Type := FractionRing MyR
private abbrev QA : Type := Polynomial MyK ⧸ Ideal.span {fPoly.map embK}
private abbrev QB : Type := Polynomial MyK ⧸ Ideal.span {gPoly.map embK}
private abbrev QS : Type := Polynomial Ssub ⧸ Ideal.span {gPoly}

private lemma iso_K_quot :
    Nonempty ((Polynomial MyK ⧸ Ideal.span {fPoly.map embK}) ≃ₐ[MyK]
      (Polynomial MyK ⧸ Ideal.span {gPoly.map embK})) := by
  have hfmap : fPoly.map embK = Polynomial.X ^ 2 - Polynomial.C (embK aS) := by
    simp [fPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  have hgmap : gPoly.map embK = Polynomial.X ^ 2 - Polynomial.C (embK bS) := by
    simp [gPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
  let xK : MyK := algebraMap MyR MyK xElem
  let yK : MyK := algebraMap MyR MyK yElem
  have hyK0 : yK ≠ 0 := by
    intro h
    have hy0 : yElem = 0 := IsFractionRing.injective MyR MyK (by rw [map_zero]; exact h)
    exact PowerSeries.X_ne_zero (congrArg MyR.fst hy0)
  have hxy : xK ^ 2 = embK aS * yK ^ 2 + embK bS := by
    have hR : xElem ^ 2 = embF2 a2 * yElem ^ 2 + embF2 b2 := by
      rw [sq_eq, yElem_pow]
      apply MyR.ext
      · simp [xElem, embF2, ofR0, delta]
      · simp [embF2, ofR0]
    have hK := congrArg (algebraMap MyR MyK) hR
    change (algebraMap MyR MyK xElem) ^ 2 =
      algebraMap MyR MyK (embF2 a2) * (algebraMap MyR MyK yElem) ^ 2 + algebraMap MyR MyK (embF2 b2)
    simpa only [map_add, map_mul, map_pow] using hK
  let mkA : Polynomial MyK →ₐ[MyK] QA := Ideal.Quotient.mkₐ MyK (Ideal.span {fPoly.map embK})
  let mkB : Polynomial MyK →ₐ[MyK] QB := Ideal.Quotient.mkₐ MyK (Ideal.span {gPoly.map embK})
  let algA : MyK →+* QA := mkA.toRingHom.comp Polynomial.C
  let algB : MyK →+* QB := mkB.toRingHom.comp Polynomial.C
  have hA_sq : mkA Polynomial.X ^ 2 = algA (embK aS) := by
    have h0 : mkA (Polynomial.X ^ 2 - Polynomial.C (embK aS)) = 0 :=
      (congrArg mkA hfmap).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    rw [map_sub, map_pow] at h0
    exact sub_eq_zero.mp h0
  have hB_sq : mkB Polynomial.X ^ 2 = algB (embK bS) := by
    have h0 : mkB (Polynomial.X ^ 2 - Polynomial.C (embK bS)) = 0 :=
      (congrArg mkB hgmap).symm.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl))
    rw [map_sub, map_pow] at h0
    exact sub_eq_zero.mp h0
  let φ0 : Polynomial MyK →ₐ[MyK] QB :=
    Polynomial.aeval (algB yK⁻¹ * (mkB Polynomial.X + algB xK))
  have hφ0 : ∀ p ∈ Ideal.span {fPoly.map embK}, φ0 p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul]
    suffices hzero : φ0 (fPoly.map embK) = 0 by rw [hzero]; ring
    rw [hfmap, map_sub, map_pow]
    have hC : φ0 (Polynomial.C (embK aS)) = algB (embK aS) := by
      simp only [φ0, Polynomial.aeval_C]
      exact (mkB.commutes (embK aS)).symm
    rw [hC]
    simp only [φ0, Polynomial.aeval_X]
    rw [show (algB yK⁻¹ * (mkB Polynomial.X + algB xK)) ^ 2 =
        algB yK⁻¹ ^ 2 * (mkB Polynomial.X + algB xK) ^ 2 by ring]
    rw [char2_add_sq (K := MyK) (A := QB), hB_sq, ← map_pow algB yK⁻¹ 2, ← map_pow algB xK 2,
      ← map_add, hxy, ← map_mul]
    have hcalc : yK⁻¹ ^ 2 * (embK bS + (embK aS * yK ^ 2 + embK bS)) = embK aS := by
      have hbb : embK bS + embK bS = 0 := char2_add_self _
      have hmid : embK bS + (embK aS * yK ^ 2 + embK bS) = embK aS * yK ^ 2 := by
        rw [add_left_comm, hbb, add_zero]
      rw [hmid, ← mul_assoc, mul_comm (yK⁻¹ ^ 2), mul_assoc, ← mul_pow,
        inv_mul_cancel₀ hyK0, one_pow, mul_one]
    rw [hcalc, sub_self]
  let ψ0 : Polynomial MyK →ₐ[MyK] QA :=
    Polynomial.aeval (algA xK + algA yK * mkA Polynomial.X)
  have hψ0 : ∀ p ∈ Ideal.span {gPoly.map embK}, ψ0 p = 0 := by
    intro p hp
    rw [Ideal.mem_span_singleton] at hp
    obtain ⟨q, rfl⟩ := hp
    rw [map_mul]
    suffices hzero : ψ0 (gPoly.map embK) = 0 by rw [hzero]; ring
    rw [hgmap, map_sub, map_pow]
    have hC : ψ0 (Polynomial.C (embK bS)) = algA (embK bS) := by
      simp only [ψ0, Polynomial.aeval_C]
      exact (mkA.commutes (embK bS)).symm
    rw [hC]
    simp only [ψ0, Polynomial.aeval_X]
    rw [char2_add_sq (K := MyK) (A := QA),
      show (algA yK * mkA Polynomial.X) ^ 2 = algA yK ^ 2 * mkA Polynomial.X ^ 2 by ring,
      hA_sq, ← map_pow algA xK 2, ← map_pow algA yK 2, ← map_mul, ← map_add, hxy]
    have hcalc : embK aS * yK ^ 2 + embK bS + yK ^ 2 * embK aS = embK bS := by
      have haa : embK aS * yK ^ 2 + embK aS * yK ^ 2 = 0 := char2_add_self _
      rw [mul_comm (yK ^ 2), add_right_comm, haa, zero_add]
    rw [hcalc, sub_self]
  let φ : QA →ₐ[MyK] QB := Ideal.Quotient.liftₐ (Ideal.span {fPoly.map embK}) φ0 hφ0
  let ψ : QB →ₐ[MyK] QA := Ideal.Quotient.liftₐ (Ideal.span {gPoly.map embK}) ψ0 hψ0
  have hψ_algB : ∀ c : MyK, ψ (algB c) = algA c := by
    intro c
    change ψ0 (Polynomial.C c) = mkA (Polynomial.C c)
    simp only [ψ0, Polynomial.aeval_C]
    exact (mkA.commutes c).symm
  have hφ_algA : ∀ c : MyK, φ (algA c) = algB c := by
    intro c
    change φ0 (Polynomial.C c) = mkB (Polynomial.C c)
    simp only [φ0, Polynomial.aeval_C]
    exact (mkB.commutes c).symm
  have hψφ : ψ.comp φ = AlgHom.id MyK QA := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change ψ (φ0 Polynomial.X) = mkA Polynomial.X
    simp only [φ0, Polynomial.aeval_X, map_mul, map_add, hψ_algB]
    change algA yK⁻¹ * (ψ0 Polynomial.X + algA xK) = mkA Polynomial.X
    simp only [ψ0, Polynomial.aeval_X]
    have hxx : algA xK + algA xK = 0 := alg_char2_add_self (K := MyK) _
    rw [add_right_comm, hxx, zero_add, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hyK0, map_one]
    ring
  have hφψ : φ.comp ψ = AlgHom.id MyK QB := by
    apply Ideal.Quotient.algHom_ext
    apply Polynomial.algHom_ext
    simp only [AlgHom.comp_apply, AlgHom.id_apply]
    change φ (ψ0 Polynomial.X) = mkB Polynomial.X
    simp only [ψ0, Polynomial.aeval_X, map_add, map_mul, hφ_algA]
    change algB xK + algB yK * φ0 Polynomial.X = mkB Polynomial.X
    simp only [φ0, Polynomial.aeval_X]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ hyK0, map_one,
      show (1 : QB) * (mkB Polynomial.X + algB xK) = mkB Polynomial.X + algB xK by ring]
    have hxx : algB xK + algB xK = 0 := alg_char2_add_self (K := MyK) _
    rw [add_left_comm, hxx, add_zero]
  exact ⟨AlgEquiv.ofAlgHom φ ψ hφψ hψφ⟩

private lemma not_iso_S_quot :
    ¬ Nonempty ((Polynomial Ssub ⧸ Ideal.span {fPoly}) ≃ₐ[Ssub]
      (Polynomial Ssub ⧸ Ideal.span {gPoly})) := by
  rintro ⟨e⟩
  let mkS : Polynomial Ssub →ₐ[Ssub] QS := Ideal.Quotient.mkₐ Ssub (Ideal.span {gPoly})
  have hS_sq : mkS Polynomial.X ^ 2 = algebraMap Ssub QS bS := by
    have h0 : mkS gPoly = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    change mkS (Polynomial.X ^ 2 - Polynomial.C bS) = 0 at h0
    rw [map_sub, map_pow, ← Polynomial.algebraMap_eq, AlgHom.commutes] at h0
    exact sub_eq_zero.mp h0
  have heX_sq : (e (Ideal.Quotient.mk (Ideal.span {fPoly}) Polynomial.X)) ^ 2 =
      algebraMap Ssub QS aS := by
    rw [← map_pow]
    have hf0 : Ideal.Quotient.mk (Ideal.span {fPoly}) fPoly = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
    have hX2 : (Ideal.Quotient.mk (Ideal.span {fPoly}) Polynomial.X) ^ 2 =
        algebraMap Ssub (Polynomial Ssub ⧸ Ideal.span {fPoly}) aS := by
      have : Ideal.Quotient.mk (Ideal.span {fPoly}) (Polynomial.X ^ 2 - Polynomial.C aS) = 0 := hf0
      rw [map_sub, map_pow] at this
      exact sub_eq_zero.mp this
    rw [hX2, AlgEquiv.commutes]
  obtain ⟨p, hp⟩ := Ideal.Quotient.mk_surjective (e (Ideal.Quotient.mk (Ideal.span {fPoly}) Polynomial.X))
  have hg_monic : gPoly.Monic := by
    apply Polynomial.monic_X_pow_sub
    exact Polynomial.degree_C_le.trans_lt (by norm_num)
  let r := p %ₘ gPoly
  have hr_deg : r.natDegree < 2 := by
    have hlt := Polynomial.degree_modByMonic_lt p hg_monic
    rw [show gPoly.degree = 2 by
      rw [Polynomial.degree_eq_natDegree hg_monic.ne_zero, gPoly, Polynomial.natDegree_X_pow_sub_C]; rfl] at hlt
    by_cases hr0 : r = 0
    · simp [hr0]
    · rw [Polynomial.degree_eq_natDegree hr0] at hlt
      exact_mod_cast hlt
  have hpr : mkS p = mkS r := by
    have hdiv := Polynomial.modByMonic_add_div p gPoly
    have : p - r = gPoly * (p /ₘ gPoly) := by
      calc p - r = (r + gPoly * (p /ₘ gPoly)) - r := by rw [hdiv]
        _ = gPoly * (p /ₘ gPoly) := by ring
    have hmem : p - r ∈ Ideal.span {gPoly} := by
      rw [this, Ideal.mem_span_singleton]; exact ⟨p /ₘ gPoly, rfl⟩
    have h0 : mkS (p - r) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [map_sub] at h0
    exact sub_eq_zero.mp h0
  have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
    conv_lhs => rw [Polynomial.eq_X_add_C_of_natDegree_le_one (Nat.lt_succ_iff.mp hr_deg)]
    ring
  have hq_eq : e (Ideal.Quotient.mk (Ideal.span {fPoly}) Polynomial.X) =
      algebraMap Ssub QS (r.coeff 0) + algebraMap Ssub QS (r.coeff 1) * mkS Polynomial.X := by
    rw [← hp]
    change mkS p = _
    rw [hpr]
    conv_lhs => rw [hr_eq]
    rw [map_add, map_mul, ← Polynomial.algebraMap_eq, AlgHom.commutes, AlgHom.commutes]
  have hsqS : algebraMap Ssub QS (r.coeff 0 ^ 2 + r.coeff 1 ^ 2 * bS) = algebraMap Ssub QS aS := by
    rw [← heX_sq, hq_eq, char2_add_sq (K := Ssub) (A := QS),
      show (algebraMap Ssub QS (r.coeff 1) * mkS Polynomial.X) ^ 2 =
        algebraMap Ssub QS (r.coeff 1) ^ 2 * mkS Polynomial.X ^ 2 by ring,
      hS_sq, map_add, map_mul, map_pow, map_pow]
  have hS_inj : Function.Injective (algebraMap Ssub QS) := by
    intro u v h
    have h0 : algebraMap Ssub QS (u - v) = 0 := by rw [map_sub, h, sub_self]
    have hmem : Polynomial.C (u - v) ∈ Ideal.span {gPoly} := by
      rw [← Ideal.Quotient.eq_zero_iff_mem]; exact h0
    rw [Ideal.mem_span_singleton] at hmem
    obtain ⟨q, hq⟩ := hmem
    by_cases hq0 : q = 0
    · rw [hq0, mul_zero] at hq
      exact sub_eq_zero.mp (Polynomial.C_injective (by rw [hq, map_zero]))
    · exfalso
      have hd := congrArg Polynomial.natDegree hq
      rw [Polynomial.natDegree_C, Polynomial.natDegree_mul hg_monic.ne_zero hq0,
        gPoly, Polynomial.natDegree_X_pow_sub_C] at hd
      omega
  have heqS : r.coeff 0 ^ 2 + r.coeff 1 ^ 2 * bS = aS := hS_inj hsqS
  obtain ⟨c0, hc0⟩ := (r.coeff 0).2
  obtain ⟨c1, hc1⟩ := (r.coeff 1).2
  have heqF2 : c0 ^ 2 + a2 * 1 ^ 2 + b2 * c1 ^ 2 + a2 * b2 * 0 ^ 2 = 0 := by
    have hval : embF2 (c0 ^ 2 + c1 ^ 2 * b2) = embF2 a2 := by
      have hv := congrArg Subtype.val heqS
      simp only [Subring.coe_add, Subring.coe_mul, Subring.coe_pow, ← hc0, ← hc1] at hv
      change embF2 c0 ^ 2 + embF2 c1 ^ 2 * embF2 b2 = embF2 a2 at hv
      simpa only [map_add, map_mul, map_pow] using hv
    have hF : c0 ^ 2 + c1 ^ 2 * b2 = a2 := embF2_injective hval
    have hsub : c0 ^ 2 + c1 ^ 2 * b2 + a2 = 0 := by rw [hF]; exact char2_add_self _
    have hring : c0 ^ 2 + a2 * 1 ^ 2 + b2 * c1 ^ 2 + a2 * b2 * 0 ^ 2 =
        c0 ^ 2 + c1 ^ 2 * b2 + a2 := by ring
    rw [hring, hsub]
  exact one_ne_zero (quad4_eq_zero_F2 _ _ _ _ heqF2).2.1

end MyR

end MO507808Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507808.main) := by
  intro hmain
  open MO507808Disproof MO507808Disproof.MyR in
  let : Field Ssub := Ssub_isField.toField
  have hf_irr : Irreducible fPoly := by
    apply irreducible_X_sq_sub_C
    intro r hr
    exact not_sq_in_K_a (embK r) (by rw [← map_pow, hr]; rfl)
  have hg_irr : Irreducible gPoly := by
    apply irreducible_X_sq_sub_C
    intro r hr
    exact not_sq_in_K_b (embK r) (by rw [← map_pow, hr]; rfl)
  have hf_K_irr : Irreducible (fPoly.map embK) := by
    have hfmap : fPoly.map embK = Polynomial.X ^ 2 - Polynomial.C (embK aS) := by
      simp [fPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hfmap]
    exact irreducible_X_sq_sub_C not_sq_in_K_a
  have hg_K_irr : Irreducible (gPoly.map embK) := by
    have hgmap : gPoly.map embK = Polynomial.X ^ 2 - Polynomial.C (embK bS) := by
      simp [gPoly, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C]
    rw [hgmap]
    exact irreducible_X_sq_sub_C not_sq_in_K_b
  exact not_iso_S_quot (hmain MyR inferInstance Ssub Ssub_isMaximalSubfield fPoly gPoly
    hf_irr hg_irr hf_K_irr hg_K_irr iso_K_quot)
