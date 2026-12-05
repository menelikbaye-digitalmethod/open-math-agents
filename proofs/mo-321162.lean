import OMAStatements.S_mo_321162

namespace OMAProof_S_mo_321162

open scoped BigOperators Polynomial
open Polynomial Matrix

/- Gao and Guo, arXiv:2512.24012v1, Remark 1.7, report the counterexample
   at 31. The proof uses their block reduction from Corollary 1.6 and
   certifies the parity directly in a cyclotomic ring. -/

private theorem prime31 : Nat.Prime 31 := by norm_num

private noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 31)

private theorem zeta_primitive : IsPrimitiveRoot zeta 31 := by
  simpa only [zeta, Nat.cast_ofNat] using
    Complex.isPrimitiveRoot_exp 31 (by decide)

/-- A polynomial giving half the secant at the relevant nontrivial roots. -/
private def halfSec {R : Type*} [CommRing R] (x : R) : R :=
  -(∑ i ∈ Finset.range 15, x ^ (4 * i + 3))

private theorem map_halfSec {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (x : R) : f (halfSec x) = halfSec (f x) := by
  simp [halfSec]

private theorem pair_geometric {R : Type*} [CommRing R] (x : R) (n : ℕ) :
    (1 + x) * (∑ i ∈ Finset.range n, x ^ (2 * i + 1)) + 1 =
      ∑ i ∈ Finset.range (2 * n + 1), x ^ i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, show 2 * (n + 1) + 1 = (2 * n + 1 + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ← ih, pow_succ]
    ring

private theorem halfSec_mul {R : Type*} [CommRing R] (x : R)
    (h : ∑ i ∈ Finset.range 31, (x ^ 2) ^ i = 0) :
    (1 + x ^ 2) * halfSec x = x := by
  have hp := (pair_geometric (x ^ 2) 15).trans h
  have hf : halfSec x = -(x * ∑ i ∈ Finset.range 15, (x ^ 2) ^ (2 * i + 1)) := by
    unfold halfSec
    rw [Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← pow_mul, ← pow_succ']
    congr 1
    omega
  rw [hf]
  linear_combination -x * hp

private theorem zeta_pow_exp (a : ℕ) :
    zeta ^ a =
      Complex.exp ((((2 * Real.pi * (a : ℝ) / 31 : ℝ) : ℂ)) * Complex.I) := by
  rw [zeta, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem secant_as_polynomial (a : ℕ) (ha : ¬ 31 ∣ a) :
    (↑(1 / Real.cos (2 * Real.pi * (a : ℝ) / 31)) : ℂ) = 2 * halfSec (zeta ^ a) := by
  have ha' : Nat.Coprime (a * 2) 31 :=
    (prime31.coprime_iff_not_dvd.mpr
      (fun h => (prime31.dvd_mul.mp h).elim ha (by decide))).symm
  have hprim : IsPrimitiveRoot ((zeta ^ a) ^ 2) 31 := by
    rw [← pow_mul]
    exact (zeta_primitive.pow_iff_coprime (by decide) _).mpr ha'
  have hhalf := halfSec_mul (zeta ^ a) (hprim.geom_sum_eq_zero (by decide))
  let u : ℝ := 2 * Real.pi * (a : ℝ) / 31
  have he := zeta_pow_exp a
  change zeta ^ a = Complex.exp ((u : ℂ) * Complex.I) at he
  have he' : Complex.exp (-(u : ℂ) * Complex.I) * zeta ^ a = 1 := by
    rw [he, ← Complex.exp_add]
    simp
  have hc : 2 * (Real.cos u : ℂ) * zeta ^ a = 1 + (zeta ^ a) ^ 2 := by
    rw [Complex.ofReal_cos, Complex.two_cos, add_mul, ← he, he']
    ring
  have hn : zeta ^ a ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  have hh : 2 * (Real.cos u : ℂ) * halfSec (zeta ^ a) = 1 := by
    apply mul_right_cancel₀ hn
    calc
      _ = (2 * (Real.cos u : ℂ) * zeta ^ a) * halfSec (zeta ^ a) := by ring
      _ = _ := by rw [hc, hhalf, one_mul]
  have hcos : (Real.cos u : ℂ) ≠ 0 := by
    intro hzero
    simp [hzero] at hh
  change (↑(1 / Real.cos u) : ℂ) = _
  rw [Complex.ofReal_div, Complex.ofReal_one, div_eq_iff hcos]
  linear_combination -hh

/-- Removing row 0 from all other rows leaves a first column of the form (1,0,…,0). -/
private theorem det_remove_border {R : Type*} [CommRing R] {n : ℕ}
    (M : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (hrow : ∀ j, M 0 j = 1) (hcol : ∀ i, M i 0 = 1) :
    M.det = (Matrix.of fun i j : Fin n => M i.succ j.succ - 1).det := by
  classical
  let N : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
    Matrix.of fun i j => M i j + (if i = 0 then 0 else -1) * M 0 j
  have hdet : N.det = M.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = 0 then 0 else -1) 0 (by simp) (fun _ _ => rfl)
  rw [← hdet, Matrix.det_succ_column_zero, Finset.sum_eq_single 0]
  · simp [N, hrow]
    congr 1
    ext i j
    simp [sub_eq_add_neg]
  · intro i _ hi
    simp [N, hi, hcol]
  · simp

/-- After subtracting the first remaining row from the others, fourteen rows
have a factor of two. This matrix records the entries after that factor is removed. -/
private def normalized {R : Type*} [CommRing R] (x : R) : Matrix (Fin 15) (Fin 15) R :=
  Matrix.of fun i j =>
    if i = 0 then 2 * halfSec (x ^ (j.val + 1)) - 1
    else halfSec (x ^ ((i.val + 1) * (j.val + 1))) - halfSec (x ^ (j.val + 1))

private theorem map_normalized {R T : Type*} [CommRing R] [CommRing T]
    (f : R →+* T) (x : R) : (normalized x).map f = normalized (f x) := by
  ext i j
  by_cases hi : i = 0 <;> simp [normalized, hi, map_halfSec, map_ofNat]

private theorem determinant_normalization {R : Type*} [CommRing R] (x : R) :
    (Matrix.of fun i j : Fin 15 => 2 * halfSec (x ^ ((i.val + 1) * (j.val + 1))) - 1).det =
      2 ^ 14 * (normalized x).det := by
  classical
  let B : Matrix (Fin 15) (Fin 15) R :=
    Matrix.of fun i j => 2 * halfSec (x ^ ((i.val + 1) * (j.val + 1))) - 1
  let c : Fin 15 → R := fun i => if i = 0 then 1 else 2
  let C : Matrix (Fin 15) (Fin 15) R := Matrix.of fun i j => c i * normalized x i j
  have hdet : C.det = B.det := by
    refine Matrix.det_eq_of_forall_row_eq_smul_add_const
      (fun i => if i = 0 then 0 else -1) 0 (by simp) ?_
    intro i j
    by_cases hi : i = 0
    · subst i
      simp [B, C, c, normalized]
    · simp [B, C, c, normalized, hi]
      ring
  change B.det = _
  rw [← hdet]
  change (Matrix.of fun i j => c i * normalized x i j).det = _
  rw [Matrix.det_mul_column]
  congr 1
  rw [Fin.prod_univ_succ]
  simp [c]

private theorem original_determinant :
    (OMA.S_mo_321162.S 31 : ℂ) = 2 ^ 14 * (normalized zeta).det := by
  let M : Matrix (Fin 16) (Fin 16) ℝ :=
    Matrix.of fun i j => 1 / Real.cos (2 * Real.pi * ((i.val * j.val : ℕ) : ℝ) / 31)
  change (M.det : ℂ) = _
  rw [det_remove_border M (by intro j; simp [M]) (by intro i; simp [M])]
  change Complex.ofRealHom _ = _
  rw [RingHom.map_det, ← determinant_normalization]
  congr 1
  ext i j
  change (↑(M i.succ j.succ - 1) : ℂ) =
    2 * halfSec (zeta ^ ((i.val + 1) * (j.val + 1))) - 1
  rw [Complex.ofReal_sub, Complex.ofReal_one]
  have hn (k : Fin 15) : ¬ 31 ∣ k.val + 1 := by
    intro h
    have hle := Nat.le_of_dvd (by omega : 0 < k.val + 1) h
    have hk := k.isLt
    omega
  have hprod : ¬ 31 ∣ (i.val + 1) * (j.val + 1) :=
    fun h => (prime31.dvd_mul.mp h).elim (hn i) (hn j)
  exact congrArg (fun v : ℂ => v - 1) (secant_as_polynomial _ hprod)

private theorem reduce_exponents {R : Type*} [CommRing R] (x : R)
    (hx : x ^ 31 = 1) (a b : ℕ) : (x ^ a) ^ b = x ^ ((a * b) % 31) := by
  rw [← pow_mul]
  conv_lhs => rw [← Nat.mod_add_div (a * b) 31]
  rw [pow_add, pow_mul, hx, one_pow, mul_one]

/- The two cycles of doubling, represented up to sign modulo 31, give a
zero column sum in characteristic two. The certificate expands their two
polynomial sums and reduces the exponents modulo 31. -/
set_option maxHeartbeats 3000000 in
private theorem cycle_sum {R : Type*} [CommRing R] (x : R) (hx : x ^ 31 = 1)
    (h2 : (2 : R) = 0) :
    halfSec (x ^ 1) + halfSec (x ^ 2) + halfSec (x ^ 4) + halfSec (x ^ 8) +
      halfSec (x ^ 15) + halfSec (x ^ 3) + halfSec (x ^ 6) + halfSec (x ^ 12) +
      halfSec (x ^ 7) + halfSec (x ^ 14) = 0 := by
  have hpoly :
      halfSec (x ^ 1) + halfSec (x ^ 2) + halfSec (x ^ 4) + halfSec (x ^ 8) +
        halfSec (x ^ 15) + halfSec (x ^ 3) + halfSec (x ^ 6) + halfSec (x ^ 12) +
        halfSec (x ^ 7) + halfSec (x ^ 14) =
      -(2 * (5 * x ^ 0 + 2 * x ^ 1 + 2 * x ^ 2 + 3 * x ^ 3 + 2 * x ^ 4 +
      2 * x ^ 5 + 3 * x ^ 6 + 3 * x ^ 7 + 2 * x ^ 8 + 2 * x ^ 9 +
      2 * x ^ 10 + 2 * x ^ 11 + 3 * x ^ 12 + 2 * x ^ 13 + 3 * x ^ 14 +
      2 * x ^ 15 + 2 * x ^ 16 + 3 * x ^ 17 + 2 * x ^ 18 + 3 * x ^ 19 +
      2 * x ^ 20 + 2 * x ^ 21 + 2 * x ^ 22 + 2 * x ^ 23 + 3 * x ^ 24 +
      3 * x ^ 25 + 2 * x ^ 26 + 2 * x ^ 27 + 3 * x ^ 28 + 2 * x ^ 29 +
      2 * x ^ 30)) := by
    simp only [halfSec, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      reduce_exponents x hx]
    norm_num only [Nat.reduceMul, Nat.reduceAdd, Nat.reduceMod]
    ring
  rw [hpoly, h2, zero_mul, neg_zero]

private def cycleColumns : Finset (Fin 15) := {0, 1, 3, 7, 14, 2, 5, 11, 6, 13}

private theorem sum_cycleColumns {R : Type*} [AddCommMonoid R] (f : Fin 15 → R) :
    ∑ j ∈ cycleColumns, f j =
      f 0 + f 1 + f 3 + f 7 + f 14 + f 2 + f 5 + f 11 + f 6 + f 13 := by
  rw [cycleColumns,
    Finset.sum_insert (by decide : (0 : Fin 15) ∉ ({1, 3, 7, 14, 2, 5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (1 : Fin 15) ∉ ({3, 7, 14, 2, 5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (3 : Fin 15) ∉ ({7, 14, 2, 5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (7 : Fin 15) ∉ ({14, 2, 5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (14 : Fin 15) ∉ ({2, 5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (2 : Fin 15) ∉ ({5, 11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (5 : Fin 15) ∉ ({11, 6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (11 : Fin 15) ∉ ({6, 13} : Finset (Fin 15))),
    Finset.sum_insert (by decide : (6 : Fin 15) ∉ ({13} : Finset (Fin 15))),
    Finset.sum_singleton]
  ac_rfl

set_option maxHeartbeats 3000000 in
private theorem normalized_det_zero {R : Type*} [CommRing R] (x : R) (hx : x ^ 31 = 1)
    (h2 : (2 : R) = 0) : (normalized x).det = 0 := by
  classical
  let A := normalized x
  let c : Fin 15 → R := fun j => if j ∈ cycleColumns then 1 else 0
  have hsum (i : Fin 15) : ∑ j ∈ cycleColumns, A i j = 0 := by
    rw [sum_cycleColumns]
    by_cases hi : i = 0
    · simp only [A, normalized, Matrix.of_apply, if_pos hi, h2, zero_mul, zero_sub]
      linear_combination -5 * h2
    · have hp : (x ^ (i.val + 1)) ^ 31 = 1 := by
        rw [← pow_mul, Nat.mul_comm, pow_mul, hx, one_pow]
      have hs := cycle_sum (x ^ (i.val + 1)) hp h2
      have ht := cycle_sum x hx h2
      simp only [← pow_mul] at hs
      norm_num [A, normalized, hi]
      simp only [Nat.mul_one, pow_one] at hs ht
      linear_combination hs - ht
  have hc (i : Fin 15) : (∑ j, c j • A i j) = 0 := by
    simp only [c, ite_smul, one_smul, zero_smul]
    rw [← Finset.sum_filter]
    simpa using hsum i
  have hd := Matrix.det_updateCol_sum A (0 : Fin 15) c
  have hz : (A.updateCol 0 (fun i => ∑ j, c j • A i j)).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero 0 (by
      intro i
      rw [Matrix.updateCol_self]
      exact hc i)
  rw [hz] at hd
  simpa [c, cycleColumns, A] using hd.symm

private abbrev Reduced := AdjoinRoot (cyclotomic 31 (ZMod 2))

private noncomputable def theta : Reduced := AdjoinRoot.root _

private theorem theta_pow : theta ^ 31 = 1 := by
  have h : AdjoinRoot.mk (cyclotomic 31 (ZMod 2)) (X ^ 31 - 1) = 0 :=
    AdjoinRoot.mk_eq_zero.mpr (cyclotomic.dvd_X_pow_sub_one 31 (ZMod 2))
  change (AdjoinRoot.mk (cyclotomic 31 (ZMod 2)) X) ^ 31 = 1
  simpa only [map_sub, map_pow, map_one, sub_eq_zero] using h

private theorem reduced_two : (2 : Reduced) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  calc
    (2 : Reduced) = AdjoinRoot.of (cyclotomic 31 (ZMod 2)) (2 : ZMod 2) :=
      (map_ofNat _ 2).symm
    _ = 0 := by rw [h, map_zero]

private theorem reduced_nontrivial : Nontrivial Reduced := by
  apply AdjoinRoot.nontrivial
  rw [degree_eq_natDegree (cyclotomic_ne_zero 31 (ZMod 2)), natDegree_cyclotomic,
    Nat.totient_prime prime31]
  decide

private noncomputable def reduceModTwo : ℤ[X] →+* Reduced :=
  Polynomial.eval₂RingHom (Int.castRingHom Reduced) theta

private theorem reduce_cyclotomic : reduceModTwo (cyclotomic 31 ℤ) = 0 := by
  have hf : (AdjoinRoot.of (cyclotomic 31 (ZMod 2))).comp (Int.castRingHom (ZMod 2)) =
      Int.castRingHom Reduced := Subsingleton.elim _ _
  change (cyclotomic 31 ℤ).eval₂ (Int.castRingHom Reduced) theta = 0
  rw [← hf, ← Polynomial.eval₂_map, map_cyclotomic_int]
  exact AdjoinRoot.eval₂_root _

private theorem reduce_X : reduceModTwo X = theta := Polynomial.eval₂_X _ _

private theorem reduce_of_aeval_zero {q : ℤ[X]} (hq : Polynomial.aeval zeta q = 0) :
    reduceModTwo q = 0 := by
  have hd := minpoly.isIntegrallyClosed_dvd (zeta_primitive.isIntegral (by decide)) hq
  rw [← cyclotomic_eq_minpoly zeta_primitive (by decide)] at hd
  obtain ⟨r, rfl⟩ := hd
  rw [map_mul, reduce_cyclotomic, zero_mul]

private theorem impossible_odd (m : ℕ) (hm : Odd m) (l : ℤ)
    (he : (l : ℝ) * OMA.S_mo_321162.S 31 = (m : ℝ) * 2 ^ 14 * 31 ^ 8) : False := by
  let _ := reduced_nontrivial
  have hec := congrArg Complex.ofReal he
  simp only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, original_determinant] at hec
  have hc : (l : ℂ) * (normalized zeta).det = (m : ℂ) * 31 ^ 8 := by
    apply mul_left_cancel₀ (pow_ne_zero 14 (by norm_num : (2 : ℂ) ≠ 0))
    linear_combination hec
  let q : ℤ[X] := (l : ℤ[X]) * (normalized (X : ℤ[X])).det - (m : ℤ[X]) * 31 ^ 8
  have hq : Polynomial.aeval zeta q = 0 := by
    simp only [q, map_sub, map_mul, map_intCast, map_natCast, map_ofNat, map_pow]
    change (l : ℂ) * (Polynomial.aeval zeta).toRingHom (normalized X).det -
      (m : ℂ) * 31 ^ 8 = 0
    rw [RingHom.map_det]
    change (l : ℂ) * ((normalized X).map (Polynomial.aeval zeta).toRingHom).det -
      (m : ℂ) * 31 ^ 8 = 0
    rw [map_normalized]
    simpa using sub_eq_zero.mpr hc
  have hr := reduce_of_aeval_zero hq
  simp only [q, map_sub, map_mul, map_intCast, map_natCast, map_ofNat, map_pow,
    RingHom.map_det] at hr
  change (l : Reduced) * ((normalized X).map reduceModTwo).det -
    (m : Reduced) * 31 ^ 8 = 0 at hr
  rw [map_normalized, reduce_X, normalized_det_zero theta theta_pow reduced_two,
    mul_zero, zero_sub, neg_eq_zero] at hr
  have hp : (31 : Reduced) = 1 := by linear_combination 15 * reduced_two
  obtain ⟨k, hk⟩ := hm
  have hmcast : (m : Reduced) = 1 := by
    rw [hk]
    simp [reduced_two]
  rw [hp, hmcast, one_pow, one_mul] at hr
  exact one_ne_zero hr

end OMAProof_S_mo_321162

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321162.main) := by
  intro h
  let _ : Fact (Nat.Prime 31) := ⟨OMAProof_S_mo_321162.prime31⟩
  obtain ⟨m, hm, he⟩ := (h 31 (by decide)).2 (by decide)
  exact OMAProof_S_mo_321162.impossible_odd m hm (legendreSym 31 2) he
