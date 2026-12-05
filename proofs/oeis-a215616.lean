import OMAStatements.S_oeis_a215616
import Mathlib

namespace OMA.A215616Proof

open OMA.S_oeis_a215616

/-- Helper: `ζ ^ (x.val)` respects addition in `ZMod m` when `ζ ^ m = 1`. -/
private lemma pow_zmod_add {K : Type*} [CommRing K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a + b).val = ζ ^ a.val * ζ ^ b.val := by
  rw [← pow_add]
  have hm : 0 < m := NeZero.pos m
  have hval : (a + b).val = (a.val + b.val) % m := ZMod.val_add a b
  rw [hval]
  have hdecomp : a.val + b.val = m * ((a.val + b.val) / m) + (a.val + b.val) % m :=
    (Nat.div_add_mod (a.val + b.val) m).symm
  conv_rhs => rw [hdecomp, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Helper: `ζ ^ ((a * b).val) = (ζ ^ a.val) ^ b.val` when `ζ ^ m = 1`. -/
private lemma pow_zmod_mul {K : Type*} [CommRing K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : ζ ^ m = 1) (a b : ZMod m) :
    ζ ^ (a * b).val = ζ ^ (a.val * b.val) := by
  have hval : (a * b).val = (a.val * b.val) % m := ZMod.val_mul a b
  rw [hval]
  have hdecomp : a.val * b.val = m * ((a.val * b.val) / m) + (a.val * b.val) % m :=
    (Nat.div_add_mod (a.val * b.val) m).symm
  conv_rhs => rw [hdecomp, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Helper: `ζ ^ (a.val)` for `a = (k : ZMod m)` equals `ζ ^ k` when `ζ ^ m = 1`. -/
private lemma pow_zmod_natCast {K : Type*} [CommRing K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : ζ ^ m = 1) (k : ℕ) :
    ζ ^ ((k : ZMod m).val) = ζ ^ k := by
  rw [ZMod.val_natCast]
  have hdecomp : k = m * (k / m) + k % m := (Nat.div_add_mod k m).symm
  conv_rhs => rw [hdecomp, pow_add, pow_mul, hζ, one_pow, one_mul]

/-- Helper: `∏ x ∈ s, ζ ^ (g x).val = ζ ^ (∑ x ∈ s, g x).val` when `ζ ^ m = 1`. -/
private lemma prod_pow_zmod {ι K : Type*} [CommRing K] {m : ℕ} [NeZero m] {ζ : K}
    (hζ : ζ ^ m = 1) (s : Finset ι) (g : ι → ZMod m) :
    ∏ x ∈ s, ζ ^ (g x).val = ζ ^ (∑ x ∈ s, g x).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, ← pow_zmod_add hζ]

/-- Circulant determinant via DFT matrix over any field `K` containing a primitive `m`-th root `ζ`
with `(m : K) ≠ 0`: `(wendtDet m : K) = ∏ k : ZMod m, ((1 + ζ ^ k.val) ^ m - 1)`. -/
private lemma wendtDet_eq_prod {K : Type*} [Field K] [CharZero K] {m : ℕ} [NeZero m]
    {ζ : K} (hprim : IsPrimitiveRoot ζ m) :
    (wendtDet m : K) = ∏ k : ZMod m, ((1 + ζ ^ k.val) ^ m - 1) := by
  have hm : 0 < m := NeZero.pos m
  have hζm : ζ ^ m = 1 := hprim.pow_eq_one
  -- Reindex Fin m to ZMod m
  let e : Fin m ≃ ZMod m := ZMod.finEquiv m
  let C : Matrix (ZMod m) (ZMod m) K :=
    Matrix.of fun i j => (Nat.choose m (j - i).val : K)
  have hdet_eq : (wendtDet m : K) = C.det := by
    unfold wendtDet
    change (Int.castRingHom K)
      (Matrix.of fun i j : Fin m => (Nat.choose m ((j.1 + m - i.1) % m) : ℤ)).det = C.det
    rw [RingHom.map_det]
    have hsub : Matrix.of (fun i j : Fin m => ((Nat.choose m ((j.1 + m - i.1) % m) : ℤ) : K)) =
        C.submatrix e e := by
      ext i j
      simp only [Matrix.of_apply, Matrix.submatrix_apply, C, Int.cast_natCast]
      congr 2
      have hi : (e i).val = i.1 := by cases m with | zero => omega | succ m' => rfl
      have hj : (e j).val = j.1 := by cases m with | zero => omega | succ m' => rfl
      have hsub_val : (e j - e i).val = (j.1 + m - i.1) % m := by
        have h1 : e j - e i = ((j.1 + m - i.1 : ℕ) : ZMod m) := by
          have hnat : (j.1 + m - i.1 : ℕ) + i.1 = j.1 + m := by omega
          have hcast : (((j.1 + m - i.1 : ℕ) + i.1 : ℕ) : ZMod m) = ((j.1 + m : ℕ) : ZMod m) := by
            rw [hnat]
          push_cast at hcast
          rw [ZMod.natCast_self, add_zero] at hcast
          have hei : (i.1 : ZMod m) = e i := by rw [← hi, ZMod.natCast_zmod_val]
          have hej : (j.1 : ZMod m) = e j := by rw [← hj, ZMod.natCast_zmod_val]
          rw [hei, hej] at hcast
          exact (eq_sub_of_add_eq hcast).symm
        rw [h1, ZMod.val_natCast]
      exact hsub_val.symm
    have hmap : (Int.castRingHom K).mapMatrix
        (Matrix.of fun i j : Fin m => (Nat.choose m ((j.1 + m - i.1) % m) : ℤ)) =
        C.submatrix e e := by
      rw [← hsub]; ext i j; simp
    rw [hmap, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq]
  -- DFT matrix V and its inverse-up-to-m Vinv
  let V : Matrix (ZMod m) (ZMod m) K := Matrix.of fun i j => ζ ^ (i * j).val
  let Vinv : Matrix (ZMod m) (ZMod m) K := Matrix.of fun i j => ζ ^ (-(i * j)).val
  let lam : ZMod m → K := fun k => (1 + ζ ^ k.val) ^ m - 1
  -- 1. Show C * V = V * Matrix.diagonal lam
  have hlam : ∀ k : ZMod m, ∑ r : ZMod m, (Nat.choose m r.val : K) * ζ ^ (r * k).val = lam k := by
    intro k
    dsimp only [lam]
    have hbin := add_pow (ζ ^ k.val) (1 : K) m
    rw [add_comm] at hbin
    rw [Finset.sum_range_succ] at hbin
    simp only [one_pow, mul_one, Nat.choose_self, Nat.cast_one] at hbin
    have hzk : (ζ ^ k.val) ^ m = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
    rw [hzk] at hbin
    have hsum_eq : ∑ r : ZMod m, (Nat.choose m r.val : K) * ζ ^ (r * k).val =
        ∑ r ∈ Finset.range m, (ζ ^ k.val) ^ r * (Nat.choose m r : K) := by
      refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
      · intro r _; exact Finset.mem_range.mpr r.val_lt
      · intro a _ b _ h; exact ZMod.val_injective m h
      · intro r hr; refine ⟨(r : ZMod m), Finset.mem_univ _, ?_⟩
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]
      · intro r _
        rw [pow_zmod_mul hζm, mul_comm r.val k.val, pow_mul, mul_comm]
    rw [hsum_eq]
    linear_combination -hbin
  have hCV : C * V = V * Matrix.diagonal lam := by
    ext i k
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.of_apply, C, V]
    have hreidx : ∑ j : ZMod m, (Nat.choose m (j - i).val : K) * ζ ^ (j * k).val =
        ∑ r : ZMod m, (Nat.choose m r.val : K) * ζ ^ ((i + r) * k).val := by
      refine Finset.sum_bij (fun j _ => j - i) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => by linear_combination h)
        (fun r _ => ⟨i + r, Finset.mem_univ _, by ring⟩)
        (fun j _ => by congr 2; ring)
    rw [hreidx]
    have hfac : ∑ r : ZMod m, (Nat.choose m r.val : K) * ζ ^ ((i + r) * k).val =
        ζ ^ (i * k).val * ∑ r : ZMod m, (Nat.choose m r.val : K) * ζ ^ (r * k).val := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [add_mul, pow_zmod_add hζm]; ring
    rw [hfac, hlam k]
  -- 2. Show V.det ≠ 0 via V * Vinv = (m : K) • 1
  have hVV : V * Vinv = (m : K) • (1 : Matrix (ZMod m) (ZMod m) K) := by
    ext i k
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, mul_ite, mul_one, mul_zero, V, Vinv]
    have hrew : ∑ j : ZMod m, ζ ^ (i * j).val * ζ ^ (-(j * k)).val =
        ∑ j : ZMod m, (ζ ^ (i - k).val) ^ j.val := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← pow_zmod_add hζm, show i * j + -(j * k) = (i - k) * j by ring,
          pow_zmod_mul hζm, pow_mul]
    rw [hrew]
    by_cases hik : i = k
    · subst hik
      simp only [sub_self, ZMod.val_zero, pow_zero, one_pow, Finset.sum_const, Finset.card_univ,
        ZMod.card, nsmul_eq_mul, mul_one, ↓reduceIte]
    · rw [if_neg hik]
      have hne1 : ζ ^ (i - k).val ≠ 1 := by
        intro h1
        have hdvd := hprim.dvd_of_pow_eq_one (i - k).val h1
        have hlt := (i - k).val_lt
        have h0 : (i - k).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
        exact hik (sub_eq_zero.mp ((ZMod.val_eq_zero (i - k)).mp h0))
      have hgeom : (ζ ^ (i - k).val - 1) * ∑ j : ZMod m, (ζ ^ (i - k).val) ^ j.val = 0 := by
        have hsum_range : ∑ j : ZMod m, (ζ ^ (i - k).val) ^ j.val =
            ∑ j ∈ Finset.range m, (ζ ^ (i - k).val) ^ j := by
          refine Finset.sum_bij (fun j _ => j.val)
            (fun j _ => Finset.mem_range.mpr j.val_lt)
            (fun a _ b _ h => ZMod.val_injective m h)
            (fun r hr => ⟨(r : ZMod m), Finset.mem_univ _, by
              rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hr)]⟩)
            (fun _ _ => rfl)
        rw [hsum_range, mul_comm, geom_sum_mul]
        have hm1 : (ζ ^ (i - k).val) ^ m = 1 := by
          rw [← pow_mul, mul_comm, pow_mul, hζm, one_pow]
        rw [hm1, sub_self]
      exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne1)
  have hV_det_ne : V.det ≠ 0 := by
    intro h0
    have hd := congrArg Matrix.det hVV
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one,
        Fintype.card_eq_nat_card, Nat.card_zmod] at hd
    have hmK : (m : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne m)
    exact pow_ne_zero m hmK hd.symm
  have hdet_mul := congrArg Matrix.det hCV
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal] at hdet_mul
  exact mul_right_cancel₀ hV_det_ne (by linear_combination hdet_mul)

/-- Factorization `X^m - 1 = ∏ b : ZMod m, (X - ζ^b)` evaluated at any `y : K`. -/
private lemma pow_sub_one_eq_prod {K : Type*} [Field K] {m : ℕ} [NeZero m]
    {ζ : K} (hprim : IsPrimitiveRoot ζ m) (y : K) :
    y ^ m - 1 = ∏ b : ZMod m, (y - ζ ^ b.val) := by
  have hm : 0 < m := NeZero.pos m
  have hpoly : (Polynomial.X ^ m - 1 : Polynomial K) =
      ∏ b : ZMod m, (Polynomial.X - Polynomial.C (ζ ^ b.val)) := by
    have hroots : ∀ b : ZMod m, Polynomial.IsRoot (Polynomial.X ^ m - 1 : Polynomial K) (ζ ^ b.val) := by
      intro b
      rw [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_one, ← pow_mul, mul_comm b.val m, pow_mul, hprim.pow_eq_one, one_pow, sub_self]
    have hinj : Function.Injective (fun b : ZMod m => ζ ^ b.val) := by
      intro a b hab
      exact ZMod.val_injective m (hprim.injOn_pow
        (Finset.mem_coe.mpr (Finset.mem_range.mpr a.val_lt))
        (Finset.mem_coe.mpr (Finset.mem_range.mpr b.val_lt)) hab)
    have hdvd : (∏ b : ZMod m, (Polynomial.X - Polynomial.C (ζ ^ b.val))) ∣
        (Polynomial.X ^ m - 1 : Polynomial K) := by
      refine Finset.prod_dvd_of_coprime ?_ fun b _ => Polynomial.dvd_iff_isRoot.mpr (hroots b)
      intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C hinj hab
    rcases hdvd with ⟨q, hq⟩
    have hmonL : (Polynomial.X ^ m - 1 : Polynomial K).Monic := Polynomial.monic_X_pow_sub_C 1 (by omega)
    have hmonP : (∏ b : ZMod m, (Polynomial.X - Polynomial.C (ζ ^ b.val))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun b _ => Polynomial.monic_X_sub_C _
    have hdegL : (Polynomial.X ^ m - 1 : Polynomial K).natDegree = m := Polynomial.natDegree_X_pow_sub_C
    have hdegP : (∏ b : ZMod m, (Polynomial.X - Polynomial.C (ζ ^ b.val))).natDegree = m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ (fun b _ => Polynomial.monic_X_sub_C _)]
      simp_rw [Polynomial.natDegree_X_sub_C]
      simp
    have hq_ne : q ≠ 0 := by intro h; rw [h, mul_zero] at hq; exact hmonL.ne_zero hq
    have hdegq : q.natDegree = 0 := by
      have hdeg := congrArg Polynomial.natDegree hq
      rw [hdegL, Polynomial.natDegree_mul hmonP.ne_zero hq_ne, hdegP] at hdeg
      omega
    have hmonq : q.Monic := by
      have hlc := congrArg Polynomial.leadingCoeff hq
      rw [hmonL.leadingCoeff, Polynomial.leadingCoeff_mul, hmonP.leadingCoeff, one_mul] at hlc
      exact hlc.symm
    have hq1 : q = 1 := Polynomial.eq_one_of_monic_natDegree_zero hmonq hdegq
    rw [hq, hq1, mul_one]
  have hev := congrArg (Polynomial.eval y) hpoly
  simpa [Polynomial.eval_prod] using hev

/-- Case `3 ∣ n`: `wendtDet (2 * n) = 0`. -/
private lemma wendtDet_eq_zero_of_three_dvd {n : ℕ} (hn : 1 ≤ n) (h3 : 3 ∣ n) :
    wendtDet (2 * n) = 0 := by
  let m := 2 * n
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  haveI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let ζ : CyclotomicField m ℚ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hprim : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hdet := wendtDet_eq_prod (K := CyclotomicField m ℚ) (m := m) hprim
  rcases h3 with ⟨t, ht⟩
  let a : ZMod m := ((2 * t : ℕ) : ZMod m)
  have hzero_term : (1 + ζ ^ a.val) ^ m - 1 = 0 := by
    have ha_val : a.val = 2 * t := by
      dsimp only [a]
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [ha_val]
    let ω : CyclotomicField m ℚ := ζ ^ (2 * t)
    have hω3 : ω ^ 3 = 1 := by
      dsimp only [ω]
      rw [← pow_mul, show 2 * t * 3 = m by omega, hprim.pow_eq_one]
    have hω_ne1 : ω ≠ 1 := by
      intro h1
      have hdvd := hprim.dvd_of_pow_eq_one (2 * t) h1
      have hpos : 0 < 2 * t := by omega
      have hle := Nat.le_of_dvd hpos hdvd
      omega
    have hsum0 : ω ^ 2 + ω + 1 = 0 := by
      have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_ne1)
    have h1ω : 1 + ω = -ω ^ 2 := by linear_combination hsum0
    have hm6 : m = 6 * t := by omega
    have h6 : (-ω ^ 2) ^ 6 = (ω ^ 3) ^ 4 := by ring
    calc (1 + ω) ^ m - 1
        = (-ω ^ 2) ^ m - 1 := by rw [h1ω]
      _ = (-ω ^ 2) ^ (6 * t) - 1 := congrArg (fun k => (-ω ^ 2) ^ k - 1) hm6
      _ = ((-ω ^ 2) ^ 6) ^ t - 1 := by rw [pow_mul]
      _ = ((ω ^ 3) ^ 4) ^ t - 1 := by rw [h6]
      _ = 0 := by rw [hω3, one_pow, one_pow, sub_self]
  have hdet0 : (wendtDet m : CyclotomicField m ℚ) = 0 := by
    rw [hdet]
    exact Finset.prod_eq_zero (Finset.mem_univ a) hzero_term
  exact_mod_cast hdet0

/-- Case `¬ 3 ∣ n`: Galois-invariant 3-cycle orbit product shows `wendtDet (2 * n) = 3 * c ^ 3`
for some `c : ℤ`. -/
private lemma wendtDet_eq_three_mul_cube {n : ℕ} (hn : 1 ≤ n) (h3 : ¬ 3 ∣ n) :
    ∃ c : ℤ, wendtDet (2 * n) = 3 * c ^ 3 := by
  let m := 2 * n
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero (m : ℚ) := ⟨Nat.cast_ne_zero.mpr (by omega)⟩
  haveI : IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) :=
    CyclotomicField.isCyclotomicExtension m ℚ
  let ζ : CyclotomicField m ℚ := IsCyclotomicExtension.zeta m ℚ (CyclotomicField m ℚ)
  have hprim : IsPrimitiveRoot ζ m := IsCyclotomicExtension.zeta_spec m ℚ (CyclotomicField m ℚ)
  have hζm : ζ ^ m = 1 := hprim.pow_eq_one
  have hζn : ζ ^ ((n : ZMod m).val) = -1 := by
    have hnval : (n : ZMod m).val = n := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
    rw [hnval]
    have hsq : (ζ ^ n) ^ 2 = 1 := by
      rw [← pow_mul, show n * 2 = m by omega, hζm]
    have hne1 : ζ ^ n ≠ 1 := by
      intro h1
      have hdvd := hprim.dvd_of_pow_eq_one n h1
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    have hfac : (ζ ^ n - 1) * (ζ ^ n + 1) = 0 := by linear_combination hsq
    have h0 := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    linear_combination h0
  have hcop3 : Nat.Coprime 3 m := by
    have h1 : Nat.Coprime 3 2 := by decide
    have h2 : Nat.Coprime 3 n := (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr h3
    exact h1.mul_right h2
  -- Modular inverse d of 3 in ZMod m
  let u3 : (ZMod m)ˣ := ZMod.unitOfCoprime 3 hcop3
  let d : ZMod m := (u3⁻¹ : (ZMod m)ˣ)
  have h3d : (3 : ZMod m) * d = 1 := by
    have : (3 : ZMod m) = (u3 : ZMod m) := (ZMod.coe_unitOfCoprime 3 hcop3).symm
    rw [this]; exact Units.mul_inv u3
  have h2n : (2 : ZMod m) * (n : ZMod m) = 0 := by
    have h1 : ((2 * n : ℕ) : ZMod m) = 0 := ZMod.natCast_self m
    rw [Nat.cast_mul, Nat.cast_ofNat] at h1
    exact h1
  -- Order-3 permutation σ on ZMod m × ZMod m
  let σ : ZMod m × ZMod m → ZMod m × ZMod m := fun p => (p.2 + (n : ZMod m) - p.1, (n : ZMod m) - p.1)
  have hσ3 : ∀ p, σ (σ (σ p)) = p := by
    intro ⟨a, b⟩
    ext <;> dsimp only [σ] <;> ring
  have hfix_iff : ∀ p, σ p = p ↔ p = (0, (n : ZMod m)) := by
    intro ⟨a, b⟩
    constructor
    · intro hp
      have h1 : b + (n : ZMod m) - a = a := congrArg Prod.fst hp
      have h2 : (n : ZMod m) - a = b := congrArg Prod.snd hp
      have h3a : (3 : ZMod m) * a = 0 := by linear_combination h2n - h1 - h2
      have ha0 : a = 0 := by
        calc a = 1 * a := (one_mul a).symm
          _ = (d * 3) * a := by rw [mul_comm d 3, h3d]
          _ = d * ((3 : ZMod m) * a) := by ring
          _ = 0 := by rw [h3a, mul_zero]
      have hb : b = (n : ZMod m) := by linear_combination -h2 - ha0
      exact Prod.ext ha0 hb
    · intro h
      have ha : a = 0 := congrArg Prod.fst h
      have hb : b = (n : ZMod m) := congrArg Prod.snd h
      subst ha hb
      ext <;> dsimp only [σ]
      · linear_combination h2n
      · ring
  -- σ-invariant factor f(a, b) = (1 + ζ^a - ζ^b) * ζ^(-d * (a + b + n))
  let f : ZMod m × ZMod m → CyclotomicField m ℚ := fun p =>
    (1 + ζ ^ p.1.val - ζ ^ p.2.val) * ζ ^ ((-d * (p.1 + p.2 + (n : ZMod m))).val)
  have hf_inv : ∀ p, f (σ p) = f p := by
    intro ⟨a, b⟩
    dsimp only [f, σ]
    have hfactor : 1 + ζ ^ (b + (n : ZMod m) - a).val - ζ ^ ((n : ZMod m) - a).val =
        (1 + ζ ^ a.val - ζ ^ b.val) * ζ ^ (-a).val := by
      have ha_inv : ζ ^ (-a).val * ζ ^ a.val = 1 := by
        rw [← pow_zmod_add hζm, neg_add_cancel, ZMod.val_zero, pow_zero]
      have h1 : ζ ^ (b + (n : ZMod m) - a).val = -ζ ^ (-a).val * ζ ^ b.val := by
        rw [show b + (n : ZMod m) - a = (-a) + (n : ZMod m) + b by ring,
            pow_zmod_add hζm, pow_zmod_add hζm, hζn]
        ring
      have h2 : ζ ^ ((n : ZMod m) - a).val = -ζ ^ (-a).val := by
        rw [show (n : ZMod m) - a = (-a) + (n : ZMod m) by ring,
            pow_zmod_add hζm, hζn]
        ring
      rw [h1, h2]
      linear_combination -ha_inv
    rw [hfactor, mul_assoc, ← pow_zmod_add hζm]
    congr 2
    have hexp : -a + -d * (b + (n : ZMod m) - a + ((n : ZMod m) - a) + (n : ZMod m)) =
        -d * (a + b + (n : ZMod m)) := by
      linear_combination a * h3d - d * h2n
    rw [hexp]
  have hf_fix : f (0, (n : ZMod m)) = 3 := by
    dsimp only [f]
    rw [ZMod.val_zero, pow_zero, hζn, show (0 : ZMod m) + (n : ZMod m) + (n : ZMod m) = 0 by
      linear_combination h2n, mul_zero, ZMod.val_zero, pow_zero, mul_one]
    norm_num
  -- Product of f over all of ZMod m × ZMod m equals (wendtDet m : CyclotomicField m ℚ)!
  have hprod_all : ∏ p : ZMod m × ZMod m, f p = (wendtDet m : CyclotomicField m ℚ) := by
    rw [wendtDet_eq_prod (K := CyclotomicField m ℚ) (m := m) hprim]
    simp_rw [pow_sub_one_eq_prod hprim]
    rw [← Fintype.prod_prod_type']
    dsimp only [f]
    rw [Finset.prod_mul_distrib, prod_pow_zmod hζm]
    suffices hsum0 : ∑ p : ZMod m × ZMod m, (-d * (p.1 + p.2 + (n : ZMod m))) = 0 by
      rw [hsum0, ZMod.val_zero, pow_zero, mul_one]
    rw [← Finset.mul_sum]
    suffices hS : ∑ p : ZMod m × ZMod m, (p.1 + p.2 + (n : ZMod m)) = 0 by
      rw [hS, mul_zero]
    rw [Fintype.sum_prod_type]
    have hsum1 : ∑ a : ZMod m, ∑ b : ZMod m, (a + b + (n : ZMod m)) =
        (m : ZMod m) * (∑ a : ZMod m, a) + (m : ZMod m) * (∑ b : ZMod m, b) +
        (m : ZMod m) * (m : ZMod m) * (n : ZMod m) := by
      have h1 : ∀ a : ZMod m, ∑ b : ZMod m, (a + b + (n : ZMod m)) =
          (m : ZMod m) * a + (∑ b : ZMod m, b) + (m : ZMod m) * (n : ZMod m) := by
        intro a
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        simp [Finset.sum_const, ZMod.card, nsmul_eq_mul]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
      ring
    rw [hsum1, ZMod.natCast_self]
    ring
  -- Quotient of non-fixed points by the free order-3 action of σ!
  let P0 := {p : ZMod m × ZMod m // p ≠ (0, (n : ZMod m))}
  let σ0 : P0 → P0 := fun x => ⟨σ x.1, fun h => x.2 ((hfix_iff x.1).mp (by
    have h3x := hσ3 x.1
    rw [h, (hfix_iff _).mpr rfl, (hfix_iff _).mpr rfl] at h3x
    exact h.trans h3x))⟩
  have hσ0_3 : ∀ x : P0, σ0 (σ0 (σ0 x)) = x := fun x => Subtype.ext (hσ3 x.1)
  have hσ0_ne : ∀ x : P0, σ0 x ≠ x := fun x h => x.2 ((hfix_iff x.1).mp (congrArg Subtype.val h))
  let R : P0 → P0 → Prop := fun x y => y = x ∨ y = σ0 x ∨ y = σ0 (σ0 x)
  have hR_equiv : Equivalence R := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr (hσ0_3 x).symm)
      · exact Or.inr (Or.inl (hσ0_3 x).symm)
    · rintro x y z (rfl | rfl | rfl) (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hσ0_3 x)
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl (hσ0_3 x)
      · exact Or.inr (Or.inl (by rw [hσ0_3 x]))
  letI setoidP0 : Setoid P0 := ⟨R, hR_equiv⟩
  let Q := Quotient setoidP0
  classical
  let fq : Q → CyclotomicField m ℚ := Quotient.lift (fun x : P0 => f x.1) (by
    rintro x y (rfl | rfl | rfl)
    · rfl
    · exact (hf_inv x.1).symm
    · exact ((hf_inv (σ x.1)).trans (hf_inv x.1)).symm)
  let C : CyclotomicField m ℚ := ∏ q : Q, fq q
  -- Show 3 * C ^ 3 = (wendtDet m : CyclotomicField m ℚ)
  have hC3 : 3 * C ^ 3 = (wendtDet m : CyclotomicField m ℚ) := by
    rw [← hprod_all]
    have hsplit : ∏ p : ZMod m × ZMod m, f p = f (0, (n : ZMod m)) * ∏ x : P0, f x.1 := by
      rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ ((0 : ZMod m), (n : ZMod m)))]
      congr 1
      refine Finset.prod_bij (fun p hp => (⟨p, (Finset.mem_erase.mp hp).1⟩ : P0))
        (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => congrArg Subtype.val h)
        (fun x _ => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩, rfl⟩)
        (fun _ _ => rfl)
    rw [hsplit, hf_fix]
    congr 1
    dsimp only [C]
    rw [← Finset.prod_pow]
    -- Fiberwise product over Quotient.mk' : P0 → Q!
    rw [← Finset.prod_fiberwise_of_maps_to (g := Quotient.mk setoidP0) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
    refine Finset.prod_congr rfl fun q _ => ?_
    induction q using Quotient.ind with
    | _ x =>
      have hfib : Finset.univ.filter (fun y : P0 => Quotient.mk setoidP0 y = Quotient.mk setoidP0 x) =
          {x, σ0 x, σ0 (σ0 x)} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, Quotient.eq]
        constructor
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (hσ0_3 y).symm)
          · exact Or.inr (Or.inl (hσ0_3 y).symm)
        · rintro (rfl | rfl | rfl)
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (hσ0_3 x).symm)
          · exact Or.inr (Or.inl (hσ0_3 x).symm)
      rw [hfib]
      have hne1 : x ≠ σ0 x := (hσ0_ne x).symm
      have hne2 : x ≠ σ0 (σ0 x) := fun h => hσ0_ne x (by
        have h' := congrArg σ0 h
        rw [hσ0_3] at h'
        exact h')
      have hne3 : σ0 x ≠ σ0 (σ0 x) := (hσ0_ne (σ0 x)).symm
      rw [Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_insert (by simp [hne3]),
          Finset.prod_singleton]
      change (f x.1) ^ 3 = f x.1 * (f (σ x.1) * f (σ (σ x.1)))
      rw [hf_inv, hf_inv, hf_inv]
      ring
  -- Show C is fixed by every Galois automorphism g : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ!
  have hC_fixed : ∀ g : CyclotomicField m ℚ ≃ₐ[ℚ] CyclotomicField m ℚ, g C = C := by
    intro g
    -- g ζ is a primitive m-th root of unity, so g ζ = ζ ^ k for some k coprime to m
    have hgprim : IsPrimitiveRoot (g ζ) m := hprim.map_of_injective g.injective
    have hgpow : (g ζ) ^ m = 1 := hgprim.pow_eq_one
    obtain ⟨k, hkm, hgk⟩ := hprim.eq_pow_of_pow_eq_one hgpow
    have hkcop : Nat.Coprime k m := (hprim.pow_iff_coprime (by omega) k).mp (hgk ▸ hgprim)
    have hk_odd : Odd k := by
      have hcop2 : Nat.Coprime k 2 := hkcop.coprime_dvd_right ⟨n, rfl⟩
      exact Nat.coprime_two_right.mp hcop2
    let uk : (ZMod m)ˣ := ZMod.unitOfCoprime k hkcop
    have huk_val : (uk : ZMod m) = (k : ZMod m) := (ZMod.coe_unitOfCoprime k hkcop).symm
    have hkn : (uk : ZMod m) * (n : ZMod m) = (n : ZMod m) := by
      rw [huk_val]
      rcases hk_odd with ⟨r, rfl⟩
      push_cast
      linear_combination (r : ZMod m) * h2n
    -- Action of uk on ZMod m × ZMod m and P0
    have hg_pow : ∀ a : ZMod m, g (ζ ^ a.val) = ζ ^ ((uk : ZMod m) * a).val := by
      intro a
      rw [map_pow, ← hgk, ← pow_mul, ← pow_zmod_natCast hζm (k * a.val)]
      congr 2
      rw [huk_val, Nat.cast_mul, ZMod.natCast_zmod_val]
    have hg_f : ∀ p : ZMod m × ZMod m, g (f p) = f ((uk : ZMod m) * p.1, (uk : ZMod m) * p.2) := by
      intro ⟨a, b⟩
      dsimp only [f]
      rw [map_mul, map_sub, map_add, map_one, hg_pow a, hg_pow b, hg_pow]
      congr 2
      have : (uk : ZMod m) * (-d * (a + b + (n : ZMod m))) =
          -d * ((uk : ZMod m) * a + (uk : ZMod m) * b + (n : ZMod m)) := by
        linear_combination -d * hkn
      rw [this]
    -- Multiplication by uk induces a bijection on P0 and on Q!
    let actP0 : P0 → P0 := fun x =>
      ⟨((uk : ZMod m) * x.1.1, (uk : ZMod m) * x.1.2), by
        intro heq
        apply x.2
        have h1 : (uk : ZMod m) * x.1.1 = 0 := congrArg Prod.fst heq
        have h2 : (uk : ZMod m) * x.1.2 = (n : ZMod m) := congrArg Prod.snd heq
        have hx1 : x.1.1 = 0 := by
          calc x.1.1 = (uk⁻¹ : (ZMod m)ˣ) * ((uk : ZMod m) * x.1.1) := by
                rw [← mul_assoc]; simp
            _ = 0 := by rw [h1, mul_zero]
        have hx2 : x.1.2 = (n : ZMod m) := by
          calc x.1.2 = (uk⁻¹ : (ZMod m)ˣ) * ((uk : ZMod m) * x.1.2) := by
                rw [← mul_assoc]; simp
            _ = (uk⁻¹ : (ZMod m)ˣ) * ((uk : ZMod m) * (n : ZMod m)) := by rw [h2, hkn]
            _ = (n : ZMod m) := by rw [← mul_assoc]; simp
        exact Prod.ext hx1 hx2⟩
    have hact_σ : ∀ x : P0, actP0 (σ0 x) = σ0 (actP0 x) := by
      intro ⟨⟨a, b⟩, hx⟩
      apply Subtype.ext
      ext <;> dsimp only [actP0, σ0, σ]
      · linear_combination hkn
      · linear_combination hkn
    let actQ : Q → Q := Quotient.map' actP0 (by
      rintro x y (rfl | rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl (hact_σ x))
      · exact Or.inr (Or.inr (by rw [hact_σ, hact_σ])))
    have hactQ_bij : Function.Bijective actQ := by
      -- Inverse is given by uk⁻¹!
      have huk_inv_n : ((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * (n : ZMod m) = (n : ZMod m) := by
        calc ((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * (n : ZMod m)
            = ((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * ((uk : ZMod m) * (n : ZMod m)) := by rw [hkn]
          _ = (n : ZMod m) := by rw [← mul_assoc]; simp
      let invP0 : P0 → P0 := fun x =>
        ⟨(((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.1, ((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.2), by
          intro heq; apply x.2
          have h1 : (((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.1) = 0 := congrArg Prod.fst heq
          have h2 : (((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.2) = (n : ZMod m) := congrArg Prod.snd heq
          have hx1 : x.1.1 = 0 := by
            calc x.1.1 = (uk : ZMod m) * (((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.1) := by
                  rw [← mul_assoc]; simp
              _ = 0 := by rw [h1, mul_zero]
          have hx2 : x.1.2 = (n : ZMod m) := by
            calc x.1.2 = (uk : ZMod m) * (((uk⁻¹ : (ZMod m)ˣ) : ZMod m) * x.1.2) := by
                  rw [← mul_assoc]; simp
              _ = (n : ZMod m) := by rw [h2, hkn]
          exact Prod.ext hx1 hx2⟩
      have hinv_σ : ∀ x : P0, invP0 (σ0 x) = σ0 (invP0 x) := by
        intro ⟨⟨a, b⟩, hx⟩
        apply Subtype.ext
        ext <;> dsimp only [invP0, σ0, σ]
        · linear_combination huk_inv_n
        · linear_combination huk_inv_n
      let invQ : Q → Q := Quotient.map' invP0 (by
        rintro x y (rfl | rfl | rfl)
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (hinv_σ x))
        · exact Or.inr (Or.inr (by rw [hinv_σ, hinv_σ])))
      refine Function.bijective_iff_has_inverse.mpr ⟨invQ, ?_, ?_⟩
      · intro q; induction q using Quotient.ind with
        | _ x =>
          change Quotient.mk setoidP0 (invP0 (actP0 x)) = Quotient.mk setoidP0 x
          congr 1; apply Subtype.ext; ext <;> dsimp only [invP0, actP0] <;> simp [← mul_assoc]
      · intro q; induction q using Quotient.ind with
        | _ x =>
          change Quotient.mk setoidP0 (actP0 (invP0 x)) = Quotient.mk setoidP0 x
          congr 1; apply Subtype.ext; ext <;> dsimp only [invP0, actP0] <;> simp [← mul_assoc]
    dsimp only [C]
    rw [map_prod]
    have hgfq : ∀ q : Q, g (fq q) = fq (actQ q) := fun q => by
      induction q using Quotient.ind with
      | _ x => exact hg_f x.1
    simp_rw [hgfq]
    exact Fintype.prod_bijective actQ hactQ_bij _ _ (fun _ => rfl)
  -- By Galois theory, C lies in the image of ℚ → CyclotomicField m ℚ!
  have : IsGalois ℚ (CyclotomicField m ℚ) := IsCyclotomicExtension.isGalois {m} ℚ (CyclotomicField m ℚ)
  have hC_rat : C ∈ Set.range (algebraMap ℚ (CyclotomicField m ℚ)) :=
    (IsGalois.mem_range_algebraMap_iff_fixed C).mpr hC_fixed
  rcases hC_rat with ⟨q, hq⟩
  have hq3_K : algebraMap ℚ (CyclotomicField m ℚ) (3 * q ^ 3) =
      algebraMap ℚ (CyclotomicField m ℚ) (wendtDet m : ℚ) := by
    rw [map_mul, map_pow, map_ofNat, hq, hC3]
    simp
  have hq3 : 3 * q ^ 3 = (wendtDet m : ℚ) := (algebraMap ℚ (CyclotomicField m ℚ)).injective hq3_K
  -- Clear denominator of q: 3 * q.num^3 = wendtDet m * q.den^3, so q.den^3 ∣ 3, hence q.den = 1!
  have hdQ : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hmulQ : 3 * (q.num : ℚ) ^ 3 = (wendtDet m : ℚ) * (q.den : ℚ) ^ 3 := by
    have h1 := hq3
    rw [← Rat.num_div_den q] at h1
    field_simp at h1
    linarith
  have hmulZ : 3 * q.num ^ 3 = wendtDet m * (q.den : ℤ) ^ 3 := by exact_mod_cast hmulQ
  have hdvd3 : q.den ^ 3 ∣ 3 := by
    have h1 : (q.den : ℤ) ^ 3 ∣ 3 * q.num ^ 3 := ⟨wendtDet m, by linarith⟩
    have hnat : q.den ^ 3 ∣ 3 * q.num.natAbs ^ 3 := by
      rw [← Int.natAbs_dvd_natAbs] at h1
      simpa [Int.natAbs_mul, Int.natAbs_pow] using h1
    have hcop : Nat.Coprime (q.den ^ 3) (q.num.natAbs ^ 3) := (q.reduced.symm).pow 3 3
    exact hcop.dvd_of_dvd_mul_right hnat
  have hden1 : q.den = 1 := by
    have hle : q.den ^ 3 ≤ 3 := Nat.le_of_dvd (by omega) hdvd3
    have hpos : 1 ≤ q.den := Nat.pos_of_ne_zero q.den_nz
    by_contra hne
    have h2 : 2 ≤ q.den := by omega
    have : 8 ≤ q.den ^ 3 := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ q.den ^ 3 := Nat.pow_le_pow_left h2 3
    omega
  refine ⟨q.num, ?_⟩
  rw [hden1, Nat.cast_one, one_pow, mul_one] at hmulZ
  exact hmulZ.symm

theorem solve :
    ∀ n : ℕ, 1 ≤ n →
      (3 : ℤ) ∣ wendtDet (2 * n) ∧ ∃ c : ℤ, -wendtDet (2 * n) / 3 = c ^ 3 := by
  intro n hn
  by_cases h3 : 3 ∣ n
  · rw [wendtDet_eq_zero_of_three_dvd hn h3]
    exact ⟨dvd_zero 3, 0, by norm_num⟩
  · obtain ⟨c, hc⟩ := wendtDet_eq_three_mul_cube hn h3
    rw [hc]
    refine ⟨⟨c ^ 3, rfl⟩, -c, ?_⟩
    have : -(3 * c ^ 3) = 3 * (-c) ^ 3 := by ring
    rw [this, Int.mul_ediv_cancel_left _ (by omega)]

end OMA.A215616Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a215616.main :=
  OMA.A215616Proof.solve
