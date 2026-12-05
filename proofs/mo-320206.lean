import OMAStatements.S_mo_320206
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Basic

namespace OMA_mo_320206

open Polynomial Matrix

/-! ### Helper: basic ZMod p and primitive root facts -/

private lemma half_sq_inj {p m : ℕ} [Fact p.Prime] (hp : p = 4 * m + 1) :
    Function.Injective (fun j : Fin (2 * m + 1) => ((j : ℕ) : ZMod p) ^ 2) := by
  intro i j hij
  have h0 : (((i : ℕ) : ZMod p) - ((j : ℕ) : ZMod p)) *
      (((i : ℕ) : ZMod p) + ((j : ℕ) : ZMod p)) = 0 := by
    linear_combination hij
  rcases mul_eq_zero.mp h0 with hsub | hadd
  · have heq : ((i : ℕ) : ZMod p) = ((j : ℕ) : ZMod p) := sub_eq_zero.mp hsub
    have h1 := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
    exact Fin.ext h1
  · have hcast : (((i.val + j.val : ℕ) : ZMod p)) = 0 := by
      push_cast; exact hadd
    have hdvd : p ∣ i.val + j.val := (ZMod.natCast_eq_zero_iff _ _).mp hcast
    have hlt : i.val + j.val < p := by omega
    have hzero : i.val + j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Fin.ext (by omega)

private lemma exists_prim_root (p m : ℕ) [hp : Fact p.Prime] (hp4 : p = 4 * m + 1) :
    ∃ g : (ZMod p)ˣ,
      (∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < 4 * m ∧ g ^ k = u) ∧
      orderOf g = 4 * m ∧
      (g : ZMod p) ^ (2 * m) = -1 ∧
      quadraticChar (ZMod p) (g : ZMod p) = -1 := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hcard : Nat.card (ZMod p)ˣ = 4 * m := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient, Nat.totient_prime hp.out]
    omega
  have hord : orderOf g = 4 * m := by
    rw [← hcard]
    exact orderOf_eq_card_of_forall_mem_zpowers hg
  have hm_pos : 0 < m := by
    have := hp.out.two_le
    omega
  have hcov : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < 4 * m ∧ g ^ k = u := by
    intro u
    obtain ⟨k, hk⟩ := mem_powers_iff_mem_zpowers.mpr (hg u)
    dsimp only at hk
    refine ⟨k % (4 * m), Nat.mod_lt _ (by omega), ?_⟩
    rw [← hord, pow_mod_orderOf, hk]
  have hpow4m : g ^ (4 * m) = 1 := by rw [← hord, pow_orderOf_eq_one]
  have hpow4m_val : (g : ZMod p) ^ (4 * m) = 1 := by
    have h := congr_arg Units.val hpow4m
    simpa using h
  have hpow2m_ne : g ^ (2 * m) ≠ 1 := by
    intro h1
    have hdvd : orderOf g ∣ 2 * m := orderOf_dvd_of_pow_eq_one h1
    rw [hord] at hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hpow2m : (g : ZMod p) ^ (2 * m) = -1 := by
    have hsq : ((g : ZMod p) ^ (2 * m)) ^ 2 = 1 := by
      rw [← pow_mul, show 2 * m * 2 = 4 * m by omega, hpow4m_val]
    have hne : (g : ZMod p) ^ (2 * m) ≠ 1 := by
      intro h; apply hpow2m_ne; ext; simpa using h
    have hmul : ((g : ZMod p) ^ (2 * m) - 1) * ((g : ZMod p) ^ (2 * m) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hmul with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · exact eq_neg_of_add_eq_zero_left h2
  have hchi_g : quadraticChar (ZMod p) (g : ZMod p) = -1 := by
    rcases quadraticChar_dichotomy g.ne_zero with h1 | hm1
    · exfalso
      obtain ⟨u, hu⟩ := (quadraticChar_one_iff_isSquare g.ne_zero).mp h1
      have hu0 : u ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hu; exact g.ne_zero hu
      have h1' : (g : ZMod p) ^ (2 * m) = u ^ (4 * m) := by
        rw [hu, ← sq, ← pow_mul, show 2 * (2 * m) = 4 * m by omega]
      have h2' : u ^ (4 * m) = 1 := by
        have hcard' : u ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hu0
        rwa [show p - 1 = 4 * m by omega] at hcard'
      rw [h2'] at h1'
      have hneg : (-1 : ZMod p) = 1 := hpow2m.symm.trans h1'
      have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
        push_cast; linear_combination -hneg
      have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
      have := Nat.le_of_dvd (by norm_num) h2dvd
      omega
    · exact hm1
  exact ⟨g, hcov, hord, hpow2m, hchi_g⟩

/-! ### Part 1: Column permutation invariance `|T d₁ p| = |T d₂ p|` -/

private lemma abs_T_eq_of_nonresidue {p m : ℕ} [hp : Fact p.Prime] (hp4 : p = 4 * m + 1)
    {d₁ d₂ : ℤ} (h1 : legendreSym p d₁ = -1) (h2 : legendreSym p d₂ = -1) :
    |OMA.S_mo_320206.T d₁ p| = |OMA.S_mo_320206.T d₂ p| := by
  have hd2_ne : (d₂ : ZMod p) ≠ 0 := by
    intro h0
    have : legendreSym p d₂ = 0 := by rw [legendreSym.eq_zero_iff]; exact h0
    omega
  have hprod : quadraticChar (ZMod p) ((d₁ : ZMod p) * (d₂ : ZMod p)⁻¹) = 1 := by
    have hq1 : quadraticChar (ZMod p) (d₁ : ZMod p) = -1 := h1
    have hq2 : quadraticChar (ZMod p) (d₂ : ZMod p) = -1 := h2
    have hinv : quadraticChar (ZMod p) (d₂ : ZMod p)⁻¹ = -1 := by
      have hmul : quadraticChar (ZMod p) ((d₂ : ZMod p) * (d₂ : ZMod p)⁻¹) = 1 := by
        rw [mul_inv_cancel₀ hd2_ne, map_one]
      rw [map_mul, hq2] at hmul
      omega
    rw [map_mul, hq1, hinv]; norm_num
  have hsq : IsSquare ((d₁ : ZMod p) * (d₂ : ZMod p)⁻¹) := by
    have hne : (d₁ : ZMod p) * (d₂ : ZMod p)⁻¹ ≠ 0 := by
      intro h0
      rw [h0, MulChar.map_zero] at hprod
      omega
    exact (quadraticChar_one_iff_isSquare hne).mp hprod
  obtain ⟨c, hc⟩ := hsq
  have hd1_eq : (d₁ : ZMod p) = (d₂ : ZMod p) * c ^ 2 := by
    have h := congr_arg (· * (d₂ : ZMod p)) hc
    simp only [inv_mul_cancel_right₀ hd2_ne] at h
    rw [h]; ring
  have hc_ne : c ≠ 0 := by
    intro h0
    rw [h0, zero_pow two_ne_zero, mul_zero] at hd1_eq
    have : legendreSym p d₁ = 0 := by rw [legendreSym.eq_zero_iff]; exact hd1_eq
    omega
  have hhalf : (p - 1) / 2 = 2 * m := by omega
  let f : Fin ((p - 1) / 2 + 1) → Fin ((p - 1) / 2 + 1) := fun j =>
    let r := (c * ((j : ℕ) : ZMod p)).val
    if hr : r ≤ (p - 1) / 2 then ⟨r, by omega⟩ else ⟨p - r, by
      have hlt : r < p := ZMod.val_lt _
      omega⟩
  have hf_sq : ∀ j, ((f j : ℕ) : ZMod p) ^ 2 = c ^ 2 * ((j : ℕ) : ZMod p) ^ 2 := by
    intro j
    dsimp only [f]
    set r := (c * ((j : ℕ) : ZMod p)).val
    split_ifs with hr
    · have hcast : (r : ZMod p) = c * ((j : ℕ) : ZMod p) := ZMod.natCast_zmod_val _
      rw [hcast]; ring
    · have hlt : r < p := ZMod.val_lt _
      have hcast : ((p - r : ℕ) : ZMod p) = -(c * ((j : ℕ) : ZMod p)) := by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast]; ring
  have hf_inj : Function.Injective f := by
    intro j₁ j₂ hfeq
    have hsq_eq : ((f j₁ : ℕ) : ZMod p) ^ 2 = ((f j₂ : ℕ) : ZMod p) ^ 2 := by rw [hfeq]
    rw [hf_sq, hf_sq] at hsq_eq
    have hj_sq : ((j₁ : ℕ) : ZMod p) ^ 2 = ((j₂ : ℕ) : ZMod p) ^ 2 :=
      mul_left_cancel₀ (pow_ne_zero 2 hc_ne) hsq_eq
    let e : Fin ((p - 1) / 2 + 1) ≃ Fin (2 * m + 1) := finCongr (by omega)
    have hinj := half_sq_inj hp4 (a₁ := e j₁) (a₂ := e j₂) (by simpa [e] using hj_sq)
    exact e.injective hinj
  let σ : Equiv.Perm (Fin ((p - 1) / 2 + 1)) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  let M1 : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
    Matrix.of fun i j => legendreSym p (((i : ℕ) : ℤ) ^ 2 + d₁ * ((j : ℕ) : ℤ) ^ 2)
  let M2 : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
    Matrix.of fun i j => legendreSym p (((i : ℕ) : ℤ) ^ 2 + d₂ * ((j : ℕ) : ℤ) ^ 2)
  have hM : M1 = M2.submatrix id σ := by
    ext i j
    change quadraticChar (ZMod p) ((((i : ℕ) : ℤ) ^ 2 + d₁ * ((j : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
      quadraticChar (ZMod p) ((((i : ℕ) : ℤ) ^ 2 + d₂ * ((σ j : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p)
    congr 1
    push_cast
    rw [hd1_eq]
    have hσ : ((σ j : ℕ) : ZMod p) ^ 2 = c ^ 2 * ((j : ℕ) : ZMod p) ^ 2 := hf_sq j
    rw [hσ]; ring
  have hdet : M1.det = (Equiv.Perm.sign σ : ℤ) * M2.det := by
    rw [hM, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute,
      Matrix.det_transpose]
    simp
  change |M1.det| = |M2.det|
  rw [hdet, abs_mul]
  have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [hsign, one_mul]

/-! ### Part 2: Vandermonde factorization mod `p` ⇒ `T d p ≠ 0` -/

private lemma T_ne_zero {p m : ℕ} [hp : Fact p.Prime] (hp4 : p = 4 * m + 1)
    {d : ℤ} (hd : legendreSym p d = -1) : OMA.S_mo_320206.T d p ≠ 0 := by
  intro hzero
  have hmod : ((OMA.S_mo_320206.T d p : ℤ) : ZMod p) = 0 := by rw [hzero]; simp
  let e : Fin ((p - 1) / 2 + 1) ≃ Fin (2 * m + 1) := finCongr (by omega)
  let M0 : Matrix (Fin ((p - 1) / 2 + 1)) (Fin ((p - 1) / 2 + 1)) ℤ :=
    Matrix.of fun i j => legendreSym p (((i : ℕ) : ℤ) ^ 2 + d * ((j : ℕ) : ℤ) ^ 2)
  let M : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod p) :=
    Matrix.of fun i j => ((legendreSym p (((i : ℕ) : ℤ) ^ 2 + d * ((j : ℕ) : ℤ) ^ 2) : ℤ) : ZMod p)
  have hMdet : M.det = 0 := by
    have hmap : (M0.map (Int.castRingHom (ZMod p))).det = ((M0.det : ℤ) : ZMod p) := by
      simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom (ZMod p)).map_det M0).symm
    have h2 : M = (M0.map (Int.castRingHom (ZMod p))).submatrix e.symm e.symm := by
      ext i j; simp [M, M0, e]
    rw [h2, Matrix.det_submatrix_equiv_self, hmap]
    exact hmod
  let v : Fin (2 * m + 1) → ZMod p := fun i => ((i : ℕ) : ZMod p) ^ 2
  let V : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod p) := Matrix.vandermonde v
  let A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod p) := V.submatrix id Fin.rev
  let D : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod p) :=
    Matrix.diagonal fun r : Fin (2 * m + 1) =>
      (((2 * m).choose r.val : ℕ) : ZMod p) * (d : ZMod p) ^ r.val
  have hMfact : M = A * D * V.transpose := by
    rw [Matrix.mul_assoc]
    ext i j
    rw [Matrix.mul_apply]
    simp only [M, Matrix.of_apply, D, Matrix.diagonal_mul,
      Matrix.transpose_apply, A, V, Matrix.submatrix_apply, id_eq, Matrix.vandermonde_apply, v]
    rw [legendreSym.eq_pow, show p / 2 = 2 * m by omega]
    push_cast
    rw [add_comm, add_pow, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hrev : (Fin.rev r).val = 2 * m - r.val := by simp [Fin.rev]
    rw [hrev, mul_pow]
    ring
  have hV_ne : V.det ≠ 0 := Matrix.det_vandermonde_ne_zero_iff.mpr (half_sq_inj hp4)
  have hA_ne : A.det ≠ 0 := by
    have h : A = V.submatrix id Fin.revPerm := rfl
    rw [h, ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
    refine mul_ne_zero ?_ hV_ne
    rcases Int.units_eq_one_or (Equiv.Perm.sign Fin.revPerm) with h1 | h1 <;> rw [h1]
    · simp only [Units.val_one, Int.cast_one]; exact one_ne_zero
    · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
      exact neg_ne_zero.mpr one_ne_zero
  have hd_ne : (d : ZMod p) ≠ 0 := by
    intro h0
    have : legendreSym p d = 0 := by rw [legendreSym.eq_zero_iff]; exact h0
    omega
  have hD_ne : D.det ≠ 0 := by
    rw [Matrix.det_diagonal, Finset.prod_ne_zero_iff]
    intro r _
    refine mul_ne_zero ?_ (pow_ne_zero r.val hd_ne)
    intro hc0
    have hdvd : p ∣ (2 * m).choose r.val := (ZMod.natCast_eq_zero_iff _ _).mp hc0
    have hfac : (2 * m).choose r.val ∣ (2 * m).factorial := by
      refine ⟨r.val.factorial * (2 * m - r.val).factorial, ?_⟩
      have h := Nat.choose_mul_factorial_mul_factorial (show r.val ≤ 2 * m by omega)
      linarith
    have hpfac : p ∣ (2 * m).factorial := hdvd.trans hfac
    have hp_dvd_fac : ∀ n : ℕ, p ∣ n.factorial → p ≤ n := by
      intro n
      induction n with
      | zero => intro h; have := Nat.le_of_dvd Nat.one_pos h; have := hp.out.two_le; omega
      | succ n ih =>
        intro h
        rw [Nat.factorial_succ] at h
        rcases hp.out.dvd_mul.mp h with h1 | h2
        · exact Nat.le_of_dvd (Nat.succ_pos n) h1
        · exact (ih h2).trans (Nat.le_succ n)
    have hle : p ≤ 2 * m := hp_dvd_fac (2 * m) hpfac
    omega
  have hdet_ne : M.det ≠ 0 := by
    rw [hMfact, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hA_ne hD_ne) hV_ne
  exact hdet_ne hMdet

/-! ### Part 3: Roots of unity `zeta m = exp(i π / m)` and Chebyshev polynomials -/

private noncomputable def zeta (m : ℕ) : ℂ :=
  Complex.exp (Real.pi * Complex.I / (m : ℝ))

private lemma zeta_pow_eq (m k : ℕ) :
    zeta m ^ k = Complex.exp ((k : ℝ) * Real.pi * Complex.I / (m : ℝ)) := by
  unfold zeta
  rw [← Complex.exp_nat_mul]
  congr 1; push_cast; ring

private lemma zeta_pow_m {m : ℕ} (hm : 0 < m) : zeta m ^ m = -1 := by
  rw [zeta_pow_eq]
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have harg : ((m : ℂ) * Real.pi * Complex.I / (m : ℂ)) = Real.pi * Complex.I := by
    field_simp
  rw [show ((m : ℝ) * Real.pi * Complex.I / (m : ℝ) : ℂ) = Real.pi * Complex.I by
    push_cast; exact harg, Complex.exp_pi_mul_I]

private lemma zeta_pow_two_m {m : ℕ} (hm : 0 < m) : zeta m ^ (2 * m) = 1 := by
  rw [mul_comm, pow_mul, zeta_pow_m hm]; norm_num

private lemma zeta_pow_mod {m : ℕ} (hm : 0 < m) (N : ℕ) :
    zeta m ^ N = zeta m ^ (N % (2 * m)) := by
  conv_lhs => rw [← Nat.div_add_mod N (2 * m)]
  rw [pow_add, pow_mul, zeta_pow_two_m hm, one_pow, one_mul]

private lemma zeta_pow_inj {m : ℕ} (hm : 0 < m) :
    Function.Injective (fun j : Fin (2 * m) => zeta m ^ j.val) := by
  intro a b hab
  dsimp only at hab
  rw [zeta_pow_eq, zeta_pow_eq, Complex.exp_eq_exp_iff_exists_int] at hab
  obtain ⟨k, hk⟩ := hab
  have hre := congr_arg Complex.im hk
  simp at hre
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have heq : (a.val : ℝ) - (b.val : ℝ) = (k : ℝ) * (2 * (m : ℝ)) := by
    have h1 : (a.val : ℝ) * Real.pi / (m : ℝ) = (b.val : ℝ) * Real.pi / (m : ℝ) + (k : ℝ) * (2 * Real.pi) := by
      linarith
    field_simp [hpi, hm0] at h1
    linarith
  have hk0 : k = 0 := by
    have hlt1 : -((2 * m : ℕ) : ℝ) < (a.val : ℝ) - (b.val : ℝ) := by
      have : (b.val : ℝ) < (2 * m : ℕ) := by exact_mod_cast b.isLt
      have : (0 : ℝ) ≤ (a.val : ℝ) := Nat.cast_nonneg _
      linarith
    have hlt2 : (a.val : ℝ) - (b.val : ℝ) < ((2 * m : ℕ) : ℝ) := by
      have : (a.val : ℝ) < (2 * m : ℕ) := by exact_mod_cast a.isLt
      have : (0 : ℝ) ≤ (b.val : ℝ) := Nat.cast_nonneg _
      linarith
    push_cast at hlt1 hlt2
    rw [heq] at hlt1 hlt2
    have hm_pos : (0 : ℝ) < 2 * (m : ℝ) := by exact_mod_cast (by omega : 0 < 2 * m)
    have hk_gt : (-1 : ℝ) < (k : ℝ) := by nlinarith
    have hk_lt : (k : ℝ) < 1 := by nlinarith
    have hk1 : (-1 : ℤ) < k := by exact_mod_cast hk_gt
    have hk2 : k < (1 : ℤ) := by exact_mod_cast hk_lt
    omega
  rw [hk0] at heq
  simp only [Int.cast_zero, zero_mul, sub_eq_zero] at heq
  exact Fin.ext (by exact_mod_cast heq)

private lemma zeta_pow_ne_of_lt {m i j : ℕ} (hm : 0 < m) (hi : i < 2 * m) (hj : j < 2 * m)
    (hij : i ≠ j) : zeta m ^ i ≠ zeta m ^ j := by
  intro h
  have h1 : (fun k : Fin (2 * m) => zeta m ^ k.val) ⟨i, hi⟩ =
      (fun k : Fin (2 * m) => zeta m ^ k.val) ⟨j, hj⟩ := h
  have h2 := zeta_pow_inj hm h1
  simp only [Fin.mk.injEq] at h2
  exact hij h2

private lemma geom_sum_zeta {m : ℕ} (hm : 0 < m) {j : ℕ} (hj1 : 1 ≤ j) (hj2 : j < 2 * m) :
    ∑ k ∈ Finset.range (2 * m), (zeta m ^ j) ^ k = 0 := by
  have hne : zeta m ^ j ≠ 1 := by
    have h := zeta_pow_ne_of_lt hm hj2 (by omega : 0 < 2 * m) (by omega)
    simpa using h
  have hmul : (∑ k ∈ Finset.range (2 * m), (zeta m ^ j) ^ k) * (zeta m ^ j - 1) =
      (zeta m ^ j) ^ (2 * m) - 1 := geom_sum_mul (zeta m ^ j) (2 * m)
  rw [← pow_mul, mul_comm j (2 * m), pow_mul, zeta_pow_two_m hm, one_pow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne)

private lemma prod_zeta_sub_one {m : ℕ} (hm : 0 < m) :
    ∏ j ∈ Finset.Ico 1 m, ((zeta m ^ j - 1) * (zeta m ^ (2 * m - j) - 1)) = (m : ℂ) := by
  have hpoly_eq : (X : Polynomial ℂ) ^ (2 * m) - 1 =
      ∏ j : Fin (2 * m), (X - C (zeta m ^ j.val)) := by
    have hdiv : (∏ j : Fin (2 * m), (X - C (zeta m ^ j.val))) ∣ ((X : Polynomial ℂ) ^ (2 * m) - 1) := by
      refine Finset.prod_dvd_of_coprime ?_ ?_
      · intro a _ b _ hab
        exact Polynomial.pairwise_coprime_X_sub_C (zeta_pow_inj hm) hab
      · intro j _
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, eval_sub, eval_pow, eval_X, eval_one]
        rw [← pow_mul, mul_comm j.val (2 * m), pow_mul, zeta_pow_two_m hm, one_pow, sub_self]
    have hmon1 : ((X : Polynomial ℂ) ^ (2 * m) - 1).Monic :=
      monic_X_pow_sub_C 1 (by omega)
    have hmon2 : (∏ j : Fin (2 * m), (X - C (zeta m ^ j.val))).Monic :=
      Polynomial.monic_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _
    have hdeg1 : ((X : Polynomial ℂ) ^ (2 * m) - 1).natDegree = 2 * m :=
      natDegree_X_pow_sub_C
    have hdeg2 : (∏ j : Fin (2 * m), (X - C (zeta m ^ j.val))).natDegree = 2 * m := by
      rw [Polynomial.natDegree_prod_of_monic _ _ fun j _ => Polynomial.monic_X_sub_C _]
      simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one]
    obtain ⟨r, hr⟩ := hdiv
    have hr0 : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact hmon1.ne_zero hr
    have hr_deg : r.natDegree = 0 := by
      have := congr_arg Polynomial.natDegree hr
      rw [hdeg1, Polynomial.natDegree_mul hmon2.ne_zero hr0, hdeg2] at this
      omega
    have hr_mon : r.Monic := by
      have := congr_arg Polynomial.leadingCoeff hr
      rw [hmon1.leadingCoeff, Polynomial.leadingCoeff_mul, hmon2.leadingCoeff, one_mul] at this
      exact this.symm
    have hr1 : r = 1 := Polynomial.eq_one_of_monic_natDegree_zero hr_mon hr_deg
    rw [hr, hr1, mul_one]
  have hfactor : (X : Polynomial ℂ) ^ (2 * m) - 1 = (X - 1) * ∑ k ∈ Finset.range (2 * m), X ^ k := by
    rw [mul_comm (X - 1)]; exact (geom_sum_mul (X : Polynomial ℂ) (2 * m)).symm
  have hprod_split : (∏ j : Fin (2 * m), (X - C (zeta m ^ j.val))) =
      (X - 1) * ∏ j ∈ Finset.Ico 1 (2 * m), (X - C (zeta m ^ j)) := by
    rw [Fin.prod_univ_eq_prod_range (fun j => (X - C (zeta m ^ j)))]
    have h1 := (Finset.prod_range_mul_prod_Ico (fun j => (X - C (zeta m ^ j))) (show 1 ≤ 2 * m by omega)).symm
    simpa [map_one] using h1
  have hcancel : (∑ k ∈ Finset.range (2 * m), (X : Polynomial ℂ) ^ k) =
      ∏ j ∈ Finset.Ico 1 (2 * m), (X - C (zeta m ^ j)) := by
    have hne : (X : Polynomial ℂ) - 1 ≠ 0 := by
      simpa [map_one] using Polynomial.X_sub_C_ne_zero (1 : ℂ)
    apply mul_left_cancel₀ hne
    rw [← hfactor, hpoly_eq, hprod_split]
  have heval := congr_arg (Polynomial.eval (1 : ℂ)) hcancel
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one, eval_prod, eval_sub, eval_C] at heval
  have hsplit_all : ∏ j ∈ Finset.Ico 1 (2 * m), (1 - zeta m ^ j) =
      (1 - zeta m ^ m) * ∏ j ∈ Finset.Ico 1 m, ((1 - zeta m ^ j) * (1 - zeta m ^ (2 * m - j))) := by
    have h1 : Finset.Ico 1 (2 * m) = Finset.Ico 1 m ∪ ({m} ∪ Finset.Ico (m + 1) (2 * m)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [h1, Finset.prod_union, Finset.prod_union, Finset.prod_singleton]
    · have hpair : ∏ j ∈ Finset.Ico (m + 1) (2 * m), (1 - zeta m ^ j) =
          ∏ j ∈ Finset.Ico 1 m, (1 - zeta m ^ (2 * m - j)) := by
        refine Finset.prod_bij (fun j _ => 2 * m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b' hb' hab; rw [Finset.mem_Ico] at ha hb'; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨2 * m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [show 2 * m - (2 * m - j) = j by omega]
      rw [hpair, Finset.prod_mul_distrib]; ring
    · rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hk1 hk2; omega
  rw [hsplit_all, zeta_pow_m hm] at heval
  have hsign_pair : ∏ j ∈ Finset.Ico 1 m, ((1 - zeta m ^ j) * (1 - zeta m ^ (2 * m - j))) =
      ∏ j ∈ Finset.Ico 1 m, ((zeta m ^ j - 1) * (zeta m ^ (2 * m - j) - 1)) :=
    Finset.prod_congr rfl fun j _ => by ring
  rw [hsign_pair] at heval
  push_cast at heval
  linear_combination -heval / 2

private noncomputable def chebU : ℕ → Polynomial ℤ
  | 0 => 1
  | 1 => X
  | k + 2 => X * chebU (k + 1) - chebU k

private noncomputable def chebQ : ℕ → Polynomial ℤ
  | 0 => 2
  | 1 => X
  | k + 2 => X * chebQ (k + 1) - chebQ k

private lemma chebU_monic_deg (k : ℕ) : (chebU k).Monic ∧ (chebU k).natDegree = k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => exact ⟨monic_one, natDegree_one⟩
    | 1 => exact ⟨monic_X, natDegree_X⟩
    | k + 2 =>
      obtain ⟨hm1, hd1⟩ := ih (k + 1) (by omega)
      obtain ⟨hm0, hd0⟩ := ih k (by omega)
      have hX : (X * chebU (k + 1)).Monic := monic_X.mul hm1
      have hXd : (X * chebU (k + 1)).natDegree = k + 2 := by
        rw [natDegree_mul X_ne_zero hm1.ne_zero, natDegree_X, hd1]; ring
      have hlt : (chebU k).degree < (X * chebU (k + 1)).degree := by
        rw [degree_eq_natDegree hm0.ne_zero, degree_eq_natDegree hX.ne_zero, hd0, hXd]
        exact_mod_cast (by omega : k < k + 2)
      refine ⟨?_, ?_⟩
      · simpa [chebU] using hX.sub_of_left hlt
      · change (X * chebU (k + 1) - chebU k).natDegree = k + 2
        rw [natDegree_sub_eq_left_of_natDegree_lt (by omega : (chebU k).natDegree < (X * chebU (k + 1)).natDegree), hXd]

private lemma chebU_aeval (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    (z - z⁻¹) * aeval (z + z⁻¹) (chebU k) = z ^ (k + 1) - z⁻¹ ^ (k + 1) := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp [chebU]
    | 1 => simp only [chebU, aeval_X]; ring
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebU, map_sub, map_mul, aeval_X]
      calc
        (z - z⁻¹) * ((z + z⁻¹) * aeval (z + z⁻¹) (chebU (k + 1)) - aeval (z + z⁻¹) (chebU k))
          = (z + z⁻¹) * ((z - z⁻¹) * aeval (z + z⁻¹) (chebU (k + 1))) -
              (z - z⁻¹) * aeval (z + z⁻¹) (chebU k) := by ring
        _ = (z + z⁻¹) * (z ^ (k + 2) - z⁻¹ ^ (k + 2)) - (z ^ (k + 1) - z⁻¹ ^ (k + 1)) := by
            rw [h1, h0]
        _ = z ^ (k + 3) - z⁻¹ ^ (k + 3) := by
            have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
            have h1' : z⁻¹ * z ^ (k + 2) = z ^ (k + 1) := by
              rw [pow_succ', ← mul_assoc, mul_comm z⁻¹ z, hzz, one_mul]
            have h2' : z * z⁻¹ ^ (k + 2) = z⁻¹ ^ (k + 1) := by
              rw [pow_succ', ← mul_assoc, hzz, one_mul]
            linear_combination h1' - h2'

private lemma chebQ_aeval (k : ℕ) (z : ℂ) (hz : z ≠ 0) :
    aeval (z + z⁻¹) (chebQ k) = z ^ k + z⁻¹ ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k with
    | 0 => simp only [chebQ, map_ofNat, pow_zero]; ring
    | 1 => simp only [chebQ, aeval_X, pow_one]
    | k + 2 =>
      have h1 := ih (k + 1) (by omega)
      have h0 := ih k (by omega)
      simp only [chebQ, map_sub, map_mul, aeval_X, h1, h0]
      have hzz : z * z⁻¹ = 1 := mul_inv_cancel₀ hz
      have h1' : z⁻¹ * z ^ (k + 1) = z ^ k := by
        rw [pow_succ', ← mul_assoc, mul_comm z⁻¹ z, hzz, one_mul]
      have h2' : z * z⁻¹ ^ (k + 1) = z⁻¹ ^ k := by
        rw [pow_succ', ← mul_assoc, hzz, one_mul]
      linear_combination h1' + h2'

private lemma chebU_root_and_mid {m j : ℕ} (hm : 2 ≤ m) (hj1 : 1 ≤ j) (hjm : j < m) :
    let z := zeta m ^ j
    aeval (z + z⁻¹) (chebU (m - 1)) = 0 ∧
    z ^ m = -aeval (z + z⁻¹) (chebU (m - 2)) := by
  intro z
  have hm0 : 0 < m := by omega
  have hz_ne : z ≠ 0 := pow_ne_zero j (Complex.exp_ne_zero _)
  have hz_inv : z⁻¹ = zeta m ^ (2 * m - j) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [z]
    rw [← pow_add, show j + (2 * m - j) = 2 * m by omega, zeta_pow_two_m hm0]
  have hzm : z ^ m = (-1 : ℂ) ^ j := by
    dsimp only [z]
    rw [← pow_mul, mul_comm, pow_mul, zeta_pow_m hm0]
  have hz_ne_inv : z - z⁻¹ ≠ 0 := by
    intro h0
    have heq : zeta m ^ j = zeta m ^ (2 * m - j) := by
      have : z = z⁻¹ := sub_eq_zero.mp h0
      rwa [hz_inv] at this
    exact zeta_pow_ne_of_lt hm0 (by omega) (by omega) (by omega) heq
  have hU_zero : aeval (z + z⁻¹) (chebU (m - 1)) = 0 := by
    have h := chebU_aeval (m - 1) z hz_ne
    rw [show m - 1 + 1 = m by omega] at h
    have hinv_m : z⁻¹ ^ m = z ^ m := by
      rw [inv_pow, hzm]
      rcases Nat.even_or_odd j with ⟨r, hr⟩ | ⟨r, hr⟩
      · have h1 : (-1 : ℂ) ^ j = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
        rw [h1, inv_one]
      · have h1 : (-1 : ℂ) ^ j = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
        rw [h1, inv_neg, inv_one]
    rw [hinv_m, sub_self] at h
    exact (mul_eq_zero.mp h).resolve_left hz_ne_inv
  have hmid : z ^ m = -aeval (z + z⁻¹) (chebU (m - 2)) := by
    have h1 := chebU_aeval (m - 2) z hz_ne
    rw [show m - 2 + 1 = m - 1 by omega] at h1
    have hzm_inv : z⁻¹ ^ (m - 1) = z ^ m * z := by
      have hmul : z⁻¹ ^ (m - 1) * z ^ (m - 1) = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hz_ne, one_pow]
      have hmul2 : z ^ m * z * z ^ (m - 1) = 1 := by
        rw [mul_assoc, ← pow_succ', show m - 1 + 1 = m by omega, ← pow_add,
          show m + m = 2 * m by omega]
        dsimp only [z]
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_two_m hm0, one_pow]
      exact mul_right_cancel₀ (pow_ne_zero _ hz_ne) (hmul.trans hmul2.symm)
    have hzm_pos : z ^ (m - 1) = z ^ m * z⁻¹ := by
      have hsub : z ^ m * z⁻¹ = z ^ (m - 1) := by
        conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
        rw [mul_assoc, mul_inv_cancel₀ hz_ne, mul_one]
      exact hsub.symm
    rw [hzm_pos, hzm_inv] at h1
    have h2 : (z - z⁻¹) * (z ^ m + aeval (z + z⁻¹) (chebU (m - 2))) = 0 := by
      linear_combination h1
    have h3 : z ^ m + aeval (z + z⁻¹) (chebU (m - 2)) = 0 :=
      (mul_eq_zero.mp h2).resolve_left hz_ne_inv
    exact eq_neg_of_add_eq_zero_left h3
  exact ⟨hU_zero, hmid⟩

private lemma prod_aeval_eq_int_det {d : ℕ} (hd : 0 < d) (P R : Polynomial ℤ)
    (hP_monic : P.Monic) (hP_deg : P.natDegree = d)
    (u : Fin d → ℂ) (hu_inj : Function.Injective u)
    (hu_root : ∀ j : Fin d, aeval (u j) P = 0) :
    ∃ q : ℤ, ∏ j : Fin d, aeval (u j) R = (q : ℂ) := by
  let Cmat : Matrix (Fin d) (Fin d) ℤ := Matrix.of fun i j =>
    if h : i.val + 1 < d then (if j.val = i.val + 1 then 1 else 0)
    else -P.coeff j.val
  let V : Matrix (Fin d) (Fin d) ℂ := (Matrix.vandermonde u).transpose
  have hCV : (Cmat.map (Int.castRingHom ℂ)) * V = V * Matrix.diagonal u := by
    ext i j
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom,
      V, Matrix.transpose_apply, Matrix.vandermonde_apply, Cmat, Matrix.of_apply]
    split_ifs with hi
    · let i1 : Fin d := ⟨i.val + 1, hi⟩
      rw [Finset.sum_eq_single i1]
      · simp [i1, pow_succ]
      · intro k _ hk
        have hne : k.val ≠ i.val + 1 := fun h => hk (Fin.ext h)
        simp [hne]
      · intro h; exact absurd (Finset.mem_univ i1) h
    · have hid : i.val = d - 1 := by omega
      have hroot := hu_root j
      have hlc : P.coeff d = 1 := hP_deg ▸ hP_monic.coeff_natDegree
      rw [aeval_eq_sum_range, hP_deg, Finset.sum_range_succ, hlc, one_smul,
        ← Fin.sum_univ_eq_sum_range] at hroot
      have hsum : ∑ k : Fin d, (-(P.coeff k.val) : ℂ) * u j ^ k.val = u j ^ d := by
        simp only [neg_mul, Finset.sum_neg_distrib]
        have hroot' : (∑ k : Fin d, (P.coeff k.val : ℂ) * u j ^ k.val) + u j ^ d = 0 := by
          simpa [zsmul_eq_mul] using hroot
        linear_combination -hroot'
      simp only [Int.cast_neg]
      rw [hsum, hid, ← pow_succ, show d - 1 + 1 = d by omega]
  have hpow : ∀ k : ℕ, ((Cmat ^ k).map (Int.castRingHom ℂ)) * V =
      V * Matrix.diagonal (fun j => u j ^ k) := by
    intro k
    induction k with
    | zero => simp [Matrix.diagonal_one]
    | succ k ih =>
      rw [pow_succ', Matrix.map_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc, hCV,
        Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
      congr 1; ext j; simp [pow_succ']
  have hR_mat : ((aeval Cmat R).map (Int.castRingHom ℂ)) * V =
      V * Matrix.diagonal (fun j => aeval (u j) R) := by
    refine Polynomial.induction_on' R ?_ ?_
    · intro p q hp hq
      have hadd : ((aeval Cmat p + aeval Cmat q).map (Int.castRingHom ℂ)) =
          (aeval Cmat p).map (Int.castRingHom ℂ) + (aeval Cmat q).map (Int.castRingHom ℂ) := by
        ext i j; simp
      rw [map_add, hadd, Matrix.add_mul, hp, hq, ← Matrix.mul_add]
      congr 1; ext i j
      simp [Matrix.diagonal_apply]
      split_ifs <;> simp
    · intro k a
      simp only [aeval_monomial, Matrix.map_mul]
      rw [Matrix.mul_assoc, hpow k]
      ext i j
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.intCast_apply]
      ring
  have hV_det : V.det ≠ 0 := by
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hu_inj
  have hdet_eq : ((aeval Cmat R).det : ℂ) * V.det = V.det * ∏ j : Fin d, aeval (u j) R := by
    have h := congr_arg Matrix.det hR_mat
    have hmap : ((aeval Cmat R).map (Int.castRingHom ℂ)).det = ((aeval Cmat R).det : ℂ) := by
      simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom ℂ).map_det (aeval Cmat R)).symm
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hmap] at h
    exact h
  refine ⟨(aeval Cmat R).det, ?_⟩
  exact mul_left_cancel₀ hV_det (by linear_combination -hdet_eq)

/-! ### Part 4: DFT Diagonalization of `T(gZ, p)` -/

private lemma det_dft_eq {p m : ℕ} [hp : Fact p.Prime] (hp4 : p = 4 * m + 1)
    (g : (ZMod p)ˣ) (hg_ord : orderOf g = 4 * m)
    (hg_chi : quadraticChar (ZMod p) (g : ZMod p) = -1)
    (hc_sum_zero : ∑ k ∈ Finset.range (2 * m), quadraticChar (ZMod p) ((g : ZMod p) ^ (2 * k) + (g : ZMod p)) = 0) :
    let gZ : ℤ := ((g : ZMod p).val : ℤ)
    let c : ℕ → ℤ := fun k => quadraticChar (ZMod p) ((g : ZMod p) ^ (2 * k) + (g : ZMod p))
    let F : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (2 * m), (c k : ℂ) * z ^ k
    (OMA.S_mo_320206.T gZ p : ℂ) =
      (2 * m : ℂ) * ∏ j ∈ Finset.Ico 1 (2 * m), F (zeta m ^ j) := by
  intro gZ c F
  have hm_pos : 0 < m := by have := hp.out.two_le; omega
  let χ := quadraticChar (ZMod p)
  have h4m : (g : ZMod p) ^ (4 * m) = 1 := by
    have : g ^ (4 * m) = 1 := by rw [← hg_ord, pow_orderOf_eq_one]
    simpa using congr_arg Units.val this
  have hchi_pow : ∀ k : ℕ, χ ((g : ZMod p) ^ k) = (-1 : ℤ) ^ k := fun k => by
    rw [map_pow, hg_chi]
  have hc_per : ∀ k, c (k + 2 * m) = c k := fun k => by
    dsimp only [c]; congr 1
    rw [mul_add, pow_add, show 2 * (2 * m) = 4 * m by omega, h4m, mul_one]
  have hc_mod : ∀ k, c (k % (2 * m)) = c k := fun k => by
    have hdiv := Nat.div_add_mod k (2 * m)
    conv_rhs => rw [← hdiv, add_comm]
    induction (k / (2 * m)) with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hc_per, ih]
  have hgZ_cast : (gZ : ZMod p) = (g : ZMod p) := by
    dsimp only [gZ]; exact_mod_cast ZMod.natCast_zmod_val (g : ZMod p)
  let e_opt : Option (Fin (2 * m)) → Fin ((p - 1) / 2 + 1) := fun o =>
    match o with
    | none => ⟨0, by omega⟩
    | some k =>
      let r := ((g : ZMod p) ^ k.val).val
      if hr : r ≤ (p - 1) / 2 then ⟨r, by omega⟩ else ⟨p - r, by
        have hlt : r < p := ZMod.val_lt _
        omega⟩
  have he_sq : ∀ k : Fin (2 * m), ((e_opt (some k) : ℕ) : ZMod p) ^ 2 = (g : ZMod p) ^ (2 * k.val) := by
    intro k
    dsimp only [e_opt]
    set r := ((g : ZMod p) ^ k.val).val
    split_ifs with hr
    · have hcast : (r : ZMod p) = (g : ZMod p) ^ k.val := ZMod.natCast_zmod_val _
      rw [hcast, ← pow_mul, mul_comm]
    · have hlt : r < p := ZMod.val_lt _
      have hcast : ((p - r : ℕ) : ZMod p) = -((g : ZMod p) ^ k.val) := by
        rw [Nat.cast_sub hlt.le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
      rw [hcast, neg_sq, ← pow_mul, mul_comm]
  have he_inj : Function.Injective e_opt := by
    intro o1 o2 ho
    cases o1 with
    | none =>
      cases o2 with
      | none => rfl
      | some k =>
        exfalso
        have hsq := he_sq k
        rw [← ho] at hsq
        simp only [e_opt, Nat.cast_zero, zero_pow two_ne_zero] at hsq
        exact pow_ne_zero (2 * k.val) g.ne_zero hsq.symm
    | some k1 =>
      cases o2 with
      | none =>
        exfalso
        have hsq := he_sq k1
        rw [ho] at hsq
        simp only [e_opt, Nat.cast_zero, zero_pow two_ne_zero] at hsq
        exact pow_ne_zero (2 * k1.val) g.ne_zero hsq.symm
      | some k2 =>
        congr 1
        have hsq : (g : ZMod p) ^ (2 * k1.val) = (g : ZMod p) ^ (2 * k2.val) := by
          rw [← he_sq k1, ← he_sq k2, ho]
        have hU : g ^ (2 * k1.val) = g ^ (2 * k2.val) := by ext; simpa using hsq
        have hmod : 2 * k1.val ≡ 2 * k2.val [MOD orderOf g] := pow_eq_pow_iff_modEq.mp hU
        rw [hg_ord] at hmod
        rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hmod
        exact Fin.ext (by omega)
  let σ_opt : Option (Fin (2 * m)) ≃ Fin ((p - 1) / 2 + 1) :=
    Equiv.ofBijective e_opt ((Fintype.bijective_iff_injective_and_card e_opt).mpr
      ⟨he_inj, by simp; omega⟩)
  let M' : Matrix (Option (Fin (2 * m))) (Option (Fin (2 * m))) ℤ := Matrix.of fun o1 o2 =>
    match o1, o2 with
    | none, none => 0
    | none, some _ => -1
    | some _, none => 1
    | some a, some b => c ((a.val + 2 * m - b.val) % (2 * m))
  have hT_eq_M' : OMA.S_mo_320206.T gZ p = M'.det := by
    unfold OMA.S_mo_320206.T
    rw [← Matrix.det_submatrix_equiv_self σ_opt]
    congr 1
    ext o1 o2
    simp only [Matrix.submatrix_apply, Matrix.of_apply, M', σ_opt, Equiv.ofBijective_apply]
    cases o1 with
    | none =>
      cases o2 with
      | none =>
        show χ ((((e_opt none : ℕ) : ℤ) ^ 2 + gZ * ((e_opt none : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) = 0
        simp [e_opt, MulChar.map_zero]
      | some b =>
        show χ ((((e_opt none : ℕ) : ℤ) ^ 2 + gZ * ((e_opt (some b) : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) = -1
        push_cast
        rw [he_sq b, hgZ_cast]
        simp only [e_opt, Nat.cast_zero, zero_pow two_ne_zero, zero_add]
        rw [map_mul, hg_chi, hchi_pow]
        simp [pow_mul]
    | some a =>
      cases o2 with
      | none =>
        show χ ((((e_opt (some a) : ℕ) : ℤ) ^ 2 + gZ * ((e_opt none : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) = 1
        push_cast
        rw [he_sq a]
        simp only [e_opt, Nat.cast_zero, zero_pow two_ne_zero, mul_zero, add_zero]
        rw [hchi_pow]
        simp [pow_mul]
      | some b =>
        show χ ((((e_opt (some a) : ℕ) : ℤ) ^ 2 + gZ * ((e_opt (some b) : ℕ) : ℤ) ^ 2 : ℤ) : ZMod p) =
          c ((a.val + 2 * m - b.val) % (2 * m))
        push_cast
        rw [he_sq a, he_sq b, hgZ_cast, hc_mod]
        dsimp only [c]
        have hfac : (g : ZMod p) ^ (2 * a.val) + (g : ZMod p) * (g : ZMod p) ^ (2 * b.val) =
            (g : ZMod p) ^ (2 * b.val) * ((g : ZMod p) ^ (2 * (a.val + 2 * m - b.val)) + (g : ZMod p)) := by
          rw [mul_add, ← pow_add, show 2 * b.val + 2 * (a.val + 2 * m - b.val) = 2 * a.val + 4 * m by omega,
            pow_add, h4m, mul_one, mul_comm (g : ZMod p)]
        rw [hfac, map_mul, hchi_pow]
        have hp1 : (-1 : ℤ) ^ (2 * b.val) = 1 := by rw [pow_mul]; norm_num
        rw [hp1, one_mul]
  let W : Matrix (Option (Fin (2 * m))) (Option (Fin (2 * m))) ℂ := Matrix.of fun o1 o2 =>
    match o1, o2 with
    | none, none => 1
    | none, some _ => 0
    | some _, none => 0
    | some a, some j => (zeta m ^ (2 * m - a.val)) ^ j.val
  let B : Matrix (Option (Fin (2 * m))) (Option (Fin (2 * m))) ℂ := Matrix.of fun o1 o2 =>
    match o1, o2 with
    | none, none => 0
    | none, some j => if j.val = 0 then -(2 * m : ℂ) else 0
    | some i, none => if i.val = 0 then 1 else 0
    | some i, some j => if i = j ∧ j.val ≠ 0 then F (zeta m ^ j.val) else 0
  have hMW_eq_WB : (M'.map (Int.castRingHom ℂ)) * W = W * B := by
    ext o1 o2
    simp only [Matrix.mul_apply, Matrix.map_apply, Int.coe_castRingHom, M', W, B, Matrix.of_apply,
      Fintype.sum_option]
    cases o1 with
    | none =>
      cases o2 with
      | none => simp
      | some j =>
        simp only [Int.cast_zero, Int.cast_neg, Int.cast_one, zero_mul, one_mul, mul_zero,
          zero_add, Finset.sum_const_zero, add_zero]
        split_ifs with hj0
        · simp [hj0]
        · have hj1 : 1 ≤ j.val := by omega
          have hsum_eq : ∑ x : Fin (2 * m), (-1 : ℂ) * (zeta m ^ (2 * m - x.val)) ^ j.val =
              - ∑ k ∈ Finset.range (2 * m), (zeta m ^ j.val) ^ k := by
            rw [← Finset.mul_sum, neg_one_mul]
            congr 1
            refine Finset.sum_bij (fun (x : Fin (2 * m)) _ => (2 * m - x.val) % (2 * m)) ?_ ?_ ?_ ?_
            · intro x _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
            · intro a _ b _ hab
              by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
              · exact Fin.ext (by omega)
              · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
              · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hab; omega
              · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
                exact Fin.ext (by omega)
            · intro k hk
              rw [Finset.mem_range] at hk
              by_cases hk0 : k = 0
              · refine ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [hk0]⟩
              · refine ⟨⟨2 * m - k, by omega⟩, Finset.mem_univ _, ?_⟩
                simp only [show 2 * m - (2 * m - k) = k by omega, Nat.mod_eq_of_lt hk]
            · intro x _
              rw [← pow_mul, mul_comm (2 * m - x.val) j.val, pow_mul]
              by_cases hx0 : x.val = 0
              · rw [hx0, Nat.sub_zero, Nat.mod_self, pow_zero, ← pow_mul, mul_comm j.val (2 * m),
                  pow_mul, zeta_pow_two_m hm_pos, one_pow]
              · rw [Nat.mod_eq_of_lt (by omega)]
          rw [hsum_eq, geom_sum_zeta hm_pos hj1 j.isLt, neg_zero]
    | some a =>
      cases o2 with
      | none =>
        simp only [Int.cast_one, mul_one, mul_zero, add_zero, zero_add, Finset.sum_const_zero]
        rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin (2 * m))]
        · simp
        · intro k _ hk
          have : k.val ≠ 0 := fun h => hk (Fin.ext h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ _) h
      | some j =>
        simp only [Int.cast_one, mul_zero, zero_mul, zero_add]
        have hRHS : ∑ x : Fin (2 * m), (zeta m ^ (2 * m - a.val)) ^ x.val *
            (if x = j ∧ j.val ≠ 0 then F (zeta m ^ j.val) else 0) =
            (zeta m ^ (2 * m - a.val)) ^ j.val * F (zeta m ^ j.val) := by
          by_cases hj0 : j.val = 0
          · simp only [hj0, ne_eq, not_true_eq_false, and_false, ↓reduceIte, mul_zero,
              Finset.sum_const_zero, pow_zero, one_mul, F]
            have : ∑ k ∈ Finset.range (2 * m), (c k : ℂ) = 0 := by exact_mod_cast hc_sum_zero
            symm; simpa using this
          · rw [Finset.sum_eq_single j]
            · simp [hj0]
            · intro k _ hk; simp [hk]
            · intro h; exact absurd (Finset.mem_univ j) h
        rw [hRHS]
        dsimp only [F]
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun (b : Fin (2 * m)) _ => (a.val + 2 * m - b.val) % (2 * m)) ?_ ?_ ?_ ?_
        · intro b _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
        · intro b1 _ b2 _ hb
          have h1 : (a.val + 2 * m - b1.val) % (2 * m) = (a.val + 2 * m - b2.val) % (2 * m) := hb
          by_cases hle1 : b1.val ≤ a.val <;> by_cases hle2 : b2.val ≤ a.val
          · rw [show (a.val + 2 * m - b1.val) % (2 * m) = a.val - b1.val by
                have : a.val + 2 * m - b1.val = (a.val - b1.val) + 2 * m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              show (a.val + 2 * m - b2.val) % (2 * m) = a.val - b2.val by
                have : a.val + 2 * m - b2.val = (a.val - b2.val) + 2 * m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at h1
            exact Fin.ext (by omega)
          · rw [show (a.val + 2 * m - b1.val) % (2 * m) = a.val - b1.val by
                have : a.val + 2 * m - b1.val = (a.val - b1.val) + 2 * m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)],
              Nat.mod_eq_of_lt (by omega)] at h1
            omega
          · rw [Nat.mod_eq_of_lt (by omega),
              show (a.val + 2 * m - b2.val) % (2 * m) = a.val - b2.val by
                have : a.val + 2 * m - b2.val = (a.val - b2.val) + 2 * m := by omega
                rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]] at h1
            omega
          · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
            exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨(a.val + 2 * m - k) % (2 * m), Nat.mod_lt _ (by omega)⟩, Finset.mem_univ _, ?_⟩
          dsimp only
          by_cases hka : k ≤ a.val
          · have hb : (a.val + 2 * m - k) % (2 * m) = a.val - k := by
              have : a.val + 2 * m - k = (a.val - k) + 2 * m := by omega
              rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
            rw [hb]
            have : a.val + 2 * m - (a.val - k) = k + 2 * m := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
          · have hb : (a.val + 2 * m - k) % (2 * m) = a.val + 2 * m - k := Nat.mod_eq_of_lt (by omega)
            rw [hb]
            have : a.val + 2 * m - (a.val + 2 * m - k) = k := by omega
            rw [this, Nat.mod_eq_of_lt hk]
        · intro b _
          set k := (a.val + 2 * m - b.val) % (2 * m)
          have hpow_eq : (zeta m ^ (2 * m - b.val)) ^ j.val =
              (zeta m ^ (2 * m - a.val)) ^ j.val * (zeta m ^ j.val) ^ k := by
            rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
            have hmod : ((2 * m - a.val) * j.val + j.val * k) % (2 * m) = ((2 * m - b.val) * j.val) % (2 * m) := by
              have hk_mod : k % (2 * m) = (a.val + 2 * m - b.val) % (2 * m) := Nat.mod_mod _ _
              have h1 : (2 * m - a.val + k) % (2 * m) = (2 * m - b.val) % (2 * m) := by
                rw [Nat.add_mod, hk_mod, ← Nat.add_mod]
                have : 2 * m - a.val + (a.val + 2 * m - b.val) = (2 * m - b.val) + 2 * m := by omega
                rw [this, Nat.add_mod_right]
              have h2 : (2 * m - a.val) * j.val + j.val * k = (2 * m - a.val + k) * j.val := by ring
              rw [h2, Nat.mul_mod, h1, ← Nat.mul_mod]
            rw [zeta_pow_mod hm_pos ((2 * m - b.val) * j.val),
              zeta_pow_mod hm_pos ((2 * m - a.val) * j.val + j.val * k), hmod]
          rw [hpow_eq]; ring
  let eOpt : Fin (2 * m + 1) ≃ Option (Fin (2 * m)) :=
    { toFun := fun i => if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
      invFun := fun o => match o with | none => ⟨0, by omega⟩ | some k => ⟨k.val + 1, by omega⟩
      left_inv := fun i => by
        by_cases h : i.val = 0
        · simp [h]; exact Fin.ext h.symm
        · simp [h]; exact Fin.ext (by dsimp; omega)
      right_inv := fun o => by cases o <;> simp }
  have hW_det : W.det ≠ 0 := by
    rw [← Matrix.det_submatrix_equiv_self eOpt, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (0 : Fin (2 * m + 1))]
    · have hsub : (W.submatrix eOpt eOpt).submatrix Fin.succ Fin.succ =
          Matrix.vandermonde (fun a : Fin (2 * m) => zeta m ^ (2 * m - a.val)) := by
        ext a j
        simp [eOpt, W, Matrix.vandermonde_apply]
      have h00 : (W.submatrix eOpt eOpt) 0 0 = 1 := by simp [eOpt, W]
      rw [h00, Fin.succAbove_zero, hsub]
      simp only [Fin.val_zero, pow_zero, one_mul]
      rw [Matrix.det_vandermonde_ne_zero_iff]
      intro a b hab
      have h1 : zeta m ^ ((2 * m - a.val) % (2 * m)) = zeta m ^ ((2 * m - b.val) % (2 * m)) := by
        rw [← zeta_pow_mod hm_pos, ← zeta_pow_mod hm_pos]; exact hab
      have h2 : (fun k : Fin (2 * m) => zeta m ^ k.val) ⟨(2 * m - a.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ =
          (fun k : Fin (2 * m) => zeta m ^ k.val) ⟨(2 * m - b.val) % (2 * m), Nat.mod_lt _ (by omega)⟩ := h1
      have hinj := zeta_pow_inj hm_pos h2
      simp only [Fin.mk.injEq] at hinj
      by_cases ha0 : a.val = 0 <;> by_cases hb0 : b.val = 0
      · exact Fin.ext (by omega)
      · rw [ha0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hinj; omega
      · rw [hb0, Nat.sub_zero, Nat.mod_self, Nat.mod_eq_of_lt (by omega)] at hinj; omega
      · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hinj
        exact Fin.ext (by omega)
    · intro j _ hj
      simp [eOpt, hj, W]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hB_det : B.det = (2 * m : ℂ) * ∏ j ∈ Finset.Ico 1 (2 * m), F (zeta m ^ j) := by
    rw [← Matrix.det_submatrix_equiv_self eOpt, Matrix.det_succ_row_zero]
    rw [Finset.sum_eq_single (⟨1, by omega⟩ : Fin (2 * m + 1))]
    · have h01 : (B.submatrix eOpt eOpt) 0 ⟨1, by omega⟩ = -(2 * m : ℂ) := by simp [eOpt, B]
      rw [h01]
      set S := (B.submatrix eOpt eOpt).submatrix Fin.succ (Fin.succAbove ⟨1, by omega⟩)
      have hS_det : S.det = ∏ j ∈ Finset.Ico 1 (2 * m), F (zeta m ^ j) := by
        let e2m : Fin ((2 * m - 1) + 1) ≃ Fin (2 * m) := finCongr (by omega)
        rw [← Matrix.det_transpose, ← Matrix.det_submatrix_equiv_self e2m, Matrix.det_succ_row_zero]
        rw [Finset.sum_eq_single (0 : Fin ((2 * m - 1) + 1))]
        · have h0_above : (Fin.succAbove (⟨1, by omega⟩ : Fin (2 * m + 1)) (e2m 0)) = 0 := by
            apply Fin.ext
            rw [Fin.succAbove_of_castSucc_lt]
            · simp [e2m]
            · simp [Fin.lt_def, e2m]
          have hS00 : (S.transpose.submatrix e2m e2m) 0 0 = 1 := by
            simp only [S, Matrix.submatrix_apply, Matrix.transpose_apply, h0_above]
            simp [eOpt, B, e2m]
          have hdiag : (S.transpose.submatrix e2m e2m).submatrix Fin.succ Fin.succ =
              Matrix.diagonal (fun k : Fin (2 * m - 1) => F (zeta m ^ (k.val + 1))) := by
            ext i j
            simp only [S, Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
              eOpt, Equiv.coe_fn_mk, B, Matrix.of_apply]
            have hi_val : (Fin.succ (e2m (Fin.succ j))).val = j.val + 2 := by simp [e2m]
            have hj_val : ((Fin.succAbove (⟨1, by omega⟩ : Fin (2 * m + 1))) (e2m (Fin.succ i))).val = i.val + 2 := by
              rw [Fin.succAbove_of_le_castSucc]
              · simp [e2m]
              · simp [Fin.le_iff_val_le_val, e2m]
            simp only [hi_val, hj_val, show i.val + 2 ≠ 0 by omega, show j.val + 2 ≠ 0 by omega,
              ↓reduceDIte, show i.val + 2 - 1 = i.val + 1 by omega,
              show j.val + 2 - 1 = j.val + 1 by omega, show i.val + 1 ≠ 0 by omega, ne_eq,
              not_false_eq_true, and_true, Fin.mk.injEq]
            by_cases hij : i = j
            · subst hij; simp
            · have hne : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
              simp [hij, hne]
          rw [hS00, Fin.succAbove_zero, hdiag, Matrix.det_diagonal]
          simp only [Fin.val_zero, pow_zero, one_mul]
          refine Finset.prod_bij (fun (k : Fin (2 * m - 1)) _ => k.val + 1) ?_ ?_ ?_ ?_
          · intro k _; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
          · intro a _ b _ hab; exact Fin.ext (by omega)
          · intro j hj
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp hj
            exact ⟨⟨j - 1, by omega⟩, Finset.mem_univ _, by dsimp; omega⟩
          · intro _ _; rfl
        · intro i _ hi
          have h0_above : (Fin.succAbove (⟨1, by omega⟩ : Fin (2 * m + 1)) (e2m 0)) = 0 := by
            apply Fin.ext
            rw [Fin.succAbove_of_castSucc_lt]
            · simp [e2m]
            · simp [Fin.lt_def, e2m]
          have hS0i : (S.transpose.submatrix e2m e2m) 0 i = 0 := by
            simp only [S, Matrix.submatrix_apply, Matrix.transpose_apply, h0_above]
            simp [eOpt, B, e2m, hi]
          rw [hS0i, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hS_det]; simp
    · intro j _ hj
      have hj_ne1 : j.val ≠ 1 := fun h => hj (Fin.ext h)
      have h0j : (B.submatrix eOpt eOpt) 0 j = 0 := by
        simp only [Matrix.submatrix_apply, eOpt, Equiv.coe_fn_mk, Fin.val_zero, ↓reduceDIte, B,
          Matrix.of_apply]
        by_cases hj0 : j.val = 0
        · simp [hj0]
        · have hj_sub : j.val - 1 ≠ 0 := by omega
          simp [hj0, hj_sub]
      rw [h0j, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hT_eq_M']
  have h := congr_arg Matrix.det hMW_eq_WB
  have hmap : (M'.map (Int.castRingHom ℂ)).det = (M'.det : ℂ) := by
    simpa [RingHom.mapMatrix_apply] using ((Int.castRingHom ℂ).map_det M').symm
  rw [Matrix.det_mul, Matrix.det_mul, hmap, hB_det] at h
  exact mul_right_cancel₀ hW_det (by simpa [mul_comm] using h)

/-! ### Part 5: Circulant Polynomial Factorization `T(gZ, p) = 2^(2m-1) F(-1) (m q)^2` -/

private lemma circulant_factor_eq {m : ℕ} (hm_pos : 0 < m) (c : ℕ → ℤ) (Tval : ℤ)
    (hc_per : ∀ k, c (k + 2 * m) = c k)
    (hc_pm1 : ∀ k, c k = 1 ∨ c k = -1)
    (hc_anti : ∀ k, k ≤ 2 * m → c (2 * m + 1 - k) = -c k)
    (hc_sum_zero : ∑ k ∈ Finset.range (2 * m), c k = 0)
    (hT_complex : (Tval : ℂ) = (2 * m : ℂ) *
      ∏ j ∈ Finset.Ico 1 (2 * m), (∑ k ∈ Finset.range (2 * m), (c k : ℂ) * (zeta m ^ j) ^ k)) :
    ∃ q : ℤ, Tval = 2 ^ (2 * m - 1) * (∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * c k) * ((m : ℤ) * q) ^ 2 := by
  let F : ℂ → ℂ := fun z => ∑ k ∈ Finset.range (2 * m), (c k : ℂ) * z ^ k
  let b : ℕ → ℤ := fun k => (c k - (-1 : ℤ) ^ k) / 2
  have hb_eq : ∀ k, c k = (-1 : ℤ) ^ k + 2 * b k := by
    intro k
    dsimp only [b]
    rcases hc_pm1 k with h | h <;> rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      rw [h, hp1]; norm_num
    · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      rw [h, hp1]; norm_num
    · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
      rw [h, hp1]; norm_num
    · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
      rw [h, hp1]; norm_num
  have hb_anti : ∀ k, k ≤ 2 * m → b (2 * m + 1 - k) = -b k := by
    intro k hk
    have h1 := hb_eq (2 * m + 1 - k)
    have h2 := hb_eq k
    have h3 := hc_anti k hk
    have hsign : (-1 : ℤ) ^ (2 * m + 1 - k) = -(-1 : ℤ) ^ k := by
      have hprod : (-1 : ℤ) ^ (2 * m + 1 - k) * (-1 : ℤ) ^ k = -1 := by
        rw [← pow_add, show 2 * m + 1 - k + k = 2 * m + 1 by omega, pow_succ, pow_mul]
        norm_num
      rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
      · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
        rw [hp1, mul_one] at hprod; rw [hprod, hp1]
      · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
        rw [hp1] at hprod ⊢; linarith
    omega
  have hb_sum_zero : ∑ k ∈ Finset.range (2 * m), b k = 0 := by
    have hsum : ∑ k ∈ Finset.range (2 * m), c k =
        (∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k) + 2 * ∑ k ∈ Finset.range (2 * m), b k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => hb_eq k
    have halt : ∀ n : ℕ, ∑ k ∈ Finset.range (2 * n), (-1 : ℤ) ^ k = 0 := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        simp [pow_succ, pow_mul]
    rw [halt m, zero_add] at hsum
    linarith [hc_sum_zero]
  let h : ℕ → ℤ := fun r => - ∑ k ∈ Finset.range (r + 1), b k
  have hh_last : h (2 * m - 1) = 0 := by
    dsimp only [h]; rw [show 2 * m - 1 + 1 = 2 * m by omega, hb_sum_zero, neg_zero]
  have hb01 : b 0 + b 1 = 0 := by
    have h1 := hb_anti 0 (by omega)
    have h2 : b (2 * m + 1) = b 1 := by
      dsimp only [b]
      rw [show 2 * m + 1 = 1 + 2 * m by omega, hc_per]
      have hp1 : (-1 : ℤ) ^ (1 + 2 * m) = (-1 : ℤ) ^ 1 := by
        rw [pow_add, pow_mul]; norm_num
      rw [hp1]
    rw [Nat.sub_zero] at h1
    linarith
  have hh_sym : ∀ r, 1 ≤ r → r < 2 * m → h (2 * m - r) = h r := by
    intro r hr1 hrm
    have hL : h (2 * m - r) = ∑ k ∈ Finset.Ico (2 * m - r + 1) (2 * m), b k := by
      dsimp only [h]
      have hsplit := Finset.sum_range_add_sum_Ico b (show 2 * m - r + 1 ≤ 2 * m by omega)
      linarith [hb_sum_zero]
    have hR : h r = - ∑ k ∈ Finset.Ico 2 (r + 1), b k := by
      dsimp only [h]
      by_cases hr2 : r = 1
      · subst hr2
        rw [Finset.Ico_self, Finset.sum_empty, neg_zero, Finset.sum_range_succ, Finset.sum_range_one]
        linarith
      · have hsplit := Finset.sum_range_add_sum_Ico b (show 2 ≤ r + 1 by omega)
        rw [Finset.sum_range_succ, Finset.sum_range_one] at hsplit
        linarith
    rw [hL, hR, ← Finset.sum_neg_distrib]
    refine Finset.sum_bij (fun k _ => 2 * m + 1 - k) ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_Ico] at hk ⊢; omega
    · intro a ha b' hb' hab; rw [Finset.mem_Ico] at ha hb'; omega
    · intro k hk
      rw [Finset.mem_Ico] at hk
      exact ⟨2 * m + 1 - k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      rw [Finset.mem_Ico] at hk
      have hanti := hb_anti (2 * m + 1 - k) (by omega)
      rw [show 2 * m + 1 - (2 * m + 1 - k) = k by omega] at hanti
      exact hanti
  let H : ℂ → ℂ := fun z => ∑ r ∈ Finset.range (2 * m - 1), (h r : ℂ) * z ^ r
  have hH_mul : ∀ z : ℂ, (z - 1) * H z = ∑ k ∈ Finset.range (2 * m), (b k : ℂ) * z ^ k := by
    intro z
    dsimp only [H]
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hshift : ∑ r ∈ Finset.range (2 * m - 1), z * ((h r : ℂ) * z ^ r) =
        ∑ k ∈ Finset.Ico 1 (2 * m), (h (k - 1) : ℂ) * z ^ k := by
      refine Finset.sum_bij (fun r _ => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; rw [Finset.mem_range] at hr; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      · intro a _ b' _ hab; omega
      · intro k hk; rw [Finset.mem_Ico] at hk
        exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro r _; simp [pow_succ]; ring
    have hsplit1 : ∑ k ∈ Finset.range (2 * m), (b k : ℂ) * z ^ k =
        (b 0 : ℂ) + ∑ k ∈ Finset.Ico 1 (2 * m), (b k : ℂ) * z ^ k := by
      have := (Finset.sum_range_add_sum_Ico (fun k => (b k : ℂ) * z ^ k) (show 1 ≤ 2 * m by omega)).symm
      simpa using this
    have hsplit2 : ∑ r ∈ Finset.range (2 * m - 1), (h r : ℂ) * z ^ r =
        (h 0 : ℂ) + ∑ k ∈ Finset.Ico 1 (2 * m), (h k : ℂ) * z ^ k := by
      have hext : ∑ r ∈ Finset.range (2 * m), (h r : ℂ) * z ^ r =
          ∑ r ∈ Finset.range (2 * m - 1), (h r : ℂ) * z ^ r := by
        rw [show 2 * m = (2 * m - 1) + 1 by omega, Finset.sum_range_succ, hh_last]
        simp
      rw [← hext]
      have := (Finset.sum_range_add_sum_Ico (fun r => (h r : ℂ) * z ^ r) (show 1 ≤ 2 * m by omega)).symm
      simpa using this
    rw [hshift, hsplit1, hsplit2]
    have hh0 : (h 0 : ℂ) = -(b 0 : ℂ) := by dsimp [h]; simp
    have hsub : ∑ k ∈ Finset.Ico 1 (2 * m), (h (k - 1) : ℂ) * z ^ k -
        ∑ k ∈ Finset.Ico 1 (2 * m), (h k : ℂ) * z ^ k =
        ∑ k ∈ Finset.Ico 1 (2 * m), (b k : ℂ) * z ^ k := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hstep : h (k - 1) - h k = b k := by
        dsimp only [h]
        rw [show k - 1 + 1 = k by omega, Finset.sum_range_succ]
        ring
      have hstepC : (h (k - 1) : ℂ) - (h k : ℂ) = (b k : ℂ) := by exact_mod_cast hstep
      linear_combination z ^ k * hstepC
    linear_combination hsub - hh0
  have hF_eq : ∀ z : ℂ, z ^ (2 * m) = 1 → z ≠ -1 → F z = 2 * (z - 1) * H z := by
    intro z hz2m hzm1
    dsimp only [F]
    have h1 : ∑ k ∈ Finset.range (2 * m), (c k : ℂ) * z ^ k =
        (∑ k ∈ Finset.range (2 * m), (-z) ^ k) + 2 * ∑ k ∈ Finset.range (2 * m), (b k : ℂ) * z ^ k := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hck : (c k : ℂ) = (-1 : ℂ) ^ k + 2 * (b k : ℂ) := by exact_mod_cast hb_eq k
      rw [hck, neg_eq_neg_one_mul, mul_pow]; ring
    have halt : ∑ k ∈ Finset.range (2 * m), (-z) ^ k = 0 := by
      have hgeom := geom_sum_mul (-z) (2 * m)
      have hpow : (-z) ^ (2 * m) = 1 := by
        rw [neg_eq_neg_one_mul, mul_pow, pow_mul]; norm_num [hz2m]
      rw [hpow, sub_self] at hgeom
      exact (mul_eq_zero.mp hgeom).resolve_right (by intro h0; apply hzm1; linear_combination -h0)
    rw [h1, halt, zero_add, ← hH_mul z]; ring
  have hH_prod_sq : ∃ q : ℤ, ∏ j ∈ Finset.Ico 1 m, (H (zeta m ^ j) * H (zeta m ^ (2 * m - j))) = (q : ℂ) ^ 2 := by
    by_cases hm1 : m = 1
    · refine ⟨1, ?_⟩; rw [hm1]; simp
    · have hm2 : 2 ≤ m := by omega
      let d : ℕ := m - 1
      have hd_pos : 0 < d := by omega
      let R : Polynomial ℤ :=
        C (h 0) + (∑ r ∈ Finset.Ico 1 m, C (h r) * chebQ r) - C (h m) * chebU (m - 2)
      let u : Fin d → ℂ := fun k => zeta m ^ (k.val + 1) + (zeta m ^ (k.val + 1))⁻¹
      have hu_inj : Function.Injective u := by
        intro a b hab
        have hre : ∀ k : Fin d, (u k).re = 2 * Real.cos (((k.val + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) := by
          intro k
          dsimp only [u]
          set θ : ℝ := ((k.val + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)
          have h1 : zeta m ^ (k.val + 1) = Complex.exp ((θ : ℂ) * Complex.I) := by
            rw [zeta_pow_eq]; dsimp only [θ]; push_cast; congr 1; ring
          rw [h1, ← Complex.exp_neg, Complex.add_re, Complex.exp_ofReal_mul_I_re,
            show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.exp_ofReal_mul_I_re, Real.cos_neg]
          ring
        have hcos := congr_arg Complex.re hab
        rw [hre a, hre b] at hcos
        have hcos' : Real.cos (((a.val + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) =
            Real.cos (((b.val + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ)) := by linarith
        have hmem : ∀ k : Fin d, ((k.val + 1 : ℕ) : ℝ) * Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi := by
          intro k
          have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
          constructor
          · positivity
          · rw [div_le_iff₀ hmR]
            have hle : ((k.val + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : k.val + 1 ≤ m)
            nlinarith [Real.pi_pos]
        have heq := Real.strictAntiOn_cos.injOn (hmem a) (hmem b) hcos'
        have hmR : (m : ℝ) ≠ 0 := by exact_mod_cast hm_pos.ne'
        have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
        have heqN : ((a.val + 1 : ℕ) : ℝ) = ((b.val + 1 : ℕ) : ℝ) := by
          field_simp [hmR, hpi] at heq; linarith
        have : a.val + 1 = b.val + 1 := by exact_mod_cast heqN
        exact Fin.ext (by omega)
      have hu_root : ∀ k : Fin d, aeval (u k) (chebU d) = 0 := fun k =>
        (chebU_root_and_mid hm2 (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 < m)).1
      have hH_eq_R : ∀ (k : Fin d) (z : ℂ),
          (z = zeta m ^ (k.val + 1) ∨ z = zeta m ^ (2 * m - (k.val + 1))) →
          H z = aeval (u k) R := by
        intro k z hz_case
        have hz_ne : z ≠ 0 := by rcases hz_case with rfl | rfl <;> exact pow_ne_zero _ (Complex.exp_ne_zero _)
        have hz_2m : z ^ (2 * m) = 1 := by
          rcases hz_case with rfl | rfl <;>
            (rw [← pow_mul, mul_comm _ (2 * m), pow_mul, zeta_pow_two_m hm_pos, one_pow])
        have hz_sum : z + z⁻¹ = u k := by
          have hinv1 : (zeta m ^ (k.val + 1))⁻¹ = zeta m ^ (2 * m - (k.val + 1)) := by
            apply inv_eq_of_mul_eq_one_right
            rw [← pow_add, show k.val + 1 + (2 * m - (k.val + 1)) = 2 * m by omega, zeta_pow_two_m hm_pos]
          rcases hz_case with rfl | rfl
          · rfl
          · rw [← hinv1, inv_inv, add_comm]
        have hz_mid : z ^ m = -aeval (u k) (chebU (m - 2)) := by
          have hmid1 := (chebU_root_and_mid hm2 (by omega : 1 ≤ k.val + 1) (by omega : k.val + 1 < m)).2
          rcases hz_case with rfl | rfl
          · exact hmid1
          · have hinv_m : (zeta m ^ (2 * m - (k.val + 1))) ^ m = (zeta m ^ (k.val + 1)) ^ m := by
              rw [← pow_mul, ← pow_mul, mul_comm (2 * m - (k.val + 1)) m, mul_comm (k.val + 1) m,
                pow_mul, pow_mul, zeta_pow_m hm_pos]
              have hprod : (-1 : ℂ) ^ (2 * m - (k.val + 1)) * (-1 : ℂ) ^ (k.val + 1) = 1 := by
                rw [← pow_add, show 2 * m - (k.val + 1) + (k.val + 1) = 2 * m by omega, pow_mul]
                norm_num
              have hsq : (-1 : ℂ) ^ (k.val + 1) * (-1 : ℂ) ^ (k.val + 1) = 1 := by
                rw [← pow_add, ← two_mul, pow_mul]; norm_num
              exact mul_right_cancel₀ (pow_ne_zero _ (by norm_num : (-1 : ℂ) ≠ 0)) (hprod.trans hsq.symm)
            rw [hinv_m]; exact hmid1
        have hH_ext : H z = ∑ r ∈ Finset.range (2 * m), (h r : ℂ) * z ^ r := by
          dsimp only [H]
          rw [show 2 * m = (2 * m - 1) + 1 by omega, Finset.sum_range_succ, hh_last]; simp
        have hsplit : Finset.range (2 * m) =
            {0} ∪ (Finset.Ico 1 m ∪ ({m} ∪ Finset.Ico (m + 1) (2 * m))) := by
          ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]; omega
        rw [hH_ext, hsplit, Finset.sum_union, Finset.sum_union, Finset.sum_union,
          Finset.sum_singleton, Finset.sum_singleton]
        · have hpair : ∑ r ∈ Finset.Ico (m + 1) (2 * m), (h r : ℂ) * z ^ r =
              ∑ r ∈ Finset.Ico 1 m, (h r : ℂ) * z⁻¹ ^ r := by
            refine Finset.sum_bij (fun r _ => 2 * m - r) ?_ ?_ ?_ ?_
            · intro r hr; rw [Finset.mem_Ico] at hr ⊢; omega
            · intro a ha b' hb' hab; rw [Finset.mem_Ico] at ha hb'; omega
            · intro r hr; rw [Finset.mem_Ico] at hr
              exact ⟨2 * m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro r hr
              rw [Finset.mem_Ico] at hr
              have hhs : h r = h (2 * m - r) := (hh_sym r (by omega) (by omega)).symm
              rw [hhs]
              congr 1
              rw [inv_pow]
              apply eq_inv_of_mul_eq_one_left
              rw [← pow_add, show r + (2 * m - r) = 2 * m by omega, hz_2m]
          rw [hpair]
          have hR_eval : aeval (u k) R =
              (h 0 : ℂ) + (∑ r ∈ Finset.Ico 1 m, (h r : ℂ) * aeval (u k) (chebQ r)) -
              (h m : ℂ) * aeval (u k) (chebU (m - 2)) := by
            dsimp only [R]
            simp only [map_sub, map_add, map_mul, map_sum, aeval_C]
            simp
          have hsumQ : ∑ r ∈ Finset.Ico 1 m, (h r : ℂ) * aeval (u k) (chebQ r) =
              ∑ r ∈ Finset.Ico 1 m, (h r : ℂ) * z ^ r + ∑ r ∈ Finset.Ico 1 m, (h r : ℂ) * z⁻¹ ^ r := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [← hz_sum, chebQ_aeval r z hz_ne]; ring
          rw [hR_eval, hsumQ, hz_mid, pow_zero, mul_one]; ring
        · rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
        · rw [Finset.disjoint_left]; intro r hr1 hr2
          simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hr1 hr2; omega
        · rw [Finset.disjoint_singleton_left]
          simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_singleton]; omega
      obtain ⟨hm_mon, hm_deg⟩ := chebU_monic_deg d
      obtain ⟨q, hq⟩ := prod_aeval_eq_int_det hd_pos (chebU d) R hm_mon hm_deg u hu_inj hu_root
      refine ⟨q, ?_⟩
      have hprod_eq : ∏ j ∈ Finset.Ico 1 m, (H (zeta m ^ j) * H (zeta m ^ (2 * m - j))) =
          (∏ k : Fin d, aeval (u k) R) ^ 2 := by
        rw [sq, ← Finset.prod_mul_distrib]
        refine Finset.prod_bij (fun j hj => (⟨j - 1, by rw [Finset.mem_Ico] at hj; omega⟩ : Fin d)) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro a ha b' hb' hab
          rw [Finset.mem_Ico] at ha hb'
          simp only [Fin.mk.injEq] at hab; omega
        · intro k _
          exact ⟨k.val + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, Fin.ext (by simp)⟩
        · intro j hj
          rw [Finset.mem_Ico] at hj
          let k : Fin d := ⟨j - 1, by omega⟩
          have hk_eq : k.val + 1 = j := by dsimp [k]; omega
          rw [hH_eq_R k (zeta m ^ j) (Or.inl (by rw [hk_eq])),
            hH_eq_R k (zeta m ^ (2 * m - j)) (Or.inr (by rw [hk_eq]))]
      rw [hprod_eq, hq]
  obtain ⟨q, hq⟩ := hH_prod_sq
  let F_neg1 : ℤ := ∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * c k
  refine ⟨q, ?_⟩
  apply Int.cast_injective (α := ℂ)
  rw [hT_complex]
  have hsplit_F : ∏ j ∈ Finset.Ico 1 (2 * m), F (zeta m ^ j) =
      (F_neg1 : ℂ) * ∏ j ∈ Finset.Ico 1 m, (F (zeta m ^ j) * F (zeta m ^ (2 * m - j))) := by
    have h1 : Finset.Ico 1 (2 * m) = Finset.Ico 1 m ∪ ({m} ∪ Finset.Ico (m + 1) (2 * m)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton]; omega
    rw [h1, Finset.prod_union, Finset.prod_union, Finset.prod_singleton]
    · have hpair : ∏ j ∈ Finset.Ico (m + 1) (2 * m), F (zeta m ^ j) =
          ∏ j ∈ Finset.Ico 1 m, F (zeta m ^ (2 * m - j)) := by
        refine Finset.prod_bij (fun j _ => 2 * m - j) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
        · intro a ha b' hb' hab; rw [Finset.mem_Ico] at ha hb'; omega
        · intro j hj; rw [Finset.mem_Ico] at hj
          exact ⟨2 * m - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro j hj; rw [Finset.mem_Ico] at hj; rw [show 2 * m - (2 * m - j) = j by omega]
      have hFm : F (zeta m ^ m) = (F_neg1 : ℂ) := by
        rw [zeta_pow_m hm_pos]
        dsimp only [F, F_neg1]
        push_cast
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hpair, hFm, Finset.prod_mul_distrib]; ring
    · rw [Finset.disjoint_singleton_left, Finset.mem_Ico]; omega
    · rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_singleton] at hk1 hk2; omega
  have hpair_F : ∏ j ∈ Finset.Ico 1 m, (F (zeta m ^ j) * F (zeta m ^ (2 * m - j))) =
      (4 : ℂ) ^ (m - 1) * (m : ℂ) * (q : ℂ) ^ 2 := by
    have hrewrite : ∏ j ∈ Finset.Ico 1 m, (F (zeta m ^ j) * F (zeta m ^ (2 * m - j))) =
        ∏ j ∈ Finset.Ico 1 m, ((4 : ℂ) * ((zeta m ^ j - 1) * (zeta m ^ (2 * m - j) - 1)) *
          (H (zeta m ^ j) * H (zeta m ^ (2 * m - j)))) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_Ico] at hj
      have hz1 : (zeta m ^ j) ^ (2 * m) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_two_m hm_pos, one_pow]
      have hz2 : (zeta m ^ (2 * m - j)) ^ (2 * m) = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, zeta_pow_two_m hm_pos, one_pow]
      have hne1 : zeta m ^ j ≠ -1 := by
        rw [← zeta_pow_m hm_pos]
        exact zeta_pow_ne_of_lt hm_pos (by omega) (by omega) (by omega)
      have hne2 : zeta m ^ (2 * m - j) ≠ -1 := by
        rw [← zeta_pow_m hm_pos]
        exact zeta_pow_ne_of_lt hm_pos (by omega) (by omega) (by omega)
      rw [hF_eq (zeta m ^ j) hz1 hne1, hF_eq (zeta m ^ (2 * m - j)) hz2 hne2]; ring
    rw [hrewrite, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
      Nat.card_Ico, prod_zeta_sub_one hm_pos, hq]
  change (2 * m : ℂ) * ∏ j ∈ Finset.Ico 1 (2 * m), F (zeta m ^ j) =
    ((2 ^ (2 * m - 1) * F_neg1 * ((m : ℤ) * q) ^ 2 : ℤ) : ℂ)
  rw [hsplit_F, hpair_F]
  push_cast
  have hpow2 : (2 : ℂ) * (4 : ℂ) ^ (m - 1) = (2 : ℂ) ^ (2 * m - 1) := by
    have : (4 : ℂ) = (2 : ℂ) ^ 2 := by norm_num
    rw [this, ← pow_mul, ← pow_succ', show 2 * (m - 1) + 1 = 2 * m - 1 by omega]
  linear_combination (F_neg1 : ℂ) * (m : ℂ) ^ 2 * (q : ℂ) ^ 2 * hpow2

/-! ### Part 6: Elementary Quartic Jacobi Sum and `p = x^2 + 4y^2` Uniqueness -/

private lemma sum_quad_char_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ x : ZMod p, quadraticChar (ZMod p) x = 0 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  exact quadraticChar_sum_zero hchar

private lemma sum_squares_unique {p x₁ y₁ x₂ y₂ : ℕ} (hp : p.Prime)
    (hx1 : Odd x₁) (hy1 : 0 < y₁) (hx2 : Odd x₂) (hy2 : 0 < y₂)
    (h1 : p = x₁ ^ 2 + 4 * y₁ ^ 2) (h2 : p = x₂ ^ 2 + 4 * y₂ ^ 2) :
    y₁ = y₂ := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  set a1 : ℤ := (x₁ : ℤ)
  set b1 : ℤ := 2 * (y₁ : ℤ)
  set a2 : ℤ := (x₂ : ℤ)
  set b2 : ℤ := 2 * (y₂ : ℤ)
  have h1Z : (p : ℤ) = a1 ^ 2 + b1 ^ 2 := by
    dsimp [a1, b1]; exact_mod_cast (by linarith : p = x₁ ^ 2 + (2 * y₁) ^ 2)
  have h2Z : (p : ℤ) = a2 ^ 2 + b2 ^ 2 := by
    dsimp [a2, b2]; exact_mod_cast (by linarith : p = x₂ ^ 2 + (2 * y₂) ^ 2)
  have ha1 : 0 < a1 := by obtain ⟨k, hk⟩ := hx1; dsimp [a1]; omega
  have ha2 : 0 < a2 := by obtain ⟨k, hk⟩ := hx2; dsimp [a2]; omega
  have hb1 : 0 < b1 := by dsimp [b1]; omega
  have hb2 : 0 < b2 := by dsimp [b2]; omega
  have hp_pos : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hdvd_prod : (p : ℤ) ∣ (a1 * b2 - a2 * b1) * (a1 * b2 + a2 * b1) := by
    refine ⟨a1 ^ 2 - a2 ^ 2, ?_⟩
    linear_combination a2 ^ 2 * h1Z - a1 ^ 2 * h2Z
  rcases hpZ.dvd_or_dvd hdvd_prod with hd1 | hd2
  · have hbrah : (a1 * a2 + b1 * b2) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination -(a2 ^ 2 + b2 ^ 2) * h1Z - (p : ℤ) * h2Z
    have hpos : 0 < a1 * a2 + b1 * b2 := by nlinarith only [ha1, ha2, hb1, hb2]
    have hlt : (a1 * b2 - a2 * b1) ^ 2 < (p : ℤ) ^ 2 := by nlinarith only [hbrah, hpos]
    obtain ⟨k, hk⟩ := hd1
    rw [hk] at hlt
    have hk0 : k = 0 := by
      have hpk : (p : ℤ) ^ 2 * k ^ 2 < (p : ℤ) ^ 2 := by rwa [← mul_pow]
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
      have hk2 : k ^ 2 < 1 := by nlinarith only [hpk, hp2]
      have hk_le : k ≤ 0 := by
        by_contra h
        have h1k : 1 ≤ k := by omega
        nlinarith only [h1k, hk2]
      have hk_ge : 0 ≤ k := by
        by_contra h
        have hm1k : k ≤ -1 := by omega
        nlinarith only [hm1k, hk2]
      omega
    have heq : a1 * b2 = a2 * b1 := by linarith [show a1 * b2 - a2 * b1 = 0 by rw [hk, hk0, mul_zero]]
    have hsq : b1 ^ 2 * (p : ℤ) = b2 ^ 2 * (p : ℤ) := by
      linear_combination b1 ^ 2 * h2Z - b2 ^ 2 * h1Z - (a1 * b2 + a2 * b1) * heq
    have hb_sq : b1 ^ 2 = b2 ^ 2 := mul_right_cancel₀ (by exact_mod_cast hp.ne_zero) hsq
    have hb_eq : b1 = b2 := by nlinarith only [hb_sq, hb1, hb2]
    dsimp [b1, b2] at hb_eq
    omega
  · exfalso
    have hbrah : (a1 * a2 - b1 * b2) ^ 2 + (a1 * b2 + a2 * b1) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination -(a2 ^ 2 + b2 ^ 2) * h1Z - (p : ℤ) * h2Z
    have hpos : 0 < a1 * b2 + a2 * b1 := by nlinarith only [ha1, ha2, hb1, hb2]
    obtain ⟨k, hk⟩ := hd2
    have hk_pos : 0 < k := by nlinarith only [hpos, hk, hp_pos]
    have hk_le : k ≤ 1 := by
      by_contra hgt
      have h2k : 2 ≤ k := by omega
      rw [hk] at hbrah
      have hpk : (p : ℤ) ^ 2 * k ^ 2 ≤ (p : ℤ) ^ 2 := by
        have hsq0 : 0 ≤ (a1 * a2 - b1 * b2) ^ 2 := sq_nonneg _
        have hmp : ((p : ℤ) * k) ^ 2 = (p : ℤ) ^ 2 * k ^ 2 := mul_pow _ _ _
        linarith only [hbrah, hsq0, hmp]
      have hk2 : 4 ≤ k ^ 2 := by nlinarith only [h2k]
      have hp2 : (0 : ℤ) < (p : ℤ) ^ 2 := sq_pos_of_pos hp_pos
      nlinarith only [hpk, hk2, hp2]
    have hk1 : k = 1 := by omega
    rw [hk1, mul_one] at hk
    rw [hk] at hbrah
    have hdiff0 : a1 * a2 - b1 * b2 = 0 := sq_eq_zero_iff.mp (by linarith only [hbrah])
    have hodd : Odd (x₁ * x₂) := hx1.mul hx2
    have heven : Even (4 * y₁ * y₂) := ⟨2 * y₁ * y₂, by ring⟩
    have heqN : x₁ * x₂ = 4 * y₁ * y₂ := by
      have hZ : ((x₁ * x₂ : ℕ) : ℤ) = ((4 * y₁ * y₂ : ℕ) : ℤ) := by
        push_cast
        have h' : a1 * a2 = b1 * b2 := sub_eq_zero.mp hdiff0
        dsimp [a1, a2, b1, b2] at h'
        linear_combination h'
      exact_mod_cast hZ
    rw [heqN] at hodd
    exact Nat.not_even_iff_odd.mpr hodd heven

private lemma jacobi_F_neg1_abs {p m x y : ℕ} [hp : Fact p.Prime] (hp4 : p = 4 * m + 1)
    (hy : 0 < y) (hpxy : p = x ^ 2 + 4 * y ^ 2)
    (g : (ZMod p)ˣ)
    (hg_cov : ∀ u : (ZMod p)ˣ, ∃ k : ℕ, k < 4 * m ∧ g ^ k = u)
    (hg_ord : orderOf g = 4 * m)
    (hg_2m : (g : ZMod p) ^ (2 * m) = -1)
    (hg_chi : quadraticChar (ZMod p) (g : ZMod p) = -1) :
    |∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * quadraticChar (ZMod p) ((g : ZMod p) ^ (2 * k) + (g : ZMod p))|
      = 2 * (y : ℤ) := by
  have hm_pos : 0 < m := by have := hp.out.two_le; omega
  have hp_ne2 : p ≠ 2 := by omega
  let χ := quadraticChar (ZMod p)
  let c : ℕ → ℤ := fun k => χ ((g : ZMod p) ^ (2 * k) + (g : ZMod p))
  let F_neg1 : ℤ := ∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * c k
  let ind : (ZMod p)ˣ → ℕ := fun u => Classical.choose (hg_cov u)
  have hind_lt : ∀ u, ind u < 4 * m := fun u => (Classical.choose_spec (hg_cov u)).1
  have hind_eq : ∀ u, g ^ (ind u) = u := fun u => (Classical.choose_spec (hg_cov u)).2
  let ψ : (ZMod p)ˣ → ℂ := fun u => Complex.I ^ (ind u)
  have hψ_pow : ∀ k : ℕ, ψ (g ^ k) = Complex.I ^ k := by
    intro k
    dsimp only [ψ]
    have h1 : g ^ ind (g ^ k) = g ^ k := hind_eq (g ^ k)
    have hmod : ind (g ^ k) ≡ k [MOD 4 * m] := by
      rw [← hg_ord]; exact pow_eq_pow_iff_modEq.mp h1
    have hmod4 : ind (g ^ k) % 4 = k % 4 := Nat.ModEq.of_dvd (dvd_mul_right 4 m) hmod
    have hper : ∀ N : ℕ, Complex.I ^ N = Complex.I ^ (N % 4) := fun N => by
      conv_lhs => rw [← Nat.div_add_mod N 4]
      rw [pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
    rw [hper (ind (g ^ k)), hper k, hmod4]
  have hψ_mul : ∀ u v : (ZMod p)ˣ, ψ (u * v) = ψ u * ψ v := fun u v => by
    rw [← hind_eq u, ← hind_eq v, ← pow_add, hψ_pow, hψ_pow, hψ_pow, pow_add]
  have hψ_one : ψ 1 = 1 := by simpa using hψ_pow 0
  have hψ_g : ψ g = Complex.I := by simpa using hψ_pow 1
  have hψ_star : ∀ u : (ZMod p)ˣ, star (ψ u) = ψ u⁻¹ := by
    intro u
    have h1 : ψ u * ψ u⁻¹ = 1 := by rw [← hψ_mul, mul_inv_cancel, hψ_one]
    have h2 : ψ u * star (ψ u) = 1 := by
      dsimp only [ψ]
      rw [Complex.star_def, map_pow, ← mul_pow, Complex.conj_I]
      simp
    exact mul_left_cancel₀ (by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1)
      (h2.trans h1.symm)
  have hψ_sum : ∑ u : (ZMod p)ˣ, ψ u = 0 := by
    have hmul : ψ g * ∑ u : (ZMod p)ˣ, ψ u = ∑ u : (ZMod p)ˣ, ψ u := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => g * u) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun u _ => ⟨g⁻¹ * u, Finset.mem_univ _, by simp⟩)
        (fun u _ => (hψ_mul g u).symm)
    rw [hψ_g] at hmul
    have : (Complex.I - 1) * ∑ u : (ZMod p)ˣ, ψ u = 0 := by linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congr_arg Complex.im h; simp at this)
  have hψ3_sum : ∑ u : (ZMod p)ˣ, ψ u * (χ (u : ZMod p) : ℂ) = 0 := by
    have hmul : (ψ g * (χ (g : ZMod p) : ℂ)) * ∑ u : (ZMod p)ˣ, ψ u * (χ (u : ZMod p) : ℂ) =
        ∑ u : (ZMod p)ˣ, ψ u * (χ (u : ZMod p) : ℂ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun u _ => g * u) (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => mul_left_cancel h)
        (fun u _ => ⟨g⁻¹ * u, Finset.mem_univ _, by simp⟩)
        (fun u _ => by rw [hψ_mul, Units.val_mul, map_mul]; push_cast; ring)
    rw [hψ_g, hg_chi] at hmul
    have : (-Complex.I - 1) * ∑ u : (ZMod p)ˣ, ψ u * (χ (u : ZMod p) : ℂ) = 0 := by
      linear_combination hmul
    exact (mul_eq_zero.mp this).resolve_left (by intro h; have := congr_arg Complex.im h; simp at this)
  let J : ℂ := ∑ t : (ZMod p)ˣ, ψ t * (χ (1 - (t : ZMod p)) : ℂ)
  have hJ_norm : J * star J = (p : ℂ) := by
    dsimp only [J]
    rw [star_sum, Finset.sum_mul_sum]
    have hre : ∑ s : (ZMod p)ˣ, ∑ t : (ZMod p)ˣ,
        ψ s * (χ (1 - (s : ZMod p)) : ℂ) * star (ψ t * (χ (1 - (t : ZMod p)) : ℂ)) =
        ∑ u : (ZMod p)ˣ, ψ u * ∑ t : (ZMod p)ˣ, (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) := by
      have hswap : ∀ t : (ZMod p)ˣ, ∑ s : (ZMod p)ˣ,
          ψ s * (χ (1 - (s : ZMod p)) : ℂ) * star (ψ t * (χ (1 - (t : ZMod p)) : ℂ)) =
          ∑ u : (ZMod p)ˣ, ψ u * (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) := by
        intro t
        refine Finset.sum_bij (fun s _ => s * t⁻¹) (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_right_cancel h)
          (fun u _ => ⟨u * t, Finset.mem_univ _, by simp⟩)
          (fun s _ => ?_)
        have hst : ((s * t⁻¹ : (ZMod p)ˣ) : ZMod p) * (t : ZMod p) = (s : ZMod p) := by
          rw [Units.val_mul, Units.val_inv_eq_inv_val, mul_assoc, inv_mul_cancel₀ t.isUnit.ne_zero, mul_one]
        rw [hst, Complex.star_def, map_mul, map_intCast, ← Complex.star_def, hψ_star, hψ_mul, map_mul]
        push_cast; ring
      rw [Finset.sum_comm]
      simp_rw [hswap]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => by rw [Finset.mul_sum]
    rw [hre]
    have hsplit_u := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p)ˣ)
      (fun u => ψ u * ∑ t : (ZMod p)ˣ, (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ))
      (Finset.mem_univ (1 : (ZMod p)ˣ))).symm
    rw [hsplit_u]
    have hu1 : ψ 1 * ∑ t : (ZMod p)ˣ, (χ ((1 - ((1 : (ZMod p)ˣ) : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) =
        (p : ℂ) - 2 := by
      rw [hψ_one, one_mul]
      simp_rw [Units.val_one, one_mul]
      have hsplit_t := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p)ˣ)
        (fun t : (ZMod p)ˣ => (χ ((1 - (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ))
        (Finset.mem_univ (1 : (ZMod p)ˣ))).symm
      rw [hsplit_t]
      have h1t : (χ ((1 - ((1 : (ZMod p)ˣ) : ZMod p)) * (1 - ((1 : (ZMod p)ˣ) : ZMod p))) : ℂ) = 0 := by
        simp [MulChar.map_zero]
      rw [h1t, zero_add]
      have hrest : ∑ t ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
          (χ ((1 - (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) =
          ∑ _t ∈ Finset.univ.erase (1 : (ZMod p)ˣ), (1 : ℂ) := by
        refine Finset.sum_congr rfl fun t ht => ?_
        have hne : (1 : ZMod p) - (t : ZMod p) ≠ 0 := by
          intro h0
          have ht1 : t = 1 := by ext; exact (sub_eq_zero.mp h0).symm
          exact (Finset.mem_erase.mp ht).1 ht1
        rw [← sq, quadraticChar_sq_one' hne]; simp
      rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card_units_eq_totient, Nat.totient_prime hp.out, nsmul_eq_mul, mul_one]
      have hp2_le : 2 ≤ p := hp.out.two_le
      rw [Nat.cast_sub (by omega : 1 ≤ p - 1), Nat.cast_sub (by omega : 1 ≤ p)]
      push_cast; ring
    have hune1 : ∀ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
        ∑ t : (ZMod p)ˣ, (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) =
        -(χ (u : ZMod p) : ℂ) - 1 := by
      intro u hu
      have hu1_ne : (u : ZMod p) ≠ 1 := fun h => (Finset.mem_erase.mp hu).1 (Units.ext h)
      have hfull : ∑ t : ZMod p, χ ((1 - (u : ZMod p) * t) * (1 - t)) = -χ (u : ZMod p) := by
        have hsp := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun t => χ ((1 - (u : ZMod p) * t) * (1 - t))) (Finset.mem_univ (1 : ZMod p))).symm
        rw [hsp, sub_self, mul_zero, MulChar.map_zero, zero_add]
        have hbij : ∑ t ∈ Finset.univ.erase (1 : ZMod p), χ ((1 - (u : ZMod p) * t) * (1 - t)) =
            ∑ w ∈ Finset.univ.erase (u : ZMod p), χ w := by
          refine Finset.sum_bij (fun t _ => (1 - (u : ZMod p) * t) / (1 - t)) ?_ ?_ ?_ ?_
          · intro t ht
            have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro hwu
            rw [div_eq_iff ht1] at hwu
            exact hu1_ne (by linear_combination -hwu)
          · intro t1 ht1 t2 ht2 h12
            have hne1 : 1 - t1 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht1).1.symm
            have hne2 : 1 - t2 ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht2).1.symm
            rw [div_eq_div_iff hne1 hne2] at h12
            have hfac : (1 - (u : ZMod p)) * (t1 - t2) = 0 := by linear_combination h12
            exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hu1_ne.symm))
          · intro w hw
            have hwu : w - (u : ZMod p) ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp hw).1
            refine ⟨(w - 1) / (w - (u : ZMod p)), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
            · intro h1
              rw [div_eq_one_iff_eq hwu] at h1
              exact hu1_ne (by linear_combination h1)
            · have h1sub : 1 - (w - 1) / (w - (u : ZMod p)) = (1 - (u : ZMod p)) / (w - (u : ZMod p)) := by
                field_simp [hwu]; ring
              have hnum : 1 - (u : ZMod p) * ((w - 1) / (w - (u : ZMod p))) =
                  w * (1 - (u : ZMod p)) / (w - (u : ZMod p)) := by
                field_simp [hwu]; ring
              rw [h1sub, hnum]
              have h1u : 1 - (u : ZMod p) ≠ 0 := sub_ne_zero.mpr hu1_ne.symm
              field_simp [hwu, h1u]
          · intro t ht
            have ht1 : 1 - t ≠ 0 := sub_ne_zero.mpr (Finset.mem_erase.mp ht).1.symm
            have heq : (1 - (u : ZMod p) * t) * (1 - t) =
                ((1 - (u : ZMod p) * t) / (1 - t)) * (1 - t) ^ 2 := by
              field_simp [ht1]
            rw [heq, map_mul, quadraticChar_sq_one' ht1, mul_one]
        rw [hbij]
        have htot := sum_quad_char_zero hp_ne2
        have hsp2 := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun w => χ w) (Finset.mem_univ (u : ZMod p))).symm
        linarith
      have hsplit0 : ∑ t : ZMod p, χ ((1 - (u : ZMod p) * t) * (1 - t)) =
          1 + ∑ t : (ZMod p)ˣ, χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) := by
        have hsp := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
          (fun t => χ ((1 - (u : ZMod p) * t) * (1 - t))) (Finset.mem_univ (0 : ZMod p))).symm
        rw [hsp]
        simp only [mul_zero, sub_zero, mul_one, map_one]
        congr 1
        refine (Finset.sum_bij (fun (t : (ZMod p)ˣ) _ => (t : ZMod p)) ?_ ?_ ?_ ?_).symm
        · intro t _; exact Finset.mem_erase.mpr ⟨t.ne_zero, Finset.mem_univ _⟩
        · intro a _ b' _ hab; exact Units.ext hab
        · intro t ht
          exact ⟨Units.mk0 t (Finset.mem_erase.mp ht).1, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      have hint : ∑ t : (ZMod p)ˣ, χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) =
          -χ (u : ZMod p) - 1 := by linarith
      exact_mod_cast hint
    rw [hu1]
    have hrest : ∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
        ψ u * ∑ t : (ZMod p)ˣ, (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) = 2 := by
      have h1 : ∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ),
          ψ u * ∑ t : (ZMod p)ˣ, (χ ((1 - (u : ZMod p) * (t : ZMod p)) * (1 - (t : ZMod p))) : ℂ) =
          -(∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ), ψ u * (χ (u : ZMod p) : ℂ)) -
          (∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ), ψ u) := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun u hu => by rw [hune1 u hu]; ring
      rw [h1]
      have hs1 : ∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ), ψ u = -1 := by
        have hsp := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p)ˣ) ψ (Finset.mem_univ 1)).symm
        rw [hψ_sum, hψ_one] at hsp; linear_combination -hsp
      have hs3 : ∑ u ∈ Finset.univ.erase (1 : (ZMod p)ˣ), ψ u * (χ (u : ZMod p) : ℂ) = -1 := by
        have hsp := (Finset.add_sum_erase (Finset.univ : Finset (ZMod p)ˣ)
          (fun u => ψ u * (χ (u : ZMod p) : ℂ)) (Finset.mem_univ 1)).symm
        rw [hψ3_sum, hψ_one, Units.val_one, map_one] at hsp; linear_combination -hsp
      rw [hs1, hs3]; ring
    rw [hrest]; ring
  let A : ℤ := ∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k))
  let B : ℤ := ∑ k ∈ Finset.range (2 * m), (-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k + 1))
  have hJ_split : J = (A : ℂ) + (B : ℂ) * Complex.I := by
    dsimp only [J]
    have hbij : ∑ t : (ZMod p)ˣ, ψ t * (χ (1 - (t : ZMod p)) : ℂ) =
        ∑ r ∈ Finset.range (4 * m), Complex.I ^ r * (χ (1 - (g : ZMod p) ^ r) : ℂ) := by
      refine Finset.sum_bij (fun t _ => ind t) ?_ ?_ ?_ ?_
      · intro t _; exact Finset.mem_range.mpr (hind_lt t)
      · intro a _ b' _ hab; rw [← hind_eq a, ← hind_eq b', hab]
      · intro r hr
        refine ⟨g ^ r, Finset.mem_univ _, ?_⟩
        have h1 : g ^ ind (g ^ r) = g ^ r := hind_eq (g ^ r)
        have hmod : ind (g ^ r) ≡ r [MOD 4 * m] := by
          rw [← hg_ord]; exact pow_eq_pow_iff_modEq.mp h1
        rw [Nat.ModEq, Nat.mod_eq_of_lt (hind_lt _), Nat.mod_eq_of_lt (Finset.mem_range.mp hr)] at hmod
        exact hmod
      · intro t _
        have ht : (t : ZMod p) = (g : ZMod p) ^ ind t := by
          rw [← Units.val_pow_eq_pow_val, hind_eq t]
        dsimp only [ψ]
        rw [ht]
    rw [hbij]
    have hpair : ∀ n : ℕ, ∑ r ∈ Finset.range (2 * n), Complex.I ^ r * (χ (1 - (g : ZMod p) ^ r) : ℂ) =
        ∑ k ∈ Finset.range n,
          (Complex.I ^ (2 * k) * (χ (1 - (g : ZMod p) ^ (2 * k)) : ℂ) +
           Complex.I ^ (2 * k + 1) * (χ (1 - (g : ZMod p) ^ (2 * k + 1)) : ℂ)) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
        ring
    rw [show 4 * m = 2 * (2 * m) by omega, hpair (2 * m), Finset.sum_add_distrib]
    dsimp only [A, B]
    push_cast
    rw [Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => by rw [pow_mul, Complex.I_sq]
    · refine Finset.sum_congr rfl fun k _ => by rw [pow_succ, pow_mul, Complex.I_sq]; ring
  have hAB_sq : A ^ 2 + B ^ 2 = (p : ℤ) := by
    have h := hJ_norm
    rw [hJ_split, Complex.star_def, map_add, map_mul, map_intCast, map_intCast, Complex.conj_I] at h
    have hC : ((A ^ 2 + B ^ 2 : ℤ) : ℂ) = (p : ℂ) := by
      push_cast; linear_combination h + (B : ℂ) ^ 2 * Complex.I_sq
    exact Int.cast_injective hC
  have hA_odd : Odd A := by
    have hmod2 : A % 2 = 1 := by
      dsimp only [A]
      have hsplit := (Finset.sum_range_add_sum_Ico
        (fun k => (-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k))) (show 1 ≤ 2 * m by omega)).symm
      rw [hsplit, Finset.sum_range_one]
      simp only [mul_zero, pow_zero, sub_self, MulChar.map_zero, zero_add]
      have hterm : ∀ k ∈ Finset.Ico 1 (2 * m),
          ((-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k))) % 2 = 1 := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        have hne : (1 : ZMod p) - (g : ZMod p) ^ (2 * k) ≠ 0 := by
          intro h0
          have hg1 : g ^ (2 * k) = 1 := by ext; exact (sub_eq_zero.mp h0).symm
          have hdvd := orderOf_dvd_of_pow_eq_one hg1
          rw [hg_ord] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        rcases quadraticChar_dichotomy hne with h1 | hm1 <;>
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
          rw [h1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
          rw [h1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
          rw [hm1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
          rw [hm1, hp1]; norm_num
      rw [Finset.sum_int_mod]
      have hcongr : ∑ k ∈ Finset.Ico 1 (2 * m), ((-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k))) % 2 =
          ∑ _k ∈ Finset.Ico 1 (2 * m), (1 : ℤ) := Finset.sum_congr rfl hterm
      rw [hcongr, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      omega
    exact Int.odd_iff.mpr hmod2
  have hB_even : Even B := by
    have hmod2 : B % 2 = 0 := by
      dsimp only [B]
      have hterm : ∀ k ∈ Finset.range (2 * m),
          ((-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k + 1))) % 2 = 1 := by
        intro k hk
        rw [Finset.mem_range] at hk
        have hne : (1 : ZMod p) - (g : ZMod p) ^ (2 * k + 1) ≠ 0 := by
          intro h0
          have hg1 : g ^ (2 * k + 1) = 1 := by ext; exact (sub_eq_zero.mp h0).symm
          have hdvd := orderOf_dvd_of_pow_eq_one hg1
          rw [hg_ord] at hdvd
          have := Nat.le_of_dvd (by omega) hdvd
          omega
        rcases quadraticChar_dichotomy hne with h1 | hm1 <;>
          rcases Nat.even_or_odd k with ⟨r, hr⟩ | ⟨r, hr⟩
        · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
          rw [h1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
          rw [h1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = 1 := by rw [hr, ← two_mul, pow_mul]; norm_num
          rw [hm1, hp1]; norm_num
        · have hp1 : (-1 : ℤ) ^ k = -1 := by rw [hr, pow_succ, pow_mul]; norm_num
          rw [hm1, hp1]; norm_num
      rw [Finset.sum_int_mod]
      have hcongr : ∑ k ∈ Finset.range (2 * m), ((-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k + 1))) % 2 =
          ∑ _k ∈ Finset.range (2 * m), (1 : ℤ) := Finset.sum_congr rfl hterm
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      omega
    exact Int.even_iff.mpr hmod2
  have hF_eq_B : F_neg1 = (-1 : ℤ) ^ m * B := by
    dsimp only [F_neg1, B]
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun k _ => (k + m + 2 * m - 1) % (2 * m)) ?_ ?_ ?_ ?_
    · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
    · intro a ha b' hb' hab
      rw [Finset.mem_range] at ha hb'
      have h1 : (a + (3 * m - 1)) % (2 * m) = (b' + (3 * m - 1)) % (2 * m) := by
        simpa [show a + m + 2 * m - 1 = a + (3 * m - 1) by omega,
          show b' + m + 2 * m - 1 = b' + (3 * m - 1) by omega] using hab
      have h2 : (a + (3 * m - 1) + (m + 1)) % (2 * m) = (b' + (3 * m - 1) + (m + 1)) % (2 * m) := by
        rw [Nat.add_mod, h1, ← Nat.add_mod]
      have ha' : a + (3 * m - 1) + (m + 1) = a + 2 * (2 * m) := by omega
      have hb'' : b' + (3 * m - 1) + (m + 1) = b' + 2 * (2 * m) := by omega
      rw [ha', hb'', Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb'] at h2
      exact h2
    · intro k' hk'
      rw [Finset.mem_range] at hk'
      refine ⟨(k' + m + 1) % (2 * m), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
      rw [show (k' + m + 1) % (2 * m) + m + 2 * m - 1 = (k' + m + 1) % (2 * m) + (3 * m - 1) by omega,
        Nat.add_mod, Nat.mod_mod, ← Nat.add_mod,
        show k' + m + 1 + (3 * m - 1) = k' + 2 * (2 * m) by omega,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk']
    · intro k hk
      rw [Finset.mem_range] at hk
      set k' := (k + m + 2 * m - 1) % (2 * m)
      have h4m : (g : ZMod p) ^ (4 * m) = 1 := by
        have : g ^ (4 * m) = 1 := by rw [← hg_ord, pow_orderOf_eq_one]
        simpa using congr_arg Units.val this
      have hper_g : ∀ N : ℕ, (g : ZMod p) ^ N = (g : ZMod p) ^ (N % (4 * m)) := fun N => by
        conv_lhs => rw [← Nat.div_add_mod N (4 * m)]
        rw [pow_add, pow_mul, h4m, one_pow, one_mul]
      have hpow_rel : (g : ZMod p) * (1 - (g : ZMod p) ^ (2 * k' + 1)) =
          (g : ZMod p) ^ (2 * k) + (g : ZMod p) := by
        rw [mul_sub, mul_one, ← pow_succ', show 2 * k' + 1 + 1 = 2 * k' + 2 by omega]
        have hmod4m : (2 * k' + 2) % (4 * m) = (2 * k + 2 * m) % (4 * m) := by
          have hk'_def : 2 * k' = (2 * (k + m + 2 * m - 1)) % (4 * m) := by
            dsimp only [k']
            rw [show 4 * m = 2 * (2 * m) by omega, Nat.mul_mod_mul_left]
          rw [Nat.add_mod, hk'_def, Nat.mod_mod, ← Nat.add_mod]
          have : 2 * (k + m + 2 * m - 1) + 2 = (2 * k + 2 * m) + 4 * m := by omega
          rw [this, Nat.add_mod_right]
        rw [hper_g (2 * k' + 2), hmod4m, ← hper_g (2 * k + 2 * m), pow_add, hg_2m]
        ring
      have hchi_rel : c k = - χ (1 - (g : ZMod p) ^ (2 * k' + 1)) := by
        dsimp only [c]
        rw [← hpow_rel, map_mul, hg_chi]; ring
      have hsign : (-1 : ℤ) ^ k' = (-1 : ℤ) ^ (k + m + 1) := by
        have hpar : k' % 2 = (k + m + 1) % 2 := by
          dsimp only [k']
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right 2 m)]
          have : k + m + 2 * m - 1 = (k + m + 1) + 2 * (m - 1) := by omega
          rw [this, Nat.add_mul_mod_self_left]
        have hper2 : ∀ N : ℕ, (-1 : ℤ) ^ N = (-1 : ℤ) ^ (N % 2) := fun N => by
          conv_lhs => rw [← Nat.div_add_mod N 2]
          rw [pow_add, pow_mul]; norm_num
        rw [hper2 k', hper2 (k + m + 1), hpar]
      have hm2 : ((-1 : ℤ) ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hchi_rel, hsign, pow_succ (-1 : ℤ), pow_add (-1 : ℤ)]
      linear_combination (-1 : ℤ) ^ k * χ (1 - (g : ZMod p) ^ (2 * k' + 1)) * hm2
  have hA_nat_odd : Odd A.natAbs := by
    rw [← Int.odd_coe_nat]
    rcases Int.natAbs_eq A with h1 | h1
    · rw [← h1]; exact hA_odd
    · have : Odd (-A) := hA_odd.neg; rw [h1, neg_neg] at this; exact this
  have hB_half : ∃ b_nat : ℕ, B.natAbs = 2 * b_nat := by
    obtain ⟨r, hr⟩ := hB_even
    refine ⟨r.natAbs, ?_⟩
    have h1 : B = 2 * r := by omega
    rw [h1, Int.natAbs_mul]; simp
  obtain ⟨b_nat, hb_nat⟩ := hB_half
  have hp_AB : p = A.natAbs ^ 2 + 4 * b_nat ^ 2 := by
    have h1 : (A.natAbs : ℤ) ^ 2 + (B.natAbs : ℤ) ^ 2 = (p : ℤ) := by
      rw [Int.natAbs_sq, Int.natAbs_sq]; exact hAB_sq
    have h2 : (B.natAbs : ℤ) = 2 * (b_nat : ℤ) := by exact_mod_cast hb_nat
    rw [h2] at h1
    have h3 : (p : ℤ) = ((A.natAbs ^ 2 + 4 * b_nat ^ 2 : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      linarith
    exact_mod_cast h3
  have hb_pos : 0 < b_nat := by
    by_contra h0
    have hb0 : b_nat = 0 := by omega
    rw [hb0] at hp_AB
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero] at hp_AB
    have hnsq : ¬ IsSquare p := fun ⟨r, hr⟩ => by
      have hprime := hp.out
      rw [← sq] at hr
      have hdvd : p ∣ r * r := ⟨1, by linarith [hr]⟩
      rcases hprime.dvd_mul.mp hdvd with h | h <;>
      · have hr_pos : 0 < r := by
          by_contra hr0
          have : r = 0 := by omega
          rw [this] at hr; simp at hr; exact hprime.ne_zero hr
        have hle := Nat.le_of_dvd hr_pos h
        nlinarith [hprime.two_le]
    exact hnsq ⟨A.natAbs, by rw [hp_AB, sq]⟩
  have hx_odd : Odd x := by
    have hmod2 : p % 2 = 1 := by omega
    have : x ^ 2 % 2 = 1 := by omega
    rcases Nat.even_or_odd x with ⟨r, hr⟩ | ho
    · rw [hr] at this; ring_nf at this; omega
    · exact ho
  have hb_eq_y : b_nat = y := sum_squares_unique hp.out hA_nat_odd hb_pos hx_odd hy hp_AB hpxy
  change |F_neg1| = 2 * (y : ℤ)
  rw [hF_eq_B, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    ← Int.natCast_natAbs, hb_nat, hb_eq_y]
  push_cast; ring

/-! ### Main Theorem Assembly -/

private lemma main_proof : ∀ (p : ℕ) [Fact p.Prime] (x y : ℕ), p % 4 = 1 → 0 < x → 0 < y →
    p = x ^ 2 + 4 * y ^ 2 →
    ∃ t : ℕ, 0 < t ∧ ∀ d : ℤ, legendreSym p d = -1 →
      |OMA.S_mo_320206.T d p| = 2 ^ ((p - 1) / 2) * (t : ℤ) ^ 2 * (y : ℤ) := by
  intro p hp x y hp4 hx hy hpxy
  set m : ℕ := (p - 1) / 4
  have hp_eq : p = 4 * m + 1 := by omega
  have hm_pos : 0 < m := by have := hp.out.two_le; omega
  obtain ⟨g, hg_cov, hg_ord, hg_2m, hg_chi⟩ := exists_prim_root p m hp_eq
  let χ := quadraticChar (ZMod p)
  have h4m : (g : ZMod p) ^ (4 * m) = 1 := by
    have : g ^ (4 * m) = 1 := by rw [← hg_ord, pow_orderOf_eq_one]
    simpa using congr_arg Units.val this
  have hchi_neg1 : χ (-1) = 1 := by
    rw [← hg_2m, map_pow, hg_chi]; simp [pow_mul]
  have hchi_pow : ∀ k : ℕ, χ ((g : ZMod p) ^ k) = (-1 : ℤ) ^ k := fun k => by
    rw [map_pow, hg_chi]
  let c : ℕ → ℤ := fun k => χ ((g : ZMod p) ^ (2 * k) + (g : ZMod p))
  have hc_per : ∀ k, c (k + 2 * m) = c k := fun k => by
    dsimp only [c]; congr 1
    rw [mul_add, pow_add, show 2 * (2 * m) = 4 * m by omega, h4m, mul_one]
  have hc_mod : ∀ k, c (k % (2 * m)) = c k := fun k => by
    have hdiv := Nat.div_add_mod k (2 * m)
    conv_rhs => rw [← hdiv, add_comm]
    induction (k / (2 * m)) with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← add_assoc, hc_per, ih]
  have hc_pm1 : ∀ k, c k = 1 ∨ c k = -1 := fun k => by
    have hne : (g : ZMod p) ^ (2 * k) + (g : ZMod p) ≠ 0 := by
      intro h0
      have h1 : (g : ZMod p) ^ (2 * k) = -(g : ZMod p) := eq_neg_of_add_eq_zero_left h0
      have hchi := congr_arg χ h1
      rw [hchi_pow, show -(g : ZMod p) = (-1) * (g : ZMod p) by ring, map_mul, hchi_neg1, hg_chi] at hchi
      simp [pow_mul] at hchi
    exact quadraticChar_dichotomy hne
  have hc_anti : ∀ k, k ≤ 2 * m → c (2 * m + 1 - k) = -c k := fun k hk => by
    have hmul : (g : ZMod p) ^ (2 * k) * ((g : ZMod p) ^ (2 * (2 * m + 1 - k)) + (g : ZMod p)) =
        (g : ZMod p) * ((g : ZMod p) ^ (2 * k) + (g : ZMod p)) := by
      rw [mul_add, ← pow_add, show 2 * k + 2 * (2 * m + 1 - k) = 4 * m + 2 by omega, pow_add, h4m, one_mul]
      ring
    have hchi := congr_arg χ hmul
    rw [map_mul, map_mul, hchi_pow, hg_chi] at hchi
    have hp1 : (-1 : ℤ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
    rw [hp1, one_mul, neg_one_mul] at hchi
    exact hchi
  have hc_sum_zero : ∑ k ∈ Finset.range (2 * m), c k = 0 := by
    have hinv : ∑ k ∈ Finset.range (2 * m), c k =
        ∑ k ∈ Finset.range (2 * m), c ((2 * m + 1 - k) % (2 * m)) := by
      refine Finset.sum_bij (fun k _ => (2 * m + 1 - k) % (2 * m)) ?_ ?_ ?_ ?_
      · intro k _; exact Finset.mem_range.mpr (Nat.mod_lt _ (by omega))
      · intro a ha b hb hab
        rw [Finset.mem_range] at ha hb
        by_cases ha1 : a ≤ 1 <;> by_cases hb1 : b ≤ 1
        · rw [show (2 * m + 1 - a) % (2 * m) = 1 - a by
              have : 2 * m + 1 - a = 2 * m + (1 - a) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
            show (2 * m + 1 - b) % (2 * m) = 1 - b by
              have : 2 * m + 1 - b = 2 * m + (1 - b) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hab
          omega
        · rw [show (2 * m + 1 - a) % (2 * m) = 1 - a by
              have : 2 * m + 1 - a = 2 * m + (1 - a) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
            Nat.mod_eq_of_lt (by omega)] at hab
          omega
        · rw [Nat.mod_eq_of_lt (by omega),
            show (2 * m + 1 - b) % (2 * m) = 1 - b by
              have : 2 * m + 1 - b = 2 * m + (1 - b) := by omega
              rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]] at hab
          omega
        · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hab
          omega
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(2 * m + 1 - k) % (2 * m), Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), ?_⟩
        by_cases hk1 : k ≤ 1
        · have h1 : (2 * m + 1 - k) % (2 * m) = 1 - k := by
            have : 2 * m + 1 - k = 2 * m + (1 - k) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : 2 * m + 1 - (1 - k) = 2 * m + k := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have h1 : (2 * m + 1 - k) % (2 * m) = 2 * m + 1 - k := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
      · intro k hk
        rw [Finset.mem_range] at hk
        by_cases hk1 : k ≤ 1
        · have h1 : (2 * m + 1 - k) % (2 * m) = 1 - k := by
            have : 2 * m + 1 - k = 2 * m + (1 - k) := by omega
            rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
          rw [h1]
          have : 2 * m + 1 - (1 - k) = 2 * m + k := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        · have h1 : (2 * m + 1 - k) % (2 * m) = 2 * m + 1 - k := Nat.mod_eq_of_lt (by omega)
          rw [h1]
          have : 2 * m + 1 - (2 * m + 1 - k) = k := by omega
          rw [this, Nat.mod_eq_of_lt (by omega)]
    have hneg : ∑ k ∈ Finset.range (2 * m), c ((2 * m + 1 - k) % (2 * m)) =
        - ∑ k ∈ Finset.range (2 * m), c k := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [hc_mod, hc_anti k (by have := Finset.mem_range.mp hk; omega)]
    linarith
  let gZ : ℤ := ((g : ZMod p).val : ℤ)
  have hgZ_leg : legendreSym p gZ = -1 := by
    change χ (gZ : ZMod p) = -1
    have hcast : (gZ : ZMod p) = (g : ZMod p) := by
      dsimp only [gZ]; exact_mod_cast ZMod.natCast_zmod_val (g : ZMod p)
    rw [hcast]; exact hg_chi
  have hT_complex := det_dft_eq hp_eq g hg_ord hg_chi hc_sum_zero
  obtain ⟨q, hT_int_eq⟩ := circulant_factor_eq hm_pos c (OMA.S_mo_320206.T gZ p)
    hc_per hc_pm1 hc_anti hc_sum_zero hT_complex
  have hFneg1_abs := jacobi_F_neg1_abs hp_eq hy hpxy g hg_cov hg_ord hg_2m hg_chi
  refine ⟨m * q.natAbs, ?_, ?_⟩
  · have hTne : OMA.S_mo_320206.T gZ p ≠ 0 := T_ne_zero hp_eq hgZ_leg
    by_contra h0
    have hmq0 : m * q.natAbs = 0 := by omega
    have hq0 : q = 0 := by
      have : q.natAbs = 0 := (mul_eq_zero.mp hmq0).resolve_left hm_pos.ne'
      exact Int.natAbs_eq_zero.mp this
    rw [hq0, mul_zero, zero_pow two_ne_zero, mul_zero] at hT_int_eq
    exact hTne hT_int_eq
  · intro d hd
    rw [abs_T_eq_of_nonresidue hp_eq hd hgZ_leg, hT_int_eq, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℤ) < 2 ^ (2 * m - 1)), hFneg1_abs,
      abs_of_nonneg (sq_nonneg _)]
    have hq_sq : ((m : ℤ) * q) ^ 2 = ((m * q.natAbs : ℕ) : ℤ) ^ 2 := by
      push_cast; rw [mul_pow, mul_pow, sq_abs]
    rw [hq_sq, show (p - 1) / 2 = 2 * m by omega]
    have hpow : (2 : ℤ) ^ (2 * m - 1) * 2 = (2 : ℤ) ^ (2 * m) := by
      rw [← pow_succ, show 2 * m - 1 + 1 = 2 * m by omega]
    linear_combination (y : ℤ) * ((m * q.natAbs : ℕ) : ℤ) ^ 2 * hpow

end OMA_mo_320206

theorem OMA.solution : type_of% @OMA.S_mo_320206.main := OMA_mo_320206.main_proof
