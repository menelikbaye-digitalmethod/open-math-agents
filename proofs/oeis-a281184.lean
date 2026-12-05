import OMAStatements.S_oeis_a281184
import Mathlib

namespace OMA.Bala
open Polynomial

/-- The operator `φ ↦ X (X+3) φ(X+6) − X (X+2) φ(X+4)` on `ℤ[X]`. -/
noncomputable def Tk : ℤ[X] →ₗ[ℤ] ℤ[X] where
  toFun φ := X * (X + 3) * φ.comp (X + 6) - X * (X + 2) * φ.comp (X + 4)
  map_add' φ ψ := by simp only [add_comp]; ring
  map_smul' c φ := by
    simp only [RingHom.id_apply, zsmul_eq_mul, mul_comp, intCast_comp]
    ring

theorem Tk_apply (φ : ℤ[X]) :
    Tk φ = X * (X + 3) * φ.comp (X + 6) - X * (X + 2) * φ.comp (X + 4) := rfl

/-- (L1) the statement's array is the evaluation of iterates of `Tk`. -/
theorem A_eq_eval (n k : ℕ) :
    OMA.S_oeis_a281184.A n k = ((Tk ^ n) 1).eval (k : ℤ) := by
  induction n generalizing k with
  | zero => simp [OMA.S_oeis_a281184.A]
  | succ n ih =>
    rw [OMA.S_oeis_a281184.A, ih, ih, pow_succ', Module.End.mul_apply, Tk_apply]
    simp only [eval_sub, eval_mul, eval_X, eval_add, eval_ofNat, eval_comp]
    push_cast
    ring

/-! Part I : the key congruence -/

section Leibniz

theorem leibniz_pow {R A : Type*} [CommSemiring R] [CommRing A] [Module R A] (D : A →ₗ[R] A)
    (hD : ∀ x y, D (x * y) = D x * y + x * D y) (n : ℕ) (x y : A) :
    (D ^ n) (x * y) =
      ∑ k ∈ Finset.range (n + 1), n.choose k • ((D ^ (n - k)) x * (D ^ k) y) := by
  have hs : ∀ (m : ℕ) (z : A), D ((D ^ m) z) = (D ^ (m + 1)) z := by
    intro m z
    rw [pow_succ', Module.End.mul_apply]
  induction n with
  | zero => simp
  | succ n IH =>
    have e1 : (D ^ (n + 1)) (x * y) =
        (∑ k ∈ Finset.range (n + 1), n.choose k • ((D ^ (n - k + 1)) x * (D ^ k) y)) +
        ∑ k ∈ Finset.range (n + 1), n.choose k • ((D ^ (n - k)) x * (D ^ (k + 1)) y) := by
      rw [← hs, IH, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_nsmul, hD, hs, hs, smul_add]
    have e2 : (∑ k ∈ Finset.range (n + 1), n.choose k • ((D ^ (n - k + 1)) x * (D ^ k) y)) =
        (∑ k ∈ Finset.range (n + 1),
          n.choose (k + 1) • ((D ^ (n - k)) x * (D ^ (k + 1)) y)) +
        (D ^ (n + 1)) x * (D ^ 0) y := by
      rw [Finset.sum_range_succ' _ n, Finset.sum_range_succ _ n, Nat.choose_zero_right, one_smul,
        Nat.sub_zero, Nat.choose_succ_self, zero_smul, add_zero]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_range] at hk
      have : n - (k + 1) + 1 = n - k := by omega
      rw [this]
    have e3 : (∑ k ∈ Finset.range (n + 1 + 1),
          (n + 1).choose k • ((D ^ (n + 1 - k)) x * (D ^ k) y)) =
        (∑ k ∈ Finset.range (n + 1),
          (n.choose k + n.choose (k + 1)) • ((D ^ (n - k)) x * (D ^ (k + 1)) y)) +
        (D ^ (n + 1)) x * (D ^ 0) y := by
      rw [Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, one_smul, Nat.sub_zero]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ]
    rw [e1, e2, e3]
    simp only [add_smul, Finset.sum_add_distrib]
    abel

theorem leibniz_pow_prime {R A : Type*} [CommSemiring R] [CommRing A] [Module R A]
    (D : A →ₗ[R] A) (hD : ∀ x y, D (x * y) = D x * y + x * D y) (p : ℕ) (hp : p.Prime)
    (hp0 : (p : A) = 0) (x y : A) :
    (D ^ p) (x * y) = (D ^ p) x * y + x * (D ^ p) y := by
  rw [leibniz_pow D hD,
    Finset.sum_eq_add_of_mem 0 p (Finset.mem_range.2 (Nat.succ_pos p))
      (Finset.mem_range.2 (Nat.lt_succ_self p)) hp.pos.ne]
  · simp
  · intro c hc hc2
    rw [Finset.mem_range] at hc
    obtain ⟨d, hd⟩ := hp.dvd_choose_self hc2.1 (by omega : c < p)
    rw [nsmul_eq_mul, hd, Nat.cast_mul, hp0, zero_mul, zero_mul]

end Leibniz

section Quad

variable (p : ℕ)

/-- `B = F[Y][T] / (T^2 - (Y^2 - 1))` with `F = ZMod p`. -/
abbrev BB : Type := QuadraticAlgebra (ZMod p)[X] (X ^ 2 - 1) 0

/-- The derivation `D` with `D Y = T Y^3`, `D T = Y^4`. -/
noncomputable def Dq : BB p →ₗ[ZMod p] BB p where
  toFun x := ⟨derivative x.im * (X ^ 2 - 1) * X ^ 3 + x.im * X ^ 4, derivative x.re * X ^ 3⟩
  map_add' x y := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, derivative_add]
      ring
    · simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, derivative_add]
      ring
  map_smul' c x := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, derivative_smul,
        RingHom.id_apply, smul_add, smul_mul_assoc]
    · simp only [QuadraticAlgebra.re_smul, QuadraticAlgebra.im_smul, derivative_smul,
        RingHom.id_apply, smul_mul_assoc]

theorem Dq_re (x : BB p) :
    (Dq p x).re = derivative x.im * (X ^ 2 - 1) * X ^ 3 + x.im * X ^ 4 := rfl

theorem Dq_im (x : BB p) : (Dq p x).im = derivative x.re * X ^ 3 := rfl

theorem der_sq : derivative (X ^ 2 - 1 : (ZMod p)[X]) = 2 * X := by
  simp
  ring

theorem Dq_mul (x y : BB p) : Dq p (x * y) = Dq p x * y + x * Dq p y := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp only [Dq_re, Dq_im, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, derivative_add, derivative_mul, der_sq,
      derivative_zero, zero_mul, mul_zero, add_zero]
    ring
  · simp only [Dq_re, Dq_im, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, derivative_add, derivative_mul, der_sq,
      derivative_zero, zero_mul, mul_zero, add_zero]
    ring

/-- The embedding `g ↦ g + 0 T`. -/
noncomputable def inj (g : (ZMod p)[X]) : BB p := ⟨g, 0⟩

/-- `g ↦ g T`. -/
noncomputable def jm (g : (ZMod p)[X]) : BB p := ⟨0, g⟩

theorem inj_re (g : (ZMod p)[X]) : (inj p g).re = g := rfl
theorem inj_im (g : (ZMod p)[X]) : (inj p g).im = 0 := rfl
theorem jm_re (g : (ZMod p)[X]) : (jm p g).re = 0 := rfl
theorem jm_im (g : (ZMod p)[X]) : (jm p g).im = g := rfl

theorem inj_add (g h : (ZMod p)[X]) : inj p (g + h) = inj p g + inj p h := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [inj_re]
  · simp [inj_im]

theorem inj_mul (g h : (ZMod p)[X]) : inj p (g * h) = inj p g * inj p h := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [inj_re, inj_im]
  · simp [inj_im]

theorem inj_C (a : ZMod p) : inj p (C a) = a • (1 : BB p) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [inj_re, smul_eq_C_mul, QuadraticAlgebra.re_one]
  · simp [inj_im, QuadraticAlgebra.im_one]

theorem natCast_BB_self : ((p : ℕ) : BB p) = 0 := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [QuadraticAlgebra.re_natCast]
  · simp [QuadraticAlgebra.im_natCast]

section GenericE

theorem E_one (E : BB p →ₗ[ZMod p] BB p) (hE : ∀ x y, E (x * y) = E x * y + x * E y) :
    E 1 = 0 := by
  have h := hE 1 1
  rw [mul_one, mul_one, one_mul] at h
  exact left_eq_add.mp h

theorem E_inj (E : BB p →ₗ[ZMod p] BB p) (hE : ∀ x y, E (x * y) = E x * y + x * E y)
    (g : (ZMod p)[X]) : E (inj p g) = inj p (derivative g) * E (inj p X) := by
  refine Polynomial.induction_on g ?_ ?_ ?_
  · intro a
    rw [inj_C, map_smul, E_one p E hE, smul_zero, derivative_C]
    have : inj p 0 = 0 := rfl
    rw [this, zero_mul]
  · intro f g hf hg
    rw [inj_add, map_add, hf, hg, derivative_add, inj_add, add_mul]
  · intro n a ih
    have hd : derivative (C a * X ^ n * X) = derivative (C a * X ^ n) * X + C a * X ^ n := by
      rw [derivative_mul, derivative_X, mul_one]
    rw [pow_succ X n, ← mul_assoc, hd, inj_mul, hE, ih, inj_add,
      inj_mul p (derivative (C a * X ^ n)) X]
    ring

end GenericE

theorem Dq_parity (n : ℕ) (x : BB p) :
    (x.im = 0 → ((Dq p ^ (2 * n + 1)) x).re = 0) ∧
    (x.re = 0 → ((Dq p ^ (2 * n + 1)) x).im = 0) := by
  induction n with
  | zero =>
    simp only [Nat.mul_zero, zero_add, pow_one]
    constructor <;> intro h <;> simp [Dq_re, Dq_im, h]
  | succ n ih =>
    have e : 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 := by ring
    rw [e, pow_succ' (Dq p), pow_succ' (Dq p), Module.End.mul_apply, Module.End.mul_apply]
    constructor
    · intro h
      have h1 := ih.1 h
      simp [Dq_re, Dq_im, h1]
    · intro h
      have h1 := ih.2 h
      simp [Dq_re, Dq_im, h1]

/-- The operator `Δ` on `F[Y]`, the restriction of `D ∘ D`. -/
noncomputable def DL : (ZMod p)[X] →ₗ[ZMod p] (ZMod p)[X] where
  toFun g := derivative (derivative g * X ^ 3) * (X ^ 2 - 1) * X ^ 3 + derivative g * X ^ 3 * X ^ 4
  map_add' f g := by
    simp only [derivative_add, add_mul]
    ring
  map_smul' c g := by
    simp only [derivative_smul, smul_mul_assoc, smul_add, RingHom.id_apply]

theorem DL_apply (g : (ZMod p)[X]) : DL p g =
    derivative (derivative g * X ^ 3) * (X ^ 2 - 1) * X ^ 3 + derivative g * X ^ 3 * X ^ 4 := rfl

theorem Dq_inj (g : (ZMod p)[X]) : Dq p (inj p g) = jm p (derivative g * X ^ 3) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [Dq_re, inj_im, jm_re]
  · simp [Dq_im, inj_re, jm_im]

theorem Dq_jm (g : (ZMod p)[X]) :
    Dq p (jm p g) = inj p (derivative g * (X ^ 2 - 1) * X ^ 3 + g * X ^ 4) := by
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [Dq_re, inj_re, jm_im]
  · simp [Dq_im, inj_im, jm_re]

theorem Dq_Dq_inj (g : (ZMod p)[X]) : Dq p (Dq p (inj p g)) = inj p (DL p g) := by
  rw [Dq_inj, Dq_jm, DL_apply]

theorem Dq_pow_inj (n : ℕ) (g : (ZMod p)[X]) :
    (Dq p ^ (2 * n)) (inj p g) = inj p ((DL p ^ n) g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, pow_succ' (Dq p), pow_succ' (Dq p), Module.End.mul_apply, Module.End.mul_apply, ih,
      Dq_Dq_inj, pow_succ' (DL p), Module.End.mul_apply]

/-- `α`, the `re` part of `D^p T`. -/
noncomputable def alpha : (ZMod p)[X] := ((Dq p ^ p) (jm p 1)).re

/-- `β`, the `im` part of `D^p Y`. -/
noncomputable def beta : (ZMod p)[X] := ((Dq p ^ p) (inj p X)).im

section Odd

variable {p}

theorem Ep_mul (hp : p.Prime) (x y : BB p) :
    (Dq p ^ p) (x * y) = (Dq p ^ p) x * y + x * (Dq p ^ p) y :=
  leibniz_pow_prime (Dq p) (Dq_mul p) p hp (natCast_BB_self p) x y

theorem Ep_T {h : ℕ} (hodd : p = 2 * h + 1) : (Dq p ^ p) (jm p 1) = inj p (alpha p) := by
  have h1 := (Dq_parity p h (jm p 1)).2 (jm_re p 1)
  rw [← hodd] at h1
  refine QuadraticAlgebra.ext ?_ ?_
  · rfl
  · rw [h1, inj_im]

theorem Ep_X {h : ℕ} (hodd : p = 2 * h + 1) : (Dq p ^ p) (inj p X) = jm p (beta p) := by
  have h1 := (Dq_parity p h (inj p X)).1 (inj_im p X)
  rw [← hodd] at h1
  refine QuadraticAlgebra.ext ?_ ?_
  · rw [h1, jm_re]
  · rfl

theorem Ep_inj (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (g : (ZMod p)[X]) :
    (Dq p ^ p) (inj p g) = jm p (derivative g * beta p) := by
  rw [E_inj p _ (Ep_mul hp), Ep_X hodd]
  refine QuadraticAlgebra.ext ?_ ?_
  · simp [inj_re, inj_im, jm_re, jm_im]
  · simp [inj_re, inj_im, jm_re, jm_im]

theorem two_ne_zero_P (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) : (2 : (ZMod p)[X]) ≠ 0 := by
  have h2 : ((2 : ℕ) : (ZMod p)[X]) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ZMod p)[X] p]
    intro hd
    have := Nat.le_of_dvd two_pos hd
    have := hp.two_le
    omega
  exact_mod_cast h2

theorem alpha_eq (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) : alpha p = X * beta p := by
  have := Fact.mk hp
  have h1 := Ep_mul hp (jm p 1) (jm p 1)
  have e : jm p 1 * jm p 1 = inj p (X ^ 2 - 1) := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp [inj_re, jm_re, jm_im]
    · simp [inj_im, jm_re, jm_im]
  rw [e, Ep_inj hp hodd, Ep_T hodd, der_sq] at h1
  have h2 := congrArg QuadraticAlgebra.im h1
  simp only [jm_im, jm_re, inj_re, inj_im, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul,
    mul_one, mul_zero, zero_mul, add_zero, zero_add] at h2
  have h3 : (2 : (ZMod p)[X]) * alpha p = 2 * (X * beta p) := by
    linear_combination -h2
  exact mul_left_cancel₀ (two_ne_zero_P hp hodd) h3

theorem alpha_der (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) : X * derivative (alpha p) = 4 * alpha p := by
  have := Fact.mk hp
  have e : Dq p (jm p 1) = inj p (X ^ 4) := by
    rw [Dq_jm]
    congr 1
    simp
  have h1 : (Dq p ^ p) (Dq p (jm p 1)) = Dq p ((Dq p ^ p) (jm p 1)) := by
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ (Dq p), ← pow_succ' (Dq p)]
  rw [e, Ep_inj hp hodd, Ep_T hodd, Dq_inj] at h1
  have h2 := congrArg QuadraticAlgebra.im h1
  simp only [jm_im] at h2
  have h3 : derivative (X ^ 4 : (ZMod p)[X]) = 4 * X ^ 3 := by
    rw [derivative_X_pow, map_natCast]
    norm_num
  rw [h3] at h2
  have h4 : (X ^ 3 : (ZMod p)[X]) * (X * derivative (alpha p)) = X ^ 3 * (4 * alpha p) := by
    have ha := alpha_eq hp hodd
    linear_combination (-X : (ZMod p)[X]) * h2 - 4 * X ^ 3 * ha
  exact mul_left_cancel₀ (pow_ne_zero 3 X_ne_zero) h4

theorem alpha_coeff (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (i : ℕ) (hi : (alpha p).coeff i ≠ 0) : (i : ZMod p) = 4 := by
  have := Fact.mk hp
  have h1 := congrArg (fun q => coeff q i) (alpha_der hp hodd)
  have h2 : (alpha p).coeff i * (i : ZMod p) = 4 * (alpha p).coeff i := by
    cases i with
    | zero =>
      simp only [coeff_X_mul_zero, coeff_ofNat_mul] at h1
      rw [← h1]
      simp
    | succ j =>
      simp only [coeff_X_mul, coeff_derivative, coeff_ofNat_mul] at h1
      rw [← h1]
      push_cast
      ring
  have h3 : (alpha p).coeff i * ((i : ZMod p) - 4) = 0 := by
    linear_combination h2
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hi
  · exact sub_eq_zero.mp h4

theorem key_DL (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (g : (ZMod p)[X]) :
    X ^ 4 * (DL p ^ (h + 1)) g = alpha p * DL p g := by
  have h1 : (Dq p ^ (2 * (h + 1))) (inj p g) = (Dq p ^ p) (Dq p (inj p g)) := by
    have e2 : 2 * (h + 1) = p + 1 := by omega
    rw [e2, pow_succ (Dq p), Module.End.mul_apply]
  rw [Dq_pow_inj, Dq_inj] at h1
  have e : jm p (derivative g * X ^ 3) = jm p 1 * inj p (derivative g * X ^ 3) := by
    refine QuadraticAlgebra.ext ?_ ?_
    · simp [inj_re, inj_im, jm_re, jm_im]
    · simp [inj_re, inj_im, jm_re, jm_im]
  rw [e, Ep_mul hp, Ep_inj hp hodd, Ep_T hodd] at h1
  have h2 := congrArg QuadraticAlgebra.re h1
  simp only [jm_im, jm_re, inj_re, inj_im, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul,
    mul_one, mul_zero, zero_mul, add_zero, zero_add] at h2
  rw [h2, DL_apply, alpha_eq hp hodd]
  ring

end Odd

end Quad

section Pairing

variable (p : ℕ)

/-- The pairing `⟨φ, g⟩ = Σ_m coeff_m(g) φ(m)`, as a linear map in `g`. -/
noncomputable def pairL (φ : (ZMod p)[X]) : (ZMod p)[X] →ₗ[ZMod p] ZMod p :=
  Polynomial.lsum (fun m => (φ.eval (m : ZMod p)) • LinearMap.id)

theorem pairL_X_pow (φ : (ZMod p)[X]) (k : ℕ) : pairL p φ (X ^ k) = φ.eval (k : ZMod p) := by
  rw [pairL, Polynomial.lsum_apply, ← monomial_one_right_eq_X_pow, sum_monomial_index]
  · simp
  · simp

theorem pairL_C_mul (φ : (ZMod p)[X]) (c : ZMod p) (g : (ZMod p)[X]) :
    pairL p φ (C c * g) = c * pairL p φ g := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

theorem lin_ext_pow {W : Type*} [AddCommMonoid W] [Module (ZMod p) W]
    (f g : (ZMod p)[X] →ₗ[ZMod p] W) (h : ∀ n, f (X ^ n) = g (X ^ n)) : f = g := by
  apply Polynomial.lhom_ext'
  intro n
  apply LinearMap.ext_ring
  rw [LinearMap.comp_apply, LinearMap.comp_apply, monomial_one_right_eq_X_pow]
  exact h n

theorem pairL_X_pow_mul (φ : (ZMod p)[X]) (i : ℕ) (g : (ZMod p)[X]) :
    pairL p φ (X ^ i * g) = pairL p (φ.comp (X + C (i : ZMod p))) g := by
  have key := lin_ext_pow p ((pairL p φ).comp (LinearMap.mulLeft (ZMod p) (X ^ i)))
    (pairL p (φ.comp (X + C (i : ZMod p)))) (fun n => by
      rw [LinearMap.comp_apply, LinearMap.mulLeft_apply, ← pow_add, pairL_X_pow, pairL_X_pow,
        eval_comp, eval_add, eval_X, eval_C]
      push_cast
      rw [add_comm])
  exact LinearMap.congr_fun key g

/-- The operator `Tk` over `ZMod p`. -/
noncomputable def TF (φ : (ZMod p)[X]) : (ZMod p)[X] :=
  X * (X + 3) * φ.comp (X + 6) - X * (X + 2) * φ.comp (X + 4)

theorem DL_X_pow (n : ℕ) : DL p (X ^ n) =
    C ((n : ZMod p) * (n + 3)) * X ^ (n + 6) - C ((n : ZMod p) * (n + 2)) * X ^ (n + 4) := by
  cases n with
  | zero => simp [DL_apply]
  | succ m =>
    have e1 : derivative (X ^ (m + 1) : (ZMod p)[X]) * X ^ 3 = C ((m : ZMod p) + 1) * X ^ (m + 3) := by
      rw [derivative_X_pow]
      simp
      ring
    have e2 : derivative (C ((m : ZMod p) + 1) * X ^ (m + 3)) =
        C (((m : ZMod p) + 1) * (m + 3)) * X ^ (m + 2) := by
      rw [derivative_C_mul, derivative_X_pow]
      simp
      ring
    have e3 : derivative (X ^ (m + 1) : (ZMod p)[X]) * X ^ 3 * X ^ 4 =
        C ((m : ZMod p) + 1) * X ^ (m + 3) * X ^ 4 := by rw [e1]
    rw [DL_apply, e3, e1, e2]
    simp only [map_add, map_mul, map_natCast, map_one, map_ofNat, Nat.cast_add, Nat.cast_one]
    ring

theorem pairL_DL (φ g : (ZMod p)[X]) : pairL p φ (DL p g) = pairL p (TF p φ) g := by
  have key := lin_ext_pow p ((pairL p φ).comp (DL p)) (pairL p (TF p φ)) (fun n => by
      rw [LinearMap.comp_apply, DL_X_pow, map_sub, pairL_C_mul, pairL_C_mul, pairL_X_pow,
        pairL_X_pow, pairL_X_pow, TF]
      simp only [eval_sub, eval_mul, eval_X, eval_add, eval_ofNat, eval_comp]
      push_cast
      ring)
  exact LinearMap.congr_fun key g

theorem pairL_DL_pow (n : ℕ) (φ g : (ZMod p)[X]) :
    pairL p φ ((DL p ^ n) g) = pairL p ((TF p)^[n] φ) g := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' (DL p), Module.End.mul_apply, pairL_DL, ih, Function.iterate_succ_apply]

theorem pairL_mul_of_coeff (a : (ZMod p)[X]) (ha : ∀ i, a.coeff i ≠ 0 → (i : ZMod p) = 4)
    (φ u : (ZMod p)[X]) : pairL p φ (a * u) = a.eval 1 * pairL p φ (X ^ 4 * u) := by
  have e : a * u = ∑ i ∈ a.support, C (a.coeff i) * (X ^ i * u) := by
    conv_lhs => rw [a.as_sum_support_C_mul_X_pow, Finset.sum_mul]
    simp only [mul_assoc]
  rw [e, map_sum, eval_eq_sum, sum_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [pairL_C_mul, pairL_X_pow_mul, ha i (mem_support_iff.mp hi), pairL_X_pow_mul]
  simp

theorem key_F {p : ℕ} (hp : p.Prime) {h : ℕ} (hodd : p = 2 * h + 1) (ψ : (ZMod p)[X]) (k : ℕ) :
    ((TF p)^[h + 1] ψ).eval (k : ZMod p) = (alpha p).eval 1 * (TF p ψ).eval (k : ZMod p) := by
  have hφ : (ψ.comp (X - C 4)).comp (X + C ((4 : ℕ) : ZMod p)) = ψ := by
    simp [comp_assoc]
  have hk : ∀ u, pairL p ψ u = pairL p (ψ.comp (X - C 4)) (X ^ 4 * u) := fun u => by
    rw [pairL_X_pow_mul, hφ]
  rw [← pairL_X_pow p _ k, ← pairL_X_pow p _ k, ← pairL_DL_pow, ← pairL_DL, hk, key_DL hp hodd,
    pairL_mul_of_coeff p _ (alpha_coeff hp hodd), ← hk]

theorem map_Tk (φ : ℤ[X]) : (Tk φ).map (Int.castRingHom (ZMod p)) =
    TF p (φ.map (Int.castRingHom (ZMod p))) := by
  simp [Tk_apply, TF, Polynomial.map_comp]

theorem map_Tk_pow (n : ℕ) (φ : ℤ[X]) : ((Tk ^ n) φ).map (Int.castRingHom (ZMod p)) =
    (TF p)^[n] (φ.map (Int.castRingHom (ZMod p))) := by
  induction n generalizing φ with
  | zero => simp
  | succ n ih =>
    rw [pow_succ Tk, Module.End.mul_apply, ih, map_Tk, Function.iterate_succ_apply]

end Pairing

theorem key_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) :
    ∃ lam : ℤ, ∀ (φ : ℤ[X]) (k : ℤ),
      (p : ℤ) ∣ (((Tk ^ ((p + 1) / 2)) φ) - lam • (Tk φ)).eval k := by
  have := Fact.mk hp
  obtain ⟨h, hodd⟩ := hp.odd_of_ne_two hp2
  refine ⟨(((alpha p).eval 1).val : ℤ), fun φ k => ?_⟩
  have e : (p + 1) / 2 = h + 1 := by omega
  have hc : ∀ Q : ℤ[X], ((Q.eval k : ℤ) : ZMod p) =
      (Q.map (Int.castRingHom (ZMod p))).eval (k : ZMod p) := fun Q => by
    rw [eval_intCast_map]
    rfl
  have hk : (k : ZMod p) = (((k : ZMod p).val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val _).symm
  rw [e, ← ZMod.intCast_zmod_eq_zero_iff_dvd, hc, Polynomial.map_sub, zsmul_eq_mul,
    Polynomial.map_mul, Polynomial.map_intCast, map_Tk_pow, map_Tk, eval_sub, eval_mul,
    eval_intCast, hk, key_F hp hodd]
  simp

theorem Tk_eval_mod2 (ψ : ℤ[X]) (k : ℤ) : (2 : ℤ) ∣ (Tk ψ).eval k - k * ψ.eval k := by
  obtain ⟨a, ha⟩ := sub_dvd_eval_sub (k + 6) k ψ
  obtain ⟨b, hb⟩ := sub_dvd_eval_sub (k + 4) k ψ
  rw [Tk_apply]
  simp only [eval_sub, eval_mul, eval_X, eval_add, eval_ofNat, eval_comp]
  have ha' : ψ.eval (k + 6) = ψ.eval k + 6 * a := by linear_combination ha
  have hb' : ψ.eval (k + 4) = ψ.eval k + 4 * b := by linear_combination hb
  rw [ha', hb']
  exact ⟨k * (k + 3) * 3 * a - k * (k + 2) * 2 * b, by ring⟩

theorem key_two (φ : ℤ[X]) (k : ℤ) : (2 : ℤ) ∣ (((Tk ^ 2) φ) - Tk φ).eval k := by
  obtain ⟨a, ha⟩ := Tk_eval_mod2 (Tk φ) k
  obtain ⟨b, hb⟩ := Tk_eval_mod2 φ k
  obtain ⟨c, hc⟩ := (Int.even_mul_pred_self k).two_dvd
  rw [pow_two, Module.End.mul_apply, eval_sub]
  exact ⟨a + (k - 1) * b + c * φ.eval k, by
    linear_combination ha + (k - 1) * hb + φ.eval k * hc⟩

/-! ## Part II: lifting to prime powers -/

/-- pointwise divisibility by `p ^ e` -/
def NN (p e : ℕ) (ψ : ℤ[X]) : Prop := ∀ k : ℤ, ((p : ℤ) ^ e) ∣ ψ.eval k

theorem NN_zero (p e : ℕ) : NN p e 0 := fun k => by
  rw [eval_zero]; exact dvd_zero _

theorem NN_add {p e : ℕ} {a b : ℤ[X]} (ha : NN p e a) (hb : NN p e b) : NN p e (a + b) :=
  fun k => by rw [eval_add]; exact dvd_add (ha k) (hb k)

theorem NN_mul_left {p e : ℕ} (c : ℤ[X]) {a : ℤ[X]} (ha : NN p e a) : NN p e (c * a) :=
  fun k => by rw [eval_mul]; exact Dvd.dvd.mul_left (ha k) _

theorem NN_smul {p e : ℕ} (c : ℤ) {a : ℤ[X]} (ha : NN p e a) : NN p e (c • a) := by
  rw [smul_eq_C_mul]; exact NN_mul_left _ ha

theorem NN_Tk {p e : ℕ} {a : ℤ[X]} (ha : NN p e a) : NN p e (Tk a) := fun k => by
  rw [Tk_apply]
  simp only [eval_sub, eval_mul, eval_comp]
  exact dvd_sub (Dvd.dvd.mul_left (ha _) _) (Dvd.dvd.mul_left (ha _) _)

theorem aeval_Tk_induction (P : Module.End ℤ ℤ[X] → Prop)
    (hsmul : ∀ c : ℤ, P (c • (1 : Module.End ℤ ℤ[X])))
    (hadd : ∀ L1 L2, P L1 → P L2 → P (L1 + L2))
    (hmul : ∀ L, P L → P (L * Tk)) (q : ℤ[X]) : P (aeval Tk q) := by
  induction q using Polynomial.induction_on with
  | C a => rw [aeval_C, Algebra.algebraMap_eq_smul_one]; exact hsmul a
  | add f g hf hg => rw [map_add]; exact hadd _ _ hf hg
  | monomial n a ih =>
    have h : aeval Tk (C a * X ^ (n + 1)) = aeval Tk (C a * X ^ n) * Tk := by
      rw [pow_succ, ← mul_assoc, map_mul, aeval_X]
    rw [h]; exact hmul _ ih

theorem lin_C_mul (L : Module.End ℤ ℤ[X]) (c : ℤ) (d : ℤ[X]) : L (C c * d) = C c * L d := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem aeval_mul_apply (r q φ : ℤ[X]) :
    aeval Tk (r * q) φ = aeval Tk r (aeval Tk q φ) := by
  rw [map_mul, Module.End.mul_apply]

theorem NN_aeval {p e : ℕ} (q : ℤ[X]) : ∀ ψ : ℤ[X], NN p e ψ → NN p e (aeval Tk q ψ) := by
  refine aeval_Tk_induction (fun L => ∀ ψ : ℤ[X], NN p e ψ → NN p e (L ψ)) ?_ ?_ ?_ q
  · intro c ψ h
    rw [LinearMap.smul_apply, Module.End.one_apply]
    exact NN_smul c h
  · intro L1 L2 h1 h2 ψ h
    rw [LinearMap.add_apply]
    exact NN_add (h1 ψ h) (h2 ψ h)
  · intro L hL ψ h
    rw [Module.End.mul_apply]
    exact hL _ (NN_Tk h)

theorem comm_aeval (p : ℕ) (g : ℤ[X]) (h4 : C (p : ℤ) ∣ g.comp (X + 4) - g)
    (h6 : C (p : ℤ) ∣ g.comp (X + 6) - g) (q : ℤ[X]) :
    ∀ ψ : ℤ[X], C (p : ℤ) ∣ aeval Tk q (g * ψ) - g * aeval Tk q ψ := by
  refine aeval_Tk_induction
    (fun L => ∀ ψ : ℤ[X], C (p : ℤ) ∣ L (g * ψ) - g * L ψ) ?_ ?_ ?_ q
  · intro c ψ
    simp only [LinearMap.smul_apply, Module.End.one_apply, mul_smul_comm, sub_self, dvd_zero]
  · intro L1 L2 h1 h2 ψ
    obtain ⟨d1, hd1⟩ := h1 ψ
    obtain ⟨d2, hd2⟩ := h2 ψ
    refine ⟨d1 + d2, ?_⟩
    rw [LinearMap.add_apply, LinearMap.add_apply]
    linear_combination hd1 + hd2
  · intro L hL ψ
    obtain ⟨d4, hd4⟩ := h4
    obtain ⟨d6, hd6⟩ := h6
    obtain ⟨t, e1⟩ : ∃ t : ℤ[X], Tk (g * ψ) = g * Tk ψ + C (p : ℤ) * t := by
      refine ⟨X * (X + 3) * ψ.comp (X + 6) * d6 - X * (X + 2) * ψ.comp (X + 4) * d4, ?_⟩
      rw [Tk_apply, Tk_apply, mul_comp, mul_comp]
      linear_combination (X * (X + 3) * ψ.comp (X + 6)) * hd6 - (X * (X + 2) * ψ.comp (X + 4)) * hd4
    obtain ⟨d, hd⟩ := hL (Tk ψ)
    rw [Module.End.mul_apply, Module.End.mul_apply, e1, map_add, lin_C_mul]
    exact ⟨d + L t, by linear_combination hd⟩

theorem C_dvd_of_map_eq_zero (p : ℕ) (f : ℤ[X])
    (h : f.map (Int.castRingHom (ZMod p)) = 0) : C (p : ℤ) ∣ f := by
  rw [C_dvd_iff_dvd_coeff]
  intro i
  have h2 := congrArg (fun g => g.coeff i) h
  simp only [coeff_map, coeff_zero, eq_intCast] at h2
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h2

theorem varpi_comp (p : ℕ) [Fact p.Prime] (c : ℤ) :
    C (p : ℤ) ∣ (X ^ p - X : ℤ[X]).comp (X + C c) - (X ^ p - X) := by
  apply C_dvd_of_map_eq_zero
  simp only [sub_comp, pow_comp, X_comp, Polynomial.map_sub, Polynomial.map_pow, map_X,
    Polynomial.map_add, map_C]
  rw [add_pow_char, ← C_pow, ZMod.pow_card]
  ring

theorem varpi_pow_comp (p : ℕ) [Fact p.Prime] (c : ℤ) (m : ℕ) :
    C (p : ℤ) ∣ ((X ^ p - X : ℤ[X]) ^ m).comp (X + C c) - (X ^ p - X) ^ m := by
  rw [pow_comp]
  exact dvd_trans (varpi_comp p c) (sub_dvd_pow_sub_pow _ _ m)

theorem int_pow_card_dvd (p : ℕ) [Fact p.Prime] (k : ℤ) : (p : ℤ) ∣ k ^ p - k := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
  push_cast
  rw [ZMod.pow_card, sub_self]

/-- (a): pointwise vanishing mod `p` gives membership in the ideal `(p, X^p - X)`. -/
theorem exists_of_eval_dvd (p : ℕ) [Fact p.Prime] (f : ℤ[X])
    (h : ∀ k : ℤ, (p : ℤ) ∣ f.eval k) :
    ∃ a b : ℤ[X], f = C (p : ℤ) * a + (X ^ p - X) * b := by
  have hp : p.Prime := Fact.out
  have hmonic : (X ^ p - X : ℤ[X]).Monic := by
    apply (monic_X_pow p).sub_of_left
    rw [degree_X_pow, degree_X]
    exact_mod_cast hp.one_lt
  have hdeg : (X ^ p - X : ℤ[X]).natDegree = p := by
    rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    rw [natDegree_X_pow, natDegree_X]; exact hp.one_lt
  have hne : (X ^ p - X : ℤ[X]) ≠ 1 := by
    intro h1
    have h2 := congrArg natDegree h1
    rw [hdeg, natDegree_one] at h2
    exact hp.ne_zero h2
  have hdiv := modByMonic_add_div f (X ^ p - X : ℤ[X])
  have hr : ∀ k : ℤ, (p : ℤ) ∣ (f %ₘ (X ^ p - X)).eval k := by
    intro k
    have e1 : f %ₘ (X ^ p - X) = f - (X ^ p - X) * (f /ₘ (X ^ p - X)) := by
      linear_combination hdiv
    rw [e1]
    simp only [eval_sub, eval_mul, eval_pow, eval_X]
    exact dvd_sub (h k) (Dvd.dvd.mul_right (int_pow_card_dvd p k) _)
  have hzero : (f %ₘ (X ^ p - X)).map (Int.castRingHom (ZMod p)) = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ Finset.univ
    · intro x _
      obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
      rw [eval_intCast_map, eq_intCast]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (hr k)
    · rw [Finset.card_univ, ZMod.card]
      refine lt_of_le_of_lt natDegree_map_le ?_
      have h3 := natDegree_modByMonic_lt f hmonic hne
      rw [hdeg] at h3
      exact h3
  obtain ⟨a, ha⟩ := C_dvd_of_map_eq_zero p _ hzero
  exact ⟨a, f /ₘ (X ^ p - X), by rw [← ha]; exact hdiv.symm⟩

/-- (c) -/
theorem zpow_mem (p : ℕ) [Fact p.Prime] (z : ℤ[X])
    (hz : ∀ (φ : ℤ[X]) (k : ℤ), (p : ℤ) ∣ (aeval Tk z φ).eval k) (m : ℕ) :
    ∀ φ : ℤ[X], ∃ b c : ℤ[X], aeval Tk (z ^ m) φ = C (p : ℤ) * b + (X ^ p - X) ^ m * c := by
  induction m with
  | zero =>
    intro φ
    refine ⟨0, φ, ?_⟩
    rw [pow_zero, pow_zero, map_one, Module.End.one_apply]; ring
  | succ m ih =>
    intro φ
    obtain ⟨b, c, hbc⟩ := ih φ
    have h4 : C (p : ℤ) ∣ ((X ^ p - X : ℤ[X]) ^ m).comp (X + 4) - (X ^ p - X) ^ m := by
      have h := varpi_pow_comp p 4 m
      have e : (C (4 : ℤ) : ℤ[X]) = 4 := by simp
      rw [e] at h; exact h
    have h6 : C (p : ℤ) ∣ ((X ^ p - X : ℤ[X]) ^ m).comp (X + 6) - (X ^ p - X) ^ m := by
      have h := varpi_pow_comp p 6 m
      have e : (C (6 : ℤ) : ℤ[X]) = 6 := by simp
      rw [e] at h; exact h
    obtain ⟨d, hd⟩ := comm_aeval p _ h4 h6 z c
    obtain ⟨b', c', hbc'⟩ := exists_of_eval_dvd p (aeval Tk z c) (hz c)
    refine ⟨aeval Tk z b + d + (X ^ p - X) ^ m * b', c', ?_⟩
    rw [pow_succ', aeval_mul_apply, hbc, map_add, lin_C_mul, pow_succ]
    linear_combination hd + (X ^ p - X) ^ m * hbc'

/-- level sets -/
def II (p e i : ℕ) (q : ℤ[X]) : Prop :=
  ∀ φ : ℤ[X], ∃ a : ℤ[X], NN p e (aeval Tk q φ - C ((p : ℤ) ^ i) * a)

def Lv (p e i : ℕ) (q : ℤ[X]) : Prop :=
  ∀ (j : ℕ) (q' : ℤ[X]), II p e j q' → II p e (j + i) (q * q')

theorem II_zero_level (p e : ℕ) (q : ℤ[X]) : II p e 0 q := fun φ =>
  ⟨aeval Tk q φ, by rw [pow_zero, C_1, one_mul, sub_self]; exact NN_zero p e⟩

theorem II_final {p e : ℕ} {q : ℤ[X]} (h : II p e e q) (φ : ℤ[X]) : NN p e (aeval Tk q φ) := by
  obtain ⟨a, ha⟩ := h φ
  have e1 : aeval Tk q φ = (aeval Tk q φ - C ((p : ℤ) ^ e) * a) + C ((p : ℤ) ^ e) * a := by ring
  rw [e1]
  refine NN_add ha ?_
  intro k
  rw [eval_mul, eval_C]
  exact dvd_mul_right _ _

theorem II_mono {p e i i' : ℕ} (hi : i' ≤ i) {q : ℤ[X]} (h : II p e i q) : II p e i' q := by
  intro φ
  obtain ⟨a, ha⟩ := h φ
  refine ⟨C ((p : ℤ) ^ (i - i')) * a, ?_⟩
  have e1 : C ((p : ℤ) ^ i') * (C ((p : ℤ) ^ (i - i')) * a) = C ((p : ℤ) ^ i) * a := by
    rw [← mul_assoc, ← C_mul, ← pow_add, Nat.add_sub_cancel' hi]
  rw [e1]; exact ha

theorem II_add {p e i : ℕ} {q1 q2 : ℤ[X]} (h1 : II p e i q1) (h2 : II p e i q2) :
    II p e i (q1 + q2) := by
  intro φ
  obtain ⟨a1, ha1⟩ := h1 φ
  obtain ⟨a2, ha2⟩ := h2 φ
  refine ⟨a1 + a2, ?_⟩
  have e1 : aeval Tk (q1 + q2) φ - C ((p : ℤ) ^ i) * (a1 + a2)
      = (aeval Tk q1 φ - C ((p : ℤ) ^ i) * a1) + (aeval Tk q2 φ - C ((p : ℤ) ^ i) * a2) := by
    rw [map_add, LinearMap.add_apply]; ring
  rw [e1]; exact NN_add ha1 ha2

theorem Lv_zero_level (p e : ℕ) (r : ℤ[X]) : Lv p e 0 r := by
  intro j q' h φ
  obtain ⟨a, ha⟩ := h φ
  refine ⟨aeval Tk r a, ?_⟩
  have e1 : aeval Tk (r * q') φ - C ((p : ℤ) ^ (j + 0)) * aeval Tk r a
      = aeval Tk r (aeval Tk q' φ - C ((p : ℤ) ^ j) * a) := by
    rw [map_sub, lin_C_mul, aeval_mul_apply, add_zero]
  rw [e1]; exact NN_aeval r _ ha

theorem Lv_mono {p e i i' : ℕ} (hi : i' ≤ i) {q : ℤ[X]} (h : Lv p e i q) : Lv p e i' q :=
  fun j q' hq' => II_mono (Nat.add_le_add_left hi j) (h j q' hq')

theorem Lv_zero_poly (p e i : ℕ) : Lv p e i 0 := by
  intro j q' _ φ
  refine ⟨0, ?_⟩
  rw [zero_mul, map_zero, LinearMap.zero_apply, mul_zero, sub_self]
  exact NN_zero p e

theorem Lv_add {p e i : ℕ} {q1 q2 : ℤ[X]} (h1 : Lv p e i q1) (h2 : Lv p e i q2) :
    Lv p e i (q1 + q2) := by
  intro j q' h
  rw [add_mul]
  exact II_add (h1 j q' h) (h2 j q' h)

theorem Lv_sum {p e i : ℕ} {ι : Type} (s : Finset ι) (f : ι → ℤ[X])
    (h : ∀ x ∈ s, Lv p e i (f x)) : Lv p e i (∑ x ∈ s, f x) :=
  Finset.sum_induction f (Lv p e i) (fun _ _ => Lv_add) (Lv_zero_poly p e i) h

theorem Lv_mul {p e i i' : ℕ} {q q' : ℤ[X]} (h : Lv p e i q) (h' : Lv p e i' q') :
    Lv p e (i + i') (q * q') := by
  intro j q'' hq''
  have h2 := h (j + i') _ (h' j q'' hq'')
  have e1 : j + (i + i') = j + i' + i := by omega
  rw [mul_assoc, e1]; exact h2

theorem Lv_mul_right {p e i : ℕ} {q : ℤ[X]} (h : Lv p e i q) (r : ℤ[X]) :
    Lv p e i (q * r) := by
  have h2 := Lv_mul h (Lv_zero_level p e r)
  rw [Nat.add_zero] at h2
  exact h2

theorem Lv_pow {p e i : ℕ} {q : ℤ[X]} (h : Lv p e i q) (n : ℕ) : Lv p e (n * i) (q ^ n) := by
  induction n with
  | zero => rw [Nat.zero_mul, pow_zero]; exact Lv_zero_level p e 1
  | succ n ih => rw [Nat.succ_mul, pow_succ]; exact Lv_mul ih h

theorem Lv_C (p e v : ℕ) : Lv p e v (C ((p : ℤ) ^ v)) := by
  intro j q' h φ
  obtain ⟨a, ha⟩ := h φ
  refine ⟨a, ?_⟩
  have e1 : aeval Tk (C ((p : ℤ) ^ v) * q') φ - C ((p : ℤ) ^ (j + v)) * a
      = C ((p : ℤ) ^ v) * (aeval Tk q' φ - C ((p : ℤ) ^ j) * a) := by
    rw [aeval_mul_apply, aeval_C, Module.algebraMap_end_apply, smul_eq_C_mul, pow_add, C_mul]
    ring
  rw [e1]; exact NN_mul_left _ ha

theorem NN_varpi_pow (p : ℕ) [Fact p.Prime] (e : ℕ) (c : ℤ[X]) :
    NN p e ((X ^ p - X) ^ e * c) := by
  intro k
  simp only [eval_mul, eval_pow, eval_sub, eval_X]
  exact Dvd.dvd.mul_right (pow_dvd_pow_of_dvd (int_pow_card_dvd p k) e) _

theorem Lv_key (p : ℕ) [Fact p.Prime] (e : ℕ) (z : ℤ[X])
    (hz : ∀ (φ : ℤ[X]) (k : ℤ), (p : ℤ) ∣ (aeval Tk z φ).eval k) : Lv p e 1 (z ^ e) := by
  intro j q' h φ
  obtain ⟨a, ha⟩ := h φ
  obtain ⟨b, c, hbc⟩ := zpow_mem p z hz e a
  refine ⟨b, ?_⟩
  have e1 : aeval Tk (z ^ e * q') φ - C ((p : ℤ) ^ (j + 1)) * b
      = aeval Tk (z ^ e) (aeval Tk q' φ - C ((p : ℤ) ^ j) * a)
        + C ((p : ℤ) ^ j) * ((X ^ p - X) ^ e * c) := by
    rw [map_sub, lin_C_mul, aeval_mul_apply, hbc, pow_succ, C_mul]
    ring
  rw [e1]
  exact NN_add (NN_aeval _ _ ha) (NN_mul_left _ (NN_varpi_pow p e c))

theorem choose_dvd (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 0 < e) (j : ℕ) (hj : 0 < j) :
    p ^ (e - j / e) ∣ (p ^ (2 * e - 2)).choose j := by
  by_cases hc : (p ^ (2 * e - 2)).choose j = 0
  · rw [hc]; exact dvd_zero _
  obtain ⟨n', hn'⟩ : ∃ n', p ^ (2 * e - 2) = n' + 1 :=
    ⟨p ^ (2 * e - 2) - 1, by have := pow_pos hp.pos (2 * e - 2); omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have h1 : p ^ (2 * e - 2) ∣ (p ^ (2 * e - 2)).choose (j' + 1) * (j' + 1) := by
    rw [hn', ← Nat.add_one_mul_choose_eq, ← hn']
    exact dvd_mul_right _ _
  have h2 := (hp.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc (by omega : j' + 1 ≠ 0))).1 h1
  rw [Nat.factorization_mul hc (by omega : j' + 1 ≠ 0)] at h2
  simp only [Finsupp.coe_add, Pi.add_apply] at h2
  have h3 : j' + 1 < p ^ (e - 1 + (j' + 1) / e) := by
    have a1 : j' + 1 < e * ((j' + 1) / e + 1) := Nat.lt_mul_div_succ _ he
    have a2 : e ≤ 2 ^ (e - 1) := by
      have := Nat.lt_two_pow_self (n := e - 1); omega
    have a3 : (j' + 1) / e + 1 ≤ 2 ^ ((j' + 1) / e) := Nat.lt_two_pow_self
    have a4 : e * ((j' + 1) / e + 1) ≤ 2 ^ (e - 1) * 2 ^ ((j' + 1) / e) := Nat.mul_le_mul a2 a3
    rw [← pow_add] at a4
    exact lt_of_lt_of_le a1 (le_trans a4 (Nat.pow_le_pow_left hp.two_le _))
  have h4 : (j' + 1).factorization p < e - 1 + (j' + 1) / e := by
    have a5 := Nat.le_of_dvd (Nat.succ_pos j') (Nat.ordProj_dvd (j' + 1) p)
    exact (Nat.pow_lt_pow_iff_right hp.one_lt).1 (lt_of_le_of_lt a5 h3)
  apply (hp.pow_dvd_iff_le_factorization hc).2
  omega

theorem binom_expand (m n : ℕ) : (X ^ (m * n) - 1 : ℤ[X])
    = ∑ j ∈ Finset.range n, (X ^ m - 1) ^ (j + 1) * ((n.choose (j + 1) : ℕ) : ℤ[X]) := by
  have h1 : ((X : ℤ[X]) ^ m) ^ n
      = ∑ j ∈ Finset.range (n + 1), (X ^ m - 1) ^ j * 1 ^ (n - j) * ((n.choose j : ℕ) : ℤ[X]) := by
    rw [← add_pow, sub_add_cancel]
  rw [Finset.sum_range_succ'] at h1
  simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one] at h1
  rw [pow_mul, h1]; ring

theorem pp_core (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) (a m : ℕ) (z : ℤ[X])
    (hz : ∀ (φ : ℤ[X]) (k : ℤ), (p : ℤ) ∣ (aeval Tk z φ).eval k) (g c : ℤ[X])
    (hy : X ^ a * (X ^ m - 1) = z * g + C (p : ℤ) * c) :
    Lv p e e (X ^ (a * p ^ (2 * e - 2)) * (X ^ (m * p ^ (2 * e - 2)) - 1)) := by
  have hp : p.Prime := Fact.out
  have hye : Lv p e 1 ((X ^ a * (X ^ m - 1)) ^ e) := by
    obtain ⟨s, hs⟩ := sub_dvd_pow_sub_pow (X ^ a * (X ^ m - 1) : ℤ[X]) (z * g) e
    have e1 : (X ^ a * (X ^ m - 1) : ℤ[X]) ^ e = z ^ e * g ^ e + C ((p : ℤ) ^ 1) * (c * s) := by
      rw [pow_one]
      linear_combination hs + s * hy
    rw [e1]
    exact Lv_add (Lv_mul_right (Lv_key p e z hz) _) (Lv_mul_right (Lv_C p e 1) _)
  have hyj : ∀ j, Lv p e (j / e) ((X ^ a * (X ^ m - 1)) ^ j) := by
    intro j
    have e1 : (X ^ a * (X ^ m - 1) : ℤ[X]) ^ j
        = ((X ^ a * (X ^ m - 1)) ^ e) ^ (j / e) * (X ^ a * (X ^ m - 1)) ^ (j % e) := by
      rw [← pow_mul, ← pow_add, Nat.div_add_mod]
    rw [e1]
    have h := Lv_mul_right (Lv_pow hye (j / e)) ((X ^ a * (X ^ m - 1)) ^ (j % e))
    rw [Nat.mul_one] at h
    exact h
  rw [binom_expand, Finset.mul_sum]
  apply Lv_sum
  intro j hj
  have hjn : j + 1 ≤ p ^ (2 * e - 2) := Finset.mem_range.1 hj
  obtain ⟨d, hd⟩ := choose_dvd p hp e he (j + 1) (Nat.succ_pos j)
  have hexp : a * p ^ (2 * e - 2) = a * (j + 1) + a * (p ^ (2 * e - 2) - (j + 1)) := by
    rw [← Nat.mul_add]; congr 1; omega
  have e1 : (X : ℤ[X]) ^ (a * p ^ (2 * e - 2))
      * ((X ^ m - 1) ^ (j + 1) * (((p ^ (2 * e - 2)).choose (j + 1) : ℕ) : ℤ[X]))
      = C ((p : ℤ) ^ (e - (j + 1) / e)) * C (d : ℤ) * (X ^ a * (X ^ m - 1)) ^ (j + 1)
        * X ^ (a * (p ^ (2 * e - 2) - (j + 1))) := by
    rw [hexp, hd]
    have e2 : ((p ^ (e - (j + 1) / e) * d : ℕ) : ℤ[X])
        = C ((p : ℤ) ^ (e - (j + 1) / e)) * C (d : ℤ) := by
      simp
    rw [e2, mul_pow, ← pow_mul, pow_add]; ring
  rw [e1]
  have h5 := Lv_mul_right (Lv_mul (Lv_mul_right (Lv_C p e (e - (j + 1) / e)) (C (d : ℤ)))
    (hyj (j + 1))) (X ^ (a * (p ^ (2 * e - 2) - (j + 1))))
  exact Lv_mono (by omega) h5

/-- eventual period `M` modulo `p ^ e`, uniformly in the starting polynomial -/
def EvP (p e M : ℕ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ φ : ℤ[X], NN p e ((Tk ^ (n + M)) φ - (Tk ^ n) φ)

theorem EvP_mul {p e M : ℕ} (h : EvP p e M) (c : ℕ) : EvP p e (M * c) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N, ?_⟩
  induction c with
  | zero =>
    intro n _ φ
    rw [Nat.mul_zero, Nat.add_zero, sub_self]; exact NN_zero p e
  | succ c ih =>
    intro n hn φ
    have e1 : (Tk ^ (n + M * (c + 1))) φ - (Tk ^ n) φ
        = ((Tk ^ (n + M * c + M)) φ - (Tk ^ (n + M * c)) φ)
          + ((Tk ^ (n + M * c)) φ - (Tk ^ n) φ) := by
      rw [Nat.mul_succ, ← Nat.add_assoc]; ring
    rw [e1]
    exact NN_add (hN _ (le_trans hn (Nat.le_add_right _ _)) φ) (ih n hn φ)

theorem pp_period (p : ℕ) [Fact p.Prime] (e : ℕ) (he : 0 < e) (a m : ℕ) (z : ℤ[X])
    (hz : ∀ (φ : ℤ[X]) (k : ℤ), (p : ℤ) ∣ (aeval Tk z φ).eval k) (g c : ℤ[X])
    (hy : X ^ a * (X ^ m - 1) = z * g + C (p : ℤ) * c) :
    EvP p e (m * p ^ (2 * e - 2)) := by
  refine ⟨a * p ^ (2 * e - 2), ?_⟩
  intro n hn φ
  have h1 := pp_core p e he a m z hz g c hy 0 1 (II_zero_level p e 1)
  rw [Nat.zero_add, mul_one] at h1
  have h2 := II_final h1 ((Tk ^ (n - a * p ^ (2 * e - 2))) φ)
  have e1 : (Tk ^ (n + m * p ^ (2 * e - 2))) φ - (Tk ^ n) φ
      = aeval Tk (X ^ (a * p ^ (2 * e - 2)) * (X ^ (m * p ^ (2 * e - 2)) - 1) : ℤ[X])
        ((Tk ^ (n - a * p ^ (2 * e - 2))) φ) := by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_sub_cancel_left, map_mul, map_sub, map_pow, map_pow, aeval_X, map_one,
      ← Module.End.mul_apply, ← LinearMap.sub_apply]
    congr 1
    have e2 : a * p ^ (2 * e - 2) + d + m * p ^ (2 * e - 2)
        = a * p ^ (2 * e - 2) + m * p ^ (2 * e - 2) + d := by omega
    rw [e2, pow_add, pow_add, pow_add]
    noncomm_ring
  rw [e1]; exact h2

theorem z_dvd (h : ℕ) (lam : ℤ) (j : ℕ) :
    (X ^ (h + 1) - C lam * X : ℤ[X]) ∣ X ^ (h * j + 1) - (C lam) ^ j * X := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨g, hg⟩ := ih
    refine ⟨X ^ h * g + (C lam) ^ j, ?_⟩
    have e1 : h * (j + 1) + 1 = h + (h * j + 1) := by ring
    rw [e1, pow_add]
    linear_combination (X ^ h) * hg

theorem pp_odd (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) (he : 0 < e) :
    EvP p e ((p ^ e).totient ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨lam, hlam⟩ := key_odd p hp hp2
  obtain ⟨h, hh⟩ := hp.eq_two_or_odd'.resolve_left hp2
  have hh1 : (p + 1) / 2 = h + 1 := by omega
  rw [hh1] at hlam
  have hz : ∀ (φ : ℤ[X]) (k : ℤ),
      (p : ℤ) ∣ (aeval Tk (X ^ (h + 1) - C lam * X : ℤ[X]) φ).eval k := by
    intro φ k
    have e1 : aeval Tk (X ^ (h + 1) - C lam * X : ℤ[X]) φ
        = (Tk ^ (h + 1)) φ - lam • Tk φ := by
      rw [map_sub, map_pow, map_mul, aeval_X, aeval_C, LinearMap.sub_apply,
        Module.End.mul_apply, Module.algebraMap_end_apply]
    rw [e1]; exact hlam φ k
  obtain ⟨g, hg⟩ := z_dvd h lam (2 * h)
  obtain ⟨s, hs⟩ := int_pow_card_dvd p lam
  have hs' : (C lam) ^ (2 * h) * C lam - C lam = C (p : ℤ) * C s := by
    rw [← C_pow, ← C_mul, ← C_sub, ← C_mul, ← hs, hh, pow_succ]
  have hy : (X : ℤ[X]) ^ (h + 1) * (X ^ (h * (2 * h)) - 1)
      = (X ^ (h + 1) - C lam * X) * (X ^ h * g + ((C lam) ^ (2 * h) - 1))
        + C (p : ℤ) * (C s * X) := by
    linear_combination (X ^ h) * hg + X * hs'
  have h1 := EvP_mul (pp_period p e he (h + 1) (h * (2 * h)) _ hz _ _ hy) 2
  have e2 : (p ^ e).totient ^ 2 = h * (2 * h) * p ^ (2 * e - 2) * 2 := by
    rw [Nat.totient_prime_pow hp he]
    have e3 : p - 1 = 2 * h := by omega
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have e4 : 2 * (e' + 1) - 2 = 2 * e' := by omega
    rw [e3, e4, Nat.add_sub_cancel, Nat.mul_comm 2 e', pow_mul]
    ring
  rw [e2]; exact h1

theorem pp_two (e : ℕ) (he : 0 < e) : EvP 2 e ((2 ^ e).totient ^ 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hz : ∀ (φ : ℤ[X]) (k : ℤ),
      ((2 : ℕ) : ℤ) ∣ (aeval Tk (X ^ 2 - X : ℤ[X]) φ).eval k := by
    intro φ k
    have e1 : aeval Tk (X ^ 2 - X : ℤ[X]) φ = (Tk ^ 2) φ - Tk φ := by
      rw [map_sub, map_pow, aeval_X, LinearMap.sub_apply]
    rw [e1]; exact_mod_cast key_two φ k
  have hy : (X : ℤ[X]) ^ 1 * (X ^ 1 - 1) = (X ^ 2 - X) * 1 + C ((2 : ℕ) : ℤ) * 0 := by ring
  have h1 := pp_period 2 e he 1 1 _ hz _ _ hy
  have e2 : (2 ^ e).totient ^ 2 = 1 * 2 ^ (2 * e - 2) := by
    rw [Nat.totient_prime_pow Nat.prime_two he]
    obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
    have e4 : 2 * (e' + 1) - 2 = 2 * e' := by omega
    rw [e4, Nat.add_sub_cancel, Nat.mul_comm 2 e', pow_mul]
    simp
  rw [e2]; exact h1

theorem pp_all (p : ℕ) (hp : p.Prime) (e : ℕ) (he : 0 < e) :
    EvP p e ((p ^ e).totient ^ 2) := by
  by_cases hp2 : p = 2
  · subst hp2; exact pp_two e he
  · exact pp_odd p hp hp2 e he

/-! ## Part III: assembly -/

theorem all_moduli (k : ℕ) : ∀ c : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ (φ : ℤ[X]) (k1 : ℤ),
    (k : ℤ) ∣ ((Tk ^ (n + k.totient ^ 2 * c)) φ - (Tk ^ n) φ).eval k1 := by
  induction k using Nat.recOnPosPrimePosCoprime with
  | prime_pow p e hp he =>
    intro c
    obtain ⟨N, hN⟩ := EvP_mul (pp_all p hp e he) c
    refine ⟨N, fun n hn φ k1 => ?_⟩
    have h := hN n hn φ k1
    rw [Nat.cast_pow]; exact h
  | zero =>
    intro c
    refine ⟨0, fun n _ φ k1 => ?_⟩
    rw [Nat.totient_zero, Nat.zero_pow (by norm_num), Nat.zero_mul, Nat.add_zero, sub_self,
      eval_zero]
    exact dvd_zero _
  | one =>
    intro c
    refine ⟨0, fun n _ φ k1 => ?_⟩
    rw [Nat.cast_one]; exact one_dvd _
  | coprime a b _ _ hab iha ihb =>
    intro c
    obtain ⟨N1, hN1⟩ := iha (b.totient ^ 2 * c)
    obtain ⟨N2, hN2⟩ := ihb (a.totient ^ 2 * c)
    refine ⟨max N1 N2, fun n hn φ k1 => ?_⟩
    have h1 := hN1 n (le_trans (le_max_left _ _) hn) φ k1
    have h2 := hN2 n (le_trans (le_max_right _ _) hn) φ k1
    have e1 : (a * b).totient ^ 2 * c = a.totient ^ 2 * (b.totient ^ 2 * c) := by
      rw [Nat.totient_mul hab]; ring
    have e2 : (a * b).totient ^ 2 * c = b.totient ^ 2 * (a.totient ^ 2 * c) := by
      rw [Nat.totient_mul hab]; ring
    rw [← e1] at h1
    rw [← e2] at h2
    rw [Nat.cast_mul]
    exact IsCoprime.mul_dvd (Nat.isCoprime_iff_coprime.2 hab) h1 h2

theorem periodic (k0 : ℕ) : ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    OMA.S_oeis_a281184.A (n + (Nat.totient k) ^ 2) k0 ≡ OMA.S_oeis_a281184.A n k0 [ZMOD (k : ℤ)] := by
  intro k _
  obtain ⟨N, hN⟩ := all_moduli k 1
  refine ⟨N, fun n hn => ?_⟩
  have h := hN n hn 1 (k0 : ℤ)
  rw [Nat.mul_one, eval_sub] at h
  rw [A_eq_eval, A_eq_eval]
  exact (Int.modEq_iff_dvd.2 h).symm

end OMA.Bala

theorem OMA.solution : type_of% @OMA.S_oeis_a281184.main := by
  intro k hk
  exact OMA.Bala.periodic 3 k hk
