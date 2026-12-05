import OMAStatements.S_oeis_a351888
import Mathlib

section Mod_Defs

/-!
Shared definitions for the proof of OEIS A351888.
Zero double-quote characters anywhere in this file.
-/

open scoped BigOperators
open Polynomial

namespace OMA_A351888

/-- The Laurent polynomial 6 - x - x^{-1} - y - y^{-1} - xy - (xy)^{-1}. -/
def F_laurent {R : Type*} [CommRing R] (x xinv y yinv : R) : R :=
  6 - x - xinv - y - yinv - x * y - xinv * yinv

/-- Interior triangular grid indices {(p, q) : p >= 1, q >= 1, p + q <= n - 1}. -/
abbrev TriIdx (n : ℕ) :=
  {pq : Fin n × Fin n // 1 ≤ pq.1.val ∧ 1 ≤ pq.2.val ∧ pq.1.val + pq.2.val ≤ n - 1}

/-- Dirichlet Laplacian L_D(n) on the interior triangular grid TriIdx n:
    diagonal 6, off-diagonal -1 for the 6 neighbors (p+-1, q), (p, q+-1), (p+-1, q-+1). -/
def L_D (n : ℕ) : Matrix (TriIdx n) (TriIdx n) ℤ := fun u v =>
  let p1 : ℤ := u.1.1.val
  let q1 : ℤ := u.1.2.val
  let p2 : ℤ := v.1.1.val
  let q2 : ℤ := v.1.2.val
  let dp := p2 - p1
  let dq := q2 - q1
  if dp = 0 ∧ dq = 0 then 6
  else if (dp = 1 ∧ dq = 0) ∨ (dp = -1 ∧ dq = 0) ∨
          (dp = 0 ∧ dq = 1) ∨ (dp = 0 ∧ dq = -1) ∨
          (dp = 1 ∧ dq = -1) ∨ (dp = -1 ∧ dq = 1) then -1
  else 0

/-- Strictly upper-triangular indices {(r, s) : 1 <= r < s, r + s < n}. -/
abbrev AntiIdx (n : ℕ) :=
  {rs : Fin n × Fin n // 1 ≤ rs.1.val ∧ rs.1.val < rs.2.val ∧ rs.1.val + rs.2.val < n}

/-- Exact prefactor D(n) in a(n) = D(n) * B(n)^2 (for n >= 4). -/
def D_val (n : ℕ) : ℕ :=
  if n % 2 = 1 then 2 ^ ((n - 1) / 2) * n else 2 ^ (n / 2 - 2) * n

/-- Eigenvalue expression lambda_n(r, s) evaluated at a (3*n)-th root of unity zeta. -/
def F_root {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (r s : ℕ) : R :=
  let a := (2 * r + s) % (3 * n)
  let b := (3 * n + s - r) % (3 * n)
  F_laurent (ζ ^ a) (ζ ^ ((3 * n - a) % (3 * n))) (ζ ^ b) (ζ ^ ((3 * n - b) % (3 * n)))

/-- Product B(n) inside any CommRing with a (3*n)-th root of unity zeta. -/
noncomputable def B_prod (n : ℕ) {R : Type*} [CommRing R] (ζ : R) : R :=
  ∏ rs : AntiIdx n, F_root n ζ rs.1.1.val rs.1.2.val

/-! ### Genus-0 rational parametrization polynomials over any CommRing R -/

/-- The 5 bad-point polynomial R0(u) = u*(u-1)*(u+1)*(u-2)*(2*u-1). -/
noncomputable def R0_poly (R : Type*) [CommRing R] : Polynomial R :=
  X * (X - 1) * (X + 1) * (X - 2) * (2 * X - 1)

/-- Numerator and denominator of X(u) = u*(2*u-1)/(u-2). -/
noncomputable def X_num (R : Type*) [CommRing R] : Polynomial R := X * (2 * X - 1)
noncomputable def X_den (R : Type*) [CommRing R] : Polynomial R := X - 2

/-- Numerator and denominator of Y(u) = -(u-2)*(u-1)/(u*(u+1)). -/
noncomputable def Y_num (R : Type*) [CommRing R] : Polynomial R := -(X - 2) * (X - 1)
noncomputable def Y_den (R : Type*) [CommRing R] : Polynomial R := X * (X + 1)

/-- The 6 cleared Laurent terms R0 * X, R0 * X^{-1}, R0 * Y, R0 * Y^{-1}, R0 * XY, R0 * (XY)^{-1}. -/
noncomputable def A_X (R : Type*) [CommRing R] : Polynomial R :=
  X ^ 2 * (X - 1) * (X + 1) * (2 * X - 1) ^ 2

noncomputable def A_Xi (R : Type*) [CommRing R] : Polynomial R :=
  (X - 2) ^ 2 * (X - 1) * (X + 1)

noncomputable def A_Y (R : Type*) [CommRing R] : Polynomial R :=
  -((X - 2) ^ 2 * (X - 1) ^ 2 * (2 * X - 1))

noncomputable def A_Yi (R : Type*) [CommRing R] : Polynomial R :=
  -(X ^ 2 * (X + 1) ^ 2 * (2 * X - 1))

noncomputable def A_XY (R : Type*) [CommRing R] : Polynomial R :=
  -(X * (X - 2) * (X - 1) ^ 2 * (2 * X - 1) ^ 2)

noncomputable def A_XYi (R : Type*) [CommRing R] : Polynomial R :=
  -(X * (X - 2) * (X + 1) ^ 2)

/-- Fundamental cleared identity: 6*R0 - sum of 6 terms = 0. -/
lemma cleared_F_eq_zero (R : Type*) [CommRing R] :
    6 * R0_poly R - A_X R - A_Xi R - A_Y R - A_Yi R - A_XY R - A_XYi R = 0 := by
  unfold R0_poly A_X A_Xi A_Y A_Yi A_XY A_XYi
  ring

/-- The p-th power lifted polynomial P_p(u) = R0^p * F(X^p, Y^p) in Z[X]. -/
noncomputable def Pp_poly (p : ℕ) : Polynomial ℤ :=
  6 * (R0_poly ℤ) ^ p - (A_X ℤ) ^ p - (A_Xi ℤ) ^ p - (A_Y ℤ) ^ p -
    (A_Yi ℤ) ^ p - (A_XY ℤ) ^ p - (A_XYi ℤ) ^ p

/-- Coefficientwise integer quotient Q_p(u) = P_p(u) / p in Z[X]. -/
noncomputable def Qp_poly (p : ℕ) : Polynomial ℤ :=
  ∑ k ∈ (Pp_poly p).support, Polynomial.monomial k ((Pp_poly p).coeff k / (p : ℤ))

/-- Helper lemma: coeff of Qp_poly p is coeff of Pp_poly p divided by p. -/
lemma Qp_poly_coeff (p k : ℕ) : (Qp_poly p).coeff k = (Pp_poly p).coeff k / (p : ℤ) := by
  rw [Qp_poly, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_monomial]
  by_cases hk : k ∈ (Pp_poly p).support
  · rw [Finset.sum_eq_single k]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hk h
  · rw [Finset.sum_eq_zero]
    · rw [Polynomial.notMem_support_iff.mp hk, Int.zero_ediv]
    · intro b hb
      have hbk : b ≠ k := fun h => hk (h ▸ hb)
      simp [hbk]

/-- Reduction of Q_p(u) mod p as a polynomial in (ZMod p)[X]. -/
noncomputable def Qp_mod (p : ℕ) : Polynomial (ZMod p) :=
  (Qp_poly p).map (Int.castRingHom (ZMod p))

/-- Multivariate Buium polynomial G_p in Z[X_0, X_1, X_2, X_3]:
    p * Gp_mv p = F(X_0, X_1, X_2, X_3)^p - F(X_0^p, X_1^p, X_2^p, X_3^p). -/
noncomputable def F_mv : MvPolynomial (Fin 4) ℤ :=
  F_laurent (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)

noncomputable def Fp_mv (p : ℕ) : MvPolynomial (Fin 4) ℤ :=
  F_laurent (MvPolynomial.X 0 ^ p) (MvPolynomial.X 1 ^ p)
    (MvPolynomial.X 2 ^ p) (MvPolynomial.X 3 ^ p)

noncomputable def Gp_diff_mv (p : ℕ) : MvPolynomial (Fin 4) ℤ :=
  F_mv ^ p - Fp_mv p

noncomputable def Gp_mv (p : ℕ) : MvPolynomial (Fin 4) ℤ :=
  ∑ m ∈ (Gp_diff_mv p).support, MvPolynomial.monomial m ((Gp_diff_mv p).coeff m / (p : ℤ))

lemma Gp_mv_coeff (p : ℕ) (m : Fin 4 →₀ ℕ) :
    (Gp_mv p).coeff m = (Gp_diff_mv p).coeff m / (p : ℤ) := by
  rw [Gp_mv, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  by_cases hm : m ∈ (Gp_diff_mv p).support
  · rw [Finset.sum_eq_single m]
    · simp
    · intro b _ hb; simp [hb]
    · intro h; exact absurd hm h
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hm, Int.zero_ediv]
    · intro b hb
      have hbm : b ≠ m := fun h => hm (h ▸ hb)
      simp [hbm]

/-- Evaluation of X(u) and Y(u) in any field k. -/
def X_eval {k : Type*} [Field k] (u : k) : k := u * (2 * u - 1) / (u - 2)
def Y_eval {k : Type*} [Field k] (u : k) : k := -((u - 2) * (u - 1)) / (u * (u + 1))

/-- Exact polynomial identity: p * Gp_mv p = F_mv^p - Fp_mv for odd prime p. -/
lemma p_mul_Gp_mv {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : MvPolynomial (Fin 4) ℤ) * Gp_mv p = F_mv ^ p - Fp_mv p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hmod : MvPolynomial.map (Int.castRingHom (ZMod p)) (Gp_diff_mv p) = 0 := by
    simp only [Gp_diff_mv, map_sub, map_pow, F_mv, Fp_mv, F_laurent, map_ofNat, map_mul,
      MvPolynomial.map_X]
    have h6 : ((6 : MvPolynomial (Fin 4) (ZMod p))) ^ p = 6 := by
      have : (6 : MvPolynomial (Fin 4) (ZMod p)) = MvPolynomial.C (6 : ZMod p) :=
        (map_ofNat MvPolynomial.C 6).symm
      rw [this, ← map_pow, ZMod.pow_card]
    have hpow_neg : ∀ a : MvPolynomial (Fin 4) (ZMod p), (-a) ^ p = -(a ^ p) := fun a =>
      hp_odd.neg_pow a
    have hsub : ∀ a b : MvPolynomial (Fin 4) (ZMod p), (a - b) ^ p = a ^ p - b ^ p := by
      intro a b
      rw [sub_eq_add_neg, add_pow_char, hpow_neg, ← sub_eq_add_neg]
    simp only [hsub, h6, mul_pow, sub_self]
  ext m
  have hC : (p : MvPolynomial (Fin 4) ℤ) = MvPolynomial.C (p : ℤ) := by
    rw [map_natCast]
  rw [hC, MvPolynomial.coeff_C_mul, Gp_mv_coeff]
  have hdvd : (p : ℤ) ∣ (Gp_diff_mv p).coeff m := by
    have h0 := congr_arg (fun q => q.coeff m) hmod
    simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_zero, eq_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  exact Int.mul_ediv_cancel' hdvd

/-- Exact polynomial identity: p * Qp_poly p = Pp_poly p for odd prime p. -/
lemma p_mul_Qp_poly {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    (p : Polynomial ℤ) * Qp_poly p = Pp_poly p := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hmod : (Pp_poly p).map (Int.castRingHom (ZMod p)) = 0 := by
    have h6 : (6 : Polynomial (ZMod p)) ^ p = 6 := by
      have : (6 : Polynomial (ZMod p)) = C (6 : ZMod p) := (map_ofNat C 6).symm
      rw [this, ← map_pow, ZMod.pow_card]
    have hsub : ∀ a b : Polynomial (ZMod p), (a - b) ^ p = a ^ p - b ^ p := by
      intro a b
      rw [sub_eq_add_neg, add_pow_char, hp_odd.neg_pow, ← sub_eq_add_neg]
    have hcl := cleared_F_eq_zero (ZMod p)
    have hcl_pow : (6 * R0_poly (ZMod p) - A_X (ZMod p) - A_Xi (ZMod p) - A_Y (ZMod p) -
        A_Yi (ZMod p) - A_XY (ZMod p) - A_XYi (ZMod p)) ^ p = 0 := by
      rw [hcl, zero_pow hp.ne_zero]
    simp only [hsub, mul_pow, h6] at hcl_pow
    have hmap : ∀ (f : Polynomial ℤ), (f ^ p).map (Int.castRingHom (ZMod p)) =
        (f.map (Int.castRingHom (ZMod p))) ^ p := fun f => Polynomial.map_pow _ _
    simp only [Pp_poly, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_ofNat, hmap]
    have hR0 : (R0_poly ℤ).map (Int.castRingHom (ZMod p)) = R0_poly (ZMod p) := by
      simp [R0_poly]
    have hAX : (A_X ℤ).map (Int.castRingHom (ZMod p)) = A_X (ZMod p) := by simp [A_X]
    have hAXi : (A_Xi ℤ).map (Int.castRingHom (ZMod p)) = A_Xi (ZMod p) := by simp [A_Xi]
    have hAY : (A_Y ℤ).map (Int.castRingHom (ZMod p)) = A_Y (ZMod p) := by simp [A_Y]
    have hAYi : (A_Yi ℤ).map (Int.castRingHom (ZMod p)) = A_Yi (ZMod p) := by simp [A_Yi]
    have hAXY : (A_XY ℤ).map (Int.castRingHom (ZMod p)) = A_XY (ZMod p) := by simp [A_XY]
    have hAXYi : (A_XYi ℤ).map (Int.castRingHom (ZMod p)) = A_XYi (ZMod p) := by simp [A_XYi]
    rw [hR0, hAX, hAXi, hAY, hAYi, hAXY, hAXYi]
    exact hcl_pow
  ext k
  rw [Polynomial.coeff_natCast_mul, Qp_poly_coeff]
  have hdvd : (p : ℤ) ∣ (Pp_poly p).coeff k := by
    have h0 := congr_arg (fun q => q.coeff k) hmod
    simp only [Polynomial.coeff_map, Polynomial.coeff_zero, eq_intCast] at h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
  exact Int.mul_ediv_cancel' hdvd

/-- Interface signatures expected from Part 2 (pure ZMod p polynomial theorems). -/
def Part2_Interface : Prop :=
  (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ S : Finset (AlgebraicClosure (ZMod p)),
      (∀ u ∈ S, Polynomial.aeval u (R0_poly (ZMod p)) ≠ 0 ∧
        Polynomial.aeval u (Qp_mod p) = 0) →
      S.card ≤ 6 * p) ∧
  (∀ (L : ℕ), 2 ≤ L → ∀ (p N : ℕ) [Fact p.Prime], 5 ≤ p → L ^ 2 < p →
    2 ^ (L - 1) * (2 * L ^ 2 + 2) + L < N →
    (∀ a ∈ Finset.Ico 1 L, ∀ c : ℤ, |c| ≤ (2 ^ (L - 1) * (2 * L ^ 2 + 2) : ℕ) →
      ¬ ((p : ℤ) ∣ (a : ℤ) * (N : ℤ) + c)) →
    ∀ S : Finset (AlgebraicClosure (ZMod p)),
      (∀ u ∈ S, Polynomial.aeval u (R0_poly (ZMod p)) ≠ 0 ∧
        X_eval u ^ N = 1 ∧ Y_eval u ^ N = 1) →
      S.card ≤ 16 * N / L + 16) ∧
  (∀ (L : ℕ), 2 ≤ L → ∀ (p : ℕ) [Fact p.Prime], 2 ^ L * (5 * L ^ 2 + 6) < p →
    ∀ (σ : Bool) (S : Finset (AlgebraicClosure (ZMod p))),
      (∀ u ∈ S, Polynomial.aeval u (R0_poly (ZMod p)) ≠ 0 ∧
        Polynomial.aeval u (Qp_mod p) = 0 ∧
        (if σ then u ^ p = u else (2 * u - 1) * u ^ p = u - 2)) →
      S.card ≤ 16 * p / L + 16) ∧
  (∀ (p : ℕ), p.Prime → 5 ≤ p →
    ∀ (k : Type) [Field k] [CharP k p] (x y : k),
      x ≠ 0 → y ≠ 0 → ¬ (x = 1 ∧ y = 1) →
      F_laurent x x⁻¹ y y⁻¹ = 0 →
      x * y + x - 2 ≠ 0 ∧
      let u := (2 * x - x * y - 1) / (x * y + x - 2)
      u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) ≠ 0 ∧
      X_eval u = x ∧ Y_eval u = y) ∧
  (∀ (p : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (α β : AlgebraicClosure (ZMod p)),
      α ≠ 0 → β ≠ 0 → ¬ (α = 1 ∧ β = 1) →
      ∀ S : Finset (AlgebraicClosure (ZMod p)),
        (∀ u ∈ S, Polynomial.aeval u (R0_poly (ZMod p)) ≠ 0 ∧
          F_laurent (α * X_eval u) (α * X_eval u)⁻¹ (β * Y_eval u) (β * Y_eval u)⁻¹ = 0) →
        S.card ≤ 12)

end OMA_A351888
end Mod_Defs

section Mod_Part1A
open scoped BigOperators Matrix
open Equiv Finset SimpleGraph OMA.S_oeis_a351888
namespace OMA_A351888.Part1A

lemma det_tri {m R : Type*} [Fintype m] [DecidableEq m] [CommRing R]
    (M : Matrix m m R) (b : m → ℕ) (h : ∀ i j, i ≠ j → b j ≤ b i → M i j = 0) :
    M.det = ∏ i, M i i := by
  rw [(show M.BlockTriangular b from fun i j hlt => h i j (fun e => by subst e; exact lt_irrefl _ hlt) hlt.le).det]
  trans ∏ k ∈ univ.image b, ∏ i ∈ univ.filter (b · = k), M i i
  · refine prod_congr rfl fun k _ => ?_
    have hd : M.toSquareBlock b k = Matrix.diagonal (fun i : {x // b x = k} => M i.1 i.1) := by
      ext i j; by_cases hij : i = j
      · subst hij; simp [Matrix.toSquareBlock_def]
      · simp [Matrix.toSquareBlock_def, hij, h i.1 j.1 (fun e => hij (Subtype.ext e)) (by rw [i.2, j.2])]
    rw [hd, Matrix.det_diagonal]; exact (prod_subtype (univ.filter (b · = k)) (by simp) (fun x => M x x)).symm
  · exact prod_fiberwise_of_maps_to (fun _ _ => mem_image_of_mem b (mem_univ _)) _

noncomputable def injEquiv {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : ∀ s : {s : Finset β // s.card = Fintype.card α}, α ≃ s.1) :
    ({s : Finset β // s.card = Fintype.card α} × Perm α) ≃ {p : α → β // Function.Injective p} where
  toFun := fun ⟨s, τ⟩ => ⟨fun i => (e s (τ i)).1, Subtype.val_injective.comp ((e s).injective.comp τ.injective)⟩
  invFun := fun ⟨p, hp⟩ =>
    let s : {s : Finset β // s.card = Fintype.card α} := ⟨univ.image p, by rw [card_image_of_injective _ hp, card_univ]⟩
    let f : α → s.1 := fun i => ⟨p i, mem_image_of_mem p (mem_univ i)⟩
    (s, (ofBijective f ((Fintype.bijective_iff_injective_and_card f).2
      ⟨fun _ _ h => hp (congrArg Subtype.val h), by rw [Fintype.card_coe, s.2]⟩)).trans (e s).symm)
  left_inv := fun ⟨s, τ⟩ => by
    have hi : univ.image (fun i => (e s (τ i)).1) = s.1 := by
      ext b; simp only [mem_image, mem_univ, true_and]
      exact ⟨fun ⟨i, h⟩ => h ▸ (e s (τ i)).2, fun hb => ⟨τ.symm ((e s).symm ⟨b, hb⟩), by simp⟩⟩
    have hs : (⟨univ.image (fun i => (e s (τ i)).1), by rw [hi, s.2]⟩ : {s : Finset β // s.card = Fintype.card α}) = s :=
      Subtype.ext hi
    refine Prod.ext hs ?_; ext i; apply (e s).injective; apply Subtype.ext
    exact (show ∀ (s₁ s₂ : {s : Finset β // s.card = Fintype.card α}) (_ : s₁ = s₂) (x : s₁.1),
      (e s₂ ((e s₁).symm x)).1 = x.1 by rintro s₁ _ rfl x; simp) _ s hs _
  right_inv := fun ⟨_, _⟩ => by ext i; simp

lemma cauchy_binet {α β R : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] [CommRing R]
    (A : Matrix α β R) (e : ∀ s : {s : Finset β // s.card = Fintype.card α}, α ≃ s.1) :
    (A * Aᵀ).det = ∑ s : {s : Finset β // s.card = Fintype.card α},
      (A.submatrix id (fun j => (e s j).1)).det ^ 2 := by
  classical
  let f : (α → β) → R := fun p => ∑ σ : Perm α, (Perm.sign σ : R) * ∏ i, (A (σ i) (p i) * A i (p i))
  have h0 : ∀ p, ¬ Function.Injective p → f p = 0 := fun p hp => by
    obtain ⟨i, j, hpij, hij⟩ : ∃ i j, p i = p j ∧ i ≠ j := by unfold Function.Injective at hp; push Not at hp; exact hp
    exact sum_involution (fun σ _ => σ * swap i j) (fun σ _ => by
      have hp' : (∏ x, A (σ x) (p x)) = ∏ x, A ((σ * swap i j) x) (p x) :=
        Fintype.prod_equiv (swap i j) _ _ (by simp [apply_swap_eq_self hpij])
      simp [hp', Perm.sign_swap hij, prod_mul_distrib])
      (fun _ _ _ => (not_congr mul_swap_eq_iff).mpr hij) (fun _ _ => mem_univ _) (fun σ _ => mul_swap_involutive i j σ)
  have h1 : (A * Aᵀ).det = ∑ p, f p := by
    simp only [f, Matrix.det_apply', Matrix.mul_apply, Matrix.transpose_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ]
    rw [sum_comm]
  rw [h1, ← sum_subset (filter_subset (fun p : α → β => Function.Injective p) univ) (fun p _ hp => h0 p (by simpa using hp)),
    sum_subtype (p := Function.Injective) (univ.filter _) (by simp) f, ← sum_comp (injEquiv e), Fintype.sum_prod_type]
  refine sum_congr rfl fun s _ => ?_
  let M : Matrix α α R := A.submatrix id (fun j => (e s j).1)
  trans Mᵀ.det * M.det
  · trans ∑ τ : Perm α, ∑ σ : Perm α, ((Perm.sign τ : R) * ∏ i, M i (τ i)) * ((Perm.sign σ : R) * ∏ i, M (σ i) i)
    · refine sum_congr rfl fun τ _ => Fintype.sum_equiv (Equiv.mulRight τ⁻¹) _ _ fun σ => ?_
      have hp : (∏ j, M (σ j) (τ j)) = ∏ j, M ((σ * τ⁻¹) j) j := by rw [← prod_comp (τ⁻¹ : α ≃ α)]; simp
      have hs : (Perm.sign τ : R) * (Perm.sign (σ * τ⁻¹) : R) = (Perm.sign σ : R) := by
        rw [mul_comm, ← Int.cast_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel_right]
      simp only [injEquiv, coe_fn_mk, Equiv.coe_mulRight, prod_mul_distrib]
      change (Perm.sign σ : R) * ((∏ x, M (σ x) (τ x)) * ∏ x, M x (τ x)) = _
      rw [hp, ← hs]; ring
    · simp only [Matrix.det_apply', Matrix.transpose_apply]; rw [sum_mul]
      exact sum_congr rfl fun _ _ => (mul_sum _ _ _).symm
  · rw [Matrix.det_transpose, sq]

lemma mat_split {a b m k E R : Type*} [Fintype m] [Fintype k] [Fintype E] [CommRing R]
    (e : m ⊕ k ≃ E) (X : Matrix a E R) (Y : Matrix b E R) :
    X * Yᵀ = X.submatrix id (e ∘ Sum.inl) * (Y.submatrix id (e ∘ Sum.inl))ᵀ +
      X.submatrix id (e ∘ Sum.inr) * (Y.submatrix id (e ∘ Sum.inr))ᵀ := by
  ext i j; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.add_apply, Matrix.submatrix_apply, id_eq, Function.comp]
  rw [← sum_comp e, Fintype.sum_sum_type]

lemma sylvester {m k E R : Type*}
    [Fintype m] [DecidableEq m] [Fintype k] [DecidableEq k] [Fintype E] [DecidableEq E] [CommRing R]
    (B : Matrix m E R) (C : Matrix k E R) (e : m ⊕ k ≃ E) (hBC : B * Cᵀ = 0)
    (hB1 : (B.submatrix id (e ∘ Sum.inl)).det ^ 2 = 1) (hC2 : (C.submatrix id (e ∘ Sum.inr)).det ^ 2 = 1) :
    (B * Bᵀ).det = (C * Cᵀ).det := by
  have hBB := mat_split e B B; have hCC := mat_split e C C; have hBC' := (mat_split e B C).symm.trans hBC
  set B1 := B.submatrix id (e ∘ Sum.inl); set B2 := B.submatrix id (e ∘ Sum.inr)
  set C1 := C.submatrix id (e ∘ Sum.inl); set C2 := C.submatrix id (e ∘ Sum.inr)
  have hu : IsUnit B1.det := isUnit_iff_exists_inv.mpr ⟨B1.det, by simpa [sq] using hB1⟩
  let A := B1⁻¹ * B2
  have hBA : B1 * A = B2 := by simp only [A, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv B1 hu, Matrix.one_mul]
  have hCT : C1ᵀ = -(A * C2ᵀ) := by
    have h0 : B1⁻¹ * (B1 * C1ᵀ + B2 * C2ᵀ) = 0 := by rw [hBC', Matrix.mul_zero]
    rw [Matrix.mul_add, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul B1 hu, Matrix.one_mul, ← Matrix.mul_assoc] at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hC1 : C1 = -(C2 * Aᵀ) := by simpa [Matrix.transpose_neg, Matrix.transpose_mul] using congrArg Matrix.transpose hCT
  have h1 : B * Bᵀ = B1 * (1 + A * Aᵀ) * B1ᵀ := by
    rw [hBB, ← hBA, Matrix.transpose_mul, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul]; simp only [Matrix.mul_assoc]
  have h2 : C * Cᵀ = C2 * (1 + Aᵀ * A) * C2ᵀ := by
    rw [hCC, hCT, hC1, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Matrix.mul_add, Matrix.mul_one, Matrix.add_mul, add_comm]
    simp only [Matrix.mul_assoc]
  rw [h1, h2, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, Matrix.det_transpose, Matrix.det_one_add_mul_comm]
  linear_combination (1 + Aᵀ * A).det * (hB1 - hC2)

lemma card_ne {α : Type*} [Fintype α] [DecidableEq α] (r : α) :
    Fintype.card {u : α // u ≠ r} + 1 = Fintype.card α := by
  have h := Fintype.card_subtype_compl (· = r); simp only [Fintype.card_subtype_eq] at h
  have : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨r⟩
  change Fintype.card {u : α // ¬ u = r} + 1 = Fintype.card α; omega

def pTree {α : Type*} (r : α) (par : α → α) : SimpleGraph α := fromRel (fun u v => u ≠ r ∧ par u = v)

lemma pTree_isTree {α : Type*} [Fintype α] [DecidableEq α]
    (r : α) (par : α → α) (rk : α → ℕ) (hdec : ∀ u, u ≠ r → rk (par u) < rk u) : (pTree r par).IsTree := by
  have : Nonempty α := ⟨r⟩
  have hr : ∀ k u, rk u = k → (pTree r par).Reachable u r := fun k => by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro u hu; by_cases hur : u = r
      · rw [hur]
      · have hlt : rk (par u) < k := hu ▸ hdec u hur
        have ha : (pTree r par).Adj u (par u) := by
          rw [pTree, fromRel_adj]; exact ⟨fun h => by rw [← h] at hlt; omega, Or.inl ⟨hur, rfl⟩⟩
        exact ha.reachable.trans (ih _ hlt _ rfl)
  rw [isTree_iff_connected_and_card]
  refine ⟨⟨fun u v => (hr _ u rfl).trans (hr _ v rfl).symm⟩, ?_⟩
  let f : {u : α // u ≠ r} → (pTree r par).edgeSet := fun u =>
    ⟨s(u.1, par u.1), by rw [mem_edgeSet, pTree, fromRel_adj]; have h := hdec u.1 u.2; exact ⟨fun e => by rw [← e] at h; omega, Or.inl ⟨u.2, rfl⟩⟩⟩
  have hbij : Function.Bijective f := ⟨by
    rintro ⟨u, hu⟩ ⟨v, hv⟩ h
    rcases Sym2.eq_iff.mp (congrArg Subtype.val h) with ⟨rfl, _⟩ | ⟨h1, h2⟩
    · rfl
    · dsimp at h1 h2; have d1 := hdec u hu; have d2 := hdec v hv; rw [h2, h1] at d1; omega, by
    rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, pTree, fromRel_adj] at he
      rcases he.2 with ⟨ha, rfl⟩ | ⟨hb, rfl⟩
      exacts [⟨⟨a, ha⟩, rfl⟩, ⟨⟨b, hb⟩, Subtype.ext Sym2.eq_swap⟩]⟩
  rw [← Nat.card_congr (ofBijective f hbij), Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, card_ne r]

def subG {W F : Type*} (src dst : F → W) (S : Finset F) : SimpleGraph W :=
  fromRel (fun u v => ∃ e ∈ S, src e = u ∧ dst e = v)
def incM {W F : Type*} [DecidableEq W] (r : W) (src dst : F → W) : Matrix {w : W // w ≠ r} F ℤ :=
  fun u e => (if src e = u.1 then 1 else 0) - (if dst e = u.1 then 1 else 0)

lemma det_inc_sq_of_rk {W F : Type*} [Fintype W] [DecidableEq W]
    (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e) (rk : W → ℕ) (e : {w : W // w ≠ r} → F)
    (hs : ∀ v, (src (e v) = v.1 ∧ rk (dst (e v)) < rk v.1) ∨ (dst (e v) = v.1 ∧ rk (src (e v)) < rk v.1)) :
    ((incM r src dst).submatrix id e).det ^ 2 = 1 := by
  let M := (incM r src dst).submatrix id e
  have htri : M.det = ∏ v, M v v := det_tri M (fun v => rk v.1) fun u v huv hle => by
    simp only [M, Matrix.submatrix_apply, id_eq, incM]
    rcases hs v with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · simp [show src (e v) ≠ u.1 from fun h => huv (Subtype.ext (h.symm.trans h1)),
            show dst (e v) ≠ u.1 from fun h => by rw [h] at h2; omega]
    · simp [show dst (e v) ≠ u.1 from fun h => huv (Subtype.ext (h.symm.trans h1)),
            show src (e v) ≠ u.1 from fun h => by rw [h] at h2; omega]
  change M.det ^ 2 = 1; rw [htri, ← prod_pow]; refine prod_eq_one fun v _ => ?_
  simp only [M, Matrix.submatrix_apply, id_eq, incM]; have hlp := hloop (e v)
  rcases hs v with ⟨h1, _⟩ | ⟨h1, _⟩
  · simp [h1, show dst (e v) ≠ v.1 by rw [← h1]; exact hlp.symm]
  · simp [h1, show src (e v) ≠ v.1 by rw [← h1]; exact hlp]

lemma det_nc {W F : Type*} [Fintype W] [DecidableEq W] (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (S : Finset F) (e : {w : W // w ≠ r} ≃ S) (hnc : ¬ (subG src dst S).Connected) :
    ((incM r src dst).submatrix id (fun j => (e j).1)).det = 0 := by
  classical
  have : Nonempty W := ⟨r⟩
  let M := (incM r src dst).submatrix id (fun j => (e j).1); let R := (subG src dst S).Reachable r
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, ¬ R u₀ := by by_contra h; push Not at h; exact hnc ⟨fun u v => (h u).symm.trans (h v)⟩
  let x : {w : W // w ≠ r} → ℤ := fun u => if ¬ R u.1 then 1 else 0
  have hxM : x ᵥ* M = 0 := by
    ext j; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply, M, Matrix.submatrix_apply, id_eq, incM, x]
    let f := (e j).1
    have ha : (subG src dst S).Adj (src f) (dst f) := by rw [subG, fromRel_adj]; exact ⟨hloop f, Or.inl ⟨f, (e j).2, rfl, rfl⟩⟩
    have hi : R (src f) ↔ R (dst f) := ⟨fun h => h.trans ha.reachable, fun h => h.trans ha.symm.reachable⟩
    have ht : ∀ w : W, (∑ u : {w // w ≠ r}, (if ¬ R u.1 then (1 : ℤ) else 0) * (if w = u.1 then 1 else 0)) =
        if ¬ R w then 1 else 0 := fun w => by
      by_cases hw : w = r
      · subst hw; rw [sum_eq_zero (fun u _ => by simp [u.2.symm])]; simp [R]
      · rw [sum_eq_single ⟨w, hw⟩]
        · simp
        · intro u _ hu; simp [show w ≠ u.1 from fun h => hu (Subtype.ext h.symm)]
        · intro h; exact absurd (mem_univ _) h
    simp_rw [mul_sub]; rw [sum_sub_distrib, ht (src f), ht (dst f)]; simp [hi]
  have h0 : x ᵥ* (M * M.adjugate) = 0 := by rw [← Matrix.vecMul_vecMul, hxM, Matrix.zero_vecMul]
  rw [Matrix.mul_adjugate, Matrix.vecMul_smul, Matrix.vecMul_one] at h0
  simpa [x, hu₀] using congr_fun h0 ⟨u₀, fun h => hu₀ (by rw [h])⟩

lemma unique_par {W : Type*} [DecidableEq W] {T : SimpleGraph W} (hT : T.IsTree) (r u p₁ p₂ : W)
    (ha₁ : T.Adj u p₁) (hl₁ : T.dist r p₁ < T.dist r u) (ha₂ : T.Adj u p₂) (hl₂ : T.dist r p₂ < T.dist r u) : p₁ = p₂ := by
  obtain ⟨q₁, hq₁, len₁⟩ := hT.connected.exists_path_of_dist p₁ r
  obtain ⟨q₂, hq₂, len₂⟩ := hT.connected.exists_path_of_dist p₂ r
  have hns : ∀ {p} (q : T.Walk p r), q.length = T.dist p r → T.dist r p < T.dist r u → u ∉ q.support := fun q hl hlt hm => by
    have d1 := T.dist_le (q.dropUntil u hm); have d2 := q.length_dropUntil_le_length hm
    rw [SimpleGraph.dist_comm] at d1 hl; omega
  have hp₁ : (Walk.cons ha₁ q₁).IsPath := hq₁.cons (hns q₁ len₁ hl₁)
  have hp₂ : (Walk.cons ha₂ q₂).IsPath := hq₂.cons (hns q₂ len₂ hl₂)
  simpa using congrArg Walk.snd ((hT.existsUnique_path u r).unique hp₁ hp₂)

lemma det_tr {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (hsim : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂)
    (S : Finset F) (e : {w : W // w ≠ r} ≃ S) (hT : (subG src dst S).IsTree) :
    ((incM r src dst).submatrix id (fun j => (e j).1)).det ^ 2 = 1 := by
  classical
  let T := subG src dst S; change T.IsTree at hT
  have ha : ∀ f : S, T.Adj (src f.1) (dst f.1) := fun f => by
    show (subG src dst S).Adj _ _; rw [subG, fromRel_adj]; exact ⟨hloop f.1, Or.inl ⟨f.1, f.2, rfl, rfl⟩⟩
  let ch : S → {w : W // w ≠ r} := fun f =>
    if h : T.dist r (src f.1) < T.dist r (dst f.1) then ⟨dst f.1, fun e => by rw [e, SimpleGraph.dist_self] at h; omega⟩
    else ⟨src f.1, fun e => by have := hT.dist_ne_of_adj r (ha f); rw [e, SimpleGraph.dist_self] at h this; omega⟩
  let par : S → W := fun f => if T.dist r (src f.1) < T.dist r (dst f.1) then src f.1 else dst f.1
  have hsp : ∀ f : S, s(src f.1, dst f.1) = s(par f, (ch f).1) ∧ T.Adj (ch f).1 (par f) ∧ T.dist r (par f) < T.dist r (ch f).1 := fun f => by
    by_cases h : T.dist r (src f.1) < T.dist r (dst f.1)
    · exact ⟨by simp [par, ch, h], by simp [par, ch, h, (ha f).symm], by simp [par, ch, h]⟩
    · have := hT.dist_ne_of_adj r (ha f)
      exact ⟨by simp [par, ch, h, Sym2.eq_swap], by simp [par, ch, h, ha f], by simp [par, ch, h]; omega⟩
  have hci : Function.Injective ch := fun f₁ f₂ heq => by
    have hv : (ch f₁).1 = (ch f₂).1 := congrArg Subtype.val heq
    have ⟨s1, a1, d1⟩ := hsp f₁; have ⟨s2, a2, d2⟩ := hsp f₂
    exact Subtype.ext (hsim f₁.1 f₂.1 (by rw [s1, s2, unique_par hT r _ _ _ a1 d1 (hv ▸ a2) (hv ▸ d2), hv]))
  let et : {w : W // w ≠ r} ≃ S := (ofBijective ch ((Fintype.bijective_iff_injective_and_card ch).2 ⟨hci, (Fintype.card_congr e).symm⟩)).symm
  have hsq : ((incM r src dst).submatrix id (fun v => (et v).1)).det ^ 2 = 1 :=
    det_inc_sq_of_rk r src dst hloop (T.dist r) (fun v => (et v).1) fun v => by
      have hv : (ch (et v)).1 = v.1 := congrArg Subtype.val ((ofBijective ch _).apply_symm_apply v)
      have ⟨hs, _, hd⟩ := hsp (et v); rw [hv] at hs hd
      rcases Sym2.eq_iff.mp hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      exacts [Or.inr ⟨h2, h1 ▸ hd⟩, Or.inl ⟨h1, h2 ▸ hd⟩]
  rw [show (incM r src dst).submatrix id (fun j => (e j).1) = ((incM r src dst).submatrix id (fun v => (et v).1)).submatrix id (e.trans et.symm) from by ext u j; simp,
    ← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.det_permute, Matrix.det_transpose]
  rcases Int.units_eq_one_or (Perm.sign (e.trans et.symm)) with h | h <;> simp [h, hsq]

lemma card_es {W F : Type*} (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (hsim : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂) (S : Finset F) :
    Nat.card (subG src dst S).edgeSet = S.card := by
  let g : S → (subG src dst S).edgeSet := fun f =>
    ⟨s(src f.1, dst f.1), by rw [mem_edgeSet, subG, fromRel_adj]; exact ⟨hloop f.1, Or.inl ⟨f.1, f.2, rfl, rfl⟩⟩⟩
  have hbij : Function.Bijective g := ⟨fun _ _ h => Subtype.ext (hsim _ _ (congrArg Subtype.val h)), by
    rintro ⟨e, he⟩; induction e using Sym2.ind with
    | _ a b =>
      rw [mem_edgeSet, subG, fromRel_adj] at he
      rcases he.2 with ⟨f, hf, rfl, rfl⟩ | ⟨f, hf, rfl, rfl⟩
      exacts [⟨⟨f, hf⟩, rfl⟩, ⟨⟨f, hf⟩, Subtype.ext Sym2.eq_swap⟩]⟩
  rw [← Nat.card_congr (ofBijective g hbij), Nat.card_eq_fintype_card, Fintype.card_coe]

theorem kirch {W F : Type*} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F]
    (r : W) (src dst : F → W) (hloop : ∀ e, src e ≠ dst e)
    (hsim : ∀ e₁ e₂, s(src e₁, dst e₁) = s(src e₂, dst e₂) → e₁ = e₂) :
    (Nat.card {T : SimpleGraph W // T ≤ fromRel (fun u v => ∃ e : F, src e = u ∧ dst e = v) ∧ T.IsTree} : ℤ) =
      ((incM r src dst) * (incM r src dst)ᵀ).det := by
  classical
  have hcW := card_ne r; set m := Fintype.card {w : W // w ≠ r}; let G := subG src dst
  let eOf : ∀ s : {s : Finset F // s.card = m}, {w : W // w ≠ r} ≃ s.1 :=
    fun s => Classical.choice (Fintype.card_eq.mp (by rw [Fintype.card_coe, s.2]))
  rw [cauchy_binet (incM r src dst) eOf]
  have ht : ∀ s : {s : Finset F // s.card = m},
      ((incM r src dst).submatrix id (fun j => (eOf s j).1)).det ^ 2 = if (G s.1).IsTree then (1 : ℤ) else 0 := fun s => by
    by_cases hc : (G s.1).Connected
    · have hT : (G s.1).IsTree := by rw [isTree_iff_connected_and_card, card_es src dst hloop hsim, s.2, Nat.card_eq_fintype_card]; exact ⟨hc, hcW⟩
      simp [hT, det_tr r src dst hloop hsim s.1 (eOf s) hT]
    · simp [show ¬ (G s.1).IsTree from fun h => hc h.connected, det_nc r src dst hloop s.1 (eOf s) hc]
  rw [sum_congr rfl (fun s _ => ht s), sum_boole]
  let toT : {s : {s : Finset F // s.card = m} // (G s.1).IsTree} →
      {T : SimpleGraph W // T ≤ fromRel (fun u v => ∃ e : F, src e = u ∧ dst e = v) ∧ T.IsTree} := fun s =>
    ⟨G s.1.1, ⟨fun u v h => by
      change (subG src dst _).Adj u v at h; rw [subG, fromRel_adj] at h; rw [fromRel_adj]
      exact ⟨h.1, by rcases h.2 with ⟨e, _, h1, h2⟩ | ⟨e, _, h1, h2⟩; exacts [Or.inl ⟨e, h1, h2⟩, Or.inr ⟨e, h1, h2⟩]⟩, s.2⟩⟩
  have hbij : Function.Bijective toT := ⟨by
    rintro ⟨⟨s₁, _⟩, _⟩ ⟨⟨s₂, _⟩, _⟩ heq; have hG : G s₁ = G s₂ := congrArg Subtype.val heq
    apply Subtype.ext; apply Subtype.ext; ext f
    have hm : ∀ s : Finset F, f ∈ s ↔ (G s).Adj (src f) (dst f) := fun s => by
      show f ∈ s ↔ (subG src dst s).Adj _ _; rw [subG, fromRel_adj]
      refine ⟨fun hf => ⟨hloop f, Or.inl ⟨f, hf, rfl, rfl⟩⟩, ?_⟩
      rintro ⟨_, ⟨e, he, h1, h2⟩ | ⟨e, he, h1, h2⟩⟩
      exacts [hsim e f (by rw [h1, h2]) ▸ he, hsim e f (by rw [h1, h2, Sym2.eq_swap]) ▸ he]
    rw [hm s₁, hm s₂, hG], by
    rintro ⟨T, hle, hTt⟩; let s : Finset F := univ.filter (fun e => T.Adj (src e) (dst e))
    have hsub : G s = T := by
      ext u v; show (subG src dst s).Adj u v ↔ _; rw [subG, fromRel_adj]; constructor
      · rintro ⟨_, ⟨e, he, rfl, rfl⟩ | ⟨e, he, rfl, rfl⟩⟩; exacts [(mem_filter.mp he).2, (mem_filter.mp he).2.symm]
      · intro h; have hH := hle h; rw [fromRel_adj] at hH
        refine ⟨hH.1, ?_⟩; rcases hH.2 with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩
        exacts [Or.inl ⟨e, mem_filter.mpr ⟨mem_univ _, h⟩, rfl, rfl⟩, Or.inr ⟨e, mem_filter.mpr ⟨mem_univ _, h.symm⟩, rfl, rfl⟩]
    have hsc : s.card = m := by
      have h1 := (isTree_iff_connected_and_card.mp hTt).2
      rw [← hsub, card_es src dst hloop hsim, Nat.card_eq_fintype_card, ← hcW] at h1; omega
    exact ⟨⟨⟨s, hsc⟩, hsub.symm ▸ hTt⟩, Subtype.ext hsub⟩⟩
  exact_mod_cast (show Nat.card _ = (univ.filter _).card by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (ofBijective toT hbij), Fintype.card_subtype])

lemma V_ext {n : ℕ} {x y : V n} (h1 : x.1.val = y.1.val) (h2 : x.2.val = y.2.val) : x = y := by
  cases x; cases y; dsimp at h1 h2; cases Fin.ext h1; congr 1; exact Fin.ext h2
def rV (n : ℕ) (hn : 1 ≤ n) : V n := ⟨⟨0, by omega⟩, ⟨0, by dsimp; omega⟩⟩
lemma ne_rV {n : ℕ} {hn : 1 ≤ n} {u : V n} (hu : u ≠ rV n hn) : u.1.val ≠ 0 :=
  fun h0 => hu (V_ext h0 (by simp [rV]; omega))
def rk (n : ℕ) (u : V n) : ℕ :=
  u.1.val * (2 * n + 2) + if u.2.val = 0 then 1 else if u.2.val = 1 then 0 else u.2.val
lemma rk_row {n : ℕ} {u v : V n} (h : u.1.val < v.1.val) : rk n u < rk n v := by
  have := u.1.isLt; have := u.2.isLt; unfold rk; split_ifs <;> nlinarith
abbrev Ch (n : ℕ) := {ik : Fin n × Fin n // 1 ≤ ik.2.val ∧ ik.2.val < ik.1.val}

lemma card_Ch (n : ℕ) (hn : 1 ≤ n) : Fintype.card (Ch n) = (n - 1) * (n - 2) / 2 := by
  let e : Ch n ≃ Σ i : Fin n, Fin (i.val - 1) :=
    { toFun := fun x => ⟨x.1.1, ⟨x.1.2.val - 1, by have := x.2; omega⟩⟩
      invFun := fun ⟨i, k⟩ => ⟨(i, ⟨k.val + 1, by omega⟩), by dsimp; omega, by dsimp; omega⟩
      left_inv := fun x => Subtype.ext (Prod.ext rfl (Fin.ext (by have := x.2; dsimp; omega)))
      right_inv := fun ⟨_, _⟩ => by simp }
  rw [Fintype.card_congr e, Fintype.card_sigma]; simp_rw [Fintype.card_fin]; rw [Fin.sum_univ_eq_sum_range (fun i => i - 1)]
  cases n with
  | zero => omega
  | succ m =>
    rw [sum_range_succ', Nat.zero_sub, add_zero, show m + 1 - 1 = m by omega, show m + 1 - 2 = m - 1 by omega]
    simp only [Nat.add_sub_cancel]; exact sum_range_id m

def pMap (n : ℕ) (hn : 1 ≤ n) (I : Finset (Ch n)) (u : V n) : V n :=
  if hi : u.1.val = 0 then rV n hn
  else if hj0 : u.2.val = 0 then ⟨u.1, ⟨1, by omega⟩⟩
  else if hj1 : u.2.val = 1 then ⟨⟨u.1.val - 1, by omega⟩, ⟨0, by dsimp; omega⟩⟩
  else if hje : u.2.val % 2 = 0 then ⟨u.1, ⟨u.2.val - 1, by omega⟩⟩
  else
    let idx : Ch n := ⟨(u.1, ⟨u.2.val / 2, by omega⟩), ⟨by dsimp; omega, by dsimp; omega⟩⟩
    if idx ∈ I then ⟨⟨u.1.val - 1, by omega⟩, ⟨u.2.val - 1, by dsimp; omega⟩⟩ else ⟨u.1, ⟨u.2.val - 1, by omega⟩⟩

lemma rk_pMap (n : ℕ) (hn : 1 ≤ n) (I : Finset (Ch n)) (u : V n) (hu : u ≠ rV n hn) : rk n (pMap n hn I u) < rk n u := by
  have hi := ne_rV hu; unfold pMap; simp only [hi, ↓reduceDIte]
  split_ifs with h0 h1 _ _
  · dsimp [rk]; simp [h0]
  · exact rk_row (by dsimp; omega)
  · dsimp [rk]; split_ifs <;> omega
  · exact rk_row (by dsimp; omega)
  · dsimp [rk]; split_ifs <;> omega

lemma pMap_adj (n : ℕ) (hn : 1 ≤ n) (I : Finset (Ch n)) (u : V n) (hu : u ≠ rV n hn) : (G n).Adj u (pMap n hn I u) := by
  have hi := ne_rV hu; rw [G, fromRel_adj]
  refine ⟨fun h => by have := rk_pMap n hn I u hu; rw [← h] at this; omega, ?_⟩
  unfold pMap; simp only [hi, ↓reduceDIte]
  split_ifs with h0 h1 _ _
  · exact Or.inl (Or.inl ⟨rfl, by simp [h0]⟩)
  · exact Or.inr (Or.inr ⟨by dsimp; omega, by simp [h1], by simp [h1]⟩)
  · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)
  · exact Or.inr (Or.inr ⟨by dsimp; omega, by omega, by dsimp; omega⟩)
  · exact Or.inr (Or.inl ⟨rfl, by dsimp; omega⟩)

theorem a_lower_bound (n : ℕ) (hn : 1 ≤ n) :
    2 ^ ((n - 1) * (n - 2) / 2) ≤ OMA.S_oeis_a351888.a n := by
  let f : Finset (Ch n) → {T : SimpleGraph (V n) // T ≤ G n ∧ T.IsTree} := fun I =>
    ⟨pTree (rV n hn) (pMap n hn I), ⟨fun u v h => by
      rw [pTree, fromRel_adj] at h; rcases h.2 with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
      exacts [pMap_adj n hn I u hu, (pMap_adj n hn I v hv).symm],
      pTree_isTree _ _ (rk n) (rk_pMap n hn I)⟩⟩
  have hf : Function.Injective f := fun I J hIJ => by
    have hT : pTree (rV n hn) (pMap n hn I) = pTree (rV n hn) (pMap n hn J) := congrArg Subtype.val hIJ
    ext x; have := x.2
    let u : V n := ⟨x.1.1, ⟨2 * x.1.2.val + 1, by omega⟩⟩
    let v : V n := ⟨⟨x.1.1.val - 1, by omega⟩, ⟨2 * x.1.2.val, by dsimp; omega⟩⟩
    have hu : u ≠ rV n hn := fun h => by have := congrArg (fun z : V n => z.1.val) h; simp [u, rV] at this; omega
    have hvr : rk n v < rk n u := rk_row (by dsimp [u, v]; omega)
    have hch : ∀ K : Finset (Ch n), x ∈ K ↔ (pTree (rV n hn) (pMap n hn K)).Adj u v := fun K => by
      rw [pTree, fromRel_adj]
      have hpu : pMap n hn K u = if x ∈ K then v else ⟨x.1.1, ⟨2 * x.1.2.val, by omega⟩⟩ := by
        unfold pMap
        simp only [show u.1.val ≠ 0 by dsimp [u]; omega, show u.2.val ≠ 0 by dsimp [u]; omega,
          show u.2.val ≠ 1 by dsimp [u]; omega, show u.2.val % 2 ≠ 0 by dsimp [u]; omega, ↓reduceDIte]
        rw [show (⟨(u.1, ⟨u.2.val / 2, by dsimp [u]; omega⟩), ⟨by dsimp [u]; omega, by dsimp [u]; omega⟩⟩ : Ch n) = x from
          Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp [u]; omega)))]
        split_ifs <;> exact V_ext (by simp [u, v]) (by simp [u, v])
      refine ⟨fun hx => ⟨fun h => by rw [h] at hvr; omega, Or.inl ⟨hu, by rw [hpu, if_pos hx]⟩⟩, ?_⟩
      rintro ⟨_, ⟨_, h⟩ | ⟨hv, h⟩⟩
      · by_contra hx; rw [hpu, if_neg hx] at h; have := congrArg (fun z : V n => z.1.val) h; dsimp [v] at this; omega
      · have := rk_pMap n hn K v hv; rw [h] at this; omega
    rw [hch I, hch J, hT]
  classical
  rw [OMA.S_oeis_a351888.a, Nat.card_eq_fintype_card, ← card_Ch n hn, ← Fintype.card_finset]
  exact Fintype.card_le_of_injective f hf

abbrev E_H (n : ℕ) := Σ i : Fin n, Fin (2 * i.val)
abbrev E_V (n : ℕ) := Σ i : Fin (n - 1), Fin (i.val + 1)
abbrev E_all (n : ℕ) := E_H n ⊕ E_V n

def srcE (n : ℕ) : E_all n → V n
  | Sum.inl ⟨i, j⟩ => ⟨i, ⟨j.val, by omega⟩⟩
  | Sum.inr ⟨i, k⟩ => ⟨⟨i.val, by omega⟩, ⟨2 * k.val, by dsimp; omega⟩⟩
def dstE (n : ℕ) : E_all n → V n
  | Sum.inl ⟨i, j⟩ => ⟨i, ⟨j.val + 1, by omega⟩⟩
  | Sum.inr ⟨i, k⟩ => ⟨⟨i.val + 1, by omega⟩, ⟨2 * k.val + 1, by dsimp; omega⟩⟩

lemma srcE_lt (n : ℕ) (e : E_all n) :
    (srcE n e).1.val < (dstE n e).1.val ∨ ((srcE n e).1.val = (dstE n e).1.val ∧ (srcE n e).2.val < (dstE n e).2.val) := by
  cases e; exacts [Or.inr ⟨rfl, by simp [srcE, dstE]⟩, Or.inl (by simp [srcE, dstE])]
lemma srcE_ne (n : ℕ) (e : E_all n) : srcE n e ≠ dstE n e := fun h => by
  have := congrArg (fun z : V n => z.1.val) h; have := congrArg (fun z : V n => z.2.val) h
  rcases srcE_lt n e with _ | ⟨_, _⟩ <;> omega
lemma inl_eq {n : ℕ} {a b : E_H n} : (Sum.inl a : E_all n) = Sum.inl b ↔ a.1.val = b.1.val ∧ a.2.val = b.2.val :=
  ⟨fun h => let e := Sum.inl.inj h; ⟨congrArg (·.1.val) e, congrArg (·.2.val) e⟩,
   fun ⟨h1, h2⟩ => by congr 1; cases a; cases b; dsimp at h1 h2; cases Fin.ext h1; congr 1; exact Fin.ext h2⟩
lemma inr_eq {n : ℕ} {a b : E_V n} : (Sum.inr a : E_all n) = Sum.inr b ↔ a.1.val = b.1.val ∧ a.2.val = b.2.val :=
  ⟨fun h => let e := Sum.inr.inj h; ⟨congrArg (·.1.val) e, congrArg (·.2.val) e⟩,
   fun ⟨h1, h2⟩ => by congr 1; cases a; cases b; dsimp at h1 h2; cases Fin.ext h1; congr 1; exact Fin.ext h2⟩

lemma srcE_sim (n : ℕ) (e₁ e₂ : E_all n) (h : s(srcE n e₁, dstE n e₁) = s(srcE n e₂, dstE n e₂)) : e₁ = e₂ := by
  have ⟨hs, hd⟩ : srcE n e₁ = srcE n e₂ ∧ dstE n e₁ = dstE n e₂ := by
    rcases Sym2.eq_iff.mp h with h1 | ⟨h1, h2⟩
    · exact h1
    · exfalso
      have := congrArg (fun z : V n => z.1.val) h1; have := congrArg (fun z : V n => z.2.val) h1
      have := congrArg (fun z : V n => z.1.val) h2; have := congrArg (fun z : V n => z.2.val) h2
      rcases srcE_lt n e₁ with _ | ⟨_, _⟩ <;> rcases srcE_lt n e₂ with _ | ⟨_, _⟩ <;> omega
  have hs1 := congrArg (fun z : V n => z.1.val) hs; have hs2 := congrArg (fun z : V n => z.2.val) hs
  have hd1 := congrArg (fun z : V n => z.1.val) hd
  cases e₁ <;> cases e₂
  · rw [inl_eq]; simp [srcE] at hs1 hs2; exact ⟨hs1, hs2⟩
  · simp [srcE, dstE] at hs1 hd1; omega
  · simp [srcE, dstE] at hs1 hd1; omega
  · rw [inr_eq]; simp [srcE] at hs1 hs2; exact ⟨hs1, by omega⟩

lemma fromRel_E (n : ℕ) : fromRel (fun u v => ∃ e : E_all n, srcE n e = u ∧ dstE n e = v) = G n := by
  rw [G]; congr 1; funext x y; apply propext; constructor
  · rintro ⟨e, rfl, rfl⟩; cases e; exacts [Or.inl ⟨rfl, rfl⟩, Or.inr ⟨rfl, by simp [dstE], rfl⟩]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
    · exact ⟨Sum.inl ⟨x.1, ⟨x.2.val, by omega⟩⟩, V_ext rfl rfl, V_ext h1 h2⟩
    · exact ⟨Sum.inr ⟨⟨x.1.val, by omega⟩, ⟨x.2.val / 2, by dsimp; omega⟩⟩,
        V_ext rfl (by dsimp [srcE]; omega), V_ext h1 (by dsimp [dstE]; omega)⟩

def hex (n : ℕ) (t : TriIdx n) : Fin 6 → E_all n
  | 0 => Sum.inr ⟨⟨t.1.1.val + t.1.2.val - 1, by have := t.2; omega⟩, ⟨t.1.2.val - 1, by have := t.2; dsimp; omega⟩⟩
  | 1 => Sum.inl ⟨⟨t.1.1.val + t.1.2.val, by have := t.2; omega⟩, ⟨2 * (t.1.2.val - 1) + 1, by have := t.2; dsimp; omega⟩⟩
  | 2 => Sum.inl ⟨⟨t.1.1.val + t.1.2.val, by have := t.2; omega⟩, ⟨2 * (t.1.2.val - 1) + 2, by have := t.2; dsimp; omega⟩⟩
  | 3 => Sum.inr ⟨⟨t.1.1.val + t.1.2.val - 1, by have := t.2; omega⟩, ⟨t.1.2.val, by have := t.2; dsimp; omega⟩⟩
  | 4 => Sum.inl ⟨⟨t.1.1.val + t.1.2.val - 1, by have := t.2; omega⟩, ⟨2 * (t.1.2.val - 1) + 1, by have := t.2; dsimp; omega⟩⟩
  | 5 => Sum.inl ⟨⟨t.1.1.val + t.1.2.val - 1, by have := t.2; omega⟩, ⟨2 * (t.1.2.val - 1), by have := t.2; dsimp; omega⟩⟩

def C_mat (n : ℕ) : Matrix (TriIdx n) (E_all n) ℤ := fun t e =>
  (if e = hex n t 0 then 1 else 0) + (if e = hex n t 1 then 1 else 0) + (if e = hex n t 2 then 1 else 0) -
  (if e = hex n t 3 then 1 else 0) - (if e = hex n t 4 then 1 else 0) - (if e = hex n t 5 then 1 else 0)

lemma sum_C (n : ℕ) (f : E_all n → ℤ) (t : TriIdx n) :
    (∑ e, f e * C_mat n t e) = f (hex n t 0) + f (hex n t 1) + f (hex n t 2) - f (hex n t 3) - f (hex n t 4) - f (hex n t 5) := by
  have hd : ∀ e₀, (∑ e, f e * if e = e₀ then (1 : ℤ) else 0) = f e₀ := fun e₀ => by rw [sum_eq_single e₀] <;> simp +contextual
  unfold C_mat; simp_rw [mul_sub, mul_add]; simp only [sum_sub_distrib, sum_add_distrib, hd]

lemma BC_zero (n : ℕ) (hn : 1 ≤ n) : incM (rV n hn) (srcE n) (dstE n) * (C_mat n)ᵀ = 0 := by
  ext u t; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply]
  rw [sum_C]; simp only [incM]; have := t.2
  have h1 : dstE n (hex n t 0) = srcE n (hex n t 1) := V_ext (by simp [dstE, srcE, hex]; omega) (by simp [dstE, srcE, hex])
  have h2 : dstE n (hex n t 1) = srcE n (hex n t 2) := V_ext (by simp [dstE, srcE, hex]) (by simp [dstE, srcE, hex])
  have h3 : dstE n (hex n t 2) = dstE n (hex n t 3) := V_ext (by simp [dstE, hex]; omega) (by simp [dstE, hex]; omega)
  have h4 : srcE n (hex n t 3) = dstE n (hex n t 4) := V_ext (by simp [dstE, srcE, hex]) (by simp [dstE, srcE, hex]; omega)
  have h5 : srcE n (hex n t 4) = dstE n (hex n t 5) := V_ext (by simp [dstE, srcE, hex]) (by simp [dstE, srcE, hex])
  have h6 : srcE n (hex n t 5) = srcE n (hex n t 0) := V_ext (by simp [srcE, hex]) (by simp [srcE, hex])
  rw [h1, h2, h3, h4, h5, h6]; ring

lemma CC_eq_LD (n : ℕ) : C_mat n * (C_mat n)ᵀ = OMA_A351888.L_D n := by
  ext t₁ t₂; simp only [Matrix.mul_apply, Matrix.transpose_apply]; rw [sum_C]
  have ⟨hp1, hq1, _⟩ := t₁.2; have ⟨hp2, hq2, _⟩ := t₂.2
  unfold C_mat OMA_A351888.L_D; simp only [hex, inl_eq, inr_eq, reduceCtorEq, ↓reduceIte]
  generalize t₁.1.1.val = p1 at hp1 ⊢; generalize t₁.1.2.val = q1 at hq1 ⊢
  generalize t₂.1.1.val = p2 at hp2 ⊢; generalize t₂.1.2.val = q2 at hq2 ⊢
  set dp : ℤ := (p2 : ℤ) - p1; set dq : ℤ := (q2 : ℤ) - q1
  have hf : (∀ a b : ℕ, 2 * a + 1 ≠ 2 * b) ∧ (∀ a b : ℕ, 2 * a + 1 ≠ 2 * b + 2) ∧
      (∀ a b : ℕ, 2 * a + 2 ≠ 2 * b + 1) ∧ (∀ a b : ℕ, 2 * a ≠ 2 * b + 1) ∧
      (∀ a b : ℕ, 2 * a + 1 = 2 * b + 1 ↔ a = b) ∧ (∀ a b : ℕ, 2 * a + 2 = 2 * b + 2 ↔ a = b) ∧
      (∀ a b : ℕ, 2 * a = 2 * b ↔ a = b) ∧ (∀ a b : ℕ, 2 * a + 2 = 2 * b ↔ a + 1 = b) ∧
      (∀ a b : ℕ, 2 * a = 2 * b + 2 ↔ a = b + 1) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro a b <;> omega
  simp only [hf, and_false, ↓reduceIte]
  have he :
      ((p2 + q2 - 1 = p1 + q1 - 1 ∧ q2 - 1 = q1 - 1) ↔ (dp = 0 ∧ dq = 0)) ∧
      ((p2 + q2 - 1 = p1 + q1 - 1 ∧ q2 - 1 = q1) ↔ (dp = -1 ∧ dq = 1)) ∧
      ((p2 + q2 = p1 + q1 ∧ q2 - 1 = q1 - 1) ↔ (dp = 0 ∧ dq = 0)) ∧
      ((p2 + q2 = p1 + q1 - 1 ∧ q2 - 1 = q1 - 1) ↔ (dp = -1 ∧ dq = 0)) ∧
      ((p2 + q2 = p1 + q1 - 1 ∧ q2 - 1 + 1 = q1 - 1) ↔ (dp = 0 ∧ dq = -1)) ∧
      ((p2 + q2 - 1 = p1 + q1 - 1 ∧ q2 = q1 - 1) ↔ (dp = 1 ∧ dq = -1)) ∧
      ((p2 + q2 - 1 = p1 + q1 - 1 ∧ q2 = q1) ↔ (dp = 0 ∧ dq = 0)) ∧
      ((p2 + q2 - 1 = p1 + q1 ∧ q2 - 1 = q1 - 1) ↔ (dp = 1 ∧ dq = 0)) ∧
      ((p2 + q2 - 1 = p1 + q1 ∧ q2 - 1 = q1 - 1 + 1) ↔ (dp = 0 ∧ dq = 1)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  simp only [he]; split_ifs <;> omega

def eS0 (n : ℕ) (hn : 1 ≤ n) (v : {w : V n // w ≠ rV n hn}) : E_all n :=
  have hi := ne_rV v.2
  if v.1.2.val = 0 then Sum.inl ⟨v.1.1, ⟨0, by omega⟩⟩
  else if v.1.2.val = 1 then Sum.inr ⟨⟨v.1.1.val - 1, by omega⟩, ⟨0, by dsimp; omega⟩⟩
  else Sum.inl ⟨v.1.1, ⟨v.1.2.val - 1, by omega⟩⟩

def ePart (n : ℕ) (hn : 1 ≤ n) : {w : V n // w ≠ rV n hn} ⊕ TriIdx n ≃ E_all n where
  toFun := Sum.elim (eS0 n hn) (fun t => hex n t 3)
  invFun
    | Sum.inl ⟨i, j⟩ =>
      Sum.inl ⟨⟨i, if j.val = 0 then ⟨0, by omega⟩ else ⟨j.val + 1, by omega⟩⟩,
        fun h => by have := j.isLt; have := congrArg (fun z : V n => z.1.val) h; simp [rV] at this; omega⟩
    | Sum.inr ⟨r, m⟩ =>
      if hm : m.val = 0 then
        Sum.inl ⟨⟨⟨r.val + 1, by omega⟩, ⟨1, by dsimp; omega⟩⟩,
          fun h => by have := congrArg (fun z : V n => z.1.val) h; simp [rV] at this⟩
      else Sum.inr ⟨(⟨r.val + 1 - m.val, by omega⟩, ⟨m.val, by omega⟩),
          ⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩⟩
  left_inv x := by
    cases x with
    | inl v =>
      have hi := ne_rV v.2; dsimp only [Sum.elim_inl, eS0]
      by_cases h0 : v.1.2.val = 0
      · simp only [h0, ↓reduceIte]; congr 1; exact Subtype.ext (V_ext rfl (by dsimp; omega))
      · by_cases h1 : v.1.2.val = 1
        · simp only [h0, ↓reduceIte]; simp only [h1, ↓reduceIte]; dsimp
          congr 1; exact Subtype.ext (V_ext (by dsimp; omega) (by dsimp; exact h1.symm))
        · simp only [h0, h1, show v.1.2.val - 1 ≠ 0 by omega, ↓reduceIte]
          congr 1; exact Subtype.ext (V_ext rfl (by dsimp; omega))
    | inr t =>
      have := t.2; simp only [Sum.elim_inr, hex, show t.1.2.val ≠ 0 by omega, ↓reduceDIte]
      congr 1; exact Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext rfl))
  right_inv e := by
    cases e with
    | inl a => rcases a with ⟨i, j⟩; dsimp only; by_cases hj : j.val = 0 <;> simp [hj, eS0]; exact Fin.ext hj.symm
    | inr a =>
      rcases a with ⟨r, m⟩; dsimp only; by_cases hm : m.val = 0
      · simp [hm, eS0]; exact Fin.ext hm.symm
      · simp only [hm, ↓reduceDIte, Sum.elim_inr, hex, inr_eq]; exact ⟨by omega, trivial⟩

lemma det_B1 (n : ℕ) (hn : 1 ≤ n) :
    ((incM (rV n hn) (srcE n) (dstE n)).submatrix id (ePart n hn ∘ Sum.inl)).det ^ 2 = 1 :=
  det_inc_sq_of_rk (rV n hn) (srcE n) (dstE n) (srcE_ne n) (rk n) (eS0 n hn) fun v => by
    have hi := ne_rV v.2; unfold eS0; split_ifs with h0 h1
    · exact Or.inl ⟨V_ext rfl (by simp [srcE, h0]), by dsimp [rk, dstE]; simp [h0]⟩
    · exact Or.inr ⟨V_ext (by simp [dstE]; omega) (by simp [dstE, h1]), rk_row (by simp [srcE]; omega)⟩
    · exact Or.inr ⟨V_ext rfl (by simp [dstE]; omega), by dsimp [rk, srcE]; split_ifs <;> omega⟩

lemma det_C2 (n : ℕ) (hn : 1 ≤ n) :
    ((C_mat n).submatrix id (ePart n hn ∘ Sum.inr)).det ^ 2 = 1 := by
  let C2 := (C_mat n).submatrix id (ePart n hn ∘ Sum.inr)
  have hC2 : ∀ u v : TriIdx n, C2 u v =
      (if v.1.1.val + v.1.2.val - 1 = u.1.1.val + u.1.2.val - 1 ∧ v.1.2.val = u.1.2.val - 1 then 1 else 0) -
      (if v.1.1.val + v.1.2.val - 1 = u.1.1.val + u.1.2.val - 1 ∧ v.1.2.val = u.1.2.val then 1 else 0) := fun u v => by
    simp only [C2, Matrix.submatrix_apply, id_eq, Function.comp, ePart, Equiv.coe_fn_mk,
      Sum.elim_inr, C_mat, hex, inr_eq, reduceCtorEq, ↓reduceIte]; ring
  have htri : C2.det = ∏ t, C2 t t := det_tri C2 (fun t => n - t.1.2.val) fun u v huv hle => by
    rw [hC2]; have := u.2; have := v.2
    have h1 : ¬ (v.1.1.val + v.1.2.val - 1 = u.1.1.val + u.1.2.val - 1 ∧ v.1.2.val = u.1.2.val - 1) := by omega
    have h2 : ¬ (v.1.1.val + v.1.2.val - 1 = u.1.1.val + u.1.2.val - 1 ∧ v.1.2.val = u.1.2.val) := fun ⟨_, _⟩ =>
      huv (Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))))
    simp [h1, h2]
  change C2.det ^ 2 = 1; rw [htri, ← prod_pow]; refine prod_eq_one fun t _ => ?_
  rw [hC2]; have := t.2; simp [show t.1.2.val ≠ t.1.2.val - 1 by omega]

theorem a_eq_det_L_D (n : ℕ) (hn : 3 ≤ n) :
    (OMA.S_oeis_a351888.a n : ℤ) = (OMA_A351888.L_D n).det := by
  have hn1 : 1 ≤ n := by omega
  have hK := kirch (rV n hn1) (srcE n) (dstE n) (srcE_ne n) (srcE_sim n)
  rw [fromRel_E n] at hK
  rw [OMA.S_oeis_a351888.a, hK, sylvester _ (C_mat n) (ePart n hn1) (BC_zero n hn1) (det_B1 n hn1) (det_C2 n hn1), CC_eq_LD n]

end OMA_A351888.Part1A
end Mod_Part1A

section Mod_Part2

open scoped BigOperators
open Polynomial Finset

namespace OMA_A351888.Part2

abbrev ZP (p : ℕ) := (ZMod p)[X]
abbrev BP (p : ℕ) := (ZP p)[X]
abbrev AC (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

lemma nc_ne0 {k : Type*} [Ring k] {p n : ℕ} [CharP k p] (h0 : 0 < n) (hp : n < p) : (n : k) ≠ 0 :=
  fun h => Nat.not_lt.mpr (Nat.le_of_dvd h0 ((CharP.cast_eq_zero_iff k p n).mp h)) hp

lemma c_ne0 {k : Type*} [Field k] {p : ℕ} [CharP k p] (hp : 5 ≤ p) :
    (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 ∧ (4 : k) ≠ 0 ∧ (6 : k) ≠ 0 ∧ (8 : k) ≠ 0 ∧ (108 : k) ≠ 0 := by
  have h2 : (2 : k) ≠ 0 := by simpa using nc_ne0 (k := k) (p := p) (n := 2) (by omega) (by omega)
  have h3 : (3 : k) ≠ 0 := by simpa using nc_ne0 (k := k) (p := p) (n := 3) (by omega) (by omega)
  refine ⟨h2, h3, ?_, ?_, ?_, ?_⟩
  · rw [show (4 : k) = 2 ^ 2 by norm_num]; exact pow_ne_zero _ h2
  · rw [show (6 : k) = 2 * 3 by norm_num]; exact mul_ne_zero h2 h3
  · rw [show (8 : k) = 2 ^ 3 by norm_num]; exact pow_ne_zero _ h2
  · rw [show (108 : k) = 2 ^ 2 * 3 ^ 3 by norm_num]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)

lemma R0_ne {p : ℕ} [Fact p.Prime] {u : AC p} (h : aeval u (R0_poly (ZMod p)) ≠ 0) :
    u ≠ 0 ∧ u - 1 ≠ 0 ∧ u + 1 ≠ 0 ∧ u - 2 ≠ 0 ∧ 2 * u - 1 ≠ 0 := by
  simp only [R0_poly, map_mul, map_sub, map_add, map_one, map_ofNat, aeval_X, mul_ne_zero_iff] at h
  tauto

lemma card_mul_le_deg {k : Type*} [Field k] [DecidableEq k] {P : k[X]} (hP : P ≠ 0) {M : ℕ}
    {S : Finset k} (hS : ∀ u ∈ S, (X - C u) ^ M ∣ P) : M * S.card ≤ P.natDegree := by
  have h1 : ∀ m : Multiset k, ∑ u ∈ S, m.count u ≤ m.card := fun m => by
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a m ih =>
      simp only [Multiset.card_cons, Multiset.count_cons, sum_add_distrib]
      have : (∑ u ∈ S, if u = a then 1 else 0) ≤ 1 := by by_cases h : a ∈ S <;> simp [h]
      omega
  have h2 : M * S.card ≤ ∑ u ∈ S, P.roots.count u := by
    rw [mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => by rw [count_roots]; exact (le_rootMultiplicity_iff hP).mpr (hS u hu)
  exact (h2.trans (h1 P.roots)).trans (card_roots' P)

noncomputable def tDeriv {R : Type*} [CommRing R] (R0 U f : R[X]) : R[X] := R0 * f.derivative - U * f

lemma map_tDeriv_iter {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (R0 U P : R[X]) :
    ∀ n : ℕ, (tDeriv (R0.map f) (U.map f))^[n] (P.map f) = ((tDeriv R0 U)^[n] P).map f
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', map_tDeriv_iter f R0 U P n]
    simp [tDeriv, derivative_map]

lemma dvd_pow_tDeriv {k : Type*} [Field k] {R0 U : k[X]} {u : k} (hR0 : R0.eval u ≠ 0)
    {M : ℕ} (hM : ∀ j < M, ((j + 1 : ℕ) : k) ≠ 0) :
    ∀ m ≤ M, ∀ P : k[X], (∀ j < m, ((tDeriv R0 U)^[j] P).eval u = 0) → (X - C u) ^ m ∣ P := by
  intro m; induction m with
  | zero => intro _ _ _; simp
  | succ m ih =>
    intro hm P hP
    by_cases hP0 : P = 0; · simp [hP0]
    have h0 : P.eval u = 0 := hP 0 (Nat.zero_lt_succ m)
    have hm_d : (X - C u) ^ m ∣ tDeriv R0 U P := ih (Nat.le_of_succ_le hm) _ fun j hj => by
      rw [← Function.iterate_succ_apply]; exact hP (j + 1) (Nat.succ_lt_succ hj)
    set r := P.rootMultiplicity u
    suffices hr : m + 1 ≤ r from (pow_dvd_pow _ hr).trans (pow_rootMultiplicity_dvd P u)
    by_contra hlt
    have hr1 : 1 ≤ r := (rootMultiplicity_pos hP0).mpr h0
    obtain ⟨g, hPg⟩ := pow_rootMultiplicity_dvd P u
    have hg_ne : g.eval u ≠ 0 := fun hg0 => by
      obtain ⟨g', rfl⟩ := dvd_iff_isRoot.mpr hg0
      have := (le_rootMultiplicity_iff hP0).mpr ⟨g', by rw [hPg, pow_succ]; ring⟩
      omega
    have hd_RP' : (X - C u) ^ r ∣ R0 * P.derivative := by
      simpa [tDeriv] using dvd_add ((pow_dvd_pow _ (by omega)).trans hm_d)
        (dvd_mul_of_dvd_right (pow_rootMultiplicity_dvd P u) U)
    have hrp : (X - C u) ^ r = (X - C u) ^ (r - 1) * (X - C u) := by
      rw [← pow_succ, Nat.sub_add_cancel hr1]
    have hP' : P.derivative = (X - C u) ^ (r - 1) * (C (r : k) * g + (X - C u) * g.derivative) := by
      rw [hPg, derivative_mul, derivative_pow]; simp; rw [hrp]; ring
    obtain ⟨q, hq⟩ := hd_RP'
    have hq1 : R0 * (C (r : k) * g + (X - C u) * g.derivative) = (X - C u) * q :=
      mul_left_cancel₀ (pow_ne_zero _ (X_sub_C_ne_zero u)) <| by
        rw [hP', hrp] at hq; linear_combination hq
    have hev := congr_arg (eval u) hq1
    simp only [eval_mul, eval_add, eval_C, eval_sub, eval_X, sub_self, zero_mul, add_zero] at hev
    have hr_ne : (r : k) ≠ 0 := by simpa [Nat.sub_add_cancel hr1] using hM (r - 1) (by omega)
    exact mul_ne_zero hR0 (mul_ne_zero hr_ne hg_ne) hev

lemma exists_ker {F : Type*} [Field F] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : (ι → F) →ₗ[F] (κ → F)) (hc : Fintype.card κ < Fintype.card ι) :
    ∃ v, v ≠ 0 ∧ T v = 0 := by
  have hker : LinearMap.ker T ≠ ⊥ := fun h => by
    have := LinearMap.finrank_le_finrank_of_injective (LinearMap.ker_eq_bot.mp h)
    simp at this; omega
  obtain ⟨v, hm, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  exact ⟨v, hn, LinearMap.mem_ker.mp hm⟩

lemma mul_d {R : Type*} [CommRing R] {R0 f g Lf Lg : R[X]}
    (hf : R0 * f.derivative = f * Lf) (hg : R0 * g.derivative = g * Lg) :
    R0 * (f * g).derivative = f * g * (Lf + Lg) := by
  rw [derivative_mul]; linear_combination g * hf + f * hg

lemma pow_d {R : Type*} [CommRing R] {R0 f Lf : R[X]} (hf : R0 * f.derivative = f * Lf) :
    ∀ n : ℕ, R0 * (f ^ n).derivative = f ^ n * ((n : R[X]) * Lf)
  | 0 => by simp
  | n + 1 => by rw [pow_succ', mul_d hf (pow_d hf n), Nat.cast_succ]; ring

lemma deg_R0 (R : Type*) [CommRing R] : (R0_poly R).natDegree ≤ 5 := by
  unfold R0_poly; compute_degree!

lemma deg_As (R : Type*) [CommRing R] :
    (A_X R).natDegree ≤ 6 ∧ (A_Xi R).natDegree ≤ 6 ∧ (A_Y R).natDegree ≤ 6 ∧
    (A_Yi R).natDegree ≤ 6 ∧ (A_XY R).natDegree ≤ 6 ∧ (A_XYi R).natDegree ≤ 6 := by
  unfold A_X A_Xi A_Y A_Yi A_XY A_XYi; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> compute_degree!

lemma deg_Qp (p : ℕ) : (Qp_mod p).natDegree ≤ 6 * p := by
  refine natDegree_map_le.trans (natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_)
  have hPp : (Pp_poly p).natDegree ≤ 6 * p := by
    unfold Pp_poly R0_poly A_X A_Xi A_Y A_Yi A_XY A_XYi; compute_degree; omega
  rw [Qp_poly_coeff, coeff_eq_zero_of_natDegree_lt (hPp.trans_lt hk), Int.zero_ediv]

lemma dMul {R : Type*} [CommRing R] {f g : R[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
    (f * g).natDegree ≤ a + b := natDegree_mul_le.trans (Nat.add_le_add hf hg)
lemma dAdd {R : Type*} [CommRing R] {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (f + g).natDegree ≤ n := (natDegree_add_le _ _).trans (max_le hf hg)
lemma dSub {R : Type*} [CommRing R] {f g : R[X]} {n : ℕ} (hf : f.natDegree ≤ n) (hg : g.natDegree ≤ n) :
    (f - g).natDegree ≤ n := (natDegree_sub_le _ _).trans (max_le hf hg)
lemma map_ne0 {p : ℕ} [Fact p.Prime] {P : ZP p} (h : P ≠ 0) :
    P.map (algebraMap (ZMod p) (AC p)) ≠ 0 :=
  fun h0 => h (Polynomial.map_injective _ (algebraMap (ZMod p) (AC p)).injective (by simpa using h0))

lemma deg_mul_d {R : Type*} [CommRing R] {f g : R[X]} {df dg : ℕ}
    (hf : f.natDegree ≤ df) (hg : g.natDegree ≤ dg) (hdf : 1 ≤ df) :
    (f * g.derivative).natDegree ≤ dg + (df - 1) := by
  by_cases h0 : g.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h0, derivative_C, mul_zero, natDegree_zero]; exact Nat.zero_le _
  · exact (dMul hf (natDegree_derivative_le g)).trans (by omega)

lemma coeff_mul_top {R : Type*} [CommRing R] {f g : R[X]} {m n : ℕ}
    (hf : f.natDegree ≤ m) (hg : g.natDegree ≤ n) :
    (f * g).coeff (m + n) = f.coeff m * g.coeff n := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => f.coeff i * g.coeff j),
    sum_eq_single m]
  · simp
  · intro i _ hne; rcases lt_or_gt_of_ne hne with h | h
    · rw [coeff_eq_zero_of_natDegree_lt (hg.trans_lt (by omega)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hf.trans_lt h), zero_mul]
  · simp

lemma deg_X_d_mul {R : Type*} [CommRing R] (f g : R[X]) :
    (X * (f.derivative * g)).natDegree ≤ f.natDegree + g.natDegree := by
  by_cases h : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h, derivative_C]; simp
  · have := natDegree_mul_le (p := (X : R[X])) (q := f.derivative * g)
    have := natDegree_mul_le (p := f.derivative) (q := g)
    have := natDegree_derivative_le f; have := natDegree_X_le (R := R); omega

lemma coeff_X_d_mul_top {R : Type*} [CommRing R] (f g : R[X]) :
    (X * (f.derivative * g)).coeff (f.natDegree + g.natDegree) =
      (f.natDegree : R) * f.leadingCoeff * g.leadingCoeff := by
  by_cases h : f.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero h, derivative_C]; simp
  · have hp : 1 ≤ f.natDegree := Nat.pos_of_ne_zero h
    rw [show f.natDegree + g.natDegree = (f.natDegree - 1 + g.natDegree) + 1 by omega,
      coeff_X_mul, coeff_mul_top (natDegree_derivative_le f) le_rfl, coeff_derivative,
      Nat.sub_add_cancel hp]
    simp only [leadingCoeff, ← Nat.cast_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp]; ring

lemma dvd_deriv_pow {R : Type*} [CommRing R] {f P : R[X]} {m : ℕ} (hm : 1 ≤ m) (h : f ^ m ∣ P) :
    f ^ (m - 1) ∣ P.derivative := by
  obtain ⟨Q, rfl⟩ := h
  rw [derivative_mul, derivative_pow,
    show f ^ m = f ^ (m - 1) * f by rw [← pow_succ, Nat.sub_add_cancel hm]]
  exact dvd_add ⟨C (m : R) * f.derivative * Q, by ring⟩ ⟨f * Q.derivative, by ring⟩

lemma clause4 (p : ℕ) (_hp : p.Prime) (hp5 : 5 ≤ p) (k : Type) [Field k] [CharP k p] (x y : k)
    (hx : x ≠ 0) (hy : y ≠ 0) (hxy1 : ¬ (x = 1 ∧ y = 1)) (hF : F_laurent x x⁻¹ y y⁻¹ = 0) :
    x * y + x - 2 ≠ 0 ∧
    let u := (2 * x - x * y - 1) / (x * y + x - 2)
    u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) ≠ 0 ∧ X_eval u = x ∧ Y_eval u = y := by
  obtain ⟨h2, h3, _, h6, _, _⟩ := c_ne0 (k := k) (p := p) hp5
  have hFnum : -x ^ 2 * y ^ 2 - x ^ 2 * y - x * y ^ 2 + 6 * x * y - x - y - 1 = 0 := by
    have h0 : x * y * F_laurent x x⁻¹ y y⁻¹ = 0 := by rw [hF, mul_zero]
    unfold F_laurent at h0; field_simp [hx, hy] at h0; linear_combination h0
  have hx1 : x = 1 → False := fun h => hxy1 ⟨h, by
    rw [h] at hFnum
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero
      ((mul_eq_zero.mp (show (-2 : k) * (y - 1) ^ 2 = 0 by linear_combination hFnum)).resolve_left
        (neg_ne_zero.mpr h2)))⟩
  have hsq : ∀ c : k, c ≠ 0 → c * (x - 1) ^ 2 = 0 → False := fun c hc h =>
    hx1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hc)))
  set N : k := 2 * x - x * y - 1
  set D : k := x * y + x - 2
  have hD : D ≠ 0 := fun h0 => hsq (-6) (neg_ne_zero.mpr h6) <| by
    linear_combination x * hFnum + (x ^ 2 * y + x * y - 5 * x + 3) * h0
  have hN : N ≠ 0 := fun h0 => hsq (-6 * x) (mul_ne_zero (neg_ne_zero.mpr h6) hx) <| by
    linear_combination x * hFnum - x * (x * y + 3 * x + y - 5) * h0
  have hND : N - D ≠ 0 := fun h0 => by
    have hm : (x - 1) ^ 2 * (x + 1) = 0 :=
      (mul_eq_zero.mp (show (-3 : k) * ((x - 1) ^ 2 * (x + 1)) = 0 by
        linear_combination 4 * x * hFnum - (2 * x ^ 2 * y + 3 * x ^ 2 + 2 * x * y - 10 * x + 3) * h0)
      ).resolve_left (neg_ne_zero.mpr h3)
    rcases mul_eq_zero.mp hm with h1 | h1
    · exact hx1 (sub_eq_zero.mp (eq_zero_of_pow_eq_zero h1))
    · exact hy ((mul_eq_zero.mp (show (-2 : k) * y = 0 by
        linear_combination -h0 + (1 - 2 * y) * h1)).resolve_left (neg_ne_zero.mpr h2))
  have hNpD : N + D ≠ 0 := fun h0 => hx1 <| sub_eq_zero.mp
    ((mul_eq_zero.mp (show (3 : k) * (x - 1) = 0 by linear_combination h0)).resolve_left h3)
  have hN2D : N - 2 * D ≠ 0 := fun h0 => hsq (-6) (neg_ne_zero.mpr h6) <| by
    linear_combination 3 * x * hFnum - (x ^ 2 * y + x ^ 2 + x * y - 5 * x + 2) * h0
  have h2ND : 2 * N - D ≠ 0 := fun h0 => by
    have hy1 : y = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (show 3 * x * (y - 1) = 0 by
      linear_combination -h0)).resolve_left (mul_ne_zero h3 hx))
    rw [hy1] at hFnum
    exact hsq (-2) (neg_ne_zero.mpr h2) (by linear_combination hFnum)
  refine ⟨hD, ?_⟩
  dsimp only
  set u : k := N / D
  have hprod : u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) ≠ 0 := by
    rw [show u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) =
      N * (N - D) * (N + D) * (N - 2 * D) * (2 * N - D) / D ^ 5 by simp only [u]; field_simp [hD]]
    exact div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hN hND) hNpD) hN2D) h2ND)
      (pow_ne_zero 5 hD)
  have hf := hprod
  simp only [mul_ne_zero_iff] at hf
  refine ⟨hprod, ?_, ?_⟩
  · unfold X_eval; rw [div_eq_iff hf.1.2]; simp only [u]; field_simp [hD]; linear_combination -3 * x * hFnum
  · unfold Y_eval; rw [div_eq_iff (mul_ne_zero hf.1.1.1.1 hf.1.1.2)]
    simp only [u]; field_simp [hD]; linear_combination 3 * hFnum

lemma clause5 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (α β : AC p) (hα : α ≠ 0) (hβ : β ≠ 0)
    (hαβ : ¬ (α = 1 ∧ β = 1)) (S : Finset (AC p))
    (hS : ∀ u ∈ S, aeval u (R0_poly (ZMod p)) ≠ 0 ∧
      F_laurent (α * X_eval u) (α * X_eval u)⁻¹ (β * Y_eval u) (β * Y_eval u)⁻¹ = 0) :
    S.card ≤ 12 := by
  classical
  let P : (AC p)[X] := 6 * R0_poly (AC p) - C α * A_X (AC p) - C α⁻¹ * A_Xi (AC p) -
    C β * A_Y (AC p) - C β⁻¹ * A_Yi (AC p) - C (α * β) * A_XY (AC p) - C (α * β)⁻¹ * A_XYi (AC p)
  have hdeg : P.natDegree ≤ 6 := by
    unfold P R0_poly A_X A_Xi A_Y A_Yi A_XY A_XYi; compute_degree!
  have hPne : P ≠ 0 := fun h0 => by
    obtain ⟨_, _, _, _, _, h108⟩ := c_ne0 (k := AC p) (p := p) hp5
    have h2 : P.eval 2 = 0 := by rw [h0, eval_zero]
    have hm1 : P.eval (-1) = 0 := by rw [h0, eval_zero]
    simp only [P, R0_poly, A_X, A_Xi, A_Y, A_Yi, A_XY, A_XYi,
      eval_sub, eval_mul, eval_add, eval_pow, eval_neg, eval_C, eval_X, eval_ofNat, eval_one] at h2 hm1
    have hαβ_eq : α = β⁻¹ := sub_eq_zero.mp ((mul_eq_zero.mp
      (show (-108 : AC p) * (α - β⁻¹) = 0 by linear_combination h2)).resolve_left (neg_ne_zero.mpr h108))
    have hα1 : α = 1 := eq_of_sub_eq_zero <| neg_eq_zero.mp <| by
      simpa using (mul_eq_zero.mp (show (-108 : AC p) * β * (1 - α) = 0 by linear_combination hm1)).resolve_left
        (mul_ne_zero (neg_ne_zero.mpr h108) hβ)
    exact hαβ ⟨hα1, inv_eq_one.mp (hα1 ▸ hαβ_eq).symm⟩
  have hev : ∀ u ∈ S, (X - C u) ^ 1 ∣ P := fun u hu => by
    rw [pow_one, dvd_iff_isRoot, IsRoot]
    obtain ⟨hR0, hFu⟩ := hS u hu
    obtain ⟨hu0, hum1, hup1, hu2, h2u1⟩ := R0_ne hR0
    let r := (R0_poly (AC p)).eval u; let x := α * X_eval u; let y := β * Y_eval u
    have hX : x ≠ 0 := mul_ne_zero hα (div_ne_zero (mul_ne_zero hu0 h2u1) hu2)
    have hY : y ≠ 0 := mul_ne_zero hβ (div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hu2 hum1)) (mul_ne_zero hu0 hup1))
    have h1 : r * x = α * (A_X (AC p)).eval u := by simp [r, x, R0_poly, A_X, X_eval]; field_simp [hu2]
    have h2 : r * x⁻¹ = α⁻¹ * (A_Xi (AC p)).eval u := by
      rw [mul_inv_eq_iff_eq_mul₀ hX]; simp [r, x, R0_poly, A_Xi, X_eval]; field_simp [hα, hu2]
    have h3 : r * y = β * (A_Y (AC p)).eval u := by simp [r, y, R0_poly, A_Y, Y_eval]; field_simp [hu0, hup1]
    have h4 : r * y⁻¹ = β⁻¹ * (A_Yi (AC p)).eval u := by
      rw [mul_inv_eq_iff_eq_mul₀ hY]; simp [r, y, R0_poly, A_Yi, Y_eval]; field_simp [hβ, hu0, hup1]
    have h5 : r * (x * y) = (α * β) * (A_XY (AC p)).eval u := by
      simp [r, x, y, R0_poly, A_XY, X_eval, Y_eval]; field_simp [hu0, hup1, hu2]
    have h6 : r * (x⁻¹ * y⁻¹) = (α * β)⁻¹ * (A_XYi (AC p)).eval u := by
      rw [← mul_inv, mul_inv_eq_iff_eq_mul₀ (mul_ne_zero hX hY)]
      simp [r, x, y, R0_poly, A_XYi, X_eval, Y_eval]; field_simp [hα, hβ, hu0, hup1, hu2]
    have h0 : r * F_laurent x x⁻¹ y y⁻¹ = 0 := by rw [hFu, mul_zero]
    rw [← h0]; simp only [P, F_laurent, eval_sub, eval_mul, eval_C, eval_ofNat]
    linear_combination h1 + h2 + h3 + h4 + h5 + h6
  have := card_mul_le_deg hPne hev; omega

noncomputable def UX (R : Type*) [CommRing R] : R[X] := 2 * X ^ 4 - 8 * X ^ 3 + 8 * X - 2
noncomputable def UY (R : Type*) [CommRing R] : R[X] := 8 * X ^ 3 - 12 * X ^ 2 + 2
noncomputable def UD (R : Type*) [CommRing R] (A B N : ℕ) : R[X] :=
  ((B * N : ℕ) : R[X]) * ((2 * X - 1) * (X - 1) * (X - 2) * (2 * X + 1)) +
    ((A * N : ℕ) : R[X]) * (X * (X - 1) * (X + 1) * (2 * X - 1))

noncomputable def sBasis (R : Type*) [CommRing R] (A B N a b : ℕ) : R[X] :=
  (Y_den R) ^ ((B - b) * N) * (Y_num R) ^ (b * N) * (X_num R) ^ (a * N) * (X_den R) ^ ((A - a) * N)

lemma R0_sBasis_d (R : Type*) [CommRing R] {A B N a b : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    R0_poly R * (sBasis R A B N a b).derivative = sBasis R A B N a b *
      (UD R A B N + ((a * N : ℕ) : R[X]) * UX R + ((b * N : ℕ) : R[X]) * UY R) := by
  set L1 : R[X] := (2 * X - 1) * (X - 1) * (X - 2) * (2 * X + 1)
  set L2 : R[X] := X * (X + 1) * (2 * X - 1) * (2 * X - 3)
  set L3 : R[X] := (X - 1) * (X + 1) * (X - 2) * (4 * X - 1)
  set L4 : R[X] := X * (X - 1) * (X + 1) * (2 * X - 1)
  have hYd : R0_poly R * (Y_den R).derivative = Y_den R * L1 := by simp [R0_poly, Y_den, L1]; ring
  have hYn : R0_poly R * (Y_num R).derivative = Y_num R * L2 := by simp [R0_poly, Y_num, L2]; ring
  have hXn : R0_poly R * (X_num R).derivative = X_num R * L3 := by simp [R0_poly, X_num, L3]; ring
  have hXd : R0_poly R * (X_den R).derivative = X_den R * L4 := by simp [R0_poly, X_den, L4]; ring
  have m := mul_d (mul_d (mul_d (pow_d hYd ((B - b) * N)) (pow_d hYn (b * N)))
    (pow_d hXn (a * N))) (pow_d hXd ((A - a) * N))
  have hUX : UX R = L3 - L4 := by unfold UX; simp only [L3, L4]; ring
  have hUY : UY R = L2 - L1 := by unfold UY; simp only [L2, L1]; ring
  have hUD : UD R A B N = ((B * N : ℕ) : R[X]) * L1 + ((A * N : ℕ) : R[X]) * L4 := rfl
  have hsum : (((B - b) * N : ℕ) : R[X]) * L1 + ((b * N : ℕ) : R[X]) * L2 +
      ((a * N : ℕ) : R[X]) * L3 + (((A - a) * N : ℕ) : R[X]) * L4 =
      UD R A B N + ((a * N : ℕ) : R[X]) * UX R + ((b * N : ℕ) : R[X]) * UY R := by
    rw [Nat.sub_mul, Nat.sub_mul, Nat.cast_sub (Nat.mul_le_mul_right N hb),
      Nat.cast_sub (Nat.mul_le_mul_right N ha), hUX, hUY, hUD]; ring
  unfold sBasis; rw [m, hsum]

noncomputable def sH (R : Type*) [CommRing R] (N a b c : ℕ) : ℕ → R[X]
  | 0 => X ^ c
  | m + 1 => (((a * N : ℕ) : R[X]) * UX R + ((b * N : ℕ) : R[X]) * UY R) * sH R N a b c m +
      R0_poly R * (sH R N a b c m).derivative

lemma deg_sH (R : Type*) [CommRing R] (N a b c : ℕ) : ∀ m, (sH R N a b c m).natDegree ≤ c + 4 * m
  | 0 => by simpa [sH] using natDegree_X_pow_le c
  | m + 1 => by
    have ih := deg_sH R N a b c m
    have hc : (((a * N : ℕ) : R[X]) * UX R + ((b * N : ℕ) : R[X]) * UY R).natDegree ≤ 4 := by
      unfold UX UY; compute_degree!
    exact dAdd ((dMul hc ih).trans (by omega)) ((deg_mul_d (deg_R0 R) ih (by omega)).trans (by omega))

lemma deg_sBasis (R : Type*) [CommRing R] {A B N a b : ℕ} (ha : a ≤ A) (hb : b ≤ B) :
    (sBasis R A B N a b).natDegree ≤ (A + a + 2 * B) * N := by
  unfold sBasis Y_den Y_num X_num X_den
  compute_degree; nlinarith [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]

lemma dvd_pow_Xp1_of_mul {p : ℕ} [Fact p.Prime] {q r : ZP p} (hq : q.eval (-1) ≠ 0) (m : ℕ)
    (h : (X + 1 : ZP p) ^ m ∣ q * r) : (X + 1 : ZP p) ^ m ∣ r := by
  have h1 : (X + 1 : ZP p) = X - C (-1) := by simp
  have hc : IsCoprime (X - C (-1 : ZMod p)) q :=
    (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr (mt dvd_iff_isRoot.mp hq)
  rw [h1] at h ⊢; exact hc.pow_left.dvd_of_dvd_mul_left h

lemma elim_term {R : Type*} [CommRing R] (g g1 : R[X]) {E k : ℕ} (hk : k ≤ E) :
    let T := g * (X_num R) ^ k * (X_den R) ^ (E - k)
    X_num R * (T.derivative * g1 * X_den R - T * (g1.derivative * X_den R + (E : R[X]) * g1)) =
      (X_num R * X_den R * (g.derivative * g1 - g * g1.derivative) +
        C (2 * (k : R)) * (X ^ 2 - 4 * X + 1) * g * g1) * (X_num R) ^ k * (X_den R) ^ (E - k) := by
  intro T
  set Q0 : R[X] := X_num R * X_den R
  have h1 : Q0 * (X_num R).derivative = X_num R * ((4 * X - 1) * X_den R) := by
    simp [Q0, X_num, X_den]; ring
  have h2 : Q0 * (X_den R).derivative = X_den R * X_num R := by simp [Q0, X_num, X_den]; ring
  have hp := mul_d (pow_d h1 k) (pow_d h2 (E - k))
  have hTd : Q0 * T.derivative = (X_num R) ^ k * (X_den R) ^ (E - k) *
      (Q0 * g.derivative + g * ((k : R[X]) * ((4 * X - 1) * X_den R) +
        ((E - k : ℕ) : R[X]) * X_num R)) := by
    rw [show T = g * ((X_num R) ^ k * (X_den R) ^ (E - k)) by simp only [T]; ring, derivative_mul]
    linear_combination g * hp
  rw [mul_sub, show X_num R * (T.derivative * g1 * X_den R) = Q0 * T.derivative * g1 by simp only [Q0]; ring,
    hTd, Nat.cast_sub hk, map_mul, map_ofNat, C_eq_natCast]
  simp only [T, Q0, X_num, X_den]; ring

lemma not_dvd_X_rat {p N L : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hL2 : 2 ≤ L) :
    ∀ r D m E (S : Finset ℕ) (g : ℕ → ZP p),
      S.card = r + 1 → (∀ a ∈ S, a < L) → (∀ a ∈ S, a * N ≤ E) →
      (∀ a ∈ S, g a ≠ 0 ∧ (g a).natDegree ≤ D) → 2 ^ r * (D + 2) + r < m →
      (∀ a ∈ Ico 1 L, ∀ c : ℤ, |c| ≤ (2 ^ r * (D + 2) : ℕ) → ¬ ((p : ℤ) ∣ (a : ℤ) * N + c)) →
      ¬ ((X + 1 : ZP p) ^ m ∣ ∑ a ∈ S, g a * (X_num (ZMod p)) ^ (a * N) * (X_den (ZMod p)) ^ (E - a * N)) := by
  obtain ⟨h2, h3, _, _, _, _⟩ := c_ne0 (k := ZMod p) (p := p) hp5
  have hXn_ev : (X_num (ZMod p)).eval (-1) ≠ 0 := by
    simp [X_num]; convert h3 using 1; ring
  have hXd_ev : (X_den (ZMod p)).eval (-1) ≠ 0 := by
    simp [X_den]; convert neg_ne_zero.mpr h3 using 1; ring
  intro r; induction r with
  | zero =>
    intro D m E S g hc _ _ hg hm _ hdvd
    obtain ⟨a1, rfl⟩ := card_eq_one.mp hc
    simp only [sum_singleton] at hdvd
    obtain ⟨hne, hdeg⟩ := hg a1 (mem_singleton_self a1)
    have hq_ev : ((X_num (ZMod p)) ^ (a1 * N) * (X_den (ZMod p)) ^ (E - a1 * N)).eval (-1) ≠ 0 := by
      simp [eval_mul, eval_pow, hXn_ev, hXd_ev]
    have hdg := dvd_pow_Xp1_of_mul (r := g a1) hq_ev m (by convert hdvd using 1; ring)
    have hle := natDegree_le_of_dvd hdg hne
    have hpow : ((X + 1 : ZP p) ^ m).natDegree = m := by
      rw [show (X + 1 : ZP p) = X + C 1 by simp, (monic_X_add_C (1 : ZMod p)).natDegree_pow,
        natDegree_X_add_C, mul_one]
    omega
  | succ r ih =>
    intro D m E S g hc hSL hSE hg hm hndvd hdvd
    have hSne : S.Nonempty := card_pos.mp (by omega)
    let a1 := S.min' hSne; have ha1 : a1 ∈ S := min'_mem S hSne
    let S' := S.erase a1
    have ha1_lt : ∀ a ∈ S', a1 < a := fun a ha =>
      lt_of_le_of_ne (min'_le S a (mem_of_mem_erase ha)) (mem_erase.mp ha).1.symm
    let E' := E - a1 * N
    let R : ZP p := g a1 * (X_den (ZMod p)) ^ E' +
      ∑ a ∈ S', g a * (X_num (ZMod p)) ^ ((a - a1) * N) * (X_den (ZMod p)) ^ (E' - (a - a1) * N)
    have hsum : ∑ a ∈ S, g a * (X_num (ZMod p)) ^ (a * N) * (X_den (ZMod p)) ^ (E - a * N) =
        (X_num (ZMod p)) ^ (a1 * N) * R := by
      rw [← add_sum_erase _ _ ha1]; simp only [R, mul_add, mul_sum]; congr 1; · ring
      refine sum_congr rfl fun a ha => ?_
      have hp : a1 * N + (a - a1) * N = a * N := by rw [← Nat.add_mul, Nat.add_sub_of_le (ha1_lt a ha).le]
      rw [show E' - (a - a1) * N = E - a * N by simp only [E']; rw [Nat.sub_sub, hp], ← hp, pow_add]; ring
    have hd_R : (X + 1 : ZP p) ^ m ∣ R :=
      dvd_pow_Xp1_of_mul (by simp [eval_pow, hXn_ev]) m (hsum ▸ hdvd)
    let op : ZP p → ZP p := fun f =>
      X_num (ZMod p) * (f.derivative * g a1 * X_den (ZMod p) -
        f * ((g a1).derivative * X_den (ZMod p) + (E' : ZP p) * g a1))
    have hd_opR : (X + 1 : ZP p) ^ (m - 1) ∣ op R :=
      dvd_mul_of_dvd_right (dvd_sub
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_deriv_pow (by omega) hd_R) _) _)
        (dvd_mul_of_dvd_left ((pow_dvd_pow _ (Nat.sub_le m 1)).trans hd_R) _)) _
    let gt : ℕ → ZP p := fun a => X_num (ZMod p) * X_den (ZMod p) *
        ((g a).derivative * g a1 - g a * (g a1).derivative) +
      C (2 * (((a - a1) * N : ℕ) : ZMod p)) * (X ^ 2 - 4 * X + 1) * g a * g a1
    have hop_eq : op R = ∑ a ∈ S', gt a * (X_num (ZMod p)) ^ ((a - a1) * N) *
        (X_den (ZMod p)) ^ (E' - (a - a1) * N) := by
      have h0 : op (g a1 * (X_den (ZMod p)) ^ E') = 0 := by
        have := elim_term (g a1) (g a1) (E := E') (k := 0) (Nat.zero_le _)
        simp only [pow_zero, mul_one, Nat.sub_zero, Nat.cast_zero, mul_zero, map_zero, zero_mul, add_zero] at this
        simp only [op]; rw [this]; ring
      have hop_add : ∀ f1 f2, op (f1 + f2) = op f1 + op f2 := fun f1 f2 => by
        simp only [op, derivative_add]; ring
      have hop_sum : ∀ (T : Finset ℕ) (F : ℕ → ZP p), op (∑ a ∈ T, F a) = ∑ a ∈ T, op (F a) := fun T F => by
        simp only [op, derivative_sum, sum_mul, ← sum_sub_distrib, mul_sum]
      simp only [R]; rw [hop_add, h0, zero_add, hop_sum]
      refine sum_congr rfl fun a ha => elim_term (g a) (g a1) ?_
      have := hSE a (mem_of_mem_erase ha)
      have : a1 * N + (a - a1) * N = a * N := by rw [← Nat.add_mul, Nat.add_sub_of_le (ha1_lt a ha).le]
      omega
    let S'' := S'.image (· - a1); let gnew : ℕ → ZP p := fun d => gt (d + a1)
    have hinj : Set.InjOn (· - a1) (S' : Set ℕ) := fun a ha b hb hab => by
      dsimp only at hab; have := ha1_lt a ha; have := ha1_lt b hb; omega
    have hop'' : op R = ∑ d ∈ S'', gnew d * (X_num (ZMod p)) ^ (d * N) * (X_den (ZMod p)) ^ (E' - d * N) := by
      rw [hop_eq, sum_image hinj]
      exact sum_congr rfl fun a ha => by simp [gnew, Nat.sub_add_cancel (ha1_lt a ha).le]
    refine ih (2 * D + 2) (m - 1) E' S'' gnew
      (by rw [card_image_of_injOn hinj, card_erase_of_mem ha1, hc]; omega)
      (fun d hd => by obtain ⟨a, ha, rfl⟩ := mem_image.mp hd; have := hSL a (mem_of_mem_erase ha); omega)
      (fun d hd => by
        obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
        have := hSE a (mem_of_mem_erase ha)
        have : a1 * N + (a - a1) * N = a * N := by rw [← Nat.add_mul, Nat.add_sub_of_le (ha1_lt a ha).le]
        omega)
      ?_ (by have : 2 ^ r * (2 * D + 2 + 2) = 2 ^ (r + 1) * (D + 2) := by { ring }; omega)
      (fun a ha c hc => hndvd a ha c (by simpa [show 2 ^ r * (2 * D + 2 + 2) = 2 ^ (r + 1) * (D + 2) by ring] using hc))
      (hop'' ▸ hd_opR)
    intro d hd; obtain ⟨a, ha, rfl⟩ := mem_image.mp hd
    have hlt := ha1_lt a ha; have ha_m := mem_of_mem_erase ha
    simp only [gnew, Nat.sub_add_cancel hlt.le]
    obtain ⟨hg1_ne, hg1_d⟩ := hg a1 ha1; obtain ⟨hga_ne, hga_d⟩ := hg a ha_m
    set d1 := (g a1).natDegree; set d2 := (g a).natDegree
    have hgt : gt a = (2 * X ^ 2 - 5 * X + 2) * (X * ((g a).derivative * g a1) - X * ((g a1).derivative * g a)) +
        (C (2 * (((a - a1) * N : ℕ) : ZMod p)) * (X ^ 2 - 4 * X + 1)) * (g a * g a1) := by
      simp only [gt, X_num, X_den]; ring
    have hQ2 : (2 * X ^ 2 - 5 * X + 2 : ZP p).natDegree ≤ 2 := by compute_degree!
    have hR2 : (C (2 * (((a - a1) * N : ℕ) : ZMod p)) * (X ^ 2 - 4 * X + 1)).natDegree ≤ 2 := by
      compute_degree!
    have hW : (X * ((g a).derivative * g a1) - X * ((g a1).derivative * g a)).natDegree ≤ d2 + d1 :=
      (natDegree_sub_le _ _).trans (max_le (deg_X_d_mul _ _) (by have := deg_X_d_mul (g a1) (g a); omega))
    have hpr : (g a * g a1).natDegree ≤ d2 + d1 := natDegree_mul_le
    refine ⟨fun hgt0 => ?_, ?_⟩
    · have hc0 : (gt a).coeff (2 + (d2 + d1)) = 0 := by rw [hgt0, coeff_zero]
      have hsw := coeff_X_d_mul_top (g a1) (g a); rw [add_comm] at hsw
      rw [hgt, coeff_add, coeff_mul_top hQ2 hW, coeff_mul_top hR2 hpr, coeff_sub,
        coeff_X_d_mul_top (g a) (g a1), hsw, coeff_mul_top le_rfl le_rfl] at hc0
      have hQ2c : (2 * X ^ 2 - 5 * X + 2 : ZP p).coeff 2 = 2 := by simp [coeff_X_pow, coeff_X]
      have hR2c : (C (2 * (((a - a1) * N : ℕ) : ZMod p)) * (X ^ 2 - 4 * X + 1)).coeff 2 =
          2 * (((a - a1) * N : ℕ) : ZMod p) := by rw [coeff_C_mul]; simp [coeff_X_pow, coeff_X, coeff_one]
      rw [hQ2c, hR2c] at hc0
      have hfac : 2 * (((((a - a1 : ℕ) : ℤ) * N + ((d2 : ℤ) - d1) : ℤ) : ZMod p)) *
          ((g a).leadingCoeff * (g a1).leadingCoeff) = 0 := by
        rw [Nat.cast_mul] at hc0; push_cast; simp only [leadingCoeff] at hc0 ⊢; linear_combination hc0
      have hz : (((((a - a1 : ℕ) : ℤ) * N + ((d2 : ℤ) - d1) : ℤ) : ZMod p)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right
          (mul_ne_zero (leadingCoeff_ne_zero.mpr hga_ne) (leadingCoeff_ne_zero.mpr hg1_ne)))).resolve_left h2
      have h1 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_pow _ _ (by omega)
      have hD_le : (D : ℤ) ≤ (2 ^ (r + 1) * (D + 2) : ℕ) := by exact_mod_cast (by nlinarith : D ≤ 2 ^ (r + 1) * (D + 2))
      exact hndvd (a - a1) (mem_Ico.mpr ⟨by omega, by have := hSL a ha_m; omega⟩) ((d2 : ℤ) - d1)
        (abs_le.mpr ⟨by omega, by omega⟩) ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    · rw [hgt]
      exact dAdd ((dMul hQ2 hW).trans (by omega)) ((dMul hR2 hpr).trans (by omega))

lemma clause2 (L : ℕ) (hL2 : 2 ≤ L) (p N : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (hLp : L ^ 2 < p)
    (hN_big : 2 ^ (L - 1) * (2 * L ^ 2 + 2) + L < N)
    (hndvd : ∀ a ∈ Ico 1 L, ∀ c : ℤ, |c| ≤ (2 ^ (L - 1) * (2 * L ^ 2 + 2) : ℕ) →
      ¬ ((p : ℤ) ∣ (a : ℤ) * N + c))
    (S : Finset (AC p))
    (hS : ∀ u ∈ S, aeval u (R0_poly (ZMod p)) ≠ 0 ∧ X_eval u ^ N = 1 ∧ Y_eval u ^ N = 1) :
    S.card ≤ 16 * N / L + 16 := by
  classical
  let A := L; let B := L; let M := L ^ 2 / 2; let dC := 4 * M
  have hL2_4 : 4 ≤ L ^ 2 := by nlinarith
  have hM2 : 2 ≤ M := by omega
  have h2M : 2 * M ≤ L ^ 2 := by omega
  have hL2_4M : L ^ 2 ≤ 4 * M := by omega
  let Dom := Fin A × Fin B × Fin dC; let Cod := Σ m : Fin M, Fin (dC + 4 * m.val + 1)
  let T : (Dom → ZMod p) →ₗ[ZMod p] (Cod → ZMod p) :=
    { toFun := fun lam ⟨m, j⟩ => (∑ i : Dom, C (lam i) * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m.val).coeff j.val
      map_add' := fun x y => by ext ⟨m, j⟩; simp [add_mul, sum_add_distrib]
      map_smul' := fun r x => by ext ⟨m, j⟩; simp [smul_eq_mul, mul_assoc, ← mul_sum] }
  have hsum_le : ∀ k, ∑ m ∈ range k, (dC + 4 * m + 1) ≤ k * dC + 2 * k * k := fun k => by
    induction k with | zero => simp | succ k ih => rw [sum_range_succ]; nlinarith
  have hcard : Fintype.card Cod < Fintype.card Dom := by
    simp only [Dom, Cod, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun m => dC + 4 * m + 1) M]
    have := hsum_le M; have : M * dC + 2 * M * M = 6 * M * M := by simp only [dC]; ring
    have : A * (B * dC) = 4 * L ^ 2 * M := by simp only [A, B, dC]; ring
    nlinarith
  obtain ⟨lam, hlam_ne, hTlam⟩ := exists_ker T hcard
  have hH0 : ∀ m : Fin M, ∑ i : Dom, C (lam i) * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m.val = 0 := by
    intro m; ext j; rw [coeff_zero]
    by_cases hj : j < dC + 4 * m.val + 1
    · simpa [T] using congr_fun hTlam ⟨m, ⟨j, hj⟩⟩
    · have hle : (∑ i : Dom, C (lam i) * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m.val).natDegree ≤ dC + 4 * m.val :=
        natDegree_sum_le_of_forall_le _ _ fun i _ =>
          (natDegree_C_mul_le _ _).trans <| by have := deg_sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m.val; have := i.2.2.isLt; omega
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  let Pseq : ℕ → ZP p := fun m =>
    ∑ i : Dom, C (lam i) * (sBasis (ZMod p) A B N i.1.val i.2.1.val * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m)
  let P0 := Pseq 0
  have hiter : ∀ m, Pseq m = (tDeriv (R0_poly (ZMod p)) (UD (ZMod p) A B N))^[m] P0 := fun m => by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [Function.iterate_succ_apply', ← ih]; simp only [Pseq, tDeriv, derivative_sum, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [derivative_C_mul, derivative_mul]
      have hbd := R0_sBasis_d (ZMod p) (A := A) (B := B) (N := N) i.1.isLt.le i.2.1.isLt.le
      simp only [sH]; linear_combination -C (lam i) * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val m * hbd
  let f := algebraMap (ZMod p) (AC p)
  have hP0_dvd : ∀ u ∈ S, (X - C u) ^ M ∣ P0.map f := fun u hu => by
    obtain ⟨hR0, hXN, hYN⟩ := hS u hu; obtain ⟨hu0, hum1, hup1, hu2, h2u1⟩ := R0_ne hR0
    have hR0' : ((R0_poly (ZMod p)).map f).eval u ≠ 0 := by rwa [eval_map, ← aeval_def]
    apply dvd_pow_tDeriv (U := (UD (ZMod p) A B N).map f) hR0'
      (fun j hj => nc_ne0 (p := p) (by omega) (by omega)) M le_rfl
    intro j hj; rw [map_tDeriv_iter, ← hiter j, eval_map, ← aeval_def]
    let Dv : AC p := (u * (u + 1)) ^ (B * N) * (u - 2) ^ (A * N)
    have hbe : ∀ (a : Fin A) (b : Fin B), aeval u (sBasis (ZMod p) A B N a.val b.val) = Dv := fun a b => by
      have hXp : (u * (2 * u - 1)) ^ (a.val * N) = (u - 2) ^ (a.val * N) := by
        have h1 : (X_eval u) ^ (a.val * N) = 1 := by rw [mul_comm, pow_mul, hXN, one_pow]
        unfold X_eval at h1; rw [div_pow] at h1; exact (div_eq_one_iff_eq (pow_ne_zero _ hu2)).mp h1
      have hYp : (-(u - 2) * (u - 1)) ^ (b.val * N) = (u * (u + 1)) ^ (b.val * N) := by
        have h1 : (Y_eval u) ^ (b.val * N) = 1 := by rw [mul_comm, pow_mul, hYN, one_pow]
        unfold Y_eval at h1; rw [div_pow, show -((u - 2) * (u - 1)) = -(u - 2) * (u - 1) by ring] at h1
        exact (div_eq_one_iff_eq (pow_ne_zero _ (mul_ne_zero hu0 hup1))).mp h1
      simp only [sBasis, Y_den, Y_num, X_num, X_den, map_mul, map_pow, map_sub, map_add, map_neg, map_one, map_ofNat, aeval_X]
      rw [hXp, hYp, show (u * (u + 1)) ^ ((B - b.val) * N) * (u * (u + 1)) ^ (b.val * N) *
          (u - 2) ^ (a.val * N) * (u - 2) ^ ((A - a.val) * N) =
          ((u * (u + 1)) ^ ((B - b.val) * N) * (u * (u + 1)) ^ (b.val * N)) *
          ((u - 2) ^ (a.val * N) * (u - 2) ^ ((A - a.val) * N)) by ring, ← pow_add, ← pow_add,
        ← Nat.add_mul, ← Nat.add_mul, Nat.sub_add_cancel b.isLt.le, Nat.add_sub_of_le a.isLt.le]
    have hpe : aeval u (Pseq j) = Dv * aeval u (∑ i : Dom, C (lam i) * sH (ZMod p) N i.1.val i.2.1.val i.2.2.val j) := by
      simp only [Pseq, map_sum, map_mul, mul_sum]; exact sum_congr rfl fun i _ => by rw [hbe i.1 i.2.1]; ring
    rw [hpe, hH0 ⟨j, hj⟩, map_zero, mul_zero]
  have hP0_ne : P0 ≠ 0 := fun hP0_z => by
    let Xn := X_num (ZMod p); let Xd := X_den (ZMod p); let Yn := Y_num (ZMod p); let Yd := Y_den (ZMod p)
    let fa : Fin A → Fin B → ZP p := fun a b => ∑ c : Fin dC, C (lam (a, b, c)) * X ^ c.val
    have hfa_d : ∀ a b, (fa a b).natDegree ≤ dC := fun a b => natDegree_sum_le_of_forall_le _ _ fun c _ =>
      (natDegree_C_mul_le _ _).trans ((natDegree_X_pow_le c.val).trans c.isLt.le)
    have hfa_ex : ∃ b : Fin B, ∃ a : Fin A, fa a b ≠ 0 := by
      have ⟨⟨a, b, c⟩, hne⟩ : ∃ i, lam i ≠ 0 := by_contra fun h => hlam_ne (funext <| by push Not at h; exact h)
      refine ⟨b, a, fun h0 => hne ?_⟩
      simpa [fa, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj] using congr_arg (fun q : ZP p => q.coeff c.val) h0
    let Sb := univ.filter fun b : Fin B => ∃ a, fa a b ≠ 0
    have hSb : Sb.Nonempty := by obtain ⟨b, h⟩ := hfa_ex; exact ⟨b, mem_filter.mpr ⟨mem_univ _, h⟩⟩
    let bmax := Sb.max' hSb
    have hbmax : ∃ a, fa a bmax ≠ 0 := (mem_filter.mp (max'_mem Sb hSb)).2
    have hb_gt : ∀ b : Fin B, bmax < b → ∀ a, fa a b = 0 := fun b hb a =>
      by_contra fun h => not_lt_of_ge (le_max' Sb b (mem_filter.mpr ⟨mem_univ _, a, h⟩)) hb
    let Rb : Fin B → ZP p := fun b => ∑ a : Fin A, fa a b * Xn ^ (a.val * N) * Xd ^ ((A - a.val) * N)
    let Wb : Fin B → ZP p := fun b => Yd ^ ((B - b.val) * N) * Yn ^ (b.val * N)
    have hP0_g : P0 = ∑ b : Fin B, Wb b * Rb b := by
      have h1 : P0 = ∑ a : Fin A, ∑ b : Fin B, ∑ c : Fin dC,
          C (lam (a, b, c)) * (sBasis (ZMod p) A B N a.val b.val * X ^ c.val) := by
        simp only [P0, Pseq, sH, Dom, Fintype.sum_prod_type]
      rw [h1, sum_comm]; refine sum_congr rfl fun b _ => ?_
      simp only [Rb, Wb, mul_sum, fa, sum_mul, sBasis, Xn, Xd, Yn, Yd]
      exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring
    have hd_oth : ∀ b : Fin B, b ≠ bmax → (X + 1 : ZP p) ^ ((B - bmax.val) * N + N) ∣ Wb b * Rb b := fun b hne => by
      by_cases hgt : bmax < b
      · rw [show Rb b = 0 from sum_eq_zero fun a _ => by rw [hb_gt b hgt a, zero_mul, zero_mul], mul_zero]; exact dvd_zero _
      · have hexp : (B - bmax.val) * N + N ≤ (B - b.val) * N := by
          have : b.val < bmax.val := lt_of_le_of_ne (not_lt.mp hgt) (fun h => hne (Fin.ext h))
          have : B - bmax.val + 1 ≤ B - b.val := by have := bmax.isLt; omega
          calc _ = (B - bmax.val + 1) * N := by ring
            _ ≤ _ := Nat.mul_le_mul_right N this
        simp only [Wb, Yd, Y_den, mul_pow]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hexp) _) _) _
    have hd_bm : (X + 1 : ZP p) ^ ((B - bmax.val) * N + N) ∣ Wb bmax * Rb bmax := by
      have hsum0 : ∑ b : Fin B, Wb b * Rb b = 0 := hP0_g.symm.trans hP0_z
      rw [← add_sum_erase _ _ (mem_univ bmax)] at hsum0; rw [eq_neg_of_add_eq_zero_left hsum0]
      exact dvd_neg.mpr (dvd_sum fun b hb => hd_oth b (mem_erase.mp hb).1)
    have hd_N : (X + 1 : ZP p) ^ N ∣ (X ^ ((B - bmax.val) * N) * Yn ^ (bmax.val * N)) * Rb bmax := by
      obtain ⟨w, hw⟩ := hd_bm; refine ⟨w, ?_⟩
      have hne : (X + 1 : ZP p) ^ ((B - bmax.val) * N) ≠ 0 := by
        rw [show (X + 1 : ZP p) = X - C (-1) by simp]; exact pow_ne_zero _ (X_sub_C_ne_zero _)
      exact mul_left_cancel₀ hne <| by
        rw [show (X + 1 : ZP p) ^ ((B - bmax.val) * N) * (X ^ ((B - bmax.val) * N) *
          Yn ^ (bmax.val * N) * Rb bmax) = Wb bmax * Rb bmax by simp [Wb, Yd, Y_den, mul_pow]; ring,
          hw, pow_add]; ring
    have hd_Rb : (X + 1 : ZP p) ^ N ∣ Rb bmax := dvd_pow_Xp1_of_mul (by
      have hY : Yn.eval (-1) ≠ 0 := by
        simp only [Yn, Y_num, eval_mul, eval_neg, eval_sub, eval_X, eval_ofNat, eval_one]
        rw [show -((-1 : ZMod p) - 2) * (-1 - 1) = -6 by ring]
        exact neg_ne_zero.mpr (c_ne0 (k := ZMod p) (p := p) hp5).2.2.2.1
      simp [eval_mul, eval_pow, hY]) N hd_N
    let Sa_f := univ.filter fun a : Fin A => fa a bmax ≠ 0; let Sa := Sa_f.image Fin.val
    let ga : ℕ → ZP p := fun a => if h : a < A then fa ⟨a, h⟩ bmax else 0
    have hRb_eq : Rb bmax = ∑ a ∈ Sa, ga a * Xn ^ (a * N) * Xd ^ (A * N - a * N) := by
      have hf : Rb bmax = ∑ a ∈ Sa_f, fa a bmax * Xn ^ (a.val * N) * Xd ^ ((A - a.val) * N) := by
        simp only [Rb]; rw [← sum_filter_add_sum_filter_not univ (fun a : Fin A => fa a bmax ≠ 0)]
        have h0 : ∑ a ∈ univ.filter (fun a : Fin A => ¬ fa a bmax ≠ 0),
            fa a bmax * Xn ^ (a.val * N) * Xd ^ ((A - a.val) * N) = 0 :=
          sum_eq_zero fun a ha => by rw [not_not.mp (mem_filter.mp ha).2, zero_mul, zero_mul]
        rw [h0, add_zero]
      rw [hf, sum_image (fun a _ b _ h => Fin.ext h)]
      exact sum_congr rfl fun a _ => by simp [ga, a.isLt, Nat.sub_mul]
    have hSa_pos : 0 < Sa.card := by
      obtain ⟨a0, ha0⟩ := hbmax
      exact card_pos.mpr ⟨a0.val, mem_image.mpr ⟨a0, mem_filter.mpr ⟨mem_univ _, ha0⟩, rfl⟩⟩
    have hSa_le : Sa.card ≤ L := card_image_le.trans ((card_le_card (filter_subset _ _)).trans (by simp [A]))
    set r := Sa.card - 1
    have hpow_le : 2 ^ r * (dC + 2) ≤ 2 ^ (L - 1) * (2 * L ^ 2 + 2) :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega)) (by omega)
    exact not_dvd_X_rat hp5 hL2 r dC N (A * N) Sa ga (by omega)
      (fun a ha => by obtain ⟨af, _, rfl⟩ := mem_image.mp ha; exact af.isLt)
      (fun a ha => by obtain ⟨af, _, rfl⟩ := mem_image.mp ha; exact Nat.mul_le_mul_right N af.isLt.le)
      (fun a ha => by
        obtain ⟨af, haf, rfl⟩ := mem_image.mp ha
        simp only [ga, af.isLt, dite_true, Fin.eta]; exact ⟨(mem_filter.mp haf).2, hfa_d af bmax⟩)
      (by omega) (fun a ha c hc => hndvd a ha c (hc.trans (by exact_mod_cast hpow_le))) (hRb_eq ▸ hd_Rb)
  have hdeg_P0 : P0.natDegree ≤ 4 * L * N + 4 * M := natDegree_sum_le_of_forall_le _ _ fun i _ =>
    (natDegree_C_mul_le _ _).trans <|
      (dMul (deg_sBasis (ZMod p) (N := N) i.1.isLt.le i.2.1.isLt.le)
        ((natDegree_X_pow_le i.2.2.val).trans i.2.2.isLt.le)).trans <| by
        have : (A + i.1.val + 2 * B) * N ≤ 4 * L * N := Nat.mul_le_mul_right N (by have := i.1.isLt; omega)
        omega
  have hmul : M * S.card ≤ 4 * L * N + 4 * M :=
    (card_mul_le_deg (map_ne0 hP0_ne) hP0_dvd).trans (natDegree_map_le.trans hdeg_P0)
  have hLS : L * S.card ≤ 16 * N + 4 * L :=
    Nat.le_of_mul_le_mul_left (by nlinarith : M * (L * S.card) ≤ M * (16 * N + 4 * L)) (by omega)
  have hdiv : S.card ≤ (16 * N + 4 * L) / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  rw [Nat.add_mul_div_right _ _ (by omega)] at hdiv; omega

noncomputable def LR0 (R : Type*) [CommRing R] : R[X] := 10 * X ^ 4 - 20 * X ^ 3 + 10 * X - 2
noncomputable def LAX (R : Type*) [CommRing R] : R[X] := 12 * X ^ 4 - 28 * X ^ 3 + 18 * X - 4
noncomputable def LAXi (R : Type*) [CommRing R] : R[X] := 8 * X ^ 4 - 12 * X ^ 3 + 2 * X
noncomputable def LAY (R : Type*) [CommRing R] : R[X] := 10 * X ^ 4 - 12 * X ^ 3 - 12 * X ^ 2 + 10 * X
noncomputable def LAYi (R : Type*) [CommRing R] : R[X] := 10 * X ^ 4 - 28 * X ^ 3 + 12 * X ^ 2 + 10 * X - 4
noncomputable def LAXY (R : Type*) [CommRing R] : R[X] := 12 * X ^ 4 - 20 * X ^ 3 - 12 * X ^ 2 + 18 * X - 2
noncomputable def LAXYi (R : Type*) [CommRing R] : R[X] := 8 * X ^ 4 - 20 * X ^ 3 + 12 * X ^ 2 + 2 * X - 2

lemma R0_d_all (R : Type*) [CommRing R] :
    R0_poly R * (R0_poly R).derivative = R0_poly R * LR0 R ∧
    R0_poly R * (A_X R).derivative = A_X R * LAX R ∧
    R0_poly R * (A_Xi R).derivative = A_Xi R * LAXi R ∧
    R0_poly R * (A_Y R).derivative = A_Y R * LAY R ∧
    R0_poly R * (A_Yi R).derivative = A_Yi R * LAYi R ∧
    R0_poly R * (A_XY R).derivative = A_XY R * LAXY R ∧
    R0_poly R * (A_XYi R).derivative = A_XYi R * LAXYi R := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [R0_poly, A_X, A_Xi, A_Y, A_Yi, A_XY, A_XYi, LR0, LAX, LAXi, LAY, LAYi, LAXY, LAXYi,
      derivative_mul, derivative_pow, derivative_neg, derivative_sub, derivative_add,
      derivative_X, derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]; ring)

lemma R0_Qp_poly_d {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    R0_poly ℤ * (Qp_poly p).derivative =
      6 * (R0_poly ℤ) ^ p * LR0 ℤ - (A_X ℤ) ^ p * LAX ℤ - (A_Xi ℤ) ^ p * LAXi ℤ -
      (A_Y ℤ) ^ p * LAY ℤ - (A_Yi ℤ) ^ p * LAYi ℤ - (A_XY ℤ) ^ p * LAXY ℤ - (A_XYi ℤ) ^ p * LAXYi ℤ := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hd := congr_arg derivative (p_mul_Qp_poly hp hp2)
  rw [← C_eq_natCast, derivative_C_mul] at hd
  have hPp_d : (Pp_poly p).derivative = C (p : ℤ) * (6 * ((R0_poly ℤ) ^ (p - 1) * (R0_poly ℤ).derivative) -
      (A_X ℤ) ^ (p - 1) * (A_X ℤ).derivative - (A_Xi ℤ) ^ (p - 1) * (A_Xi ℤ).derivative -
      (A_Y ℤ) ^ (p - 1) * (A_Y ℤ).derivative - (A_Yi ℤ) ^ (p - 1) * (A_Yi ℤ).derivative -
      (A_XY ℤ) ^ (p - 1) * (A_XY ℤ).derivative - (A_XYi ℤ) ^ (p - 1) * (A_XYi ℤ).derivative) := by
    unfold Pp_poly
    simp only [derivative_sub, derivative_mul, derivative_ofNat, derivative_pow, zero_mul, zero_add]; ring
  have hQd := mul_left_cancel₀ (C_ne_zero.mpr (by exact_mod_cast hp.ne_zero : (p : ℤ) ≠ 0)) (hd.trans hPp_d)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := R0_d_all ℤ
  have hst : ∀ f Lf : ℤ[X], R0_poly ℤ * f.derivative = f * Lf →
      R0_poly ℤ * (f ^ (p - 1) * f.derivative) = f ^ p * Lf := fun f Lf hf => by
    rw [mul_left_comm, hf, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hp1]
  rw [hQd]; simp only [mul_sub]
  rw [show R0_poly ℤ * (6 * ((R0_poly ℤ) ^ (p - 1) * (R0_poly ℤ).derivative)) =
      6 * (R0_poly ℤ * ((R0_poly ℤ) ^ (p - 1) * (R0_poly ℤ).derivative)) by ring,
    hst _ _ h0, hst _ _ h1, hst _ _ h2, hst _ _ h3, hst _ _ h4, hst _ _ h5, hst _ _ h6]; ring

noncomputable def phiW (p : ℕ) : ZP p →+* ZP p := eval₂RingHom C (X ^ p)
noncomputable def eUW (p : ℕ) : BP p →+* ZP p := eval₂RingHom (phiW p) X
lemma phiW_C (p : ℕ) (a : ZMod p) : phiW p (C a) = C a := eval₂_C _ _
lemma phiW_X (p : ℕ) : phiW p X = X ^ p := eval₂_X _ _
lemma eUW_C (p : ℕ) (q : ZP p) : eUW p (C q) = phiW p q := eval₂_C _ _
lemma eUW_X (p : ℕ) : eUW p X = X := eval₂_X _ _

lemma phiW_pow {p : ℕ} [Fact p.Prime] (q : ZP p) : phiW p q = q ^ p := by
  induction q using Polynomial.induction_on' with
  | add f1 f2 i1 i2 => rw [map_add, add_pow_char, i1, i2]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, phiW_C, phiW_X,
      mul_pow, ← map_pow, ZMod.pow_card, pow_right_comm]

lemma eUW_map_C (p : ℕ) (f : ZP p) : eUW p (f.map C) = f := by
  induction f using Polynomial.induction_on' with
  | add f1 f2 i1 i2 => rw [Polynomial.map_add, map_add, i1, i2]
  | monomial n a =>
    rw [map_monomial, ← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_mul, map_pow,
      eUW_C, eUW_X, phiW_C]

lemma d_eUW {p : ℕ} [Fact p.Prime] (g : BP p) : (eUW p g).derivative = eUW p g.derivative := by
  induction g using Polynomial.induction_on' with
  | add g1 g2 i1 i2 => rw [map_add, derivative_add, derivative_add, map_add, i1, i2]
  | monomial n q =>
    have hd0 : (phiW p q).derivative = 0 := by rw [phiW_pow, derivative_pow, ZMod.natCast_self]; simp
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, eUW_C, eUW_X,
      derivative_mul, hd0, zero_mul, zero_add, derivative_C_mul, derivative_pow, derivative_pow,
      derivative_X, derivative_X, mul_one, mul_one, map_mul, eUW_C, map_mul, map_pow,
      eUW_C, eUW_X, ← C_eq_natCast, map_natCast, map_natCast]

noncomputable def AH (p : ℕ) : BP p :=
  C (6 * R0_poly (ZMod p)) * (LR0 (ZMod p)).map C - C (A_X (ZMod p)) * (LAX (ZMod p)).map C -
  C (A_Xi (ZMod p)) * (LAXi (ZMod p)).map C - C (A_Y (ZMod p)) * (LAY (ZMod p)).map C -
  C (A_Yi (ZMod p)) * (LAYi (ZMod p)).map C - C (A_XY (ZMod p)) * (LAXY (ZMod p)).map C -
  C (A_XYi (ZMod p)) * (LAXYi (ZMod p)).map C

lemma R0_Qp_mod_d {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    R0_poly (ZMod p) * (Qp_mod p).derivative = eUW p (AH p) := by
  let φ := Int.castRingHom (ZMod p)
  have hZ := congr_arg (Polynomial.map φ) (R0_Qp_poly_d (p := p) Fact.out (by omega))
  simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_ofNat, ← derivative_map] at hZ
  have hm : (R0_poly ℤ).map φ = R0_poly (ZMod p) ∧ (A_X ℤ).map φ = A_X (ZMod p) ∧
      (A_Xi ℤ).map φ = A_Xi (ZMod p) ∧ (A_Y ℤ).map φ = A_Y (ZMod p) ∧
      (A_Yi ℤ).map φ = A_Yi (ZMod p) ∧ (A_XY ℤ).map φ = A_XY (ZMod p) ∧
      (A_XYi ℤ).map φ = A_XYi (ZMod p) ∧ (LR0 ℤ).map φ = LR0 (ZMod p) ∧
      (LAX ℤ).map φ = LAX (ZMod p) ∧ (LAXi ℤ).map φ = LAXi (ZMod p) ∧
      (LAY ℤ).map φ = LAY (ZMod p) ∧ (LAYi ℤ).map φ = LAYi (ZMod p) ∧
      (LAXY ℤ).map φ = LAXY (ZMod p) ∧ (LAXYi ℤ).map φ = LAXYi (ZMod p) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      simp [R0_poly, A_X, A_Xi, A_Y, A_Yi, A_XY, A_XYi, LR0, LAX, LAXi, LAY, LAYi, LAXY, LAXYi]
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14⟩ := hm
  rw [h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14] at hZ
  change R0_poly (ZMod p) * (Qp_mod p).derivative = _ at hZ
  rw [hZ]; simp only [AH, map_sub, map_mul, map_ofNat, eUW_C, eUW_map_C, phiW_pow]

def degW {p : ℕ} (dW : ℕ) (g : BP p) : Prop := ∀ i, (g.coeff i).natDegree ≤ dW
lemma degW_add {p dW : ℕ} {g1 g2 : BP p} (h1 : degW dW g1) (h2 : degW dW g2) : degW dW (g1 + g2) :=
  fun i => by rw [coeff_add]; exact dAdd (h1 i) (h2 i)
lemma degW_sub {p dW : ℕ} {g1 g2 : BP p} (h1 : degW dW g1) (h2 : degW dW g2) : degW dW (g1 - g2) :=
  fun i => by rw [coeff_sub]; exact dSub (h1 i) (h2 i)
lemma degW_mul {p d1 d2 : ℕ} {g1 g2 : BP p} (h1 : degW d1 g1) (h2 : degW d2 g2) : degW (d1 + d2) (g1 * g2) := fun i => by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => g1.coeff a * g2.coeff b)]
  exact natDegree_sum_le_of_forall_le _ _ fun a _ => dMul (h1 a) (h2 _)
lemma degW_d {p dW : ℕ} {g : BP p} (hg : degW dW g) : degW dW g.derivative := fun i => by
  rw [coeff_derivative, show ((i : ZP p) + 1) = ((i + 1 : ℕ) : ZP p) by push_cast; rfl]
  exact (dMul (hg (i + 1)) (le_of_eq (natDegree_natCast _))).trans (by omega)
lemma degW_Cm {p dW : ℕ} {q : ZP p} (hq : q.natDegree ≤ dW) (l : ZP p) : degW (p := p) dW (C q * l.map C) := fun i => by
  rw [coeff_C_mul, coeff_map]; exact (natDegree_mul_C_le _ _).trans hq
lemma degW_mapC {p : ℕ} (f : ZP p) : degW (p := p) 0 (f.map C) := fun i => by
  rw [coeff_map]; exact le_of_eq (natDegree_C _)
lemma degW_nat {p : ℕ} (n : ℕ) : degW (p := p) 0 ((n : ℕ) : BP p) := fun i => by
  rw [← C_eq_natCast, coeff_C]; split_ifs <;> simp

lemma deg_AH (p : ℕ) : (AH p).natDegree ≤ 4 := by
  have hL : (LR0 (ZMod p)).natDegree ≤ 4 ∧ (LAX (ZMod p)).natDegree ≤ 4 ∧ (LAXi (ZMod p)).natDegree ≤ 4 ∧
      (LAY (ZMod p)).natDegree ≤ 4 ∧ (LAYi (ZMod p)).natDegree ≤ 4 ∧ (LAXY (ZMod p)).natDegree ≤ 4 ∧
      (LAXYi (ZMod p)).natDegree ≤ 4 := by
    unfold LR0 LAX LAXi LAY LAYi LAXY LAXYi; refine ⟨?_,?_,?_,?_,?_,?_,?_⟩ <;> compute_degree!
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := hL
  have ht : ∀ q l : ZP p, l.natDegree ≤ 4 → (C q * l.map C).natDegree ≤ 4 := fun _ _ hl =>
    (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hl)
  unfold AH; exact dSub (dSub (dSub (dSub (dSub (dSub (ht _ _ h0) (ht _ _ h1)) (ht _ _ h2))
    (ht _ _ h3)) (ht _ _ h4)) (ht _ _ h5)) (ht _ _ h6)

lemma degW_AH (p : ℕ) : degW (p := p) 6 (AH p) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := deg_As (ZMod p)
  have h0 : (6 * R0_poly (ZMod p)).natDegree ≤ 6 := (dMul (le_of_eq (natDegree_ofNat 6)) (deg_R0 _)).trans (by omega)
  unfold AH
  exact degW_sub (degW_sub (degW_sub (degW_sub (degW_sub (degW_sub
    (degW_Cm h0 _) (degW_Cm h1 _)) (degW_Cm h2 _)) (degW_Cm h3 _)) (degW_Cm h4 _))
    (degW_Cm h5 _)) (degW_Cm h6 _)

lemma AH_c0_ne {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (AH p).coeff 0 ≠ 0 := fun h0 => by
  have hev := congr_arg (eval (1 : ZMod p)) h0
  rw [eval_zero] at hev
  have hval : ((AH p).coeff 0).eval 1 = -8 := by
    simp only [AH, coeff_sub, coeff_C_mul, coeff_map]
    simp only [coeff_zero_eq_eval_zero, LR0, LAX, LAXi, LAY, LAYi, LAXY, LAXYi,
      R0_poly, A_X, A_Xi, A_Y, A_Yi, A_XY, A_XYi,
      eval_sub, eval_add, eval_mul, eval_pow, eval_neg, eval_C, eval_X, eval_ofNat, eval_one]
    ring
  rw [hval] at hev
  exact neg_ne_zero.mpr (c_ne0 (k := ZMod p) (p := p) hp5).2.2.2.2.1 hev

lemma eUW_eq0 {p : ℕ} [Fact p.Prime] {g : BP p} (hg : g.natDegree < p) (hev : eUW p g = 0) : g = 0 := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  ext i j; rw [coeff_zero, coeff_zero]
  by_cases hi : i < p
  · have hsum : eUW p g = ∑ k ∈ range p, (g.coeff k).comp (X ^ p) * X ^ k := by
      conv_lhs => rw [as_sum_range' g p hg]
      simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, eUW_C, eUW_X]; rfl
    have hc : (eUW p g).coeff (i + j * p) = 0 := by rw [hev, coeff_zero]
    rw [hsum, finsetSum_coeff] at hc
    have hterm : ∀ k ∈ range p, ((g.coeff k).comp (X ^ p) * X ^ k).coeff (i + j * p) =
        if k = i then (g.coeff k).coeff j else 0 := fun k hk => by
      have hk' := mem_range.mp hk
      let M := max ((g.coeff k).natDegree + 1) (j + 1)
      have hq : (g.coeff k).comp (X ^ p) * X ^ k =
          ∑ r ∈ range M, C ((g.coeff k).coeff r) * X ^ (k + r * p) := by
        conv_lhs => rw [as_sum_range' (g.coeff k) M (by omega)]
        simp only [← C_mul_X_pow_eq_monomial, Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, sum_mul]
        exact sum_congr rfl fun r _ => by rw [← pow_mul, mul_assoc, ← pow_add, add_comm, mul_comm p r]
      rw [hq, finsetSum_coeff]
      split_ifs with hki
      · subst hki; rw [sum_eq_single j]
        · simp [coeff_C_mul, coeff_X_pow]
        · intro r _ hrj
          have : k + r * p ≠ k + j * p := fun h => hrj (Nat.eq_of_mul_eq_mul_right hp_pos (Nat.add_left_cancel h))
          rw [coeff_C_mul, coeff_X_pow, if_neg this.symm, mul_zero]
        · intro h; exact absurd (mem_range.mpr (by omega)) h
      · refine sum_eq_zero fun r _ => ?_
        have : k + r * p ≠ i + j * p := fun h => hki <| by
          have := congr_arg (· % p) h
          simpa [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hk', Nat.mod_eq_of_lt hi] using this
        rw [coeff_C_mul, coeff_X_pow, if_neg this.symm, mul_zero]
    rw [sum_congr rfl hterm, sum_ite_eq'] at hc
    simpa [mem_range.mpr hi] using hc
  · rw [coeff_eq_zero_of_natDegree_lt (p := g) (by omega), coeff_zero]

lemma ord0_wronskian {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {d : ℕ} (hd0 : 0 < d) (hdp : d < p)
    {P Q : BP p} (hQ : Q ≠ 0) (hQdeg : Q.natDegree < p) :
    (R0_poly (ZMod p)).map C * (P.derivative * Q - P * Q.derivative) +
      ((d : ℕ) : BP p) * AH p * Q * Q ≠ 0 := by
  let K := ZP p
  let R0_K : BP p := (R0_poly (ZMod p)).map C
  let R0_rest : BP p := (((X - 1) * (X + 1) * (X - 2) * (2 * X - 1) : ZP p)).map C
  have hR0_fac : R0_K = X * R0_rest := by
    simp only [R0_K, R0_rest]
    rw [show R0_poly (ZMod p) = X * ((X - 1) * (X + 1) * (X - 2) * (2 * X - 1)) by unfold R0_poly; ring,
      Polynomial.map_mul, Polynomial.map_X]
  have hR0_K0 : R0_K.eval 0 = 0 := by rw [hR0_fac, eval_mul, eval_X, zero_mul]
  have hR0_r0 : R0_rest.eval 0 ≠ 0 := by
    rw [← coeff_zero_eq_eval_zero]; simp only [R0_rest, coeff_map]
    rw [coeff_zero_eq_eval_zero]
    simp only [eval_mul, eval_sub, eval_add, eval_X, eval_one, eval_ofNat]
    rw [show (0 - 1) * (0 + 1) * (0 - 2) * (2 * 0 - 1 : ZMod p) = -2 by ring]
    exact C_ne_zero.mpr (neg_ne_zero.mpr (c_ne0 (k := ZMod p) (p := p) hp5).1)
  have hd_ne : ((d : ℕ) : K) ≠ 0 := by rw [← C_eq_natCast]; exact C_ne_zero.mpr (nc_ne0 hd0 hdp)
  have hAH0 : (AH p).eval 0 ≠ 0 := by rw [← coeff_zero_eq_eval_zero]; exact AH_c0_ne hp5
  have facX : ∀ {f : BP p} {n : ℕ}, (∀ k < n, f.coeff k = 0) → ∃ g, f = X ^ n * g ∧ g.eval 0 = f.coeff n := by
    intro f n h; obtain ⟨g, hg⟩ := X_pow_dvd_iff.mpr h
    exact ⟨g, hg, by rw [← coeff_zero_eq_eval_zero, hg]; simpa using (coeff_X_pow_mul g n 0).symm⟩
  have Xmd : ∀ (n : ℕ) (f : BP p), X * (X ^ n * f).derivative = X ^ n * (((n : ℕ) : BP p) * f + X * f.derivative) := by
    intro n f; cases n with
    | zero => simp
    | succ n =>
      rw [derivative_mul, derivative_X_pow, pow_succ]
      simp only [Nat.cast_succ, Nat.add_sub_cancel, map_add, map_natCast, map_one]; ring
  set b := Q.natTrailingDegree
  have hbp : b < p := Q.natTrailingDegree_le_natDegree.trans_lt hQdeg
  have hQb : Q.coeff b ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hQ
  obtain ⟨Q1, hQ1, hQ10⟩ := facX (f := Q) (n := b) fun _ hj => coeff_eq_zero_of_lt_natTrailingDegree hj
  intro hsum0
  by_cases hPb : ∀ i < b, P.coeff i = 0
  · obtain ⟨P1, hP1, _⟩ := facX hPb
    have hfac : X ^ (b + b) * (R0_K * (P1.derivative * Q1 - P1 * Q1.derivative) +
        ((d : ℕ) : BP p) * AH p * Q1 * Q1) = 0 := by
      rw [← hsum0, hP1, hQ1, derivative_mul, derivative_mul, pow_add]; ring
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ X_ne_zero)
    have he0 := congr_arg (eval 0) h0
    simp only [eval_add, eval_mul, eval_natCast, eval_zero, hR0_K0, zero_mul, zero_add, hQ10] at he0
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero hd_ne hAH0) hQb) hQb he0
  · push Not at hPb; obtain ⟨i0, hi0, hne0⟩ := hPb
    have hPne : P ≠ 0 := fun h => hne0 (by rw [h, coeff_zero])
    set a := P.natTrailingDegree
    have hab : a < b := (natTrailingDegree_le_of_ne_zero hne0).trans_lt hi0
    have hPa : P.coeff a ≠ 0 := trailingCoeff_nonzero_iff_nonzero.mpr hPne
    obtain ⟨P1, hP1, hP10⟩ := facX (f := P) (n := a) fun _ hi => coeff_eq_zero_of_lt_natTrailingDegree hi
    have hW : R0_K * (P.derivative * Q - P * Q.derivative) =
        X ^ (a + b) * (R0_rest * ((((a : ℕ) : BP p) - ((b : ℕ) : BP p)) * P1 * Q1 +
          X * (P1.derivative * Q1 - P1 * Q1.derivative))) := by
      have h1 := Xmd a P1; have h2 := Xmd b Q1; rw [← hP1] at h1; rw [← hQ1] at h2
      calc R0_K * (P.derivative * Q - P * Q.derivative)
          = R0_rest * ((X * P.derivative) * Q - P * (X * Q.derivative)) := by rw [hR0_fac]; ring
        _ = _ := by rw [h1, h2, hP1, hQ1, pow_add]; ring
    have hQ2 : Q * Q = X ^ (a + b) * (X ^ (b - a) * Q1 * Q1) := by
      rw [hQ1, show X ^ b * Q1 * (X ^ b * Q1) = X ^ (b + b) * (Q1 * Q1) by rw [pow_add]; ring,
        show b + b = a + b + (b - a) by omega, pow_add]; ring
    have hfac : X ^ (a + b) * (R0_rest * ((((a : ℕ) : BP p) - ((b : ℕ) : BP p)) * P1 * Q1 +
        X * (P1.derivative * Q1 - P1 * Q1.derivative)) + ((d : ℕ) : BP p) * AH p * (X ^ (b - a) * Q1 * Q1)) = 0 := by
      rw [← hsum0, hW]; linear_combination -((d : ℕ) : BP p) * AH p * hQ2
    have h0 := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ X_ne_zero)
    have he0 := congr_arg (eval 0) h0
    simp only [eval_add, eval_mul, eval_sub, eval_natCast, eval_X, eval_pow, eval_zero,
      zero_pow (by omega : b - a ≠ 0), zero_mul, mul_zero, add_zero, hP10, hQ10] at he0
    have hab_ne : ((a : ℕ) : K) - (b : ℕ) ≠ 0 := by
      rw [← neg_sub, ← Nat.cast_sub hab.le, ← C_eq_natCast]
      exact neg_ne_zero.mpr (C_ne_zero.mpr (nc_ne0 (by omega) (by omega)))
    exact mul_ne_zero hR0_r0 (mul_ne_zero (mul_ne_zero hab_ne hPa) hQb) he0

noncomputable def mStep (p dC : ℕ) (F : Fin dC → BP p) : Fin dC → BP p := fun c =>
  (R0_poly (ZMod p)).map C * (F c).derivative +
    if h : c.val + 1 < dC then ((c.val + 1 : ℕ) : BP p) * AH p * F ⟨c.val + 1, h⟩ else 0

lemma mStep_add (p dC : ℕ) (F1 F2 : Fin dC → BP p) : mStep p dC (F1 + F2) = mStep p dC F1 + mStep p dC F2 := by
  ext c : 1; simp only [mStep, Pi.add_apply, derivative_add]; split_ifs <;> ring

lemma mStep_smul (p dC : ℕ) (r : ZMod p) (F : Fin dC → BP p) :
    mStep p dC (fun c => C (C r) * F c) = fun c => C (C r) * mStep p dC F c := by
  ext c : 1; simp only [mStep, derivative_C_mul]; split_ifs <;> ring

lemma mStep_iter_add (p dC : ℕ) : ∀ m (F1 F2 : Fin dC → BP p),
    (mStep p dC)^[m] (F1 + F2) = (mStep p dC)^[m] F1 + (mStep p dC)^[m] F2
  | 0, _, _ => rfl
  | m + 1, F1, F2 => by
    simp only [Function.iterate_succ_apply', mStep_iter_add p dC m, mStep_add]

lemma mStep_iter_smul (p dC : ℕ) (r : ZMod p) : ∀ m (F : Fin dC → BP p),
    (mStep p dC)^[m] (fun c => C (C r) * F c) = fun c => C (C r) * (mStep p dC)^[m] F c
  | 0, _ => rfl
  | m + 1, F => by simp only [Function.iterate_succ_apply', mStep_iter_smul p dC r m, mStep_smul]

noncomputable def eQ (p dC : ℕ) (F : Fin dC → BP p) : ZP p := ∑ c : Fin dC, eUW p (F c) * (Qp_mod p) ^ c.val

lemma R0_eQ_d {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (dC : ℕ) (F : Fin dC → BP p) :
    R0_poly (ZMod p) * (eQ p dC F).derivative = eQ p dC (mStep p dC F) := by
  have hR0 := eUW_map_C p (R0_poly (ZMod p))
  have hQp := R0_Qp_mod_d hp5
  have h1 : R0_poly (ZMod p) * (eQ p dC F).derivative =
      ∑ c : Fin dC, eUW p ((R0_poly (ZMod p)).map C * (F c).derivative) * (Qp_mod p) ^ c.val +
      ∑ c : Fin dC, if 0 < c.val then
        eUW p (((c.val : ℕ) : BP p) * AH p * F c) * (Qp_mod p) ^ (c.val - 1) else 0 := by
    rw [← sum_add_distrib]; simp only [eQ, derivative_sum, mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [derivative_mul, d_eUW]
    by_cases hc : 0 < c.val
    · rw [if_pos hc, derivative_pow]; simp only [map_mul, map_natCast, hR0]
      linear_combination ((c.val : ℕ) : ZP p) * eUW p (F c) * (Qp_mod p) ^ (c.val - 1) * hQp
    · have hz : c.val = 0 := by omega
      rw [if_neg hc, hz, pow_zero, derivative_one, mul_zero, add_zero, add_zero]
      simp only [map_mul, hR0]; ring
  have hsh : ∑ c : Fin dC, (if 0 < c.val then
      eUW p (((c.val : ℕ) : BP p) * AH p * F c) * (Qp_mod p) ^ (c.val - 1) else 0) =
      ∑ c : Fin dC, if h : c.val + 1 < dC then
        eUW p (((c.val + 1 : ℕ) : BP p) * AH p * F ⟨c.val + 1, h⟩) * (Qp_mod p) ^ c.val else 0 := by
    cases dC with
    | zero => simp
    | succ C' =>
      rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, if_neg (by simp), zero_add, dif_neg (by simp), add_zero]
      refine sum_congr rfl fun c _ => ?_
      simp only [Fin.val_succ, Fin.val_castSucc, Nat.succ_pos, ↓reduceIte, Nat.succ_lt_succ c.isLt,
        ↓reduceDIte, Nat.add_sub_cancel]; rfl
  rw [h1, hsh, ← sum_add_distrib]; simp only [eQ, mStep]
  exact sum_congr rfl fun c _ => by split_ifs <;> simp [map_add, add_mul]

lemma mitkin_nv {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∀ d D (Q : Fin (d + 1) → BP p), 2 ^ d * (D + 4) < p → d < p →
      (∀ c, (Q c).natDegree ≤ D) → Q ⟨d, Nat.lt_succ_self d⟩ ≠ 0 → eQ p (d + 1) Q ≠ 0 := by
  intro d; induction d with
  | zero =>
    intro D Q hDp _ hQd hQne h0
    rw [eQ, Fin.sum_univ_one] at h0
    simp only [Fin.val_zero, pow_zero, mul_one] at h0
    exact hQne (eUW_eq0 ((hQd 0).trans_lt (by simp at hDp; omega)) h0)
  | succ d ih =>
    intro D Q hDp hdp hQd hQne h0
    let R0_K : BP p := (R0_poly (ZMod p)).map C
    let Qt : BP p := Q ⟨d + 1, Nat.lt_succ_self (d + 1)⟩
    let Qnew : Fin (d + 1) → BP p := fun c =>
      R0_K * ((Q c.castSucc).derivative * Qt - Q c.castSucc * Qt.derivative) +
        ((c.val + 1 : ℕ) : BP p) * AH p * Q c.succ * Qt
    have hW0 : eQ p (d + 1) Qnew = 0 := by
      have h1 : R0_poly (ZMod p) * ((eQ p (d + 2) Q).derivative * eUW p Qt -
          eQ p (d + 2) Q * (eUW p Qt).derivative) = 0 := by
        rw [h0, derivative_zero]; ring
      rw [mul_sub, ← mul_assoc, R0_eQ_d hp5, show R0_poly (ZMod p) * (eQ p (d + 2) Q * (eUW p Qt).derivative) =
        eQ p (d + 2) Q * (R0_poly (ZMod p) * (eUW p Qt).derivative) by ring,
        d_eUW, show R0_poly (ZMod p) * eUW p Qt.derivative = eUW p (R0_K * Qt.derivative) by
          rw [map_mul, eUW_map_C]] at h1
      simp only [eQ, sum_mul, ← sum_sub_distrib] at h1
      rw [Fin.sum_univ_castSucc] at h1
      have hlast : eUW p (mStep p (d + 2) Q (Fin.last (d + 1))) * (Qp_mod p) ^ (d + 1) * eUW p Qt -
          eUW p (Q (Fin.last (d + 1))) * (Qp_mod p) ^ (d + 1) * eUW p (R0_K * Qt.derivative) = 0 := by
        have hfl : Q (Fin.last (d + 1)) = Qt := rfl
        simp only [mStep, Fin.val_last, lt_self_iff_false, ↓reduceDIte, add_zero, hfl, map_mul]; ring
      rw [Fin.val_last, hlast, add_zero] at h1
      rw [← h1]; simp only [eQ]
      refine sum_congr rfl fun c _ => ?_
      have hsc : (⟨c.val + 1, Nat.succ_lt_succ c.isLt⟩ : Fin (d + 2)) = c.succ := rfl
      simp only [Qnew, mStep, Fin.val_castSucc, Nat.succ_lt_succ c.isLt, ↓reduceDIte, hsc,
        map_add, map_mul, map_sub]; ring
    have hR0_d : R0_K.natDegree ≤ 5 := natDegree_map_le.trans (deg_R0 (ZMod p))
    have hAH_d : (AH p).natDegree ≤ 4 := deg_AH p
    have hQnew_d : ∀ c, (Qnew c).natDegree ≤ 2 * D + 4 := fun c => by
      have hc1 := hQd c.castSucc; have hc2 := hQd c.succ; have hct : Qt.natDegree ≤ D := hQd ⟨d + 1, Nat.lt_succ_self _⟩
      have ht1 : (R0_K * ((Q c.castSucc).derivative * Qt - Q c.castSucc * Qt.derivative)).natDegree ≤ 2 * D + 4 := by
        rw [show R0_K * ((Q c.castSucc).derivative * Qt - Q c.castSucc * Qt.derivative) =
          R0_K * (Q c.castSucc).derivative * Qt - R0_K * Qt.derivative * Q c.castSucc by ring]
        exact dSub ((dMul (deg_mul_d hR0_d hc1 (by omega)) hct).trans (by omega))
          ((dMul (deg_mul_d hR0_d hct (by omega)) hc1).trans (by omega))
      exact dAdd ht1 ((dMul (dMul (dMul (le_of_eq (natDegree_natCast _)) hAH_d) hc2) hct).trans (by omega))
    have hD_p : D < p := by have : 1 ≤ 2 ^ (d + 1) := Nat.one_le_pow _ _ (by omega); nlinarith
    exact ih (2 * D + 4) Qnew (by have : 2 ^ d * (2 * D + 4 + 4) = 2 ^ (d + 1) * (D + 4) := by { ring }; omega)
      (by omega) hQnew_d
      (ord0_wronskian hp5 (Nat.succ_pos d) hdp hQne ((hQd _).trans_lt hD_p)) hW0

noncomputable def hSub (p dW : ℕ) (q : ZP p) : ZP p :=
  ∑ j ∈ range (dW + 1), C (q.coeff j) * (X - 2) ^ j * (2 * X - 1) ^ (dW - j)

lemma deg_hSub (p dW : ℕ) (q : ZP p) : (hSub p dW q).natDegree ≤ dW :=
  natDegree_sum_le_of_forall_le _ _ fun j hj => by
    have := mem_range.mp hj; compute_degree; omega

lemma aeval_hSub {p : ℕ} [Fact p.Prime] (dW : ℕ) (q : ZP p) (hq : q.natDegree ≤ dW)
    {u : AC p} (hu : (2 * u - 1) * u ^ p = u - 2) :
    aeval u (hSub p dW q) = (2 * u - 1) ^ dW * aeval u (q.comp (X ^ p)) := by
  rw [aeval_comp]; simp only [map_pow, aeval_X]
  conv_rhs => rw [as_sum_range' q (dW + 1) (by omega)]
  simp only [hSub, ← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, map_sub, map_ofNat, map_one,
    aeval_C, aeval_X, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj' := mem_range.mp hj
  rw [← hu, mul_pow, show (algebraMap (ZMod p) (AC p)) (q.coeff j) * ((2 * u - 1) ^ j * (u ^ p) ^ j) *
    (2 * u - 1) ^ (dW - j) = ((2 * u - 1) ^ j * (2 * u - 1) ^ (dW - j)) *
    ((algebraMap (ZMod p) (AC p)) (q.coeff j) * (u ^ p) ^ j) by ring, ← pow_add,
    Nat.add_sub_of_le (by omega)]

noncomputable def sW (p : ℕ) (σ : Bool) (dU dW : ℕ) (g : BP p) : ZP p :=
  if σ then ∑ i ∈ range (dU + 1), g.coeff i * X ^ i
  else ∑ i ∈ range (dU + 1), hSub p dW (g.coeff i) * X ^ i

lemma sW_add (p : ℕ) (σ : Bool) (dU dW : ℕ) (g1 g2 : BP p) :
    sW p σ dU dW (g1 + g2) = sW p σ dU dW g1 + sW p σ dU dW g2 := by
  have ha : ∀ q1 q2, hSub p dW (q1 + q2) = hSub p dW q1 + hSub p dW q2 := fun q1 q2 => by
    simp [hSub, add_mul, sum_add_distrib]
  cases σ <;> simp [sW, add_mul, ha, sum_add_distrib]

lemma sW_smul (p : ℕ) (σ : Bool) (dU dW : ℕ) (r : ZMod p) (g : BP p) :
    sW p σ dU dW (C (C r) * g) = C r * sW p σ dU dW g := by
  cases σ
  · simp only [sW, Bool.false_eq_true, ↓reduceIte, coeff_C_mul, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [hSub, coeff_C_mul, map_mul, mul_sum, sum_mul]
    exact sum_congr rfl fun j _ => by ring
  · simp only [sW, ↓reduceIte, coeff_C_mul, mul_sum]
    exact sum_congr rfl fun i _ => by ring

lemma deg_sW (p : ℕ) (σ : Bool) (dU dW : ℕ) (g : BP p) (hW : degW dW g) :
    (sW p σ dU dW g).natDegree ≤ dU + dW := by
  cases σ <;> simp only [sW, Bool.false_eq_true, ↓reduceIte] <;>
    refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  · exact (dMul (deg_hSub p dW (g.coeff i)) (natDegree_X_pow_le i)).trans (by have := mem_range.mp hi; omega)
  · exact (dMul (hW i) (natDegree_X_pow_le i)).trans (by have := mem_range.mp hi; omega)

lemma aeval_eUW_of_sW0 {p : ℕ} [Fact p.Prime] (σ : Bool) (dU dW : ℕ) (g : BP p)
    (hU : g.natDegree ≤ dU) (hW : degW dW g) {u : AC p} (h2u1 : 2 * u - 1 ≠ 0)
    (hσ : if σ then u ^ p = u else (2 * u - 1) * u ^ p = u - 2) (hz : sW p σ dU dW g = 0) :
    aeval u (eUW p g) = 0 := by
  have hev : aeval u (eUW p g) = ∑ i ∈ range (dU + 1), aeval u ((g.coeff i).comp (X ^ p)) * u ^ i := by
    conv_lhs => rw [as_sum_range' g (dU + 1) (by omega)]
    simp only [← C_mul_X_pow_eq_monomial, map_sum, map_mul, map_pow, eUW_C, eUW_X, aeval_X]
    rfl
  have hs0 : aeval u (sW p σ dU dW g) = 0 := by rw [hz, map_zero]
  cases σ
  · simp only [Bool.false_eq_true, ↓reduceIte] at hσ
    simp only [sW, Bool.false_eq_true, ↓reduceIte, map_sum, map_mul, map_pow, aeval_X] at hs0
    have hfac : (2 * u - 1) ^ dW * aeval u (eUW p g) = 0 := by
      rw [hev, mul_sum, ← hs0]
      exact sum_congr rfl fun i _ => by rw [aeval_hSub dW (g.coeff i) (hW i) hσ]; ring
    exact (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero dW h2u1)
  · simp only [↓reduceIte] at hσ
    simp only [sW, ↓reduceIte, map_sum, map_mul, map_pow, aeval_X] at hs0
    rw [hev, ← hs0]
    exact sum_congr rfl fun i _ => by rw [aeval_comp]; simp [map_pow, aeval_X, hσ]

lemma clause3 (L : ℕ) (hL2 : 2 ≤ L) (p : ℕ) [Fact p.Prime] (hp_big : 2 ^ L * (5 * L ^ 2 + 6) < p)
    (σ : Bool) (S : Finset (AC p))
    (hS : ∀ u ∈ S, aeval u (R0_poly (ZMod p)) ≠ 0 ∧ aeval u (Qp_mod p) = 0 ∧
      (if σ then u ^ p = u else (2 * u - 1) * u ^ p = u - 2)) :
    S.card ≤ 16 * p / L + 16 := by
  classical
  let A := 5 * L ^ 2; let B := L; let dC := L; let M := L ^ 2 / 2
  have h2L : 4 ≤ 2 ^ L := by calc 4 = 2 ^ 2 := by norm_num
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL2
  have hp5 : 5 ≤ p := by nlinarith
  have hM2 : 2 ≤ M := by have : 4 ≤ L ^ 2 := by { nlinarith }; omega
  have h2M : 2 * M ≤ L ^ 2 := by omega
  have hMp : M < p := by nlinarith
  have hC0 : 0 < dC := by omega
  have hA1 : 1 ≤ A := by simp only [A]; nlinarith
  let Dom := Fin A × Fin B × Fin dC
  let F0 : (Dom → ZMod p) → Fin dC → BP p := fun lam c =>
    ∑ a : Fin A, ∑ b : Fin B, C (C (lam (a, b, c)) * X ^ b.val) * X ^ a.val
  have hF0_add : ∀ x y, F0 (x + y) = F0 x + F0 y := fun x y => by
    ext c : 1; simp [F0, add_mul, sum_add_distrib]
  have hF0_smul : ∀ r x, F0 (r • x) = fun c => C (C r) * F0 x c := fun r x => by
    ext c : 1; simp only [F0, Pi.smul_apply, smul_eq_mul, map_mul, mul_sum]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  have hF0_b : ∀ lam c, (F0 lam c).natDegree ≤ A - 1 ∧ degW (B - 1) (F0 lam c) := fun lam c =>
    ⟨natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ =>
      (natDegree_C_mul_le _ _).trans <| by have := natDegree_X_pow_le (R := ZP p) a.val; have := a.isLt; omega,
    fun i => by
      simp only [F0, finsetSum_coeff]
      refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      rw [coeff_C_mul, coeff_X_pow]; split_ifs
      · rw [mul_one]; exact (natDegree_C_mul_le _ _).trans <| by
          have := natDegree_X_pow_le (R := ZMod p) b.val; have := b.isLt; omega
      · simp⟩
  have hiter_b : ∀ lam m c, ((mStep p dC)^[m] (F0 lam) c).natDegree ≤ (A - 1) + 4 * m ∧
      degW ((B - 1) + 6 * m) ((mStep p dC)^[m] (F0 lam) c) := fun lam m => by
    induction m with
    | zero => intro c; simpa using hF0_b lam c
    | succ m ih =>
      intro c; rw [Function.iterate_succ_apply']; simp only [mStep]
      have hR0_d : ((R0_poly (ZMod p)).map C).natDegree ≤ 5 := natDegree_map_le.trans (deg_R0 (ZMod p))
      refine ⟨dAdd ((deg_mul_d hR0_d (ih c).1 (by omega)).trans (by omega)) ?_,
        degW_add (fun i => by
          have h1 := degW_mul (degW_mapC (R0_poly (ZMod p))) (degW_d (ih c).2) i
          rw [zero_add] at h1; exact h1.trans (by omega)) ?_⟩
      · split_ifs with hc
        · exact (dMul (dMul (le_of_eq (natDegree_natCast _)) (deg_AH p)) (ih ⟨c.val + 1, hc⟩).1).trans (by omega)
        · simp
      · split_ifs with hc
        · intro i
          have h1 := degW_mul (degW_nat (p := p) (c.val + 1)) (degW_AH p)
          rw [zero_add] at h1; exact (degW_mul h1 (ih ⟨c.val + 1, hc⟩).2 i).trans (by omega)
        · intro i; simp
  let Cod := Σ m : Fin M, Fin (A + B + 10 * m.val + 1)
  let T : (Dom → ZMod p) →ₗ[ZMod p] (Cod → ZMod p) :=
    { toFun := fun lam ⟨m, j⟩ =>
        (sW p σ (A - 1 + 4 * m.val) (B - 1 + 6 * m.val) ((mStep p dC)^[m.val] (F0 lam) ⟨0, hC0⟩)).coeff j.val
      map_add' := fun x y => by ext ⟨m, j⟩; simp [hF0_add, mStep_iter_add, sW_add]
      map_smul' := fun r x => by ext ⟨m, j⟩; simp [smul_eq_mul, hF0_smul, mStep_iter_smul, sW_smul] }
  have hsum_le : ∀ k, ∑ m ∈ range k, (A + B + 10 * m + 1) ≤ k * (A + B) + 5 * k * k := fun k => by
    induction k with | zero => simp | succ k ih => rw [sum_range_succ]; nlinarith
  have hcard : Fintype.card Cod < Fintype.card Dom := by
    simp only [Dom, Cod, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
    rw [Fin.sum_univ_eq_sum_range (fun m => A + B + 10 * m + 1) M]
    have := hsum_le M
    have h4c : 4 * (M * (A + B) + 5 * M * M) ≤ 15 * L ^ 4 + 2 * L ^ 3 := by
      have : 4 * (M * (A + B) + 5 * M * M) = (2 * M) * (2 * (5 * L ^ 2 + L) + 5 * (2 * M)) := by simp only [A, B]; ring
      rw [this]
      calc _ ≤ L ^ 2 * (15 * L ^ 2 + 2 * L) := Nat.mul_le_mul h2M (by nlinarith)
        _ = _ := by ring
    have h4d : 4 * (A * (B * dC)) = 20 * L ^ 4 := by simp only [A, B, dC]; ring
    have : L ^ 3 ≤ L ^ 4 := by rw [show L ^ 4 = L ^ 3 * L by ring]; exact Nat.le_mul_of_pos_right _ (by omega)
    have : 0 < L ^ 4 := by positivity
    nlinarith
  obtain ⟨lam, hlam_ne, hTlam⟩ := exists_ker T hcard
  have hsW0 : ∀ m : Fin M, sW p σ (A - 1 + 4 * m.val) (B - 1 + 6 * m.val)
      ((mStep p dC)^[m.val] (F0 lam) ⟨0, hC0⟩) = 0 := fun m => by
    ext j; rw [coeff_zero]
    by_cases hj : j < A + B + 10 * m.val + 1
    · simpa [T] using congr_fun hTlam ⟨m, ⟨j, hj⟩⟩
    · have hle := deg_sW p σ (A - 1 + 4 * m.val) (B - 1 + 6 * m.val) _ (hiter_b lam m.val ⟨0, hC0⟩).2
      exact coeff_eq_zero_of_natDegree_lt (by omega)
  let P := eQ p dC (F0 lam)
  have hP_iter : ∀ m, eQ p dC ((mStep p dC)^[m] (F0 lam)) = (tDeriv (R0_poly (ZMod p)) 0)^[m] P := fun m => by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih, ← R0_eQ_d hp5]; simp [tDeriv]
  let f := algebraMap (ZMod p) (AC p)
  have hP_dvd : ∀ u ∈ S, (X - C u) ^ M ∣ P.map f := fun u hu => by
    obtain ⟨hR0, hQp0, hσu⟩ := hS u hu; obtain ⟨_, _, _, _, h2u1⟩ := R0_ne hR0
    have hR0' : ((R0_poly (ZMod p)).map f).eval u ≠ 0 := by rwa [eval_map, ← aeval_def]
    apply dvd_pow_tDeriv (U := (0 : ZP p).map f) hR0'
      (fun j hj => nc_ne0 (p := p) (by omega) (by omega)) M le_rfl
    intro j hj; rw [map_tDeriv_iter, ← hP_iter j, eval_map, ← aeval_def]
    simp only [eQ, map_sum, map_mul, map_pow]; rw [sum_eq_single (⟨0, hC0⟩ : Fin dC)]
    · simp only [pow_zero, mul_one]
      exact aeval_eUW_of_sW0 σ _ _ _ (hiter_b lam j ⟨0, hC0⟩).1 (hiter_b lam j ⟨0, hC0⟩).2 h2u1 hσu (hsW0 ⟨j, hj⟩)
    · intro c _ hc; rw [hQp0, zero_pow (fun h0 => hc (Fin.ext h0)), mul_zero]
    · simp
  have hP_ne : P ≠ 0 := by
    have hF0_ex : ∃ c : Fin dC, F0 lam c ≠ 0 := by
      have ⟨⟨a, b, c⟩, hne⟩ : ∃ i, lam i ≠ 0 := by_contra fun h => hlam_ne (funext <| by push Not at h; exact h)
      refine ⟨c, fun h0 => hne ?_⟩
      have := congr_arg (fun q : BP p => (q.coeff a.val).coeff b.val) h0
      simp only [F0, finsetSum_coeff, coeff_C_mul, coeff_X_pow, Fin.val_inj, coeff_zero] at this
      simpa [apply_ite (fun q : ZP p => q.coeff b.val), Fin.val_inj] using this
    let Sc := univ.filter fun c : Fin dC => F0 lam c ≠ 0
    have hSc : Sc.Nonempty := by obtain ⟨c, hc⟩ := hF0_ex; exact ⟨c, mem_filter.mpr ⟨mem_univ _, hc⟩⟩
    let cmax := Sc.max' hSc; let d := cmax.val
    have hc_gt : ∀ c : Fin dC, cmax < c → F0 lam c = 0 := fun c hc =>
      by_contra fun h => not_lt_of_ge (le_max' Sc c (mem_filter.mpr ⟨mem_univ _, h⟩)) hc
    let Qvec : Fin (d + 1) → BP p := fun c => F0 lam ⟨c.val, c.isLt.trans_le cmax.isLt⟩
    have hP_tr : P = eQ p (d + 1) Qvec := by
      let g : ℕ → ZP p := fun i => if h : i < dC then eUW p (F0 lam ⟨i, h⟩) * (Qp_mod p) ^ i else 0
      have h1 : P = ∑ i ∈ range dC, g i := by
        simp only [P, eQ, ← Fin.sum_univ_eq_sum_range]; exact sum_congr rfl fun c _ => by simp [g, c.isLt]
      have h2 : eQ p (d + 1) Qvec = ∑ i ∈ range (d + 1), g i := by
        simp only [eQ, ← Fin.sum_univ_eq_sum_range]
        exact sum_congr rfl fun c _ => by simp [g, Qvec, c.isLt.trans_le cmax.isLt]
      rw [h1, h2]; symm; refine sum_subset (range_mono cmax.isLt) fun i hi hn => ?_
      rw [mem_range] at hi hn; simp only [g, hi, ↓reduceDIte]
      rw [hc_gt ⟨i, hi⟩ (by show cmax.val < i; omega), map_zero, zero_mul]
    rw [hP_tr]
    have h2d : 2 ^ d * (A + 4) < p :=
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) cmax.isLt.le) (by omega)).trans_lt hp_big
    exact mitkin_nv hp5 d A Qvec h2d (by have := cmax.isLt; nlinarith)
      (fun c => (hF0_b lam _).1.trans (Nat.sub_le A 1)) (mem_filter.mp (max'_mem Sc hSc)).2
  have hdeg_P : P.natDegree ≤ 7 * L * p := natDegree_sum_le_of_forall_le _ _ fun c _ => by
    have hev_d : (eUW p (F0 lam c)).natDegree ≤ (A - 1) + (B - 1) * p := by
      simp only [F0, map_sum, map_mul, map_pow, eUW_C, eUW_X, phiW_pow]
      refine natDegree_sum_le_of_forall_le _ _ fun a _ => natDegree_sum_le_of_forall_le _ _ fun b _ => ?_
      compute_degree
      have : b.val * p ≤ (B - 1) * p := Nat.mul_le_mul_right p (by have := b.isLt; omega)
      have := a.isLt; omega
    have hQp_d : ((Qp_mod p) ^ c.val).natDegree ≤ 6 * c.val * p := by
      have := natDegree_pow_le (p := Qp_mod p) (n := c.val); have := deg_Qp p; nlinarith
    have := dMul hev_d hQp_d
    have : A ≤ p := by simp only [A]; nlinarith
    have : A - 1 ≤ p := by omega
    have : ((B - 1) + 6 * c.val + 1) * p ≤ 7 * L * p := Nat.mul_le_mul_right p (by have := c.isLt; omega)
    nlinarith
  have hmul : M * S.card ≤ 7 * L * p :=
    (card_mul_le_deg (map_ne0 hP_ne) hP_dvd).trans (natDegree_map_le.trans hdeg_P)
  have h7L2 : 7 * L ^ 2 ≤ 16 * M := by
    by_cases h2 : L = 2
    · subst h2; norm_num [M]
    · have : 3 ≤ L := by omega
      have : 9 ≤ L ^ 2 := by nlinarith
      have : L ^ 2 ≤ 2 * M + 1 := by omega
      nlinarith
  have hLS : L * S.card ≤ 16 * p :=
    Nat.le_of_mul_le_mul_left (by nlinarith : M * (L * S.card) ≤ M * (16 * p)) (by omega)
  have hdiv : S.card ≤ 16 * p / L := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)
  omega

lemma clause1 (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (S : Finset (AC p))
    (hS : ∀ u ∈ S, aeval u (R0_poly (ZMod p)) ≠ 0 ∧ aeval u (Qp_mod p) = 0) : S.card ≤ 6 * p := by
  classical
  have hne : Qp_mod p ≠ 0 := fun h => AH_c0_ne hp5 <| by
    have h0 : eUW p (AH p) = 0 := by rw [← R0_Qp_mod_d hp5, h, derivative_zero, mul_zero]
    rw [eUW_eq0 ((deg_AH p).trans_lt (by omega)) h0, coeff_zero]
  have h1 := card_mul_le_deg (map_ne0 hne) (M := 1) fun u hu => by
    rw [pow_one, dvd_iff_isRoot, IsRoot, eval_map, ← aeval_def]; exact (hS u hu).2
  have := natDegree_map_le (p := Qp_mod p) (f := algebraMap (ZMod p) (AC p)); have := deg_Qp p; omega

theorem part2_proof : OMA_A351888.Part2_Interface := ⟨clause1, clause2, clause3, clause4, clause5⟩

end OMA_A351888.Part2
end Mod_Part2

section Mod_Part3

open scoped BigOperators NumberField
open Polynomial IsDedekindDomain Finset

namespace OMA_A351888.Part3

lemma log_nine_pos : (0 : ℝ) < Real.log 9 := Real.log_pos (by norm_num)

lemma real_log_le_mul_add {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ) :
    Real.log x ≤ δ * x + |Real.log δ| := by
  have h1 := Real.log_le_sub_one_of_pos (mul_pos hδ hx)
  rw [Real.log_mul hδ.ne' hx.ne'] at h1
  linarith [neg_le_abs (Real.log δ)]

lemma totient_three_mul_le (n : ℕ) : Nat.totient (3 * n) ≤ 2 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · by_cases h3 : 3 ∣ n
      · obtain ⟨k, rfl⟩ := h3
        have hk : k < 3 * k := by omega
        rw [Nat.totient_mul_of_prime_of_dvd Nat.prime_three ⟨k, rfl⟩]
        have := ih k hk; omega
      · rw [Nat.totient_mul ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3),
          Nat.totient_prime Nat.prime_three]
        have := Nat.totient_le n; omega

lemma geom_sum_pow_Icc_le (p a : ℕ) (hp : 2 ≤ p) :
    ((∑ b ∈ Icc 1 a, (p : ℝ) ^ b)) ≤ ((p : ℝ) / ((p : ℝ) - 1)) * (p : ℝ) ^ a := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have hsum : (∑ b ∈ Icc 1 a, (p : ℝ) ^ b) * ((p : ℝ) - 1) = (p : ℝ) ^ (a + 1) - p := by
    induction a with
    | zero => simp
    | succ k ih =>
      have h1 : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by ext x; simp; omega
      rw [h1, sum_insert (by simp)]; ring_nf at ih ⊢; linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : (0 : ℝ) < p - 1), pow_succ'] at *
  linarith

lemma card_pow_eq_one_le {k : Type*} [Field k] (m : ℕ) (hm : 0 < m)
    (S : Finset k) (hS : ∀ x ∈ S, x ^ m = 1) : S.card ≤ m := by
  let f : Polynomial k := X ^ m - 1
  have hf_ne : f ≠ 0 := fun h0 => by
    have := congr_arg (fun q : Polynomial k => q.coeff m) h0
    simp [f, coeff_one, hm.ne'] at this
  have hsub : S.val ⊆ f.roots := fun x hx => by
    rw [mem_roots hf_ne, IsRoot.def]; simp [f, hS x hx]
  exact (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)).trans
    ((card_roots' f).trans ((natDegree_sub_le _ _).trans (by simp)))

lemma card_F_laurent_y_le_two {k : Type*} [Field k] (h8 : (8 : k) ≠ 0)
    (x : k) (hx : x ≠ 0) (S : Finset k)
    (hS : ∀ y ∈ S, y ≠ 0 ∧ F_laurent x x⁻¹ y y⁻¹ = 0) : S.card ≤ 2 := by
  let f : Polynomial k := C (-(1 + x)) * X ^ 2 + C (6 - x - x⁻¹) * X + C (-(1 + x⁻¹))
  have hf_ne : f ≠ 0 := fun h0 => by
    have hc2 := congr_arg (fun q : Polynomial k => q.coeff 2) h0
    have hc1 := congr_arg (fun q : Polynomial k => q.coeff 1) h0
    simp only [f, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
      OfNat.ofNat_ne_zero, ite_false, ite_true, mul_one, add_zero, coeff_zero] at hc2 hc1
    have hc2' : -(1 + x) = 0 := by simpa using hc2
    have hc1' : 6 - x - x⁻¹ = 0 := by simpa using hc1
    have hx1 : x = -1 := by linear_combination -hc2'
    rw [hx1, inv_neg, inv_one] at hc1'
    exact h8 (by linear_combination hc1')
  have hf_deg : f.natDegree ≤ 2 :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (by simp))
        ((natDegree_C_mul_le _ _).trans (by simp)))) (by rw [natDegree_C]; omega))
  have hsub : S.val ⊆ f.roots := fun y hy => by
    obtain ⟨hy0, hF⟩ := hS y hy
    rw [mem_roots hf_ne, IsRoot.def]; simp only [f, eval_add, eval_mul, eval_C, eval_pow, eval_X]
    have hmul : y * F_laurent x x⁻¹ y y⁻¹ =
        -(1 + x) * y ^ 2 + (6 - x - x⁻¹) * y + -(1 + x⁻¹) := by
      unfold F_laurent; field_simp [hy0]; ring
    rw [← hmul, hF, mul_zero]
  exact (Multiset.card_le_card ((Multiset.le_iff_subset S.nodup).mpr hsub)).trans
    ((card_roots' f).trans hf_deg)

private lemma card_F_laurent_y_le_two_char3 {k : Type*} [Field k] [CharP k 3]
    (x : k) (hx : x ≠ 0) (S : Finset k)
    (hS : ∀ y ∈ S, y ≠ 0 ∧ F_laurent x x⁻¹ y y⁻¹ = 0) : S.card ≤ 2 := by
  refine card_F_laurent_y_le_two (fun h0 => one_ne_zero (α := k) ?_) x hx S hS
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  linear_combination 3 * h3 - h0

def antiA {n : ℕ} (rs : AntiIdx n) : ℕ := 2 * rs.1.1.val + rs.1.2.val
def antiB {n : ℕ} (rs : AntiIdx n) : ℕ := rs.1.2.val - rs.1.1.val

lemma antiA_pos {n : ℕ} (rs : AntiIdx n) : 0 < antiA rs := by have := rs.2.1; unfold antiA; omega
lemma antiA_lt {n : ℕ} (rs : AntiIdx n) : antiA rs < 3 * n := by
  have := rs.2.2.1; have := rs.2.2.2; unfold antiA; omega
private lemma antiB_pos {n : ℕ} (rs : AntiIdx n) : 0 < antiB rs := by
  have := rs.2.2.1; unfold antiB; omega
lemma antiB_lt {n : ℕ} (rs : AntiIdx n) : antiB rs < 3 * n := by
  have := rs.2.1; have := rs.2.2.1; have := rs.2.2.2; unfold antiB; omega
private lemma antiAB_pos {n : ℕ} (rs : AntiIdx n) : 0 < antiA rs + antiB rs := by
  have := antiA_pos rs; omega
private lemma antiAB_lt {n : ℕ} (rs : AntiIdx n) : antiA rs + antiB rs < 3 * n := by
  have := rs.2.1; have := rs.2.2.1; have := rs.2.2.2; unfold antiA antiB; omega

private lemma antiA_mod {n : ℕ} (rs : AntiIdx n) : (2 * rs.1.1.val + rs.1.2.val) % (3 * n) = antiA rs :=
  Nat.mod_eq_of_lt (antiA_lt rs)

private lemma antiB_mod {n : ℕ} (rs : AntiIdx n) : (3 * n + rs.1.2.val - rs.1.1.val) % (3 * n) = antiB rs := by
  have := rs.2.2.1; have hlt := antiB_lt rs; unfold antiB at hlt ⊢
  rw [show 3 * n + rs.1.2.val - rs.1.1.val = 3 * n + (rs.1.2.val - rs.1.1.val) by omega,
    Nat.add_mod_left, Nat.mod_eq_of_lt hlt]

lemma antiA_sub_mod {n : ℕ} (rs : AntiIdx n) : (3 * n - antiA rs) % (3 * n) = 3 * n - antiA rs :=
  Nat.mod_eq_of_lt (by have := antiA_pos rs; have := antiA_lt rs; omega)

lemma antiB_sub_mod {n : ℕ} (rs : AntiIdx n) : (3 * n - antiB rs) % (3 * n) = 3 * n - antiB rs :=
  Nat.mod_eq_of_lt (by have := antiB_pos rs; have := antiB_lt rs; omega)

lemma F_root_eq_anti {R : Type*} [CommRing R] (n : ℕ) (ζ : R) (rs : AntiIdx n) :
    F_root n ζ rs.1.1.val rs.1.2.val =
      F_laurent (ζ ^ antiA rs) (ζ ^ (3 * n - antiA rs)) (ζ ^ antiB rs) (ζ ^ (3 * n - antiB rs)) := by
  unfold F_root; simp only [antiA_mod, antiB_mod, antiA_sub_mod, antiB_sub_mod]

lemma antiAB_zmod_injective (n : ℕ) :
    Function.Injective (fun rs : AntiIdx n => ((antiA rs : ZMod (3 * n)), (antiB rs : ZMod (3 * n)))) := by
  intro r1 r2 h
  have hA := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congr_arg Prod.fst h)
  have hB := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congr_arg Prod.snd h)
  rw [Nat.mod_eq_of_lt (antiA_lt r1), Nat.mod_eq_of_lt (antiA_lt r2)] at hA
  rw [Nat.mod_eq_of_lt (antiB_lt r1), Nat.mod_eq_of_lt (antiB_lt r2)] at hB
  unfold antiA at hA; unfold antiB at hB
  have := r1.2.2.1; have := r2.2.2.1
  exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private lemma card_filter_anti_eq_le {n : ℕ} (f : AntiIdx n → ℕ) (t : ℕ)
    (hinj : ∀ r1 r2 : AntiIdx n, f r1 = t → f r2 = t → r1.1.1.val = r2.1.1.val → r1.1.2.val = r2.1.2.val) :
    (univ.filter (fun rs : AntiIdx n => f rs = t)).card ≤ n := by
  have hi : Set.InjOn (fun rs : AntiIdx n => rs.1.1) ↑(univ.filter (fun rs => f rs = t)) := by
    intro r1 h1 r2 h2 heq
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at h1 h2
    exact Subtype.ext (Prod.ext heq (Fin.ext (hinj r1 r2 h1 h2 (congr_arg Fin.val heq))))
  calc (univ.filter (fun rs => f rs = t)).card
      = ((univ.filter (fun rs => f rs = t)).image (fun rs => rs.1.1)).card := (card_image_of_injOn hi).symm
    _ ≤ (univ : Finset (Fin n)).card := card_le_card (subset_univ _)
    _ = n := by simp

noncomputable def wval {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (x : R) : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {x} : Ideal R)).factors

private lemma wval_one {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R) :
    wval v (1 : R) = 0 := by
  unfold wval
  rw [Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one,
    Associates.count_zero v.associates_irreducible]

lemma wval_neg {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R) (x : R) :
    wval v (-x) = wval v x := by unfold wval; rw [Ideal.span_singleton_neg]

private lemma wval_of_associated {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x y : R} (h : Associated x y) : wval v x = wval v y := by
  unfold wval; rw [Ideal.span_singleton_eq_span_singleton.mpr h]

lemma wval_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0) :
    wval v (x * y) = wval v x + wval v y := by
  unfold wval
  rw [← Ideal.span_singleton_mul_span_singleton, ← Associates.mk_mul_mk,
    Associates.count_mul (Associates.mk_ne_zero'.mpr hx) (Associates.mk_ne_zero'.mpr hy)
      v.associates_irreducible]

lemma wval_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) (k : ℕ) :
    wval v (x ^ k) = k * wval v x := by
  induction k with
  | zero => simp [wval_one]
  | succ m ih => rw [pow_succ, wval_mul v (pow_ne_zero m hx) hx, ih, add_mul, one_mul]

private lemma wval_finset_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {ι : Type*} (s : Finset ι) (f : ι → R)
    (hf : ∀ i ∈ s, f i ≠ 0) : wval v (∏ i ∈ s, f i) = ∑ i ∈ s, wval v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [wval_one]
  | insert a t ha ih =>
    have hft : ∀ i ∈ t, f i ≠ 0 := fun i hi => hf i (mem_insert_of_mem hi)
    rw [prod_insert ha, sum_insert ha,
      wval_mul v (hf a (mem_insert_self a t)) (prod_ne_zero_iff.mpr hft), ih hft]

lemma le_wval_iff_mem_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) (k : ℕ) :
    k ≤ wval v x ↔ x ∈ v.asIdeal ^ k := by
  unfold wval
  rw [← Associates.prime_pow_dvd_iff_le (Associates.mk_ne_zero'.mpr hx) v.associates_irreducible,
    Associates.le_singleton_iff]

lemma wval_eq_zero_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) : wval v x = 0 ↔ x ∉ v.asIdeal := by
  have h1 := le_wval_iff_mem_pow v hx 1; rw [pow_one] at h1
  exact ⟨fun h0 hm => by have := h1.mpr hm; omega,
    fun hn => by by_contra h; exact hn (h1.mp (Nat.pos_of_ne_zero h))⟩

private lemma wval_eq_zero_of_not_mem {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (h : x ∉ v.asIdeal) : wval v x = 0 :=
  (wval_eq_zero_iff v fun (h0 : x = 0) => h (h0 ▸ v.asIdeal.zero_mem)).mpr h

lemma wval_pos_iff {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) : 0 < wval v x ↔ x ∈ v.asIdeal := by
  have h := wval_eq_zero_iff v hx
  exact ⟨fun hp => by by_contra hn; exact hp.ne' (h.mpr hn),
    fun hm => Nat.pos_of_ne_zero fun h0 => h.mp h0 hm⟩

private lemma wval_le_of_dvd {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x y : R} (hy : y ≠ 0) (hdvd : x ∣ y) : wval v x ≤ wval v y := by
  obtain ⟨z, rfl⟩ := hdvd
  rw [wval_mul v (left_ne_zero_of_mul hy) (right_ne_zero_of_mul hy)]; exact Nat.le_add_right _ _

lemma wval_eq_zero_of_isUnit {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hu : IsUnit x) : wval v x = 0 := by
  have h := wval_le_of_dvd v one_ne_zero hu.dvd; rw [wval_one] at h; omega

private lemma wval_add_eq_left_of_lt {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : wval v x < wval v y) : wval v (x + y) = wval v x := by
  have hxy : x + y ≠ 0 := fun h0 => by
    have := eq_neg_of_add_eq_zero_right h0; rw [this, wval_neg] at hlt; exact lt_irrefl _ hlt
  have h1 : wval v x ≤ wval v (x + y) := (le_wval_iff_mem_pow v hxy _).mpr
    (Ideal.add_mem _ ((le_wval_iff_mem_pow v hx _).mp le_rfl) ((le_wval_iff_mem_pow v hy _).mp hlt.le))
  have h2 : wval v (x + y) ≤ wval v x := by
    by_contra hgt; push Not at hgt; set k := wval v x
    have hmem : x ∈ v.asIdeal ^ (k + 1) := by
      rw [show x = (x + y) + (-y) by ring]
      exact Ideal.add_mem _ ((le_wval_iff_mem_pow v hxy (k + 1)).mp hgt)
        ((le_wval_iff_mem_pow v (neg_ne_zero.mpr hy) (k + 1)).mp (by rw [wval_neg]; exact hlt))
    have := (le_wval_iff_mem_pow v hx (k + 1)).mpr hmem; omega
  exact le_antisymm h2 h1

private lemma wval_sub_eq_right_of_lt {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x y : R} (hx : x ≠ 0) (hy : y ≠ 0)
    (hlt : wval v y < wval v x) : wval v (x - y) = wval v y := by
  rw [sub_eq_add_neg, add_comm]
  have := wval_add_eq_left_of_lt v (neg_ne_zero.mpr hy) hx (by rwa [wval_neg])
  rwa [wval_neg] at this

lemma wval_add_of_mem_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {a r : R} (ha : a ≠ 0)
    (hr : r ∈ v.asIdeal ^ (wval v a + 1)) : wval v (a + r) = wval v a := by
  by_cases h : r = 0
  · simp [h]
  · exact wval_add_eq_left_of_lt v ha h ((le_wval_iff_mem_pow v h _).mpr hr)

lemma add_ne_zero_of_mem_pow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {a r : R} (ha : a ≠ 0)
    (hr : r ∈ v.asIdeal ^ (wval v a + 1)) : a + r ≠ 0 := fun h0 => by
  have hmem : a ∈ v.asIdeal ^ (wval v a + 1) :=
    (eq_neg_of_add_eq_zero_left h0) ▸ (v.asIdeal ^ (wval v a + 1)).neg_mem hr
  have := (le_wval_iff_mem_pow v ha _).mpr hmem; omega

private lemma p_mem_v {K : Type*} [Field K] [NumberField K]
    (p : ℕ) (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    (p : 𝓞 K) ∈ v.asIdeal := by
  have h : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
  rw [Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal)] at h
  simpa [Ideal.mem_comap] using h

private lemma wval_p_pos {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] : 0 < wval v (p : 𝓞 K) :=
  (wval_pos_iff v (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mpr (p_mem_v p v)

private lemma algMap_O_inj {K : Type*} [Field K] [NumberField K] (K₀ : IntermediateField ℚ K) :
    Function.Injective (algebraMap (𝓞 K₀) (𝓞 K)) := fun x y h => by
  have hc : ∀ a : 𝓞 K₀, algebraMap (𝓞 K) K (algebraMap (𝓞 K₀) (𝓞 K) a) =
      algebraMap K₀ K (algebraMap (𝓞 K₀) K₀ a) := fun a => by
    rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq,
      ← IsScalarTower.algebraMap_eq]
  have hK := congr_arg (algebraMap (𝓞 K) K) h
  rw [hc, hc] at hK
  exact NumberField.RingOfIntegers.coe_injective ((algebraMap K₀ K).injective hK)

private lemma exists_coprime_factor {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) {x : R} (hx : x ≠ 0) :
    ∃ (I : Ideal R) (z : R), Ideal.span {x} = v.asIdeal ^ wval v x * I ∧ z ∈ I ∧ z ∉ v.asIdeal := by
  set k := wval v x
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr
    ((Ideal.span_singleton_le_iff_mem _).mpr ((le_wval_iff_mem_pow v hx k).mp le_rfl))
  have hnot : ¬ I ≤ v.asIdeal := fun hle => by
    have h1 : v.asIdeal ^ (k + 1) ∣ Ideal.span {x} := by
      rw [pow_succ, hI]; exact mul_dvd_mul_left _ (Ideal.dvd_iff_le.mpr hle)
    have := (le_wval_iff_mem_pow v hx (k + 1)).mpr
      ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp h1)); omega
  obtain ⟨z, hzI, hzv⟩ := SetLike.not_le_iff_exists.mp hnot
  exact ⟨I, z, hI, hzI, hzv⟩

private lemma comap_spec {K : Type*} [Field K] [NumberField K] (K₀ : IntermediateField ℚ K)
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ v₀ : HeightOneSpectrum (𝓞 K₀),
      v₀.asIdeal = v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K)) ∧
      v₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  let P₀ := v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K))
  have hover : P₀.LiesOver (Ideal.span {(p : ℤ)}) := by
    rw [Ideal.liesOver_iff]
    change Ideal.span {(p : ℤ)} = P₀.comap (algebraMap ℤ (𝓞 K₀))
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq ℤ (𝓞 K₀) (𝓞 K)]
    exact Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal)
  have hne : P₀ ≠ ⊥ := fun hb => by
    have h : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [hover.over] at h
    have hp0 : (p : 𝓞 K₀) ∈ P₀ := by simpa [Ideal.mem_comap] using h
    rw [hb, Ideal.mem_bot] at hp0; exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp0
  exact ⟨⟨P₀, Ideal.IsPrime.comap _, hne⟩, rfl, hover⟩

private lemma wval_map_eq_of_fixes {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) (σ : R ≃+* R)
    (hfix : Ideal.map (σ : R →+* R) v.asIdeal = v.asIdeal) (x : R) :
    wval v (σ x) = wval v x := by
  by_cases hx : x = 0
  · simp [hx]
  · have hσx : σ x ≠ 0 := by simpa using hx
    have hpow : ∀ k, σ x ∈ v.asIdeal ^ k ↔ x ∈ v.asIdeal ^ k := fun k => by
      have hm : Ideal.map (σ : R →+* R) (v.asIdeal ^ k) = v.asIdeal ^ k := by rw [Ideal.map_pow, hfix]
      conv_lhs => rw [← hm]
      exact ⟨fun h => by
        obtain ⟨y, hy, hyx⟩ := (Ideal.mem_map_iff_of_surjective _ σ.surjective).mp h
        rwa [σ.injective hyx] at hy, Ideal.mem_map_of_mem _⟩
    exact le_antisymm
      ((le_wval_iff_mem_pow v hx _).mpr ((hpow _).mp ((le_wval_iff_mem_pow v hσx _).mp le_rfl)))
      ((le_wval_iff_mem_pow v hσx _).mpr ((hpow _).mpr ((le_wval_iff_mem_pow v hx _).mp le_rfl)))

private lemma norm_int_eq_prod_gal {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K] (α : 𝓞 K) :
    (Algebra.norm ℤ α : 𝓞 K) = ∏ σ : Gal(K/ℚ), galRestrict ℤ ℚ K (𝓞 K) σ α := by
  apply NumberField.RingOfIntegers.coe_injective
  simp only [map_prod, map_intCast, algebraMap_galRestrict_apply]
  have hq : ((Algebra.norm ℤ α : ℤ) : ℚ) = Algebra.norm ℚ (α : K) := Algebra.coe_norm_int α
  have hk : ((Algebra.norm ℤ α : ℤ) : K) = algebraMap ℚ K (Algebra.norm ℚ (α : K)) := by rw [← hq]; simp
  rw [hk, Algebra.norm_eq_prod_automorphisms]

private lemma pow_mul_inv_mod {R : Type*} [Monoid R] {z : R} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) (k : ℕ) :
    z ^ k * z ^ ((m - k % m) % m) = 1 := by
  have h1 : z ^ k = z ^ (k % m) := by
    conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hz, one_pow, one_mul]
  rw [h1, ← pow_add]
  by_cases hk : k % m = 0
  · simp [hk]
  · rw [Nat.mod_eq_of_lt (Nat.sub_lt hm (Nat.pos_of_ne_zero hk)),
      Nat.add_sub_of_le (Nat.mod_lt k hm).le, hz]

private lemma pow_add_neg_zmod {R : Type*} [Monoid R] {z : R} {m : ℕ} [NeZero m]
    (hz : z ^ m = 1) (u : ZMod m) : z ^ u.val * z ^ (-u).val = 1 := by
  rw [← pow_add]
  have hd : (u.val + (-u).val) % m = 0 :=
    Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ m).mp (by simp))
  rw [← Nat.div_add_mod (u.val + (-u).val) m, hd, add_zero, pow_mul, hz, one_pow]

private lemma padic_log_bound {p M d : ℕ} [hp : Fact p.Prime] (hM : 0 < M) (hle : M ≤ 9 ^ d) :
    (padicValNat p M : ℝ) * Real.log (p : ℝ) ≤ (d : ℝ) * Real.log 9 := by
  have h1 : ((p ^ padicValNat p M : ℕ) : ℝ) ≤ ((9 ^ d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.le_of_dvd hM pow_padicValNat_dvd).trans hle
  have hlog := Real.log_le_log (by exact_mod_cast pow_pos hp.out.pos _) h1
  push_cast at hlog; rwa [Real.log_pow, Real.log_pow] at hlog

lemma wval_natCast_eq {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {m : ℕ} (hm : m ≠ 0) :
    wval v (m : 𝓞 K) = wval v (p : 𝓞 K) * padicValNat p m := by
  set k := padicValNat p m
  obtain ⟨q, hq⟩ := (pow_padicValNat_dvd : p ^ k ∣ m)
  have hq0 : q ≠ 0 := fun h0 => by rw [h0, mul_zero] at hq; exact hm hq
  have hqnd : ¬ p ∣ q := fun ⟨r, hr⟩ => by
    have hpow : p ^ (k + 1) ∣ m := ⟨r, by rw [hq, hr, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le hm).mp hpow; omega
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hq_nm : (q : 𝓞 K) ∉ v.asIdeal := fun hmem => by
    have hcom : (q : ℤ) ∈ Ideal.under ℤ v.asIdeal := by simpa [Ideal.under, Ideal.mem_comap] using hmem
    rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal),
      Ideal.mem_span_singleton] at hcom
    exact hqnd (Int.ofNat_dvd.mp hcom)
  have hc : (m : 𝓞 K) = (p : 𝓞 K) ^ k * (q : 𝓞 K) := by rw [hq]; push_cast; rfl
  rw [hc, wval_mul v (pow_ne_zero _ hp0) (Nat.cast_ne_zero.mpr hq0), wval_pow v hp0,
    (wval_eq_zero_iff v (Nat.cast_ne_zero.mpr hq0)).mpr hq_nm, add_zero, mul_comm]

lemma wval_intCast_eq {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {z : ℤ} (hz : z ≠ 0) :
    wval v (z : 𝓞 K) = wval v (p : 𝓞 K) * padicValNat p z.natAbs := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]; rw [Int.cast_natCast]
    exact wval_natCast_eq p v (Int.natAbs_ne_zero.mpr hz)
  · conv_lhs => rw [h]; rw [Int.cast_neg, Int.cast_natCast, wval_neg]
    exact wval_natCast_eq p v (Int.natAbs_ne_zero.mpr hz)

lemma wval_p_eq_ramificationIdx {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    wval v (p : 𝓞 K) = Ideal.ramificationIdx v.asIdeal ℤ := by
  have hmap : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) = Ideal.span {(p : 𝓞 K)} := by
    rw [Ideal.map_span, Set.image_singleton]; simp
  have hne : Ideal.map (algebraMap ℤ (𝓞 K)) (Ideal.span {(p : ℤ)}) ≠ ⊥ := by
    rw [hmap]; simp [hp.out.ne_zero]
  rw [Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity (Ideal.span {(p : ℤ)}) v.asIdeal hne, hmap]
  have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  symm; refine multiplicity_eq_of_dvd_of_not_dvd
    (Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr ((le_wval_iff_mem_pow v hp0 _).mp le_rfl)))
    (fun hd => by
      have := (le_wval_iff_mem_pow v hp0 _).mpr ((Ideal.span_singleton_le_iff_mem _).mp (Ideal.dvd_iff_le.mp hd))
      omega)

lemma exists_heightOneSpectrum_liesOver {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] :
    ∃ v : HeightOneSpectrum (𝓞 K), v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := by
  have : (Ideal.span {(p : ℤ)}).IsMaximal := Int.ideal_span_isMaximal_of_prime p
  obtain ⟨P, hPm, hPo⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (Ideal.span {(p : ℤ)}) (S := 𝓞 K)
  have hne : P ≠ ⊥ := fun hb => by
    have h : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [hPo.over] at h
    have hp0 : (p : 𝓞 K) ∈ P := by simpa [Ideal.mem_comap] using h
    rw [hb, Ideal.mem_bot] at hp0; exact Nat.cast_ne_zero.mpr hp.out.ne_zero hp0
  exact ⟨⟨P, hPm.isPrime, hne⟩, hPo⟩

lemma charP_quotient_of_liesOver {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] : CharP (𝓞 K ⧸ v.asIdeal) p := by
  have := v.isMaximal
  exact (CharP.charP_iff_prime_eq_zero hp.out).mpr ((Ideal.Quotient.eq_zero_iff_mem).mpr (p_mem_v p v))

lemma exists_ringHom_to_algClosure {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ ι : (𝓞 K ⧸ v.asIdeal) →+* AlgebraicClosure (ZMod p), Function.Injective ι := by
  have := v.isMaximal
  let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  have := charP_quotient_of_liesOver p v
  let : Algebra (ZMod p) (𝓞 K ⧸ v.asIdeal) := ZMod.algebra _ p
  have : Module.Finite (ZMod p) (𝓞 K ⧸ v.asIdeal) := Module.Finite.of_finite
  have : Algebra.IsAlgebraic (ZMod p) (𝓞 K ⧸ v.asIdeal) := Algebra.IsAlgebraic.of_finite _ _
  let φ : (𝓞 K ⧸ v.asIdeal) →ₐ[ZMod p] AlgebraicClosure (ZMod p) := IsAlgClosed.lift
  exact ⟨φ.toRingHom, φ.toRingHom.injective⟩

private lemma mk_eq_one_of_pow_prime_pow {K : Type*} [Field K] [NumberField K]
    (p a : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {ξ : 𝓞 K} (hξ : ξ ^ (p ^ a) = 1) :
    Ideal.Quotient.mk v.asIdeal ξ = 1 := by
  have := v.isMaximal
  have := charP_quotient_of_liesOver p v
  have hchar : ∀ (r : ℕ) (x y : 𝓞 K ⧸ v.asIdeal), (x - y) ^ (p ^ r) = x ^ (p ^ r) - y ^ (p ^ r) := by
    intro r; induction r with
    | zero => intro x y; simp
    | succ j ih =>
      intro x y; rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, sub_eq_add_neg, add_pow_char]
      have hneg : ∀ u : 𝓞 K ⧸ v.asIdeal, (-u) ^ p = -(u ^ p) := fun u => by
        by_cases h2 : p = 2
        · subst h2; rw [neg_sq]
          have h20 : (2 : 𝓞 K ⧸ v.asIdeal) = 0 := CharP.cast_eq_zero _ 2
          have : u ^ 2 + u ^ 2 = 0 := by rw [← two_mul, h20, zero_mul]
          exact eq_neg_of_add_eq_zero_left this
        · exact (hp.out.odd_of_ne_two h2).neg_pow u
      rw [hneg, ← sub_eq_add_neg]
  have h0 : (Ideal.Quotient.mk v.asIdeal ξ - 1) ^ (p ^ a) = 0 := by
    rw [hchar, one_pow, ← map_pow, hξ, map_one, sub_self]
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero h0)

private lemma totient_mul_wval_one_sub_prime_pow {K : Type*} [Field K] [NumberField K]
    (p b : ℕ) [hp : Fact p.Prime] (hb : 1 ≤ b)
    (v : HeightOneSpectrum (𝓞 K)) {η : 𝓞 K} (hη : IsPrimitiveRoot η (p ^ b)) :
    Nat.totient (p ^ b) * wval v (1 - η) = wval v (p : 𝓞 K) := by
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hprod : (p : 𝓞 K) = ∏ t ∈ primitiveRoots (p ^ (k + 1)) (𝓞 K), (1 - t) := by
    rw [← eval_one_cyclotomic_prime_pow k, cyclotomic_eq_prod_X_sub_primitiveRoots hη, eval_prod]
    simp
  have hne : ∀ t ∈ primitiveRoots (p ^ (k + 1)) (𝓞 K), (1 : 𝓞 K) - t ≠ 0 := fun t ht h0 => by
    have hpt := isPrimitiveRoot_of_mem_primitiveRoots ht
    rw [(sub_eq_zero.mp h0).symm] at hpt
    have h1 : p ^ (k + 1) = 1 := hpt.unique IsPrimitiveRoot.one
    have h2 : 1 < p ^ (k + 1) := one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero k); omega
  have hassoc : ∀ t ∈ primitiveRoots (p ^ (k + 1)) (𝓞 K), wval v (1 - t) = wval v (1 - η) := fun t ht => by
    obtain ⟨i, -, hi, hti⟩ := hη.isPrimitiveRoot_iff.mp (isPrimitiveRoot_of_mem_primitiveRoots ht)
    have ha := hη.associated_sub_one_pow_sub_one_of_coprime hi
    rw [hti] at ha
    exact wval_of_associated v (by simpa [neg_sub] using ha.symm.neg_left.neg_right)
  rw [hprod, wval_finset_prod v _ _ hne, sum_congr rfl hassoc, sum_const, smul_eq_mul, hη.card_primitiveRoots]

lemma totient_mul_wval_sub_one_prime_pow {K : Type*} [Field K] [NumberField K]
    (p b : ℕ) [hp : Fact p.Prime] (hb : 1 ≤ b)
    (v : HeightOneSpectrum (𝓞 K)) {η : 𝓞 K} (hη : IsPrimitiveRoot η (p ^ b)) :
    Nat.totient (p ^ b) * wval v (η - 1) = wval v (p : 𝓞 K) := by
  have := totient_mul_wval_one_sub_prime_pow p b hb v hη
  rwa [show (1 : 𝓞 K) - η = -(η - 1) by ring, wval_neg] at this

lemma wval_eq_e_mul_of_unramified_sub {K : Type*} [Field K] [NumberField K]
    (K₀ : IntermediateField ℚ K) (p m : ℕ) [hp : Fact p.Prime] [NeZero m]
    [IsCyclotomicExtension {m} ℚ K₀] (hpm : ¬ p ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ (v₀ : HeightOneSpectrum (𝓞 K₀)),
      v₀.asIdeal = v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K)) ∧
      v₀.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ∧
      wval v₀ (p : 𝓞 K₀) = 1 ∧
      ∀ x : 𝓞 K₀, x ≠ 0 → wval v (algebraMap (𝓞 K₀) (𝓞 K) x) = wval v (p : 𝓞 K) * wval v₀ x := by
  obtain ⟨v₀, hv₀, hover⟩ := comap_spec K₀ p v
  have := hover
  have hwp0 : wval v₀ (p : 𝓞 K₀) = 1 := by
    rw [wval_p_eq_ramificationIdx p v₀, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K₀ v₀.asIdeal hpm]
  refine ⟨v₀, hv₀, hover, hwp0, ?_⟩
  let f := algebraMap (𝓞 K₀) (𝓞 K)
  have hfinj : Function.Injective f := algMap_O_inj K₀
  have hp0 : (p : 𝓞 K₀) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have hpK0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  obtain ⟨J, y, hJ, hyJ, hyv₀⟩ := exists_coprime_factor v₀ hp0
  rw [hwp0, pow_one] at hJ
  have hyv : f y ∉ v.asIdeal := by rwa [hv₀] at hyv₀
  have hy0 : f y ≠ 0 := fun h => hyv (h ▸ v.asIdeal.zero_mem)
  have hwy : wval v (f y) = 0 := (wval_eq_zero_iff v hy0).mpr hyv
  intro x hx
  set k := wval v₀ x
  obtain ⟨I, z, hI, hzI, hzv₀⟩ := exists_coprime_factor v₀ hx
  have hzv : f z ∉ v.asIdeal := by rwa [hv₀] at hzv₀
  have hz0 : f z ≠ 0 := fun h => hzv (h ▸ v.asIdeal.zero_mem)
  have hwz : wval v (f z) = 0 := (wval_eq_zero_iff v hz0).mpr hzv
  have hxK : f x ≠ 0 := fun h => hx (hfinj (by simpa using h))
  have h1 : (p : 𝓞 K) ^ k ∣ f x * (f y) ^ k := by
    have hd : (p : 𝓞 K₀) ^ k ∣ x * y ^ k := by
      rw [← Ideal.mem_span_singleton, ← Ideal.span_singleton_pow, hJ, mul_pow]
      exact Ideal.mul_mem_mul ((le_wval_iff_mem_pow v₀ hx k).mp le_rfl) (Ideal.pow_mem_pow hyJ k)
    obtain ⟨t, ht⟩ := hd; exact ⟨f t, by simpa [map_mul, map_pow] using congr_arg f ht⟩
  have h2 : f x ∣ (p : 𝓞 K) ^ k * f z := by
    have hd : x ∣ (p : 𝓞 K₀) ^ k * z := by
      rw [← Ideal.mem_span_singleton, hI]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (p_mem_v p v₀) k) hzI
    obtain ⟨t, ht⟩ := hd; exact ⟨f t, by simpa [map_mul, map_pow] using congr_arg f ht⟩
  have hge := wval_le_of_dvd v (mul_ne_zero hxK (pow_ne_zero k hy0)) h1
  rw [wval_pow v hpK0, wval_mul v hxK (pow_ne_zero k hy0), wval_pow v hy0, hwy, mul_zero, add_zero] at hge
  have hle := wval_le_of_dvd v (mul_ne_zero (pow_ne_zero k hpK0) hz0) h2
  rw [wval_mul v (pow_ne_zero k hpK0) hz0, wval_pow v hpK0, hwz, add_zero] at hle
  rw [mul_comm]; exact le_antisymm hle hge

private lemma complex_F_laurent_pos_le_nine {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1)
    (hne : z ≠ 1 ∨ w ≠ 1) :
    ∃ r : ℝ, F_laurent z z⁻¹ w w⁻¹ = (r : ℂ) ∧ 0 < r ∧ r ≤ 9 := by
  have hst : ∀ u : ℂ, ‖u‖ = 1 → u⁻¹ = star u := fun u hu => by
    rw [Complex.star_def, Complex.inv_def, Complex.normSq_eq_norm_sq, hu, one_pow, inv_one,
      Complex.ofReal_one, mul_one]
  have hnorm : ∀ u : ℂ, ((‖u‖ : ℝ) : ℂ) ^ 2 = u * star u := fun u => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz; norm_num at hz
  have hw0 : w ≠ 0 := fun h => by rw [h, norm_zero] at hw; norm_num at hw
  have hsq : F_laurent z z⁻¹ w w⁻¹ = (((‖1 - z‖ ^ 2 + ‖1 - w‖ ^ 2 + ‖1 - z * w‖ ^ 2 : ℝ) : ℂ)) := by
    push_cast; rw [hnorm, hnorm, hnorm]
    simp only [star_sub, star_one, star_mul', ← hst z hz, ← hst w hw]
    unfold F_laurent; field_simp [hz0, hw0]; ring
  have h9 : F_laurent z z⁻¹ w w⁻¹ = ((9 - ‖1 + z + z * w‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; rw [hnorm]
    simp only [star_add, star_one, star_mul', ← hst z hz, ← hst w hw]
    unfold F_laurent; field_simp [hz0, hw0]; ring
  refine ⟨_, hsq, ?_, ?_⟩
  · rcases hne with h | h
    · have : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)); positivity
    · have : 0 < ‖1 - w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr h.symm)); positivity
  · have hre := Complex.ofReal_injective (hsq.symm.trans h9)
    linarith [sq_nonneg ‖1 + z + z * w‖]

lemma F_laurent_roots_norm_bound {K : Type*} [Field K] [NumberField K]
    (m : ℕ) [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (i j : ℕ) (hij : ¬ (m ∣ i ∧ m ∣ j)) :
    let ζi : 𝓞 K := hζ.toInteger
    let α : 𝓞 K := F_laurent (ζi ^ i) (ζi ^ ((m - i % m) % m))
      (ζi ^ j) (ζi ^ ((m - j % m) % m))
    α ≠ 0 ∧ 0 < Algebra.norm ℤ α ∧ Algebra.norm ℤ α ≤ 9 ^ Nat.totient m := by
  intro ζi α
  have hm : 0 < m := NeZero.pos m
  have hζi_pow : ζi ^ m = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hinv := pow_mul_inv_mod hm hζi_pow
  have h_emb : ∀ φ : K →+* ℂ, ∃ r : ℝ, φ (α : K) = (r : ℂ) ∧ 0 < r ∧ r ≤ 9 := fun φ => by
    have hφζ := hζ.map_of_injective φ.injective
    have hn1 : ∀ k : ℕ, ‖φ ζ ^ k‖ = 1 := fun k =>
      (pow_eq_one_iff_of_nonneg (norm_nonneg _) hm.ne').mp
        (by rw [← norm_pow, ← pow_mul, mul_comm, pow_mul, hφζ.pow_eq_one, one_pow, norm_one])
    have hne : φ ζ ^ i ≠ 1 ∨ φ ζ ^ j ≠ 1 := by
      by_contra h; push Not at h
      exact hij ⟨hφζ.dvd_of_pow_eq_one i h.1, hφζ.dvd_of_pow_eq_one j h.2⟩
    let ψ : 𝓞 K →+* ℂ := φ.comp (algebraMap (𝓞 K) K)
    have hcoe : (ζi : K) = ζ := hζ.coe_toInteger
    have hψζ : ψ ζi = φ ζ := by change φ (ζi : K) = φ ζ; rw [hcoe]
    have hpi : ∀ k, ψ (ζi ^ ((m - k % m) % m)) = (φ ζ ^ k)⁻¹ := fun k =>
      eq_inv_of_mul_eq_one_right (by simpa [map_mul, map_pow, hψζ] using congr_arg ψ (hinv k))
    have hαm : φ (α : K) = F_laurent (φ ζ ^ i) (φ ζ ^ i)⁻¹ (φ ζ ^ j) (φ ζ ^ j)⁻¹ := by
      change ψ α = _
      simp only [α, F_laurent, map_sub, map_mul, map_pow, map_ofNat, hpi, hψζ]
    rw [hαm]; exact complex_F_laurent_pos_le_nine (hn1 i) (hn1 j) hne
  obtain ⟨φ₀⟩ := NumberField.Embeddings.instNonemptyRingHom K ℂ
  have hα_ne : α ≠ 0 := fun h0 => by
    obtain ⟨r, hr, hrp, _⟩ := h_emb φ₀
    rw [h0] at hr; simp only [map_zero] at hr
    linarith [Complex.ofReal_injective hr.symm]
  have hnorm_eq : ((Algebra.norm ℤ α : ℤ) : ℂ) = ∏ φ : K →+* ℂ, φ (α : K) := by
    have hc : ((Algebra.norm ℤ α : ℤ) : ℂ) = algebraMap ℚ ℂ (Algebra.norm ℚ (α : K)) := by
      rw [← Algebra.coe_norm_int α]; simp
    rw [hc, Algebra.norm_eq_prod_embeddings ℚ ℂ (α : K)]
    exact Fintype.prod_equiv ⟨AlgHom.toRingHom, RingHom.toRatAlgHom, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  choose r hr hr_pos hr_le using h_emb
  have hprod : (Algebra.norm ℤ α : ℝ) = ∏ φ : K →+* ℂ, r φ := Complex.ofReal_injective (by
    rw [Complex.ofReal_intCast, hnorm_eq, Complex.ofReal_prod]; exact prod_congr rfl fun φ _ => hr φ)
  have hle_R : (Algebra.norm ℤ α : ℝ) ≤ (9 : ℝ) ^ Nat.totient m := by
    rw [hprod, ← IsCyclotomicExtension.finrank K (cyclotomic.irreducible_rat hm),
      ← NumberField.Embeddings.card K ℂ, ← card_univ, ← prod_const]
    exact prod_le_prod (fun φ _ => (hr_pos φ).le) (fun φ _ => hr_le φ)
  exact ⟨hα_ne, by exact_mod_cast (hprod ▸ prod_pos fun φ _ => hr_pos φ), by exact_mod_cast hle_R⟩

private lemma frob_gal_spec {K : Type*} [Field K] [NumberField K]
    (p m : ℕ) [hp : Fact p.Prime] [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (hpm : ¬ p ∣ m) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] {ζ : K} (hζ : IsPrimitiveRoot ζ m) :
    haveI : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
    ∃ σ_p : Gal(K/ℚ), orderOf σ_p = orderOf (p : ZMod m) ∧
      galRestrict ℤ ℚ K (𝓞 K) σ_p hζ.toInteger = hζ.toInteger ^ p ∧
      ∀ x : 𝓞 K, wval v (galRestrict ℤ ℚ K (𝓞 K) σ_p x) = wval v x := by
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have hcop : Nat.Coprime p m := hp.out.coprime_iff_not_dvd.mpr hpm
  let eGal := IsCyclotomicExtension.autEquivPow K (cyclotomic.irreducible_rat (NeZero.pos m))
  let u_p : (ZMod m)ˣ := ZMod.unitOfCoprime p hcop
  let σ_p : Gal(K/ℚ) := eGal.symm u_p
  let ζ₀ : K := IsCyclotomicExtension.zeta m ℚ K
  have hζ₀ : IsPrimitiveRoot ζ₀ m := IsCyclotomicExtension.zeta_spec m ℚ K
  have hσ_ζ₀ : σ_p ζ₀ = ζ₀ ^ p := by
    have hval : (hζ₀.autToPow ℚ σ_p : ZMod m) = (p : ZMod m) := by
      change ((eGal σ_p : (ZMod m)ˣ) : ZMod m) = _
      rw [eGal.apply_symm_apply u_p]; exact ZMod.coe_unitOfCoprime p hcop
    have hpm' : ∀ k, ζ₀ ^ k = ζ₀ ^ (k % m) := fun k => by
      conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hζ₀.pow_eq_one, one_pow, one_mul]
    rw [(hζ₀.autToPow_spec ℚ σ_p).symm, hpm', hpm' p, hval, ZMod.val_natCast, Nat.mod_mod]
  let restrict := galRestrict ℤ ℚ K (𝓞 K)
  let σ_int : 𝓞 K ≃+* 𝓞 K := (restrict σ_p).toRingEquiv
  have hcoe₀ : algebraMap (𝓞 K) K hζ₀.toInteger = ζ₀ := hζ₀.coe_toInteger
  have hσ₀ : σ_int hζ₀.toInteger = hζ₀.toInteger ^ p := by
    apply NumberField.RingOfIntegers.coe_injective
    change algebraMap (𝓞 K) K (restrict σ_p hζ₀.toInteger) = algebraMap (𝓞 K) K (hζ₀.toInteger ^ p)
    rw [algebraMap_galRestrict_apply, map_pow, hcoe₀, hσ_ζ₀]
  obtain ⟨i, -, -, hi⟩ := hζ₀.isPrimitiveRoot_iff.mp hζ
  have hcoeζ : algebraMap (𝓞 K) K hζ.toInteger = ζ := hζ.coe_toInteger
  have hζ_eq : hζ.toInteger = hζ₀.toInteger ^ i := NumberField.RingOfIntegers.coe_injective (by
    rw [map_pow, hcoeζ, hcoe₀, hi])
  have hσζ : restrict σ_p hζ.toInteger = hζ.toInteger ^ p := by
    change σ_int hζ.toInteger = _
    rw [hζ_eq, map_pow, hσ₀, ← pow_mul, mul_comm, pow_mul]
  have := v.isMaximal
  have := charP_quotient_of_liesOver p v
  have hmod : ∀ x : 𝓞 K, Ideal.Quotient.mk v.asIdeal (σ_int x) = (Ideal.Quotient.mk v.asIdeal x) ^ p := by
    let f₁ : 𝓞 K →ₐ[ℤ] (𝓞 K ⧸ v.asIdeal) := (Ideal.Quotient.mkₐ ℤ v.asIdeal).comp (restrict σ_p).toAlgHom
    let f₂ : 𝓞 K →ₐ[ℤ] (𝓞 K ⧸ v.asIdeal) :=
      { (frobenius (𝓞 K ⧸ v.asIdeal) p).comp (Ideal.Quotient.mk v.asIdeal) with
        commutes' := fun z => by
          change (z : 𝓞 K ⧸ v.asIdeal) ^ p = z
          have hzn : ∀ n : ℕ, (n : 𝓞 K ⧸ v.asIdeal) ^ p = n := fun n => by
            induction n with
            | zero => simp [zero_pow hp.out.ne_zero]
            | succ k ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]
          rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
          · simpa using hzn n
          · push_cast
            by_cases hp2 : p = 2
            · subst hp2
              have h20 : (2 : 𝓞 K ⧸ v.asIdeal) = 0 := CharP.cast_eq_zero _ 2
              have hneg : -(n : 𝓞 K ⧸ v.asIdeal) = n := by
                have : (n : 𝓞 K ⧸ v.asIdeal) + n = 0 := by rw [← two_mul, h20, zero_mul]
                exact (eq_neg_of_add_eq_zero_left this).symm
              rw [hneg, hzn n]
            · rw [(hp.out.odd_of_ne_two hp2).neg_pow, hzn n] }
    intro x
    have hx : x ∈ Algebra.adjoin ℤ {hζ₀.toInteger} := by
      rw [IsCyclotomicExtension.Rat.adjoin_singleton_eq_top hζ₀]; trivial
    change f₁ x = f₂ x
    refine Algebra.adjoin_induction ?_ (fun r => by rw [AlgHom.commutes, AlgHom.commutes])
      (fun _ _ _ _ ha hb => by rw [map_add, map_add, ha, hb])
      (fun _ _ _ _ ha hb => by rw [map_mul, map_mul, ha, hb]) hx
    rintro _ rfl
    change Ideal.Quotient.mk v.asIdeal (σ_int hζ₀.toInteger) = (Ideal.Quotient.mk v.asIdeal hζ₀.toInteger) ^ p
    rw [hσ₀, map_pow]
  have hσ_v : Ideal.map (σ_int : 𝓞 K →+* 𝓞 K) v.asIdeal = v.asIdeal :=
    (Ideal.map_isMaximal_of_equiv σ_int).eq_of_le v.isPrime.ne_top (Ideal.map_le_iff_le_comap.mpr fun x hx => by
      change σ_int x ∈ v.asIdeal
      rw [← Ideal.Quotient.eq_zero_iff_mem, hmod, Ideal.Quotient.eq_zero_iff_mem.mpr hx, zero_pow hp.out.ne_zero])
  have hord : orderOf σ_p = orderOf (p : ZMod m) := by
    rw [← MulEquiv.orderOf_eq eGal σ_p]; simp only [σ_p, eGal.apply_symm_apply]
    rw [← ZMod.coe_unitOfCoprime p hcop, ← orderOf_injective (Units.coeHom (ZMod m)) Units.coeHom_injective u_p]; rfl
  exact ⟨σ_p, hord, hσζ, wval_map_eq_of_fixes v σ_int hσ_v⟩

lemma unramified_wval_mul_log_le {K : Type*} [Field K] [NumberField K]
    (p m : ℕ) [hp : Fact p.Prime] [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (hpm : ¬ p ∣ m) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (i j : ℕ) (hij : ¬ (m ∣ i ∧ m ∣ j)) :
    let ζi : 𝓞 K := hζ.toInteger
    let α : 𝓞 K := F_laurent (ζi ^ i) (ζi ^ ((m - i % m) % m))
      (ζi ^ j) (ζi ^ ((m - j % m) % m))
    (wval v α : ℝ) * Real.log (p : ℝ) ≤
      (Nat.totient m : ℝ) / (orderOf (p : ZMod m) : ℝ) * Real.log 9 := by
  intro ζi α
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {m} ℚ K
  have hwp : wval v (p : 𝓞 K) = 1 := by
    rw [wval_p_eq_ramificationIdx p v, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K v.asIdeal hpm]
  obtain ⟨hα_ne, hnorm_pos, hnorm_le⟩ := F_laurent_roots_norm_bound m hζ i j hij
  obtain ⟨σ_p, hord, -, hσw⟩ := frob_gal_spec p m hpm v hζ
  let restrict := galRestrict ℤ ℚ K (𝓞 K)
  have hpow_w : ∀ (k : ℕ) (x : 𝓞 K), wval v (restrict (σ_p ^ k) x) = wval v x := fun k => by
    induction k with
    | zero => intro x; simp
    | succ k ih => intro x; rw [pow_succ', map_mul, AlgEquiv.mul_apply]; exact (hσw _).trans (ih x)
  let D : Subgroup Gal(K/ℚ) := Subgroup.zpowers σ_p
  have hD_w : ∀ τ ∈ D, wval v (restrict τ α) = wval v α := by
    rintro τ hτ; obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hτ
    rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
    · simpa using hpow_w k α
    · have h1 := hpow_w k (restrict (σ_p ^ (-(k : ℤ))) α)
      rw [← AlgEquiv.mul_apply, ← map_mul, ← zpow_natCast, ← zpow_add, add_neg_cancel,
        zpow_zero, map_one, AlgEquiv.one_apply] at h1
      exact h1.symm
  have hcard_D : (univ.filter (fun τ : Gal(K/ℚ) => τ ∈ D)).card = orderOf (p : ZMod m) := by
    rw [← hord, ← Nat.card_zpowers, Nat.card_eq_fintype_card, Fintype.card_subtype]
  set M := (Algebra.norm ℤ α).natAbs
  have hsum : padicValNat p M = ∑ σ : Gal(K/ℚ), wval v (restrict σ α) := by
    have h1 := wval_intCast_eq p v (ne_of_gt hnorm_pos)
    rw [hwp, one_mul, norm_int_eq_prod_gal,
      wval_finset_prod v univ _ fun σ _ h0 => hα_ne ((restrict σ).injective (by simpa using h0))] at h1
    exact h1.symm
  have hD_le : orderOf (p : ZMod m) * wval v α ≤ padicValNat p M := by
    rw [hsum, ← hcard_D, ← smul_eq_mul, ← sum_const]
    exact (sum_congr rfl fun τ hτ => (hD_w τ (mem_filter.mp hτ).2).symm).le.trans
      (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  have hM_le : M ≤ 9 ^ Nat.totient m := by
    have : (M : ℤ) = Algebra.norm ℤ α := Int.natAbs_of_nonneg hnorm_pos.le
    exact_mod_cast (this.le.trans hnorm_le)
  have hlog := padic_log_bound (p := p) (Int.natAbs_pos.mpr (ne_of_gt hnorm_pos)) hM_le
  have hord_pos : (0 : ℝ) < orderOf (p : ZMod m) := by exact_mod_cast (hord ▸ orderOf_pos σ_p)
  rw [div_mul_eq_mul_div, le_div_iff₀ hord_pos]
  calc (wval v α : ℝ) * Real.log p * orderOf (p : ZMod m)
      = ((orderOf (p : ZMod m) * wval v α : ℕ) : ℝ) * Real.log p := by push_cast; ring
    _ ≤ (padicValNat p M : ℝ) * Real.log p :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hD_le) (Real.log_nonneg (by exact_mod_cast hp.out.one_lt.le))
    _ ≤ (Nat.totient m : ℝ) * Real.log 9 := hlog

private lemma one_sub_root_not_mem_of_not_dvd {K : Type*} [Field K] [NumberField K]
    (p m : ℕ) [Fact p.Prime] (hm : 0 < m) (hpm : ¬ p ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {ω : 𝓞 K} (hω : IsPrimitiveRoot ω m) {k : ℕ} (hk0 : 0 < k) (hkm : k < m) :
    1 - ω ^ k ∉ v.asIdeal := by
  have hprod_poly : (X : Polynomial (𝓞 K)) ^ m - 1 = ∏ j ∈ range m, (X - C (ω ^ j)) := by
    have hK := hω.map_of_injective (NumberField.RingOfIntegers.coe_injective (K := K))
    apply Polynomial.map_injective (algebraMap (𝓞 K) K) NumberField.RingOfIntegers.coe_injective
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
      Polynomial.map_prod, Polynomial.map_C]
    have hsep : (∏ j ∈ range m, (X - C ((ω : K) ^ j))) ∣ (X : Polynomial K) ^ m - 1 :=
      prod_dvd_of_coprime (fun i hi j hj hij => isCoprime_X_sub_C_of_isUnit_sub
        (IsUnit.mk0 _ fun h0 => hij (hK.injOn_pow hi hj (sub_eq_zero.mp h0))))
        (fun j _ => by
          rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one,
            ← pow_mul, mul_comm, pow_mul, hK.pow_eq_one, one_pow, sub_self])
    have hm1 : ((X : Polynomial K) ^ m - 1).Monic := monic_X_pow_sub_C 1 hm.ne'
    have hm2 := monic_prod_of_monic (range m) (fun j => X - C ((ω : K) ^ j)) fun _ _ => monic_X_sub_C _
    have hd1 : ((X : Polynomial K) ^ m - 1).natDegree = m := natDegree_X_pow_sub_C
    obtain ⟨q, hq⟩ := hsep
    have hq0 : q ≠ 0 := fun h => by rw [h, mul_zero] at hq; exact hm1.ne_zero hq
    have hqd : q.natDegree = 0 := by
      have := congr_arg natDegree hq
      rw [hd1, natDegree_mul hm2.ne_zero hq0,
        natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _] at this
      simp only [natDegree_X_sub_C, sum_const, card_range, smul_eq_mul, mul_one] at this; omega
    have hqlc : q.leadingCoeff = 1 := by
      have := congr_arg leadingCoeff hq
      rw [hm1.leadingCoeff, leadingCoeff_mul, hm2.leadingCoeff, one_mul] at this; exact this.symm
    rw [eq_one_of_monic_natDegree_zero hqlc hqd, mul_one] at hq; exact hq
  have hrange : range m = insert 0 (Ico 1 m) := by ext j; simp; omega
  rw [hrange, prod_insert (by simp), pow_zero, map_one, mul_comm, ← geom_sum_mul] at hprod_poly
  have hX1 : (X : Polynomial (𝓞 K)) - 1 ≠ 0 := fun h0 => by
    have := congr_arg (fun q : Polynomial (𝓞 K) => q.coeff 1) h0; simp [coeff_one] at this
  have heval := congr_arg (eval (1 : 𝓞 K)) (mul_right_cancel₀ hX1 hprod_poly)
  simp only [eval_finsetSum, eval_pow, eval_X, one_pow, sum_const, card_range, nsmul_eq_mul, mul_one,
    eval_prod, eval_sub, eval_C] at heval
  intro hmem
  obtain ⟨t, ht⟩ := heval ▸ dvd_prod_of_mem _ (mem_Ico.mpr ⟨hk0, hkm⟩)
  have hm_mem : (m : 𝓞 K) ∈ v.asIdeal := ht ▸ v.asIdeal.mul_mem_right t hmem
  have hcom : (m : ℤ) ∈ Ideal.under ℤ v.asIdeal := by simpa [Ideal.under, Ideal.mem_comap] using hm_mem
  rw [← Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal), Ideal.mem_span_singleton] at hcom
  exact hpm (Int.ofNat_dvd.mp hcom)

lemma root_pow_inj_mod_prime {K : Type*} [Field K] [NumberField K]
    (p m : ℕ) [Fact p.Prime] [NeZero m] (hpm : ¬ p ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {ω : 𝓞 K} (hω : IsPrimitiveRoot ω m) :
    Function.Injective (fun k : ZMod m => Ideal.Quotient.mk v.asIdeal (ω ^ k.val)) := by
  intro k₁ k₂ h
  have hsub : ω ^ k₁.val - ω ^ k₂.val ∈ v.asIdeal := (Ideal.Quotient.eq).mp h
  have hunit : ∀ u : ZMod m, ω ^ u.val ∉ v.asIdeal := fun u hu => by
    have h1 : (1 : 𝓞 K) ∈ v.asIdeal := by
      rw [← hω.pow_eq_one, ← Nat.add_sub_of_le (ZMod.val_lt u).le, pow_add]
      exact v.asIdeal.mul_mem_right _ hu
    exact v.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
  by_contra hne
  rcases lt_or_gt_of_ne (fun hv => hne (ZMod.val_injective m hv)) with hlt | hgt
  · have hfac : ω ^ k₁.val - ω ^ k₂.val = ω ^ k₁.val * (1 - ω ^ (k₂.val - k₁.val)) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hlt.le]
    rcases v.isPrime.mem_or_mem (hfac ▸ hsub) with h1 | h2
    · exact hunit k₁ h1
    · exact one_sub_root_not_mem_of_not_dvd p m (NeZero.pos m) hpm v hω (Nat.sub_pos_of_lt hlt)
        (by have := ZMod.val_lt k₂; omega) h2
  · have hfac : ω ^ k₁.val - ω ^ k₂.val = -(ω ^ k₂.val * (1 - ω ^ (k₁.val - k₂.val))) := by
      rw [mul_sub, mul_one, ← pow_add, Nat.add_sub_of_le hgt.le]; ring
    have hsub' : ω ^ k₂.val * (1 - ω ^ (k₁.val - k₂.val)) ∈ v.asIdeal := by
      rw [hfac] at hsub; simpa using v.asIdeal.neg_mem hsub
    rcases v.isPrime.mem_or_mem hsub' with h1 | h2
    · exact hunit k₂ h1
    · exact one_sub_root_not_mem_of_not_dvd p m (NeZero.pos m) hpm v hω (Nat.sub_pos_of_lt hgt)
        (by have := ZMod.val_lt k₁; omega) h2

lemma prime_order_wval_mul_log_le {K : Type*} [Field K] [NumberField K]
    (p : ℕ) [hp : Fact p.Prime] (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    {η : 𝓞 K} (hη : IsPrimitiveRoot (η : K) p) (c d : ℕ) (hcd : ¬ (p ∣ c ∧ p ∣ d)) :
    let γ : 𝓞 K := F_laurent (η ^ c) (η ^ ((p - c % p) % p))
      (η ^ d) (η ^ ((p - d % p) % p))
    (wval v γ : ℝ) / (wval v (p : 𝓞 K) : ℝ) * Real.log (p : ℝ) ≤ Real.log 9 := by
  intro γ
  have : NeZero p := ⟨hp.out.ne_zero⟩
  let K_p : IntermediateField ℚ K := IntermediateField.adjoin ℚ {(η : K)}
  have : IsCyclotomicExtension {p} ℚ K_p := hη.intermediateField_adjoin_isCyclotomicExtension ℚ
  have : IsGalois ℚ K_p := IsCyclotomicExtension.isGalois {p} ℚ K_p
  let η_p : K_p := IntermediateField.AdjoinSimple.gen ℚ (η : K)
  have hη_p : IsPrimitiveRoot η_p p := IsPrimitiveRoot.coe_submonoidClass_iff.mp hη
  let η_pi : 𝓞 K_p := hη_p.toInteger
  let f := algebraMap (𝓞 K_p) (𝓞 K)
  have hfinj : Function.Injective f := algMap_O_inj K_p
  have hη_map : f η_pi = η := NumberField.RingOfIntegers.coe_injective (by
    have hc : algebraMap (𝓞 K) K (f η_pi) = algebraMap K_p K (algebraMap (𝓞 K_p) K_p η_pi) := by
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq,
        ← IsScalarTower.algebraMap_eq]
    have h2 : algebraMap (𝓞 K_p) K_p η_pi = η_p := hη_p.coe_toInteger
    rw [hc, h2]; rfl)
  let γ_p : 𝓞 K_p := F_laurent (η_pi ^ c) (η_pi ^ ((p - c % p) % p)) (η_pi ^ d) (η_pi ^ ((p - d % p) % p))
  have hγ_map : f γ_p = γ := by simp only [γ_p, γ, F_laurent, map_sub, map_mul, map_pow, map_ofNat, hη_map]
  obtain ⟨hγp_ne, hnorm_pos, hnorm_le⟩ := F_laurent_roots_norm_bound p hη_p c d hcd
  change γ_p ≠ 0 at hγp_ne; change 0 < Algebra.norm ℤ γ_p at hnorm_pos
  change Algebra.norm ℤ γ_p ≤ 9 ^ Nat.totient p at hnorm_le
  obtain ⟨v_p, hvp_eq, hvp_over⟩ := comap_spec K_p p v
  have := hvp_over
  have hPp_eq : v_p.asIdeal = Ideal.span {η_pi - 1} :=
    IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K_p hη_p v_p.asIdeal
  set k := wval v_p γ_p
  obtain ⟨I, z, hI, hzI, hzv⟩ := exists_coprime_factor v_p hγp_ne
  have hzvK : f z ∉ v.asIdeal := by rwa [hvp_eq] at hzv
  have hz0 : f z ≠ 0 := fun h => hzvK (h ▸ v.asIdeal.zero_mem)
  have hwz : wval v (f z) = 0 := (wval_eq_zero_iff v hz0).mpr hzvK
  have hη_int : IsPrimitiveRoot η p := hη_map ▸ hη_p.toInteger_isPrimitiveRoot.map_of_injective hfinj
  have hη1 : (η : 𝓞 K) - 1 ≠ 0 := fun h0 =>
    hp.out.ne_one ((sub_eq_zero.mp h0 ▸ hη_int).unique IsPrimitiveRoot.one)
  have hγ_ne : γ ≠ 0 := fun h0 => hγp_ne (hfinj (by rw [hγ_map, h0, map_zero]))
  have h1_dvd : (η - 1) ^ k ∣ γ := by
    have hmem : γ_p ∈ Ideal.span {(η_pi - 1) ^ k} := by
      rw [← Ideal.span_singleton_pow, ← hPp_eq]; exact (le_wval_iff_mem_pow v_p hγp_ne k).mp le_rfl
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp hmem
    exact ⟨f t, by rw [← hγ_map, ht, map_mul, map_pow, map_sub, map_one, hη_map]⟩
  have h2_dvd : γ ∣ (η - 1) ^ k * f z := by
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (by
      rw [hI, hPp_eq, Ideal.span_singleton_pow]
      exact Ideal.mul_mem_mul (Ideal.mem_span_singleton_self _) hzI)
    exact ⟨f t, by simpa [map_mul, map_pow, map_sub, map_one, hη_map, hγ_map] using congr_arg f ht⟩
  have hwγ_eq : wval v γ = k * wval v (η - 1) := by
    have hge := wval_le_of_dvd v hγ_ne h1_dvd; rw [wval_pow v hη1] at hge
    have hle := wval_le_of_dvd v (mul_ne_zero (pow_ne_zero k hη1) hz0) h2_dvd
    rw [wval_mul v (pow_ne_zero k hη1) hz0, wval_pow v hη1, hwz, add_zero] at hle
    exact le_antisymm hle hge
  have he_eq : (p - 1) * wval v (η - 1) = wval v (p : 𝓞 K) := by
    have := totient_mul_wval_sub_one_prime_pow p 1 le_rfl v (by simpa using hη_int)
    rwa [pow_one, Nat.totient_prime hp.out] at this
  let restrict := galRestrict ℤ ℚ K_p (𝓞 K_p)
  have hσ_fix : ∀ σ : Gal(K_p / ℚ), wval v_p (restrict σ γ_p) = k := fun σ => by
    let σi : 𝓞 K_p ≃+* 𝓞 K_p := (restrict σ).toRingEquiv
    have hfix : Ideal.map (σi : 𝓞 K_p →+* 𝓞 K_p) v_p.asIdeal = v_p.asIdeal := by
      have : (Ideal.map (σi : 𝓞 K_p →+* 𝓞 K_p) v_p.asIdeal).IsMaximal := Ideal.map_isMaximal_of_equiv σi
      have : (Ideal.map (σi : 𝓞 K_p →+* 𝓞 K_p) v_p.asIdeal).LiesOver (Ideal.span {(p : ℤ)}) := by
        rw [Ideal.liesOver_iff]
        refine (Int.ideal_span_isMaximal_of_prime p).eq_of_le (Ideal.IsPrime.ne_top (Ideal.IsPrime.comap _)) ?_
        rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]
        simpa [map_natCast] using Ideal.mem_map_of_mem (σi : 𝓞 K_p →+* 𝓞 K_p) (p_mem_v p v_p)
      rw [IsCyclotomicExtension.Rat.eq_span_zeta_sub_one_of_liesOver' p K_p hη_p (Ideal.map (σi : 𝓞 K_p →+* 𝓞 K_p) v_p.asIdeal), ← hPp_eq]
    exact wval_map_eq_of_fixes v_p σi hfix γ_p
  set M := (Algebra.norm ℤ γ_p).natAbs
  have hk_eq : k = padicValNat p M := by
    have h1 := wval_intCast_eq p v_p (ne_of_gt hnorm_pos)
    rw [wval_p_eq_ramificationIdx p v_p,
      IsCyclotomicExtension.Rat.ramificationIdx_eq_of_prime p K_p v_p.asIdeal,
      norm_int_eq_prod_gal,
      wval_finset_prod v_p univ _ fun σ _ h0 => hγp_ne ((restrict σ).injective (by simpa using h0)),
      sum_congr rfl fun σ _ => hσ_fix σ, sum_const, card_univ, ← Nat.card_eq_fintype_card,
      IsGalois.card_aut_eq_finrank, IsCyclotomicExtension.finrank K_p (cyclotomic.irreducible_rat hp.out.pos),
      Nat.totient_prime hp.out, smul_eq_mul] at h1
    exact Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.out.one_lt) h1
  have hM_le : M ≤ 9 ^ (p - 1) := by
    have : (M : ℤ) = Algebra.norm ℤ γ_p := Int.natAbs_of_nonneg hnorm_pos.le
    rw [Nat.totient_prime hp.out] at hnorm_le; exact_mod_cast (this.le.trans hnorm_le)
  have hlog := hk_eq ▸ padic_log_bound (p := p) (Int.natAbs_pos.mpr (ne_of_gt hnorm_pos)) hM_le
  have hwp_pos := wval_p_pos p v
  have hwη_pos : 0 < wval v (η - 1) := by by_contra h; have : wval v (η - 1) = 0 := by omega
                                          rw [this, mul_zero] at he_eq; omega
  have hr : (wval v γ : ℝ) / wval v (p : 𝓞 K) = (k : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    rw [hwγ_eq, ← he_eq]; push_cast
    have h1 : (wval v (η - 1) : ℝ) ≠ 0 := by exact_mod_cast hwη_pos.ne'
    have h2 : ((p - 1 : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (Nat.sub_pos_of_lt hp.out.one_lt).ne'
    field_simp [h1, h2]
  rw [hr, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast Nat.sub_pos_of_lt hp.out.one_lt)]
  linarith

private lemma Gp_mv_totalDegree_le (p : ℕ) :
    ∀ m ∈ (Gp_mv p).support, m 0 + m 1 + m 2 + m 3 ≤ 2 * p := by
  have hFl : ∀ (d : ℕ) (a b c e : MvPolynomial (Fin 4) ℤ),
      a.totalDegree ≤ d → b.totalDegree ≤ d → c.totalDegree ≤ d → e.totalDegree ≤ d →
      (F_laurent a b c e).totalDegree ≤ 2 * d := fun d a b c e ha hb hc he => by
    unfold F_laurent
    have h6 : (6 : MvPolynomial (Fin 4) ℤ).totalDegree = 0 := MvPolynomial.totalDegree_C 6
    repeat refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    all_goals first | omega | exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  intro m hm
  have hmd : m ∈ (Gp_diff_mv p).support := by
    rw [MvPolynomial.mem_support_iff, Gp_mv_coeff] at hm
    rw [MvPolynomial.mem_support_iff]; intro h0; rw [h0, Int.zero_ediv] at hm; exact hm rfl
  rw [show m 0 + m 1 + m 2 + m 3 = m.sum (fun _ e => e) by
    rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_four]]
  refine (MvPolynomial.le_totalDegree hmd).trans ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_))
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have hF := hFl 1 (MvPolynomial.X 0) (MvPolynomial.X 1) (MvPolynomial.X 2) (MvPolynomial.X 3)
      (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_X])
      (by rw [MvPolynomial.totalDegree_X]) (by rw [MvPolynomial.totalDegree_X])
    have : p * F_mv.totalDegree ≤ p * 2 := Nat.mul_le_mul_left p hF; omega
  · have hXp : ∀ i : Fin 4, ((MvPolynomial.X i : MvPolynomial (Fin 4) ℤ) ^ p).totalDegree ≤ p := fun i =>
      (MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X, mul_one])
    exact hFl p _ _ _ _ (hXp 0) (hXp 1) (hXp 2) (hXp 3)

private lemma Gp_mv_eval_eq_zero_iff_Qp_mod_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : Type*} [Field k] [Algebra (ZMod p) k] (u : k)
    (hR0 : aeval u (R0_poly (ZMod p)) ≠ 0) :
    MvPolynomial.aeval ![X_eval u, (X_eval u)⁻¹, Y_eval u, (Y_eval u)⁻¹] (Gp_mv p) = 0 ↔
      aeval u (Qp_mod p) = 0 := by
  let H : Polynomial ℤ := ∑ m ∈ (Gp_mv p).support,
    C ((Gp_mv p).coeff m) * A_X ℤ ^ m 0 * A_Xi ℤ ^ m 1 * A_Y ℤ ^ m 2 * A_Yi ℤ ^ m 3 *
      R0_poly ℤ ^ (2 * p - (m 0 + m 1 + m 2 + m 3))
  have hH_eq : H = -(R0_poly ℤ) ^ p * Qp_poly p := by
    let L := FractionRing (Polynomial ℤ); let j := algebraMap (Polynomial ℤ) L
    have hj : Function.Injective j := IsFractionRing.injective (Polynomial ℤ) L
    apply hj; set r := j (R0_poly ℤ)
    have hr0 : r ≠ 0 := fun h0 => by have := congr_arg (eval (3 : ℤ)) (hj (h0.trans (map_zero j).symm)); simp [R0_poly] at this
    let v4 : Fin 4 → L := ![j (A_X ℤ) / r, j (A_Xi ℤ) / r, j (A_Y ℤ) / r, j (A_Yi ℤ) / r]
    let ev := MvPolynomial.eval₂Hom (algebraMap ℤ L) v4
    have hXY : A_X ℤ * A_Y ℤ = R0_poly ℤ * A_XY ℤ := by unfold A_X A_Y R0_poly A_XY; ring
    have hXiYi : A_Xi ℤ * A_Yi ℤ = R0_poly ℤ * A_XYi ℤ := by unfold A_Xi A_Yi R0_poly A_XYi; ring
    have hdiv : ∀ A B C : Polynomial ℤ, A * B = R0_poly ℤ * C → j A / r * (j B / r) = j C / r := fun A B C h => by
      rw [div_mul_div_comm, ← map_mul, h, map_mul, mul_div_mul_left _ _ hr0]
    have hF0 : ev F_mv = 0 := by
      simp only [ev, F_mv, F_laurent, map_sub, map_mul, map_ofNat, MvPolynomial.eval₂Hom_X', v4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [hdiv _ _ _ hXY, hdiv _ _ _ hXiYi]
      have hcl := congr_arg j (cleared_F_eq_zero ℤ); simp only [map_sub, map_mul, map_ofNat, map_zero] at hcl
      rw [show (6 : L) = 6 * r / r from (mul_div_cancel_right₀ 6 hr0).symm]; simp only [← sub_div, r, hcl, zero_div]
    have hFp : ev (Fp_mv p) = j (Pp_poly p) / r ^ p := by
      simp only [ev, Fp_mv, F_laurent, map_sub, map_mul, map_pow, map_ofNat, MvPolynomial.eval₂Hom_X', v4,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      rw [← mul_pow, ← mul_pow, hdiv _ _ _ hXY, hdiv _ _ _ hXiYi]
      simp only [div_pow, Pp_poly, map_sub, map_mul, map_pow, map_ofNat]
      conv_lhs => rw [show (6 : L) = 6 * r ^ p / r ^ p from (mul_div_cancel_right₀ 6 (pow_ne_zero p hr0)).symm]
      simp only [← sub_div]; rfl
    have hGp : ev (Gp_mv p) = -j (Qp_poly p) / r ^ p := by
      have hid := congr_arg ev (p_mul_Gp_mv hp.out hp2)
      simp only [map_mul, map_natCast, map_sub, map_pow, hF0, zero_pow hp.out.ne_zero, zero_sub, hFp] at hid
      have hQ := congr_arg j (p_mul_Qp_poly hp.out hp2); simp only [map_mul, map_natCast] at hQ
      rw [← hQ] at hid; exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero) (by rw [hid]; ring)
    have hHm : j H = r ^ (2 * p) * ev (Gp_mv p) := by
      change j H = r ^ (2 * p) * MvPolynomial.eval₂ (algebraMap ℤ L) v4 (Gp_mv p)
      rw [MvPolynomial.eval₂_eq', mul_sum]; simp only [H, map_sum]
      refine sum_congr rfl fun m hm => ?_
      simp only [map_mul, map_pow, Fin.prod_univ_four, v4, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow]
      have hjC : j (C (MvPolynomial.coeff m (Gp_mv p))) = algebraMap ℤ L (MvPolynomial.coeff m (Gp_mv p)) := by
        change (j.comp (algebraMap ℤ (Polynomial ℤ))) _ = _; rw [← IsScalarTower.algebraMap_eq ℤ (Polynomial ℤ) L]; rfl
      have hps : r ^ (2 * p) = r ^ (2 * p - (m 0 + m 1 + m 2 + m 3)) * (r ^ m 0 * r ^ m 1 * r ^ m 2 * r ^ m 3) := by
        rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, Nat.sub_add_cancel (Gp_mv_totalDegree_le p m hm)]
      have hc : ∀ (q : Polynomial ℤ) (e : ℕ), r ^ e * (j q ^ e / r ^ e) = j q ^ e := fun q e => mul_div_cancel₀ _ (pow_ne_zero e hr0)
      rw [hjC, hps]
      calc _ = algebraMap ℤ L (MvPolynomial.coeff m (Gp_mv p)) * (r ^ m 0 * (j (A_X ℤ) ^ m 0 / r ^ m 0)) *
                (r ^ m 1 * (j (A_Xi ℤ) ^ m 1 / r ^ m 1)) * (r ^ m 2 * (j (A_Y ℤ) ^ m 2 / r ^ m 2)) *
                (r ^ m 3 * (j (A_Yi ℤ) ^ m 3 / r ^ m 3)) * r ^ (2 * p - (m 0 + m 1 + m 2 + m 3)) := by
              simp only [hc]; rfl
        _ = _ := by ring
    rw [hHm, hGp]; simp only [map_mul, map_neg, map_pow]
    rw [show r ^ (2 * p) = r ^ p * r ^ p by rw [← pow_add, two_mul], mul_assoc, mul_div_cancel₀ _ (pow_ne_zero p hr0)]; ring
  let E := eval₂ (Int.castRingHom k) u
  have hev_map : ∀ q : Polynomial ℤ, E q = aeval u (q.map (Int.castRingHom (ZMod p))) := fun q => by
    dsimp [E]; rw [aeval_def, eval₂_map]; congr 1; ext n; simp
  have hR0_k : E (R0_poly ℤ) ≠ 0 := by rw [hev_map, show (R0_poly ℤ).map (Int.castRingHom (ZMod p)) = R0_poly (ZMod p) by simp [R0_poly]]; exact hR0
  have hR0f : E (R0_poly ℤ) = u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) := by simp [E, R0_poly]
  have hu0 : u ≠ 0 := fun h => hR0_k (by rw [hR0f, h]; ring)
  have hu1 : u - 1 ≠ 0 := fun h => hR0_k (by rw [hR0f, h]; ring)
  have hup1 : u + 1 ≠ 0 := fun h => hR0_k (by rw [hR0f, h]; ring)
  have hu2 : u - 2 ≠ 0 := fun h => hR0_k (by rw [hR0f, h]; ring)
  have h2u1 : 2 * u - 1 ≠ 0 := fun h => hR0_k (by rw [hR0f, h]; ring)
  have hAX : E (A_X ℤ) = E (R0_poly ℤ) * X_eval u := by
    simp only [E, A_X, R0_poly, X_eval, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat]; field_simp [hu2]
  have hAXi : E (A_Xi ℤ) = E (R0_poly ℤ) * (X_eval u)⁻¹ := by
    simp only [E, A_Xi, R0_poly, X_eval, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat, inv_div]
    have h2u1' : u * 2 - 1 ≠ 0 := by rwa [mul_comm]
    field_simp [hu0, h2u1, h2u1']
  have hAY : E (A_Y ℤ) = E (R0_poly ℤ) * Y_eval u := by
    simp only [E, A_Y, R0_poly, Y_eval, eval₂_neg, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat]; field_simp [hu0, hup1]
  have hAYi : E (A_Yi ℤ) = E (R0_poly ℤ) * (Y_eval u)⁻¹ := by
    simp only [E, A_Yi, R0_poly, Y_eval, eval₂_neg, eval₂_mul, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_one, eval₂_ofNat, inv_div]; field_simp [hu1, hu2]
  have hev := congr_arg E hH_eq
  simp only [E, eval₂_mul, eval₂_neg, eval₂_pow] at hev
  change E H = -(E (R0_poly ℤ)) ^ p * E (Qp_poly p) at hev; rw [hev_map (Qp_poly p)] at hev
  change E H = -(E (R0_poly ℤ)) ^ p * aeval u (Qp_mod p) at hev
  have hLHS : E H = (E (R0_poly ℤ)) ^ (2 * p) * MvPolynomial.aeval ![X_eval u, (X_eval u)⁻¹, Y_eval u, (Y_eval u)⁻¹] (Gp_mv p) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', mul_sum]; simp only [E, H, eval₂_finsetSum]
    refine sum_congr rfl fun m hm => ?_
    simp only [eval₂_mul, eval₂_pow, eval₂_C]
    change _ * E (A_X ℤ) ^ m 0 * E (A_Xi ℤ) ^ m 1 * E (A_Y ℤ) ^ m 2 * E (A_Yi ℤ) ^ m 3 * E (R0_poly ℤ) ^ _ = _
    simp only [hAX, hAXi, hAY, hAYi, Fin.prod_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_pow]
    set r0 := E (R0_poly ℤ)
    have hpe : r0 ^ m 0 * r0 ^ m 1 * r0 ^ m 2 * r0 ^ m 3 * r0 ^ (2 * p - (m 0 + m 1 + m 2 + m 3)) = r0 ^ (2 * p) := by
      rw [← pow_add, ← pow_add, ← pow_add, ← pow_add, Nat.add_sub_of_le (Gp_mv_totalDegree_le p m hm)]
    rw [← hpe]; simp only [eq_intCast]; ring
  rw [hLHS] at hev
  exact ⟨fun h0 => by rw [h0, mul_zero] at hev; exact (mul_eq_zero.mp hev.symm).resolve_left (neg_ne_zero.mpr (pow_ne_zero p hR0_k)),
    fun h0 => by rw [h0, mul_zero] at hev; exact (mul_eq_zero.mp hev).resolve_left (pow_ne_zero (2 * p) hR0_k)⟩

lemma aeval_Qp_mod_eq_zero_of_wval_ge_two {K : Type*} [Field K] [NumberField K]
    (p m : ℕ) [hp : Fact p.Prime] [NeZero m] [IsCyclotomicExtension {m} ℚ K]
    (hp5 : 5 ≤ p) (hpm : ¬ p ∣ m) (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (ι : (𝓞 K ⧸ v.asIdeal) →+* AlgebraicClosure (ZMod p))
    {ζ : K} (hζ : IsPrimitiveRoot ζ m) (i j : ℕ)
    (u : AlgebraicClosure (ZMod p))
    (hR0 : Polynomial.aeval u (R0_poly (ZMod p)) ≠ 0)
    (hXu : X_eval u = ι (Ideal.Quotient.mk v.asIdeal (hζ.toInteger ^ i)))
    (hYu : Y_eval u = ι (Ideal.Quotient.mk v.asIdeal (hζ.toInteger ^ j)))
    (hw : 2 ≤ wval v (F_laurent (hζ.toInteger ^ i) (hζ.toInteger ^ ((m - i % m) % m))
      (hζ.toInteger ^ j) (hζ.toInteger ^ ((m - j % m) % m)))) :
    Polynomial.aeval u (Qp_mod p) = 0 := by
  have hp2 : p ≠ 2 := by omega
  let ζi := hζ.toInteger; let x0 := ζi ^ i; let xi0 := ζi ^ ((m - i % m) % m)
  let y0 := ζi ^ j; let yi0 := ζi ^ ((m - j % m) % m); let F0 := F_laurent x0 xi0 y0 yi0
  have hinv := pow_mul_inv_mod (NeZero.pos m) hζ.toInteger_isPrimitiveRoot.pow_eq_one
  obtain ⟨σ_p, -, hσζ, hσw⟩ := frob_gal_spec p m hpm v hζ
  let σ := galRestrict ℤ ℚ K (𝓞 K) σ_p; have hσζ' : σ ζi = ζi ^ p := hσζ
  have hσF0 : σ F0 = F_laurent (x0 ^ p) (xi0 ^ p) (y0 ^ p) (yi0 ^ p) := by
    simp only [F0, F_laurent, x0, xi0, y0, yi0, map_sub, map_mul, map_pow, map_ofNat, hσζ']
    have hc : ∀ k, (ζi ^ p) ^ k = (ζi ^ k) ^ p := fun k => by rw [← pow_mul, mul_comm, pow_mul]
    simp only [hc]
  have hG_id := congr_arg (MvPolynomial.aeval ![x0, xi0, y0, yi0]) (p_mul_Gp_mv hp.out hp2)
  simp only [map_mul, map_natCast, map_sub, map_pow] at hG_id
  rw [show MvPolynomial.aeval ![x0, xi0, y0, yi0] F_mv = F0 by simp [F_mv, F_laurent, F0],
    show MvPolynomial.aeval ![x0, xi0, y0, yi0] (Fp_mv p) = σ F0 by rw [hσF0]; simp [Fp_mv, F_laurent]] at hG_id
  have hF0m : F0 ∈ v.asIdeal ^ 2 := (Classical.em (F0 = 0)).elim (fun h0 => h0 ▸ (v.asIdeal ^ 2).zero_mem) fun h0 => (le_wval_iff_mem_pow v h0 2).mp hw
  have hFpm : F0 ^ p ∈ v.asIdeal ^ 2 := by
    rw [← Nat.add_sub_of_le (by omega : 2 ≤ p), pow_add]
    exact (v.asIdeal ^ 2).mul_mem_right _ (Ideal.pow_mem_pow (Ideal.pow_le_self (by omega) hF0m) 2)
  have hσF0m : σ F0 ∈ v.asIdeal ^ 2 := (Classical.em (σ F0 = 0)).elim (fun h0 => h0 ▸ (v.asIdeal ^ 2).zero_mem) fun h0 => (le_wval_iff_mem_pow v h0 2).mp (by rw [hσw]; exact hw)
  have hGm : MvPolynomial.aeval ![x0, xi0, y0, yi0] (Gp_mv p) ∈ v.asIdeal := by
    set g := MvPolynomial.aeval ![x0, xi0, y0, yi0] (Gp_mv p)
    by_cases hg0 : g = 0
    · simp [hg0]
    · have hwp : wval v (p : 𝓞 K) = 1 := by
        rw [wval_p_eq_ramificationIdx p v, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K v.asIdeal hpm]
      have hp0 : (p : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
      have h2 := (le_wval_iff_mem_pow v (mul_ne_zero hp0 hg0) 2).mpr (hG_id ▸ (v.asIdeal ^ 2).sub_mem hFpm hσF0m)
      rw [wval_mul v hp0 hg0, hwp] at h2; exact (wval_pos_iff v hg0).mp (by omega)
  let π := ι.comp (Ideal.Quotient.mk v.asIdeal)
  have hvec : (fun t : Fin 4 => π (![x0, xi0, y0, yi0] t)) = ![X_eval u, (X_eval u)⁻¹, Y_eval u, (Y_eval u)⁻¹] := by
    funext t; fin_cases t
    · exact hXu.symm
    · exact eq_inv_of_mul_eq_one_right (by rw [hXu]; change π x0 * π xi0 = 1; rw [← map_mul, hinv i, map_one])
    · exact hYu.symm
    · exact eq_inv_of_mul_eq_one_right (by rw [hYu]; change π y0 * π yi0 = 1; rw [← map_mul, hinv j, map_one])
  have hG0 : MvPolynomial.aeval ![X_eval u, (X_eval u)⁻¹, Y_eval u, (Y_eval u)⁻¹] (Gp_mv p) = 0 := by
    have hm : π (MvPolynomial.aeval ![x0, xi0, y0, yi0] (Gp_mv p)) =
        MvPolynomial.aeval ![X_eval u, (X_eval u)⁻¹, Y_eval u, (Y_eval u)⁻¹] (Gp_mv p) := by
      rw [← hvec, MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.hom_eval₂]; congr 1; ext n; simp
    rw [← hm]; change ι (Ideal.Quotient.mk v.asIdeal _) = 0; rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hGm, map_zero]
  exact (Gp_mv_eval_eq_zero_iff_Qp_mod_eq_zero hp2 u hR0).mp hG0

lemma e_mul_padicValNat_B_eq_sum {K : Type*} [Field K] [NumberField K]
    {n B p : ℕ} [hp : Fact p.Prime] [NeZero (3 * n)] [IsCyclotomicExtension {3 * n} ℚ K]
    (hB : 0 < B)
    (hB_eq : (B : K) = B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ K))
    (v : HeightOneSpectrum (𝓞 K))
    [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    let ζi : 𝓞 K := (IsCyclotomicExtension.zeta_spec (3 * n) ℚ K).toInteger
    wval v (p : 𝓞 K) * padicValNat p B =
      ∑ rs : AntiIdx n, wval v (F_root n ζi rs.1.1.val rs.1.2.val) := by
  let hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  let ζi : 𝓞 K := hζ.toInteger
  have hB_int : (B : 𝓞 K) = B_prod n ζi := NumberField.RingOfIntegers.coe_injective (by
    rw [map_natCast, hB_eq]; unfold B_prod; rw [map_prod]
    refine prod_congr rfl fun rs _ => ?_
    simp only [F_root, F_laurent, map_sub, map_mul, map_pow, map_ofNat]
    have : algebraMap (𝓞 K) K ζi = IsCyclotomicExtension.zeta (3 * n) ℚ K := hζ.coe_toInteger
    rw [this])
  have hne : ∀ rs : AntiIdx n, F_root n ζi rs.1.1.val rs.1.2.val ≠ 0 := fun rs => by
    rw [F_root_eq_anti]
    have hij : ¬ (3 * n ∣ antiA rs ∧ 3 * n ∣ antiB rs) := fun ⟨hA, _⟩ => by
      have := Nat.le_of_dvd (antiA_pos rs) hA; have := antiA_lt rs; omega
    have hnb := (F_laurent_roots_norm_bound (3 * n) hζ (antiA rs) (antiB rs) hij).1
    simpa only [Nat.mod_eq_of_lt (antiA_lt rs), Nat.mod_eq_of_lt (antiB_lt rs),
      antiA_sub_mod, antiB_sub_mod] using hnb
  have h1 := wval_natCast_eq p v hB.ne'
  rw [hB_int, B_prod, wval_finset_prod v univ _ fun rs _ => hne rs] at h1
  exact h1.symm

lemma one_add_pow_trunc {R : Type*} [CommRing R] (ϖ : R) (k d : ℕ) :
    ∃ r : R, (1 + ϖ) ^ k = (∑ j ∈ Finset.range d, (k.choose j : R) * ϖ ^ j) + ϖ ^ d * r := by
  rw [add_comm, add_pow]; simp only [one_pow, mul_one]
  refine ⟨∑ j ∈ (range (k + 1)).filter (d ≤ ·), (k.choose j : R) * ϖ ^ (j - d), ?_⟩
  rw [← sum_filter_add_sum_filter_not (range (k + 1)) (· < d)]
  congr 1
  · rw [sum_congr rfl fun _ _ => mul_comm _ _]
    refine sum_subset (fun j hj => by simp at hj ⊢; exact hj.2) fun j hj hn => ?_
    simp only [mem_filter, mem_range, not_and] at hn
    rw [Nat.choose_eq_zero_of_lt (by have := mem_range.mp hj; by_contra h; exact hn (by omega) this),
      Nat.cast_zero, zero_mul]
  · rw [mul_sum, show (range (k + 1)).filter (fun j => ¬ j < d) = (range (k + 1)).filter (d ≤ ·) by
      ext j; simp only [mem_filter, not_lt]]
    refine sum_congr rfl fun j hj => ?_
    rw [show ϖ ^ d * ((k.choose j : R) * ϖ ^ (j - d)) = ϖ ^ d * ϖ ^ (j - d) * (k.choose j : R) by ring,
      ← pow_add, Nat.add_sub_of_le (mem_filter.mp hj).2]

lemma crt_root_factor {R : Type*} [CommRing R] {N p a m : ℕ}
    (hp : p.Prime) (hN : N = p ^ a * m) (hm : 0 < m) (hpm : ¬ p ∣ m)
    {ζ : R} (hζ : ζ ^ N = 1) :
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
    let ω := ζ ^ (p ^ a)
    let ξ := ζ ^ m
    ∀ k : ℕ,
      let im : ZMod m := (k : ZMod m) * ((p ^ a : ℕ) : ZMod m)⁻¹
      let ip : ZMod (p ^ a) := (k : ZMod (p ^ a)) * (m : ZMod (p ^ a))⁻¹
      ζ ^ k = ω ^ im.val * ξ ^ ip.val := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpm)
  intro ω ξ k im ip
  have hm1 : (im.val * p ^ a + ip.val * m) ≡ k [MOD m] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, add_zero,
      im, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
  have hm2 : (im.val * p ^ a + ip.val * m) ≡ k [MOD p ^ a] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ZMod.natCast_self, mul_zero, zero_add,
      ip, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop.symm), mul_one]
  have hN' := hN ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm2, hm1⟩
  have hpm' : ∀ t, ζ ^ t = ζ ^ (t % N) := fun t => by
    conv_lhs => rw [← Nat.div_add_mod t N, pow_add, pow_mul, hζ, one_pow, one_mul]
  rw [hpm' k, ← hN', ← hpm', pow_add, mul_comm im.val, pow_mul, mul_comm ip.val, pow_mul]

lemma crt_coords_injective {p a m : ℕ} (hp : p.Prime) (hm : 0 < m) (hpm : ¬ p ∣ m) :
    haveI : NeZero m := ⟨hm.ne'⟩
    haveI : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
    Function.Injective (fun x : ZMod (p ^ a * m) =>
      ((x.val : ZMod m) * ((p ^ a : ℕ) : ZMod m)⁻¹,
       (x.val : ZMod (p ^ a)) * (m : ZMod (p ^ a))⁻¹)) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
  have : NeZero (p ^ a * m) := ⟨mul_ne_zero (pow_pos hp.pos a).ne' hm.ne'⟩
  have hcop : Nat.Coprime (p ^ a) m := Nat.Coprime.pow_left a (hp.coprime_iff_not_dvd.mpr hpm)
  intro x y h
  have hxm : (x.val : ZMod m) = y.val := by
    have := congr_arg (· * ((p ^ a : ℕ) : ZMod m)) (congr_arg Prod.fst h)
    rwa [mul_assoc, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one, mul_one] at this
  have hxp : (x.val : ZMod (p ^ a)) = y.val := by
    have := congr_arg (· * (m : ZMod (p ^ a))) (congr_arg Prod.snd h)
    rwa [mul_assoc, mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop.symm), mul_one, mul_one] at this
  have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
    ⟨(ZMod.natCast_eq_natCast_iff _ _ _).mp hxp, (ZMod.natCast_eq_natCast_iff _ _ _).mp hxm⟩
  exact ZMod.val_injective _ (by simpa [Nat.ModEq, Nat.mod_eq_of_lt (ZMod.val_lt x), Nat.mod_eq_of_lt (ZMod.val_lt y)] using hmod)

private def ppVal (p a : ℕ) (z : ZMod (p ^ a)) : ℕ := if z.val = 0 then a else padicValNat p z.val
private def ppLvl (p a : ℕ) (C D : ZMod (p ^ a)) : ℕ := a - min (ppVal p a C) (ppVal p a D)

private lemma ppLvl_spec {p a : ℕ} [hp : Fact p.Prime] (_ha : 1 ≤ a)
    (C D : ZMod (p ^ a)) (hCD : ¬ (C = 0 ∧ D = 0)) :
    let b := ppLvl p a C D
    let c := C.val / p ^ (a - b)
    let d := D.val / p ^ (a - b)
    1 ≤ b ∧ b ≤ a ∧ c < p ^ b ∧ d < p ^ b ∧ ¬ (p ∣ c ∧ p ∣ d) ∧
      C.val = p ^ (a - b) * c ∧ D.val = p ^ (a - b) * d := by
  dsimp only [ppLvl]
  have : NeZero (p ^ a) := ⟨(pow_pos hp.out.pos a).ne'⟩
  set k := min (ppVal p a C) (ppVal p a D)
  have hlt_a : ∀ z : ZMod (p ^ a), z.val ≠ 0 → ppVal p a z < a := fun z hz => by
    simp only [ppVal, hz, ite_false]; by_contra h; push Not at h
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) ((pow_dvd_pow p h).trans pow_padicValNat_dvd)
    have := ZMod.val_lt z; omega
  have hk_lt : k < a := by
    by_cases hC : C.val = 0
    · have hD : D.val ≠ 0 := fun hD => hCD ⟨ZMod.val_injective _ (by simpa using hC), ZMod.val_injective _ (by simpa using hD)⟩
      exact (min_le_right _ _).trans_lt (hlt_a D hD)
    · exact (min_le_left _ _).trans_lt (hlt_a C hC)
  have hdvd : ∀ z : ZMod (p ^ a), k ≤ ppVal p a z → p ^ k ∣ z.val := fun z hle => by
    by_cases hz : z.val = 0
    · simp [hz]
    · simp only [ppVal, hz, ite_false] at hle; exact (pow_dvd_pow p hle).trans pow_padicValNat_dvd
  have hCd := hdvd C (min_le_left _ _); have hDd := hdvd D (min_le_right _ _)
  set b := a - k
  have hab : a - b = k := by omega
  have hCeq : C.val = p ^ k * (C.val / p ^ k) := (Nat.mul_div_cancel' hCd).symm
  have hDeq : D.val = p ^ k * (D.val / p ^ k) := (Nat.mul_div_cancel' hDd).symm
  have hpa : p ^ a = p ^ k * p ^ b := by rw [← pow_add, Nat.add_sub_of_le hk_lt.le]
  have hclt : C.val / p ^ k < p ^ b := Nat.lt_of_mul_lt_mul_left (by rw [← hCeq, ← hpa]; exact ZMod.val_lt C)
  have hdlt : D.val / p ^ k < p ^ b := Nat.lt_of_mul_lt_mul_left (by rw [← hDeq, ← hpa]; exact ZMod.val_lt D)
  have hnot : ¬ (p ∣ C.val / p ^ k ∧ p ∣ D.val / p ^ k) := fun ⟨hc, hd⟩ => by
    have hge : ∀ z : ZMod (p ^ a), z.val = p ^ k * (z.val / p ^ k) → p ∣ z.val / p ^ k → k + 1 ≤ ppVal p a z :=
      fun z hz ⟨r, hr⟩ => by
        by_cases hz0 : z.val = 0
        · simp only [ppVal, hz0, ite_true]; omega
        · simp only [ppVal, hz0, ite_false]
          exact (padicValNat_dvd_iff_le hz0).mp ⟨r, by rw [hz, hr, pow_succ]; ring⟩
    have := le_min (hge C hCeq hc) (hge D hDeq hd); omega
  exact ⟨by omega, Nat.sub_le _ _, by rwa [hab], by rwa [hab], by rwa [hab], by rwa [hab], by rwa [hab]⟩

lemma prime_pow_pair_level {p a : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a)
    (C D : ZMod (p ^ a)) (hCD : ¬ (C = 0 ∧ D = 0)) :
    ∃ (b c d : ℕ), 1 ≤ b ∧ b ≤ a ∧ c < p ^ b ∧ d < p ^ b ∧
      ¬ (p ∣ c ∧ p ∣ d) ∧ C.val = p ^ (a - b) * c ∧ D.val = p ^ (a - b) * d :=
  ⟨_, _, _, ppLvl_spec ha C D hCD⟩

private lemma F_laurent_two_identity {R : Type*} [CommRing R] {x xi y yi : R}
    (hx : x * xi = 1) (hy : y * yi = 1) :
    F_laurent x xi y yi = 8 - (1 + x) * (1 + y) * (1 + x * y) * xi * yi := by
  unfold F_laurent
  have h : (1 + x) * (1 + y) * (1 + x * y) * xi * yi = xi * yi + (x * xi) * yi + xi * (y * yi) +
      2 * (x * xi) * (y * yi) + x * (x * xi) * (y * yi) + (x * xi) * y * (y * yi) + x * y * (x * xi) * (y * yi) := by ring
  rw [h, hx, hy]; ring

private lemma wval_one_add_root_two {K : Type*} [Field K] [NumberField K]
    {n a m : ℕ} [NeZero (3 * n)] [IsCyclotomicExtension {3 * n} ℚ K]
    (h3n : 3 * n = 2 ^ a * m) (hm : 0 < m) (hm_odd : ¬ 2 ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(2 : ℤ)})]
    {k : ℕ} (hk0 : 0 < k) (hk_lt : k < 3 * n) (hk_ne : 2 * k ≠ 3 * n) :
    let ζi : 𝓞 K := (IsCyclotomicExtension.zeta_spec (3 * n) ℚ K).toInteger
    1 + ζi ^ k ≠ 0 ∧ (¬ m ∣ k → wval v (1 + ζi ^ k) = 0) ∧
    (∀ (_hmk : m ∣ k), let b := a - padicValNat 2 (k / m)
      2 ≤ b ∧ b ≤ a ∧ 2 ^ (b - 1) * wval v (1 + ζi ^ k) = wval v (2 : 𝓞 K)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K; let ζi := hζ.toInteger
  have hζi := hζ.toInteger_isPrimitiveRoot
  have hne0 : 1 + ζi ^ k ≠ 0 := fun h0 => by
    obtain ⟨q, hq⟩ := hζi.dvd_of_pow_eq_one (2 * k) (show ζi ^ (2 * k) = 1 by rw [mul_comm 2 k, pow_mul, eq_neg_of_add_eq_zero_right h0]; norm_num)
    have hq1 : q = 1 := by nlinarith
    rw [hq1, mul_one] at hq; exact hk_ne hq
  refine ⟨hne0, fun hnd => ?_, fun hmk => ?_⟩
  · have : NeZero m := ⟨hm.ne'⟩; have : NeZero (2 ^ a) := ⟨(pow_pos (by norm_num : 0 < 2) a).ne'⟩
    have hfac := crt_root_factor Nat.prime_two h3n hm hm_odd hζi.pow_eq_one k
    set im : ZMod m := (k : ZMod m) * ((2 ^ a : ℕ) : ZMod m)⁻¹; set ωi := ζi ^ (2 ^ a); set ξi := ζi ^ m
    have hmk_ξ := mk_eq_one_of_pow_prime_pow 2 a v (show ξi ^ (2 ^ a) = 1 by
      rw [show ξi ^ (2 ^ a) = ζi ^ (3 * n) by simp only [ξi, ← pow_mul, mul_comm m, ← h3n]]; exact hζi.pow_eq_one)
    have him_ne : im ≠ 0 := fun h0 => by
      have hcop := Nat.Coprime.pow_left a (Nat.prime_two.coprime_iff_not_dvd.mpr hm_odd)
      have := congr_arg (· * ((2 ^ a : ℕ) : ZMod m)) h0; dsimp only [im] at this
      rw [mul_assoc, ZMod.inv_mul_of_unit _ ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one, zero_mul] at this
      exact hnd ((ZMod.natCast_eq_zero_iff k m).mp this)
    refine wval_eq_zero_of_not_mem v fun hmem => ?_
    have hmk0 : Ideal.Quotient.mk v.asIdeal (1 + hζ.toInteger ^ k) = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    dsimp only at hfac; rw [hfac] at hmk0
    simp only [map_add, map_one, map_mul, map_pow, hmk_ξ, one_pow, mul_one] at hmk0
    have := v.isMaximal; have := charP_quotient_of_liesOver 2 v
    have h20 : (2 : 𝓞 K ⧸ v.asIdeal) = 0 := CharP.cast_eq_zero _ 2
    have hsub0 : Ideal.Quotient.mk v.asIdeal (1 - ωi ^ im.val) = 0 := by
      rw [map_sub, map_one, map_pow, sub_eq_add_neg,
        (eq_neg_of_add_eq_zero_left (by rw [← two_mul, h20, zero_mul] : Ideal.Quotient.mk v.asIdeal ωi ^ im.val + _ = 0)).symm]; exact hmk0
    exact one_sub_root_not_mem_of_not_dvd 2 m hm hm_odd v (hζi.pow (NeZero.pos (3 * n)) h3n)
      (Nat.pos_of_ne_zero fun hv => him_ne (ZMod.val_injective m (by simpa using hv))) (ZMod.val_lt im)
      ((Ideal.Quotient.eq_zero_iff_mem).mp hsub0)
  · set t := k / m; set r := padicValNat 2 t; set b := a - r
    have hkt : k = m * t := (Nat.mul_div_cancel' hmk).symm
    have ht_pos : 0 < t := by nlinarith
    have ht_lt : t < 2 ^ a := by nlinarith
    obtain ⟨q, hq⟩ := (pow_padicValNat_dvd : 2 ^ r ∣ t)
    have hq_odd : ¬ 2 ∣ q := fun ⟨u, hu⟩ => by
      have := (padicValNat_dvd_iff_le ht_pos.ne').mp (show 2 ^ (r + 1) ∣ t from ⟨u, by rw [hq, hu, pow_succ]; ring⟩); omega
    have hr_lt : r + 1 < a := by
      by_contra hge; push Not at hge
      have hrle : r < a := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp ((Nat.le_of_dvd ht_pos (pow_padicValNat_dvd (p := 2) (n := t))).trans_lt ht_lt)
      have h2a : 2 ^ a = 2 ^ r * 2 := by rw [show a = r + 1 by omega, pow_succ]
      have hq1 : q = 1 := by nlinarith
      rw [hq1, mul_one] at hq; exact hk_ne (by rw [hkt, h3n, hq, h2a]; ring)
    have hηq : IsPrimitiveRoot ((ζi ^ (m * 2 ^ r)) ^ q) (2 ^ b) :=
      (hζi.pow (NeZero.pos (3 * n)) (by rw [h3n, mul_comm (2 ^ a) m, mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega)])).pow_of_coprime q
        (Nat.Coprime.pow_right b (Nat.prime_two.coprime_iff_not_dvd.mpr hq_odd).symm)
    have hneg_prim : IsPrimitiveRoot (-((ζi ^ (m * 2 ^ r)) ^ q)) (2 ^ b) := by
      have hhalf : ((ζi ^ (m * 2 ^ r)) ^ q) ^ (2 ^ (b - 1)) = -1 :=
        (sq_eq_one_iff.mp (by rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel (by omega), hηq.pow_eq_one])).resolve_left fun h1 => by
          have := Nat.le_of_dvd (pow_pos (by norm_num) _) (hηq.dvd_of_pow_eq_one _ h1)
          have := Nat.pow_lt_pow_right (by norm_num : 1 < 2) (show b - 1 < b by omega); omega
      rw [show -((ζi ^ (m * 2 ^ r)) ^ q) = ((ζi ^ (m * 2 ^ r)) ^ q) ^ (1 + 2 ^ (b - 1)) by rw [pow_add, pow_one, hhalf, mul_neg_one]]
      exact hηq.pow_of_coprime _ (Nat.Coprime.pow_right b (Nat.prime_two.coprime_iff_not_dvd.mpr fun h2 => by
        have := (Nat.dvd_add_left (dvd_pow_self 2 (by omega : b - 1 ≠ 0))).mp h2; omega).symm)
    have htot := totient_mul_wval_one_sub_prime_pow 2 b (by omega) v hneg_prim
    rw [show (1 : 𝓞 K) - -((ζi ^ (m * 2 ^ r)) ^ q) = 1 + ζi ^ k by rw [hkt, hq, ← mul_assoc, pow_mul]; ring,
      Nat.totient_prime_pow Nat.prime_two (by omega)] at htot
    simp only [Nat.reduceSub, mul_one] at htot; exact ⟨by omega, Nat.sub_le a r, htot⟩

lemma case_p_eq_two {K : Type*} [Field K] [NumberField K]
    {n B : ℕ} [NeZero (3 * n)] [IsCyclotomicExtension {3 * n} ℚ K]
    (hn : 1 ≤ n) (hB : 0 < B)
    (hB_eq : (B : K) = B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ K)) :
    (padicValNat 2 B : ℝ) * Real.log 2 ≤ 9 * (n : ℝ) * Real.log 2 + 3 * (n : ℝ) * Real.log (3 * (n : ℝ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K; let ζi := hζ.toInteger
  obtain ⟨v, hv_over⟩ := exists_heightOneSpectrum_liesOver (K := K) 2; have := hv_over
  set e := wval v (2 : 𝓞 K); have he_pos : 0 < e := wval_p_pos 2 v
  have he_pos_R : (0 : ℝ) < e := by exact_mod_cast he_pos
  have hsum_B := e_mul_padicValNat_B_eq_sum (p := 2) hB hB_eq v
  set a := padicValNat 2 (3 * n); set m := (3 * n) / 2 ^ a
  have h3n : 3 * n = 2 ^ a * m := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at h3n; omega
  have hm_odd : ¬ 2 ∣ m := fun ⟨r, hr⟩ => by
    have := (padicValNat_dvd_iff_le (by omega : 3 * n ≠ 0)).mp (show 2 ^ (a + 1) ∣ 3 * n from ⟨r, by rw [h3n, hr, pow_succ]; ring⟩); omega
  have hζi_pow : ζi ^ (3 * n) = 1 := hζ.toInteger_isPrimitiveRoot.pow_eq_one
  have hinv_sub : ∀ k < 3 * n, ζi ^ k * ζi ^ (3 * n - k) = 1 := fun k hk => by rw [← pow_add, Nat.add_sub_of_le hk.le, hζi_pow]
  let F (rs : AntiIdx n) : 𝓞 K := F_root n ζi rs.1.1.val rs.1.2.val
  let isBad (rs : AntiIdx n) : Prop := 2 * antiA rs = 3 * n ∨ 2 * antiB rs = 3 * n ∨ 2 * (antiA rs + antiB rs) = 3 * n
  classical
  let S_bad := univ.filter isBad; let S_good := univ.filter (fun rs => ¬ isBad rs)
  have h8w : wval v (8 : 𝓞 K) = 3 * e := by rw [show (8 : 𝓞 K) = (2 : 𝓞 K) ^ 3 by norm_num, wval_pow v (by norm_num)]
  have hbad_val : ∀ rs ∈ S_bad, wval v (F rs) = 3 * e := fun rs hrs => by
    dsimp [F]; rw [F_root_eq_anti, F_laurent_two_identity (hinv_sub _ (antiA_lt rs)) (hinv_sub _ (antiB_lt rs))]
    have hneg1 : ∀ k, 0 < k → k < 3 * n → 2 * k = 3 * n → 1 + ζi ^ k = 0 := fun k hk0 hkl h2k => by
      have hne1 : ζi ^ k ≠ 1 := fun h1 => by have := Nat.le_of_dvd hk0 (hζ.toInteger_isPrimitiveRoot.dvd_of_pow_eq_one k h1); omega
      rw [(sq_eq_one_iff.mp (by rw [← pow_mul, mul_comm, h2k, hζi_pow])).resolve_left hne1]; ring
    have hz : (1 + ζi ^ antiA rs) * (1 + ζi ^ antiB rs) * (1 + ζi ^ antiA rs * ζi ^ antiB rs) = 0 := by
      rcases (mem_filter.mp hrs).2 with h | h | h
      · rw [hneg1 _ (antiA_pos rs) (antiA_lt rs) h]; ring
      · rw [hneg1 _ (antiB_pos rs) (antiB_lt rs) h]; ring
      · rw [← pow_add, hneg1 _ (antiAB_pos rs) (antiAB_lt rs) h]; ring
    rw [hz, zero_mul, zero_mul, sub_zero, h8w]
  have hfA : ∀ t, (univ.filter (antiA · = t)).card ≤ n := fun t => card_filter_anti_eq_le antiA t fun r1 r2 h1 h2 hr => by unfold antiA at h1 h2; omega
  have hfB : ∀ t, (univ.filter (antiB · = t)).card ≤ n := fun t => card_filter_anti_eq_le antiB t fun r1 r2 h1 h2 hr => by have := r1.2.2.1; have := r2.2.2.1; unfold antiB at h1 h2; omega
  have hfAB : ∀ t, (univ.filter (fun rs : AntiIdx n => antiA rs + antiB rs = t)).card ≤ n := fun t =>
    card_filter_anti_eq_le (fun rs => antiA rs + antiB rs) t fun r1 r2 h1 h2 hr => by have := r1.2.2.1; have := r2.2.2.1; unfold antiA antiB at h1 h2; omega
  have hbad_card : S_bad.card ≤ 3 * n := by
    have hsub : S_bad ⊆ (univ.filter (antiA · = 3 * n / 2)) ∪
        ((univ.filter (antiB · = 3 * n / 2)) ∪ (univ.filter (fun rs : AntiIdx n => antiA rs + antiB rs = 3 * n / 2))) := fun rs hrs => by
      simp only [mem_union, mem_filter, mem_univ, true_and]
      rcases (mem_filter.mp hrs).2 with h | h | h
      · left; omega
      · right; left; omega
      · right; right; omega
    exact (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add (hfA _)
      ((card_union_le _ _).trans (Nat.add_le_add (hfB _) (hfAB _)))).trans (by omega)))
  have hbad_sum : (∑ rs ∈ S_bad, (wval v (F rs) : ℝ)) ≤ 9 * n * e := by
    rw [sum_congr rfl fun rs hrs => by rw [hbad_val rs hrs], sum_const, nsmul_eq_mul]
    have : (S_bad.card : ℝ) ≤ 3 * n := by exact_mod_cast hbad_card
    push_cast; nlinarith
  have hgood_val : ∀ rs ∈ S_good, wval v (F rs) =
      wval v (1 + ζi ^ antiA rs) + wval v (1 + ζi ^ antiB rs) + wval v (1 + ζi ^ (antiA rs + antiB rs)) := fun rs hrs => by
    have hng : ¬ isBad rs := by simpa using (mem_filter.mp hrs).2
    have hA := wval_one_add_root_two h3n hm_pos hm_odd v (antiA_pos rs) (antiA_lt rs) fun h => hng (Or.inl h)
    have hB' := wval_one_add_root_two h3n hm_pos hm_odd v (antiB_pos rs) (antiB_lt rs) fun h => hng (Or.inr (Or.inl h))
    have hAB := wval_one_add_root_two h3n hm_pos hm_odd v (antiAB_pos rs) (antiAB_lt rs) fun h => hng (Or.inr (Or.inr h))
    have hhalf : ∀ k, 0 < k → k < 3 * n → 2 * k ≠ 3 * n → 2 * wval v (1 + ζi ^ k) ≤ e := fun k hk0 hkl hkne => by
      have hW := wval_one_add_root_two h3n hm_pos hm_odd v hk0 hkl hkne
      by_cases hmk : m ∣ k
      · obtain ⟨hb2, _, htot⟩ := hW.2.2 hmk
        have h2le : 2 ≤ 2 ^ (a - padicValNat 2 (k / m) - 1) := by calc 2 = 2 ^ 1 := by norm_num
                                                                      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
        exact (Nat.mul_le_mul_right _ h2le).trans htot.le
      · rw [hW.2.1 hmk, mul_zero]; exact Nat.zero_le _
    have hXi : IsUnit (ζi ^ (3 * n - antiA rs)) := ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hinv_sub _ (antiA_lt rs)), rfl⟩
    have hYi : IsUnit (ζi ^ (3 * n - antiB rs)) := ⟨Units.mkOfMulEqOne _ _ (by rw [mul_comm]; exact hinv_sub _ (antiB_lt rs)), rfl⟩
    set Q := (1 + ζi ^ antiA rs) * (1 + ζi ^ antiB rs) * (1 + ζi ^ antiA rs * ζi ^ antiB rs) * ζi ^ (3 * n - antiA rs) * ζi ^ (3 * n - antiB rs)
    have hpn : Q ≠ 0 := by dsimp [Q]; rw [← pow_add]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hA.1 hB'.1) hAB.1) hXi.ne_zero) hYi.ne_zero
    have hpw : wval v Q = wval v (1 + ζi ^ antiA rs) + wval v (1 + ζi ^ antiB rs) + wval v (1 + ζi ^ (antiA rs + antiB rs)) := by
      dsimp [Q]; rw [← pow_add, wval_mul v (mul_ne_zero (mul_ne_zero (mul_ne_zero hA.1 hB'.1) hAB.1) hXi.ne_zero) hYi.ne_zero,
        wval_mul v (mul_ne_zero (mul_ne_zero hA.1 hB'.1) hAB.1) hXi.ne_zero,
        wval_mul v (mul_ne_zero hA.1 hB'.1) hAB.1, wval_mul v hA.1 hB'.1,
        wval_eq_zero_of_isUnit v hXi, wval_eq_zero_of_isUnit v hYi, add_zero, add_zero]
    have hlt8 : wval v Q < wval v (8 : 𝓞 K) := by
      rw [hpw, h8w]
      have := hhalf _ (antiA_pos rs) (antiA_lt rs) fun h => hng (Or.inl h)
      have := hhalf _ (antiB_pos rs) (antiB_lt rs) fun h => hng (Or.inr (Or.inl h))
      have := hhalf _ (antiAB_pos rs) (antiAB_lt rs) fun h => hng (Or.inr (Or.inr h)); omega
    dsimp [F]; rw [F_root_eq_anti, F_laurent_two_identity (hinv_sub _ (antiA_lt rs)) (hinv_sub _ (antiB_lt rs)),
      wval_sub_eq_right_of_lt v (by norm_num) hpn hlt8, hpw]
  have hsum_single : ∀ (f : AntiIdx n → ℕ), (∀ rs, 0 < f rs ∧ f rs < 3 * n) →
      (∀ rs ∈ S_good, 2 * f rs ≠ 3 * n) → (∀ t, (univ.filter (f · = t)).card ≤ n) →
      (∑ rs ∈ S_good, (wval v (1 + ζi ^ f rs) : ℝ)) ≤ (a : ℝ) * n * e := fun f hfr hfn hff => by
    let S_div := S_good.filter (m ∣ f ·); let lvl (rs : AntiIdx n) := a - padicValNat 2 (f rs / m)
    have hse : (∑ rs ∈ S_good, (wval v (1 + ζi ^ f rs) : ℝ)) = ∑ rs ∈ S_div, (wval v (1 + ζi ^ f rs) : ℝ) :=
      (sum_subset (filter_subset _ _) fun rs hrs hnot => by
        rw [(wval_one_add_root_two h3n hm_pos hm_odd v (hfr rs).1 (hfr rs).2 (hfn rs hrs)).2.1
          fun hm => hnot (mem_filter.mpr ⟨hrs, hm⟩), Nat.cast_zero]).symm
    have hlm : ∀ rs ∈ S_div, lvl rs ∈ Icc 2 a := fun rs hrs => by
      obtain ⟨hb2, hba, _⟩ := (wval_one_add_root_two h3n hm_pos hm_odd v (hfr rs).1 (hfr rs).2
        (hfn rs (mem_filter.mp hrs).1)).2.2 (mem_filter.mp hrs).2
      exact mem_Icc.mpr ⟨hb2, hba⟩
    rw [hse, ← sum_fiberwise_of_maps_to hlm]
    have hlb : ∀ b ∈ Icc 2 a, (∑ rs ∈ S_div.filter (lvl · = b), (wval v (1 + ζi ^ f rs) : ℝ)) ≤ (n : ℝ) * e := by
      intro b hb; obtain ⟨hb2, hba⟩ := mem_Icc.mp hb; set T := S_div.filter (lvl · = b)
      have hvb : ∀ rs ∈ T, (wval v (1 + ζi ^ f rs) : ℝ) = (e : ℝ) / (2 : ℝ) ^ (b - 1) := fun rs hrs => by
        obtain ⟨_, _, htot⟩ := (wval_one_add_root_two h3n hm_pos hm_odd v (hfr rs).1 (hfr rs).2
          (hfn rs (mem_filter.mp (mem_filter.mp hrs).1).1)).2.2 (mem_filter.mp (mem_filter.mp hrs).1).2
        change 2 ^ (lvl rs - 1) * wval v (1 + ζi ^ f rs) = e at htot
        rw [(mem_filter.mp hrs).2] at htot
        rw [eq_div_iff (pow_ne_zero _ (by norm_num : (2 : ℝ) ≠ 0)), mul_comm]; exact_mod_cast htot
      have hcb : T.card ≤ 2 ^ (b - 1) * n := by
        let uOf (rs : AntiIdx n) := (f rs / m / 2 ^ (a - b)) / 2
        have hum : ∀ rs ∈ T, uOf rs ∈ range (2 ^ (b - 1)) := fun rs hrs => by
          have ht_lt : f rs / m < 2 ^ a := by have := Nat.mul_div_cancel' (mem_filter.mp (mem_filter.mp hrs).1).2; have := (hfr rs).2; nlinarith
          have hql : f rs / m / 2 ^ (a - b) < 2 ^ b := by rw [Nat.div_lt_iff_lt_mul (pow_pos (by norm_num) _), mul_comm, ← pow_add, Nat.sub_add_cancel hba]; exact ht_lt
          rw [mem_range, Nat.div_lt_iff_lt_mul (by norm_num), ← pow_succ, Nat.sub_add_cancel (by omega)]; exact hql
        have hbi : T = (range (2 ^ (b - 1))).biUnion (fun u => T.filter (uOf · = u)) := by
          ext rs; simp only [mem_biUnion, mem_filter]
          exact ⟨fun h => ⟨uOf rs, hum rs h, h, rfl⟩, fun ⟨_, _, h, _⟩ => h⟩
        rw [hbi, card_biUnion fun x _ y _ hxy => disjoint_filter.mpr fun _ _ hx hy => hxy (hx.symm.trans hy)]
        calc ∑ u ∈ range (2 ^ (b - 1)), (T.filter (uOf · = u)).card
            ≤ ∑ _u ∈ range (2 ^ (b - 1)), n := sum_le_sum fun u _ => (card_le_card fun rs hrs => by
              have h1 := (mem_filter.mp hrs).1; have hu := (mem_filter.mp hrs).2
              have hmk := (mem_filter.mp (mem_filter.mp h1).1).2; have hlb' := (mem_filter.mp h1).2
              have ht_pos : 0 < f rs / m := by have := Nat.mul_div_cancel' hmk; have := (hfr rs).1; nlinarith
              have hpad : padicValNat 2 (f rs / m) = a - b := by
                have hlt : padicValNat 2 (f rs / m) < a := by
                  by_contra hge; push Not at hge
                  have := Nat.le_of_dvd ht_pos ((pow_dvd_pow 2 hge).trans pow_padicValNat_dvd)
                  have := Nat.mul_div_cancel' hmk; have := (hfr rs).2; nlinarith
                change a - padicValNat 2 (f rs / m) = b at hlb'; omega
              have hdab : 2 ^ (a - b) ∣ f rs / m := hpad ▸ pow_padicValNat_dvd
              have hq_odd : (f rs / m / 2 ^ (a - b)) % 2 = 1 := by
                have : ¬ 2 ∣ f rs / m / 2 ^ (a - b) := fun ⟨w, hw⟩ => by
                  have := (padicValNat_dvd_iff_le ht_pos.ne').mp (show 2 ^ (a - b + 1) ∣ f rs / m from
                    ⟨w, by rw [← Nat.mul_div_cancel' hdab, hw, pow_succ]; ring⟩); omega
                omega
              have hqeq : f rs / m / 2 ^ (a - b) = 2 * u + 1 := by have := Nat.div_add_mod (f rs / m / 2 ^ (a - b)) 2; change _ / 2 = u at hu; omega
              simp only [mem_filter, mem_univ, true_and]
              rw [← Nat.mul_div_cancel' hmk, ← Nat.mul_div_cancel' hdab, hqeq]).trans (hff _)
          _ = 2 ^ (b - 1) * n := by simp
      rw [sum_congr rfl hvb, sum_const, nsmul_eq_mul]
      calc (T.card : ℝ) * (e / (2 : ℝ) ^ (b - 1)) ≤ ((2 : ℝ) ^ (b - 1) * n) * (e / (2 : ℝ) ^ (b - 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcb) (by positivity)
        _ = (n : ℝ) * e := by field_simp [(by positivity : (2 : ℝ) ^ (b - 1) ≠ 0)]
    calc ∑ b ∈ Icc 2 a, ∑ rs ∈ S_div.filter (lvl · = b), (wval v (1 + ζi ^ f rs) : ℝ)
        ≤ ((Icc 2 a).card : ℝ) * ((n : ℝ) * e) := by simpa [sum_const, nsmul_eq_mul] using sum_le_sum hlb
      _ ≤ (a : ℝ) * n * e := by
          have : ((Icc 2 a).card : ℝ) ≤ a := by exact_mod_cast (by simp only [Nat.card_Icc]; omega : (Icc 2 a).card ≤ a)
          have : (0 : ℝ) ≤ n * e := by positivity
          nlinarith
  have hgood_sum : (∑ rs ∈ S_good, (wval v (F rs) : ℝ)) ≤ 3 * (a : ℝ) * n * e := by
    have hrew : (∑ rs ∈ S_good, (wval v (F rs) : ℝ)) = (∑ rs ∈ S_good, (wval v (1 + ζi ^ antiA rs) : ℝ)) +
        (∑ rs ∈ S_good, (wval v (1 + ζi ^ antiB rs) : ℝ)) + (∑ rs ∈ S_good, (wval v (1 + ζi ^ (antiA rs + antiB rs)) : ℝ)) := by
      rw [← sum_add_distrib, ← sum_add_distrib]; exact sum_congr rfl fun rs hrs => by rw [hgood_val rs hrs]; push_cast; rfl
    rw [hrew]
    have hA := hsum_single antiA (fun rs => ⟨antiA_pos rs, antiA_lt rs⟩) (fun rs hrs h => (mem_filter.mp hrs).2 (Or.inl h)) hfA
    have hB' := hsum_single antiB (fun rs => ⟨antiB_pos rs, antiB_lt rs⟩) (fun rs hrs h => (mem_filter.mp hrs).2 (Or.inr (Or.inl h))) hfB
    have hAB := hsum_single (fun rs => antiA rs + antiB rs) (fun rs => ⟨antiAB_pos rs, antiAB_lt rs⟩)
      (fun rs hrs h => (mem_filter.mp hrs).2 (Or.inr (Or.inr h))) hfAB
    linarith
  have hcast : (e : ℝ) * padicValNat 2 B = ∑ rs : AntiIdx n, (wval v (F rs) : ℝ) := by exact_mod_cast hsum_B
  have hsplit : ∑ rs : AntiIdx n, (wval v (F rs) : ℝ) = (∑ rs ∈ S_bad, (wval v (F rs) : ℝ)) + (∑ rs ∈ S_good, (wval v (F rs) : ℝ)) := by
    simpa [S_bad, S_good] using (sum_filter_add_sum_filter_not univ isBad fun rs : AntiIdx n => (wval v (F rs) : ℝ)).symm
  have hpadic_le : (padicValNat 2 B : ℝ) ≤ 9 * n + 3 * a * n := by nlinarith
  have halog : (a : ℝ) * Real.log 2 ≤ Real.log (3 * (n : ℝ)) := by
    have hlog := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ) ^ a) (by exact_mod_cast (by nlinarith : 2 ^ a ≤ 3 * n) : (2 : ℝ) ^ a ≤ 3 * n)
    rwa [Real.log_pow] at hlog
  calc (padicValNat 2 B : ℝ) * Real.log 2
      ≤ (9 * n + 3 * a * n) * Real.log 2 := mul_le_mul_of_nonneg_right hpadic_le (Real.log_nonneg (by norm_num))
    _ = 9 * n * Real.log 2 + 3 * n * (a * Real.log 2) := by ring
    _ ≤ 9 * n * Real.log 2 + 3 * n * Real.log (3 * n) := by linarith [mul_le_mul_of_nonneg_left halog (by positivity : (0 : ℝ) ≤ 3 * n)]

private lemma F_laurent_three_identity {R : Type*} [CommRing R] {x xi y yi : R}
    (hx : x * xi = 1) (hy : y * yi = 1) :
    F_laurent x xi y yi = 9 - (1 + x + x * y) * (1 + xi + xi * yi) := by
  unfold F_laurent
  have h : (1 + x + x * y) * (1 + xi + xi * yi) = 1 + xi + xi * yi + x + (x * xi) + (x * xi) * yi +
      x * y + (x * xi) * y + (x * xi) * (y * yi) := by ring
  rw [h, hx, hy]; ring

private lemma char3_both_ST_eq_zero_imp {k : Type*} [Field k] [CharP k 3] {a b : k}
    (ha : a ≠ 0) (hb : b ≠ 0) (hS : 1 + a + a * b = 0) (hT : 1 + a⁻¹ + a⁻¹ * b⁻¹ = 0) :
    a = 1 ∧ b = 1 := by
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have hab : a * b = -(1 + a) := by linear_combination hS
  have hT' : a * b + b + 1 = 0 := by
    have := congr_arg (a * b * ·) hT
    rw [show a * b * (1 + a⁻¹ + a⁻¹ * b⁻¹) = a * b + b + 1 by field_simp [ha, hb], mul_zero] at this; exact this
  have hT2 : a * (a * b) + a * b + a = 0 := by
    have := congr_arg (a * ·) hT'; rw [mul_zero] at this; linear_combination this
  rw [hab] at hT2
  have ha1 : a = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero (show (a - 1) ^ 2 = 0 by linear_combination -hT2 - a * h3))
  exact ⟨ha1, by rw [ha1] at hS; linear_combination hS - h3⟩

private lemma zmod_neg_val {m : ℕ} [NeZero m] (u : ZMod m) : (-u).val = (m - u.val % m) % m := by
  rw [Nat.mod_eq_of_lt (ZMod.val_lt u)]
  by_cases hu : u.val = 0
  · simp [ZMod.val_injective m (by simpa using hu : u.val = (0 : ZMod m).val)]
  · have hlt : m - u.val < m := Nat.sub_lt (NeZero.pos m) (Nat.pos_of_ne_zero hu)
    rw [Nat.mod_eq_of_lt hlt]
    have h1 : ((-u).val : ZMod m) = ((m - u.val : ℕ) : ZMod m) := by
      rw [ZMod.natCast_zmod_val, Nat.cast_sub (ZMod.val_lt u).le, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val]
    have := (ZMod.natCast_eq_natCast_iff' _ _ _).mp h1
    rwa [Nat.mod_eq_of_lt (ZMod.val_lt (-u)), Nat.mod_eq_of_lt hlt] at this

private lemma pow_neg_zmod_prime_pow {R : Type*} [Monoid R] {p a b : ℕ} [hp : Fact p.Prime]
    (hba : b ≤ a) {ξ : R} (Z : ZMod (p ^ a)) {t : ℕ} (_ht : t < p ^ b)
    (hZ : Z.val = p ^ (a - b) * t) :
    ξ ^ (-Z).val = (ξ ^ (p ^ (a - b))) ^ ((p ^ b - t) % p ^ b) := by
  have : NeZero (p ^ a) := ⟨(pow_pos hp.out.pos a).ne'⟩
  by_cases ht0 : t = 0
  · have hZ0 : Z = 0 := ZMod.val_injective _ (by rw [hZ, ht0, mul_zero]; simp)
    simp [hZ0, ht0]
  · have hneg := zmod_neg_val Z
    rw [Nat.mod_eq_of_lt (ZMod.val_lt Z),
      Nat.mod_eq_of_lt (Nat.sub_lt (pow_pos hp.out.pos a) (by rw [hZ]; exact mul_pos (pow_pos hp.out.pos _) (Nat.pos_of_ne_zero ht0)))] at hneg
    have hsub : p ^ a - Z.val = p ^ (a - b) * (p ^ b - t) := by
      rw [hZ, show p ^ a = p ^ (a - b) * p ^ b by rw [← pow_add, Nat.sub_add_cancel hba], ← Nat.mul_sub]
    rw [hneg, hsub, pow_mul, Nat.mod_eq_of_lt (Nat.sub_lt (pow_pos hp.out.pos b) (Nat.pos_of_ne_zero ht0))]

private lemma wval_F_three_unramified_le_one {K₀ : Type*} [Field K₀] [NumberField K₀]
    {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K₀] (h3m : ¬ 3 ∣ m)
    (v₀ : HeightOneSpectrum (𝓞 K₀)) [v₀.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {ω : K₀} (hω : IsPrimitiveRoot ω m) (i j : ℕ) (hij : ¬ (m ∣ i ∧ m ∣ j)) :
    let ωi : 𝓞 K₀ := hω.toInteger
    wval v₀ (F_laurent (ωi ^ i) (ωi ^ ((m - i % m) % m))
      (ωi ^ j) (ωi ^ ((m - j % m) % m))) ≤ 1 := by
  intro ωi; have hm := NeZero.pos m; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let α := ωi ^ i; let αi := ωi ^ ((m - i % m) % m)
  let β := ωi ^ j; let βi := ωi ^ ((m - j % m) % m)
  let F0 := F_laurent α αi β βi
  have hωi : IsPrimitiveRoot ωi m := hω.toInteger_isPrimitiveRoot
  have hinv := pow_mul_inv_mod hm hωi.pow_eq_one
  by_contra hgt; push Not at hgt
  obtain ⟨σ_p, -, hσ_ω, hσ_w⟩ := frob_gal_spec 3 m h3m v₀ hω
  let σ := galRestrict ℤ ℚ K₀ (𝓞 K₀) σ_p
  have hσ_ω' : σ ωi = ωi ^ 3 := hσ_ω
  have hσF0 : σ F0 = F_laurent (α ^ 3) (αi ^ 3) (β ^ 3) (βi ^ 3) := by
    simp only [F0, F_laurent, α, αi, β, βi, map_sub, map_mul, map_pow, map_ofNat, hσ_ω']
    have hc : ∀ k, (ωi ^ 3) ^ k = (ωi ^ k) ^ 3 := fun k => by rw [← pow_mul, mul_comm, pow_mul]
    simp only [hc]
  let S := 1 + α + α * β; let T := 1 + αi + αi * βi
  let U := (1 + α) * (α + α * β) * (α * β + 1); let V := (1 + αi) * (αi + αi * βi) * (αi * βi + 1)
  have hF0_eq : F0 = 9 - S * T := F_laurent_three_identity (hinv i) (hinv j)
  have hσF0_eq : σ F0 = 9 - (1 + α ^ 3 + α ^ 3 * β ^ 3) * (1 + αi ^ 3 + αi ^ 3 * βi ^ 3) := by
    rw [hσF0]; exact F_laurent_three_identity (by rw [← mul_pow, hinv i, one_pow]) (by rw [← mul_pow, hinv j, one_pow])
  let G : 𝓞 K₀ := 240 - 81 * S * T + 9 * S ^ 2 * T ^ 2 - U * T ^ 3 - V * S ^ 3 + 3 * U * V
  have hG_id : F0 ^ 3 - σ F0 = (3 : 𝓞 K₀) * G := by
    rw [hσF0_eq, hF0_eq, show 1 + α ^ 3 + α ^ 3 * β ^ 3 = S ^ 3 - 3 * U by dsimp [S, U]; ring,
      show 1 + αi ^ 3 + αi ^ 3 * βi ^ 3 = T ^ 3 - 3 * V by dsimp [T, V]; ring]; dsimp [G]; ring
  have hF0m : F0 ∈ v₀.asIdeal ^ 2 := by
    by_cases h0 : F0 = 0; · simp [h0]
    · exact (le_wval_iff_mem_pow v₀ h0 2).mp hgt
  have hσF0m : σ F0 ∈ v₀.asIdeal ^ 2 := by
    by_cases h0 : σ F0 = 0; · simp [h0]
    · exact (le_wval_iff_mem_pow v₀ h0 2).mp (by rw [hσ_w]; exact hgt)
  have hF01 : F0 ∈ v₀.asIdeal := Ideal.pow_le_self (by norm_num) hF0m
  have hGm : G ∈ v₀.asIdeal := by
    by_cases hG0 : G = 0; · simp [hG0]
    · have hw3 : wval v₀ (3 : 𝓞 K₀) = 1 := by
        change wval v₀ ((3 : ℕ) : 𝓞 K₀) = 1
        rw [wval_p_eq_ramificationIdx 3 v₀, IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd 3 K₀ v₀.asIdeal h3m]
      have h3Gm : (3 : 𝓞 K₀) * G ∈ v₀.asIdeal ^ 2 := by
        rw [← hG_id]; exact (v₀.asIdeal ^ 2).sub_mem
          (by rw [show F0 ^ 3 = F0 ^ 2 * F0 by ring]; exact (v₀.asIdeal ^ 2).mul_mem_right F0 (Ideal.pow_mem_pow hF01 2)) hσF0m
      have h2 := (le_wval_iff_mem_pow v₀ (mul_ne_zero (by norm_num) hG0) 2).mpr h3Gm
      rw [wval_mul v₀ (by norm_num) hG0, hw3] at h2; exact (wval_pos_iff v₀ hG0).mp (by omega)
  have := v₀.isMaximal; let : Field (𝓞 K₀ ⧸ v₀.asIdeal) := Ideal.Quotient.field v₀.asIdeal
  have := charP_quotient_of_liesOver 3 v₀
  have h3z : (3 : 𝓞 K₀ ⧸ v₀.asIdeal) = 0 := CharP.cast_eq_zero _ 3
  let mk := Ideal.Quotient.mk v₀.asIdeal
  have hmk_ne : ∀ u ui, u * ui = 1 → mk u ≠ 0 := fun u ui h h0 => by
    have := congr_arg mk h; rw [map_mul, map_one, h0, zero_mul] at this; exact zero_ne_one this
  have hmkα := hmk_ne α αi (hinv i); have hmkβ := hmk_ne β βi (hinv j)
  have hmkαi : mk αi = (mk α)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hinv i, map_one])
  have hmkβi : mk βi = (mk β)⁻¹ := eq_inv_of_mul_eq_one_right (by rw [← map_mul, hinv j, map_one])
  have hST0 : mk S * mk T = 0 := by
    have hm := (Ideal.Quotient.eq_zero_iff_mem).mpr hF01
    rw [hF0_eq, map_sub, map_mul, map_ofNat] at hm; linear_combination -hm + 3 * h3z
  have hG0 : mk U * (mk T) ^ 3 + mk V * (mk S) ^ 3 = 0 := by
    have hm := (Ideal.Quotient.eq_zero_iff_mem).mpr hGm
    simp only [G, map_add, map_sub, map_mul, map_pow, map_ofNat] at hm
    linear_combination -hm + (80 - 27 * mk S * mk T + 3 * mk S ^ 2 * mk T ^ 2 + mk U * mk V) * h3z
  have hUV : ∀ x y : 𝓞 K₀ ⧸ v₀.asIdeal, x ≠ 0 → y ≠ 0 → 1 + x + x * y = 0 →
      (1 + x) * (x + x * y) * (x * y + 1) ≠ 0 := fun x y hx hy hs => by
    rw [show 1 + x = -(x * y) by linear_combination hs, show x + x * y = -1 by linear_combination hs,
      show x * y + 1 = -x by linear_combination hs]
    exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hx hy)) (neg_ne_zero.mpr one_ne_zero)) (neg_ne_zero.mpr hx)
  have hboth : mk S = 0 ∧ mk T = 0 := by
    rcases mul_eq_zero.mp hST0 with hS0 | hT0
    · rw [hS0, zero_pow (by norm_num), mul_zero, add_zero] at hG0
      exact ⟨hS0, eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hG0).resolve_left (by
        simpa [U] using hUV (mk α) (mk β) hmkα hmkβ (by simpa [S] using hS0)))⟩
    · rw [hT0, zero_pow (by norm_num), mul_zero, zero_add] at hG0
      exact ⟨eq_zero_of_pow_eq_zero ((mul_eq_zero.mp hG0).resolve_left (by
        simpa [V] using hUV (mk αi) (mk βi) (hmkαi ▸ inv_ne_zero hmkα) (hmkβi ▸ inv_ne_zero hmkβ) (by simpa [T] using hT0))), hT0⟩
  obtain ⟨ha1, hb1⟩ := char3_both_ST_eq_zero_imp hmkα hmkβ (by simpa [S] using hboth.1)
    (by rw [← hmkαi, ← hmkβi]; simpa [T] using hboth.2)
  have hdiv : ∀ k, mk (ωi ^ k) = 1 → m ∣ k := fun k hk1 => by
    have hpm : ωi ^ k = ωi ^ (k % m) := by
      conv_lhs => rw [← Nat.div_add_mod k m, pow_add, pow_mul, hωi.pow_eq_one, one_pow, one_mul]
    rw [hpm] at hk1; by_contra hnd
    have hmem : 1 - ωi ^ (k % m) ∈ v₀.asIdeal := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; change 1 - mk (ωi ^ (k % m)) = 0; rw [hk1, sub_self]
    exact one_sub_root_not_mem_of_not_dvd 3 m hm h3m v₀ hωi
      (Nat.pos_of_ne_zero fun h0 => hnd (Nat.dvd_of_mod_eq_zero h0)) (Nat.mod_lt k hm) hmem
  exact hij ⟨hdiv i ha1, hdiv j hb1⟩

private lemma wval_three_root_props {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {b : ℕ} (hb : 1 ≤ b) {η : 𝓞 K} (hη : IsPrimitiveRoot η (3 ^ b)) :
    η - 1 ≠ 0 ∧ 0 < wval v (η - 1) ∧ 2 * 3 ^ (b - 1) * wval v (η - 1) = wval v (3 : 𝓞 K) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have htot := totient_mul_wval_sub_one_prime_pow 3 b hb v hη
  rw [Nat.totient_prime_pow Nat.prime_three hb, show 3 ^ (b - 1) * (3 - 1) = 2 * 3 ^ (b - 1) by omega] at htot
  have hne : η - 1 ≠ 0 := fun h0 => by
    have h1 : 3 ^ b = 1 := (sub_eq_zero.mp h0 ▸ hη).unique IsPrimitiveRoot.one
    have h2 : 1 < 3 ^ b := one_lt_pow₀ (by norm_num) (by omega); omega
  have he := wval_p_pos 3 v
  have hpos : 0 < wval v (η - 1) := by
    by_contra h
    have h0 : wval v (η - 1) = 0 := by omega
    rw [h0, mul_zero] at htot; omega
  exact ⟨hne, hpos, htot⟩

private lemma wval_one_add_three_pow_le {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {b : ℕ} (hb : 2 ≤ b) {η : 𝓞 K} (hη : IsPrimitiveRoot η (3 ^ b))
    (c d : ℕ) (hcd : ¬ (3 ∣ c ∧ 3 ∣ d)) :
    1 + η ^ c + η ^ (c + d) ≠ 0 ∧ wval v (1 + η ^ c + η ^ (c + d)) ≤ 2 * wval v (η - 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hϖ_ne, hϖ_pos, htot⟩ := wval_three_root_props v (by omega) hη
  set ϖ := η - 1; set e := wval v (3 : 𝓞 K); set P := v.asIdeal
  have h3p : 3 ≤ 3 ^ (b - 1) := (show 3 = 3 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
  have he_ge : 6 * wval v ϖ ≤ e := by nlinarith
  obtain ⟨r₁, hr₁⟩ := one_add_pow_trunc ϖ c 3; obtain ⟨r₂, hr₂⟩ := one_add_pow_trunc ϖ (c + d) 3
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, Nat.cast_one, mul_one] at hr₁ hr₂
  have hexp : 1 + η ^ c + η ^ (c + d) = ((3 : 𝓞 K) + ((2 * c + d : ℕ) : 𝓞 K) * ϖ) +
      (((c.choose 2 + (c + d).choose 2 : ℕ) : 𝓞 K) * ϖ ^ 2 + ϖ ^ 3 * (r₁ + r₂)) := by
    rw [show η = 1 + ϖ by ring, hr₁, hr₂]; push_cast; ring
  have h3m : ∀ k ≤ e, (3 : 𝓞 K) ∈ P ^ k := fun k hk => (le_wval_iff_mem_pow v (by norm_num) k).mp hk
  have hϖm : ∀ j k, k ≤ j * wval v ϖ → ∀ x : 𝓞 K, ϖ ^ j * x ∈ P ^ k := fun j k hk x =>
    (P ^ k).mul_mem_right x ((le_wval_iff_mem_pow v (pow_ne_zero j hϖ_ne) k).mp (by rw [wval_pow v hϖ_ne]; omega))
  have hw0 : ∀ k : ℕ, ¬ 3 ∣ k → wval v (k : 𝓞 K) = 0 := fun k hk => by
    have hk0 : k ≠ 0 := fun h0 => hk (h0 ▸ dvd_zero 3)
    rw [wval_natCast_eq 3 v hk0, padicValNat.eq_zero_of_not_dvd hk, mul_zero]
  by_cases h3L : 3 ∣ 2 * c + d
  · set A2 := c.choose 2 + (c + d).choose 2
    have hA2 : ¬ 3 ∣ A2 := fun hdiv => by
      have h2m : 2 * A2 = c * (c - 1) + (c + d) * (c + d - 1) := by
        rw [mul_add, Nat.choose_two_right, Nat.choose_two_right,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self c).two_dvd,
          Nat.mul_div_cancel' (Nat.even_mul_pred_self (c + d)).two_dvd]
      have h0 := Nat.mod_eq_zero_of_dvd (h2m ▸ dvd_mul_of_dvd_right hdiv 2)
      have hc_nd : ¬ 3 ∣ c := fun hc => hcd ⟨hc, by omega⟩
      have hsub1 : (c - 1) % 3 = (c % 3 + 2) % 3 := by omega
      have hsub2 : (c + d - 1) % 3 = ((c + d) % 3 + 2) % 3 := by omega
      have hdm : d % 3 = c % 3 := by omega
      rw [Nat.add_mod, Nat.mul_mod c, Nat.mul_mod (c + d), hsub1, hsub2, Nat.add_mod c d, hdm] at h0
      rcases (by omega : c % 3 = 1 ∨ c % 3 = 2) with h | h <;> rw [h] at h0 <;> norm_num at h0
    have hA2n : (A2 : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => hA2 (h0 ▸ dvd_zero 3)
    have hln : (A2 : 𝓞 K) * ϖ ^ 2 ≠ 0 := mul_ne_zero hA2n (pow_ne_zero 2 hϖ_ne)
    have hlw : wval v ((A2 : 𝓞 K) * ϖ ^ 2) = 2 * wval v ϖ := by
      rw [wval_mul v hA2n (pow_ne_zero 2 hϖ_ne), hw0 A2 hA2, zero_add, wval_pow v hϖ_ne]
    obtain ⟨q, hq⟩ := h3L
    have hLm : ((2 * c + d : ℕ) : 𝓞 K) * ϖ ∈ P ^ (2 * wval v ϖ + 1) := by
      rw [show ((2 * c + d : ℕ) : 𝓞 K) * ϖ = (3 : 𝓞 K) * ((q : 𝓞 K) * ϖ) by rw [hq]; push_cast; ring]
      exact (P ^ _).mul_mem_right _ (h3m _ (by omega))
    have hrem : ((3 : 𝓞 K) + ((2 * c + d : ℕ) : 𝓞 K) * ϖ + ϖ ^ 3 * (r₁ + r₂)) ∈ P ^ (wval v ((A2 : 𝓞 K) * ϖ ^ 2) + 1) := by
      rw [hlw]; exact (P ^ _).add_mem ((P ^ _).add_mem (h3m _ (by omega)) hLm) (hϖm 3 _ (by omega) _)
    rw [show 1 + η ^ c + η ^ (c + d) = (A2 : 𝓞 K) * ϖ ^ 2 + ((3 : 𝓞 K) + ((2 * c + d : ℕ) : 𝓞 K) * ϖ + ϖ ^ 3 * (r₁ + r₂)) by rw [hexp]; ring]
    exact ⟨add_ne_zero_of_mem_pow v hln hrem, by rw [wval_add_of_mem_pow v hln hrem, hlw]⟩
  · set L := 2 * c + d
    have hLn : (L : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr fun h0 => h3L (h0 ▸ dvd_zero 3)
    have hln : (L : 𝓞 K) * ϖ ≠ 0 := mul_ne_zero hLn hϖ_ne
    have hlw : wval v ((L : 𝓞 K) * ϖ) = wval v ϖ := by rw [wval_mul v hLn hϖ_ne, hw0 L h3L, zero_add]
    have hrem : ((3 : 𝓞 K) + (((c.choose 2 + (c + d).choose 2 : ℕ) : 𝓞 K) * ϖ ^ 2 + ϖ ^ 3 * (r₁ + r₂))) ∈ P ^ (wval v ((L : 𝓞 K) * ϖ) + 1) := by
      rw [hlw]; refine (P ^ _).add_mem (h3m _ (by omega)) ((P ^ _).add_mem ?_ (hϖm 3 _ (by omega) _))
      rw [mul_comm]; exact hϖm 2 _ (by omega) _
    rw [show 1 + η ^ c + η ^ (c + d) = (L : 𝓞 K) * ϖ + ((3 : 𝓞 K) + (((c.choose 2 + (c + d).choose 2 : ℕ) : 𝓞 K) * ϖ ^ 2 + ϖ ^ 3 * (r₁ + r₂))) by rw [hexp]; ring]
    exact ⟨add_ne_zero_of_mem_pow v hln hrem, by rw [wval_add_of_mem_pow v hln hrem, hlw]; omega⟩

private lemma wval_F_three_prime_pow_le {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {b : ℕ} (hb : 1 ≤ b) {η : 𝓞 K} (hη : IsPrimitiveRoot η (3 ^ b))
    (c d : ℕ) (hc : c < 3 ^ b) (hd : d < 3 ^ b) (hcd : ¬ (3 ∣ c ∧ 3 ∣ d)) :
    (wval v (F_laurent (η ^ c) (η ^ ((3 ^ b - c) % 3 ^ b))
      (η ^ d) (η ^ ((3 ^ b - d) % 3 ^ b))) : ℝ) / (wval v (3 : 𝓞 K) : ℝ) ≤ 2 / (3 : ℝ) ^ (b - 1) := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  set e := wval v (3 : 𝓞 K)
  have he_pos_R : (0 : ℝ) < e := by exact_mod_cast wval_p_pos 3 v
  have hw9 : wval v (9 : 𝓞 K) = 2 * e := by rw [show (9 : 𝓞 K) = (3 : 𝓞 K) ^ 2 by norm_num, wval_pow v (by norm_num)]
  rcases eq_or_lt_of_le hb with rfl | hb2
  · simp only [Nat.sub_self, pow_zero, div_one]
    have hη3 : η ^ 3 = 1 := by simpa using hη.pow_eq_one
    have hη1 : η ≠ 1 := fun h1 => by have := (h1 ▸ hη).unique IsPrimitiveRoot.one; norm_num at this
    have hcyc : 1 + η + η ^ 2 = 0 := (mul_eq_zero.mp (by rw [show (η - 1) * (1 + η + η ^ 2) = η ^ 3 - 1 by ring, hη3, sub_self])).resolve_left (sub_ne_zero.mpr hη1)
    have hw6 : wval v (6 : 𝓞 K) = e := by
      change wval v ((6 : ℕ) : 𝓞 K) = e
      rw [wval_natCast_eq 3 v (by norm_num), show (6 : ℕ) = 3 * 2 by norm_num,
        padicValNat.mul (by norm_num) (by norm_num), padicValNat.self (by norm_num),
        padicValNat.eq_zero_of_not_dvd (by norm_num), add_zero, mul_one]; rfl
    have hc3 : c < 3 := by simpa using hc
    have hd3 : d < 3 := by simpa using hd
    have h69 : F_laurent (η ^ c) (η ^ ((3 ^ 1 - c) % 3 ^ 1)) (η ^ d) (η ^ ((3 ^ 1 - d) % 3 ^ 1)) = 6 ∨
        F_laurent (η ^ c) (η ^ ((3 ^ 1 - c) % 3 ^ 1)) (η ^ d) (η ^ ((3 ^ 1 - d) % 3 ^ 1)) = 9 := by
      interval_cases c <;> interval_cases d
      · exact absurd ⟨dvd_zero 3, dvd_zero 3⟩ hcd
      all_goals simp only [F_laurent, pow_zero, pow_one, Nat.sub_zero, Nat.mod_self, Nat.reduceSub, Nat.reduceMod]
      · left; linear_combination -2 * hcyc
      · left; linear_combination -2 * hcyc
      · left; linear_combination -2 * hcyc
      · right; linear_combination -3 * hcyc - η * hη3
      · left; linear_combination -2 * hcyc - 2 * hη3
      · left; linear_combination -2 * hcyc
      · left; linear_combination -2 * hcyc - 2 * hη3
      · right; linear_combination -3 * hcyc - η * hη3
    rw [div_le_iff₀ he_pos_R]
    exact_mod_cast (show wval v _ ≤ 2 * e from h69.elim (fun h => by rw [h, hw6]; omega) (fun h => by rw [h, hw9]))
  · set ϖ := η - 1; set ci := (3 ^ b - c) % 3 ^ b; set di := (3 ^ b - d) % 3 ^ b
    obtain ⟨_, hϖ_pos, he_eq⟩ := wval_three_root_props v (by omega) hη
    have h3p : 3 ≤ 3 ^ (b - 1) := (show 3 = 3 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have hS := wval_one_add_three_pow_le v hb2 hη c d hcd
    have hT := wval_one_add_three_pow_le v hb2 hη d c fun ⟨h1, h2⟩ => hcd ⟨h2, h1⟩
    have hinv : ∀ k < 3 ^ b, η ^ k * η ^ ((3 ^ b - k) % 3 ^ b) = 1 := fun k hk => by
      simpa [Nat.mod_eq_of_lt hk] using pow_mul_inv_mod (pow_pos (by norm_num) b) hη.pow_eq_one k
    have hXi := hinv c hc; have hYi := hinv d hd
    have hU : IsUnit (η ^ ci * η ^ di) := ⟨Units.mkOfMulEqOne _ (η ^ c * η ^ d) (by
      rw [show η ^ ci * η ^ di * (η ^ c * η ^ d) = (η ^ c * η ^ ci) * (η ^ d * η ^ di) by ring, hXi, hYi, mul_one]), rfl⟩
    have hTe : 1 + η ^ ci + η ^ ci * η ^ di = (η ^ ci * η ^ di) * (1 + η ^ d + η ^ (d + c)) := by
      rw [mul_add, mul_add, mul_one, pow_add, show η ^ ci * η ^ di * η ^ d = η ^ ci * (η ^ d * η ^ di) by ring,
        show η ^ ci * η ^ di * (η ^ d * η ^ c) = (η ^ c * η ^ ci) * (η ^ d * η ^ di) by ring, hXi, hYi]; ring
    have hTn : 1 + η ^ ci + η ^ ci * η ^ di ≠ 0 := hTe ▸ mul_ne_zero hU.ne_zero hT.1
    have hSTn : (1 + η ^ c + η ^ c * η ^ d) * (1 + η ^ ci + η ^ ci * η ^ di) ≠ 0 := by rw [← pow_add]; exact mul_ne_zero hS.1 hTn
    have hSTw : wval v ((1 + η ^ c + η ^ c * η ^ d) * (1 + η ^ ci + η ^ ci * η ^ di)) ≤ 4 * wval v ϖ := by
      rw [← pow_add, wval_mul v hS.1 hTn, hTe, wval_mul v hU.ne_zero hT.1, wval_eq_zero_of_isUnit v hU, zero_add]
      have h1 : wval v (1 + η ^ c + η ^ (c + d)) ≤ 2 * wval v ϖ := hS.2
      have h2 : wval v (1 + η ^ d + η ^ (d + c)) ≤ 2 * wval v ϖ := hT.2; omega
    have hwF : wval v (F_laurent (η ^ c) (η ^ ci) (η ^ d) (η ^ di)) ≤ 4 * wval v ϖ := by
      rw [F_laurent_three_identity hXi hYi, wval_sub_eq_right_of_lt v (by norm_num) hSTn (by rw [hw9]; nlinarith)]
      exact hSTw
    rw [div_le_div_iff₀ he_pos_R (by positivity)]
    have h1 : (wval v (F_laurent (η ^ c) (η ^ ci) (η ^ d) (η ^ di)) : ℝ) ≤ 4 * wval v ϖ := by exact_mod_cast hwF
    have h2 : 2 * (3 : ℝ) ^ (b - 1) * wval v ϖ = e := by exact_mod_cast he_eq
    nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 3) (b - 1)]

private lemma wval_three_mixed_S_eq {K : Type*} [Field K] [NumberField K]
    (K₀ : IntermediateField ℚ K) {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K₀] (h3m : ¬ 3 ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {α₀ β₀ αi₀ βi₀ : 𝓞 K₀} (hα : α₀ * αi₀ = 1) (hβ : β₀ * βi₀ = 1)
    (hnot11 : ¬ (α₀ - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K)) ∧
      β₀ - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K))))
    (hS0 : 1 + algebraMap (𝓞 K₀) (𝓞 K) α₀ +
      algebraMap (𝓞 K₀) (𝓞 K) α₀ * algebraMap (𝓞 K₀) (𝓞 K) β₀ ∈ v.asIdeal)
    {b : ℕ} (hb : 1 ≤ b) {η : 𝓞 K} (hη : IsPrimitiveRoot η (3 ^ b))
    (c d : ℕ) (hcd : ¬ (3 ∣ c ∧ 3 ∣ d)) :
    let φ := algebraMap (𝓞 K₀) (𝓞 K)
    1 + φ α₀ * η ^ c + φ α₀ * φ β₀ * η ^ (c + d) ≠ 0 ∧ wval v (1 + φ α₀ * η ^ c + φ α₀ * φ β₀ * η ^ (c + d)) = wval v (η - 1) := by
  intro φ; have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨hϖ_ne, hϖ_pos, htot⟩ := wval_three_root_props v hb hη
  set α := φ α₀; set β := φ β₀; set ϖ := η - 1; set P := v.asIdeal
  have he_ge2 : 2 * wval v ϖ ≤ wval v (3 : 𝓞 K) := by have := Nat.one_le_pow (b - 1) 3 (by norm_num); nlinarith
  obtain ⟨v₀, hv₀_eq, _, _, hv₀_w⟩ := wval_eq_e_mul_of_unramified_sub K₀ 3 m h3m v
  have hS0_pow : 1 + α + α * β ∈ P ^ (wval v ϖ + 1) := by
    let S₀ : 𝓞 K₀ := 1 + α₀ + α₀ * β₀
    have hm : φ S₀ = 1 + α + α * β := by simp [S₀, α, β]
    rw [← hm]; by_cases h0 : S₀ = 0
    · simp [h0]
    · have hw0 := (wval_pos_iff v₀ h0).mpr (by rw [hv₀_eq, Ideal.mem_comap, hm]; exact hS0)
      have hne : φ S₀ ≠ 0 := fun h => h0 (algMap_O_inj K₀ (h.trans (map_zero φ).symm))
      exact (le_wval_iff_mem_pow v hne _).mp (by rw [hv₀_w S₀ h0]; nlinarith)
  let L₁ : 𝓞 K := (c : 𝓞 K) * α + ((c + d : ℕ) : 𝓞 K) * (α * β)
  have hL1_nm : L₁ ∉ P := fun hmem => by
    have := v.isMaximal; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have := charP_quotient_of_liesOver 3 v
    have h3z : (3 : 𝓞 K ⧸ P) = 0 := CharP.cast_eq_zero _ 3
    let q := Ideal.Quotient.mk P
    have hq_ne : ∀ u ui : 𝓞 K₀, u * ui = 1 → q (φ u) ≠ 0 := fun u ui h h0 => by
      have := congr_arg (fun t => q (φ t)) h; simp only [map_mul, map_one] at this; rw [h0, zero_mul] at this; exact zero_ne_one this
    have hS0' : 1 + q α + q α * q β = 0 := by
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hS0; change q (1 + α + α * β) = 0 at h0; simpa only [map_add, map_one, map_mul] using h0
    have hL1' : (c : 𝓞 K ⧸ P) * q α + ((c + d : ℕ) : 𝓞 K ⧸ P) * (q α * q β) = 0 := by simpa [L₁, q] using (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
    have hlin : (c : 𝓞 K ⧸ P) + ((c + d : ℕ) : 𝓞 K ⧸ P) * q β = 0 := (mul_eq_zero.mp (by linear_combination hL1')).resolve_left (hq_ne _ _ hα)
    have hcm : ∀ t : ℕ, (t : 𝓞 K ⧸ P) = ((t % 3 : ℕ) : 𝓞 K ⧸ P) := fun t => by
      conv_lhs => rw [← Nat.div_add_mod t 3]
      push_cast; rw [h3z, zero_mul, zero_add]
    rw [hcm c, hcm (c + d), Nat.add_mod c d 3] at hlin
    have hq1 : ∀ x : 𝓞 K₀, q (φ x) = 1 → x - 1 ∈ P.comap φ := fun x hx => by
      rw [Ideal.mem_comap, map_sub, map_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; change q (φ x) - 1 = 0; rw [hx, sub_self]
    have hβ1 : q β ≠ 1 := fun hb1 => by rw [hb1, mul_one] at hS0'; exact hnot11 ⟨hq1 _ (by linear_combination -hS0' + q α * h3z), hq1 _ hb1⟩
    have hβm1 : q β ≠ -1 := fun hbm => one_ne_zero (by rw [hbm] at hS0'; linear_combination hS0')
    have h2ne : (2 : 𝓞 K ⧸ P) ≠ 0 := fun h2 => one_ne_zero (by linear_combination h3z - h2)
    have hcl := Nat.mod_lt c (by norm_num : 0 < 3); have hdl := Nat.mod_lt d (by norm_num : 0 < 3)
    generalize hc3 : c % 3 = rc at hcl hlin; generalize hd3 : d % 3 = rd at hdl hlin
    interval_cases rc <;> interval_cases rd <;> norm_num at hlin
    · exact hcd ⟨Nat.dvd_of_mod_eq_zero hc3, Nat.dvd_of_mod_eq_zero hd3⟩
    · exact hq_ne _ _ hβ hlin
    · exact hq_ne _ _ hβ (hlin.resolve_left h2ne)
    · exact hβm1 (by linear_combination hlin)
    · exact hβ1 (by linear_combination -hlin + q β * h3z)
    · exact hβm1 (by linear_combination (mul_eq_zero.mp (show (2 : 𝓞 K ⧸ P) * (1 + q β) = 0 by linear_combination hlin)).resolve_left h2ne)
    · exact one_ne_zero (by linear_combination h3z - hlin)
    · exact hβ1 (by linear_combination hlin - h3z)
  have hL1_ne : L₁ ≠ 0 := fun h0 => hL1_nm (h0 ▸ P.zero_mem)
  have hln : L₁ * ϖ ≠ 0 := mul_ne_zero hL1_ne hϖ_ne
  have hlw : wval v (L₁ * ϖ) = wval v ϖ := by rw [wval_mul v hL1_ne hϖ_ne, (wval_eq_zero_iff v hL1_ne).mpr hL1_nm, zero_add]
  obtain ⟨r₁, hr₁⟩ := one_add_pow_trunc ϖ c 2; obtain ⟨r₂, hr₂⟩ := one_add_pow_trunc ϖ (c + d) 2
  simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right,
    pow_zero, pow_one, Nat.cast_one, mul_one] at hr₁ hr₂
  have hrem : ((1 + α + α * β) + ϖ ^ 2 * (α * r₁ + α * β * r₂)) ∈ P ^ (wval v (L₁ * ϖ) + 1) := by
    rw [hlw]; exact (P ^ _).add_mem hS0_pow ((P ^ _).mul_mem_right _ ((le_wval_iff_mem_pow v (pow_ne_zero 2 hϖ_ne) _).mp (by rw [wval_pow v hϖ_ne]; omega)))
  rw [show 1 + α * η ^ c + α * β * η ^ (c + d) = L₁ * ϖ + ((1 + α + α * β) + ϖ ^ 2 * (α * r₁ + α * β * r₂)) by
    rw [show η = 1 + ϖ by ring, hr₁, hr₂]; dsimp [L₁]; ring]
  exact ⟨add_ne_zero_of_mem_pow v hln hrem, by rw [wval_add_of_mem_pow v hln hrem, hlw]⟩

private lemma wval_three_mixed_F_eq {K : Type*} [Field K] [NumberField K]
    (K₀ : IntermediateField ℚ K) {m : ℕ} [NeZero m] [IsCyclotomicExtension {m} ℚ K₀] (h3m : ¬ 3 ∣ m)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(3 : ℤ)})]
    {α₀ αi₀ β₀ βi₀ : 𝓞 K₀} (hα : α₀ * αi₀ = 1) (hβ : β₀ * βi₀ = 1)
    (hnot11 : ¬ (α₀ - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K)) ∧
      β₀ - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K₀) (𝓞 K))))
    (hF0 : F_laurent (algebraMap (𝓞 K₀) (𝓞 K) α₀) (algebraMap (𝓞 K₀) (𝓞 K) αi₀)
      (algebraMap (𝓞 K₀) (𝓞 K) β₀) (algebraMap (𝓞 K₀) (𝓞 K) βi₀) ∈ v.asIdeal)
    {b : ℕ} (hb : 1 ≤ b) {η : 𝓞 K} (hη : IsPrimitiveRoot η (3 ^ b))
    {c d : ℕ} (hc : c < 3 ^ b) (hd : d < 3 ^ b) (hcd : ¬ (3 ∣ c ∧ 3 ∣ d)) :
    let φ := algebraMap (𝓞 K₀) (𝓞 K)
    wval v (F_laurent (φ α₀ * η ^ c) (φ αi₀ * η ^ ((3 ^ b - c) % 3 ^ b))
      (φ β₀ * η ^ d) (φ βi₀ * η ^ ((3 ^ b - d) % 3 ^ b))) = wval v (η - 1) := by
  intro φ; set P := v.asIdeal; set ci := (3 ^ b - c) % 3 ^ b; set di := (3 ^ b - d) % 3 ^ b
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hαK : φ α₀ * φ αi₀ = 1 := by rw [← map_mul, hα, map_one]
  have hβK : φ β₀ * φ βi₀ = 1 := by rw [← map_mul, hβ, map_one]
  have hηinv : ∀ k < 3 ^ b, η ^ k * η ^ ((3 ^ b - k) % 3 ^ b) = 1 := fun k hk => by
    simpa [Nat.mod_eq_of_lt hk] using pow_mul_inv_mod (pow_pos (by norm_num) b) hη.pow_eq_one k
  have hXi : (φ α₀ * η ^ c) * (φ αi₀ * η ^ ci) = 1 := by
    rw [show (φ α₀ * η ^ c) * (φ αi₀ * η ^ ci) = (φ α₀ * φ αi₀) * (η ^ c * η ^ ci) by ring, hαK, hηinv c hc, mul_one]
  have hYi : (φ β₀ * η ^ d) * (φ βi₀ * η ^ di) = 1 := by
    rw [show (φ β₀ * η ^ d) * (φ βi₀ * η ^ di) = (φ β₀ * φ βi₀) * (η ^ d * η ^ di) by ring, hβK, hηinv d hd, mul_one]
  obtain ⟨_, hϖ_pos, htot⟩ := wval_three_root_props v hb hη
  have hlt9 : wval v (η - 1) < wval v (9 : 𝓞 K) := by
    rw [show (9 : 𝓞 K) = (3 : 𝓞 K) ^ 2 by norm_num, wval_pow v (by norm_num)]
    have := Nat.one_le_pow (b - 1) 3 (by norm_num); nlinarith
  have hmk_η : Ideal.Quotient.mk P η = 1 := mk_eq_one_of_pow_prime_pow 3 b v hη.pow_eq_one
  have hST0 : (1 + φ α₀ + φ α₀ * φ β₀) * (1 + φ αi₀ + φ αi₀ * φ βi₀) ∈ P := by
    rw [F_laurent_three_identity hαK hβK] at hF0
    have h9m : (9 : 𝓞 K) ∈ P := by rw [show (9 : 𝓞 K) = 3 * 3 by norm_num]; exact P.mul_mem_right 3 (p_mem_v 3 v)
    simpa using P.sub_mem h9m hF0
  have hnot_both : ¬ (1 + φ α₀ + φ α₀ * φ β₀ ∈ P ∧ 1 + φ αi₀ + φ αi₀ * φ βi₀ ∈ P) := fun ⟨hS, hT⟩ => by
    have := v.isMaximal; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have := charP_quotient_of_liesOver 3 v; let q := Ideal.Quotient.mk P
    have hne : ∀ u ui, u * ui = 1 → q u ≠ 0 := fun u ui h h0 =>
      zero_ne_one (by have := congr_arg q h; rw [map_mul, map_one, h0, zero_mul] at this; exact this)
    have hqi : ∀ u ui, u * ui = 1 → q ui = (q u)⁻¹ := fun u ui h => eq_inv_of_mul_eq_one_right (by rw [← map_mul, h, map_one])
    obtain ⟨ha1, hb1⟩ := char3_both_ST_eq_zero_imp (hne _ _ hαK) (hne _ _ hβK)
      (by simpa [q] using (Ideal.Quotient.eq_zero_iff_mem).mpr hS)
      (by rw [← hqi _ _ hαK, ← hqi _ _ hβK]; simpa [q] using (Ideal.Quotient.eq_zero_iff_mem).mpr hT)
    have h1 : ∀ x : 𝓞 K₀, q (φ x) = 1 → x - 1 ∈ P.comap φ := fun x hx => by
      rw [Ideal.mem_comap, map_sub, map_one, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]; change q (φ x) - 1 = 0; rw [hx, sub_self]
    exact hnot11 ⟨h1 _ ha1, h1 _ hb1⟩
  have hbranch : ∀ (a0 ai0 b0 bi0 : 𝓞 K₀) (u w ui wi : ℕ), a0 * ai0 = 1 → b0 * bi0 = 1 →
      ¬ (a0 - 1 ∈ P.comap φ ∧ b0 - 1 ∈ P.comap φ) → ¬ (3 ∣ u ∧ 3 ∣ w) →
      1 + φ a0 + φ a0 * φ b0 ∈ P → 1 + φ ai0 + φ ai0 * φ bi0 ∉ P →
      wval v (9 - (1 + φ a0 * η ^ u + φ a0 * η ^ u * (φ b0 * η ^ w)) *
        (1 + φ ai0 * η ^ ui + φ ai0 * η ^ ui * (φ bi0 * η ^ wi))) = wval v (η - 1) := by
    intro a0 ai0 b0 bi0 u w ui wi ha0 hb0 hn11 huw hSm hTnm
    have hSr := wval_three_mixed_S_eq K₀ h3m v ha0 hb0 hn11 hSm hb hη u w huw
    set Sa := 1 + φ a0 * η ^ u + φ a0 * η ^ u * (φ b0 * η ^ w)
    set Ta := 1 + φ ai0 * η ^ ui + φ ai0 * η ^ ui * (φ bi0 * η ^ wi)
    have hSe : Sa = 1 + φ a0 * η ^ u + φ a0 * φ b0 * η ^ (u + w) := by dsimp [Sa]; rw [pow_add]; ring
    have hTn : Ta ∉ P := fun hm => by
      have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hm
      simp only [Ta, map_add, map_one, map_mul, map_pow, hmk_η, one_pow, mul_one] at h0
      exact hTnm ((Ideal.Quotient.eq_zero_iff_mem).mp (by simpa using h0))
    have hTne : Ta ≠ 0 := fun h0 => hTn (h0 ▸ P.zero_mem)
    have hSne : Sa ≠ 0 := hSe ▸ hSr.1
    have hSTw : wval v (Sa * Ta) = wval v (η - 1) := by rw [wval_mul v hSne hTne, hSe, hSr.2, wval_eq_zero_of_not_mem v hTn, add_zero]
    rw [wval_sub_eq_right_of_lt v (by norm_num) (mul_ne_zero hSne hTne) (hSTw ▸ hlt9), hSTw]
  rw [F_laurent_three_identity hXi hYi]
  rcases v.isPrime.mem_or_mem hST0 with hSm | hTm
  · exact hbranch α₀ αi₀ β₀ βi₀ c d ci di hα hβ hnot11 hcd hSm fun ht => hnot_both ⟨hSm, ht⟩
  · have hn11i : ¬ (αi₀ - 1 ∈ P.comap φ ∧ βi₀ - 1 ∈ P.comap φ) := fun ⟨h1, h2⟩ =>
      hnot11 ⟨by rw [show α₀ - 1 = -(α₀ * (αi₀ - 1)) by rw [mul_sub, mul_one, hα]; ring]; exact (P.comap φ).neg_mem ((P.comap φ).mul_mem_left α₀ h1),
        by rw [show β₀ - 1 = -(β₀ * (βi₀ - 1)) by rw [mul_sub, mul_one, hβ]; ring]; exact (P.comap φ).neg_mem ((P.comap φ).mul_mem_left β₀ h2)⟩
    have hcdi : ¬ (3 ∣ ci ∧ 3 ∣ di) := fun ⟨h3c, h3d⟩ => by
      have hdvd : ∀ t < 3 ^ b, 3 ∣ (3 ^ b - t) % 3 ^ b → 3 ∣ t := fun t ht hm => by
        by_cases ht0 : t = 0; · simp [ht0]
        · rw [Nat.mod_eq_of_lt (Nat.sub_lt (pow_pos (by norm_num) b) (Nat.pos_of_ne_zero ht0))] at hm
          exact (Nat.dvd_sub_iff_right ht.le (dvd_pow_self 3 (by omega))).mp hm
      exact hcd ⟨hdvd c hc h3c, hdvd d hd h3d⟩
    rw [mul_comm (1 + φ α₀ * η ^ c + _)]
    exact hbranch αi₀ α₀ βi₀ β₀ ci di c d (mul_comm α₀ αi₀ ▸ hα) (mul_comm β₀ βi₀ ▸ hβ) hn11i hcdi hTm fun hs => hnot_both ⟨hs, hTm⟩

set_option maxHeartbeats 800000 in
lemma case_p_eq_three {K : Type*} [Field K] [NumberField K]
    {n B : ℕ} [NeZero (3 * n)] [IsCyclotomicExtension {3 * n} ℚ K]
    (hn : 1 ≤ n) (hB : 0 < B)
    (hB_eq : (B : K) = B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ K)) :
    (padicValNat 3 B : ℝ) * Real.log 3 ≤ 45 * (n : ℝ) * Real.log 3 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  let ζi : 𝓞 K := hζ.toInteger; have hζi : IsPrimitiveRoot ζi (3 * n) := hζ.toInteger_isPrimitiveRoot
  obtain ⟨v, hv_over⟩ := exists_heightOneSpectrum_liesOver (K := K) 3; have := hv_over
  set P := v.asIdeal; set e := wval v (3 : 𝓞 K)
  have he_pos_R : (0 : ℝ) < e := by exact_mod_cast wval_p_pos 3 v
  have hsum_B := e_mul_padicValNat_B_eq_sum (p := 3) hB hB_eq v
  set a := padicValNat 3 (3 * n); set m := (3 * n) / 3 ^ a
  have h3n : 3 * n = 3 ^ a * m := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
  have ha1 : 1 ≤ a := (padicValNat_dvd_iff_le (by omega : 3 * n ≠ 0)).mp (show 3 ^ 1 ∣ 3 * n from ⟨n, by ring⟩)
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 => by rw [hm0, mul_zero] at h3n; omega
  have h3m : ¬ 3 ∣ m := fun ⟨r, hr⟩ => by
    have := (padicValNat_dvd_iff_le (by omega : 3 * n ≠ 0)).mp (show 3 ^ (a + 1) ∣ 3 * n from ⟨r, by rw [h3n, hr, pow_succ]; ring⟩); omega
  have hm_le_n : m ≤ n := by have : 3 ≤ 3 ^ a := (show 3 = 3 ^ 1 by norm_num) ▸ Nat.pow_le_pow_right (by norm_num) ha1; nlinarith
  have h3a_le : 3 ^ a ≤ 3 * n := by nlinarith
  have : NeZero m := ⟨hm_pos.ne'⟩; have : NeZero (3 ^ a) := ⟨(pow_pos (by norm_num : 0 < 3) a).ne'⟩
  let ωK : K := (IsCyclotomicExtension.zeta (3 * n) ℚ K) ^ (3 ^ a)
  have hωK : IsPrimitiveRoot ωK m := hζ.pow (NeZero.pos (3 * n)) h3n
  let K₀ : IntermediateField ℚ K := IntermediateField.adjoin ℚ {ωK}
  have : IsCyclotomicExtension {m} ℚ K₀ := hωK.intermediateField_adjoin_isCyclotomicExtension ℚ
  let ω₀ : K₀ := IntermediateField.AdjoinSimple.gen ℚ ωK
  have hω₀ : IsPrimitiveRoot ω₀ m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hωK
  let φ := algebraMap (𝓞 K₀) (𝓞 K); let ω₀i : 𝓞 K₀ := hω₀.toInteger
  let ωi : 𝓞 K := ζi ^ (3 ^ a); let ξi : 𝓞 K := ζi ^ m
  have hω_map : φ ω₀i = ωi := NumberField.RingOfIntegers.coe_injective (by
    have h1 : algebraMap (𝓞 K) K (φ ω₀i) = algebraMap K₀ K (algebraMap (𝓞 K₀) K₀ ω₀i) := by
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq, ← IsScalarTower.algebraMap_eq]
    have h2 : algebraMap (𝓞 K₀) K₀ ω₀i = ω₀ := hω₀.coe_toInteger
    have h3 : algebraMap (𝓞 K) K ωi = ωK := by
      simp only [ωi, ωK, map_pow]; have : algebraMap (𝓞 K) K ζi = IsCyclotomicExtension.zeta (3 * n) ℚ K := hζ.coe_toInteger; rw [this]
    rw [h1, h2, h3]; rfl)
  have hωi : IsPrimitiveRoot ωi m := hζi.pow (NeZero.pos (3 * n)) h3n
  have hξi : IsPrimitiveRoot ξi (3 ^ a) := hζi.pow (NeZero.pos (3 * n)) (by rw [h3n, mul_comm])
  obtain ⟨v₀, _, hv₀_over, _, hv₀_w⟩ := wval_eq_e_mul_of_unramified_sub K₀ 3 m h3m v; have := hv₀_over
  let F (rs : AntiIdx n) : 𝓞 K := F_root n ζi rs.1.1.val rs.1.2.val
  let W (rs : AntiIdx n) : ℝ := (wval v (F rs) : ℝ) / e
  let i₁ (rs : AntiIdx n) : ZMod m := (antiA rs : ZMod m) * ((3 ^ a : ℕ) : ZMod m)⁻¹
  let i₂ (rs : AntiIdx n) : ZMod m := (antiB rs : ZMod m) * ((3 ^ a : ℕ) : ZMod m)⁻¹
  let C (rs : AntiIdx n) : ZMod (3 ^ a) := (antiA rs : ZMod (3 ^ a)) * (m : ZMod (3 ^ a))⁻¹
  let D (rs : AntiIdx n) : ZMod (3 ^ a) := (antiB rs : ZMod (3 ^ a)) * (m : ZMod (3 ^ a))⁻¹
  have hcrt_inj : Function.Injective (fun rs : AntiIdx n => (i₁ rs, i₂ rs, C rs, D rs)) := fun r1 r2 h => by
    have hinj := crt_coords_injective (a := a) Nat.prime_three hm_pos h3m
    have hcm : ∀ k < 3 * n, ((k : ZMod (3 ^ a * m)).val : ZMod m) = k := fun k hk => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h3n ▸ hk)]
    have hcp : ∀ k < 3 * n, ((k : ZMod (3 ^ a * m)).val : ZMod (3 ^ a)) = k := fun k hk => by rw [ZMod.val_natCast, Nat.mod_eq_of_lt (h3n ▸ hk)]
    have hA : (antiA r1 : ZMod (3 ^ a * m)) = antiA r2 := hinj (Prod.ext
      (by dsimp; rw [hcm _ (antiA_lt r1), hcm _ (antiA_lt r2)]; exact congr_arg Prod.fst h)
      (by dsimp; rw [hcp _ (antiA_lt r1), hcp _ (antiA_lt r2)]; exact congr_arg (fun t => t.2.2.1) h))
    have hB' : (antiB r1 : ZMod (3 ^ a * m)) = antiB r2 := hinj (Prod.ext
      (by dsimp; rw [hcm _ (antiB_lt r1), hcm _ (antiB_lt r2)]; exact congr_arg (fun t => t.2.1) h)
      (by dsimp; rw [hcp _ (antiB_lt r1), hcp _ (antiB_lt r2)]; exact congr_arg (fun t => t.2.2.2) h))
    exact antiAB_zmod_injective n (by rw [h3n]; exact Prod.ext hA hB')
  have hF_crt : ∀ rs : AntiIdx n, F rs = F_laurent (ωi ^ (i₁ rs).val * ξi ^ (C rs).val)
      (ωi ^ (-i₁ rs).val * ξi ^ (-C rs).val) (ωi ^ (i₂ rs).val * ξi ^ (D rs).val) (ωi ^ (-i₂ rs).val * ξi ^ (-D rs).val) := fun rs => by
    dsimp [F]; rw [F_root_eq_anti]
    have hf := crt_root_factor Nat.prime_three h3n hm_pos h3m hζi.pow_eq_one
    have hneg : ∀ (d : ℕ) [NeZero d], d ∣ 3 * n → ∀ k ≤ 3 * n, ((3 * n - k : ℕ) : ZMod d) = -(k : ZMod d) :=
      fun d _ hd k hk => eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel hk, (ZMod.natCast_eq_zero_iff _ _).mpr hd])
    have hm_d : m ∣ 3 * n := ⟨3 ^ a, by rw [h3n, mul_comm]⟩; have hp_d : 3 ^ a ∣ 3 * n := ⟨m, h3n⟩
    rw [hf (antiA rs), hf (antiB rs), hf (3 * n - antiA rs), hf (3 * n - antiB rs),
      hneg m hm_d _ (antiA_lt rs).le, hneg (3 ^ a) hp_d _ (antiA_lt rs).le,
      hneg m hm_d _ (antiB_lt rs).le, hneg (3 ^ a) hp_d _ (antiB_lt rs).le]; simp only [neg_mul]; rfl
  classical
  let ZeroM : Finset (ZMod m × ZMod m) := univ.filter fun p =>
    F_laurent (ωi ^ p.1.val) (ωi ^ (-p.1).val) (ωi ^ p.2.val) (ωi ^ (-p.2).val) ∈ P
  have hZeroM : ZeroM.card ≤ 2 * m := by
    have := v.isMaximal; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have := charP_quotient_of_liesOver 3 v; let mk := Ideal.Quotient.mk P
    have hinj := root_pow_inj_mod_prime 3 m h3m v hωi; have hinv := pow_add_neg_zmod hωi.pow_eq_one
    have hmk_ne : ∀ u : ZMod m, mk (ωi ^ u.val) ≠ 0 := fun u h0 =>
      zero_ne_one (by have := congr_arg mk (hinv u); rw [map_mul, map_one, h0, zero_mul] at this; exact this)
    have hmk_inv : ∀ u : ZMod m, mk (ωi ^ (-u).val) = (mk (ωi ^ u.val))⁻¹ := fun u =>
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, hinv u, map_one])
    have hfib : ∀ x : ZMod m, (ZeroM.filter (fun p => p.1 = x)).card ≤ 2 := fun x => by
      rw [← card_image_of_injOn (f := fun p : ZMod m × ZMod m => mk (ωi ^ p.2.val))
        fun p1 h1 p2 h2 heq => Prod.ext ((mem_filter.mp h1).2.trans (mem_filter.mp h2).2.symm) (hinj heq)]
      refine card_F_laurent_y_le_two_char3 (mk (ωi ^ x.val)) (hmk_ne x) _ fun y hy => ?_
      obtain ⟨p, hp, rfl⟩ := mem_image.mp hy
      have h0 : mk (F_laurent (ωi ^ p.1.val) (ωi ^ (-p.1).val) (ωi ^ p.2.val) (ωi ^ (-p.2).val)) = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (mem_filter.mp (mem_filter.mp hp).1).2
      simp only [F_laurent, map_sub, map_mul, map_ofNat, (mem_filter.mp hp).2, hmk_inv] at h0
      exact ⟨hmk_ne p.2, h0⟩
    calc ZeroM.card = (univ.biUnion fun x : ZMod m => ZeroM.filter (fun p => p.1 = x)).card := by congr 1; ext p; simp
      _ = ∑ x : ZMod m, (ZeroM.filter (fun p => p.1 = x)).card := card_biUnion fun x _ y _ hxy => disjoint_filter.mpr fun _ _ hx hy => hxy (hx.symm.trans hy)
      _ ≤ ∑ _x : ZMod m, 2 := sum_le_sum fun x _ => hfib x
      _ = 2 * m := by simp [ZMod.card, mul_comm]
  let S_A := univ.filter (fun rs : AntiIdx n => C rs = 0 ∧ D rs = 0)
  let S_B := univ.filter (fun rs : AntiIdx n => (i₁ rs = 0 ∧ i₂ rs = 0) ∧ ¬ (C rs = 0 ∧ D rs = 0))
  let S_C := univ.filter (fun rs : AntiIdx n => ¬ (i₁ rs = 0 ∧ i₂ rs = 0) ∧ ¬ (C rs = 0 ∧ D rs = 0))
  have hpart : ∑ rs : AntiIdx n, W rs = (∑ rs ∈ S_A, W rs) + (∑ rs ∈ S_B, W rs) + (∑ rs ∈ S_C, W rs) := by
    have hu : S_A ∪ S_B ∪ S_C = univ := by ext rs; simp only [S_A, S_B, S_C, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
    rw [← hu, sum_union (disjoint_union_left.mpr ⟨disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1, disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1⟩),
      sum_union (disjoint_filter.mpr fun _ _ h1 h2 => h2.2 h1)]
  have hbound_A : ∑ rs ∈ S_A, W rs ≤ 2 * n := by
    let S_A1 := S_A.filter fun rs => (i₁ rs, i₂ rs) ∈ ZeroM
    rw [(sum_subset (filter_subset _ _) fun rs hrs hnot => by
      have hCD := (mem_filter.mp hrs).2
      have hnz : F_laurent (ωi ^ (i₁ rs).val) (ωi ^ (-i₁ rs).val) (ωi ^ (i₂ rs).val) (ωi ^ (-i₂ rs).val) ∉ P := fun hm =>
        hnot (mem_filter.mpr ⟨hrs, show (i₁ rs, i₂ rs) ∈ ZeroM from mem_filter.mpr ⟨mem_univ _, hm⟩⟩)
      have hFe : F rs = F_laurent (ωi ^ (i₁ rs).val) (ωi ^ (-i₁ rs).val) (ωi ^ (i₂ rs).val) (ωi ^ (-i₂ rs).val) := by
        rw [hF_crt rs, hCD.1, hCD.2, neg_zero]; simp
      dsimp [W]; rw [hFe, wval_eq_zero_of_not_mem v hnz, Nat.cast_zero, zero_div]).symm]
    have htA : ∀ rs ∈ S_A1, W rs ≤ 1 := fun rs hrs => by
      have hCD := (mem_filter.mp (mem_filter.mp hrs).1).2
      let F₀ : 𝓞 K₀ := F_laurent (ω₀i ^ (i₁ rs).val) (ω₀i ^ ((m - (i₁ rs).val % m) % m))
        (ω₀i ^ (i₂ rs).val) (ω₀i ^ ((m - (i₂ rs).val % m) % m))
      have hFe : F rs = φ F₀ := by
        rw [hF_crt rs, hCD.1, hCD.2, neg_zero]
        simp only [ZMod.val_zero, pow_zero, mul_one, F₀, F_laurent, map_sub, map_mul, map_pow, map_ofNat, hω_map, zmod_neg_val]
      have hij : ¬ (m ∣ (i₁ rs).val ∧ m ∣ (i₂ rs).val) := fun ⟨hd1, _⟩ => by
        have hi1 : i₁ rs = 0 := ZMod.val_injective m (by simpa using Nat.eq_zero_of_dvd_of_lt hd1 (ZMod.val_lt _))
        have hltA : antiA rs < 3 ^ a * m := h3n ▸ antiA_lt rs
        have h0 : (antiA rs : ZMod (3 ^ a * m)) = 0 := crt_coords_injective (a := a) Nat.prime_three hm_pos h3m
          (Prod.ext (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltA, ZMod.val_zero, Nat.cast_zero, zero_mul]; exact hi1)
            (by dsimp; rw [ZMod.val_natCast, Nat.mod_eq_of_lt hltA, ZMod.val_zero, Nat.cast_zero, zero_mul]; exact hCD.1))
        have := Nat.le_of_dvd (antiA_pos rs) (h3n ▸ (ZMod.natCast_eq_zero_iff (antiA rs) (3 ^ a * m)).mp h0); have := antiA_lt rs; omega
      dsimp [W]; rw [hFe, hv₀_w F₀ (F_laurent_roots_norm_bound m hω₀ _ _ hij).1, div_le_iff₀ he_pos_R, one_mul]
      exact_mod_cast (by simpa using Nat.mul_le_mul_left e (wval_F_three_unramified_le_one h3m v₀ hω₀ _ _ hij))
    have hcA : S_A1.card ≤ ZeroM.card := by
      rw [← card_image_of_injOn (f := fun rs : AntiIdx n => (i₁ rs, i₂ rs)) fun r1 h1 r2 h2 heq => by
        have h1' := (mem_filter.mp (mem_filter.mp h1).1).2; have h2' := (mem_filter.mp (mem_filter.mp h2).1).2
        have h1e : i₁ r1 = i₁ r2 := congr_arg Prod.fst heq; have h2e : i₂ r1 = i₂ r2 := congr_arg Prod.snd heq
        exact hcrt_inj (Prod.ext h1e (Prod.ext h2e (Prod.ext (h1'.1.trans h2'.1.symm) (h1'.2.trans h2'.2.symm))))]
      exact card_le_card fun x hx => by obtain ⟨rs, hrs, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hrs).2
    calc ∑ rs ∈ S_A1, W rs ≤ (S_A1.card : ℝ) := by simpa using sum_le_sum htA
      _ ≤ 2 * m := by exact_mod_cast hcA.trans hZeroM
      _ ≤ 2 * n := by exact_mod_cast Nat.mul_le_mul_left 2 hm_le_n
  let bOf (rs : AntiIdx n) : ℕ := ppLvl 3 a (C rs) (D rs)
  let cdOf (b : ℕ) (rs : AntiIdx n) : Fin (3 ^ b) × Fin (3 ^ b) :=
    (⟨((C rs).val / 3 ^ (a - b)) % 3 ^ b, Nat.mod_lt _ (pow_pos (by norm_num) b)⟩,
     ⟨((D rs).val / 3 ^ (a - b)) % 3 ^ b, Nat.mod_lt _ (pow_pos (by norm_num) b)⟩)
  have hcd_eq : ∀ b r1 r2, ¬ (C r1 = 0 ∧ D r1 = 0) → ¬ (C r2 = 0 ∧ D r2 = 0) →
      bOf r1 = b → bOf r2 = b → cdOf b r1 = cdOf b r2 → C r1 = C r2 ∧ D r1 = D r2 := by
    intro b r1 r2 h1 h2 hb1 hb2 heq
    have s1 := ppLvl_spec ha1 (C r1) (D r1) h1; have s2 := ppLvl_spec ha1 (C r2) (D r2) h2
    dsimp only at s1 s2; rw [show ppLvl 3 a (C r1) (D r1) = b from hb1] at s1
    rw [show ppLvl 3 a (C r2) (D r2) = b from hb2] at s2
    obtain ⟨_, _, hc1, hd1, _, hC1, hD1⟩ := s1; obtain ⟨_, _, hc2, hd2, _, hC2, hD2⟩ := s2
    have hce := congr_arg (fun t => t.1.val) heq; have hde := congr_arg (fun t => t.2.val) heq
    dsimp [cdOf] at hce hde; rw [Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at hce
    rw [Nat.mod_eq_of_lt hd1, Nat.mod_eq_of_lt hd2] at hde
    exact ⟨ZMod.val_injective _ (by rw [hC1, hC2, hce]), ZMod.val_injective _ (by rw [hD1, hD2, hde])⟩
  have hξ_lvl : ∀ b ≤ a, ∀ rs, ¬ (C rs = 0 ∧ D rs = 0) → bOf rs = b →
      let η : 𝓞 K := ξi ^ (3 ^ (a - b)); let c := (C rs).val / 3 ^ (a - b); let d := (D rs).val / 3 ^ (a - b)
      c < 3 ^ b ∧ d < 3 ^ b ∧ ¬ (3 ∣ c ∧ 3 ∣ d) ∧
      ξi ^ (C rs).val = η ^ c ∧ ξi ^ (-C rs).val = η ^ ((3 ^ b - c) % 3 ^ b) ∧
      ξi ^ (D rs).val = η ^ d ∧ ξi ^ (-D rs).val = η ^ ((3 ^ b - d) % 3 ^ b) := by
    intro b hba rs hCD hbr
    have s := ppLvl_spec ha1 (C rs) (D rs) hCD; dsimp only at s; rw [show ppLvl 3 a (C rs) (D rs) = b from hbr] at s
    obtain ⟨_, _, hc, hd, hnot3, hCe, hDe⟩ := s
    exact ⟨hc, hd, hnot3, by conv_lhs => rw [hCe, pow_mul], pow_neg_zmod_prime_pow hba (C rs) hc hCe,
      by conv_lhs => rw [hDe, pow_mul], pow_neg_zmod_prime_pow hba (D rs) hd hDe⟩
  have hbound_B : ∑ rs ∈ S_B, W rs ≤ 27 * n := by
    have hbm : ∀ rs ∈ S_B, bOf rs ∈ Icc 1 a := fun rs hrs => by
      have s := ppLvl_spec ha1 (C rs) (D rs) (mem_filter.mp hrs).2.2; exact mem_Icc.mpr ⟨s.1, s.2.1⟩
    rw [← sum_fiberwise_of_maps_to hbm]
    have hlvB : ∀ b ∈ Icc 1 a, ∑ rs ∈ S_B.filter (bOf · = b), W rs ≤ 6 * (3 : ℝ) ^ b := by
      intro b hb; obtain ⟨hb1, hba⟩ := mem_Icc.mp hb
      let η : 𝓞 K := ξi ^ (3 ^ (a - b))
      have hη : IsPrimitiveRoot η (3 ^ b) := hξi.pow (pow_pos (by norm_num) a) (by rw [← pow_add, Nat.sub_add_cancel hba])
      have htB : ∀ rs ∈ S_B.filter (bOf · = b), W rs ≤ 2 / (3 : ℝ) ^ (b - 1) := fun rs hrs => by
        have hSB := (mem_filter.mp hrs).1; have hi0 := (mem_filter.mp hSB).2.1
        obtain ⟨hc, hd, hnot3, hC1, hC2, hD1, hD2⟩ := hξ_lvl b hba rs (mem_filter.mp hSB).2.2 (mem_filter.mp hrs).2
        dsimp [W]; rw [hF_crt rs, hi0.1, hi0.2, neg_zero]
        simp only [ZMod.val_zero, pow_zero, one_mul, hC1, hC2, hD1, hD2]
        exact wval_F_three_prime_pow_le v hb1 hη _ _ hc hd hnot3
      have hcB : (S_B.filter (bOf · = b)).card ≤ (3 ^ b) ^ 2 := by
        rw [← card_image_of_injOn (f := cdOf b) fun r1 h1 r2 h2 heq => by
          have m1 := mem_filter.mp (mem_filter.mp h1).1; have m2 := mem_filter.mp (mem_filter.mp h2).1
          obtain ⟨hC, hD⟩ := hcd_eq b r1 r2 m1.2.2 m2.2.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 heq
          exact hcrt_inj (Prod.ext (m1.2.1.1.trans m2.2.1.1.symm) (Prod.ext (m1.2.1.2.trans m2.2.1.2.symm) (Prod.ext hC hD)))]
        exact (card_le_card (subset_univ _)).trans (by simp [sq])
      calc ∑ rs ∈ S_B.filter (bOf · = b), W rs
          ≤ ((S_B.filter (bOf · = b)).card : ℝ) * (2 / (3 : ℝ) ^ (b - 1)) := by simpa [sum_const, nsmul_eq_mul] using sum_le_sum htB
        _ ≤ ((3 : ℝ) ^ b) ^ 2 * (2 / (3 : ℝ) ^ (b - 1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcB) (by positivity)
        _ = 6 * (3 : ℝ) ^ b := by
            rw [sq, show (3 : ℝ) ^ b = (3 : ℝ) ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb1]]
            field_simp [(by positivity : (3 : ℝ) ^ (b - 1) ≠ 0)]; ring
    calc ∑ b ∈ Icc 1 a, ∑ rs ∈ S_B.filter (bOf · = b), W rs
        ≤ 6 * ∑ b ∈ Icc 1 a, (3 : ℝ) ^ b := by rw [mul_sum]; exact sum_le_sum hlvB
      _ ≤ 6 * ((3 / (3 - 1)) * (3 : ℝ) ^ a) := mul_le_mul_of_nonneg_left (geom_sum_pow_Icc_le 3 a (by norm_num)) (by norm_num)
      _ = 9 * (3 : ℝ) ^ a := by ring
      _ ≤ 27 * n := by
          have : (3 : ℝ) ^ a ≤ 3 * n := by exact_mod_cast h3a_le
          linarith
  have hbound_C : ∑ rs ∈ S_C, W rs ≤ 14 * n := by
    let S_C1 := S_C.filter fun rs => (i₁ rs, i₂ rs) ∈ ZeroM
    have hmk_ξ : Ideal.Quotient.mk P ξi = 1 := mk_eq_one_of_pow_prime_pow 3 a v hξi.pow_eq_one
    rw [(sum_subset (filter_subset _ _) fun rs hrs hnot => by
      have hnz : F_laurent (ωi ^ (i₁ rs).val) (ωi ^ (-i₁ rs).val) (ωi ^ (i₂ rs).val) (ωi ^ (-i₂ rs).val) ∉ P := fun hm =>
        hnot (mem_filter.mpr ⟨hrs, show (i₁ rs, i₂ rs) ∈ ZeroM from mem_filter.mpr ⟨mem_univ _, hm⟩⟩)
      have hnm : F rs ∉ P := fun hm => by
        have hmk : Ideal.Quotient.mk P (F rs) = Ideal.Quotient.mk P
            (F_laurent (ωi ^ (i₁ rs).val) (ωi ^ (-i₁ rs).val) (ωi ^ (i₂ rs).val) (ωi ^ (-i₂ rs).val)) := by
          rw [hF_crt rs]; simp only [F_laurent, map_sub, map_mul, map_pow, map_ofNat, hmk_ξ, one_pow, mul_one]
        exact hnz ((Ideal.Quotient.eq_zero_iff_mem).mp (hmk ▸ (Ideal.Quotient.eq_zero_iff_mem).mpr hm))
      dsimp [W]; rw [wval_eq_zero_of_not_mem v hnm, Nat.cast_zero, zero_div]).symm]
    have hbm : ∀ rs ∈ S_C1, bOf rs ∈ Icc 1 a := fun rs hrs => by
      have s := ppLvl_spec ha1 (C rs) (D rs) (mem_filter.mp (mem_filter.mp hrs).1).2.2; exact mem_Icc.mpr ⟨s.1, s.2.1⟩
    rw [← sum_fiberwise_of_maps_to hbm]
    have hlvC : ∀ b ∈ Icc 1 a, ∑ rs ∈ S_C1.filter (bOf · = b), W rs ≤ 3 * (m : ℝ) * (3 : ℝ) ^ b := by
      intro b hb; obtain ⟨hb1, hba⟩ := mem_Icc.mp hb
      let η : 𝓞 K := ξi ^ (3 ^ (a - b))
      have hη : IsPrimitiveRoot η (3 ^ b) := hξi.pow (pow_pos (by norm_num) a) (by rw [← pow_add, Nat.sub_add_cancel hba])
      obtain ⟨_, _, he_eq⟩ := wval_three_root_props v hb1 hη
      have htC : ∀ rs ∈ S_C1.filter (bOf · = b), W rs ≤ 1 / (2 * (3 : ℝ) ^ (b - 1)) := fun rs hrs => by
        have hSC1 := (mem_filter.mp hrs).1; have hSC := (mem_filter.mp hSC1).1
        obtain ⟨hc, hd, hnot3, hC1, hC2, hD1, hD2⟩ := hξ_lvl b hba rs (mem_filter.mp hSC).2.2 (mem_filter.mp hrs).2
        have hinv0 := pow_add_neg_zmod hω₀.toInteger_isPrimitiveRoot.pow_eq_one
        have hn11 : ¬ (ω₀i ^ (i₁ rs).val - 1 ∈ P.comap φ ∧ ω₀i ^ (i₂ rs).val - 1 ∈ P.comap φ) := fun ⟨h1, h2⟩ => by
          have hinj := root_pow_inj_mod_prime 3 m h3m v hωi
          have h0 : ∀ u : ZMod m, ω₀i ^ u.val - 1 ∈ P.comap φ → u = 0 := fun u hu => hinj (by
            rw [Ideal.mem_comap, map_sub, map_pow, map_one, hω_map] at hu
            have := (Ideal.Quotient.eq_zero_iff_mem).mpr hu; rw [map_sub, map_one, sub_eq_zero] at this; simpa using this)
          exact (mem_filter.mp hSC).2.1 ⟨h0 _ h1, h0 _ h2⟩
        have hF0m : F_laurent (φ (ω₀i ^ (i₁ rs).val)) (φ (ω₀i ^ (-i₁ rs).val))
            (φ (ω₀i ^ (i₂ rs).val)) (φ (ω₀i ^ (-i₂ rs).val)) ∈ P := by
          simpa only [map_pow, hω_map] using (mem_filter.mp (mem_filter.mp hSC1).2).2
        have hFe : F rs = F_laurent (φ (ω₀i ^ (i₁ rs).val) * η ^ ((C rs).val / 3 ^ (a - b)))
            (φ (ω₀i ^ (-i₁ rs).val) * η ^ ((3 ^ b - (C rs).val / 3 ^ (a - b)) % 3 ^ b))
            (φ (ω₀i ^ (i₂ rs).val) * η ^ ((D rs).val / 3 ^ (a - b)))
            (φ (ω₀i ^ (-i₂ rs).val) * η ^ ((3 ^ b - (D rs).val / 3 ^ (a - b)) % 3 ^ b)) := by
          rw [hF_crt rs]; simp only [map_pow, hω_map, hC1, hC2, hD1, hD2]; rfl
        dsimp [W]; rw [hFe, wval_three_mixed_F_eq K₀ h3m v (hinv0 _) (hinv0 _) hn11 hF0m hb1 hη hc hd hnot3,
          div_le_div_iff₀ he_pos_R (by positivity)]
        have : 2 * (3 : ℝ) ^ (b - 1) * wval v (η - 1) = e := by exact_mod_cast he_eq
        linarith
      have hcC : (S_C1.filter (bOf · = b)).card ≤ 2 * m * (3 ^ b) ^ 2 := by
        let keyOf (rs : AntiIdx n) := ((i₁ rs, i₂ rs), cdOf b rs)
        rw [← card_image_of_injOn (f := keyOf) fun r1 h1 r2 h2 heq => by
          have m1 := mem_filter.mp (mem_filter.mp (mem_filter.mp h1).1).1
          have m2 := mem_filter.mp (mem_filter.mp (mem_filter.mp h2).1).1
          obtain ⟨hC, hD⟩ := hcd_eq b r1 r2 m1.2.2 m2.2.2 (mem_filter.mp h1).2 (mem_filter.mp h2).2 (congr_arg Prod.snd heq)
          have hii : (i₁ r1, i₂ r1) = (i₁ r2, i₂ r2) := congr_arg Prod.fst heq
          have h1e : i₁ r1 = i₁ r2 := congr_arg Prod.fst hii; have h2e : i₂ r1 = i₂ r2 := congr_arg Prod.snd hii
          exact hcrt_inj (Prod.ext h1e (Prod.ext h2e (Prod.ext hC hD)))]
        calc ((S_C1.filter (bOf · = b)).image keyOf).card
            ≤ (ZeroM ×ˢ (univ : Finset (Fin (3 ^ b) × Fin (3 ^ b)))).card := card_le_card fun x hx => by
              obtain ⟨rs, hrs, rfl⟩ := mem_image.mp hx
              exact mem_product.mpr ⟨(mem_filter.mp (mem_filter.mp hrs).1).2, mem_univ _⟩
          _ = ZeroM.card * (3 ^ b) ^ 2 := by simp [sq]
          _ ≤ 2 * m * (3 ^ b) ^ 2 := Nat.mul_le_mul_right _ hZeroM
      calc ∑ rs ∈ S_C1.filter (bOf · = b), W rs
          ≤ ((S_C1.filter (bOf · = b)).card : ℝ) * (1 / (2 * (3 : ℝ) ^ (b - 1))) := by simpa [sum_const, nsmul_eq_mul] using sum_le_sum htC
        _ ≤ (2 * (m : ℝ) * ((3 : ℝ) ^ b) ^ 2) * (1 / (2 * (3 : ℝ) ^ (b - 1))) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcC) (by positivity)
        _ = 3 * (m : ℝ) * (3 : ℝ) ^ b := by
            rw [sq, show (3 : ℝ) ^ b = (3 : ℝ) ^ (b - 1) * 3 by rw [← pow_succ, Nat.sub_add_cancel hb1]]
            field_simp [(by positivity : (3 : ℝ) ^ (b - 1) ≠ 0)]
    calc ∑ b ∈ Icc 1 a, ∑ rs ∈ S_C1.filter (bOf · = b), W rs
        ≤ 3 * (m : ℝ) * ∑ b ∈ Icc 1 a, (3 : ℝ) ^ b := by rw [mul_sum]; exact sum_le_sum hlvC
      _ ≤ 3 * (m : ℝ) * ((3 / (3 - 1)) * (3 : ℝ) ^ a) := mul_le_mul_of_nonneg_left (geom_sum_pow_Icc_le 3 a (by norm_num)) (by positivity)
      _ = (9 / 2) * ((3 : ℝ) ^ a * m) := by ring
      _ = (9 / 2) * (3 * n) := by rw [show (3 : ℝ) ^ a * m = 3 * n by exact_mod_cast h3n.symm]
      _ ≤ 14 * n := by linarith
  have hpe : (padicValNat 3 B : ℝ) = ∑ rs : AntiIdx n, W rs := by
    dsimp [W, F]; rw [← sum_div, eq_div_iff he_pos_R.ne', mul_comm]; exact_mod_cast hsum_B
  exact mul_le_mul_of_nonneg_right (by rw [hpe, hpart]; linarith) (Real.log_nonneg (by norm_num))

end OMA_A351888.Part3
end Mod_Part3

section Mod_Part3B
open scoped BigOperators NumberField
open Polynomial IsDedekindDomain OMA_A351888.Part3 Finset
open Real (log)
open Ideal (add_mem mul_mem_right mem_comap)
open Ideal.Quotient (eq_zero_iff_mem)
open Nat (mod_eq_of_lt)
open ZMod (natCast_eq_zero_iff natCast_zmod_val val_natCast)
namespace OMA_A351888.Part3B
lemma mf {α : Type*} {s : Finset α} {p : α → Prop} [DecidablePred p] {a : α} (h : a ∈ s.filter p) : a ∈ s ∧ p a := mem_filter.1 h
lemma card_le_of_injOn {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β} {f : α → β}
  (hi : Set.InjOn f ↑s) (hm : ∀ a ∈ s, f a ∈ t) : s.card ≤ t.card :=
 (card_image_of_injOn hi).symm.le.trans (card_le_card fun _ hx => by obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; exact hm a ha)
section RingHelpers
variable {R : Type*} [CommRing R]
lemma fac_mul_choose : ∀ (k n : ℕ), (k.factorial : R) * (n.choose k : R) = ∏ i ∈ range k, ((n : R) - i)
 | 0, _ => by simp
 | k + 1, 0 => by simp [prod_range_succ']
 | k + 1, n + 1 => by
  have h1 := fac_mul_choose (k + 1) n; have h2 := fac_mul_choose k n
  rw [Nat.choose_succ_succ, Nat.cast_add, mul_add, h1]
  have h3 : (((k + 1).factorial : ℕ) : R) * (n.choose k : R) = ((k : R) + 1) * ∏ i ∈ range k, ((n : R) - i) := by
   rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc, h2]; push_cast; ring
  rw [h3, prod_range_succ, prod_range_succ']
  simp only [Nat.cast_add, Nat.cast_one, add_sub_add_right_eq_sub, sub_zero, Nat.cast_zero]; ring
def t6 (a ai b bi : R) (c d : ℕ) (f : ℕ → R) : R :=
 6 * f (c + d) - a * f (2 * c + d) - ai * f d - b * f (c + 2 * d) - bi * f c - a * b * f (2 * c + 2 * d)
def Fp (g : R) (N c d : ℕ) : R := F_laurent (g ^ c) (g ^ ((N - c) % N)) (g ^ d) (g ^ ((N - d) % N))
lemma two_mul_t6_c2 (a ai b bi : R) (c d : ℕ) :
  (2 : R) * t6 a ai b bi c d (fun k => (k.choose 2 : R)) = t6 a ai b bi c d (fun k => (k : R) * ((k : R) - 1)) := by
 have hm : ∀ k : ℕ, (2 : R) * (k.choose 2 : R) = (k : R) * ((k : R) - 1) := fun k => by
  have h := fac_mul_choose (R := R) 2 k; simp [prod_range_succ, Nat.factorial] at h; exact h
 dsimp only [t6]
 linear_combination 6 * hm (c + d) - a * hm (2 * c + d) - ai * hm d - b * hm (c + 2 * d) - bi * hm c - a * b * hm (2 * c + 2 * d)
lemma F_laurent_expand {a ai b bi h : R} {c ci d di : ℕ} (hc : h ^ c * h ^ ci = 1) (hd : h ^ d * h ^ di = 1) (D : ℕ) :
  ∃ r : R, h ^ (c + d) * F_laurent (a * h ^ c) (ai * h ^ ci) (b * h ^ d) (bi * h ^ di) =
   (∑ j ∈ range D, t6 a ai b bi c d (fun k => (k.choose j : R)) * (h - 1) ^ j) - ai * bi + (h - 1) ^ D * r := by
 classical
 set w := h - 1; choose r hr using fun k => one_add_pow_trunc w k D
 refine ⟨t6 a ai b bi c d r, ?_⟩
 have hm : h ^ (c + d) * F_laurent (a * h ^ c) (ai * h ^ ci) (b * h ^ d) (bi * h ^ di) = t6 a ai b bi c d (h ^ ·) - ai * bi := by
  unfold F_laurent t6; dsimp only
  have p1 : h ^ (2 * c + d) = h ^ (c + d) * h ^ c := by rw [← pow_add]; congr 1; omega
  have p2 : h ^ (c + 2 * d) = h ^ (c + d) * h ^ d := by rw [← pow_add]; congr 1; omega
  have p3 : h ^ (2 * c + 2 * d) = h ^ (c + d) * h ^ c * h ^ d := by rw [← pow_add, ← pow_add]; congr 1; omega
  rw [p1, p2, p3, pow_add]
  linear_combination -(ai * h ^ d) * hc - (bi * h ^ c) * hd - (ai * bi * (h ^ d * h ^ di)) * hc - (ai * bi) * hd
 have hh : h = 1 + w := by ring
 have hl : ∀ f g : ℕ → R, t6 a ai b bi c d (fun k => f k + w ^ D * g k) = t6 a ai b bi c d f + w ^ D * t6 a ai b bi c d g :=
  fun _ _ => by simp only [t6]; ring
 have hs : t6 a ai b bi c d (fun k => ∑ j ∈ range D, (k.choose j : R) * w ^ j) = ∑ j ∈ range D, t6 a ai b bi c d (fun k => (k.choose j : R)) * w ^ j := by
  simp only [t6, mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
 rw [hm]; simp_rw [hh, hr]; rw [hl, hs]; ring
lemma sub_pow_char_odd {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2) [CharP R p] (a : ℕ) (x y : R) :
  (x - y) ^ (p ^ a) = x ^ (p ^ a) - y ^ (p ^ a) := by
 have ho : Odd p := hp.out.odd_of_ne_two hp2
 induction a with
 | zero => simp
 | succ k ih => rw [pow_succ, pow_mul, ih, pow_mul, pow_mul, sub_eq_add_neg, add_pow_char, ho.neg_pow, ← sub_eq_add_neg]
lemma pow_val_mul_neg {m : ℕ} [NeZero m] {w : R} (hw : w ^ m = 1) (u : ZMod m) : w ^ u.val * w ^ (-u).val = 1 := by
 obtain ⟨k, hk⟩ := (natCast_eq_zero_iff (u.val + (-u).val) m).mp (by rw [Nat.cast_add, natCast_zmod_val, natCast_zmod_val, add_neg_cancel])
 rw [← pow_add, hk, pow_mul, hw, one_pow]
lemma t6_one_01 (c d : ℕ) : t6 (1 : R) 1 1 1 c d (fun k => (k.choose 0 : R)) - 1 = 0 ∧ t6 (1 : R) 1 1 1 c d (fun k => (k.choose 1 : R)) = 0 := by
 simp only [t6, Nat.choose_zero_right, Nat.choose_one_right, Nat.cast_one, one_mul]; push_cast; constructor <;> ring
end RingHelpers
lemma two_pow_ne_zero {k : Type*} [Ring k] {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) [CharP k p] (r : ℕ) : ((2 ^ r : ℕ) : k) ≠ 0 := fun h => by
 have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow ((CharP.cast_eq_zero_iff k p _).mp h)); omega
lemma not_dvd_720 {p : ℕ} (hp : p.Prime) (hp7 : 7 ≤ p) : ¬ p ∣ 720 := fun h => by
 rw [show (720 : ℕ) = 2 ^ 4 * (3 ^ 2 * 5) by norm_num] at h
 rcases hp.dvd_mul.mp h with h2 | h35
 · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
 · rcases hp.dvd_mul.mp h35 with h3 | h5
   · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega
   · have := Nat.le_of_dvd (by norm_num) h5; omega
lemma quad_dvd_ge7 {p c d : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hcd : ¬ (p ∣ c ∧ p ∣ d)) (hQ : p ∣ c ^ 2 + c * d + d ^ 2) :
  ¬ p ∣ c ∧ ¬ p ∣ d ∧ 7 ≤ p := by
 have hnc : ¬ p ∣ c := fun hc => hcd ⟨hc, hp.dvd_of_dvd_pow ((Nat.dvd_add_right (dvd_add (dvd_pow hc two_ne_zero) (dvd_mul_of_dvd_left hc d))).mp hQ)⟩
 have hnd : ¬ p ∣ d := fun hd => hcd ⟨hp.dvd_of_dvd_pow ((Nat.dvd_add_left (dvd_add (dvd_mul_of_dvd_right hd c) (dvd_pow hd two_ne_zero))).mp (by simpa [add_assoc] using hQ)), hd⟩
 have h5 : p ≠ 5 := by
  rintro rfl
  have hm : ((c % 5) ^ 2 + (c % 5) * (d % 5) + (d % 5) ^ 2) % 5 = 0 := by
   rw [← Nat.mod_eq_zero_of_dvd hQ]; simp only [sq, Nat.add_mod, Nat.mul_mod, Nat.mod_mod]
  have h1 := Nat.mod_lt c (by norm_num : 0 < 5); have h2 := Nat.mod_lt d (by norm_num : 0 < 5)
  generalize hc5 : c % 5 = rc at h1 hm; generalize hd5 : d % 5 = rd at h2 hm
  have : rc ≠ 0 := fun h0 => hnc (Nat.dvd_of_mod_eq_zero (hc5.trans h0))
  interval_cases rc <;> interval_cases rd <;> omega
 have h6 : p ≠ 6 := by rintro rfl; exact absurd hp (by decide)
 exact ⟨hnc, hnd, by omega⟩
lemma card_quad_pairs_le {p b : ℕ} [hp : Fact p.Prime] (hb : 1 ≤ b) :
  (univ.filter (fun cd : Fin (p ^ b) × Fin (p ^ b) => p ∣ cd.1.val ^ 2 + cd.1.val * cd.2.val + cd.2.val ^ 2)).card ≤ 2 * p ^ (b - 1) * p ^ b := by
 classical
 set S := univ.filter (fun cd : Fin (p ^ b) × Fin (p ^ b) => p ∣ cd.1.val ^ 2 + cd.1.val * cd.2.val + cd.2.val ^ 2)
 have hpb : p ^ b = p ^ (b - 1) * p := by rw [← pow_succ, Nat.sub_add_cancel hb]
 have hfib : ∀ c : Fin (p ^ b), (S.filter (·.1 = c)).card ≤ 2 * p ^ (b - 1) := fun c => by
  let Rc : Finset (ZMod p) := univ.filter (fun y : ZMod p => y ^ 2 + (c.val : ZMod p) * y + (c.val : ZMod p) ^ 2 = 0)
  have hRc : Rc.card ≤ 2 := by
   let f : (ZMod p)[X] := X ^ 2 + C (c.val : ZMod p) * X + C ((c.val : ZMod p) ^ 2)
   have hf0 : f ≠ 0 := fun h0 => by
    have h := congr_arg (fun q : (ZMod p)[X] => q.coeff 2) h0
    simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C, coeff_zero] at h; norm_num at h
   have hfd : f.natDegree ≤ 2 := (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans
    (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))) (by rw [natDegree_C]; omega))
   exact (Multiset.card_le_card ((Multiset.le_iff_subset Rc.nodup).mpr fun y hy => by
    rw [mem_roots hf0, IsRoot.def]; simpa [f] using (mf hy).2)).trans ((card_roots' f).trans hfd)
  let mD (cd : Fin (p ^ b) × Fin (p ^ b)) : Fin (p ^ (b - 1)) × ZMod p :=
   (⟨cd.2.val / p, by rw [Nat.div_lt_iff_lt_mul hp.out.pos, ← hpb]; exact cd.2.isLt⟩, cd.2.val)
  have hi : Set.InjOn mD ↑(S.filter (·.1 = c)) := fun x hx y hy heq => by
   have hd : x.2.val / p = y.2.val / p := congr_arg (fun t => t.1.val) heq
   have hm : x.2.val % p = y.2.val % p := (ZMod.natCast_eq_natCast_iff' _ _ _).mp (congr_arg Prod.snd heq)
   exact Prod.ext ((mf hx).2.trans (mf hy).2.symm)
    (Fin.ext (by rw [← Nat.div_add_mod x.2.val p, ← Nat.div_add_mod y.2.val p, hd, hm]))
  exact (card_le_of_injOn hi (t := univ ×ˢ Rc) fun cd hcd => by
   rcases mf hcd with ⟨h1, h2⟩; have hdvd := (mf h1).2; rw [h2] at hdvd
   refine mem_product.2 ⟨mem_univ _, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
   have h0 := (natCast_eq_zero_iff _ p).mpr hdvd; push_cast at h0; linear_combination h0).trans
   (by simp [mul_comm]; exact Nat.mul_le_mul_left _ hRc)
 exact (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).le.trans
  ((sum_le_sum fun c _ => hfib c).trans_eq (by simp [mul_comm]))
lemma zmod_neg_val {m : ℕ} (hm : 0 < m) (u : ZMod m) : (-u).val = (m - u.val) % m := by
 have : NeZero m := ⟨hm.ne'⟩
 by_cases hu : u.val = 0
 · have hu0 : u = 0 := ZMod.val_injective m (by simpa using hu); simp [hu0]
 · have he : ((-u).val : ZMod m) = ((m - u.val : ℕ) : ZMod m) := by
    rw [natCast_zmod_val, Nat.cast_sub (ZMod.val_lt u).le, ZMod.natCast_self, zero_sub, natCast_zmod_val]
   have h := (ZMod.natCast_eq_natCast_iff' _ _ _).mp he; rwa [mod_eq_of_lt (ZMod.val_lt (-u))] at h
lemma pow_neg_level {R : Type*} [CommRing R] {p a b t : ℕ} [hp : Fact p.Prime] (hba : b ≤ a) {x : R}
  (Z : ZMod (p ^ a)) (hZ : Z.val = p ^ (a - b) * t) : x ^ (-Z).val = (x ^ (p ^ (a - b))) ^ ((p ^ b - t) % p ^ b) := by
 have hpa : p ^ a = p ^ (a - b) * p ^ b := by rw [← pow_add, Nat.sub_add_cancel hba]
 rw [zmod_neg_val (pow_pos hp.out.pos a), hZ, hpa, ← Nat.mul_sub, Nat.mul_mod_mul_left, pow_mul]
noncomputable def bOfP (p a : ℕ) [Fact p.Prime] (ha : 1 ≤ a) (C D : ZMod (p ^ a)) : ℕ :=
 if h : ¬ (C = 0 ∧ D = 0) then (prime_pow_pair_level ha C D h).choose else 0
lemma bOfP_spec {p a : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) {C D : ZMod (p ^ a)} (hCD : ¬ (C = 0 ∧ D = 0)) :
  let b := bOfP p a ha C D; let c := C.val / p ^ (a - b); let d := D.val / p ^ (a - b)
  1 ≤ b ∧ b ≤ a ∧ c < p ^ b ∧ d < p ^ b ∧ ¬ (p ∣ c ∧ p ∣ d) ∧ C.val = p ^ (a - b) * c ∧ D.val = p ^ (a - b) * d := by
 have hb : bOfP p a ha C D = (prime_pow_pair_level ha C D hCD).choose := dif_pos hCD
 set b := (prime_pow_pair_level ha C D hCD).choose
 obtain ⟨c, d, h1, h2, hc, hd, hnd, hC, hD⟩ := (prime_pow_pair_level ha C D hCD).choose_spec
 have hp' := pow_pos hp.out.pos (a - b)
 have hc' : C.val / p ^ (a - b) = c := by rw [hC, Nat.mul_div_cancel_left c hp']
 have hd' : D.val / p ^ (a - b) = d := by rw [hD, Nat.mul_div_cancel_left d hp']
 dsimp only; rw [hb, hc', hd']; exact ⟨h1, h2, hc, hd, hnd, hC, hD⟩
lemma level_CD_eq {p a b : ℕ} [hp : Fact p.Prime] (ha : 1 ≤ a) {C1 D1 C2 D2 : ZMod (p ^ a)}
  (h1 : ¬ (C1 = 0 ∧ D1 = 0)) (h2 : ¬ (C2 = 0 ∧ D2 = 0)) (hb1 : bOfP p a ha C1 D1 = b) (hb2 : bOfP p a ha C2 D2 = b)
  (hc : (C1.val / p ^ (a - b)) % p ^ b = (C2.val / p ^ (a - b)) % p ^ b)
  (hd : (D1.val / p ^ (a - b)) % p ^ b = (D2.val / p ^ (a - b)) % p ^ b) : C1 = C2 ∧ D1 = D2 := by
 have s1 := bOfP_spec ha h1; have s2 := bOfP_spec ha h2; dsimp only at s1 s2; rw [hb1] at s1; rw [hb2] at s2
 rw [mod_eq_of_lt s1.2.2.1, mod_eq_of_lt s2.2.2.1] at hc; rw [mod_eq_of_lt s1.2.2.2.1, mod_eq_of_lt s2.2.2.2.1] at hd
 exact ⟨ZMod.val_injective _ (by rw [s1.2.2.2.2.2.1, s2.2.2.2.2.2.1, hc]), ZMod.val_injective _ (by rw [s1.2.2.2.2.2.2, s2.2.2.2.2.2.2, hd])⟩
lemma sum_le_mul {ι : Type*} {S : Finset ι} {f : ι → ℝ} {c B : ℝ} (hc : 0 ≤ c) (hB : (S.card : ℝ) ≤ B)
  (hf : ∀ x ∈ S, f x ≤ c) : ∑ x ∈ S, f x ≤ B * c :=
 (sum_le_sum hf).trans (by rw [sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right hB hc)
lemma p_div_sub_le {p : ℕ} (hp5 : 5 ≤ p) : (p : ℝ) / ((p : ℝ) - 1) ≤ 5 / 4 := by
 have : (5 : ℝ) ≤ ↑p := by exact_mod_cast hp5
 rw [div_le_div_iff₀ (by linarith) (by norm_num : (0 : ℝ) < 4)]; linarith
lemma sum_Icc_mul_pow {p a : ℕ} (hp5 : 5 ≤ p) {c : ℝ} (hc : 0 ≤ c) {f : ℕ → ℝ}
  (hf : ∀ b ∈ Icc 1 a, f b ≤ c * (p : ℝ) ^ b) : ∑ b ∈ Icc 1 a, f b ≤ (5 / 4) * c * (p : ℝ) ^ a := by
 calc _ ≤ c * ∑ b ∈ Icc 1 a, (p : ℝ) ^ b := by rw [mul_sum]; exact sum_le_sum hf
  _ ≤ c * (((p : ℝ) / (↑p - 1)) * (p : ℝ) ^ a) := mul_le_mul_of_nonneg_left (geom_sum_pow_Icc_le p a (by omega)) hc
  _ ≤ c * ((5 / 4) * (p : ℝ) ^ a) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (p_div_sub_le hp5) (by positivity)) hc
  _ = _ := by ring
lemma sum_fibers_le {ι : Type*} {p a k M : ℕ} (hp5 : 5 ≤ p) {S : ℕ → Finset ι} {f : ι → ℝ}
  (hc : ∀ b ∈ Icc 1 a, (S b).card ≤ M * (p ^ b) ^ 2)
  (hf : ∀ b ∈ Icc 1 a, ∀ x ∈ S b, f x ≤ ((k : ℝ) / ((p : ℝ) ^ (b - 1) * (↑p - 1))) * log ↑p) :
  ∑ b ∈ Icc 1 a, ∑ x ∈ S b, f x ≤ (25 / 16 : ℝ) * ↑k * ↑M * (p : ℝ) ^ a * log ↑p := by
 have hpR : (5 : ℝ) ≤ ↑p := by exact_mod_cast hp5
 have hl : (0 : ℝ) ≤ log ↑p := (Real.log_pos (by linarith)).le
 have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
 have h1 := sum_Icc_mul_pow hp5 (by positivity : (0 : ℝ) ≤ (5 / 4) * ↑k * ↑M * log ↑p) fun b hb => by
  have hpb : (p : ℝ) ^ b = (p : ℝ) ^ (b - 1) * ↑p := by rw [← pow_succ, Nat.sub_add_cancel (mem_Icc.1 hb).1]
  have hne : (p : ℝ) ^ (b - 1) ≠ 0 := by positivity
  calc _ ≤ (M * ((p : ℝ) ^ b) ^ 2) * (((k : ℝ) / ((p : ℝ) ^ (b - 1) * (↑p - 1))) * log ↑p) :=
     sum_le_mul (by positivity) (by exact_mod_cast hc b hb) (hf b hb)
   _ = ((p : ℝ) / (↑p - 1)) * (↑k * ↑M * log ↑p * (p : ℝ) ^ b) := by rw [sq, hpb]; field_simp [hne, hp1.ne']
   _ ≤ (5 / 4) * (↑k * ↑M * log ↑p * (p : ℝ) ^ b) := mul_le_mul_of_nonneg_right (p_div_sub_le hp5) (by positivity)
   _ = _ := by ring
 linarith
lemma wval_unit_mul {R : Type*} [CommRing R] [IsDedekindDomain R] (v : HeightOneSpectrum R) {u F lead rem : R}
  (hu : IsUnit u) (hl : lead ≠ 0) (heq : u * F = lead + rem) (hrem : rem ∈ v.asIdeal ^ (wval v lead + 1)) :
  wval v F = wval v lead := by
 have hne : u * F ≠ 0 := by rw [heq]; exact add_ne_zero_of_mem_pow v hl hrem
 have hw : wval v (u * F) = wval v lead := by rw [heq, wval_add_of_mem_pow v hl hrem]
 rwa [wval_mul v hu.ne_zero (right_ne_zero_of_mul hne), wval_eq_zero_of_isUnit v hu, zero_add] at hw
section NFHelpers
variable {K : Type*} [Field K] [NumberField K] {p : ℕ} [hp : Fact p.Prime]
 (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
lemma wval_p_pos : 0 < wval v (p : 𝓞 K) := by
 have hps : ((p : ℕ) : ℤ) ∈ Ideal.span {((p : ℕ) : ℤ)} := Ideal.mem_span_singleton_self _
 rw [Ideal.LiesOver.over (p := Ideal.span {(p : ℤ)}) (P := v.asIdeal)] at hps
 exact (wval_pos_iff v (Nat.cast_ne_zero.mpr hp.out.ne_zero)).mpr (by simpa [mem_comap] using hps)
lemma prim_basics {b : ℕ} (hb : 1 ≤ b) {g : 𝓞 K} (hg : IsPrimitiveRoot g (p ^ b)) :
  g - 1 ≠ 0 ∧ 0 < wval v (g - 1) ∧ IsUnit g ∧ p ^ (b - 1) * (p - 1) * wval v (g - 1) = wval v (p : 𝓞 K) ∧
   ∀ k < p ^ b, g ^ k * g ^ ((p ^ b - k) % p ^ b) = 1 := by
 have hne : g - 1 ≠ 0 := fun h0 => by
  have h1 : g = 1 := sub_eq_zero.mp h0; rw [h1] at hg
  have := hg.unique IsPrimitiveRoot.one; have := one_lt_pow₀ hp.out.one_lt (by omega : b ≠ 0); omega
 have htot := totient_mul_wval_sub_one_prime_pow p b hb v hg; rw [Nat.totient_prime_pow hp.out hb] at htot
 have hpos : 0 < wval v (g - 1) := by
  have := wval_p_pos (p := p) v; by_contra h0
  have : wval v (g - 1) = 0 := by omega
  rw [this, mul_zero] at htot; omega
 have hu : IsUnit g := ⟨Units.mkOfMulEqOne _ (g ^ (p ^ b - 1))
  (by rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow _ _ hp.out.pos), hg.pow_eq_one]), rfl⟩
 refine ⟨hne, hpos, hu, htot, fun k hk => ?_⟩
 by_cases hk0 : k = 0
 · simp [hk0]
 · rw [mod_eq_of_lt (Nat.sub_lt (pow_pos hp.out.pos b) (Nat.pos_of_ne_zero hk0)), ← pow_add, Nat.add_sub_of_le hk.le, hg.pow_eq_one]
lemma wval_int_mul_pow {z : ℤ} {w : 𝓞 K} (hw : w ≠ 0) (hz : ¬ (p : ℤ) ∣ z) (k : ℕ) :
  (z : 𝓞 K) * w ^ k ≠ 0 ∧ wval v ((z : 𝓞 K) * w ^ k) = k * wval v w := by
 have hzi : z ≠ 0 := fun h => hz (h ▸ dvd_zero _); have hzc : (z : 𝓞 K) ≠ 0 := Int.cast_ne_zero.mpr hzi
 have hw0 : wval v (z : 𝓞 K) = 0 := by
  rw [wval_intCast_eq p v hzi, padicValNat.eq_zero_of_not_dvd (fun h => hz (Int.natCast_dvd.mpr h)), mul_zero]
 exact ⟨mul_ne_zero hzc (pow_ne_zero k hw), by rw [wval_mul v hzc (pow_ne_zero k hw), hw0, zero_add, wval_pow v hw]⟩
lemma term_le_wval {b k : ℕ} (hb : 1 ≤ b) {g x : 𝓞 K} (hg : IsPrimitiveRoot g (p ^ b)) (hw : wval v x ≤ k * wval v (g - 1)) :
  (wval v x : ℝ) / (wval v (p : 𝓞 K) : ℝ) * log ↑p ≤ ((k : ℝ) / ((p : ℝ) ^ (b - 1) * (↑p - 1))) * log ↑p := by
 have heR : (0 : ℝ) < (wval v (p : 𝓞 K) : ℝ) := by exact_mod_cast wval_p_pos (p := p) v
 have hl : (0 : ℝ) ≤ log ↑p := (Real.log_pos (by exact_mod_cast hp.out.one_lt)).le
 have h1 : (p : ℝ) ^ (b - 1) * (↑p - 1) * (wval v (g - 1) : ℝ) = (wval v (p : 𝓞 K) : ℝ) := by
  have h2 : ((p ^ (b - 1) * (p - 1) * wval v (g - 1) : ℕ) : ℝ) = (wval v (p : 𝓞 K) : ℝ) := by exact_mod_cast (prim_basics v hb hg).2.2.2.1
  rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.out.pos, Nat.cast_one] at h2
 have hp1 : (1 : ℝ) < ↑p := by exact_mod_cast hp.out.one_lt
 have hden : (0 : ℝ) < (p : ℝ) ^ (b - 1) * (↑p - 1) := by positivity
 refine mul_le_mul_of_nonneg_right ?_ hl; rw [div_le_div_iff₀ heR hden]
 have hwR : (wval v x : ℝ) ≤ ↑k * (wval v (g - 1) : ℝ) := by exact_mod_cast hw
 nlinarith [mul_le_mul_of_nonneg_right hwR hden.le]
lemma card_zeroM_le {m : ℕ} [NeZero m] (hp5 : 5 ≤ p) (hpm : ¬ p ∣ m) {w : 𝓞 K} (hw : IsPrimitiveRoot w m)
  (Z : Finset (ZMod m × ZMod m))
  (hZ : ∀ q ∈ Z, F_laurent (w ^ q.1.val) (w ^ (-q.1).val) (w ^ q.2.val) (w ^ (-q.2).val) ∈ v.asIdeal) : Z.card ≤ 2 * m := by
 classical
 have : v.asIdeal.IsMaximal := v.isMaximal; let : Field (𝓞 K ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
 have : CharP (𝓞 K ⧸ v.asIdeal) p := charP_quotient_of_liesOver p v; set mk := Ideal.Quotient.mk v.asIdeal
 have h8 : (8 : 𝓞 K ⧸ v.asIdeal) ≠ 0 := by simpa using two_pow_ne_zero (k := 𝓞 K ⧸ v.asIdeal) hp.out hp5 3
 have hinj := root_pow_inj_mod_prime p m hpm v hw
 have hne : ∀ u : ZMod m, mk (w ^ u.val) ≠ 0 := fun u h0 => zero_ne_one (by
  have h1 := congr_arg mk (pow_val_mul_neg hw.pow_eq_one u); rwa [map_mul, map_one, h0, zero_mul] at h1)
 have hinv : ∀ u : ZMod m, mk (w ^ (-u).val) = (mk (w ^ u.val))⁻¹ := fun u =>
  eq_inv_of_mul_eq_one_right (by rw [← map_mul, pow_val_mul_neg hw.pow_eq_one u, map_one])
 have hfib : ∀ x : ZMod m, (Z.filter (·.1 = x)).card ≤ 2 := fun x => by
  have ho : Set.InjOn (fun q : ZMod m × ZMod m => mk (w ^ q.2.val)) ↑(Z.filter (·.1 = x)) :=
   fun _ h1 _ h2 heq => Prod.ext ((mf h1).2.trans (mf h2).2.symm) (hinj heq)
  rw [← card_image_of_injOn ho]
  refine card_F_laurent_y_le_two h8 (mk (w ^ x.val)) (hne x) _ fun y hy => ?_
  obtain ⟨q, hq, rfl⟩ := mem_image.1 hy; refine ⟨hne q.2, ?_⟩
  have h0 : mk (F_laurent (w ^ q.1.val) (w ^ (-q.1).val) (w ^ q.2.val) (w ^ (-q.2).val)) = 0 := eq_zero_iff_mem.2 (hZ q (mf hq).1)
  simpa only [F_laurent, map_sub, map_mul, map_ofNat, (mf hq).2, hinv] using h0
 exact (card_eq_sum_card_fiberwise (f := Prod.fst) (fun _ _ => mem_univ _)).le.trans
  ((sum_le_sum fun x _ => hfib x).trans_eq (by simp [ZMod.card, mul_comm]))
lemma wval_prime_pow_good {b : ℕ} (hp5 : 5 ≤ p) (hb : 1 ≤ b) {g : 𝓞 K} (hg : IsPrimitiveRoot g (p ^ b))
  {c d : ℕ} (hc : c < p ^ b) (hd : d < p ^ b) (hQ : ¬ p ∣ c ^ 2 + c * d + d ^ 2) : wval v (Fp g (p ^ b) c d) = 2 * wval v (g - 1) := by
 obtain ⟨hw_ne, hw_pos, hu, _, hinv⟩ := prim_basics v hb hg; set w := g - 1
 obtain ⟨rem, hexp⟩ := F_laurent_expand (a := (1 : 𝓞 K)) (ai := 1) (b := 1) (bi := 1) (hinv c hc) (hinv d hd) 3
 simp only [one_mul, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one] at hexp
 set C2 : ℤ := t6 1 1 1 1 c d (fun k => (k.choose 2 : ℤ))
 have hC2 : C2 = -((2 * (c ^ 2 + c * d + d ^ 2) : ℕ) : ℤ) := by
  have h2 := two_mul_t6_c2 (1 : ℤ) 1 1 1 c d
  have : (2 : ℤ) * C2 = (2 : ℤ) * (-((2 * (c ^ 2 + c * d + d ^ 2) : ℕ) : ℤ)) := by
   dsimp only [C2]; rw [h2]; dsimp only [t6]; push_cast; ring
  omega
 have h01 := t6_one_01 (R := 𝓞 K) c d
 have hexp' : g ^ (c + d) * Fp g (p ^ b) c d = (C2 : 𝓞 K) * w ^ 2 + w ^ 3 * rem := by
  have hc2 : t6 (1 : 𝓞 K) 1 1 1 c d (fun k => (k.choose 2 : 𝓞 K)) = (C2 : 𝓞 K) := by simp [C2, t6]
  unfold Fp; rw [hexp, hc2]; linear_combination h01.1 + h01.2 * w
 have hnd : ¬ (p : ℤ) ∣ C2 := fun h => by
  rw [hC2, dvd_neg, Int.ofNat_dvd] at h
  rcases hp.out.dvd_mul.mp h with h2 | hq
  · have := Nat.le_of_dvd (by norm_num) h2; omega
  · exact hQ hq
 obtain ⟨hl_ne, hlw⟩ := wval_int_mul_pow v hw_ne hnd 2
 rw [wval_unit_mul v (hu.pow (c + d)) hl_ne hexp' (by
  rw [hlw]; exact mul_mem_right rem _ ((le_wval_iff_mem_pow v (pow_ne_zero 3 hw_ne) _).mp (by rw [wval_pow v hw_ne]; omega))), hlw]
lemma wval_prime_pow_spec {b : ℕ} (hp5 : 5 ≤ p) (hb : 2 ≤ b) {g : 𝓞 K} (hg : IsPrimitiveRoot g (p ^ b))
  {c d : ℕ} (hc : c < p ^ b) (hd : d < p ^ b) (hcd : ¬ (p ∣ c ∧ p ∣ d)) (hQ : p ∣ c ^ 2 + c * d + d ^ 2) :
  wval v (Fp g (p ^ b) c d) = 6 * wval v (g - 1) := by
 obtain ⟨_, hnd_d, hp7⟩ := quad_dvd_ge7 hp.out hp5 hcd hQ
 obtain ⟨hw_ne, hw_pos, hu, htot, hinv⟩ := prim_basics v (by omega : 1 ≤ b) hg; set w := g - 1
 set I := v.asIdeal ^ (6 * wval v w + 1)
 have hpm : (p : 𝓞 K) ∈ I := by
  have h1 : 7 ≤ p ^ (b - 1) := hp7.trans (by simpa using Nat.pow_le_pow_right hp.out.pos (by omega : 1 ≤ b - 1))
  have : 6 ≤ p - 1 := by omega
  have h42 : 42 ≤ p ^ (b - 1) * (p - 1) := by nlinarith
  have he : 42 * wval v w ≤ wval v (p : 𝓞 K) := by rw [← htot]; exact Nat.mul_le_mul_right _ h42
  exact (le_wval_iff_mem_pow v (Nat.cast_ne_zero.mpr hp.out.ne_zero) _).mp (by omega)
 obtain ⟨rem, hexp⟩ := F_laurent_expand (a := (1 : 𝓞 K)) (ai := 1) (b := 1) (bi := 1) (hinv c hc) (hinv d hd) 7
 simp only [one_mul, sum_range_succ, range_zero, sum_empty, zero_add, pow_zero, pow_one, mul_one] at hexp
 let Cj (j : ℕ) : ℤ := t6 1 1 1 1 c d (fun k => (k.choose j : ℤ))
 have hcast : ∀ j, t6 (1 : 𝓞 K) 1 1 1 c d (fun k => (k.choose j : 𝓞 K)) = (Cj j : 𝓞 K) := fun j => by simp [Cj, t6]
 have h01 := t6_one_01 (R := 𝓞 K) c d
 have hexp' : g ^ (c + d) * Fp g (p ^ b) c d =
   (Cj 6 : 𝓞 K) * w ^ 6 + ((Cj 2 : 𝓞 K) * w ^ 2 + (Cj 3 : 𝓞 K) * w ^ 3 + (Cj 4 : 𝓞 K) * w ^ 4 + (Cj 5 : 𝓞 K) * w ^ 5 + w ^ 7 * rem) := by
  unfold Fp; rw [hexp, hcast 2, hcast 3, hcast 4, hcast 5, hcast 6]; linear_combination h01.1 + h01.2 * w
 set x : ZMod p := (c : ZMod p); set y : ZMod p := (d : ZMod p)
 have hQz : x ^ 2 + x * y + y ^ 2 = 0 := by have h := (natCast_eq_zero_iff _ p).mpr hQ; push_cast at h; exact h
 have hT2 : x ^ 2 + y ^ 2 + (x + y) ^ 2 = 0 := by linear_combination 2 * hQz
 have hT4 : x ^ 4 + y ^ 4 + (x + y) ^ 4 = 0 := by linear_combination 2 * (x ^ 2 + x * y + y ^ 2) * hQz
 have hT6 : x ^ 6 + y ^ 6 + (x + y) ^ 6 = 3 * y ^ 6 := by linear_combination (2 * (x ^ 2 + x * y + y ^ 2) ^ 2 + 3 * y * (x * y * (x + y) - y ^ 3)) * hQz
 let P (k : ℕ) : ZMod p := t6 1 1 1 1 c d (fun z => (z : ZMod p) ^ k)
 have hP1 : P 1 = 0 := by dsimp [P, t6]; push_cast; ring
 have hP2 : P 2 = 0 := by dsimp [P, t6]; push_cast; linear_combination -2 * hT2
 have hP3 : P 3 = 0 := by dsimp [P, t6]; push_cast; linear_combination -6 * (x + y) * hT2
 have hP4 : P 4 = 0 := by dsimp [P, t6]; push_cast; linear_combination -12 * (x + y) ^ 2 * hT2 - 2 * hT4
 have hP5 : P 5 = 0 := by dsimp [P, t6]; push_cast; linear_combination -20 * (x + y) ^ 3 * hT2 - 10 * (x + y) * hT4
 have hP6 : P 6 = -6 * y ^ 6 := by dsimp [P, t6]; push_cast; linear_combination -30 * (x + y) ^ 4 * hT2 - 30 * (x + y) ^ 2 * hT4 - 2 * hT6
 have hfac : ∀ j : ℕ, (j.factorial : ZMod p) * (Cj j : ZMod p) = t6 1 1 1 1 c d (fun z => ∏ i ∈ range j, ((z : ZMod p) - i)) := fun j => by
  have : (Cj j : ZMod p) = t6 1 1 1 1 c d (fun z => (z.choose j : ZMod p)) := by simp [Cj, t6]
  rw [this]; simp only [t6, mul_sub, one_mul, mul_left_comm (j.factorial : ZMod p) 6, fac_mul_choose]
 have h720 : ∀ {k : ℕ}, k ∣ 720 → (k : ZMod p) ≠ 0 := fun hk h0 => not_dvd_720 hp.out hp7 (dvd_trans ((natCast_eq_zero_iff _ p).mp h0) hk)
 have hpc : ∀ j : ℕ, j.factorial ∣ 720 → t6 1 1 1 1 c d (fun z => ∏ i ∈ range j, ((z : ZMod p) - i)) = 0 → (Cj j : 𝓞 K) * w ^ j ∈ I :=
  fun j hk h0 => by
   obtain ⟨t, ht⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp ((mul_eq_zero.mp ((hfac j).trans h0)).resolve_left (h720 hk))
   rw [ht, Int.cast_mul, Int.cast_natCast, mul_assoc]; exact mul_mem_right _ _ hpm
 have hndC6 : ¬ (p : ℤ) ∣ Cj 6 := fun hC6 => by
  have h6eq : ((6).factorial : ZMod p) * (Cj 6 : ZMod p) = -6 * y ^ 6 := by
   rw [hfac 6]; simp [prod_range_succ]; dsimp [P, t6] at *; linear_combination hP6 - 15 * hP5 + 85 * hP4 - 225 * hP3 + 274 * hP2 - 120 * hP1
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hC6, mul_zero] at h6eq
  have hy0 : y ≠ 0 := fun h0 => hnd_d ((natCast_eq_zero_iff d p).mp h0)
  have h6ne : ((6 : ℕ) : ZMod p) ≠ 0 := h720 (by norm_num)
  exact mul_ne_zero (neg_ne_zero.mpr (by simpa using h6ne)) (pow_ne_zero 6 hy0) h6eq.symm
 obtain ⟨hl_ne, hlw⟩ := wval_int_mul_pow v hw_ne hndC6 6
 rw [wval_unit_mul v (hu.pow (c + d)) hl_ne hexp' (by
  rw [hlw]
  refine add_mem _ (add_mem _ (add_mem _ (add_mem _ ?_ ?_) ?_) ?_)
   (mul_mem_right rem _ ((le_wval_iff_mem_pow v (pow_ne_zero 7 hw_ne) _).mp (by rw [wval_pow v hw_ne]; omega)))
  · exact hpc 2 (by norm_num) (by simp [prod_range_succ]; dsimp [P, t6] at *; linear_combination hP2 - hP1)
  · exact hpc 3 (by norm_num) (by simp [prod_range_succ]; dsimp [P, t6] at *; linear_combination hP3 - 3 * hP2 + 2 * hP1)
  · exact hpc 4 (by norm_num) (by simp [prod_range_succ]; dsimp [P, t6] at *; linear_combination hP4 - 6 * hP3 + 11 * hP2 - 6 * hP1)
  · exact hpc 5 (by norm_num) (by simp [prod_range_succ]; dsimp [P, t6] at *; linear_combination hP5 - 10 * hP4 + 35 * hP3 - 50 * hP2 + 24 * hP1)), hlw]
end NFHelpers
lemma Q_tan_eval_eq {k : Type*} [Field k] (u : k) (hR0 : u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) ≠ 0) :
  let x := X_eval u; let y := Y_eval u
  let Dx := -(x - x⁻¹) - (x * y - x⁻¹ * y⁻¹); let Dy := -(y - y⁻¹) - (x * y - x⁻¹ * y⁻¹)
  let Dxx := -(x + x⁻¹) - (x * y + x⁻¹ * y⁻¹); let Dyy := -(y + y⁻¹) - (x * y + x⁻¹ * y⁻¹)
  let Dxy := -(x * y + x⁻¹ * y⁻¹)
  Dy ^ 2 * Dxx - 2 * Dy * Dx * Dxy + Dx ^ 2 * Dyy = 128 * (u ^ 2 - u + 1) ^ 6 / (u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1)) ^ 2 := by
 rcases mul_ne_zero_iff.1 hR0 with ⟨h3', h4⟩; rcases mul_ne_zero_iff.1 h3' with ⟨h2', h3⟩
 rcases mul_ne_zero_iff.1 h2' with ⟨h1', h2⟩; rcases mul_ne_zero_iff.1 h1' with ⟨h0, h1⟩
 dsimp only; set R := u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1); set x := X_eval u; set y := Y_eval u
 have hX : R * x = u ^ 2 * (u - 1) * (u + 1) * (2 * u - 1) ^ 2 := by unfold x X_eval; rw [mul_div_assoc', div_eq_iff h3]; dsimp [R]; ring
 have hXi : R * x⁻¹ = (u - 2) ^ 2 * (u - 1) * (u + 1) := by unfold x X_eval; rw [inv_div, mul_div_assoc', div_eq_iff (mul_ne_zero h0 h4)]; dsimp [R]; ring
 have hY : R * y = -((u - 2) ^ 2 * (u - 1) ^ 2 * (2 * u - 1)) := by unfold y Y_eval; rw [mul_div_assoc', div_eq_iff (mul_ne_zero h0 h2)]; dsimp [R]; ring
 have hYi : R * y⁻¹ = -(u ^ 2 * (u + 1) ^ 2 * (2 * u - 1)) := by unfold y Y_eval; rw [inv_div, mul_div_assoc', div_eq_iff (neg_ne_zero.mpr (mul_ne_zero h3 h1))]; dsimp [R]; ring
 have hXY : R * (x * y) = -(u * (u - 2) * (u - 1) ^ 2 * (2 * u - 1) ^ 2) := mul_left_cancel₀ hR0 (by
  calc R * (R * (x * y)) = (R * x) * (R * y) := by ring
   _ = _ := by rw [hX, hY]; dsimp [R]; ring)
 have hXYi : R * (x⁻¹ * y⁻¹) = -(u * (u - 2) * (u + 1) ^ 2) := mul_left_cancel₀ hR0 (by
  calc R * (R * (x⁻¹ * y⁻¹)) = (R * x⁻¹) * (R * y⁻¹) := by ring
   _ = _ := by rw [hXi, hYi]; dsimp [R]; ring)
 rw [eq_div_iff (pow_ne_zero 2 hR0)]; apply mul_left_cancel₀ hR0
 have hs : ∀ a b c d e : k, R * ((b ^ 2 * c - 2 * b * a * e + a ^ 2 * d) * R ^ 2) =
   (R * b) ^ 2 * (R * c) - 2 * (R * b) * (R * a) * (R * e) + (R * a) ^ 2 * (R * d) := fun _ _ _ _ _ => by ring
 rw [hs]; simp only [mul_neg, mul_sub, mul_add, hX, hXi, hY, hYi, hXY, hXYi]; dsimp only [R]; ring
lemma wval_mixed_le {K : Type} [Field K] [NumberField K] (K0 : IntermediateField ℚ K) {p m : ℕ} [hp : Fact p.Prime] [NeZero m]
  [IsCyclotomicExtension {m} ℚ K0] (hp5 : 5 ≤ p) (hpm : ¬ p ∣ m) (hP2 : OMA_A351888.Part2_Interface)
  (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
  {a0 ai0 b0 bi0 : 𝓞 K0} (ha_inv : a0 * ai0 = 1) (hb_inv : b0 * bi0 = 1)
  (hn11 : ¬ (a0 - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K0) (𝓞 K)) ∧ b0 - 1 ∈ v.asIdeal.comap (algebraMap (𝓞 K0) (𝓞 K))))
  (hF0m : F_laurent (algebraMap (𝓞 K0) (𝓞 K) a0) (algebraMap (𝓞 K0) (𝓞 K) ai0)
    (algebraMap (𝓞 K0) (𝓞 K) b0) (algebraMap (𝓞 K0) (𝓞 K) bi0) ∈ v.asIdeal)
  {b : ℕ} (hb : 1 ≤ b) {g : 𝓞 K} (hg : IsPrimitiveRoot g (p ^ b))
  {c d : ℕ} (hc : c < p ^ b) (hd : d < p ^ b) (hcd : ¬ (p ∣ c ∧ p ∣ d)) :
  let f := algebraMap (𝓞 K0) (𝓞 K)
  wval v (F_laurent (f a0 * g ^ c) (f ai0 * g ^ ((p ^ b - c) % p ^ b))
    (f b0 * g ^ d) (f bi0 * g ^ ((p ^ b - d) % p ^ b))) ≤ 2 * wval v (g - 1) := by
 intro f; set P := v.asIdeal; set a := f a0; set ai := f ai0; set b' := f b0; set bi := f bi0
 obtain ⟨hw_ne, hw_pos, hu, htot, hinv⟩ := prim_basics v hb hg; set w := g - 1; set e := wval v (p : 𝓞 K)
 have he4 : 4 * wval v w ≤ e := by
  have : 1 ≤ p ^ (b - 1) := Nat.one_le_pow _ _ hp.out.pos
  have : 4 ≤ p - 1 := by omega
  have h4 : 4 ≤ p ^ (b - 1) * (p - 1) := by nlinarith
  rw [← htot]; exact Nat.mul_le_mul_right _ h4
 obtain ⟨v0, hv0_eq, _, _, hv0_w⟩ := wval_eq_e_mul_of_unramified_sub K0 p m hpm v
 have hsub : ∀ x0 : 𝓞 K0, f x0 ∈ P → f x0 ∈ P ^ e := fun x0 hx0 => by
  by_cases h0 : x0 = 0
  · rw [h0, map_zero]; exact (P ^ e).zero_mem
  · have hw0 : 1 ≤ wval v0 x0 := (wval_pos_iff v0 h0).mpr (by rwa [hv0_eq, mem_comap])
    have hxK : f x0 ≠ 0 := fun hK0 => by
     have hc' : algebraMap (𝓞 K) K (f x0) = algebraMap K0 K (algebraMap (𝓞 K0) K0 x0) := by
      simp only [f, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]
     rw [hK0, map_zero] at hc'; exact h0 (NumberField.RingOfIntegers.coe_injective ((algebraMap K0 K).injective hc'.symm))
    exact (le_wval_iff_mem_pow v hxK e).mp (by rw [hv0_w x0 h0]; exact Nat.le_mul_of_pos_right e hw0)
 obtain ⟨rem, hexp⟩ := F_laurent_expand (a := a) (ai := ai) (b := b') (bi := bi) (hinv c hc) (hinv d hd) 3
 simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.choose_zero_right, Nat.choose_one_right, pow_zero, pow_one, Nat.cast_one, mul_one] at hexp
 set L0 := F_laurent a ai b' bi; set L1 := t6 a ai b' bi c d (fun k => (k : 𝓞 K))
 set L2 := t6 a ai b' bi c d (fun k => (k.choose 2 : 𝓞 K))
 have hexp' : g ^ (c + d) * F_laurent (a * g ^ c) (ai * g ^ ((p ^ b - c) % p ^ b)) (b' * g ^ d) (bi * g ^ ((p ^ b - d) % p ^ b)) =
   L0 + L1 * w + L2 * w ^ 2 + w ^ 3 * rem := by rw [hexp]; unfold L0 L1 L2 F_laurent t6; ring
 have hL0e : L0 ∈ P ^ e := by
  have heq : f (F_laurent a0 ai0 b0 bi0) = L0 := by simp only [L0, F_laurent, map_sub, map_mul, map_ofNat, a, ai, b', bi]
  rw [← heq] at hF0m ⊢; exact hsub _ hF0m
 have hwm : ∀ k r x, r ≤ k * wval v w → w ^ k * x ∈ P ^ r := fun k r x h =>
  mul_mem_right x _ ((le_wval_iff_mem_pow v (pow_ne_zero k hw_ne) r).mp (by rw [wval_pow v hw_ne]; exact h))
 by_cases hL1m : L1 ∈ P
 · have hL1e : L1 ∈ P ^ e := by
    have heq : f (t6 a0 ai0 b0 bi0 c d (fun k => (k : 𝓞 K0))) = L1 := by simp only [L1, t6, map_sub, map_mul, map_ofNat, map_natCast, a, ai, b', bi]
    rw [← heq] at hL1m ⊢; exact hsub _ hL1m
   have hL2n : L2 ∉ P := fun hL2m => by
    have : P.IsMaximal := v.isMaximal; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
    have : CharP (𝓞 K ⧸ P) p := charP_quotient_of_liesOver p v; let Q := 𝓞 K ⧸ P
    set mk := Ideal.Quotient.mk P; set x := mk a; set y := mk b'
    have hmi : ∀ {s si : 𝓞 K}, s * si = 1 → mk s ≠ 0 ∧ mk si = (mk s)⁻¹ := fun h =>
     ⟨fun h0 => zero_ne_one (by have h1 := congr_arg mk h; rwa [map_mul, map_one, h0, zero_mul] at h1),
      eq_inv_of_mul_eq_one_right (by rw [← map_mul, h, map_one])⟩
    obtain ⟨hx0, hxi⟩ := hmi (by simp only [a, ai, ← map_mul, ha_inv, map_one] : a * ai = 1)
    obtain ⟨hy0, hyi⟩ := hmi (by simp only [b', bi, ← map_mul, hb_inv, map_one] : b' * bi = 1)
    have h1m : ∀ {s : 𝓞 K0}, mk (f s) = 1 → s - 1 ∈ P.comap f := fun h => by
     rw [mem_comap, map_sub, map_one, ← eq_zero_iff_mem, map_sub, map_one]; exact sub_eq_zero.mpr h
    have hn11k : ¬ (x = 1 ∧ y = 1) := fun ⟨hx1, hy1⟩ => hn11 ⟨h1m hx1, h1m hy1⟩
    have hFxy : F_laurent x x⁻¹ y y⁻¹ = 0 := by
     have hm0 : mk L0 = 0 := eq_zero_iff_mem.2 hF0m
     simpa only [L0, F_laurent, map_sub, map_mul, map_ofNat, hxi, hyi] using hm0
    obtain ⟨_, hR0, hXu, hYu⟩ := hP2.2.2.2.1 p hp.out hp5 Q x y hx0 hy0 hn11k hFxy
    set u := (2 * x - x * y - 1) / (x * y + x - 2)
    have huq : u ^ 2 - u + 1 ≠ 0 := fun h0 => hn11k
     ⟨by rw [← hXu, X_eval, div_eq_iff (fun h => hR0 (by rw [h]; ring))]; linear_combination 2 * h0,
      by rw [← hYu, Y_eval, div_eq_iff (mul_ne_zero (fun h => hR0 (by rw [h]; ring)) (fun h => hR0 (by rw [h]; ring)))]; linear_combination -2 * h0⟩
    set Dx := -(x - x⁻¹) - (x * y - x⁻¹ * y⁻¹); set Dy := -(y - y⁻¹) - (x * y - x⁻¹ * y⁻¹)
    set Dxx := -(x + x⁻¹) - (x * y + x⁻¹ * y⁻¹); set Dyy := -(y + y⁻¹) - (x * y + x⁻¹ * y⁻¹)
    set Dxy := -(x * y + x⁻¹ * y⁻¹); set ck : Q := (c : Q); set dk : Q := (d : Q)
    have hM1 : ck * Dx + dk * Dy = 0 := by
     have h1 : mk L1 = (ck + dk) * F_laurent x x⁻¹ y y⁻¹ + (ck * Dx + dk * Dy) := by
      simp only [L1, t6, map_sub, map_mul, map_ofNat, map_natCast, hxi, hyi]; push_cast; dsimp only [F_laurent, Dx, Dy, ck, dk, x, y]; ring
     rw [eq_zero_iff_mem.2 hL1m, hFxy, mul_zero, zero_add] at h1; exact h1.symm
    have hM2 : ck ^ 2 * Dxx + 2 * ck * dk * Dxy + dk ^ 2 * Dyy = 0 := by
     have h2 : (2 : Q) * mk L2 = (ck + dk) * (ck + dk - 1) * F_laurent x x⁻¹ y y⁻¹ +
       (2 * (ck + dk) - 1) * (ck * Dx + dk * Dy) + (ck ^ 2 * Dxx + 2 * ck * dk * Dxy + dk ^ 2 * Dyy) := by
      have hL2k : mk L2 = t6 x x⁻¹ y y⁻¹ c d (fun k => (k.choose 2 : Q)) := by
       simp only [L2, t6, map_sub, map_mul, map_ofNat, map_natCast, hxi, hyi]; rfl
      rw [hL2k, two_mul_t6_c2]; dsimp only [Q, t6, F_laurent, Dx, Dy, Dxx, Dyy, Dxy, ck, dk]; push_cast; ring
     rw [eq_zero_iff_mem.2 hL2m, mul_zero, hFxy, hM1, mul_zero, mul_zero, zero_add, zero_add] at h2; exact h2.symm
    set Qt := Dy ^ 2 * Dxx - 2 * Dy * Dx * Dxy + Dx ^ 2 * Dyy
    have hQne : Qt ≠ 0 := by
     rw [show Qt = 128 * (u ^ 2 - u + 1) ^ 6 / (u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1)) ^ 2 by
      simpa only [Qt, Dx, Dy, Dxx, Dyy, Dxy, hXu, hYu] using Q_tan_eval_eq u hR0]
     exact div_ne_zero (mul_ne_zero (by simpa using two_pow_ne_zero (k := Q) hp.out hp5 7) (pow_ne_zero 6 huq)) (pow_ne_zero 2 hR0)
    have hq0 : ∀ {z : Q}, z ^ 2 * Qt = 0 → z = 0 := fun h => eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_right hQne)
    exact hcd ⟨(CharP.cast_eq_zero_iff Q p c).mp (hq0 (by dsimp only [Qt]; linear_combination Dy ^ 2 * hM2 + (-2 * ck * Dy * Dxy + (ck * Dx - dk * Dy) * Dyy) * hM1)),
      (CharP.cast_eq_zero_iff Q p d).mp (hq0 (by dsimp only [Qt]; linear_combination Dx ^ 2 * hM2 + (-2 * dk * Dx * Dxy + (dk * Dy - ck * Dx) * Dxx) * hM1))⟩
   have hL2ne : L2 ≠ 0 := fun h0 => hL2n (h0 ▸ P.zero_mem)
   have hlw : wval v (L2 * w ^ 2) = 2 * wval v w := by
    rw [wval_mul v hL2ne (pow_ne_zero 2 hw_ne), (wval_eq_zero_iff v hL2ne).mpr hL2n, zero_add, wval_pow v hw_ne]
   have hple : P ^ e ≤ P ^ (2 * wval v w + 1) := Ideal.pow_le_pow_right (by omega)
   rw [wval_unit_mul v (hu.pow (c + d)) (mul_ne_zero hL2ne (pow_ne_zero 2 hw_ne)) (rem := L0 + L1 * w + w ^ 3 * rem) (by rw [hexp']; ring) (by
    rw [hlw]; exact add_mem _ (add_mem _ (hple hL0e) (mul_mem_right w _ (hple hL1e))) (hwm 3 _ rem (by omega))), hlw]
 · have hL1ne : L1 ≠ 0 := fun h0 => hL1m (h0 ▸ P.zero_mem)
   have hlw : wval v (L1 * w) = wval v w := by rw [wval_mul v hL1ne hw_ne, (wval_eq_zero_iff v hL1ne).mpr hL1m, zero_add]
   rw [wval_unit_mul v (hu.pow (c + d)) (mul_ne_zero hL1ne hw_ne) (rem := L0 + L2 * w ^ 2 + w ^ 3 * rem) (by rw [hexp']; ring) (by
    rw [hlw]; exact add_mem _ (add_mem _ (Ideal.pow_le_pow_right (by omega) hL0e) (by rw [mul_comm]; exact hwm 2 _ L2 (by omega))) (hwm 3 _ rem (by omega))), hlw]; omega
set_option maxHeartbeats 800000 in
theorem case_ramified_ge_five
    (hP2 : OMA_A351888.Part2_Interface) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n B p : ℕ), N₀ ≤ n → 0 < B → p.Prime → 5 ≤ p → p ∣ 3 * n →
      ∀ {K : Type} [Field K] [NumberField K] [NeZero (3 * n)]
        [IsCyclotomicExtension {3 * n} ℚ K],
        ((B : K) = OMA_A351888.B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ K)) →
        (padicValNat p B : ℝ) * Real.log (p : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
 classical
 let M : ℝ := 72 * log 9 / ε; let K1 : ℝ := 6 * M + 18 * M * log 9 + 6 * log 9 + 45 + 36 * |log (ε / 432)|
 refine ⟨max 1 (Nat.ceil (2 * K1 / ε)), ?_⟩
 intro n B p hn hB hp hp5 hpn K _ _ _ _ hB_eq
 have hn1 : 1 ≤ n := le_trans (le_max_left _ _) hn; have : Fact p.Prime := ⟨hp⟩
 let hz := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
 let z : 𝓞 K := hz.toInteger; have hzi : IsPrimitiveRoot z (3 * n) := hz.toInteger_isPrimitiveRoot
 obtain ⟨v, hvo⟩ := exists_heightOneSpectrum_liesOver (K := K) p
 have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hvo; set P := v.asIdeal; set e := wval v (p : 𝓞 K)
 have heR : (0 : ℝ) < ↑e := by exact_mod_cast wval_p_pos (p := p) v
 have hlp : (0 : ℝ) < log ↑p := Real.log_pos (by exact_mod_cast hp.one_lt)
 have hsumB : e * padicValNat p B = ∑ rs : AntiIdx n, wval v (F_root n z rs.1.1.val rs.1.2.val) := e_mul_padicValNat_B_eq_sum hB hB_eq v
 set a := padicValNat p (3 * n); set m := (3 * n) / p ^ a
 have h3n : 3 * n = p ^ a * m := (Nat.mul_div_cancel' pow_padicValNat_dvd).symm
 have ha1 : 1 ≤ a := (padicValNat_dvd_iff_le (by omega : 3 * n ≠ 0)).mp (by simpa using hpn)
 have hm0 : 0 < m := by by_contra h0; push Not at h0; have hm : m = 0 := Nat.eq_zero_of_le_zero h0; rw [hm, mul_zero] at h3n; omega
 have hpm : ¬ p ∣ m := fun ⟨r, hr⟩ => by
  have hpow : p ^ (a + 1) ∣ 3 * n := ⟨r, by rw [h3n, hr, pow_succ]; ring⟩
  have := (padicValNat_dvd_iff_le (by omega : 3 * n ≠ 0)).mp hpow; omega
 have hpa : p ^ a ≤ 3 * n := by nlinarith
 have hppa : p ≤ p ^ a := by simpa using Nat.pow_le_pow_right hp.pos ha1
 have hm3n : m ≤ 3 * n := by have := Nat.one_le_pow a p hp.pos; nlinarith
 have hlp3n : log ↑p ≤ log (3 * ↑n) := Real.log_le_log (by exact_mod_cast hp.pos) (by exact_mod_cast (hppa.trans hpa))
 have : NeZero m := ⟨hm0.ne'⟩; have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
 let wK : K := (IsCyclotomicExtension.zeta (3 * n) ℚ K) ^ (p ^ a)
 have hwK : IsPrimitiveRoot wK m := hz.pow (NeZero.pos (3 * n)) h3n
 let K0 : IntermediateField ℚ K := IntermediateField.adjoin ℚ {wK}
 have : IsCyclotomicExtension {m} ℚ K0 := hwK.intermediateField_adjoin_isCyclotomicExtension ℚ
 let w0K : K0 := IntermediateField.AdjoinSimple.gen ℚ wK
 have hw0K : IsPrimitiveRoot w0K m := IsPrimitiveRoot.coe_submonoidClass_iff.mp hwK
 let w0 : 𝓞 K0 := hw0K.toInteger; let wi : 𝓞 K := z ^ (p ^ a); let xi : 𝓞 K := z ^ m
 set f := algebraMap (𝓞 K0) (𝓞 K)
 have hw_map : f w0 = wi := NumberField.RingOfIntegers.coe_injective (by
  have h1 : algebraMap (𝓞 K) K (f w0) = algebraMap K0 K (algebraMap (𝓞 K0) K0 w0) := by
   simp only [f, ← RingHom.comp_apply, ← IsScalarTower.algebraMap_eq]
  have h2 : algebraMap (𝓞 K0) K0 w0 = w0K := hw0K.coe_toInteger
  rw [h1, h2]; simp only [wi, map_pow]; rfl)
 have hwi : IsPrimitiveRoot wi m := hzi.pow (NeZero.pos (3 * n)) h3n
 have hxi : IsPrimitiveRoot xi (p ^ a) := hzi.pow (NeZero.pos (3 * n)) (by rw [h3n, mul_comm])
 obtain ⟨v0, hv0_eq, hv0_o, _, hv0_w⟩ := wval_eq_e_mul_of_unramified_sub K0 p m hpm v
 have : v0.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv0_o
 let I := AntiIdx n
 let j1 (rs : I) : ZMod m := (antiA rs : ZMod m) * ((p ^ a : ℕ) : ZMod m)⁻¹
 let j2 (rs : I) : ZMod m := (antiB rs : ZMod m) * ((p ^ a : ℕ) : ZMod m)⁻¹
 let C (rs : I) : ZMod (p ^ a) := (antiA rs : ZMod (p ^ a)) * (m : ZMod (p ^ a))⁻¹
 let D (rs : I) : ZMod (p ^ a) := (antiB rs : ZMod (p ^ a)) * (m : ZMod (p ^ a))⁻¹
 let F (rs : I) : 𝓞 K := F_root n z rs.1.1.val rs.1.2.val
 let T (rs : I) : ℝ := (wval v (F rs) : ℝ) / ↑e * log ↑p
 have hcrt : Function.Injective (fun rs : I => (j1 rs, j2 rs, C rs, D rs)) := fun r1 r2 h => by
  have hi := crt_coords_injective (a := a) hp hm0 hpm
  apply antiAB_zmod_injective n; rw [h3n]; refine Prod.ext (hi <| Prod.ext ?_ ?_) (hi <| Prod.ext ?_ ?_)
  · simpa only [val_natCast, mod_eq_of_lt (h3n ▸ antiA_lt _)] using congr_arg Prod.fst h
  · simpa only [val_natCast, mod_eq_of_lt (h3n ▸ antiA_lt _)] using congr_arg (fun t => t.2.2.1) h
  · simpa only [val_natCast, mod_eq_of_lt (h3n ▸ antiB_lt _)] using congr_arg (fun t => t.2.1) h
  · simpa only [val_natCast, mod_eq_of_lt (h3n ▸ antiB_lt _)] using congr_arg (fun t => t.2.2.2) h
 have hFcrt : ∀ rs : I, F rs = F_laurent (wi ^ (j1 rs).val * xi ^ (C rs).val) (wi ^ (-j1 rs).val * xi ^ (-C rs).val)
   (wi ^ (j2 rs).val * xi ^ (D rs).val) (wi ^ (-j2 rs).val * xi ^ (-D rs).val) := fun rs => by
  dsimp only [F]; rw [F_root_eq_anti]
  have hneg : ∀ (N k : ℕ), N ∣ 3 * n → k ≤ 3 * n → ((3 * n - k : ℕ) : ZMod N) = -(k : ZMod N) := fun N k hd hk =>
   eq_neg_of_add_eq_zero_left (by rw [← Nat.cast_add, Nat.sub_add_cancel hk]; exact (natCast_eq_zero_iff _ N).mpr hd)
  have hnm := fun k hk => hneg m k ⟨p ^ a, by rw [h3n, mul_comm]⟩ hk
  have hnp := fun k hk => hneg (p ^ a) k ⟨m, h3n⟩ hk
  rw [crt_root_factor hp h3n hm0 hpm hzi.pow_eq_one (antiA rs), crt_root_factor hp h3n hm0 hpm hzi.pow_eq_one (antiB rs),
   crt_root_factor hp h3n hm0 hpm hzi.pow_eq_one (3 * n - antiA rs), crt_root_factor hp h3n hm0 hpm hzi.pow_eq_one (3 * n - antiB rs),
   hnm _ (antiA_lt rs).le, hnp _ (antiA_lt rs).le, hnm _ (antiB_lt rs).le, hnp _ (antiB_lt rs).le]
  simp only [neg_mul]; rfl
 let ZM : Finset (ZMod m × ZMod m) := univ.filter (fun q => F_laurent (wi ^ q.1.val) (wi ^ (-q.1).val) (wi ^ q.2.val) (wi ^ (-q.2).val) ∈ P)
 have hZM : ZM.card ≤ 2 * m := card_zeroM_le v hp5 hpm hwi ZM (fun _ hq => (mf hq).2)
 have hmkx : Ideal.Quotient.mk P xi = 1 := by
  have : P.IsMaximal := v.isMaximal; let : Field (𝓞 K ⧸ P) := Ideal.Quotient.field P
  have : CharP (𝓞 K ⧸ P) p := charP_quotient_of_liesOver p v
  exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero (n := p ^ a) (by
   rw [sub_pow_char_odd (by omega) a, one_pow, ← map_pow, hxi.pow_eq_one, map_one, sub_self]))
 let SA := univ.filter (fun rs : I => C rs = 0 ∧ D rs = 0)
 let SB := univ.filter (fun rs : I => (j1 rs = 0 ∧ j2 rs = 0) ∧ ¬ (C rs = 0 ∧ D rs = 0))
 let SC := univ.filter (fun rs : I => ¬ (j1 rs = 0 ∧ j2 rs = 0) ∧ ¬ (C rs = 0 ∧ D rs = 0))
 have hpart : (∑ rs : I, T rs) = (∑ rs ∈ SA, T rs) + (∑ rs ∈ SB, T rs) + ∑ rs ∈ SC, T rs := by
  have hu : SA ∪ SB ∪ SC = univ := by ext rs; simp only [SA, SB, SC, mem_union, mem_filter, mem_univ, true_and, iff_true]; tauto
  rw [← hu, sum_union (disjoint_union_left.2 ⟨disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1, disjoint_filter.2 fun _ _ h1 h2 => h2.1 h1.1⟩),
   sum_union (disjoint_filter.2 fun _ _ h1 h2 => h2.2 h1)]
 have hoff : ∀ S : Finset I, (∑ rs ∈ S, T rs) = ∑ rs ∈ S.filter (fun rs => (j1 rs, j2 rs) ∈ ZM), T rs := fun S =>
  (sum_subset (filter_subset _ _) fun rs hrs hnot => by
   have hnv : F rs ∉ P := fun hmem => by
    have h0 := eq_zero_iff_mem.2 hmem; rw [hFcrt rs] at h0
    simp only [F_laurent, map_sub, map_mul, map_pow, map_ofNat, hmkx, one_pow, mul_one] at h0
    exact hnot (mem_filter.2 ⟨hrs, mem_filter.2 ⟨mem_univ _, eq_zero_iff_mem.1 (by simpa only [F_laurent, map_sub, map_mul, map_pow, map_ofNat] using h0)⟩⟩)
   dsimp only [T]; rw [(wval_eq_zero_iff v (fun h0 => hnv (by rw [h0]; exact P.zero_mem))).mpr hnv]; simp).symm
 let bF (rs : I) := bOfP p a ha1 (C rs) (D rs)
 let cA (b : ℕ) (rs : I) := (C rs).val / p ^ (a - b); let dA (b : ℕ) (rs : I) := (D rs).val / p ^ (a - b)
 let g (b : ℕ) : 𝓞 K := xi ^ (p ^ (a - b))
 have hg : ∀ b ∈ Icc 1 a, IsPrimitiveRoot (g b) (p ^ b) := fun b hb =>
  hxi.pow (pow_pos hp.pos a) (by rw [← pow_add, Nat.sub_add_cancel (mem_Icc.1 hb).2])
 have hsp_at : ∀ {b rs}, ¬ (C rs = 0 ∧ D rs = 0) → bF rs = b → 1 ≤ b ∧ b ≤ a ∧ cA b rs < p ^ b ∧ dA b rs < p ^ b ∧
   ¬ (p ∣ cA b rs ∧ p ∣ dA b rs) ∧ (C rs).val = p ^ (a - b) * cA b rs ∧ (D rs).val = p ^ (a - b) * dA b rs := by
  intro b rs hCD hbr; have hsp := bOfP_spec ha1 hCD; dsimp only at hsp; change bOfP p a ha1 (C rs) (D rs) = b at hbr; rwa [hbr] at hsp
 have hFlev : ∀ b ∈ Icc 1 a, ∀ rs, ¬ (C rs = 0 ∧ D rs = 0) → bF rs = b →
   F rs = F_laurent (wi ^ (j1 rs).val * g b ^ cA b rs) (wi ^ (-j1 rs).val * g b ^ ((p ^ b - cA b rs) % p ^ b))
     (wi ^ (j2 rs).val * g b ^ dA b rs) (wi ^ (-j2 rs).val * g b ^ ((p ^ b - dA b rs) % p ^ b)) := fun b hb rs hCD hbr => by
  have hsp := hsp_at hCD hbr
  rw [hFcrt rs, pow_neg_level (mem_Icc.1 hb).2 (C rs) hsp.2.2.2.2.2.1, pow_neg_level (mem_Icc.1 hb).2 (D rs) hsp.2.2.2.2.2.2]
  conv_lhs => rw [hsp.2.2.2.2.2.1, hsp.2.2.2.2.2.2, pow_mul, pow_mul]
 have hMpos : 0 < M := div_pos (mul_pos (by norm_num) log_nine_pos) hε
 have hbound_A : (∑ rs ∈ SA, T rs) ≤ (ε / 4) * ↑n ^ 2 + (6 * M + 18 * M * log 9) * ↑n := by
  rw [hoff SA]; set A1 := SA.filter (fun rs => (j1 rs, j2 rs) ∈ ZM)
  have hnm : ∀ u : ZMod m, (-u).val = (m - u.val % m) % m := fun u => by rw [mod_eq_of_lt (ZMod.val_lt u), zmod_neg_val hm0]
  have hord : 0 < orderOf (p : ZMod m) := by
   have hc := hp.coprime_iff_not_dvd.mpr hpm; rw [← ZMod.coe_unitOfCoprime p hc, ← Units.coeHom_apply]
   rw [orderOf_injective (Units.coeHom (ZMod m)) Units.coeHom_injective]; exact orderOf_pos _
  let F0 (rs : I) : 𝓞 K0 := F_laurent (w0 ^ (j1 rs).val) (w0 ^ ((m - (j1 rs).val % m) % m)) (w0 ^ (j2 rs).val) (w0 ^ ((m - (j2 rs).val % m) % m))
  have hSA : ∀ rs ∈ A1, ¬ (m ∣ (j1 rs).val ∧ m ∣ (j2 rs).val) ∧ F rs = f (F0 rs) ∧
    T rs = (wval v0 (F0 rs) : ℝ) * log ↑p ∧ T rs ≤ ↑m * log 9 := fun rs hrs => by
   have hCD0 := (mf (mf hrs).1).2
   have hFeq : F rs = f (F0 rs) := by
    rw [hFcrt rs, hCD0.1, hCD0.2, neg_zero]
    simp only [F0, ZMod.val_zero, pow_zero, mul_one, F_laurent, map_sub, map_mul, map_pow, map_ofNat, hw_map, hnm]
   have hj12 : ¬ (m ∣ (j1 rs).val ∧ m ∣ (j2 rs).val) := fun ⟨hd1, _⟩ => by
    have hj0 : j1 rs = 0 := ZMod.val_injective m (by simpa using Nat.eq_zero_of_dvd_of_lt hd1 (ZMod.val_lt _))
    have h0e : (antiA rs : ZMod (p ^ a * m)) = 0 := crt_coords_injective (a := a) hp hm0 hpm <| by
     refine Prod.ext ?_ ?_ <;> (dsimp only; rw [val_natCast, mod_eq_of_lt (h3n ▸ antiA_lt rs), ZMod.val_zero, Nat.cast_zero, zero_mul])
     · exact hj0
     · exact hCD0.1
    have hA0 := Nat.mod_eq_zero_of_dvd (h3n ▸ (natCast_eq_zero_iff _ _).mp h0e)
    rw [mod_eq_of_lt (antiA_lt rs)] at hA0; exact (antiA_pos rs).ne' hA0
   have hTeq : T rs = (wval v0 (F0 rs) : ℝ) * log ↑p := by
    dsimp only [T]; rw [hFeq, hv0_w _ (F_laurent_roots_norm_bound m hw0K (j1 rs).val (j2 rs).val hj12).1]
    change ((e * wval v0 (F0 rs) : ℕ) : ℝ) / ↑e * log ↑p = _; push_cast; field_simp [heR.ne']
   refine ⟨hj12, hFeq, hTeq, ?_⟩; rw [hTeq]
   exact (unramified_wval_mul_log_le p m hpm v0 hw0K (j1 rs).val (j2 rs).val hj12).trans
    (mul_le_mul_of_nonneg_right ((div_le_self (by positivity) (by exact_mod_cast hord)).trans (by exact_mod_cast Nat.totient_le m)) log_nine_pos.le)
  have hcA1 : A1.card ≤ 2 * m := (card_le_of_injOn (f := fun rs : I => (j1 rs, j2 rs)) (t := ZM)
   (fun r1 h1 r2 h2 heq => by
    obtain ⟨e1, e2⟩ := Prod.mk.inj heq; have c1 := (mf (mf h1).1).2; have c2 := (mf (mf h2).1).2
    exact hcrt (Prod.ext e1 (Prod.ext e2 (Prod.ext (c1.1.trans c2.1.symm) (c1.2.trans c2.2.symm)))))
   (fun _ h => (mf h).2)).trans hZM
  by_cases hbig : M ≤ ((p ^ a : ℕ) : ℝ) ^ 2
  · have hpa_pos : (0 : ℝ) < ((p ^ a : ℕ) : ℝ) := by exact_mod_cast pow_pos hp.pos a
    have h3nR : ((p ^ a : ℕ) : ℝ) * ↑m = 3 * ↑n := by exact_mod_cast h3n.symm
    have h1 := sum_le_mul (f := T) (by positivity : (0 : ℝ) ≤ ↑m * log 9) (by exact_mod_cast hcA1 : (A1.card : ℝ) ≤ 2 * ↑m) (fun rs hrs => (hSA rs hrs).2.2.2)
    have h3 : 72 * log 9 ≤ ε * ((p ^ a : ℕ) : ℝ) ^ 2 := by dsimp only [M] at hbig; rw [div_le_iff₀ hε] at hbig; linarith
    have h4 : 2 * log 9 * (m : ℝ) ^ 2 * ((p ^ a : ℕ) : ℝ) ^ 2 ≤ (ε / 4) * ↑n ^ 2 * ((p ^ a : ℕ) : ℝ) ^ 2 := by
     have hsq : ((p ^ a : ℕ) : ℝ) ^ 2 * ↑m ^ 2 = 9 * ↑n ^ 2 := by have := congr_arg (· ^ 2) h3nR; linarith
     calc _ = (72 * log 9) / 4 * ↑n ^ 2 := by linear_combination 2 * log 9 * hsq
      _ ≤ (ε * ((p ^ a : ℕ) : ℝ) ^ 2) / 4 * ↑n ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
      _ = _ := by ring
    have : (0 : ℝ) ≤ (6 * M + 18 * M * log 9) * ↑n := by have := log_nine_pos; positivity
    linarith [le_of_mul_le_mul_right h4 (pow_pos hpa_pos 2)]
  · push Not at hbig
    have hpM : (p : ℝ) ≤ M := by
     have : (1 : ℝ) ≤ ↑p := by exact_mod_cast hp.one_lt.le
     have : (p : ℝ) ≤ ((p ^ a : ℕ) : ℝ) := by exact_mod_cast hppa
     nlinarith
    have hlM : log ↑p ≤ M := (Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos)).trans (by linarith)
    let Alo := A1.filter (fun rs => wval v0 (F0 rs) < 2); let A2 := A1.filter (fun rs => 2 ≤ wval v0 (F0 rs))
    have hsp : (∑ rs ∈ A1, T rs) = (∑ rs ∈ Alo, T rs) + ∑ rs ∈ A2, T rs := by
     have hn' : A1.filter (fun rs => ¬ wval v0 (F0 rs) < 2) = A2 := by ext rs; simp only [A2, mem_filter, not_lt]
     rw [← hn', sum_filter_add_sum_filter_not]
    have hlo : (∑ rs ∈ Alo, T rs) ≤ 6 * M * ↑n := by
     have hcl : (Alo.card : ℝ) ≤ 6 * ↑n := by exact_mod_cast ((card_filter_le _ _).trans hcA1).trans (by omega : 2 * m ≤ 6 * n)
     have h1 := sum_le_mul (f := T) hlp.le hcl fun rs hrs => by
      rw [(hSA rs (mf hrs).1).2.2.1]; have := (mf hrs).2
      have : (wval v0 (F0 rs) : ℝ) ≤ 1 := by exact_mod_cast (by omega : wval v0 (F0 rs) ≤ 1)
      nlinarith
     linarith [mul_le_mul_of_nonneg_left hlM (by positivity : (0 : ℝ) ≤ 6 * ↑n)]
    have hcA2 : A2.card ≤ 6 * p := by
     obtain ⟨ι, hι⟩ := exists_ringHom_to_algClosure p v0; let q0 := ι.comp (Ideal.Quotient.mk v0.asIdeal)
     let f0 (u : ZMod m) := q0 (w0 ^ u.val)
     let uO (rs : I) := (2 * f0 (j1 rs) - f0 (j1 rs) * f0 (j2 rs) - 1) / (f0 (j1 rs) * f0 (j2 rs) + f0 (j1 rs) - 2)
     have hw0i : ∀ u : ZMod m, w0 ^ u.val * w0 ^ ((m - u.val % m) % m) = 1 := fun u => by
      rw [← hnm u]; exact pow_val_mul_neg hw0K.toInteger_isPrimitiveRoot.pow_eq_one u
     have hi0 := root_pow_inj_mod_prime p m hpm v0 hw0K.toInteger_isPrimitiveRoot
     have hup : ∀ rs ∈ A2, aeval (uO rs) (R0_poly (ZMod p)) ≠ 0 ∧ X_eval (uO rs) = f0 (j1 rs) ∧ Y_eval (uO rs) = f0 (j2 rs) ∧ aeval (uO rs) (Qp_mod p) = 0 := fun rs hrs => by
      have hA1 := (mf hrs).1; have ⟨hj12, hFeq, _, _⟩ := hSA rs hA1
      have hne : ∀ u : ZMod m, f0 u ≠ 0 := fun u h0 => zero_ne_one (by
       have h1 := congr_arg q0 (hw0i u); rw [map_mul, map_one] at h1; change f0 u * _ = 1 at h1; rwa [h0, zero_mul] at h1)
      have hinv : ∀ u : ZMod m, q0 (w0 ^ ((m - u.val % m) % m)) = (f0 u)⁻¹ := fun u => eq_inv_of_mul_eq_one_right (by rw [← map_mul, hw0i u, map_one])
      have hn11 : ¬ (f0 (j1 rs) = 1 ∧ f0 (j2 rs) = 1) := fun ⟨hx1, hy1⟩ => by
       have h1 : j1 rs = 0 := hi0 (hι (by simpa [f0, q0] using hx1)); have h2 : j2 rs = 0 := hi0 (hι (by simpa [f0, q0] using hy1))
       exact hj12 ⟨by simp [h1], by simp [h2]⟩
      have hF0v : F0 rs ∈ v0.asIdeal := by
       have hCD0 := (mf (mf hA1).1).2; rw [hv0_eq, mem_comap, ← hFeq, hFcrt rs, hCD0.1, hCD0.2, neg_zero]; simpa using (mf (mf hA1).2).2
      have hFxy : F_laurent (f0 (j1 rs)) (f0 (j1 rs))⁻¹ (f0 (j2 rs)) (f0 (j2 rs))⁻¹ = 0 := by
       have hq0 : q0 (F0 rs) = 0 := by change ι (Ideal.Quotient.mk v0.asIdeal (F0 rs)) = 0; rw [eq_zero_iff_mem.2 hF0v, map_zero]
       simpa only [F0, F_laurent, map_sub, map_mul, map_ofNat, hinv] using hq0
      obtain ⟨_, hR0f, hXu, hYu⟩ := hP2.2.2.2.1 p hp hp5 (AlgebraicClosure (ZMod p)) (f0 (j1 rs)) (f0 (j2 rs)) (hne _) (hne _) hn11 hFxy
      have hR0a : aeval (uO rs) (R0_poly (ZMod p)) ≠ 0 := by
       rw [show aeval (uO rs) (R0_poly (ZMod p)) = uO rs * (uO rs - 1) * (uO rs + 1) * (uO rs - 2) * (2 * uO rs - 1) by simp [R0_poly, map_ofNat]]
       exact hR0f
      exact ⟨hR0a, hXu, hYu, aeval_Qp_mod_eq_zero_of_wval_ge_two p m hp5 hpm v0 ι hw0K (j1 rs).val (j2 rs).val (uO rs) hR0a hXu hYu (mf hrs).2⟩
     have hiu : Set.InjOn uO ↑A2 := fun r1 h1 r2 h2 heq => by
      have p1 := hup r1 h1; have p2 := hup r2 h2
      have hx : f0 (j1 r1) = f0 (j1 r2) := by rw [← p1.2.1, ← p2.2.1, heq]
      have hy : f0 (j2 r1) = f0 (j2 r2) := by rw [← p1.2.2.1, ← p2.2.2.1, heq]
      have c1 := (mf (mf (mf h1).1).1).2; have c2 := (mf (mf (mf h2).1).1).2
      exact hcrt (Prod.ext (hi0 (hι hx)) (Prod.ext (hi0 (hι hy)) (Prod.ext (c1.1.trans c2.1.symm) (c1.2.trans c2.2.symm))))
     exact (card_image_of_injOn hiu).symm.le.trans (hP2.1 p hp5 (A2.image uO) fun u hu => by obtain ⟨rs, hrs, rfl⟩ := mem_image.1 hu; exact ⟨(hup rs hrs).1, (hup rs hrs).2.2.2⟩)
    have hhi : (∑ rs ∈ A2, T rs) ≤ 18 * M * log 9 * ↑n := by
     have hcR : (A2.card : ℝ) ≤ 6 * M := by
      have : (A2.card : ℝ) ≤ 6 * ↑p := by exact_mod_cast hcA2
      linarith
     have h1 := sum_le_mul (f := T) (by have := log_nine_pos; positivity : (0 : ℝ) ≤ 3 * ↑n * log 9) hcR fun rs hrs => by
      have := (hSA rs (mf hrs).1).2.2.2
      have : (m : ℝ) ≤ 3 * ↑n := by exact_mod_cast hm3n
      nlinarith [log_nine_pos]
     linarith
    have : (0 : ℝ) ≤ (ε / 4) * ↑n ^ 2 := by positivity
    rw [hsp]; linarith
 have hbound_B : (∑ rs ∈ SB, T rs) ≤ 12 * ↑n * log (3 * ↑n) + 6 * ↑n * log 9 + 45 * ↑n := by
  rw [← sum_fiberwise_of_maps_to (g := bF) (t := Icc 1 a) fun rs hrs => by have hsp := bOfP_spec ha1 (mf hrs).2.2; exact mem_Icc.2 ⟨hsp.1, hsp.2.1⟩]
  let Fb (b : ℕ) := SB.filter (bF · = b)
  let isS (b : ℕ) (rs : I) := p ∣ (cA b rs) ^ 2 + (cA b rs) * (dA b rs) + (dA b rs) ^ 2
  let Bg (b : ℕ) := (Fb b).filter (¬ isS b ·); let Bs (b : ℕ) := (Fb b).filter (isS b ·)
  change (∑ b ∈ Icc 1 a, ∑ rs ∈ Fb b, T rs) ≤ _
  rw [sum_congr rfl (fun b _ => (sum_filter_add_sum_filter_not (Fb b) (isS b) T).symm.trans (add_comm _ _)), sum_add_distrib]
  let mCD (b : ℕ) (rs : I) : Fin (p ^ b) × Fin (p ^ b) :=
   (⟨cA b rs % p ^ b, Nat.mod_lt _ (pow_pos hp.pos b)⟩, ⟨dA b rs % p ^ b, Nat.mod_lt _ (pow_pos hp.pos b)⟩)
  have hfinj : ∀ b ∈ Icc 1 a, Set.InjOn (mCD b) ↑(Fb b) := fun b _ r1 h1 r2 h2 heq => by
   rcases mf h1 with ⟨s1, e1⟩; rcases mf h2 with ⟨s2, e2⟩
   obtain ⟨hC, hD⟩ := level_CD_eq ha1 (mf s1).2.2 (mf s2).2.2 e1 e2 (congr_arg (fun t => t.1.val) heq) (congr_arg (fun t => t.2.val) heq)
   have i1 := (mf s1).2.1; have i2 := (mf s2).2.1
   exact hcrt (Prod.ext (i1.1.trans i2.1.symm) (Prod.ext (i1.2.trans i2.2.symm) (Prod.ext hC hD)))
  have hFSB : ∀ b ∈ Icc 1 a, ∀ rs ∈ Fb b, F rs = Fp (g b) (p ^ b) (cA b rs) (dA b rs) := fun b hb rs hrs => by
   rcases mf hrs with ⟨hS, e1⟩; have hi0 := (mf hS).2.1
   simpa only [Fp, hi0.1, hi0.2, neg_zero, ZMod.val_zero, pow_zero, one_mul] using hFlev b hb rs (mf hS).2.2 e1
  have hR2a : (∑ b ∈ Icc 1 a, ∑ rs ∈ Bg b, T rs) ≤ 12 * ↑n * log (3 * ↑n) := by
   have h1 := sum_fibers_le (f := T) (S := Bg) (k := 2) (M := 1) hp5 (fun b hb => by
     rw [one_mul]; exact (card_filter_le _ _).trans ((card_le_of_injOn (hfinj b hb) fun _ _ => mem_univ _).trans_eq (by simp [sq])))
    (fun b hb rs hrs => by
     rcases mf hrs with ⟨hf, hng⟩; have hsp := hsp_at (mf (mf hf).1).2.2 (mf hf).2
     dsimp only [T]; rw [hFSB b hb rs hf]
     exact term_le_wval v (mem_Icc.1 hb).1 (hg b hb) (wval_prime_pow_good v hp5 (mem_Icc.1 hb).1 (hg b hb) hsp.2.2.1 hsp.2.2.2.1 hng).le)
   have hmul := mul_le_mul (by exact_mod_cast hpa : (p : ℝ) ^ a ≤ 3 * ↑n) hlp3n hlp.le (by positivity)
   norm_num at h1; linarith [mul_nonneg (show (0 : ℝ) ≤ (p : ℝ) ^ a by positivity) hlp.le]
  have hR2b : (∑ b ∈ Icc 1 a, ∑ rs ∈ Bs b, T rs) ≤ 6 * ↑n * log 9 + 45 * ↑n := by
   have hcs : ∀ b ∈ Icc 1 a, (Bs b).card ≤ 2 * p ^ (b - 1) * p ^ b := fun b hb =>
    (card_le_of_injOn ((hfinj b hb).mono (filter_subset _ _)) fun rs hrs => by
     rcases mf hrs with ⟨hf, hsc⟩; have hsp := hsp_at (mf (mf hf).1).2.2 (mf hf).2
     refine mem_filter.2 ⟨mem_univ _, ?_⟩; dsimp only [mCD]; rw [mod_eq_of_lt hsp.2.2.1, mod_eq_of_lt hsp.2.2.2.1]; exact hsc).trans
     (card_quad_pairs_le (mem_Icc.1 hb).1)
   have hIcc : Icc 1 a = insert 1 (Icc 2 a) := by ext x; simp; omega
   rw [hIcc, sum_insert (by simp)]
   have hb1_le : (∑ rs ∈ Bs 1, T rs) ≤ 6 * ↑n * log 9 := by
    have h1m : 1 ∈ Icc 1 a := mem_Icc.2 ⟨le_rfl, ha1⟩
    have hg1 : IsPrimitiveRoot (g 1 : K) p := (by simpa using hg 1 h1m : IsPrimitiveRoot (g 1) p).map_of_injective NumberField.RingOfIntegers.coe_injective
    have hc1 : (Bs 1).card ≤ 6 * n := by have h1 := hcs 1 h1m; simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at h1; have := hppa.trans hpa; omega
    exact sum_le_mul log_nine_pos.le (by exact_mod_cast hc1) fun rs hrs => by
     have hf := (mf hrs).1; have hsp := hsp_at (mf (mf hf).1).2.2 (mf hf).2; rw [pow_one] at hsp
     have hF1 := hFSB 1 h1m rs hf; simp only [Fp, pow_one] at hF1
     have hbd := prime_order_wval_mul_log_le p v hg1 (cA 1 rs) (dA 1 rs) hsp.2.2.2.2.1
     dsimp only [T] at hbd ⊢; rw [mod_eq_of_lt hsp.2.2.1, mod_eq_of_lt hsp.2.2.2.1] at hbd; rwa [hF1]
   have hb2_le : (∑ b ∈ Icc 2 a, ∑ rs ∈ Bs b, T rs) ≤ 45 * ↑n := by
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by
     have : (1 : ℝ) < ↑p := by exact_mod_cast hp.one_lt
     linarith
    have hlev2 : ∀ b ∈ Icc 2 a, (∑ rs ∈ Bs b, T rs) ≤ 12 * (p : ℝ) ^ b := fun b hb => by
     have hb2 := (mem_Icc.1 hb).1; have hbm : b ∈ Icc 1 a := mem_Icc.2 ⟨by omega, (mem_Icc.1 hb).2⟩
     have hll : log ↑p / ((p : ℝ) - 1) ≤ 1 := (div_le_one hp1).mpr (Real.log_le_sub_one_of_pos (by exact_mod_cast hp.pos))
     have hne : (p : ℝ) ^ (b - 1) ≠ 0 := by positivity
     calc _ ≤ (2 * (p : ℝ) ^ (b - 1) * (p : ℝ) ^ b) * ((6 / ((p : ℝ) ^ (b - 1) * (↑p - 1))) * log ↑p) :=
       sum_le_mul (by positivity) (by exact_mod_cast hcs b hbm) (fun rs hrs => by
        rcases mf hrs with ⟨hf, hsc⟩; have hsp := hsp_at (mf (mf hf).1).2.2 (mf hf).2
        dsimp only [T]; rw [hFSB b hbm rs hf]
        exact term_le_wval v (by omega) (hg b hbm) (wval_prime_pow_spec v hp5 hb2 (hg b hbm) hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1 hsc).le)
      _ = 12 * (log ↑p / ((p : ℝ) - 1)) * (p : ℝ) ^ b := by field_simp [hne, hp1.ne']; ring
      _ ≤ 12 * (p : ℝ) ^ b := by nlinarith [show (0 : ℝ) ≤ (p : ℝ) ^ b by positivity]
    have hsub := sum_le_sum_of_subset_of_nonneg (s := Icc 2 a) (t := Icc 1 a) (f := fun b => 12 * (p : ℝ) ^ b)
     (fun x hx => mem_Icc.2 ⟨by have := (mem_Icc.1 hx).1; omega, (mem_Icc.1 hx).2⟩) (fun _ _ _ => by positivity)
    have h1 := (sum_le_sum hlev2).trans (hsub.trans (sum_Icc_mul_pow hp5 (by norm_num : (0 : ℝ) ≤ 12) (fun _ _ => le_rfl)))
    have hpaR : (p : ℝ) ^ a ≤ 3 * ↑n := by exact_mod_cast hpa
    linarith
   linarith
  linarith
 have hbound_C : (∑ rs ∈ SC, T rs) ≤ 24 * ↑n * log (3 * ↑n) := by
  rw [hoff SC]; set C1 := SC.filter (fun rs => (j1 rs, j2 rs) ∈ ZM)
  rw [← sum_fiberwise_of_maps_to (g := bF) (t := Icc 1 a) fun rs hrs => by have hsp := bOfP_spec ha1 (mf (mf hrs).1).2.2; exact mem_Icc.2 ⟨hsp.1, hsp.2.1⟩]
  have h1 := sum_fibers_le (f := T) (S := fun b => C1.filter (bF · = b)) (k := 2) (M := 2 * m) hp5
   (fun b hb => by
    let kO (rs : I) : (ZMod m × ZMod m) × (Fin (p ^ b) × Fin (p ^ b)) :=
     ((j1 rs, j2 rs), (⟨cA b rs % p ^ b, Nat.mod_lt _ (pow_pos hp.pos b)⟩, ⟨dA b rs % p ^ b, Nat.mod_lt _ (pow_pos hp.pos b)⟩))
    have hi : Set.InjOn kO ↑(C1.filter (bF · = b)) := fun r1 h1 r2 h2 heq => by
     dsimp only [kO] at heq
     obtain ⟨hC, hD⟩ := level_CD_eq ha1 (mf (mf (mf h1).1).1).2.2 (mf (mf (mf h2).1).1).2.2 (mf h1).2 (mf h2).2
      (congr_arg (fun t => t.2.1.val) heq) (congr_arg (fun t => t.2.2.val) heq)
     obtain ⟨e1, e2⟩ := Prod.mk.inj (congr_arg Prod.fst heq)
     exact hcrt (Prod.ext e1 (Prod.ext e2 (Prod.ext hC hD)))
    exact (card_le_of_injOn hi (t := ZM ×ˢ univ) fun rs hrs => mem_product.2 ⟨(mf (mf hrs).1).2, mem_univ _⟩).trans
     (by simp only [card_product, card_univ, Fintype.card_prod, Fintype.card_fin, sq]; exact Nat.mul_le_mul_right _ hZM))
   (fun b hb rs hrs => by
    rcases mf hrs with ⟨hC1, e1⟩; rcases mf hC1 with ⟨hSC, hZ⟩
    have hsp := hsp_at (mf hSC).2.2 e1
    have hmap : ∀ u : ZMod m, f (w0 ^ u.val) = wi ^ u.val := fun u => by simp [hw_map]
    have hn11 : ¬ (w0 ^ (j1 rs).val - 1 ∈ P.comap f ∧ w0 ^ (j2 rs).val - 1 ∈ P.comap f) := fun ⟨h1, h2⟩ => by
     have hinj := root_pow_inj_mod_prime p m hpm v hwi
     have h0 : ∀ {u : ZMod m}, w0 ^ u.val - 1 ∈ P.comap f → u = 0 := fun hu => hinj (by
      rw [mem_comap, map_sub, map_one, hmap] at hu; have hq := eq_zero_iff_mem.2 hu
      rw [map_sub, map_one, sub_eq_zero] at hq; simpa using hq)
     exact (mf hSC).2.1 ⟨h0 h1, h0 h2⟩
    have hF0m : F_laurent (f (w0 ^ (j1 rs).val)) (f (w0 ^ (-j1 rs).val)) (f (w0 ^ (j2 rs).val)) (f (w0 ^ (-j2 rs).val)) ∈ P := by
     rw [hmap, hmap, hmap, hmap]; exact (mf hZ).2
    have hw := wval_mixed_le K0 hp5 hpm hP2 v (pow_val_mul_neg hw0K.toInteger_isPrimitiveRoot.pow_eq_one (j1 rs))
     (pow_val_mul_neg hw0K.toInteger_isPrimitiveRoot.pow_eq_one (j2 rs)) hn11 hF0m (mem_Icc.1 hb).1 (hg b hb) hsp.2.2.1 hsp.2.2.2.1 hsp.2.2.2.2.1
    dsimp only at hw; rw [hmap, hmap, hmap, hmap] at hw
    dsimp only [T]; rw [hFlev b hb rs (mf hSC).2.2 e1]; exact term_le_wval v (mem_Icc.1 hb).1 (hg b hb) hw)
  have h3nR : (p : ℝ) ^ a * ↑m = 3 * ↑n := by exact_mod_cast h3n.symm
  have hmul : 3 * (n : ℝ) * log ↑p ≤ 3 * ↑n * log (3 * ↑n) := mul_le_mul_of_nonneg_left hlp3n (by positivity)
  have hnn : (0 : ℝ) ≤ 3 * ↑n * log ↑p := by positivity
  push_cast at h1
  have heq : 25 / 16 * 2 * (2 * (m : ℝ)) * (p : ℝ) ^ a * log ↑p = 25 / 4 * (((p : ℝ) ^ a * ↑m) * log ↑p) := by ring
  rw [heq, h3nR] at h1; linarith
 have hp_eq : (padicValNat p B : ℝ) * log ↑p = ∑ rs : I, T rs := by
  have h1 : (padicValNat p B : ℝ) = ∑ rs : I, (wval v (F rs) : ℝ) / ↑e := by
   rw [← sum_div, eq_div_iff heR.ne', mul_comm]; exact_mod_cast hsumB
  rw [h1, sum_mul]
 have hlog := real_log_le_mul_add (by positivity : (0 : ℝ) < 3 * ↑n) (by positivity : (0 : ℝ) < ε / 432)
 have hlm := mul_le_mul_of_nonneg_left hlog (by positivity : (0 : ℝ) ≤ 36 * ↑n)
 have hcomb : (padicValNat p B : ℝ) * log ↑p ≤ (ε / 2) * ↑n ^ 2 + K1 * ↑n := by rw [hp_eq, hpart]; dsimp only [K1, M]; linarith
 have hng : 2 * K1 / ε ≤ ↑n := (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hn)
 rw [div_le_iff₀ hε] at hng; nlinarith [show (0 : ℝ) ≤ ↑n by positivity]
end OMA_A351888.Part3B
end Mod_Part3B

section Mod_Part3C

/-!
Module 3C for OEIS A351888: Unramified odd primes p >= 5 (not dividing 3 * n).
Zero double-quote characters anywhere in this file.
-/

open scoped BigOperators NumberField
open Polynomial IsDedekindDomain OMA_A351888.Part3

namespace OMA_A351888.Part3C

/-! ### Elementary real and characteristic-p algebraic helpers -/

private lemma six_mul_n_mul_log_le {ε C : ℝ} (hε : 0 < ε) (hC : 0 < C)
    {n p : ℕ} (hp : 0 < p) (hp_le : (p : ℝ) ≤ C * (n : ℝ))
    (hn : 48 * |Real.log (ε / (48 * C))| / ε ≤ (n : ℝ)) :
    6 * (n : ℝ) * Real.log (p : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 := by
  set δ : ℝ := ε / (48 * C)
  have hδ : 0 < δ := by positivity
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp
  have hn_nonneg : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hlog : Real.log (p : ℝ) ≤ δ * (p : ℝ) + |Real.log δ| :=
    real_log_le_mul_add hp_pos hδ
  have hδp : δ * (p : ℝ) ≤ (ε / 48) * (n : ℝ) := by
    calc δ * (p : ℝ) ≤ δ * (C * (n : ℝ)) := mul_le_mul_of_nonneg_left hp_le hδ.le
      _ = (ε / 48) * (n : ℝ) := by
        simp only [δ]
        field_simp [hC.ne']
  have habs : 6 * |Real.log δ| ≤ (ε / 8) * (n : ℝ) := by
    have hmul : 48 * |Real.log δ| ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp hn
    linarith
  have h1 : Real.log (p : ℝ) ≤ (ε / 48) * (n : ℝ) + |Real.log δ| := by linarith
  have h2 : 6 * (n : ℝ) * Real.log (p : ℝ) ≤
      6 * (n : ℝ) * ((ε / 48) * (n : ℝ) + |Real.log δ|) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h3 : 6 * |Real.log δ| * (n : ℝ) ≤ ((ε / 8) * (n : ℝ)) * (n : ℝ) :=
    mul_le_mul_of_nonneg_right habs hn_nonneg
  nlinarith

private lemma aeval_R0_poly {p : ℕ} {k : Type*} [Field k] [Algebra (ZMod p) k] (u : k) :
    Polynomial.aeval u (R0_poly (ZMod p)) = u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) := by
  simp only [R0_poly, map_mul, map_sub, map_add, map_one, map_ofNat, Polynomial.aeval_X]

private lemma charP_pow_natCast {p : ℕ} [hp : Fact p.Prime]
    {k : Type*} [Field k] [CharP k p] (m : ℕ) :
    (m : k) ^ p = (m : k) := by
  induction m with
  | zero => simp [zero_pow hp.out.ne_zero]
  | succ r ih => rw [Nat.cast_succ, add_pow_char, one_pow, ih]

private lemma charP_pow_sub {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] (a b : k) :
    (a - b) ^ p = a ^ p - b ^ p := by
  rw [sub_eq_add_neg, add_pow_char, (hp.out.odd_of_ne_two hp2).neg_pow, ← sub_eq_add_neg]

private lemma frob_F_laurent_eq_zero {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] {x y : k}
    (hF : F_laurent x x⁻¹ y y⁻¹ = 0) :
    F_laurent (x ^ p) (x ^ p)⁻¹ (y ^ p) (y ^ p)⁻¹ = 0 := by
  have h6 : (6 : k) ^ p = 6 := by
    simpa using charP_pow_natCast (p := p) (k := k) 6
  have hpow : (F_laurent x x⁻¹ y y⁻¹) ^ p = 0 := by
    rw [hF, zero_pow hp.out.ne_zero]
  unfold F_laurent at hpow ⊢
  simp only [charP_pow_sub hp2, h6, mul_pow, inv_pow] at hpow
  simpa [inv_pow] using hpow

private lemma F_laurent_inv_symm {k : Type*} [Field k] (x y : k) :
    F_laurent x⁻¹ (x⁻¹)⁻¹ y⁻¹ (y⁻¹)⁻¹ = F_laurent x x⁻¹ y y⁻¹ := by
  unfold F_laurent
  rw [inv_inv, inv_inv]
  ring

private lemma frob_uOf_eq {p : ℕ} [hp : Fact p.Prime] (hp2 : p ≠ 2)
    {k : Type*} [Field k] [CharP k p] (x y : k) :
    ((2 * x - x * y - 1) / (x * y + x - 2)) ^ p =
      (2 * x ^ p - x ^ p * y ^ p - 1) / (x ^ p * y ^ p + x ^ p - 2) := by
  have h2 : (2 : k) ^ p = 2 := by
    simpa using charP_pow_natCast (p := p) (k := k) 2
  simp only [div_pow, charP_pow_sub hp2, add_pow_char, mul_pow, h2, one_pow]

private lemma u_frob_inv_relation {k : Type*} [Field k] {x y u up : k}
    (hR0 : u * (u - 1) * (u + 1) * (u - 2) * (2 * u - 1) ≠ 0)
    (hX : X_eval u = x) (hY : Y_eval u = y)
    (hden : x⁻¹ * y⁻¹ + x⁻¹ - 2 ≠ 0)
    (hup : up = (2 * x⁻¹ - x⁻¹ * y⁻¹ - 1) / (x⁻¹ * y⁻¹ + x⁻¹ - 2)) :
    (2 * u - 1) * up = u - 2 := by
  have h4 : u * (u - 1) * (u + 1) * (u - 2) ≠ 0 := left_ne_zero_of_mul hR0
  have h2u1 : 2 * u - 1 ≠ 0 := right_ne_zero_of_mul hR0
  have h3 : u * (u - 1) * (u + 1) ≠ 0 := left_ne_zero_of_mul h4
  have hu2 : u - 2 ≠ 0 := right_ne_zero_of_mul h4
  have h2 : u * (u - 1) ≠ 0 := left_ne_zero_of_mul h3
  have hu_m1 : u + 1 ≠ 0 := right_ne_zero_of_mul h3
  have hu0 : u ≠ 0 := left_ne_zero_of_mul h2
  have hu1 : u - 1 ≠ 0 := right_ne_zero_of_mul h2
  apply mul_right_cancel₀ hden
  rw [mul_assoc, hup, div_mul_cancel₀ _ hden]
  rw [← hX, ← hY]
  unfold X_eval Y_eval
  field_simp [hu0, hu1, hu_m1, hu2, h2u1]
  ring

private lemma int_eq_or_neg_of_dvd_pow_sub {N m f F_max M_max D₁ : ℕ} {c : ℤ}
    (hf : 0 < f) (hf_le : f ≤ F_max) (hm : m ≤ M_max) (hc : |c| ≤ (D₁ : ℤ))
    (hM1 : 1 ≤ M_max) (hD1 : 1 ≤ D₁) (hN : M_max ^ F_max + D₁ ^ F_max < N)
    (hdvd : (N : ℤ) ∣ (m : ℤ) ^ f - c ^ f) :
    c = (m : ℤ) ∨ c = -(m : ℤ) := by
  have h1 : |(m : ℤ) ^ f| ≤ (M_max : ℤ) ^ F_max := by
    rw [abs_of_nonneg (pow_nonneg (Nat.cast_nonneg m) f)]
    calc (m : ℤ) ^ f ≤ (M_max : ℤ) ^ f :=
          pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm) f
      _ ≤ (M_max : ℤ) ^ F_max :=
          pow_le_pow_right₀ (by exact_mod_cast hM1) hf_le
  have h2 : |c ^ f| ≤ (D₁ : ℤ) ^ F_max := by
    rw [abs_pow]
    calc |c| ^ f ≤ (D₁ : ℤ) ^ f := pow_le_pow_left₀ (abs_nonneg c) hc f
      _ ≤ (D₁ : ℤ) ^ F_max := pow_le_pow_right₀ (by exact_mod_cast hD1) hf_le
  have habs_lt : |(m : ℤ) ^ f - c ^ f| < (N : ℤ) := by
    calc |(m : ℤ) ^ f - c ^ f|
        ≤ |(m : ℤ) ^ f| + |c ^ f| := abs_sub _ _
      _ ≤ (M_max : ℤ) ^ F_max + (D₁ : ℤ) ^ F_max := add_le_add h1 h2
      _ < (N : ℤ) := by exact_mod_cast hN
  obtain ⟨q, hq⟩ := hdvd
  have hq0 : q = 0 := by
    by_contra hq_ne
    have hq1 : (1 : ℤ) ≤ |q| := Int.one_le_abs hq_ne
    have hN0 : (0 : ℤ) ≤ (N : ℤ) := Nat.cast_nonneg N
    have hge : (N : ℤ) ≤ |(m : ℤ) ^ f - c ^ f| := by
      rw [hq, abs_mul, abs_of_nonneg hN0]
      nlinarith
    linarith
  have hpow_eq : (m : ℤ) ^ f = c ^ f := by
    rw [hq0, mul_zero] at hq
    exact sub_eq_zero.mp hq
  have hnat_pow : m ^ f = c.natAbs ^ f := by
    have := congr_arg Int.natAbs hpow_eq
    simpa only [Int.natAbs_pow, Int.natAbs_natCast] using this
  have hnat_eq : c.natAbs = m := (Nat.pow_left_injective hf.ne' hnat_pow).symm
  rcases Int.natAbs_eq c with h | h
  · left; rwa [hnat_eq] at h
  · right; rwa [hnat_eq] at h

/-! ### Parameter construction (opaque natural thresholds depending only on ε) -/

private lemma exists_unramified_params (ε : ℝ) :
    ∃ (F_max L₁ D₁ M_max L₂ N₀ : ℕ),
      (24 * Real.log 9 / ε ≤ (F_max : ℝ)) ∧
      2 ≤ L₁ ∧ (192 * Real.log 9 / ε ≤ (L₁ : ℝ)) ∧
      D₁ = 2 ^ (L₁ - 1) * (2 * L₁ ^ 2 + 2) ∧ 1 ≤ D₁ ∧
      1 ≤ M_max ∧ (72 * Real.log 9 * (L₁ : ℝ) / ε < (M_max : ℝ)) ∧
      2 ≤ L₂ ∧ (384 * ((L₁ : ℝ) + 1) * Real.log 9 / ε ≤ (L₂ : ℝ)) ∧
      1 ≤ N₀ ∧
      D₁ + L₁ + 1 ≤ N₀ ∧
      M_max ^ F_max + D₁ ^ F_max + 1 ≤ N₀ ∧
      (L₁ : ℝ) ^ 2 / (ε / (24 * Real.log 9)) ≤ (N₀ : ℝ) ∧
      ((2 ^ L₂ * (5 * L₂ ^ 2 + 6) : ℕ) : ℝ) / (ε / (24 * Real.log 9)) ≤ (N₀ : ℝ) ∧
      48 * |Real.log (ε / (48 * (ε / (24 * Real.log 9))))| / ε ≤ (N₀ : ℝ) ∧
      48 * |Real.log (ε / (48 * (3 * ((L₁ : ℝ) + 1))))| / ε ≤ (N₀ : ℝ) ∧
      64 * Real.log 9 / ε ≤ (N₀ : ℝ) ∧
      8 * (16 + 12 * (M_max : ℝ) ^ 2) * Real.log 9 / ε ≤ (N₀ : ℝ) := by
  let θ : ℝ := ε / (24 * Real.log 9)
  let F_max : ℕ := Nat.ceil (24 * Real.log 9 / ε) + 1
  let L₁ : ℕ := max 2 (Nat.ceil (192 * Real.log 9 / ε) + 1)
  let D₁ : ℕ := 2 ^ (L₁ - 1) * (2 * L₁ ^ 2 + 2)
  let M_max : ℕ := Nat.ceil (72 * Real.log 9 * (L₁ : ℝ) / ε) + 2
  let L₂ : ℕ := max 2 (Nat.ceil (384 * ((L₁ : ℝ) + 1) * Real.log 9 / ε) + 1)
  let C₂ : ℝ := 3 * ((L₁ : ℝ) + 1)
  let b1 : ℕ := 1
  let b2 : ℕ := D₁ + L₁ + 1
  let b3 : ℕ := M_max ^ F_max + D₁ ^ F_max + 1
  let b4 : ℕ := Nat.ceil ((L₁ : ℝ) ^ 2 / θ) + 1
  let b5 : ℕ := Nat.ceil (((2 ^ L₂ * (5 * L₂ ^ 2 + 6) : ℕ) : ℝ) / θ) + 1
  let b6 : ℕ := Nat.ceil (48 * |Real.log (ε / (48 * θ))| / ε) + 1
  let b7 : ℕ := Nat.ceil (48 * |Real.log (ε / (48 * C₂))| / ε) + 1
  let b8 : ℕ := Nat.ceil (64 * Real.log 9 / ε) + 1
  let b9 : ℕ := Nat.ceil (8 * (16 + 12 * (M_max : ℝ) ^ 2) * Real.log 9 / ε) + 1
  let N₀ : ℕ := max b1 (max b2 (max b3 (max b4 (max b5 (max b6 (max b7 (max b8 b9)))))))
  have hceil_le : ∀ (x : ℝ) (k : ℕ), Nat.ceil x + 1 ≤ k → x ≤ (k : ℝ) := by
    intro x k hk
    have h1 : x ≤ (Nat.ceil x : ℝ) := Nat.le_ceil x
    have h2 : (Nat.ceil x : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.le_of_succ_le hk)
    exact h1.trans h2
  have hb1 : b1 ≤ N₀ := le_max_left _ _
  have hb2 : b2 ≤ N₀ := (le_max_left _ _).trans (le_max_right _ _)
  have hb3 : b3 ≤ N₀ := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hb4 : b4 ≤ N₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb5 : b5 ≤ N₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))
  have hb6 : b6 ≤ N₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))))
  have hb7 : b7 ≤ N₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))))))
  have hb8 : b8 ≤ N₀ :=
    (le_max_left _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans
              ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right _ _)))))))
  have hb9 : b9 ≤ N₀ :=
    (le_max_right _ _).trans
      ((le_max_right _ _).trans
        ((le_max_right _ _).trans
          ((le_max_right _ _).trans
            ((le_max_right _ _).trans
              ((le_max_right _ _).trans
                ((le_max_right _ _).trans (le_max_right _ _)))))))
  refine ⟨F_max, L₁, D₁, M_max, L₂, N₀, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_,
    hb1, hb2, hb3, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hceil_le _ F_max le_rfl
  · exact le_max_left _ _
  · exact hceil_le _ L₁ (le_max_right _ _)
  · exact Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (by omega)
  · exact Nat.le_add_left 1 _
  · have h1 : 72 * Real.log 9 * (L₁ : ℝ) / ε ≤
        (Nat.ceil (72 * Real.log 9 * (L₁ : ℝ) / ε) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (72 * Real.log 9 * (L₁ : ℝ) / ε) : ℝ) + 2 = (M_max : ℝ) := by
      simp [M_max]
    linarith
  · exact le_max_left _ _
  · exact hceil_le _ L₂ (le_max_right _ _)
  · exact hceil_le _ N₀ hb4
  · exact hceil_le _ N₀ hb5
  · exact hceil_le _ N₀ hb6
  · exact hceil_le _ N₀ hb7
  · exact hceil_le _ N₀ hb8
  · exact hceil_le _ N₀ hb9

/-! ### Auxiliary cyclotomic reduction helpers -/

private lemma eight_ne_zero_of_charP_ge_five {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    {k : Type*} [Field k] [CharP k p] : (8 : k) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 8 := (CharP.cast_eq_zero_iff k p 8).mp (by simpa using h0)
  have hle : p ≤ 8 := Nat.le_of_dvd (by norm_num) hdvd
  interval_cases p
  · norm_num at hdvd
  · exact absurd hp (by decide)
  · norm_num at hdvd
  · exact absurd hp (by decide)

private lemma card_S1_le_six_mul_n {K : Type*} [Field K] [NumberField K]
    {n p : ℕ} [hp : Fact p.Prime] [NeZero (3 * n)]
    (hp5 : 5 ≤ p) (hpn : ¬ p ∣ 3 * n)
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver (Ideal.span {(p : ℤ)})]
    (ι : (𝓞 K ⧸ v.asIdeal) →+* AlgebraicClosure (ZMod p)) (hι : Function.Injective ι)
    {ζ : K} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    let ζi : 𝓞 K := hζ.toInteger
    let S₁ : Finset (AntiIdx n) :=
      Finset.univ.filter (fun rs : AntiIdx n => 1 ≤ wval v (F_root n ζi rs.1.1.val rs.1.2.val))
    S₁.card ≤ 6 * n := by
  classical
  intro ζi S₁
  have hN_pos : 0 < 3 * n := NeZero.pos (3 * n)
  let k := AlgebraicClosure (ZMod p)
  have : CharP k p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have h8 : (8 : k) ≠ 0 := eight_ne_zero_of_charP_ge_five hp.out hp5
  let π : 𝓞 K →+* k := ι.comp (Ideal.Quotient.mk v.asIdeal)
  have hζi_prim : IsPrimitiveRoot ζi (3 * n) := hζ.toInteger_isPrimitiveRoot
  have hζi_pow : ζi ^ (3 * n) = 1 := hζi_prim.pow_eq_one
  have hπ_inj : Function.Injective (fun t : ZMod (3 * n) => π (ζi ^ t.val)) :=
    hι.comp (root_pow_inj_mod_prime p (3 * n) hpn v hζi_prim)
  have hπ_pow_ne : ∀ m : ℕ, π (ζi ^ m) ≠ 0 := by
    intro m h0
    have h1 : (π (ζi ^ m)) ^ (3 * n) = 1 := by
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζi_pow, one_pow, map_one]
    rw [h0, zero_pow hN_pos.ne'] at h1
    exact zero_ne_one h1
  have hπ_inv : ∀ m : ℕ, m < 3 * n → π (ζi ^ (3 * n - m)) = (π (ζi ^ m))⁻¹ := by
    intro m hm
    apply eq_inv_of_mul_eq_one_right
    rw [← map_mul, ← pow_add, Nat.add_sub_of_le hm.le, hζi_pow, map_one]
  -- Fiberwise sum over a = (antiA rs : ZMod (3 * n))
  have hfib : S₁.card =
      ∑ a : ZMod (3 * n), (S₁.filter (fun rs => (antiA rs : ZMod (3 * n)) = a)).card := by
    rw [← Finset.card_eq_sum_card_fiberwise (f := fun rs : AntiIdx n => (antiA rs : ZMod (3 * n)))
      (t := (Finset.univ : Finset (ZMod (3 * n)))) (fun _ _ => Finset.mem_univ _)]
  rw [hfib]
  have hle2 : ∀ a : ZMod (3 * n),
      (S₁.filter (fun rs => (antiA rs : ZMod (3 * n)) = a)).card ≤ 2 := by
    intro a
    set Fa := S₁.filter (fun rs => (antiA rs : ZMod (3 * n)) = a)
    let g : AntiIdx n → k := fun rs => π (ζi ^ antiB rs)
    have hginj : Set.InjOn g ↑Fa := by
      intro rs₁ h₁ rs₂ h₂ hgeq
      simp only [Finset.mem_coe, Fa, Finset.mem_filter] at h₁ h₂
      have hB1 : ((antiB rs₁ : ZMod (3 * n)).val) = antiB rs₁ :=
        ZMod.val_natCast_of_lt (antiB_lt rs₁)
      have hB2 : ((antiB rs₂ : ZMod (3 * n)).val) = antiB rs₂ :=
        ZMod.val_natCast_of_lt (antiB_lt rs₂)
      have hB_zmod : (antiB rs₁ : ZMod (3 * n)) = (antiB rs₂ : ZMod (3 * n)) := by
        apply hπ_inj
        simpa only [g, hB1, hB2] using hgeq
      exact antiAB_zmod_injective n (Prod.ext (h₁.2.trans h₂.2.symm) hB_zmod)
    rw [← Finset.card_image_of_injOn hginj]
    refine card_F_laurent_y_le_two h8 (π (ζi ^ a.val)) (hπ_pow_ne a.val) (Fa.image g) ?_
    intro y hy
    obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hy
    simp only [Fa, S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    refine ⟨hπ_pow_ne (antiB rs), ?_⟩
    have ha_val : a.val = antiA rs := by
      rw [← hrs.2, ZMod.val_natCast_of_lt (antiA_lt rs)]
    have hmem : F_root n ζi rs.1.1.val rs.1.2.val ∈ v.asIdeal := by
      by_cases h0 : F_root n ζi rs.1.1.val rs.1.2.val = 0
      · rw [h0]; exact v.asIdeal.zero_mem
      · exact (wval_pos_iff v h0).mp (by omega)
    have hπF : π (F_root n ζi rs.1.1.val rs.1.2.val) = 0 := by
      change ι (Ideal.Quotient.mk v.asIdeal _) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem, map_zero]
    rw [F_root_eq_anti] at hπF
    unfold F_laurent at hπF
    simp only [map_sub, map_mul, map_ofNat] at hπF
    rw [hπ_inv (antiA rs) (antiA_lt rs), hπ_inv (antiB rs) (antiB_lt rs)] at hπF
    rw [ha_val]
    exact hπF
  calc ∑ a : ZMod (3 * n), (S₁.filter (fun rs => (antiA rs : ZMod (3 * n)) = a)).card
      ≤ ∑ _a : ZMod (3 * n), 2 := Finset.sum_le_sum (fun a _ => hle2 a)
    _ = Fintype.card (ZMod (3 * n)) * 2 := by simp
    _ = 3 * n * 2 := by rw [ZMod.card]
    _ = 6 * n := by ring

/-! ### Branch 4: Refined S2 cardinality bound using Clauses 3 and 5 -/

private lemma branch4_S2_card_le {p N L₂ M_max m a : ℕ} [hp : Fact p.Prime]
    (hP2 : OMA_A351888.Part2_Interface)
    (hp5 : 5 ≤ p) (hL2 : 2 ≤ L₂) (hp_L2 : 2 ^ L₂ * (5 * L₂ ^ 2 + 6) < p)
    (hm_pos : 0 < m) (hm_le : m ≤ M_max)
    (c : ℤ) (hc_eq : c = (m : ℤ) ∨ c = -(m : ℤ))
    (hrel : (a : ℤ) * (N : ℤ) + c = (m : ℤ) * (p : ℤ))
    {ι : Type*} (S₂ : Finset ι)
    (xOf yOf uOf : ι → AlgebraicClosure (ZMod p))
    (hu_inj : Set.InjOn uOf ↑S₂)
    (hS₂ : ∀ rs ∈ S₂,
      xOf rs ≠ 0 ∧ yOf rs ≠ 0 ∧
      xOf rs ^ N = 1 ∧ yOf rs ^ N = 1 ∧
      F_laurent (xOf rs) (xOf rs)⁻¹ (yOf rs) (yOf rs)⁻¹ = 0 ∧
      xOf rs * yOf rs + xOf rs - 2 ≠ 0 ∧
      uOf rs = (2 * xOf rs - xOf rs * yOf rs - 1) / (xOf rs * yOf rs + xOf rs - 2) ∧
      Polynomial.aeval (uOf rs) (R0_poly (ZMod p)) ≠ 0 ∧
      X_eval (uOf rs) = xOf rs ∧ Y_eval (uOf rs) = yOf rs ∧
      Polynomial.aeval (uOf rs) (Qp_mod p) = 0) :
    S₂.card ≤ 16 * p / L₂ + 16 + 12 * M_max ^ 2 := by
  classical
  let k := AlgebraicClosure (ZMod p)
  have : CharP k p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have hp2 : p ≠ 2 := by omega
  let σ : Bool := decide (c = (m : ℤ))
  -- Define coset shifts (αOf, βOf) uniformly for c = m and c = -m
  let αOf : ι → k := fun rs =>
    if c = (m : ℤ) then xOf rs ^ p * (xOf rs)⁻¹ else (xOf rs ^ p * xOf rs)⁻¹
  let βOf : ι → k := fun rs =>
    if c = (m : ℤ) then yOf rs ^ p * (yOf rs)⁻¹ else (yOf rs ^ p * yOf rs)⁻¹
  -- Key properties of αOf, βOf on S₂
  have hpow_m_aux : ∀ z : k, z ≠ 0 → z ^ N = 1 →
      (if c = (m : ℤ) then z ^ p * z⁻¹ else (z ^ p * z)⁻¹) ^ m = 1 := by
    intro z hz0 hzN
    rcases hc_eq with hc_pos | hc_neg
    · rw [if_pos hc_pos]
      have hmul : m * (p - 1) = a * N := by
        have h1 : (m : ℤ) * ((p : ℤ) - 1) = (a : ℤ) * (N : ℤ) := by linarith
        have hp1 : 1 ≤ p := by omega
        have hcast : ((m * (p - 1) : ℕ) : ℤ) = ((a * N : ℕ) : ℤ) := by
          push_cast [Nat.cast_sub hp1]
          exact h1
        exact_mod_cast hcast
      have hzpm1 : z ^ p * z⁻¹ = z ^ (p - 1) := by
        have hp1 : 1 ≤ p := by omega
        have hpow : z ^ (p - 1) * z = z ^ p := by
          rw [← pow_succ, Nat.sub_add_cancel hp1]
        rw [← hpow, mul_assoc, mul_inv_cancel₀ hz0, mul_one]
      rw [hzpm1, ← pow_mul, mul_comm, hmul, mul_comm, pow_mul, hzN, one_pow]
    · have hne : c ≠ (m : ℤ) := by omega
      rw [if_neg hne]
      have hmul : m * (p + 1) = a * N := by
        have h1 : (m : ℤ) * ((p : ℤ) + 1) = (a : ℤ) * (N : ℤ) := by linarith
        have hcast : ((m * (p + 1) : ℕ) : ℤ) = ((a * N : ℕ) : ℤ) := by
          push_cast
          exact h1
        exact_mod_cast hcast
      rw [inv_pow, ← pow_succ, ← pow_mul, mul_comm, hmul, mul_comm, pow_mul, hzN, one_pow, inv_one]
  have hαβ_props : ∀ rs ∈ S₂,
      αOf rs ≠ 0 ∧ βOf rs ≠ 0 ∧
      αOf rs ^ m = 1 ∧ βOf rs ^ m = 1 ∧
      F_laurent (αOf rs * X_eval (uOf rs)) (αOf rs * X_eval (uOf rs))⁻¹
        (βOf rs * Y_eval (uOf rs)) (βOf rs * Y_eval (uOf rs))⁻¹ = 0 := by
    intro rs hrs
    obtain ⟨hx0, hy0, hxN, hyN, hF, -, -, -, hX, hY, -⟩ := hS₂ rs hrs
    have hα_pow : αOf rs ^ m = 1 := hpow_m_aux (xOf rs) hx0 hxN
    have hβ_pow : βOf rs ^ m = 1 := hpow_m_aux (yOf rs) hy0 hyN
    have hα0 : αOf rs ≠ 0 := by
      intro h0; rw [h0, zero_pow hm_pos.ne'] at hα_pow; exact zero_ne_one hα_pow
    have hβ0 : βOf rs ≠ 0 := by
      intro h0; rw [h0, zero_pow hm_pos.ne'] at hβ_pow; exact zero_ne_one hβ_pow
    have hFp : F_laurent (xOf rs ^ p) (xOf rs ^ p)⁻¹ (yOf rs ^ p) (yOf rs ^ p)⁻¹ = 0 :=
      frob_F_laurent_eq_zero hp2 hF
    refine ⟨hα0, hβ0, hα_pow, hβ_pow, ?_⟩
    rw [hX, hY]
    rcases hc_eq with hc_pos | hc_neg
    · simp only [αOf, βOf, if_pos hc_pos]
      rw [mul_assoc, inv_mul_cancel₀ hx0, mul_one, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      exact hFp
    · have hne : c ≠ (m : ℤ) := by omega
      simp only [αOf, βOf, if_neg hne]
      have hx_eq : (xOf rs ^ p * xOf rs)⁻¹ * xOf rs = (xOf rs ^ p)⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hx0, mul_one]
      have hy_eq : (yOf rs ^ p * yOf rs)⁻¹ * yOf rs = (yOf rs ^ p)⁻¹ := by
        rw [mul_inv, mul_assoc, inv_mul_cancel₀ hy0, mul_one]
      rw [hx_eq, hy_eq, F_laurent_inv_symm]
      exact hFp
  -- Split S₂ into trivial coset (α = 1, β = 1) and non-trivial cosets
  set S_triv := S₂.filter (fun rs => αOf rs = 1 ∧ βOf rs = 1)
  set S_nontriv := S₂.filter (fun rs => ¬ (αOf rs = 1 ∧ βOf rs = 1))
  have hdisj : Disjoint S_triv S_nontriv := by
    rw [Finset.disjoint_left]
    intro rs h1 h2
    exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : S_triv ∪ S_nontriv = S₂ := by
    ext rs
    simp only [S_triv, S_nontriv, Finset.mem_union, Finset.mem_filter]
    tauto
  have hsplit : S₂.card = S_triv.card + S_nontriv.card := by
    rw [← hunion, Finset.card_union_of_disjoint hdisj]
  -- Part A: Bound S_triv.card <= 16 * p / L₂ + 16 via Clause 3 (Mit'kin)
  have htriv_card : S_triv.card ≤ 16 * p / L₂ + 16 := by
    have hinj_t : Set.InjOn uOf ↑S_triv :=
      hu_inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
    rw [← Finset.card_image_of_injOn hinj_t]
    refine hP2.2.2.1 L₂ hL2 p hp_L2 σ (S_triv.image uOf) ?_
    intro u hu
    obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨hrs2, hα1, hβ1⟩ := Finset.mem_filter.mp hrs
    obtain ⟨hx0, hy0, -, -, -, hden0, hu_def, hR0, hX, hY, hQp⟩ := hS₂ rs hrs2
    refine ⟨hR0, hQp, ?_⟩
    have hup : uOf rs ^ p =
        (2 * xOf rs ^ p - xOf rs ^ p * yOf rs ^ p - 1) /
          (xOf rs ^ p * yOf rs ^ p + xOf rs ^ p - 2) := by
      rw [hu_def]
      exact frob_uOf_eq hp2 (xOf rs) (yOf rs)
    rcases hc_eq with hc_pos | hc_neg
    · have hσ : σ = true := decide_eq_true hc_pos
      rw [if_pos hσ]
      simp only [αOf, βOf, if_pos hc_pos] at hα1 hβ1
      have hxp : xOf rs ^ p = xOf rs := by
        have := congr_arg (· * xOf rs) hα1
        simpa [mul_assoc, inv_mul_cancel₀ hx0] using this
      have hyp : yOf rs ^ p = yOf rs := by
        have := congr_arg (· * yOf rs) hβ1
        simpa [mul_assoc, inv_mul_cancel₀ hy0] using this
      rw [hup, hxp, hyp, ← hu_def]
    · have hne : c ≠ (m : ℤ) := by omega
      have hσ : σ = false := decide_eq_false hne
      simp only [hσ, Bool.false_eq_true, ↓reduceIte]
      simp only [αOf, βOf, if_neg hne] at hα1 hβ1
      have hxp : xOf rs ^ p = (xOf rs)⁻¹ := by
        have hmul1 : xOf rs ^ p * xOf rs = 1 := inv_eq_one.mp hα1
        exact eq_inv_of_mul_eq_one_left hmul1
      have hyp : yOf rs ^ p = (yOf rs)⁻¹ := by
        have hmul1 : yOf rs ^ p * yOf rs = 1 := inv_eq_one.mp hβ1
        exact eq_inv_of_mul_eq_one_left hmul1
      have hden_inv : (xOf rs)⁻¹ * (yOf rs)⁻¹ + (xOf rs)⁻¹ - 2 ≠ 0 := by
        have h2 : (2 : k) ^ p = 2 := by simpa using charP_pow_natCast (p := p) (k := k) 2
        have hdp : (xOf rs * yOf rs + xOf rs - 2) ^ p ≠ 0 := pow_ne_zero p hden0
        rw [charP_pow_sub hp2, add_pow_char, mul_pow, h2, hxp, hyp] at hdp
        exact hdp
      have hR0_val : uOf rs * (uOf rs - 1) * (uOf rs + 1) * (uOf rs - 2) * (2 * uOf rs - 1) ≠ 0 := by
        rwa [← aeval_R0_poly (p := p)]
      rw [hxp, hyp] at hup
      exact u_frob_inv_relation hR0_val hX hY hden_inv hup
  -- Part B: Bound S_nontriv.card <= 12 * M_max^2 via Clause 5
  have hnontriv_card : S_nontriv.card ≤ 12 * M_max ^ 2 := by
    let T : Finset (k × k) := S_nontriv.image (fun rs => (αOf rs, βOf rs))
    have hT_card : T.card ≤ M_max ^ 2 := by
      let T₁ : Finset k := T.image Prod.fst
      let T₂ : Finset k := T.image Prod.snd
      have hT₁ : T₁.card ≤ m := by
        refine card_pow_eq_one_le m hm_pos T₁ ?_
        intro α hα
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hα
        obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hab
        exact (hαβ_props rs (Finset.mem_filter.mp hrs).1).2.2.1
      have hT₂ : T₂.card ≤ m := by
        refine card_pow_eq_one_le m hm_pos T₂ ?_
        intro β hβ
        obtain ⟨ab, hab, rfl⟩ := Finset.mem_image.mp hβ
        obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hab
        exact (hαβ_props rs (Finset.mem_filter.mp hrs).1).2.2.2.1
      have hsub : T ⊆ T₁ ×ˢ T₂ := by
        intro ab hab
        exact Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem Prod.fst hab, Finset.mem_image_of_mem Prod.snd hab⟩
      calc T.card ≤ (T₁ ×ˢ T₂).card := Finset.card_le_card hsub
        _ = T₁.card * T₂.card := Finset.card_product T₁ T₂
        _ ≤ M_max * M_max := Nat.mul_le_mul (hT₁.trans hm_le) (hT₂.trans hm_le)
        _ = M_max ^ 2 := (sq M_max).symm
    have hfib : S_nontriv.card =
        ∑ ab ∈ T, (S_nontriv.filter (fun rs => (αOf rs, βOf rs) = ab)).card := by
      rw [← Finset.card_eq_sum_card_fiberwise
        (f := fun rs => (αOf rs, βOf rs)) (t := T)
        (fun rs hrs => Finset.mem_image_of_mem _ hrs)]
    rw [hfib]
    have hfib_le : ∀ ab ∈ T,
        (S_nontriv.filter (fun rs => (αOf rs, βOf rs) = ab)).card ≤ 12 := by
      intro ab hab
      rcases ab with ⟨α, β⟩
      obtain ⟨rs₀, hrs₀, hpair₀⟩ := Finset.mem_image.mp hab
      obtain ⟨hrs₀_2, hne11₀⟩ := Finset.mem_filter.mp hrs₀
      have hα_eq : αOf rs₀ = α := congr_arg Prod.fst hpair₀
      have hβ_eq : βOf rs₀ = β := congr_arg Prod.snd hpair₀
      have hα0 : α ≠ 0 := hα_eq ▸ (hαβ_props rs₀ hrs₀_2).1
      have hβ0 : β ≠ 0 := hβ_eq ▸ (hαβ_props rs₀ hrs₀_2).2.1
      have hne11 : ¬ (α = 1 ∧ β = 1) := by rwa [← hα_eq, ← hβ_eq]
      set Fab := S_nontriv.filter (fun rs => (αOf rs, βOf rs) = (α, β))
      have hinj_f : Set.InjOn uOf ↑Fab :=
        hu_inj.mono (Finset.coe_subset.mpr
          ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _)))
      rw [← Finset.card_image_of_injOn hinj_f]
      refine hP2.2.2.2.2 p hp5 α β hα0 hβ0 hne11 (Fab.image uOf) ?_
      intro u hu
      obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨hrs_nt, hpair⟩ := Finset.mem_filter.mp hrs
      have hrs2 : rs ∈ S₂ := (Finset.mem_filter.mp hrs_nt).1
      have hαr : αOf rs = α := congr_arg Prod.fst hpair
      have hβr : βOf rs = β := congr_arg Prod.snd hpair
      refine ⟨(hS₂ rs hrs2).2.2.2.2.2.2.2.1, ?_⟩
      rw [← hαr, ← hβr]
      exact (hαβ_props rs hrs2).2.2.2.2
    calc ∑ ab ∈ T, (S_nontriv.filter (fun rs => (αOf rs, βOf rs) = ab)).card
        ≤ ∑ _ab ∈ T, 12 := Finset.sum_le_sum hfib_le
      _ = T.card * 12 := by simp
      _ ≤ M_max ^ 2 * 12 := Nat.mul_le_mul_right 12 hT_card
      _ = 12 * M_max ^ 2 := by ring
  omega

/-! ### Branch 4: Arithmetic resonance parameter extraction -/

private lemma branch4_resonance_params
    {ε : ℝ} (hε : 0 < ε)
    {n p a f F_max L₁ D₁ M_max : ℕ}
    (hn_pos : 0 < n) (hp_pos : 0 < p) (hf_pos : 0 < f) (hf_le : f ≤ F_max)
    (hD1_ge1 : 1 ≤ D₁) (hM_ge1 : 1 ≤ M_max)
    (hD1_lt : D₁ < 3 * n) (hMD_lt : M_max ^ F_max + D₁ ^ F_max < 3 * n)
    (hM_gt : 72 * Real.log 9 * (L₁ : ℝ) / ε < (M_max : ℝ))
    (hp_gt : ε / (24 * Real.log 9) * (n : ℝ) < (p : ℝ))
    (hp_pow_f : (p : ZMod (3 * n)) ^ f = 1)
    (ha1 : 1 ≤ a) (ha_lt : a < L₁)
    (c : ℤ) (hc_abs : |c| ≤ (D₁ : ℤ))
    (hdvd_p : (p : ℤ) ∣ (a : ℤ) * ((3 * n : ℕ) : ℤ) + c) :
    ∃ m : ℕ, 0 < m ∧ m ≤ M_max ∧ (c = (m : ℤ) ∨ c = -(m : ℤ)) ∧
      (a : ℤ) * ((3 * n : ℕ) : ℤ) + c = (m : ℤ) * (p : ℤ) ∧
      (p : ℝ) ≤ 3 * ((L₁ : ℝ) + 1) * (n : ℝ) := by
  have hL9_pos : (0 : ℝ) < Real.log 9 := log_nine_pos
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  set θ : ℝ := ε / (24 * Real.log 9)
  have hθ_pos : 0 < θ := by positivity
  obtain ⟨m_z, hm_eq⟩ := hdvd_p
  have hpos_lhs : (0 : ℤ) < (a : ℤ) * ((3 * n : ℕ) : ℤ) + c := by
    have hc_lb : -(D₁ : ℤ) ≤ c := neg_le_of_abs_le hc_abs
    have ha1_z : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha1
    have h3n_z : (D₁ : ℤ) < ((3 * n : ℕ) : ℤ) := by exact_mod_cast hD1_lt
    nlinarith only [hc_lb, ha1_z, h3n_z]
  have hm_z_pos : (0 : ℤ) < m_z := by
    have hp_pos_z : (0 : ℤ) < (p : ℤ) := by exact_mod_cast hp_pos
    nlinarith only [hpos_lhs, hm_eq, hp_pos_z]
  set m : ℕ := m_z.toNat
  have hm_pos : 0 < m := by omega
  have hm_cast : (m : ℤ) = m_z := Int.toNat_of_nonneg hm_z_pos.le
  have hrel : (a : ℤ) * ((3 * n : ℕ) : ℤ) + c = (m : ℤ) * (p : ℤ) := by
    rw [hm_eq, hm_cast, mul_comm]
  have hlt_lhs : (a : ℤ) * ((3 * n : ℕ) : ℤ) + c < (L₁ : ℤ) * ((3 * n : ℕ) : ℤ) := by
    have hc_ub : c ≤ (D₁ : ℤ) := le_of_abs_le hc_abs
    have ha_le : (a : ℤ) ≤ (L₁ : ℤ) - 1 := by omega
    have h3n_z : (D₁ : ℤ) < ((3 * n : ℕ) : ℤ) := by exact_mod_cast hD1_lt
    nlinarith only [hc_ub, ha_le, h3n_z]
  have hm_le : m ≤ M_max := by
    have hmp_R : (m : ℝ) * (p : ℝ) < 3 * (L₁ : ℝ) * (n : ℝ) := by
      have h1 : ((m : ℤ) * (p : ℤ) : ℝ) < ((L₁ : ℤ) * ((3 * n : ℕ) : ℤ) : ℝ) := by
        exact_mod_cast (hrel ▸ hlt_lhs)
      push_cast at h1
      linarith only [h1]
    have hm_pos_R : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
    have h1 : (m : ℝ) * (θ * (n : ℝ)) < 3 * (L₁ : ℝ) * (n : ℝ) := by
      nlinarith only [hmp_R, hp_gt, hm_pos_R]
    have h2 : (m : ℝ) * θ < 3 * (L₁ : ℝ) := by
      nlinarith only [h1, hn_pos_R]
    have h3 : (m : ℝ) < 72 * Real.log 9 * (L₁ : ℝ) / ε := by
      have hdiv : (m : ℝ) < 3 * (L₁ : ℝ) / θ := (lt_div_iff₀ hθ_pos).mpr h2
      have hEq : 3 * (L₁ : ℝ) / θ = 72 * Real.log 9 * (L₁ : ℝ) / ε := by
        simp only [θ]; field_simp [hε.ne', hL9_pos.ne']; ring
      rwa [hEq] at hdiv
    have hm_lt : m < M_max := by exact_mod_cast (h3.trans hM_gt)
    exact hm_lt.le
  have hdvd_pow : ((3 * n : ℕ) : ℤ) ∣ (m : ℤ) ^ f - c ^ f := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hz_rel : (c : ZMod (3 * n)) = (m : ZMod (3 * n)) * (p : ZMod (3 * n)) := by
      have hcast := congr_arg (Int.cast : ℤ → ZMod (3 * n)) hrel
      simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, CharP.cast_eq_zero,
        mul_zero, zero_add] at hcast
      exact hcast
    have hz_pow : (c : ZMod (3 * n)) ^ f = (m : ZMod (3 * n)) ^ f := by
      rw [hz_rel, mul_pow, hp_pow_f, mul_one]
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, hz_pow, sub_self]
  have hc_eq : c = (m : ℤ) ∨ c = -(m : ℤ) :=
    int_eq_or_neg_of_dvd_pow_sub hf_pos hf_le hm_le hc_abs hM_ge1 hD1_ge1 hMD_lt hdvd_pow
  have hp_le_C2 : (p : ℝ) ≤ 3 * ((L₁ : ℝ) + 1) * (n : ℝ) := by
    have hp_le_z : (p : ℤ) ≤ ((L₁ : ℤ) + 1) * ((3 * n : ℕ) : ℤ) := by
      have hm1 : (1 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm_pos
      have ha_le : (a : ℤ) ≤ (L₁ : ℤ) := by omega
      have h3n_pos : (1 : ℤ) ≤ ((3 * n : ℕ) : ℤ) := by omega
      have hp_nonneg : (0 : ℤ) ≤ (p : ℤ) - 1 := by omega
      rcases hc_eq with rfl | rfl
      · have hmp : (m : ℤ) * ((p : ℤ) - 1) = (a : ℤ) * ((3 * n : ℕ) : ℤ) := by linarith only [hrel]
        have hp1 : (p : ℤ) - 1 ≤ (a : ℤ) * ((3 * n : ℕ) : ℤ) := by
          nlinarith only [hmp, hm1, hp_nonneg]
        nlinarith only [hp1, ha_le, h3n_pos]
      · have hmp : (m : ℤ) * ((p : ℤ) + 1) = (a : ℤ) * ((3 * n : ℕ) : ℤ) := by linarith only [hrel]
        have hp1 : (p : ℤ) + 1 ≤ (a : ℤ) * ((3 * n : ℕ) : ℤ) := by
          nlinarith only [hmp, hm1, hp_nonneg]
        nlinarith only [hp1, ha_le, h3n_pos]
    have hR : ((p : ℤ) : ℝ) ≤ ((((L₁ : ℤ) + 1) * ((3 * n : ℕ) : ℤ)) : ℝ) := by
      exact_mod_cast hp_le_z
    push_cast at hR
    linarith only [hR]
  exact ⟨m, hm_pos, hm_le, hc_eq, hrel, hp_le_C2⟩

/-! ### Main Theorem: Unramified Odd Primes p >= 5 -/

theorem case_unramified_ge_five
    (hP2 : OMA_A351888.Part2_Interface) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n B p : ℕ), N₀ ≤ n → 0 < B → p.Prime → 5 ≤ p → ¬ (p ∣ 3 * n) →
      ∀ {K : Type} [Field K] [NumberField K] [NeZero (3 * n)]
        [IsCyclotomicExtension {3 * n} ℚ K],
        ((B : K) = OMA_A351888.B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ K)) →
        (padicValNat p B : ℝ) * Real.log (p : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hL9_pos : (0 : ℝ) < Real.log 9 := log_nine_pos
  obtain ⟨F_max, L₁, D₁, M_max, L₂, N₀,
      hF_ge, hL1_ge2, hL1_ge, hD1_eq, hD1_ge1, hM_ge1, hM_gt, hL2_ge2, hL2_ge,
      hN0_1, hN0_D1, hN0_MD, hN0_L1sq, hN0_L2p, hN0_log1, hN0_log2, hN0_lin3, hN0_lin4⟩ :=
    exists_unramified_params ε
  set θ : ℝ := ε / (24 * Real.log 9)
  have hθ_pos : 0 < θ := by positivity
  set C₂ : ℝ := 3 * ((L₁ : ℝ) + 1)
  have hC2_pos : 0 < C₂ := by positivity
  have hL1_pos : (0 : ℝ) < (L₁ : ℝ) := by exact_mod_cast (by omega : 0 < L₁)
  have hL2_pos : (0 : ℝ) < (L₂ : ℝ) := by exact_mod_cast (by omega : 0 < L₂)
  refine ⟨N₀, ?_⟩
  intro n B p hn hB hp hp5 hpn K _ _ _ _ hB_eq
  classical
  have : Fact p.Prime := ⟨hp⟩
  have hn_pos : 0 < n := by omega
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn_pos
  have hn_R : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog_p_nonneg : (0 : ℝ) ≤ Real.log (p : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ p))
  -- Step 1: Prime v lying over (p), unramified (e = 1), valuation sum identity
  obtain ⟨v, hv_over⟩ := exists_heightOneSpectrum_liesOver (K := K) p
  have : v.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) := hv_over
  have hram : Ideal.ramificationIdx v.asIdeal ℤ = 1 :=
    IsCyclotomicExtension.Rat.ramificationIdx_eq_of_not_dvd p K v.asIdeal hpn
  have hwp : wval v (p : 𝓞 K) = 1 := by
    rw [wval_p_eq_ramificationIdx p v, hram]
  let hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  let ζi : 𝓞 K := hζ.toInteger
  have hζi_prim : IsPrimitiveRoot ζi (3 * n) := hζ.toInteger_isPrimitiveRoot
  have hζi_pow : ζi ^ (3 * n) = 1 := hζi_prim.pow_eq_one
  have hsum_nat : padicValNat p B =
      ∑ rs : AntiIdx n, wval v (F_root n ζi rs.1.1.val rs.1.2.val) := by
    have h := e_mul_padicValNat_B_eq_sum (K := K) (p := p) hB hB_eq v
    simpa only [hwp, one_mul] using h
  -- Step 2: Sets S₁ (wval >= 1) and S₂ (wval >= 2)
  set S₁ : Finset (AntiIdx n) :=
    Finset.univ.filter (fun rs : AntiIdx n => 1 ≤ wval v (F_root n ζi rs.1.1.val rs.1.2.val))
  set S₂ : Finset (AntiIdx n) :=
    Finset.univ.filter (fun rs : AntiIdx n => 2 ≤ wval v (F_root n ζi rs.1.1.val rs.1.2.val))
  have hS₂_sub : S₂ ⊆ S₁ := by
    intro rs hrs
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hrs ⊢
    omega
  have hsum_S1 : (padicValNat p B : ℝ) * Real.log (p : ℝ) =
      ∑ rs ∈ S₁, (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) := by
    rw [hsum_nat, Nat.cast_sum, Finset.sum_mul]
    symm
    refine Finset.sum_subset (Finset.subset_univ S₁) ?_
    intro rs _ hnot
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
    have h0 : wval v (F_root n ζi rs.1.1.val rs.1.2.val) = 0 := by omega
    simp [h0]
  -- Step 3: Individual term bound via unramified_wval_mul_log_le and totient_three_mul_le
  set f : ℕ := orderOf (p : ZMod (3 * n))
  have hcop : Nat.Coprime p (3 * n) := hp.coprime_iff_not_dvd.mpr hpn
  let u_p : (ZMod (3 * n))ˣ := ZMod.unitOfCoprime p hcop
  have hf_eq_ord : f = orderOf u_p := by
    have hcoe : (u_p : ZMod (3 * n)) = (p : ZMod (3 * n)) := ZMod.coe_unitOfCoprime p hcop
    rw [show f = orderOf (u_p : ZMod (3 * n)) by rw [hcoe]]
    exact orderOf_injective (Units.coeHom (ZMod (3 * n))) Units.coeHom_injective u_p
  have hf_pos : 0 < f := by rw [hf_eq_ord]; exact orderOf_pos u_p
  have hf_pos_R : (0 : ℝ) < (f : ℝ) := by exact_mod_cast hf_pos
  have hp_pow_f : (p : ZMod (3 * n)) ^ f = 1 := by
    have hcoe : (u_p : ZMod (3 * n)) = (p : ZMod (3 * n)) := ZMod.coe_unitOfCoprime p hcop
    rw [← hcoe, hf_eq_ord, ← Units.val_pow_eq_pow_val, pow_orderOf_eq_one, Units.val_one]
  have hterm_f : ∀ rs : AntiIdx n,
      (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) ≤
        (2 * (n : ℝ)) / (f : ℝ) * Real.log 9 := by
    intro rs
    have hij : ¬ (3 * n ∣ antiA rs ∧ 3 * n ∣ antiB rs) := by
      intro ⟨hA, _⟩
      have := Nat.le_of_dvd (antiA_pos rs) hA
      have := antiA_lt rs
      omega
    have hbound := unramified_wval_mul_log_le p (3 * n) hpn v hζ (antiA rs) (antiB rs) hij
    have hA_mod : (3 * n - antiA rs % (3 * n)) % (3 * n) = 3 * n - antiA rs := by
      rw [Nat.mod_eq_of_lt (antiA_lt rs), antiA_sub_mod]
    have hB_mod : (3 * n - antiB rs % (3 * n)) % (3 * n) = 3 * n - antiB rs := by
      rw [Nat.mod_eq_of_lt (antiB_lt rs), antiB_sub_mod]
    have hFeq : F_root n ζi rs.1.1.val rs.1.2.val =
        F_laurent (ζi ^ antiA rs) (ζi ^ ((3 * n - antiA rs % (3 * n)) % (3 * n)))
          (ζi ^ antiB rs) (ζi ^ ((3 * n - antiB rs % (3 * n)) % (3 * n))) := by
      rw [F_root_eq_anti, hA_mod, hB_mod]
    rw [hFeq]
    have htot : (Nat.totient (3 * n) : ℝ) ≤ 2 * (n : ℝ) := by
      exact_mod_cast totient_three_mul_le n
    refine hbound.trans ?_
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right htot hf_pos_R.le) hL9_pos.le
  have hterm_le : ∀ rs : AntiIdx n,
      (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) ≤
        2 * (n : ℝ) * Real.log 9 := by
    intro rs
    have hf1 : (1 : ℝ) ≤ (f : ℝ) := by exact_mod_cast hf_pos
    refine (hterm_f rs).trans ?_
    have hdiv : (2 * (n : ℝ)) / (f : ℝ) ≤ 2 * (n : ℝ) :=
      div_le_self (by positivity) hf1
    exact mul_le_mul_of_nonneg_right hdiv hL9_pos.le
  -- Step 4: Embed residue field into AlgebraicClosure (ZMod p) and bound S₁.card <= 6 * n
  obtain ⟨ι, hι⟩ := exists_ringHom_to_algClosure (K := K) p v
  have hS1_card : S₁.card ≤ 6 * n := card_S1_le_six_mul_n hp5 hpn v ι hι hζ
  -- Reusable S₁ = (S₁ \ S₂) + S₂ split bound
  have hsum_split : (padicValNat p B : ℝ) * Real.log (p : ℝ) ≤
      6 * (n : ℝ) * Real.log (p : ℝ) + (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9) := by
    rw [hsum_S1, ← Finset.sum_sdiff hS₂_sub]
    have hpart1 : ∑ rs ∈ S₁ \ S₂,
        (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) ≤
        6 * (n : ℝ) * Real.log (p : ℝ) := by
      have hterm1 : ∀ rs ∈ S₁ \ S₂,
          (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) = Real.log (p : ℝ) := by
        intro rs hrs
        obtain ⟨h1, h2⟩ := Finset.mem_sdiff.mp hrs
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at h1 h2
        have hw1 : wval v (F_root n ζi rs.1.1.val rs.1.2.val) = 1 := by omega
        simp [hw1]
      rw [Finset.sum_congr rfl hterm1, Finset.sum_const, nsmul_eq_mul]
      have hle : ((S₁ \ S₂).card : ℝ) ≤ 6 * (n : ℝ) := by
        exact_mod_cast (Finset.card_le_card Finset.sdiff_subset).trans hS1_card
      exact mul_le_mul_of_nonneg_right hle hlog_p_nonneg
    have hpart2 : ∑ rs ∈ S₂,
        (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ) ≤
        (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9) := by
      calc ∑ rs ∈ S₂, (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _rs ∈ S₂, (2 * (n : ℝ) * Real.log 9) := Finset.sum_le_sum (fun rs _ => hterm_le rs)
        _ = (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9) := by rw [Finset.sum_const, nsmul_eq_mul]
    linarith
  -- Step 5: Construct birational map uOf : AntiIdx n -> AlgebraicClosure (ZMod p)
  let k := AlgebraicClosure (ZMod p)
  have : CharP k p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  let π : 𝓞 K →+* k := ι.comp (Ideal.Quotient.mk v.asIdeal)
  let xOf : AntiIdx n → k := fun rs => π (ζi ^ antiA rs)
  let yOf : AntiIdx n → k := fun rs => π (ζi ^ antiB rs)
  let uOf : AntiIdx n → k := fun rs =>
    (2 * xOf rs - xOf rs * yOf rs - 1) / (xOf rs * yOf rs + xOf rs - 2)
  have hπ_inj : Function.Injective (fun t : ZMod (3 * n) => π (ζi ^ t.val)) :=
    hι.comp (root_pow_inj_mod_prime p (3 * n) hpn v hζi_prim)
  have hS1_props : ∀ rs ∈ S₁,
      xOf rs ≠ 0 ∧ yOf rs ≠ 0 ∧
      xOf rs ^ (3 * n) = 1 ∧ yOf rs ^ (3 * n) = 1 ∧
      F_laurent (xOf rs) (xOf rs)⁻¹ (yOf rs) (yOf rs)⁻¹ = 0 ∧
      xOf rs * yOf rs + xOf rs - 2 ≠ 0 ∧
      Polynomial.aeval (uOf rs) (R0_poly (ZMod p)) ≠ 0 ∧
      X_eval (uOf rs) = xOf rs ∧ Y_eval (uOf rs) = yOf rs := by
    intro rs hrs
    simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and] at hrs
    have hxN : xOf rs ^ (3 * n) = 1 := by
      change π (ζi ^ antiA rs) ^ (3 * n) = 1
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζi_pow, one_pow, map_one]
    have hyN : yOf rs ^ (3 * n) = 1 := by
      change π (ζi ^ antiB rs) ^ (3 * n) = 1
      rw [← map_pow, ← pow_mul, mul_comm, pow_mul, hζi_pow, one_pow, map_one]
    have h3n_ne : 3 * n ≠ 0 := by omega
    have hx0 : xOf rs ≠ 0 := by
      intro h0; rw [h0, zero_pow h3n_ne] at hxN; exact zero_ne_one hxN
    have hy0 : yOf rs ≠ 0 := by
      intro h0; rw [h0, zero_pow h3n_ne] at hyN; exact zero_ne_one hyN
    have hx_ne1 : xOf rs ≠ 1 := by
      intro h1
      have h0 : (antiA rs : ZMod (3 * n)) = (0 : ZMod (3 * n)) := by
        apply hπ_inj
        change π (ζi ^ (antiA rs : ZMod (3 * n)).val) = π (ζi ^ (0 : ZMod (3 * n)).val)
        rw [ZMod.val_natCast_of_lt (antiA_lt rs), ZMod.val_zero, pow_zero, map_one]
        exact h1
      have hdvd : 3 * n ∣ antiA rs := (ZMod.natCast_eq_zero_iff (antiA rs) (3 * n)).mp h0
      have := Nat.le_of_dvd (antiA_pos rs) hdvd
      have := antiA_lt rs
      omega
    have hmem : F_root n ζi rs.1.1.val rs.1.2.val ∈ v.asIdeal := by
      by_cases h0 : F_root n ζi rs.1.1.val rs.1.2.val = 0
      · rw [h0]; exact v.asIdeal.zero_mem
      · exact (wval_pos_iff v h0).mp (by omega)
    have hπF : π (F_root n ζi rs.1.1.val rs.1.2.val) = 0 := by
      change ι (Ideal.Quotient.mk v.asIdeal _) = 0
      rw [(Ideal.Quotient.eq_zero_iff_mem).mpr hmem, map_zero]
    have hinvA : π (ζi ^ (3 * n - antiA rs)) = (xOf rs)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      simp only [xOf, ← map_mul, ← pow_add, Nat.add_sub_of_le (antiA_lt rs).le, hζi_pow, map_one]
    have hinvB : π (ζi ^ (3 * n - antiB rs)) = (yOf rs)⁻¹ := by
      apply eq_inv_of_mul_eq_one_right
      simp only [yOf, ← map_mul, ← pow_add, Nat.add_sub_of_le (antiB_lt rs).le, hζi_pow, map_one]
    have hF0 : F_laurent (xOf rs) (xOf rs)⁻¹ (yOf rs) (yOf rs)⁻¹ = 0 := by
      rw [F_root_eq_anti] at hπF
      unfold F_laurent at hπF ⊢
      simp only [map_sub, map_mul, map_ofNat] at hπF
      rw [hinvA, hinvB] at hπF
      exact hπF
    obtain ⟨hden, hR0_mul, hX, hY⟩ :=
      hP2.2.2.2.1 p hp hp5 k (xOf rs) (yOf rs) hx0 hy0 (fun h => hx_ne1 h.1) hF0
    have hR0 : Polynomial.aeval (uOf rs) (R0_poly (ZMod p)) ≠ 0 := by
      rw [aeval_R0_poly (p := p)]
      exact hR0_mul
    exact ⟨hx0, hy0, hxN, hyN, hF0, hden, hR0, hX, hY⟩
  have hu_inj : Set.InjOn uOf ↑S₁ := by
    intro rs₁ h₁ rs₂ h₂ hu_eq
    have hX1 := (hS1_props rs₁ h₁).2.2.2.2.2.2.2.1
    have hY1 := (hS1_props rs₁ h₁).2.2.2.2.2.2.2.2
    have hX2 := (hS1_props rs₂ h₂).2.2.2.2.2.2.2.1
    have hY2 := (hS1_props rs₂ h₂).2.2.2.2.2.2.2.2
    have hx_eq : xOf rs₁ = xOf rs₂ := by rw [← hX1, hu_eq, hX2]
    have hy_eq : yOf rs₁ = yOf rs₂ := by rw [← hY1, hu_eq, hY2]
    have hA : (antiA rs₁ : ZMod (3 * n)) = (antiA rs₂ : ZMod (3 * n)) := by
      apply hπ_inj
      simpa only [xOf, ZMod.val_natCast_of_lt (antiA_lt rs₁),
        ZMod.val_natCast_of_lt (antiA_lt rs₂)] using hx_eq
    have hB_eq : (antiB rs₁ : ZMod (3 * n)) = (antiB rs₂ : ZMod (3 * n)) := by
      apply hπ_inj
      simpa only [yOf, ZMod.val_natCast_of_lt (antiB_lt rs₁),
        ZMod.val_natCast_of_lt (antiB_lt rs₂)] using hy_eq
    exact antiAB_zmod_injective n (Prod.ext hA hB_eq)
  have hS2_Qp : ∀ rs ∈ S₂, Polynomial.aeval (uOf rs) (Qp_mod p) = 0 := by
    intro rs hrs
    have hrs1 : rs ∈ S₁ := hS₂_sub hrs
    obtain ⟨-, -, -, -, -, -, hR0, hX, hY⟩ := hS1_props rs hrs1
    have hw2 : 2 ≤ wval v (F_root n ζi rs.1.1.val rs.1.2.val) := (Finset.mem_filter.mp hrs).2
    have hA_mod : (3 * n - antiA rs % (3 * n)) % (3 * n) = 3 * n - antiA rs := by
      rw [Nat.mod_eq_of_lt (antiA_lt rs), antiA_sub_mod]
    have hB_mod : (3 * n - antiB rs % (3 * n)) % (3 * n) = 3 * n - antiB rs := by
      rw [Nat.mod_eq_of_lt (antiB_lt rs), antiB_sub_mod]
    have hw2' : 2 ≤ wval v (F_laurent (ζi ^ antiA rs)
        (ζi ^ ((3 * n - antiA rs % (3 * n)) % (3 * n)))
        (ζi ^ antiB rs) (ζi ^ ((3 * n - antiB rs % (3 * n)) % (3 * n)))) := by
      rw [hA_mod, hB_mod, ← F_root_eq_anti]
      exact hw2
    exact aeval_Qp_mod_eq_zero_of_wval_ge_two p (3 * n) hp5 hpn v ι hζ
      (antiA rs) (antiB rs) (uOf rs) hR0 hX hY hw2'
  -- Now dispatch the 4 exhaustive branches!
  -- Branch 1: F_max < f
  by_cases hB1 : F_max < f
  · have hf_ge : 24 * Real.log 9 / ε ≤ (f : ℝ) :=
      hF_ge.trans (by exact_mod_cast hB1.le)
    have h12_le : 12 * Real.log 9 / (f : ℝ) ≤ ε := by
      rw [div_le_iff₀ hf_pos_R]
      have hmul : 24 * Real.log 9 ≤ (f : ℝ) * ε := (div_le_iff₀ hε).mp hf_ge
      linarith
    rw [hsum_S1]
    calc ∑ rs ∈ S₁, (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _rs ∈ S₁, ((2 * (n : ℝ)) / (f : ℝ) * Real.log 9) :=
          Finset.sum_le_sum (fun rs _ => hterm_f rs)
      _ = (S₁.card : ℝ) * ((2 * (n : ℝ)) / (f : ℝ) * Real.log 9) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (6 * (n : ℝ)) * ((2 * (n : ℝ)) / (f : ℝ) * Real.log 9) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hS1_card) (by positivity)
      _ = (12 * Real.log 9 / (f : ℝ)) * (n : ℝ) ^ 2 := by ring
      _ ≤ ε * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h12_le (sq_nonneg _)
  push Not at hB1
  -- Branch 2: f <= F_max and p <= θ * n
  by_cases hB2 : (p : ℝ) ≤ θ * (n : ℝ)
  · have hS2_card : S₂.card ≤ 6 * p := by
      have hinj2 : Set.InjOn uOf ↑S₂ := hu_inj.mono (Finset.coe_subset.mpr hS₂_sub)
      rw [← Finset.card_image_of_injOn hinj2]
      refine hP2.1 p hp5 (S₂.image uOf) ?_
      intro u hu
      obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hu
      exact ⟨(hS1_props rs (hS₂_sub hrs)).2.2.2.2.2.2.1, hS2_Qp rs hrs⟩
    have hlog_part : 6 * (n : ℝ) * Real.log (p : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      six_mul_n_mul_log_le hε hθ_pos hp.pos hB2 (hN0_log1.trans hn_R)
    have hS2_part : (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have hcard_R : (S₂.card : ℝ) ≤ 6 * (p : ℝ) := by exact_mod_cast hS2_card
      calc (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9)
          ≤ (6 * (p : ℝ)) * (2 * (n : ℝ) * Real.log 9) :=
            mul_le_mul_of_nonneg_right hcard_R (by positivity)
        _ ≤ (6 * (θ * (n : ℝ))) * (2 * (n : ℝ) * Real.log 9) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hB2 (by positivity)) (by positivity)
        _ = (ε / 2) * (n : ℝ) ^ 2 := by
            simp only [θ]
            field_simp [hL9_pos.ne']
            ring
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hsum_split, hlog_part, hS2_part, hε, hsq]
  push Not at hB2
  -- Now we have f <= F_max and θ * n < p.
  -- Branch 3 vs Branch 4: non-divisibility hypothesis for Clause 2 (Stepanov)
  by_cases hB3 : ∀ a ∈ Finset.Ico 1 L₁, ∀ c : ℤ, |c| ≤ (D₁ : ℕ) →
      ¬ ((p : ℤ) ∣ (a : ℤ) * ((3 * n : ℕ) : ℤ) + c)
  · -- Branch 3: Apply Clause 2 (Stepanov)
    have hL1_sq_lt_p : L₁ ^ 2 < p := by
      have h3 : (L₁ : ℝ) ^ 2 ≤ θ * (n : ℝ) := by
        have := (div_le_iff₀ hθ_pos).mp (hN0_L1sq.trans hn_R)
        linarith
      have h4 : ((L₁ ^ 2 : ℕ) : ℝ) < (p : ℝ) := by push_cast; linarith
      exact_mod_cast h4
    have hD1_lt : 2 ^ (L₁ - 1) * (2 * L₁ ^ 2 + 2) + L₁ < 3 * n := by
      rw [← hD1_eq]
      omega
    have hB3' : ∀ a ∈ Finset.Ico 1 L₁, ∀ c : ℤ, |c| ≤ (2 ^ (L₁ - 1) * (2 * L₁ ^ 2 + 2) : ℕ) →
        ¬ ((p : ℤ) ∣ (a : ℤ) * ((3 * n : ℕ) : ℤ) + c) := by
      rw [← hD1_eq]; exact hB3
    have hS1_step : S₁.card ≤ 16 * (3 * n) / L₁ + 16 := by
      rw [← Finset.card_image_of_injOn hu_inj]
      refine hP2.2.1 L₁ hL1_ge2 p (3 * n) hp5 hL1_sq_lt_p hD1_lt hB3' (S₁.image uOf) ?_
      intro u hu
      obtain ⟨rs, hrs, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨-, -, hxN, hyN, -, -, hR0, hX, hY⟩ := hS1_props rs hrs
      exact ⟨hR0, by rw [hX]; exact hxN, by rw [hY]; exact hyN⟩
    have hS1_R : (S₁.card : ℝ) ≤ 48 * (n : ℝ) / (L₁ : ℝ) + 16 := by
      have h1 : (S₁.card : ℝ) ≤ ((16 * (3 * n) / L₁ : ℕ) : ℝ) + 16 := by
        exact_mod_cast hS1_step
      have h2 : ((16 * (3 * n) / L₁ : ℕ) : ℝ) ≤ ((16 * (3 * n) : ℕ) : ℝ) / (L₁ : ℝ) :=
        Nat.cast_div_le
      have h3 : ((16 * (3 * n) : ℕ) : ℝ) = 48 * (n : ℝ) := by push_cast; ring
      rw [h3] at h2
      linarith
    have hterm_main : 96 * Real.log 9 / (L₁ : ℝ) ≤ ε / 2 := by
      rw [div_le_iff₀ hL1_pos]
      have hmul : 192 * Real.log 9 ≤ (L₁ : ℝ) * ε := (div_le_iff₀ hε).mp hL1_ge
      linarith
    have hterm_lin : 32 * Real.log 9 ≤ (ε / 2) * (n : ℝ) := by
      have hmul : 64 * Real.log 9 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).mp (hN0_lin3.trans hn_R)
      linarith
    rw [hsum_S1]
    calc ∑ rs ∈ S₁, (wval v (F_root n ζi rs.1.1.val rs.1.2.val) : ℝ) * Real.log (p : ℝ)
        ≤ ∑ _rs ∈ S₁, (2 * (n : ℝ) * Real.log 9) := Finset.sum_le_sum (fun rs _ => hterm_le rs)
      _ = (S₁.card : ℝ) * (2 * (n : ℝ) * Real.log 9) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (48 * (n : ℝ) / (L₁ : ℝ) + 16) * (2 * (n : ℝ) * Real.log 9) :=
          mul_le_mul_of_nonneg_right hS1_R (by positivity)
      _ = (96 * Real.log 9 / (L₁ : ℝ)) * (n : ℝ) ^ 2 + (32 * Real.log 9) * (n : ℝ) := by ring
      _ ≤ (ε / 2) * (n : ℝ) ^ 2 + ((ε / 2) * (n : ℝ)) * (n : ℝ) :=
          add_le_add (mul_le_mul_of_nonneg_right hterm_main (sq_nonneg _))
            (mul_le_mul_of_nonneg_right hterm_lin hn_pos_R.le)
      _ = ε * (n : ℝ) ^ 2 := by ring
  · -- Branch 4: Resonance p | a * (3 * n) + c
    push Not at hB3
    obtain ⟨a, ha_mem, c, hc_abs, hdvd_p⟩ := hB3
    obtain ⟨ha1, ha_lt⟩ := Finset.mem_Ico.mp ha_mem
    have hD1_lt_3n : D₁ < 3 * n := by
      have : D₁ + L₁ + 1 ≤ n := hN0_D1.trans hn
      omega
    have hM_D_lt : M_max ^ F_max + D₁ ^ F_max < 3 * n := by
      have : M_max ^ F_max + D₁ ^ F_max + 1 ≤ n := hN0_MD.trans hn
      omega
    obtain ⟨m, hm_pos, hm_le, hc_eq, hrel, hp_le_C2'⟩ :=
      branch4_resonance_params hε hn_pos hp.pos hf_pos hB1 hD1_ge1 hM_ge1
        hD1_lt_3n hM_D_lt hM_gt hB2 hp_pow_f ha1 ha_lt c hc_abs hdvd_p
    have hp_le_C2 : (p : ℝ) ≤ C₂ * (n : ℝ) := hp_le_C2'
    -- Check threshold for Clause 3 (Mit'kin)
    have hp_L2 : 2 ^ L₂ * (5 * L₂ ^ 2 + 6) < p := by
      have h3 : ((2 ^ L₂ * (5 * L₂ ^ 2 + 6) : ℕ) : ℝ) ≤ θ * (n : ℝ) := by
        have h := (div_le_iff₀ hθ_pos).mp (hN0_L2p.trans hn_R)
        linarith only [h]
      exact_mod_cast (h3.trans_lt hB2)
    -- Apply branch4_S2_card_le
    have hS2_card : S₂.card ≤ 16 * p / L₂ + 16 + 12 * M_max ^ 2 := by
      refine branch4_S2_card_le hP2 hp5 hL2_ge2 hp_L2 hm_pos hm_le c hc_eq hrel
        S₂ xOf yOf uOf (hu_inj.mono (Finset.coe_subset.mpr hS₂_sub)) ?_
      intro rs hrs
      obtain ⟨hx0, hy0, hxN, hyN, hF0, hden, hR0, hX, hY⟩ := hS1_props rs (hS₂_sub hrs)
      exact ⟨hx0, hy0, hxN, hyN, hF0, hden, rfl, hR0, hX, hY, hS2_Qp rs hrs⟩
    -- Combine the three bounds in Branch 4
    have hpart1 : 6 * (n : ℝ) * Real.log (p : ℝ) ≤ (ε / 4) * (n : ℝ) ^ 2 :=
      six_mul_n_mul_log_le hε hC2_pos hp.pos hp_le_C2 (hN0_log2.trans hn_R)
    have hS2_R : (S₂.card : ℝ) ≤ 16 * (p : ℝ) / (L₂ : ℝ) + (16 + 12 * (M_max : ℝ) ^ 2) := by
      have h1 : (S₂.card : ℝ) ≤ ((16 * p / L₂ : ℕ) : ℝ) + 16 + 12 * (M_max : ℝ) ^ 2 := by
        exact_mod_cast hS2_card
      have h2 : ((16 * p / L₂ : ℕ) : ℝ) ≤ ((16 * p : ℕ) : ℝ) / (L₂ : ℝ) := Nat.cast_div_le
      push_cast at h2
      linarith only [h1, h2]
    have hpart2 : (16 * (p : ℝ) / (L₂ : ℝ)) * (2 * (n : ℝ) * Real.log 9) ≤ (ε / 4) * (n : ℝ) ^ 2 := by
      have hfrac : 96 * ((L₁ : ℝ) + 1) * Real.log 9 / (L₂ : ℝ) ≤ ε / 4 := by
        rw [div_le_iff₀ hL2_pos]
        have hmul : 384 * ((L₁ : ℝ) + 1) * Real.log 9 ≤ (L₂ : ℝ) * ε := (div_le_iff₀ hε).mp hL2_ge
        linarith only [hmul]
      calc (16 * (p : ℝ) / (L₂ : ℝ)) * (2 * (n : ℝ) * Real.log 9)
          ≤ (16 * (C₂ * (n : ℝ)) / (L₂ : ℝ)) * (2 * (n : ℝ) * Real.log 9) :=
            mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right
                (mul_le_mul_of_nonneg_left hp_le_C2 (by positivity)) hL2_pos.le)
              (by positivity)
        _ = (96 * ((L₁ : ℝ) + 1) * Real.log 9 / (L₂ : ℝ)) * (n : ℝ) ^ 2 := by
            simp only [C₂]; ring
        _ ≤ (ε / 4) * (n : ℝ) ^ 2 := mul_le_mul_of_nonneg_right hfrac (sq_nonneg _)
    have hpart3 : (16 + 12 * (M_max : ℝ) ^ 2) * (2 * (n : ℝ) * Real.log 9) ≤
        (ε / 4) * (n : ℝ) ^ 2 := by
      have hmul : 8 * (16 + 12 * (M_max : ℝ) ^ 2) * Real.log 9 ≤ (n : ℝ) * ε :=
        (div_le_iff₀ hε).mp (hN0_lin4.trans hn_R)
      have hcoeff : (16 + 12 * (M_max : ℝ) ^ 2) * (2 * Real.log 9) ≤ (ε / 4) * (n : ℝ) := by
        linarith only [hmul]
      calc (16 + 12 * (M_max : ℝ) ^ 2) * (2 * (n : ℝ) * Real.log 9)
          = ((16 + 12 * (M_max : ℝ) ^ 2) * (2 * Real.log 9)) * (n : ℝ) := by ring
        _ ≤ ((ε / 4) * (n : ℝ)) * (n : ℝ) := mul_le_mul_of_nonneg_right hcoeff hn_pos_R.le
        _ = (ε / 4) * (n : ℝ) ^ 2 := by ring
    have hS2_total : (S₂.card : ℝ) * (2 * (n : ℝ) * Real.log 9) ≤ (ε / 2) * (n : ℝ) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right hS2_R (by positivity : (0 : ℝ) ≤ 2 * (n : ℝ) * Real.log 9)
      rw [add_mul] at hmul
      linarith only [hmul, hpart2, hpart3]
    have hsq : (0 : ℝ) ≤ (n : ℝ) ^ 2 := sq_nonneg _
    nlinarith only [hsum_split, hpart1, hS2_total, hε, hsq]

end OMA_A351888.Part3C
end Mod_Part3C

section Mod_Part1B
open scoped BigOperators
open Polynomial Finset
namespace OMA_A351888.Part1B

instance instIsCyclotomicExtensionCyclotomicFieldRat (m : ℕ) :
    IsCyclotomicExtension {m} ℚ (CyclotomicField m ℚ) where
  exists_isPrimitiveRoot :=
    (CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := m) (K := ℚ)).exists_isPrimitiveRoot
  adjoin_roots x :=
    Algebra.adjoin_induction (fun _ hy => Algebra.subset_adjoin hy)
      (fun r => by
        rw [show (@algebraMap ℚ (CyclotomicField m ℚ) _ _ (CyclotomicField.algebra m ℚ) r) =
            algebraMap ℚ (CyclotomicField m ℚ) r by rw [← Rat.cast_id r, map_ratCast, map_ratCast]]
        exact Subalgebra.algebraMap_mem _ r)
      (fun _ _ _ _ ha hb => add_mem ha hb) (fun _ _ _ _ ha hb => mul_mem ha hb)
      ((CyclotomicField.instIsCyclotomicExtensionSingletonNatSetOfCharZero (n := m) (K := ℚ)).adjoin_roots x)

section RootUtils
variable {F : Type*} [Field F]

lemma nz_p {ζ : F} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) : ζ ≠ 0 :=
  fun h0 => zero_ne_one (by rwa [h0, zero_pow hm.ne'] at hζ)
lemma zp1 {ζ : F} {m : ℕ} (hζ : ζ ^ m = 1) {a : ℤ} (h : (m : ℤ) ∣ a) : ζ ^ a = 1 := by
  rcases h with ⟨k, rfl⟩; rw [zpow_mul, zpow_natCast, hζ, one_zpow]
lemma zp_sub {ζ : F} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) {a b : ℤ} (h : (m : ℤ) ∣ (a - b)) : ζ ^ a = ζ ^ b := by
  have h1 := zp1 hζ h; rw [zpow_sub₀ (nz_p hm hζ)] at h1; exact eq_of_div_eq_one h1
lemma pm_zp {ζ : F} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) (k : ℕ) (z : ℤ) (h : (m : ℤ) ∣ (k : ℤ) - z) :
    ζ ^ (k % m) = ζ ^ z := by
  rw [← zpow_natCast]; apply zp_sub hm hζ; rcases h with ⟨t, ht⟩
  have hd : ((k % m : ℕ) : ℤ) + (m : ℤ) * ((k / m : ℕ) : ℤ) = (k : ℤ) := by exact_mod_cast Nat.mod_add_div k m
  exact ⟨t - (k / m : ℕ), by linarith⟩
lemma psm_inv {ζ : F} {m : ℕ} (hm : 0 < m) (hζ : ζ ^ m = 1) {a : ℕ} (ha : a ≤ m) : ζ ^ ((m - a) % m) = (ζ ^ a)⁻¹ := by
  rw [← zpow_natCast (n := a), ← zpow_neg]; exact pm_zp hm hζ (m - a) (-(a : ℤ)) ⟨1, by rw [Nat.cast_sub ha]; ring⟩

lemma gs_zp {ζ : F} {m : ℕ} (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (A : ℤ) :
    ∑ p : Fin m, ζ ^ (A * (p.val : ℤ)) = if (m : ℤ) ∣ A then (m : F) else 0 := by
  simp_rw [zpow_mul, zpow_natCast, Fin.sum_univ_eq_sum_range]
  split_ifs with h
  · simp [zp1 hζ.pow_eq_one h]
  · have hne : ζ ^ A ≠ 1 := fun e => by
      have hm0 : (0 : ℤ) < m := Int.natCast_pos.mpr hm
      have hnn := Int.emod_nonneg A hm0.ne'; have hlt := Int.emod_lt_of_pos A hm0
      rw [show ζ ^ A = ζ ^ (A % (m : ℤ)).toNat by
        rw [← zpow_natCast, Int.toNat_of_nonneg hnn]
        exact zp_sub hm hζ.pow_eq_one ⟨A / m, by linarith [Int.mul_ediv_add_emod A m]⟩] at e
      have hz := Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ e) (by omega)
      exact h (Int.dvd_of_emod_eq_zero (by omega))
    have h0 : (∑ i ∈ range m, (ζ ^ A) ^ i) * (ζ ^ A - 1) = 0 := by
      rw [geom_sum_mul, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ.pow_eq_one, one_zpow, sub_self]
    exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr hne)

lemma ip_div {ζ : F} {d m : ℕ} (hd : 0 < d) (hζ : IsPrimitiveRoot ζ (d * m)) : IsPrimitiveRoot (ζ ^ d) m := by
  rw [IsPrimitiveRoot.iff_def]
  exact ⟨by rw [← pow_mul]; exact hζ.pow_eq_one, fun l hl =>
    (Nat.mul_dvd_mul_iff_left hd).mp (hζ.dvd_of_pow_eq_one _ (by rwa [← pow_mul] at hl))⟩

lemma p1s {m : ℕ} (hm : 0 < m) {ω : F} (hω : IsPrimitiveRoot ω m) : ∏ j ∈ Ico 1 m, (1 - ω ^ j) = (m : F) := by
  set P := ∏ j ∈ range m, (X - C (ω ^ j))
  have hpr : P = X ^ m - 1 := by
    have hd1 : P.natDegree = m := by
      rw [natDegree_prod_of_monic _ _ (fun _ _ => monic_X_sub_C _)]; simp_rw [natDegree_X_sub_C]; simp
    have hdvd : P ∣ (X ^ m - 1) := prod_dvd_of_coprime
      (fun i hi j hj hij => by
        have hs : ω ^ j - ω ^ i ≠ 0 := sub_ne_zero.mpr (fun e => hij (hω.injOn_pow hi hj e.symm))
        refine ⟨C (ω ^ j - ω ^ i)⁻¹, -C (ω ^ j - ω ^ i)⁻¹, ?_⟩
        rw [show C (ω ^ j - ω ^ i)⁻¹ * (X - C (ω ^ i)) + -C (ω ^ j - ω ^ i)⁻¹ * (X - C (ω ^ j)) =
          C ((ω ^ j - ω ^ i)⁻¹ * (ω ^ j - ω ^ i)) by rw [map_mul, map_sub]; ring, inv_mul_cancel₀ hs, map_one])
      (fun j _ => by rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one, one_pow, sub_self])
    exact (eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _)
      (monic_X_pow_sub_C 1 hm.ne') hdvd (by rw [hd1, show (X ^ m - 1 : Polynomial F).natDegree = m by rw [← map_one C, natDegree_X_pow_sub_C]])).symm
  have h1 : (X - 1 : Polynomial F) * ∏ j ∈ Ico 1 m, (X - C (ω ^ j)) = (X - 1) * ∑ j ∈ range m, X ^ j := by
    rw [show (X - 1 : Polynomial F) * ∑ j ∈ range m, X ^ j = X ^ m - 1 by rw [mul_comm, geom_sum_mul], ← hpr]
    dsimp only [P]; rw [show range m = insert 0 (Ico 1 m) by ext j; simp; omega, prod_insert (by simp)]; simp
  simpa [eval_prod, eval_finsetSum] using congr_arg (eval 1) (mul_left_cancel₀ (X_sub_C_ne_zero 1) h1)

lemma ii_p {z : F} {m : ℕ} (hm : 0 < m) (hz : z ^ m = 1) : IsIntegral ℤ z :=
  ⟨X ^ m - 1, monic_X_pow_sub_C 1 hm.ne', by simp [hz]⟩

lemma Fr_zp {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) {r s : ℕ} (hr : r ≤ 3 * n) :
    F_root n ζ r s = 6 - ζ ^ (2 * (r : ℤ) + s) - ζ ^ (-(2 * (r : ℤ) + s)) -
      ζ ^ ((s : ℤ) - r) - ζ ^ (-((s : ℤ) - r)) - ζ ^ ((r : ℤ) + 2 * s) - ζ ^ (-((r : ℤ) + 2 * s)) := by
  have hm : 0 < 3 * n := by omega
  have hne := nz_p hm hζ; unfold F_root F_laurent; dsimp only
  set a := (2 * r + s) % (3 * n); set b := (3 * n + s - r) % (3 * n)
  have ha1 : ζ ^ a = ζ ^ (2 * (r : ℤ) + s) := pm_zp hm hζ _ _ ⟨0, by push_cast; ring⟩
  have hb1 : ζ ^ b = ζ ^ ((s : ℤ) - r) := pm_zp hm hζ _ _ ⟨1, by rw [Nat.cast_sub (by omega)]; push_cast; ring⟩
  rw [psm_inv hm hζ (Nat.mod_lt _ hm).le, psm_inv hm hζ (Nat.mod_lt _ hm).le, ha1, hb1, ← zpow_neg, ← zpow_neg,
    ← zpow_add₀ hne, ← zpow_add₀ hne,
    show (2 * (r : ℤ) + s) + ((s : ℤ) - r) = (r : ℤ) + 2 * s by ring,
    show -(2 * (r : ℤ) + s) + -((s : ℤ) - r) = -((r : ℤ) + 2 * s) by ring]

lemma Fr_swap {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) {r s : ℕ} (hr : r ≤ 3 * n) (hs : s ≤ 3 * n) :
    F_root n ζ s r = F_root n ζ r s := by rw [Fr_zp hn hζ hs, Fr_zp hn hζ hr]; ring_nf

end RootUtils

abbrev DIdx (n : ℕ) := {r : Fin n // 1 ≤ r.val ∧ 2 * r.val ≤ n - 1}
abbrev SIdx (n : ℕ) := DIdx n ⊕ AntiIdx n
def d2t {n : ℕ} (d : DIdx n) : TriIdx n := ⟨(d.1, d.1), d.2.1, d.2.1, by dsimp; omega⟩
def a2t {n : ℕ} (u : AntiIdx n) : TriIdx n := ⟨u.1, u.2.1, by omega, by omega⟩
def sTri {n : ℕ} (x : TriIdx n) : TriIdx n := ⟨(x.1.2, x.1.1), x.2.2.1, x.2.1, by dsimp; omega⟩
lemma sTri_inv {n : ℕ} (x : TriIdx n) : sTri (sTri x) = x := by ext <;> rfl
lemma sTri_d {n : ℕ} (d : DIdx n) : sTri (d2t d) = d2t d := by ext <;> rfl

def tEq (n : ℕ) : TriIdx n ≃ SIdx n ⊕ AntiIdx n where
  toFun x :=
    if h1 : x.1.1.val = x.1.2.val then Sum.inl (Sum.inl ⟨x.1.1, x.2.1, by omega⟩)
    else if h2 : x.1.1.val < x.1.2.val then Sum.inl (Sum.inr ⟨x.1, x.2.1, h2, by omega⟩)
    else Sum.inr ⟨(x.1.2, x.1.1), x.2.2.1, by dsimp; omega, by dsimp; omega⟩
  invFun | Sum.inl (Sum.inl d) => d2t d | Sum.inl (Sum.inr u) => a2t u | Sum.inr u => sTri (a2t u)
  left_inv x := by
    by_cases h1 : x.1.1.val = x.1.2.val
    · simp only [dif_pos h1]; ext; exacts [rfl, h1]
    · simp only [dif_neg h1]; by_cases h2 : x.1.1.val < x.1.2.val <;> (simp only [h2, ↓reduceDIte]; ext <;> rfl)
  right_inv y := by
    rcases y with (d | u) | u
    · simp [d2t]
    · simp only [a2t, ne_of_lt u.2.2.1, ↓reduceDIte, u.2.2.1]
    · simp only [sTri, a2t, ne_of_gt u.2.2.1, ↓reduceDIte, not_lt.mpr u.2.2.1.le]

def Pm (n : ℕ) (R : Type*) [CommRing R] : Matrix (SIdx n ⊕ AntiIdx n) (SIdx n ⊕ AntiIdx n) R
  | Sum.inl (Sum.inl d), Sum.inl (Sum.inl d') => if d = d' then 1 else 0
  | Sum.inl (Sum.inr u), Sum.inl (Sum.inr u') => if u = u' then 1 else 0
  | Sum.inr u, Sum.inl (Sum.inr u') => if u = u' then 1 else 0
  | Sum.inl (Sum.inr u), Sum.inr u' => if u = u' then 1 else 0
  | Sum.inr u, Sum.inr u' => if u = u' then -1 else 0
  | _, _ => 0

noncomputable def Qm (n : ℕ) (K : Type*) [Field K] : Matrix (SIdx n ⊕ AntiIdx n) (SIdx n ⊕ AntiIdx n) K
  | Sum.inl (Sum.inl d), Sum.inl (Sum.inl d') => if d = d' then 1 else 0
  | Sum.inl (Sum.inr u), Sum.inl (Sum.inr u') => if u = u' then (2 : K)⁻¹ else 0
  | Sum.inl (Sum.inr u), Sum.inr u' => if u = u' then (2 : K)⁻¹ else 0
  | Sum.inr u, Sum.inl (Sum.inr u') => if u = u' then (2 : K)⁻¹ else 0
  | Sum.inr u, Sum.inr u' => if u = u' then -(2 : K)⁻¹ else 0
  | _, _ => 0

lemma Q_mul_P (n : ℕ) (K : Type*) [Field K] [CharZero K] : Qm n K * Pm n K = 1 := by
  have hh : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp; ring
  ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with (_ | _) | _ <;> rcases j with (_ | _) | _ <;> simp [Qm, Pm, Matrix.one_apply] <;> split_ifs <;> simp [hh]

lemma P_mul_Q (n : ℕ) (K : Type*) [Field K] [CharZero K] : Pm n K * Qm n K = 1 := by
  have hh : (2 : K)⁻¹ + (2 : K)⁻¹ = 1 := by field_simp; ring
  ext i j; rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type]
  rcases i with (_ | _) | _ <;> rcases j with (_ | _) | _ <;> simp [Qm, Pm, Matrix.one_apply] <;> split_ifs <;> simp [hh]

def Ms {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (TriIdx n) (TriIdx n) R) : Matrix (SIdx n) (SIdx n) R
  | Sum.inl d', Sum.inl d => M (d2t d') (d2t d)
  | Sum.inl d', Sum.inr u => M (d2t d') (a2t u) + M (d2t d') (sTri (a2t u))
  | Sum.inr u', Sum.inl d => M (a2t u') (d2t d)
  | Sum.inr u', Sum.inr u => M (a2t u') (a2t u) + M (a2t u') (sTri (a2t u))

def Ma {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (TriIdx n) (TriIdx n) R) : Matrix (AntiIdx n) (AntiIdx n) R :=
  fun u' u => M (a2t u') (a2t u) - M (a2t u') (sTri (a2t u))

lemma reidx_P {n : ℕ} {R : Type*} [CommRing R] (M : Matrix (TriIdx n) (TriIdx n) R)
    (hM : ∀ x y, M (sTri x) (sTri y) = M x y) :
    M.reindex (tEq n) (tEq n) * Pm n R = Pm n R * Matrix.fromBlocks (Ms M) 0 0 (Ma M) := by
  ext i j
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 : ∀ d, (tEq n).symm (Sum.inl (Sum.inl d)) = d2t d := fun _ => rfl
  have h2 : ∀ u, (tEq n).symm (Sum.inl (Sum.inr u)) = a2t u := fun _ => rfl
  have h3 : ∀ u, (tEq n).symm (Sum.inr u) = sTri (a2t u) := fun _ => rfl
  rcases i with (d' | u') | u' <;> rcases j with (d | u) | u <;>
    simp only [Pm, Ms, Ma, Matrix.reindex_apply, Matrix.submatrix_apply, h1, h2, h3,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, ite_mul, mul_ite, one_mul, mul_one, zero_mul, mul_zero, neg_mul, mul_neg,
      sum_ite_eq, sum_ite_eq', mem_univ, ↓reduceIte, sum_const_zero, add_zero, zero_add]
  · have := hM (d2t d') (a2t u); rw [sTri_d] at this; rw [this, add_neg_cancel]
  · ring
  · have := hM (a2t u') (d2t d); rwa [sTri_d] at this
  · have ha := hM (a2t u') (a2t u); have hb := hM (a2t u') (sTri (a2t u)); rw [sTri_inv] at hb; rw [ha, hb, add_comm]
  · have ha := hM (a2t u') (a2t u); have hb := hM (a2t u') (sTri (a2t u)); rw [sTri_inv] at hb; rw [ha, hb]; ring

lemma Q_reidx_P {n : ℕ} {K : Type*} [Field K] [CharZero K] (M : Matrix (TriIdx n) (TriIdx n) K)
    (hM : ∀ x y, M (sTri x) (sTri y) = M x y) :
    Qm n K * M.reindex (tEq n) (tEq n) * Pm n K = Matrix.fromBlocks (Ms M) 0 0 (Ma M) := by
  rw [Matrix.mul_assoc, reidx_P M hM, ← Matrix.mul_assoc, Q_mul_P, Matrix.one_mul]

lemma det_blk {n : ℕ} {K : Type*} [Field K] [CharZero K] (M : Matrix (TriIdx n) (TriIdx n) K)
    (hM : ∀ x y, M (sTri x) (sTri y) = M x y) : M.det = (Ms M).det * (Ma M).det := by
  have hc := congr_arg Matrix.det (Q_reidx_P M hM)
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fromBlocks_zero₂₁, Matrix.det_reindex_self] at hc
  have hQP : (Qm n K).det * (Pm n K).det = 1 := by rw [← Matrix.det_mul, Q_mul_P, Matrix.det_one]
  linear_combination hc - M.det * hQP

lemma det_blk_Z {n : ℕ} (M : Matrix (TriIdx n) (TriIdx n) ℤ) (hM : ∀ x y, M (sTri x) (sTri y) = M x y) :
    M.det = (Ms M).det * (Ma M).det := by
  apply Int.cast_injective (α := ℚ); rw [Int.cast_mul]
  have h1 : ((M.det : ℤ) : ℚ) = (M.map (Int.cast : ℤ → ℚ)).det := RingHom.map_det (Int.castRingHom ℚ) M
  have h2 : (((Ms M).det : ℤ) : ℚ) = ((Ms M).map (Int.cast : ℤ → ℚ)).det := RingHom.map_det (Int.castRingHom ℚ) _
  have h3 : (((Ma M).det : ℤ) : ℚ) = ((Ma M).map (Int.cast : ℤ → ℚ)).det := RingHom.map_det (Int.castRingHom ℚ) _
  have hs : Ms (M.map (Int.cast : ℤ → ℚ)) = (Ms M).map (Int.cast : ℤ → ℚ) := by
    ext i j; rcases i with _ | _ <;> rcases j with _ | _ <;> simp [Ms]
  have ha : Ma (M.map (Int.cast : ℤ → ℚ)) = (Ma M).map (Int.cast : ℤ → ℚ) := by ext i j; simp [Ma]
  rw [h1, h2, h3, ← hs, ← ha]; exact det_blk _ (fun x y => by simp [hM x y])

lemma LD_sig (n : ℕ) (x y : TriIdx n) : L_D n (sTri x) (sTri y) = L_D n x y := by
  unfold L_D sTri; dsimp only
  set a : ℤ := (y.1.1.val : ℤ) - x.1.1.val; set b : ℤ := (y.1.2.val : ℤ) - x.1.2.val
  split_ifs <;> first | rfl | (exfalso; tauto)

def oS : Fin 6 → ℤ | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1 | 4 => 1 | 5 => -1
def oA (r s : ℤ) : Fin 6 → ℤ | 0 => 2*r+s | 1 => s-r | 2 => 2*r+s | 3 => -r-2*s | 4 => s-r | 5 => -r-2*s
def oB (r s : ℤ) : Fin 6 → ℤ | 0 => r+2*s | 1 => r+2*s | 2 => r-s | 3 => r-s | 4 => -2*r-s | 5 => -2*r-s
lemma oS_sq (k : Fin 6) : oS k * oS k = 1 := by fin_cases k <;> rfl
lemma dvd3_o (r s : ℤ) (k : Fin 6) : (3 : ℤ) ∣ (oA r s k + oB r s k) := by
  fin_cases k <;> simp only [oA, oB]
  exacts [⟨r+s, by ring⟩, ⟨s, by ring⟩, ⟨r, by ring⟩, ⟨-s, by ring⟩, ⟨-r, by ring⟩, ⟨-r-s, by ring⟩]

def psi {F : Type*} [Field F] (ζ : F) (r s p q : ℤ) : F :=
  ∑ k : Fin 6, (oS k : F) * ζ ^ (oA r s k * p + oB r s k * q)

section WeylEig
variable {F : Type*} [Field F]

lemma p_0l (ζ : F) (r s q : ℤ) : psi ζ r s 0 q = 0 := by simp [psi, Fin.sum_univ_six, oS, oA, oB]
lemma p_0r (ζ : F) (r s p : ℤ) : psi ζ r s p 0 = 0 := by simp [psi, Fin.sum_univ_six, oS, oA, oB]

lemma p_dg {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p : ℤ) : psi ζ r s p ((n : ℤ) - p) = 0 := by
  have hm : 0 < 3 * n := by omega
  simp only [psi, Fin.sum_univ_six, oS, oA, oB]
  rw [zp_sub hm hζ (a := (2*r+s)*p + (r+2*s)*((n:ℤ)-p)) (b := (-r-2*s)*p + (-2*r-s)*((n:ℤ)-p)) ⟨r+s, by push_cast; ring⟩,
      zp_sub hm hζ (a := (s-r)*p + (r+2*s)*((n:ℤ)-p)) (b := (-r-2*s)*p + (r-s)*((n:ℤ)-p)) ⟨s, by push_cast; ring⟩,
      zp_sub hm hζ (a := (2*r+s)*p + (r-s)*((n:ℤ)-p)) (b := (s-r)*p + (-2*r-s)*((n:ℤ)-p)) ⟨r, by push_cast; ring⟩]
  norm_num; ring

lemma p_sw (ζ : F) (r s p q : ℤ) : psi ζ r s q p = psi ζ s r p q := by
  simp only [psi, Fin.sum_univ_six, oS, oA, oB]; ring_nf

lemma p_sl {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p q : ℤ) :
    psi ζ r s (p + n) q = ζ ^ ((s - r) * n) * psi ζ r s p q := by
  have hm : 0 < 3 * n := by omega
  rw [psi, psi, mul_sum]; refine sum_congr rfl fun k _ => ?_
  rw [← mul_assoc, mul_comm (ζ ^ ((s - r) * n)), mul_assoc, ← zpow_add₀ (nz_p hm hζ)]
  congr 1; apply zp_sub hm hζ; fin_cases k <;> simp only [oA, oB]
  exacts [⟨r, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩, ⟨r, by push_cast; ring⟩,
          ⟨-s, by push_cast; ring⟩, ⟨0, by push_cast; ring⟩, ⟨-s, by push_cast; ring⟩]

lemma p_sr {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p q : ℤ) :
    psi ζ r s p (q + n) = ζ ^ ((r - s) * n) * psi ζ r s p q := by
  rw [← p_sw ζ s r p (q + n), p_sl hn hζ, p_sw]

lemma p_3n {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p q : ℤ) : psi ζ r s (p + 3 * n) q = psi ζ r s p q :=
  sum_congr rfl fun k _ => congr_arg _ (zp_sub (by omega) hζ ⟨oA r s k, by push_cast; ring⟩)

lemma p_sd {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p q : ℤ) : psi ζ r s (p + n) (q + n) = psi ζ r s p q :=
  sum_congr rfl fun k _ => congr_arg _ (zp_sub (by omega) hζ (by
    rcases dvd3_o r s k with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h1 : oA r s k * (p + n) + oB r s k * (q + n) - (oA r s k * p + oB r s k * q) = (oA r s k + oB r s k) * n := by ring
    rw [h1, hc]; push_cast; ring))

lemma p_r1 (ζ : F) (r s p q : ℤ) : psi ζ r s (-p) (p + q) = -psi ζ r s p q := by
  simp only [psi, Fin.sum_univ_six, oS, oA, oB]; ring_nf
lemma p_r2 (ζ : F) (r s p q : ℤ) : psi ζ r s (p + q) (-q) = -psi ζ r s p q := by
  rw [← p_sw ζ s r (p + q) (-q), add_comm p q, p_r1, p_sw]

lemma p_0dl {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s q : ℤ) (c : ℕ) : psi ζ r s ((c : ℤ) * n) q = 0 := by
  induction c with
  | zero => simp [p_0l]
  | succ c ih => rw [show (((c + 1 : ℕ) : ℤ) * n) = (c : ℤ) * n + n by push_cast; ring, p_sl hn hζ, ih, mul_zero]

lemma p_0ms {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s p : ℤ) (c : ℕ) : psi ζ r s p ((c : ℤ) * n - p) = 0 := by
  induction c with
  | zero =>
    simp only [Nat.cast_zero, zero_mul, zero_sub]
    have h := p_dg hn hζ r s p; rw [show (n : ℤ) - p = (-p) + n by ring, p_sr hn hζ] at h
    exact (mul_eq_zero.mp h).resolve_left (zpow_ne_zero _ (nz_p (by omega) hζ))
  | succ c ih => rw [show (((c + 1 : ℕ) : ℤ) * n - p) = ((c : ℤ) * n - p) + n by push_cast; ring, p_sr hn hζ, ih, mul_zero]

lemma p_lap {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) {r s : ℕ} (hr : r ≤ 3 * n) (p q : ℤ) :
    6 * psi ζ r s p q - psi ζ r s (p + 1) q - psi ζ r s (p - 1) q - psi ζ r s p (q + 1) -
      psi ζ r s p (q - 1) - psi ζ r s (p + 1) (q - 1) - psi ζ r s (p - 1) (q + 1) = F_root n ζ r s * psi ζ r s p q := by
  have hne := nz_p (by omega : 0 < 3 * n) hζ
  rw [Fr_zp hn hζ hr]; simp only [psi, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun k _ => ?_
  set a := oA (r : ℤ) s k; set b := oB (r : ℤ) s k; set e := a * p + b * q
  have hsh : ∀ c d : ℤ, ζ ^ (a * (p + c) + b * (q + d)) = ζ ^ (a * c + b * d) * ζ ^ e :=
    fun c d => by rw [← zpow_add₀ hne]; congr 1; ring
  have h1 := hsh 1 0; have h2 := hsh (-1) 0; have h3 := hsh 0 1
  have h4 := hsh 0 (-1); have h5 := hsh 1 (-1); have h6 := hsh (-1) 1
  simp only [mul_one, mul_zero, add_zero, zero_add, mul_neg, ← sub_eq_add_neg, zero_sub, neg_add_eq_sub] at h1 h2 h3 h4 h5 h6
  set sk : F := (oS k : F); set ze := ζ ^ e
  rw [h1, h2, h3, h4, h5, h6, show 6 * (sk * ze) - sk * (ζ ^ a * ze) - sk * (ζ ^ (-a) * ze) - sk * (ζ ^ b * ze) -
    sk * (ζ ^ (-b) * ze) - sk * (ζ ^ (a - b) * ze) - sk * (ζ ^ (b - a) * ze) =
    (6 - ζ ^ a - ζ ^ (-a) - ζ ^ b - ζ ^ (-b) - ζ ^ (a - b) - ζ ^ (b - a)) * (sk * ze) by ring]
  congr 1; fin_cases k <;> simp only [a, b, oA, oB] <;> ring_nf

lemma sum_nbr {n : ℕ} (g : ℤ → ℤ → F) (h0l : ∀ q, g 0 q = 0) (h0r : ∀ p, g p 0 = 0) (hd : ∀ p, g p ((n : ℤ) - p) = 0)
    (u : TriIdx n) (dp dq : ℤ) (hoff : (dp = 0 ∧ dq = 0) ∨ (dp = 1 ∧ dq = 0) ∨ (dp = -1 ∧ dq = 0) ∨
      (dp = 0 ∧ dq = 1) ∨ (dp = 0 ∧ dq = -1) ∨ (dp = 1 ∧ dq = -1) ∨ (dp = -1 ∧ dq = 1)) :
    (∑ v : TriIdx n, if (v.1.1.val : ℤ) - u.1.1.val = dp ∧ (v.1.2.val : ℤ) - u.1.2.val = dq
      then g v.1.1.val v.1.2.val else 0) = g (u.1.1.val + dp) (u.1.2.val + dq) := by
  set p : ℤ := (u.1.1.val : ℤ); set q : ℤ := (u.1.2.val : ℤ)
  have := u.2; have : 1 ≤ n := by omega
  by_cases hin : 1 ≤ p + dp ∧ 1 ≤ q + dq ∧ (p + dp) + (q + dq) ≤ (n : ℤ) - 1
  · let v0 : TriIdx n := ⟨(⟨(p + dp).toNat, by omega⟩, ⟨(q + dq).toNat, by omega⟩), by dsimp; omega, by dsimp; omega, by dsimp; omega⟩
    rw [sum_eq_single v0]
    · rw [show (v0.1.1.val : ℤ) = p + dp by dsimp [v0]; omega, show (v0.1.2.val : ℤ) = q + dq by dsimp [v0]; omega, if_pos ⟨by ring, by ring⟩]
    · intro v _ hne; rw [if_neg]; rintro ⟨_, _⟩; exact hne (by ext <;> (dsimp [v0]; omega))
    · intro h; exact absurd (mem_univ v0) h
  · rw [sum_eq_zero]
    · symm; rcases (show p + dp = 0 ∨ q + dq = 0 ∨ (p + dp) + (q + dq) = n by omega) with h0 | h0 | h0
      · rw [h0]; exact h0l _
      · rw [h0]; exact h0r _
      · rw [show q + dq = n - (p + dp) by linarith]; exact hd _
    · intro v _; rw [if_neg]; rintro ⟨_, _⟩; apply hin; have := v.2; omega

lemma LD_vec {n : ℕ} (g : ℤ → ℤ → F) (h0l : ∀ q, g 0 q = 0) (h0r : ∀ p, g p 0 = 0) (hd : ∀ p, g p ((n : ℤ) - p) = 0) (u : TriIdx n) :
    (∑ v : TriIdx n, ((L_D n u v : ℤ) : F) * g v.1.1.val v.1.2.val) =
      6 * g u.1.1.val u.1.2.val - g (u.1.1.val + 1) u.1.2.val - g (u.1.1.val - 1) u.1.2.val -
      g u.1.1.val (u.1.2.val + 1) - g u.1.1.val (u.1.2.val - 1) - g (u.1.1.val + 1) (u.1.2.val - 1) - g (u.1.1.val - 1) (u.1.2.val + 1) := by
  let I (dp dq : ℤ) (v : TriIdx n) : F :=
    if (v.1.1.val : ℤ) - u.1.1.val = dp ∧ (v.1.2.val : ℤ) - u.1.2.val = dq then g v.1.1.val v.1.2.val else 0
  have hpt : ∀ v : TriIdx n, ((L_D n u v : ℤ) : F) * g v.1.1.val v.1.2.val =
      6 * I 0 0 v - I 1 0 v - I (-1) 0 v - I 0 1 v - I 0 (-1) v - I 1 (-1) v - I (-1) 1 v := fun v => by
    unfold L_D; dsimp only [I]; set dp : ℤ := (v.1.1.val : ℤ) - u.1.1.val; set dq : ℤ := (v.1.2.val : ℤ) - u.1.2.val
    split_ifs <;> try (exfalso; omega)
    all_goals push_cast; ring
  simp_rw [hpt, sum_sub_distrib, ← mul_sum]
  rw [sum_nbr g h0l h0r hd u 0 0 (by simp), sum_nbr g h0l h0r hd u 1 0 (by simp), sum_nbr g h0l h0r hd u (-1) 0 (by simp),
      sum_nbr g h0l h0r hd u 0 1 (by simp), sum_nbr g h0l h0r hd u 0 (-1) (by simp), sum_nbr g h0l h0r hd u 1 (-1) (by simp),
      sum_nbr g h0l h0r hd u (-1) 1 (by simp)]
  simp only [add_zero, sub_eq_add_neg]

def ΨM (n : ℕ) (ζ : F) : Matrix (TriIdx n) (TriIdx n) F := fun x y => psi ζ y.1.1.val y.1.2.val x.1.1.val x.1.2.val
def eV (n : ℕ) (ζ : F) : TriIdx n → F := fun y => F_root n ζ y.1.1.val y.1.2.val
lemma ΨM_sig (n : ℕ) (ζ : F) (x y : TriIdx n) : ΨM n ζ (sTri x) (sTri y) = ΨM n ζ x y := p_sw ζ _ _ _ _
lemma eV_sig {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (y : TriIdx n) : eV n ζ (sTri y) = eV n ζ y :=
  Fr_swap hn hζ (by have := y.1.1.isLt; omega) (by have := y.1.2.isLt; omega)

lemma LD_ΨM {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) :
    (L_D n).map (Int.cast : ℤ → F) * ΨM n ζ = ΨM n ζ * Matrix.diagonal (eV n ζ) := by
  ext x y; rw [Matrix.mul_apply, Matrix.mul_diagonal]; simp only [Matrix.map_apply, ΨM, eV]
  rw [LD_vec (psi ζ y.1.1.val y.1.2.val) (p_0l ζ _ _) (p_0r ζ _ _) (p_dg hn hζ _ _) x,
      p_lap hn hζ (by have := y.1.1.isLt; omega), mul_comm]

def mS3 : Fin 6 → ℤ × ℤ → ℤ × ℤ
  | 0, (a, b) => (a, b) | 1, (a, b) => (b-a, b) | 2, (a, b) => (a, a-b)
  | 3, (a, b) => (-b, a-b) | 4, (a, b) => (b-a, -a) | 5, (a, b) => (-b, -a)
def iS3 : Fin 6 → Fin 6 | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 4 | 4 => 3 | 5 => 5
def cS3 : Fin 6 → Fin 6 → Fin 6
  | 0, j => j | 1, j => ![1, 0, 3, 2, 5, 4] j | 2, j => ![2, 4, 0, 5, 1, 3] j
  | 3, j => ![3, 5, 1, 4, 0, 2] j | 4, j => ![4, 2, 5, 0, 3, 1] j | 5, j => ![5, 3, 4, 1, 2, 0] j

lemma mS3_o (r s : ℤ) (k : Fin 6) : mS3 k (2*r+s, r+2*s) = (oA r s k, oB r s k) := by
  fin_cases k <;> simp only [mS3, oA, oB] <;> ext <;> ring
lemma mS3_c (i j : Fin 6) (v : ℤ × ℤ) : mS3 i (mS3 j v) = mS3 (cS3 i j) v := by
  rcases v with ⟨a, b⟩; fin_cases i <;> fin_cases j <;> ext <;> dsimp [mS3, cS3] <;> ring
lemma cS3_iz (k1 k2 : Fin 6) : cS3 (iS3 k1) k2 = 0 ↔ k1 = k2 := by fin_cases k1 <;> fin_cases k2 <;> decide
lemma mS3_sub (k : Fin 6) (v1 v2 : ℤ × ℤ) : mS3 k (v1.1 - v2.1, v1.2 - v2.2) = ((mS3 k v1).1 - (mS3 k v2).1, (mS3 k v1).2 - (mS3 k v2).2) := by
  rcases v1 with ⟨_, _⟩; rcases v2 with ⟨_, _⟩; fin_cases k <;> simp only [mS3] <;> ext <;> ring
lemma mS3_dvd (m : ℤ) (k : Fin 6) {a b : ℤ} (ha : m ∣ a) (hb : m ∣ b) : m ∣ (mS3 k (a, b)).1 ∧ m ∣ (mS3 k (a, b)).2 := by
  fin_cases k <;> simp only [mS3]
  exacts [⟨ha, hb⟩, ⟨dvd_sub hb ha, hb⟩, ⟨ha, dvd_sub ha hb⟩, ⟨dvd_neg.mpr hb, dvd_sub ha hb⟩, ⟨dvd_sub hb ha, dvd_neg.mpr ha⟩, ⟨dvd_neg.mpr hb, dvd_neg.mpr ha⟩]

lemma o_inj0 {n : ℕ} (u1 u2 : TriIdx n) (k : Fin 6)
    (hA : ((3 * n : ℕ) : ℤ) ∣ (oA u2.1.1.val u2.1.2.val k - (2 * (u1.1.1.val : ℤ) + u1.1.2.val)))
    (hB : ((3 * n : ℕ) : ℤ) ∣ (oB u2.1.1.val u2.1.2.val k - ((u1.1.1.val : ℤ) + 2 * u1.1.2.val))) : k = 0 ∧ u1 = u2 := by
  set r1 : ℤ := (u1.1.1.val : ℤ); set s1 : ℤ := (u1.1.2.val : ℤ)
  set r2 : ℤ := (u2.1.1.val : ℤ); set s2 : ℤ := (u2.1.2.val : ℤ)
  have := u1.2; have := u2.2; have : 1 ≤ n := by omega
  have hv : ∀ {x : ℤ}, ((3 * n : ℕ) : ℤ) ∣ x → -6 * (n : ℤ) < x → x < 3 * n → x = 0 ∨ x = -(3 * n : ℤ) := by
    intro x ⟨c, hc⟩ h1 h2; push_cast at hc
    have hcb : -2 < c ∧ c < 1 := ⟨by nlinarith, by nlinarith⟩
    rcases (show c = 0 ∨ c = -1 by omega) with rfl | rfl <;> omega
  fin_cases k <;> simp only [oA, oB] at hA hB <;>
    rcases hv hA (by omega) (by omega) with hA | hA <;> rcases hv hB (by omega) (by omega) with hB | hB <;>
    first | omega | exact ⟨rfl, by ext <;> omega⟩

lemma o_dvd {n : ℕ} (u1 u2 : TriIdx n) (k1 k2 : Fin 6) :
    (((3 * n : ℕ) : ℤ) ∣ (oA u2.1.1.val u2.1.2.val k2 - oA u1.1.1.val u1.1.2.val k1) ∧
     ((3 * n : ℕ) : ℤ) ∣ (oB u2.1.1.val u2.1.2.val k2 - oB u1.1.1.val u1.1.2.val k1)) ↔ (u1 = u2 ∧ k1 = k2) := by
  refine ⟨fun ⟨hA, hB⟩ => ?_, by rintro ⟨rfl, rfl⟩; simp⟩
  have ht := mS3_dvd ((3 * n : ℕ) : ℤ) (iS3 k1) hA hB
  set v1 : ℤ × ℤ := (2 * (u1.1.1.val : ℤ) + u1.1.2.val, (u1.1.1.val : ℤ) + 2 * u1.1.2.val)
  set v2 : ℤ × ℤ := (2 * (u2.1.1.val : ℤ) + u2.1.2.val, (u2.1.1.val : ℤ) + 2 * u2.1.2.val)
  have hsub := mS3_sub (iS3 k1) (mS3 k2 v2) (mS3 k1 v1)
  rw [mS3_c, mS3_c, (cS3_iz k1 k1).mpr rfl, show mS3 0 v1 = v1 from rfl, mS3_o, mS3_o, mS3_o] at hsub
  have ha := congr_arg Prod.fst hsub; have hb := congr_arg Prod.snd hsub
  dsimp only [v1] at ha hb; rw [ha] at ht; rw [hb] at ht
  rcases o_inj0 u1 u2 (cS3 (iS3 k1) k2) ht.1 ht.2 with ⟨hk0, hu⟩
  exact ⟨hu, (cS3_iz k1 k2).mp hk0⟩

abbrev GPt (n : ℕ) := {pq : Fin (3 * n) × Fin n // pq.1.val % n ≠ 0 ∧ pq.2.val ≠ 0 ∧ (pq.1.val + pq.2.val) % n ≠ 0}

lemma mod_ne0 {a n k : ℕ} (h1 : k * n < a) (h2 : a < (k + 1) * n) : a % n ≠ 0 := by
  have hkn : k * n + n = (k + 1) * n := by ring
  rw [← Nat.sub_add_cancel h1.le, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
lemma lt_mod {a n k : ℕ} (h : a % n ≠ 0) (hle : k * n ≤ a) : k * n < a := by
  by_contra hc; rw [show a = k * n by omega, Nat.mul_mod_left] at h; exact h rfl

def pM (n : ℕ) : Fin 6 × TriIdx n → GPt n
  | (0, x) => ⟨(⟨x.1.1.val, by omega⟩, x.1.2), by have := x.2; dsimp; exact ⟨mod_ne0 (k := 0) (by omega) (by omega), by omega, mod_ne0 (k := 0) (by omega) (by omega)⟩⟩
  | (1, x) => ⟨(⟨3*n - x.1.1.val, by have := x.2; omega⟩, ⟨x.1.1.val + x.1.2.val, by have := x.2; omega⟩), by
      have := x.2; dsimp; exact ⟨mod_ne0 (k := 2) (by omega) (by omega), by omega, mod_ne0 (k := 3) (by omega) (by omega)⟩⟩
  | (2, x) => ⟨(⟨n + x.1.1.val + x.1.2.val, by have := x.2; omega⟩, ⟨n - x.1.2.val, by have := x.2; omega⟩), by
      have := x.2; dsimp; exact ⟨mod_ne0 (k := 1) (by omega) (by omega), by omega, mod_ne0 (k := 2) (by omega) (by omega)⟩⟩
  | (3, x) => ⟨(⟨n + x.1.2.val, by omega⟩, ⟨n - x.1.1.val - x.1.2.val, by have := x.2; omega⟩), by
      have := x.2; dsimp; exact ⟨mod_ne0 (k := 1) (by omega) (by omega), by omega, mod_ne0 (k := 1) (by omega) (by omega)⟩⟩
  | (4, x) => ⟨(⟨3*n - x.1.1.val - x.1.2.val, by have := x.2; omega⟩, x.1.1), by
      have := x.2; dsimp; exact ⟨mod_ne0 (k := 2) (by omega) (by omega), by omega, mod_ne0 (k := 2) (by omega) (by omega)⟩⟩
  | (5, x) => ⟨(⟨n - x.1.2.val, by have := x.2; omega⟩, ⟨n - x.1.1.val, by have := x.2; omega⟩), by
      have := x.2; dsimp; exact ⟨mod_ne0 (k := 0) (by omega) (by omega), by omega, mod_ne0 (k := 1) (by omega) (by omega)⟩⟩

def iPM (n : ℕ) (pt : GPt n) : Fin 6 × TriIdx n :=
  if h1 : pt.1.1.val < n then
    if h2 : pt.1.1.val + pt.1.2.val < n then
      (0, ⟨(⟨pt.1.1.val, h1⟩, pt.1.2), by have := lt_mod (k := 0) pt.2.1 (by omega); dsimp; omega, by have := pt.2.2.1; dsimp; omega, by dsimp; omega⟩)
    else
      (5, ⟨(⟨n - pt.1.2.val, by have := pt.2.2.1; omega⟩, ⟨n - pt.1.1.val, by have := lt_mod (k := 0) pt.2.1 (by omega); omega⟩),
        by dsimp; omega, by dsimp; omega, by have := lt_mod (k := 1) pt.2.2.2 (by omega); dsimp; omega⟩)
  else if h3 : pt.1.1.val < 2 * n then
    if h4 : pt.1.1.val + pt.1.2.val < 2 * n then
      (3, ⟨(⟨2*n - pt.1.1.val - pt.1.2.val, by have := lt_mod (k := 1) pt.2.1 (by omega); omega⟩, ⟨pt.1.1.val - n, by omega⟩),
        by dsimp; omega, by have := lt_mod (k := 1) pt.2.1 (by omega); dsimp; omega, by have := pt.2.2.1; dsimp; omega⟩)
    else
      (2, ⟨(⟨pt.1.1.val + pt.1.2.val - 2*n, by omega⟩, ⟨n - pt.1.2.val, by have := pt.2.2.1; omega⟩),
        by have := lt_mod (k := 2) pt.2.2.2 (by omega); dsimp; omega, by dsimp; omega, by dsimp; omega⟩)
  else
    if h5 : pt.1.1.val + pt.1.2.val < 3 * n then
      (4, ⟨(pt.1.2, ⟨3*n - pt.1.1.val - pt.1.2.val, by have := lt_mod (k := 2) pt.2.1 (by omega); omega⟩),
        by have := pt.2.2.1; dsimp; omega, by dsimp; omega, by have := lt_mod (k := 2) pt.2.1 (by omega); dsimp; omega⟩)
    else
      (1, ⟨(⟨3*n - pt.1.1.val, by have := lt_mod (k := 2) pt.2.1 (by omega); omega⟩, ⟨pt.1.1.val + pt.1.2.val - 3*n, by omega⟩),
        by dsimp; omega, by have := lt_mod (k := 3) pt.2.2.2 (by omega); dsimp; omega, by dsimp; omega⟩)

def tilEq (n : ℕ) : Fin 6 × TriIdx n ≃ GPt n where
  toFun := pM n
  invFun := iPM n
  left_inv := fun ⟨k, x⟩ => by
    have := x.2
    fin_cases k <;> (dsimp only [pM, iPM]; split_ifs <;> try omega) <;>
      exact Prod.ext rfl (by ext <;> (dsimp; try omega))
  right_inv pt := by
    have := pt.2; unfold iPM; split_ifs <;> ext <;> (dsimp only [pM]; try omega)

lemma p_pM {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s : ℤ) (k : Fin 6) (x : TriIdx n) :
    psi ζ r s (pM n (k, x)).1.1.val (pM n (k, x)).1.2.val = (oS k : F) * psi ζ r s x.1.1.val x.1.2.val := by
  have := x.2; set p : ℤ := (x.1.1.val : ℤ); set q : ℤ := (x.1.2.val : ℤ)
  have h3 : psi ζ r s q (-p - q) = psi ζ r s p q := by
    rw [show psi ζ r s q (-p - q) = psi ζ r s ((-p) + (p + q)) (-(p + q)) by congr 1 <;> ring, p_r2, p_r1, neg_neg]
  fin_cases k
  · simp [pM, oS, p, q]
  · simp only [pM, oS, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [show ((3*n - x.1.1.val : ℕ) : ℤ) = (-p) + 3*n by rw [Nat.cast_sub (by omega)]; push_cast; omega,
        show ((x.1.1.val + x.1.2.val : ℕ) : ℤ) = p + q by push_cast; rfl, p_3n hn hζ, p_r1]
  · simp only [pM, oS, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [show ((n + x.1.1.val + x.1.2.val : ℕ) : ℤ) = (p + q) + n by push_cast; ring,
        show ((n - x.1.2.val : ℕ) : ℤ) = (-q) + n by rw [Nat.cast_sub (by omega)]; ring, p_sd hn hζ, p_r2]
  · simp only [pM, oS, Int.cast_one, one_mul]
    rw [show ((n + x.1.2.val : ℕ) : ℤ) = q + n by push_cast; ring,
        show ((n - x.1.1.val - x.1.2.val : ℕ) : ℤ) = (-p - q) + n by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; ring, p_sd hn hζ, h3]
  · simp only [pM, oS, Int.cast_one, one_mul]
    rw [show ((3*n - x.1.1.val - x.1.2.val : ℕ) : ℤ) = (-p - q) + 3*n by rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring,
        p_3n hn hζ, show psi ζ r s (-p - q) p = psi ζ r s (-(p + q)) ((p + q) + (-q)) by congr 1 <;> ring, p_r1, p_r2, neg_neg]
  · simp only [pM, oS, Int.cast_neg, Int.cast_one, neg_one_mul]
    rw [show ((n - x.1.2.val : ℕ) : ℤ) = (-q) + n by rw [Nat.cast_sub (by omega)]; ring,
        show ((n - x.1.1.val : ℕ) : ℤ) = (-p) + n by rw [Nat.cast_sub (by omega)]; ring,
        p_sd hn hζ, show psi ζ r s (-q) (-p) = psi ζ r s (-q) (q + (-p - q)) by congr 1; ring, p_r1, h3]

lemma p_zng {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : ζ ^ (3 * n) = 1) (r s : ℤ) (pq : Fin (3 * n) × Fin n)
    (hbad : ¬ (pq.1.val % n ≠ 0 ∧ pq.2.val ≠ 0 ∧ (pq.1.val + pq.2.val) % n ≠ 0)) : psi ζ r s pq.1.val pq.2.val = 0 := by
  rcases (show pq.1.val % n = 0 ∨ pq.2.val = 0 ∨ (pq.1.val + pq.2.val) % n = 0 by tauto) with h1 | h2 | h3
  · rcases Nat.dvd_of_mod_eq_zero h1 with ⟨c, hc⟩
    rw [show (pq.1.val : ℤ) = (c : ℤ) * n by rw [hc]; push_cast; ring]; exact p_0dl hn hζ r s _ c
  · rw [h2]; exact p_0r ζ r s _
  · rcases Nat.dvd_of_mod_eq_zero h3 with ⟨c, hc⟩
    rw [show (pq.2.val : ℤ) = (c : ℤ) * n - pq.1.val by have := congr_arg (Nat.cast (R := ℤ)) hc; push_cast at this; linarith]
    exact p_0ms hn hζ r s _ c

lemma ΨM_orth [CharZero F] {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    (ΨM n ζ⁻¹).transpose * ΨM n ζ = ((3 * n ^ 2 : ℕ) : F) • (1 : Matrix (TriIdx n) (TriIdx n) F) := by
  have hm : 0 < 3 * n := by omega
  have hζp := hζ.pow_eq_one; have hζip : (ζ⁻¹) ^ (3 * n) = 1 := by rw [inv_pow, hζp, inv_one]
  have hne := hζ.ne_zero hm.ne'; have hω := ip_div (by omega : 0 < 3) hζ
  ext u1 u2; rw [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]; simp only [Matrix.transpose_apply, ΨM]
  set r1 : ℤ := (u1.1.1.val : ℤ); set s1 : ℤ := (u1.1.2.val : ℤ)
  set r2 : ℤ := (u2.1.1.val : ℤ); set s2 : ℤ := (u2.1.2.val : ℤ)
  apply mul_left_cancel₀ (show (6 : F) ≠ 0 by norm_num)
  let g (p q : ℤ) : F := psi ζ⁻¹ r1 s1 p q * psi ζ r2 s2 p q
  have htile : (6 : F) * (∑ x : TriIdx n, g x.1.1.val x.1.2.val) = ∑ pq : Fin (3 * n) × Fin n, g pq.1.val pq.2.val := by
    have hsp : ∑ pq : Fin (3 * n) × Fin n, g pq.1.val pq.2.val = ∑ pt : GPt n, g pt.1.1.val pt.1.2.val := by
      rw [← sum_subtype (univ.filter (fun pq : Fin (3 * n) × Fin n => pq.1.val % n ≠ 0 ∧ pq.2.val ≠ 0 ∧ (pq.1.val + pq.2.val) % n ≠ 0))
        (fun _ => by simp) (fun pq => g pq.1.val pq.2.val)]
      exact (sum_subset (filter_subset _ _) fun pq _ hnot => by
        rw [mem_filter] at hnot; dsimp [g]; rw [p_zng hn hζp _ _ pq (fun h => hnot ⟨mem_univ _, h⟩), mul_zero]).symm
    rw [hsp, ← (tilEq n).sum_comp, Fintype.sum_prod_type]
    have hinv : ∀ (k : Fin 6) (x : TriIdx n), g (tilEq n (k, x)).1.1.val (tilEq n (k, x)).1.2.val = g x.1.1.val x.1.2.val := fun k x => by
      dsimp only [g, tilEq, Equiv.coe_fn_mk]; rw [p_pM hn hζip, p_pM hn hζp]
      have hsq : (oS k : F) * (oS k : F) = 1 := by norm_cast; exact oS_sq k
      linear_combination g x.1.1.val x.1.2.val * hsq
    simp_rw [hinv, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num
  change (6 : F) * (∑ x : TriIdx n, g x.1.1.val x.1.2.val) = _; rw [htile]
  have hexp : ∑ pq : Fin (3 * n) × Fin n, g pq.1.val pq.2.val = ∑ k1 : Fin 6, ∑ k2 : Fin 6, ((oS k1 : F) * oS k2) *
      ((∑ p : Fin (3 * n), ζ ^ ((oA r2 s2 k2 - oA r1 s1 k1) * p.val)) *
       (∑ q : Fin n, ζ ^ ((oB r2 s2 k2 - oB r1 s1 k1) * q.val))) := by
    simp_rw [g, psi, sum_mul, mul_sum]; rw [sum_comm]
    refine sum_congr rfl fun k1 _ => ?_; rw [sum_comm]
    refine sum_congr rfl fun k2 _ => ?_; rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => ?_
    set a1 := oA r1 s1 k1; set b1 := oB r1 s1 k1; set a2 := oA r2 s2 k2; set b2 := oB r2 s2 k2
    dsimp only; rw [inv_zpow, ← zpow_neg,
      show (oS k1 : F) * ζ ^ (-(a1 * p.val + b1 * q.val)) * ((oS k2 : F) * ζ ^ (a2 * p.val + b2 * q.val)) =
        ((oS k1 : F) * oS k2) * (ζ ^ (-(a1 * p.val + b1 * q.val)) * ζ ^ (a2 * p.val + b2 * q.val)) by ring,
      ← zpow_add₀ hne, show -(a1 * p.val + b1 * q.val) + (a2 * p.val + b2 * q.val) = (a2 - a1) * p.val + (b2 - b1) * q.val by ring, zpow_add₀ hne]
  rw [hexp]
  trans ∑ k1 : Fin 6, ∑ k2 : Fin 6, if u1 = u2 ∧ k1 = k2 then ((3 * n ^ 2 : ℕ) : F) else 0
  · refine sum_congr rfl fun k1 _ => sum_congr rfl fun k2 _ => ?_
    set A := oA r2 s2 k2 - oA r1 s1 k1; set B := oB r2 s2 k2 - oB r1 s1 k1
    rw [gs_zp hm hζ A]
    by_cases hA : ((3 * n : ℕ) : ℤ) ∣ A
    · rw [if_pos hA]
      have h3AB : (3 : ℤ) ∣ (A + B) := by
        rcases dvd3_o r2 s2 k2 with ⟨c2, hc2⟩; rcases dvd3_o r1 s1 k1 with ⟨c1, hc1⟩
        exact ⟨c2 - c1, by dsimp [A, B]; linarith⟩
      rcases (show (3 : ℤ) ∣ B by have := dvd_sub h3AB (dvd_trans ⟨(n : ℤ), by push_cast; ring⟩ hA); rwa [add_sub_cancel_left] at this) with ⟨B', hB'⟩
      rw [show (∑ q : Fin n, ζ ^ (B * (q.val : ℤ))) = ∑ q : Fin n, (ζ ^ 3) ^ (B' * (q.val : ℤ)) from
        sum_congr rfl fun q _ => by rw [hB', mul_assoc, zpow_mul]; norm_cast, gs_zp hn hω B']
      have hBiff : ((n : ℤ) ∣ B') ↔ (((3 * n : ℕ) : ℤ) ∣ B) := by
        rw [hB']; exact ⟨fun ⟨t, ht⟩ => ⟨t, by push_cast; linarith⟩, fun ⟨t, ht⟩ => ⟨t, by push_cast at ht; linarith⟩⟩
      by_cases hB : ((3 * n : ℕ) : ℤ) ∣ B
      · have heq := (o_dvd u1 u2 k1 k2).mp ⟨hA, hB⟩
        rw [if_pos (hBiff.mpr hB), if_pos heq, heq.2, show (oS k2 : F) * oS k2 = 1 by norm_cast; exact oS_sq k2, one_mul]; push_cast; ring
      · rw [if_neg (fun h => hB (hBiff.mp h)), mul_zero, mul_zero, if_neg (fun h => hB ((o_dvd u1 u2 k1 k2).mpr h).2)]
    · rw [if_neg hA, zero_mul, mul_zero, if_neg (fun h => hA ((o_dvd u1 u2 k1 k2).mpr h).1)]
  · by_cases hu : u1 = u2 <;> simp [hu]

lemma ΨM_det_ne0 [CharZero F] {n : ℕ} (hn : 0 < n) {ζ : F} (hζ : IsPrimitiveRoot ζ (3 * n)) : (ΨM n ζ).det ≠ 0 := fun h0 => by
  have h := congr_arg Matrix.det (ΨM_orth hn hζ)
  rw [Matrix.det_mul, h0, mul_zero, Matrix.det_smul, Matrix.det_one, mul_one] at h
  exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by positivity : 0 < 3 * n ^ 2).ne') h.symm

end WeylEig

lemma reidx_mul {α β : Type*} [Fintype α] [Fintype β] {R : Type*} [CommRing R] (e : α ≃ β) (A B : Matrix α α R) :
    A.reindex e e * B.reindex e e = (A * B).reindex e e := by
  ext i j; simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
  exact e.symm.sum_comp (fun k => A (e.symm i) k * B k (e.symm j))

lemma det_as {K : Type*} [Field K] [CharZero K] {n : ℕ} (hn : 4 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    (((Ma (L_D n)).det : ℤ) : K) = B_prod n ζ ∧ (((Ms (L_D n)).det : ℤ) : K) = (∏ d : DIdx n, F_root n ζ d.1.val d.1.val) * B_prod n ζ := by
  have hn0 : 0 < n := by omega
  have hζp := hζ.pow_eq_one
  set LK := (L_D n).map (Int.cast : ℤ → K); set PK := ΨM n ζ; set DK := Matrix.diagonal (eV n ζ)
  have hL : ∀ x y, LK (sTri x) (sTri y) = LK x y := fun x y => by simp [LK, LD_sig]
  have hP : ∀ x y, PK (sTri x) (sTri y) = PK x y := ΨM_sig n ζ
  have hD : ∀ x y, DK (sTri x) (sTri y) = DK x y := fun x y => by
    simp only [DK, Matrix.diagonal_apply, show sTri x = sTri y ↔ x = y from
      ⟨fun h => by simpa [sTri_inv] using congr_arg sTri h, fun h => h ▸ rfl⟩]
    split_ifs; exacts [eV_sig hn0 hζp x, rfl]
  have hblk : Matrix.fromBlocks (Ms LK) 0 0 (Ma LK) * Matrix.fromBlocks (Ms PK) 0 0 (Ma PK) =
      Matrix.fromBlocks (Ms PK) 0 0 (Ma PK) * Matrix.fromBlocks (Ms DK) 0 0 (Ma DK) := by
    rw [← Q_reidx_P LK hL, ← Q_reidx_P PK hP, ← Q_reidx_P DK hD]
    simp only [Matrix.mul_assoc]; simp only [← Matrix.mul_assoc (Pm n K) (Qm n K), P_mul_Q, Matrix.one_mul]
    simp only [← Matrix.mul_assoc _ (PK.reindex _ _), ← Matrix.mul_assoc _ (DK.reindex _ _), reidx_mul]
    rw [show LK * PK = PK * DK from LD_ΨM hn0 hζp]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply] at hblk
  simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] at hblk
  have hse : Ms LK * Ms PK = Ms PK * Ms DK := by simpa using congr_arg Matrix.toBlocks₁₁ hblk
  have hae : Ma LK * Ma PK = Ma PK * Ma DK := by simpa using congr_arg Matrix.toBlocks₂₂ hblk
  have hPK_ne : (Ms PK).det * (Ma PK).det ≠ 0 := by rw [← det_blk PK hP]; exact ΨM_det_ne0 hn0 hζ
  have heq : ∀ x y : SIdx n ⊕ AntiIdx n, (tEq n).symm x = (tEq n).symm y ↔ x = y := fun _ _ => (tEq n).symm.injective.eq_iff
  have hdd : ∀ d' d : DIdx n, d2t d' = d2t d ↔ d' = d := fun d' d => by simpa [tEq] using heq (Sum.inl (Sum.inl d')) (Sum.inl (Sum.inl d))
  have haa : ∀ u' u : AntiIdx n, a2t u' = a2t u ↔ u' = u := fun u' u => by simpa [tEq] using heq (Sum.inl (Sum.inr u')) (Sum.inl (Sum.inr u))
  have hda : ∀ (d : DIdx n) (u : AntiIdx n), d2t d ≠ a2t u := fun d u => by simpa [tEq] using (heq (Sum.inl (Sum.inl d)) (Sum.inl (Sum.inr u))).not
  have hds : ∀ (d : DIdx n) (u : AntiIdx n), d2t d ≠ sTri (a2t u) := fun d u => by simpa [tEq] using (heq (Sum.inl (Sum.inl d)) (Sum.inr u)).not
  have has : ∀ u' u : AntiIdx n, a2t u' ≠ sTri (a2t u) := fun u' u => by simpa [tEq] using (heq (Sum.inl (Sum.inr u')) (Sum.inr u)).not
  have hDa : Ma DK = Matrix.diagonal (fun u : AntiIdx n => F_root n ζ u.1.1.val u.1.2.val) := by
    ext u' u; simp only [Ma, DK, Matrix.diagonal_apply, eV, haa, has, ↓reduceIte, sub_zero]; split_ifs <;> rfl
  have hDs : Ms DK = Matrix.diagonal (Sum.elim (fun d : DIdx n => F_root n ζ d.1.val d.1.val) (fun u : AntiIdx n => F_root n ζ u.1.1.val u.1.2.val)) := by
    ext i j; rcases i with d' | u' <;> rcases j with d | u <;>
      simp only [Ms, DK, Matrix.diagonal_apply, eV, Sum.elim_inl, Sum.elim_inr, hdd, haa, hda, (hda _ _).symm,
        hds, has, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte, add_zero] <;> try (split_ifs <;> rfl)
  have hmc : (((Ma (L_D n)).det : ℤ) : K) = (Ma LK).det := by
    rw [show Ma LK = (Ma (L_D n)).map (Int.cast : ℤ → K) by ext i j; simp [Ma, LK]]; exact RingHom.map_det (Int.castRingHom K) _
  have hsc : (((Ms (L_D n)).det : ℤ) : K) = (Ms LK).det := by
    rw [show Ms LK = (Ms (L_D n)).map (Int.cast : ℤ → K) by ext i j; rcases i with _ | _ <;> rcases j with _ | _ <;> simp [Ms, LK]]
    exact RingHom.map_det (Int.castRingHom K) _
  constructor
  · rw [hmc]; have hd := congr_arg Matrix.det hae; rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Ma PK).det] at hd
    rw [mul_right_cancel₀ (right_ne_zero_of_mul hPK_ne) hd, hDa, Matrix.det_diagonal]; rfl
  · rw [hsc]; have hd := congr_arg Matrix.det hse; rw [Matrix.det_mul, Matrix.det_mul, mul_comm (Ms PK).det] at hd
    rw [mul_right_cancel₀ (left_ne_zero_of_mul hPK_ne) hd, hDs, Matrix.det_diagonal, Fintype.prod_sum_type]; rfl

lemma pDiag {K : Type*} [Field K] {n : ℕ} (hn : 4 ≤ n) {ζ : K} (hζ : IsPrimitiveRoot ζ (3 * n)) :
    (∏ d : DIdx n, F_root n ζ d.1.val d.1.val) = (D_val n : K) := by
  have hn0 : 0 < n := by omega
  have hζp := hζ.pow_eq_one; set ω : K := ζ ^ 3; have hω := ip_div (by omega : 0 < 3) hζ
  have hFd : ∀ r, 1 ≤ r → 2 * r ≤ n - 1 → F_root n ζ r r = 2 * (1 - ω ^ r) * (1 - ω ^ (n - r)) := fun r hr1 hr2 => by
    rw [Fr_zp hn0 hζp (by omega), show 2 * (r : ℤ) + r = 3 * r by ring, sub_self, neg_zero, zpow_zero,
      show (r : ℤ) + 2 * r = 3 * r by ring,
      show ζ ^ (3 * (r : ℤ)) = ω ^ r by dsimp [ω]; rw [← pow_mul, ← zpow_natCast]; norm_cast,
      show ζ ^ (-(3 * (r : ℤ))) = ω ^ (n - r) by
        dsimp [ω]; rw [← pow_mul, ← zpow_natCast]
        exact zp_sub (by omega) hζp ⟨-1, by rw [Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring⟩]
    have hp : ω ^ r * ω ^ (n - r) = 1 := by rw [← pow_add, Nat.add_sub_of_le (by omega), hω.pow_eq_one]
    linear_combination -2 * hp
  set S1 := Icc 1 ((n - 1) / 2); set S2 := Icc (n - (n - 1) / 2) (n - 1)
  let e : DIdx n ≃ {r : ℕ // r ∈ S1} :=
    { toFun := fun d => ⟨d.1.val, mem_Icc.mpr ⟨d.2.1, by have := d.2.2; omega⟩⟩
      invFun := fun r => ⟨⟨r.1, by have := mem_Icc.mp r.2; omega⟩, (mem_Icc.mp r.2).1, by have := (mem_Icc.mp r.2).2; dsimp; omega⟩
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl }
  rw [show (∏ d : DIdx n, F_root n ζ d.1.val d.1.val) = ∏ r ∈ S1, (2 * (1 - ω ^ r) * (1 - ω ^ (n - r))) by
    rw [← prod_coe_sort S1, ← e.prod_comp]; exact prod_congr rfl fun d _ => hFd d.1.val d.2.1 d.2.2]
  simp only [prod_mul_distrib, prod_const, S1, Nat.card_Icc, show (n - 1) / 2 + 1 - 1 = (n - 1) / 2 by omega]
  have hpa := p1s hn0 hω
  rw [show (∏ r ∈ S1, (1 - ω ^ (n - r))) = ∏ j ∈ S2, (1 - ω ^ j) from
    prod_bij (fun r _ => n - r) (fun r hr => mem_Icc.mpr (by have := mem_Icc.mp hr; omega))
      (fun r1 hr1 r2 hr2 heq => by have := mem_Icc.mp hr1; have := mem_Icc.mp hr2; omega)
      (fun j hj => ⟨n - j, mem_Icc.mpr (by have := mem_Icc.mp hj; omega), by have := mem_Icc.mp hj; omega⟩) (fun _ _ => rfl)]
  have hdisj : Disjoint S1 S2 := disjoint_left.mpr fun x h1 h2 => by have := mem_Icc.mp h1; have := mem_Icc.mp h2; omega
  unfold D_val; by_cases hodd : n % 2 = 1
  · rw [if_pos hodd, mul_assoc, ← prod_union hdisj, show S1 ∪ S2 = Ico 1 n by ext j; simp [S1, S2]; omega, hpa]; push_cast; ring
  · rw [if_neg hodd]; set m := n / 2
    have hmid : 1 - ω ^ m = (2 : K) := by
      have hsq : (ω ^ m) ^ 2 = 1 := by rw [← pow_mul, show m * 2 = n by omega]; exact hω.pow_eq_one
      have hne1 : ω ^ m ≠ 1 := fun e => by have := Nat.le_of_dvd (by omega) (hω.dvd_of_pow_eq_one m e); omega
      have h0 := (mul_eq_zero.mp (show (ω ^ m - 1) * (ω ^ m + 1) = 0 by linear_combination hsq)).resolve_left (sub_ne_zero.mpr hne1)
      linear_combination -h0
    have h2p : (2 : K) * ∏ j ∈ (S1 ∪ S2), (1 - ω ^ j) = n := by
      rw [← hpa, ← show insert m (S1 ∪ S2) = Ico 1 n by ext j; simp [S1, S2]; omega, prod_insert (by simp [S1, S2]; omega), hmid]
    rw [show (2 : K) ^ ((n - 1) / 2) = (2 : K) ^ (m - 2) * 2 by rw [← pow_succ, show m - 2 + 1 = (n - 1) / 2 by omega],
      mul_assoc, mul_assoc, ← prod_union hdisj, h2p]; push_cast; ring

lemma det_apos {n : ℕ} (hn : 4 ≤ n) : 0 < (Ma (L_D n)).det := by
  have : NeZero (3 * n) := ⟨by omega⟩
  let K := CyclotomicField (3 * n) ℚ; let ζ := IsCyclotomicExtension.zeta (3 * n) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  let φ : K →ₐ[ℚ] ℂ := IsAlgClosed.lift (R := ℚ) (S := K) (M := ℂ)
  let z₀ : ℂ := φ ζ; have hz₀ : IsPrimitiveRoot z₀ (3 * n) := hζ.map_of_injective φ.injective
  have hzn : ‖z₀‖ = 1 := (pow_left_inj₀ (norm_nonneg _) zero_le_one (by omega : 3 * n ≠ 0)).mp
    (by rw [← norm_pow, hz₀.pow_eq_one, norm_one, one_pow])
  have hcp : ∀ k : ℕ, starRingEnd ℂ (z₀ ^ k) * z₀ ^ k = 1 := fun k => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, hzn, one_pow, one_pow, Complex.ofReal_one]
  have hns : ∀ u : ℂ, starRingEnd ℂ u * u = 1 → ((Complex.normSq (1 - u) : ℝ) : ℂ) = 2 - u - starRingEnd ℂ u :=
    fun u hu => by rw [Complex.normSq_eq_conj_mul_self, map_sub, map_one]; linear_combination hu
  have hFp : ∀ rs : AntiIdx n, ∃ t : ℝ, 0 < t ∧ φ (F_root n ζ rs.1.1.val rs.1.2.val) = t := fun rs => by
    have ⟨hr1, hrs, hrsum⟩ := rs.2; set r := rs.1.1.val; set s := rs.1.2.val
    rw [show φ (F_root n ζ r s) = F_root n z₀ r s by simp [F_root, F_laurent, z₀, map_ofNat], Fr_zp (by omega) hz₀.pow_eq_one (by omega)]
    set a := 2 * r + s; set b := s - r; set c := r + 2 * s
    rw [show 2 * (r : ℤ) + s = a by push_cast [a]; ring, show (s : ℤ) - r = b by rw [Nat.cast_sub hrs.le], show (r : ℤ) + 2 * s = c by push_cast [c]; ring]
    simp only [zpow_neg, zpow_natCast, show ∀ k : ℕ, (z₀ ^ k)⁻¹ = starRingEnd ℂ (z₀ ^ k) from fun k => (eq_inv_of_mul_eq_one_left (hcp k)).symm]
    refine ⟨Complex.normSq (1 - z₀ ^ a) + Complex.normSq (1 - z₀ ^ b) + Complex.normSq (1 - z₀ ^ c), ?_, ?_⟩
    · have hne : z₀ ^ a ≠ 1 := fun e => by have := Nat.le_of_dvd (by omega) (hz₀.dvd_of_pow_eq_one a e); omega
      linarith [Complex.normSq_pos.mpr (sub_ne_zero.mpr hne.symm), Complex.normSq_nonneg (1 - z₀ ^ b), Complex.normSq_nonneg (1 - z₀ ^ c)]
    · push_cast; rw [hns _ (hcp a), hns _ (hcp b), hns _ (hcp c)]; ring
  choose t ht_pos ht_eq using hFp
  have hR : ((Ma (L_D n)).det : ℝ) = ∏ rs : AntiIdx n, t rs := Complex.ofReal_injective (by
    have h1 := congr_arg φ (det_as hn hζ).1; rw [map_intCast, ← Complex.ofReal_intCast] at h1
    simpa [B_prod, map_prod, ζ, ht_eq, Complex.ofReal_prod] using h1)
  exact Int.cast_pos.mp (hR ▸ prod_pos fun rs _ => ht_pos rs)

theorem det_L_D_factorization (n : ℕ) (hn : 4 ≤ n) :
    ∃ B : ℕ, 0 < B ∧
      (OMA_A351888.L_D n).det = (OMA_A351888.D_val n : ℤ) * (B : ℤ) ^ 2 ∧
      ((B : CyclotomicField (3 * n) ℚ) =
        OMA_A351888.B_prod n
          (@IsCyclotomicExtension.zeta (3 * n) ⟨by omega⟩ ℚ (CyclotomicField (3 * n) ℚ) _ _ _ _)) := by
  have : NeZero (3 * n) := ⟨by omega⟩
  let K := CyclotomicField (3 * n) ℚ; let ζ := IsCyclotomicExtension.zeta (3 * n) ℚ K
  have hζ := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  have hpos := det_apos hn; let B := (Ma (L_D n)).det.toNat
  have hBi : (B : ℤ) = (Ma (L_D n)).det := Int.toNat_of_nonneg hpos.le
  rcases det_as hn hζ with ⟨hantiK, hsymK⟩; rw [pDiag hn hζ, ← hantiK] at hsymK
  have hsymI : (Ms (L_D n)).det = (D_val n : ℤ) * (Ma (L_D n)).det :=
    Int.cast_injective (α := K) (by rw [Int.cast_mul, Int.cast_natCast]; exact hsymK)
  refine ⟨B, by omega, by rw [det_blk_Z _ (LD_sig n), hsymI, ← hBi]; ring, ?_⟩
  rw [show (B : K) = ((B : ℤ) : K) by norm_cast, hBi]; exact hantiK

lemma ii_Fr {K : Type*} [Field K] {n : ℕ} (hn : 0 < n) {ζ : K} (hζ : ζ ^ (3 * n) = 1) (r s : ℕ) :
    IsIntegral ℤ (F_root n ζ r s) := by
  have hz := ii_p (by omega : 0 < 3 * n) hζ
  have h6 : IsIntegral ℤ (6 : K) := by simpa using isIntegral_algebraMap (R := ℤ) (A := K) (x := (6 : ℤ))
  unfold F_root F_laurent; dsimp only
  exact ((((((h6.sub (hz.pow _)).sub (hz.pow _)).sub (hz.pow _)).sub (hz.pow _)).sub
    ((hz.pow _).mul (hz.pow _))).sub ((hz.pow _).mul (hz.pow _)))

lemma sub_pow_sum {R : Type*} [CommRing R] (x : R) (k : ℕ) : 1 - x ^ k = (1 - x) * ∑ t ∈ range k, x ^ t := by
  linear_combination geom_sum_mul x k

lemma dvd_Bn {n B p : ℕ} (hn : 7 ≤ n)
    (hB : (B : CyclotomicField (3 * n) ℚ) =
      OMA_A351888.B_prod n (@IsCyclotomicExtension.zeta (3 * n) ⟨by omega⟩ ℚ (CyclotomicField (3 * n) ℚ) _ _ _ _))
    (hp : p.Prime) (hp7 : 7 ≤ p) (hpn : p ∣ n) : p ∣ B := by
  have : NeZero (3 * n) := ⟨by omega⟩
  let K := CyclotomicField (3 * n) ℚ; let ζ : K := IsCyclotomicExtension.zeta (3 * n) ℚ K
  have hζ : IsPrimitiveRoot ζ (3 * n) := IsCyclotomicExtension.zeta_spec (3 * n) ℚ K
  have hζp := hζ.pow_eq_one; rcases hpn with ⟨m, hnm⟩
  have hm1 : 1 ≤ m := by by_contra h0; rw [show m = 0 by omega, mul_zero] at hnm; omega
  let rs0 : AntiIdx n := ⟨(⟨m, by nlinarith⟩, ⟨4 * m, by nlinarith⟩), by dsimp; omega, by dsimp; omega, by dsimp; nlinarith⟩
  let η : K := ζ ^ (3 * m)
  have hη : IsPrimitiveRoot η p := ip_div (by omega) (by rw [show (3 * m) * p = 3 * n by linarith]; exact hζ)
  have hηi := ii_p (by omega : 0 < p) hη.pow_eq_one
  have hpe : ∀ (e : ℤ) (k : ℕ), ((3 * n : ℕ) : ℤ) ∣ (e - (3 * m : ℕ) * (k : ℕ)) → ζ ^ e = η ^ k := fun e k hd => by
    rw [show η ^ k = ζ ^ ((3 * m * k : ℕ) : ℤ) by rw [zpow_natCast, ← pow_mul]]
    exact zp_sub (by omega) hζp (by simpa [Nat.cast_mul] using hd)
  let S (k : ℕ) : K := ∑ t ∈ range k, η ^ t
  have hS : ∀ k, IsIntegral ℤ (S k) := fun k => IsIntegral.sum _ fun t _ => hηi.pow t
  let α : K := S 2 + S (p - 2) + S 1 + S (p - 1) + S 3 + S (p - 3)
  have hαi : IsIntegral ℤ α := (((((hS 2).add (hS (p - 2))).add (hS 1)).add (hS (p - 1))).add (hS 3)).add (hS (p - 3))
  have hαe : F_root n ζ m (4 * m) = (1 - η) * α := by
    have hFeq : F_root n ζ m (4 * m) = (1 - η ^ 2) + (1 - η ^ (p - 2)) + (1 - η ^ 1) + (1 - η ^ (p - 1)) + (1 - η ^ 3) + (1 - η ^ (p - 3)) := by
      rw [Fr_zp (by omega) hζp (by nlinarith),
        hpe _ 2 ⟨0, by push_cast; ring⟩, hpe _ (p - 2) ⟨-1, by rw [Nat.cast_sub (by omega), hnm]; push_cast; ring⟩,
        hpe _ 1 ⟨0, by push_cast; ring⟩, hpe _ (p - 1) ⟨-1, by rw [Nat.cast_sub (by omega), hnm]; push_cast; ring⟩,
        hpe _ 3 ⟨0, by push_cast; ring⟩, hpe _ (p - 3) ⟨-1, by rw [Nat.cast_sub (by omega), hnm]; push_cast; ring⟩]; ring
    rw [hFeq]; simp_rw [sub_pow_sum]; dsimp only [α, S]; ring
  let γ : K := α * ∏ rs ∈ univ.erase rs0, F_root n ζ rs.1.1.val rs.1.2.val
  have hγi : IsIntegral ℤ γ := hαi.mul (IsIntegral.prod _ fun _ _ => ii_Fr (by omega) hζp _ _)
  have hγe : (B : K) = (1 - η) * γ := by
    rw [hB, B_prod, ← mul_prod_erase univ _ (mem_univ rs0)]; dsimp only [rs0, γ]; rw [hαe, mul_assoc]
  have hrat : IsIntegral ℤ ((1 - η) ^ (p - 1) / (p : K)) := by
    rw [show (1 - η) ^ (p - 1) = ∏ _j ∈ Ico 1 p, (1 - η) by rw [prod_const, Nat.card_Ico], ← p1s (by omega) hη, ← prod_div_distrib]
    refine IsIntegral.prod _ fun j hj => ?_; rw [mem_Ico] at hj
    have ⟨k, hk⟩ : ∃ k : ℕ, (j * k) % p = 1 := by
      have : Fact p.Prime := ⟨hp⟩
      have hjne : (j : ZMod p) ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt hj.1 hj.2 ((ZMod.natCast_eq_zero_iff j p).mp h0)
      refine ⟨((j : ZMod p)⁻¹).val, ?_⟩
      have hv := congr_arg ZMod.val (show ((j * ((j : ZMod p)⁻¹).val : ℕ) : ZMod p) = 1 by
        rw [Nat.cast_mul, ZMod.natCast_zmod_val, mul_inv_cancel₀ hjne])
      rwa [ZMod.val_natCast, ZMod.val_one] at hv
    have hηk : η = (η ^ j) ^ k := by
      rw [← pow_mul, ← Nat.mod_add_div (j * k) p, hk, pow_add, pow_mul, hη.pow_eq_one, one_pow, mul_one, pow_one]
    have hne0 : 1 - η ^ j ≠ 0 := fun h0 => Nat.not_dvd_of_pos_of_lt hj.1 hj.2 (hη.dvd_of_pow_eq_one j (by linear_combination -h0))
    rw [show (1 - η) / (1 - η ^ j) = ∑ t ∈ range k, (η ^ j) ^ t by
      conv_lhs => arg 1; rw [hηk]
      rw [sub_pow_sum, mul_div_cancel_left₀ _ hne0]]
    exact IsIntegral.sum _ fun t _ => (hηi.pow j).pow t
  have hBpi : IsIntegral ℤ (((B : K) ^ (p - 1)) / (p : K)) := by
    rw [hγe, mul_pow, ← div_mul_eq_mul_div]; exact hrat.mul (hγi.pow _)
  let q : ℚ := ((B ^ (p - 1) : ℕ) : ℚ) / p
  have hqi : IsIntegral ℤ q := by
    rcases hBpi with ⟨P, hPm, hPr⟩; refine ⟨P, hPm, (algebraMap ℚ K).injective ?_⟩
    rw [map_zero, hom_eval₂, Subsingleton.elim ((algebraMap ℚ K).comp (algebraMap ℤ ℚ)) (algebraMap ℤ K)]
    simpa [q, map_div₀, map_pow, map_natCast] using hPr
  rcases IsIntegrallyClosed.isIntegral_iff.mp hqi with ⟨c, hc⟩
  have hcz : c * (p : ℤ) = ((B ^ (p - 1) : ℕ) : ℤ) := Int.cast_injective (α := ℚ) (by
    rw [Int.cast_mul, Int.cast_natCast, show (c : ℚ) = ((B ^ (p - 1) : ℕ) : ℚ) / p from hc,
      div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero), Int.cast_natCast])
  exact hp.dvd_of_dvd_pow (Int.ofNat_dvd.mp ⟨c, by linarith⟩)

theorem sq_dvd_of_factorization (n B : ℕ) (hn : 7 ≤ n)
    (hB : (B : CyclotomicField (3 * n) ℚ) =
      OMA_A351888.B_prod n
        (@IsCyclotomicExtension.zeta (3 * n) ⟨by omega⟩ ℚ (CyclotomicField (3 * n) ℚ) _ _ _ _))
    (p : ℕ) (hp : p.Prime) (hp3 : p ≠ 3) (hp5 : p ≠ 5)
    (hdvd : p ∣ OMA_A351888.D_val n * B ^ 2) :
    p ^ 2 ∣ OMA_A351888.D_val n * B ^ 2 := by
  by_cases hp2 : p = 2
  · rw [hp2]; refine dvd_mul_of_dvd_left ?_ (B ^ 2)
    unfold D_val; split_ifs <;> exact dvd_mul_of_dvd_left (Nat.pow_dvd_pow 2 (by omega)) n
  · by_cases hpn : p ∣ n
    · have hp7 : 7 ≤ p := by
        have := hp.two_le; have : p ≠ 4 := fun h => by subst h; norm_num at hp
        have : p ≠ 6 := fun h => by subst h; norm_num at hp
        omega
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_Bn hn hB hp hp7 hpn) 2) (D_val n)
    · have hnd : ¬ (p ∣ D_val n) := fun hD => by
        have h2p : ∀ k, ¬ (p ∣ 2 ^ k) := fun k h2 => by
          have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); have := hp.two_le; omega
        unfold D_val at hD; split_ifs at hD <;> rcases hp.dvd_mul.mp hD with h2 | hn'
        exacts [h2p _ h2, hpn hn', h2p _ h2, hpn hn']
      exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hdvd).resolve_left hnd)) 2) (D_val n)

end OMA_A351888.Part1B
end Mod_Part1B

section Mod_Part4

/-!
Final assembly of OMA.solution for OEIS A351888.
Zero double-quote characters anywhere in this file.
-/

open scoped BigOperators

namespace OMA_A351888.Part4

/-- Helper: log(x) <= 2 * sqrt(x) for x >= 0 (actually for x > 0). -/
lemma log_le_two_mul_sqrt {x : ℝ} (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
  have h1 : Real.log (Real.sqrt x) ≤ Real.sqrt x - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log x = 2 * Real.log (Real.sqrt x) := by
    rw [Real.log_sqrt hx.le]; ring
  linarith

/-- Uniform valuation bound for all primes p >= 2. -/
theorem uniform_padicValNat_B_mul_log_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ (n B : ℕ), N₀ ≤ n → 0 < B →
      (∀ [NeZero (3 * n)],
        ((B : CyclotomicField (3 * n) ℚ) =
          OMA_A351888.B_prod n (IsCyclotomicExtension.zeta (3 * n) ℚ (CyclotomicField (3 * n) ℚ)))) →
      ∀ p : ℕ, p.Prime →
        (padicValNat p B : ℝ) * Real.log (p : ℝ) ≤ ε * (n : ℝ) ^ 2 := by
  have hP2 : OMA_A351888.Part2_Interface := OMA_A351888.Part2.part2_proof
  obtain ⟨N_ram, hN_ram⟩ := OMA_A351888.Part3B.case_ramified_ge_five hP2 ε hε
  obtain ⟨N_unr, hN_unr⟩ := OMA_A351888.Part3C.case_unramified_ge_five hP2 ε hε
  -- Choose N_small so that p=2 and p=3 bounds are <= eps * n^2
  let M_small : ℕ := Nat.ceil ((100 : ℝ) / ε) + 100
  let N₀ : ℕ := max (max N_ram N_unr) (max 10 (M_small ^ 2))
  refine ⟨N₀, fun n B hn hB hB_eq p hp => ?_⟩
  have hn10 : 10 ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hnM : M_small ^ 2 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hn_ram : N_ram ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hn
  have hn_unr : N_unr ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hn
  have : NeZero (3 * n) := ⟨by omega⟩
  have : IsCyclotomicExtension {3 * n} ℚ (CyclotomicField (3 * n) ℚ) :=
    OMA_A351888.Part1B.instIsCyclotomicExtensionCyclotomicFieldRat (3 * n)
  have hB_K := hB_eq
  have hn_pos_R : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hM_ge : (100 : ℝ) / ε ≤ (M_small : ℝ) := by
    have := Nat.le_ceil ((100 : ℝ) / ε)
    have h1 : (Nat.ceil ((100 : ℝ) / ε) : ℝ) ≤ (M_small : ℝ) := by
      exact_mod_cast (Nat.le_add_right _ 100)
    linarith
  have hsqrt_le : Real.sqrt (3 * (n : ℝ)) ≤ 2 * (n : ℝ) / (M_small : ℝ) := by
    have hM_pos : (0 : ℝ) < (M_small : ℝ) := by exact_mod_cast (by omega : 0 < M_small)
    have hMn : (M_small : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast hnM
    rw [le_div_iff₀ hM_pos]
    have hsq : (Real.sqrt (3 * (n : ℝ)) * (M_small : ℝ)) ^ 2 ≤ (2 * (n : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      nlinarith
    have hnn : 0 ≤ 2 * (n : ℝ) := by positivity
    nlinarith [Real.sqrt_nonneg (3 * (n : ℝ))]
  have hlog2_lt : Real.log 2 < 1 := by
    have h2e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h2e
  have hlog3_lt : Real.log 3 < 2 := by
    have h3e : (3 : ℝ) < Real.exp 2 := by
      have h1 : (2 : ℝ) < Real.exp 1 := by
        linarith [Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)]
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      nlinarith
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    exact h3e
  by_cases hp2 : p = 2
  · subst hp2
    have h2 := OMA_A351888.Part3.case_p_eq_two (K := CyclotomicField (3 * n) ℚ)
      (by omega : 1 ≤ n) hB hB_K
    have hlog3n : Real.log (3 * (n : ℝ)) ≤ 2 * Real.sqrt (3 * (n : ℝ)) :=
      log_le_two_mul_sqrt (by positivity)
    have hM_pos : (0 : ℝ) < (M_small : ℝ) := by exact_mod_cast (by omega : 0 < M_small)
    have hMn : (M_small : ℝ) ≤ (n : ℝ) := by
      have h1 : M_small ≤ M_small ^ 2 := Nat.le_self_pow (by norm_num) M_small
      exact_mod_cast (le_trans h1 hnM)
    have h100 : (100 : ℝ) ≤ ε * (M_small : ℝ) := (div_le_iff₀ hε).mp hM_ge |>.trans_eq (mul_comm _ _)
    have hterm1 : 9 * (n : ℝ) * Real.log 2 ≤ (9 / 100) * ε * (n : ℝ) ^ 2 := by
      have : (9 : ℝ) ≤ (9 / 100) * (ε * (n : ℝ)) := by nlinarith
      nlinarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have hterm2 : 3 * (n : ℝ) * Real.log (3 * (n : ℝ)) ≤ (12 / 100) * ε * (n : ℝ) ^ 2 := by
      have hs : Real.sqrt (3 * (n : ℝ)) ≤ 2 * (n : ℝ) / (M_small : ℝ) := by
        linarith
      have hinv : (2 : ℝ) / (M_small : ℝ) ≤ 2 * ε / 100 := by
        rw [div_le_div_iff₀ hM_pos (by norm_num : (0 : ℝ) < 100)]
        nlinarith
      have hmul : Real.log (3 * (n : ℝ)) ≤ 4 * ε / 100 * (n : ℝ) := by
        calc Real.log (3 * (n : ℝ)) ≤ 2 * Real.sqrt (3 * (n : ℝ)) := hlog3n
          _ ≤ 2 * (2 * (n : ℝ) / (M_small : ℝ)) := by linarith
          _ = 2 * ((2 : ℝ) / (M_small : ℝ)) * (n : ℝ) := by ring
          _ ≤ 2 * (2 * ε / 100) * (n : ℝ) := by nlinarith
          _ = 4 * ε / 100 * (n : ℝ) := by ring
      nlinarith
    have hnorm : ((2 : ℕ) : ℝ) = 2 := by norm_num
    rw [hnorm]
    have hnn : 0 ≤ ε * (n : ℝ) ^ 2 := by positivity
    linarith
  · by_cases hp3 : p = 3
    · subst hp3
      have h3 := OMA_A351888.Part3.case_p_eq_three (K := CyclotomicField (3 * n) ℚ)
        (by omega : 1 ≤ n) hB hB_K
      have hMn : (M_small : ℝ) ≤ (n : ℝ) := by
        have h1 : M_small ≤ M_small ^ 2 := Nat.le_self_pow (by norm_num) M_small
        exact_mod_cast (le_trans h1 hnM)
      have h100 : (100 : ℝ) ≤ ε * (M_small : ℝ) := (div_le_iff₀ hε).mp hM_ge |>.trans_eq (mul_comm _ _)
      have hnorm : ((3 : ℕ) : ℝ) = 3 := by norm_num
      rw [hnorm]
      have : 45 * (n : ℝ) * Real.log 3 ≤ 90 * (n : ℝ) := by nlinarith
      nlinarith
    · have hp5 : 5 ≤ p := by
        have hp2' := hp.two_le
        have hne4 : p ≠ 4 := fun h => by subst h; exact absurd hp (by decide)
        omega
      by_cases hdvd : p ∣ 3 * n
      · exact hN_ram n B p hn_ram hB hp hp5 hdvd hB_K
      · exact hN_unr n B p hn_unr hB hp hp5 hdvd hB_K

/-- Lower bound log B(n) >= (log 2 / 5) * n^2 for all n >= 40. -/
lemma log_B_lower_bound {n B : ℕ} (hn : 40 ≤ n) (_hB : 0 < B)
    (hfac : OMA.S_oeis_a351888.a n = OMA_A351888.D_val n * B ^ 2) :
    (Real.log 2 / 5) * (n : ℝ) ^ 2 ≤ Real.log (B : ℝ) := by
  have ha_ge : 2 ^ ((n - 1) * (n - 2) / 2) ≤ OMA.S_oeis_a351888.a n :=
    OMA_A351888.Part1A.a_lower_bound n (by omega)
  have hD_le : OMA_A351888.D_val n ≤ 2 ^ n * 2 ^ n := by
    unfold OMA_A351888.D_val
    have hn_le_pow : n ≤ 2 ^ n := Nat.le_of_lt Nat.lt_two_pow_self
    split_ifs
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hn_le_pow
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (by omega)) hn_le_pow
  have hD_le2 : OMA_A351888.D_val n ≤ 2 ^ (2 * n) := by
    rw [two_mul, pow_add]; exact hD_le
  -- Check (n-1)*(n-2)/2 >= 2*n + 2*(n^2/5) + 2 for n >= 40:
  -- Actually (n-1)*(n-2)/2 - 2*n >= (2/5) * n^2 for n >= 40!
  -- Check: 10*((n-1)*(n-2)/2 - 2*n) vs 4*n^2:
  -- (n-1)*(n-2) = n^2 - 3*n + 2, so ((n-1)*(n-2)/2) >= (n^2 - 3*n)/2.
  -- (n^2 - 3*n)/2 - 2*n = (n^2 - 7*n)/2.
  -- 5*(n^2 - 7*n) = 5*n^2 - 35*n >= 4*n^2 <=> n^2 >= 35*n <=> n >= 35!
  have hexp_ge : 2 * n + (2 * n ^ 2 + 4) / 5 ≤ (n - 1) * (n - 2) / 2 := by
    have h1 : 5 * (2 * n) + (2 * n ^ 2 + 4) ≤ 5 * ((n - 1) * (n - 2) / 2) := by
      have hdiv : (n - 1) * (n - 2) = 2 * ((n - 1) * (n - 2) / 2) := by
        have hev : Even ((n - 1) * (n - 2)) := by
          have : n - 1 = (n - 2) + 1 := by omega
          rw [this, mul_comm]
          exact Nat.even_mul_succ_self (n - 2)
        obtain ⟨k, hk⟩ := hev
        omega
      have hsq : (n - 1) * (n - 2) + 3 * n = n ^ 2 + 2 := by
        zify [show 1 ≤ n by omega, show 2 ≤ n by omega]
        ring
      nlinarith
    omega
  have hpow_le : (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ ((2 * n ^ 2 + 4) / 5) ≤ (OMA_A351888.D_val n : ℝ) * (B : ℝ) ^ 2 := by
    rw [← pow_add]
    have hnat : 2 ^ (2 * n + (2 * n ^ 2 + 4) / 5) ≤ OMA_A351888.D_val n * B ^ 2 := by
      rw [← hfac]
      exact le_trans (Nat.pow_le_pow_right (by norm_num) hexp_ge) ha_ge
    exact_mod_cast hnat
  have hB2_ge : (2 : ℝ) ^ ((2 * n ^ 2 + 4) / 5) ≤ (B : ℝ) ^ 2 := by
    have hDR : (OMA_A351888.D_val n : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by exact_mod_cast hD_le2
    have hD_pos : (0 : ℝ) < (2 : ℝ) ^ (2 * n) := by positivity
    nlinarith
  have hlog_ge : Real.log ((2 : ℝ) ^ ((2 * n ^ 2 + 4) / 5)) ≤ Real.log ((B : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) hB2_ge
  rw [Real.log_pow, Real.log_pow] at hlog_ge
  have hfrac : (2 : ℝ) / 5 * (n : ℝ) ^ 2 ≤ ((2 * n ^ 2 + 4) / 5 : ℕ) := by
    have hnat : 2 * n ^ 2 ≤ 5 * ((2 * n ^ 2 + 4) / 5) := by omega
    have hR : (2 : ℝ) * (n : ℝ) ^ 2 ≤ 5 * (((2 * n ^ 2 + 4) / 5 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  nlinarith

/-- Factorization of log B into sum over primeFactors: log B = sum_{p in B.primeFactors} v_p(B) * log p. -/
lemma log_eq_sum_padicValNat_mul_log {B : ℕ} (hB : 0 < B) :
    Real.log (B : ℝ) = ∑ p ∈ B.primeFactors, (padicValNat p B : ℝ) * Real.log (p : ℝ) := by
  have hfac := Nat.prod_factorization_pow_eq_self hB.ne'
  have hB_eq : (B : ℝ) = ∏ p ∈ B.primeFactors, ((p : ℝ) ^ (padicValNat p B)) := by
    conv_lhs => rw [← hfac]
    rw [Finsupp.prod]
    rw [Nat.support_factorization]
    push_cast
    refine Finset.prod_congr rfl (fun p hp => ?_)
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    rw [Nat.factorization_def B hp_prime]
  rw [hB_eq, Real.log_prod]
  · refine Finset.sum_congr rfl (fun p _ => ?_)
    rw [Real.log_pow]
  · intro p hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr hp_prime.ne_zero)

/-- Main theorem proving OMA.S_oeis_a351888.main. -/
theorem main_proved : type_of% @OMA.S_oeis_a351888.main := by
  intro k
  let ε : ℝ := Real.log 2 / (5 * ((k : ℝ) + 4))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hε : 0 < ε := by positivity
  obtain ⟨N₀, hN₀⟩ := uniform_padicValNat_B_mul_log_le ε hε
  refine ⟨max N₀ 40, fun n hn S hS_sub hS_card hS_max => ?_⟩
  have hn40 : 40 ≤ n := by omega
  have hnN0 : N₀ ≤ n := by omega
  have ha_det : (OMA.S_oeis_a351888.a n : ℤ) = (OMA_A351888.L_D n).det :=
    OMA_A351888.Part1A.a_eq_det_L_D n (by omega)
  obtain ⟨B, hB_pos, hdet_fac, hB_prod⟩ := OMA_A351888.Part1B.det_L_D_factorization n (by omega)
  have ha_fac : OMA.S_oeis_a351888.a n = OMA_A351888.D_val n * B ^ 2 := by
    have hZ : (OMA.S_oeis_a351888.a n : ℤ) = ((OMA_A351888.D_val n * B ^ 2 : ℕ) : ℤ) := by
      push_cast; rw [ha_det, hdet_fac]
    exact Int.ofNat.inj hZ
  -- Show B.primeFactors.card >= k + 3
  have hcard_B : k + 3 ≤ B.primeFactors.card := by
    have hlog_lb : (Real.log 2 / 5) * (n : ℝ) ^ 2 ≤ Real.log (B : ℝ) :=
      log_B_lower_bound hn40 hB_pos ha_fac
    have hlog_ub : Real.log (B : ℝ) ≤ (B.primeFactors.card : ℝ) * (ε * (n : ℝ) ^ 2) := by
      rw [log_eq_sum_padicValNat_mul_log hB_pos]
      calc ∑ p ∈ B.primeFactors, (padicValNat p B : ℝ) * Real.log (p : ℝ)
          ≤ ∑ _p ∈ B.primeFactors, (ε * (n : ℝ) ^ 2) :=
            Finset.sum_le_sum (fun p hp => hN₀ n B hnN0 hB_pos (fun {_} => hB_prod) p (Nat.prime_of_mem_primeFactors hp))
        _ = (B.primeFactors.card : ℝ) * (ε * (n : ℝ) ^ 2) := by rw [Finset.sum_const, nsmul_eq_mul]
    have hn2_pos : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    have hge : Real.log 2 / 5 ≤ (B.primeFactors.card : ℝ) * ε := by
      nlinarith
    have hge2 : (k : ℝ) + 4 ≤ (B.primeFactors.card : ℝ) := by
      have h5k : (0 : ℝ) < 5 * ((k : ℝ) + 4) := by positivity
      have hmul : (Real.log 2 / 5) * (5 * ((k : ℝ) + 4)) ≤ ((B.primeFactors.card : ℝ) * ε) * (5 * ((k : ℝ) + 4)) :=
        mul_le_mul_of_nonneg_right hge h5k.le
      have hlhs : (Real.log 2 / 5) * (5 * ((k : ℝ) + 4)) = Real.log 2 * ((k : ℝ) + 4) := by ring
      have hrhs : ((B.primeFactors.card : ℝ) * ε) * (5 * ((k : ℝ) + 4)) = (B.primeFactors.card : ℝ) * Real.log 2 := by
        dsimp [ε]; field_simp [h5k.ne']
      rw [hlhs, hrhs] at hmul
      nlinarith
    have hnat : k + 4 ≤ B.primeFactors.card := by exact_mod_cast hge2
    omega
  -- Since B | a n and a n > 0, B.primeFactors ⊆ (a n).primeFactors
  have ha_pos : 0 < OMA.S_oeis_a351888.a n := by
    have h1 : 0 < 2 ^ ((n - 1) * (n - 2) / 2) := pow_pos (by norm_num) _
    exact lt_of_lt_of_le h1 (OMA_A351888.Part1A.a_lower_bound n (by omega))
  have hB_sub_a : B.primeFactors ⊆ (OMA.S_oeis_a351888.a n).primeFactors := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_dvd_B := Nat.dvd_of_mem_primeFactors hp
    have hp_dvd_a : p ∣ OMA.S_oeis_a351888.a n := by
      rw [ha_fac]
      exact dvd_mul_of_dvd_right (dvd_pow hp_dvd_B (by norm_num : 2 ≠ 0)) _
    exact Nat.mem_primeFactors.mpr ⟨hp_prime, hp_dvd_a, ha_pos.ne'⟩
  -- Therefore (a n).primeFactors has at least k elements > 5 (since {2, 3, 5} has card 3)
  have hgt5_card : k ≤ ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => 5 < q)).card := by
    have hle5_sub : ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => ¬ 5 < q)) ⊆ {2, 3, 5} := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
      have hqle : q ≤ 5 := Nat.le_of_not_lt (Finset.mem_filter.mp hq).2
      have hq2 := hqp.two_le
      have hne4 : q ≠ 4 := fun h => by subst h; exact absurd hqp (by decide)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle5_card : ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => ¬ 5 < q)).card ≤ 3 :=
      le_trans (Finset.card_le_card hle5_sub) (by decide)
    have hsum : ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => 5 < q)).card +
        ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => ¬ 5 < q)).card =
        (OMA.S_oeis_a351888.a n).primeFactors.card := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
      congr 1
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      tauto
    have hcard_a : k + 3 ≤ (OMA.S_oeis_a351888.a n).primeFactors.card :=
      le_trans hcard_B (Finset.card_le_card hB_sub_a)
    omega
  -- Consequently, every p in S satisfies p > 5 (hence p != 3 and p != 5)
  have hp_gt5 : ∀ p ∈ S, 5 < p := by
    intro p hpS
    by_contra hle5
    push Not at hle5
    -- Every q in (a n).primeFactors with 5 < q cannot lie in (a n).primeFactors \ S (else q < p <= 5)
    have hsub_S : ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => 5 < q)) ⊆ S.erase p := by
      intro q hq
      have hqa := (Finset.mem_filter.mp hq).1
      have hq5 : 5 < q := (Finset.mem_filter.mp hq).2
      have hqS : q ∈ S := by
        by_contra hq_not
        have hlt := hS_max p hpS q (Finset.mem_sdiff.mpr ⟨hqa, hq_not⟩)
        omega
      exact Finset.mem_erase.mpr ⟨by omega, hqS⟩
    have hlt_k : ((OMA.S_oeis_a351888.a n).primeFactors.filter (fun q => 5 < q)).card ≤ k - 1 := by
      have h1 := Finset.card_le_card hsub_S
      rw [Finset.card_erase_of_mem hpS, hS_card] at h1
      exact h1
    have hk_pos : 1 ≤ k := by
      have : 0 < S.card := Finset.card_pos.mpr ⟨p, hpS⟩
      omega
    omega
  -- Hence p^2 | a n for every p in S
  have hp_sq_dvd : ∀ p ∈ S, p ^ 2 ∣ OMA.S_oeis_a351888.a n := by
    intro p hpS
    have hpa := hS_sub hpS
    have hp_prime := Nat.prime_of_mem_primeFactors hpa
    have hp_dvd := Nat.dvd_of_mem_primeFactors hpa
    have hp5 := hp_gt5 p hpS
    rw [ha_fac] at hp_dvd ⊢
    exact OMA_A351888.Part1B.sq_dvd_of_factorization n B (by omega) hB_prod p hp_prime
      (by omega) (by omega) hp_dvd
  -- Since elements of S are distinct primes, their squares are pairwise coprime
  rw [← Finset.prod_pow]
  have hprod_dvd : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p ^ 2) ∣ OMA.S_oeis_a351888.a n := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert p T hpT ih =>
      intro hsub
      rw [Finset.prod_insert hpT]
      have hpS : p ∈ S := hsub (Finset.mem_insert_self p T)
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert p T) hsub
      have hcop : Nat.Coprime (p ^ 2) (∏ q ∈ T, q ^ 2) := by
        refine Nat.Coprime.prod_right (fun q hqT => ?_)
        have hp_prime := Nat.prime_of_mem_primeFactors (hS_sub hpS)
        have hq_prime := Nat.prime_of_mem_primeFactors (hS_sub (hTsub hqT))
        have hpq : p ≠ q := fun h => hpT (h ▸ hqT)
        exact ((Nat.coprime_primes hp_prime hq_prime).mpr hpq).pow 2 2
      exact hcop.mul_dvd_of_dvd_of_dvd (hp_sq_dvd p hpS) (ih hTsub)
  exact hprod_dvd S (Finset.Subset.refl S)

end OMA_A351888.Part4
end Mod_Part4

theorem OMA.solution : type_of% @OMA.S_oeis_a351888.main :=
  OMA_A351888.Part4.main_proved
