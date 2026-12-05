import OMAStatements.S_mo_181994

namespace OMA.P_mo_181994

open OMA.S_mo_181994
open scoped Matrix BigOperators Polynomial

/-- Every complex eigenvalue of a real symmetric matrix is real. -/
private lemma im_eq_zero_of_isSymm {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) (hS : S.IsSymm)
    {z : ℂ} (hz : z ∈ (S.map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  have hroot : (S.map Complex.ofReal).charpoly.IsRoot z := Polynomial.isRoot_of_mem_roots hz
  have hdet0 : (Matrix.scalar (Fin n) z - S.map Complex.ofReal).det = 0 := by
    have hev : Polynomial.eval z (S.map Complex.ofReal).charpoly =
        (Matrix.scalar (Fin n) z - S.map Complex.ofReal).det := by
      rw [Matrix.charpoly, Matrix.charmatrix]
      have hring : Polynomial.eval z (Matrix.det (Matrix.scalar (Fin n) Polynomial.X -
            Polynomial.C.mapMatrix (S.map Complex.ofReal))) =
          Matrix.det ((Polynomial.evalRingHom z).mapMatrix
            (Matrix.scalar (Fin n) Polynomial.X - Polynomial.C.mapMatrix (S.map Complex.ofReal))) :=
        RingHom.map_det (Polynomial.evalRingHom z) _
      rw [hring]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    rw [← hev]
    exact hroot
  obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hSv : (S.map Complex.ofReal) *ᵥ v = z • v := by
    ext i
    have hi := congrFun hv_ker i
    simp only [Matrix.scalar_apply, Pi.zero_apply, Matrix.mulVec, dotProduct,
      Matrix.sub_apply, Matrix.map_apply] at hi
    have hsum : ∑ j : Fin n, ((Matrix.diagonal fun _ : Fin n => z) i j - (S i j : ℂ)) * v j =
        z * v i - ∑ j : Fin n, (S i j : ℂ) * v j := by
      simp only [sub_mul, Finset.sum_sub_distrib, Matrix.diagonal_apply, ite_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    rw [hsum] at hi
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -hi
  let N : ℂ := ∑ i : Fin n, star (v i) * v i
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hre := congrArg Complex.re hN0
    simp only [N, Complex.re_sum, Complex.zero_re] at hre
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ (star (v i) * v i).re := by
      intro i _
      simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      nlinarith
    have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre
    apply hv_ne
    ext i
    have hi := hall i (Finset.mem_univ i)
    simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add] at hi
    have h1 : (v i).re = 0 := by nlinarith
    have h2 : (v i).im = 0 := by nlinarith
    exact Complex.ext h1 h2
  have h1 : ∑ i : Fin n, star (v i) * ((S.map Complex.ofReal) *ᵥ v) i = z * N := by
    rw [hSv, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have h2 : ∑ i : Fin n, star (v i) * ((S.map Complex.ofReal) *ᵥ v) i = star z * N := by
    have hsym : ∀ i j : Fin n, S i j = S j i := fun i j => congrFun (congrFun hS j) i
    calc ∑ i : Fin n, star (v i) * ((S.map Complex.ofReal) *ᵥ v) i
        = ∑ i : Fin n, ∑ j : Fin n, star (v i) * ((S i j : ℂ) * v j) := by
          apply Finset.sum_congr rfl
          intro i _
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
      _ = ∑ j : Fin n, ∑ i : Fin n, star (v i) * ((S j i : ℂ) * v j) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro i _
          rw [hsym i j]
      _ = ∑ j : Fin n, star ((S.map Complex.ofReal) *ᵥ v) j * v j := by
          apply Finset.sum_congr rfl
          intro j _
          simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.star_apply,
            map_sum, map_mul, Complex.star_def, Complex.conj_ofReal, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro i _; ring
      _ = star z * N := by
          rw [hSv, Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          simp only [Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
          ring
  have heq : z = star z := mul_right_cancel₀ hN_ne (h1.symm.trans h2)
  have him := congrArg Complex.im heq
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- The differential operator `T_op` corresponding to `Tmat m w` on polynomials. -/
private noncomputable def T_op (m : ℕ) (w : ℝ) (p : ℝ[X]) : ℝ[X] :=
  (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative p) +
  Polynomial.C (2 * w) * (Polynomial.X ^ 2 - 1) * Polynomial.derivative p -
  (Polynomial.C (2 * w * (m : ℝ)) * Polynomial.X + Polynomial.C (w ^ 2)) * p

private lemma T_op_add (m : ℕ) (w : ℝ) (p q : ℝ[X]) :
    T_op m w (p + q) = T_op m w p + T_op m w q := by
  simp only [T_op, map_add]
  ring

private lemma T_op_smul (m : ℕ) (w c : ℝ) (p : ℝ[X]) :
    T_op m w (Polynomial.C c * p) = Polynomial.C c * T_op m w p := by
  simp only [T_op, Polynomial.derivative_C_mul]
  ring

private lemma T_op_sum {ι : Type*} (m : ℕ) (w : ℝ) (s : Finset ι) (f : ι → ℝ[X]) :
    T_op m w (∑ i ∈ s, f i) = ∑ i ∈ s, T_op m w (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [T_op]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, T_op_add, ih, Finset.sum_insert ha]

private lemma T_op_monomial (m : ℕ) (w : ℝ) (k : Fin (m + 1)) :
    T_op m w (Polynomial.X ^ k.val) = ∑ j : Fin (m + 1), Polynomial.C (Tmat m w j k) * Polynomial.X ^ j.val := by
  -- Evaluate T_op on X^k directly
  have hd1 : Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ k.val) =
      Polynomial.C (k.val : ℝ) * Polynomial.X ^ (k.val - 1) := by
    rw [Polynomial.derivative_X_pow]
  have hd2 : Polynomial.derivative (Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ k.val)) =
      Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * Polynomial.X ^ (k.val - 2) := by
    rw [hd1, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    rcases hk : k.val with _ | r
    · simp
    · rcases r with _ | r'
      · simp
      · simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        rw [← mul_assoc, ← map_mul]
        congr 2; ring
  have h1 : (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ k.val)) =
      Polynomial.C ((k.val : ℝ) ^ 2 - (k.val : ℝ)) * Polynomial.X ^ k.val +
      Polynomial.C ((k.val : ℝ) - (k.val : ℝ) ^ 2) * Polynomial.X ^ (k.val - 2) := by
    rw [hd2]
    rcases hk : k.val with _ | r
    · simp
    · rcases r with _ | r'
      · simp
      · have hsub2 : r' + 1 + 1 - 2 = r' := by omega
        have hxp : (Polynomial.X : ℝ[X]) ^ 2 * Polynomial.X ^ r' = Polynomial.X ^ (r' + 1 + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hsub2]
        have hmul : (Polynomial.X ^ 2 - 1) * (Polynomial.C (((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1)) *
            Polynomial.X ^ r') =
            Polynomial.C (((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1)) *
              (Polynomial.X ^ 2 * Polynomial.X ^ r') +
            Polynomial.C (-(((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1))) *
              Polynomial.X ^ r' := by
          simp only [map_neg]; ring
        rw [hmul, hxp]
        have hc1 : (((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1)) =
            ((r' + 1 + 1 : ℕ) : ℝ) ^ 2 - ((r' + 1 + 1 : ℕ) : ℝ) := by ring
        have hc2 : -(((r' + 1 + 1 : ℕ) : ℝ) * (((r' + 1 + 1 : ℕ) : ℝ) - 1)) =
            ((r' + 1 + 1 : ℕ) : ℝ) - ((r' + 1 + 1 : ℕ) : ℝ) ^ 2 := by ring
        rw [hc2, hc1]
  have h2 : Polynomial.C (2 * w) * (Polynomial.X ^ 2 - 1) * Polynomial.derivative ((Polynomial.X : ℝ[X]) ^ k.val) =
      Polynomial.C (2 * w * (k.val : ℝ)) * Polynomial.X ^ (k.val + 1) +
      Polynomial.C (-(2 * (k.val : ℝ) * w)) * Polynomial.X ^ (k.val - 1) := by
    rw [hd1]
    rcases hk : k.val with _ | r
    · simp
    · have hxp : (Polynomial.X : ℝ[X]) ^ 2 * Polynomial.X ^ r = Polynomial.X ^ (r + 1 + 1) := by
        rw [← pow_add]; congr 1; omega
      have hsub : Polynomial.C (2 * w) * (Polynomial.X ^ 2 - 1) *
          (Polynomial.C ((r + 1 : ℕ) : ℝ) * Polynomial.X ^ (r + 1 - 1)) =
          Polynomial.C (2 * w * ((r + 1 : ℕ) : ℝ)) * (Polynomial.X ^ 2 * Polynomial.X ^ r) +
          Polynomial.C (-(2 * ((r + 1 : ℕ) : ℝ) * w)) * Polynomial.X ^ r := by
        simp only [Nat.add_sub_cancel, map_mul, map_neg]
        ring
      rw [hsub, hxp]
      simp
  have hT_eval : T_op m w (Polynomial.X ^ k.val) =
      Polynomial.C (2 * w * ((k.val : ℝ) - (m : ℝ))) * Polynomial.X ^ (k.val + 1) +
      Polynomial.C ((k.val : ℝ) ^ 2 - (k.val : ℝ) - w ^ 2) * Polynomial.X ^ k.val +
      Polynomial.C (-(2 * (k.val : ℝ) * w)) * Polynomial.X ^ (k.val - 1) +
      Polynomial.C ((k.val : ℝ) - (k.val : ℝ) ^ 2) * Polynomial.X ^ (k.val - 2) := by
    unfold T_op
    rw [h1, h2]
    have hx : Polynomial.X * (Polynomial.X : ℝ[X]) ^ k.val = Polynomial.X ^ (k.val + 1) := by
      rw [pow_succ']
    simp only [map_sub, map_mul, map_neg]
    linear_combination -(Polynomial.C (2 * w * (m : ℝ)) * hx)
  rw [hT_eval]
  ext d
  simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.finsetSum_coeff]
  -- Evaluate the Finset sum on RHS
  by_cases hd : d < m + 1
  · let j0 : Fin (m + 1) := ⟨d, hd⟩
    have hsum : ∑ j : Fin (m + 1), Tmat m w j k * (if d = j.val then (1 : ℝ) else 0) =
        Tmat m w j0 k := by
      rw [Finset.sum_eq_single j0]
      · simp [j0]
      · intro j _ hne
        have hdv : d ≠ j.val := fun h => hne (Fin.ext h.symm)
        simp [hdv]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hsum]
    simp only [Tmat, Matrix.of_apply, j0]
    by_cases h1d : d = k.val + 1
    · have h2d : ¬ (d = k.val) := by omega
      have h3' : ¬ (d = k.val - 1) := by omega
      have h4' : ¬ (d = k.val - 2) := by omega
      rw [if_pos h1d, if_neg h2d, if_neg h3', if_neg h4', if_pos h1d]
      ring
    · by_cases h2d : d = k.val
      · by_cases hk0 : k.val = 0
        · rw [if_neg h1d, if_pos h2d, if_neg h1d, if_pos h2d]
          have h3' : d = k.val - 1 := by omega
          have h4' : d = k.val - 2 := by omega
          rw [if_pos h3', if_pos h4', hk0]; norm_num
        · have h3' : ¬ (d = k.val - 1) := by omega
          have h4' : ¬ (d = k.val - 2) := by omega
          rw [if_neg h1d, if_pos h2d, if_neg h3', if_neg h4', if_neg h1d, if_pos h2d]
          ring
      · by_cases h3d : d + 1 = k.val
        · have h3' : d = k.val - 1 := by omega
          by_cases hk1 : k.val = 1
          · have h4' : d = k.val - 2 := by omega
            rw [if_neg h1d, if_neg h2d, if_pos h3', if_pos h4', if_neg h1d, if_neg h2d, if_pos h3d, hk1]
            norm_num
          · have h4' : ¬ (d = k.val - 2) := by omega
            rw [if_neg h1d, if_neg h2d, if_pos h3', if_neg h4', if_neg h1d, if_neg h2d, if_pos h3d]
            ring
        · by_cases h4d : d + 2 = k.val
          · have h3' : ¬ (d = k.val - 1) := by omega
            have h4' : d = k.val - 2 := by omega
            rw [if_neg h1d, if_neg h2d, if_neg h3', if_pos h4', if_neg h1d, if_neg h2d, if_neg h3d, if_pos h4d]
            ring
          · rw [if_neg h1d, if_neg h2d, if_neg h1d, if_neg h2d, if_neg h3d, if_neg h4d]
            by_cases h3' : d = k.val - 1
            · have hk0 : k.val = 0 := by omega
              have h4' : d = k.val - 2 := by omega
              rw [if_pos h3', if_pos h4', hk0]; norm_num
            · by_cases h4' : d = k.val - 2
              · have hk1 : k.val = 0 ∨ k.val = 1 := by omega
                rw [if_neg h3', if_pos h4']
                rcases hk1 with hk0 | hk1
                · simp [hk0]
                · simp [hk1]
              · rw [if_neg h3', if_neg h4']; ring
  · have hsum : ∑ j : Fin (m + 1), Tmat m w j k * (if d = j.val then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have : d ≠ j.val := by have := j.isLt; omega
      simp [this]
    rw [hsum]
    have hklt := k.isLt
    by_cases h1d : d = k.val + 1
    · have hkm : k.val = m := by omega
      have h2d : ¬ (d = k.val) := by omega
      have h3' : ¬ (d = k.val - 1) := by omega
      have h4' : ¬ (d = k.val - 2) := by omega
      rw [if_pos h1d, if_neg h2d, if_neg h3', if_neg h4', hkm]
      ring
    · have h2d : ¬ (d = k.val) := by omega
      have h3' : ¬ (d = k.val - 1) := by omega
      have h4' : ¬ (d = k.val - 2) := by omega
      rw [if_neg h1d, if_neg h2d, if_neg h3', if_neg h4']
      ring

/-- The barycentric basis polynomial `b_k(x) = (x - 1)^k (x + 1)^(m - k)`. -/
private noncomputable def bPoly (m k : ℕ) : ℝ[X] :=
  (Polynomial.X - 1) ^ k * (Polynomial.X + 1) ^ (m - k)

private lemma natDegree_bPoly_le (m k : ℕ) (hk : k ≤ m) :
    (bPoly m k).natDegree ≤ m := by
  unfold bPoly
  have hd1 : (Polynomial.X - 1 : ℝ[X]).natDegree = 1 := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_sub_C]
  have hd2 : (Polynomial.X + 1 : ℝ[X]).natDegree = 1 := by
    rw [show (1 : ℝ[X]) = Polynomial.C 1 from rfl, Polynomial.natDegree_X_add_C]
  calc ((Polynomial.X - 1 : ℝ[X]) ^ k * (Polynomial.X + 1) ^ (m - k)).natDegree
      ≤ ((Polynomial.X - 1 : ℝ[X]) ^ k).natDegree + ((Polynomial.X + 1 : ℝ[X]) ^ (m - k)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ k * (Polynomial.X - 1 : ℝ[X]).natDegree + (m - k) * (Polynomial.X + 1 : ℝ[X]).natDegree :=
        add_le_add Polynomial.natDegree_pow_le Polynomial.natDegree_pow_le
    _ = k * 1 + (m - k) * 1 := by rw [hd1, hd2]
    _ = m := by omega

/-- The tridiagonal matrix `Mmat m w` of `T_op` in the barycentric basis `bPoly m k`. -/
private def Mmat (m : ℕ) (w : ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j k =>
    if j.val + 1 = k.val then (k.val : ℝ) * ((k.val : ℝ) - 1)
    else if j.val = k.val then
      2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ)) + 2 * w * (2 * (k.val : ℝ) - (m : ℝ)) - w ^ 2
    else if j.val = k.val + 1 then ((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)
    else 0

/-- Exact tridiagonal action of `T_op` on `bPoly m k`. -/
private lemma T_op_bPoly (m : ℕ) (w : ℝ) (k : Fin (m + 1)) :
    T_op m w (bPoly m k.val) =
      ∑ j : Fin (m + 1), Polynomial.C (Mmat m w j k) * bPoly m j.val := by
  have hkm : k.val ≤ m := Nat.lt_succ_iff.mp k.isLt
  let u : ℝ[X] := Polynomial.X - 1
  let v : ℝ[X] := Polynomial.X + 1
  have hu' : Polynomial.derivative u = 1 := by simp [u]
  have hv' : Polynomial.derivative v = 1 := by simp [v]
  have huv : Polynomial.X ^ 2 - 1 = u * v := by simp [u, v]; ring
  have hdu : ∀ r : ℕ, Polynomial.derivative (u ^ r) = Polynomial.C (r : ℝ) * u ^ (r - 1) := by
    intro r
    rw [Polynomial.derivative_pow, hu', mul_one]
  have hdv : ∀ r : ℕ, Polynomial.derivative (v ^ r) = Polynomial.C (r : ℝ) * v ^ (r - 1) := by
    intro r
    rw [Polynomial.derivative_pow, hv', mul_one]
  have hb_eq : bPoly m k.val = u ^ k.val * v ^ (m - k.val) := rfl
  -- First derivative term: (X^2 - 1) b_k' - m X b_k = (2k - m) b_k
  have h1st : (Polynomial.X ^ 2 - 1) * Polynomial.derivative (bPoly m k.val) -
      Polynomial.C (m : ℝ) * Polynomial.X * bPoly m k.val =
      Polynomial.C (2 * (k.val : ℝ) - (m : ℝ)) * bPoly m k.val := by
    rw [hb_eq, Polynomial.derivative_mul, hdu, hdv, huv]
    have hpow_u : u * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1)) = Polynomial.C (k.val : ℝ) * u ^ k.val := by
      rcases hk0 : k.val with _ | r
      · simp
      · simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
    have hpow_v : v * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) =
        Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val) := by
      rcases hmk0 : m - k.val with _ | r
      · simp
      · simp only [Nat.add_sub_cancel]; rw [pow_succ']; ring
    have hsub_cast : ((m - k.val : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) := Nat.cast_sub hkm
    have hexpand : u * v * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * v ^ (m - k.val) +
          u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1))) =
        (u * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1))) * (v * v ^ (m - k.val)) +
        (u * u ^ k.val) * (v * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1))) := by ring
    rw [hexpand, hpow_u, hpow_v, hsub_cast]
    simp only [u, v, map_sub, map_mul, map_ofNat]
    ring
  -- Second derivative term: (X^2 - 1) b_k''
  have h2nd : (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative (bPoly m k.val)) =
      Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m (k.val - 1) +
      Polynomial.C (2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ))) * bPoly m k.val +
      Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m (k.val + 1) := by
    have hd_b : Polynomial.derivative (bPoly m k.val) =
        Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * v ^ (m - k.val) +
        u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) := by
      rw [hb_eq, Polynomial.derivative_mul, hdu, hdv]
    have hd2_b : Polynomial.derivative (Polynomial.derivative (bPoly m k.val)) =
        Polynomial.C (k.val : ℝ) * (Polynomial.C ((k.val - 1 : ℕ) : ℝ) * u ^ (k.val - 1 - 1)) * v ^ (m - k.val) +
        Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) +
        (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) +
         u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) * (Polynomial.C ((m - k.val - 1 : ℕ) : ℝ) * v ^ (m - k.val - 1 - 1)))) := by
      rw [hd_b, map_add]
      congr 1
      · rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, hdu, hdv]
      · rw [Polynomial.derivative_mul, Polynomial.derivative_C_mul, hdu, hdv]
    rw [hd2_b, huv]
    -- Term A: u * v * (C k * (C (k-1) * u^(k-2)) * v^(m-k)) = C(k(k-1)) * bPoly m (k-1)
    have hA : u * v * (Polynomial.C (k.val : ℝ) * (Polynomial.C ((k.val - 1 : ℕ) : ℝ) * u ^ (k.val - 1 - 1)) *
        v ^ (m - k.val)) =
        Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m (k.val - 1) := by
      rcases hk : k.val with _ | r
      · simp
      · rcases r with _ | r'
        · simp
        · have he3 : m - (r' + 1) = (m - (r' + 1 + 1)) + 1 := by omega
          have hc : ((r' + 1 : ℕ) : ℝ) = ((r' + 1 + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
          rw [show r' + 1 + 1 - 1 - 1 = r' by omega, show r' + 1 + 1 - 1 = r' + 1 by omega]
          simp only [bPoly, he3, u, v, pow_succ, hc, map_mul, map_sub]
          ring
    -- Term B: cross terms = C(k (m-k)) * bPoly m k
    have hB : u * v * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1))) =
        Polynomial.C ((k.val : ℝ) * ((m : ℝ) - (k.val : ℝ))) * bPoly m k.val := by
      rcases hk : k.val with _ | r
      · simp
      · rcases hmk : m - (r + 1) with _ | s
        · have hm_eq : (m : ℝ) - ((r + 1 : ℕ) : ℝ) = 0 := by
            have : (m : ℝ) = ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show m = r + 1 by omega)
            linarith
          rw [hm_eq]
          simp
        · have hcast : ((s + 1 : ℕ) : ℝ) = (m : ℝ) - ((r + 1 : ℕ) : ℝ) := by
            have : (m : ℝ) = ((r + 1 : ℕ) : ℝ) + ((s + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m = (r + 1) + (s + 1) by omega)
            linarith
          simp only [bPoly, hmk, Nat.add_sub_cancel, u, v, pow_succ, hcast, map_mul, map_sub]
          ring
    -- Term C: u * v * (u^k * (C (m-k) * (C (m-k-1) * v^(m-k-2)))) = C((m-k)(m-k-1)) * bPoly m (k+1)
    have hC : u * v * (u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) *
          (Polynomial.C ((m - k.val - 1 : ℕ) : ℝ) * v ^ (m - k.val - 1 - 1)))) =
        Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m (k.val + 1) := by
      rcases hmk : m - k.val with _ | s
      · have hm_eq : (m : ℝ) - (k.val : ℝ) = 0 := by
          have : (m : ℝ) = (k.val : ℝ) := by exact_mod_cast (show m = k.val by omega)
          linarith
        rw [hm_eq]
        simp
      · rcases s with _ | s'
        · have hm_eq : (m : ℝ) - (k.val : ℝ) = 1 := by
            have : (m : ℝ) = (k.val : ℝ) + 1 := by exact_mod_cast (show m = k.val + 1 by omega)
            linarith
          rw [hm_eq]
          simp
        · have he3 : m - (k.val + 1) = s' + 1 := by omega
          have hc1 : ((s' + 1 + 1 : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) := by
            have : (m : ℝ) = (k.val : ℝ) + ((s' + 1 + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m = k.val + (s' + 1 + 1) by omega)
            linarith
          have hc2 : ((s' + 1 : ℕ) : ℝ) = (m : ℝ) - (k.val : ℝ) - 1 := by
            have : ((s' + 1 + 1 : ℕ) : ℝ) = ((s' + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
            linarith
          rw [show s' + 1 + 1 - 1 - 1 = s' by omega, show s' + 1 + 1 - 1 = s' + 1 by omega]
          simp only [bPoly, he3, hc1, hc2, u, v, pow_succ, map_mul, map_sub]
          ring
    have hsplit : u * v *
        (Polynomial.C (k.val : ℝ) * (Polynomial.C ((k.val - 1 : ℕ) : ℝ) * u ^ (k.val - 1 - 1)) * v ^ (m - k.val) +
         Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) +
         (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1)) +
          u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) * (Polynomial.C ((m - k.val - 1 : ℕ) : ℝ) * v ^ (m - k.val - 1 - 1))))) =
        u * v * (Polynomial.C (k.val : ℝ) * (Polynomial.C ((k.val - 1 : ℕ) : ℝ) * u ^ (k.val - 1 - 1)) * v ^ (m - k.val)) +
        u * v * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1))) +
        u * v * (Polynomial.C (k.val : ℝ) * u ^ (k.val - 1) * (Polynomial.C ((m - k.val : ℕ) : ℝ) * v ^ (m - k.val - 1))) +
        u * v * (u ^ k.val * (Polynomial.C ((m - k.val : ℕ) : ℝ) * (Polynomial.C ((m - k.val - 1 : ℕ) : ℝ) * v ^ (m - k.val - 1 - 1)))) := by ring
    rw [hsplit, hA, hB, hC]
    simp only [map_mul, map_ofNat]
    ring
  have hT_b : T_op m w (bPoly m k.val) =
      Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m (k.val - 1) +
      Polynomial.C (2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ)) + 2 * w * (2 * (k.val : ℝ) - (m : ℝ)) - w ^ 2) * bPoly m k.val +
      Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m (k.val + 1) := by
    have hT_rew : T_op m w (bPoly m k.val) =
        (Polynomial.X ^ 2 - 1) * Polynomial.derivative (Polynomial.derivative (bPoly m k.val)) +
        Polynomial.C (2 * w) * ((Polynomial.X ^ 2 - 1) * Polynomial.derivative (bPoly m k.val) -
          Polynomial.C (m : ℝ) * Polynomial.X * bPoly m k.val) -
        Polynomial.C (w ^ 2) * bPoly m k.val := by
      unfold T_op
      simp only [map_mul]
      ring
    rw [hT_rew, h2nd, h1st]
    simp only [map_add, map_sub, map_mul]
    ring
  rw [hT_b]
  -- Match the Finset sum on RHS
  have hsum_split :
      ∑ j : Fin (m + 1), Polynomial.C (Mmat m w j k) * bPoly m j.val =
      (∑ j : Fin (m + 1), if j.val + 1 = k.val then Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m j.val else 0) +
      (∑ j : Fin (m + 1), if j.val = k.val then
        Polynomial.C (2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ)) + 2 * w * (2 * (k.val : ℝ) - (m : ℝ)) - w ^ 2) * bPoly m j.val else 0) +
      (∑ j : Fin (m + 1), if j.val = k.val + 1 then
        Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m j.val else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Mmat, Matrix.of_apply]
    split_ifs <;> first | omega | simp
  rw [hsum_split]
  have hpart1 : (∑ j : Fin (m + 1), if j.val + 1 = k.val then Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m j.val else 0) =
      Polynomial.C ((k.val : ℝ) * ((k.val : ℝ) - 1)) * bPoly m (k.val - 1) := by
    by_cases hk0 : k.val = 0
    · simp [hk0]
    · let jp : Fin (m + 1) := ⟨k.val - 1, by omega⟩
      rw [Finset.sum_eq_single jp]
      · simp [jp, show k.val - 1 + 1 = k.val by omega]
      · intro j _ hne
        have : ¬ (j.val + 1 = k.val) := fun h => hne (Fin.ext (by show j.val = k.val - 1; omega))
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hpart2 : (∑ j : Fin (m + 1), if j.val = k.val then
      Polynomial.C (2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ)) + 2 * w * (2 * (k.val : ℝ) - (m : ℝ)) - w ^ 2) * bPoly m j.val else 0) =
      Polynomial.C (2 * (k.val : ℝ) * ((m : ℝ) - (k.val : ℝ)) + 2 * w * (2 * (k.val : ℝ) - (m : ℝ)) - w ^ 2) * bPoly m k.val := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hne
      have : j.val ≠ k.val := fun h => hne (Fin.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hpart3 : (∑ j : Fin (m + 1), if j.val = k.val + 1 then
      Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m j.val else 0) =
      Polynomial.C (((m : ℝ) - (k.val : ℝ)) * ((m : ℝ) - (k.val : ℝ) - 1)) * bPoly m (k.val + 1) := by
    by_cases hkm' : k.val = m
    · simp [hkm']
    · let jn : Fin (m + 1) := ⟨k.val + 1, by omega⟩
      rw [Finset.sum_eq_single jn]
      · simp [jn]
      · intro j _ hne
        have : ¬ (j.val = k.val + 1) := fun h => hne (Fin.ext h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
  rw [hpart1, hpart2, hpart3]

/-- Change-of-basis matrix `Pmat m` whose `k`-th column holds the monomial coefficients of `bPoly m k`. -/
private noncomputable def Pmat (m : ℕ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of fun j k => (bPoly m k.val).coeff j.val

private lemma bPoly_eq_sum_Pmat (m : ℕ) (k : Fin (m + 1)) :
    bPoly m k.val = ∑ j : Fin (m + 1), Polynomial.C (Pmat m j k) * Polynomial.X ^ j.val := by
  ext d
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Pmat, Matrix.of_apply]
  by_cases hd : d < m + 1
  · let j0 : Fin (m + 1) := ⟨d, hd⟩
    rw [Finset.sum_eq_single j0]
    · simp [j0]
    · intro j _ hne
      have : d ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have hsum : ∑ j : Fin (m + 1), (bPoly m k.val).coeff j.val * (if d = j.val then (1 : ℝ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      have : d ≠ j.val := by have := j.isLt; omega
      simp [this]
    rw [hsum]
    apply Polynomial.coeff_eq_zero_of_natDegree_lt
    have hle := natDegree_bPoly_le m k.val (Nat.lt_succ_iff.mp k.isLt)
    omega

private lemma Pmat_det_ne_zero (m : ℕ) : (Pmat m).det ≠ 0 := by
  intro hdet0
  obtain ⟨c, hc_ne, hc_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet0
  have hpoly0 : ∑ k : Fin (m + 1), Polynomial.C (c k) * bPoly m k.val = 0 := by
    ext d
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_zero]
    by_cases hd : d < m + 1
    · have hi := congrFun hc_ker ⟨d, hd⟩
      simp only [Matrix.mulVec, dotProduct, Pmat, Matrix.of_apply, Pi.zero_apply] at hi
      simpa [mul_comm] using hi
    · apply Finset.sum_eq_zero
      intro k _
      have h0 : (bPoly m k.val).coeff d = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_bPoly_le m k.val (Nat.lt_succ_iff.mp k.isLt)) (by omega))
      rw [h0, mul_zero]
  -- Show c k = 0 for all k by strong induction on k.val, dividing by (X - 1) and evaluating at 1
  have hall0 : ∀ r : ℕ, ∀ k : Fin (m + 1), k.val = r → c k = 0 := by
    intro r
    induction r using Nat.strong_induction_on with
    | h r ih =>
      intro k hkr
      have hdiv : ∑ j : Fin (m + 1), Polynomial.C (c j) * bPoly m j.val =
          (Polynomial.X - 1) ^ r *
            ∑ j : Fin (m + 1), if r ≤ j.val then
              Polynomial.C (c j) * ((Polynomial.X - 1) ^ (j.val - r) * (Polynomial.X + 1) ^ (m - j.val))
            else 0 := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        by_cases hj : r ≤ j.val
        · simp only [hj, ↓reduceIte, bPoly]
          have hpow : (Polynomial.X - 1 : ℝ[X]) ^ j.val = (Polynomial.X - 1) ^ r * (Polynomial.X - 1) ^ (j.val - r) := by
            rw [← pow_add]; congr 1; omega
          rw [hpow]; ring
        · simp only [hj, ↓reduceIte, mul_zero]
          have hcj : c j = 0 := ih j.val (by omega) j rfl
          simp [hcj]
      rw [hdiv] at hpoly0
      have hfac0 : ∑ j : Fin (m + 1), (if r ≤ j.val then
          Polynomial.C (c j) * ((Polynomial.X - 1) ^ (j.val - r) * (Polynomial.X + 1) ^ (m - j.val))
          else 0) = 0 := by
        have hne : ((Polynomial.X - 1 : ℝ[X]) ^ r) ≠ 0 :=
          pow_ne_zero r (Polynomial.X_sub_C_ne_zero 1)
        exact (mul_eq_zero.mp hpoly0).resolve_left hne
      have hev1 := congrArg (Polynomial.eval 1) hfac0
      simp only [Polynomial.eval_finsetSum, Polynomial.eval_zero] at hev1
      have hsingle : (∑ j : Fin (m + 1), Polynomial.eval 1 (if r ≤ j.val then
          Polynomial.C (c j) * ((Polynomial.X - 1) ^ (j.val - r) * (Polynomial.X + 1) ^ (m - j.val))
          else 0)) = c k * (2 : ℝ) ^ (m - r) := by
        rw [Finset.sum_eq_single k]
        · rw [if_pos (by omega : r ≤ k.val), hkr, Nat.sub_self, pow_zero, one_mul]
          simp
          norm_num
        · intro j _ hne
          by_cases hj : r ≤ j.val
          · have hgt : 0 < j.val - r := by
              have : j.val ≠ r := fun h => hne (Fin.ext (by omega))
              omega
            simp only [hj, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
              Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_one, sub_self,
              zero_pow (by omega : j.val - r ≠ 0), zero_mul, mul_zero]
          · simp [hj]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsingle] at hev1
      have h2ne : (2 : ℝ) ^ (m - r) ≠ 0 := by positivity
      exact (mul_eq_zero.mp hev1).resolve_right h2ne
  apply hc_ne
  ext k
  exact hall0 k.val k rfl

private lemma Tmat_mul_Pmat (m : ℕ) (w : ℝ) :
    Tmat m w * Pmat m = Pmat m * Mmat m w := by
  ext i k
  have h1 : T_op m w (bPoly m k.val) =
      ∑ j : Fin (m + 1), Polynomial.C ((Tmat m w * Pmat m) j k) * Polynomial.X ^ j.val := by
    rw [bPoly_eq_sum_Pmat m k, T_op_sum]
    simp_rw [T_op_smul, T_op_monomial, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have h2 : T_op m w (bPoly m k.val) =
      ∑ j : Fin (m + 1), Polynomial.C ((Pmat m * Mmat m w) j k) * Polynomial.X ^ j.val := by
    rw [T_op_bPoly]
    simp_rw [bPoly_eq_sum_Pmat, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    ring
  have heq := congrArg (fun p : ℝ[X] => p.coeff i.val) (h1.symm.trans h2)
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow] at heq
  have hclean : ∀ f : Fin (m + 1) → ℝ,
      (∑ j : Fin (m + 1), f j * (if i.val = j.val then (1 : ℝ) else 0)) = f i := by
    intro f
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      have : i.val ≠ j.val := fun h => hne (Fin.ext h.symm)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  simpa only [hclean] using heq

/-- The interior `(m - 1) × (m - 1)` Jacobi block of `Mmat m w` for `m ≥ 2`. -/
private def Mint (m : ℕ) (w : ℝ) : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ :=
  Matrix.of fun i j => Mmat m w ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩

private lemma charpoly_Mmat_eq (m : ℕ) (w : ℝ) (hm : 2 ≤ m) :
    (Mmat m w).charpoly =
      (Polynomial.X - Polynomial.C (Mmat m w ⟨0, by omega⟩ ⟨0, by omega⟩)) *
      (Polynomial.X - Polynomial.C (Mmat m w ⟨m, by omega⟩ ⟨m, by omega⟩)) *
      (Mint m w).charpoly := by
  -- Row 0 of charmatrix (Mmat m w) has only entry (0, 0) nonzero; row m has only (m, m) nonzero!
  rw [Matrix.charpoly]
  have hrow0 : ∀ j : Fin (m + 1), j ≠ 0 → Matrix.charmatrix (Mmat m w) 0 j = 0 := by
    intro j hj
    have hjv : j.val ≠ 0 := fun h => hj (Fin.ext h)
    rw [Matrix.charmatrix_apply_ne _ _ _ hj.symm]
    simp only [Mmat, Matrix.of_apply, Fin.val_zero, zero_add]
    by_cases hj1 : j.val = 1
    · simp [hj1]
    · have h1 : ¬ (1 = j.val) := by omega
      have h2 : ¬ (0 = j.val) := by omega
      simp [h1, h2]
  rw [Matrix.det_succ_row _ 0, Finset.sum_eq_single 0]
  · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Matrix.charmatrix_apply_eq]
    -- Now expand the remaining m × m matrix along its last row (which corresponds to row m of Mmat)!
    let A1 : Matrix (Fin m) (Fin m) ℝ[X] :=
      (Matrix.charmatrix (Mmat m w)).submatrix (0 : Fin (m + 1)).succAbove (0 : Fin (m + 1)).succAbove
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨r, rfl⟩
    have hrowlast : ∀ j : Fin (r + 1), j ≠ Fin.last r → A1 (Fin.last r) j = 0 := by
      intro j hj
      have hjv : j.val < r := by
        have := j.isLt
        have : j.val ≠ r := fun h => hj (Fin.ext (by simp; omega))
        omega
      simp only [A1, Matrix.submatrix_apply, Fin.succAbove_zero]
      have hne : (Fin.last r).succ ≠ j.succ := fun h => hj (Fin.succ_injective (r + 1) h).symm
      rw [Matrix.charmatrix_apply_ne _ _ _ hne]
      simp only [Mmat, Matrix.of_apply, Fin.val_succ, Fin.val_last]
      by_cases hjr : j.val + 1 = r
      · have h1 : ¬ (r + 1 + 1 = j.val + 1) := by omega
        have h2 : ¬ (r + 1 = j.val + 1) := by omega
        have h3 : r + 1 = j.val + 1 + 1 := by omega
        rw [if_neg h1, if_neg h2, if_pos h3]
        have hcast : ((r + 1 : ℕ) : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1 = 0 := by
          have hreal : ((r + 1 : ℕ) : ℝ) = ((j.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast h3
          linarith
        rw [hcast, mul_zero, map_zero, neg_zero]
      · have h1 : ¬ (r + 1 + 1 = j.val + 1) := by omega
        have h2 : ¬ (r + 1 = j.val + 1) := by omega
        have h3 : ¬ (r + 1 = j.val + 1 + 1) := by omega
        rw [if_neg h1, if_neg h2, if_neg h3, map_zero, neg_zero]
    change (Polynomial.X - Polynomial.C (Mmat (r + 1) w 0 0)) * A1.det = _
    rw [Matrix.det_succ_row A1 (Fin.last r), Finset.sum_eq_single (Fin.last r)]
    · have hsign : (-1 : ℝ[X]) ^ ((Fin.last r).val + (Fin.last r).val) = 1 := by
        simp only [Fin.val_last, ← two_mul, pow_mul]; norm_num
      have hll : A1 (Fin.last r) (Fin.last r) =
          Polynomial.X - Polynomial.C (Mmat (r + 1) w ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩) := by
        simp only [A1, Matrix.submatrix_apply, Fin.succAbove_zero, Matrix.charmatrix_apply_eq]
        rfl
      have hsub : A1.submatrix (Fin.last r).succAbove (Fin.last r).succAbove =
          Matrix.charmatrix (Mint (r + 1) w) := by
        ext i j
        simp only [A1, Matrix.submatrix_apply, Fin.succAbove_zero, Fin.succAbove_last]
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.charmatrix_apply_eq, Mint, Matrix.of_apply]
          rfl
        · have hij' : i.castSucc.succ ≠ j.castSucc.succ := fun h =>
            hij (Fin.castSucc_injective _ (Fin.succ_injective _ h))
          rw [Matrix.charmatrix_apply_ne _ _ _ hij', Matrix.charmatrix_apply_ne _ _ _ hij]
          simp only [Mint, Matrix.of_apply]
          rfl
      rw [hsign, one_mul, hll, hsub]
      change (Polynomial.X - Polynomial.C (Mmat (r + 1) w ⟨0, by omega⟩ ⟨0, by omega⟩)) *
          ((Polynomial.X - Polynomial.C (Mmat (r + 1) w ⟨r + 1, by omega⟩ ⟨r + 1, by omega⟩)) *
            (Mint (r + 1) w).charpoly) = _
      ring
    · intro j _ hj; rw [hrowlast j hj, mul_zero, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro j _ hj; rw [hrow0 j hj, mul_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Every complex eigenvalue of `Mint m w` is real (by diagonal symmetrization). -/
private lemma im_eq_zero_of_Mint (m : ℕ) (w : ℝ) (hm : 2 ≤ m) {z : ℂ}
    (hz : z ∈ ((Mint m w).map Complex.ofReal).charpoly.roots) : z.im = 0 := by
  let W : Fin (m - 1) → ℝ := fun r =>
    (((r.val + 1).factorial * r.val.factorial * (m - 1 - r.val).factorial *
      (m - 2 - r.val).factorial : ℕ) : ℝ)
  have hW_pos : ∀ r : Fin (m - 1), 0 < W r := by
    intro r
    change (0 : ℝ) < (((r.val + 1).factorial * r.val.factorial * (m - 1 - r.val).factorial *
      (m - 2 - r.val).factorial : ℕ) : ℝ)
    exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _))
      (Nat.factorial_pos _)) (Nat.factorial_pos _)
  let d : Fin (m - 1) → ℝ := fun r => (Real.sqrt (W r))⁻¹
  have hd_pos : ∀ r : Fin (m - 1), 0 < d r := fun r => inv_pos.mpr (Real.sqrt_pos.mpr (hW_pos r))
  have hd_ne : ∀ r : Fin (m - 1), d r ≠ 0 := fun r => ne_of_gt (hd_pos r)
  let D : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Matrix.diagonal d
  let Dinv : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Matrix.diagonal (fun r => (d r)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, mul_inv_cancel₀ (hd_ne i)]
    · simp [D, Dinv, hij]
  have hDinvD : Dinv * D = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Dinv, inv_mul_cancel₀ (hd_ne i)]
    · simp [D, Dinv, hij]
  let S : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ := Dinv * Mint m w * D
  have hS_symm : S.IsSymm := by
    ext i j
    simp only [Matrix.transpose_apply, S, D, Dinv, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Mint, Matrix.of_apply, Mmat]
    -- Case split on |i - j|
    by_cases hij : j.val + 1 = i.val
    · -- S j i = (d j)⁻¹ * Mmat(j+1, i+1) * d i, S i j = (d i)⁻¹ * Mmat(i+1, j+1) * d j
      have h1 : (j.val + 1) + 1 = i.val + 1 := by omega
      have h2 : ¬ (i.val + 1 + 1 = j.val + 1) := by omega
      have h3 : ¬ (i.val + 1 = j.val + 1) := by omega
      have h4 : i.val + 1 = j.val + 1 + 1 := by omega
      rw [if_pos h1, if_neg h2, if_neg h3, if_pos h4]
      have hratio : W j * (((i.val + 1 : ℕ) : ℝ) * (((i.val + 1 : ℕ) : ℝ) - 1)) =
          W i * (((m : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1)) := by
        have hij_nat : i.val = j.val + 1 := by omega
        have hjlt := j.isLt
        have hilt := i.isLt
        have hm1 : m - 1 - j.val = (m - 1 - i.val) + 1 := by omega
        have hm2 : m - 2 - j.val = (m - 2 - i.val) + 1 := by omega
        have hfac1 : (i.val + 1).factorial = (i.val + 1) * (j.val + 1).factorial := by
          rw [hij_nat, Nat.factorial_succ]
        have hfac2 : i.val.factorial = i.val * j.val.factorial := by
          rw [hij_nat, Nat.factorial_succ]
        have hfac3 : (m - 1 - j.val).factorial = (m - 1 - j.val) * (m - 1 - i.val).factorial := by
          rw [hm1, Nat.factorial_succ]
        have hfac4 : (m - 2 - j.val).factorial = (m - 2 - j.val) * (m - 2 - i.val).factorial := by
          rw [hm2, Nat.factorial_succ]
        have hcast1 : ((i.val + 1 : ℕ) : ℝ) - 1 = (i.val : ℝ) := by push_cast; ring
        have hcast2 : (m : ℝ) - ((j.val + 1 : ℕ) : ℝ) = ((m - 1 - j.val : ℕ) : ℝ) := by
          have hm_r : (m : ℝ) = ((m - 1 - j.val : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) := by
            exact_mod_cast (show m = (m - 1 - j.val) + (j.val + 1) by omega)
          linarith
        have hcast3 : (m : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1 = ((m - 2 - j.val : ℕ) : ℝ) := by
          have hm_r : (m : ℝ) = ((m - 2 - j.val : ℕ) : ℝ) + ((j.val + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show m = (m - 2 - j.val) + (j.val + 1) + 1 by omega)
          linarith
        rw [hcast3, hcast2, hcast1]
        simp only [W, hfac1, hfac2, hfac3, hfac4]
        push_cast
        ring
      have hsq : (d i) ^ 2 = (W i)⁻¹ ∧ (d j) ^ 2 = (W j)⁻¹ := by
        constructor
        · simp only [d, inv_pow, Real.sq_sqrt (le_of_lt (hW_pos i))]
        · simp only [d, inv_pow, Real.sq_sqrt (le_of_lt (hW_pos j))]
      have hprod : ((d j)⁻¹ * (((i.val + 1 : ℕ) : ℝ) * (((i.val + 1 : ℕ) : ℝ) - 1)) * d i) * (d j * d i) =
          ((d i)⁻¹ * (((m : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1)) * d j) * (d j * d i) := by
        have h1' : ((d j)⁻¹ * (((i.val + 1 : ℕ) : ℝ) * (((i.val + 1 : ℕ) : ℝ) - 1)) * d i) * (d j * d i) =
            (((i.val + 1 : ℕ) : ℝ) * (((i.val + 1 : ℕ) : ℝ) - 1)) * (d i) ^ 2 := by
          field_simp [hd_ne j]
        have h2' : ((d i)⁻¹ * (((m : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1)) * d j) * (d j * d i) =
            (((m : ℝ) - ((j.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((j.val + 1 : ℕ) : ℝ) - 1)) * (d j) ^ 2 := by
          field_simp [hd_ne i]
        rw [h1', h2', hsq.1, hsq.2]
        have hWi : W i ≠ 0 := ne_of_gt (hW_pos i)
        have hWj : W j ≠ 0 := ne_of_gt (hW_pos j)
        field_simp [hWi, hWj]
        linarith
      exact mul_right_cancel₀ (mul_ne_zero (hd_ne j) (hd_ne i)) hprod
    · by_cases hji : i.val + 1 = j.val
      · have h1 : (i.val + 1) + 1 = j.val + 1 := by omega
        have h2 : ¬ (j.val + 1 + 1 = i.val + 1) := by omega
        have h3 : ¬ (j.val + 1 = i.val + 1) := by omega
        have h4 : j.val + 1 = i.val + 1 + 1 := by omega
        rw [if_neg h2, if_neg h3, if_pos h4, if_pos h1]
        have hratio : W i * (((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - 1)) =
            W j * (((m : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((i.val + 1 : ℕ) : ℝ) - 1)) := by
          have hji_nat : j.val = i.val + 1 := by omega
          have hjlt := j.isLt
          have hilt := i.isLt
          have hm1 : m - 1 - i.val = (m - 1 - j.val) + 1 := by omega
          have hm2 : m - 2 - i.val = (m - 2 - j.val) + 1 := by omega
          have hfac1 : (j.val + 1).factorial = (j.val + 1) * (i.val + 1).factorial := by
            rw [hji_nat, Nat.factorial_succ]
          have hfac2 : j.val.factorial = j.val * i.val.factorial := by
            rw [hji_nat, Nat.factorial_succ]
          have hfac3 : (m - 1 - i.val).factorial = (m - 1 - i.val) * (m - 1 - j.val).factorial := by
            rw [hm1, Nat.factorial_succ]
          have hfac4 : (m - 2 - i.val).factorial = (m - 2 - i.val) * (m - 2 - j.val).factorial := by
            rw [hm2, Nat.factorial_succ]
          have hcast1 : ((j.val + 1 : ℕ) : ℝ) - 1 = (j.val : ℝ) := by push_cast; ring
          have hcast2 : (m : ℝ) - ((i.val + 1 : ℕ) : ℝ) = ((m - 1 - i.val : ℕ) : ℝ) := by
            have hm_r : (m : ℝ) = ((m - 1 - i.val : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) := by
              exact_mod_cast (show m = (m - 1 - i.val) + (i.val + 1) by omega)
            linarith
          have hcast3 : (m : ℝ) - ((i.val + 1 : ℕ) : ℝ) - 1 = ((m - 2 - i.val : ℕ) : ℝ) := by
            have hm_r : (m : ℝ) = ((m - 2 - i.val : ℕ) : ℝ) + ((i.val + 1 : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show m = (m - 2 - i.val) + (i.val + 1) + 1 by omega)
            linarith
          rw [hcast3, hcast2, hcast1]
          simp only [W, hfac1, hfac2, hfac3, hfac4]
          push_cast
          ring
        have hsq : (d i) ^ 2 = (W i)⁻¹ ∧ (d j) ^ 2 = (W j)⁻¹ := by
          constructor
          · simp only [d, inv_pow, Real.sq_sqrt (le_of_lt (hW_pos i))]
          · simp only [d, inv_pow, Real.sq_sqrt (le_of_lt (hW_pos j))]
        have hprod : ((d j)⁻¹ * (((m : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((i.val + 1 : ℕ) : ℝ) - 1)) * d i) * (d i * d j) =
            ((d i)⁻¹ * (((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - 1)) * d j) * (d i * d j) := by
          have h1' : ((d j)⁻¹ * (((m : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((i.val + 1 : ℕ) : ℝ) - 1)) * d i) * (d i * d j) =
              (((m : ℝ) - ((i.val + 1 : ℕ) : ℝ)) * ((m : ℝ) - ((i.val + 1 : ℕ) : ℝ) - 1)) * (d i) ^ 2 := by
            field_simp [hd_ne j]
          have h2' : ((d i)⁻¹ * (((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - 1)) * d j) * (d i * d j) =
              (((j.val + 1 : ℕ) : ℝ) * (((j.val + 1 : ℕ) : ℝ) - 1)) * (d j) ^ 2 := by
            field_simp [hd_ne i]
          rw [h1', h2', hsq.1, hsq.2]
          have hWi : W i ≠ 0 := ne_of_gt (hW_pos i)
          have hWj : W j ≠ 0 := ne_of_gt (hW_pos j)
          field_simp [hWi, hWj]
          linarith
        exact mul_right_cancel₀ (mul_ne_zero (hd_ne i) (hd_ne j)) hprod
      · by_cases heq : i = j
        · subst heq; rfl
        · have hv : i.val ≠ j.val := fun h => heq (Fin.ext h)
          have h1 : ¬ (j.val + 1 + 1 = i.val + 1) := by omega
          have h2 : ¬ (j.val + 1 = i.val + 1) := by omega
          have h3 : ¬ (j.val + 1 = i.val + 1 + 1) := by omega
          have h4 : ¬ (i.val + 1 + 1 = j.val + 1) := by omega
          have h5 : ¬ (i.val + 1 = j.val + 1) := by omega
          have h6 : ¬ (i.val + 1 = j.val + 1 + 1) := by omega
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4, if_neg h5, if_neg h6]
          ring
  have hchar_eq : (Mint m w).charpoly = S.charpoly := by
    have hsim : S = Dinv * Mint m w * D := rfl
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hDDinv, Matrix.one_mul]
  have hcharC : ((Mint m w).map Complex.ofReal).charpoly = (S.map Complex.ofReal).charpoly := by
    have hmap : ∀ X : Matrix (Fin (m - 1)) (Fin (m - 1)) ℝ,
        (X.map Complex.ofReal).charpoly = X.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ) := by
      intro X
      exact Matrix.charpoly_map X (Complex.ofRealHom : ℝ →+* ℂ)
    rw [hmap, hmap, hchar_eq]
  rw [hcharC] at hz
  exact im_eq_zero_of_isSymm S hS_symm hz

private lemma main_proof :
    ∀ (m : ℕ) (w : ℝ) (z : ℂ),
      z ∈ ((Tmat m w).map Complex.ofReal).charpoly.roots → z.im = 0 := by
  intro m w z hz
  -- First show (Tmat m w).charpoly = (Mmat m w).charpoly via similarity with Pmat m
  have hchar_TM : (Tmat m w).charpoly = (Mmat m w).charpoly := by
    let P := Pmat m
    have hdet : IsUnit P.det := isUnit_iff_ne_zero.mpr (Pmat_det_ne_zero m)
    have hPinv : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hdet
    have hPPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hdet
    have hsim : Mmat m w = P⁻¹ * Tmat m w * P := by
      calc Mmat m w = (P⁻¹ * P) * Mmat m w := by rw [hPinv, Matrix.one_mul]
        _ = P⁻¹ * (P * Mmat m w) := by rw [Matrix.mul_assoc]
        _ = P⁻¹ * (Tmat m w * P) := by rw [← Tmat_mul_Pmat]
        _ = P⁻¹ * Tmat m w * P := by rw [Matrix.mul_assoc]
    rw [hsim, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hPPinv, Matrix.one_mul]
  have hmap_char : ∀ {k : ℕ} (X : Matrix (Fin k) (Fin k) ℝ),
      (X.map Complex.ofReal).charpoly = X.charpoly.map (Complex.ofRealHom : ℝ →+* ℂ) := fun X =>
    Matrix.charpoly_map X (Complex.ofRealHom : ℝ →+* ℂ)
  rw [hmap_char, hchar_TM] at hz
  by_cases hm0 : m = 0
  · subst hm0
    have hS : (Mmat 0 w).IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
    rw [← hmap_char] at hz
    exact im_eq_zero_of_isSymm (Mmat 0 w) hS hz
  · by_cases hm1 : m = 1
    · subst hm1
      have hS : (Mmat 1 w).IsSymm := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Mmat]
      rw [← hmap_char] at hz
      exact im_eq_zero_of_isSymm (Mmat 1 w) hS hz
    · have hm2 : 2 ≤ m := by omega
      rw [charpoly_Mmat_eq m w hm2] at hz
      simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at hz
      have hne1 : (Polynomial.X - Polynomial.C (Complex.ofRealHom (Mmat m w ⟨0, by omega⟩ ⟨0, by omega⟩))) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero _
      have hne2 : (Polynomial.X - Polynomial.C (Complex.ofRealHom (Mmat m w ⟨m, by omega⟩ ⟨m, by omega⟩))) ≠ 0 :=
        Polynomial.X_sub_C_ne_zero _
      have hne3 : (Mint m w).charpoly.map (Complex.ofRealHom : ℝ →+* ℂ) ≠ 0 := by
        rw [← hmap_char]
        exact (Matrix.charpoly_monic _).ne_zero
      rw [Polynomial.roots_mul (mul_ne_zero (mul_ne_zero hne1 hne2) hne3),
          Polynomial.roots_mul (mul_ne_zero hne1 hne2),
          Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
          Multiset.mem_add, Multiset.mem_add, Multiset.mem_singleton, Multiset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | hz3
      · simp
      · simp
      · rw [← hmap_char] at hz3
        exact im_eq_zero_of_Mint m w hm2 hz3

end OMA.P_mo_181994

theorem OMA.solution : type_of% @OMA.S_mo_181994.main := OMA.P_mo_181994.main_proof
