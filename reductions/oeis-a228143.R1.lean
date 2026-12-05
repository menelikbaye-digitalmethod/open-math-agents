import OMAStatements.S_oeis_a228143


namespace AperyHankel

/-- A geometric progression modulo M forces a full power of M in each Hankel determinant. -/
theorem geometric_hankel_dvd (f : ℕ → ℕ) (M c : ℤ)
    (h : ∀ k, M ∣ (f (k+1) : ℤ) - c * (f k : ℤ)) (n : ℕ) :
    M^n ∣ (Matrix.of fun i j : Fin (n+1) => (f (i.val+j.val) : ℤ)).det := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => (f (i.val+j.val) : ℤ)
  let D : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
    Matrix.of fun i j => Fin.cases (A 0 j)
      (fun k => ((f (k.val+j.val+1) : ℤ) - c * (f (k.val+j.val) : ℤ)) / M) i
  let v : Fin (n+1) → ℤ := Fin.cases 1 (fun _ => M)
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of fun i j => v i * D i j
  have eq : A.det = B.det := by
    apply Matrix.det_eq_of_forall_row_eq_smul_add_pred (fun _ => c)
    · intro j
      simp [B, D, v]
    · intro i j
      change (f (i.val+1+j.val) : ℤ) =
        M * (((f (i.val+j.val+1) : ℤ) - c * (f (i.val+j.val) : ℤ)) / M) +
          c * (f (i.val+j.val) : ℤ)
      rw [mul_comm M, Int.ediv_mul_cancel (h _), Nat.add_right_comm i.val 1 j.val]
      ring
  have fact : B.det = M^n * D.det := by
    change (Matrix.of fun i j => v i * D i j).det = _
    rw [Matrix.det_mul_column, Fin.prod_univ_succ]
    simp [v]
  exact ⟨D.det, eq.trans fact⟩

theorem anti_isometry_singular {K : Type*} [Field K] {n : ℕ}
    (odd : Odd n) (two : (2 : K) ≠ 0) (H G : Matrix (Fin n) (Fin n) K)
    (detG : G.det = 1) (conj : G.transpose * H * G = -H) : H.det = 0 := by
  have e := congrArg Matrix.det conj
  simp only [Matrix.det_mul, Matrix.det_transpose, detG, one_mul, mul_one,
    Matrix.det_neg, Fintype.card_fin, odd.neg_one_pow, neg_one_mul] at e
  apply (mul_eq_zero.mp (show 2 * H.det = 0 by linear_combination e)).resolve_left two

theorem skew_singular {K : Type*} [Field K] {n : ℕ}
    (odd : Odd n) (two : (2 : K) ≠ 0) (H : Matrix (Fin n) (Fin n) K)
    (skew : H.transpose = -H) : H.det = 0 := by
  have e := congrArg Matrix.det skew
  simp only [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin, odd.neg_one_pow,
    neg_one_mul] at e
  apply (mul_eq_zero.mp (show 2 * H.det = 0 by linear_combination e)).resolve_left two

end AperyHankel


open MeasureTheory Filter
open scoped BigOperators Matrix

namespace AperyHankel

/-- An atomless probability measure with all moments finite has strictly positive Hankel determinants. -/
theorem moment_hankel_positive (f : ℕ → ℕ) (μ : Measure ℝ)
    [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (integ : ∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ)
    (mom : ∀ k : ℕ, ∫ t : ℝ, t^k ∂μ = (f k : ℝ)) (n : ℕ) :
    0 < (Matrix.of fun i j : Fin (n+1) => (f (i.val+j.val) : ℤ)).det := by
  classical
  let A : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
    Matrix.of fun i j => (f (i.val+j.val) : ℝ)
  have PD : A.PosDef := by
    apply Matrix.posDef_iff_dotProduct_mulVec.mpr
    constructor
    · ext i j
      simp [A, Matrix.conjTranspose_apply, Nat.add_comm]
    · intro v hv
      let P : Polynomial ℝ := ∑ i : Fin (n+1), Polynomial.monomial i.val (v i)
      have p_ne : P ≠ 0 := by
        intro eq
        apply hv
        funext i
        have val := congrArg (fun p : Polynomial ℝ => p.coeff i.val) eq
        simpa [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial,
          Fin.val_inj] using val
      have eval (t : ℝ) : P.eval t = ∑ i : Fin (n+1), v i * t^i.val := by
        simp [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial]
      let term (i j : Fin (n+1)) (t : ℝ) := (v i * v j) * t^(i.val+j.val)
      have square (t : ℝ) : (P.eval t)^2 = ∑ i, ∑ j, term i j t := by
        rw [eval, pow_two, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [term, pow_add]
        ring
      have it (i j) : Integrable (term i j) μ := (integ _).const_mul _
      have ir (i) : Integrable (fun t => ∑ j, term i j t) μ :=
        integrable_finsetSum _ fun j _ => it i j
      have isq : Integrable (fun t => (P.eval t)^2) μ := by
        simp_rw [square]
        exact integrable_finsetSum _ fun i _ => ir i
      have roots := (Polynomial.finite_setOfPred_isRoot p_ne).countable.ae_notMem μ
      have pos : 0 < ∫ t, (P.eval t)^2 ∂μ := by
        apply lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) 
        intro eq
        have zero := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) isq).mp eq.symm
        obtain ⟨t, ht, hz⟩ := (roots.and zero).exists
        apply ht
        change P.eval t = 0
        change (P.eval t)^2 = 0 at hz
        exact (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz
      have val : (∫ t, (P.eval t)^2 ∂μ) = star v ⬝ᵥ (A *ᵥ v) := by
        simp_rw [square]
        rw [integral_finsetSum _ fun i _ => ir i]
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, A, Matrix.of_apply]
        apply Finset.sum_congr rfl
        intro i _
        rw [integral_finsetSum _ fun j _ => it i j, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        simp only [term, integral_const_mul, mom]
        ring
      rwa [← val]
  have det_pos := PD.det_pos
  have cast : ((Matrix.of fun i j : Fin (n+1) => (f (i.val+j.val) : ℤ)).det : ℝ) = A.det := by
    rw [Int.cast_det]
    congr 1
  rw [← cast] at det_pos
  exact_mod_cast det_pos

end AperyHankel

namespace OMA.R_oeis_a228143_R1

open OMA.S_oeis_a228143 MeasureTheory
open scoped Kronecker

/-- Nonzero diffuse moment representations for both Apéry sequences. -/
def H1 : Prop := ∀ f : ℕ → ℕ, (f = apery ∨ f = apery') →
  ∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ NullSingletonClass μ ∧
    (∀ k : ℕ, Integrable (fun t : ℝ => t^k) μ) ∧
    ∀ k : ℕ, ∫ t : ℝ, t^k ∂μ = (f k : ℝ)

/-- Local coefficient congruences supply a factor of 24 or 10 for each successive row. -/
def H2 : Prop :=
  (∀ k, (24 : ℤ) ∣ (apery (k+1) : ℤ) - 5*(apery k : ℤ)) ∧
  (∀ k, (10 : ℤ) ∣ (apery' (k+1) : ℤ) - 3*(apery' k : ℤ))

/-- The normalized projective symmetry acts as an anti-isometry for the nonsquare classes. -/
def H3 : Prop := ∀ (p : ℕ) [Fact p.Prime],
  (p%40=13 ∨ p%40=17 ∨ p%40=33 ∨ p%40=37) →
  let K := AlgebraicClosure (ZMod p)
  let d := (p-1)/2+1
  let H : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (apery' (i.val+j.val) : K)
  ∃ G : Matrix (Fin d) (Fin d) K, G.det = 1 ∧ G.transpose * H * G = -H

/-- In the two quaternionic classes, a basis of one J-eigenspace and its image under G
turn the Hankel form into a two-by-two alternating form tensored with a skew form. -/
def H4 : Prop := ∀ (p : ℕ) [Fact p.Prime], (p%40=11 ∨ p%40=19) →
  let K := AlgebraicClosure (ZMod p)
  let d := (p-1)/2+1
  let r := (p+1)/4
  let H : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (apery' (i.val+j.val) : K)
  ∃ (e : Fin d ≃ Fin 2 × Fin r) (U : Matrix (Fin d) (Fin d) K)
    (A : Matrix (Fin 2) (Fin 2) K) (C : Matrix (Fin r) (Fin r) K),
    U.det ≠ 0 ∧ C.transpose = -C ∧
    Matrix.reindex e e (U.transpose * H * U) = A ⊗ₖ C

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a228143.main := by
  intro measures congruences symmetry quaternion
  have positive (f : ℕ → ℕ) (hf : f = apery ∨ f = apery') (n : ℕ) : 0 < hankel f n := by
    obtain ⟨μ, prob, diffuse, integ, mom⟩ := measures f hf
    letI := prob
    letI := diffuse
    exact AperyHankel.moment_hankel_positive f μ integ mom n
  refine ⟨fun n => ⟨positive _ (.inl rfl) n,
    AperyHankel.geometric_hankel_dvd _ _ _ congruences.1 n⟩,
    fun n => ⟨positive _ (.inr rfl) n,
    AperyHankel.geometric_hankel_dvd _ _ _ congruences.2 n⟩, ?_⟩
  intro p prime floorOdd h31 h39
  letI : Fact p.Prime := ⟨prime⟩
  let K := AlgebraicClosure (ZMod p)
  let d := (p-1)/2+1
  let H : Matrix (Fin d) (Fin d) K := Matrix.of fun i j => (apery' (i.val+j.val) : K)
  obtain ⟨s, hs⟩ := floorOdd
  have p10 : 10 ≤ p := by omega
  have podd := prime.odd_of_ne_two (by omega)
  have n5 : p % 5 ≠ 0 := by
    intro eq
    have := (Nat.dvd_prime prime).mp (Nat.dvd_of_mod_eq_zero eq)
    omega
  have two : (2 : K) ≠ 0 := by
    intro eq
    have hp2 := (CharP.cast_eq_zero_iff K p 2).mp (by simpa using eq)
    exact (by omega : ¬ p ≤ 2) (Nat.le_of_dvd (by decide) hp2)
  apply (CharP.intCast_eq_zero_iff K p _).mp
  have cast : ((hankel apery' ((p-1)/2) : ℤ) : K) = H.det := by
    unfold hankel
    rw [Int.cast_det]
    apply congrArg Matrix.det
    ext i j
    simp [H]
  rw [cast]
  rcases (show (p%40=13 ∨ p%40=17 ∨ p%40=33 ∨ p%40=37) ∨
      (p%40=11 ∨ p%40=19) by
    have div : p/10 = 4*(p/40)+(p%40)/10 := by
      conv_lhs => rw [← Nat.div_add_mod p 40]
      rw [show 40*(p/40)=10*(4*(p/40)) by ring, Nat.mul_add_div (by decide : 0 < 10)]
    have floor : (p%40/10)%2=1 := by omega
    have odd : (p%40)%2=1 := by
      rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 40)]
      exact Nat.odd_iff.mp podd
    have five : (p%40)%5≠0 := by
      rwa [Nat.mod_mod_of_dvd _ (by decide : 5 ∣ 40)]
    have table : ∀ t : Fin 40, t.val%2=1 → t.val%5≠0 → (t.val/10)%2=1 →
        t.val≠31 → t.val≠39 →
        (t.val=13 ∨ t.val=17 ∨ t.val=33 ∨ t.val=37) ∨ (t.val=11 ∨ t.val=19) := by decide
    exact table ⟨p%40,Nat.mod_lt _ (by decide)⟩ odd five floor h31 h39) with ns | sq
  · obtain ⟨G, hG, hanti⟩ := symmetry p ns
    apply AperyHankel.anti_isometry_singular _ two H G hG hanti
    exact Nat.odd_iff.mpr (by dsimp [d]; omega)
  · obtain ⟨e,U,A,C,u,sk,iso⟩ := quaternion p sq
    have odd : Odd ((p+1)/4) := Nat.odd_iff.mpr (by omega)
    have zero := AperyHankel.skew_singular odd two C sk
    have eq := congrArg Matrix.det iso
    simp only [Matrix.det_reindex_self, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_kronecker, Fintype.card_fin, zero, zero_pow (by decide : 2 ≠ 0), mul_zero] at eq
    have van : U.det * H.det * U.det = 0 := eq
    rcases mul_eq_zero.mp van with prod | z
    · exact (mul_eq_zero.mp prod).resolve_left u
    · exact (u z).elim

end OMA.R_oeis_a228143_R1
