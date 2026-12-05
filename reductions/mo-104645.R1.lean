import OMAStatements.S_mo_104645
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.InnerProductSpace.JointEigenspace

open scoped BigOperators
open Set

namespace MatrixPolynomialDiagonal

private def polynomial {n : ℕ} (c : Fin n → ℝ) (t : ℝ) : ℝ :=
  t^n - ∑ i : Fin n, 2*c i*t^i.val

private theorem power_ratio {t : ℝ} (pos : 0 < t) {i n : ℕ} (le : i ≤ n) :
    t^i/t^n = 1/t^(n-i) := by
  have fact : t^n = t^i * t^(n-i) := by rw [← pow_add,Nat.add_sub_cancel' le]
  rw [fact]
  field_simp [pos.ne']

private theorem divide_polynomial {n : ℕ} (c : Fin n → ℝ) {t : ℝ} (pos : 0 < t) :
    polynomial c t/t^n = 1-∑ i : Fin n, 2*c i/t^(n-i.val) := by
  unfold polynomial
  rw [sub_div,div_self (pow_ne_zero _ pos.ne'),Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_div_assoc,power_ratio pos i.isLt.le]
  rw [mul_one_div]

private theorem normalized_increases {n : ℕ} (nPos : 0 < n)
    (c : Fin n → ℝ) (positive : ∀ i, 0 < c i) :
    StrictMonoOn (fun t => polynomial c t/t^n) (Ioi 0) := by
  intro s sPos t tPos rise
  have sp : 0 < s := sPos
  have tp : 0 < t := tPos
  change polynomial c s/s^n < polynomial c t/t^n
  rw [divide_polynomial c sp,divide_polynomial c tp]
  apply sub_lt_sub_left
  have compare (i : Fin n) : 2*c i/t^(n-i.val) < 2*c i/s^(n-i.val) := by
    have powers : s^(n-i.val) < t^(n-i.val) :=
      pow_lt_pow_left₀ rise sp.le (by omega : n-i.val ≠ 0)
    have inverses := one_div_lt_one_div_of_lt (pow_pos sp _) powers
    have cPos : 0 < 2*c i := by linarith only [positive i]
    simpa only [mul_one_div] using mul_lt_mul_of_pos_left inverses cPos
  exact Finset.sum_lt_sum (fun i _ => (compare i).le)
    ⟨⟨0,nPos⟩,Finset.mem_univ _,compare ⟨0,nPos⟩⟩

theorem sign_of_root {n : ℕ} (nPos : 0 < n) {c : Fin n → ℝ}
    (positive : ∀ i, 0 < c i) {x r : ℝ}
    (xp : 0 < x) (rp : 0 < r) (root : polynomial c r = 0) :
    0 ≤ (x-r)*polynomial c x ∧
    ((x-r)*polynomial c x = 0 ↔ x=r) := by
  have increases := normalized_increases nPos c positive
  rcases lt_trichotomy x r with low | eq | high
  · have less := increases xp rp low
    change polynomial c x/x^n < polynomial c r/r^n at less
    rw [root,zero_div] at less
    have negative : polynomial c x < 0 := by
      by_contra! nonneg
      exact (not_lt_of_ge (div_nonneg nonneg (pow_nonneg xp.le _))) less
    have good := mul_pos_of_neg_of_neg (sub_neg.mpr low) negative
    exact ⟨good.le,⟨fun z => (good.ne' z).elim,fun h => (low.ne h).elim⟩⟩
  · subst x
    simp
  · have more := increases rp xp high
    change polynomial c r/r^n < polynomial c x/x^n at more
    rw [root,zero_div] at more
    have pos : 0 < polynomial c x := (div_pos_iff_of_pos_right (pow_pos xp _)).mp more
    have good := mul_pos (sub_pos.mpr high) pos
    exact ⟨good.le,⟨fun z => (good.ne' z).elim,fun h => (high.ne h.symm).elim⟩⟩

theorem positive_root {n : ℕ} (nPos : 0 < n) (c : Fin n → ℝ)
    (positive : ∀ i, 0 < c i) : ∃ r : ℝ, 0 < r ∧ polynomial c r = 0 := by
  let first : Fin n := ⟨0,nPos⟩
  have start : polynomial c 0 < 0 := by
    unfold polynomial
    rw [zero_pow nPos.ne',zero_sub,neg_neg_iff_pos]
    have term : 0 < 2*c first*(0:ℝ)^first.val := by
      change 0 < 2*c first*(0:ℝ)^0
      simp only [pow_zero,mul_one]
      linarith only [positive first]
    have nonnegative (j : Fin n) : 0 ≤ 2*c j*(0:ℝ)^j.val :=
      mul_nonneg (by linarith only [positive j]) (pow_nonneg (by norm_num) _)
    exact term.trans_le (Finset.single_le_sum (f := fun j => 2*c j*(0:ℝ)^j.val)
      (fun j _ => nonnegative j) (Finset.mem_univ first))
  let R := 1+∑ i : Fin n, 2*c i
  have Rone : 1 ≤ R := by
    dsimp [R]
    have nonnegative : 0 ≤ ∑ i : Fin n, 2*c i :=
      Finset.sum_nonneg fun i _ => by linarith only [positive i]
    linarith
  have Rpos : 0 < R := by linarith
  have finish : 0 < polynomial c R := by
    have each (i : Fin n) : R^i.val ≤ R^(n-1) := pow_le_pow_right₀ Rone (by omega)
    have total : ∑ i : Fin n, 2*c i*R^i.val ≤ (∑ i : Fin n, 2*c i)*R^(n-1) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (each i) (by linarith only [positive i])
    have top : R^n = R^(n-1)*R := by rw [← pow_succ,show n-1+1=n by omega]
    unfold polynomial
    rw [top]
    have gap : (R-(∑ i : Fin n, 2*c i))*R^(n-1) = R^(n-1) := by
      have diff : R-(∑ i : Fin n, 2*c i) = 1 := by dsimp [R]; ring
      rw [diff,one_mul]
    have positivePower : 0 < R^(n-1) := pow_pos Rpos _
    nlinarith only [gap,positivePower,total]
  have cont : Continuous (polynomial c) := by unfold polynomial; fun_prop
  obtain ⟨r,inside,root⟩ := intermediate_value_Icc Rpos.le cont.continuousOn
    (show 0 ∈ Icc (polynomial c 0) (polynomial c R) from ⟨start.le,finish.le⟩)
  have rp : 0 < r := by
    have nonneg : 0 ≤ r := inside.1
    by_contra! h
    have zero : r = 0 := le_antisymm h nonneg
    rw [zero] at root
    exact start.ne root
  exact ⟨r,rp,root⟩

end MatrixPolynomialDiagonal


open scoped BigOperators

namespace MatrixPolynomialDiagonal

theorem weighted_rigidity {d : ℕ} (x r : Fin d → ℝ)
    (w g : Fin d → Fin d → ℝ)
    (weights : ∀ j k, 0 ≤ w j k)
    (row : ∀ j, ∑ k, w j k*g j k = 0)
    (column : ∀ k, ∑ j, w j k*g j k = 0)
    (sign : ∀ j k, 0 ≤ (x k-r j)*g j k)
    (zero : ∀ j k, (x k-r j)*g j k = 0 → x k=r j) :
    ∀ j k, 0 < w j k → x k=r j := by
  let q (j k : Fin d) := w j k*((x k-r j)*g j k)
  have nonneg (j k : Fin d) : 0 ≤ q j k := mul_nonneg (weights j k) (sign j k)
  have shape (j k : Fin d) :
      q j k = (w j k*g j k)*x k-(w j k*g j k)*r j := by dsimp [q]; ring
  have first : ∑ j, ∑ k, (w j k*g j k)*x k = 0 := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul,column,zero_mul,Finset.sum_const_zero]
  have second : ∑ j, ∑ k, (w j k*g j k)*r j = 0 := by
    simp_rw [← Finset.sum_mul,row,zero_mul,Finset.sum_const_zero]
  have total : ∑ j, ∑ k, q j k = 0 := by
    simp_rw [shape,Finset.sum_sub_distrib]
    rw [first,second,sub_self]
  intro j k wPos
  have rowBound : q j k ≤ ∑ a, q j a :=
    Finset.single_le_sum (fun a _ => nonneg j a) (Finset.mem_univ k)
  have totalBound : (∑ a, q j a) ≤ ∑ b, ∑ a, q b a :=
    Finset.single_le_sum (fun b _ => Finset.sum_nonneg fun a _ => nonneg b a)
      (Finset.mem_univ j)
  have vanished : q j k = 0 := by
    apply le_antisymm _ (nonneg j k)
    have bound := rowBound.trans totalBound
    rwa [total] at bound
  exact zero j k ((mul_eq_zero.mp vanished).resolve_left wPos.ne')

end MatrixPolynomialDiagonal


open Matrix OMA.S_mo_104645
open scoped BigOperators

namespace MatrixPolynomialDiagonal

private theorem diagonal_value {d n : ℕ} (c : Fin n → Fin d → ℝ) (r : Fin d → ℝ) :
    G (fun i => diagonal (c i)) (diagonal r) =
      diagonal (fun j => polynomial (fun i => c i j) (r j)) := by
  ext j k
  by_cases same : j = k
  · subst k
    simp only [G,polynomial,Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,
      Matrix.diagonal_pow,Matrix.mul_diagonal,
      Matrix.diagonal_apply_eq,Pi.pow_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · simp [G,Matrix.sum_apply,Matrix.diagonal_pow,same]

private theorem spectral_power {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (h : X.IsHermitian) (j : ℕ) :
    X^j = (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) *
      diagonal (fun l => h.eigenvalues l ^ j) *
      star (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) := by
  let F := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) h.eigenvectorUnitary
  have diagonalized : X = F (diagonal h.eigenvalues) := by
    simpa [F,Function.comp_def] using h.spectral_theorem
  calc
    X^j = F (diagonal h.eigenvalues)^j := congrArg (fun M => M^j) diagonalized
    _ = F ((diagonal h.eigenvalues)^j) := (map_pow F _ _).symm
    _ = _ := by rw [Matrix.diagonal_pow]; rfl

private theorem expanded_power {d : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (h : X.IsHermitian) (p : ℕ) (j : Fin d) :
    (X^p) j j = ∑ k, (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k ^ 2 *
      h.eigenvalues k ^ p := by
  rw [spectral_power h,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,star_trivial]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem algebra_rows {d n : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (h : X.IsHermitian) (c : Fin n → Fin d → ℝ)
    (root : G (fun i => diagonal (c i)) X = 0) (j : Fin d) :
    ∑ k, (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k ^ 2 *
      polynomial (fun i => c i j) (h.eigenvalues k) = 0 := by
  let w (k : Fin d) := (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k ^ 2
  let x := h.eigenvalues
  have raw := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M j j) root
  change (G (fun i => diagonal (c i)) X) j j = 0 at raw
  simp only [G,Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,
    Matrix.diagonal_mul,Matrix.mul_diagonal,expanded_power h] at raw
  change (∑ k, w k*x k^n) - ∑ i : Fin n, (c i j*(∑ k, w k*x k^i.val) +
    (∑ k, w k*x k^i.val)*c i j) = 0 at raw
  change ∑ k, w k*polynomial (fun i => c i j) (x k) = 0
  simp only [polynomial]
  simp_rw [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  have swapped :
      ∑ k, ∑ i : Fin n, w k*(2*c i j*x k^i.val) =
        ∑ i : Fin n, (c i j*(∑ k, w k*x k^i.val) +
          (∑ k, w k*x k^i.val)*c i j) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,Finset.sum_mul,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rwa [swapped]

private theorem conjugated_coefficient {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℝ)
    (c : Fin d → ℝ) (k : Fin d) :
    (Unitary.conjStarAlgAut ℝ _ (star U) (diagonal c)) k k =
      ∑ j, (U : Matrix (Fin d) (Fin d) ℝ) j k ^ 2 * c j := by
  rw [Unitary.conjStarAlgAut_star_apply,Matrix.mul_apply]
  simp only [Matrix.mul_diagonal,Matrix.star_apply,star_trivial]
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem algebra_columns {d n : ℕ} {X : Matrix (Fin d) (Fin d) ℝ}
    (h : X.IsHermitian) (c : Fin n → Fin d → ℝ)
    (root : G (fun i => diagonal (c i)) X = 0) (k : Fin d) :
    ∑ j, (h.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ) j k ^ 2 *
      polynomial (fun i => c i j) (h.eigenvalues k) = 0 := by
  let U := h.eigenvectorUnitary
  let F := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) (star U)
  let w (j : Fin d) := (U : Matrix (Fin d) (Fin d) ℝ) j k ^ 2
  let x := h.eigenvalues
  have FX : F X = diagonal x := by
    simpa [F,U,x,Function.comp_def] using h.conjStarAlgAut_star_eigenvectorUnitary
  have transformed : F (G (fun i => diagonal (c i)) X) = 0 := by rw [root,map_zero]
  simp only [G,map_sub,map_pow,map_sum,map_add,map_mul,FX,Matrix.diagonal_pow] at transformed
  have raw := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k k) transformed
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.add_apply,Matrix.mul_diagonal,
    Matrix.diagonal_mul,Matrix.diagonal_apply_eq,Matrix.zero_apply,Pi.pow_apply] at raw
  have coefficients (i : Fin n) : F (diagonal (c i)) k k = ∑ j, w j*c i j :=
    conjugated_coefficient U (c i) k
  simp_rw [coefficients] at raw
  have columnWeight := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => M k k)
    (Unitary.coe_star_mul_self U)
  have weights : ∑ j, w j = 1 := by
    simpa only [w,Matrix.mul_apply,Matrix.star_apply,star_trivial,Matrix.one_apply_eq,pow_two]
      using columnWeight
  change ∑ j, w j*polynomial (fun i => c i j) (x k) = 0
  simp only [polynomial]
  simp_rw [mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
  rw [← Finset.sum_mul,weights,one_mul]
  have swapped :
      ∑ j, ∑ i : Fin n, w j*(2*c i j*x k^i.val) =
        ∑ i : Fin n, ((∑ j, w j*c i j)*x k^i.val + x k^i.val*(∑ j, w j*c i j)) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rwa [swapped]

theorem diagonal_unique {d n : ℕ} (nPos : 0 < n) (c : Fin n → Fin d → ℝ)
    (positive : ∀ i j, 0 < c i j) :
    ∃! X, X.PosDef ∧ G (fun i => diagonal (c i)) X = 0 := by
  classical
  choose r rPos rRoot using fun j : Fin d => positive_root nPos (fun i => c i j)
    (fun i => positive i j)
  refine ⟨diagonal r,⟨Matrix.posDef_diagonal_iff.mpr rPos,?_⟩,?_⟩
  · rw [diagonal_value]
    simp [rRoot]
  intro X proof
  let h := proof.1.isHermitian
  let x := h.eigenvalues
  let U := h.eigenvectorUnitary
  let w (j k : Fin d) := (U : Matrix (Fin d) (Fin d) ℝ) j k ^ 2
  let g (j k : Fin d) := polynomial (fun i => c i j) (x k)
  have xPos : ∀ k, 0 < x k := h.posDef_iff_eigenvalues_pos.mp proof.1
  have sign (j k : Fin d) := sign_of_root nPos (fun i => positive i j) (xPos k)
    (rPos j) (rRoot j)
  have alignment := weighted_rigidity x r w g
    (fun j k => sq_nonneg _) (algebra_rows h c proof.2) (algebra_columns h c proof.2)
    (fun j k => (sign j k).1) (fun j k => (sign j k).2.mp)
  have action : diagonal r * (U : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * diagonal x := by
    ext j k
    rw [Matrix.diagonal_mul,Matrix.mul_diagonal]
    by_cases vanish : (U : Matrix (Fin d) (Fin d) ℝ) j k = 0
    · simp [vanish]
    · rw [alignment j k (sq_pos_of_ne_zero vanish)]
      ring
  have original : X =
      (U : Matrix (Fin d) (Fin d) ℝ) * diagonal x *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa only [pow_one] using spectral_power h 1
  have unit : (U : Matrix (Fin d) (Fin d) ℝ) *
      star (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_mul_star_self U
  rwa [← action,mul_assoc,unit,mul_one] at original

end MatrixPolynomialDiagonal

namespace MatrixPolynomialDiagonal

open scoped Function

set_option maxHeartbeats 3500000 in
private theorem matrix_commuting_basis {d n : ℕ}
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (positive : ∀ i, (C i).PosDef) (commute : Pairwise (Commute on C)) :
    ∃ U : Matrix.unitaryGroup (Fin d) ℝ, ∃ c : Fin n → Fin d → ℝ,
      ∀ i, Unitary.conjStarAlgAut ℝ _ (star U) (C i) = diagonal (c i) := by
  classical
  let E := EuclideanSpace ℝ (Fin d)
  let T (i : Fin n) : Module.End ℝ E := Matrix.toEuclideanLin (C i)
  have symm (i : Fin n) : (T i).IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (positive i).isHermitian
  have pairwise : Pairwise (Commute on T) := by
    intro i j diff
    change T i * T j = T j * T i
    apply LinearMap.ext
    intro v
    apply WithLp.ofLp_injective
    change C i *ᵥ (C j *ᵥ WithLp.ofLp v) = C j *ᵥ (C i *ᵥ WithLp.ofLp v)
    simp only [mulVec_mulVec,(commute diff).eq]
  let pieces (χ : Fin n → ℝ) : Submodule ℝ E :=
    ⨅ i : Fin n, Module.End.eigenspace (T i) (χ i)
  let Index := ∀ i : Fin n, Module.End.Eigenvalues (T i)
  let value (χ : Index) (i : Fin n) : ℝ := (χ i : ℝ)
  let subspaces (χ : Index) := pieces (value χ)
  have injective : Function.Injective value := by
    intro a b eq
    funext i
    apply Subtype.ext
    change value a i = value b i
    exact congrFun eq i
  have ortho : OrthogonalFamily ℝ (fun χ : Index => subspaces χ)
      (fun χ => (subspaces χ).subtypeₗᵢ) :=
    (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces symm).comp injective
  have total : (⨆ χ : Index, subspaces χ) = ⊤ := by
    apply top_unique
    have all : (⨆ χ, pieces χ) = ⊤ :=
      LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute symm pairwise
    rw [← all]
    refine iSup_le fun tuple => ?_
    by_cases eigenvalues : ∀ i, Module.End.HasEigenvalue (T i) (tuple i)
    · exact le_iSup subspaces (fun i => ⟨tuple i,eigenvalues i⟩)
    · obtain ⟨i,absent⟩ := not_forall.mp eigenvalues
      have bot : Module.End.eigenspace (T i) (tuple i) = ⊥ := by
        by_contra different
        exact absent (Module.End.hasEigenvalue_iff.mpr different)
      have bound : pieces tuple ≤ ⊥ := (iInf_le _ i).trans bot.le
      exact bound.trans bot_le
  have internal : DirectSum.IsInternal subspaces :=
    ortho.isInternal_iff.mpr (by rw [total,Submodule.top_orthogonal_eq_bot])
  have dimension : Module.finrank ℝ E = d := by simp [E]
  let B := internal.subordinateOrthonormalBasis dimension ortho
  let χ (j : Fin d) := value (internal.subordinateOrthonormalBasisIndex dimension j ortho)
  let c (i : Fin n) (j : Fin d) : ℝ := χ j i
  let U : Matrix.unitaryGroup (Fin d) ℝ :=
    ⟨(EuclideanSpace.basisFun (Fin d) ℝ).toBasis.toMatrix B.toBasis,
      (EuclideanSpace.basisFun (Fin d) ℝ).toMatrix_orthonormalBasis_mem_unitary B⟩
  refine ⟨U,c,fun i => ?_⟩
  have eigen (j : Fin d) : T i (B j) = c i j • B j := by
    apply Module.End.mem_eigenspace_iff.mp
    have supported : B j ∈ pieces (χ j) :=
      internal.subordinateOrthonormalBasis_subordinate dimension j ortho
    exact (Submodule.mem_iInf (fun l => Module.End.eigenspace (T l) (χ j l))).mp supported i
  have columns (j : Fin d) :
      (C i) *ᵥ Matrix.col (U : Matrix (Fin d) (Fin d) ℝ) j =
      c i j • Matrix.col (U : Matrix (Fin d) (Fin d) ℝ) j := by
    change (C i) *ᵥ WithLp.ofLp (B j) = c i j • WithLp.ofLp (B j)
    exact congrArg (fun v : E => WithLp.ofLp v) (eigen j)
  have action : C i * (U : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * diagonal (c i) := by
    ext a j
    rw [Matrix.mul_diagonal]
    have entry := congrFun (columns j) a
    simpa [Matrix.mul_apply,Matrix.mulVec,Matrix.col,dotProduct,mul_comm] using entry
  have unit : star (U : Matrix (Fin d) (Fin d) ℝ) *
      (U : Matrix (Fin d) (Fin d) ℝ) = 1 := by
    simpa only [Unitary.coe_star] using Unitary.coe_star_mul_self U
  rw [Unitary.conjStarAlgAut_star_apply,mul_assoc,action,← mul_assoc,unit,one_mul]

theorem commuting_unique {d n : ℕ} (nPos : 0 < n)
    (C : Fin n → Matrix (Fin d) (Fin d) ℝ)
    (positive : ∀ i, (C i).PosDef) (commute : Pairwise (Commute on C)) :
    ∃! X, X.PosDef ∧ G C X = 0 := by
  obtain ⟨U,c,hdiag⟩ := matrix_commuting_basis C positive commute
  let F := Unitary.conjStarAlgAut ℝ (Matrix (Fin d) (Fin d) ℝ) (star U)
  have preserves (X : Matrix (Fin d) (Fin d) ℝ) : (F X).PosDef ↔ X.PosDef := by
    dsimp only [F]
    rw [Unitary.conjStarAlgAut_star_apply]
    exact (Units.isUnit (Unitary.toUnits U)).posDef_star_left_conjugate_iff
  have cPos (i : Fin n) (j : Fin d) : 0 < c i j := by
    have pd := (preserves (C i)).mpr (positive i)
    change (F (C i)).PosDef at pd
    rw [show F (C i) = diagonal (c i) from hdiag i] at pd
    exact (Matrix.posDef_diagonal_iff.mp pd) j
  have transport (X : Matrix (Fin d) (Fin d) ℝ) :
      F (G C X) = G (fun i => diagonal (c i)) (F X) := by
    have each (i : Fin n) : F (C i) = diagonal (c i) := hdiag i
    simp only [G,map_sub,map_pow,map_sum,map_mul,map_add,each]
  obtain ⟨D,⟨pd,root⟩,unique⟩ := diagonal_unique nPos c cPos
  let X := F.symm D
  have image : F X = D := F.apply_symm_apply D
  refine ⟨X,⟨(preserves X).mp (by rwa [image]),?_⟩,?_⟩
  · apply F.injective
    change F (G C X) = F 0
    rw [transport,image,root,map_zero]
  · intro Y hy
    apply F.injective
    change F Y = F X
    rw [image]
    apply unique
    refine ⟨(preserves Y).mpr hy.1,?_⟩
    rw [← transport,hy.2,map_zero]

end MatrixPolynomialDiagonal

open scoped Function

namespace OMA.R_mo_104645_R1

open Matrix OMA.S_mo_104645
open scoped MatrixOrder

private theorem strict_difference {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (sum : (A+B).PosSemidef)
    (gap : (A^2-B^2).PosDef) : (A-B).PosDef := by
  let D := A-B
  let S := A+B
  have herm : D.IsHermitian := hA.sub hB
  apply herm.posDef_iff_eigenvalues_pos.mpr
  intro i
  let v := WithLp.ofLp (herm.eigenvectorBasis i)
  let ev := herm.eigenvalues i
  have eigen : D *ᵥ v = ev • v := herm.mulVec_eigenvectorBasis i
  have vn : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.2
    (herm.eigenvectorBasis.orthonormal.ne_zero i)
  have dt : D.transpose = D := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using herm.eq
  have nonneg : 0 ≤ v ⬝ᵥ (S *ᵥ v) := by
    simpa only [star_trivial] using sum.dotProduct_mulVec_nonneg v
  have pos : 0 < v ⬝ᵥ ((A^2-B^2) *ᵥ v) := by
    simpa only [star_trivial] using gap.dotProduct_mulVec_pos vn
  have one : v ⬝ᵥ ((D*S) *ᵥ v) = ev * (v ⬝ᵥ (S *ᵥ v)) := by
    have left : v ᵥ* D = D *ᵥ v := by rw [← Matrix.vecMul_transpose D v,dt]
    rw [← mulVec_mulVec,dotProduct_mulVec,left,eigen,smul_dotProduct] <;> rfl
  have two : v ⬝ᵥ ((S*D) *ᵥ v) = ev * (v ⬝ᵥ (S *ᵥ v)) := by
    rw [← mulVec_mulVec,eigen,Matrix.mulVec_smul,dotProduct_smul]
    rfl
  have identity : D*S+S*D = (A^2-B^2)+(A^2-B^2) := by
    dsimp [D,S]
    noncomm_ring
  have alt := congrArg (fun M : Matrix (Fin d) (Fin d) ℝ => v ⬝ᵥ (M *ᵥ v)) identity
  simp only [Matrix.add_mulVec,dotProduct_add,one,two] at alt
  change 0 < ev
  by_contra! small
  have cross := mul_nonpos_of_nonpos_of_nonneg small nonneg
  linarith only [alt,cross,pos]

private theorem linear_formula {d : ℕ}
    (C : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    G C X = X-(C 0+C 0) := by
  simp [G]

private theorem linear_unique {d : ℕ}
    (C : Fin 1 → Matrix (Fin d) (Fin d) ℝ) (positive : ∀ i, (C i).PosDef) :
    ∃! X, X.PosDef ∧ G C X = 0 := by
  refine ⟨C 0+C 0,⟨(positive 0).add (positive 0),?_⟩,?_⟩
  · rw [linear_formula,sub_self]
  · intro Y hY
    exact sub_eq_zero.mp (by simpa only [linear_formula] using hY.2)

private theorem quadratic_formula {d : ℕ}
    (C : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    G C X = (X-C 1)^2 - ((C 1)^2+(C 0+C 0)) := by
  simp [G,Fin.sum_univ_two]
  noncomm_ring

private theorem quadratic_unique {d : ℕ}
    (C : Fin 2 → Matrix (Fin d) (Fin d) ℝ) (positive : ∀ i, (C i).PosDef) :
    ∃! X, X.PosDef ∧ G C X = 0 := by
  let A := C 1
  let P := C 0+C 0
  let M := A^2+P
  let S := CFC.sqrt M
  have hA : A.PosDef := positive 1
  have hP : P.PosDef := (positive 0).add (positive 0)
  have hAsq : (A^2).PosSemidef := by
    simpa only [hA.isHermitian.eq,pow_two] using Matrix.posSemidef_conjTranspose_mul_self A
  have hM : M.PosSemidef := hAsq.add hP.posSemidef
  have hS : S.PosSemidef := (CFC.sqrt_nonneg M).posSemidef
  have square : S^2 = M := CFC.sq_sqrt M hM.nonneg
  have root : (S+A).PosDef := (by simpa only [add_comm] using hA.add_posSemidef hS)
  refine ⟨S+A,⟨root,?_⟩,?_⟩
  · rw [quadratic_formula]
    change (S+A-A)^2-M=0
    simp only [add_sub_cancel_right,square,sub_self]
  · intro Y proof
    let W := Y-A
    have squareW : W^2 = M := by
      apply sub_eq_zero.mp
      simpa only [quadratic_formula] using proof.2
    have sumW : (W+A).PosSemidef := by simpa [W] using proof.1.posSemidef
    have gapW : (W^2-A^2).PosDef := by
      rw [squareW,show M-A^2=P by dsimp [M]; abel]
      exact hP
    have positiveW : W.PosDef := by
      have stronger := strict_difference (proof.1.isHermitian.sub hA.isHermitian)
        hA.isHermitian sumW gapW
      simpa only [sub_add_cancel] using stronger.add hA
    have same : S = W := (CFC.sqrt_eq_iff M W hM.nonneg positiveW.posSemidef.nonneg).mpr
      (by simpa only [pow_two] using squareW)
    rw [same,show W+A=Y by simp [W]]

/-- Existence in degrees at least three for noncommuting coefficients. -/
def H1 : Prop := ∀ d n : ℕ, 0 < d → 3 ≤ n →
  ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (C i).PosDef) →
    ¬ Pairwise (Commute on C) → ∃ X, X.PosDef ∧ G C X = 0

/-- Uniqueness in degrees at least three for noncommuting coefficients. -/
def H2 : Prop := ∀ d n : ℕ, 0 < d → 3 ≤ n →
  ∀ C : Fin n → Matrix (Fin d) (Fin d) ℝ, (∀ i, (C i).PosDef) →
    ¬ Pairwise (Commute on C) →
    ∀ X Y, X.PosDef → Y.PosDef → G C X = 0 → G C Y = 0 → X = Y

theorem main : H1 → H2 → type_of% @OMA.S_mo_104645.main := by
  intro existsHigh uniqueHigh d n hd hn C pos
  by_cases commute : Pairwise (Commute on C)
  · exact MatrixPolynomialDiagonal.commuting_unique hn C pos commute
  by_cases high : 3 ≤ n
  · obtain ⟨X,pX,zX⟩ := existsHigh d n hd high C pos commute
    exact ⟨X,⟨pX,zX⟩,fun Y hY => uniqueHigh d n hd high C pos commute Y X hY.1 pX hY.2 zX⟩
  · have kinds : n = 1 ∨ n = 2 := by omega
    rcases kinds with rfl | rfl
    · exact linear_unique C pos
    · exact quadratic_unique C pos

end OMA.R_mo_104645_R1
