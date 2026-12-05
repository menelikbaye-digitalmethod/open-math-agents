import OMAStatements.S_mo_364731

open Matrix Filter Topology OMA.S_mo_364731
open scoped Matrix

private lemma geom_psd {n : ℕ} (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.PosSemidef)
    (small : ∀ i j, |B i j| < 1) :
    (Matrix.of fun i j => (1 - B i j)⁻¹).PosSemidef := by
  classical
  let P (k : ℕ) : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => B i j ^ k
  have hp (k : ℕ) : (P k).PosSemidef := by
    induction k with
    | zero => simpa [P,vecMulVec] using (posSemidef_vecMulVec_self_star (fun _ : Fin n => (1:ℝ)))
    | succ k ih => simpa [P,hadamard,pow_succ] using ih.hadamard hB
  apply posSemidef_iff_dotProduct_mulVec.mpr
  constructor
  · apply IsHermitian.ext
    intro i j
    simpa using congrArg (fun t : ℝ => (1-t)⁻¹) (hB.isHermitian.apply i j)
  · intro x
    let M (m : ℕ) := ∑ k ∈ Finset.range m, P k
    have hm (m : ℕ) : (M m).PosSemidef := posSemidef_sum _ (fun k _ => hp k)
    have hlim (i j : Fin n) : Tendsto (fun m => M m i j) atTop (𝓝 ((1-B i j)⁻¹)) := by
      simpa [M,P,Matrix.sum_apply] using (hasSum_geometric_of_abs_lt_one (small i j)).tendsto_sum_nat
    apply le_of_tendsto_of_tendsto' (b := (atTop : Filter ℕ)) (g := fun m => star x ⬝ᵥ (M m *ᵥ x)) tendsto_const_nhds _ (fun m => (hm m).dotProduct_mulVec_nonneg x)
    unfold dotProduct mulVec
    apply tendsto_finsetSum; intro i _
    apply Filter.Tendsto.const_mul
    apply tendsto_finsetSum; intro j _
    exact (hlim i j).mul_const _
    
theorem OMA.solution : type_of% @OMA.S_mo_364731.main := by
  intro n a c ha
  let x (i : Fin n) : ℝ := a i
  have hx (i) : 0 < x i := by dsimp [x]; exact_mod_cast ha i
  let u (i : Fin n) := (x i-1)/(x i+1)
  let v (i : Fin n) := 2*x i/(x i+1)^2
  have hu (i) : |u i| < 1 := by
    rw [abs_lt]; dsimp [u]
    constructor
    · apply (lt_div_iff₀ (by linarith [hx i])).mpr; linarith [hx i]
    · apply (div_lt_iff₀ (by linarith [hx i])).mpr; linarith
  have gram (w : Fin n → ℝ) : (Matrix.of fun i j => w i*w j).PosSemidef := by
    simpa [vecMulVec] using posSemidef_vecMulVec_self_star w
  let G : Matrix (Fin n) (Fin n) ℝ := fun i j => (1-u i*u j)⁻¹
  have hG : G.PosSemidef := geom_psd (Matrix.of fun i j => u i*u j) (gram u) (fun i j => by
    change |u i*u j| < 1; rw [abs_mul]; exact mul_lt_one_of_nonneg_of_lt_one_left (abs_nonneg _) (hu _ ) (hu _).le)
  let Z : Matrix (Fin n) (Fin n) ℝ := fun i j => x i*x j/(x i+x j)^2
  have zval (i j) : Z i j = (v i*v j)*(G i j*G i j) := by
    have hsum : x i+x j ≠ 0 := by linarith [hx i,hx j]
    have hgi : G i j = ((x i+1)*(x j+1))/(2*(x i+x j)) := by
      dsimp [G,u]
      rw [inv_eq_iff_eq_inv]
      field_simp [show x i+1 ≠ 0 by linarith [hx i],show x j+1 ≠ 0 by linarith [hx j],hsum] <;> ring
    rw [hgi]
    dsimp [Z,v]
    field_simp [show x i+1 ≠ 0 by linarith [hx i],show x j+1 ≠ 0 by linarith [hx j],
      show x i+x j ≠ 0 by linarith [hx i,hx j]] <;> ring
  have hZ : Z.PosSemidef := by
    have he : Z = (Matrix.of fun i j => v i*v j) ⊙ (G ⊙ G) := Matrix.ext zval
    rw [he]; exact (gram v).hadamard (hG.hadamard hG)
  have hzsmall (i j) : |Z i j| < 1 := by
    have hi := hx i
    have hj := hx j
    dsimp [Z]
    rw [abs_of_nonneg (by positivity),div_lt_one (by positivity)]
    nlinarith [sq_pos_of_pos (hx i),sq_pos_of_pos (hx j),mul_pos (hx i) (hx j)]
  have hH := geom_psd Z hZ hzsmall
  have hp := (hZ.hadamard hZ).hadamard (hH.hadamard (hH.hadamard hH))
  have iden (i j) : 16^2*invJ (a i) (a j) =
      (Z i j*Z i j)*((1-Z i j)⁻¹*((1-Z i j)⁻¹*(1-Z i j)⁻¹)) := by
    change 16^2 * ((x i)^2*(x j)^2*(x i+x j)^2/(16^2*((x i)^2+x i*x j+(x j)^2)^3)) = _
    dsimp [Z]
    have hi := hx i
    have hj := hx j
    field_simp [show x i+x j ≠ 0 by positivity,show (x i)^2+x i*x j+(x j)^2 ≠ 0 by positivity,
      show (x i+x j)^2 - x i*x j ≠ 0 by nlinarith [mul_pos hi hj, sq_pos_of_pos hi,sq_pos_of_pos hj]] <;> ring
  have hh := hp.dotProduct_mulVec_nonneg c
  simp only [dotProduct,mulVec,Pi.star_apply,star_trivial,hadamard_apply,Matrix.of_apply,Finset.mul_sum,← iden] at hh
  have hrewrite : (∑ i, ∑ j, c i * ((16^2*invJ (a i) (a j))*c j)) =
      16^2*(∑ i, ∑ j, c i*c j*invJ (a i) (a j)) := by
    simp only [Finset.mul_sum]; congr 1; ext i; congr 1; ext j; ring
  rw [hrewrite] at hh
  linarith

