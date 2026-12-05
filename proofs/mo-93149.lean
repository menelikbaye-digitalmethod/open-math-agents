import OMAStatements.S_mo_93149

open OMA.S_mo_93149 Matrix
open scoped Matrix.Norms.Frobenius

private lemma sq_quad_diff_le_frobenius {n : Type*} [Fintype n] (A B : Matrix n n ℝ)
    (x : n → ℝ) (hx : x ⬝ᵥ x = 1) :
    (x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x) ^ 2 ≤ ∑ i, ∑ j, (A i j - B i j) ^ 2 := by
  have hdiff : x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x =
      ∑ p ∈ (Finset.univ : Finset (n × n)), (x p.1 * x p.2) * (A p.1 p.2 - B p.1 p.2) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Fintype.sum_prod_type, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (n × n))
    (fun p => x p.1 * x p.2) (fun p => A p.1 p.2 - B p.1 p.2)
  have hnorm : ∑ p ∈ (Finset.univ : Finset (n × n)), (x p.1 * x p.2) ^ 2 = 1 := by
    simp only [Fintype.sum_prod_type, mul_pow, ← Finset.mul_sum, ← Finset.sum_mul]
    have hx' : ∑ i : n, x i ^ 2 = 1 := by simpa [dotProduct, sq] using hx
    rw [hx', one_mul]
  rw [hdiff]
  calc
    (∑ p : n × n, (x p.1 * x p.2) * (A p.1 p.2 - B p.1 p.2)) ^ 2
        ≤ (∑ p : n × n, (x p.1 * x p.2) ^ 2) * ∑ p : n × n, (A p.1 p.2 - B p.1 p.2) ^ 2 := hcs
    _ = ∑ i, ∑ j, (A i j - B i j) ^ 2 := by rw [hnorm, one_mul, Fintype.sum_prod_type]

private lemma cfc_exp_eq_normedExp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    cfc Real.exp H = NormedSpace.exp H := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := hH.eigenvalues
  have hspec : H = U * diagonal d * star U := by
    simpa [U, d, Unitary.conjStarAlgAut_apply] using hH.spectral_theorem
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hH.eigenvectorUnitary
  have hpow : ∀ k : ℕ, H ^ k = U * diagonal (d ^ k) * star U := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, pow_zero]
      change 1 = U * diagonal (fun _ => 1) * star U
      rw [diagonal_one, mul_one]
      exact (Unitary.coe_mul_star_self hH.eigenvectorUnitary).symm
    | succ k ih =>
      rw [pow_succ, ih, hspec]
      calc
        U * diagonal (d ^ k) * star U * (U * diagonal d * star U)
            = U * diagonal (d ^ k) * (star U * U) * diagonal d * star U := by simp only [mul_assoc]
        _ = U * (diagonal (d ^ k) * diagonal d) * star U := by
          rw [hU, mul_one]; simp only [mul_assoc]
        _ = U * diagonal (d ^ (k + 1)) * star U := by
          rw [diagonal_mul_diagonal]
          have hpow_succ : (fun i => (d ^ k) i * d i) = d ^ (k + 1) := by
            ext i; simp [pow_succ]
          rw [hpow_succ]
  let conjLM : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun M => U * M * star U
      map_add' := fun A B => by simp only [mul_add, add_mul]
      map_smul' := fun r A => by simp only [Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        RingHom.id_apply] }
  let diagLM : (n → ℝ) →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := diagonal
      map_add' := fun a b => (diagonal_add a b).symm
      map_smul' := fun r f => by ext i j; simp [diagonal_apply] }
  let L : (n → ℝ) →L[ℝ] Matrix n n ℝ :=
    (conjLM.comp diagLM).toContinuousLinearMap
  have hsum : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ • d ^ k) := by
    rw [Pi.summable]
    intro i
    simpa [div_eq_inv_mul, mul_comm] using Real.summable_pow_div_factorial (d i)
  have hterm : ∀ k : ℕ, (k.factorial : ℝ)⁻¹ • H ^ k =
      L ((k.factorial : ℝ)⁻¹ • d ^ k) := by
    intro k
    rw [hpow k, L.map_smul]
    rfl
  rw [NormedSpace.exp_eq_tsum ℝ]
  simp_rw [hterm]
  rw [(L.map_tsum hsum).symm]
  have heval : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • d ^ k) = Real.exp ∘ d := by
    ext i
    rw [tsum_apply hsum]
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, Function.comp_apply]
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    rfl
  rw [heval, hH.cfc_eq Real.exp]
  rfl

private lemma cfc_exp_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) : (cfc Real.exp H).PosDef := by
  have hHerm : (cfc Real.exp H).IsHermitian := cfc_predicate Real.exp H
  rw [hH.cfc_eq Real.exp] at hHerm ⊢
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := fun i => Real.exp (hH.eigenvalues i)
  change (U * diagonal d * star U).PosDef
  refine ⟨hHerm, ?_⟩
  · intro v hv
    have hU : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
    let w : n → ℝ := star U *ᵥ (v : n → ℝ)
    have hw : w ≠ 0 := by
      intro hw0
      apply hv
      have hv0 : (v : n → ℝ) = 0 := by
        calc
          (v : n → ℝ) = (U * star U) *ᵥ (v : n → ℝ) := by rw [hU, one_mulVec]
          _ = U *ᵥ w := by rw [← mulVec_mulVec]
          _ = 0 := by rw [hw0, mulVec_zero]
      exact Finsupp.ext fun i => congrFun hv0 i
    have hquad : (v.sum fun i xi => v.sum fun j xj =>
        star xi * (U * diagonal d * star U) i j * xj) = ∑ i, w i ^ 2 * d i := by
      rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
      have hinner : ∀ i : n, (v.sum fun j xj =>
          star (v i) * (U * diagonal d * star U) i j * xj) =
          ∑ j, (v i) * (U * diagonal d * star U) i j * v j := by
        intro i
        rw [Finsupp.sum_fintype _ _ (fun _ => by simp)]
        refine Finset.sum_congr rfl fun j _ => by simp [star_trivial]
      simp_rw [hinner]
      have hdot : ∑ i, ∑ j, v i * (U * diagonal d * star U) i j * v j =
          (v : n → ℝ) ⬝ᵥ (U * diagonal d * star U) *ᵥ (v : n → ℝ) := by
        simp only [dotProduct, mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hdot]
      have h1 : (U * diagonal d * star U) *ᵥ (v : n → ℝ) = U *ᵥ (diagonal d *ᵥ w) := by
        simp only [w, ← mulVec_mulVec, mul_assoc]
      rw [h1, dotProduct_mulVec]
      have hw_vec : (v : n → ℝ) ᵥ* U = w := by
        ext i
        simp only [w, vecMul, mulVec, dotProduct, star_apply, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [hw_vec]
      simp only [dotProduct, mulVec_diagonal, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hquad]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hw
    exact Finset.sum_pos' (fun i _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)
      ⟨i₀, Finset.mem_univ i₀, mul_pos (sq_pos_iff.mpr hi₀) (Real.exp_pos _)⟩

private lemma cfc_log_cfc_exp {n : Type*} [Fintype n] [DecidableEq n]
    {H : Matrix n n ℝ} (hH : H.IsHermitian) :
    cfc Real.log (cfc Real.exp H) = H := by
  rw [← cfc_comp Real.log Real.exp H]
  have hcomp : cfc (Real.log ∘ Real.exp) H = cfc id H :=
    cfc_congr (fun x _ => Real.log_exp x)
  rw [hcomp, cfc_id ℝ H]

private lemma klein_inequality {n : Type*} [Fintype n] [DecidableEq n]
    {A C : Matrix n n ℝ} (hA : A.PosDef) (hC : C.PosDef) :
    0 ≤ (A * (cfc Real.log A - cfc Real.log C) - A + C).trace := by
  let U : Matrix n n ℝ := hA.1.eigenvectorUnitary
  let V : Matrix n n ℝ := hC.1.eigenvectorUnitary
  let a : n → ℝ := hA.1.eigenvalues
  let c : n → ℝ := hC.1.eigenvalues
  have ha : ∀ i, 0 < a i := hA.eigenvalues_pos
  have hc : ∀ j, 0 < c j := hC.eigenvalues_pos
  have hspecA : A = U * diagonal a * star U := by
    simpa [U, a, Unitary.conjStarAlgAut_apply] using hA.1.spectral_theorem
  have hspecC : C = V * diagonal c * star V := by
    simpa [V, c, Unitary.conjStarAlgAut_apply] using hC.1.spectral_theorem
  have hlogA : cfc Real.log A = U * diagonal (Real.log ∘ a) * star U := by
    rw [hA.1.cfc_eq Real.log]; rfl
  have hlogC : cfc Real.log C = V * diagonal (Real.log ∘ c) * star V := by
    rw [hC.1.cfc_eq Real.log]; rfl
  let W : Matrix n n ℝ := star U * V
  have hU1 : U * star U = 1 := Unitary.coe_mul_star_self hA.1.eigenvectorUnitary
  have hU2 : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hV1 : V * star V = 1 := Unitary.coe_mul_star_self hC.1.eigenvectorUnitary
  have hV2 : star V * V = 1 := Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
  have hW1 : W * star W = 1 := by
    calc
      W * star W = star U * (V * star V) * U := by
        simp only [W, star_mul, star_star, mul_assoc]
      _ = star U * 1 * U := by rw [hV1]
      _ = 1 := by rw [mul_one, hU2]
  have hW2 : star W * W = 1 := by
    calc
      star W * W = star V * (U * star U) * V := by
        simp only [W, star_mul, star_star, mul_assoc]
      _ = star V * 1 * V := by rw [hU1]
      _ = 1 := by rw [mul_one, hV2]
  have hrow : ∀ i, ∑ j, W i j ^ 2 = 1 := by
    intro i
    have h := congrFun (congrFun hW1 i) i
    simp only [mul_apply, star_apply, star_trivial, one_apply_eq] at h
    simpa [sq] using h
  have hcol : ∀ j, ∑ i, W i j ^ 2 = 1 := by
    intro j
    have h := congrFun (congrFun hW2 j) j
    simp only [mul_apply, star_apply, star_trivial, one_apply_eq] at h
    simpa [sq] using h
  have hU : star U * U = 1 := Unitary.coe_star_mul_self hA.1.eigenvectorUnitary
  have hV : star V * V = 1 := Unitary.coe_star_mul_self hC.1.eigenvectorUnitary
  have htrA : A.trace = ∑ i, a i := by
    rw [hspecA, trace_mul_cycle, hU, one_mul, trace_diagonal]
  have htrC : C.trace = ∑ j, c j := by
    rw [hspecC, trace_mul_cycle, hV, one_mul, trace_diagonal]
  have htrAA : (A * cfc Real.log A).trace = ∑ i, a i * Real.log (a i) := by
    nth_rw 1 [hspecA]
    rw [hlogA]
    have h1 : (U * diagonal a * star U * (U * diagonal (Real.log ∘ a) * star U)).trace =
        (diagonal a * diagonal (Real.log ∘ a)).trace := by
      calc
        (U * diagonal a * star U * (U * diagonal (Real.log ∘ a) * star U)).trace
            = (U * (diagonal a * (star U * U) * diagonal (Real.log ∘ a)) * star U).trace := by
              simp only [mul_assoc]
        _ = (U * (diagonal a * diagonal (Real.log ∘ a)) * star U).trace := by rw [hU, mul_one]
        _ = (star U * U * (diagonal a * diagonal (Real.log ∘ a))).trace := trace_mul_cycle _ _ _
        _ = (diagonal a * diagonal (Real.log ∘ a)).trace := by rw [hU, one_mul]
    rw [h1, diagonal_mul_diagonal, trace_diagonal]
    rfl
  have htrAC : (A * cfc Real.log C).trace = ∑ i, ∑ j, a i * W i j ^ 2 * Real.log (c j) := by
    nth_rw 1 [hspecA]
    rw [hlogC]
    have h1 : (U * diagonal a * star U * (V * diagonal (Real.log ∘ c) * star V)).trace =
        (diagonal a * W * diagonal (Real.log ∘ c) * star W).trace := by
      have hWs : star V * U = star W := by simp [W, star_mul]
      calc
        (U * diagonal a * star U * (V * diagonal (Real.log ∘ c) * star V)).trace
            = ((U * diagonal a * star U * V * diagonal (Real.log ∘ c)) * star V).trace := by
              simp only [mul_assoc]
        _ = (star V * (U * diagonal a * star U * V * diagonal (Real.log ∘ c))).trace :=
          trace_mul_comm _ _
        _ = ((star V * U) * (diagonal a * (star U * V) * diagonal (Real.log ∘ c))).trace := by
          simp only [mul_assoc]
        _ = ((diagonal a * (star U * V) * diagonal (Real.log ∘ c)) * (star V * U)).trace :=
          trace_mul_comm _ _
        _ = (diagonal a * W * diagonal (Real.log ∘ c) * star W).trace := by
          simp only [W, hWs, mul_assoc]
    rw [h1]
    simp only [trace, diag_apply, mul_apply, diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, star_apply, star_trivial,
      Function.comp_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hsub : (A * (cfc Real.log A - cfc Real.log C) - A + C).trace =
      ∑ i, ∑ j, W i j ^ 2 * (a i * Real.log (a i / c j) - a i + c j) := by
    simp only [mul_sub, trace_add, trace_sub, htrAA, htrAC, htrA, htrC]
    calc
      ∑ i, a i * Real.log (a i) - ∑ i, ∑ j, a i * W i j ^ 2 * Real.log (c j) -
          ∑ i, a i + ∑ j, c j
          = ∑ i, ∑ j, W i j ^ 2 * (a i * Real.log (a i)) -
              ∑ i, ∑ j, W i j ^ 2 * (a i * Real.log (c j)) -
              ∑ i, ∑ j, W i j ^ 2 * a i + ∑ j, ∑ i, W i j ^ 2 * c j := by
            congr 1; congr 1; congr 1
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, hrow i, one_mul]
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
            · refine Finset.sum_congr rfl fun i _ => ?_
              rw [← Finset.sum_mul, hrow i, one_mul]
            · refine Finset.sum_congr rfl fun j _ => ?_
              rw [← Finset.sum_mul, hcol j, one_mul]
      _ = ∑ i, ∑ j, W i j ^ 2 * (a i * Real.log (a i / c j) - a i + c j) := by
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j i => W i j ^ 2 * c j)]
        simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Real.log_div (ha i).ne' (hc j).ne']
        ring
  rw [hsub]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (sq_nonneg _) ?_
  have hlog := Real.log_le_sub_one_of_pos (div_pos (hc j) (ha i))
  have hmul : a i * Real.log (c j / a i) ≤ a i * (c j / a i - 1) :=
    mul_le_mul_of_nonneg_left hlog (ha i).le
  have hmul' : a i * Real.log (c j) - a i * Real.log (a i) ≤ c j - a i := by
    calc
      a i * Real.log (c j) - a i * Real.log (a i)
          = a i * Real.log (c j / a i) := by
            rw [Real.log_div (hc j).ne' (ha i).ne', mul_sub]
      _ ≤ a i * (c j / a i - 1) := hmul
      _ = c j - a i := by field_simp [(ha i).ne']
  rw [Real.log_div (ha i).ne' (hc j).ne']
  linarith

private lemma summable_secant_exp (a b : ℝ) :
    Summable (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)) := by
  let M : ℝ := max |a| |b|
  have hM : 0 ≤ M := le_trans (abs_nonneg a) (le_max_left _ _)
  have hbound : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * M ^ k) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial M
  refine hbound.of_norm_bounded fun k => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos _)))]
  have hsum : |∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)| ≤ (k + 1 : ℝ) * M ^ k := by
    calc
      |∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)|
          ≤ ∑ j ∈ Finset.range (k + 1), |a ^ j * b ^ (k - j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), M ^ k := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [abs_mul, abs_pow, abs_pow]
        have hjk := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        calc
          |a| ^ j * |b| ^ (k - j) ≤ M ^ j * M ^ (k - j) := by
            gcongr; exact le_max_left _ _; exact le_max_right _ _
          _ = M ^ (j + (k - j)) := (pow_add M j (k - j)).symm
          _ = M ^ k := by rw [Nat.add_sub_of_le hjk]
      _ = (k + 1 : ℝ) * M ^ k := by simp
  calc
    ((k + 1).factorial : ℝ)⁻¹ * |∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)|
        ≤ ((k + 1).factorial : ℝ)⁻¹ * ((k + 1 : ℝ) * M ^ k) := by gcongr
    _ = (k.factorial : ℝ)⁻¹ * M ^ k := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp

private lemma exp_sub_exp_neg_le {u : ℝ} (hu : 0 ≤ u) :
    Real.exp u - Real.exp (-u) ≤ u * (Real.exp u + Real.exp (-u)) := by
  let g : ℝ → ℝ := fun t => t * (Real.exp t + Real.exp (-t)) - (Real.exp t - Real.exp (-t))
  have hderiv : ∀ t : ℝ, HasDerivAt g (t * (Real.exp t - Real.exp (-t))) t := by
    intro t
    have h1 := (hasDerivAt_id t).mul
      ((Real.hasDerivAt_exp t).add ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)))
    have h2 := (Real.hasDerivAt_exp t).sub ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t))
    refine (h1.sub h2).congr_deriv ?_
    dsimp only [Pi.add_apply, Function.comp_apply, id_eq]
    ring
  have hmono : MonotoneOn g (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact Continuous.continuousOn (by fun_prop)
    · exact fun t _ => (hderiv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici, Set.mem_Ioi] at ht
      rw [(hderiv t).deriv]
      refine mul_nonneg ht.le (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith)))
  have h0 : g 0 ≤ g u := hmono Set.self_mem_Ici hu hu
  simp only [g, zero_mul, neg_zero, Real.exp_zero, sub_self] at h0
  linarith

private lemma secant_exp_le_avg (a b : ℝ) :
    (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
      ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)) ≤
      (Real.exp a + Real.exp b) / 2 := by
  have hsymm : ∀ x y : ℝ, x ≤ y →
      (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) ≤
        (Real.exp x + Real.exp y) / 2 := by
    intro x y hxy
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · have hterm : ∀ k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), x ^ j * x ^ (k - j) = (k.factorial : ℝ)⁻¹ * x ^ k := by
        intro k
        have h1 : ∑ j ∈ Finset.range (k + 1), x ^ j * x ^ (k - j) = (k + 1 : ℝ) * x ^ k := by
          calc
            ∑ j ∈ Finset.range (k + 1), x ^ j * x ^ (k - j)
                = ∑ j ∈ Finset.range (k + 1), x ^ k := by
                  refine Finset.sum_congr rfl fun j hj => ?_
                  rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))]
            _ = (k + 1 : ℝ) * x ^ k := by simp
        rw [h1, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        field_simp
      simp_rw [hterm]
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      simp_rw [div_eq_inv_mul]
      linarith
    · have hsum_x : Summable (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ * x ^ (k + 1)) := by
        have h0 : Summable (fun k : ℕ => x ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
          (Real.summable_pow_div_factorial x).comp_injective Nat.succ_injective
        simpa [div_eq_inv_mul, mul_comm] using h0
      have hsum_y : Summable (fun k : ℕ => ((k + 1).factorial : ℝ)⁻¹ * y ^ (k + 1)) := by
        have h0 : Summable (fun k : ℕ => y ^ (k + 1) / ((k + 1).factorial : ℝ)) :=
          (Real.summable_pow_div_factorial y).comp_injective Nat.succ_injective
        simpa [div_eq_inv_mul, mul_comm] using h0
      have hmul : (y - x) * (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) = Real.exp y - Real.exp x := by
        rw [← tsum_mul_left]
        have hterm : ∀ k : ℕ, (y - x) * (((k + 1).factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) =
            ((k + 1).factorial : ℝ)⁻¹ * y ^ (k + 1) -
              ((k + 1).factorial : ℝ)⁻¹ * x ^ (k + 1) := by
          intro k
          have hgeom : (y - x) * ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j) =
              y ^ (k + 1) - x ^ (k + 1) := by
            rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
            calc
              (∑ j ∈ Finset.range (k + 1), y * (x ^ j * y ^ (k - j))) -
                  ∑ j ∈ Finset.range (k + 1), x * (x ^ j * y ^ (k - j))
                  = (∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k + 1 - j)) -
                      ∑ j ∈ Finset.range (k + 1), x ^ (j + 1) * y ^ (k + 1 - (j + 1)) := by
                    congr 1
                    · refine Finset.sum_congr rfl fun j hj => ?_
                      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                      rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
                      ring
                    · refine Finset.sum_congr rfl fun j _ => ?_
                      rw [show k + 1 - (j + 1) = k - j by omega, pow_succ]
                      ring
              _ = x ^ 0 * y ^ (k + 1 - 0) - x ^ (k + 1) * y ^ (k + 1 - (k + 1)) := by
                rw [← Finset.sum_sub_distrib]
                exact Finset.sum_range_sub' (fun j => x ^ j * y ^ (k + 1 - j)) (k + 1)
              _ = y ^ (k + 1) - x ^ (k + 1) := by simp
          calc
            (y - x) * (((k + 1).factorial : ℝ)⁻¹ *
                ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j))
                = ((k + 1).factorial : ℝ)⁻¹ *
                    ((y - x) * ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)) := by ring
            _ = ((k + 1).factorial : ℝ)⁻¹ * (y ^ (k + 1) - x ^ (k + 1)) := by rw [hgeom]
            _ = ((k + 1).factorial : ℝ)⁻¹ * y ^ (k + 1) -
                  ((k + 1).factorial : ℝ)⁻¹ * x ^ (k + 1) := by ring
        simp_rw [hterm, hsum_y.tsum_sub hsum_x]
        have hexp : ∀ z : ℝ, (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ * z ^ (k + 1)) =
            Real.exp z - 1 := by
          intro z
          rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
          simp_rw [div_eq_inv_mul]
          have hsz : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * z ^ k) := by
            simpa [div_eq_inv_mul, mul_comm] using Real.summable_pow_div_factorial z
          rw [hsz.tsum_eq_zero_add]
          simp
        rw [hexp y, hexp x]
        ring
      have hineq : Real.exp y - Real.exp x ≤ (y - x) * ((Real.exp x + Real.exp y) / 2) := by
        let u := (y - x) / 2
        let m := (x + y) / 2
        have hu : 0 ≤ u := by simp only [u]; linarith
        have hx' : x = m - u := by simp only [u, m]; ring
        have hy' : y = m + u := by simp only [u, m]; ring
        have hstep := exp_sub_exp_neg_le hu
        have hmul_m := mul_le_mul_of_nonneg_left hstep (Real.exp_pos m).le
        rw [hx', hy']
        calc
          Real.exp (m + u) - Real.exp (m - u)
              = Real.exp m * (Real.exp u - Real.exp (-u)) := by
                rw [Real.exp_add, show m - u = m + -u by ring, Real.exp_add]; ring
          _ ≤ Real.exp m * (u * (Real.exp u + Real.exp (-u))) := hmul_m
          _ = (2 * u) * ((Real.exp (m - u) + Real.exp (m + u)) / 2) := by
            rw [Real.exp_add, show m - u = m + -u by ring, Real.exp_add]; ring
          _ = (m + u - (m - u)) * ((Real.exp (m - u) + Real.exp (m + u)) / 2) := by ring
      have hpos : 0 < y - x := sub_pos.mpr hlt
      nlinarith
  rcases le_total a b with hab | hba
  · exact hsymm a b hab
  · have heq : (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), a ^ j * b ^ (k - j)) =
        (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∑ j ∈ Finset.range (k + 1), b ^ j * a ^ (k - j)) := by
      congr 1; ext k; congr 1
      rw [← Finset.sum_range_reflect (fun j => a ^ j * b ^ (k - j)) (k + 1)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [show k + 1 - 1 - j = k - j by omega, show k - (k - j) = j by omega, mul_comm]
    rw [heq, add_comm]
    exact hsymm b a hba

private lemma golden_thompson_rank_one {n : Type*} [Fintype n] [DecidableEq n]
    {X : Matrix n n ℝ} (hX : X.IsHermitian) {x : n → ℝ} (hx : x ⬝ᵥ x = 1) (t : ℝ) :
    (NormedSpace.exp (X + t • vecMulVec x x)).trace ≤
      (NormedSpace.exp X).trace + (Real.exp t - 1) * (x ⬝ᵥ NormedSpace.exp X *ᵥ x) := by
  let P : Matrix n n ℝ := vecMulVec x x
  have hP_herm : P.IsHermitian := by
    ext i j; simp [P, vecMulVec, mul_comm]
  have hPM_trace : ∀ M : Matrix n n ℝ, (P * M).trace = x ⬝ᵥ M *ᵥ x := by
    intro M
    simp only [trace, diag_apply, mul_apply, P, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hPMP : ∀ M : Matrix n n ℝ, P * M * P = (x ⬝ᵥ M *ᵥ x) • P := by
    intro M
    ext i j
    simp only [mul_apply, P, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, dotProduct, mulVec,
      Finset.sum_mul, Finset.mul_sum]
    calc
      ∑ k, ∑ l, (x i * x l * M l k) * (x k * x j)
          = (x i * x j) * ∑ l, ∑ k, x l * (M l k * x k) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = (∑ l, x l * ∑ k, M l k * x k) * (x i * x j) := by
        rw [mul_comm]; congr 1
        refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ l, ∑ k, x l * (M l k * x k) * (x i * x j) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
  let H : ℝ → Matrix n n ℝ := fun y => X + y • P
  have hH_herm : ∀ y : ℝ, (H y).IsHermitian :=
    fun y => hX.add (hP_herm.smul (IsSelfAdjoint.all y))
  have hH_deriv : ∀ y : ℝ, HasDerivAt H P y := by
    intro y
    have h1 : HasDerivAt (fun _ : ℝ => X) 0 y := hasDerivAt_const y X
    have h2 : HasDerivAt (fun z : ℝ => z • P) ((1 : ℝ) • P) y :=
      (hasDerivAt_id y).smul_const P
    exact (h1.add h2).congr_deriv (by simp)
  have hpow_deriv : ∀ (k : ℕ) (y : ℝ),
      HasDerivAt (fun z => H z ^ k)
        (∑ j ∈ Finset.range k, H y ^ j * P * H y ^ (k - 1 - j)) y := by
    intro k y
    induction k with
    | zero =>
      simp only [pow_zero, Finset.range_zero, Finset.sum_empty]
      exact hasDerivAt_const y (1 : Matrix n n ℝ)
    | succ k ih =>
      have hmul : HasDerivAt (fun z => H z ^ k * H z)
          ((∑ j ∈ Finset.range k, H y ^ j * P * H y ^ (k - 1 - j)) * H y + H y ^ k * P) y :=
        ih.mul (hH_deriv y)
      have hfn : (fun z => H z ^ (k + 1)) = fun z => H z ^ k * H z := by
        funext z; exact pow_succ (H z) k
      rw [hfn]
      refine hmul.congr_deriv (Eq.symm ?_)
      rw [Finset.sum_mul, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [mul_assoc, mul_assoc, ← pow_succ, show k - 1 - j + 1 = k - j by omega, mul_assoc]
  let trCLM : Matrix n n ℝ →L[ℝ] ℝ := (Matrix.traceLinearMap n ℝ ℝ).toContinuousLinearMap
  let trPCLM : Matrix n n ℝ →L[ℝ] ℝ :=
    ({ toFun := fun M => (P * M).trace
       map_add' := fun A B => by rw [mul_add, trace_add]
       map_smul' := fun r A => by rw [Algebra.mul_smul_comm, trace_smul, RingHom.id_apply] } :
      Matrix n n ℝ →ₗ[ℝ] ℝ).toContinuousLinearMap
  let f : ℝ → ℝ := fun y => (NormedSpace.exp (H y)).trace
  let g : ℝ → ℝ := fun y => (P * NormedSpace.exp (H y)).trace
  let g' : ℝ → ℝ := fun y => ∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
    ∑ j ∈ Finset.range (k + 1), (P * H y ^ j * P * H y ^ (k - j)).trace
  have hR_deriv : ∀ R : ℝ, 0 < R → ∀ y ∈ Metric.ball (0 : ℝ) R,
      HasDerivAt f (g y) y ∧ HasDerivAt g (g' y) y := by
    intro R hR y hy
    let C : ℝ := ‖X‖ + R * ‖P‖
    have hC : 0 ≤ C := by positivity
    have hHnorm : ∀ z ∈ Metric.ball (0 : ℝ) R, ‖H z‖ ≤ C := by
      intro z hz
      rw [Metric.mem_ball, dist_zero_right] at hz
      calc
        ‖X + z • P‖ ≤ ‖X‖ + ‖z • P‖ := norm_add_le _ _
        _ = ‖X‖ + ‖z‖ * ‖P‖ := by rw [norm_smul]
        _ ≤ ‖X‖ + R * ‖P‖ := by gcongr
    have hpow_norm : ∀ (k : ℕ) (z : ℝ), z ∈ Metric.ball (0 : ℝ) R →
        ‖H z ^ k‖ ≤ max 1 ‖(1 : Matrix n n ℝ)‖ * C ^ k := by
      intro k z hz
      cases k with
      | zero => simp
      | succ k =>
        calc
          ‖H z ^ (k + 1)‖ ≤ ‖H z‖ ^ (k + 1) := norm_pow_le' (H z) (Nat.succ_pos k)
          _ ≤ C ^ (k + 1) := pow_le_pow_left₀ (norm_nonneg _) (hHnorm z hz) _
          _ ≤ max 1 ‖(1 : Matrix n n ℝ)‖ * C ^ (k + 1) :=
            le_mul_of_one_le_left (pow_nonneg hC _) (le_max_left _ _)
    let K0 : ℝ := max 1 ‖(1 : Matrix n n ℝ)‖
    have hK0 : 0 ≤ K0 := by positivity
    let N0 : ℝ := Fintype.card n
    have hN0 : 0 ≤ N0 := Nat.cast_nonneg _
    have htr_abs : ∀ M : Matrix n n ℝ, |M.trace| ≤ N0 * ‖M‖ := by
      intro M
      calc
        |M.trace| = |∑ i, M i i| := rfl
        _ ≤ ∑ i, |M i i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : n, ‖M‖ := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← Real.sqrt_sq_eq_abs, frobenius_norm_def, ← Real.sqrt_eq_rpow]
          refine Real.sqrt_le_sqrt ?_
          have h1 : M i i ^ 2 ≤ ∑ j, ‖M i j‖ ^ (2 : ℝ) := by
            rw [← sq_abs (M i i), ← Real.norm_eq_abs, ← Real.rpow_two]
            exact Finset.single_le_sum (f := fun j => ‖M i j‖ ^ (2 : ℝ))
              (fun j _ => Real.rpow_nonneg (norm_nonneg _) _) (Finset.mem_univ i)
          have h2 : ∑ j, ‖M i j‖ ^ (2 : ℝ) ≤ ∑ k, ∑ j, ‖M k j‖ ^ (2 : ℝ) :=
            Finset.single_le_sum (f := fun k => ∑ j, ‖M k j‖ ^ (2 : ℝ))
              (fun k _ => Finset.sum_nonneg fun j _ => Real.rpow_nonneg (norm_nonneg _) _)
              (Finset.mem_univ i)
          exact h1.trans h2
        _ = N0 * ‖M‖ := by simp [N0]
    have hf_eq : ∀ z : ℝ, f z = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (H z ^ k).trace := by
      intro z
      simp only [f]
      rw [NormedSpace.exp_eq_tsum ℝ]
      have hsumm := NormedSpace.expSeries_summable' (𝕂 := ℝ) (H z)
      change trCLM (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • H z ^ k) = _
      rw [trCLM.map_tsum hsumm]
      congr 1; ext k; simp [trCLM, smul_eq_mul]
    have hg_eq : ∀ z : ℝ, g z = ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (P * H z ^ k).trace := by
      intro z
      simp only [g]
      rw [NormedSpace.exp_eq_tsum ℝ]
      have hsumm := NormedSpace.expSeries_summable' (𝕂 := ℝ) (H z)
      change trPCLM (∑' k : ℕ, (k.factorial : ℝ)⁻¹ • H z ^ k) = _
      rw [trPCLM.map_tsum hsumm]
      congr 1; ext k; simp [trPCLM, smul_eq_mul]
    constructor
    · let u : ℕ → ℝ := fun k =>
        if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ (k - 1))
      have hu : Summable u := by
        have h0 := (Real.summable_pow_div_factorial C).mul_left (N0 * ‖P‖ * K0)
        have h1 : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k)) := by
          have heq : (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k)) =
              fun i : ℕ => N0 * ‖P‖ * K0 * (C ^ i / ↑i.factorial) := by
            ext k; rw [div_eq_inv_mul]; ring
          rw [heq]; exact h0
        rw [← summable_nat_add_iff 1]
        simpa [u] using h1
      have hderiv_f : HasDerivAt (fun z => ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (H z ^ k).trace)
          (∑' k : ℕ, if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * (P * H y ^ (k - 1)).trace) y := by
        apply hasDerivAt_tsum_of_isPreconnected hu Metric.isOpen_ball
          (convex_ball (0 : ℝ) R).isPreconnected _ _ (Metric.mem_ball_self hR) _ hy
        · intro k z _
          cases k with
          | zero => simpa using hasDerivAt_const z ((1 : Matrix n n ℝ).trace)
          | succ k =>
            have hd := trCLM.hasFDerivAt.comp_hasDerivAt z (hpow_deriv (k + 1) z)
            have hd' : HasDerivAt (fun w => (H w ^ (k + 1)).trace)
                ((k + 1 : ℝ) * (P * H z ^ k).trace) z := by
              refine hd.congr_deriv ?_
              change (∑ j ∈ Finset.range (k + 1), H z ^ j * P * H z ^ (k + 1 - 1 - j)).trace = _
              rw [trace_sum]
              have heq : ∀ j ∈ Finset.range (k + 1),
                  (H z ^ j * P * H z ^ (k - j)).trace = (P * H z ^ k).trace := by
                intro j hj
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                rw [trace_mul_cycle, ← pow_add, show k - j + j = k by omega, trace_mul_comm]
              simp only [Nat.add_sub_cancel]
              rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              simp only [Nat.cast_add, Nat.cast_one]
            have hd'' := hd'.const_mul (((k + 1).factorial : ℝ)⁻¹)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            refine hd''.congr_deriv ?_
            rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
            field_simp
        · intro k z hz
          cases k with
          | zero => simp [u]
          | succ k =>
            simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, u, Real.norm_eq_abs,
              abs_mul]
            rw [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))]
            have htr : |(P * H z ^ k).trace| ≤ N0 * (‖P‖ * (K0 * C ^ k)) := by
              calc
                |(P * H z ^ k).trace| ≤ N0 * ‖P * H z ^ k‖ := htr_abs _
                _ ≤ N0 * (‖P‖ * ‖H z ^ k‖) := by gcongr; exact norm_mul_le _ _
                _ ≤ N0 * (‖P‖ * (K0 * C ^ k)) := by gcongr; exact hpow_norm k z hz
            calc
              (k.factorial : ℝ)⁻¹ * |(P * H z ^ k).trace|
                  ≤ (k.factorial : ℝ)⁻¹ * (N0 * (‖P‖ * (K0 * C ^ k))) := by gcongr
              _ = (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k) := by ring
        · have h0 := (Real.summable_pow_div_factorial C).mul_left (N0 * K0)
          have hs' : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * K0 * C ^ k)) := by
            have heq : (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * K0 * C ^ k)) =
                fun i : ℕ => N0 * K0 * (C ^ i / ↑i.factorial) := by
              ext k; rw [div_eq_inv_mul]; ring
            rw [heq]; exact h0
          refine hs'.of_norm_bounded fun k => ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))]
          have htr : |(H 0 ^ k).trace| ≤ N0 * (K0 * C ^ k) := by
            calc
              |(H 0 ^ k).trace| ≤ N0 * ‖H 0 ^ k‖ := htr_abs _
              _ ≤ N0 * (K0 * C ^ k) := by gcongr; exact hpow_norm k 0 (Metric.mem_ball_self hR)
          calc
            (k.factorial : ℝ)⁻¹ * |(H 0 ^ k).trace|
                ≤ (k.factorial : ℝ)⁻¹ * (N0 * (K0 * C ^ k)) := by gcongr
            _ = (k.factorial : ℝ)⁻¹ * (N0 * K0 * C ^ k) := by ring
      have hderiv_val : (∑' k : ℕ, if k = 0 then 0 else
          ((k - 1).factorial : ℝ)⁻¹ * (P * H y ^ (k - 1)).trace) = g y := by
        have hsumm_g : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (P * H y ^ k).trace) := by
          simpa [trPCLM, smul_eq_mul] using
            trPCLM.summable (NormedSpace.expSeries_summable' (𝕂 := ℝ) (H y))
        rw [hg_eq y]
        have hshift : Summable (fun k : ℕ => if k = 0 then 0 else
            ((k - 1).factorial : ℝ)⁻¹ * (P * H y ^ (k - 1)).trace) := by
          rw [← summable_nat_add_iff 1]
          simpa using hsumm_g
        rw [hshift.tsum_eq_zero_add]
        simp
      convert hderiv_f using 1
      · funext z; exact hf_eq z
      · exact hderiv_val.symm
    · let v : ℕ → ℝ := fun k =>
        if k = 0 then 0 else ((k - 1).factorial : ℝ)⁻¹ * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ (k - 1))
      have hv : Summable v := by
        have h1 : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k)) := by
          have h0 := (Real.summable_pow_div_factorial C).mul_left (N0 * ‖P‖ ^ 2 * K0 ^ 2)
          have heq : (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k)) =
              fun i : ℕ => N0 * ‖P‖ ^ 2 * K0 ^ 2 * (C ^ i / ↑i.factorial) := by
            ext k; rw [div_eq_inv_mul]; ring
          rw [heq]; exact h0
        rw [← summable_nat_add_iff 1]
        simpa [v] using h1
      have hv_bound : ∀ k z, z ∈ Metric.ball (0 : ℝ) R →
          ‖if k = 0 then (0 : ℝ) else (k.factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range k, (P * H z ^ j * P * H z ^ (k - 1 - j)).trace‖ ≤ v k := by
        intro k z hz
        cases k with
        | zero => simp [v]
        | succ k =>
          simp only [Nat.add_sub_cancel, Nat.succ_ne_zero, ↓reduceIte, v, Real.norm_eq_abs,
            abs_mul]
          rw [abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos (k + 1))))]
          have hsum_le : |∑ j ∈ Finset.range (k + 1), (P * H z ^ j * P * H z ^ (k - j)).trace| ≤
              (k + 1 : ℝ) * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k) := by
            calc
              |∑ j ∈ Finset.range (k + 1), (P * H z ^ j * P * H z ^ (k - j)).trace|
                  ≤ ∑ j ∈ Finset.range (k + 1), |(P * H z ^ j * P * H z ^ (k - j)).trace| :=
                    Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ j ∈ Finset.range (k + 1), (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k) := by
                refine Finset.sum_le_sum fun j hj => ?_
                have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
                calc
                  |(P * H z ^ j * P * H z ^ (k - j)).trace|
                      ≤ N0 * ‖P * H z ^ j * P * H z ^ (k - j)‖ := htr_abs _
                  _ ≤ N0 * (‖P * H z ^ j * P‖ * ‖H z ^ (k - j)‖) := by
                    gcongr; exact norm_mul_le _ _
                  _ ≤ N0 * (‖P * H z ^ j‖ * ‖P‖ * ‖H z ^ (k - j)‖) := by
                    gcongr; exact norm_mul_le _ _
                  _ ≤ N0 * (‖P‖ * ‖H z ^ j‖ * ‖P‖ * ‖H z ^ (k - j)‖) := by
                    gcongr; exact norm_mul_le _ _
                  _ ≤ N0 * (‖P‖ * (K0 * C ^ j) * ‖P‖ * (K0 * C ^ (k - j))) := by
                    gcongr; exact hpow_norm j z hz; exact hpow_norm (k - j) z hz
                  _ = N0 * ‖P‖ ^ 2 * K0 ^ 2 * (C ^ j * C ^ (k - j)) := by ring
                  _ = N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k := by
                    rw [← pow_add, Nat.add_sub_of_le hjk]
              _ = (k + 1 : ℝ) * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k) := by simp
          calc
            ((k + 1).factorial : ℝ)⁻¹ *
                |∑ j ∈ Finset.range (k + 1), (P * H z ^ j * P * H z ^ (k - j)).trace|
                ≤ ((k + 1).factorial : ℝ)⁻¹ *
                    ((k + 1 : ℝ) * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k)) := by gcongr
            _ = (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ ^ 2 * K0 ^ 2 * C ^ k) := by
              rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
              field_simp
      have hderiv_g : HasDerivAt (fun z => ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (P * H z ^ k).trace)
          (∑' k : ℕ, if k = 0 then 0 else (k.factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range k, (P * H y ^ j * P * H y ^ (k - 1 - j)).trace) y := by
        apply hasDerivAt_tsum_of_isPreconnected hv Metric.isOpen_ball
          (convex_ball (0 : ℝ) R).isPreconnected _ hv_bound (Metric.mem_ball_self hR) _ hy
        · intro k z _
          cases k with
          | zero => simpa using hasDerivAt_const z P.trace
          | succ k =>
            have hd := trPCLM.hasFDerivAt.comp_hasDerivAt z (hpow_deriv (k + 1) z)
            have hd' := hd.const_mul (((k + 1).factorial : ℝ)⁻¹)
            simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            refine hd'.congr_deriv ?_
            change ((k + 1).factorial : ℝ)⁻¹ *
                (P * ∑ j ∈ Finset.range (k + 1), H z ^ j * P * H z ^ (k + 1 - 1 - j)).trace = _
            simp only [Nat.add_sub_cancel, Finset.mul_sum, trace_sum, mul_assoc]
        · have hs : Summable (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k)) := by
            have h0 := (Real.summable_pow_div_factorial C).mul_left (N0 * ‖P‖ * K0)
            have heq : (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k)) =
                fun i : ℕ => N0 * ‖P‖ * K0 * (C ^ i / ↑i.factorial) := by
              ext k; rw [div_eq_inv_mul]; ring
            rw [heq]
            exact h0
          refine hs.of_norm_bounded fun k => ?_
          rw [Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr (Nat.cast_pos.mpr (Nat.factorial_pos k)))]
          have htr : |(P * H 0 ^ k).trace| ≤ N0 * (‖P‖ * (K0 * C ^ k)) := by
            calc
              |(P * H 0 ^ k).trace| ≤ N0 * ‖P * H 0 ^ k‖ := htr_abs _
              _ ≤ N0 * (‖P‖ * ‖H 0 ^ k‖) := by gcongr; exact norm_mul_le _ _
              _ ≤ N0 * (‖P‖ * (K0 * C ^ k)) := by
                gcongr; exact hpow_norm k 0 (Metric.mem_ball_self hR)
          calc
            (k.factorial : ℝ)⁻¹ * |(P * H 0 ^ k).trace|
                ≤ (k.factorial : ℝ)⁻¹ * (N0 * (‖P‖ * (K0 * C ^ k))) := by gcongr
            _ = (k.factorial : ℝ)⁻¹ * (N0 * ‖P‖ * K0 * C ^ k) := by ring
      have hderiv_val : (∑' k : ℕ, if k = 0 then 0 else (k.factorial : ℝ)⁻¹ *
          ∑ j ∈ Finset.range k, (P * H y ^ j * P * H y ^ (k - 1 - j)).trace) = g' y := by
        have hsumm_shift : Summable (fun k : ℕ => if k = 0 then 0 else (k.factorial : ℝ)⁻¹ *
            ∑ j ∈ Finset.range k, (P * H y ^ j * P * H y ^ (k - 1 - j)).trace) :=
          hv.of_norm_bounded fun k => hv_bound k y hy
        rw [hsumm_shift.tsum_eq_zero_add]
        simp [g']
      convert hderiv_g using 1
      · funext z; exact hg_eq z
      · exact hderiv_val.symm
  have hg'_le : ∀ y : ℝ, g' y ≤ g y := by
    intro y
    let hHy := hH_herm y
    let U : Matrix n n ℝ := hHy.eigenvectorUnitary
    let eigs : n → ℝ := hHy.eigenvalues
    have hspec : H y = U * diagonal eigs * star U := by
      simpa [U, eigs, Unitary.conjStarAlgAut_apply] using hHy.spectral_theorem
    have hU : star U * U = 1 := Unitary.coe_star_mul_self hHy.eigenvectorUnitary
    have hpow : ∀ m : ℕ, H y ^ m = U * diagonal (eigs ^ m) * star U := by
      intro m
      induction m with
      | zero =>
        rw [pow_zero]
        change 1 = U * diagonal (fun _ => 1) * star U
        rw [diagonal_one, mul_one]
        exact (Unitary.coe_mul_star_self hHy.eigenvectorUnitary).symm
      | succ m ih =>
        rw [pow_succ, ih, hspec]
        calc
          U * diagonal (eigs ^ m) * star U * (U * diagonal eigs * star U)
              = U * diagonal (eigs ^ m) * (star U * U) * diagonal eigs * star U := by simp only [mul_assoc]
          _ = U * (diagonal (eigs ^ m) * diagonal eigs) * star U := by
            rw [hU, mul_one]; simp only [mul_assoc]
          _ = U * diagonal (eigs ^ (m + 1)) * star U := by
            have hd : (fun i => (eigs ^ m) i * eigs i) = eigs ^ (m + 1) := by
              ext i; simp [pow_succ]
            rw [diagonal_mul_diagonal, hd]
    let w : n → ℝ := star U *ᵥ x
    let q : n → ℝ := fun i => w i ^ 2
    have hq_nonneg : ∀ i, 0 ≤ q i := fun i => sq_nonneg _
    have hq_sum : ∑ i, q i = 1 := by
      have hxw : x ᵥ* U = w := by
        ext i
        simp only [w, vecMul, mulVec, dotProduct, star_apply, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      have h1 : w ⬝ᵥ w = 1 := by
        calc
          w ⬝ᵥ w = (x ᵥ* U) ⬝ᵥ (star U *ᵥ x) := by rw [hxw]
          _ = (x ᵥ* (U * star U)) ⬝ᵥ x := by
            rw [dotProduct_mulVec, vecMul_vecMul]
          _ = x ⬝ᵥ x := by
            dsimp only [U]
            rw [← Unitary.coe_star, Unitary.coe_mul_star_self hHy.eigenvectorUnitary, vecMul_one]
          _ = 1 := hx
      simpa [q, dotProduct, sq] using h1
    have hquad_pow : ∀ m : ℕ, x ⬝ᵥ (H y ^ m) *ᵥ x = ∑ i, q i * eigs i ^ m := by
      intro m
      rw [hpow m]
      have h1 : (U * diagonal (eigs ^ m) * star U) *ᵥ x = U *ᵥ (diagonal (eigs ^ m) *ᵥ w) := by
        simp only [w, mulVec_mulVec, mul_assoc]
      have hxw : x ᵥ* U = w := by
        ext i
        simp only [w, vecMul, mulVec, dotProduct, star_apply, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1, dotProduct_mulVec, hxw]
      change w ⬝ᵥ (diagonal (eigs ^ m) *ᵥ w) = ∑ i, q i * eigs i ^ m
      simp only [dotProduct, mulVec_diagonal, q, sq, Pi.pow_apply]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hterm_eq : ∀ k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
        ∑ j ∈ Finset.range (k + 1), (P * H y ^ j * P * H y ^ (k - j)).trace =
        ∑ i, ∑ j, (q i * q j) * (((k + 1).factorial : ℝ)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), eigs i ^ l * eigs j ^ (k - l)) := by
      intro k
      have h1 : ∀ l ∈ Finset.range (k + 1),
          (P * H y ^ l * P * H y ^ (k - l)).trace =
            (∑ i, q i * eigs i ^ l) * (∑ j, q j * eigs j ^ (k - l)) := by
        intro l _
        calc
          (P * H y ^ l * P * H y ^ (k - l)).trace
              = ((P * H y ^ l * P) * H y ^ (k - l)).trace := by simp only [mul_assoc]
          _ = (((x ⬝ᵥ H y ^ l *ᵥ x) • P) * H y ^ (k - l)).trace := by rw [hPMP]
          _ = (x ⬝ᵥ H y ^ l *ᵥ x) * (P * H y ^ (k - l)).trace := by
            rw [smul_mul_assoc, trace_smul, smul_eq_mul]
          _ = (x ⬝ᵥ H y ^ l *ᵥ x) * (x ⬝ᵥ H y ^ (k - l) *ᵥ x) := by rw [hPM_trace]
          _ = (∑ i, q i * eigs i ^ l) * (∑ j, q j * eigs j ^ (k - l)) := by
            rw [hquad_pow l, hquad_pow (k - l)]
      rw [Finset.sum_congr rfl h1]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.range (k + 1)) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm (s := Finset.range (k + 1)) (t := Finset.univ)]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun l _ => by ring
    have hg'_eq : g' y = ∑ i, ∑ j, (q i * q j) *
        (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
          ∑ l ∈ Finset.range (k + 1), eigs i ^ l * eigs j ^ (k - l)) := by
      simp_rw [g', hterm_eq]
      rw [Summable.tsum_finsetSum]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Summable.tsum_finsetSum]
        · refine Finset.sum_congr rfl fun j _ => tsum_mul_left
        · intro j _; exact (summable_secant_exp (eigs i) (eigs j)).mul_left _
      · intro i _
        exact summable_sum fun j _ => (summable_secant_exp (eigs i) (eigs j)).mul_left _
    have hg_val : g y = ∑ i, q i * Real.exp (eigs i) := by
      simp only [g, ← cfc_exp_eq_normedExp hHy, hPM_trace]
      rw [hHy.cfc_eq Real.exp]
      have h1 : (U * diagonal (Real.exp ∘ eigs) * star U) *ᵥ x =
          U *ᵥ (diagonal (Real.exp ∘ eigs) *ᵥ w) := by
        simp only [w, mulVec_mulVec, mul_assoc]
      change x ⬝ᵥ (U * diagonal (Real.exp ∘ eigs) * star U) *ᵥ x = _
      have hxw : x ᵥ* U = w := by
        ext i
        simp only [w, vecMul, mulVec, dotProduct, star_apply, star_trivial]
        refine Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [h1, dotProduct_mulVec, hxw]
      change w ⬝ᵥ (diagonal (Real.exp ∘ eigs) *ᵥ w) = _
      simp only [dotProduct, mulVec_diagonal, Function.comp_apply, q, sq]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hg'_eq, hg_val]
    calc
      ∑ i, ∑ j, (q i * q j) *
          (∑' k : ℕ, ((k + 1).factorial : ℝ)⁻¹ *
            ∑ l ∈ Finset.range (k + 1), eigs i ^ l * eigs j ^ (k - l))
          ≤ ∑ i, ∑ j, (q i * q j) * ((Real.exp (eigs i) + Real.exp (eigs j)) / 2) := by
            refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
            exact mul_le_mul_of_nonneg_left (secant_exp_le_avg (eigs i) (eigs j))
              (mul_nonneg (hq_nonneg i) (hq_nonneg j))
      _ = ∑ i, q i * Real.exp (eigs i) := by
        have hsplit : (∑ i, ∑ j, (q i * q j) * ((Real.exp (eigs i) + Real.exp (eigs j)) / 2)) =
            (∑ i, ∑ j, q i * q j * Real.exp (eigs i) / 2) +
            (∑ i, ∑ j, q i * q j * Real.exp (eigs j) / 2) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hsplit]
        have hs1 : (∑ i, ∑ j, q i * q j * Real.exp (eigs i) / 2) = (∑ i, q i * Real.exp (eigs i)) / 2 := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.mul_sum, hq_sum, mul_one]
        have hs2 : (∑ i, ∑ j, q i * q j * Real.exp (eigs j) / 2) = (∑ j, q j * Real.exp (eigs j)) / 2 := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_mul, hq_sum, one_mul]
        rw [hs1, hs2]
        ring
  have hphi_anti : Antitone (fun y : ℝ => Real.exp (-y) * g y) := by
    apply antitone_of_hasDerivAt_nonpos (f' := fun y => Real.exp (-y) * (g' y - g y))
    · intro y
      have hg_d := (hR_deriv (|y| + 1) (by positivity) y (by simp [dist_zero_right])).2
      have he_d : HasDerivAt (fun z => Real.exp (-z)) (-Real.exp (-y)) y :=
        ((Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).congr_deriv (by ring)
      exact (he_d.mul hg_d).congr_deriv (by ring)
    · intro y
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hg'_le y))
  let F : ℝ → ℝ := fun y => f y - (Real.exp y - 1) * g 0
  have hF_deriv : ∀ y : ℝ, HasDerivAt F (g y - Real.exp y * g 0) y := by
    intro y
    have hf_d := (hR_deriv (|y| + 1) (by positivity) y (by simp [dist_zero_right])).1
    have he_d := ((Real.hasDerivAt_exp y).sub_const 1).mul_const (g 0)
    exact hf_d.sub he_d
  have hF_le : F t ≤ F 0 := by
    rcases le_total 0 t with ht | ht
    · have hanti : AntitoneOn F (Set.Ici 0) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
        · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun y =>
            (hF_deriv y).continuousAt)
        · exact fun y _ => (hF_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Ici, Set.mem_Ioi] at hy
          rw [(hF_deriv y).deriv]
          have h := hphi_anti hy.le
          simp only [neg_zero, Real.exp_zero, one_mul] at h
          have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
          linarith
      exact hanti (Set.mem_Ici.mpr le_rfl) ht ht
    · have hmono : MonotoneOn F (Set.Iic 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Iic 0)
        · exact Continuous.continuousOn (continuous_iff_continuousAt.mpr fun y =>
            (hF_deriv y).continuousAt)
        · exact fun y _ => (hF_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Iic, Set.mem_Iio] at hy
          rw [(hF_deriv y).deriv]
          have h := hphi_anti hy.le
          simp only [neg_zero, Real.exp_zero, one_mul] at h
          have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos y).le
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at hmul
          linarith
      exact hmono ht (Set.mem_Iic.mpr le_rfl) ht
  simp only [F, Real.exp_zero, sub_self, zero_mul, sub_zero] at hF_le
  have hg0 : g 0 = x ⬝ᵥ NormedSpace.exp X *ᵥ x := by
    simp [g, H, hPM_trace]
  dsimp only [f, H] at hF_le
  rw [zero_smul, add_zero, hg0] at hF_le
  linarith

private lemma kl_le_vonNeumannDiv {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (x : n → ℝ) (hA : A.PosDef) (hB : B.PosDef) (hx : x ⬝ᵥ x = 1) :
    klDiv (x ⬝ᵥ A *ᵥ x) (x ⬝ᵥ B *ᵥ x) ≤ vonNeumannDiv A B := by
  have hx0 : x ≠ 0 := by
    intro h0; simp [h0] at hx
  have ha_pos : 0 < x ⬝ᵥ A *ᵥ x := by
    simpa [RCLike.re_to_real] using hA.re_dotProduct_pos hx0
  have hb_pos : 0 < x ⬝ᵥ B *ᵥ x := by
    simpa [RCLike.re_to_real] using hB.re_dotProduct_pos hx0
  let t : ℝ := Real.log ((x ⬝ᵥ A *ᵥ x) / (x ⬝ᵥ B *ᵥ x))
  let P : Matrix n n ℝ := vecMulVec x x
  let X : Matrix n n ℝ := cfc Real.log B
  have hX_herm : X.IsHermitian := cfc_predicate Real.log B
  have hP_herm : P.IsHermitian := by ext i j; simp [P, vecMulVec, mul_comm]
  let H : Matrix n n ℝ := X + t • P
  have hH_herm : H.IsHermitian := hX_herm.add (hP_herm.smul (IsSelfAdjoint.all t))
  let C : Matrix n n ℝ := cfc Real.exp H
  have hC_pos : C.PosDef := cfc_exp_posDef hH_herm
  have hC_log : cfc Real.log C = H := cfc_log_cfc_exp hH_herm
  have hklein : 0 ≤ (A * (cfc Real.log A - H) - A + C).trace := by
    simpa [← hC_log] using klein_inequality hA hC_pos
  have hB_eq : NormedSpace.exp X = B := by
    rw [← cfc_exp_eq_normedExp hX_herm]
    dsimp only [X]
    have hlog_cont : ContinuousOn Real.log (spectrum ℝ B) := by
      refine Real.continuousOn_log.mono fun y hy => ?_
      obtain ⟨i, rfl⟩ := hB.1.spectrum_real_eq_range_eigenvalues ▸ hy
      exact (hB.eigenvalues_pos i).ne'
    have hcomp1 : cfc Real.exp (cfc Real.log B) = cfc (Real.exp ∘ Real.log) B :=
      (cfc_comp (R := ℝ) Real.exp Real.log B hB.1
        (Real.continuous_exp.continuousOn.mono (Set.subset_univ _)) hlog_cont).symm
    have hcomp2 : cfc (Real.exp ∘ Real.log) B = cfc (id : ℝ → ℝ) B := by
      refine cfc_congr (fun y hy => Real.exp_log ?_)
      obtain ⟨i, rfl⟩ := hB.1.spectrum_real_eq_range_eigenvalues ▸ hy
      exact hB.eigenvalues_pos i
    rw [hcomp1, hcomp2]
    exact cfc_id ℝ B hB.1
  have hgt : C.trace ≤ B.trace + (Real.exp t - 1) * (x ⬝ᵥ B *ᵥ x) := by
    have h1 := golden_thompson_rank_one hX_herm hx t
    rw [← cfc_exp_eq_normedExp hH_herm, hB_eq] at h1
    exact h1
  have htr_AP : (A * P).trace = x ⬝ᵥ A *ᵥ x := by
    simp only [trace, diag_apply, mul_apply, P, vecMulVec_apply, dotProduct, mulVec,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hij : A j i = A i j := (by simpa using hA.1.apply j i : A i j = A j i).symm
    rw [hij]
    ring
  have hAP_eq : (A * (t • P)).trace = t * (x ⬝ᵥ A *ᵥ x) := by
    rw [mul_smul_comm, trace_smul, smul_eq_mul, htr_AP]
  have hexp_t : (Real.exp t - 1) * (x ⬝ᵥ B *ᵥ x) = x ⬝ᵥ A *ᵥ x - x ⬝ᵥ B *ᵥ x := by
    simp only [t, Real.exp_log (div_pos ha_pos hb_pos)]
    field_simp [hb_pos.ne']
  have hrearr : (A * (cfc Real.log A - H) - A + C).trace =
      vonNeumannDiv A B - t * (x ⬝ᵥ A *ᵥ x) + (C.trace - B.trace) := by
    simp only [vonNeumannDiv, H, sub_add_eq_sub_sub, mul_sub, trace_sub, trace_add, hAP_eq]
    ring
  rw [hrearr] at hklein
  simp only [klDiv, t] at *
  linarith

private lemma cube_counterexample :
    ∃ (A B : Matrix (Fin 2) (Fin 2) ℝ) (x : Fin 2 → ℝ),
      A.PosDef ∧ B.PosDef ∧ x ⬝ᵥ x = 1 ∧
      matrixBregmanCube A B < bregmanCube (x ⬝ᵥ A *ᵥ x) (x ⬝ᵥ B *ᵥ x) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![5, 0; 0, 2]
  let B : Matrix (Fin 2) (Fin 2) ℝ := !![1, 1; 1, 2]
  let x : Fin 2 → ℝ := ![1, 0]
  refine ⟨A, B, x, ?_, ?_, ?_, ?_⟩
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [A], fun v hv => ?_⟩
    rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
    have hinner : ∀ i : Fin 2, (v.sum fun j xj => star (v i) * A i j * xj) =
        ∑ j : Fin 2, star (v i) * A i j * v j :=
      fun i => Finsupp.sum_fintype v _ (fun _ => by simp)
    simp_rw [hinner]
    have hq : (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * A i j * v j) =
        5 * v 0 ^ 2 + 2 * v 1 ^ 2 := by
      simp [A, Fin.sum_univ_two]; ring
    rw [hq]
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hv
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    fin_cases i <;> dsimp at hi <;> nlinarith [sq_pos_iff.mpr hi, sq_nonneg (v 0), sq_nonneg (v 1)]
  · refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [B], fun v hv => ?_⟩
    rw [Finsupp.sum_fintype v _ (fun _ => by simp)]
    have hinner : ∀ i : Fin 2, (v.sum fun j xj => star (v i) * B i j * xj) =
        ∑ j : Fin 2, star (v i) * B i j * v j :=
      fun i => Finsupp.sum_fintype v _ (fun _ => by simp)
    simp_rw [hinner]
    have hq : (∑ i : Fin 2, ∑ j : Fin 2, star (v i) * B i j * v j) =
        (v 0 + v 1) ^ 2 + v 1 ^ 2 := by
      simp [B, Fin.sum_univ_two]; ring
    rw [hq]
    obtain ⟨i, hi⟩ := DFunLike.ne_iff.mp hv
    simp only [Finsupp.coe_zero, Pi.zero_apply] at hi
    fin_cases i <;> dsimp at hi
    · by_cases h1 : v 1 = 0
      · have h0 : v 0 ≠ 0 := hi
        nlinarith [sq_pos_iff.mpr h0]
      · nlinarith [sq_pos_iff.mpr h1, sq_nonneg (v 0 + v 1)]
    · nlinarith [sq_pos_iff.mpr hi, sq_nonneg (v 0 + v 1)]
  · simp [x, dotProduct, Fin.sum_univ_two]
  · simp only [matrixBregmanCube, bregmanCube, A, B, x, trace, diag_apply, Fin.sum_univ_two,
      pow_succ, pow_zero, one_mul, mul_apply, Matrix.sub_apply, Matrix.smul_apply,
      dotProduct, mulVec, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_93149.main := by
  refine ⟨fun A B x _ _ hx => sq_quad_diff_le_frobenius A B x hx,
    fun A B x hA hB hx => kl_le_vonNeumannDiv A B x hA hB hx,
    cube_counterexample⟩
