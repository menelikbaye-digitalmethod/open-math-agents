import OMAStatements.S_mo_507191

/-!
# Banach-valued simplex interpolation in parameter-space supremum and L² norms

Source: https://mathoverflow.net/questions/507191
Credit: @thomasharvey94

The compact reference cell has fixed nodes and continuous scalar Lagrange
shape functions reproducing polynomials of total degree at most p. Its
affine images form the mesh; at each data point, the cell selector chooses
a containing cell and its reference coordinates. The mesh diameter bounds
the distance to every node of the selected cell.

The output E is an arbitrary real Banach space. A contraction J maps E into
the space in which the error is measured. For the original problem take
E = H¹(Ω_x), F = L²(Ω_x), the canonical inclusion for J, and parameter
Lebesgue measure for μ. The input extends canonically to boundary nodes.

The mixed derivative indexed by a coordinate tuple is an ordinary repeated
coordinate partial. L bounds their Lipschitz constants for tuples of length
p. The Lebesgue constant Λ can be chosen before the mesh, data, and target
spaces are specified.
-/

section

open Set Filter
open scoped Pointwise

namespace OMA.S_mo_507191

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

def line (x v : V) (t : ℝ) := x+t • v

theorem line_mem {K : Set V} (hc : Convex ℝ K) {x y : V} (hx : x∈K) (hy : y∈K)
    {t : ℝ} (ht : t∈Icc 0 1) : line x (y-x) t ∈ K := by
  have h := hc hx hy (sub_nonneg.mpr ht.2) ht.1 (show (1-t)+t=1 by ring)
  convert h using 1
  simp [line,sub_smul,smul_sub]
  abel

theorem line_deriv {K : Set V} (hK : UniqueDiffOn ℝ K) {f : V → E} {p : ℕ}
    (hf : ContDiffOn ℝ p f K) (x v : V) (hin : MapsTo (line x v) (Icc 0 1) K)
    {t : ℝ} (ht : t∈Icc 0 1) {k : ℕ} (hk : k ≤ p) :
    iteratedDerivWithin k (f ∘ line x v) (Icc 0 1) t =
      iteratedFDerivWithin ℝ k f K (line x v t) (fun _ => v) := by
  let S : Set V := (fun y => -x+y) '' K
  let L : ℝ →L[ℝ] V := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  let F (y : V) := f (x+y)
  have hS : UniqueDiffOn ℝ S := by
    apply hK.image (f' := fun _ => ContinuousLinearMap.id ℝ V)
    · intro y _
      exact ((hasFDerivAt_id y).const_add (-x)).hasFDerivWithinAt
    · exact fun _ _ => Function.surjective_id.denseRange
  have hFs : ContDiffOn ℝ p F S := by
    apply hf.comp (contDiffOn_const.add contDiffOn_id)
    rintro _ ⟨u,hu,rfl⟩
    simpa using hu
  have hpre : Icc 0 1 ⊆ L ⁻¹' S := by
    intro u hu
    refine ⟨line x v u,hin hu,?_⟩
    simp [line,L]
  have htay := ((hFs.ftaylorSeriesWithin hS).compContinuousLinearMap L).mono hpre
  have H := htay.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k)
    (by exact_mod_cast hk) (uniqueDiffOn_Icc zero_lt_one) ht
  have hs : x +ᵥ S = K := by
    change (fun y => x+y) '' ((fun y => -x+y) '' K) = K
    rw [image_image]
    simp
  rw [iteratedDerivWithin_eq_iteratedFDerivWithin]
  change (iteratedFDerivWithin ℝ k (F ∘ L) (Icc 0 1) t) (fun _ => 1) = _
  rw [← H]
  change (iteratedFDerivWithin ℝ k (fun y => f (x+y)) S (L t))
    (fun _ => L 1) = _
  rw [iteratedFDerivWithin_comp_add_left,hs]
  simp [L,line]

end OMA.S_mo_507191

end

section

open Set MeasureTheory
namespace OMA.S_mo_507191

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def jet (p : ℕ) (K : Set V) (f : V → E) (x y : V) : E :=
  ∑ k ∈ Finset.range (p+1), ((k.factorial:ℝ)⁻¹) •
    iteratedFDerivWithin ℝ k f K x (fun _ => y-x)

theorem remainder {K : Set V} (hK : UniqueDiffOn ℝ K) (hc : Convex ℝ K)
    {p : ℕ} {f : V → E} (hf : ContDiffOn ℝ (p+1:ℕ) f K)
    (B : ℝ) (hB : ∀ y ∈ K, ‖iteratedFDerivWithin ℝ (p+1) f K y‖ ≤ B)
    {x y : V} (hx : x ∈ K) (hy : y ∈ K) :
    ‖f y-jet p K f x y‖ ≤ B*‖y-x‖^(p+1)/(p+1).factorial := by
  let g := f ∘ line x (y-x)
  have hmap : MapsTo (line x (y-x)) (Icc 0 1) K := fun _ h => line_mem hc hx hy h
  have hg : ContDiffOn ℝ (p+1:ℕ) g (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    apply hf.comp _ hmap
    exact (contDiffOn_const.add (contDiffOn_id.smul contDiffOn_const))
  have he := taylor_integral_remainder (x := 1) (x₀ := 0) hg
  rw [uIcc_of_le zero_le_one] at he
  have hjet : taylorWithinEval g p (Icc 0 1) 0 1 = jet p K f x y := by
    rw [taylor_within_apply,jet]
    apply Finset.sum_congr rfl
    intro k hk
    have H := line_deriv hK hf x (y-x) hmap (show (0:ℝ)∈Icc 0 1 by simp)
      (show k≤p+1 by have := Finset.mem_range.mp hk; omega)
    simpa [g,line] using congrArg (fun a : E => ((k.factorial:ℝ)⁻¹) • a) H
  have hy' : g 1 = f y := by simp [g,line]
  rw [hjet,hy'] at he
  rw [he]
  let C := B*‖y-x‖^(p+1)
  have bound : ∀ t ∈ Icc (0:ℝ) 1, ‖iteratedDerivWithin (p+1) g (Icc 0 1) t‖ ≤ C := by
    intro t ht
    rw [show iteratedDerivWithin (p+1) g (Icc 0 1) t = _ from
      line_deriv hK hf x (y-x) hmap ht le_rfl]
    calc
      _ ≤ ‖iteratedFDerivWithin ℝ (p+1) f K (line x (y-x) t)‖ *
        ∏ _i : Fin (p+1), ‖y-x‖ :=
          (iteratedFDerivWithin ℝ (p+1) f K _).le_opNorm _
      _ ≤ _ := by simp [C]; exact mul_le_mul_of_nonneg_right (hB _ (hmap ht)) (by positivity)
  calc
    _ ≤ ∫ t : ℝ in 0..1, ((1-t)^p/(p.factorial:ℝ))*C := by
      apply intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      · apply Filter.Eventually.of_forall
        intro t ht
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity))]
        exact mul_le_mul_of_nonneg_left (bound t ⟨ht.1.le,ht.2⟩)
          (div_nonneg (pow_nonneg (sub_nonneg.mpr ht.2) _) (by positivity))
      · exact (by fun_prop : Continuous (fun t : ℝ => ((1-t)^p/(p.factorial:ℝ))*C)).intervalIntegrable ..
    _ = _ := by
      rw [intervalIntegral.integral_mul_const,intervalIntegral.integral_div,
        intervalIntegral.integral_comp_sub_left (fun t : ℝ => t^p) 1]
      simp [integral_pow,Nat.factorial_succ,C,mul_inv_rev,div_eq_mul_inv]
      ring

end OMA.S_mo_507191

end

section

open Set
namespace OMA.S_mo_507191

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The usual scalar polynomial reproduction equations in homogeneous Taylor
coordinates centered at the interpolation point. -/
def ExactWeights {q : ℕ} (p : ℕ) (z : Fin q → V) (x : V) (w : Fin q → ℝ) : Prop :=
  (∑ i, w i) = 1 ∧ ∀ k : ℕ, 0 < k → k ≤ p →
    ∀ A : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) ℝ,
      ∑ i, w i * A (fun _ => z i-x) = 0



theorem ExactWeights.vector_moment {p q : ℕ} {z : Fin q → V} {x : V} {w : Fin q → ℝ}
    (hw : ExactWeights p z x w) {k : ℕ} (h₀ : 0 < k) (hk : k ≤ p)
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => V) E) :
    ∑ i, w i • A (fun _ => z i-x) = 0 := by
  apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
  intro ℓ
  simpa [map_sum,map_smul] using hw.2 k h₀ hk (ℓ.compContinuousMultilinearMap A)

theorem ExactWeights.jet {p q : ℕ} {z : Fin q → V} {x : V} {w : Fin q → ℝ}
    (hw : ExactWeights p z x w) (K : Set V) (f : V → E) :
    interpolate z w (jet p K f x) = f x := by
  simp only [interpolate,OMA.S_mo_507191.jet,Finset.smul_sum]
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (0:ℕ)]
  · simp [← Finset.sum_smul,hw.1]
  · intro k hk hk0
    have h := hw.vector_moment (Nat.pos_of_ne_zero hk0)
       (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) (iteratedFDerivWithin ℝ k f K x)
    simp_rw [smul_comm (w _) _,← Finset.smul_sum,h,smul_zero]
  · simp

theorem cell_bound [CompleteSpace E] {K : Set V} (hK : UniqueDiffOn ℝ K) (hc : Convex ℝ K)
    {q p : ℕ} {z : Fin q → V} {x : V} {w : Fin q → ℝ} (hw : ExactWeights p z x w)
    (hx : x ∈ K) (hz : ∀ i, z i ∈ K) {d B : ℝ} (hd : ∀ i, ‖z i-x‖ ≤ d) (hB₀ : 0 ≤ B)
    {f : V → E} (hf : ContDiffOn ℝ (p+1:ℕ) f K)
    (hB : ∀ y ∈ K, ‖iteratedFDerivWithin ℝ (p+1) f K y‖ ≤ B) :
    ‖interpolate z w f-f x‖ ≤ (∑ i, |w i|)*(B*d^(p+1)/(p+1).factorial) := by
  rw [← hw.jet K f]
  simp only [interpolate,← Finset.sum_sub_distrib,← smul_sub,Finset.sum_mul]
  calc
    _ ≤ ∑ i, ‖w i • (f (z i)-jet p K f x (z i))‖ := norm_sum_le _ _
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [norm_smul,Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      refine (remainder hK hc hf B hB hx (hz i)).trans ?_
      gcongr
      exact hd i

end OMA.S_mo_507191

end

section

open Filter Set Topology

namespace OMA.S_mo_507191

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

noncomputable def hom (o : V) (s : ℝ) (x : V) := (1-s) • o+s • x

theorem hom_sub (o : V) (s : ℝ) (x y : V) : hom o s x-hom o s y=s • (x-y) := by
  simp [hom,smul_sub]

theorem ExactWeights.hom {q p : ℕ} {x : V} {z : Fin q → V} {w : Fin q → ℝ}
    (hw : ExactWeights p z x w) (o : V) (s : ℝ) :
    ExactWeights p (fun i => OMA.S_mo_507191.hom o s (z i)) (OMA.S_mo_507191.hom o s x) w := by
  refine ⟨hw.1,fun k h₀ hk A => ?_⟩
  simp_rw [hom_sub]
  have h (i : Fin q) : A (fun _ => s • (z i-x)) = s^k * A (fun _ => z i-x) := by
    simpa using A.toMultilinearMap.map_smul_univ (fun _ => s) (fun _ => z i-x)
  simp_rw [h,mul_left_comm (w _) (s^k),← Finset.mul_sum,hw.2 k h₀ hk A,mul_zero]

theorem closure_bound {Ω : Set V} (ho : IsOpen Ω) (hc : Convex ℝ Ω) (hn : Ω.Nonempty)
    {p q : ℕ} {z : Fin q → V} {x : V} {w : Fin q → ℝ} (hw : ExactWeights p z x w)
    (hx : x ∈ closure Ω) (hz : ∀ i, z i ∈ closure Ω) {d B : ℝ}
    (hd : ∀ i, ‖z i-x‖ ≤ d) (hB₀ : 0 ≤ B)
    {f : V → E} (hf : ContDiffOn ℝ (p+1:ℕ) f Ω) (hcont : ContinuousOn f (closure Ω))
    (hB : ∀ y ∈ Ω, ‖iteratedFDeriv ℝ (p+1) f y‖ ≤ B) :
    ‖interpolate z w f-f x‖ ≤ (∑ i, |w i|)*(B*d^(p+1)/(p+1).factorial) := by
  obtain ⟨o,h₀⟩ := hn
  have inside {s : ℝ} (hs : s∈Ioo (0:ℝ) 1) {y : V} (hy : y∈closure Ω) : hom o s y ∈ Ω := by
    simpa [hom,ho.interior_eq] using hc.combo_interior_closure_mem_interior
      (show o∈interior Ω by simpa [ho.interior_eq] using h₀) hy
      (sub_pos.mpr hs.2) hs.1.le (show (1-s)+s=1 by ring)
  have hlim (y : V) (hy : y ∈ closure Ω) :
      Tendsto (fun s => f (hom o s y)) (𝓝[<] (1:ℝ)) (𝓝 (f y)) := by
    apply (hcont y hy).tendsto.comp
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have ht : Continuous (fun s : ℝ => hom o s y) := by unfold hom; fun_prop
      have ht' : Tendsto (fun s => hom o s y) (𝓝[<] 1) (𝓝 (hom o 1 y)) :=
        ht.continuousAt.continuousWithinAt
      simpa [hom] using ht'
    · filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with s hs
      exact subset_closure (inside hs hy)
  have hconv : Tendsto (fun s => ‖interpolate (fun i => hom o s (z i)) w f-f (hom o s x)‖)
      (𝓝[<] (1:ℝ)) (𝓝 ‖interpolate z w f-f x‖) := by
    unfold interpolate
    exact ((tendsto_finsetSum _ (fun i _ => (hlim (z i) (hz i)).const_smul _)).sub (hlim x hx)).norm
  apply le_of_tendsto hconv
  filter_upwards [Ioo_mem_nhdsLT (show (0:ℝ)<1 by norm_num)] with s hs
  refine cell_bound ho.uniqueDiffOn hc (hw.hom o s) (inside hs hx) (fun i => inside hs (hz i))
    ?_ hB₀ hf ?_
  · intro i
    rw [hom_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hs.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hs.2.le).trans (hd i)
  · intro y hy
    rw [iteratedFDerivWithin_of_isOpen (p+1) ho hy]
    exact hB y hy

end OMA.S_mo_507191

end

section

open Set
open scoped NNReal
namespace OMA.S_mo_507191







variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem coordinate_norm {N k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Param N) E)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ j : Fin k → Fin N, ‖A (fun i => basisVector (j i))‖ ≤ M) :
    ‖A‖ ≤ (N:ℝ)^k*M := by
  classical
  apply ContinuousMultilinearMap.opNorm_le_bound (by positivity)
  intro m
  have repr (i : Fin k) : (∑ j : Fin N, (m i j) • basisVector j) = m i := by
    simpa [basisVector,← EuclideanSpace.basisFun_apply] using (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (m i)
  have expand : A m = ∑ j : Fin k → Fin N, (∏ i, m i (j i)) • A (fun i => basisVector (j i)) := by
    calc
      _ = A (fun i => ∑ j : Fin N, (m i j) • basisVector j) := by simp [repr]
      _ = ∑ j : Fin k → Fin N, A (fun i => (m i (j i)) • basisVector (j i)) :=
        A.toMultilinearMap.map_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        exact A.toMultilinearMap.map_smul_univ _ _
  rw [expand]
  calc
    _ ≤ ∑ j : Fin k → Fin N, ‖(∏ i, m i (j i)) • A (fun i => basisVector (j i))‖ := norm_sum_le _ _
    _ ≤ ∑ _j : Fin k → Fin N, (∏ i, ‖m i‖) * M := by
      apply Finset.sum_le_sum
      intro j _
      rw [norm_smul,Real.norm_eq_abs,Finset.abs_prod]
      apply mul_le_mul _ (h j) (norm_nonneg _) (Finset.prod_nonneg fun i _ => norm_nonneg _)
      apply Finset.prod_le_prod (fun i _ => abs_nonneg _)
      exact fun i _ => PiLp.norm_apply_le (m i) (j i)
    _ = _ := by simp; ring

theorem derivative_bound {N p : ℕ} {Ω : Set (Param N)} (ho : IsOpen Ω) {f : Param N → E}
    (hf : ContDiffOn ℝ (p+1:ℕ) f Ω) (L : ℝ≥0)
    (hL : ∀ j : Fin p → Fin N, LipschitzOnWith L (mixed j f) Ω) {x : Param N} (hx : x ∈ Ω) :
    ‖iteratedFDeriv ℝ (p+1) f x‖ ≤ (N:ℝ)^(p+1)*L := by
  apply coordinate_norm _ L.coe_nonneg
  intro j
  have hd : DifferentiableAt ℝ (iteratedFDeriv ℝ p f) x :=
    (hf.contDiffAt (ho.mem_nhds hx)).differentiableAt_iteratedFDeriv (by exact_mod_cast p.lt_succ_self)
  rw [hd.iteratedFDeriv_succ_apply_left']
  change ‖(fderiv ℝ (mixed (fun i => j i.succ) f) x) (basisVector (j 0))‖ ≤ _
  calc
    _ ≤ ‖fderiv ℝ (mixed (fun i => j i.succ) f) x‖ * ‖basisVector (j 0)‖ :=
      (fderiv ℝ _ x).le_opNorm _
    _ ≤ (L:ℝ)*‖basisVector (j 0)‖ := mul_le_mul_of_nonneg_right
       (norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hx) (hL _)) (norm_nonneg _)
    _ = _ := by simp [basisVector]

end OMA.S_mo_507191

end

section

open Set MvPolynomial

namespace OMA.S_mo_507191

/-- Interpolation of all scalar polynomials of total degree at most p. -/


noncomputable def diagPoly {N k : ℕ} (A : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Param N) ℝ) (x : Param N) : MvPolynomial (Fin N) ℝ :=
  ∑ j : Fin k → Fin N, C (A (fun r => basisVector (j r))) *
    ∏ r : Fin k, (X (j r) + C (-x (j r)))

theorem total_diag {N k : ℕ} (A : ContinuousMultilinearMap ℝ
    (fun _ : Fin k => Param N) ℝ) (x : Param N) : (diagPoly A x).totalDegree ≤ k := by
  apply totalDegree_finsetSum_le
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _r : Fin k, 1 := by
      apply Finset.sum_le_sum
      intro r _
      exact (totalDegree_add _ _).trans (by simp)
    _ = k := by simp

theorem eval_diag {N k : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin k => Param N) ℝ)
    (x y : Param N) : eval y (diagPoly A x) = A (fun _ => y-x) := by
  classical
  have repr : (∑ j : Fin N, (y j-x j) • basisVector j) = y-x := by
    simpa [basisVector,← EuclideanSpace.basisFun_apply,PiLp.sub_apply] using
      (EuclideanSpace.basisFun (Fin N) ℝ).sum_repr (y-x)
  rw [diagPoly,map_sum]
  conv_rhs => rw [← repr]
  change _ = A.toMultilinearMap (fun _ => ∑ j, (y j-x j) • basisVector j)
  rw [A.toMultilinearMap.map_sum (fun _ j => (y j-x j) • basisVector j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [A.toMultilinearMap.map_smul_univ (fun r => y (j r)-x (j r)) (fun r => basisVector (j r))]
  simp [sub_eq_add_neg,mul_comm]

theorem PolynomialExact.weights {N p q : ℕ} {z : Fin q → Param N} {x : Param N} {w : Fin q → ℝ}
    (h : PolynomialExact p z x w) : ExactWeights p z x w := by
  refine ⟨by simpa using h 1 (by simp),fun k hk hp A => ?_⟩
  have H := h (diagPoly A x) ((total_diag A x).trans hp)
  simp only [eval_diag,sub_self] at H
  have hx : A (fun _ => 0) = 0 := A.map_coord_zero (i := ⟨0,hk⟩) rfl
  simpa only [hx] using H



theorem ExactWeights.affine {N p q : ℕ} {z : Fin q → Param N} {x : Param N} {w : Fin q → ℝ}
    (h : ExactWeights p z x w) (o : Param N) (L : Param N →L[ℝ] Param N) :
    ExactWeights p (fun i => affineNode o L (z i)) (affineNode o L x) w := by
  refine ⟨h.1,fun k h₀ hk A => ?_⟩
  have H := h.2 k h₀ hk (A.compContinuousLinearMap (fun _ => L))
  simpa [affineNode,map_sub] using H

end OMA.S_mo_507191

end

section

open Filter Set Topology MeasureTheory
open scoped NNReal ENNReal

namespace OMA.S_mo_507191

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] in
theorem extension_cont {N : ℕ} {Ω : Set (Param N)} {f : Param N → E} {L : ℝ≥0}
    (hf : LipschitzOnWith L f Ω) : ContinuousOn (extendFrom Ω f) (closure Ω) := by
  apply continuousOn_extendFrom Subset.rfl
  intro x hx
  have : NeBot (𝓝[Ω] x) := mem_closure_iff_nhdsWithin_neBot.mp hx
  have hc : Cauchy (𝓝[Ω] x) := cauchy_nhds.mono nhdsWithin_le_nhds
  exact CompleteSpace.complete (hc.map_of_le hf.uniformContinuousOn inf_le_right)

theorem reference_bound {N q : ℕ} {R : Set (Param N)} (hR : IsCompact R)
    (φ : Fin q → Param N → ℝ) (hφ : ∀ i, ContinuousOn (φ i) R) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ y ∈ R, ∑ i, |φ i y| ≤ Λ := by
  have h : ContinuousOn (fun y => ∑ i, |φ i y|) R :=
    continuousOn_finsetSum _ (fun i _ => (hφ i).abs)
  obtain ⟨b,hb⟩ := (hR.image_of_continuousOn h).bddAbove
  exact ⟨max 0 b,le_max_left _ _,fun y hy => (hb ⟨y,hy,rfl⟩).trans (le_max_right _ _)⟩

omit [NormedSpace ℝ F] in
theorem integrated_bounds {N : ℕ} {Ω : Set (Param N)} (hΩ : MeasurableSet Ω)
    (μ : Measure (Param N)) {g : Param N → F} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x∈Ω, ‖g x‖ ≤ C) :
    eLpNorm g ∞ (μ.restrict Ω) ≤ ENNReal.ofReal C ∧
    eLpNorm g 2 (μ.restrict Ω) ≤ ENNReal.ofReal C*(μ Ω)^(1/2:ℝ) := by
  have he : ∀ᵐ x ∂μ.restrict Ω, ‖g x‖ ≤ C := (ae_restrict_iff' hΩ).mpr (Eventually.of_forall h)
  constructor
  · exact eLpNormEssSup_le_of_ae_bound he
  · refine (eLpNorm_mono_ae_real (p := 2) he).trans ?_
    rw [eLpNorm_const' C (by norm_num) (by norm_num),← ofReal_norm,
      Real.norm_of_nonneg hC,Measure.restrict_apply_univ]
    norm_num



theorem estimates {N p q : ℕ} (Ω : Set (Param N)) (ho : IsOpen Ω) (hc : Convex ℝ Ω)
    (hn : Ω.Nonempty) (μ : Measure (Param N)) (f : Param N → E)
    (hf : ContDiffOn ℝ (p+1:ℕ) f Ω) (L₀ L : ℝ≥0) (h₀ : LipschitzOnWith L₀ f Ω)
    (hL : ∀ j : Fin p → Fin N, LipschitzOnWith L (mixed j f) Ω)
    (J : E →L[ℝ] F) (hJ : ∀ y, ‖J y‖ ≤ ‖y‖)
    (z : Param N → Fin q → Param N) (w : Param N → Fin q → ℝ) (h Λ : ℝ)
    (hh : 0 ≤ h) (hΛ : 0 ≤ Λ) (hz : ∀ t∈Ω, ∀ i, z t i ∈ closure Ω)
    (diam : ∀ t∈Ω, ∀ i, ‖z t i-t‖ ≤ h)
    (hw : ∀ t∈Ω, ExactWeights p (z t) t (w t))
    (leb : ∀ t∈Ω, ∑ i, |w t i| ≤ Λ) :
    let C := Λ*((N:ℝ)^(p+1)*L*h^(p+1)/(p+1).factorial)
    (∀ t∈Ω, ‖meshError Ω f J z w t‖ ≤ C) ∧
    eLpNorm (meshError Ω f J z w) ∞ (μ.restrict Ω) ≤ ENNReal.ofReal C ∧
    eLpNorm (meshError Ω f J z w) 2 (μ.restrict Ω) ≤ ENNReal.ofReal C*(μ Ω)^(1/2:ℝ) := by
  let u := extendFrom Ω f
  have hu : EqOn u f Ω := extendFrom_extends h₀.continuousOn
  have hub (x : Param N) (hx : x∈Ω) : ‖iteratedFDeriv ℝ (p+1) u x‖ ≤ (N:ℝ)^(p+1)*L := by
    have he : u =ᶠ[𝓝 x] f := by filter_upwards [ho.mem_nhds hx] with y hy using hu hy
    rw [(he.iteratedFDeriv (𝕜 := ℝ) (p+1)).eq_of_nhds]
    exact derivative_bound ho hf L hL hx
  dsimp only
  have hpoint (t : Param N) (ht : t∈Ω) : ‖meshError Ω f J z w t‖ ≤
      Λ*((N:ℝ)^(p+1)*L*h^(p+1)/(p+1).factorial) := by
    change ‖J (interpolate (z t) (w t) u-f t)‖ ≤ _
    rw [← hu ht]
    refine (hJ _).trans ((closure_bound ho hc hn (hw t ht) (subset_closure ht) (hz t ht)
      (diam t ht) (by positivity) (hf.congr hu) (extension_cont h₀) hub).trans ?_)
    exact mul_le_mul_of_nonneg_right (leb t ht) (by positivity)
  exact ⟨hpoint,integrated_bounds ho.measurableSet μ (by positivity) hpoint⟩

end OMA.S_mo_507191

end

section

open Set Filter MeasureTheory
open scoped ENNReal

namespace OMA.S_mo_507191

theorem nodalError_memLp {N m q : ℕ} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Ω R : Set (Param N)} (f : Param N → E) (hf : ContinuousOn f Ω) (J : E →L[ℝ] F)
    (node : Fin q → Param N) (φ : Fin q → Param N → ℝ) (hφ : ∀ i, ContinuousOn (φ i) R)
    (o : Fin m → Param N) (A : Fin m → Param N →L[ℝ] Param N)
    (cell : Param N → Fin m) (ξ : Param N → Param N)
    (hcell : ∀ k, MeasurableSet {x ∈ Ω | cell x = k})
    (hξ : ∀ k, ContinuousOn ξ {x ∈ Ω | cell x = k}) (hξR : MapsTo ξ Ω R)
    (μ : Measure (Param N)) [IsFiniteMeasure (μ.restrict Ω)] (C : ℝ)
    (h : ∀ x∈Ω, ‖nodalError Ω f J node φ o A cell ξ x‖ ≤ C) :
    MemLp (nodalError Ω f J node φ o A cell ξ) ∞ (μ.restrict Ω) ∧
      MemLp (nodalError Ω f J node φ o A cell ξ) 2 (μ.restrict Ω) := by
  let s := fun k : Fin m => {x ∈ Ω | cell x = k}
  have hu : (⋃ k, s k) = Ω := by
    ext x
    simp [s]
  have hc (k : Fin m) : ContinuousOn (nodalError Ω f J node φ o A cell ξ) (s k) := by
    let v := fun i => extendFrom Ω f (affineNode (o k) (A k) (node i))
    have hweight (i : Fin q) : ContinuousOn (fun x => φ i (ξ x) • v i) (s k) :=
      ((hφ i).comp (hξ k) (fun _ hx => hξR hx.1)).smul continuousOn_const
    have he : ContinuousOn (fun x => J ((∑ i, φ i (ξ x) • v i)-f x)) (s k) :=
      J.continuous.comp_continuousOn ((continuousOn_finsetSum _ (fun i _ => hweight i)).sub
        (hf.mono fun _ hx => hx.1))
    apply he.congr
    intro x hx
    simp only [nodalError,meshError,interpolate,v,hx.2]
  have hm : AEStronglyMeasurable (nodalError Ω f J node φ o A cell ξ) (μ.restrict Ω) := by
    have hme := AEStronglyMeasurable.iUnion fun k => (hc k).aestronglyMeasurable (μ := μ) (hcell k)
    simpa only [hu] using hme
  have hs : MeasurableSet Ω := hu ▸ MeasurableSet.iUnion hcell
  have hb : ∀ᵐ x ∂μ.restrict Ω, ‖nodalError Ω f J node φ o A cell ξ x‖ ≤ C :=
    (ae_restrict_iff' hs).mpr (Eventually.of_forall h)
  exact ⟨memLp_top_of_bound hm C hb, MemLp.of_bound hm C hb⟩

end OMA.S_mo_507191
end

section

open Set MeasureTheory
open scoped NNReal ENNReal
namespace OMA.S_mo_507191

universe u v





theorem answer {N p q : ℕ} (R : Set (Param N)) (hR : IsCompact R)
    (node : Fin q → Param N) (φ : Fin q → Param N → ℝ)
    (hφ : ∀ i, ContinuousOn (φ i) R)
    (hr : ∀ t∈R, PolynomialExact p node t (fun i => φ i t)) :
    ∃ Λ : ℝ, 0 ≤ Λ ∧ MeshEstimate.{u,v} N p q R node φ Λ := by
  obtain ⟨Λ,hΛ,hb⟩ := reference_bound hR φ hφ
  refine ⟨Λ,hΛ,?_⟩
  intro E F _ _ _ _ _ J hJ Ω ho hc hn μ f hf L₀ L h₀ hL m o A cell ξ h hh hm hz hd
  let z := fun (t : Param N) (i : Fin q) => affineNode (o (cell t)) (A (cell t)) (node i)
  let w := fun (t : Param N) (i : Fin q) => φ i (ξ t)
  have exactW (t) (ht : t ∈ Ω) : ExactWeights p (z t) t (w t) := by
    have H := ((hr (ξ t) (hm t ht).1).weights).affine (o (cell t)) (A (cell t))
    simpa only [z,w,(hm t ht).2] using H
  have H := estimates Ω ho hc hn μ f hf L₀ L h₀ hL J hJ z w h Λ hh hΛ hz hd
    exactW (fun t ht => hb (ξ t) (hm t ht).1)
  refine ⟨H.1,H.2.1,H.2.2,?_⟩
  intro _ hcell href
  exact nodalError_memLp f hf.continuousOn J node φ hφ o A cell ξ hcell href
    (fun _ hx => (hm _ hx).1) μ _ H.1

end OMA.S_mo_507191

end

theorem OMA.solution : type_of% @OMA.S_mo_507191.main := @OMA.S_mo_507191.answer
