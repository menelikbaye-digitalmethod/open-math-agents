import OMAStatements.S_arxiv_2403_03782

namespace StiefelRadius

open Real Set

/-- Strict decrease of the root equation on the second quadrant. -/
theorem rootEquation_strictAntiOn :
    StrictAntiOn (fun x : ℝ => sin x + x * cos x) (Icc (π / 2) π) := by
  intro y hy x hx hyx
  obtain ⟨hy₁, hy₂⟩ := hy
  obtain ⟨hx₁, hx₂⟩ := hx
  have hypos : 0 < y := by linarith [pi_pos]
  have hs : sin x < sin y := by
    rw [← sin_pi_sub x, ← sin_pi_sub y]
    apply sin_lt_sin_of_lt_of_le_pi_div_two <;> linarith [pi_pos]
  have hc : cos x < cos y := cos_lt_cos_of_nonneg_of_le_pi hypos.le hx₂ hyx
  have hcx : cos x ≤ 0 := cos_nonpos_of_pi_div_two_le_of_le hx₁ (by linarith [pi_pos])
  have h₁ := mul_le_mul_of_nonpos_right hyx.le hcx
  have h₂ := mul_lt_mul_of_pos_left hc hypos
  dsimp
  linarith

/-- The first nonzero root of the canonical Stiefel conjugacy equation. -/
theorem exists_first_root :
    ∃ x : ℝ, π / 2 < x ∧ x < 2 * π / 3 ∧ sin x + x * cos x = 0 ∧
      (∀ y : ℝ, 0 < y → y < x → -1 < y * cos y / sin y) ∧
      sqrt 2 * x < π := by
  let f (z : ℝ) := sin z + z * cos z
  have h₁ : 0 < f (π / 2) := by simp [f]
  have h₂ : f (2 * π / 3) < 0 := by
    have hcos : cos (2 * π / 3) = -(1 / 2 : ℝ) := by
      rw [show 2 * π / 3 = π - π / 3 by ring, cos_pi_sub, cos_pi_div_three]
    dsimp [f]
    rw [hcos]
    linarith [sin_le_one (2 * π / 3), pi_gt_three]
  have hcont : Continuous f := continuous_sin.add (continuous_id.mul continuous_cos)
  obtain ⟨x, hx, hx0⟩ := intermediate_value_Icc'
    (show π / 2 ≤ 2 * π / 3 by linarith [pi_pos]) hcont.continuousOn ⟨h₂.le, h₁.le⟩
  obtain ⟨hxl, hxu⟩ := hx
  have hxlo : π / 2 < x := hxl.lt_of_ne (by
    intro h; rw [← h] at hx0; linarith)
  have hxhi : x < 2 * π / 3 := hxu.lt_of_ne (by
    intro h; rw [h] at hx0; linarith)
  have hxpi : x < π := by linarith [pi_pos]
  refine ⟨x, hxlo, hxhi, hx0, ?_, ?_⟩
  · intro y hy hyx
    have hsy := sin_pos_of_pos_of_lt_pi hy (hyx.trans hxpi)
    apply (lt_div_iff₀ hsy).2
    by_cases hyhalf : y ≤ π / 2
    · have hcy := cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith [pi_pos]) hyhalf
      linarith [mul_nonneg hy.le hcy]
    · have hlt := rootEquation_strictAntiOn
          (show y ∈ Icc (π / 2) π from ⟨le_of_not_ge hyhalf, (hyx.trans hxpi).le⟩)
          (show x ∈ Icc (π / 2) π from ⟨hxlo.le, hxpi.le⟩) hyx
      change f x < sin y + y * cos y at hlt
      linarith
  · have hs : sqrt 2 < 3 / 2 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),
        Real.sqrt_nonneg 2]
    have hxpos : 0 < x := by linarith [pi_pos]
    linarith [mul_lt_mul_of_pos_right hs hxpos]

/-- A simple certified numerical lower bound on the scalar root. -/
theorem two_lt_first_root {x : ℝ} (hlo : π / 2 ≤ x) (hhi : x ≤ π)
    (hroot : sin x + x * cos x = 0) : 2 < x := by
  let z : ℝ := 2 - π / 2
  have hz : 0 ≤ z := by dsimp [z]; linarith [pi_lt_four]
  have hz' : z ≤ 43 / 100 := by dsimp [z]; linarith [pi_gt_d2]
  have hsq := mul_self_le_mul_self hz hz'
  have hpos : 0 < sin (2 : ℝ) + 2 * cos 2 := by
    have h2 : z + π / 2 = 2 := by dsimp [z]; ring
    have hs := sin_add_pi_div_two z
    have hc := cos_add_pi_div_two z
    rw [h2] at hs hc
    rw [hs, hc]
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := z), Real.sin_le hz]
  by_contra! hx
  have h := rootEquation_strictAntiOn.antitoneOn
    (show x ∈ Icc (π / 2) π from ⟨hlo, hhi⟩)
    (show (2 : ℝ) ∈ Icc (π / 2) π from
      ⟨by linarith [pi_lt_four], by linarith [pi_gt_three]⟩) hx
  change sin 2 + 2 * cos 2 ≤ sin x + x * cos x at h
  linarith

end StiefelRadius

namespace StiefelVertical

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Squared norm of the antisymmetric tensor `y ⊗ x - x ⊗ y`. -/
theorem alternating_tensor_norm (x y : ι → ℝ) :
    ∑ i, ∑ j, (y i * x j - y j * x i) ^ 2 =
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) := by
  calc
    _ = ∑ i, ∑ j, (y i ^ 2 * x j ^ 2 + x i ^ 2 * y j ^ 2 -
        2 * (x i * y i) * (x j * y j)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    _ = _ := by
      simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, ← Finset.mul_sum]
      ring

private theorem skew_pairing (C : Matrix ι ι ℝ) (hC : C.transpose = -C) (x y : ι → ℝ) :
    ∑ i, ∑ j, C i j * (y i * x j - y j * x i) =
      2 * ∑ i, y i * (∑ j, C i j * x j) := by
  have hentry (i j : ι) : C j i = -C i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hC
  have hswap : (∑ i, ∑ j, C i j * (y j * x i)) = -(∑ i, ∑ j, C i j * (y i * x j)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hentry i j]
    ring
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hswap, sub_neg_eq_add, ← two_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- The operator norm squared of a real skew-symmetric matrix is at most half
its squared Frobenius norm. The formulation includes the zero vector. -/
theorem skew_mulVec_sq_le (C : Matrix ι ι ℝ) (hC : C.transpose = -C) (x : ι → ℝ) :
    (∑ i, (∑ j, C i j * x j) ^ 2) ≤ (∑ i, ∑ j, C i j ^ 2) / 2 * (∑ j, x j ^ 2) := by
  classical
  let y := fun i => ∑ j, C i j * x j
  have hc := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p => C p.1 p.2) (fun p => y p.1 * x p.2 - y p.2 * x p.1)
  simp only [Fintype.sum_prod_type] at hc
  rw [skew_pairing C hC x y, alternating_tensor_norm x y] at hc
  change (2 * ∑ i, y i * y i) ^ 2 ≤ _ at hc
  simp_rw [← sq] at hc
  have hCnorm : 0 ≤ ∑ i, ∑ j, C i j ^ 2 := by positivity
  have hdet : 2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2) - (∑ i, x i * y i) ^ 2) ≤
      2 * ((∑ i, x i ^ 2) * (∑ i, y i ^ 2)) := by nlinarith [sq_nonneg (∑ i, x i * y i)]
  have hle := hc.trans (mul_le_mul_of_nonneg_left hdet hCnorm)
  change (∑ i, y i ^ 2) ≤ _
  have hY : 0 ≤ ∑ i, y i ^ 2 := by positivity
  rcases hY.eq_or_lt with hzero | hpos
  · rw [← hzero]
    positivity
  · by_contra! hbad
    have hbad' := mul_lt_mul_of_pos_right hbad hpos
    nlinarith

/-- Columnwise application to an arbitrary possibly rectangular matrix `B`. -/
theorem skew_mul_frobenius_sq_le (C : Matrix ι ι ℝ) (hC : C.transpose = -C)
    (B : Matrix ι κ ℝ) :
    (∑ i, ∑ j, (C * B) i j ^ 2) ≤ (∑ i, ∑ j, C i j ^ 2) / 2 * (∑ i, ∑ j, B i j ^ 2) := by
  calc
    _ = ∑ j, ∑ i, (C * B) i j ^ 2 := Finset.sum_comm
    _ ≤ ∑ j, (∑ i, ∑ l, C i l ^ 2) / 2 * (∑ i, B i j ^ 2) := by
      exact Finset.sum_le_sum fun j _ => skew_mulVec_sq_le C hC (fun i => B i j)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm (f := fun j i => B i j ^ 2)]

end StiefelVertical

namespace OMA.R_arxiv_2403_03782_R1

open OMA.S_arxiv_2403_03782

/-- In the range before half a shortest loop, global collisions inside a ball
force a singularity in the ball (Klingenberg and the canonical loop bound). -/
def H1 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ r : ℝ, 0 < r → r < Real.pi →
    (∀ v ∈ tangentBall p k r, ¬ singular v) →
    Set.InjOn stiefelExp (tangentBall p k r)

/-- The vertical kernel criterion for the inverse group-exponential derivative.
The weights are the squared lengths of orthogonal spectral projections of a
unit vertical kernel vector; frequencies are divided by √2. -/
def H2 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ v : TangentCoords p k,
    isTangent v → speed v < Real.pi → singular v →
    0 < speed v ∧ ∃ (C : Matrix (Fin k) (Fin k) ℝ) (d : ℕ) (w a : Fin d → ℝ),
      C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, a i ∈ Set.Icc 0 1) ∧
      (2 * speed v ^ 2) * (∑ i, w i * a i ^ 2) = (∑ i, ∑ j, (C * v.2) i j ^ 2) ∧
      ∑ i, w i * (let z := speed v / Real.sqrt 2 * a i
                   if z = 0 then 1 else z * Real.cot z) = 0

/-- A four-dimensional block geodesic supplies a singular tangent at the root
in each admissible dimension. The source already supplies the matching upper bound. -/
def H3 : Prop :=
  ∀ p k : ℕ, 2 ≤ p → 2 ≤ k → ∀ x : ℝ, Real.pi / 2 < x → x < Real.pi →
    Real.sin x + x * Real.cos x = 0 →
    ∃ v : TangentCoords p k, isTangent v ∧ speed v = Real.sqrt 2 * x ∧ singular v

/-- Sharp scalar positivity for the vertical spectral measure. Its proof is
included as a separate checked step in this batch. -/
def H4 : Prop :=
  ∀ (d : ℕ) (w a : Fin d → ℝ) (y : ℝ), 0 < y → y < Real.pi →
    -1 < y * Real.cot y → (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
    (∀ i, a i ∈ Set.Icc 0 1) → ∑ i, w i * a i ^ 2 ≤ 1 / 2 →
    0 < ∑ i, w i * (let z := y * a i
                     if z = 0 then 1 else z * Real.cot z)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2403_03782.main := by
  intro hGlobal hSpectral hEndpoint hPositive
  obtain ⟨x, hxlo, hxhi, hxroot, hbefore, hxT⟩ := StiefelRadius.exists_first_root
  have hxπ : x < Real.pi := by linarith [Real.pi_pos]
  have hxpos : 0 < x := by linarith [Real.pi_pos]
  have hsq : (0 : ℝ) < Real.sqrt 2 := by positivity
  let T := Real.sqrt 2 * x
  have hT : 0 < T := mul_pos hsq hxpos
  refine ⟨x, hxlo, hxπ, hxroot, ?_⟩
  intro p k hp hk
  have hRegular : ∀ v ∈ tangentBall p k T, ¬ singular v := by
    intro v hv hSing
    obtain ⟨htan, ht⟩ := hv
    obtain ⟨hvp, C, d, w, a, hC, hCnorm, hw, hw1, ha, hmoment, hzero⟩ :=
      hSpectral p k hp hk v htan (ht.trans hxT) hSing
    have hB := StiefelVertical.skew_mul_frobenius_sq_le C hC v.2
    rw [hCnorm] at hB
    have hA : 0 ≤ ∑ i, ∑ j, (v.1 i j) ^ 2 := by positivity
    have hBn : 0 ≤ ∑ i, ∑ j, (v.2 i j) ^ 2 := by positivity
    have hspeed : speed v ^ 2 = (∑ i, ∑ j, (v.1 i j) ^ 2) / 2 + ∑ i, ∑ j, (v.2 i j) ^ 2 :=
      Real.sq_sqrt (by positivity)
    have ham : ∑ i, w i * a i ^ 2 ≤ 1 / 2 := by
      apply (le_of_mul_le_mul_left (a := 2 * speed v ^ 2) _ (by positivity))
      rw [hmoment]
      nlinarith
    let y := speed v / Real.sqrt 2
    have hy : 0 < y := div_pos hvp hsq
    have hyx : y < x := (div_lt_iff₀ hsq).2 (by simpa [T, mul_comm] using ht)
    have hcot : -1 < y * Real.cot y := by
      simpa [Real.cot_eq_cos_div_sin, mul_div_assoc] using hbefore y hy hyx
    have h := hPositive d w a y hy (hyx.trans hxπ) hcot hw hw1 ha ham
    exact (ne_of_gt h) hzero
  have hInj := hGlobal p k hp hk T hT hxT hRegular
  obtain ⟨v, hvt, hvT, hvSing⟩ := hEndpoint p k hp hk x hxlo hxπ hxroot
  let radii : Set ℝ := {r | 0 ≤ r ∧ Set.InjOn stiefelExp (tangentBall p k r) ∧
    ∀ u ∈ tangentBall p k r, ¬ singular u}
  have hmem : T ∈ radii := ⟨hT.le, hInj, hRegular⟩
  have hub (r : ℝ) (hr : r ∈ radii) : r ≤ T := by
    by_contra! h
    exact hr.2.2 v ⟨hvt, hvT.trans_lt h⟩ hvSing
  change sSup radii = T
  exact le_antisymm (csSup_le ⟨T, hmem⟩ hub)
    (le_csSup (show BddAbove radii from ⟨T, fun r hr => hub r hr⟩) hmem)

end OMA.R_arxiv_2403_03782_R1

namespace StiefelKernel

open Matrix OMA.S_arxiv_2403_03782 NormedSpace
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}
abbrev Ambient (p k : ℕ) := Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ

def lift (w : TangentCoords p k) : Ambient p k :=
  fromBlocks w.1 (-w.2.transpose) w.2 0

def vertical (C : Matrix (Fin k) (Fin k) ℝ) : Ambient p k :=
  fromBlocks 0 0 0 C

theorem lift_skew {v : TangentCoords p k} (hv : isTangent v) :
    (lift v).transpose = -lift v := by
  change v.1.transpose = -v.1 at hv
  simp [lift, fromBlocks_transpose, hv, fromBlocks_neg]

theorem lift_line (v w : TangentCoords p k) (s : ℝ) :
    lift (v + s • w) = lift v + s • lift w := by
  ext (i | i) (j | j) <;> simp [lift, add_comm]

theorem lift_injective : Function.Injective (@lift p k) := by
  intro v w h
  apply Prod.ext
  · exact congrArg Matrix.toBlocks₁₁ h
  · exact congrArg Matrix.toBlocks₂₁ h

theorem frame_column (Z : Ambient p k) (i : Fin p ⊕ Fin k) (j : Fin p) :
    (Z * standardFrame p k) i j = Z i (.inl j) := by
  classical
  simp [Matrix.mul_apply, standardFrame]

theorem skew_annihilates_frame_iff (Z : Ambient p k) (hZ : Z.transpose = -Z) :
    Z * standardFrame p k = 0 ↔
    ∃ C : Matrix (Fin k) (Fin k) ℝ, C.transpose = -C ∧ Z = vertical C := by
  constructor
  · intro he
    have hcol (i) (j) : Z i (.inl j) = 0 := by
      simpa [frame_column] using congrArg (fun M : Frame p k => M i j) he
    have hsym (i j) : Z j i = - Z i j := congrArg (fun M : Ambient p k => M i j) hZ
    refine ⟨Z.toBlocks₂₂, ?_, ?_⟩
    · ext i j
      exact hsym (.inr i) (.inr j)
    · ext (i|i) (j|j)
      · exact hcol (.inl i) j
      · simpa [vertical, hcol (.inr j) i] using hsym (.inr j) (.inl i)
      · exact hcol (.inr i) j
      · rfl
  · rintro ⟨C, _, rfl⟩
    ext (i|i) j <;> simp [frame_column, vertical]

private noncomputable def frameMap (p k : ℕ) : Ambient p k →L[ℝ] Frame p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => Z * standardFrame p k
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun t X => Matrix.smul_mul t X _ }

private noncomputable def transpMap (p k : ℕ) : Ambient p k →L[ℝ] Ambient p k :=
  LinearMap.toContinuousLinearMap
    { toFun := Matrix.transpose
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private theorem exp_orthogonal (X : Ambient p k) (hX : X.transpose = -X) :
    (exp X).transpose * exp X = 1 := by
  rw [← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left]
  simp

noncomputable def leftDexp (X H : Ambient p k) : Ambient p k :=
  (exp X).transpose * (fderiv ℝ exp X) H

private theorem exp_line_derivative (X H : Ambient p k) :
    HasDerivAt (fun t : ℝ => exp (X + t • H)) ((fderiv ℝ exp X) H) 0 := by
  have hline : HasDerivAt (fun t : ℝ => X + t • H) H 0 := by
    have general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (a b : E) :
        HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
      convert (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).smul_const b)
        using 1 <;> first | rfl | simp
    exact general X H
  exact (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 hline (by simp)

theorem leftDexp_skew (X H : Ambient p k) (hX : X.transpose = -X) (hH : H.transpose = -H) :
    (leftDexp X H).transpose = -leftDexp X H := by
  let G (t : ℝ) := exp (X + t • H)
  let D := (fderiv ℝ exp X) H
  have hd : HasDerivAt G D 0 := exp_line_derivative X H
  have tr := (transpMap p k).hasFDerivAt.comp_hasDerivAt 0 hd
  have htr : HasDerivAt (fun t => (G t).transpose) D.transpose 0 := tr
  have hp := htr.mul hd
  have heq : (fun t : ℝ => (G t).transpose * G t) = fun _ => 1 := by
    ext1 t
    exact exp_orthogonal _ (by simp [Matrix.transpose_add, hX, hH, smul_neg, add_comm])
  have hone : HasDerivAt (fun t : ℝ => (G t).transpose * G t) 0 0 :=
    heq ▸ hasDerivAt_const 0 _
  have hsum := hp.unique hone
  have hg0 : G 0 = exp X := by simp [G]
  change D.transpose * G 0 + (G 0).transpose * D = 0 at hsum
  rw [hg0] at hsum
  simpa [leftDexp, D] using eq_neg_of_add_eq_zero_left hsum

/-- Singularity of the exact source exponential produces a nonzero horizontal
direction whose left-translated group derivative is a vertical skew block.
Only injectivity at zero of the ambient derivative on skew directions is assumed. -/
theorem singular_vertical_certificate (v : TangentCoords p k) (hv : isTangent v)
    (hsing : singular v)
    (hinj : ∀ H : Ambient p k, H.transpose = -H →
      (fderiv ℝ exp (lift v)) H = 0 → H = 0) :
    ∃ (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ),
      isTangent w ∧ w ≠ 0 ∧ C.transpose = -C ∧ C ≠ 0 ∧
      leftDexp (lift v) (lift w) = vertical C := by
  obtain ⟨w, hw, hwn, hd⟩ := hsing
  let X := lift v
  let H := lift w
  let D := (fderiv ℝ exp X) H
  have hX : X.transpose = -X := lift_skew hv
  have hH : H.transpose = -H := lift_skew hw
  have he := (frameMap p k).hasFDerivAt.comp_hasDerivAt 0 (exp_line_derivative X H)
  change HasDerivAt (fun t : ℝ => exp (X + t • H) * standardFrame p k)
    (D * standardFrame p k) 0 at he
  have hproject : HasDerivAt (fun t : ℝ => stiefelExp (v + t • w))
      (D * standardFrame p k) 0 := by
    have hfun : (fun t : ℝ => stiefelExp (v + t • w)) =
        (fun t : ℝ => exp (X + t • H) * standardFrame p k) := by
      funext t
      change exp (lift (v + t • w)) * standardFrame p k = exp (X + t • H) * standardFrame p k
      rw [lift_line]
    rw [hfun]
    exact he
  have hD : D * standardFrame p k = 0 := hproject.unique hd
  have hframe : leftDexp X H * standardFrame p k = 0 := by
    change ((exp X).transpose * D) * standardFrame p k = 0
    rw [Matrix.mul_assoc, hD, Matrix.mul_zero]
  obtain ⟨C,hC,hV⟩ := (skew_annihilates_frame_iff _ (leftDexp_skew _ _ hX hH)).1 hframe
  refine ⟨w,C,hw,hwn,hC,?_,hV⟩
  intro heC
  have hleft : (exp X).transpose * D = 0 := by
    simpa [heC, vertical, leftDexp, D] using hV
  have horth : exp X * (exp X).transpose = 1 := by
    rw [← Matrix.exp_transpose, hX,
      ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right]
    simp
  have hz : D = 0 := by
    have z := congrArg (fun M : Ambient p k => exp X * M) hleft
    simpa only [← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.mul_zero] using z
  apply hwn
  apply lift_injective
  change H = lift (0 : TangentCoords p k)
  simpa [lift] using hinj H hH hz

private theorem matrix_zero_of_sum_squares_eq_zero {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : (∑ i, ∑ j, A i j ^ 2) = 0) : A = 0 := by
  have hrow (i : Fin m) := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (A a b)))).1 hA i (Finset.mem_univ i)
  ext i j
  have hval := (Finset.sum_eq_zero_iff_of_nonneg
    (fun a _ => sq_nonneg (A i a))).1 (hrow i) j (Finset.mem_univ j)
  simpa using hval

theorem speed_eq_zero_iff (v : TangentCoords p k) : speed v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h₁ : (0:ℝ) ≤ ∑ i, ∑ j, v.1 i j ^ 2 := by positivity
    have h₂ : (0:ℝ) ≤ ∑ i, ∑ j, v.2 i j ^ 2 := by positivity
    have he : 0 ≤ (∑ i, ∑ j, v.1 i j ^ 2) / 2 + ∑ i, ∑ j, v.2 i j ^ 2 := by linarith
    have hz := (Real.sqrt_eq_zero he).1 h
    exact Prod.ext (matrix_zero_of_sum_squares_eq_zero _ (by linarith))
      (matrix_zero_of_sum_squares_eq_zero _ (by linarith))
  · rintro rfl
    simp [speed]

/-- The exact Stiefel differential has no kernel at the origin. -/
theorem not_singular_zero (p k : ℕ) : ¬ singular (0 : TangentCoords p k) := by
  intro h
  have h0 : lift (0 : TangentCoords p k) = 0 := by simp [lift]
  have hf : fderiv ℝ exp (0 : Ambient p k) = 1 :=
    (hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := Ambient p k)).fderiv
  have hinj (H : Ambient p k) (_ : H.transpose = -H)
      (hh : (fderiv ℝ exp (lift (0 : TangentCoords p k))) H = 0) : H = 0 := by
    simpa [h0, hf] using hh
  obtain ⟨w, C, _, _, _, hc, hw⟩ := singular_vertical_certificate 0
    (by simp [isTangent]) h hinj
  have he : lift w = vertical C := by simpa [leftDexp, h0, hf] using hw
  exact hc (congrArg Matrix.toBlocks₂₂ he).symm

theorem singular_speed_pos (v : TangentCoords p k) (hs : singular v) : 0 < speed v := by
  apply lt_of_le_of_ne (Real.sqrt_nonneg _)
  intro h
  obtain rfl := (speed_eq_zero_iff v).1 h.symm
  exact not_singular_zero p k hs

theorem lift_smul (r : ℝ) (v : TangentCoords p k) : lift (r • v) = r • lift v := by
  simpa [lift] using lift_line (0 : TangentCoords p k) v r

/-- The normalized vertical block has canonical squared norm one. Scaling
preserves both the differential equation and tangency of the witness. -/
theorem singular_normalized_certificate (v : TangentCoords p k) (hv : isTangent v)
    (hsing : singular v)
    (hinj : ∀ H : Ambient p k, H.transpose = -H →
      (fderiv ℝ exp (lift v)) H = 0 → H = 0) :
    0 < speed v ∧
    ∃ (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ),
      isTangent w ∧ w ≠ 0 ∧ C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      leftDexp (lift v) (lift w) = vertical C := by
  obtain ⟨w,C,hw,hnw,hsk,hC,he⟩ := singular_vertical_certificate v hv hsing hinj
  let N := ∑ i, ∑ j, C i j ^ 2
  have hN : 0 < N := lt_of_le_of_ne (by dsimp [N]; positivity)
    (fun hz => hC (matrix_zero_of_sum_squares_eq_zero _ hz.symm))
  let r := Real.sqrt (2 / N)
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hrsq : r ^ 2 * N = 2 := by
    rw [show r ^ 2 = 2 / N from Real.sq_sqrt (by positivity)]
    exact div_mul_cancel₀ _ hN.ne'
  refine ⟨singular_speed_pos v hsing, r • w, r • C, ?_, ?_, ?_, ?_, ?_⟩
  · change (r • w.1).transpose = -(r • w.1)
    change w.1.transpose = -w.1 at hw
    simp [Matrix.transpose_smul,hw]
  · exact smul_ne_zero hr.ne' hnw
  · simp [Matrix.transpose_smul,hsk]
  · simpa only [Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum] using hrsq
  · rw [lift_smul]
    change (exp (lift v)).transpose * (fderiv ℝ exp (lift v)) (r • lift w) = _
    rw [map_smul, Matrix.mul_smul]
    change r • leftDexp (lift v) (lift w) = _
    rw [he]
    simp [vertical, Matrix.fromBlocks_smul]

/-- The horizontal-vertical pairing vanishes before any spectral theory. -/
theorem lift_vertical_pairing (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ) :
    (∑ i, ∑ j, lift w i j * vertical C i j) / 2 = 0 := by
  simp [Fintype.sum_sum_type, lift, vertical]

end StiefelKernel

/-! Frequencies of the induced action of a skew matrix on alternating tensors. -/

open scoped BigOperators Matrix

namespace StiefelSupport

variable {ι β κ : Type*}

/-- The alternating tensor as a skew matrix. Transpose is bilinear, not Hermitian. -/
def wedge (u v : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec u v - Matrix.vecMulVec v u

theorem wedge_transpose (u v : ι → ℂ) : (wedge u v).transpose = -wedge u v := by
  ext i j
  simp [wedge, Matrix.vecMulVec, mul_comm]

/-- `ad A` on the alternating square is the sum of the two actions on its factors. -/
theorem commutator_wedge [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.transpose = -A)
    (u v : ι → ℂ) : A * wedge u v - wedge u v * A = wedge (A *ᵥ u) v + wedge u (A *ᵥ v) := by
  have hrow (x : ι → ℂ) : x ᵥ* A = -(A *ᵥ x) := by
    rw [← Matrix.mulVec_transpose, hA, Matrix.neg_mulVec]
  simp only [wedge, mul_sub, sub_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    hrow, Matrix.vecMulVec_neg]
  abel

theorem commutator_wedge_eigenvectors [Fintype ι] (A : Matrix ι ι ℂ) (hA : A.transpose = -A)
    (u v : ι → ℂ) (a b : ℂ) (hu : A *ᵥ u = a • u) (hv : A *ᵥ v = b • v) :
    A * wedge u v - wedge u v * A = (a + b) • wedge u v := by
  rw [commutator_wedge A hA, hu, hv]
  simp only [wedge, Matrix.smul_vecMulVec, Matrix.vecMulVec_smul, smul_sub, add_smul]
  abel

/-- An eigenbasis of a real skew matrix has two directions per rotation plane,
with opposite signed frequencies, and any number of independent zero axes. -/
abbrev Direction (β κ : Type*) := (β × Bool) ⊕ κ

def signedFrequency (freq : β → ℝ) : Direction β κ → ℝ
  | .inl (j, true) => freq j
  | .inl (j, false) => -freq j
  | .inr _ => 0

private theorem pair_energy [Fintype β] (freq : β → ℝ) (h : ∑ i, freq i ^ 2 = 1)
    {i j : β} (hne : i ≠ j) : freq i ^ 2 + freq j ^ 2 ≤ 1 := by
  classical
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (s := {i,j}) (t := Finset.univ)
    (f := fun a => freq a ^ 2) (Finset.subset_univ _) (fun a _ _ => sq_nonneg (freq a))
  simpa [hne, h] using hle

private theorem single_energy [Fintype β] (freq : β → ℝ) (h : ∑ i, freq i ^ 2 = 1)
    (i : β) : freq i ^ 2 ≤ 1 := by
  simpa [h] using Finset.single_le_sum (s := Finset.univ) (f := fun a => freq a ^ 2)
    (fun a _ => sq_nonneg (freq a)) (Finset.mem_univ i)

/-- Distinct complex directions from one plane cancel; those from different
planes consume the sum of two different terms in the unit energy budget. -/
theorem distinct_frequency_sum_sq_le_two [Fintype β] (freq : β → ℝ)
    (h : ∑ i, freq i ^ 2 = 1) (i j : Direction β κ) (hne : i ≠ j) :
    (signedFrequency freq i + signedFrequency freq j) ^ 2 ≤ 2 := by
  rcases i with ⟨i, si⟩ | i <;> rcases j with ⟨j, sj⟩ | j
  · by_cases hij : i = j
    · subst j
      cases si <;> cases sj <;> simp_all [signedFrequency]
    · have hpair := pair_energy freq h hij
      cases si <;> cases sj <;> simp only [signedFrequency] <;>
        nlinarith [sq_nonneg (freq i + freq j), sq_nonneg (freq i - freq j)]
  · have hi := single_energy freq h i
    cases si <;> simp only [signedFrequency] <;> nlinarith
  · have hj := single_energy freq h j
    cases sj <;> simp only [signedFrequency] <;> nlinarith
  · norm_num [signedFrequency]

theorem distinct_frequency_sum_abs_le_sqrt_two [Fintype β] (freq : β → ℝ)
    (h : ∑ i, freq i ^ 2 = 1) (i j : Direction β κ) (hne : i ≠ j) :
    |signedFrequency freq i + signedFrequency freq j| ≤ Real.sqrt 2 := by
  exact (Real.le_sqrt (abs_nonneg _) (by norm_num)).2
    (by simpa [sq_abs] using distinct_frequency_sum_sq_le_two freq h i j hne)

/-- In arbitrary complex eigen-coordinates for `A`, every eigenvalue of its
commutator action on skew matrices is the sum of two *distinct* coordinate
eigenvalues. This direction also covers eigenvectors that are not simple wedges. -/
theorem commutator_eigenvalue_is_pair {ν : Type*} [Fintype ι] [Fintype ν]
    [DecidableEq ι] [DecidableEq ν] (A W : Matrix ι ι ℂ)
    (hA : A.transpose = -A) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (Q : Matrix ν ι ℂ) (P : Matrix ι ν ℂ) (hPQ : P * Q = 1)
    (e : ν → ℂ) (hQ : Q * A = Matrix.diagonal e * Q)
    (μ : ℂ) (heigen : A * W - W * A = μ • W) :
    ∃ i j : ν, i ≠ j ∧ μ = e i + e j := by
  let X := Q * W * Q.transpose
  have hQT : Q.transpose * P.transpose = 1 := by
    rw [← Matrix.transpose_mul, hPQ, Matrix.transpose_one]
  have hrecover : P * X * P.transpose = W := by
    calc
      _ = ((P * Q) * W) * (Q.transpose * P.transpose) := by simp [X, Matrix.mul_assoc]
      _ = W := by rw [hPQ, hQT, one_mul, mul_one]
  have hX0 : X ≠ 0 := by
    intro hzero
    exact hW0 (by simpa [hzero] using hrecover.symm)
  have hX : X.transpose = -X := by simp [X, Matrix.transpose_mul, hW, Matrix.mul_assoc]
  have hQt : Q.transpose * Matrix.diagonal e = -(A * Q.transpose) := by
    simpa only [Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.diagonal_transpose] using
      (congrArg Matrix.transpose hQ).symm
  have hleft : Matrix.diagonal e * X = Q * (A * W) * Q.transpose := by
    calc
      _ = ((Matrix.diagonal e * Q) * W) * Q.transpose := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [← hQ]; simp [Matrix.mul_assoc]
  have hright : X * Matrix.diagonal e = -(Q * (W * A) * Q.transpose) := by
    calc
      _ = Q * (W * (Q.transpose * Matrix.diagonal e)) := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [hQt]; simp [Matrix.mul_assoc]
  have hdiag : Matrix.diagonal e * X + X * Matrix.diagonal e = μ • X := by
    rw [hleft, hright, ← sub_eq_add_neg, ← Matrix.sub_mul, ← Matrix.mul_sub, heigen]
    simp only [X, Matrix.mul_smul, Matrix.smul_mul]
  obtain ⟨i, j, hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX0 (by ext i j; exact h i j)
  have hd : i ≠ j := by
    rintro rfl
    have hh := congrArg (fun M : Matrix ν ν ℂ => M i i) hX
    change X i i = -X i i at hh
    apply hij
    linear_combination (1 / 2 : ℂ) * hh
  refine ⟨i, j, hd, ?_⟩
  have hh := congrArg (fun M : Matrix ν ν ℂ => M i j) hdiag
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.smul_apply, smul_eq_mul] at hh
  have hprod : (μ - (e i + e j)) * X i j = 0 := by linear_combination -hh
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right hij)

/-- In signed rotation coordinates for a unit skew matrix, every frequency of
its commutator action on the whole space of skew matrices is bounded by `√2`. -/
theorem commutator_frequency_bound [Fintype ι] [Fintype β] [Fintype κ]
    [DecidableEq ι] [DecidableEq β] [DecidableEq κ]
    (A W : Matrix ι ι ℂ) (hA : A.transpose = -A) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (freq : β → ℝ) (hunit : ∑ j, freq j ^ 2 = 1)
    (Q : Matrix (Direction β κ) ι ℂ) (P : Matrix ι (Direction β κ) ℂ) (hPQ : P * Q = 1)
    (hQ : Q * A = (Matrix.diagonal fun d => (signedFrequency freq d : ℂ) * Complex.I) * Q)
    (μ : ℝ) (heigen : A * W - W * A = ((μ : ℂ) * Complex.I) • W) :
    |μ| ≤ Real.sqrt 2 := by
  obtain ⟨i, j, hij, heq⟩ := commutator_eigenvalue_is_pair A W hA hW hW0 Q P hPQ _ hQ _ heigen
  have hm : μ = signedFrequency freq i + signedFrequency freq j := by
    simpa using congrArg Complex.im heq
  rw [hm]
  exact distinct_frequency_sum_abs_le_sqrt_two freq hunit i j hij

/-- Equality of the positive and negative half-energies, together with total
energy two, bounds the sum of any distinct pair of real eigenvalues. -/
private theorem pair_bound_of_balanced_energy [Fintype ι] (e : ι → ℝ)
    (hbal : (∑ k, (max (e k) 0) ^ 2) = ∑ k, (max (-e k) 0) ^ 2)
    (htot : ∑ k, e k ^ 2 = 2) {i j : ι} (hne : i ≠ j) : |e i + e j| ≤ Real.sqrt 2 := by
  have hsplit : (∑ k, (max (e k) 0) ^ 2) + (∑ k, (max (-e k) 0) ^ 2) = 2 := by
    rw [← Finset.sum_add_distrib, ← htot]
    apply Finset.sum_congr rfl
    intro k _
    rcases le_total (e k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]
      ring
    · rw [max_eq_left h, max_eq_right (by linarith)]
      ring
  have hpart (f : ι → ℝ) (h : ∑ k, (max (f k) 0) ^ 2 = 1) : f i + f j ≤ Real.sqrt 2 := by
    have hp := pair_energy (fun k => max (f k) 0) h hne
    have hsum : f i + f j ≤ max (f i) 0 + max (f j) 0 := add_le_add (le_max_left ..) (le_max_left ..)
    refine hsum.trans ((Real.le_sqrt (by positivity) (by norm_num)).2 ?_)
    nlinarith [sq_nonneg (max (f i) 0 - max (f j) 0)]
  apply abs_le.mpr
  refine ⟨?_, hpart e (by linarith)⟩
  have h := hpart (fun k => -e k) (by simpa using (show (∑ k, (max (-e k) 0) ^ 2) = 1 by linarith))
  linarith

private theorem diagonal_roots [Fintype ι] [DecidableEq ι] (d : ι → ℂ) :
    (Matrix.diagonal d).charpoly.roots = Finset.univ.val.map d := by
  rw [Matrix.charpoly_diagonal, Polynomial.roots_prod]
  · simp
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

private theorem similar_charpoly [Fintype ι] [DecidableEq ι]
    (P D Q : Matrix ι ι ℂ) (hQP : Q * P = 1) : (P * D * Q).charpoly = D.charpoly := by
  rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQP, one_mul]

theorem diagonal_balanced [Fintype ι] [DecidableEq ι]
    (H P Q : Matrix ι ι ℂ) (hH : H.transpose = -H) (hQP : Q * P = 1) (e : ι → ℝ)
    (hD : H = P * Matrix.diagonal (fun k => (e k : ℂ)) * Q) :
    (∑ k, (max (e k) 0) ^ 2) = ∑ k, (max (-e k) 0) ^ 2 := by
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hneg : H.charpoly = (-H).charpoly := by rw [← hH, Matrix.charpoly_transpose]
  have hchar : D.charpoly = (-D).charpoly := by
    calc
      D.charpoly = H.charpoly := by rw [hD, similar_charpoly P D Q hQP]
      _ = (-H).charpoly := hneg
      _ = (P * (-D) * Q).charpoly := by rw [hD, Matrix.mul_neg, Matrix.neg_mul]
      _ = _ := similar_charpoly P (-D) Q hQP
  have hroots := congrArg Polynomial.roots hchar
  change (Matrix.diagonal fun k => (e k : ℂ)).charpoly.roots =
    (-(Matrix.diagonal fun k => (e k : ℂ))).charpoly.roots at hroots
  rw [Matrix.diagonal_neg, diagonal_roots, diagonal_roots] at hroots
  have h := congrArg (fun m : Multiset ℂ => (m.map (fun z => max z.re 0 ^ 2)).sum) hroots
  simpa only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Complex.neg_re,
    Finset.sum] using h

theorem diagonal_energy [Fintype ι] [DecidableEq ι]
    (H P Q : Matrix ι ι ℂ) (hQP : Q * P = 1) (e : ι → ℝ)
    (hD : H = P * Matrix.diagonal (fun k => (e k : ℂ)) * Q) (ht : (H * H).trace = 2) :
    ∑ k, e k ^ 2 = 2 := by
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hsq : H * H = P * (D * D) * Q := by
    rw [hD]
    change (P * D * Q) * (P * D * Q) = _
    calc
      _ = P * D * (Q * P) * D * Q := by simp [Matrix.mul_assoc]
      _ = _ := by rw [hQP, mul_one]; simp [Matrix.mul_assoc]
  have htrace : (D * D).trace = 2 := by
    rw [hsq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQP, one_mul] at ht
    exact ht
  have h : (∑ k, (e k : ℂ) ^ 2) = 2 := by
    simpa [D, Matrix.diagonal_mul_diagonal, sq] using htrace
  exact_mod_cast h

/-- Applying the Hermitian spectral theorem removes the need to supply a
rotation decomposition. For a Hermitian *and* transpose-skew matrix, the
eigenvalue multiset is invariant under negation, even with repeated roots. -/
theorem hermitian_skew_commutator_support [Fintype ι] [DecidableEq ι]
    (H W : Matrix ι ι ℂ) (hherm : H.IsHermitian) (hsk : H.transpose = -H)
    (ht : (H * H).trace = 2) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℂ) (heigen : H * W - W * H = μ • W) :
    μ.im = 0 ∧ |μ.re| ≤ Real.sqrt 2 := by
  let P : Matrix ι ι ℂ := hherm.eigenvectorUnitary
  let Q : Matrix ι ι ℂ := (star hherm.eigenvectorUnitary : unitary (Matrix ι ι ℂ))
  let e := hherm.eigenvalues
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hPQ : P * Q = 1 := Unitary.coe_mul_star_self _
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self _
  have hD : H = P * D * Q := hherm.spectral_theorem
  have hQ : Q * H = D * Q := by rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  obtain ⟨i, j, hij, hμ⟩ := commutator_eigenvalue_is_pair H W hsk hW hW0 Q P hPQ
    (fun k => (e k : ℂ)) hQ μ heigen
  rw [hμ]
  refine ⟨by simp, ?_⟩
  simp only [Complex.add_re, Complex.ofReal_re]
  exact pair_bound_of_balanced_energy e (diagonal_balanced H P Q hsk hQP e hD)
    (diagonal_energy H P Q hQP e hD ht) hij

/-- Complexification is entrywise. -/
def complexify (A : Matrix ι ι ℝ) : Matrix ι ι ℂ := A.map Complex.ofReal

theorem real_unit_twist [Fintype ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1) :
    let H := Complex.I • complexify A
    H.IsHermitian ∧ H.transpose = -H ∧ (H * H).trace = 2 := by
  let H := Complex.I • complexify A
  have hentry (i j : ι) : A j i = -A i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hA
  have hHerm : H.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simp [H, complexify, hentry i j, mul_comm]
  have hsk : H.transpose = -H := by
    ext i j
    simp [H, complexify, hentry i j]
  have htrace : (H * H).trace = 2 := by
    have hreal : (∑ i, ∑ j, A i j ^ 2) = 2 := by linarith
    calc
      _ = ∑ i, ∑ j, (A i j : ℂ) ^ 2 := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        simp only [H, complexify, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, hentry i j,
          Complex.ofReal_neg]
        linear_combination -(A i j : ℂ)^2 * Complex.I_sq
      _ = _ := by exact_mod_cast hreal
  exact ⟨hHerm, hsk, htrace⟩

/-- A unitary diagonalizer and the required two-direction energy bound in one basis. -/
theorem unit_skew_diagonalization [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1) :
    ∃ (P : unitary (Matrix ι ι ℂ)) (e : ι → ℝ),
      (star (P : Matrix ι ι ℂ)) * complexify A =
        (Matrix.diagonal fun i => (e i : ℂ) * Complex.I) * (star (P : Matrix ι ι ℂ)) ∧
      ∀ i j, i ≠ j → |e i + e j| ≤ Real.sqrt 2 := by
  let H := Complex.I • complexify A
  obtain ⟨hHerm, hsk, ht⟩ := real_unit_twist A hA hnorm
  let U := hHerm.eigenvectorUnitary
  let P : Matrix ι ι ℂ := U
  let Q := star P
  let d := hHerm.eigenvalues
  let D := Matrix.diagonal fun i => (d i : ℂ)
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self U
  have hD : H = P * D * Q := hHerm.spectral_theorem
  have hQ : Q * H = D * Q := by rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  refine ⟨U, fun i => -d i, ?_, ?_⟩
  · have hAc : complexify A = (-Complex.I) • H := by simp [H, smul_smul]
    have hdiag : (-Complex.I) • D = Matrix.diagonal (fun i => ((-d i : ℝ) : ℂ) * Complex.I) := by
      rw [show D = Matrix.diagonal (fun i => (d i : ℂ)) from rfl, ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [mul_comm]
    change Q * complexify A = _ * Q
    rw [hAc, Matrix.mul_smul, hQ, ← Matrix.smul_mul, hdiag]
  · intro i j hij
    have h := pair_bound_of_balanced_energy d (diagonal_balanced H P Q hsk hQP d hD)
      (diagonal_energy H P Q hQP d hD ht) hij
    simpa only [← neg_add, abs_neg] using h

/-- The frequency bound from a real unit skew matrix alone. No diagonalizing
basis, sign pairing, or prior bound on adjoint frequencies is an assumption. -/
theorem real_skew_commutator_eigenvalue_support [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1)
    (W : Matrix ι ι ℂ) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℂ) (heigen : complexify A * W - W * complexify A = μ • W) :
    μ.re = 0 ∧ |μ.im| ≤ Real.sqrt 2 := by
  let H := Complex.I • complexify A
  obtain ⟨hHerm, hsk, htrace⟩ := real_unit_twist A hA hnorm
  have hcomm : H * W - W * H = (Complex.I * μ) • W := by
    dsimp only [H]
    rw [Matrix.smul_mul, Matrix.mul_smul, ← smul_sub, heigen, smul_smul]
  simpa using hermitian_skew_commutator_support H W hHerm hsk htrace hW hW0 (Complex.I * μ) hcomm

/-- The same estimate for a frequency parameter already written on the imaginary axis. -/
theorem real_skew_commutator_frequency_bound [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1)
    (W : Matrix ι ι ℂ) (hW : W.transpose = -W) (hW0 : W ≠ 0)
    (μ : ℝ) (heigen : complexify A * W - W * complexify A = ((μ : ℂ) * Complex.I) • W) :
    |μ| ≤ Real.sqrt 2 := by
  simpa using (real_skew_commutator_eigenvalue_support A hA hnorm W hW hW0 _ heigen).2

end StiefelSupport

namespace StiefelAssembly
open Matrix NormedSpace StiefelKernel StiefelSupport OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem lift_energy (v : TangentCoords p k) :
    (∑ i, ∑ j, lift v i j ^ 2) = 2 * speed v ^ 2 := by
  have hn : 0 ≤ (∑ i, ∑ j, v.1 i j ^ 2) / 2 + ∑ i, ∑ j, v.2 i j ^ 2 := by positivity
  rw [speed, Real.sq_sqrt hn]
  simp [Fintype.sum_sum_type, lift, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun (i : Fin p) (j : Fin k) => v.2 j i ^ 2)]
  ring

theorem scaled_diagonalization (v : TangentCoords p k) (hv : isTangent v)
    (ht : 0 < speed v) :
    ∃ (P : Matrix.unitaryGroup (Fin p ⊕ Fin k) ℂ) (a : (Fin p ⊕ Fin k) → ℝ),
      (star (P : Matrix _ _ ℂ)) * complexify (lift v) =
      (diagonal fun i => ((speed v * a i : ℝ) : ℂ) * Complex.I) *
        (star (P : Matrix _ _ ℂ)) ∧
      ∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2 := by
  let X := lift v
  let t := speed v
  let U := t⁻¹ • X
  have hX : X.transpose = -X := lift_skew hv
  have hU : U.transpose = -U := by simp [U, Matrix.transpose_smul, hX]
  have hu : (∑ i, ∑ j, U i j ^ 2) / 2 = 1 := by
    simp only [U, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, X, lift_energy]
    dsimp only [t]
    field_simp [ht.ne']
  obtain ⟨P,a,hd,ha⟩ := unit_skew_diagonalization U hU hu
  refine ⟨P,a,?_,ha⟩
  have hXU : X = t • U := by simp [U, smul_smul, ht.ne', t]
  have hCX : complexify X = (t : ℂ) • complexify U := by
    conv_lhs => rw [hXU]
    ext i j
    simp [complexify]
  have hds : (t : ℂ) • (diagonal fun i => (a i : ℂ) * Complex.I) =
      diagonal fun i => ((t * a i : ℝ) : ℂ) * Complex.I := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [mul_assoc]
  change star (P : Matrix _ _ ℂ) * complexify X = _
  rw [hCX, Matrix.mul_smul, hd, ← Matrix.smul_mul, hds]

end StiefelAssembly

namespace StiefelWitness
open NormedSpace

section Algebra
variable {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedAlgebra ℚ B] [CompleteSpace B]

omit [NormedAlgebra ℚ B] in
private theorem exp_zero_deriv (S : B) :
    HasDerivAt (fun s : ℝ => exp (s • S)) S 0 := by
  simpa using hasDerivAt_exp_smul_const S (0 : ℝ)

omit [NormedAlgebra ℝ B] in
private theorem exp_conjugation (S X : B) :
    exp (exp S * X * exp (-S)) = exp S * exp X * exp (-S) := by
  let u : Bˣ := ⟨exp S, exp (-S),
    by rw [← exp_add_of_commute (Commute.refl S).neg_right]; simp,
    by rw [← exp_add_of_commute (Commute.refl S).neg_left]; simp⟩
  exact exp_units_conj u X

theorem hasDerivAt_exp_conjugate_direction (S X U : B) (h : Commute X U) :
    HasDerivAt (fun t : ℝ => exp (X + t • (U + (S*X-X*S))))
      (S * exp X + exp X * U - exp X * S) 0 := by
  let c (t : ℝ) := exp (t • S) * (X + t • U) * exp (t • (-S))
  have hc : HasDerivAt c (U + (S*X-X*S)) 0 := by
    have d := ((exp_zero_deriv S).mul ((hasDerivAt_const 0 X).add
      ((hasDerivAt_id (0:ℝ)).smul_const U))).mul (exp_zero_deriv (-S))
    convert d using 1
    · rfl
    · simp [Pi.mul_apply, Pi.add_apply, sub_eq_add_neg, add_comm, add_assoc]
  have hc0 : c 0 = X := by simp [c]
  have he := (exp_analytic (𝕂:=ℝ) X).differentiableAt.hasFDerivAt
  have hdc := he.comp_hasDerivAt_of_eq 0 hc hc0.symm
  have hd : HasDerivAt (exp ∘ c) (S * exp X + exp X * U - exp X * S) 0 := by
    have d := (((exp_zero_deriv S).mul (hasDerivAt_const (0:ℝ) (exp X))).mul
      (exp_zero_deriv U)).mul (exp_zero_deriv (-S))
    convert d using 1
    · ext t
      change exp (exp (t • S) * (X + t • U) * exp (t • -S)) =
        exp (t • S) * exp X * exp (t • U) * exp (t • -S)
      rw [smul_neg, exp_conjugation, exp_add_of_commute (h.smul_right t)]
      simp only [mul_assoc]
    · simp [Pi.mul_apply, sub_eq_add_neg]
  have heq := hdc.unique hd
  have line : HasDerivAt (fun t : ℝ => X + t • (U + (S*X-X*S))) (U + (S*X-X*S)) 0 := by
    convert (hasDerivAt_const (0:ℝ) X).add
      ((hasDerivAt_id (0:ℝ)).smul_const (U + (S*X-X*S))) using 1 <;> first | rfl | simp
  rw [← heq]
  exact he.comp_hasDerivAt_of_eq 0 line (by simp)

end Algebra
end StiefelWitness

namespace StiefelDifferential
open NormedSpace

variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B]
    [NormedAlgebra ℚ B] [CompleteSpace B]

/-- The divided difference of the exponential on a commutator eigendirection. -/
theorem derivative_exp_eigen (A V : B) (z : ℂ) (hz : z ≠ 0)
    (hv : A*V - V*A = z • V) :
    HasDerivAt (fun t : ℝ => exp (A + t • V))
      (exp A * (((1 - Complex.exp (-z)) / z) • V)) 0 := by
  let S : B := -(z⁻¹ • V)
  have he : S*A - A*S = V := by
    dsimp [S]
    rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm]
    calc
      _ = z⁻¹ • (A*V - V*A) := by rw [smul_sub]; abel
      _ = V := by rw [hv, smul_smul, inv_mul_cancel₀ hz, one_smul]
  have h := StiefelWitness.hasDerivAt_exp_conjugate_direction S A 0 (Commute.zero_right _)
  rw [he, zero_add, mul_zero, add_zero] at h
  have hs : SemiconjBy V A (A + algebraMap ℂ B (-z)) := by
    change V * A = (A + algebraMap ℂ B (-z)) * V
    rw [add_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, neg_smul]
    abel_nf at hv ⊢
    rw [← hv]
    abel
  have hd := hs.exp_right.eq
  rw [exp_add_of_commute (Algebra.commutes (-z) A).symm,
      ← algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ,
      Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mul_assoc] at hd
  convert h using 1
  dsimp [S]
  rw [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, hd, smul_smul, mul_smul_comm]
  rw [div_eq_mul_inv, sub_mul, one_mul, sub_smul]
  rw [mul_comm (Complex.exp (-z)) z⁻¹]
  abel

/-- The removable value of the divided difference at zero. -/
theorem derivative_exp_commute (A V : B) (hAV : Commute A V) :
    HasDerivAt (fun t : ℝ => exp (A + t • V)) (exp A * V) 0 := by
  simpa using StiefelWitness.hasDerivAt_exp_conjugate_direction 0 A V hAV


/-- The quotient multiplier has no poles before the ambient first conjugate time. -/
theorem exp_two_I_ne_one {x : ℝ} (hx : x ≠ 0) (hπ : |x| < Real.pi) :
    Complex.exp (2 * Complex.I * (x : ℂ)) ≠ 1 := by
  intro h
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h
  have he := congrArg Complex.im hn
  simp [Complex.mul_im, Complex.mul_re] at he
  have hxp := abs_lt.mp hπ
  have hn0 : n ≠ 0 := by
    intro hn0
    subst n
    simp at he
    exact hx (by linarith)
  rcases lt_or_gt_of_ne hn0 with hneg | hpos
  · have hneg' : (n : ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    nlinarith [mul_le_mul_of_nonneg_right hneg' Real.pi_pos.le]
  · have hpos' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    nlinarith [mul_le_mul_of_nonneg_right hpos' Real.pi_pos.le]

/-- Exact even and odd parts of the inverse differential on a real frequency 2x. -/
theorem inverse_multiplier {x : ℝ} (hx : x ≠ 0) (hπ : |x| < Real.pi) :
    (2 * Complex.I * (x : ℂ)) / (1 - Complex.exp (-(2 * Complex.I * x))) =
      ((x * Real.cot x : ℝ) : ℂ) + Complex.I * x := by
  have he := exp_two_I_ne_one (x := -x) (neg_ne_zero.mpr hx) (by simpa using hπ)
  have hd : (1 : ℂ) - Complex.exp (2 * Complex.I * ↑(-x : ℝ)) ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm he)
  have hc := Complex.cot_eq_exp_ratio (-(x : ℂ))
  have hneg (z : ℂ) : (-z).cot = -z.cot := by simp [Complex.cot_eq_cos_div_sin, div_neg]
  rw [hneg, ← Complex.ofReal_cot] at hc
  simp only [Complex.ofReal_neg] at hd
  rw [Complex.ofReal_mul]
  rw [show -(2 * Complex.I * (x : ℂ)) = 2 * Complex.I * -(x : ℂ) by ring]
  have hcot : ((Real.cot x : ℝ) : ℂ) =
      -((Complex.exp (2 * Complex.I * -(x : ℂ)) + 1) /
        (Complex.I * (1 - Complex.exp (2 * Complex.I * -(x : ℂ))))) := by
    linear_combination -hc
  rw [hcot]
  generalize heq : Complex.exp (2 * Complex.I * -(x : ℂ)) = E at hd ⊢
  field_simp [hd, Complex.I_ne_zero]
  ring_nf
  simp [Complex.I_sq]
  ring

end StiefelDifferential

namespace StiefelCoordinates
open NormedSpace Matrix
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
abbrev Mat (ι : Type*) := Matrix ι ι ℂ

noncomputable def g (z : ℂ) : ℂ :=
  if z = 0 then 1 else (1 - Complex.exp (-z)) / z

noncomputable def leftDiff (A X : Mat ι) :=
  exp (-A) * (fderiv ℝ (exp : Mat ι → Mat ι) A) X

theorem leftDiff_eigen (A V : Mat ι) (z : ℂ) (hv : A*V - V*A = z • V) :
    leftDiff A V = g z • V := by
  have hl : HasDerivAt (fun t : ℝ => A + t • V) V 0 := by
    convert (hasDerivAt_const (0:ℝ) A).add ((hasDerivAt_id (0:ℝ)).smul_const V) using 1 <;> first | rfl | simp
  have he := (exp_analytic (𝕂:=ℝ) A).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  have hd : HasDerivAt (fun t : ℝ => exp (A + t • V)) (exp A * (g z • V)) 0 := by
    by_cases hz : z = 0
    · subst z
      have hc : Commute A V := sub_eq_zero.mp (by simpa using hv)
      simp [g]
      convert! StiefelDifferential.derivative_exp_commute A V hc using 1
    · simp only [g, if_neg hz]
      convert! StiefelDifferential.derivative_exp_eigen A V z hz hv using 1
  have hval := he.unique hd
  unfold leftDiff
  calc
    _ = exp (-A) * (exp A * (g z • V)) := by
      apply congrArg (fun m : Mat ι => exp (-A) * m)
      convert! hval using 1
    _ = _ := by rw [← mul_assoc, ← Matrix.exp_add_of_commute _ _ (Commute.refl A).neg_left,
      neg_add_cancel, exp_zero, one_mul]

theorem g_ne_zero {x : ℝ} (hπ : |x| < Real.pi) :
    g (2 * Complex.I * (x : ℂ)) ≠ 0 := by
  by_cases hx : x = 0
  · simp [hx, g]
  have hz : (2 * Complex.I * (x : ℂ)) ≠ 0 := by simpa using hx
  rw [g, if_neg hz]
  apply div_ne_zero _ hz
  apply sub_ne_zero.mpr
  have hneg := StiefelDifferential.exp_two_I_ne_one (x := -x) (neg_ne_zero.mpr hx) (by simpa using hπ)
  simpa using hneg.symm

theorem inv_g_real_frequency {x : ℝ} (hπ : |x| < Real.pi) :
    (g (2 * Complex.I * (x : ℂ)))⁻¹ =
      ((if |x| = 0 then 1 else |x| * Real.cot |x| : ℝ) : ℂ) + Complex.I * x := by
  by_cases hx : x = 0
  · simp [hx,g]
  have hz : (2 * Complex.I * (x : ℂ)) ≠ 0 := by simpa using hx
  rw [g, if_neg hz, inv_div, if_neg (abs_ne_zero.mpr hx), StiefelDifferential.inverse_multiplier hx hπ]
  by_cases h : 0 ≤ x
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    simp [Real.cot_eq_cos_div_sin, div_neg]

private theorem diag_single (e : ι → ℂ) (i j : ι) (v : ℂ) :
    diagonal e * single i j v + single i j v * diagonal e = (e i + e j) • single i j v := by
  ext a b
  simp only [Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, single_apply]
  split_ifs with h
  · obtain ⟨rfl,rfl⟩ := h
    ring
  · ring

theorem transformed_leftDiff (A M P Q : Mat ι) (e : ι → ℂ)
    (hPQ : P*Q=1) (hQP : Q*P=1) (hA : A.transpose = -A)
    (he : Q*A = diagonal e*Q) (i j : ι) :
    (Q * leftDiff A M * Q.transpose) i j =
      g (e i + e j) * (Q * M * Q.transpose) i j := by
  let Y := Q*M*Q.transpose
  let B (i j : ι) := single i j (Y i j)
  let lift (W : Mat ι) := P*W*P.transpose
  have hQPt : P.transpose*Q.transpose=1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hQP
  have hPQt : Q.transpose*P.transpose=1 := by simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hPQ
  have hAP : A*P=P*diagonal e := by
    calc
      _ = (P*Q)*A*P := by rw [hPQ,one_mul]
      _ = P*(Q*A)*P := by simp only [mul_assoc]
      _ = _ := by rw [he]; simp [mul_assoc,hQP]
  have hPtA : P.transpose*A = -(diagonal e * P.transpose) := by
    have h := congrArg Matrix.transpose hAP
    simpa [Matrix.transpose_mul, hA] using congrArg Neg.neg h
  have hEig (a b : ι) : A*lift (B a b) - lift (B a b)*A =
      (e a+e b) • lift (B a b) := by
    change A*(P*B a b*P.transpose) - (P*B a b*P.transpose)*A = _
    calc
      _ = ((A*P)*B a b)*P.transpose - P*(B a b)*(P.transpose*A) := by simp only [mul_assoc]
      _ = P*(diagonal e*B a b + B a b*diagonal e)*P.transpose := by
        rw [hAP,hPtA]; simp [Matrix.mul_add, Matrix.add_mul, mul_assoc]
      _ = _ := by rw [diag_single]; simp only [lift,B, Matrix.mul_smul, Matrix.smul_mul]
  have hdecomp : M = ∑ a, ∑ b, lift (B a b) := by
    calc
      M = lift Y := by simp [lift,Y,mul_assoc,← Matrix.mul_assoc P Q,hPQ,hPQt]
      _ = _ := by rw [Matrix.matrix_eq_sum_single Y]; simp only [lift, Matrix.mul_sum, Matrix.sum_mul]; rfl
  have hlinear : leftDiff A M = ∑ a, ∑ b, g (e a+e b) • lift (B a b) := by
    rw [hdecomp]
    simp only [leftDiff, map_sum, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => leftDiff_eigen A _ _ (hEig a b)
  have hundo (W : Mat ι) : Q*lift W*Q.transpose = W := by
    simp [lift, mul_assoc, ← Matrix.mul_assoc Q P, hQP, hQPt]
  rw [hlinear]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul,hundo,
    Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp [B, Matrix.single_apply, Y, ite_and]

end StiefelCoordinates

namespace StiefelRealComplex
open Matrix StiefelSupport NormedSpace
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The entrywise extension from real to complex matrices, as a continuous real-linear map. -/
noncomputable def ofRealCLM : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ :=
  (Complex.ofRealAm.toLinearMap.mapMatrix).toContinuousLinearMap

omit [DecidableEq ι] in
theorem ofRealCLM_apply (A : Matrix ι ι ℝ) : ofRealCLM A = complexify A := rfl

theorem complexify_exp (A : Matrix ι ι ℝ) : complexify (exp A) = exp (complexify A) := by
  let f : Matrix ι ι ℝ →+* Matrix ι ι ℂ := Complex.ofRealHom.mapMatrix
  have hf : Continuous f := ofRealCLM.continuous
  exact NormedSpace.map_exp f hf A

theorem complexify_fderiv_exp (X H : Matrix ι ι ℝ) :
    complexify ((fderiv ℝ exp X) H) = (fderiv ℝ exp (complexify X)) (complexify H) := by
  let L : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ := ofRealCLM
  have h₁ := L.hasFDerivAt.comp X (exp_analytic (𝕂 := ℝ) X).differentiableAt.hasFDerivAt
  have h₂ := (exp_analytic (𝕂 := ℝ) (L X)).differentiableAt.hasFDerivAt.comp X L.hasFDerivAt
  have heq : (L ∘ exp) = (exp ∘ L) := funext complexify_exp
  have h₃ := h₁.congr_of_eventuallyEq (Filter.EventuallyEq.of_eq heq.symm)
  exact congrArg (fun M : Matrix ι ι ℝ →L[ℝ] Matrix ι ι ℂ => M H) (h₃.unique h₂)

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_injective : Function.Injective (@complexify ι) := by
  intro A B h
  ext i j
  exact Complex.ofReal_injective (congrArg (fun M : Matrix ι ι ℂ => M i j) h)

theorem real_fderiv_injective_of_complex (X : Matrix ι ι ℝ)
    (hinj : ∀ H : Matrix ι ι ℂ, H.transpose = -H →
      (fderiv ℝ exp (complexify X)) H = 0 → H = 0)
    (H : Matrix ι ι ℝ) (hH : H.transpose = -H) (h : (fderiv ℝ exp X) H = 0) : H = 0 := by
  apply complexify_injective
  have hsk : (complexify H).transpose = -complexify H := by
    ext i j
    have hij := congrArg (fun M : Matrix ι ι ℝ => M i j) hH
    change H j i = -H i j at hij
    simp [complexify, hij]
  have hz : (fderiv ℝ exp (complexify X)) (complexify H) = 0 := by
    rw [← complexify_fderiv_exp, h]
    ext i j
    simp [complexify]
  simpa [complexify] using hinj (complexify H) hsk hz

theorem complexify_leftDexp {p k : ℕ} (X H : StiefelKernel.Ambient p k)
    (hX : X.transpose = -X) :
    complexify (StiefelKernel.leftDexp X H) =
      exp (-complexify X) * (fderiv ℝ exp (complexify X)) (complexify H) := by
  have hmul (A B : StiefelKernel.Ambient p k) :
      complexify (A * B) = complexify A * complexify B :=
    map_mul (Complex.ofRealHom.mapMatrix (m := Fin p ⊕ Fin k)) A B
  have hneg : complexify (-X) = -complexify X := by ext i j; simp [complexify]
  rw [StiefelKernel.leftDexp, hmul, ← Matrix.exp_transpose, hX, complexify_exp, hneg,
    complexify_fderiv_exp]

end StiefelRealComplex

/-! Parseval weights and their first multiplier and second frequency moments. -/

open scoped BigOperators InnerProductSpace Matrix ComplexConjugate

namespace StiefelMeasure

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Normalized squared coordinates in any finite index set. -/
noncomputable def weight (v : ι → ℂ) (energy : ℝ) (i : ι) : ℝ := ‖v i‖ ^ 2 / energy

private theorem real_pairing (v a : ℂ) : (conj v * (a * v)).re = ‖v‖ ^ 2 * a.re := by
  rw [show conj v * (a * v) = (Complex.normSq v : ℂ) * a by
    rw [Complex.normSq_eq_conj_mul_self]; ring]
  rw [Complex.re_ofReal_mul, Complex.normSq_eq_norm_sq]

/-- The finite coordinate identities before invoking any specific orthonormal basis. -/
theorem coordinate_measure (v w jv : ι → ℂ) (freq : ι → ℝ) (m : ι → ℂ)
    (energy jenergy : ℝ) (henergy : 0 < energy)
    (hnorm : ∑ i, ‖v i‖ ^ 2 = energy) (hjnorm : ∑ i, ‖jv i‖ ^ 2 = jenergy)
    (horth : (∑ i, conj (v i) * w i).re = 0)
    (hJ : ∀ i, jv i = ((freq i : ℂ) * Complex.I) * v i)
    (hW : ∀ i, w i = m i * v i) :
    (∀ i, 0 ≤ weight v energy i) ∧ (∑ i, weight v energy i) = 1 ∧
      (∑ i, weight v energy i * (m i).re) = 0 ∧
      (∑ i, weight v energy i * freq i ^ 2) = jenergy / energy := by
  have hreal : ∑ i, ‖v i‖ ^ 2 * (m i).re = 0 := by
    simpa only [Complex.re_sum, hW, real_pairing] using horth
  have hmoment : ∑ i, ‖v i‖ ^ 2 * freq i ^ 2 = jenergy := by
    rw [← hjnorm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hJ i]
    simp [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
  have normalized (f : ι → ℝ) : (∑ i, weight v energy i * f i) =
      (∑ i, ‖v i‖ ^ 2 * f i) / energy := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun i _ => by unfold weight; ring
  refine ⟨fun i => div_nonneg (sq_nonneg _) henergy.le, ?_, ?_, ?_⟩
  · simp only [weight, ← Finset.sum_div, hnorm, div_self henergy.ne']
  · rw [normalized, hreal, zero_div]
  · rw [normalized, hmoment]

/-- The coordinate of an operator diagonal on `b`, obtained by expanding the vector in `b`. -/
theorem basis_diagonal_coordinate (b : OrthonormalBasis ι ℂ E) (J : E →ₗ[ℂ] E)
    (e : ι → ℂ) (he : ∀ i, J (b i) = e i • b i) (v : E) (j : ι) :
    b.repr (J v) j = e j * b.repr v j := by
  rw [b.repr_apply_apply]
  have hj : J v = ∑ i, (e i * b.repr v i) • b i := by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, he, smul_smul, mul_comm]
  rw [hj, b.orthonormal.inner_right_fintype]

/-- Spectral weights of a nonzero vector. Only the real part of the orthogonality
condition is needed. The imaginary part of the multiplier may be arbitrary. -/
theorem orthonormal_spectral_measure (b : OrthonormalBasis ι ℂ E) (J : E →ₗ[ℂ] E)
    (V W : E) (freq : ι → ℝ) (m : ι → ℂ) (hV : V ≠ 0)
    (horth : (⟪V, W⟫_ℂ).re = 0)
    (hJ : ∀ i, J (b i) = ((freq i : ℂ) * Complex.I) • b i)
    (hW : ∀ i, b.repr W i = m i * b.repr V i) :
    (∀ i, 0 ≤ weight (b.repr V) (‖V‖ ^ 2) i) ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i) = 1 ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i * (m i).re) = 0 ∧
      (∑ i, weight (b.repr V) (‖V‖ ^ 2) i * freq i ^ 2) = ‖J V‖ ^ 2 / ‖V‖ ^ 2 := by
  have parseval (X : E) : ∑ i, ‖b.repr X i‖ ^ 2 = ‖X‖ ^ 2 := by
    simp only [b.repr_apply_apply, b.sum_sq_norm_inner_right]
  have hoverlap : ∑ i, conj (b.repr V i) * b.repr W i = ⟪V, W⟫_ℂ := by
    simpa only [b.repr_apply_apply, inner_conj_symm] using b.sum_inner_mul_inner V W
  exact coordinate_measure (b.repr V) (b.repr W) (b.repr (J V)) freq m _ _
    (sq_pos_of_pos (norm_pos_iff.mpr hV)) (parseval _) (parseval _)
    (by rw [hoverlap, horth]) (basis_diagonal_coordinate b J _ hJ V) hW

/-- The complex Frobenius pairing is conjugate-linear in its left variable. -/
noncomputable def frobeniusInner (X Y : Matrix ι ι ℂ) : ℂ := (X.conjTranspose * Y).trace

noncomputable def frobeniusSq (X : Matrix ι ι ℂ) : ℝ := ∑ i, ∑ j, ‖X i j‖ ^ 2

theorem frobeniusInner_eq_sum (X Y : Matrix ι ι ℂ) :
    frobeniusInner X Y = ∑ i, ∑ j, conj (X i j) * Y i j := by
  unfold frobeniusInner
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact Finset.sum_comm

theorem frobeniusInner_self_re (X : Matrix ι ι ℂ) : (frobeniusInner X X).re = frobeniusSq X := by
  rw [frobeniusInner_eq_sum]
  simp only [Complex.re_sum, frobeniusSq]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simpa using real_pairing (X i j) 1

/-- The left and right matrices may be different; their required one-sided
unitarity identities suffice for the Frobenius pairing. -/
theorem sandwich_frobeniusInner [DecidableEq ι] (L R X Y : Matrix ι ι ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1) :
    frobeniusInner (L * X * R) (L * Y * R) = frobeniusInner X Y := by
  unfold frobeniusInner
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
  calc
    _ = (R.conjTranspose * (X.conjTranspose * (L.conjTranspose * L) * Y) * R).trace := by
      simp [Matrix.mul_assoc]
    _ = _ := by rw [hL, mul_one, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hR, one_mul]

theorem sandwich_frobeniusSq [DecidableEq ι] (L R X : Matrix ι ι ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1) :
    frobeniusSq (L * X * R) = frobeniusSq X := by
  simpa only [frobeniusInner_self_re] using congrArg Complex.re (sandwich_frobeniusInner L R X X hL hR)

noncomputable def matrixWeight (L R V : Matrix ι ι ℂ) (ij : ι × ι) : ℝ :=
  weight (fun p : ι × ι => (L * V * R) p.1 p.2) (frobeniusSq V) ij

/-- Coordinate measure for an arbitrary unitary matrix congruence, with no
eigenbasis construction on the matrix space. `JV` is the supplied generator
applied to `V`; the two entry identities identify the required multipliers. -/
theorem matrix_spectral_measure [DecidableEq ι] (L R V W JV : Matrix ι ι ℂ)
    (freq : ι → ι → ℝ) (m : ι → ι → ℂ)
    (hL : L.conjTranspose * L = 1) (hR : R * R.conjTranspose = 1)
    (hV : 0 < frobeniusSq V) (horth : (frobeniusInner V W).re = 0)
    (hJ : ∀ i j, (L * JV * R) i j = ((freq i j : ℂ) * Complex.I) * (L * V * R) i j)
    (hW : ∀ i j, (L * W * R) i j = m i j * (L * V * R) i j) :
    (∀ q, 0 ≤ matrixWeight L R V q) ∧ (∑ q, matrixWeight L R V q) = 1 ∧
      (∑ q, matrixWeight L R V q * (m q.1 q.2).re) = 0 ∧
      (∑ q, matrixWeight L R V q * freq q.1 q.2 ^ 2) = frobeniusSq JV / frobeniusSq V := by
  let c (M : Matrix ι ι ℂ) (p : ι × ι) := (L * M * R) p.1 p.2
  have norm_coord (M : Matrix ι ι ℂ) : (∑ p, ‖c M p‖ ^ 2) = frobeniusSq M := by
    rw [Fintype.sum_prod_type]
    exact sandwich_frobeniusSq L R M hL hR
  have hoverlap : (∑ p, conj (c V p) * c W p).re = 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ i, ∑ j, conj ((L * V * R) i j) * ((L * W * R) i j)).re = 0
    rwa [← frobeniusInner_eq_sum, sandwich_frobeniusInner L R V W hL hR]
  exact coordinate_measure (c V) (c W) (c JV) (fun p => freq p.1 p.2)
    (fun p => m p.1 p.2) _ _ hV (norm_coord V) (norm_coord JV) hoverlap
    (fun p => hJ p.1 p.2) (fun p => hW p.1 p.2)

/-- The concrete left/right pair for the congruence `Uᴴ X conj U`. -/
theorem congruence_unitary_identities [DecidableEq ι] (U : unitary (Matrix ι ι ℂ)) :
    let Q := star (U : Matrix ι ι ℂ)
    Q.conjTranspose * Q = 1 ∧ Q.transpose * Q.transpose.conjTranspose = 1 := by
  let Q := star (U : Matrix ι ι ℂ)
  have hL : Q.conjTranspose * Q = 1 := by
    change star (star (U : Matrix ι ι ℂ)) * star (U : Matrix ι ι ℂ) = 1
    rw [star_star]
    exact Unitary.coe_mul_star_self U
  refine ⟨hL, ?_⟩
  change Q.transpose * Q.transpose.conjTranspose = 1
  have hc : Q.transpose.conjTranspose = Q.conjTranspose.transpose := by ext i j; rfl
  rw [hc, ← Matrix.transpose_mul, hL, Matrix.transpose_one]

@[simp] theorem frobeniusSq_ofReal (A : Matrix ι ι ℝ) :
    frobeniusSq (A.map Complex.ofReal) = ∑ i, ∑ j, A i j ^ 2 := by
  simp [frobeniusSq, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem frobeniusInner_ofReal_re (A B : Matrix ι ι ℝ) :
    (frobeniusInner (A.map Complex.ofReal) (B.map Complex.ofReal)).re =
      ∑ i, ∑ j, A i j * B i j := by
  simp [frobeniusInner_eq_sum, Complex.re_sum]

theorem frobeniusSq_pos_of_ne_zero (A : Matrix ι ι ℂ) (hA : A ≠ 0) : 0 < frobeniusSq A := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra! h
    exact hA (by ext i j; exact h i j)
  have hrow : 0 < ∑ k, ‖A i k‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, sq_pos_of_pos (norm_pos_iff.mpr hij)⟩
  exact Finset.sum_pos' (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    ⟨i, Finset.mem_univ _, hrow⟩

/-- Alternating matrices remain alternating under congruence; in particular
diagonal entries have zero weight, including when the matching frequencies are large. -/
theorem congruence_skew_diag_zero (Q V : Matrix ι ι ℂ) (hV : V.transpose = -V) (i : ι) :
    (Q * V * Q.transpose) i i = 0 := by
  have h : (Q * V * Q.transpose).transpose = -(Q * V * Q.transpose) := by
    simp [Matrix.transpose_mul, hV, Matrix.mul_assoc]
  have hi := congrArg (fun M : Matrix ι ι ℂ => M i i) h
  change (Q * V * Q.transpose) i i = -(Q * V * Q.transpose) i i at hi
  linear_combination (1 / 2 : ℂ) * hi

/-- The diagonal generator in congruence coordinates acts on *every* entry by
the sum of its two eigenvalues. No skewness of the input `V` is needed here. -/
theorem congruence_commutator_entry [DecidableEq ι] (A Q V : Matrix ι ι ℂ)
    (d : ι → ℂ) (hA : A.transpose = -A) (hQ : Q * A = Matrix.diagonal d * Q) (i j : ι) :
    (Q * (A * V - V * A) * Q.transpose) i j =
      (d i + d j) * (Q * V * Q.transpose) i j := by
  let X := Q * V * Q.transpose
  let D := Matrix.diagonal d
  have ht : Q.transpose * D = -(A * Q.transpose) := by
    simpa only [D, Matrix.transpose_mul, hA, Matrix.neg_mul, Matrix.diagonal_transpose] using
      (congrArg Matrix.transpose hQ).symm
  have hleft : D * X = Q * (A * V) * Q.transpose := by
    calc
      _ = ((D * Q) * V) * Q.transpose := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [show D * Q = Q * A from hQ.symm]; simp [Matrix.mul_assoc]
  have hright : X * D = -(Q * (V * A) * Q.transpose) := by
    calc
      _ = Q * (V * (Q.transpose * D)) := by simp [X, Matrix.mul_assoc]
      _ = _ := by rw [ht]; simp [Matrix.mul_assoc]
  have hmat : Q * (A * V - V * A) * Q.transpose = D * X + X * D := by
    rw [hleft, hright, ← sub_eq_add_neg, Matrix.mul_sub, Matrix.sub_mul]
  rw [hmat]
  simp only [D, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal]
  change d i * X i j + X i j * d j = (d i + d j) * X i j
  ring

end StiefelMeasure

namespace StiefelRealComplex

open Matrix OMA.S_arxiv_2403_03782 StiefelKernel StiefelSupport StiefelMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem complexify_mul (A B : Matrix ι ι ℝ) :
    complexify (A * B) = complexify A * complexify B :=
  map_mul (Complex.ofRealHom.mapMatrix (m := ι)) A B

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_sub (A B : Matrix ι ι ℝ) :
    complexify (A - B) = complexify A - complexify B := by
  ext i j
  simp [complexify]

omit [Fintype ι] [DecidableEq ι] in
theorem complexify_smul (r : ℝ) (A : Matrix ι ι ℝ) :
    complexify (r • A) = r • complexify A := by
  ext i j
  simp [complexify, Complex.real_smul]

omit [DecidableEq ι] in
theorem complexify_frobeniusSq (A : Matrix ι ι ℝ) :
    frobeniusSq (complexify A) = ∑ i, ∑ j, A i j ^ 2 := by
  simp [frobeniusSq, complexify, Complex.norm_real, Real.norm_eq_abs]

theorem vertical_frobeniusSq {p k : ℕ} (C : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusSq (complexify (vertical (p := p) C)) = ∑ i, ∑ j, C i j ^ 2 := by
  rw [complexify_frobeniusSq]
  simp [vertical, Fintype.sum_sum_type]

theorem vertical_lift_orthogonal {p k : ℕ} (w : TangentCoords p k) (C : Matrix (Fin k) (Fin k) ℝ) :
    frobeniusInner (complexify (vertical C)) (complexify (lift w)) = 0 := by
  simp [frobeniusInner_eq_sum, complexify, Fintype.sum_sum_type, vertical, lift]

theorem commutator_frobeniusSq {p k : ℕ} (v : TangentCoords p k)
    (C : Matrix (Fin k) (Fin k) ℝ) (hC : C.transpose = -C) :
    frobeniusSq (complexify (lift v) * complexify (vertical C) -
      complexify (vertical C) * complexify (lift v)) = 2 * ∑ i, ∑ j, (C * v.2) i j ^ 2 := by
  rw [← complexify_mul, ← complexify_mul, ← complexify_sub, complexify_frobeniusSq]
  have hcomm : lift v * vertical C - vertical C * lift v =
      Matrix.fromBlocks 0 (C * v.2).transpose (-(C * v.2)) 0 := by
    simp [lift, vertical, Matrix.fromBlocks_multiply, sub_eq_add_neg,
      Matrix.fromBlocks_neg, Matrix.fromBlocks_add, Matrix.transpose_mul, hC]
  rw [hcomm]
  simp [Fintype.sum_sum_type, -Matrix.transpose_mul, Matrix.transpose_apply]
  rw [Finset.sum_comm (f := fun i j => (C * v.2) j i ^ 2)]
  ring

end StiefelRealComplex

namespace StiefelPack

theorem pack {ι : Type*} [Fintype ι] (t J : ℝ) (e : ι → ℝ) (w : ι × ι → ℝ)
    (ht : 0 < t) (hpair : ∀ i j, i ≠ j → |e i + e j| ≤ Real.sqrt 2)
    (hw : ∀ q, 0 ≤ w q) (hm : ∑ q, w q = 1) (hd : ∀ i, w (i,i) = 0)
    (hJ : ∑ q, w q * (t * (e q.1 + e q.2)) ^ 2 = J)
    (hz : ∑ q, w q * (let z := |t * (e q.1 + e q.2)| / 2
                       if z = 0 then 1 else z * Real.cot z) = 0) :
    ∃ (d : ℕ) (v a : Fin d → ℝ),
      (∀ i, 0 ≤ v i) ∧ ∑ i, v i = 1 ∧ (∀ i, a i ∈ Set.Icc 0 1) ∧
      (2 * t ^ 2) * (∑ i, v i * a i ^ 2) = J ∧
      ∑ i, v i * (let z := t / Real.sqrt 2 * a i
                  if z = 0 then 1 else z * Real.cot z) = 0 := by
  classical
  let u (q : ι × ι) : ℝ := if q.1 = q.2 then 0 else |e q.1 + e q.2| / Real.sqrt 2
  have hS : 0 < Real.sqrt 2 := by positivity
  have hSS : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hu (q : ι × ι) : u q ∈ Set.Icc 0 1 := by
    dsimp [u]
    split_ifs with h
    · norm_num
    · exact ⟨div_nonneg (abs_nonneg _) hS.le, (div_le_one hS).2 (hpair _ _ h)⟩
  have jeq : (2*t^2) * (∑ q, w q * u q ^ 2) = J := by
    rw [← hJ, Finset.mul_sum]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · subst j; simp [hd]
    · simp only [u, if_neg h, div_pow, sq_abs, Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
      ring
  have zeq : ∑ q, w q * (let z := t / Real.sqrt 2 * u q
                          if z=0 then 1 else z * Real.cot z) = 0 := by
    apply Eq.trans _ hz
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ _
    by_cases h : i = j
    · subst j; simp [hd]
    · have harg : t / Real.sqrt 2 * u (i,j) = |t * (e i + e j)| / 2 := by
        simp only [u, if_neg h, abs_mul, abs_of_pos ht]
        field_simp [hS.ne']
        rw [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
        ring
      rw [harg]
  let E := (Fintype.equivFin (ι × ι)).symm
  refine ⟨_, fun i => w (E i), fun i => u (E i), fun i => hw (E i), ?_,
    fun i => hu (E i), ?_, ?_⟩
  · exact (E.sum_comp w).trans hm
  · rw [← jeq]
    exact congrArg ((2*t^2) * ·) (E.sum_comp (fun q => w q * u q^2))
  · exact (E.sum_comp (fun q => w q * (let z := t / Real.sqrt 2 * u q
                                        if z=0 then 1 else z * Real.cot z))).trans zeq

end StiefelPack

namespace StiefelAssembly

open NormedSpace Matrix OMA.S_arxiv_2403_03782
open StiefelKernel StiefelCoordinates StiefelSupport StiefelRealComplex StiefelMeasure
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem complexify_skew {ι : Type*} (X : Matrix ι ι ℝ) (hx : X.transpose = -X) :
    (complexify X).transpose = -complexify X := by
  ext i j
  have h := congrArg (fun M : Matrix ι ι ℝ => M i j) hx
  change X j i = -X i j at h
  simp [complexify, h]

theorem argument_scaled (t a b : ℝ) :
    (((t * a : ℝ) : ℂ) * Complex.I + ((t * b : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((t * (a+b)/2 : ℝ) : ℂ) := by push_cast; ring

theorem half_frequency_lt_pi {t r : ℝ} (ht : 0 < t) (hπ : t < Real.pi)
    (hr : |r| ≤ Real.sqrt 2) : |t * r / 2| < Real.pi := by
  rw [abs_div, abs_mul, abs_of_pos ht, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hs : Real.sqrt 2 < 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_nonneg 2]
  have h := mul_lt_mul_of_pos_left (lt_of_le_of_lt hr hs) ht
  linarith

/-- On the skew algebra the actual Fréchet derivative of the group exponential
has zero kernel before canonical speed π. The test includes repeated frequencies. -/
theorem group_exp_skew_injective_at (v : TangentCoords p k) (hv : isTangent v)
    (ht : 0 < speed v) (hπ : speed v < Real.pi) :
    ∀ H : Ambient p k, H.transpose = -H → (fderiv ℝ exp (lift v)) H = 0 → H = 0 := by
  obtain ⟨P,a,hd,ha⟩ := scaled_diagonalization v hv ht
  let X := complexify (lift v)
  let Q := star (P : Mat (Fin p ⊕ Fin k))
  let e (i : Fin p ⊕ Fin k) := ((speed v * a i : ℝ) : ℂ) * Complex.I
  have hX : X.transpose = -X := complexify_skew (lift v) (lift_skew hv)
  have hPQ : (P : Mat _) * Q = 1 := Unitary.coe_mul_star_self P
  have hQP : Q * (P : Mat _) = 1 := Unitary.coe_star_mul_self P
  have hPQt : Q.transpose * (P : Mat _).transpose = 1 := by
    simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hPQ
  apply real_fderiv_injective_of_complex
  intro M hM hzero
  have hLD : leftDiff X M = 0 := by simp [leftDiff, X, hzero]
  have htrans : Q * M * Q.transpose = 0 := by
    ext i j
    by_cases hij : i = j
    · subst j
      exact congruence_skew_diag_zero Q M hM i
    · have he := transformed_leftDiff X M (P : Mat _) Q e hPQ hQP hX hd i j
      have hg : g (e i + e j) ≠ 0 := by
        dsimp only [e]
        rw [argument_scaled]
        exact g_ne_zero (half_frequency_lt_pi ht hπ (ha i j hij))
      have hprod : g (e i + e j) * (Q * M * Q.transpose) i j = 0 := by
        rw [← he, hLD]
        simp
      exact (mul_eq_zero.mp hprod).resolve_left hg
  have h := congrArg (fun N : Mat _ => (P : Mat _) * N * (P : Mat _).transpose) htrans
  simpa [Matrix.mul_assoc, ← Matrix.mul_assoc (P : Mat _) Q, hPQ, hPQt] using h

noncomputable def evenFactor (s : ℝ) : ℝ :=
  if |s| / 2 = 0 then 1 else (|s| / 2) * Real.cot (|s| / 2)

noncomputable def inverseFactor (s : ℝ) : ℂ :=
  (evenFactor s : ℂ) + Complex.I * ((s / 2 : ℝ) : ℂ)

@[simp] theorem inverseFactor_re (s : ℝ) : (inverseFactor s).re = evenFactor s := by
  simp [inverseFactor, Complex.mul_re]

private theorem relative_coordinate {ι : Type*} [Fintype ι] [DecidableEq ι]
    (Q V W : Mat ι) (a : ι → ℝ) (t : ℝ)
    (ht : 0 < t) (hπ : t < Real.pi) (ha : ∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2)
    (hV : V.transpose = -V) (hW : W.transpose = -W)
    (h : ∀ i j, (Q * V * Q.transpose) i j =
      g ((((t * a i : ℝ) : ℂ) * Complex.I) + ((t * a j : ℝ) : ℂ) * Complex.I) *
        (Q * W * Q.transpose) i j) (i j : ι) :
    (Q * W * Q.transpose) i j =
      inverseFactor (t * (a i + a j)) * (Q * V * Q.transpose) i j := by
  by_cases hij : i = j
  · subst j
    simp [congruence_skew_diag_zero Q V hV, congruence_skew_diag_zero Q W hW]
  · let s := t * (a i + a j)
    have harg : |s / 2| < Real.pi := half_frequency_lt_pi ht hπ (ha i j hij)
    have hcoord := h i j
    rw [argument_scaled] at hcoord
    have inv : inverseFactor s = (g (2 * Complex.I * ((s/2 : ℝ) : ℂ)))⁻¹ := by
      simpa [inverseFactor, evenFactor, abs_div] using (inv_g_real_frequency harg).symm
    change (Q * W * Q.transpose) i j = inverseFactor s * _
    rw [inv, hcoord]
    exact (inv_mul_cancel_left₀ (g_ne_zero harg) _).symm

/-- The normalized matrix certificate yields the two spectral identities in the
actual eigenbasis, indexed by ordered pairs of frame-or-complement coordinates. -/
theorem spectral_data (v : TangentCoords p k) (hv : isTangent v) (hπ : speed v < Real.pi)
    (hs : singular v) :
    ∃ (C : Matrix (Fin k) (Fin k) ℝ) (a : (Fin p ⊕ Fin k) → ℝ)
        (w : (Fin p ⊕ Fin k) × (Fin p ⊕ Fin k) → ℝ),
      C.transpose = -C ∧ (∑ i, ∑ j, C i j ^ 2) = 2 ∧
      (∀ i j, i ≠ j → |a i + a j| ≤ Real.sqrt 2) ∧
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ (∀ i, w (i,i) = 0) ∧
      (∑ q, w q * (speed v * (a q.1+a q.2)) ^ 2) = (∑ i, ∑ j, (C*v.2) i j ^ 2) ∧
      (∑ q, w q * evenFactor (speed v * (a q.1+a q.2))) = 0 := by
  have ht := singular_speed_pos v hs
  obtain ⟨_, u,C,hu,_,hC,hN,hvertical⟩ :=
    singular_normalized_certificate v hv hs (group_exp_skew_injective_at v hv ht hπ)
  obtain ⟨P,a,hd,ha⟩ := scaled_diagonalization v hv ht
  let X := complexify (lift v)
  let W := complexify (lift u)
  let V := complexify (vertical (p := p) C)
  let Q := star (P : Mat (Fin p ⊕ Fin k))
  let e (i : Fin p ⊕ Fin k) := ((speed v * a i : ℝ) : ℂ) * Complex.I
  let f (i j : Fin p ⊕ Fin k) := speed v * (a i + a j)
  have hX : X.transpose = -X := complexify_skew (lift v) (lift_skew hv)
  have hW : W.transpose = -W := complexify_skew (lift u) (lift_skew hu)
  have hV : V.transpose = -V := complexify_skew _ (by
    simp [vertical, Matrix.fromBlocks_transpose, Matrix.fromBlocks_neg, hC])
  have hD : leftDiff X W = V := by
    have h := complexify_leftDexp (lift v) (lift u) (lift_skew hv)
    rw [hvertical] at h
    exact h.symm
  have hnorm : frobeniusSq V = 2 := (vertical_frobeniusSq C).trans hN
  have horth : (frobeniusInner V W).re = 0 := by
    rw [show frobeniusInner V W = 0 from vertical_lift_orthogonal u C, Complex.zero_re]
  have hPQ : (P : Mat _) * Q = 1 := Unitary.coe_mul_star_self P
  have hQP : Q * (P : Mat _) = 1 := Unitary.coe_star_mul_self P
  have hentry i j : (Q*V*Q.transpose) i j = g (e i+e j) * (Q*W*Q.transpose) i j := by
    rw [← hD]
    exact transformed_leftDiff X W (P : Mat _) Q e hPQ hQP hX hd i j
  have hwcoord := relative_coordinate Q V W a (speed v) ht hπ ha hV hW hentry
  have hj i j : (Q * (X*V - V*X) * Q.transpose) i j = ((f i j : ℂ) * Complex.I) *
      (Q * V * Q.transpose) i j := by
    rw [congruence_commutator_entry X Q V e hX hd]
    dsimp only [f,e]
    push_cast
    ring
  obtain ⟨hunit₁,hunit₂⟩ := congruence_unitary_identities P
  obtain ⟨hnon,hm,hzero,hsecond⟩ := matrix_spectral_measure Q Q.transpose V W (X*V-V*X) f
    (fun i j => inverseFactor (f i j)) hunit₁ hunit₂ (by rw [hnorm]; norm_num)
    horth hj hwcoord
  refine ⟨C,a,matrixWeight Q Q.transpose V,hC,hN,ha,hnon,hm,?_,?_,?_⟩
  · intro i
    simp [matrixWeight,weight,congruence_skew_diag_zero Q V hV]
  · rw [hnorm, show frobeniusSq (X*V-V*X) = 2 * ∑ i, ∑ j, (C*v.2) i j ^ 2 from
      commutator_frobeniusSq v C hC] at hsecond
    simpa [f] using hsecond
  · simpa only [inverseFactor_re, f] using hzero

theorem canonical_H2 : OMA.R_arxiv_2403_03782_R1.H2 := by
  intro p k _ _ v hv hπ hs
  have ht := singular_speed_pos v hs
  obtain ⟨C,a,w,hC,hn,hpair,hw,hm,hd,hJ,h0⟩ := spectral_data v hv hπ hs
  obtain ⟨d,weights,freq,hweights,hmass,hsupp,hmoment,hcot⟩ :=
    StiefelPack.pack (speed v) (∑ i, ∑ j, (C*v.2) i j ^ 2) a w ht hpair hw hm hd hJ h0
  exact ⟨ht,C,d,weights,freq,hC,hn,hweights,hmass,hsupp,hmoment,hcot⟩

end StiefelAssembly

namespace StiefelWitness

open Matrix OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

abbrev Small := Matrix (Fin 2) (Fin 2) ℝ
abbrev SmallFour := Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ
abbrev BigFour (p k : ℕ) := Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℝ

def selector {p : ℕ} (hp : 2 ≤ p) : Matrix (Fin p) (Fin 2) ℝ :=
  fun i a => if i = a.castLE hp then 1 else 0

@[simp] theorem selector_orth {p : ℕ} (hp : 2 ≤ p) :
    (selector hp).transpose * selector hp = 1 := by
  ext a b
  simp [Matrix.mul_apply, selector, Matrix.transpose_apply, Finset.sum_ite_eq',
    Matrix.one_apply, eq_comm]

def pad {p k : ℕ} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : Small) :
    Matrix (Fin p) (Fin k) ℝ := selector hp * M * (selector hk).transpose

@[simp] theorem pad_transpose {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : Small) :
    (pad hp hk M).transpose = pad hk hp M.transpose := by
  simp [pad, Matrix.transpose_mul, Matrix.mul_assoc]

@[simp] theorem pad_zero {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) : pad hp hk 0 = 0 := by simp [pad]
@[simp] theorem pad_neg {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : Small) :
    pad hp hk (-M) = -pad hp hk M := by simp [pad]
@[simp] theorem pad_smul {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (c : ℝ) (M : Small) :
    pad hp hk (c • M) = c • pad hp hk M := by simp [pad]

theorem pad_mul {p k l} (hp : 2 ≤ p) (hk : 2 ≤ k) (hl : 2 ≤ l) (M N : Small) :
    pad hp hk M * pad hk hl N = pad hp hl (M * N) := by
  simp only [pad]
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (selector hk).transpose,
    ← Matrix.mul_assoc (selector hk).transpose, selector_orth]
  simp [Matrix.mul_assoc]

theorem unpad_pad {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : Small) :
    (selector hp).transpose * pad hp hk M * selector hk = M := by
  simp only [pad]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, selector_orth, Matrix.one_mul,
    Matrix.mul_assoc, selector_orth, Matrix.mul_one]

theorem pad_trace {p} (hp : 2 ≤ p) (M : Small) : (pad hp hp M).trace = M.trace := by
  rw [pad, Matrix.trace_mul_comm, ← Matrix.mul_assoc, selector_orth, Matrix.one_mul]

theorem sum_square {p k} (M : Matrix (Fin k) (Fin p) ℝ) :
    (∑ i, ∑ j, M i j ^ 2) = (M.transpose * M).trace := by
  rw [Finset.sum_comm]
  simp [Matrix.trace, Matrix.mul_apply, pow_two]

noncomputable def quarter : Small := !![0, -1; 1, 0]

theorem quarter_skew : quarter.transpose = -quarter := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [quarter]

def tangent {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) : TangentCoords p k :=
  (0, pad hk hp (x • 1))

noncomputable def variation {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) :
    TangentCoords p k := (pad hp hp ((4*x) • quarter), pad hk hp ((-(2*x^2)) • quarter))

theorem tangent_isTangent {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) :
    isTangent (tangent hp hk x) := by simp [isTangent, tangent]

theorem variation_isTangent {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) :
    isTangent (variation hp hk x) := by
  simp [isTangent, variation, Matrix.transpose_smul, quarter_skew]

theorem tangent_speed {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) (hx : 0 ≤ x) :
    speed (tangent hp hk x) = Real.sqrt 2 * x := by
  simp only [speed, tangent, Matrix.zero_apply, zero_pow (by decide : 2 ≠ 0),
    Finset.sum_const_zero, zero_div, zero_add]
  rw [sum_square, pad_transpose, pad_mul, pad_trace]
  simp [Matrix.trace, Real.sqrt_mul, hx]

theorem variation_ne_zero {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) (hx : 0 < x) :
    variation hp hk x ≠ 0 := by
  intro h
  have hu := congrArg (fun z : TangentCoords p k =>
    (selector hp).transpose * z.1 * selector hp) h
  simp only [variation, unpad_pad, Prod.fst_zero, Matrix.mul_zero, Matrix.zero_mul] at hu
  have h01 := congrArg (fun M : Small => M 0 1) hu
  norm_num [quarter] at h01
  linarith

end StiefelWitness

namespace StiefelWitness
open Matrix OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

def selectFour {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    Matrix (Fin p ⊕ Fin k) (Fin 2 ⊕ Fin 2) ℝ :=
  Matrix.fromBlocks (selector hp) 0 0 (selector hk)

@[simp] theorem selectFour_orth {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) :
    (selectFour hp hk).transpose * selectFour hp hk = 1 := by
  rw [selectFour, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
  simp [Matrix.fromBlocks_one]

def padFour {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : SmallFour) : BigFour p k :=
  selectFour hp hk * M * (selectFour hp hk).transpose

theorem padFour_blocks {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (a b c d : Small) :
    padFour hp hk (Matrix.fromBlocks a b c d) =
    Matrix.fromBlocks (pad hp hp a) (pad hp hk b) (pad hk hp c) (pad hk hk d) := by
  simp [padFour, selectFour, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, pad]

theorem padFour_product {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M N : SmallFour) :
    padFour hp hk (M * N) = padFour hp hk M * padFour hp hk N := by
  simp only [padFour]
  symm
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc (selectFour hp hk).transpose,
    ← Matrix.mul_assoc (selectFour hp hk).transpose, selectFour_orth]
  simp [Matrix.mul_assoc]

theorem padFour_add {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M N : SmallFour) :
    padFour hp hk (M + N) = padFour hp hk M + padFour hp hk N := by
  simp [padFour, Matrix.mul_add, Matrix.add_mul]

theorem padFour_sub {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M N : SmallFour) :
    padFour hp hk (M - N) = padFour hp hk M - padFour hp hk N := by
  simp [padFour, Matrix.mul_sub, Matrix.sub_mul]

theorem padFour_smul {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (c : ℝ) (M : SmallFour) :
    padFour hp hk (c • M) = c • padFour hp hk M := by simp [padFour]

theorem padFour_neg {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (M : SmallFour) :
    padFour hp hk (-M) = -padFour hp hk M := by simp [padFour]

def R : SmallFour := Matrix.fromBlocks 0 (-1 : Small) (1 : Small) 0
noncomputable def U (x : ℝ) : SmallFour :=
  Matrix.fromBlocks ((2*x) • quarter) 0 0 ((2*x) • quarter)
noncomputable def S (x : ℝ) : SmallFour :=
  Matrix.fromBlocks (x • quarter) quarter quarter (-(x • quarter))
noncomputable def Mdir (x : ℝ) : SmallFour :=
  Matrix.fromBlocks ((4*x) • quarter) ((-(2*x^2)) • quarter) ((-(2*x^2)) • quarter) 0
noncomputable def Epart (x : ℝ) : SmallFour :=
  Real.sin x • R + (1 - Real.cos x) • (R * R)

theorem R_cube : R * R * R = -R := by
  simp [R, Matrix.fromBlocks_multiply, Matrix.fromBlocks_neg]

theorem X_commutes_U (x : ℝ) : Commute (x • R) (U x) := by
  change _ * _ = _ * _
  simp [U, R, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply]
  module

theorem direction_eq (x : ℝ) :
    Mdir x = U x + (S x * (x • R) - (x • R) * S x) := by
  simp [Mdir, S, U, R, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
    sub_eq_add_neg, Matrix.fromBlocks_add, Matrix.fromBlocks_neg, smul_smul]
  all_goals constructor <;> first | module | (constructor <;> module)

def liftTangent {p k : ℕ} (v : TangentCoords p k) : BigFour p k :=
  Matrix.fromBlocks v.1 (-v.2.transpose) v.2 0

theorem liftTangent_tangent {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) :
    liftTangent (tangent hp hk x) = x • padFour hp hk R := by
  rw [← padFour_smul]
  simp [liftTangent, tangent, R, Matrix.fromBlocks_smul, padFour_blocks]

theorem liftTangent_variation {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ) :
    liftTangent (variation hp hk x) = padFour hp hk (Mdir x) := by
  simp [liftTangent, variation, Mdir, padFour_blocks, Matrix.transpose_smul, quarter_skew]

theorem liftTangent_affine {p k} (v w : TangentCoords p k) (s : ℝ) :
    liftTangent (v + s • w) = liftTangent v + s • liftTangent w := by
  simp [liftTangent, Matrix.fromBlocks_smul, Matrix.fromBlocks_add, Matrix.transpose_smul]
  abel

end StiefelWitness

namespace StiefelRodrigues
open NormedSpace

/-- Rodrigues' formula for any element annihilated by X³+X. -/
theorem exp_smul_of_cube {B : Type*} [NormedRing B] [NormedAlgebra ℝ B]
    [NormedAlgebra ℚ B] [CompleteSpace B] (N : B) (hN : N * N * N = -N) (x : ℝ) :
    exp (x • N) = 1 + Real.sin x • N + (1 - Real.cos x) • (N * N) := by
  let P (t : ℝ) : B := 1 + Real.sin t • N + (1 - Real.cos t) • (N * N)
  have algebraId (t : ℝ) : P t * N = Real.cos t • N + Real.sin t • (N * N) := by
    simp only [P, add_mul, one_mul, smul_mul_assoc, hN]
    rw [sub_smul, one_smul, smul_neg]
    abel
  have dP (t : ℝ) : HasDerivAt P (P t * N) t := by
    rw [algebraId]
    have h := ((hasDerivAt_const t (1:B)).add ((Real.hasDerivAt_sin t).smul_const N)).add
      (((hasDerivAt_const t (1:ℝ)).sub (Real.hasDerivAt_cos t)).smul_const (N*N))
    convert h using 1 <;> first | rfl | simp
  let G (t : ℝ) := P t * exp (t • (-N))
  have dG (t : ℝ) : HasDerivAt G 0 t := by
    have h := (dP t).mul (hasDerivAt_exp_smul_const' (-N) t)
    convert h using 1
    · rfl
    · simp [mul_assoc]
  have h := is_const_of_deriv_eq_zero (fun t => (dG t).differentiableAt) (fun t => (dG t).deriv) x 0
  change P x * exp (x • (-N)) = P 0 * exp ((0:ℝ) • (-N)) at h
  simp only [P, Real.sin_zero, Real.cos_zero, sub_self, zero_smul, add_zero, exp_zero, mul_one] at h
  have h' := congrArg (fun M : B => M * exp (x • N)) h
  have hi : exp (x • (-N)) * exp (x • N) = 1 := by
    rw [smul_neg, ← exp_add_of_commute (Commute.refl (x • N)).neg_left]
    simp
  simpa only [mul_assoc, hi, mul_one, one_mul] using h'.symm

end StiefelRodrigues

namespace StiefelWitness
open Matrix OMA.S_arxiv_2403_03782 NormedSpace
open scoped Matrix.Norms.Frobenius

noncomputable def variationResult (x : ℝ) : SmallFour :=
  S x * Epart x + U x + Epart x * U x - Epart x * S x

theorem variationResult_at_root (x : ℝ) (h : Real.sin x + x * Real.cos x = 0) :
    variationResult x = Matrix.fromBlocks 0 (((-4*x)*Real.sin x) • quarter)
      0 ((2 * (x * Real.cos x - Real.sin x)) • quarter) := by
  have hs : Real.sin x = -(x * Real.cos x) := by linarith
  simp [variationResult, Epart, S, U, R, Matrix.fromBlocks_smul, Matrix.fromBlocks_multiply,
    Matrix.fromBlocks_add, Matrix.fromBlocks_neg, smul_smul, sub_eq_add_neg, hs]
  split_ands <;> module

theorem kill_first_columns {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (b d : Small) :
    padFour hp hk (Matrix.fromBlocks 0 b 0 d) * standardFrame p k = 0 := by
  rw [padFour_blocks]
  ext i j
  cases i <;> simp [Matrix.mul_apply, standardFrame,
    Matrix.fromBlocks, mul_ite]

theorem endpoint_deriv {p k} (hp : 2 ≤ p) (hk : 2 ≤ k) (x : ℝ)
    (hroot : Real.sin x + x * Real.cos x = 0) :
    HasDerivAt (fun t : ℝ => stiefelExp (tangent hp hk x + t • variation hp hk x))
      (0 : Frame p k) 0 := by
  let P := padFour hp hk
  let X := x • P R
  have hcube : P R * P R * P R = -P R := by
    dsimp [P]
    rw [← padFour_product, ← padFour_product, R_cube, padFour_neg]
  have hexp : exp X = 1 + P (Epart x) := by
    change exp (x • P R) = _
    calc
      _ = 1 + Real.sin x • P R + (1 - Real.cos x) • (P R * P R) := by
        convert StiefelRodrigues.exp_smul_of_cube (P R) hcube x using 1
        rfl
      _ = _ := by
        simp only [P, Epart, padFour_add, padFour_smul, padFour_product]
        abel
  have hcomm : Commute X (P (U x)) := by
    change (x • padFour hp hk R) * padFour hp hk (U x) = _
    change _ = padFour hp hk (U x) * (x • padFour hp hk R)
    rw [← padFour_smul, ← padFour_product, ← padFour_product, (X_commutes_U x).eq]
  have hdir : P (Mdir x) = P (U x) + (P (S x) * X - X * P (S x)) := by
    simp only [P, X, ← padFour_smul, ← padFour_product, ← padFour_sub, ← padFour_add,
      direction_eq]
  have hresult : P (S x) * exp X + exp X * P (U x) - exp X * P (S x) =
      P (variationResult x) := by
    rw [hexp]
    simp only [P, variationResult, padFour_add, padFour_sub, padFour_product,
      Matrix.add_mul, Matrix.mul_add, one_mul, mul_one]
    abel
  have hD := hasDerivAt_exp_conjugate_direction (P (S x)) X (P (U x)) hcomm
  rw [← hdir] at hD
  have hD' : HasDerivAt (fun t : ℝ => exp (X + t • P (Mdir x))) (P (variationResult x)) 0 := by
    convert hD using 1 <;> first | rfl | exact hresult.symm
  let L := (mulRightLinearMap (Fin p ⊕ Fin k) ℝ (standardFrame p k)).toContinuousLinearMap
  have hFL := L.hasFDerivAt.comp_hasDerivAt 0 hD'
  change HasDerivAt (fun t : ℝ => exp (X + t • P (Mdir x)) * standardFrame p k)
    (P (variationResult x) * standardFrame p k) 0 at hFL
  rw [variationResult_at_root x hroot, show P (Matrix.fromBlocks 0 (((-4*x)*Real.sin x) • quarter)
    0 ((2 * (x * Real.cos x - Real.sin x)) • quarter)) * standardFrame p k = 0 from
    kill_first_columns hp hk _ _] at hFL
  convert hFL using 1
  funext t
  change exp (liftTangent (tangent hp hk x + t • variation hp hk x)) * standardFrame p k = _
  rw [liftTangent_affine, liftTangent_tangent, liftTangent_variation]

theorem endpoint_H3 : OMA.R_arxiv_2403_03782_R1.H3 := by
  intro p k hp hk x hlo _ hroot
  have hx : 0 < x := by linarith [Real.pi_pos]
  exact ⟨tangent hp hk x, tangent_isTangent hp hk x, tangent_speed hp hk x hx.le,
    variation hp hk x, variation_isTangent hp hk x, variation_ne_zero hp hk x hx,
    endpoint_deriv hp hk x hroot⟩

end StiefelWitness

/-! Scalar spectral estimates for the canonical real Stiefel metric. -/

open scoped BigOperators

namespace StiefelSpectral

/-- The mean and support bounds for the squared frequencies suffice when the
multiplier lies above its endpoint secant and the secant is nonincreasing. -/
theorem weighted_secant_lower_bound {ι : Type*} (s : Finset ι)
    (w z : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2)
    (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hend : f 2 ≤ 1)
    (hsec : ∀ u ∈ Set.Icc (0 : ℝ) 2, 1 - (1 - f 2) / 2 * u ≤ f u) :
    (1 + f 2) / 2 ≤ ∑ i ∈ s, w i * f (z i) := by
  have hcoef : 0 ≤ (1 - f 2) / 2 := by linarith
  have hle := mul_le_mul_of_nonneg_left hmean hcoef
  calc
    (1 + f 2) / 2 ≤ (∑ i ∈ s, w i) - (1 - f 2) / 2 * (∑ i ∈ s, w i * z i) := by
      rw [hmass]
      linarith
    _ = ∑ i ∈ s, w i * (1 - (1 - f 2) / 2 * z i) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    _ ≤ ∑ i ∈ s, w i * f (z i) :=
      Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (hsec _ (hz i hi)) (hw i hi)

/-- Concavity gives the required endpoint secant directly. -/
theorem concave_secant {f : ℝ → ℝ} (hf : ConcaveOn ℝ (Set.Icc 0 2) f)
    (hzero : f 0 = 1) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    1 - (1 - f 2) / 2 * z ≤ f z := by
  have h := hf.2 (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2)
    (by norm_num : (2 : ℝ) ∈ Set.Icc 0 2)
    (by linarith [hz.2] : 0 ≤ 1 - z / 2) (by linarith [hz.1] : 0 ≤ z / 2) (by ring)
  simp only [smul_eq_mul, hzero, mul_one, mul_zero, zero_add] at h
  rw [show z / 2 * 2 = z by ring] at h
  linarith

theorem positive_of_concave {ι : Type*} (s : Finset ι) (w z : ι → ℝ) (f : ℝ → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2) (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hf : ConcaveOn ℝ (Set.Icc 0 2) f) (hzero : f 0 = 1)
    (hend : f 2 ≤ 1) (hpos : -1 < f 2) :
    0 < (1 + f 2) / 2 ∧ (1 + f 2) / 2 ≤ ∑ i ∈ s, w i * f (z i) := by
  exact ⟨by linarith, weighted_secant_lower_bound s w z f hw hmass hz hmean hend
    (fun _ hu => concave_secant hf hzero hu)⟩

/-- A single Mittag–Leffler term lies below its linear interpolation between 0 and 2. -/
theorem pole_term_chord {a b c z : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hpole : 2 * c < b) (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    a * z / (b - c * z) ≤ z / 2 * (a * 2 / (b - c * 2)) := by
  have hden : b - c * 2 ≤ b - c * z := by
    linarith [mul_le_mul_of_nonneg_left hz.2 hc]
  have hpos : 0 < b - c * 2 := by linarith
  calc
    _ ≤ a * z / (b - c * 2) :=
      div_le_div_of_nonneg_left (mul_nonneg ha hz.1) hpos hden
    _ = _ := by ring

/-- Real form of the cotangent Mittag–Leffler expansion on the first positive interval. -/
theorem hasSum_cot_deficit {x : ℝ} (hx : 0 < x) (hx1 : x < 1) :
    HasSum (fun n : ℕ => 2 * x ^ 2 / (((n : ℝ) + 1) ^ 2 - x ^ 2))
      (1 - Real.pi * x * Real.cot (Real.pi * x)) := by
  have hxc : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hmem : (x : ℂ) ∈ Complex.integerComplement := by
    rw [Complex.mem_integerComplement_iff]
    rintro ⟨n, hn⟩
    have hnr : (n : ℝ) = x := by exact_mod_cast hn
    have h0 : (0 : ℤ) < n := by exact_mod_cast (show (0 : ℝ) < n by linarith)
    have h1 : n < (1 : ℤ) := by exact_mod_cast (show (n : ℝ) < 1 by linarith)
    omega
  have hs : HasSum (cotTerm (x : ℂ))
      ((Real.pi : ℂ) * Complex.cot ((Real.pi : ℂ) * x) - 1 / (x : ℂ)) := by
    rw [cot_series_rep' hmem]
    exact (summable_cotTerm hmem).hasSum
  apply Complex.hasSum_ofReal.mp
  convert! hs.mul_left (-(x : ℂ)) using 1
  · funext n
    push_cast
    rw [cotTerm_identity hmem]
    rw [show ((n : ℂ) + 1) ^ 2 - (x : ℂ) ^ 2 =
      -(((x : ℂ) + (n + 1)) * ((x : ℂ) - (n + 1))) by ring, div_neg]
    ring
  · push_cast
    field_simp [hxc]
    ring

/-- The continuous value of `y cot y` at the origin is one. -/
noncomputable def regularizedCot (y : ℝ) : ℝ := if y = 0 then 1 else y * Real.cot y

/-- The normalized variable `u` is the squared frequency divided by `π²`. -/
theorem hasSum_normalized_cot_deficit {u : ℝ} (hu : 0 ≤ u) (hu1 : u < 1) :
    HasSum (fun n : ℕ => 2 * u / (((n : ℝ) + 1) ^ 2 - u))
      (1 - regularizedCot (Real.pi * Real.sqrt u)) := by
  rcases hu.eq_or_lt with h | h
  · simp [← h, regularizedCot]
  have hs : 0 < Real.sqrt u := Real.sqrt_pos.2 h
  have hs1 : Real.sqrt u < 1 := by nlinarith [Real.sq_sqrt hu]
  simpa [regularizedCot, (mul_pos Real.pi_pos hs).ne', Real.sq_sqrt hu]
    using hasSum_cot_deficit hs hs1

/-- The actual cotangent multiplier in squared frequency coordinates. -/
noncomputable def multiplier (a z : ℝ) : ℝ := regularizedCot (Real.pi * Real.sqrt (a * z))

/-- Below the first pole, the nonnegative Mittag–Leffler deficit gives an upper bound of one. -/
theorem multiplier_le_one {a z : ℝ} (hu : 0 ≤ a * z) (hu1 : a * z < 1) :
    multiplier a z ≤ 1 := by
  have hs := hasSum_normalized_cot_deficit hu hu1
  have hterm (n : ℕ) : 0 ≤ 2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    exact div_nonneg (by positivity) (by nlinarith [sq_nonneg (n : ℝ)])
  have h : 0 ≤ ∑' n : ℕ, 2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) := tsum_nonneg hterm
  rw [hs.tsum_eq] at h
  exact sub_nonneg.mp h

/-- The endpoint chord for the actual regularized cotangent, not an assumed concavity property. -/
theorem cot_multiplier_secant {a z : ℝ} (ha : 0 ≤ a) (hpole : a * 2 < 1)
    (hz : z ∈ Set.Icc (0 : ℝ) 2) :
    1 - (1 - multiplier a 2) / 2 * z ≤ multiplier a z := by
  have hs := hasSum_normalized_cot_deficit (mul_nonneg ha hz.1)
    ((mul_le_mul_of_nonneg_left hz.2 ha).trans_lt hpole)
  have hendpoint := hasSum_normalized_cot_deficit (show 0 ≤ a * 2 by positivity) hpole
  have hscaled := hendpoint.mul_left (z / 2)
  have hterm (n : ℕ) :
      2 * (a * z) / (((n : ℝ) + 1) ^ 2 - a * z) ≤
      z / 2 * (2 * (a * 2) / (((n : ℝ) + 1) ^ 2 - a * 2)) := by
    have hn : 0 ≤ (n : ℝ) := by positivity
    have hden : 2 * a < ((n : ℝ) + 1) ^ 2 := by nlinarith [sq_nonneg (n : ℝ)]
    simpa only [mul_assoc] using pole_term_chord (show 0 ≤ 2 * a by positivity) ha hden hz
  have h := hs.summable.tsum_le_tsum hterm hscaled.summable
  rw [hs.tsum_eq, hscaled.tsum_eq] at h
  change 1 - multiplier a z ≤ z / 2 * (1 - multiplier a 2) at h
  linarith

/-- Positivity of a finite spectral compression below the first cotangent pole.
Here `a=(t/(2π))²` gives the multiplier `(t√z/2)cot(t√z/2)`. -/
theorem cot_weighted_lower_bound {ι : Type*} (s : Finset ι) (w z : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) (hpole : a * 2 < 1)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hz : ∀ i ∈ s, z i ∈ Set.Icc 0 2) (hmean : ∑ i ∈ s, w i * z i ≤ 1)
    (hpos : -1 < multiplier a 2) :
    0 < (1 + multiplier a 2) / 2 ∧
      (1 + multiplier a 2) / 2 ≤ ∑ i ∈ s, w i * multiplier a (z i) := by
  refine ⟨by linarith, weighted_secant_lower_bound s w z _ hw hmass hz hmean ?_ ?_⟩
  · exact multiplier_le_one (by positivity) hpole
  · exact fun _ hu => cot_multiplier_secant ha hpole hu

private theorem multiplier_normalized_frequency {y v : ℝ} (hy : 0 ≤ y) (hv : 0 ≤ v) :
    multiplier ((y / Real.pi) ^ 2 / 2) (2 * v ^ 2) = regularizedCot (y * v) := by
  unfold multiplier
  rw [show (y / Real.pi) ^ 2 / 2 * (2 * v ^ 2) = (y / Real.pi * v) ^ 2 by ring,
    Real.sqrt_sq (mul_nonneg (div_nonneg hy Real.pi_pos.le) hv)]
  congr 1
  field_simp [Real.pi_ne_zero]

/-- For normalized frequencies in `[0,1]` with mean square at most `1/2`, the
quadratic form is bounded below by the midpoint of the endpoint multipliers. -/
theorem normalized_frequency_lower_bound {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {y : ℝ} (hy : 0 < y) (hyπ : y < Real.pi) (hpos : -1 < y * Real.cot y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1) (hmean : ∑ i ∈ s, w i * v i ^ 2 ≤ 1 / 2) :
    0 < (1 + y * Real.cot y) / 2 ∧
      (1 + y * Real.cot y) / 2 ≤ ∑ i ∈ s, w i * regularizedCot (y * v i) := by
  let a := (y / Real.pi) ^ 2 / 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hyq : y / Real.pi < 1 := (div_lt_one Real.pi_pos).2 hyπ
  have hq : 0 < y / Real.pi := div_pos hy Real.pi_pos
  have hpole : a * 2 < 1 := by
    dsimp [a]
    nlinarith [mul_pos (sub_pos.mpr hyq) (show 0 < 1 + y / Real.pi by linarith)]
  have hend : multiplier a 2 = y * Real.cot y := by
    simpa [a, regularizedCot, hy.ne'] using multiplier_normalized_frequency hy.le (v := 1) (by norm_num)
  have hsupport (i : ι) (hi : i ∈ s) : 2 * v i ^ 2 ∈ Set.Icc (0 : ℝ) 2 := by
    refine ⟨by positivity, ?_⟩
    have hsq := pow_le_pow_left₀ (hv i hi).1 (hv i hi).2 2
    nlinarith
  have hdoubled : ∑ i ∈ s, w i * (2 * v i ^ 2) ≤ 1 := by
    calc
      _ = 2 * ∑ i ∈ s, w i * v i ^ 2 := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      _ ≤ 1 := by linarith
  obtain ⟨h1, h2⟩ := cot_weighted_lower_bound s w (fun i => 2 * v i ^ 2) ha hpole
    hw hmass hsupport hdoubled (by rwa [hend])
  rw [hend] at h1 h2
  refine ⟨h1, h2.trans_eq (Finset.sum_congr rfl fun i hi => ?_)⟩
  rw [multiplier_normalized_frequency hy.le (hv i hi).1]

/-- Strict positivity in normalized frequency notation. -/
theorem positive_cot_weighted {ι : Type*} (s : Finset ι) (w v : ι → ℝ)
    {y : ℝ} (hy : 0 < y) (hyπ : y < Real.pi) (hpos : -1 < y * Real.cot y)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hmass : ∑ i ∈ s, w i = 1)
    (hv : ∀ i ∈ s, v i ∈ Set.Icc 0 1) (hmean : ∑ i ∈ s, w i * v i ^ 2 ≤ 1 / 2) :
    0 < ∑ i ∈ s, w i * regularizedCot (y * v i) := by
  obtain ⟨h1, h2⟩ := normalized_frequency_lower_bound s w v hy hyπ hpos hw hmass hv hmean
  exact h1.trans_le h2

end StiefelSpectral

theorem StiefelFinish.canonical_H4 : OMA.R_arxiv_2403_03782_R1.H4 := by
  intro d w a y hy hyπ hpos hw hm ha hav
  simpa only [Finset.sum_const_zero, Finset.mem_univ, forall_true_left, StiefelSpectral.regularizedCot]
    using StiefelSpectral.positive_cot_weighted Finset.univ w a hy hyπ hpos
      (fun i _ => hw i) hm (fun i _ => ha i) hav

namespace StiefelLoop

open StiefelKernel StiefelSupport StiefelRealComplex StiefelAssembly
open Matrix NormedSpace OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem single_bound [Fintype α] (e : α → ℝ)
    (hb : (∑ k, (max (e k) 0) ^ 2) = ∑ k, (max (-e k) 0) ^ 2)
    (ht : ∑ k, e k ^ 2 = 2) (i : α) : |e i| ≤ 1 := by
  have hs : (∑ k, (max (e k) 0) ^ 2) + (∑ k, (max (-e k) 0) ^ 2) = 2 := by
    rw [← Finset.sum_add_distrib, ← ht]
    apply Finset.sum_congr rfl
    intro k _
    rcases le_total (e k) 0 with h | h
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  have hmax (f : α → ℝ) (h : ∑ k, (max (f k) 0) ^ 2 = 1) : f i ≤ 1 := by
    have hi := Finset.single_le_sum (f := fun k => (max (f k) 0) ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
    have hfi := le_max_left (f i) 0
    nlinarith
  refine abs_le.mpr ⟨?_, hmax e (by linarith)⟩
  have h := hmax (fun i => -e i) (by linarith)
  linarith

/-- The rotation frequencies of a real skew matrix of canonical norm one are at most one. -/
theorem unit_diagonalization (A : Matrix ι ι ℝ) (hA : A.transpose = -A)
    (hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1) :
    ∃ (P : unitary (Matrix ι ι ℂ)) (e : ι → ℝ),
      star (P : Matrix ι ι ℂ) * complexify A =
        (diagonal fun i => (e i : ℂ) * Complex.I) * star (P : Matrix ι ι ℂ) ∧
      ∀ i, |e i| ≤ 1 := by
  let H := Complex.I • complexify A
  obtain ⟨hHerm, hsk, ht⟩ := real_unit_twist A hA hnorm
  let U := hHerm.eigenvectorUnitary
  let P : Matrix ι ι ℂ := U
  let Q := star P
  let d := hHerm.eigenvalues
  let D := diagonal fun i => (d i : ℂ)
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self U
  have hD : H = P * D * Q := hHerm.spectral_theorem
  have hQ : Q * H = D * Q := by rw [hD, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  refine ⟨U, fun i => -d i, ?_, ?_⟩
  · have hAc : complexify A = (-Complex.I) • H := by simp [H, smul_smul]
    have hdiag : (-Complex.I) • D = diagonal (fun i => ((-d i : ℝ) : ℂ) * Complex.I) := by
      rw [show D = diagonal (fun i => (d i : ℂ)) from rfl, ← Matrix.diagonal_smul]
      congr 1
      funext i
      simp [mul_comm]
    change Q * complexify A = _ * Q
    rw [hAc, Matrix.mul_smul, hQ, ← Matrix.smul_mul, hdiag]
  · intro i
    simpa only [abs_neg] using single_bound d (diagonal_balanced H P Q hsk hQP d hD)
      (diagonal_energy H P Q hQP d hD ht) i

/-- On a spectral interval of width less than one turn, an exponential can fix
each column of a rectangular matrix only when its generator kills that column. -/
theorem fixed_columns {κ : Type*} (X P Q : Matrix ι ι ℂ) (F : Matrix ι κ ℂ) (e : ι → ℝ)
    (hPQ : P * Q = 1) (hD : Q * X = diagonal (fun i => (e i : ℂ) * Complex.I) * Q)
    (he : ∀ i, |e i| < 2 * Real.pi) (hF : exp X * F = F) : X * F = 0 := by
  let d := fun i => (e i : ℂ) * Complex.I
  let Y := Q * F
  have hd : SemiconjBy Q X (diagonal d) := hD
  have hE : Q * exp X = exp (diagonal d) * Q := hd.exp_right.eq
  have hY : diagonal (exp d) * Y = Y := by
    rw [← Matrix.exp_diagonal]
    calc
      _ = (Q * exp X) * F := by
        exact (Matrix.mul_assoc _ _ _).symm.trans
          (congrArg (fun M : Matrix ι ι ℂ => M * F) hE.symm)
      _ = _ := by rw [Matrix.mul_assoc, hF]
  have hzero : diagonal d * Y = 0 := by
    ext i j
    simp only [Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases hi : e i = 0
    · simp [d, hi]
    have hExp : Complex.exp (d i) ≠ 1 := by
      have hhalf : e i / 2 ≠ 0 := div_ne_zero hi (by norm_num)
      have hπ : |e i / 2| < Real.pi := by
        rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)]
        linarith [he i]
      have hk := StiefelDifferential.exp_two_I_ne_one hhalf hπ
      convert hk using 2
      dsimp [d]
      push_cast
      ring
    have hy := congrArg (fun M : Matrix ι κ ℂ => M i j) hY
    change (diagonal (exp d) * Y) i j = Y i j at hy
    rw [Matrix.diagonal_mul, Pi.coe_exp, ← Complex.exp_eq_exp_ℂ] at hy
    have hp : (Complex.exp (d i) - 1) * Y i j = 0 := by linear_combination hy
    rw [(mul_eq_zero.mp hp).resolve_left (sub_ne_zero.mpr hExp), mul_zero]
  calc
    _ = P * (Q * X * F) := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hPQ, one_mul]
    _ = _ := by rw [hD, Matrix.mul_assoc]; change P * (diagonal d * Y) = _; rw [hzero, Matrix.mul_zero]

/-- A horizontal geodesic returning to the initial frame before length `2π`
has zero initial velocity. Only its position, not its final velocity, is specified. -/
theorem no_short_geodesic_loop {p k : ℕ} (v : TangentCoords p k) (hv : isTangent v)
    (hshort : speed v < 2 * Real.pi) (hloop : stiefelExp v = standardFrame p k) : v = 0 := by
  by_cases hzero : speed v = 0
  · exact (speed_eq_zero_iff v).1 hzero
  have ht : 0 < speed v := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hzero)
  let t := speed v
  let X := lift v
  let A := t⁻¹ • X
  have hsk : A.transpose = -A := by simp [A, X, Matrix.transpose_smul, lift_skew hv]
  have hnorm : (∑ i, ∑ j, A i j ^ 2) / 2 = 1 := by
    simp only [A, X, t, Matrix.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, lift_energy]
    field_simp [ht.ne']
  obtain ⟨P,e,hd,he⟩ := unit_diagonalization A hsk hnorm
  let Q := star (P : Matrix (Fin p ⊕ Fin k) (Fin p ⊕ Fin k) ℂ)
  have hPQ : (P : Matrix _ _ ℂ) * Q = 1 := Unitary.coe_mul_star_self P
  have hXA : X = t • A := by simp [A, t, smul_smul, ht.ne']
  have hCX : complexify X = (t : ℂ) • complexify A := by
    conv_lhs => rw [hXA]
    ext i j
    simp [complexify]
  have hds : (t : ℂ) • (diagonal fun i => (e i : ℂ) * Complex.I) =
      diagonal fun i => ((t * e i : ℝ) : ℂ) * Complex.I := by
    rw [← Matrix.diagonal_smul]
    congr 1
    funext i
    simp [mul_assoc]
  have hdX : Q * complexify X =
      (diagonal fun i => ((t * e i : ℝ) : ℂ) * Complex.I) * Q := by
    change star (P : Matrix _ _ ℂ) * complexify X = _
    rw [hCX, Matrix.mul_smul, hd, ← Matrix.smul_mul, hds]
  have hfreq (i) : |t * e i| < 2 * Real.pi := by
    rw [abs_mul, abs_of_pos ht]
    exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_left (he i) ht.le) hshort
  let F := (standardFrame p k).map Complex.ofReal
  have hloop' : exp (complexify X) * F = F := by
    rw [← complexify_exp]
    have hh := congrArg (fun M : Frame p k => M.map Complex.ofRealHom) hloop
    change (exp X * standardFrame p k).map Complex.ofRealHom = F at hh
    rw [Matrix.map_mul] at hh
    exact hh
  have hfixed := fixed_columns (complexify X) (P : Matrix _ _ ℂ) Q F
    (fun i => t * e i) hPQ hdX hfreq hloop'
  have hzero_col : X * standardFrame p k = 0 := by
    have hh : (X * standardFrame p k).map Complex.ofRealHom = 0 := by
      rw [Matrix.map_mul]
      exact hfixed
    ext i j
    exact Complex.ofReal_injective (congrArg (fun M : Matrix _ _ ℂ => M i j) hh)
  have hcol (i) (j) : X i (.inl j) = 0 := by
    simpa only [frame_column, Matrix.zero_apply] using
      congrArg (fun M : Frame p k => M i j) hzero_col
  apply Prod.ext
  · ext i j
    exact hcol (.inl i) j
  · ext i j
    exact hcol (.inr i) j

end StiefelLoop

/-! The radial Gauss identity for the actual matrix exponential, in all dimensions. -/

namespace StiefelRadial

open Matrix NormedSpace StiefelCoordinates StiefelMeasure StiefelSupport StiefelRealComplex
open scoped Matrix.Norms.Frobenius ComplexConjugate

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem unrestricted_diagonalizer (X : Matrix ι ι ℝ) (hX : X.transpose = -X) :
    ∃ (P : unitary (Matrix ι ι ℂ)) (d : ι → ℂ),
      star (P : Matrix ι ι ℂ) * complexify X = Matrix.diagonal d * star (P : Matrix ι ι ℂ) := by
  let S := Complex.I • complexify X
  have hentry (i j : ι) : X j i = -X i j := congrArg (fun M : Matrix ι ι ℝ => M i j) hX
  have hHerm : S.IsHermitian := by
    apply Matrix.IsHermitian.ext_iff.mpr
    intro i j
    simp [S, complexify, hentry i j, mul_comm]
  let U := hHerm.eigenvectorUnitary
  let P : Matrix ι ι ℂ := U
  let Q := star P
  let e := hHerm.eigenvalues
  let D := Matrix.diagonal fun k => (e k : ℂ)
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self U
  have hd : S = P * D * Q := hHerm.spectral_theorem
  have hQ : Q * S = D * Q := by rw [hd, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hQP, one_mul]
  refine ⟨U, fun k => -Complex.I * (e k : ℂ), ?_⟩
  have hAc : complexify X = (-Complex.I) • S := by simp [S, smul_smul]
  have hdiag : (-Complex.I) • D = Matrix.diagonal (fun i => -Complex.I * (e i : ℂ)) := by
    rw [show D = Matrix.diagonal (fun i => (e i : ℂ)) from rfl, ← Matrix.diagonal_smul]
    rfl
  change Q * complexify X = _ * Q
  rw [hAc, Matrix.mul_smul, hQ, ← Matrix.smul_mul, hdiag]

/-- The left-trivialized differential preserves the entire complex pairing against
its real skew base point. No skewness or norm bound is required for the variation. -/
theorem radial_complex_pairing (X : Matrix ι ι ℝ) (hX : X.transpose = -X) (M : Mat ι) :
    frobeniusInner (complexify X) (leftDiff (complexify X) M) = frobeniusInner (complexify X) M := by
  obtain ⟨U,d,hd⟩ := unrestricted_diagonalizer X hX
  let A := complexify X
  let P : Mat ι := U
  let Q := star P
  have hPQ : P * Q = 1 := Unitary.coe_mul_star_self U
  have hQP : Q * P = 1 := Unitary.coe_star_mul_self U
  have hA : A.transpose = -A := by
    ext i j
    have h := congrArg (fun Z : Matrix ι ι ℝ => Z i j) hX
    change X j i = -X i j at h
    simp [A, complexify, h]
  obtain ⟨hL,hR⟩ := congruence_unitary_identities U
  change frobeniusInner A (leftDiff A M) = frobeniusInner A M
  rw [← sandwich_frobeniusInner Q Q.transpose A (leftDiff A M) hL hR,
    ← sandwich_frobeniusInner Q Q.transpose A M hL hR, frobeniusInner_eq_sum, frobeniusInner_eq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [transformed_leftDiff A M P Q d hPQ hQP hA hd i j]
  by_cases hfreq : d i + d j = 0
  · simp [hfreq,g]
  · have h := congruence_commutator_entry A Q A d hA hd i j
    have hzero : (d i + d j) * (Q * A * Q.transpose) i j = 0 := by simpa using h.symm
    simp [(mul_eq_zero.mp hzero).resolve_left hfreq]

/-- Real Gauss radial identity in precisely the real matrix model of the Stiefel exponential. -/
theorem radial_gauss {p k : ℕ} (X H : StiefelKernel.Ambient p k) (hX : X.transpose = -X) :
    (∑ i, ∑ j, X i j * (StiefelKernel.leftDexp X H) i j) = ∑ i, ∑ j, X i j * H i j := by
  have h := congrArg Complex.re (radial_complex_pairing X hX (complexify H))
  change (frobeniusInner (complexify X) (exp (-complexify X) *
      (fderiv ℝ exp (complexify X)) (complexify H))).re = _ at h
  rw [← complexify_leftDexp X H hX] at h
  simpa only [complexify, frobeniusInner_ofReal_re] using h

end StiefelRadial

namespace StiefelDescent

open Matrix NormedSpace StiefelKernel StiefelAssembly OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius
open Filter Topology

variable {p k : ℕ}

noncomputable def pairing (X Y : Ambient p k) : ℝ := ∑ i, ∑ j, X i j * Y i j

private theorem pairing_trace (X Y : Ambient p k) : pairing X Y = (X.transpose * Y).trace := by
  simp only [pairing, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

private theorem radial_conjugate (X C : Ambient p k) (hX : X.transpose = -X) :
    pairing X ((exp X).transpose * C * exp X) = pairing X C := by
  let E := exp X
  have hOrth : E * E.transpose = 1 := by
    dsimp only [E]
    rw [← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right]
    simp
  have hcomm : E * X.transpose = X.transpose * E := by
    rw [hX, Matrix.mul_neg, Matrix.neg_mul]
    exact congrArg Neg.neg ((Commute.refl X).exp_right.eq.symm)
  rw [pairing_trace, pairing_trace]
  change (X.transpose * (E.transpose * C * E)).trace = _
  calc
    _ = (E * (X.transpose * (E.transpose * C))).trace := by
      rw [← Matrix.mul_assoc X.transpose _ E, Matrix.trace_mul_comm]
    _ = _ := by rw [← Matrix.mul_assoc E X.transpose, hcomm, Matrix.mul_assoc,
                      ← Matrix.mul_assoc E E.transpose, hOrth, one_mul]

/-- From the derivative equation on frame columns and the radial identity,
recover the derivative of squared length in the initial tangent coordinates. -/
theorem pairing_from_frame_derivative (v w : TangentCoords p k) (hv : isTangent v)
    (hw : isTangent w) (C : Ambient p k) (hC : C.transpose = -C)
    (hframe : (fderiv ℝ exp (lift v)) (lift w) * standardFrame p k =
      C * (exp (lift v) * standardFrame p k)) :
    pairing (lift v) (lift w) = pairing (lift v) C := by
  let X := lift v
  let H := lift w
  let E := exp X
  let K := E.transpose * C * E
  have hX : X.transpose = -X := lift_skew hv
  have hH : H.transpose = -H := lift_skew hw
  have hK : K.transpose = -K := by
    simp [K, Matrix.transpose_mul, hC, Matrix.mul_assoc]
  have hdelta : (leftDexp X H - K).transpose = -(leftDexp X H - K) := by
    rw [Matrix.transpose_sub, leftDexp_skew X H hX hH, hK]
    abel
  have hz : (leftDexp X H - K) * standardFrame p k = 0 := by
    rw [Matrix.sub_mul, sub_eq_zero]
    change (E.transpose * (fderiv ℝ exp X) H) * standardFrame p k =
      (E.transpose * C * E) * standardFrame p k
    rw [Matrix.mul_assoc, hframe]
    simp [E,X,Matrix.mul_assoc]
  obtain ⟨D, _, hD⟩ := (skew_annihilates_frame_iff _ hdelta).1 hz
  have hd : pairing X (leftDexp X H - K) = 0 := by
    rw [hD]
    exact (div_eq_zero_iff.mp (lift_vertical_pairing v D)).resolve_right (by norm_num)
  have hp : pairing X (leftDexp X H) = pairing X K := by
    simpa [pairing, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] using hd
  exact (StiefelRadial.radial_gauss X H hX).symm.trans (hp.trans (radial_conjugate X C hX))

noncomputable def liftCLM (p k : ℕ) : TangentCoords p k →L[ℝ] Ambient p k :=
  LinearMap.toContinuousLinearMap
    { toFun := lift
      map_add' := fun a b => by simpa only [one_smul] using lift_line a b 1
      map_smul' := fun s a => lift_smul s a }

noncomputable def evalCLM (i j : Fin p ⊕ Fin k) : Ambient p k →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M => M i j
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }

theorem branch_speedSq (a : ℝ → TangentCoords p k) (w : TangentCoords p k)
    (ha : HasDerivAt a w 0) :
    HasDerivAt (fun t => speed (a t) ^ 2) (pairing (lift (a 0)) (lift w)) 0 := by
  have hA := (liftCLM p k).hasFDerivAt.comp_hasDerivAt 0 ha
  have hentry (i j) : HasDerivAt (fun t => lift (a t) i j) (lift w i j) 0 :=
    (evalCLM i j).hasFDerivAt.comp_hasDerivAt 0 hA
  have hs := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hentry i j).pow 2))
  have hs' := hs.div_const 2
  convert hs' using 1 <;> try rfl
  · funext t
    change speed (a t) ^ 2 = (∑ i, ∑ j, lift (a t) i j ^ 2) / 2
    rw [lift_energy]
    ring
  · simp only [pairing, Nat.cast_ofNat, pow_one, mul_assoc, ← Finset.mul_sum, Nat.reduceSub]
    ring

theorem branch_endpoint_speedSq (a : ℝ → TangentCoords p k) (w : TangentCoords p k)
    (C : Ambient p k) (hC : C.transpose = -C)
    (ha : HasDerivAt a w 0) (hTan : ∀ᶠ t in 𝓝 0, isTangent (a t))
    (hEq : ∀ᶠ t in 𝓝 0, stiefelExp (a t) = exp (t • C) * stiefelExp (a 0)) :
    HasDerivAt (fun t => speed (a t) ^ 2) (pairing (lift (a 0)) C) 0 := by
  have hA : HasDerivAt (fun t => lift (a t)) (lift w) 0 :=
    (liftCLM p k).hasFDerivAt.comp_hasDerivAt 0 ha
  let tr : Ambient p k →L[ℝ] Ambient p k := LinearMap.toContinuousLinearMap
    {toFun := Matrix.transpose, map_add' := by intros; rfl, map_smul' := by intros; rfl}
  have hTr : HasDerivAt (fun t => (lift (a t)).transpose) (lift w).transpose 0 :=
    tr.hasFDerivAt.comp_hasDerivAt 0 hA
  have hNeg : HasDerivAt (fun t => -lift (a t)) (-(lift w)) 0 := hA.neg
  have heTr : (fun t => -lift (a t)) =ᶠ[𝓝 0] (fun t => (lift (a t)).transpose) := by
    filter_upwards [hTan] with t ht using (lift_skew ht).symm
  have hwTr := (hTr.congr_of_eventuallyEq heTr).unique hNeg
  have hw : isTangent w := congrArg Matrix.toBlocks₁₁ hwTr
  have hv : isTangent (a 0) := hTan.self_of_nhds
  let d := (fderiv ℝ exp (lift (a 0))) (lift w)
  have hExp : HasDerivAt (fun t => exp (lift (a t))) d 0 :=
    (exp_analytic (𝕂 := ℝ) (lift (a 0))).differentiableAt.hasFDerivAt.comp_hasDerivAt 0 hA
  let right (F : Frame p k) := (mulRightLinearMap (Fin p ⊕ Fin k) ℝ F).toContinuousLinearMap
  have hE : HasDerivAt (fun t => stiefelExp (a t)) (d * standardFrame p k) 0 :=
    (right (standardFrame p k)).hasFDerivAt.comp_hasDerivAt 0 hExp
  have hCexp : HasDerivAt (fun t : ℝ => exp (t • C)) C 0 := by
    convert hasDerivAt_exp_smul_const C (0:ℝ) using 1 <;> first | rfl | simp
  have hR : HasDerivAt (fun t : ℝ => exp (t • C) * stiefelExp (a 0)) (C * stiefelExp (a 0)) 0 :=
    (right (stiefelExp (a 0))).hasFDerivAt.comp_hasDerivAt 0 hCexp
  have hframe := (hE.congr_of_eventuallyEq (hEq.mono fun _ h => h.symm)).unique hR
  rw [← pairing_from_frame_derivative (a 0) w hv hw C hC hframe]
  exact branch_speedSq a w ha

theorem antipodal_collision_zero (v : TangentCoords p k) (hv : isTangent v)
    (hπ : speed v < Real.pi) (hF : stiefelExp v = stiefelExp (-v)) : v = 0 := by
  let X := lift v
  let E := standardFrame p k
  have hn : lift (-v) = -X := by simpa only [neg_one_smul] using lift_smul (-1) v
  change exp X * E = exp (lift (-v)) * E at hF
  rw [hn] at hF
  have h2 : exp (X + X) * E = E := by
    rw [Matrix.exp_add_of_commute X X (Commute.refl _), Matrix.mul_assoc, hF,
      ← Matrix.mul_assoc, ← Matrix.exp_add_of_commute X (-X) (Commute.refl X).neg_right]
    simp
  have hLift : lift (v + v) = X + X := by simpa only [one_smul] using lift_line v v 1
  have hspeed : speed (v+v) = 2 * speed v := by
    have ha := lift_energy (v+v)
    rw [hLift] at ha
    have he (i j) : (X + X) i j ^ 2 = 4 * X i j ^ 2 := by simp [Matrix.add_apply]; ring
    simp only [he, ← Finset.mul_sum, X, lift_energy] at ha
    nlinarith [Real.sqrt_nonneg ((∑ i, ∑ j, ((v+v).1 i j)^2) / 2 +
        ∑ i, ∑ j, ((v+v).2 i j)^2), show 0 ≤ speed v from Real.sqrt_nonneg _,
      show 0 ≤ speed (v+v) from Real.sqrt_nonneg _]
  have hv2 : isTangent (v+v) := by
    change (v.1 + v.1).transpose = -(v.1 + v.1)
    change v.1.transpose = -v.1 at hv
    simp [Matrix.transpose_add, hv]
  have hvzero := StiefelLoop.no_short_geodesic_loop (v+v) hv2 (by rw [hspeed]; linarith)
    (show stiefelExp (v+v) = E by change exp (lift (v+v)) * E = E; rwa [hLift])
  have h2v : (2:ℝ) • v = 0 := by simpa [two_smul] using hvzero
  exact (smul_eq_zero.mp h2v).resolve_left (by norm_num)

private theorem pairing_self_pos (X : Ambient p k) (hX : X ≠ 0) : 0 < pairing X X := by
  classical
  obtain ⟨i,j,hij⟩ : ∃ i j, X i j ≠ 0 := by
    by_contra! h
    exact hX (by ext i j; exact h i j)
  have h₁ : X i j * X i j ≤ ∑ l, X i l * X i l :=
    Finset.single_le_sum (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)
  have h₂ : (∑ l, X i l * X i l) ≤ pairing X X :=
    Finset.single_le_sum (fun _ _ => Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)) (Finset.mem_univ i)
  exact (mul_self_pos.mpr hij).trans_le (h₁.trans h₂)

private theorem descent_polarization (X Y : Ambient p k) :
    2 * pairing X (-(X+Y)) =
      pairing Y Y - pairing X X - pairing (X+Y) (X+Y) := by
  unfold pairing
  simp only [Matrix.add_apply, Matrix.neg_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  exact Finset.sum_congr rfl fun j _ => by ring

private theorem self_energy (v : TangentCoords p k) :
    pairing (lift v) (lift v) = 2 * speed v ^ 2 := by
  simpa only [pairing, ← sq] using lift_energy v

/-- At an endpoint collision, the same skew matrix generates strict first-order
descent for either initial velocity which attains the larger squared speed. -/
theorem collision_generator (a b : TangentCoords p k) (ha : isTangent a) (hb : isTangent b)
    (hab : a ≠ b) (he : stiefelExp a = stiefelExp b) (hπ : speed a < Real.pi) :
    ∃ C : Ambient p k, C.transpose = -C ∧
      (speed b ^ 2 ≤ speed a ^ 2 → pairing (lift a) C < 0) ∧
      (speed a ^ 2 ≤ speed b ^ 2 → pairing (lift b) C < 0) := by
  let X := lift a
  let Y := lift b
  have hne : X+Y ≠ 0 := by
    intro hz
    have hY : Y = -X := by rw [add_comm] at hz; exact eq_neg_of_add_eq_zero_left hz
    have hba : b = -a := by
      apply lift_injective
      have h := lift_smul (-1) a
      simpa only [neg_one_smul] using hY.trans (by simpa only [neg_one_smul] using h.symm)
    have hzero := antipodal_collision_zero a ha hπ (by rwa [← hba])
    exact hab (by simp [hba,hzero])
  have hp := pairing_self_pos (X+Y) hne
  have hneg {L R : Ambient p k} (hpos : 0 < pairing (L+R) (L+R))
      (hle : pairing R R ≤ pairing L L) : pairing L (-(L+R)) < 0 := by
    linarith [descent_polarization L R]
  refine ⟨-(X+Y), ?_, ?_, ?_⟩
  · simp [X,Y, Matrix.transpose_add, lift_skew ha, lift_skew hb, add_comm]
  · intro hh
    exact hneg hp (by dsimp [X,Y]; rw [self_energy,self_energy]; linarith)
  · intro hh
    rw [add_comm X Y]
    apply hneg (L := Y) (R := X) (by rwa [add_comm Y X])
    dsimp only [X,Y]
    rw [self_energy,self_energy]
    linarith

end StiefelDescent

namespace StiefelFirstCollision
open Set Filter Topology

/-- Compactness turns local injectivity into a distinct pair of least maximal
energy among the collisions, even though the diagonal itself is excluded. -/
theorem least_collision {K F : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace F] [T2Space F] (f : K → F) (hf : Continuous f)
    (e : K → ℝ) (he : Continuous e)
    (hloc : ∀ a : K, ∃ U : Set K, IsOpen U ∧ a ∈ U ∧ InjOn f U)
    (hne : ∃ a b : K, a ≠ b ∧ f a = f b) :
    ∃ a b : K, a ≠ b ∧ f a = f b ∧
      ∀ c d : K, c ≠ d → f c = f d → max (e a) (e b) ≤ max (e c) (e d) := by
  let S : Set (K × K) := {z | z.1 ≠ z.2 ∧ f z.1 = f z.2}
  have hc : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    rintro ⟨a,b⟩ hn
    by_cases hab : a = b
    · subst b
      obtain ⟨U, hop, hu, hI⟩ := hloc a
      refine ⟨U ×ˢ U, ?_, hop.prod hop, hu, hu⟩
      intro z hz h
      exact h.1 (hI hz.1 hz.2 h.2)
    · have hne' : f a ≠ f b := fun heq => hn ⟨hab,heq⟩
      let V : Set (K × K) := {z | f z.1 ≠ f z.2}
      refine ⟨V, fun _ hz h => hz h.2, ?_, hne'⟩
      exact (isClosed_eq (hf.comp continuous_fst) (hf.comp continuous_snd)).isOpen_compl
  obtain ⟨a,b,hab,heq⟩ := hne
  have hS : S.Nonempty := ⟨(a,b),hab,heq⟩
  obtain ⟨z,hz,hmin⟩ := hc.isCompact.exists_isMinOn hS
    (((he.comp continuous_fst).max (he.comp continuous_snd)).continuousOn)
  exact ⟨z.1,z.2,hz.1,hz.2,fun c d hcd hfc => hmin (show (c,d) ∈ S from ⟨hcd,hfc⟩)⟩


open OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem continuous_speed : Continuous (@speed p k) := by
  unfold speed
  fun_prop

theorem continuous_stiefelExp : Continuous (@stiefelExp p k) := by
  unfold stiefelExp
  fun_prop (disch := aesop)

def closedTangentBall (p k : ℕ) (r : ℝ) : Set (TangentCoords p k) :=
  {v | isTangent v ∧ speed v ≤ r}

private theorem entry_le_energy {m n : ℕ} (D : Matrix (Fin m) (Fin n) ℝ) (i : Fin m) (j : Fin n) :
    D i j ^ 2 ≤ ∑ a, ∑ b, D a b ^ 2 :=
  (Finset.single_le_sum (fun b _ => sq_nonneg (D i b)) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (fun a _ => Finset.sum_nonneg (fun b _ => sq_nonneg (D a b))) (Finset.mem_univ i))

theorem compact_closedTangentBall (r : ℝ) : IsCompact (closedTangentBall p k r) := by
  have hcl : IsClosed (closedTangentBall p k r) := by
    apply IsClosed.inter
    · change IsClosed {v : TangentCoords p k | v.1.transpose = -v.1}
      apply isClosed_eq <;> fun_prop
    · exact isClosed_le continuous_speed continuous_const
  let K := 2 * (r^2+1)
  let block (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℝ) :=
    Set.univ.pi fun _ => Set.univ.pi fun _ => Set.Icc (-K) K
  have hbox (m n : ℕ) : IsCompact (block m n) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : closedTangentBall p k r ⊆ (block p p) ×ˢ (block k p) := by
    intro v hv
    obtain ⟨_,hr⟩ := hv
    have hA : 0 ≤ ∑ i, ∑ j, v.1 i j ^ 2 := by positivity
    have hB : 0 ≤ ∑ i, ∑ j, v.2 i j ^ 2 := by positivity
    have hsp : 0 ≤ speed v := Real.sqrt_nonneg _
    have hsq : speed v ^ 2 = _ := Real.sq_sqrt (by positivity :
      0 ≤ (∑ i, ∑ j, v.1 i j ^ 2) / 2 + ∑ i, ∑ j, v.2 i j ^ 2)
    have hsr : speed v ^ 2 ≤ r ^ 2 := pow_le_pow_left₀ hsp hr 2
    have hAB (a : ℝ) (ha : a ^ 2 ≤ 2*r^2) : -K ≤ a ∧ a ≤ K := by
      dsimp [K]
      constructor <;> nlinarith [sq_nonneg (a+1),sq_nonneg (a-1),sq_nonneg r]
    have hAA (i j) := hAB (v.1 i j) (by nlinarith [entry_le_energy v.1 i j])
    have hBB (i j) := hAB (v.2 i j) (by nlinarith [entry_le_energy v.2 i j])
    exact ⟨fun i _ j _ => hAA i j, fun i _ j _ => hBB i j⟩
  exact ((hbox p p).prod (hbox k p)).of_isClosed_subset hcl hsub


/-- On a regular open tangent ball, any collision would give a least collision
inside a smaller compact ball. Strict descent rules it out. -/
theorem injective_of_local_descent (r : ℝ)
    (hloc : ∀ v ∈ tangentBall p k r, ∃ U : Set (TangentCoords p k),
      IsOpen U ∧ v ∈ U ∧ Set.InjOn stiefelExp (U ∩ {z | isTangent z}))
    (hdes : ∀ a ∈ tangentBall p k r, ∀ b ∈ tangentBall p k r,
      a ≠ b → stiefelExp a = stiefelExp b →
      ∃ c d : TangentCoords p k, isTangent c ∧ isTangent d ∧
        c ≠ d ∧ stiefelExp c = stiefelExp d ∧
        max (speed c) (speed d) < max (speed a) (speed b)) :
    Set.InjOn stiefelExp (tangentBall p k r) := by
  intro a ha b hb hab
  by_contra hne
  let R := max (speed a) (speed b)
  have hR : R < r := max_lt ha.2 hb.2
  let K := closedTangentBall p k R
  have hc : IsCompact K := compact_closedTangentBall R
  let : CompactSpace K := isCompact_iff_compactSpace.mp hc
  have hin (z : K) : z.val ∈ tangentBall p k r := ⟨z.property.1, z.property.2.trans_lt hR⟩
  let F (z : K) := stiefelExp z.val
  let E (z : K) := speed z.val
  have hF : Continuous F := continuous_stiefelExp.comp continuous_subtype_val
  have hE : Continuous E := continuous_speed.comp continuous_subtype_val
  have hlocal (z : K) : ∃ U : Set K, IsOpen U ∧ z ∈ U ∧ InjOn F U := by
    obtain ⟨U,ho,hz,hI⟩ := hloc z.val (hin z)
    refine ⟨Subtype.val ⁻¹' U, ho.preimage continuous_subtype_val, hz, ?_⟩
    intro u hu v hv h
    exact Subtype.ext (hI ⟨hu,u.property.1⟩ ⟨hv,v.property.1⟩ h)
  have hnon : ∃ A B : K, A ≠ B ∧ F A = F B := by
    refine ⟨⟨a,ha.1,le_max_left _ _⟩,⟨b,hb.1,le_max_right _ _⟩,?_,hab⟩
    exact fun h => hne (congrArg Subtype.val h)
  obtain ⟨A,B,hAB,hval,hmin⟩ := least_collision F hF E hE hlocal hnon
  obtain ⟨c,d,hcT,hdT,hcd,hfc,hlt⟩ :=
    hdes A.val (hin A) B.val (hin B) (fun h => hAB (Subtype.ext h)) hval
  have hMR : max (speed A.val) (speed B.val) ≤ R := max_le A.property.2 B.property.2
  have hcdR := hlt.le.trans hMR
  let C : K := ⟨c,hcT,(le_max_left _ _).trans hcdR⟩
  let D : K := ⟨d,hdT,(le_max_right _ _).trans hcdR⟩
  exact (not_lt_of_ge (hmin C D (fun h => hcd (congrArg Subtype.val h)) hfc)) hlt


private theorem eventually_below_energy {u : ℝ → ℝ} {d M : ℝ}
    (hd : HasDerivAt u d 0) (hM : u 0 ≤ M) (hneg : u 0 = M → d < 0) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), u t < M := by
  rcases hM.lt_or_eq with hlt | heq
  · exact (hd.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).eventually_lt_const hlt
  · have h := hd.tendsto_slope_zero_right.eventually_lt_const (hneg heq)
    filter_upwards [h, self_mem_nhdsWithin] with t hs ht
    have ht' : 0 < t := ht
    simp only [zero_add, smul_eq_mul] at hs
    by_contra! hge
    exact (not_lt_of_ge (mul_nonneg (inv_pos.mpr ht').le (by linarith [hge] : 0 ≤ u t - u 0))) hs

/-- Local branches moving the same frame produce a strictly smaller collision
when every branch attaining the larger speed has negative energy derivative. -/
theorem smaller_collision_of_branches {a b : ℝ → TangentCoords p k} {da db : ℝ}
    (ha : ContinuousAt a 0) (hb : ContinuousAt b 0) (hne : a 0 ≠ b 0)
    (hta : ∀ᶠ t in 𝓝 (0:ℝ), isTangent (a t))
    (htb : ∀ᶠ t in 𝓝 (0:ℝ), isTangent (b t))
    (hF : ∀ᶠ t in 𝓝 (0:ℝ), stiefelExp (a t) = stiefelExp (b t))
    (hda : HasDerivAt (fun t => speed (a t)^2) da 0)
    (hdb : HasDerivAt (fun t => speed (b t)^2) db 0)
    (hna : speed (b 0) ≤ speed (a 0) → da < 0)
    (hnb : speed (a 0) ≤ speed (b 0) → db < 0) :
    ∃ c d : TangentCoords p k, isTangent c ∧ isTangent d ∧
      c ≠ d ∧ stiefelExp c = stiefelExp d ∧
      max (speed c) (speed d) < max (speed (a 0)) (speed (b 0)) := by
  let M := max (speed (a 0)) (speed (b 0))
  have ha0 : 0 ≤ speed (a 0) := Real.sqrt_nonneg _
  have hb0 : 0 ≤ speed (b 0) := Real.sqrt_nonneg _
  have hM : 0 ≤ M := ha0.trans (le_max_left _ _)
  have haM : speed (a 0) ≤ M := le_max_left _ _
  have hbM : speed (b 0) ≤ M := le_max_right _ _
  have hLA := eventually_below_energy hda (pow_le_pow_left₀ ha0 haM 2)
    (fun he => hna (by nlinarith))
  have hLB := eventually_below_energy hdb (pow_le_pow_left₀ hb0 hbM 2)
    (fun he => hnb (by nlinarith))
  have hdistinct : ∀ᶠ t in 𝓝 (0:ℝ), a t ≠ b t := by
    have hopen : IsOpen {z : TangentCoords p k × TangentCoords p k | z.1 ≠ z.2} :=
      (isClosed_eq continuous_fst continuous_snd).isOpen_compl
    exact (ha.prodMk hb).tendsto (hopen.mem_nhds hne)
  have hjoint : ∀ᶠ t in 𝓝[>] (0:ℝ), isTangent (a t) ∧ isTangent (b t) ∧
      a t ≠ b t ∧ stiefelExp (a t) = stiefelExp (b t) ∧
      max (speed (a t)) (speed (b t)) < M := by
    filter_upwards [hta.filter_mono nhdsWithin_le_nhds, htb.filter_mono nhdsWithin_le_nhds,
      hF.filter_mono nhdsWithin_le_nhds, hdistinct.filter_mono nhdsWithin_le_nhds,
      hLA,hLB] with t ht1 ht2 he hn h1 h2
    have hac : speed (a t) < M := by nlinarith [show 0 ≤ speed (a t) from Real.sqrt_nonneg _]
    have hbc : speed (b t) < M := by nlinarith [show 0 ≤ speed (b t) from Real.sqrt_nonneg _]
    exact ⟨ht1,ht2,hn,he,max_lt hac hbc⟩
  obtain ⟨t,ht⟩ := hjoint.exists
  exact ⟨a t,b t,ht⟩

end StiefelFirstCollision

namespace StiefelChart
open Matrix NormedSpace StiefelKernel OMA.S_arxiv_2403_03782
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

noncomputable def tang (z : TangentCoords p k) : TangentCoords p k :=
  ((1 / 2 : ℝ) • (z.1 - z.1.transpose), z.2)

noncomputable def sym (z : TangentCoords p k) : Matrix (Fin p) (Fin p) ℝ :=
  (1 / 2 : ℝ) • (z.1 + z.1.transpose)

theorem isTangent_tang (z : TangentCoords p k) : isTangent (tang z) := by
  change ((1 / 2 : ℝ) • (z.1-z.1.transpose)).transpose = _
  simp [tang, Matrix.transpose_smul, Matrix.transpose_sub]
  module

theorem sym_transpose (z : TangentCoords p k) : (sym z).transpose = sym z := by
  simp [sym, Matrix.transpose_smul, Matrix.transpose_add, add_comm]

theorem tang_of_tangent {z : TangentCoords p k} (hz : isTangent z) : tang z = z := by
  change z.1.transpose = -z.1 at hz
  apply Prod.ext
  · change (1 / 2 : ℝ) • (z.1 - z.1.transpose) = z.1
    rw [hz]
    module
  · rfl

theorem sym_of_tangent {z : TangentCoords p k} (hz : isTangent z) : sym z = 0 := by
  change z.1.transpose = -z.1 at hz
  simp [sym,hz]

theorem recover {z : TangentCoords p k} (ht : tang z = 0) (hs : sym z = 0) : z = 0 := by
  obtain ⟨a,b⟩ := z
  have h₁ := congrArg Prod.fst ht
  have h₂ := congrArg Prod.snd ht
  apply Prod.ext
  · change (1 / 2 : ℝ) • (a - a.transpose) = 0 at h₁
    change (1 / 2 : ℝ) • (a + a.transpose) = 0 at hs
    change a = 0
    linear_combination (norm := module) h₁ + hs
  · exact h₂

noncomputable def sqTang (p k : ℕ) : TangentCoords p k →L[ℝ] Ambient p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => lift (tang z)
      map_add' := by
        intro v w
        ext (i|i) (j|j) <;> simp [lift,tang] <;> ring
      map_smul' := by
        intro t w
        ext (i|i) (j|j) <;> simp [lift,tang]
        ring }

noncomputable def sqSym (p k : ℕ) : TangentCoords p k →L[ℝ] Ambient p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => fromBlocks (sym z) 0 0 0
      map_add' := by
        intro v w
        ext (i|i) (j|j) <;> simp [sym]
        ring
      map_smul' := by
        intro t w
        ext (i|i) (j|j) <;> simp [sym]
        ring }

noncomputable def projFrame (p k : ℕ) : Ambient p k →L[ℝ] Frame p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Z => Z * standardFrame p k
      map_add' := fun X Y => Matrix.add_mul X Y _
      map_smul' := fun t X => Matrix.smul_mul t X _ }

noncomputable def extend (z : TangentCoords p k) : Frame p k :=
  projFrame p k (exp (sqTang p k z) * (1 + sqSym p k z))

theorem extend_eq {z : TangentCoords p k} (hz : isTangent z) : extend z = stiefelExp z := by
  change (exp (lift (tang z)) * (1 + fromBlocks (sym z) 0 0 0)) * standardFrame p k = _
  simp [tang_of_tangent hz,sym_of_tangent hz,stiefelExp,lift]

theorem extend_smooth (p k : ℕ) : ContDiff ℝ 1 (@extend p k) := by
  have hex (a : Ambient p k) : AnalyticAt ℝ exp a := exp_analytic a
  have hag : ContDiff ℝ 1 (exp : Ambient p k → Ambient p k) :=
    contDiff_iff_contDiffAt.mpr fun a => (hex a).contDiffAt
  exact (projFrame p k).contDiff.comp ((hag.comp (sqTang p k).contDiff).mul
    (contDiff_const.add (sqSym p k).contDiff))

private theorem line_general {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : E) : HasDerivAt (fun t : ℝ => a + t • b) b 0 := by
  convert (hasDerivAt_const (0:ℝ) a).add ((hasDerivAt_id (0:ℝ)).smul_const b)
    using 1 <;> first | rfl | simp

private theorem exp_at_tangent (v w : TangentCoords p k) :
    HasDerivAt (fun s : ℝ => stiefelExp (v + s • w))
      (((fderiv ℝ exp (lift v)) (lift w)) * standardFrame p k) 0 := by
  have h := (exp_analytic (𝕂:=ℝ) (lift v)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 (line_general (lift v) (lift w)) (by simp)
  have hp := (projFrame p k).hasFDerivAt.comp_hasDerivAt 0 h
  change HasDerivAt (fun s : ℝ => exp (lift v+s•lift w)*standardFrame p k) _ 0 at hp
  have eqf : (fun s : ℝ => stiefelExp (v+s•w)) =
    (fun s : ℝ => exp (lift v+s•lift w)*standardFrame p k) := by
    ext1 s
    change exp (lift (v + s • w)) * standardFrame p k = _
    rw [lift_line]
  rw [eqf]
  exact hp

theorem regular_kernel {v w : TangentCoords p k} (hreg : ¬singular v) (hw : isTangent w)
    (hz : ((fderiv ℝ exp (lift v)) (lift w)) * standardFrame p k = 0) : w=0 := by
  by_contra hn
  exact hreg ⟨w,hw,hn,hz ▸ exp_at_tangent v w⟩

theorem extend_deriv {v : TangentCoords p k} (hv : isTangent v) (w : TangentCoords p k) :
    (fderiv ℝ extend v) w =
      (((fderiv ℝ exp (lift v)) (lift (tang w))) + exp (lift v) * sqSym p k w)
        * standardFrame p k := by
  let X := sqTang p k
  let N := sqSym p k
  have hX : X v = lift v := by change lift (tang v) = _; rw [tang_of_tangent hv]
  have hN : N v = 0 := by change fromBlocks (sym v) 0 0 0 = _; simp [sym_of_tangent hv]
  have line := line_general v w
  have dh := X.hasFDerivAt.comp_hasDerivAt 0 line
  have dN := N.hasFDerivAt.comp_hasDerivAt 0 line
  have de := (exp_analytic (𝕂:=ℝ) (X v)).differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq
    0 dh (by simp)
  have dsecond := (hasDerivAt_const (0:ℝ) (1 : Ambient p k)).add dN
  have dp := (projFrame p k).hasFDerivAt.comp_hasDerivAt 0 (de.mul dsecond)
  have dg := ((extend_smooth p k).differentiable (by norm_num) v).hasFDerivAt.comp_hasDerivAt_of_eq
    0 line (by simp)
  have huniq := dg.unique dp
  simp [Function.comp_apply, Pi.add_apply, hX, hN] at huniq
  exact huniq

/-- The extension has an injective derivative precisely where the original
exponential has no zero tangential derivative. -/
theorem extend_derivative_injective {v : TangentCoords p k} (hv : isTangent v)
    (hr : ¬ singular v) : Function.Injective (fderiv ℝ extend v) := by
  apply LinearMap.ker_eq_bot.mp
  rw [LinearMap.ker_eq_bot']
  intro w hw
  let X := lift v
  let H := lift (tang w)
  let D := (fderiv ℝ exp X) H
  let L := leftDexp X H
  have hX : X.transpose = -X := lift_skew hv
  have hL : L.transpose = -L := leftDexp_skew X H hX (lift_skew (isTangent_tang w))
  have horth : (exp X).transpose * exp X = 1 := by
    rw [← Matrix.exp_transpose, hX, ← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left]
    simp
  have h0 : (D + exp X * sqSym p k w) * standardFrame p k = 0 := by
    change (fderiv ℝ extend v) w = 0 at hw
    simpa only [extend_deriv hv w] using hw
  have hgram : (L + sqSym p k w) * standardFrame p k = 0 := by
    have t := congrArg (fun F : Frame p k => (exp X).transpose * F) h0
    change ((exp X).transpose * D + sqSym p k w) * standardFrame p k = 0
    simpa only [← Matrix.mul_assoc, Matrix.mul_add, horth, Matrix.one_mul, Matrix.mul_zero] using t
  have hz (i j : Fin p) : L (.inl i) (.inl j) + sym w i j = 0 := by
    have t := congrArg (fun F : Frame p k => F (.inl i) j) hgram
    rw [frame_column] at t
    exact t
  have hsym : sym w = 0 := by
    ext i j
    have h₁ := congrArg (fun M : Ambient p k => M (.inl i) (.inl j)) hL
    have h₂ := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => M i j) (sym_transpose w)
    change L (.inl j) (.inl i) = -L (.inl i) (.inl j) at h₁
    change sym w j i = sym w i j at h₂
    change sym w i j = 0
    linarith [hz i j,hz j i]
  have hbig : sqSym p k w = 0 := by change fromBlocks (sym w) 0 0 0 = _; simp [hsym]
  rw [hbig, Matrix.mul_zero, add_zero] at h0
  exact recover (regular_kernel hr (isTangent_tang w) h0) hsym

theorem regular_strict_equivalence {v : TangentCoords p k} (hv : isTangent v) (hr : ¬ singular v) :
    ∃ A : TangentCoords p k ≃L[ℝ] Frame p k,
      HasStrictFDerivAt extend (A : TangentCoords p k →L[ℝ] Frame p k) v := by
  let L := fderiv ℝ (@extend p k) v
  have hinj : Function.Injective L := extend_derivative_injective hv hr
  have hdim : Module.finrank ℝ (TangentCoords p k) = Module.finrank ℝ (Frame p k) := by
    simp [TangentCoords, Frame, Module.finrank_prod, Module.finrank_matrix, add_mul]
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := L.toLinearMap)).mp hinj
  let E : TangentCoords p k ≃L[ℝ] Frame p k := ContinuousLinearEquiv.ofBijective L
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)
  have hdiff := (extend_smooth p k).contDiffAt (x:=v)
  have hD : HasFDerivAt extend (E : TangentCoords p k →L[ℝ] Frame p k) v := by
    change HasFDerivAt extend (fderiv ℝ extend v) v
    exact (hdiff.differentiableAt (by norm_num)).hasFDerivAt
  exact ⟨E,hdiff.hasStrictFDerivAt' hD (by norm_num)⟩

theorem extend_local_chart {v : TangentCoords p k} (hv : isTangent v) (hr : ¬ singular v) :
    ∃ e : OpenPartialHomeomorph (TangentCoords p k) (Frame p k),
      (e : TangentCoords p k → Frame p k) = extend ∧ v ∈ e.source := by
  obtain ⟨A,hA⟩ := regular_strict_equivalence hv hr
  exact ⟨hA.toOpenPartialHomeomorph extend,rfl,hA.mem_toOpenPartialHomeomorph_source⟩

theorem regular_local_inj {v : TangentCoords p k} (hv : isTangent v) (hr : ¬ singular v) :
    ∃ U : Set (TangentCoords p k), IsOpen U ∧ v ∈ U ∧
      Set.InjOn stiefelExp (U ∩ {z | isTangent z}) := by
  obtain ⟨e,he,hv'⟩ := extend_local_chart hv hr
  refine ⟨e.source,e.open_source,hv',?_⟩
  intro z hz w hw h
  apply e.injOn hz.1 hw.1
  rwa [he, extend_eq hz.2, extend_eq hw.2]

end StiefelChart

namespace StiefelBranches

open Matrix NormedSpace StiefelKernel StiefelChart OMA.S_arxiv_2403_03782
open Filter Topology
open scoped Matrix.Norms.Frobenius

variable {p k : ℕ}

theorem extend_factor (z : TangentCoords p k) :
    extend z = stiefelExp (tang z) * (1 + sym z) := by
  change (exp (lift (tang z)) * (1 + fromBlocks (sym z) 0 0 0)) * standardFrame p k =
        (exp (lift (tang z)) * standardFrame p k) * (1 + sym z)
  simp only [Matrix.mul_assoc]
  congr 1
  ext (i|i) j
  · simp [Matrix.mul_apply, standardFrame, Matrix.one_apply]
  · simp [Matrix.mul_apply, standardFrame, Matrix.one_apply]

theorem standard_gram : (standardFrame p k).transpose * standardFrame p k = 1 := by
  ext i j
  simp [Matrix.mul_apply, standardFrame, Matrix.one_apply, eq_comm]

private theorem exp_gram (X : Ambient p k) (hX : X.transpose = -X) :
    (exp X).transpose * exp X = 1 := by
  rw [← Matrix.exp_transpose,hX, ← Matrix.exp_add_of_commute (-X) X (Commute.refl X).neg_left]
  simp

theorem stiefel_gram (v : TangentCoords p k) (hv : isTangent v) :
    (stiefelExp v).transpose * stiefelExp v = 1 := by
  change (exp (lift v) * standardFrame p k).transpose * (exp (lift v) * standardFrame p k) = _
  rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (exp (lift v)).transpose,
    exp_gram _ (lift_skew hv), Matrix.one_mul, standard_gram]

private theorem gram_factor (z : TangentCoords p k) :
    (extend z).transpose * extend z = (1 + sym z) * (1 + sym z) := by
  rw [extend_factor, Matrix.transpose_mul, Matrix.mul_assoc,
    ← Matrix.mul_assoc (stiefelExp (tang z)).transpose, stiefel_gram _ (isTangent_tang _),
    one_mul, Matrix.transpose_add, Matrix.transpose_one, sym_transpose]

/-- An orthogonal value of the extended chart near a tangent base point has
zero normal coordinate. The second component of the square root of the Gram
matrix is excluded by invertibility of 2I+S near 2I. -/
theorem tangent_of_gram_near (v : TangentCoords p k) (hv : isTangent v) :
    ∀ᶠ z in 𝓝 v, (extend z).transpose * extend z = 1 → isTangent z := by
  let T : TangentCoords p k → Matrix (Fin p) (Fin p) ℝ := fun z => 1 + 1 + sym z
  have hc : Continuous (fun z => (T z).det) := by
    dsimp [T,sym]
    fun_prop
  have hn : (T v).det ≠ 0 := by
    have h : T v = (2 : ℝ) • (1 : Matrix (Fin p) (Fin p) ℝ) := by
      simp [T,sym_of_tangent hv,two_smul]
    simp [h]
  filter_upwards [hc.continuousAt.eventually_ne hn] with z hz
  intro hg
  rw [gram_factor] at hg
  have hz' : T z * sym z = 0 := by
    calc
      T z * sym z = (1 + sym z) * (1 + sym z) - 1 := by dsimp [T]; noncomm_ring
      _ = 0 := by rw [hg,sub_self]
  have hs : sym z = 0 := by
    have h := congrArg (fun M : Matrix (Fin p) (Fin p) ℝ => (T z)⁻¹ * M) hz'
    simpa [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)] using h
  change z.1.transpose = -z.1
  change (1 / 2 : ℝ) • (z.1 + z.1.transpose) = 0 at hs
  have hsum : z.1 + z.1.transpose = 0 := (smul_eq_zero.mp hs).resolve_left (by norm_num)
  exact eq_neg_of_add_eq_zero_right hsum

private noncomputable def rightFrameCLM (F : Frame p k) : Ambient p k →L[ℝ] Frame p k :=
  LinearMap.toContinuousLinearMap
    { toFun := fun X => X * F
      map_add' := fun X Y => Matrix.add_mul X Y F
      map_smul' := fun t X => Matrix.smul_mul t X F }

/-- A regular preimage of the canonical Stiefel exponential has a tangent
inverse branch along every rotation of its frame. -/
theorem regular_branch (v : TangentCoords p k) (hv : isTangent v) (hr : ¬singular v)
    (C : Ambient p k) (hC : C.transpose = -C) :
    ∃ (a : ℝ → TangentCoords p k) (w : TangentCoords p k),
      a 0 = v ∧ HasDerivAt a w 0 ∧ (∀ᶠ t in 𝓝 0, isTangent (a t)) ∧
      (∀ᶠ t in 𝓝 0, stiefelExp (a t) = exp (t • C) * stiefelExp v) := by
  obtain ⟨A,hA⟩ := regular_strict_equivalence hv hr
  let Y : ℝ → Frame p k := fun t => exp (t • C) * stiefelExp v
  have hY0 : Y 0 = extend v := by simp [Y,extend_eq hv]
  have hY : HasDerivAt Y (C * stiefelExp v) 0 := by
    have h := (rightFrameCLM (stiefelExp v)).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const C (0:ℝ))
    change HasDerivAt Y ((exp ((0:ℝ) • C) * C) * stiefelExp v) 0 at h
    simpa only [zero_smul,exp_zero,one_mul] using h
  let a := fun t => hA.localInverse extend A v (Y t)
  have ha0 : a 0 = v := by
    dsimp only [a]
    rw [hY0]
    exact hA.localInverse_apply_image
  have ha : HasDerivAt a (A.symm (C * stiefelExp v)) 0 :=
    hA.to_localInverse.hasFDerivAt.comp_hasDerivAt_of_eq 0 hY hY0.symm
  have hYt : Tendsto Y (𝓝 0) (𝓝 (extend v)) := hY0 ▸ hY.continuousAt
  have hat : Tendsto a (𝓝 0) (𝓝 v) := ha0 ▸ ha.continuousAt
  have hright : ∀ᶠ t in 𝓝 0, extend (a t) = Y t := hYt.eventually hA.eventually_right_inverse
  have hYg (t) : (Y t).transpose * Y t = 1 := by
    dsimp only [Y]
    have hsk : (t • C).transpose = -(t • C) := by simp [Matrix.transpose_smul,hC]
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (exp (t • C)).transpose,
      exp_gram _ hsk, Matrix.one_mul, stiefel_gram _ hv]
  have htan : ∀ᶠ t in 𝓝 0, isTangent (a t) := by
    filter_upwards [hat.eventually (tangent_of_gram_near v hv), hright] with t ht he
    exact ht (he ▸ hYg t)
  refine ⟨a,_,ha0,ha,htan,?_⟩
  filter_upwards [htan,hright] with t ht he
  exact (extend_eq ht).symm.trans he

end StiefelBranches

namespace StiefelDescent

open StiefelKernel StiefelFirstCollision OMA.S_arxiv_2403_03782 NormedSpace
open scoped Matrix.Norms.Frobenius
open Filter Topology

variable {p k : ℕ}

/-- A regular colliding pair admits another collision with strictly smaller maximal
speed, provided each regular preimage supplies its differentiable local branches. -/
theorem local_descent_of_branches
    (branch : ∀ (v : TangentCoords p k), isTangent v → ¬singular v →
      ∀ (C : Ambient p k), C.transpose = -C →
      ∃ (a : ℝ → TangentCoords p k) (w : TangentCoords p k), a 0 = v ∧ HasDerivAt a w 0 ∧
        (∀ᶠ t in 𝓝 0, isTangent (a t)) ∧
        (∀ᶠ t in 𝓝 0, stiefelExp (a t) = exp (t • C) * stiefelExp v))
    (a b : TangentCoords p k) (ha : isTangent a) (hb : isTangent b)
    (hra : ¬singular a) (hrb : ¬singular b) (hπ : speed a < Real.pi)
    (hab : a ≠ b) (he : stiefelExp a = stiefelExp b) :
    ∃ c d : TangentCoords p k, isTangent c ∧ isTangent d ∧
      c ≠ d ∧ stiefelExp c = stiefelExp d ∧
      max (speed c) (speed d) < max (speed a) (speed b) := by
  obtain ⟨C,hC,h₁,h₂⟩ := collision_generator a b ha hb hab he hπ
  obtain ⟨A,wA,hA0,hA,hTA,hEA⟩ := branch a ha hra C hC
  obtain ⟨B,wB,hB0,hB,hTB,hEB⟩ := branch b hb hrb C hC
  have hsame : ∀ᶠ t in 𝓝 (0:ℝ), stiefelExp (A t) = stiefelExp (B t) := by
    filter_upwards [hEA,hEB] with t hA' hB'
    rw [hA',hB',he]
  have hdA := branch_endpoint_speedSq A wA C hC hA hTA (by simpa only [hA0] using hEA)
  have hdB := branch_endpoint_speedSq B wB C hC hB hTB (by simpa only [hB0] using hEB)
  have hnegA (h : speed (B 0) ≤ speed (A 0)) : pairing (lift (A 0)) C < 0 := by
    rw [hA0,hB0] at h
    rw [hA0]
    exact h₁ (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have hnegB (h : speed (A 0) ≤ speed (B 0)) : pairing (lift (B 0)) C < 0 := by
    rw [hA0,hB0] at h
    rw [hB0]
    exact h₂ (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  simpa only [hA0,hB0] using smaller_collision_of_branches hA.continuousAt hB.continuousAt
    (by simpa only [hA0,hB0] using hab) hTA hTB hsame hdA hdB hnegA hnegB

theorem regular_local_descent
    (a b : TangentCoords p k) (ha : isTangent a) (hb : isTangent b)
    (hra : ¬singular a) (hrb : ¬singular b) (hπ : speed a < Real.pi)
    (hab : a ≠ b) (he : stiefelExp a = stiefelExp b) :
    ∃ c d : TangentCoords p k, isTangent c ∧ isTangent d ∧
      c ≠ d ∧ stiefelExp c = stiefelExp d ∧
      max (speed c) (speed d) < max (speed a) (speed b) :=
  local_descent_of_branches StiefelBranches.regular_branch a b ha hb hra hrb hπ hab he

end StiefelDescent

namespace StiefelFinish
open OMA.S_arxiv_2403_03782

/-- Global injectivity from regularity before half the shortest loop. -/
theorem canonical_H1 : OMA.R_arxiv_2403_03782_R1.H1 := by
  intro p k _ _ r _ hr hregular
  apply StiefelFirstCollision.injective_of_local_descent
  · intro v hv
    exact StiefelChart.regular_local_inj hv.1 (hregular v hv)
  · intro a ha b hb hab he
    exact StiefelDescent.local_descent_of_branches StiefelBranches.regular_branch
      a b ha.1 hb.1 (hregular a ha) (hregular b hb) (ha.2.trans hr) hab he

end StiefelFinish

theorem StiefelFinish.exact_radius : type_of% @OMA.S_arxiv_2403_03782.main :=
  OMA.R_arxiv_2403_03782_R1.main StiefelFinish.canonical_H1 StiefelAssembly.canonical_H2
    StiefelWitness.endpoint_H3 StiefelFinish.canonical_H4

namespace StiefelRadius
open Real Set

/-- The curvature lower bound is strictly too small in every nondegenerate dimension. -/
theorem rentmeesters_nonsharp (p k : ℕ) (hp : 2 ≤ p) (hk : 2 ≤ k) :
    Real.sqrt (4 / 5) * Real.pi < OMA.S_arxiv_2403_03782.injectivityRadius p k := by
  obtain ⟨x, hx, hπ, heq, hval⟩ := StiefelFinish.exact_radius
  have hx2 := two_lt_first_root hx.le hπ.le heq
  have h5 : 0 < Real.sqrt (4/5:ℝ) := by positivity
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hπ0 := Real.pi_pos
  have hπbound : Real.pi ^ 2 < 10 := by
    have hu := Real.pi_lt_d2
    nlinarith [mul_pos (show 0 < 3.15 - Real.pi by linarith) (show 0 < 3.15 + Real.pi by linarith)]
  have hcmp : Real.sqrt (4/5:ℝ) * Real.pi < Real.sqrt 2 * 2 := by
    apply (sq_lt_sq₀ (mul_pos h5 hπ0).le (by positivity)).mp
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
    nlinarith
  exact (hcmp.trans (mul_lt_mul_of_pos_left hx2 h2)).trans_eq (hval p k hp hk).symm

end StiefelRadius

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_03782.main := StiefelFinish.exact_radius
