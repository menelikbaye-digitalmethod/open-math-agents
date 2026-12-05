import OMAStatements.S_mo_240078
import Mathlib

/-!
# A generalized Euclidean ring with a non-GE quotient

The example is the ring of continuous real functions on the closed disk, with the ideal
of functions vanishing on its boundary.
-/

open OMA.S_mo_240078
open Matrix Set Filter Topology
open scoped Matrix

namespace OMA.Mo240078

noncomputable section

private abbrev Disk := Metric.closedBall (0 : ℂ) 1
private abbrev DiskRing := C(Disk, ℝ)

private def boundary (z : Circle) : Disk :=
  ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using (Circle.norm_coe z).le⟩

private lemma continuous_boundary : Continuous boundary :=
  continuous_subtype_val.subtype_mk _

/-- A retraction would lift to a real-valued argument on the disk. Restriction to the circle
would give an argument that increases by `2 * π` around the circle. -/
private lemma no_retraction (f : C(Disk, Circle)) (hf : ∀ z, f (boundary z) = z) : False := by
  let : ContractibleSpace Disk := (convex_closedBall (0 : ℂ) 1).contractibleSpace
    ⟨0, by simp⟩
  let : LocallyPathConnectedSpace Disk := (convex_closedBall (0 : ℂ) 1).locallyPathConnectedSpace
  let p := boundary 1
  obtain ⟨g, ⟨hg₀, hg⟩, -⟩ :=
    Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts f p 0 (by simp [p, hf])
  have he : (fun t : ℝ => g (boundary (Circle.exp t))) = id := by
    refine Circle.isCoveringMap_exp.eq_of_comp_eq
      (g.continuous.comp (continuous_boundary.comp Circle.exp.continuous)) continuous_id ?_ 0 ?_
    · funext t
      exact (congrFun hg (boundary (Circle.exp t))).trans (hf _)
    · simpa [p] using hg₀
  have h := congrFun he (2 * Real.pi)
  simp [p, hg₀] at h

private def restriction : DiskRing →+* C(Circle, ℝ) where
  toFun f := f.comp ⟨boundary, continuous_boundary⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

private def realPart : DiskRing := ⟨fun z => (z : ℂ).re, Complex.continuous_re.comp continuous_subtype_val⟩
private def imagPart : DiskRing := ⟨fun z => (z : ℂ).im, Complex.continuous_im.comp continuous_subtype_val⟩

private abbrev elementary (ι R : Type) [Fintype ι] [DecidableEq ι] [CommRing R] :
    Submonoid (Matrix ι ι R) :=
  Submonoid.closure {A | ∃ (i j : ι) (c : R), i ≠ j ∧ A = Matrix.transvection i j c}

private lemma transvection_mem {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    {i j : ι} (h : i ≠ j) (c : R) : Matrix.transvection i j c ∈ elementary ι R :=
  Submonoid.subset_closure ⟨i, j, c, h, rfl⟩

private lemma map_transvection {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (i j : ι) (c : R) :
    f.mapMatrix (Matrix.transvection i j c) = Matrix.transvection i j (f c) := by
  rw [Matrix.transvection, map_add, map_one, Matrix.transvection]
  congr 1
  ext a b
  by_cases ha : i = a <;> by_cases hb : j = b <;> simp [Matrix.single, ha, hb]

private lemma elementary_lift {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) (hf : Function.Surjective f) {B : Matrix ι ι S}
    (hB : B ∈ elementary ι S) : ∃ A : Matrix ι ι R, A.det = 1 ∧ f.mapMatrix A = B := by
  induction hB using Submonoid.closure_induction with
  | mem B h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    obtain ⟨a, rfl⟩ := hf c
    exact ⟨_, Matrix.det_transvection_of_ne _ _ hij _, map_transvection f _ _ _⟩
  | one => exact ⟨1, Matrix.det_one, map_one _⟩
  | mul B C _ _ ihB ihC =>
    obtain ⟨A, hA, rfl⟩ := ihB
    obtain ⟨D, hD, rfl⟩ := ihC
    exact ⟨A * D, by simp [Matrix.det_mul, hA, hD], map_mul _ _ _⟩

/-- A determinant-one lift of the boundary rotation gives a retraction by normalizing its
first column. Every product of transvections in the quotient lifts to a determinant-one matrix. -/
private lemma quotient_not_ge : ¬ IsGE (DiskRing ⧸ RingHom.ker restriction) := by
  let I := RingHom.ker restriction
  let q := Ideal.Quotient.mk I
  let M : Matrix (Fin 2) (Fin 2) DiskRing := !![realPart, -imagPart; imagPart, realPart]
  have hdet : (q.mapMatrix M).det = 1 := by
    rw [← RingHom.map_det, ← map_one q]
    apply Ideal.Quotient.eq.mpr
    change restriction (M.det - 1) = 0
    ext z
    simp only [map_sub, map_one, ContinuousMap.sub_apply, ContinuousMap.one_apply,
      ContinuousMap.zero_apply, Matrix.det_fin_two, M, map_mul, ContinuousMap.mul_apply]
    have hz := Complex.sq_norm (z : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at hz
    change (z : ℂ).re * (z : ℂ).re - -(z : ℂ).im * (z : ℂ).im - 1 = 0
    nlinarith
  intro h
  obtain ⟨A, hA, hAM⟩ := elementary_lift q Ideal.Quotient.mk_surjective
    (h 2 (by decide) ⟨q.mapMatrix M, hdet⟩)
  have hentry (i j : Fin 2) (z : Circle) : A i j (boundary z) = M i j (boundary z) := by
    have he := congrFun (congrFun hAM i) j
    change q (A i j) = q (M i j) at he
    have hz : A i j - M i j ∈ I := Ideal.Quotient.eq.mp he
    have hv := congrArg (fun u : C(Circle, ℝ) => u z) (RingHom.mem_ker.mp hz)
    exact sub_eq_zero.mp hv
  let v : C(Disk, ℂ) :=
    ⟨fun x => (A 0 0 x : ℂ) + (A 1 0 x : ℂ) * Complex.I, by fun_prop⟩
  have hv (x : Disk) : v x ≠ 0 := by
    intro hx
    have hr := congrArg Complex.re hx
    have hi := congrArg Complex.im hx
    simp [v, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im] at hr hi
    have hd := congrArg (fun u : DiskRing => u x) hA
    simp [Matrix.det_fin_two, hr, hi] at hd
  have hnorm (x : Disk) : (‖v x‖ : ℂ)⁻¹ * v x ∈ Submonoid.unitSphere ℂ := by
    change (‖v x‖ : ℂ)⁻¹ * v x ∈ Metric.sphere (0 : ℂ) 1
    rw [mem_sphere_zero_iff_norm, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (norm_nonneg _), inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hv x))]
  let f : C(Disk, Circle) :=
    ⟨fun x => ⟨_, hnorm x⟩,
      (Complex.continuous_ofReal.comp v.continuous.norm).inv₀ (fun x =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hv x))) |>.mul v.continuous |>.subtype_mk hnorm⟩
  apply no_retraction f
  intro z
  have hvz : v (boundary z) = z := by
    change (A 0 0 (boundary z) : ℂ) + (A 1 0 (boundary z) : ℂ) * Complex.I = _
    rw [hentry, hentry]
    exact Complex.re_add_im (z : ℂ)
  apply Subtype.ext
  change (‖v (boundary z)‖ : ℂ)⁻¹ * v (boundary z) = z
  rw [hvz, Circle.norm_coe]
  simp

section Elementary

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [CommRing R]

private lemma elementary_det {A : Matrix ι ι R} (h : A ∈ elementary ι R) : A.det = 1 := by
  induction h using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    exact Matrix.det_transvection_of_ne _ _ hij _
  | one => exact Matrix.det_one
  | mul A B _ _ ihA ihB => simp [Matrix.det_mul, ihA, ihB]

private lemma elementary_reindex (e : ι ≃ κ) {A : Matrix ι ι R} (h : A ∈ elementary ι R) :
    Matrix.reindexAlgEquiv R R e A ∈ elementary κ R := by
  induction h using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    rw [← Matrix.TransvectionStruct.toMatrix_mk i j hij c,
      ← Matrix.TransvectionStruct.toMatrix_reindexEquiv]
    exact transvection_mem (fun he => hij (e.injective he)) c
  | one => simpa only [map_one] using (elementary κ R).one_mem
  | mul A B _ _ ihA ihB => rw [map_mul]; exact (elementary κ R).mul_mem ihA ihB

private lemma elementary_block {A : Matrix ι ι R} (h : A ∈ elementary ι R) :
    Matrix.fromBlocks A (0 : Matrix ι κ R) 0 1 ∈ elementary (ι ⊕ κ) R := by
  induction h using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    rw [← Matrix.TransvectionStruct.toMatrix_mk i j hij c,
      ← Matrix.TransvectionStruct.toMatrix_sumInl]
    exact transvection_mem (fun he => hij (Sum.inl.inj he)) c
  | one => rw [Matrix.fromBlocks_one]; exact (elementary (ι ⊕ κ) R).one_mem
  | mul A B _ _ ihA ihB =>
    have hp := (elementary (ι ⊕ κ) R).mul_mem ihA ihB
    simpa [Matrix.fromBlocks_multiply] using hp

private lemma elementary_transpose {A : Matrix ι ι R} (h : A ∈ elementary ι R) :
    Aᵀ ∈ elementary ι R := by
  induction h using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    simpa [Matrix.transvection, Matrix.transpose_single] using transvection_mem hij.symm c
  | one => simp
  | mul A B _ _ ihA ihB => rw [Matrix.transpose_mul]; exact (elementary ι R).mul_mem ihB ihA

private lemma elementary_upper (B : Matrix ι κ R) :
    Matrix.fromBlocks 1 B 0 1 ∈ elementary (ι ⊕ κ) R := by
  let U (X : Matrix ι κ R) : Matrix (ι ⊕ κ) (ι ⊕ κ) R := Matrix.fromBlocks 1 X 0 1
  have hadd (X Y : Matrix ι κ R) : U (X + Y) = U X * U Y := by
    simp [U, Matrix.fromBlocks_multiply, add_comm]
  have hsingle (i : ι) (j : κ) (c : R) : U (Matrix.single i j c) ∈ elementary (ι ⊕ κ) R := by
    have he : U (Matrix.single i j c) = Matrix.transvection (Sum.inl i) (Sum.inr j) c := by
      ext (a | a) (b | b) <;> simp [U, Matrix.transvection, Matrix.single, Matrix.one_apply]
    rw [he]
    exact transvection_mem (by simp) c
  change U B ∈ elementary (ι ⊕ κ) R
  rw [Matrix.matrix_eq_sum_single B, ← Finset.sum_product']
  generalize (Finset.univ : Finset ι) ×ˢ (Finset.univ : Finset κ) = s
  induction s using Finset.induction_on with
  | empty => simp [U, Matrix.fromBlocks_one]
  | insert p s hp ih =>
    rw [Finset.sum_insert hp, hadd]
    exact (elementary (ι ⊕ κ) R).mul_mem (hsingle _ _ _) ih

private lemma elementary_lower (C : Matrix κ ι R) :
    Matrix.fromBlocks 1 0 C 1 ∈ elementary (ι ⊕ κ) R := by
  simpa [Matrix.fromBlocks_transpose] using elementary_transpose (elementary_upper Cᵀ)

/-- The diagonal matrix with entries `u` and `u⁻¹` at two distinct indices is elementary. -/
private lemma elementary_pair {i j : ι} (h : i ≠ j) (u v : R) (huv : u * v = 1) :
    Matrix.diagonal (fun k : ι => if k = i then u else if k = j then v else 1) ∈
      elementary ι R := by
  have he : Matrix.diagonal (fun k : ι => if k = i then u else if k = j then v else 1) =
      Matrix.transvection i j (u - 1) * Matrix.transvection j i 1 *
        Matrix.transvection i j (v - 1) * Matrix.transvection j i (-u) := by
    have applyTransvection (A : Matrix ι ι R) (a b k l : ι) (c : R) :
        (A * Matrix.transvection k l c) a b =
          A a b + if b = l then c * A a k else 0 := by
      by_cases hl : b = l
      · subst b
        simp
      · simp [Matrix.mul_transvection_apply_of_ne _ _ _ _ hl, hl]
    ext a b
    simp only [applyTransvection]
    simp only [Matrix.transvection, Matrix.add_apply, Matrix.one_apply,
      Matrix.single_apply, Matrix.diagonal_apply]
    grind
  rw [he]
  exact (elementary ι R).mul_mem
    ((elementary ι R).mul_mem
      ((elementary ι R).mul_mem (transvection_mem h _) (transvection_mem h.symm _))
      (transvection_mem h _)) (transvection_mem h.symm _)

private lemma elementary_diagonal (d : ι → R) (hd : (Matrix.diagonal d).det = 1) :
    Matrix.diagonal d ∈ elementary ι R := by
  classical
  by_cases hι : Nonempty ι
  · obtain ⟨j⟩ := hι
    rw [Matrix.det_diagonal] at hd
    let v (i : ι) := ∏ k ∈ Finset.univ.erase i, d k
    have hv (i : ι) : d i * v i = 1 := by
      change d i * (∏ k ∈ Finset.univ.erase i, d k) = 1
      rwa [Finset.mul_prod_erase _ _ (Finset.mem_univ _)]
    let g (i k : ι) := if k = i then d i else if k = j then v i else 1
    let s := Finset.univ.erase j
    have hj : ∏ i ∈ s, v i = d j := by
      have hp : (∏ i ∈ s, d i) * (∏ i ∈ s, v i) = 1 := by
        rw [← Finset.prod_mul_distrib]
        simp [hv]
      calc
        (∏ i ∈ s, v i) = (d j * v j) * (∏ i ∈ s, v i) := by rw [hv, one_mul]
        _ = d j := by rw [mul_assoc, show v j = ∏ i ∈ s, d i from rfl, hp, mul_one]
    have he : ∏ i ∈ s, g i = d := by
      funext k
      rw [Finset.prod_apply]
      by_cases hk : k = j
      · subst k
        rw [← hj]
        apply Finset.prod_congr rfl
        intro i hi
        simp [g, Ne.symm (Finset.ne_of_mem_erase hi)]
      · rw [Finset.prod_eq_single k]
        · simp [g]
        · intro i _ hi
          simp [g, Ne.symm hi, hk]
        · simp [s, hk]
    rw [← he]
    change (∏ i ∈ s, g i) ∈
      (elementary ι R).comap (Matrix.diagonalRingHom ι R).toMonoidHom
    exact Submonoid.prod_mem _ fun i hi => elementary_pair (Finset.ne_of_mem_erase hi) _ _ (hv i)
  · have : IsEmpty ι := not_nonempty_iff.mp hι
    convert (elementary ι R).one_mem
    ext i
    exact isEmptyElim i

end Elementary

section LocalFactorization

variable {ι κ R : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
  [NormedCommRing R]

private def HasLDU (M : Matrix ι ι R) : Prop :=
  ∃ (L : Matrix ι ι R) (d : ι → R) (U : Matrix ι ι R),
    L ∈ elementary ι R ∧ U ∈ elementary ι R ∧ M = L * Matrix.diagonal d * U

private lemma HasLDU.reindex (e : ι ≃ κ) {M : Matrix ι ι R} (h : HasLDU M) :
    HasLDU (Matrix.reindexAlgEquiv R R e M) := by
  obtain ⟨L, d, U, hL, hU, rfl⟩ := h
  refine ⟨_, d ∘ e.symm, _, elementary_reindex e hL, elementary_reindex e hU, ?_⟩
  rw [map_mul, map_mul]
  congr 2
  exact Matrix.submatrix_diagonal_equiv d e.symm

variable [HasSummableGeomSeries R]

/-- The Schur complement reduces a matrix near the identity to a smaller one near the identity. -/
private lemma eventually_hasLDU_sum
    (ih : ∀ᶠ M : Matrix ι ι R in 𝓝 1, HasLDU M) :
    ∀ᶠ M : Matrix (ι ⊕ Unit) (ι ⊕ Unit) R in 𝓝 1, HasLDU M := by
  let Mat := Matrix (ι ⊕ Unit) (ι ⊕ Unit) R
  let pivot (M : Mat) : R := M (.inr ()) (.inr ())
  let Dinv (M : Mat) : Matrix Unit Unit R := Matrix.diagonal fun _ => Ring.inverse (pivot M)
  let schur (M : Mat) : Matrix ι ι R := M.toBlocks₁₁ - M.toBlocks₁₂ * Dinv M * M.toBlocks₂₁
  have hp : Continuous pivot := continuous_id.matrix_elem _ _
  have hp₁ : pivot 1 = 1 := Matrix.one_apply_eq _
  have hInv : ContinuousAt (fun M => Ring.inverse (pivot M)) (1 : Mat) := by
    have hInvAt : ContinuousAt (Ring.inverse : R → R) (pivot 1) := by
      simpa only [hp₁, Units.val_one] using NormedRing.inverse_continuousAt (1 : Rˣ)
    exact hInvAt.comp hp.continuousAt
  have hS : Tendsto schur (𝓝 1) (𝓝 1) := by
    have hexp (M : Mat) (i j : ι) : schur M i j =
        M (Sum.inl i) (Sum.inl j) -
          M (Sum.inl i) (Sum.inr ()) * Ring.inverse (pivot M) * M (Sum.inr ()) (Sum.inl j) := by
      simp [schur, Dinv, Matrix.mul_apply, Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁]
    have hc : ContinuousAt schur (1 : Mat) := by
      apply continuousAt_pi.mpr
      intro i
      apply continuousAt_pi.mpr
      intro j
      simp only [hexp]
      have hc (i j : ι ⊕ Unit) : ContinuousAt (fun M : Mat => M i j) 1 :=
        (continuous_id.matrix_elem i j).continuousAt
      exact (hc _ _).sub (((hc _ _).mul hInv).mul (hc _ _))
    have he : schur 1 = 1 := by
      ext i j
      have hzero : (1 : Mat) (Sum.inl i) (Sum.inr ()) = 0 := Matrix.one_apply_ne (by simp)
      rw [hexp, hzero, zero_mul, zero_mul, sub_zero]
      simp only [Matrix.one_apply (n := ι ⊕ Unit), Matrix.one_apply (n := ι), Sum.inl.injEq]
    simpa only [ContinuousAt, he] using hc
  have hu : ∀ᶠ M : Mat in 𝓝 1, IsUnit (pivot M) := by
    have he : {x : R | IsUnit x} ∈ 𝓝 (pivot 1) := by
      simpa only [hp₁, Units.val_one] using Units.nhds (1 : Rˣ)
    exact hp.continuousAt he
  filter_upwards [hu, hS.eventually ih] with M hM hSM
  obtain ⟨L, d, U, hL, hU, hEq⟩ := hSM
  have hdiag : M.toBlocks₂₂ = Matrix.diagonal (fun _ : Unit => pivot M) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.toBlocks₂₂, pivot]
  have hleft : Dinv M * M.toBlocks₂₂ = 1 := by
    rw [hdiag]
    simp [Dinv, Matrix.diagonal_mul_diagonal, Ring.inverse_mul_cancel _ hM]
  let invD : Invertible M.toBlocks₂₂ := invertibleOfLeftInverse _ _ hleft
  let T : Mat := Matrix.fromBlocks 1 (M.toBlocks₁₂ * Dinv M) 0 1
  let V : Mat := Matrix.fromBlocks 1 0 (Dinv M * M.toBlocks₂₁) 1
  have hTV : M = T * Matrix.fromBlocks (schur M) 0 0 M.toBlocks₂₂ * V := by
    exact (Matrix.fromBlocks_toBlocks M).symm.trans
      (letI := invD
       Matrix.fromBlocks_eq_of_invertible₂₂ M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂)
  refine ⟨T * Matrix.fromBlocks L 0 0 1, Sum.elim d (fun _ => pivot M),
    Matrix.fromBlocks U 0 0 1 * V, ?_, ?_, ?_⟩
  · exact (elementary (ι ⊕ Unit) R).mul_mem (elementary_upper _) (elementary_block hL)
  · exact (elementary (ι ⊕ Unit) R).mul_mem (elementary_block hU) (elementary_lower _)
  · have hblocks : Matrix.fromBlocks (L * Matrix.diagonal d * U) 0 0 M.toBlocks₂₂ =
        Matrix.fromBlocks L 0 0 1 * Matrix.fromBlocks (Matrix.diagonal d) 0 0 M.toBlocks₂₂ *
          Matrix.fromBlocks U 0 0 1 := by
      simp [Matrix.fromBlocks_multiply]
    calc
      M = T * Matrix.fromBlocks (schur M) 0 0 M.toBlocks₂₂ * V := hTV
      _ = T * (Matrix.fromBlocks L 0 0 1 * Matrix.fromBlocks (Matrix.diagonal d) 0 0 M.toBlocks₂₂ *
          Matrix.fromBlocks U 0 0 1) * V := by rw [hEq, hblocks]
      _ = _ := by
        rw [hdiag, Matrix.fromBlocks_diagonal]
        simp only [_root_.mul_assoc]

private lemma eventually_hasLDU (n : ℕ) :
    ∀ᶠ M : Matrix (Fin n) (Fin n) R in 𝓝 1, HasLDU M := by
  induction n with
  | zero =>
    exact Filter.Eventually.of_forall fun M =>
      ⟨1, fun _ => 1, 1, (elementary _ _).one_mem, (elementary _ _).one_mem, Subsingleton.elim _ _⟩
  | succ n ih =>
    let e : Fin (n + 1) ≃ Fin n ⊕ Unit := Fintype.equivOfCardEq (by simp)
    let f := Matrix.reindexAlgEquiv R R e
    have hf : Continuous (f : Matrix (Fin (n + 1)) (Fin (n + 1)) R →
        Matrix (Fin n ⊕ Unit) (Fin n ⊕ Unit) R) :=
      continuous_matrix fun i j => continuous_id.matrix_elem (e.symm i) (e.symm j)
    have ht : Tendsto f (𝓝 1) (𝓝 1) := hf.tendsto' _ _ (map_one f)
    filter_upwards [ht.eventually (eventually_hasLDU_sum ih)] with M hM
    simpa [f] using (HasLDU.reindex e.symm hM)

end LocalFactorization

open scoped unitInterval

private lemma elementary_map {ι R S : Type} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (f : R →+* S) {A : Matrix ι ι R}
    (hA : A ∈ elementary ι R) : f.mapMatrix A ∈ elementary ι S := by
  induction hA using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    rw [map_transvection]
    exact transvection_mem hij _
  | one => rw [map_one]; exact (elementary ι S).one_mem
  | mul A B _ _ ihA ihB => rw [map_mul]; exact (elementary ι S).mul_mem ihA ihB

private lemma elementary_inv {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R]
    {A : Matrix ι ι R} (hA : A ∈ elementary ι R) :
    ((⟨A, elementary_det hA⟩⁻¹ : SpecialLinearGroup ι R) : Matrix ι ι R) ∈ elementary ι R := by
  induction hA using Submonoid.closure_induction with
  | mem A h =>
    obtain ⟨i, j, c, hij, rfl⟩ := h
    change (((SpecialLinearGroup.transvection hij c)⁻¹ : SpecialLinearGroup ι R) : Matrix ι ι R) ∈ elementary ι R
    rw [SpecialLinearGroup.transvection_inv]
    exact transvection_mem hij _
  | one =>
    change ((1⁻¹ : SpecialLinearGroup ι R) : Matrix ι ι R) ∈ elementary ι R
    rw [inv_one]
    exact (elementary ι R).one_mem
  | mul A B hA hB ihA ihB =>
    let SA : SpecialLinearGroup ι R := ⟨A, elementary_det hA⟩
    let SB : SpecialLinearGroup ι R := ⟨B, elementary_det hB⟩
    change (((SA * SB)⁻¹ : SpecialLinearGroup ι R) : Matrix ι ι R) ∈ elementary ι R
    rw [_root_.mul_inv_rev]
    exact (elementary ι R).mul_mem ihB ihA

private def elementarySL (n : ℕ) : Subgroup (SpecialLinearGroup (Fin n) DiskRing) where
  carrier := {A | (A : Matrix (Fin n) (Fin n) DiskRing) ∈ elementary (Fin n) DiskRing}
  one_mem' := (elementary (Fin n) DiskRing).one_mem
  mul_mem' := (elementary (Fin n) DiskRing).mul_mem
  inv_mem' := by
    rintro ⟨A, hdet⟩ hA
    exact elementary_inv hA

private lemma elementarySL_open (n : ℕ) :
    IsOpen (elementarySL n : Set (SpecialLinearGroup (Fin n) DiskRing)) := by
  apply (elementarySL n).isOpen_of_mem_nhds (g := 1)
  have h : ContinuousAt (fun A : SpecialLinearGroup (Fin n) DiskRing => A.val)
      (1 : SpecialLinearGroup (Fin n) DiskRing) := continuous_subtype_val.continuousAt
  filter_upwards [h.eventually (eventually_hasLDU (R := DiskRing) n)] with A hA
  obtain ⟨L, d, U, hL, hU, hEq⟩ := hA
  have hdet : (Matrix.diagonal d).det = 1 := by
    have hdet := A.property
    rw [hEq, Matrix.det_mul, Matrix.det_mul, elementary_det hL, elementary_det hU,
      one_mul, mul_one] at hdet
    exact hdet
  change (A : Matrix (Fin n) (Fin n) DiskRing) ∈ elementary (Fin n) DiskRing
  rw [hEq]
  exact (elementary (Fin n) DiskRing).mul_mem
    ((elementary (Fin n) DiskRing).mul_mem hL (elementary_diagonal d hdet)) hU

private def diskOrigin : Disk := ⟨0, by simp⟩

private def radial (t : I) (x : Disk) : Disk :=
  ⟨(t : ℝ) • (x : ℂ), by
    have hx : ‖(x : ℂ)‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using x.property
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg t.property.1]
    exact mul_le_one₀ t.property.2 (norm_nonneg _) hx⟩

private lemma continuous_radial : Continuous (Function.uncurry radial) := by
  apply Continuous.subtype_mk
  exact (continuous_subtype_val.comp continuous_fst).smul
    (continuous_subtype_val.comp continuous_snd)

private def radialPullback (t : I) : DiskRing →+* DiskRing where
  toFun f := f.comp ⟨radial t, continuous_radial.comp (continuous_const.prodMk continuous_id)⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

/-- Radial contraction joins every matrix to its constant value at the origin. The elementary
subgroup is open and closed, and contains the constant determinant-one matrices. -/
private lemma disk_ge : IsGE DiskRing := by
  intro n _ A
  let P (t : I) := SpecialLinearGroup.map (radialPullback t) A
  have hP : Continuous P := by
    apply Continuous.subtype_mk
    apply continuous_matrix
    intro i j
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact ((A : Matrix (Fin n) (Fin n) DiskRing) i j).continuous.comp continuous_radial
  let ev : DiskRing →+* ℝ := (ContinuousMap.evalAlgHom ℝ ℝ diskOrigin).toRingHom
  let c : ℝ →+* DiskRing := ContinuousMap.C
  let A₀ := SpecialLinearGroup.map ev A
  have hA₀ : (A₀ : Matrix (Fin n) (Fin n) ℝ) ∈ elementary (Fin n) ℝ := by
    apply Matrix.diagonal_transvection_induction (fun B => B ∈ elementary (Fin n) ℝ)
    · intro d hd
      exact elementary_diagonal d (hd.trans A₀.property)
    · intro T
      exact transvection_mem T.hij T.c
    · exact fun _ _ => (elementary (Fin n) ℝ).mul_mem
  have h0 : P 0 ∈ elementarySL n := by
    have he : (P 0 : Matrix (Fin n) (Fin n) DiskRing) = c.mapMatrix A₀ := by
      ext i j x
      change (A.val i j) (radial 0 x) = (A.val i j) diskOrigin
      congr 1
      apply Subtype.ext
      exact zero_smul ℝ (x : ℂ)
    change (P 0 : Matrix (Fin n) (Fin n) DiskRing) ∈ elementary (Fin n) DiskRing
    rw [he]
    exact elementary_map c hA₀
  have h1 : P 1 = A := by
    apply Subtype.ext
    ext i j x
    change (A.val i j) (radial 1 x) = (A.val i j) x
    congr 1
    apply Subtype.ext
    exact one_smul ℝ (x : ℂ)
  have hopen := elementarySL_open n
  have hclopen : IsClopen (P ⁻¹' (elementarySL n : Set (SpecialLinearGroup (Fin n) DiskRing))) :=
    ⟨((elementarySL n).isClosed_of_isOpen hopen).preimage hP, hopen.preimage hP⟩
  have hall := hclopen.eq_univ ⟨0, h0⟩
  have hh : (1 : I) ∈ P ⁻¹' (elementarySL n : Set (SpecialLinearGroup (Fin n) DiskRing)) := by
    rw [hall]
    trivial
  change P 1 ∈ elementarySL n at hh
  exact h1 ▸ hh

end
end OMA.Mo240078

theorem OMA.solution : type_of% @OMA.S_mo_240078.main := by
  exact ⟨_, inferInstance, _, OMA.Mo240078.disk_ge, OMA.Mo240078.quotient_not_ge⟩
