import OMAStatements.S_mo_260020

/-!
# NilCoxeter Lefschetz maps from modular certificates

Complementary levels have equal size by multiplication by the longest element
(Björner and Brenti, *Combinatorics of Coxeter Groups*, Proposition 2.3.2).
The open hypothesis asks for a finite-field certificate for each degree pair.
Those certificates lift to nonzero real determinant polynomials. Their product
shows that a single real vector of generator weights works in every degree.
-/

namespace OMA.R_mo_260020_R1

open OMA.S_mo_260020
open Matrix

open scoped Classical

/-- The complementary levels of the finite Coxeter length grading have equal size. -/
def H1 : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (i : ℕ), 2 * i < Finset.univ.sup cs.length →
    Fintype.card {w : W // cs.length w = i} =
      Fintype.card {w : W // cs.length w = Finset.univ.sup cs.length - i}

/-- Each complementary pair of levels admits a modular Gram determinant certificate.
The weights and prime may depend on the pair of levels. -/
def H2 : Prop :=
  ∀ (B W : Type) [Fintype B] [Group W] [Fintype W] (M : CoxeterMatrix B)
    (cs : CoxeterSystem M W) (i : ℕ), 2 * i < Finset.univ.sup cs.length →
    ∃ (c : B → ℕ) (p : ℕ), p.Prime ∧
      let N := Finset.univ.sup cs.length
      let C : Matrix W W (ZMod p) := Matrix.of fun x y =>
        ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then (c s : ZMod p) else 0
      let A := (C ^ (N - 2 * i)).submatrix
        (Subtype.val : {w : W // cs.length w = N - i} → W)
        (Subtype.val : {w : W // cs.length w = i} → W)
      (Aᵀ * A).det ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_260020.main := by
  intro hdim h B W _ _ _ M cs
  let level (i : ℕ) := {w : W // cs.length w = i}
  let coverMatrix {R : Type} [Semiring R] (c : B → R) : Matrix W W R :=
    Matrix.of fun x y => ∑ s, if cs.simple s * y = x ∧ cs.length x = cs.length y + 1 then c s else 0
  let levelBlock {R : Type} [Semiring R] (c : B → R) (i j k : ℕ) :
      Matrix (level j) (level i) R :=
    (coverMatrix c ^ k).submatrix Subtype.val Subtype.val
  let gramDet {R : Type} [CommRing R] (c : B → R) (i j k : ℕ) : R :=
    ((levelBlock c i j k)ᵀ * levelBlock c i j k).det

  -- The same cover matrices can be evaluated over integers, reals, or a finite field.
  have map_step {R S : Type} [Semiring R] [Semiring S]
      (f : R →+* S) (c : B → R) :
      (coverMatrix c).map f = coverMatrix (fun s => f (c s)) := by
    ext x y
    simp only [coverMatrix, Matrix.map_apply, Matrix.of_apply, map_sum]
    exact Finset.sum_congr rfl fun s _ => by split <;> simp_all

  have map_block {R S : Type} [Semiring R] [Semiring S]
      (f : R →+* S) (c : B → R) (i j k : ℕ) :
      (levelBlock c i j k).map f = levelBlock (fun s => f (c s)) i j k := by
    change ((coverMatrix c ^ k).map f).submatrix _ _ = _
    rw [← RingHom.mapMatrix_apply, map_pow, RingHom.mapMatrix_apply, map_step]

  have map_gramDet {R S : Type} [CommRing R] [CommRing S]
      (f : R →+* S) (c : B → R) (i j k : ℕ) :
      f (gramDet c i j k) = gramDet (fun s => f (c s)) i j k := by
    dsimp only [gramDet]
    rw [RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul, Matrix.transpose_map, map_block]

  have gramDet_real_ne_zero_of_mod (c : B → ℕ) (i j k p : ℕ)
      (h : (gramDet (fun s => (c s : ZMod p)) i j k) ≠ 0) :
      (gramDet (fun s => (c s : ℝ)) i j k) ≠ 0 := by
    have hInt : (gramDet (fun s => (c s : ℤ)) i j k) ≠ 0 := by
      intro hz
      apply h
      simpa using (map_gramDet (Int.castRingHom (ZMod p)) (fun s => (c s : ℤ)) i j k).symm.trans
        (by rw [hz, map_zero])
    let d : ℤ := (gramDet (fun s => (c s : ℤ)) i j k)
    have hcast : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hInt
    have heq : (d : ℝ) = (gramDet (fun s => (c s : ℝ)) i j k) := by
      simpa only [Int.coe_castRingHom, Int.cast_natCast] using
        map_gramDet (Int.castRingHom ℝ) (fun s => (c s : ℤ)) i j k
    exact heq ▸ hcast

  -- A nonzero product of the degree-pair polynomials has a nonzero real evaluation.
  have simultaneous_weights
      (h : ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
        ∃ c : B → ℝ, (gramDet c i (Finset.univ.sup cs.length - i) (Finset.univ.sup cs.length - 2 * i)) ≠ 0) :
      ∃ c : B → ℝ, ∀ i : ℕ, 2 * i < Finset.univ.sup cs.length →
        (gramDet c i (Finset.univ.sup cs.length - i) (Finset.univ.sup cs.length - 2 * i)) ≠ 0 := by
    let N := Finset.univ.sup cs.length
    let S := (Finset.range N).filter (fun i => 2 * i < N)
    let P := fun i => (gramDet (fun s => (MvPolynomial.X s : MvPolynomial B ℝ)) i (N - i) (N - 2 * i))
    have evalP (c : B → ℝ) (i : ℕ) :
        MvPolynomial.eval c (P i) = (gramDet c i (N - i) (N - 2 * i)) := by
      simpa [P] using map_gramDet (MvPolynomial.eval c) MvPolynomial.X i (N - i) (N - 2 * i)
    have hprod : (∏ i ∈ S, P i) ≠ 0 := by
      apply Finset.prod_ne_zero_iff.mpr
      intro i hi hz
      obtain ⟨c, hc⟩ := h i ((Finset.mem_filter.mp hi).2)
      exact hc (by rw [← evalP, hz, map_zero])
    have hex : ∃ c : B → ℝ, MvPolynomial.eval c (∏ i ∈ S, P i) ≠ 0 := by
      by_contra! hz
      exact hprod (MvPolynomial.funext fun c => by simpa using hz c)
    obtain ⟨c, hc⟩ := hex
    refine ⟨c, fun i hi => ?_⟩
    have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hi⟩
    rw [map_prod] at hc
    exact evalP c i ▸ Finset.prod_ne_zero_iff.mp hc i hiS

  -- Identify the cover matrix with the operator in the published statement.
  have step_is_theta (c : B → ℝ) :
      LinearMap.toMatrixAlgEquiv (Finsupp.basisSingleOne (R := ℝ) (ι := W))
        (theta cs c) = coverMatrix c := by
    ext x y
    rw [LinearMap.toMatrixAlgEquiv_apply]
    change (theta cs c (Finsupp.single y 1)) x = (coverMatrix c) x y
    simp only [theta, coverMatrix, Matrix.of_apply, LinearMap.sum_apply, Finsupp.finsetSum_apply,
      LinearMap.smul_apply, Finsupp.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun s _ => ?_
    simp only [leftMulGen, Finsupp.lsum_single]
    split
    · rename_i h
      by_cases hxy : cs.simple s * y = x
      · subst x
        simp [h, Finsupp.lsingle_apply]
      · simp [hxy, Finsupp.lsingle_apply]
    · rename_i h
      by_cases hxy : cs.simple s * y = x
      · subst x
        simp [h]
      · simp [hxy]

  have power_apply (c : B → ℝ) (k : ℕ) (v : W →₀ ℝ) :
      (coverMatrix c ^ k) *ᵥ (fun x => v x) = ⇑((theta cs c ^ k) v) := by
    let b := Finsupp.basisSingleOne (R := ℝ) (ι := W)
    have h : LinearMap.toMatrix b b (theta cs c ^ k) = coverMatrix c ^ k := by
      change LinearMap.toMatrixAlgEquiv b (theta cs c ^ k) = _
      rw [map_pow, step_is_theta]
    simpa [b, h, Finsupp.basisSingleOne_repr] using
      LinearMap.toMatrix_mulVec_repr b b (theta cs c ^ k) v

  have step_zero (c : B → ℝ) (x y : W)
      (h : cs.length x ≠ cs.length y + 1) : (coverMatrix c) x y = 0 := by
    simp [coverMatrix, h]

  have power_zero (c : B → ℝ) (k : ℕ) (x y : W)
      (h : cs.length x ≠ cs.length y + k) : (coverMatrix c ^ k) x y = 0 := by
    induction k generalizing x with
    | zero =>
        simp only [pow_zero, Matrix.one_apply]
        split
        · rename_i he
          exact False.elim (h (by simp [he]))
        · rfl
    | succ k ih =>
        rw [pow_succ', Matrix.mul_apply]
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : cs.length x = cs.length z + 1
        · rw [ih z (by omega), mul_zero]
        · rw [step_zero c x z hz, zero_mul]

  have deg_zero (v : W →₀ ℝ) {i : ℕ} (hv : v ∈ deg cs i) (x : W)
      (hx : cs.length x ≠ i) : v x = 0 := by
    by_contra h
    exact hx (hv x (Finsupp.mem_support_iff.mpr h))

  have power_maps (c : B → ℝ) (i k : ℕ) (v : W →₀ ℝ)
      (hv : v ∈ deg cs i) : (theta cs c ^ k) v ∈ deg cs (i + k) := by
    intro x hx
    by_contra h
    apply Finsupp.mem_support_iff.mp hx
    rw [← congrFun (power_apply c k v) x, Matrix.mulVec, dotProduct]
    apply Finset.sum_eq_zero
    intro y _
    by_cases hy : cs.length y = i
    · rw [power_zero c k x y (by rwa [hy]), zero_mul]
    · rw [deg_zero v hv y hy, mul_zero]

  have block_apply (c : B → ℝ) (i j k : ℕ) (v : W →₀ ℝ)
      (hv : v ∈ deg cs i) (x : (level j)) :
      ((levelBlock c i j k) *ᵥ (fun w => v w)) x = (theta cs c ^ k) v x := by
    rw [← congrFun (power_apply c k v) x.val]
    simp only [levelBlock, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    rw [← Finset.sum_subtype (Finset.univ.filter fun y : W => cs.length y = i)
      (fun y => by simp) (fun y => (coverMatrix c ^ k) x.val y * v y)]
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro y _ hy
    rw [deg_zero v hv y (by simpa using hy), mul_zero]

  have deg_ext (i : ℕ) {v w : W →₀ ℝ} (hv : v ∈ deg cs i) (hw : w ∈ deg cs i)
      (h : ∀ x : (level i), v x = w x) : v = w := by
    ext x
    by_cases hx : cs.length x = i
    · exact h ⟨x, hx⟩
    · rw [deg_zero v hv x hx, deg_zero w hw x hx]

  have gram_injective {I J : Type} [Fintype I] [Fintype J]
      [DecidableEq I] (A : Matrix J I ℝ)
      (hdet : (Aᵀ * A).det ≠ 0) : Function.Injective A.mulVecLin := by
    intro v w h
    change A *ᵥ v = A *ᵥ w at h
    have lift (z : I → ℝ) : (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ (A *ᵥ z)) = z := by
      rw [Matrix.mulVec_mulVec z Aᵀ A, Matrix.mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
    exact (lift v).symm.trans ((congrArg (fun q => (Aᵀ * A)⁻¹ *ᵥ (Aᵀ *ᵥ q)) h).trans (lift w))

  let N := Finset.univ.sup cs.length
  have hwitness (i : ℕ) (hi : 2 * i < N) :
      ∃ c : B → ℝ, (gramDet c i (N - i) (N - 2 * i)) ≠ 0 := by
    obtain ⟨c, p, _, hc⟩ := h B W M cs i hi
    exact ⟨fun s => c s, gramDet_real_ne_zero_of_mod c i (N - i) (N - 2 * i) p hc⟩
  obtain ⟨cR, hc⟩ := simultaneous_weights hwitness
  refine ⟨cR, ?_⟩
  intro i hi
  let j := N - i
  let k := N - 2 * i
  have hik : i + k = j := by dsimp [j, k, N] at *; omega
  let A := (levelBlock cR i j k)
  have hdet : (Aᵀ * A).det ≠ 0 := hc i hi
  have hinj := gram_injective A hdet
  have hdim' : Module.finrank ℝ ((level i) → ℝ) =
      Module.finrank ℝ ((level j) → ℝ) := by
    simpa only [Module.finrank_pi] using hdim B W M cs i hi
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim').mp hinj
  have hm : Set.MapsTo (theta cs cR ^ k) (deg cs i) (deg cs j) := by
    intro v hv
    simpa only [hik] using power_maps cR i k v hv
  change Set.BijOn (theta cs cR ^ k) (deg cs i) (deg cs j)
  refine ⟨hm, ?_, ?_⟩
  · intro v hv w hw he
    apply deg_ext i hv hw
    apply congrFun
    apply hinj
    funext x
    change ((levelBlock cR i j k) *ᵥ (fun y : (level i) => v y)) x =
      ((levelBlock cR i j k) *ᵥ (fun y : (level i) => w y)) x
    rw [block_apply cR i j k v hv, block_apply cR i j k w hw, he]
  · intro w hw
    obtain ⟨v, hv⟩ := hsurj (fun x => w x)
    let u : W →₀ ℝ := Finsupp.equivFunOnFinite.symm
      (fun x => if hx : cs.length x = i then v ⟨x, hx⟩ else 0)
    have hu (x : W) : u x = if hx : cs.length x = i then v ⟨x, hx⟩ else 0 := by
      rfl
    have hud : u ∈ deg cs i := by
      intro x hx
      by_contra hn
      exact Finsupp.mem_support_iff.mp hx (by simp [hu, hn])
    refine ⟨u, hud, deg_ext j (hm hud) hw ?_⟩
    intro x
    rw [← block_apply cR i j k u hud]
    have huv : (fun y : (level i) => u y) = v := by
      funext y
      simp [hu, y.property]
    change (A *ᵥ (fun y : (level i) => u y)) x = _
    rw [huv]
    exact congrFun hv x

end OMA.R_mo_260020_R1
