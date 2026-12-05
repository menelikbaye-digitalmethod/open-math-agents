import OMAStatements.S_mo_452847
import Mathlib

/-!
# Reduction of MathOverflow 452847 to kernel certificates

No regular icosahedron in three-space has a rational point on each of its twenty closed faces.

Ported from the Lean 4 formalization accompanying M. Levit, No regular icosahedron has a rational
point on every face (arXiv:2611.11577, Zenodo 10.5281/zenodo.24059256),
https://github.com/MikhailLevit1987/icosahedron-rational-faces at commit
f2539dbc4000b5168711fa2155bf1d13a2bf2a33, directory lean/Icosahedron. Copyright the author of that
repository; used under the Apache License, Version 2.0
(https://www.apache.org/licenses/LICENSE-2.0). Distributed on an AS IS basis, WITHOUT WARRANTIES OR
CONDITIONS OF ANY KIND.

Modifications: the modules are flattened into this file and their definitions made private; two
simp calls in the chart lemma are given explicit literal facts for this toolchain; the complex
certificate of each chart pair is split into its 256 subtrees at depth four, glued back by the
new lemmas cconcl_splitU, cconcl_splitK and cconcl_root; separation and the main theorem take
the certificates as hypotheses; a new bridge (vertex_mem, face_dist, isoMat, final) translates the
result to the statement below.

H1 to H4 are the kernel certificates, split in four: each holds the complex-case certificates of
nine chart pairs (for every listed pair of charts and each of the 256 cells of depth four there
is a certificate tree accepted by the checker csearchD) and three of the twelve real-case
certificates (rsearch). Each is a finite computation, proved by decide in its step.
-/

namespace OMA.R_mo_452847_R1


section

/-!
# Rational points on the faces of a regular icosahedron: definitions

Canonical icosahedron: vertices `(0,±1,±φ)`, `(±1,±φ,0)`, `(±φ,0,±1)`, edge length 2.
A regular icosahedron in `ℝ³` is an image `x ↦ t + s • R x` of the canonical one with
`s > 0` and `R` orthogonal (reflections allowed).
-/

namespace Icosahedron

open Matrix

/-- The golden ratio. -/
private noncomputable def φ : ℝ := (1 + Real.sqrt 5) / 2

/-- Vertex coordinates encoded as `a + b φ` with `(a, b) : ℤ × ℤ`. Order matches
`claude/ico_common.py`. -/
private def vtxCode : Fin 12 → Fin 3 → ℤ × ℤ := ![
  ![(0, 0), (1, 0), (0, 1)],    -- 0: (0, 1, φ)
  ![(1, 0), (0, 1), (0, 0)],    -- 1: (1, φ, 0)
  ![(0, 1), (0, 0), (1, 0)],    -- 2: (φ, 0, 1)
  ![(0, 0), (1, 0), (0, -1)],   -- 3: (0, 1, -φ)
  ![(1, 0), (0, -1), (0, 0)],   -- 4: (1, -φ, 0)
  ![(0, 1), (0, 0), (-1, 0)],   -- 5: (φ, 0, -1)
  ![(0, 0), (-1, 0), (0, 1)],   -- 6: (0, -1, φ)
  ![(-1, 0), (0, 1), (0, 0)],   -- 7: (-1, φ, 0)
  ![(0, -1), (0, 0), (1, 0)],   -- 8: (-φ, 0, 1)
  ![(0, 0), (-1, 0), (0, -1)],  -- 9: (0, -1, -φ)
  ![(-1, 0), (0, -1), (0, 0)],  -- 10: (-1, -φ, 0)
  ![(0, -1), (0, 0), (-1, 0)]]  -- 11: (-φ, 0, -1)

/-- Value of a code `a + b φ`. -/
private noncomputable def ev (x : ℤ × ℤ) : ℝ := x.1 + x.2 * φ

/-- The twelve vertices of the canonical icosahedron. -/
private noncomputable def vertex (i : Fin 12) : Fin 3 → ℝ := fun c => ev (vtxCode i c)

/-- The twenty faces as vertex index triples. -/
private def faceIdx : Fin 20 → Fin 3 → Fin 12 := ![
  ![0, 1, 2], ![0, 1, 7], ![0, 2, 6], ![0, 6, 8], ![0, 7, 8],
  ![1, 2, 5], ![1, 3, 5], ![1, 3, 7], ![2, 4, 5], ![2, 4, 6],
  ![3, 5, 9], ![3, 7, 11], ![3, 9, 11], ![4, 5, 9], ![4, 6, 10],
  ![4, 9, 10], ![6, 8, 10], ![7, 8, 11], ![8, 10, 11], ![9, 10, 11]]

/-- The closed triangular face `j` of the canonical icosahedron. -/
private noncomputable def face (j : Fin 20) : Set (Fin 3 → ℝ) :=
  convexHull ℝ (Set.range fun k => vertex (faceIdx j k))

/-- A point of `ℝ³` with rational coordinates. -/
private def IsRat (x : Fin 3 → ℝ) : Prop := ∃ q : Fin 3 → ℚ, ∀ c, x c = q c

/-- Face `j` of the placed icosahedron `t + s R I` contains a rational point. -/
private def HasRatPoint (t : Fin 3 → ℝ) (s : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 20) : Prop :=
  ∃ x ∈ face j, IsRat (t + s • (R *ᵥ x))

end Icosahedron

end

section

/-!
# A field automorphism of `ℂ` sending `√5` to `-√5`

`K₀ = QuadraticAlgebra ℚ 1 1 = ℚ(ω)`, `ω² = 1 + ω`, embeds into `ℂ` by `ω ↦ φ`.
Choose a transcendence basis `B` of `ℂ` over `K₀`; then `ℂ` is an algebraic closure of
`S = K₀[B] ≅ MvPolynomial B K₀`.  Galois conjugation on coefficients is a ring automorphism
of `S`, and `IsAlgClosure.equivOfEquiv` extends it to `ℂ`.
-/

namespace Icosahedron

noncomputable section

/-- `ℚ(φ)` as an abstract quadratic field. -/
private abbrev K₀ := QuadraticAlgebra ℚ 1 1

theorem no_rat_golden (r : ℚ) : r ^ 2 ≠ 1 + 1 * r := by
  intro hr
  have h5 : ((2 * r - 1 : ℚ) : ℝ) ^ 2 = 5 := by
    have : (2 * r - 1) ^ 2 = (5 : ℚ) := by linear_combination 4 * hr
    exact_mod_cast this
  have hirr : Irrational (Real.sqrt 5) := by
    simpa using Nat.Prime.irrational_sqrt (by norm_num : Nat.Prime 5)
  have hsq : Real.sqrt 5 = |((2 * r - 1 : ℚ) : ℝ)| := by
    rw [← h5, Real.sqrt_sq_eq_abs]
  exact hirr ⟨|2 * r - 1|, by rw [hsq]; push_cast; rfl⟩

private instance : Fact (∀ r : ℚ, r ^ 2 ≠ 1 + 1 * r) := ⟨no_rat_golden⟩

/-- The golden ratio in `ℂ`. -/
private def φc : ℂ := ((1 + Real.sqrt 5) / 2 : ℝ)

theorem φc_sq : φc * φc = (1 : ℚ) • (1 : ℂ) + (1 : ℚ) • φc := by
  have h : Real.sqrt 5 * Real.sqrt 5 = 5 := Real.mul_self_sqrt (by norm_num)
  have h' : (Real.sqrt 5 : ℂ) * Real.sqrt 5 = 5 := by exact_mod_cast h
  simp only [φc, one_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
    Complex.ofReal_ofNat]
  linear_combination (1 / 4 : ℂ) * h'

/-- Embedding `K₀ → ℂ`, `ω ↦ φ`. -/
private def ι : K₀ →ₐ[ℚ] ℂ := QuadraticAlgebra.lift ⟨φc, φc_sq⟩

theorem ι_apply (z : K₀) : ι z = (z.re : ℂ) + (z.im : ℂ) * φc := by
  change z.re • (1 : ℂ) + z.im • φc = _
  rw [Rat.smul_def, Rat.smul_def, mul_one]

/-- There is a field automorphism of `ℂ` exchanging `φ` with its conjugate `1 - φ`. -/
theorem exists_conj_aut : ∃ τ : ℂ ≃+* ℂ, τ φc = 1 - φc := by
  let _ : Algebra K₀ ℂ := ι.toRingHom.toAlgebra
  have : FaithfulSMul K₀ ℂ :=
    (faithfulSMul_iff_algebraMap_injective K₀ ℂ).mpr ι.toRingHom.injective
  obtain ⟨s, hs⟩ := exists_isTranscendenceBasis K₀ ℂ
  let S := Algebra.adjoin K₀ (Set.range ((↑) : s → ℂ))
  have : IsAlgClosure S ℂ := IsAlgClosed.isAlgClosure_of_transcendence_basis _ hs
  let aev := hs.1.aevalEquiv
  let hSR : S ≃+* S := aev.symm.toRingEquiv.trans
    ((MvPolynomial.mapEquiv s (starRingAut : K₀ ≃+* K₀)).trans aev.toRingEquiv)
  refine ⟨IsAlgClosure.equivOfEquiv ℂ ℂ hSR, ?_⟩
  have hω : φc = algebraMap S ℂ (algebraMap K₀ S QuadraticAlgebra.omega) := by
    change φc = ι QuadraticAlgebra.omega
    simp [ι_apply]
  have hS : hSR (algebraMap K₀ S QuadraticAlgebra.omega) =
      algebraMap K₀ S (star QuadraticAlgebra.omega) := by
    simp only [hSR, RingEquiv.trans_apply,
      AlgEquiv.coe_ringEquiv, AlgEquiv.commutes, MvPolynomial.mapEquiv_apply]
    rw [← MvPolynomial.C_eq_algebraMap (R := K₀), MvPolynomial.map_C]
    exact aev.commutes _
  rw [hω, IsAlgClosure.equivOfEquiv_algebraMap, hS]
  change ι (star QuadraticAlgebra.omega) = 1 - ι QuadraticAlgebra.omega
  simp [ι_apply, QuadraticAlgebra.omega]
  ring

/-- The same automorphism sends `√5` to `-√5`. -/
theorem exists_aut_sqrt5 : ∃ τ : ℂ ≃+* ℂ, τ φc = 1 - φc ∧ τ (Real.sqrt 5 : ℂ) = -Real.sqrt 5 := by
  obtain ⟨τ, hτ⟩ := exists_conj_aut
  refine ⟨τ, hτ, ?_⟩
  have h5 : (Real.sqrt 5 : ℂ) = 2 * φc - 1 := by
    simp only [φc, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  rw [h5, map_sub, map_mul, map_one, hτ, map_ofNat]
  ring

end

end Icosahedron

end

section

/-!
# Face planes of the canonical icosahedron

Every face `j` lies in the plane `n_j · x = φ²`; faces `i` and `opp i` (`i < 10`) are
opposite: `-face (opp i) ⊆ face i`.  The conjugate normals `n_j'` replace `φ` by `1 - φ`.
-/

namespace Icosahedron

open Matrix

/-- Outward normals, coded as `a + b φ`, normalized so that `n_j · v = φ²` on face `j`. -/
private def nCode : Fin 20 → Fin 3 → ℤ × ℤ := ![
  ![(1, 0), (1, 0), (1, 0)],       -- 0
  ![(0, 0), (0, 1), (-1, 1)],      -- 1: (0, φ, φ-1)
  ![(-1, 1), (0, 0), (0, 1)],      -- 2: (φ-1, 0, φ)
  ![(1, -1), (0, 0), (0, 1)],      -- 3: (1-φ, 0, φ)
  ![(-1, 0), (1, 0), (1, 0)],      -- 4
  ![(0, 1), (-1, 1), (0, 0)],      -- 5: (φ, φ-1, 0)
  ![(1, 0), (1, 0), (-1, 0)],      -- 6
  ![(0, 0), (0, 1), (1, -1)],      -- 7: (0, φ, 1-φ)
  ![(0, 1), (1, -1), (0, 0)],      -- 8: (φ, 1-φ, 0)
  ![(1, 0), (-1, 0), (1, 0)],      -- 9
  ![(-1, 1), (0, 0), (0, -1)],     -- 10: (φ-1, 0, -φ)
  ![(-1, 0), (1, 0), (-1, 0)],     -- 11
  ![(1, -1), (0, 0), (0, -1)],     -- 12: (1-φ, 0, -φ)
  ![(1, 0), (-1, 0), (-1, 0)],     -- 13
  ![(0, 0), (0, -1), (-1, 1)],     -- 14: (0, -φ, φ-1)
  ![(0, 0), (0, -1), (1, -1)],     -- 15: (0, -φ, 1-φ)
  ![(-1, 0), (-1, 0), (1, 0)],     -- 16
  ![(0, -1), (-1, 1), (0, 0)],     -- 17: (-φ, φ-1, 0)
  ![(0, -1), (1, -1), (0, 0)],     -- 18: (-φ, 1-φ, 0)
  ![(-1, 0), (-1, 0), (-1, 0)]]    -- 19

/-- The face opposite to face `i`, for the representatives `i = 0, …, 9`. -/
private def opp : Fin 10 → Fin 20 := ![19, 15, 12, 10, 13, 18, 16, 14, 17, 11]

/-- Representative `i : Fin 10` as a face index. -/
private def rep (i : Fin 10) : Fin 20 := ⟨i.1, by omega⟩

private noncomputable def normal (j : Fin 20) : Fin 3 → ℝ := fun c => ev (nCode j c)

/-- Conjugate value `a + b (1 - φ)`. -/
private noncomputable def evc (x : ℤ × ℤ) : ℝ := x.1 + x.2 * (1 - φ)

private noncomputable def normalConj (j : Fin 20) : Fin 3 → ℝ := fun c => evc (nCode j c)

theorem φ_sq : φ ^ 2 = φ + 1 := by
  have h : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  unfold φ
  linear_combination (1 / 4 : ℝ) * h

theorem normal_dot_vertex (j : Fin 20) (k : Fin 3) :
    normal j ⬝ᵥ vertex (faceIdx j k) = φ ^ 2 := by
  have h := φ_sq
  fin_cases j <;> fin_cases k <;>
    simp [normal, vertex, ev, nCode, vtxCode, faceIdx, dotProduct, Fin.sum_univ_three] <;>
    linarith

theorem convex_hyperplane (w : Fin 3 → ℝ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | w ⬝ᵥ x = c} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq] at *
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hx, hy, smul_eq_mul, smul_eq_mul]
  linear_combination c * hab

theorem convex_gt (w : Fin 3 → ℝ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | c < w ⬝ᵥ x} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, dotProduct_add, dotProduct_smul, smul_eq_mul] at *
  rcases ha.lt_or_eq with ha | ha
  · have h1 := mul_pos ha (sub_pos.2 hx)
    have h2 := mul_nonneg hb (sub_pos.2 hy).le
    have h3 : c = a * c + b * c := by rw [← add_mul, hab, one_mul]
    rw [h3]
    nlinarith
  · subst ha; simp at hab; subst hab; simpa using hy

theorem convex_lt (w : Fin 3 → ℝ) (c : ℝ) : Convex ℝ {x : Fin 3 → ℝ | w ⬝ᵥ x < c} := by
  have := convex_gt (-w) (-c)
  simpa [neg_dotProduct, neg_lt_neg_iff] using this

theorem normal_dot_of_mem (j : Fin 20) {x : Fin 3 → ℝ} (hx : x ∈ face j) :
    normal j ⬝ᵥ x = φ ^ 2 := by
  have hsub : face j ⊆ {x | normal j ⬝ᵥ x = φ ^ 2} := by
    apply convexHull_min _ (convex_hyperplane _ _)
    rintro _ ⟨k, rfl⟩
    exact normal_dot_vertex j k
  exact hsub hx

theorem convex_face (j : Fin 20) : Convex ℝ (face j) := convex_convexHull ℝ _

theorem ev_neg (x : ℤ × ℤ) : ev (-x) = -ev x := by
  simp [ev]; ring

theorem opp_vertex (i : Fin 10) (k : Fin 3) :
    ∃ k' : Fin 3, vtxCode (faceIdx (opp i) k) = -vtxCode (faceIdx (rep i) k') := by
  revert i k; decide

theorem neg_mem_face_of_mem_opp (i : Fin 10) {x : Fin 3 → ℝ} (hx : x ∈ face (opp i)) :
    -x ∈ face (rep i) := by
  have hsub : face (opp i) ⊆ -face (rep i) := by
    apply convexHull_min _ ((convex_face _).neg)
    rintro _ ⟨k, rfl⟩
    obtain ⟨k', hk'⟩ := opp_vertex i k
    show -vertex (faceIdx (opp i) k) ∈ face (rep i)
    have : -vertex (faceIdx (opp i) k) = vertex (faceIdx (rep i) k') := by
      funext c
      simp only [vertex, Pi.neg_apply, hk', ev_neg, neg_neg]
    rw [this]
    exact subset_convexHull ℝ _ ⟨k', rfl⟩
  exact hsub hx

/-- A linear functional strictly above (or below) `c` on all three vertices stays so on the
whole face. -/
theorem gt_on_face (j : Fin 20) (w : Fin 3 → ℝ) (c : ℝ)
    (h : ∀ k, c < w ⬝ᵥ vertex (faceIdx j k)) {x : Fin 3 → ℝ} (hx : x ∈ face j) : c < w ⬝ᵥ x := by
  have hsub : face j ⊆ {x | c < w ⬝ᵥ x} := by
    apply convexHull_min _ (convex_gt _ _)
    rintro _ ⟨k, rfl⟩
    exact h k
  exact hsub hx

theorem lt_on_face (j : Fin 20) (w : Fin 3 → ℝ) (c : ℝ)
    (h : ∀ k, w ⬝ᵥ vertex (faceIdx j k) < c) {x : Fin 3 → ℝ} (hx : x ∈ face j) : w ⬝ᵥ x < c := by
  have hsub : face j ⊆ {x | w ⬝ᵥ x < c} := by
    apply convexHull_min _ (convex_lt _ _)
    rintro _ ⟨k, rfl⟩
    exact h k
  exact hsub hx

end Icosahedron

end

section

/-!
# Reduction to ten triangles in `ℂ`

If every face of `t + s R I` contains a rational point, then for the automorphism `τ` of `ℂ`
with `τ φ = 1 - φ` the complex orthogonal matrix `T = (R^τ)ᵀ R` has the property that for
all real `α, β` the ten conjugate face intervals of `A = α Re T + β Im T` share a point.
-/

namespace Icosahedron

open Matrix Complex

/-- Conjugate face functional at the vertices of the ten representative faces. -/
private noncomputable def fval (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) : ℝ :=
  normalConj (rep i) ⬝ᵥ (A *ᵥ vertex (faceIdx (rep i) k))

/-- The ten intervals `[min_k fval A i k, max_k fval A i k]` have no common point. -/
private def Separated (A : Matrix (Fin 3) (Fin 3) ℝ) : Prop :=
  ∀ c : ℝ, ∃ i : Fin 10, (∀ k, c < fval A i k) ∨ (∀ k, fval A i k < c)

/-- Centering: rational points on opposite faces give a rational point on the centered face. -/
theorem centered_point (t : Fin 3 → ℝ) (s : ℝ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (h : ∀ j, HasRatPoint t s R j) (i : Fin 10) :
    ∃ m ∈ face (rep i), ∃ p : Fin 3 → ℚ, ∀ c, s * (R *ᵥ m) c = p c := by
  obtain ⟨x, hx, q, hq⟩ := h (rep i)
  obtain ⟨x', hx', q', hq'⟩ := h (opp i)
  refine ⟨(1 / 2 : ℝ) • x + (1 / 2 : ℝ) • (-x'), ?_, fun c => (q c - q' c) / 2, ?_⟩
  · exact convex_face _ hx (neg_mem_face_of_mem_opp i hx') (by norm_num) (by norm_num)
      (by norm_num)
  · intro c
    have e1 := hq c
    have e2 := hq' c
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at e1 e2
    simp only [mulVec_add, mulVec_smul, mulVec_neg, Pi.add_apply, Pi.smul_apply, Pi.neg_apply,
      smul_eq_mul]
    push_cast
    linarith

theorem orth_transpose_mul {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : Rᵀ * R = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).1 hR
  simpa [Matrix.star_eq_conjTranspose] using this

theorem orth_mul_transpose {R : Matrix (Fin 3) (Fin 3) ℝ}
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) : R * Rᵀ = 1 := by
  have := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).1 hR
  simpa [Matrix.star_eq_conjTranspose] using this

theorem dot_rot_rot {R : Matrix (Fin 3) (Fin 3) ℝ} (hR : Rᵀ * R = 1) (u v : Fin 3 → ℝ) :
    (R *ᵥ u) ⬝ᵥ (R *ᵥ v) = u ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← vecMul_transpose, vecMul_vecMul, hR, vecMul_one]

theorem ofReal_φ : ((φ : ℝ) : ℂ) = φc := rfl

theorem τ_ev (τ : ℂ ≃+* ℂ) (hτ : τ φc = 1 - φc) (x : ℤ × ℤ) :
    τ ((ev x : ℝ) : ℂ) = ((evc x : ℝ) : ℂ) := by
  simp only [ev, evc, ofReal_add, ofReal_mul, ofReal_intCast, ofReal_sub, ofReal_one,
    map_add, map_mul, map_intCast]
  rw [show ((φ : ℝ) : ℂ) = φc from rfl, hτ]

/-- Splitting a real bilinear expression in a complex matrix into real and imaginary parts. -/
theorem split_re_im (T : Matrix (Fin 3) (Fin 3) ℂ) (u v : Fin 3 → ℝ) :
    (∑ d, (u d : ℂ) * ∑ e, T d e * (v e : ℂ)) =
      ((u ⬝ᵥ (T.map re *ᵥ v) : ℝ) : ℂ) + ((u ⬝ᵥ (T.map im *ᵥ v) : ℝ) : ℂ) * I := by
  apply Complex.ext <;>
    simp [dotProduct, mulVec, Fin.sum_univ_three, Complex.mul_re, Complex.mul_im]

theorem reduction (t : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (h : ∀ j, HasRatPoint t s R j) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℂ, Tᵀ * T = 1 ∧ T.det = 1 ∧
      ∀ α β : ℝ, ¬ Separated (α • T.map re + β • T.map im) := by
  obtain ⟨τ, hτ, -⟩ := exists_aut_sqrt5
  have hRR := orth_transpose_mul hR
  have hRR' := orth_mul_transpose hR
  let Rc : Matrix (Fin 3) (Fin 3) ℂ := R.map ofRealHom
  let Rt : Matrix (Fin 3) (Fin 3) ℂ := Rc.map τ.toRingHom
  let T := Rtᵀ * Rc
  -- the key identity on each representative face
  have key : ∀ i : Fin 10, ∃ m ∈ face (rep i),
      (s : ℂ) * (∑ d, (normalConj (rep i) d : ℂ) * ∑ e, T d e * (m e : ℂ)) =
        τ (s : ℂ) * (1 - φc) ^ 2 := by
    intro i
    obtain ⟨m, hm, p, hp⟩ := centered_point t s R h i
    refine ⟨m, hm, ?_⟩
    have hplane := normal_dot_of_mem (rep i) hm
    have hreal : (∑ c, ((p c : ℚ) : ℝ) * ∑ d, R c d * normal (rep i) d) = s * φ ^ 2 := by
      have e : (fun c => ((p c : ℚ) : ℝ)) = s • (R *ᵥ m) := by
        funext c; simp [← hp c]
      have : (∑ c, ((p c : ℚ) : ℝ) * ∑ d, R c d * normal (rep i) d) =
          (fun c => ((p c : ℚ) : ℝ)) ⬝ᵥ (R *ᵥ normal (rep i)) := by
        simp [dotProduct, mulVec]
      rw [this, e, smul_dotProduct, dot_rot_rot hRR, dotProduct_comm, hplane, smul_eq_mul]
    have hC : (∑ c, ((p c : ℚ) : ℂ) * ∑ d, (R c d : ℂ) * (normal (rep i) d : ℂ)) =
        (s : ℂ) * φc ^ 2 := by
      have := congrArg (fun x : ℝ => (x : ℂ)) hreal
      simpa [ofReal_sum, ofReal_mul, ofReal_φ] using this
    have hτC := congrArg τ hC
    simp only [map_sum, map_mul, map_ratCast, map_pow, hτ] at hτC
    have hn : ∀ d, τ ((normal (rep i) d : ℝ) : ℂ) = ((normalConj (rep i) d : ℝ) : ℂ) :=
      fun d => τ_ev τ hτ _
    simp only [hn] at hτC
    have hpC : ∀ c, ((p c : ℚ) : ℂ) = (s : ℂ) * ∑ e, (R c e : ℂ) * (m e : ℂ) := by
      intro c
      have := congrArg (fun x : ℝ => (x : ℂ)) (hp c)
      simpa [mulVec, dotProduct, ofReal_sum, ofReal_mul] using this.symm
    simp only [hpC] at hτC
    rw [← hτC]
    simp only [T, Rt, Rc, mul_apply, transpose_apply, map_apply, ofRealHom_eq_coe,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Fin.sum_univ_three]
    ring
  refine ⟨T, ?_, ?_, ?_⟩
  · -- orthogonality
    have h1 : Rcᵀ * Rc = 1 := by
      simp only [Rc, ← transpose_map, ← Matrix.map_mul, hRR, Matrix.map_one _ (map_zero _)
        (map_one _)]
    have h2 : Rt * Rtᵀ = 1 := by
      have : Rc * Rcᵀ = 1 := by
        simp only [Rc, ← transpose_map, ← Matrix.map_mul, hRR', Matrix.map_one _ (map_zero _)
          (map_one _)]
      simp only [Rt, ← transpose_map, ← Matrix.map_mul, this, Matrix.map_one _ (map_zero _)
        (map_one _)]
    calc Tᵀ * T = Rcᵀ * (Rt * Rtᵀ) * Rc := by
          simp only [T, transpose_mul, transpose_transpose, Matrix.mul_assoc]
      _ = 1 := by rw [h2, Matrix.mul_one, h1]
  · -- determinant
    have hdet : R.det = 1 ∨ R.det = -1 := by
      have : R.det * R.det = 1 := by
        have := congrArg Matrix.det hRR
        rwa [det_mul, det_transpose, det_one] at this
      rcases mul_self_eq_one_iff.1 this with h | h <;> simp [h]
    have hc : Rc.det = (R.det : ℂ) := by
      simp only [Rc]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det]; rfl
    have ht : Rt.det = τ (R.det : ℂ) := by
      simp only [Rt]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hc]; rfl
    simp only [T, det_mul, det_transpose, ht, hc]
    rcases hdet with h | h <;> simp [h]
  · -- no separation
    intro α β hsep
    let κ : ℂ := τ (s : ℂ) * (1 - φc) ^ 2 / s
    obtain ⟨i, hi⟩ := hsep (α * κ.re + β * κ.im)
    obtain ⟨m, hm, hk⟩ := key i
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hval : (∑ d, (normalConj (rep i) d : ℂ) * ∑ e, T d e * (m e : ℂ)) = κ := by
      rw [eq_div_iff hsC, mul_comm, hk]
    rw [split_re_im] at hval
    have hre := congrArg Complex.re hval
    have him := congrArg Complex.im hval
    simp at hre him
    have hA : normalConj (rep i) ⬝ᵥ ((α • T.map re + β • T.map im) *ᵥ m) =
        α * κ.re + β * κ.im := by
      rw [add_mulVec, smul_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_smul, hre, him, smul_eq_mul, smul_eq_mul]
    rw [dotProduct_mulVec] at hA
    rcases hi with hi | hi
    · have := gt_on_face (rep i) _ _ (fun k => by
        have := hi k; rwa [fval, dotProduct_mulVec] at this) hm
      linarith
    · have := lt_on_face (rep i) _ _ (fun k => by
        have := hi k; rwa [fval, dotProduct_mulVec] at this) hm
      linarith

end Icosahedron

end

section
/-!
# Kernel-evaluable separation checker

Everything here is written for `decide +kernel`: only `Nat` arithmetic through `Nat.add`,
`Nat.mul`, `Nat.sub`, `Nat.ble` (accelerated by the kernel), `cond`, structures and explicit
`Nat.rec` (no well-founded or `brecOn` recursion).

* `ZP`: an element `(ap - an) + (bp - bn) φ` of `ℤ[φ]`.
* `SC`: a small constant `d a + d b φ` with digits `d 0 = 0, d 1 = 1, d 2 = -1`.
* `P6`: a polynomial `c0 + c1 s + c2 t + c3 s² + c4 s t + c5 t²` over `ℤ[φ]`.
* A cell of a chart square at level `m` and index `j` is `u = (2j+1-2^m + s)/2^(m+1)`,
  `s ∈ [-1,1]`; a `t`-interval at level `m` is `t = (2j+1-2^m + s)/2^m`.
-/

namespace Icosahedron.K

private structure ZP where
  ap : Nat
  an : Nat
  bp : Nat
  bn : Nat

namespace ZP

private def zero : ZP := ⟨0, 0, 0, 0⟩

private def add (x y : ZP) : ZP :=
  ⟨Nat.add x.ap y.ap, Nat.add x.an y.an, Nat.add x.bp y.bp, Nat.add x.bn y.bn⟩

private def neg (x : ZP) : ZP := ⟨x.an, x.ap, x.bn, x.bp⟩

private def sub (x y : ZP) : ZP :=
  ⟨Nat.add x.ap y.an, Nat.add x.an y.ap, Nat.add x.bp y.bn, Nat.add x.bn y.bp⟩

/-- `(a + b φ) φ = b + (a + b) φ`. -/
private def mulPhi (x : ZP) : ZP := ⟨x.bp, x.bn, Nat.add x.ap x.bp, Nat.add x.an x.bn⟩

private def smulN (k : Nat) (x : ZP) : ZP :=
  ⟨Nat.mul k x.ap, Nat.mul k x.an, Nat.mul k x.bp, Nat.mul k x.bn⟩

private def mul (x y : ZP) : ZP :=
  let acp := Nat.add (Nat.mul x.ap y.ap) (Nat.mul x.an y.an)
  let acn := Nat.add (Nat.mul x.ap y.an) (Nat.mul x.an y.ap)
  let bdp := Nat.add (Nat.mul x.bp y.bp) (Nat.mul x.bn y.bn)
  let bdn := Nat.add (Nat.mul x.bp y.bn) (Nat.mul x.bn y.bp)
  let adp := Nat.add (Nat.mul x.ap y.bp) (Nat.mul x.an y.bn)
  let adn := Nat.add (Nat.mul x.ap y.bn) (Nat.mul x.an y.bp)
  let bcp := Nat.add (Nat.mul x.bp y.ap) (Nat.mul x.bn y.an)
  let bcn := Nat.add (Nat.mul x.bp y.an) (Nat.mul x.bn y.ap)
  ⟨Nat.add acp bdp, Nat.add acn bdn, Nat.add (Nat.add adp bcp) bdp,
    Nat.add (Nat.add adn bcn) bdn⟩

/-- Exact test `0 ≤ a + b φ`, i.e. `0 ≤ u + b √5` with `u = 2a + b`. -/
private def nonneg (x : ZP) : Bool :=
  let up := Nat.add (Nat.add x.ap x.ap) x.bp
  let un := Nat.add (Nat.add x.an x.an) x.bn
  cond (Nat.ble un up)
    (cond (Nat.ble x.bn x.bp) true
      (Nat.ble (Nat.mul 5 (Nat.mul (Nat.sub x.bn x.bp) (Nat.sub x.bn x.bp)))
        (Nat.mul (Nat.sub up un) (Nat.sub up un))))
    (cond (Nat.ble x.bn x.bp)
      (Nat.ble (Nat.mul (Nat.sub un up) (Nat.sub un up))
        (Nat.mul 5 (Nat.mul (Nat.sub x.bp x.bn) (Nat.sub x.bp x.bn))))
      false)

private def pos (x : ZP) : Bool := !(nonneg (neg x))

private def abs (x : ZP) : ZP := cond (nonneg x) x (neg x)

private def min0 (x : ZP) : ZP := cond (nonneg x) zero x

/-- `x ≤ y`. -/
private def le (x y : ZP) : Bool := nonneg (sub y x)

end ZP

/-- Small constant `d a + d b φ`, digits `0 ↦ 0`, `1 ↦ 1`, otherwise `-1`. -/
private structure SC where
  a : Nat
  b : Nat

private def dig (t : Nat) (x : ZP) : ZP :=
  Nat.casesOn (motive := fun _ => ZP) t ZP.zero
    (fun t' => Nat.casesOn (motive := fun _ => ZP) t' x (fun _ => ZP.neg x))

private def SC.mul (k : SC) (x : ZP) : ZP := ZP.add (dig k.a x) (dig k.b (ZP.mulPhi x))

/-- Negated digit. -/
private def ndig (t : Nat) : Nat := Nat.casesOn (motive := fun _ => Nat) t 0 (fun t' => Nat.casesOn
  (motive := fun _ => Nat) t' 2 (fun _ => 1))

private def SC.neg (k : SC) : SC := ⟨ndig k.a, ndig k.b⟩

private structure P6 where
  c0 : ZP
  c1 : ZP
  c2 : ZP
  c3 : ZP
  c4 : ZP
  c5 : ZP

namespace P6

private def zero : P6 := ⟨ZP.zero, ZP.zero, ZP.zero, ZP.zero, ZP.zero, ZP.zero⟩

private def add (p q : P6) : P6 :=
  ⟨ZP.add p.c0 q.c0, ZP.add p.c1 q.c1, ZP.add p.c2 q.c2, ZP.add p.c3 q.c3,
    ZP.add p.c4 q.c4, ZP.add p.c5 q.c5⟩

private def sub (p q : P6) : P6 :=
  ⟨ZP.sub p.c0 q.c0, ZP.sub p.c1 q.c1, ZP.sub p.c2 q.c2, ZP.sub p.c3 q.c3,
    ZP.sub p.c4 q.c4, ZP.sub p.c5 q.c5⟩

private def neg (p : P6) : P6 :=
  ⟨ZP.neg p.c0, ZP.neg p.c1, ZP.neg p.c2, ZP.neg p.c3, ZP.neg p.c4, ZP.neg p.c5⟩

/-- Multiply by a `ℤ[φ]` constant. -/
private def smul (k : ZP) (p : P6) : P6 :=
  ⟨ZP.mul k p.c0, ZP.mul k p.c1, ZP.mul k p.c2, ZP.mul k p.c3, ZP.mul k p.c4, ZP.mul k p.c5⟩

/-- Multiply the non-constant part by a `ℤ[φ]` constant (constant slot becomes zero). -/
private def smulTail (k : ZP) (p : P6) : P6 :=
  ⟨ZP.zero, ZP.mul k p.c1, ZP.mul k p.c2, ZP.mul k p.c3, ZP.mul k p.c4, ZP.mul k p.c5⟩

/-- Multiply by a small constant. -/
private def smulSC (k : SC) (p : P6) : P6 :=
  ⟨k.mul p.c0, k.mul p.c1, k.mul p.c2, k.mul p.c3, k.mul p.c4, k.mul p.c5⟩

/-- Multiply by a signed natural number (`true` = negative). -/
private def smulS (neg : Bool) (k : Nat) (p : P6) : P6 :=
  let q : P6 := ⟨ZP.smulN k p.c0, ZP.smulN k p.c1, ZP.smulN k p.c2, ZP.smulN k p.c3,
    ZP.smulN k p.c4, ZP.smulN k p.c5⟩
  cond neg (P6.neg q) q

/-- Lower bound of the non-constant part on `[-1,1]²`. -/
private def lbRest (p : P6) : ZP :=
  ZP.sub (ZP.add (ZP.min0 p.c3) (ZP.min0 p.c5))
    (ZP.add (ZP.add (ZP.abs p.c1) (ZP.abs p.c2)) (ZP.abs p.c4))

/-- Sum of absolute values of the non-constant coefficients. -/
private def l1 (p : P6) : ZP :=
  ZP.add (ZP.add (ZP.add (ZP.abs p.c1) (ZP.abs p.c2)) (ZP.add (ZP.abs p.c3) (ZP.abs p.c4)))
    (ZP.abs p.c5)

end P6

private structure V3 (α : Type) where
  x : α
  y : α
  z : α

/-! ## Forms for one pair of faces -/

private def fconst (a w : V3 P6) : ZP :=
  ZP.add (ZP.add (ZP.mul a.x.c0 w.x.c0) (ZP.mul a.y.c0 w.y.c0)) (ZP.mul a.z.c0 w.z.c0)

/-- Block-1 part `ã · w⁰`. -/
private def fP (a w : V3 P6) : P6 :=
  P6.add (P6.add (P6.smulTail w.x.c0 a.x) (P6.smulTail w.y.c0 a.y)) (P6.smulTail w.z.c0 a.z)

/-- Block-2 part `a⁰ · w̃`. -/
private def fQ (a w : V3 P6) : P6 :=
  P6.add (P6.add (P6.smulTail a.x.c0 w.x) (P6.smulTail a.y.c0 w.y)) (P6.smulTail a.z.c0 w.z)

/-- Bound for the cross part `|ã · w̃|`. -/
private def fX (a w : V3 P6) : ZP :=
  ZP.add (ZP.add (ZP.mul (P6.l1 a.x) (P6.l1 w.x)) (ZP.mul (P6.l1 a.y) (P6.l1 w.y)))
    (ZP.mul (P6.l1 a.z) (P6.l1 w.z))

/-- Lower bound of `a1 · w1 - a2 · w2` over the cell. -/
private def formLB (a1 w1 a2 w2 : V3 P6) : ZP :=
  ZP.sub
    (ZP.add (ZP.add (ZP.sub (fconst a1 w1) (fconst a2 w2))
      (P6.lbRest (P6.sub (fP a1 w1) (fP a2 w2)))) (P6.lbRest (P6.sub (fQ a1 w1) (fQ a2 w2))))
    (ZP.add (fX a1 w1) (fX a2 w2))

/-- All nine forms `f(i1,k) - f(i2,k')` are positive on the cell. -/
private def pairOK (A : Nat → V3 P6) (W : Nat → Nat → V3 P6) (i1 i2 : Nat) : Bool :=
  let a1 := A i1
  let a2 := A i2
  let g := fun k k' => ZP.pos (formLB a1 (W i1 k) a2 (W i2 k'))
  g 0 0 && g 0 1 && g 0 2 && g 1 0 && g 1 1 && g 1 2 && g 2 0 && g 2 1 && g 2 2

/-! ## Choice of the pair at the cell centre -/

private def cval (A : Nat → V3 P6) (W : Nat → Nat → V3 P6) (i k : Nat) : ZP := fconst (A i) (W i k)

private def zmin (x y : ZP) : ZP := cond (ZP.le x y) x y
private def zmax (x y : ZP) : ZP := cond (ZP.le x y) y x

private def lo (A : Nat → V3 P6) (W : Nat → Nat → V3 P6) (i : Nat) : ZP :=
  zmin (zmin (cval A W i 0) (cval A W i 1)) (cval A W i 2)

private def hi (A : Nat → V3 P6) (W : Nat → Nat → V3 P6) (i : Nat) : ZP :=
  zmax (zmax (cval A W i 0) (cval A W i 1)) (cval A W i 2)

/-- Index in `0, …, n` maximizing `f`, scanning downwards. -/
private def argmaxUpTo (f : Nat → ZP) (n : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat × ZP) (0, f 0)
    (fun k ih => cond (ZP.le ih.2 (f (Nat.succ k))) (Nat.succ k, f (Nat.succ k)) ih) n).1

private def argminUpTo (f : Nat → ZP) (n : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat × ZP) (0, f 0)
    (fun k ih => cond (ZP.le (f (Nat.succ k)) ih.2) (Nat.succ k, f (Nat.succ k)) ih) n).1

private def cellOK (A : Nat → V3 P6) (W : Nat → Nat → V3 P6) : Bool :=
  let i1 := argmaxUpTo (lo A W) 9
  let i2 := argminUpTo (hi A W) 9
  Nat.blt i1 10 && Nat.blt i2 10 && pairOK A W i1 i2

/-! ## Geometry data -/

/-- Conjugate normals `n'_i` of the representative faces `0, …, 9`. -/
private def nSC (i c : Nat) : SC :=
  match i, c with
  | 0, _ => ⟨1, 0⟩
  | 1, 0 => ⟨0, 0⟩ | 1, 1 => ⟨1, 2⟩ | 1, 2 => ⟨0, 2⟩
  | 2, 0 => ⟨0, 2⟩ | 2, 1 => ⟨0, 0⟩ | 2, 2 => ⟨1, 2⟩
  | 3, 0 => ⟨0, 1⟩ | 3, 1 => ⟨0, 0⟩ | 3, 2 => ⟨1, 2⟩
  | 4, 0 => ⟨2, 0⟩ | 4, 1 => ⟨1, 0⟩ | 4, 2 => ⟨1, 0⟩
  | 5, 0 => ⟨1, 2⟩ | 5, 1 => ⟨0, 2⟩ | 5, 2 => ⟨0, 0⟩
  | 6, 0 => ⟨1, 0⟩ | 6, 1 => ⟨1, 0⟩ | 6, 2 => ⟨2, 0⟩
  | 7, 0 => ⟨0, 0⟩ | 7, 1 => ⟨1, 2⟩ | 7, 2 => ⟨0, 1⟩
  | 8, 0 => ⟨1, 2⟩ | 8, 1 => ⟨0, 1⟩ | 8, 2 => ⟨0, 0⟩
  | 9, 0 => ⟨1, 0⟩ | 9, 1 => ⟨2, 0⟩ | 9, 2 => ⟨1, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Vertex coordinates. -/
private def vSC (j c : Nat) : SC :=
  match j, c with
  | 0, 0 => ⟨0, 0⟩ | 0, 1 => ⟨1, 0⟩ | 0, 2 => ⟨0, 1⟩
  | 1, 0 => ⟨1, 0⟩ | 1, 1 => ⟨0, 1⟩ | 1, 2 => ⟨0, 0⟩
  | 2, 0 => ⟨0, 1⟩ | 2, 1 => ⟨0, 0⟩ | 2, 2 => ⟨1, 0⟩
  | 3, 0 => ⟨0, 0⟩ | 3, 1 => ⟨1, 0⟩ | 3, 2 => ⟨0, 2⟩
  | 4, 0 => ⟨1, 0⟩ | 4, 1 => ⟨0, 2⟩ | 4, 2 => ⟨0, 0⟩
  | 5, 0 => ⟨0, 1⟩ | 5, 1 => ⟨0, 0⟩ | 5, 2 => ⟨2, 0⟩
  | 6, 0 => ⟨0, 0⟩ | 6, 1 => ⟨2, 0⟩ | 6, 2 => ⟨0, 1⟩
  | 7, 0 => ⟨2, 0⟩ | 7, 1 => ⟨0, 1⟩ | 7, 2 => ⟨0, 0⟩
  | 8, 0 => ⟨0, 2⟩ | 8, 1 => ⟨0, 0⟩ | 8, 2 => ⟨1, 0⟩
  | 9, 0 => ⟨0, 0⟩ | 9, 1 => ⟨2, 0⟩ | 9, 2 => ⟨0, 2⟩
  | 10, 0 => ⟨2, 0⟩ | 10, 1 => ⟨0, 2⟩ | 10, 2 => ⟨0, 0⟩
  | 11, 0 => ⟨0, 2⟩ | 11, 1 => ⟨0, 0⟩ | 11, 2 => ⟨2, 0⟩
  | _, _ => ⟨0, 0⟩

/-- Vertex indices of the representative faces. -/
private def fIdx (i k : Nat) : Nat :=
  match i, k with
  | 0, 0 => 0 | 0, 1 => 1 | 0, 2 => 2
  | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 7
  | 2, 0 => 0 | 2, 1 => 2 | 2, 2 => 6
  | 3, 0 => 0 | 3, 1 => 6 | 3, 2 => 8
  | 4, 0 => 0 | 4, 1 => 7 | 4, 2 => 8
  | 5, 0 => 1 | 5, 1 => 2 | 5, 2 => 5
  | 6, 0 => 1 | 6, 1 => 3 | 6, 2 => 5
  | 7, 0 => 1 | 7, 1 => 3 | 7, 2 => 7
  | 8, 0 => 2 | 8, 1 => 4 | 8, 2 => 5
  | 9, 0 => 2 | 9, 1 => 4 | 9, 2 => 6
  | _, _ => 0

/-! ## Chart frames

Chart `ch = 2 p + e` (`p ∈ {0,1,2}`, `e ∈ {0,1}`): columns `e_i, σ e_j, σ e_k` with
`(i,j,k)` the `p`-th cyclic shift of `(0,1,2)` and `σ = (-1)^e`.  For a vector of constants
`κ` the chart gives `Pᵀ κ = (κ_i, σ κ_j, σ κ_k)`. -/

private def chartT (ch : Nat) (κ : Nat → SC) : V3 SC :=
  let p := Nat.div ch 2
  let sgn := fun (k : SC) => cond (Nat.beq (Nat.mod ch 2) 0) k k.neg
  cond (Nat.beq p 0) ⟨κ 0, sgn (κ 1), sgn (κ 2)⟩
    (cond (Nat.beq p 1) ⟨κ 1, sgn (κ 2), sgn (κ 0)⟩ ⟨κ 2, sgn (κ 0), sgn (κ 1)⟩)

/-- Integer constant `p - n` as `ZP`. -/
private def zI (p n : Nat) : ZP := ⟨p, n, 0, 0⟩

/-- Entries of `N² Rq(1,u,v,0)` with `u = (U + s)/N`, `v = (V + t)/N`, `U = up - un`,
`V = vp - vn`, as polynomials in `(s, t)`. Row `r`, column `c`. -/
private def rq (N up un vp vn : Nat) (r c : Nat) : P6 :=
  let N2 := Nat.mul N N
  let U2p := Nat.add (Nat.mul up up) (Nat.mul un un)
  let U2n := Nat.add (Nat.mul up un) (Nat.mul un up)
  let V2p := Nat.add (Nat.mul vp vp) (Nat.mul vn vn)
  let V2n := Nat.add (Nat.mul vp vn) (Nat.mul vn vp)
  let UVp := Nat.add (Nat.mul up vp) (Nat.mul un vn)
  let UVn := Nat.add (Nat.mul up vn) (Nat.mul un vp)
  let two := fun (x : Nat) => Nat.add x x
  match r, c with
  | 0, 0 => ⟨zI (Nat.add (Nat.add N2 U2p) V2n) (Nat.add U2n V2p), zI (two up) (two un),
      zI (two vn) (two vp), zI 1 0, zI 0 0, zI 0 1⟩
  | 0, 1 => ⟨zI (two UVp) (two UVn), zI (two vp) (two vn), zI (two up) (two un), zI 0 0,
      zI 2 0, zI 0 0⟩
  | 0, 2 => ⟨zI (two (Nat.mul N vp)) (two (Nat.mul N vn)), zI 0 0, zI (two N) 0, zI 0 0,
      zI 0 0, zI 0 0⟩
  | 1, 0 => ⟨zI (two UVp) (two UVn), zI (two vp) (two vn), zI (two up) (two un), zI 0 0,
      zI 2 0, zI 0 0⟩
  | 1, 1 => ⟨zI (Nat.add (Nat.add N2 U2n) V2p) (Nat.add U2p V2n), zI (two un) (two up),
      zI (two vp) (two vn), zI 0 1, zI 0 0, zI 1 0⟩
  | 1, 2 => ⟨zI (two (Nat.mul N un)) (two (Nat.mul N up)), zI 0 (two N), zI 0 0, zI 0 0,
      zI 0 0, zI 0 0⟩
  | 2, 0 => ⟨zI (two (Nat.mul N vn)) (two (Nat.mul N vp)), zI 0 0, zI 0 (two N), zI 0 0,
      zI 0 0, zI 0 0⟩
  | 2, 1 => ⟨zI (two (Nat.mul N up)) (two (Nat.mul N un)), zI (two N) 0, zI 0 0, zI 0 0,
      zI 0 0, zI 0 0⟩
  | _, _ => ⟨zI (Nat.add (Nat.add N2 U2n) V2n) (Nat.add U2p V2p), zI (two un) (two up),
      zI (two vn) (two vp), zI 0 1, zI 0 0, zI 0 1⟩

/-- `(N² Rq)ᵀ κ` for a vector of small constants. -/
private def rqT (N up un vp vn : Nat) (κ : V3 SC) : V3 P6 :=
  let col := fun c => P6.add (P6.add (P6.smulSC κ.x (rq N up un vp vn 0 c))
    (P6.smulSC κ.y (rq N up un vp vn 1 c))) (P6.smulSC κ.z (rq N up un vp vn 2 c))
  ⟨col 0, col 1, col 2⟩

/-- Block 1 of a chart square `(ju, jv)` at level `m`: `A i = (N² F)ᵀ n'_i`. -/
private def blockA (ch ju jv m : Nat) (i : Nat) : V3 P6 :=
  let M := Nat.pow 2 m
  rqT (Nat.add M M) (Nat.add (Nat.add ju ju) 1) M (Nat.add (Nat.add jv jv) 1) M
    (chartT ch (nSC i))

/-! ## Real case: `A = F · diag(σ((1-t²) I + 2 t J), 1 + t²)` -/

/-- Constant polynomial in slot `c0`, linear in `c1`, quadratic in `c3` (variable `s`). -/
private def tpoly (c0 c1 c3 : ZP) : P6 := ⟨c0, c1, ZP.zero, c3, ZP.zero, ZP.zero⟩

/-- `w = Nt² M(t) v` for `t = (T + s)/Nt`, `T = tp - tn`, sign `σ` (`true` = negative). -/
private def blockWr (sg : Bool) (jt m : Nat) (i k : Nat) : V3 P6 :=
  let Nt := Nat.pow 2 m
  let tp := Nat.add (Nat.add jt jt) 1
  let tn := Nt
  let N2 := Nat.mul Nt Nt
  let T2p := Nat.add (Nat.mul tp tp) (Nat.mul tn tn)
  let T2n := Nat.add (Nat.mul tp tn) (Nat.mul tn tp)
  -- x = σ (Nt² - (T+s)²), y = σ 2 Nt (T+s), z = Nt² + (T+s)²
  let x0 := tpoly (zI (Nat.add N2 T2n) T2p) (zI (Nat.add tn tn) (Nat.add tp tp)) (zI 0 1)
  let y0 := tpoly (zI (Nat.mul 2 (Nat.mul Nt tp)) (Nat.mul 2 (Nat.mul Nt tn)))
    (zI (Nat.mul 2 Nt) 0) ZP.zero
  let x := cond sg (P6.neg x0) x0
  let y := cond sg (P6.neg y0) y0
  let z := tpoly (zI (Nat.add N2 T2p) T2n) (zI (Nat.add tp tp) (Nat.add tn tn)) (zI 1 0)
  let j := fIdx i k
  let v0 := vSC j 0
  let v1 := vSC j 1
  let v2 := vSC j 2
  ⟨P6.sub (P6.smulSC v0 x) (P6.smulSC v1 y), P6.add (P6.smulSC v0 y) (P6.smulSC v1 x),
    P6.smulSC v2 z⟩

private structure RCell where
  ju : Nat
  jv : Nat
  m1 : Nat
  jt : Nat
  m2 : Nat

private def rcellOK (ch : Nat) (sg : Bool) (c : RCell) : Bool :=
  cellOK (blockA ch c.ju c.jv c.m1) (blockWr sg c.jt c.m2)

private def rsearch (ch : Nat) (sg : Bool) (fuel : Nat) : RCell → Bool :=
  Nat.rec (motive := fun _ => RCell → Bool) (fun c => rcellOK ch sg c)
    (fun _ ih c => rcellOK ch sg c ||
      cond (Nat.ble c.m1 c.m2)
        (let a := Nat.add c.ju c.ju
         let b := Nat.add c.jv c.jv
         let m := Nat.succ c.m1
         ih ⟨a, b, m, c.jt, c.m2⟩ && ih ⟨Nat.succ a, b, m, c.jt, c.m2⟩ &&
           ih ⟨a, Nat.succ b, m, c.jt, c.m2⟩ && ih ⟨Nat.succ a, Nat.succ b, m, c.jt, c.m2⟩)
        (let a := Nat.add c.jt c.jt
         let m := Nat.succ c.m2
         ih ⟨c.ju, c.jv, c.m1, a, m⟩ && ih ⟨c.ju, c.jv, c.m1, Nat.succ a, m⟩))
    fuel

/-! ## Complex case: `A = F₁ diag(x I + y J, z) F₂ᵀ` -/

/-- `b = (N² F₂)ᵀ v_ik`. -/
private def blockB (ch ju jv m : Nat) (i k : Nat) : V3 P6 :=
  let M := Nat.pow 2 m
  rqT (Nat.add M M) (Nat.add (Nat.add ju ju) 1) M (Nat.add (Nat.add jv jv) 1) M
    (chartT ch (vSC (fIdx i k)))

/-- Phase `(X, Y)` with signs and the `z` value `Z`, all signed naturals. -/
private structure Ph where
  xs : Bool
  x : Nat
  ys : Bool
  y : Nat
  zs : Bool
  z : Nat

/-- `w = diag(X I + Y J, Z) b`. -/
private def applyPh (p : Ph) (b : V3 P6) : V3 P6 :=
  ⟨P6.sub (P6.smulS p.xs p.x b.x) (P6.smulS p.ys p.y b.y),
    P6.add (P6.smulS p.ys p.y b.x) (P6.smulS p.xs p.x b.y), P6.smulS p.zs p.z b.z⟩

/-- Pythagorean phases `(±X, Y, D)`, `X² + Y² = D²`, sixteen directions of the upper half
circle (the sign of `X` is the first component, `true` = negative). -/
private def phase (n : Nat) : Bool × Nat × Nat × Nat :=
  match n with
  | 0 => (false, 1, 0, 1)
  | 1 => (false, 99, 20, 101)
  | 2 => (false, 12, 5, 13)
  | 3 => (false, 91, 60, 109)
  | 4 => (false, 119, 120, 169)
  | 5 => (false, 161, 240, 289)
  | 6 => (false, 5, 12, 13)
  | 7 => (false, 20, 99, 101)
  | 8 => (false, 0, 1, 1)
  | 9 => (true, 20, 99, 101)
  | 10 => (true, 5, 12, 13)
  | 11 => (true, 161, 240, 289)
  | 12 => (true, 119, 120, 169)
  | 13 => (true, 91, 60, 109)
  | 14 => (true, 12, 5, 13)
  | _ => (true, 99, 20, 101)

/-- Block-2 vectors at the phase `(±x, y)` and `z = ±zv`. -/
private def wAt (B : Nat → Nat → V3 P6) (xs : Bool) (x y : Nat) (zs : Bool) (zv : Nat) :
    Nat → Nat → V3 P6 :=
  fun i k => applyPh ⟨xs, x, false, y, zs, zv⟩ (B i k)

/-- The pair `(i1, i2)` separates at both ends `Za, Zb` of a `z`-interval. -/
private def zpairOK (A : Nat → V3 P6) (B : Nat → Nat → V3 P6) (xs : Bool) (x y : Nat)
    (zas : Bool) (za : Nat) (zbs : Bool) (zb : Nat) (i1 i2 : Nat) : Bool :=
  Nat.blt i1 10 && Nat.blt i2 10 && pairOK A (wAt B xs x y zas za) i1 i2 &&
    pairOK A (wAt B xs x y zbs zb) i1 i2

/-- Leaf of type 1: phase `n`, one pair for all of `z ∈ [-D, D]`. -/
private def leaf1OK (A : Nat → V3 P6) (B : Nat → Nat → V3 P6) (n i1 i2 : Nat) : Bool :=
  let p := phase n
  zpairOK A B p.1 p.2.1 p.2.2.1 true p.2.2.2 false p.2.2.2 i1 i2

/-- Leaf of type 2: phase `n`, pair `(i1,i2)` on `[-D, 0]` and `(j1,j2)` on `[0, D]`. -/
private def leaf2OK (A : Nat → V3 P6) (B : Nat → Nat → V3 P6) (n i1 i2 j1 j2 : Nat) : Bool :=
  let p := phase n
  zpairOK A B p.1 p.2.1 p.2.2.1 true p.2.2.2 false 0 i1 i2 &&
    zpairOK A B p.1 p.2.1 p.2.2.1 false 0 false p.2.2.2 j1 j2

private structure CCell where
  ju : Nat
  jv : Nat
  m1 : Nat
  ku : Nat
  kv : Nat
  m2 : Nat

/-! The certificate tree is a stream of hexadecimal digits (least significant first):
`0` = split, `1 n i1 i2` = leaf of type 1, `2 n i1 i2 j1 j2` = leaf of type 2. -/

private def dg (s : Nat) : Nat := Nat.mod s 16
private def dr (s : Nat) : Nat := Nat.div s 16

private def obind (o : Option Nat) (f : Nat → Option Nat) : Option Nat :=
  Option.casesOn (motive := fun _ => Option Nat) o none f

private def cleaf (ch1 ch2 : Nat) (c : CCell) (s : Nat) : Option Nat :=
  let A := blockA ch1 c.ju c.jv c.m1
  let B := blockB ch2 c.ku c.kv c.m2
  let s1 := dr s
  let s2 := dr s1
  let s3 := dr s2
  let s4 := dr s3
  cond (Nat.beq (dg s) 1) (cond (leaf1OK A B (dg s1) (dg s2) (dg s3)) (some s4) none)
    (cond (Nat.beq (dg s) 2)
      (let s5 := dr s4
       cond (leaf2OK A B (dg s1) (dg s2) (dg s3) (dg s4) (dg s5)) (some (dr s5)) none)
      none)

private def csearchD (ch1 ch2 : Nat) (fuel : Nat) : CCell → Nat → Option Nat :=
  Nat.rec (motive := fun _ => CCell → Nat → Option Nat) (fun c s => cleaf ch1 ch2 c s)
    (fun _ ih c s =>
      cond (Nat.beq (dg s) 0)
        (let s := dr s
         cond (Nat.ble c.m1 c.m2)
          (let a := Nat.add c.ju c.ju
           let b := Nat.add c.jv c.jv
           let m := Nat.succ c.m1
           obind (ih ⟨a, b, m, c.ku, c.kv, c.m2⟩ s) fun s =>
           obind (ih ⟨Nat.succ a, b, m, c.ku, c.kv, c.m2⟩ s) fun s =>
           obind (ih ⟨a, Nat.succ b, m, c.ku, c.kv, c.m2⟩ s) fun s =>
           ih ⟨Nat.succ a, Nat.succ b, m, c.ku, c.kv, c.m2⟩ s)
          (let a := Nat.add c.ku c.ku
           let b := Nat.add c.kv c.kv
           let m := Nat.succ c.m2
           obind (ih ⟨c.ju, c.jv, c.m1, a, b, m⟩ s) fun s =>
           obind (ih ⟨c.ju, c.jv, c.m1, Nat.succ a, b, m⟩ s) fun s =>
           obind (ih ⟨c.ju, c.jv, c.m1, a, Nat.succ b, m⟩ s) fun s =>
           ih ⟨c.ju, c.jv, c.m1, Nat.succ a, Nat.succ b, m⟩ s))
        (cleaf ch1 ch2 c s))
    fuel

end Icosahedron.K

end

section

/-!
# Soundness of the kernel arithmetic

`ZP.ev` interprets `ZP` in `ℝ` (with `φ = (1 + √5)/2`); `P6.eval` interprets polynomials.
The main result is `pairOK_sound`: if `pairOK A W i1 i2 = true`, then on the whole cell
`[-1,1]⁴` every value `a_{i1}·w_{i1,k}` exceeds every value `a_{i2}·w_{i2,k'}`.
-/

namespace Icosahedron.K

open Icosahedron Matrix

private noncomputable def ZP.ev (x : ZP) : ℝ := ((x.ap : ℝ) - x.an) + ((x.bp : ℝ) - x.bn) * φ

namespace ZP

@[simp] theorem ev_zero : zero.ev = 0 := by simp [ev, zero]

@[simp] theorem ev_add (x y : ZP) : (add x y).ev = x.ev + y.ev := by
  simp only [ev, add, Nat.add_eq, Nat.cast_add]; ring

@[simp] theorem ev_neg (x : ZP) : (neg x).ev = -x.ev := by simp only [ev, neg]; ring

@[simp] theorem ev_sub (x y : ZP) : (sub x y).ev = x.ev - y.ev := by
  simp only [ev, sub, Nat.add_eq, Nat.cast_add]; ring

@[simp] theorem ev_mulPhi (x : ZP) : (mulPhi x).ev = x.ev * φ := by
  simp only [ev, mulPhi, Nat.add_eq, Nat.cast_add]
  linear_combination (-((x.bp : ℝ) - x.bn)) * φ_sq

@[simp] theorem ev_smulN (k : Nat) (x : ZP) : (smulN k x).ev = k * x.ev := by
  simp only [ev, smulN, Nat.mul_eq, Nat.cast_mul]; ring

@[simp] theorem ev_mul (x y : ZP) : (mul x y).ev = x.ev * y.ev := by
  simp only [ev, mul, Nat.add_eq, Nat.mul_eq, Nat.cast_add, Nat.cast_mul]
  linear_combination (-(((x.bp : ℝ) - x.bn) * ((y.bp : ℝ) - y.bn))) * φ_sq

theorem sqrt5_nonneg : 0 ≤ Real.sqrt 5 := Real.sqrt_nonneg 5

theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

theorem aux1 {u β : ℝ} (hu : 0 ≤ u) (hβ : 0 ≤ β) :
    5 * (β * β) ≤ u * u ↔ β * Real.sqrt 5 ≤ u := by
  have hr2 := sqrt5_sq
  rw [← sq_le_sq₀ (mul_nonneg hβ sqrt5_nonneg) hu, mul_pow, hr2]
  constructor <;> intro h <;> nlinarith

theorem aux2 {μ b : ℝ} (hμ : 0 ≤ μ) (hb : 0 ≤ b) :
    μ * μ ≤ 5 * (b * b) ↔ μ ≤ b * Real.sqrt 5 := by
  have hr2 := sqrt5_sq
  rw [← sq_le_sq₀ hμ (mul_nonneg hb sqrt5_nonneg), mul_pow, hr2]
  constructor <;> intro h <;> nlinarith

theorem ble_t {a b : ℕ} (h : a ≤ b) : Nat.ble a b = true := Nat.ble_eq_true_of_le h

theorem ble_f {a b : ℕ} (h : ¬ a ≤ b) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · exact absurd (Nat.le_of_ble_eq_true hb) h

/-- The exact sign test of `u + b √5`, `u = up - un`, `b = bp - bn`. -/
theorem sign_test (up un bp bn : ℕ) :
    (cond (Nat.ble un up)
      (cond (Nat.ble bn bp) true
        (Nat.ble (Nat.mul 5 (Nat.mul (Nat.sub bn bp) (Nat.sub bn bp)))
          (Nat.mul (Nat.sub up un) (Nat.sub up un))))
      (cond (Nat.ble bn bp)
        (Nat.ble (Nat.mul (Nat.sub un up) (Nat.sub un up))
          (Nat.mul 5 (Nat.mul (Nat.sub bp bn) (Nat.sub bp bn))))
        false)) = true ↔
    0 ≤ ((up : ℝ) - un) + ((bp : ℝ) - bn) * Real.sqrt 5 := by
  have hr := sqrt5_nonneg
  simp only [Nat.mul_eq, Nat.sub_eq]
  by_cases h1 : un ≤ up <;> by_cases h2 : bn ≤ bp
  · rw [ble_t h1, ble_t h2]
    simp only [Bool.cond_true, true_iff]
    have : (un : ℝ) ≤ up := by exact_mod_cast h1
    have : (bn : ℝ) ≤ bp := by exact_mod_cast h2
    nlinarith
  · rw [ble_t h1, ble_f h2]
    simp only [Bool.cond_true, Bool.cond_false, Nat.ble_eq]
    have h2' : bp ≤ bn := by omega
    rw [← @Nat.cast_le ℝ]
    push_cast [Nat.cast_sub h1, Nat.cast_sub h2']
    rw [aux1 (by linarith [(show (un : ℝ) ≤ up by exact_mod_cast h1)])
      (by linarith [(show (bp : ℝ) ≤ bn by exact_mod_cast h2')])]
    constructor <;> intro h <;> linarith
  · rw [ble_f h1, ble_t h2]
    simp only [Bool.cond_true, Bool.cond_false, Nat.ble_eq]
    have h1' : up ≤ un := by omega
    rw [← @Nat.cast_le ℝ]
    push_cast [Nat.cast_sub h1', Nat.cast_sub h2]
    rw [aux2 (by linarith [(show (up : ℝ) ≤ un by exact_mod_cast h1')])
      (by linarith [(show (bn : ℝ) ≤ bp by exact_mod_cast h2)])]
    constructor <;> intro h <;> linarith
  · rw [ble_f h1, ble_f h2]
    simp only [Bool.cond_false, Bool.false_eq_true, false_iff, not_le]
    have : (up : ℝ) < un := by exact_mod_cast (by omega : up < un)
    have : (bp : ℝ) < bn := by exact_mod_cast (by omega : bp < bn)
    nlinarith

theorem nonneg_iff (x : ZP) : nonneg x = true ↔ 0 ≤ x.ev := by
  have h := sign_test (Nat.add (Nat.add x.ap x.ap) x.bp) (Nat.add (Nat.add x.an x.an) x.bn)
    x.bp x.bn
  refine Iff.trans Iff.rfl (h.trans ?_)
  have e : 2 * x.ev = (((Nat.add (Nat.add x.ap x.ap) x.bp : ℕ) : ℝ) -
      ((Nat.add (Nat.add x.an x.an) x.bn : ℕ) : ℝ)) + ((x.bp : ℝ) - x.bn) * Real.sqrt 5 := by
    simp only [ev, φ, Nat.add_eq]; push_cast; ring
  rw [← e]
  constructor <;> intro h <;> linarith

theorem ev_abs (x : ZP) : (abs x).ev = |x.ev| := by
  unfold abs
  cases h : nonneg x
  · have : ¬ 0 ≤ x.ev := fun h' => by simp [(nonneg_iff x).2 h'] at h
    simp only [Bool.cond_false, ev_neg]
    rw [abs_of_neg (lt_of_not_ge this)]
  · simp only [Bool.cond_true]
    rw [abs_of_nonneg ((nonneg_iff x).1 h)]

theorem ev_min0 (x : ZP) : (min0 x).ev = min x.ev 0 := by
  unfold min0
  cases h : nonneg x
  · have : ¬ 0 ≤ x.ev := fun h' => by simp [(nonneg_iff x).2 h'] at h
    simp only [Bool.cond_false]
    rw [min_eq_left (le_of_lt (lt_of_not_ge this))]
  · simp only [Bool.cond_true, ev_zero]
    rw [min_eq_right ((nonneg_iff x).1 h)]

theorem pos_iff (x : ZP) : pos x = true ↔ 0 < x.ev := by
  unfold pos
  rw [Bool.not_eq_true', ← Bool.not_eq_true, nonneg_iff, ev_neg]
  constructor
  · intro h; by_contra h'; exact h (by linarith)
  · intro h h'; linarith

end ZP

/-! ## Small constants -/

private def dv : Nat → ℝ
  | 0 => 0
  | 1 => 1
  | _ => -1

private noncomputable def SC.val (k : SC) : ℝ := dv k.a + dv k.b * φ

theorem ev_dig (t : Nat) (x : ZP) : (dig t x).ev = dv t * x.ev := by
  rcases t with _ | _ | t
  · show ZP.zero.ev = _; simp [dv]
  · show x.ev = _; simp [dv]
  · show (ZP.neg x).ev = _; simp [dv]

@[simp] theorem SC.ev_mul (k : SC) (x : ZP) : (k.mul x).ev = k.val * x.ev := by
  simp only [SC.mul, ZP.ev_add, ev_dig, ZP.ev_mulPhi, SC.val]; ring

theorem dv_ndig (t : Nat) : dv (ndig t) = -dv t := by
  rcases t with _ | _ | t
  · show dv 0 = _; simp [dv]
  · show dv 2 = _; simp [dv]
  · show dv 1 = _; simp [dv]

@[simp] theorem SC.val_neg (k : SC) : k.neg.val = -k.val := by
  simp only [SC.neg, SC.val, dv_ndig]; ring

/-! ## Polynomials -/

private noncomputable def P6.eval (p : P6) (s t : ℝ) : ℝ :=
  p.c0.ev + p.c1.ev * s + p.c2.ev * t + p.c3.ev * s ^ 2 + p.c4.ev * (s * t) + p.c5.ev * t ^ 2

namespace P6

@[simp] theorem eval_zero (s t : ℝ) : zero.eval s t = 0 := by simp [eval, zero]

@[simp] theorem eval_add (p q : P6) (s t : ℝ) : (add p q).eval s t = p.eval s t + q.eval s t := by
  simp only [eval, add, ZP.ev_add]; ring

@[simp] theorem eval_sub (p q : P6) (s t : ℝ) : (sub p q).eval s t = p.eval s t - q.eval s t := by
  simp only [eval, sub, ZP.ev_sub]; ring

@[simp] theorem eval_neg (p : P6) (s t : ℝ) : (neg p).eval s t = -p.eval s t := by
  simp only [eval, neg, ZP.ev_neg]; ring

@[simp] theorem eval_smul (k : ZP) (p : P6) (s t : ℝ) :
    (smul k p).eval s t = k.ev * p.eval s t := by
  simp only [eval, smul, ZP.ev_mul]; ring

@[simp] theorem eval_smulTail (k : ZP) (p : P6) (s t : ℝ) :
    (smulTail k p).eval s t = k.ev * (p.eval s t - p.c0.ev) := by
  simp only [eval, smulTail, ZP.ev_mul, ZP.ev_zero]; ring

@[simp] theorem c0_smulTail (k : ZP) (p : P6) : (smulTail k p).c0 = ZP.zero := rfl

@[simp] theorem eval_smulSC (k : SC) (p : P6) (s t : ℝ) :
    (smulSC k p).eval s t = k.val * p.eval s t := by
  simp only [eval, smulSC, SC.ev_mul]; ring

@[simp] theorem eval_smulS (ng : Bool) (k : Nat) (p : P6) (s t : ℝ) :
    (smulS ng k p).eval s t = (if ng then -(k : ℝ) else k) * p.eval s t := by
  cases ng
  · simp only [smulS, Bool.cond_false, eval, ZP.ev_smulN, Bool.false_eq_true, ite_false]; ring
  · simp only [smulS, Bool.cond_true, eval_neg, ite_true]
    simp only [eval, ZP.ev_smulN]; ring

theorem term_lin (c x : ℝ) (hx : |x| ≤ 1) : -|c| ≤ c * x := by
  have : |c * x| ≤ |c| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg c) hx
  exact neg_le_of_abs_le this

theorem term_sq (c x : ℝ) (hx : |x| ≤ 1) : min c 0 ≤ c * x ^ 2 := by
  have h0 : 0 ≤ x ^ 2 := sq_nonneg x
  have h1 : x ^ 2 ≤ 1 := by
    have := sq_abs x ▸ pow_le_one₀ (abs_nonneg x) hx (n := 2)
    simpa using this
  rcases le_total c 0 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; positivity

theorem abs_st (s t : ℝ) (hs : |s| ≤ 1) (ht : |t| ≤ 1) : |s * t| ≤ 1 := by
  rw [abs_mul]; exact mul_le_one₀ hs (abs_nonneg t) ht

theorem lbRest_le (p : P6) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    p.c0.ev + (lbRest p).ev ≤ p.eval s t := by
  simp only [lbRest, ZP.ev_sub, ZP.ev_add, ZP.ev_min0, ZP.ev_abs, eval]
  have h1 := term_lin p.c1.ev s hs
  have h2 := term_lin p.c2.ev t ht
  have h3 := term_sq p.c3.ev s hs
  have h4 := term_lin p.c4.ev (s * t) (abs_st s t hs ht)
  have h5 := term_sq p.c5.ev t ht
  linarith

theorem abs_le_l1 (p : P6) {s t : ℝ} (hs : |s| ≤ 1) (ht : |t| ≤ 1) :
    |p.eval s t - p.c0.ev| ≤ (l1 p).ev := by
  simp only [l1, ZP.ev_add, ZP.ev_abs, eval]
  have b1 : |p.c1.ev * s| ≤ |p.c1.ev| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hs
  have b2 : |p.c2.ev * t| ≤ |p.c2.ev| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) ht
  have b3 : |p.c3.ev * s ^ 2| ≤ |p.c3.ev| := by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg s) hs)
  have b4 : |p.c4.ev * (s * t)| ≤ |p.c4.ev| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_st s t hs ht)
  have b5 : |p.c5.ev * t ^ 2| ≤ |p.c5.ev| := by
    rw [abs_mul, abs_pow]
    exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg t) ht)
  have e : p.c0.ev + p.c1.ev * s + p.c2.ev * t + p.c3.ev * s ^ 2 + p.c4.ev * (s * t) +
      p.c5.ev * t ^ 2 - p.c0.ev = p.c1.ev * s + p.c2.ev * t + p.c3.ev * s ^ 2 +
      p.c4.ev * (s * t) + p.c5.ev * t ^ 2 := by ring
  rw [e]
  calc _ ≤ |p.c1.ev * s| + |p.c2.ev * t| + |p.c3.ev * s ^ 2| + |p.c4.ev * (s * t)| +
        |p.c5.ev * t ^ 2| := by
        have := abs_add_le (p.c1.ev * s + p.c2.ev * t + p.c3.ev * s ^ 2 + p.c4.ev * (s * t))
          (p.c5.ev * t ^ 2)
        have := abs_add_le (p.c1.ev * s + p.c2.ev * t + p.c3.ev * s ^ 2) (p.c4.ev * (s * t))
        have := abs_add_le (p.c1.ev * s + p.c2.ev * t) (p.c3.ev * s ^ 2)
        have := abs_add_le (p.c1.ev * s) (p.c2.ev * t)
        linarith
    _ ≤ _ := by linarith

theorem l1_nonneg (p : P6) : 0 ≤ (l1 p).ev := by
  simp only [l1, ZP.ev_add, ZP.ev_abs]; positivity

end P6

/-! ## Vectors and the bound for one pair -/

private noncomputable def V3.ev (a : V3 P6) (s t : ℝ) : Fin 3 → ℝ :=
  ![a.x.eval s t, a.y.eval s t, a.z.eval s t]

theorem V3.dot_ev (a w : V3 P6) (s1 s2 s3 s4 : ℝ) :
    a.ev s1 s2 ⬝ᵥ w.ev s3 s4 = a.x.eval s1 s2 * w.x.eval s3 s4 +
      a.y.eval s1 s2 * w.y.eval s3 s4 + a.z.eval s1 s2 * w.z.eval s3 s4 := by
  simp [V3.ev, dotProduct, Fin.sum_univ_three]

/-- Exact decomposition: constant + block-1 part + block-2 part + cross part. -/
theorem dot_decomp (a w : V3 P6) (s1 s2 s3 s4 : ℝ) :
    a.ev s1 s2 ⬝ᵥ w.ev s3 s4 = (fconst a w).ev + (fP a w).eval s1 s2 + (fQ a w).eval s3 s4 +
      ((a.x.eval s1 s2 - a.x.c0.ev) * (w.x.eval s3 s4 - w.x.c0.ev) +
       (a.y.eval s1 s2 - a.y.c0.ev) * (w.y.eval s3 s4 - w.y.c0.ev) +
       (a.z.eval s1 s2 - a.z.c0.ev) * (w.z.eval s3 s4 - w.z.c0.ev)) := by
  rw [V3.dot_ev]
  simp only [fconst, fP, fQ, ZP.ev_add, ZP.ev_mul, P6.eval_add, P6.eval_smulTail]
  ring

theorem cross_le (a w : V3 P6) {s1 s2 s3 s4 : ℝ} (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1)
    (h3 : |s3| ≤ 1) (h4 : |s4| ≤ 1) :
    |(a.x.eval s1 s2 - a.x.c0.ev) * (w.x.eval s3 s4 - w.x.c0.ev) +
       (a.y.eval s1 s2 - a.y.c0.ev) * (w.y.eval s3 s4 - w.y.c0.ev) +
       (a.z.eval s1 s2 - a.z.c0.ev) * (w.z.eval s3 s4 - w.z.c0.ev)| ≤ (fX a w).ev := by
  simp only [fX, ZP.ev_add, ZP.ev_mul]
  have m : ∀ p q : P6, |(p.eval s1 s2 - p.c0.ev) * (q.eval s3 s4 - q.c0.ev)| ≤
      (P6.l1 p).ev * (P6.l1 q).ev := fun p q => by
    rw [abs_mul]
    exact mul_le_mul (P6.abs_le_l1 p h1 h2) (P6.abs_le_l1 q h3 h4) (abs_nonneg _)
      (P6.l1_nonneg p)
  have hx := m a.x w.x
  have hy := m a.y w.y
  have hz := m a.z w.z
  have t1 := abs_add_le ((a.x.eval s1 s2 - a.x.c0.ev) * (w.x.eval s3 s4 - w.x.c0.ev) +
       (a.y.eval s1 s2 - a.y.c0.ev) * (w.y.eval s3 s4 - w.y.c0.ev))
       ((a.z.eval s1 s2 - a.z.c0.ev) * (w.z.eval s3 s4 - w.z.c0.ev))
  have t2 := abs_add_le ((a.x.eval s1 s2 - a.x.c0.ev) * (w.x.eval s3 s4 - w.x.c0.ev))
    ((a.y.eval s1 s2 - a.y.c0.ev) * (w.y.eval s3 s4 - w.y.c0.ev))
  linarith

theorem fP_c0 (a w : V3 P6) : (fP a w).c0.ev = 0 := by
  simp [fP, P6.add]

theorem fQ_c0 (a w : V3 P6) : (fQ a w).c0.ev = 0 := by
  simp [fQ, P6.add]

theorem formLB_le (a1 w1 a2 w2 : V3 P6) {s1 s2 s3 s4 : ℝ} (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1)
    (h3 : |s3| ≤ 1) (h4 : |s4| ≤ 1) :
    (formLB a1 w1 a2 w2).ev ≤ a1.ev s1 s2 ⬝ᵥ w1.ev s3 s4 - a2.ev s1 s2 ⬝ᵥ w2.ev s3 s4 := by
  rw [dot_decomp a1 w1, dot_decomp a2 w2]
  have hP := P6.lbRest_le (P6.sub (fP a1 w1) (fP a2 w2)) h1 h2
  have hQ := P6.lbRest_le (P6.sub (fQ a1 w1) (fQ a2 w2)) h3 h4
  rw [P6.eval_sub] at hP hQ
  have eP : (P6.sub (fP a1 w1) (fP a2 w2)).c0.ev = 0 := by
    show (ZP.sub _ _).ev = 0; rw [ZP.ev_sub, fP_c0, fP_c0]; ring
  have eQ : (P6.sub (fQ a1 w1) (fQ a2 w2)).c0.ev = 0 := by
    show (ZP.sub _ _).ev = 0; rw [ZP.ev_sub, fQ_c0, fQ_c0]; ring
  rw [eP, zero_add] at hP
  rw [eQ, zero_add] at hQ
  have c1 := abs_le.1 (cross_le a1 w1 h1 h2 h3 h4)
  have c2 := abs_le.1 (cross_le a2 w2 h1 h2 h3 h4)
  simp only [formLB, ZP.ev_sub, ZP.ev_add]
  linarith [c1.1, c2.2]

theorem pairOK_sound {A : Nat → V3 P6} {W : Nat → Nat → V3 P6} {i1 i2 : Nat}
    (h : pairOK A W i1 i2 = true) {s1 s2 s3 s4 : ℝ} (h1 : |s1| ≤ 1) (h2 : |s2| ≤ 1)
    (h3 : |s3| ≤ 1) (h4 : |s4| ≤ 1) {k k' : ℕ} (hk : k < 3) (hk' : k' < 3) :
    (A i2).ev s1 s2 ⬝ᵥ (W i2 k').ev s3 s4 < (A i1).ev s1 s2 ⬝ᵥ (W i1 k).ev s3 s4 := by
  have key : ZP.pos (formLB (A i1) (W i1 k) (A i2) (W i2 k')) = true := by
    simp only [pairOK, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨g00, g01⟩, g02⟩, g10⟩, g11⟩, g12⟩, g20⟩, g21⟩, g22⟩ := h
    obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by omega
    all_goals obtain rfl | rfl | rfl : k' = 0 ∨ k' = 1 ∨ k' = 2 := by omega
    exacts [g00, g01, g02, g10, g11, g12, g20, g21, g22]
  have := (ZP.pos_iff _).1 key
  have := formLB_le (A i1) (W i1 k) (A i2) (W i2 k') h1 h2 h3 h4
  linarith

end Icosahedron.K


end

section

/-!
# From the kernel checker to separation

Real semantics of the chart frames and of the two searches:

* `rsearch_sound`: a successful real search gives `Separated (Fr ch u v * Mr σ t)` on the
  whole chart square times `t ∈ [-1, 1]`;
* `csearchD_sound`: a successful complex search gives, for every pair of chart points, a
  phase `n` with `Separated (Fr ch1 u v * Mc X Y (D z) * (Fr ch2 u' v')ᵀ)` for all
  `z ∈ [-1, 1]`.
-/

namespace Icosahedron.K

open Icosahedron Matrix

/-- `Rq(1,u,v,0)`: the unnormalized rotation of the quaternion `1 + u i + v j`. -/
private def Rq (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1 + u ^ 2 - v ^ 2, 2 * u * v, 2 * v; 2 * u * v, 1 - u ^ 2 + v ^ 2, -(2 * u);
     -(2 * v), 2 * u, 1 - u ^ 2 - v ^ 2]

/-- The six chart matrices (columns `e_i, σ e_j, σ e_k`). -/
private def chartM : ℕ → Matrix (Fin 3) (Fin 3) ℝ
  | 0 => !![1, 0, 0; 0, 1, 0; 0, 0, 1]
  | 1 => !![1, 0, 0; 0, -1, 0; 0, 0, -1]
  | 2 => !![0, 0, 1; 1, 0, 0; 0, 1, 0]
  | 3 => !![0, 0, -1; 1, 0, 0; 0, -1, 0]
  | 4 => !![0, 1, 0; 0, 0, 1; 1, 0, 0]
  | _ => !![0, -1, 0; 0, 0, -1; 1, 0, 0]

/-- Chart frame. -/
private def Fr (ch : ℕ) (u v : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := chartM ch * Rq u v

/-- Real-case middle matrix `diag(σ((1-t²) I + 2t J), 1 + t²)`. -/
private def Mr (σ t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![σ * (1 - t ^ 2), -(σ * (2 * t)), 0; σ * (2 * t), σ * (1 - t ^ 2), 0; 0, 0, 1 + t ^ 2]

/-- Complex-case middle matrix `diag(x I + y J, z)`. -/
private def Mc (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ := !![x, -y, 0; y, x, 0; 0, 0, z]

/-- Signed natural number. -/
private def sgnR (b : Bool) (x : ℕ) : ℝ := if b then -(x : ℝ) else x

/-! ## Data tables -/

private def dz : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | _ => -1

theorem dv_eq (t : ℕ) : dv t = (dz t : ℝ) := by
  rcases t with _ | _ | t <;> simp [dv, dz]

theorem nSC_code : ∀ i : Fin 10, ∀ c : Fin 3,
    dz (nSC i c).a = (nCode (rep i) c).1 + (nCode (rep i) c).2 ∧
      dz (nSC i c).b = -(nCode (rep i) c).2 := by decide

theorem vSC_code : ∀ i : Fin 10, ∀ k : Fin 3, ∀ c : Fin 3,
    dz (vSC (fIdx i k) c).a = (vtxCode (faceIdx (rep i) k) c).1 ∧
      dz (vSC (fIdx i k) c).b = (vtxCode (faceIdx (rep i) k) c).2 := by decide

theorem nSC_val (i : Fin 10) (c : Fin 3) : (nSC i c).val = normalConj (rep i) c := by
  obtain ⟨ha, hb⟩ := nSC_code i c
  simp only [SC.val, dv_eq, ha, hb, normalConj, evc]
  push_cast; ring

theorem vSC_val (i : Fin 10) (k c : Fin 3) :
    (vSC (fIdx i k) c).val = vertex (faceIdx (rep i) k) c := by
  obtain ⟨ha, hb⟩ := vSC_code i k c
  simp only [SC.val, dv_eq, ha, hb, vertex, ev]

/-- Values of a vector of small constants. -/
private noncomputable def scv (κ : V3 SC) : Fin 3 → ℝ := ![κ.x.val, κ.y.val, κ.z.val]

theorem chartT_scv (ch : ℕ) (hch : ch < 6) (κ : ℕ → SC) :
    scv (chartT ch κ) = (chartM ch)ᵀ *ᵥ fun r => (κ r).val := by
  funext c
  have m0 : Nat.mod 0 2 = 0 := rfl
  have m1 : Nat.mod 1 2 = 1 := rfl
  have m2 : Nat.mod 2 2 = 0 := rfl
  have m3 : Nat.mod 3 2 = 1 := rfl
  have m4 : Nat.mod 4 2 = 0 := rfl
  have m5 : Nat.mod 5 2 = 1 := rfl
  have d0 : Nat.div 0 2 = 0 := rfl
  have d1 : Nat.div 1 2 = 0 := rfl
  have d2 : Nat.div 2 2 = 1 := rfl
  have d3 : Nat.div 3 2 = 1 := rfl
  have d4 : Nat.div 4 2 = 2 := rfl
  have d5 : Nat.div 5 2 = 2 := rfl
  have b00 : Nat.beq 0 0 = true := rfl
  have b10 : Nat.beq 1 0 = false := rfl
  have b20 : Nat.beq 2 0 = false := rfl
  have b01 : Nat.beq 0 1 = false := rfl
  have b11 : Nat.beq 1 1 = true := rfl
  have b21 : Nat.beq 2 1 = false := rfl
  interval_cases ch <;> fin_cases c <;>
    simp [scv, chartT, chartM, mulVec, dotProduct, Fin.sum_univ_three, m0, m1, m2, m3, m4, m5,
      d0, d1, d2, d3, d4, d5, b00, b10, b20, b01, b11, b21]

/-! ## Frame polynomials -/

theorem rq_eval (N up un vp vn : ℕ) (hN : (N : ℝ) ≠ 0) (r c : Fin 3) (s t : ℝ) :
    (rq N up un vp vn r c).eval s t =
      (N : ℝ) ^ 2 * Rq (((up : ℝ) - un + s) / N) (((vp : ℝ) - vn + t) / N) r c := by
  fin_cases r <;> fin_cases c <;>
    simp [rq, P6.eval, ZP.ev, zI, Rq, Nat.add_eq, Nat.mul_eq] <;> field_simp <;> ring

theorem rqT_ev (N up un vp vn : ℕ) (hN : (N : ℝ) ≠ 0) (κ : V3 SC) (s t : ℝ) :
    (rqT N up un vp vn κ).ev s t = (N : ℝ) ^ 2 •
      ((Rq (((up : ℝ) - un + s) / N) (((vp : ℝ) - vn + t) / N))ᵀ *ᵥ scv κ) := by
  have h00 := rq_eval N up un vp vn hN 0 0 s t
  have h01 := rq_eval N up un vp vn hN 0 1 s t
  have h02 := rq_eval N up un vp vn hN 0 2 s t
  have h10 := rq_eval N up un vp vn hN 1 0 s t
  have h11 := rq_eval N up un vp vn hN 1 1 s t
  have h12 := rq_eval N up un vp vn hN 1 2 s t
  have h20 := rq_eval N up un vp vn hN 2 0 s t
  have h21 := rq_eval N up un vp vn hN 2 1 s t
  have h22 := rq_eval N up un vp vn hN 2 2 s t
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  funext c
  fin_cases c <;>
    simp only [rqT, V3.ev, scv, P6.eval_add, P6.eval_smulSC, h00, h01, h02, h10, h11, h12, h20,
      h21, h22, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
      Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_three, transpose_apply] <;>
    ring

/-! ## Blocks -/

/-- Chart coordinate of a square cell: `u = (2j + 1 - 2^m + s) / 2^(m+1)`. -/
private noncomputable def cco (j m : ℕ) (s : ℝ) : ℝ := ((2 * j + 1 : ℝ) - 2 ^ m + s) / 2 ^ (m + 1)

/-- Coordinate of a `t`-cell: `t = (2j + 1 - 2^m + s) / 2^m`. -/
private noncomputable def tco (j m : ℕ) (s : ℝ) : ℝ := ((2 * j + 1 : ℝ) - 2 ^ m + s) / 2 ^ m

theorem cast_cco (j m : ℕ) (s : ℝ) :
    (((Nat.add (Nat.add j j) 1 : ℕ) : ℝ) - ((Nat.pow 2 m : ℕ) : ℝ) + s) /
      ((Nat.add (Nat.pow 2 m) (Nat.pow 2 m) : ℕ) : ℝ) = cco j m s := by
  simp only [cco, Nat.add_eq, Nat.pow_eq]; push_cast; ring

theorem cast_N (m : ℕ) : ((Nat.add (Nat.pow 2 m) (Nat.pow 2 m) : ℕ) : ℝ) = 2 ^ (m + 1) := by
  simp only [Nat.add_eq, Nat.pow_eq]; push_cast; ring

theorem nC_fun (i : Fin 10) : (fun r : Fin 3 => (nSC i r).val) = normalConj (rep i) := by
  funext r; exact nSC_val i r

theorem vC_fun (i : Fin 10) (k : Fin 3) :
    (fun r : Fin 3 => (vSC (fIdx i k) r).val) = vertex (faceIdx (rep i) k) := by
  funext r; exact vSC_val i k r

theorem blockA_ev (ch ju jv m : ℕ) (hch : ch < 6) (i : Fin 10) (s t : ℝ) :
    (blockA ch ju jv m i).ev s t = ((2 : ℝ) ^ (m + 1)) ^ 2 •
      ((Fr ch (cco ju m s) (cco jv m t))ᵀ *ᵥ normalConj (rep i)) := by
  unfold blockA
  rw [rqT_ev _ _ _ _ _ (by rw [cast_N]; positivity), chartT_scv ch hch, nC_fun, cast_cco,
    cast_cco, cast_N, Fr, transpose_mul, ← mulVec_mulVec]

theorem blockB_ev (ch ju jv m : ℕ) (hch : ch < 6) (i : Fin 10) (k : Fin 3) (s t : ℝ) :
    (blockB ch ju jv m i k).ev s t = ((2 : ℝ) ^ (m + 1)) ^ 2 •
      ((Fr ch (cco ju m s) (cco jv m t))ᵀ *ᵥ vertex (faceIdx (rep i) k)) := by
  unfold blockB
  rw [rqT_ev _ _ _ _ _ (by rw [cast_N]; positivity), chartT_scv ch hch, vC_fun, cast_cco,
    cast_cco, cast_N, Fr, transpose_mul, ← mulVec_mulVec]

theorem eval_cond_neg (b : Bool) (p : P6) (s t : ℝ) :
    (cond b (P6.neg p) p).eval s t = (if b then -1 else 1) * p.eval s t := by
  cases b <;> simp

theorem zI_ev (p n : ℕ) : (zI p n).ev = (p : ℝ) - n := by simp [zI, ZP.ev]

theorem tpoly_eval (a b c : ZP) (s : ℝ) :
    (tpoly a b c).eval s 0 = a.ev + b.ev * s + c.ev * s ^ 2 := by
  simp [tpoly, P6.eval]

theorem blockWr_ev (sg : Bool) (jt m : ℕ) (i : Fin 10) (k : Fin 3) (s : ℝ) :
    (blockWr sg jt m i k).ev s 0 = ((2 : ℝ) ^ m) ^ 2 •
      (Mr (if sg then -1 else 1) (tco jt m s) *ᵥ vertex (faceIdx (rep i) k)) := by
  have e0 := vSC_val i k 0
  have e1 := vSC_val i k 1
  have e2 := vSC_val i k 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at e0 e1 e2
  have hm : (0 : ℝ) < 2 ^ m := by positivity
  funext c
  fin_cases c <;>
    simp only [blockWr, V3.ev, P6.eval_sub, P6.eval_add, P6.eval_smulSC, eval_cond_neg,
      tpoly_eval, zI_ev, ZP.ev_zero, e0, e1, e2, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_three, Mr,
      Matrix.of_apply, tco, Nat.add_eq, Nat.mul_eq, Nat.pow_eq] <;>
    push_cast <;> cases sg <;> (try simp only [Bool.false_eq_true, ite_false, ite_true]) <;>
    field_simp <;> ring

theorem applyPh_ev (p : Ph) (b : V3 P6) (s t : ℝ) :
    (applyPh p b).ev s t = Mc (sgnR p.xs p.x) (sgnR p.ys p.y) (sgnR p.zs p.z) *ᵥ b.ev s t := by
  obtain ⟨xs, x, ys, y, zs, z⟩ := p
  funext c
  fin_cases c <;>
    simp only [applyPh, V3.ev, P6.eval_sub, P6.eval_add, P6.eval_smulS, Mc, sgnR, mulVec,
      dotProduct, Fin.sum_univ_three, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Matrix.of_apply] <;> ring

/-! ## Face values -/

theorem fval_FM (F M : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) :
    fval (F * M) i k = (Fᵀ *ᵥ normalConj (rep i)) ⬝ᵥ (M *ᵥ vertex (faceIdx (rep i) k)) := by
  unfold fval
  rw [← mulVec_mulVec, dotProduct_mulVec, mulVec_transpose]

theorem fval_FMG (F M G : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) :
    fval (F * M * Gᵀ) i k =
      (Fᵀ *ᵥ normalConj (rep i)) ⬝ᵥ (M *ᵥ (Gᵀ *ᵥ vertex (faceIdx (rep i) k))) := by
  unfold fval
  rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec]
  simp only [mulVec_transpose]

theorem sep_of_pair (A : Matrix (Fin 3) (Fin 3) ℝ) (i1 i2 : Fin 10)
    (h : ∀ k k' : Fin 3, fval A i2 k' < fval A i1 k) : Separated A := by
  intro c
  by_cases hc : ∀ k, c < fval A i1 k
  · exact ⟨i1, Or.inl hc⟩
  · push_neg at hc
    obtain ⟨k0, hk0⟩ := hc
    exact ⟨i2, Or.inr fun k' => lt_of_lt_of_le (h k0 k') hk0⟩

/-! ## Cells -/

private def inSq (j m : ℕ) (u : ℝ) : Prop :=
  (j : ℝ) / 2 ^ m - 1 / 2 ≤ u ∧ u ≤ ((j : ℝ) + 1) / 2 ^ m - 1 / 2

private def inT (j m : ℕ) (t : ℝ) : Prop :=
  2 * (j : ℝ) / 2 ^ m - 1 ≤ t ∧ t ≤ 2 * ((j : ℝ) + 1) / 2 ^ m - 1

theorem inSq_coord {j m : ℕ} {u : ℝ} (h : inSq j m u) : ∃ s, |s| ≤ 1 ∧ u = cco j m s := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [sub_le_iff_le_add, div_le_iff₀ hp] at h1
  rw [le_sub_iff_add_le, le_div_iff₀ hp] at h2
  refine ⟨2 * 2 ^ m * u - (2 * j + 1 - 2 ^ m), abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  unfold cco
  rw [pow_succ]
  field_simp
  ring

theorem inT_coord {j m : ℕ} {t : ℝ} (h : inT j m t) : ∃ s, |s| ≤ 1 ∧ t = tco j m s := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨h1, h2⟩ := h
  rw [sub_le_iff_le_add, div_le_iff₀ hp] at h1
  rw [le_sub_iff_add_le, le_div_iff₀ hp] at h2
  refine ⟨2 ^ m * t - (2 * j + 1 - 2 ^ m), abs_le.2 ⟨by nlinarith, by nlinarith⟩, ?_⟩
  unfold tco
  field_simp
  ring

theorem inSq_split {j m : ℕ} {u : ℝ} (h : inSq j m u) :
    inSq (j + j) (m + 1) u ∨ inSq (j + j + 1) (m + 1) u := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨h1, h2⟩ := h
  have e1 : ((j + j : ℕ) : ℝ) / 2 ^ (m + 1) = (j : ℝ) / 2 ^ m := by
    push_cast; rw [pow_succ]; field_simp; ring
  have e2 : (((j + j + 1 : ℕ) : ℝ) + 1) / 2 ^ (m + 1) = ((j : ℝ) + 1) / 2 ^ m := by
    push_cast; rw [pow_succ]; field_simp; ring
  have e3 : ((j + j : ℕ) : ℝ) + 1 = ((j + j + 1 : ℕ) : ℝ) := by push_cast; ring
  by_cases hc : u ≤ (((j + j : ℕ) : ℝ) + 1) / 2 ^ (m + 1) - 1 / 2
  · exact Or.inl ⟨by rw [e1]; exact h1, hc⟩
  · push_neg at hc
    refine Or.inr ⟨?_, by rw [e2]; exact h2⟩
    rw [← e3]; exact hc.le

theorem inT_split {j m : ℕ} {t : ℝ} (h : inT j m t) :
    inT (j + j) (m + 1) t ∨ inT (j + j + 1) (m + 1) t := by
  have hp : (0 : ℝ) < 2 ^ m := by positivity
  obtain ⟨h1, h2⟩ := h
  have e1 : 2 * ((j + j : ℕ) : ℝ) / 2 ^ (m + 1) = 2 * (j : ℝ) / 2 ^ m := by
    push_cast; rw [pow_succ]; field_simp; ring
  have e2 : 2 * (((j + j + 1 : ℕ) : ℝ) + 1) / 2 ^ (m + 1) = 2 * ((j : ℝ) + 1) / 2 ^ m := by
    push_cast; rw [pow_succ]; field_simp; ring
  have e3 : ((j + j : ℕ) : ℝ) + 1 = ((j + j + 1 : ℕ) : ℝ) := by push_cast; ring
  by_cases hc : t ≤ 2 * (((j + j : ℕ) : ℝ) + 1) / 2 ^ (m + 1) - 1
  · exact Or.inl ⟨by rw [e1]; exact h1, hc⟩
  · push_neg at hc
    refine Or.inr ⟨?_, by rw [e2]; exact h2⟩
    rw [← e3]; exact hc.le

/-! ## Real search -/

theorem cellOK_sound {A : Nat → V3 P6} {W : Nat → Nat → V3 P6} (h : cellOK A W = true) :
    ∃ i1 i2, i1 < 10 ∧ i2 < 10 ∧ pairOK A W i1 i2 = true := by
  unfold cellOK at h
  simp only [Bool.and_eq_true, Nat.blt_eq] at h
  exact ⟨_, _, h.1.1, h.1.2, h.2⟩

theorem smul_dot_smul (a b : ℝ) (x y : Fin 3 → ℝ) : (a • x) ⬝ᵥ (b • y) = a * b * (x ⬝ᵥ y) := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

theorem rcell_sound (ch : ℕ) (hch : ch < 6) (sg : Bool) (c : RCell)
    (h : rcellOK ch sg c = true) (u v t : ℝ) (hu : inSq c.ju c.m1 u) (hv : inSq c.jv c.m1 v)
    (ht : inT c.jt c.m2 t) : Separated (Fr ch u v * Mr (if sg then -1 else 1) t) := by
  obtain ⟨s1, hs1, rfl⟩ := inSq_coord hu
  obtain ⟨s2, hs2, rfl⟩ := inSq_coord hv
  obtain ⟨s3, hs3, rfl⟩ := inT_coord ht
  obtain ⟨i1, i2, hi1, hi2, hp⟩ := cellOK_sound h
  refine sep_of_pair _ ⟨i1, hi1⟩ ⟨i2, hi2⟩ fun k k' => ?_
  have key := pairOK_sound hp hs1 hs2 hs3 (by simp : |(0 : ℝ)| ≤ 1) k.isLt k'.isLt
  have a1 := blockA_ev ch c.ju c.jv c.m1 hch ⟨i1, hi1⟩ s1 s2
  have a2 := blockA_ev ch c.ju c.jv c.m1 hch ⟨i2, hi2⟩ s1 s2
  have w1 := blockWr_ev sg c.jt c.m2 ⟨i1, hi1⟩ k s3
  have w2 := blockWr_ev sg c.jt c.m2 ⟨i2, hi2⟩ k' s3
  simp only [Fin.val_mk] at a1 a2 w1 w2
  rw [a1, a2, w1, w2, smul_dot_smul, smul_dot_smul] at key
  rw [fval_FM, fval_FM]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (c.m1 + 1)) ^ 2 * ((2 : ℝ) ^ c.m2) ^ 2 := by positivity
  exact lt_of_mul_lt_mul_left key hpos.le

theorem rsearch_succ (ch : ℕ) (sg : Bool) (n : ℕ) (c : RCell) :
    rsearch ch sg (n + 1) c = (rcellOK ch sg c ||
      cond (Nat.ble c.m1 c.m2)
        (rsearch ch sg n ⟨c.ju + c.ju, c.jv + c.jv, c.m1 + 1, c.jt, c.m2⟩ &&
          rsearch ch sg n ⟨c.ju + c.ju + 1, c.jv + c.jv, c.m1 + 1, c.jt, c.m2⟩ &&
          rsearch ch sg n ⟨c.ju + c.ju, c.jv + c.jv + 1, c.m1 + 1, c.jt, c.m2⟩ &&
          rsearch ch sg n ⟨c.ju + c.ju + 1, c.jv + c.jv + 1, c.m1 + 1, c.jt, c.m2⟩)
        (rsearch ch sg n ⟨c.ju, c.jv, c.m1, c.jt + c.jt, c.m2 + 1⟩ &&
          rsearch ch sg n ⟨c.ju, c.jv, c.m1, c.jt + c.jt + 1, c.m2 + 1⟩)) := rfl

theorem rsearch_sound (ch : ℕ) (hch : ch < 6) (sg : Bool) (fuel : ℕ) :
    ∀ c : RCell, rsearch ch sg fuel c = true → ∀ u v t, inSq c.ju c.m1 u → inSq c.jv c.m1 v →
      inT c.jt c.m2 t → Separated (Fr ch u v * Mr (if sg then -1 else 1) t) := by
  induction fuel with
  | zero => intro c h; exact rcell_sound ch hch sg c h
  | succ n ih =>
    intro c h u v t hu hv ht
    rw [rsearch_succ, Bool.or_eq_true] at h
    rcases h with h | h
    · exact rcell_sound ch hch sg c h u v t hu hv ht
    · cases hm : Nat.ble c.m1 c.m2
      · rw [hm, Bool.cond_false, Bool.and_eq_true] at h
        rcases inT_split ht with ht' | ht'
        · exact ih _ h.1 u v t hu hv ht'
        · exact ih _ h.2 u v t hu hv ht'
      · rw [hm, Bool.cond_true] at h
        simp only [Bool.and_eq_true] at h
        obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
        rcases inSq_split hu with hu' | hu' <;> rcases inSq_split hv with hv' | hv'
        · exact ih _ h1 u v t hu' hv' ht
        · exact ih _ h3 u v t hu' hv' ht
        · exact ih _ h2 u v t hu' hv' ht
        · exact ih _ h4 u v t hu' hv' ht

/-! ## Complex search -/

theorem wAt_ev (B : Nat → Nat → V3 P6) (xs : Bool) (x y : ℕ) (zs : Bool) (zv : ℕ) (i k : ℕ)
    (s t : ℝ) : (wAt B xs x y zs zv i k).ev s t =
      Mc (sgnR xs x) y (sgnR zs zv) *ᵥ (B i k).ev s t := by
  rw [wAt, applyPh_ev]; simp [sgnR]

/-- The difference of two face values is affine in `z`. -/
theorem gap_affine (a1 b1 a2 b2 : Fin 3 → ℝ) (X Y Z : ℝ) :
    a1 ⬝ᵥ (Mc X Y Z *ᵥ b1) - a2 ⬝ᵥ (Mc X Y Z *ᵥ b2) =
      (a1 ⬝ᵥ (Mc X Y 0 *ᵥ b1) - a2 ⬝ᵥ (Mc X Y 0 *ᵥ b2)) + Z * (a1 2 * b1 2 - a2 2 * b2 2) := by
  simp [Mc, mulVec, dotProduct, Fin.sum_univ_three]; ring

theorem gap_interp (a1 b1 a2 b2 : Fin 3 → ℝ) (X Y za zb Z : ℝ) (hz : za ≤ Z ∧ Z ≤ zb)
    (ha : a2 ⬝ᵥ (Mc X Y za *ᵥ b2) < a1 ⬝ᵥ (Mc X Y za *ᵥ b1))
    (hb : a2 ⬝ᵥ (Mc X Y zb *ᵥ b2) < a1 ⬝ᵥ (Mc X Y zb *ᵥ b1)) :
    a2 ⬝ᵥ (Mc X Y Z *ᵥ b2) < a1 ⬝ᵥ (Mc X Y Z *ᵥ b1) := by
  have ea := gap_affine a1 b1 a2 b2 X Y za
  have eb := gap_affine a1 b1 a2 b2 X Y zb
  have ez := gap_affine a1 b1 a2 b2 X Y Z
  set g := a1 ⬝ᵥ (Mc X Y 0 *ᵥ b1) - a2 ⬝ᵥ (Mc X Y 0 *ᵥ b2)
  set e := a1 2 * b1 2 - a2 2 * b2 2
  rcases le_total 0 e with he | he
  · nlinarith [mul_le_mul_of_nonneg_right hz.1 he]
  · nlinarith [mul_le_mul_of_nonpos_right hz.2 he]

/-- Semantic content of a leaf for the pair `(i1, i2)` on `Z ∈ [Za, Zb]`. -/
theorem zpair_sound {ch1 ch2 : ℕ} (h1 : ch1 < 6) (h2 : ch2 < 6) (c : CCell) {xs : Bool}
    {x y : ℕ} {zas : Bool} {za : ℕ} {zbs : Bool} {zb : ℕ} {i1 i2 : ℕ}
    (h : zpairOK (blockA ch1 c.ju c.jv c.m1) (blockB ch2 c.ku c.kv c.m2) xs x y zas za zbs zb
      i1 i2 = true) {s1 s2 s3 s4 : ℝ} (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1) (hs3 : |s3| ≤ 1)
    (hs4 : |s4| ≤ 1) (Z : ℝ) (hZ : sgnR zas za ≤ Z ∧ Z ≤ sgnR zbs zb) :
    Separated (Fr ch1 (cco c.ju c.m1 s1) (cco c.jv c.m1 s2) * Mc (sgnR xs x) y Z *
      (Fr ch2 (cco c.ku c.m2 s3) (cco c.kv c.m2 s4))ᵀ) := by
  simp only [zpairOK, Bool.and_eq_true, Nat.blt_eq] at h
  obtain ⟨⟨⟨hi1, hi2⟩, hpa⟩, hpb⟩ := h
  refine sep_of_pair _ ⟨i1, hi1⟩ ⟨i2, hi2⟩ fun k k' => ?_
  rw [fval_FMG, fval_FMG]
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ (c.m1 + 1)) ^ 2 * ((2 : ℝ) ^ (c.m2 + 1)) ^ 2 := by positivity
  have conv : ∀ (zs' : Bool) (zv : ℕ),
      pairOK (blockA ch1 c.ju c.jv c.m1) (wAt (blockB ch2 c.ku c.kv c.m2) xs x y zs' zv) i1 i2 =
        true →
      (Fr ch1 (cco c.ju c.m1 s1) (cco c.jv c.m1 s2))ᵀ *ᵥ normalConj (rep ⟨i2, hi2⟩) ⬝ᵥ
          (Mc (sgnR xs x) y (sgnR zs' zv) *ᵥ
            ((Fr ch2 (cco c.ku c.m2 s3) (cco c.kv c.m2 s4))ᵀ *ᵥ
              vertex (faceIdx (rep ⟨i2, hi2⟩) k'))) <
        (Fr ch1 (cco c.ju c.m1 s1) (cco c.jv c.m1 s2))ᵀ *ᵥ normalConj (rep ⟨i1, hi1⟩) ⬝ᵥ
          (Mc (sgnR xs x) y (sgnR zs' zv) *ᵥ
            ((Fr ch2 (cco c.ku c.m2 s3) (cco c.kv c.m2 s4))ᵀ *ᵥ
              vertex (faceIdx (rep ⟨i1, hi1⟩) k))) := by
    intro zs' zv hp
    have key := pairOK_sound hp hs1 hs2 hs3 hs4 k.isLt k'.isLt
    rw [wAt_ev, wAt_ev] at key
    have a1 := blockA_ev ch1 c.ju c.jv c.m1 h1 ⟨i1, hi1⟩ s1 s2
    have a2 := blockA_ev ch1 c.ju c.jv c.m1 h1 ⟨i2, hi2⟩ s1 s2
    have b1 := blockB_ev ch2 c.ku c.kv c.m2 h2 ⟨i1, hi1⟩ k s3 s4
    have b2 := blockB_ev ch2 c.ku c.kv c.m2 h2 ⟨i2, hi2⟩ k' s3 s4
    rw [a1, a2, b1, b2, mulVec_smul, mulVec_smul, smul_dot_smul, smul_dot_smul] at key
    exact lt_of_mul_lt_mul_left key hpos.le
  exact gap_interp _ _ _ _ _ _ _ _ Z hZ (conv zas za hpa) (conv zbs zb hpb)

theorem cond2 {b : Bool} {x y : Option ℕ} {z : ℕ} (h : cond b x y = some z) :
    (b = true ∧ x = some z) ∨ (b = false ∧ y = some z) := by
  cases b <;> simp_all

theorem cond_some {b : Bool} {x : ℕ} {z : ℕ} (h : cond b (some x) none = some z) :
    b = true := by
  cases b <;> simp_all

/-- Phase data as reals: `X = ±x`, `Y = y`, `D = d`. -/
private noncomputable def phX (n : ℕ) : ℝ := sgnR (phase n).1 (phase n).2.1
private def phY (n : ℕ) : ℕ := (phase n).2.2.1
private def phD (n : ℕ) : ℕ := (phase n).2.2.2

theorem phD_pos (n : ℕ) : 0 < phD n := by
  unfold phD phase
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp

theorem cleaf_sound {ch1 ch2 : ℕ} (h1 : ch1 < 6) (h2 : ch2 < 6) (c : CCell) {s s' : ℕ}
    (h : cleaf ch1 ch2 c s = some s') {s1 s2 s3 s4 : ℝ} (hs1 : |s1| ≤ 1) (hs2 : |s2| ≤ 1)
    (hs3 : |s3| ≤ 1) (hs4 : |s4| ≤ 1) : ∃ n : ℕ, ∀ z : ℝ, |z| ≤ 1 →
      Separated (Fr ch1 (cco c.ju c.m1 s1) (cco c.jv c.m1 s2) *
        Mc (phX n) (phY n) (phD n * z) * (Fr ch2 (cco c.ku c.m2 s3) (cco c.kv c.m2 s4))ᵀ) := by
  dsimp only [cleaf] at h
  rcases cond2 h with ⟨_, h⟩ | ⟨_, h⟩
  · -- leaf of type 1
    have hl := cond_some h
    refine ⟨dg (dr s), fun z hz => ?_⟩
    unfold leaf1OK at hl
    have hD : (0 : ℝ) ≤ phD (dg (dr s)) := by exact_mod_cast (phD_pos _).le
    refine zpair_sound h1 h2 c hl hs1 hs2 hs3 hs4 _ ⟨?_, ?_⟩
    · have := (abs_le.1 hz).1
      simp only [sgnR, ite_true]
      unfold phD at hD ⊢
      nlinarith
    · have := (abs_le.1 hz).2
      simp only [sgnR, Bool.false_eq_true, ite_false]
      unfold phD at hD ⊢
      nlinarith
  · rcases cond2 h with ⟨_, h⟩ | ⟨_, h⟩
    · -- leaf of type 2
      have hl := cond_some h
      refine ⟨dg (dr s), fun z hz => ?_⟩
      unfold leaf2OK at hl
      rw [Bool.and_eq_true] at hl
      have hD : (0 : ℝ) ≤ phD (dg (dr s)) := by exact_mod_cast (phD_pos _).le
      rcases le_total z 0 with hz0 | hz0
      · refine zpair_sound h1 h2 c hl.1 hs1 hs2 hs3 hs4 _ ⟨?_, ?_⟩
        · have := (abs_le.1 hz).1
          simp only [sgnR, ite_true]
          unfold phD at hD ⊢
          nlinarith
        · simp only [sgnR, Bool.false_eq_true, ite_false, Nat.cast_zero]
          unfold phD at hD ⊢
          nlinarith
      · refine zpair_sound h1 h2 c hl.2 hs1 hs2 hs3 hs4 _ ⟨?_, ?_⟩
        · simp only [sgnR, Bool.false_eq_true, ite_false, Nat.cast_zero]
          unfold phD at hD ⊢
          nlinarith
        · have := (abs_le.1 hz).2
          simp only [sgnR, Bool.false_eq_true, ite_false]
          unfold phD at hD ⊢
          nlinarith
    · cases h

theorem obind_some {o : Option ℕ} {f : ℕ → Option ℕ} {z : ℕ} (h : obind o f = some z) :
    ∃ y, o = some y ∧ f y = some z := by
  cases o with
  | none => cases h
  | some y => exact ⟨y, rfl, h⟩

theorem csearchD_succ (ch1 ch2 n : ℕ) (c : CCell) (s : ℕ) :
    csearchD ch1 ch2 (n + 1) c s =
      cond (Nat.beq (dg s) 0)
        (cond (Nat.ble c.m1 c.m2)
          (obind (csearchD ch1 ch2 n ⟨c.ju + c.ju, c.jv + c.jv, c.m1 + 1, c.ku, c.kv, c.m2⟩ (dr s))
            fun s => obind (csearchD ch1 ch2 n
              ⟨c.ju + c.ju + 1, c.jv + c.jv, c.m1 + 1, c.ku, c.kv, c.m2⟩ s)
            fun s => obind (csearchD ch1 ch2 n
              ⟨c.ju + c.ju, c.jv + c.jv + 1, c.m1 + 1, c.ku, c.kv, c.m2⟩ s)
            fun s => csearchD ch1 ch2 n
              ⟨c.ju + c.ju + 1, c.jv + c.jv + 1, c.m1 + 1, c.ku, c.kv, c.m2⟩ s)
          (obind (csearchD ch1 ch2 n ⟨c.ju, c.jv, c.m1, c.ku + c.ku, c.kv + c.kv, c.m2 + 1⟩ (dr s))
            fun s => obind (csearchD ch1 ch2 n
              ⟨c.ju, c.jv, c.m1, c.ku + c.ku + 1, c.kv + c.kv, c.m2 + 1⟩ s)
            fun s => obind (csearchD ch1 ch2 n
              ⟨c.ju, c.jv, c.m1, c.ku + c.ku, c.kv + c.kv + 1, c.m2 + 1⟩ s)
            fun s => csearchD ch1 ch2 n
              ⟨c.ju, c.jv, c.m1, c.ku + c.ku + 1, c.kv + c.kv + 1, c.m2 + 1⟩ s))
        (cleaf ch1 ch2 c s) := rfl

/-- Conclusion of a successful complex search on a cell. -/
private def CConcl (ch1 ch2 : ℕ) (c : CCell) : Prop :=
  ∀ u v u' v', inSq c.ju c.m1 u → inSq c.jv c.m1 v → inSq c.ku c.m2 u' → inSq c.kv c.m2 v' →
    ∃ n : ℕ, ∀ z : ℝ, |z| ≤ 1 →
      Separated (Fr ch1 u v * Mc (phX n) (phY n) (phD n * z) * (Fr ch2 u' v')ᵀ)

theorem csearchD_sound (ch1 ch2 : ℕ) (h1 : ch1 < 6) (h2 : ch2 < 6) (fuel : ℕ) :
    ∀ c s s', csearchD ch1 ch2 fuel c s = some s' → CConcl ch1 ch2 c := by
  have leaf : ∀ c s s', cleaf ch1 ch2 c s = some s' → CConcl ch1 ch2 c := by
    intro c s s' h u v u' v' hu hv hu' hv'
    obtain ⟨s1, hs1, rfl⟩ := inSq_coord hu
    obtain ⟨s2, hs2, rfl⟩ := inSq_coord hv
    obtain ⟨s3, hs3, rfl⟩ := inSq_coord hu'
    obtain ⟨s4, hs4, rfl⟩ := inSq_coord hv'
    exact cleaf_sound h1 h2 c h hs1 hs2 hs3 hs4
  induction fuel with
  | zero => exact leaf
  | succ n ih =>
    intro c s s' h
    rw [csearchD_succ] at h
    rcases cond2 h with ⟨_, h⟩ | ⟨_, h⟩
    · rcases cond2 h with ⟨_, h⟩ | ⟨_, h⟩
      · obtain ⟨y1, e1, h⟩ := obind_some h
        obtain ⟨y2, e2, h⟩ := obind_some h
        obtain ⟨y3, e3, e4⟩ := obind_some h
        have c1 := ih _ _ _ e1
        have c2 := ih _ _ _ e2
        have c3 := ih _ _ _ e3
        have c4 := ih _ _ _ e4
        intro u v u' v' hu hv hu' hv'
        rcases inSq_split hu with hx | hx <;> rcases inSq_split hv with hy | hy
        · exact c1 u v u' v' hx hy hu' hv'
        · exact c3 u v u' v' hx hy hu' hv'
        · exact c2 u v u' v' hx hy hu' hv'
        · exact c4 u v u' v' hx hy hu' hv'
      · obtain ⟨y1, e1, h⟩ := obind_some h
        obtain ⟨y2, e2, h⟩ := obind_some h
        obtain ⟨y3, e3, e4⟩ := obind_some h
        have c1 := ih _ _ _ e1
        have c2 := ih _ _ _ e2
        have c3 := ih _ _ _ e3
        have c4 := ih _ _ _ e4
        intro u v u' v' hu hv hu' hv'
        rcases inSq_split hu' with hx | hx <;> rcases inSq_split hv' with hy | hy
        · exact c1 u v u' v' hu hv hx hy
        · exact c3 u v u' v' hu hv hx hy
        · exact c2 u v u' v' hu hv hx hy
        · exact c4 u v u' v' hu hv hx hy
    · exact leaf c s s' h

end Icosahedron.K

end

section

/-!
# Chart frames and the decomposition of a complex orthogonal matrix

* `Fr_tt`, `Fr_tt'`, `Fr_det`: `Fr ch u v` is `μ = 1 + u² + v²` times a rotation.
* `cover`: every unit vector is the (scaled) third column of some chart frame with
  `|u|, |v| ≤ 1/2`.
* `frame_decomp`: if `Tᵀ T = 1`, `det T = 1`, `Im T · b = 0` and the chart frames
  `Fr ch1 u v`, `Fr ch2 u' v'` have third columns `μ · Re T · b` and `μ' · b`, then
  `(Fr ch1 u v)ᵀ T (Fr ch2 u' v') = μ μ' · diag(p I + r J, 1)` with `p² + r² = 1`.
-/

namespace Icosahedron.K

open Icosahedron Matrix Complex

private noncomputable def mu (u v : ℝ) : ℝ := 1 + u ^ 2 + v ^ 2

theorem mu_pos (u v : ℝ) : 0 < mu u v := by unfold mu; positivity

private def e3 : Fin 3 → ℝ := ![0, 0, 1]

theorem Rq_tt (u v : ℝ) : (Rq u v)ᵀ * Rq u v = (mu u v) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rq, mu, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Rq_tt' (u v : ℝ) : Rq u v * (Rq u v)ᵀ = (mu u v) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Rq, mu, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

theorem Rq_det (u v : ℝ) : (Rq u v).det = (mu u v) ^ 3 := by
  simp [Rq, mu, Matrix.det_fin_three]; ring

theorem chartM_props (ch : ℕ) (h : ch < 6) :
    (chartM ch)ᵀ * chartM ch = 1 ∧ chartM ch * (chartM ch)ᵀ = 1 ∧ (chartM ch).det = 1 := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    interval_cases ch <;> fin_cases i <;> fin_cases j <;>
      simp [chartM, Matrix.mul_apply, Fin.sum_univ_three]
  · ext i j
    interval_cases ch <;> fin_cases i <;> fin_cases j <;>
      simp [chartM, Matrix.mul_apply, Fin.sum_univ_three]
  · interval_cases ch <;> simp [chartM, Matrix.det_fin_three]

theorem Fr_tt (ch : ℕ) (h : ch < 6) (u v : ℝ) :
    (Fr ch u v)ᵀ * Fr ch u v = (mu u v) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨h1, -, -⟩ := chartM_props ch h
  rw [Fr, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (chartM ch)ᵀ, h1,
    Matrix.one_mul, Rq_tt]

theorem Fr_tt' (ch : ℕ) (h : ch < 6) (u v : ℝ) :
    Fr ch u v * (Fr ch u v)ᵀ = (mu u v) ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  obtain ⟨-, h2, -⟩ := chartM_props ch h
  rw [Fr, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (Rq u v), Rq_tt',
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, h2]

theorem Fr_det (ch : ℕ) (h : ch < 6) (u v : ℝ) : (Fr ch u v).det = (mu u v) ^ 3 := by
  obtain ⟨-, -, h3⟩ := chartM_props ch h
  rw [Fr, det_mul, h3, Rq_det, one_mul]

theorem Fr_zero : Fr 0 0 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Fr, chartM, Rq, Matrix.mul_apply, Fin.sum_univ_three]

theorem mu_zero : mu 0 0 = 1 := by simp [mu]

/-! ## Covering the sphere by six charts -/

/-- One chart: local axis `(a₁, a₂, a₃)` with `a₃ ≥ |a₁|, |a₂|`, `a₁² + a₂² + a₃² = 1`. -/
theorem local_axis (a1 a2 a3 : ℝ) (h : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (h1 : |a1| ≤ a3)
    (h2 : |a2| ≤ a3) :
    let u := -a2 / (1 + a3)
    let v := a1 / (1 + a3)
    |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧
      2 * v = mu u v * a1 ∧ -(2 * u) = mu u v * a2 ∧ 1 - u ^ 2 - v ^ 2 = mu u v * a3 := by
  intro u v
  have ha3 : 0 ≤ a3 := le_trans (abs_nonneg _) h1
  have ha3' : a3 ≤ 1 := by nlinarith [sq_nonneg a1, sq_nonneg a2]
  have hw : 0 < 1 + a3 := by linarith
  have key : a1 ^ 2 + a2 ^ 2 = (1 - a3) * (1 + a3) := by linear_combination h
  have hmu : mu u v = 2 / (1 + a3) := by
    simp only [mu, u, v]
    rw [div_pow, div_pow, neg_sq]
    field_simp
    linear_combination key
  have half : a3 / (1 + a3) ≤ 1 / 2 := by
    rw [div_le_iff₀ hw]; linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp only [u, abs_div, abs_neg, abs_of_pos hw]
    exact le_trans (div_le_div_of_nonneg_right h2 hw.le) half
  · simp only [v, abs_div, abs_of_pos hw]
    exact le_trans (div_le_div_of_nonneg_right h1 hw.le) half
  · rw [hmu]; simp only [v]; field_simp
  · rw [hmu]; simp only [u]; field_simp
  · rw [hmu]; simp only [u, v]
    rw [div_pow, div_pow, neg_sq]
    field_simp
    linear_combination -h

/-- `local_axis` with the chart coordinates as opaque witnesses, so that later `linarith`
calls see `u`, `v` as atoms instead of differently simplified quotients. -/
theorem local_axis_ex (a1 a2 a3 : ℝ) (h : a1 ^ 2 + a2 ^ 2 + a3 ^ 2 = 1) (h1 : |a1| ≤ a3)
    (h2 : |a2| ≤ a3) :
    ∃ u v : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧
      2 * v = mu u v * a1 ∧ -(2 * u) = mu u v * a2 ∧ 1 - u ^ 2 - v ^ 2 = mu u v * a3 :=
  ⟨-a2 / (1 + a3), a1 / (1 + a3), local_axis a1 a2 a3 h h1 h2⟩

theorem Fr_e3 (ch : ℕ) (u v : ℝ) : Fr ch u v *ᵥ e3 = chartM ch *ᵥ ![2 * v, -(2 * u), 1 - u ^ 2 - v ^ 2] := by
  rw [Fr, ← mulVec_mulVec]
  congr 1
  funext i
  fin_cases i <;> simp [Rq, e3, mulVec, dotProduct, Fin.sum_univ_three]

theorem cover (d : Fin 3 → ℝ) (hd : d ⬝ᵥ d = 1) :
    ∃ ch, ch < 6 ∧ ∃ u v : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧ Fr ch u v *ᵥ e3 = mu u v • d := by
  have hd' : d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 = 1 := by
    simp [dotProduct, Fin.sum_univ_three] at hd; linear_combination hd
  -- choose the largest coordinate in absolute value
  rcases le_total |d 0| |d 2| with h02 | h02 <;> rcases le_total |d 1| |d 2| with h12 | h12 <;>
    rcases le_total |d 0| |d 1| with h01 | h01
  all_goals first
    | -- pole ±e₂
      (have hm0 : |d 0| ≤ |d 2| := by linarith
       have hm1 : |d 1| ≤ |d 2| := by linarith
       rcases le_total 0 (d 2) with hs | hs
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 0) (d 1) (d 2) hd'
           (by rwa [abs_of_nonneg hs] at hm0) (by rwa [abs_of_nonneg hs] at hm1)
         refine ⟨0, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 0) (-d 1) (-d 2) (by linear_combination hd')
           (by rwa [abs_of_nonpos hs] at hm0) (by rw [abs_neg]; rwa [abs_of_nonpos hs] at hm1)
         refine ⟨1, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith)
    | -- pole ±e₀: local axis (d 1, σ d 2, σ d 0)
      (have hm1 : |d 1| ≤ |d 0| := by linarith
       have hm2 : |d 2| ≤ |d 0| := by linarith
       rcases le_total 0 (d 0) with hs | hs
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 1) (d 2) (d 0) (by linear_combination hd')
           (by rwa [abs_of_nonneg hs] at hm1) (by rwa [abs_of_nonneg hs] at hm2)
         refine ⟨2, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 1) (-d 2) (-d 0) (by linear_combination hd')
           (by rwa [abs_of_nonpos hs] at hm1) (by rw [abs_neg]; rwa [abs_of_nonpos hs] at hm2)
         refine ⟨3, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith)
    | -- pole ±e₁: local axis (d 2, σ d 0, σ d 1)
      (have hm0 : |d 0| ≤ |d 1| := by linarith
       have hm2 : |d 2| ≤ |d 1| := by linarith
       rcases le_total 0 (d 1) with hs | hs
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 2) (d 0) (d 1) (by linear_combination hd')
           (by rwa [abs_of_nonneg hs] at hm2) (by rwa [abs_of_nonneg hs] at hm0)
         refine ⟨4, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith
       · obtain ⟨u, v, hu, hv, e1, e2, e3'⟩ := local_axis_ex (d 2) (-d 0) (-d 1) (by linear_combination hd')
           (by rwa [abs_of_nonpos hs] at hm2) (by rw [abs_neg]; rwa [abs_of_nonpos hs] at hm0)
         refine ⟨5, by norm_num, u, v, hu, hv, ?_⟩
         rw [Fr_e3]; funext i
         fin_cases i <;> simp [chartM, mulVec, dotProduct, Fin.sum_univ_three] <;> linarith)

/-! ## A complex orthogonal matrix in chart frames -/

/-- A real matrix as a complex one. -/
private noncomputable def cM (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  A.map (fun x : ℝ => (x : ℂ))

@[simp] theorem cM_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    cM A i j = (A i j : ℂ) := rfl

theorem cM_det (A : Matrix (Fin 3) (Fin 3) ℝ) : (cM A).det = (A.det : ℂ) := by
  simp [Matrix.det_fin_three]

theorem cM_mul_transpose {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (h : A * Aᵀ = c • 1) :
    cM A * (cM A)ᵀ = (c : ℂ) • 1 := by
  ext i j
  have e := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, cM_apply] at e ⊢
  split_ifs at e ⊢ <;> simp only [mul_one, mul_zero] at e ⊢ <;> exact_mod_cast e

theorem cM_transpose_mul {A : Matrix (Fin 3) (Fin 3) ℝ} {c : ℝ} (h : Aᵀ * A = c • 1) :
    (cM A)ᵀ * cM A = (c : ℂ) • 1 := by
  ext i j
  have e := congrFun (congrFun h i) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, cM_apply] at e ⊢
  split_ifs at e ⊢ <;> simp only [mul_one, mul_zero] at e ⊢ <;> exact_mod_cast e

/-- If `Tᵀ T = 1`, `det T = 1`, `Im T · b = 0` and the chart frames have third columns
`μ · Re T · b` and `μ' · b`, then in these frames `T` is `μ μ' · diag(p I + r J, 1)` with
`p² + r² = 1`. -/
theorem frame_decomp (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) (hdet : T.det = 1)
    (b : Fin 3 → ℝ) (hY : T.map Complex.im *ᵥ b = 0) {ch1 ch2 : ℕ} (h1 : ch1 < 6)
    (h2 : ch2 < 6) {u v u' v' : ℝ}
    (hF1 : Fr ch1 u v *ᵥ e3 = mu u v • (T.map Complex.re *ᵥ b))
    (hF2 : Fr ch2 u' v' *ᵥ e3 = mu u' v' • b) :
    ∃ p r : ℂ, p ^ 2 + r ^ 2 = 1 ∧
      (cM (Fr ch1 u v))ᵀ * T * cM (Fr ch2 u' v') =
        ((mu u v : ℂ) * mu u' v') • !![p, -r, 0; r, p, 0; 0, 0, 1] := by
  have hμ := mu_pos u v
  have hμ' := mu_pos u' v'
  have hk0 : (mu u v : ℂ) * mu u' v' ≠ 0 := by
    have : (mu u v : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
    have : (mu u' v' : ℂ) ≠ 0 := by exact_mod_cast hμ'.ne'
    positivity
  have hm1 : (mu u v : ℂ) ≠ 0 := by exact_mod_cast hμ.ne'
  have hm2 : (mu u' v' : ℂ) ≠ 0 := by exact_mod_cast hμ'.ne'
  -- real third columns
  have hc1 : ∀ l, Fr ch1 u v l 2 = mu u v * (T.map Complex.re *ᵥ b) l := by
    intro l
    have := congrFun hF1 l
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e3] using this
  have he3 : ∀ i, (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 = e3 i := by
    intro i; fin_cases i <;> rfl
  have hwE : ∀ i, Fr ch1 u v 0 i * (T.map Complex.re *ᵥ b) 0 +
      Fr ch1 u v 1 i * (T.map Complex.re *ᵥ b) 1 + Fr ch1 u v 2 i * (T.map Complex.re *ᵥ b) 2 =
        mu u v * e3 i := by
    intro i
    have tt := congrFun (congrFun (Fr_tt ch1 h1 u v) i) 2
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, hc1,
      Matrix.smul_apply, smul_eq_mul, he3] at tt
    have : mu u v * (Fr ch1 u v 0 i * (T.map Complex.re *ᵥ b) 0 +
        Fr ch1 u v 1 i * (T.map Complex.re *ᵥ b) 1 + Fr ch1 u v 2 i * (T.map Complex.re *ᵥ b) 2 -
          mu u v * e3 i) = 0 := by linear_combination tt
    exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hμ.ne')
  have hcol : ∀ m, Fr ch2 u' v' m 2 = mu u' v' * b m := by
    intro m
    have := congrFun hF2 m
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three, e3] using this
  have hTb : ∀ l, T l 0 * (b 0 : ℂ) + T l 1 * (b 1 : ℂ) + T l 2 * (b 2 : ℂ) =
      ((T.map Complex.re *ᵥ b) l : ℂ) := by
    intro l
    have hy := congrFun hY l
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Fin.sum_univ_three,
      Pi.zero_apply] at hy ⊢
    apply Complex.ext
    · simp
    · simp; linarith
  obtain ⟨M, hM⟩ : ∃ M, M = (cM (Fr ch1 u v))ᵀ * T * cM (Fr ch2 u' v') := ⟨_, rfl⟩
  rw [← hM]
  -- `Mᵀ M = k² I`
  have hMM : Mᵀ * M = ((mu u v : ℂ) * mu u' v') ^ 2 • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    have hA1 := cM_mul_transpose (Fr_tt' ch1 h1 u v)
    have hA2 := cM_transpose_mul (Fr_tt ch2 h2 u' v')
    have e : Mᵀ * M = (cM (Fr ch2 u' v'))ᵀ * (Tᵀ * ((cM (Fr ch1 u v) * (cM (Fr ch1 u v))ᵀ) *
        (T * cM (Fr ch2 u' v')))) := by
      simp only [hM, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [e, hA1, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, ← Matrix.mul_assoc Tᵀ, hT,
      Matrix.one_mul, Matrix.mul_smul, hA2, smul_smul]
    congr 1
    push_cast
    ring
  -- third column: `M e₃ = k e₃`
  have hM2 : ∀ i, M i 2 = (mu u v : ℂ) * mu u' v' * (e3 i : ℂ) := by
    intro i
    have t0 := hTb 0
    have t1 := hTb 1
    have t2 := hTb 2
    have hwc : (Fr ch1 u v 0 i : ℂ) * ((T.map Complex.re *ᵥ b) 0 : ℂ) +
        (Fr ch1 u v 1 i : ℂ) * ((T.map Complex.re *ᵥ b) 1 : ℂ) +
        (Fr ch1 u v 2 i : ℂ) * ((T.map Complex.re *ᵥ b) 2 : ℂ) = (mu u v : ℂ) * (e3 i : ℂ) := by
      exact_mod_cast hwE i
    simp only [hM, Matrix.mul_apply, Matrix.transpose_apply, cM_apply, Fin.sum_univ_three, hcol]
    push_cast
    linear_combination (mu u' v' : ℂ) * ((Fr ch1 u v 0 i : ℂ) * t0 + (Fr ch1 u v 1 i : ℂ) * t1 +
      (Fr ch1 u v 2 i : ℂ) * t2 + hwc)
  have hz02 : M 0 2 = 0 := by simpa [e3] using hM2 0
  have hz12 : M 1 2 = 0 := by simpa [e3] using hM2 1
  have hz22 : M 2 2 = (mu u v : ℂ) * mu u' v' := by simpa [e3] using hM2 2
  -- entries of `Mᵀ M`
  have E : ∀ i j, M 0 i * M 0 j + M 1 i * M 1 j + M 2 i * M 2 j =
      ((mu u v : ℂ) * mu u' v') ^ 2 * (if i = j then 1 else 0) := by
    intro i j
    have := congrFun (congrFun hMM i) j
    simpa [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] using this
  have e20 : M 0 2 * M 0 0 + M 1 2 * M 1 0 + M 2 2 * M 2 0 = 0 := by simpa using E 2 0
  have e21 : M 0 2 * M 0 1 + M 1 2 * M 1 1 + M 2 2 * M 2 1 = 0 := by simpa using E 2 1
  have hz20 : M 2 0 = 0 := by
    have : (mu u v : ℂ) * mu u' v' * M 2 0 = 0 := by
      rw [hz02, hz12, hz22] at e20; linear_combination e20
    exact (mul_eq_zero.1 this).resolve_left hk0
  have hz21 : M 2 1 = 0 := by
    have : (mu u v : ℂ) * mu u' v' * M 2 1 = 0 := by
      rw [hz02, hz12, hz22] at e21; linear_combination e21
    exact (mul_eq_zero.1 this).resolve_left hk0
  have e00 : M 0 0 ^ 2 + M 1 0 ^ 2 = ((mu u v : ℂ) * mu u' v') ^ 2 := by
    have := E 0 0; rw [hz20] at this; simp at this; linear_combination this
  have e01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 = 0 := by
    have := E 0 1; rw [hz20, hz21] at this; simp at this; linear_combination this
  -- determinant
  have hdM : M.det = ((mu u v : ℂ) * mu u' v') ^ 3 := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, cM_det, cM_det, Fr_det ch1 h1,
      Fr_det ch2 h2, hdet]
    push_cast
    ring
  rw [Matrix.det_fin_three, hz02, hz12, hz22, hz20, hz21] at hdM
  have edet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = ((mu u v : ℂ) * mu u' v') ^ 2 := by
    have : (mu u v : ℂ) * mu u' v' * (M 0 0 * M 1 1 - M 0 1 * M 1 0 -
        ((mu u v : ℂ) * mu u' v') ^ 2) = 0 := by linear_combination hdM
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h hk0
    · linear_combination h
  have hk2 : ((mu u v : ℂ) * mu u' v') ^ 2 ≠ 0 := pow_ne_zero 2 hk0
  have hd : M 1 1 = M 0 0 := by
    have : (M 1 1 - M 0 0) * ((mu u v : ℂ) * mu u' v') ^ 2 = 0 := by
      linear_combination M 0 0 * edet + M 1 0 * e01 - M 1 1 * e00
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exact absurd h hk2
  have hb : M 0 1 = -M 1 0 := by
    have : (M 0 1 + M 1 0) * ((mu u v : ℂ) * mu u' v') ^ 2 = 0 := by
      linear_combination M 0 0 * e01 - M 0 1 * e00 - M 1 0 * edet
    rcases mul_eq_zero.1 this with h | h
    · linear_combination h
    · exact absurd h hk2
  refine ⟨M 0 0 / ((mu u v : ℂ) * mu u' v'), M 1 0 / ((mu u v : ℂ) * mu u' v'), ?_, ?_⟩
  · rw [div_pow, div_pow, ← add_div, e00, div_self hk2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hz02, hz12, hz22, hz20, hz21, hd, hb] <;> field_simp

/-! ## Assembly helpers -/

theorem fval_smul (c : ℝ) (A : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 10) (k : Fin 3) :
    fval (c • A) i k = c * fval A i k := by
  simp only [fval, Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.smul_apply, smul_eq_mul]
  ring

theorem sep_smul {A : Matrix (Fin 3) (Fin 3) ℝ} (h : Separated A) {c : ℝ} (hc : 0 < c) :
    Separated (c • A) := by
  intro x
  obtain ⟨i, hi⟩ := h (x / c)
  refine ⟨i, ?_⟩
  rcases hi with hi | hi
  · left
    intro k
    have := hi k
    rw [div_lt_iff₀ hc] at this
    rw [fval_smul]; linarith
  · right
    intro k
    have := hi k
    rw [lt_div_iff₀ hc] at this
    rw [fval_smul]; linarith

theorem phase_norm (n : ℕ) : phX n ^ 2 + (phY n : ℝ) ^ 2 = (phD n : ℝ) ^ 2 := by
  unfold phX phY phD sgnR phase
  rcases n with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | n <;> simp <;>
    norm_num

theorem phD_pos' (n : ℕ) : (0 : ℝ) < phD n := by exact_mod_cast phD_pos n

theorem inSq_zero {u : ℝ} (h : |u| ≤ 1 / 2) : inSq 0 0 u := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold inSq; norm_num; constructor <;> linarith

theorem inT_zero {t : ℝ} (h : |t| ≤ 1) : inT 0 0 t := by
  obtain ⟨h1, h2⟩ := abs_le.1 h
  unfold inT; norm_num; constructor <;> linarith

theorem dot_mulVec_self (A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ) :
    (A *ᵥ w) ⬝ᵥ (A *ᵥ w) = w ⬝ᵥ ((Aᵀ * A) *ᵥ w) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec w Aᵀ, Matrix.vecMul_transpose]

theorem dot_self_nonneg (x : Fin 3 → ℝ) : 0 ≤ x ⬝ᵥ x := by
  simp only [dotProduct, Fin.sum_univ_three]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- `F (Fᵀ A G) Gᵀ = a b A` for frames with `F Fᵀ = a I`, `G Gᵀ = b I`. -/
theorem sandwich {F G : Matrix (Fin 3) (Fin 3) ℝ} {a b : ℝ} (hF : F * Fᵀ = a • 1)
    (hG : G * Gᵀ = b • 1) (A : Matrix (Fin 3) (Fin 3) ℝ) :
    F * (Fᵀ * A * G) * Gᵀ = (a * b) • A := by
  have e : F * (Fᵀ * A * G) * Gᵀ = (F * Fᵀ) * A * (G * Gᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [e, hF, hG, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul,
    mul_comm]

/-- Real and imaginary parts of `T = Re T + i Im T` with `Tᵀ T = 1`. -/
theorem orth_parts (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) :
    (T.map Complex.re)ᵀ * T.map Complex.re = 1 + (T.map Complex.im)ᵀ * T.map Complex.im ∧
      (T.map Complex.re)ᵀ * T.map Complex.im + (T.map Complex.im)ᵀ * T.map Complex.re = 0 := by
  have e : ∀ i j, (Tᵀ * T) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by
    intro i j; rw [hT]
  constructor
  · ext i j
    have := congrArg Complex.re (e i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.map_apply,
      Matrix.add_apply, Matrix.one_apply] at this ⊢
    split_ifs at this ⊢ <;> simp at this ⊢ <;> linarith
  · ext i j
    have := congrArg Complex.im (e i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_three, Matrix.map_apply,
      Matrix.add_apply, Matrix.one_apply, Matrix.zero_apply] at this ⊢
    split_ifs at this <;> simp at this ⊢ <;> linarith

/-- A unit vector `b` with `Im T · b = 0`; then also `|Re T · b| = 1`. -/
theorem exists_ker (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) :
    ∃ b : Fin 3 → ℝ, T.map Complex.im *ᵥ b = 0 ∧ b ⬝ᵥ b = 1 ∧
      (T.map Complex.re *ᵥ b) ⬝ᵥ (T.map Complex.re *ᵥ b) = 1 := by
  obtain ⟨h1, h2⟩ := orth_parts T hT
  have key : ∀ w, (T.map Complex.re *ᵥ w) ⬝ᵥ (T.map Complex.re *ᵥ w) =
      w ⬝ᵥ w + (T.map Complex.im *ᵥ w) ⬝ᵥ (T.map Complex.im *ᵥ w) := by
    intro w
    rw [dot_mulVec_self, h1, Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add,
      ← dot_mulVec_self]
  have hX : (T.map Complex.re).det ≠ 0 := by
    intro hd
    obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hd
    have e := key w
    rw [hw, zero_dotProduct] at e
    have hww : w ⬝ᵥ w = 0 := by
      linarith [dot_self_nonneg w, dot_self_nonneg (T.map Complex.im *ᵥ w)]
    exact hw0 (dotProduct_self_eq_zero.1 hww)
  have hY : (T.map Complex.im).det = 0 := by
    have e : (T.map Complex.re)ᵀ * T.map Complex.im = -((T.map Complex.im)ᵀ * T.map Complex.re) :=
      eq_neg_of_add_eq_zero_left h2
    have := congrArg Matrix.det e
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_transpose, Fintype.card_fin] at this
    have h3 : (T.map Complex.re).det * (T.map Complex.im).det = 0 := by
      linear_combination (1 / 2 : ℝ) * this
    exact (mul_eq_zero.1 h3).resolve_left hX
  obtain ⟨w, hw0, hw⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hY
  have hpos : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (dot_self_nonneg w) (fun h => hw0 (dotProduct_self_eq_zero.1 h.symm))
  have hYb : T.map Complex.im *ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 0 := by
    rw [Matrix.mulVec_smul, hw, smul_zero]
  have hbb : ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) ⬝ᵥ ((Real.sqrt (w ⬝ᵥ w))⁻¹ • w) = 1 := by
    rw [smul_dot_smul, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
  refine ⟨_, hYb, hbb, ?_⟩
  rw [key, hbb, hYb, zero_dotProduct, add_zero]

/-- Real and imaginary parts of the decomposition of `frame_decomp`. -/
theorem map_re_decomp {F G : Matrix (Fin 3) (Fin 3) ℝ} {T : Matrix (Fin 3) (Fin 3) ℂ} {a b : ℝ}
    {p r : ℂ} (h : (cM F)ᵀ * T * cM G = ((a : ℂ) * b) • !![p, -r, 0; r, p, 0; 0, 0, 1]) :
    Fᵀ * T.map Complex.re * G = (a * b) • Mc p.re r.re 1 ∧
      Fᵀ * T.map Complex.im * G = (a * b) • Mc p.im r.im 0 := by
  have e : ∀ i j, ((cM F)ᵀ * T * cM G) i j =
      (((a : ℂ) * b) • !![p, -r, 0; r, p, 0; 0, 0, 1]) i j := by
    intro i j; rw [h]
  constructor
  · ext i j
    have := congrArg Complex.re (e i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cM_apply, Fin.sum_univ_three,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    fin_cases i <;> fin_cases j <;> simp [Mc] at this ⊢ <;> linarith
  · ext i j
    have := congrArg Complex.im (e i j)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, cM_apply, Fin.sum_univ_three,
      Matrix.map_apply, Matrix.smul_apply, smul_eq_mul] at this ⊢
    fin_cases i <;> fin_cases j <;> simp [Mc] at this ⊢ <;> linarith

/-- A rotation of the plane by the half-angle parametrization: `diag(p I + r J, 1)` is a
positive multiple of `Mr σ t` with `|t| ≤ 1`. -/
theorem Mc_rot {p r : ℝ} (h : p ^ 2 + r ^ 2 = 1) :
    ∃ sg : Bool, ∃ t : ℝ, |t| ≤ 1 ∧ Mr (if sg then -1 else 1) t = (1 + t ^ 2) • Mc p r 1 := by
  by_cases hp : 0 ≤ p
  · have hq : 0 < 1 + p := by linarith
    refine ⟨false, r / (1 + p), ?_, ?_⟩
    · rw [abs_div, abs_of_pos hq, div_le_one hq, ← abs_of_pos hq, abs_le_iff_mul_self_le]
      nlinarith
    · have ht : r / (1 + p) * (1 + p) = r := div_mul_cancel₀ r hq.ne'
      have e1 : 1 - (r / (1 + p)) ^ 2 = (1 + (r / (1 + p)) ^ 2) * p := by
        have : (1 + p) * (1 - (r / (1 + p)) ^ 2 - (1 + (r / (1 + p)) ^ 2) * p) = 0 := by
          linear_combination (-1 : ℝ) * h - (r / (1 + p) * (1 + p) + r) * ht
        have := (mul_eq_zero.1 this).resolve_left hq.ne'
        linear_combination this
      have e2 : 2 * (r / (1 + p)) = (1 + (r / (1 + p)) ^ 2) * r := by
        have : (1 + p) ^ 2 * (2 * (r / (1 + p)) - (1 + (r / (1 + p)) ^ 2) * r) = 0 := by
          linear_combination (-r) * h + (2 * (1 + p) - r / (1 + p) * (1 + p) * r - r * r) * ht
        have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hq.ne')
        linear_combination this
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Mr, Mc] <;>
        first | linear_combination e1 | linear_combination e2
  · replace hp := not_le.1 hp
    have hq : 0 < 1 - p := by linarith
    refine ⟨true, r / (p - 1), ?_, ?_⟩
    · rw [abs_div, abs_of_neg (by linarith : p - 1 < 0), neg_sub, div_le_one hq,
        ← abs_of_pos hq, abs_le_iff_mul_self_le]
      nlinarith
    · have hq' : p - 1 ≠ 0 := by linarith
      have ht : r / (p - 1) * (p - 1) = r := div_mul_cancel₀ r hq'
      have e1 : -(1 - (r / (p - 1)) ^ 2) = (1 + (r / (p - 1)) ^ 2) * p := by
        have : (p - 1) * (-(1 - (r / (p - 1)) ^ 2) - (1 + (r / (p - 1)) ^ 2) * p) = 0 := by
          linear_combination (-1 : ℝ) * h - (r / (p - 1) * (p - 1) + r) * ht
        have := (mul_eq_zero.1 this).resolve_left hq'
        linear_combination this
      have e2 : -(2 * (r / (p - 1))) = (1 + (r / (p - 1)) ^ 2) * r := by
        have : (p - 1) ^ 2 * (-(2 * (r / (p - 1))) - (1 + (r / (p - 1)) ^ 2) * r) = 0 := by
          linear_combination (-r) * h + (-2 * (p - 1) - r / (p - 1) * (p - 1) * r - r * r) * ht
        have := (mul_eq_zero.1 this).resolve_left (pow_ne_zero 2 hq')
        linear_combination this
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Mr, Mc] <;>
        first | linear_combination e1 | linear_combination e2 | linear_combination -e2

/-- Real case: `Re T` is a positive multiple of a chart frame times `Mr σ t`. -/
theorem real_frame (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) (hdet : T.det = 1)
    (hY : T.map Complex.im = 0) :
    ∃ ch, ch < 6 ∧ ∃ u v t : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧ |t| ≤ 1 ∧ ∃ sg : Bool, ∃ c : ℝ,
      0 < c ∧ T.map Complex.re = c • (Fr ch u v * Mr (if sg then -1 else 1) t) := by
  obtain ⟨hXX, -⟩ := orth_parts T hT
  rw [hY, Matrix.transpose_zero, Matrix.zero_mul, add_zero] at hXX
  have hd : (T.map Complex.re *ᵥ e3) ⬝ᵥ (T.map Complex.re *ᵥ e3) = 1 := by
    rw [dot_mulVec_self, hXX, Matrix.one_mulVec]
    simp [e3, dotProduct, Fin.sum_univ_three]
  obtain ⟨ch, hch, u, v, hu, hv, hF⟩ := cover _ hd
  obtain ⟨p, r, hpr, hM⟩ := frame_decomp (ch2 := 0) (u' := 0) (v' := 0) T hT hdet e3
    (by rw [hY, Matrix.zero_mulVec]) hch (by norm_num) hF
    (by rw [Fr_zero, mu_zero, Matrix.one_mulVec, one_smul])
  obtain ⟨hRe, hIm⟩ := map_re_decomp hM
  rw [Fr_zero, Matrix.mul_one, mu_zero, mul_one] at hRe hIm
  rw [hY, Matrix.mul_zero] at hIm
  have hμ := mu_pos u v
  have hpi : p.im = 0 := by
    have e : mu u v * p.im = 0 := by
      have e := congrFun (congrFun hIm 0) 0
      simpa [Mc] using e.symm
    exact (mul_eq_zero.1 e).resolve_left hμ.ne'
  have hri : r.im = 0 := by
    have e : mu u v * r.im = 0 := by
      have e := congrFun (congrFun hIm 1) 0
      simpa [Mc] using e.symm
    exact (mul_eq_zero.1 e).resolve_left hμ.ne'
  have hc : p.re ^ 2 + r.re ^ 2 = 1 := by
    have e := congrArg Complex.re hpr
    simp [sq, hpi, hri] at e
    linarith
  obtain ⟨sg, t, ht, hMr⟩ := Mc_rot hc
  have hrec : Fr ch u v * ((Fr ch u v)ᵀ * T.map Complex.re) =
      mu u v ^ 2 • T.map Complex.re := by
    rw [← Matrix.mul_assoc, Fr_tt' ch hch u v, Matrix.smul_mul, Matrix.one_mul]
  rw [hRe, Matrix.mul_smul] at hrec
  have h1t : 0 < 1 + t ^ 2 := by positivity
  have hMc : Mc p.re r.re 1 = (1 + t ^ 2)⁻¹ • Mr (if sg then -1 else 1) t := by
    rw [hMr, smul_smul, inv_mul_cancel₀ h1t.ne', one_smul]
  refine ⟨ch, hch, u, v, t, hu, hv, ht, sg, (mu u v)⁻¹ * (1 + t ^ 2)⁻¹, by positivity, ?_⟩
  rw [hMc, Matrix.mul_smul, smul_smul] at hrec
  calc T.map Complex.re = (mu u v ^ 2)⁻¹ • (mu u v ^ 2 • T.map Complex.re) := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero 2 hμ.ne'), one_smul]
    _ = _ := by
        rw [← hrec, smul_smul]
        congr 1
        field_simp

/-- Complex case: for every phase `(x, y, D)` with `x² + y² = D²` some real combination of
`Re T`, `Im T` is a positive multiple of `Fr ch1 u v * Mc x y (D z) * (Fr ch2 u' v')ᵀ`,
`|z| ≤ 1`, with chart frames independent of the phase. -/
theorem complex_frame (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) (hdet : T.det = 1)
    (hY : T.map Complex.im ≠ 0) :
    ∃ ch1, ch1 < 6 ∧ ∃ ch2, ch2 < 6 ∧ ∃ u v u' v' : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧
      |u'| ≤ 1 / 2 ∧ |v'| ≤ 1 / 2 ∧
      ∀ x y D : ℝ, 0 < D → x ^ 2 + y ^ 2 = D ^ 2 → ∃ α β c z : ℝ, 0 < c ∧ |z| ≤ 1 ∧
        α • T.map Complex.re + β • T.map Complex.im =
          c • (Fr ch1 u v * Mc x y (D * z) * (Fr ch2 u' v')ᵀ) := by
  obtain ⟨b, hYb, hbb, hXb⟩ := exists_ker T hT
  obtain ⟨ch1, h1, u, v, hu, hv, hF1⟩ := cover _ hXb
  obtain ⟨ch2, h2, u', v', hu', hv', hF2⟩ := cover _ hbb
  obtain ⟨p, r, hpr, hM⟩ := frame_decomp T hT hdet b hYb h1 h2 hF1 hF2
  obtain ⟨hRe, hIm⟩ := map_re_decomp hM
  refine ⟨ch1, h1, ch2, h2, u, v, u', v', hu, hv, hu', hv', ?_⟩
  intro x y D hD hxy
  have hμ := mu_pos u v
  have hμ' := mu_pos u' v'
  have hre : p.re ^ 2 - p.im ^ 2 + (r.re ^ 2 - r.im ^ 2) = 1 := by
    have e := congrArg Complex.re hpr
    simp [sq] at e
    linarith
  have him : p.re * p.im + r.re * r.im = 0 := by
    have e := congrArg Complex.im hpr
    simp [sq] at e
    linarith
  have hnb : 0 < p.im ^ 2 + r.im ^ 2 := by
    by_contra hcon
    replace hcon := not_lt.1 hcon
    have hp2 : p.im = 0 := by nlinarith [sq_nonneg p.im, sq_nonneg r.im]
    have hr2 : r.im = 0 := by nlinarith [sq_nonneg p.im, sq_nonneg r.im]
    apply hY
    have h0 : Mc p.im r.im 0 = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Mc, hp2, hr2]
    rw [h0, smul_zero] at hIm
    have hrec := sandwich (Fr_tt' ch1 h1 u v) (Fr_tt' ch2 h2 u' v') (T.map Complex.im)
    rw [hIm, Matrix.mul_zero, Matrix.zero_mul] at hrec
    have hc : mu u v ^ 2 * mu u' v' ^ 2 ≠ 0 := by positivity
    exact ((smul_eq_zero.1 hrec.symm).resolve_left hc)
  have hna1 : 1 ≤ p.re ^ 2 + r.re ^ 2 := by linarith
  have hna : 0 < p.re ^ 2 + r.re ^ 2 := by linarith
  -- the combination
  have hl : 0 < (p.re ^ 2 + r.re ^ 2) * (p.im ^ 2 + r.im ^ 2) := mul_pos hna hnb
  have hx : (x * p.re + y * r.re) * (p.im ^ 2 + r.im ^ 2) * p.re +
      (x * p.im + y * r.im) * (p.re ^ 2 + r.re ^ 2) * p.im =
        (p.re ^ 2 + r.re ^ 2) * (p.im ^ 2 + r.im ^ 2) * x := by
    linear_combination (x * (p.re * p.im - r.re * r.im) + y * (p.re * r.im + p.im * r.re)) * him
  have hy : (x * p.re + y * r.re) * (p.im ^ 2 + r.im ^ 2) * r.re +
      (x * p.im + y * r.im) * (p.re ^ 2 + r.re ^ 2) * r.im =
        (p.re ^ 2 + r.re ^ 2) * (p.im ^ 2 + r.im ^ 2) * y := by
    linear_combination (y * (r.re * r.im - p.re * p.im) + x * (r.re * p.im + r.im * p.re)) * him
  -- `|x p₁ + y r₁| ≤ D |a|²`
  have hs : |x * p.re + y * r.re| ≤ D * (p.re ^ 2 + r.re ^ 2) := by
    have hDn : 0 ≤ D * (p.re ^ 2 + r.re ^ 2) := by positivity
    rw [← abs_of_nonneg hDn, abs_le_iff_mul_self_le]
    nlinarith [sq_nonneg (x * r.re - y * p.re), mul_nonneg (mul_nonneg (sq_nonneg D) hna.le)
      (sub_nonneg.2 hna1)]
  set α := (x * p.re + y * r.re) * (p.im ^ 2 + r.im ^ 2) with hα
  set β := (x * p.im + y * r.im) * (p.re ^ 2 + r.re ^ 2) with hβ
  set l := (p.re ^ 2 + r.re ^ 2) * (p.im ^ 2 + r.im ^ 2) with hl_def
  have hlD : 0 < l * D := mul_pos hl hD
  have hz : l * (D * (α / (l * D))) = α := by field_simp
  refine ⟨α, β, (mu u v ^ 2 * mu u' v' ^ 2)⁻¹ * (mu u v * mu u' v' * l), α / (l * D),
    by positivity, ?_, ?_⟩
  · rw [abs_div, abs_of_pos hlD, div_le_one hlD, hα, abs_mul, abs_of_pos hnb, hl_def]
    calc |x * p.re + y * r.re| * (p.im ^ 2 + r.im ^ 2)
        ≤ D * (p.re ^ 2 + r.re ^ 2) * (p.im ^ 2 + r.im ^ 2) :=
          mul_le_mul_of_nonneg_right hs hnb.le
      _ = _ := by ring
  · have hA : (Fr ch1 u v)ᵀ * (α • T.map Complex.re + β • T.map Complex.im) * Fr ch2 u' v' =
        (mu u v * mu u' v' * l) • Mc x y (D * (α / (l * D))) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.smul_mul, hRe, hIm]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Mc] <;>
        first
        | linear_combination (mu u v * mu u' v') * hx
        | linear_combination (mu u v * mu u' v') * hy
        | linear_combination (-(mu u v * mu u' v')) * hy
        | linear_combination (-(mu u v * mu u' v')) * hz
    have hrec := sandwich (Fr_tt' ch1 h1 u v) (Fr_tt' ch2 h2 u' v')
      (α • T.map Complex.re + β • T.map Complex.im)
    rw [hA, Matrix.mul_smul, Matrix.smul_mul] at hrec
    have hc : mu u v ^ 2 * mu u' v' ^ 2 ≠ 0 := by positivity
    calc α • T.map Complex.re + β • T.map Complex.im
        = (mu u v ^ 2 * mu u' v' ^ 2)⁻¹ •
            ((mu u v ^ 2 * mu u' v' ^ 2) • (α • T.map Complex.re + β • T.map Complex.im)) := by
          rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
      _ = _ := by rw [← hrec, smul_smul]

end Icosahedron.K

end

section



namespace Icosahedron.K

open Icosahedron Matrix Complex

theorem cconcl_splitU (ch1 ch2 : ℕ) (c : CCell)
    (h : ∀ e f : ℕ, e < 2 → f < 2 →
      CConcl ch1 ch2 ⟨c.ju + c.ju + e, c.jv + c.jv + f, c.m1 + 1, c.ku, c.kv, c.m2⟩) :
    CConcl ch1 ch2 c := by
  intro u v u' v' hu hv hu' hv'
  rcases inSq_split hu with hx | hx <;> rcases inSq_split hv with hy | hy
  · exact h 0 0 (by omega) (by omega) u v u' v' hx hy hu' hv'
  · exact h 0 1 (by omega) (by omega) u v u' v' hx hy hu' hv'
  · exact h 1 0 (by omega) (by omega) u v u' v' hx hy hu' hv'
  · exact h 1 1 (by omega) (by omega) u v u' v' hx hy hu' hv'

theorem cconcl_splitK (ch1 ch2 : ℕ) (c : CCell)
    (h : ∀ e f : ℕ, e < 2 → f < 2 →
      CConcl ch1 ch2 ⟨c.ju, c.jv, c.m1, c.ku + c.ku + e, c.kv + c.kv + f, c.m2 + 1⟩) :
    CConcl ch1 ch2 c := by
  intro u v u' v' hu hv hu' hv'
  rcases inSq_split hu' with hx | hx <;> rcases inSq_split hv' with hy | hy
  · exact h 0 0 (by omega) (by omega) u v u' v' hu hv hx hy
  · exact h 0 1 (by omega) (by omega) u v u' v' hu hv hx hy
  · exact h 1 0 (by omega) (by omega) u v u' v' hu hv hx hy
  · exact h 1 1 (by omega) (by omega) u v u' v' hu hv hx hy

/-- The conclusion at the root cell from certificates for the 256 cells of depth four. -/
theorem cconcl_root (ch1 ch2 : ℕ) (h1 : ch1 < 6) (h2 : ch2 < 6)
    (h : ∀ ju jv ku kv : ℕ, ju < 4 → jv < 4 → ku < 4 → kv < 4 →
      ∃ s s', csearchD ch1 ch2 36 ⟨ju, jv, 2, ku, kv, 2⟩ s = some s') :
    CConcl ch1 ch2 ⟨0, 0, 0, 0, 0, 0⟩ := by
  apply cconcl_splitU; intro a b ha hb
  apply cconcl_splitK; intro c d hc hd
  apply cconcl_splitU; intro e f he hf
  apply cconcl_splitK; intro g k hg hk
  obtain ⟨s, s', hs⟩ := h (0 + 0 + a + (0 + 0 + a) + e) (0 + 0 + b + (0 + 0 + b) + f)
    (0 + 0 + c + (0 + 0 + c) + g) (0 + 0 + d + (0 + 0 + d) + k)
    (by omega) (by omega) (by omega) (by omega)
  exact csearchD_sound ch1 ch2 h1 h2 36 _ s s' hs

end Icosahedron.K

namespace Icosahedron

open Matrix Complex

theorem separation' (hR : ∀ ch : ℕ, ch < 6 → ∀ sg : Bool, K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true)
    (hC : ∀ ch1 ch2 : ℕ, ch1 < 6 → ch2 < 6 → K.CConcl ch1 ch2 ⟨0, 0, 0, 0, 0, 0⟩)
    (T : Matrix (Fin 3) (Fin 3) ℂ) (hT : Tᵀ * T = 1) (hdet : T.det = 1) :
    ∃ α β : ℝ, Separated (α • T.map re + β • T.map im) := by
  by_cases hY : T.map im = 0
  · obtain ⟨ch, hch, u, v, t, hu, hv, ht, sg, c, hc, hX⟩ := K.real_frame T hT hdet hY
    refine ⟨1, 0, ?_⟩
    rw [one_smul, zero_smul, add_zero, hX]
    exact K.sep_smul (K.rsearch_sound ch hch sg 40 ⟨0, 0, 0, 0, 0⟩ (hR ch hch sg) u v t
      (K.inSq_zero hu) (K.inSq_zero hv) (K.inT_zero ht)) hc
  · obtain ⟨ch1, h1, ch2, h2, u, v, u', v', hu, hv, hu', hv', hall⟩ :=
      K.complex_frame T hT hdet hY
    obtain ⟨n, hn⟩ := hC ch1 ch2 h1 h2 u v u' v'
      (K.inSq_zero hu) (K.inSq_zero hv) (K.inSq_zero hu') (K.inSq_zero hv')
    obtain ⟨α, β, c, z, hc, hz, hA⟩ :=
      hall (K.phX n) (K.phY n) (K.phD n) (K.phD_pos' n) (K.phase_norm n)
    exact ⟨α, β, by rw [hA]; exact K.sep_smul (hn z hz) hc⟩

theorem no_rational_point_on_every_face'
    (hR : ∀ ch : ℕ, ch < 6 → ∀ sg : Bool, K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true)
    (hC : ∀ ch1 ch2 : ℕ, ch1 < 6 → ch2 < 6 → K.CConcl ch1 ch2 ⟨0, 0, 0, 0, 0, 0⟩)
    (t : Fin 3 → ℝ) (s : ℝ) (hs : 0 < s)
    (R : Matrix (Fin 3) (Fin 3) ℝ) (hR' : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ) :
    ¬ ∀ j : Fin 20, HasRatPoint t s R j := by
  intro h
  obtain ⟨T, hT, hdet, hns⟩ := reduction t s hs R hR' h
  obtain ⟨α, β, hsep⟩ := separation' hR hC T hT hdet
  exact hns α β hsep

/-! ## Bridge to the statement over `EuclideanSpace ℝ (Fin 3)` -/

open OMA.S_mo_452847

/-- Squared difference of two codes `a + b φ`, as a code (using `φ² = φ + 1`). -/
private def sqd (x y : ℤ × ℤ) : ℤ × ℤ :=
  ((x.1 - y.1) * (x.1 - y.1) + (x.2 - y.2) * (x.2 - y.2),
    2 * (x.1 - y.1) * (x.2 - y.2) + (x.2 - y.2) * (x.2 - y.2))

theorem ev_sub_sq (x y : ℤ × ℤ) : (ev x - ev y) ^ 2 = ev (sqd x y) := by
  simp only [ev, sqd]
  push_cast
  linear_combination ((x.2 : ℝ) - y.2) ^ 2 * φ_sq

theorem face_sqd : ∀ j : Fin 20, ∀ k k' : Fin 3, k ≠ k' →
    (∑ c : Fin 3, (sqd (vtxCode (faceIdx j k) c) (vtxCode (faceIdx j k') c)).1) = 4 ∧
    (∑ c : Fin 3, (sqd (vtxCode (faceIdx j k) c) (vtxCode (faceIdx j k') c)).2) = 0 := by
  decide

theorem face_dist (j : Fin 20) (k k' : Fin 3) (hk : k ≠ k') :
    dist (WithLp.toLp 2 (vertex (faceIdx j k)) : Point) (WithLp.toLp 2 (vertex (faceIdx j k'))) = 2 := by
  rw [EuclideanSpace.dist_eq]
  have key : ∑ c : Fin 3, dist (vertex (faceIdx j k) c) (vertex (faceIdx j k') c) ^ 2 = 4 := by
    simp only [Real.dist_eq, sq_abs, vertex, ev_sub_sq]
    obtain ⟨h1, h2⟩ := face_sqd j k k' hk
    have : ∑ c : Fin 3, ev (sqd (vtxCode (faceIdx j k) c) (vtxCode (faceIdx j k') c)) =
        ((∑ c : Fin 3, (sqd (vtxCode (faceIdx j k) c) (vtxCode (faceIdx j k') c)).1 : ℤ) : ℝ) +
        ((∑ c : Fin 3, (sqd (vtxCode (faceIdx j k) c) (vtxCode (faceIdx j k') c)).2 : ℤ) : ℝ) * φ := by
      simp only [ev]; push_cast; rw [Finset.sum_add_distrib, Finset.sum_mul]
    rw [this, h1, h2]; norm_num
  have key' : ∑ c : Fin 3, dist ((WithLp.toLp 2 (vertex (faceIdx j k)) : Point) c)
      ((WithLp.toLp 2 (vertex (faceIdx j k')) : Point) c) ^ 2 = 4 := key
  rw [key']
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

theorem vertex_mem (i : Fin 12) : (WithLp.toLp 2 (vertex i) : Point) ∈ vertices := by
  have hφ : φ = (1 + Real.sqrt 5) / 2 := rfl
  simp only [vertices, Set.mem_setOf_eq]
  fin_cases i
  · exact ⟨1, φ, by norm_num, by left; exact hφ, by left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨1, φ, by norm_num, by left; exact hφ, by right; left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨1, φ, by norm_num, by left; exact hφ, by right; right; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨1, -φ, by norm_num, by right; rw [hφ], by left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨1, -φ, by norm_num, by right; rw [hφ], by right; left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, φ, by norm_num, by left; exact hφ, by right; right; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, φ, by norm_num, by left; exact hφ, by left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, φ, by norm_num, by left; exact hφ, by right; left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨1, -φ, by norm_num, by right; rw [hφ], by right; right; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, -φ, by norm_num, by right; rw [hφ], by left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, -φ, by norm_num, by right; rw [hφ], by right; left; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩
  · exact ⟨-1, -φ, by norm_num, by right; rw [hφ], by right; right; congr 1; funext c; fin_cases c <;> simp [vertex, vtxCode, ev]⟩

/-- The matrix of a linear isometry of `EuclideanSpace ℝ (Fin 3)`. -/
private noncomputable def isoMat (rot : Point ≃ₗᵢ[ℝ] Point) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun k i => rot (EuclideanSpace.single i 1) k

theorem isoMat_mulVec (rot : Point ≃ₗᵢ[ℝ] Point) (x : Fin 3 → ℝ) :
    isoMat rot *ᵥ x = (rot (WithLp.toLp 2 x) : Fin 3 → ℝ) := by
  have hx : (WithLp.toLp 2 x : Point) = ∑ i : Fin 3, x i • EuclideanSpace.single i 1 := by
    ext c; simp [Pi.single_apply]
  funext k
  rw [hx, map_sum]
  simp [isoMat, mulVec, dotProduct, mul_comm]

theorem isoMat_orth (rot : Point ≃ₗᵢ[ℝ] Point) : isoMat rot ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  ext i j
  have h := rot.inner_map_map (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j 1)
  rw [EuclideanSpace.inner_single_left] at h
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, map_one, one_mul,
    PiLp.single_apply] at h
  simp only [Matrix.mul_apply, Matrix.transpose_apply, isoMat, Matrix.one_apply]
  rw [← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem final
    (hR : ∀ ch : ℕ, ch < 6 → ∀ sg : Bool, K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true)
    (hC : ∀ ch1 ch2 : ℕ, ch1 < 6 → ch2 < 6 → K.CConcl ch1 ch2 ⟨0, 0, 0, 0, 0, 0⟩) :
    ∀ (scale : ℝ), 0 < scale →
      ∀ (rotation : Point ≃ₗᵢ[ℝ] Point) (translation : Point),
        ∃ a b c : Point, a ∈ vertices ∧ b ∈ vertices ∧ c ∈ vertices ∧
          dist a b = 2 ∧ dist b c = 2 ∧ dist c a = 2 ∧
          ¬ ∃ p ∈ convexHull ℝ
            ({translation + scale • rotation a,
              translation + scale • rotation b,
              translation + scale • rotation c} : Set Point),
            ∀ i : Fin 3, ∃ q : ℚ, (q : ℝ) = p i := by
  intro s hs rot tr
  have hno := no_rational_point_on_every_face' hR hC (tr : Fin 3 → ℝ) s hs (isoMat rot)
    (isoMat_orth rot)
  push_neg at hno
  obtain ⟨j, hj⟩ := hno
  let V : Fin 3 → Point := fun k => WithLp.toLp 2 (vertex (faceIdx j k))
  refine ⟨V 0, V 1, V 2, vertex_mem _, vertex_mem _, vertex_mem _,
    face_dist j 0 1 (by decide), face_dist j 1 2 (by decide), face_dist j 2 0 (by decide), ?_⟩
  rintro ⟨p, hp, hq⟩
  apply hj
  let g : Point →ᵃ[ℝ] Point :=
    (AffineMap.const ℝ Point tr) + (s • (rot.toLinearEquiv.toLinearMap.toAffineMap))
  have hg : ∀ x, g x = tr + s • rot x := by intro x; simp [g]
  have himg : ({tr + s • rot (V 0), tr + s • rot (V 1), tr + s • rot (V 2)} : Set Point) =
      g '' {V 0, V 1, V 2} := by
    simp [Set.image_insert_eq, Set.image_singleton, hg]
  rw [himg, ← AffineMap.image_convexHull] at hp
  obtain ⟨x, hx, rfl⟩ := hp
  refine ⟨(x : Fin 3 → ℝ), ?_, ?_⟩
  · -- the face contains the coordinates of `x`
    let e : Point →ₗ[ℝ] (Fin 3 → ℝ) := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).toLinearMap
    have hex : e x ∈ e '' convexHull ℝ {V 0, V 1, V 2} := ⟨x, hx, rfl⟩
    rw [LinearMap.image_convexHull] at hex
    refine convexHull_mono ?_ hex
    rintro _ ⟨y, hy, rfl⟩
    rcases hy with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  · refine ⟨fun c => (hq c).choose, fun c => ?_⟩
    rw [(hq c).choose_spec, hg, isoMat_mulVec]
    simp

end Icosahedron

end

def H1 : Prop :=
  (∀ ch1 ch2 : ℕ, (ch1, ch2) ∈ ([(0, 2), (0, 4), (1, 0), (2, 0), (2, 3), (2, 5), (3, 3), (4, 2), (5, 1)] : List (ℕ × ℕ)) →
    ∀ ju jv ku kv : ℕ, ju < 4 → jv < 4 → ku < 4 → kv < 4 →
      ∃ s s', Icosahedron.K.csearchD ch1 ch2 36 ⟨ju, jv, 2, ku, kv, 2⟩ s = some s') ∧
  ∀ ch : ℕ, ∀ sg : Bool, (ch, sg) ∈ ([(0, false), (0, true), (1, false)] : List (ℕ × Bool)) →
    Icosahedron.K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true

def H2 : Prop :=
  (∀ ch1 ch2 : ℕ, (ch1, ch2) ∈ ([(0, 0), (0, 3), (1, 2), (1, 4), (3, 0), (3, 2), (3, 5), (4, 4), (5, 2)] : List (ℕ × ℕ)) →
    ∀ ju jv ku kv : ℕ, ju < 4 → jv < 4 → ku < 4 → kv < 4 →
      ∃ s s', Icosahedron.K.csearchD ch1 ch2 36 ⟨ju, jv, 2, ku, kv, 2⟩ s = some s') ∧
  ∀ ch : ℕ, ∀ sg : Bool, (ch, sg) ∈ ([(1, true), (2, false), (2, true)] : List (ℕ × Bool)) →
    Icosahedron.K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true

def H3 : Prop :=
  (∀ ch1 ch2 : ℕ, (ch1, ch2) ∈ ([(1, 1), (1, 3), (1, 5), (3, 1), (3, 4), (4, 0), (5, 3), (5, 4), (5, 5)] : List (ℕ × ℕ)) →
    ∀ ju jv ku kv : ℕ, ju < 4 → jv < 4 → ku < 4 → kv < 4 →
      ∃ s s', Icosahedron.K.csearchD ch1 ch2 36 ⟨ju, jv, 2, ku, kv, 2⟩ s = some s') ∧
  ∀ ch : ℕ, ∀ sg : Bool, (ch, sg) ∈ ([(3, false), (3, true), (4, false)] : List (ℕ × Bool)) →
    Icosahedron.K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true

def H4 : Prop :=
  (∀ ch1 ch2 : ℕ, (ch1, ch2) ∈ ([(0, 1), (0, 5), (2, 1), (2, 2), (2, 4), (4, 1), (4, 3), (4, 5), (5, 0)] : List (ℕ × ℕ)) →
    ∀ ju jv ku kv : ℕ, ju < 4 → jv < 4 → ku < 4 → kv < 4 →
      ∃ s s', Icosahedron.K.csearchD ch1 ch2 36 ⟨ju, jv, 2, ku, kv, 2⟩ s = some s') ∧
  ∀ ch : ℕ, ∀ sg : Bool, (ch, sg) ∈ ([(4, true), (5, false), (5, true)] : List (ℕ × Bool)) →
    Icosahedron.K.rsearch ch sg 40 ⟨0, 0, 0, 0, 0⟩ = true

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_452847.main := by
  intro h1 h2 h3 h4
  refine Icosahedron.final ?_ ?_
  · intro ch hch sg
    interval_cases ch <;> cases sg <;>
      first
      | exact h1.2 _ _ (by decide)
      | exact h2.2 _ _ (by decide)
      | exact h3.2 _ _ (by decide)
      | exact h4.2 _ _ (by decide)
  · intro ch1 ch2 hc1 hc2
    apply Icosahedron.K.cconcl_root ch1 ch2 hc1 hc2
    interval_cases ch1 <;> interval_cases ch2 <;>
      first
      | exact h1.1 _ _ (by decide)
      | exact h2.1 _ _ (by decide)
      | exact h3.1 _ _ (by decide)
      | exact h4.1 _ _ (by decide)

end OMA.R_mo_452847_R1
