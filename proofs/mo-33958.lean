import OMAStatements.S_mo_33958
import Mathlib

/-!
Disproof of the conjectured formula for `I_2` (MathOverflow 33958)

Idea of the proof, step by step.

1. Work in `U(2)` and take three representations: the standard one `ρ0(g) = g` (dimension 2),
   `ρ1 = Sym^3` (dimension 4), written in the orthonormal basis `√(binom 3 k) e₁^(3-k) e₂^k`,
   i.e. `ρ1(g) = D⁻¹ P(g) D` with `P(g)` the matrix of `g` acting on cubic monomials and
   `D = diag(1, √3, √3, 1)`, and `ρ2(g) = det(g) • g` (dimension 2).
   `P` is multiplicative and satisfies `P(M) G P(N)ᵀ = P(M Nᵀ) G` with `G = diag(1,3,3,1) = D²`;
   from this `ρ1(g)` is unitary and `ρ1` is a continuous homomorphism.
2. Irreducibility: if `ρ(diag(i,1))` is diagonal with distinct eigenvalues, an invariant subspace
   containing `w` contains every `e_k` with `w_k ≠ 0` (apply products of `ρ(diag(i,1)) - λ_j`);
   since the rotation `[[3/5,-4/5],[4/5,3/5]]` acts by a matrix with no zero entry, a nonzero
   invariant subspace then contains all `e_k`. This applies to all three representations.
3. Pairwise inequivalence: `ρ1` has another dimension than `ρ0`, `ρ2`; and the scalar `i·1` acts by
   `i` in `ρ0` and by `-i` in `ρ2`, so no intertwining isomorphism exists. All dimensions are `≥ 2`.
4. The normalized Haar measure on the compact group `U(2)` is a left-invariant probability
   measure, so `main` would give `I_2 = 0` for `r = ρ0`, `r' = ρ1`, `r'' = ρ2` (because
   `δ_{r'r''} = 0`), for all indices.
5. But for a unitary `g = [[a,b],[c,d]]` one has `conj a = conj(det g) d`, `conj b = -conj(det g) c`,
   and a fixed combination of eight of these integrands (with `i₁ = 1`, `k₁ = i₂ = k₂ = 0`),
   found from the invariant vector of `std ⊗ std* ⊗ Sym^3 ⊗ (det ⊗ std)*`, equals
   `conj(det g)^3 det(g)^3 = 1` at every point. Integrating gives `1 = 0`.
-/

namespace K4P
open MeasureTheory Matrix OMA.S_mo_33958

/-- Unnormalised matrix of `Sym^3` in the monomial basis. -/
def P (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a := M 0 0; let b := M 0 1; let c := M 1 0; let d := M 1 1
  !![a^3, a*a*b, a*b*b, b^3;
     3*a*a*c, a*a*d+2*a*b*c, 2*a*b*d+b*b*c, 3*b*b*d;
     3*a*c*c, 2*a*c*d+b*c*c, a*d*d+2*b*c*d, 3*b*d*d;
     c^3, c*c*d, c*d*d, d^3]

lemma P_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : P (M * N) = P M * P N := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

lemma P_one : P 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P]

/-- Gram matrix (inverse squares of the normalising factors). -/
noncomputable def Gm : Matrix (Fin 4) (Fin 4) ℂ := diagonal ![1, 3, 3, 1]

lemma P_gram (M N : Matrix (Fin 2) (Fin 2) ℂ) : P M * Gm * (P N)ᵀ = P (M * Nᵀ) * Gm := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [P, Gm, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.mul_diagonal, Matrix.vecMul_diagonal] <;> ring

lemma P_conjTranspose (M : Matrix (Fin 2) (Fin 2) ℂ) : (P M)ᴴ = (P (M.map star))ᵀ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [P]


/-- normalising factors `√(binom 3 k)`. -/
noncomputable def sv : Fin 4 → ℂ := ![1, (Real.sqrt 3 : ℂ), (Real.sqrt 3 : ℂ), 1]

lemma sv_ne (k : Fin 4) : sv k ≠ 0 := by
  have h : (Real.sqrt 3 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0:ℝ) < 3)).ne'
  fin_cases k <;> simp [sv, h]

lemma sv_sq (k : Fin 4) : sv k * sv k = Gm k k := by
  have h : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  fin_cases k <;> simp [sv, Gm, h]

lemma star_sv (k : Fin 4) : star (sv k) = sv k := by
  fin_cases k <;> simp [sv, Complex.conj_ofReal]

noncomputable def Ds : Matrix (Fin 4) (Fin 4) ℂ := diagonal sv
noncomputable def Di : Matrix (Fin 4) (Fin 4) ℂ := diagonal (fun k => (sv k)⁻¹)

lemma Ds_Di : Ds * Di = 1 := by
  rw [Ds, Di, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
  exact mul_inv_cancel₀ (sv_ne k)

lemma Ds_Ds : Ds * Ds = Gm := by
  rw [Ds, diagonal_mul_diagonal, Gm]; congr 1; funext k
  have := sv_sq k; fin_cases k <;> simp_all [Gm]

lemma Di_G_Di : Di * Gm * Di = 1 := by
  rw [Di, Gm, diagonal_mul_diagonal, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
  have h1 := sv_sq k; have h2 := sv_ne k
  have : (![1, 3, 3, 1] : Fin 4 → ℂ) k = sv k * sv k := by
    rw [h1]; fin_cases k <;> simp [Gm]
  rw [this]; field_simp

lemma Ds_star : Dsᴴ = Ds := by
  rw [Ds, diagonal_conjTranspose]; congr 1; funext k; exact star_sv k

lemma Di_star : Diᴴ = Di := by
  rw [Di, diagonal_conjTranspose]; congr 1; funext k; simp [star_inv₀, star_sv]

/-- Unitary matrix of `Sym^3` in the orthonormal basis. -/
noncomputable def S (M : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 4) (Fin 4) ℂ := Di * P M * Ds

lemma S_apply (M : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 4) :
    S M i j = (sv i)⁻¹ * P M i j * sv j := by
  simp [S, Di, Ds, Matrix.mul_diagonal, Matrix.diagonal_mul]

lemma S_mul (M N : Matrix (Fin 2) (Fin 2) ℂ) : S (M * N) = S M * S N := by
  simp only [S, P_mul]
  calc Di * (P M * P N) * Ds = Di * P M * (Ds * Di) * P N * Ds := by
        rw [Ds_Di]; simp [Matrix.mul_assoc]
    _ = Di * P M * Ds * (Di * P N * Ds) := by simp [Matrix.mul_assoc]

lemma S_one : S 1 = 1 := by
  simp only [S, P_one, Matrix.mul_one]
  have := Ds_Di
  rw [show Di * Ds = 1 from by
    rw [Ds, Di, diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext k
    exact inv_mul_cancel₀ (sv_ne k)]

lemma S_mem {M : Matrix (Fin 2) (Fin 2) ℂ} (hM : M ∈ unitaryGroup (Fin 2) ℂ) :
    S M ∈ unitaryGroup (Fin 4) ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hMM : M * star M = 1 := mem_unitaryGroup_iff.mp hM
  have key : P M * Gm * (P M)ᴴ = Gm := by
    rw [P_conjTranspose, P_gram]
    have : M * (M.map star)ᵀ = 1 := by
      rw [← hMM, star_eq_conjTranspose]; rfl
    rw [this, P_one, Matrix.one_mul]
  simp only [S, conjTranspose_mul, Ds_star, Di_star]
  calc Di * P M * Ds * (Ds * ((P M)ᴴ * Di)) = Di * (P M * (Ds * Ds) * (P M)ᴴ) * Di := by
        simp [Matrix.mul_assoc]
    _ = 1 := by rw [Ds_Ds, key, Di_G_Di]


/-- The standard representation. -/
def ρ0 : UGroup 2 →* UGroup 2 := MonoidHom.id _

/-- `Sym^3` of the standard representation. -/
noncomputable def ρ1 : UGroup 2 →* UGroup 4 where
  toFun g := ⟨S (g : Matrix (Fin 2) (Fin 2) ℂ), S_mem g.2⟩
  map_one' := Subtype.ext (by simp [S_one])
  map_mul' g h := Subtype.ext (by simp [S_mul])

lemma det_mem (g : UGroup 2) : (g : Matrix (Fin 2) (Fin 2) ℂ).det ∈ unitary ℂ :=
  det_of_mem_unitary g.2

lemma smul_mem (g : UGroup 2) :
    (g : Matrix (Fin 2) (Fin 2) ℂ).det • (g : Matrix (Fin 2) (Fin 2) ℂ) ∈ unitaryGroup (Fin 2) ℂ := by
  rw [mem_unitaryGroup_iff, star_smul, smul_mul_smul_comm, mem_unitaryGroup_iff.mp g.2,
    Unitary.mul_star_self_of_mem (det_mem g), one_smul]

/-- `det ⊗` the standard representation. -/
noncomputable def ρ2 : UGroup 2 →* UGroup 2 where
  toFun g := ⟨(g : Matrix (Fin 2) (Fin 2) ℂ).det • (g : Matrix (Fin 2) (Fin 2) ℂ), smul_mem g⟩
  map_one' := Subtype.ext (by simp)
  map_mul' g h := Subtype.ext (by
    simp only [Submonoid.coe_mul, det_mul]
    rw [smul_mul_smul_comm])

lemma contP : Continuous P := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  have h : ∀ i j : Fin 2, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j :=
    fun i j => (continuous_apply j).comp (continuous_apply i)
  fin_cases i <;> fin_cases j <;> simp [P] <;> fun_prop

lemma cont0 : Continuous (fun g : UGroup 2 => mat (ρ0 g)) := continuous_subtype_val

lemma cont1 : Continuous (fun g : UGroup 2 => mat (ρ1 g)) := by
  show Continuous (fun g : UGroup 2 => Di * P (g : Matrix (Fin 2) (Fin 2) ℂ) * Ds)
  exact (continuous_const.matrix_mul (contP.comp continuous_subtype_val)).matrix_mul
    continuous_const

lemma cont2 : Continuous (fun g : UGroup 2 => mat (ρ2 g)) := by
  show Continuous (fun g : UGroup 2 =>
    (g : Matrix (Fin 2) (Fin 2) ℂ).det • (g : Matrix (Fin 2) (Fin 2) ℂ))
  exact (continuous_subtype_val.matrix_det).smul continuous_subtype_val

/-- Entry relations for a `2 × 2` unitary matrix. -/
lemma rel (g : UGroup 2) :
    star ((g : Matrix (Fin 2) (Fin 2) ℂ).det) * (g : Matrix (Fin 2) (Fin 2) ℂ).det = 1 ∧
    star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 0) =
      star ((g : Matrix (Fin 2) (Fin 2) ℂ).det) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ∧
    star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 1) =
      - star ((g : Matrix (Fin 2) (Fin 2) ℂ).det) * (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0 := by
  set M : Matrix (Fin 2) (Fin 2) ℂ := (g : Matrix (Fin 2) (Fin 2) ℂ) with hMdef
  have h1 : star M.det * M.det = 1 := Unitary.star_mul_self_of_mem (det_mem g)
  have hMM : star M * M = 1 := mem_unitaryGroup_iff'.mp g.2
  have key : M.det • star M = M.adjugate := by
    calc M.det • star M = star M * (M.det • 1) := by simp
      _ = star M * (M * M.adjugate) := by rw [mul_adjugate]
      _ = M.adjugate := by rw [← Matrix.mul_assoc, hMM, Matrix.one_mul]
  have e00 := congrFun (congrFun key 0) 0
  have e10 := congrFun (congrFun key 1) 0
  simp [adjugate_fin_two, star_eq_conjTranspose] at e00 e10
  refine ⟨h1, ?_, ?_⟩
  · calc star (M 0 0) = (star M.det * M.det) * star (M 0 0) := by rw [h1, one_mul]
      _ = star M.det * M 1 1 := by rw [mul_assoc, show M.det * star (M 0 0) = M 1 1 from e00]
  · calc star (M 0 1) = (star M.det * M.det) * star (M 0 1) := by rw [h1, one_mul]
      _ = - star M.det * M 1 0 := by rw [mul_assoc, show M.det * star (M 0 1) = -M 1 0 from e10]; ring


/-- The integrand of `I_2` for `r = ρ0`, `r' = ρ1`, `r'' = ρ2`, `i₁ = 1`, `k₁ = i₂ = k₂ = 0`. -/
noncomputable def F (j₁ l₁ : Fin 2) (j₂ : Fin 4) (l₂ : Fin 2) (g : UGroup 2) : ℂ :=
  mat (ρ0 g) 1 j₁ * star (mat (ρ0 g) 0 l₁) * mat (ρ1 g) 0 j₂ * star (mat (ρ2 g) 0 l₂)

lemma S0 (g : UGroup 2) (j : Fin 4) : mat (ρ1 g) 0 j / sv j = P (g : Matrix (Fin 2) (Fin 2) ℂ) 0 j := by
  show S _ 0 j / sv j = _
  rw [S_apply]; have := sv_ne j; field_simp; simp [sv]

lemma pointwise (g : UGroup 2) :
    -F 0 0 1 0 g / sv 1 - F 0 0 2 1 g / sv 2 - F 0 1 2 0 g / sv 2 - F 0 1 3 1 g / sv 3 +
      F 1 0 0 0 g / sv 0 + F 1 0 1 1 g / sv 1 + F 1 1 1 0 g / sv 1 + F 1 1 2 1 g / sv 2 = 1 := by
  obtain ⟨h1, ha, hb⟩ := rel g
  have hS : ∀ j, mat (ρ1 g) 0 j / sv j = P (g : Matrix (Fin 2) (Fin 2) ℂ) 0 j := S0 g
  have h2 : ∀ l, star (mat (ρ2 g) 0 l) =
      star ((g : Matrix (Fin 2) (Fin 2) ℂ).det) * star ((g : Matrix (Fin 2) (Fin 2) ℂ) 0 l) := by
    intro l; show star (((g : Matrix (Fin 2) (Fin 2) ℂ).det • (g : Matrix (Fin 2) (Fin 2) ℂ)) 0 l) = _
    simp [Matrix.smul_apply, star_mul']
  have h0 : ∀ i j, mat (ρ0 g) i j = (g : Matrix (Fin 2) (Fin 2) ℂ) i j := fun _ _ => rfl
  simp only [F, div_eq_mul_inv] at *
  have e : ∀ (x y z w : ℂ) (j : Fin 4), x * y * z * w * (sv j)⁻¹ = x * y * (z * (sv j)⁻¹) * w :=
    fun x y z w j => by ring
  have e' : ∀ (x y z w : ℂ) (j : Fin 4), -(x * y * z * w) * (sv j)⁻¹ = -(x * y * (z * (sv j)⁻¹) * w) :=
    fun x y z w j => by ring
  simp only [e, e', hS, h2, h0, ha, hb]
  simp only [P]
  set a := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  set b := (g : Matrix (Fin 2) (Fin 2) ℂ) 0 1
  set c := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 0
  set d := (g : Matrix (Fin 2) (Fin 2) ℂ) 1 1
  set E := star ((g : Matrix (Fin 2) (Fin 2) ℂ).det)
  have hdet : (g : Matrix (Fin 2) (Fin 2) ℂ).det = a * d - b * c := by
    rw [det_fin_two]
  rw [hdet] at h1
  simp
  linear_combination (E ^ 2 * (a * d - b * c) ^ 2 + E * (a * d - b * c) + 1) * h1


lemma proj {N d : ℕ} (ρ : UGroup N →* UGroup d) (W : Submodule ℂ (Fin d → ℂ))
    (hW : ∀ g : UGroup N, ∀ w ∈ W, mat (ρ g) *ᵥ w ∈ W) (D : UGroup N) (lam : Fin d → ℂ)
    (hD : mat (ρ D) = diagonal lam) (hlam : Function.Injective lam)
    (w : Fin d → ℂ) (hw : w ∈ W) (k : Fin d) (hk : w k ≠ 0) : Pi.single k 1 ∈ W := by
  have step : ∀ s : Finset (Fin d), (fun m => (∏ j ∈ s, (lam m - lam j)) * w m) ∈ W := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using hw
    | insert j s hj ih =>
      have h1 := hW D _ ih
      rw [hD] at h1
      have h2 := W.sub_mem h1 (W.smul_mem (lam j) ih)
      convert h2 using 1
      funext m
      simp [Finset.prod_insert hj, mulVec_diagonal]
      ring
  have hu := step (Finset.univ.erase k)
  have hne : (∏ j ∈ Finset.univ.erase k, (lam k - lam j)) * w k ≠ 0 := by
    refine mul_ne_zero ?_ hk
    rw [Finset.prod_ne_zero_iff]
    intro j hj
    exact sub_ne_zero.mpr (fun h => (Finset.mem_erase.mp hj).1 (hlam h).symm)
  convert W.smul_mem ((∏ j ∈ Finset.univ.erase k, (lam k - lam j)) * w k)⁻¹ hu using 1
  funext m
  by_cases hm : m = k
  · subst hm
    have h1 : (∏ j ∈ Finset.univ.erase m, (lam m - lam j)) * w m ≠ 0 := hne
    simp only [Pi.single_eq_same, Pi.smul_apply, smul_eq_mul]
    rw [inv_mul_cancel₀ h1]
  · have : (∏ j ∈ Finset.univ.erase k, (lam m - lam j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hm, Finset.mem_univ _⟩) (sub_self _)
    simp [hm, this]

lemma irred_of {N d : ℕ} (ρ : UGroup N →* UGroup d) (D R : UGroup N) (lam : Fin d → ℂ)
    (hD : mat (ρ D) = diagonal lam) (hlam : Function.Injective lam)
    (hR : ∀ i j, mat (ρ R) i j ≠ 0) : IsIrreducible ρ := by
  intro W hW
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨k, hk⟩ : ∃ k, v k ≠ 0 := by
    by_contra hc; push Not at hc; exact hv0 (funext hc)
  have ek := proj ρ W hW D lam hD hlam v hv k hk
  have hall : ∀ m, Pi.single m (1 : ℂ) ∈ W := by
    intro m
    have hw := hW R _ ek
    refine proj ρ W hW D lam hD hlam _ hw m ?_
    simpa [mulVec_single_one] using hR m k
  rw [Submodule.eq_top_iff']
  intro x
  have : x = ∑ m, x m • Pi.single m (1 : ℂ) := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact W.sum_mem fun m _ => W.smul_mem _ (hall m)

lemma not_equiv_dim {N d e : ℕ} (ρ : UGroup N →* UGroup d) (σ : UGroup N →* UGroup e)
    (h : d ≠ e) : ¬ Equivalent ρ σ := by
  rintro ⟨T, -⟩
  have := T.finrank_eq
  simp at this
  exact h this

lemma not_equiv_scalar {N d : ℕ} [NeZero d] (ρ σ : UGroup N →* UGroup d) (g : UGroup N)
    (α β : ℂ) (hρ : mat (ρ g) = α • 1) (hσ : mat (σ g) = β • 1) (hαβ : α ≠ β) :
    ¬ Equivalent ρ σ := by
  rintro ⟨T, hT⟩
  have h := hT g (Pi.single 0 1)
  rw [hρ, hσ, smul_mulVec, one_mulVec, smul_mulVec, one_mulVec, map_smul] at h
  have h2 : (α - β) • T (Pi.single 0 1) = 0 := by rw [sub_smul, h, sub_self]
  rw [smul_eq_zero] at h2
  rcases h2 with h2 | h2
  · exact hαβ (sub_eq_zero.mp h2)
  · have := T.injective (h2.trans T.map_zero.symm)
    have := congrFun this 0
    simp at this


/-- `diag(i, 1)`. -/
noncomputable def Dg : UGroup 2 := ⟨!![Complex.I, 0; 0, 1], by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, star_eq_conjTranspose]⟩

/-- A rational rotation. -/
noncomputable def Rg : UGroup 2 := ⟨!![3/5, -4/5; 4/5, 3/5], by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, star_eq_conjTranspose, map_ofNat] <;> norm_num⟩

/-- The scalar `i`. -/
noncomputable def Ig : UGroup 2 := ⟨!![Complex.I, 0; 0, Complex.I], by
  rw [mem_unitaryGroup_iff]; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ, star_eq_conjTranspose]⟩

lemma irr0 : IsIrreducible ρ0 := by
  refine irred_of ρ0 Dg Rg ![Complex.I, 1] ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ0, Dg, mat]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff]
  · intro i j; fin_cases i <;> fin_cases j <;> simp [ρ0, Rg, mat]

lemma irr1 : IsIrreducible ρ1 := by
  refine irred_of ρ1 Dg Rg ![-Complex.I, -1, Complex.I, 1] ?_ ?_ ?_
  · ext i j
    show S _ i j = _
    rw [S_apply]
    have hs : ∀ k, sv k * (sv k)⁻¹ = 1 := fun k => mul_inv_cancel₀ (sv_ne k)
    fin_cases i <;> fin_cases j <;> simp [Dg, P] <;> field_simp <;> ring_nf <;> try simp [hs]
  · intro i j h; fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; norm_num [Complex.ext_iff] at h)
  · intro i j
    show S _ i j ≠ 0
    rw [S_apply]
    refine mul_ne_zero (mul_ne_zero (inv_ne_zero (sv_ne i)) ?_) (sv_ne j)
    fin_cases i <;> fin_cases j <;> simp [Rg, P] <;> norm_num

lemma irr2 : IsIrreducible ρ2 := by
  refine irred_of ρ2 Dg Rg ![-1, Complex.I] ?_ ?_ ?_
  · ext i j
    show ((Dg : Matrix (Fin 2) (Fin 2) ℂ).det • (Dg : Matrix (Fin 2) (Fin 2) ℂ)) i j = _
    fin_cases i <;> fin_cases j <;> simp [Dg, det_fin_two]
  · intro i j h; fin_cases i <;> fin_cases j <;> simp_all [Complex.ext_iff]
  · intro i j
    show ((Rg : Matrix (Fin 2) (Fin 2) ℂ).det • (Rg : Matrix (Fin 2) (Fin 2) ℂ)) i j ≠ 0
    fin_cases i <;> fin_cases j <;> simp [Rg, det_fin_two] <;> norm_num

lemma neq02 : ¬ Equivalent ρ0 ρ2 := by
  refine not_equiv_scalar ρ0 ρ2 Ig Complex.I (-Complex.I) ?_ ?_ ?_
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ0, Ig, mat]
  · show ((Ig : Matrix (Fin 2) (Fin 2) ℂ).det • (Ig : Matrix (Fin 2) (Fin 2) ℂ)) = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ig, det_fin_two]
  · norm_num [Complex.ext_iff]

lemma neq20 : ¬ Equivalent ρ2 ρ0 := by
  refine not_equiv_scalar ρ2 ρ0 Ig (-Complex.I) Complex.I ?_ ?_ ?_
  · show ((Ig : Matrix (Fin 2) (Fin 2) ℂ).det • (Ig : Matrix (Fin 2) (Fin 2) ℂ)) = _
    ext i j; fin_cases i <;> fin_cases j <;> simp [Ig, det_fin_two]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [ρ0, Ig, mat]
  · norm_num [Complex.ext_iff]


instance compactU2 : CompactSpace (UGroup 2) := by
  have hK : IsCompact (Set.pi Set.univ fun _ : Fin 2 =>
      Set.pi Set.univ fun _ : Fin 2 => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  have hC : IsCompact (unitaryGroup (Fin 2) ℂ : Set (Matrix (Fin 2) (Fin 2) ℂ)) := by
    refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix (Fin 2) (Fin 2) ℂ)) ?_
    intro M hM
    simp only [Set.mem_pi, Set.mem_univ, Metric.mem_closedBall, dist_zero_right, forall_const]
    exact fun i j => entry_norm_bound_of_unitary hM i j
  exact isCompact_iff_compactSpace.mp hC

instance borelU2 : BorelSpace (UGroup 2) := ⟨rfl⟩

/-- The normalised Haar measure on `U(2)`. -/
noncomputable def μH : Measure (UGroup 2) := Measure.haarMeasure ⊤

instance : IsProbabilityMeasure μH := ⟨by
  have := Measure.haarMeasure_self (G := UGroup 2) (K₀ := ⊤)
  simpa [μH] using this⟩

instance : μH.IsMulLeftInvariant := by unfold μH; infer_instance

lemma contF (j₁ l₁ : Fin 2) (j₂ : Fin 4) (l₂ : Fin 2) : Continuous (F j₁ l₁ j₂ l₂) := by
  have e : ∀ {n : ℕ} (f : UGroup 2 → Matrix (Fin n) (Fin n) ℂ), Continuous f →
      ∀ i j, Continuous fun g => f g i j :=
    fun f hf i j => (continuous_apply j).comp ((continuous_apply i).comp hf)
  unfold F
  exact (((e _ cont0 1 j₁).mul (continuous_star.comp (e _ cont0 0 l₁))).mul
    (e _ cont1 0 j₂)).mul (continuous_star.comp (e _ cont2 0 l₂))

lemma intF (j₁ l₁ : Fin 2) (j₂ : Fin 4) (l₂ : Fin 2) : Integrable (F j₁ l₁ j₂ l₂) μH :=
  (contF j₁ l₁ j₂ l₂).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The eight index tuples `(j₁, l₁, j₂, l₂)`. -/
def Jt : Fin 8 → Fin 2 × Fin 2 × Fin 4 × Fin 2 :=
  ![(0,0,1,0), (0,0,2,1), (0,1,2,0), (0,1,3,1), (1,0,0,0), (1,0,1,1), (1,1,1,0), (1,1,2,1)]

/-- Their coefficients. -/
noncomputable def coef : Fin 8 → ℂ :=
  ![-(sv 1)⁻¹, -(sv 2)⁻¹, -(sv 2)⁻¹, -(sv 3)⁻¹, (sv 0)⁻¹, (sv 1)⁻¹, (sv 1)⁻¹, (sv 2)⁻¹]

lemma comb (g : UGroup 2) :
    ∑ x : Fin 8, coef x * F (Jt x).1 (Jt x).2.1 (Jt x).2.2.1 (Jt x).2.2.2 g = 1 := by
  rw [← pointwise g]
  simp [Fin.sum_univ_eight, Jt, coef]
  ring

/-- The dimensions. -/
def dimv : Fin 3 → ℕ := ![2, 4, 2]

/-- The family `(standard, Sym^3, det ⊗ standard)`. -/
noncomputable def ρv : ∀ r : Fin 3, UGroup 2 →* UGroup (dimv r) :=
  Fin.cases ρ0 (Fin.cases ρ1 (Fin.cases ρ2 (fun i => Fin.elim0 i)))

lemma disproof_aux : ¬ (type_of% @OMA.S_mo_33958.main) := by
  intro h
  have hcont : ∀ r, Continuous (fun g : UGroup 2 => mat (ρv r g)) := by
    intro r; fin_cases r
    · exact cont0
    · exact cont1
    · exact cont2
  have hirr : ∀ r, IsIrreducible (ρv r) := by
    intro r; fin_cases r
    · exact irr0
    · exact irr1
    · exact irr2
  have hneq : ∀ r r', r ≠ r' → ¬ Equivalent (ρv r) (ρv r') := by
    intro r r' hr; fin_cases r <;> fin_cases r'
    · exact absurd rfl hr
    · exact not_equiv_dim ρ0 ρ1 (by decide)
    · exact neq02
    · exact not_equiv_dim ρ1 ρ0 (by decide)
    · exact absurd rfl hr
    · exact not_equiv_dim ρ1 ρ2 (by decide)
    · exact neq20
    · exact not_equiv_dim ρ2 ρ1 (by decide)
    · exact absurd rfl hr
  have hdim : ∀ r, 2 ≤ dimv r := by intro r; fin_cases r <;> decide
  have hzero : ∀ x : Fin 8, ∫ g, F (Jt x).1 (Jt x).2.1 (Jt x).2.2.1 (Jt x).2.2.2 g ∂μH = 0 := by
    intro x
    have := h 2 (Fin 3) dimv ρv hcont hirr hneq hdim μH inferInstance inferInstance 0 1 2
      (1 : Fin 2) (Jt x).1 (0 : Fin 2) (Jt x).2.1 (0 : Fin 4) (Jt x).2.2.1 (0 : Fin 2) (Jt x).2.2.2
    rw [show kd (1 : Fin 3) 2 = 0 by simp [kd], zero_mul] at this
    exact this
  have hsum : ∫ g, ∑ x : Fin 8, coef x * F (Jt x).1 (Jt x).2.1 (Jt x).2.2.1 (Jt x).2.2.2 g ∂μH
      = 0 := by
    rw [integral_finsetSum _ (fun x _ => (intF _ _ _ _).const_mul _)]
    simp [integral_const_mul, hzero]
  simp only [comb, integral_const] at hsum
  simp at hsum

end K4P

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33958.main) := K4P.disproof_aux
