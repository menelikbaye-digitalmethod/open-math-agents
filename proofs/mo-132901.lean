import OMAStatements.S_mo_132901
import Mathlib

namespace OMA.MO132901

open Finset

section general

variable {G : Type} [Group G]

/-- In any representation, `φ a + φ b + φ b⁻¹` is integral over `ℤ`. -/
lemma isIntegral_sum {V : Type} [AddCommGroup V] [Module ℂ V]
    (φ : Representation ℂ G V) [Finite G] (a b : G) :
    IsIntegral ℤ (φ a + φ b + φ b⁻¹) := by
  have h : IsIntegral ℤ (MonoidAlgebra.of ℤ G a + MonoidAlgebra.of ℤ G b
      + MonoidAlgebra.of ℤ G b⁻¹) := Algebra.IsIntegral.isIntegral _
  have h2 := h.map (MonoidAlgebra.lift ℤ (Module.End ℂ V) G φ)
  simpa using h2

/-- A rational eigenvalue of an endomorphism integral over `ℤ` is an integer. -/
lemma eigenvalue_int {V : Type} [AddCommGroup V] [Module ℂ V]
    (T : Module.End ℂ V) (hT : IsIntegral ℤ T) (μ : ℂ) (hμ : Module.End.HasEigenvalue T μ)
    (q : ℚ) (hq : (q : ℂ) = μ) : ∃ m : ℤ, (m : ℂ) = μ := by
  obtain ⟨p, hp, hp0⟩ := hT
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := Module.End.aeval_apply_of_hasEigenvector (p := p.map (algebraMap ℤ ℂ)) hv
  rw [Polynomial.aeval_map_algebraMap] at h1
  have h2 : Polynomial.aeval T p = 0 := hp0
  rw [h2] at h1
  have h3 : (p.map (algebraMap ℤ ℂ)).eval μ = 0 := by
    have := h1.symm
    rw [LinearMap.zero_apply] at this
    exact (smul_eq_zero.mp this).resolve_right hv.2
  have h4 : IsIntegral ℤ μ := ⟨p, hp, by rw [Polynomial.eval₂_eq_eval_map]; exact h3⟩
  rw [← hq] at h4
  have h5 : IsIntegral ℤ q := (isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective).mp h4
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp h5
  refine ⟨m, ?_⟩
  rw [← hq, ← hm]
  simp

lemma pow_eig {V : Type} [AddCommGroup V] [Module ℂ V] (S : Module.End ℂ V) (v : V) (s : ℂ)
    (h : S v = s • v) (k : ℕ) : (S ^ k) v = s ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, Module.End.mul_apply, h, map_smul, ih, smul_smul, pow_succ, mul_comm]

end general

section regular

variable {G : Type} [Group G] [Fintype G]

/-- Right translation on `ℓ²(G)`: `(U g f) x = f (x * g)`. -/
noncomputable def U (g : G) : EuclideanSpace ℂ G ≃ₗᵢ[ℂ] EuclideanSpace ℂ G :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ (Equiv.mulRight g⁻¹)

lemma U_apply (g : G) (f : EuclideanSpace ℂ G) (x : G) : U g f x = f (x * g) := by
  simp [U, Equiv.piCongrLeft']

/-- The right regular representation on `ℓ²(G)`. -/
noncomputable def rho : Representation ℂ G (EuclideanSpace ℂ G) where
  toFun g := (U g).toLinearEquiv.toLinearMap
  map_one' := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    simp [U_apply]
  map_mul' g h := by
    refine LinearMap.ext fun f => PiLp.ext fun x => ?_
    simp [U_apply, mul_assoc]

lemma rho_apply (g : G) (f : EuclideanSpace ℂ G) : rho g f = U g f := rfl

lemma inner_U (g : G) (f h : EuclideanSpace ℂ G) :
    inner ℂ (U g f) h = inner ℂ f (U g⁻¹ h) := by
  have e : h = U g (U g⁻¹ h) := by
    refine PiLp.ext fun x => ?_
    simp [U_apply]
  conv_lhs => rw [e]
  exact (U g).inner_map_map _ _

lemma symm_T (a b : G) (ha : a⁻¹ = a) :
    (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)).IsSymmetric := by
  intro f h
  simp only [LinearMap.add_apply, rho_apply, inner_add_left, inner_add_right, inner_U, ha,
    inv_inv]
  ring

lemma norm_T_le (a b : G) (f : EuclideanSpace ℂ G) :
    ‖(rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) f‖ ≤ 3 * ‖f‖ := by
  simp only [LinearMap.add_apply, rho_apply]
  calc ‖U a f + U b f + U b⁻¹ f‖ ≤ ‖U a f‖ + ‖U b f‖ + ‖U b⁻¹ f‖ := norm_add₃_le
    _ = 3 * ‖f‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map,
        LinearIsometryEquiv.norm_map]; ring

/-- Under the rationality hypothesis for the regular representation, every eigenvalue of
`rho a + rho b + rho b⁻¹` is an integer in `[-3, 3]`. -/
lemma eig_bdd (a b : G)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ)
    (μ : ℂ) (hμ : Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ) :
    ∃ m : ℤ, (m : ℂ) = μ ∧ -3 ≤ m ∧ m ≤ 3 := by
  obtain ⟨q, hq⟩ := H μ hμ
  obtain ⟨m, hm⟩ := eigenvalue_int _ (isIntegral_sum rho a b) μ hμ q hq
  obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
  have h1 := norm_T_le a b v
  rw [Module.End.mem_eigenspace_iff.mp hv.1, norm_smul] at h1
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv.2
  have h2 : ‖μ‖ ≤ 3 := le_of_mul_le_mul_right h1 hvpos
  rw [← hm, Complex.norm_intCast] at h2
  have h3 : |m| ≤ 3 := by exact_mod_cast h2
  exact ⟨m, hm, by have := abs_le.mp h3; omega, by have := abs_le.mp h3; omega⟩

/-- `c a b k x` counts the words of length `k` in `1, a, b, b⁻¹` whose product is `x`. -/
def c (a b : G) [DecidableEq G] : ℕ → G → ℕ
  | 0, x => if x = 1 then 1 else 0
  | k + 1, x => c a b k x + c a b k (x * a) + c a b k (x * b) + c a b k (x * b⁻¹)

variable [DecidableEq G]

/-- `c a b k` as a vector of `ℓ²(G)`. -/
noncomputable def F (a b : G) (k : ℕ) : EuclideanSpace ℂ G :=
  WithLp.toLp 2 (fun x => (c a b k x : ℂ))

lemma F_apply (a b : G) (k : ℕ) (x : G) : F a b k x = (c a b k x : ℂ) := rfl

lemma S_F (a b : G) (k : ℕ) :
    (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) (F a b k)
      = F a b (k + 1) := by
  refine PiLp.ext fun x => ?_
  simp only [LinearMap.add_apply, Module.End.one_apply, rho_apply, PiLp.add_apply, U_apply,
    F_apply, c]
  push_cast
  ring

lemma S_pow_F (a b : G) (k : ℕ) :
    ((1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ k) (F a b 0)
      = F a b k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', Module.End.mul_apply, ih, S_F]

/-- The operator `S = 1 + rho a + rho b + rho b⁻¹` is killed by
`(X+2)(X+1)X(X-1)(X-2)(X-3)(X-4)`. -/
lemma key (a b : G) (ha : a⁻¹ = a)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ) :
    (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 7
      = (7 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 6
        - (7 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 5
        - (35 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 4
        + (56 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 3
        + (28 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 2
        - (48 : ℂ) • (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) ^ 1 := by
  have hT := symm_T a b ha
  apply (hT.eigenvectorBasis rfl).toBasis.ext
  intro i
  rw [OrthonormalBasis.coe_toBasis]
  have hv := hT.apply_eigenvectorBasis rfl i
  obtain ⟨m, hm, hm1, hm2⟩ := eig_bdd a b H _ (hT.hasEigenvalue_eigenvalues rfl i)
  rw [← hm] at hv
  generalize hT.eigenvectorBasis rfl i = v at hv
  have hSv : (1 + (rho a + rho b + rho b⁻¹) : Module.End ℂ (EuclideanSpace ℂ G)) v
      = ((m : ℂ) + 1) • v := by
    rw [LinearMap.add_apply, Module.End.one_apply, hv, add_smul, one_smul, add_comm]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    pow_eig _ v _ hSv, smul_smul, ← sub_smul, ← add_smul]
  congr 1
  interval_cases m <;> norm_num

lemma c7 (a b : G) (ha : a⁻¹ = a)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ)
    (x : G) :
    (c a b 7 x : ℂ) = 7 * c a b 6 x - 7 * c a b 5 x - 35 * c a b 4 x + 56 * c a b 3 x
      + 28 * c a b 2 x - 48 * c a b 1 x := by
  have h := congrArg (fun L : Module.End ℂ (EuclideanSpace ℂ G) => (L (F a b 0)) x) (key a b ha H)
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply, S_pow_F,
    PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, F_apply, smul_eq_mul] at h
  exact h

lemma c_mono (a b : G) (k : ℕ) (x : G) : c a b k x ≤ c a b (k + 1) x := by
  simp only [c]; omega

lemma c_mono' (a b : G) {j k : ℕ} (h : j ≤ k) (x : G) : c a b j x ≤ c a b k x := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c_mono a b _ x)

lemma supp7 (a b : G) (ha : a⁻¹ = a)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ)
    (x : G) (h : c a b 6 x = 0) : c a b 7 x = 0 := by
  have h7 := c7 a b ha H x
  have z : ∀ j, j ≤ 6 → c a b j x = 0 := fun j hj => Nat.le_zero.mp (h ▸ c_mono' a b hj x)
  rw [z 6 le_rfl, z 5 (by norm_num), z 4 (by norm_num), z 3 (by norm_num), z 2 (by norm_num),
    z 1 (by norm_num)] at h7
  simpa using h7

lemma supp_step (a b : G) (k : ℕ) (hk : ∀ x, c a b k x = 0 → c a b (k + 1) x = 0) :
    ∀ x, c a b (k + 1) x = 0 → c a b (k + 1 + 1) x = 0 := by
  intro x hx
  have e1 : c a b (k + 1) x
      = c a b k x + c a b k (x * a) + c a b k (x * b) + c a b k (x * b⁻¹) := rfl
  have e2 : c a b (k + 1 + 1) x = c a b (k + 1) x + c a b (k + 1) (x * a)
      + c a b (k + 1) (x * b) + c a b (k + 1) (x * b⁻¹) := rfl
  have h1 := hk (x * a) (by omega)
  have h2 := hk (x * b) (by omega)
  have h3 := hk (x * b⁻¹) (by omega)
  omega

lemma supp_ind (a b : G) (ha : a⁻¹ = a)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ) :
    ∀ k x, c a b (6 + k) x = 0 → c a b (6 + k + 1) x = 0 := by
  intro k
  induction k with
  | zero => exact fun x h => supp7 a b ha H x h
  | succ k ih => exact supp_step a b (6 + k) ih

lemma supp_any (a b : G) (ha : a⁻¹ = a)
    (H : ∀ μ : ℂ, Module.End.HasEigenvalue
      (rho a + rho b + rho b⁻¹ : Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ)
    (x : G) (h : c a b 6 x = 0) (k : ℕ) : c a b k x = 0 := by
  rcases le_total k 6 with hk | hk
  · exact Nat.le_zero.mp (h ▸ c_mono' a b hk x)
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
    induction j with
    | zero => exact h
    | succ j ih => exact supp_ind a b ha H j x (ih (by omega))

lemma reach (a b : G) (haa : a * a = 1) (hgen : Subgroup.closure {a, b} = ⊤) (g : G) :
    ∃ k, c a b k g ≠ 0 := by
  have hg : g ∈ Subgroup.closure {a, b} := by rw [hgen]; trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, by simp [c]⟩
  | mul_right x hx y hy ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    have e : c a b (k + 1) (x * y) = c a b k (x * y) + c a b k (x * y * a)
      + c a b k (x * y * b) + c a b k (x * y * b⁻¹) := rfl
    rcases hy with rfl | hy
    · have e2 : x * y * y = x := by rw [mul_assoc, haa, mul_one]
      rw [e2] at e
      omega
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have e2 : x * y * y⁻¹ = x := by group
      rw [e2] at e
      omega
  | mul_inv_cancel x hx y hy ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    have e : c a b (k + 1) (x * y⁻¹) = c a b k (x * y⁻¹) + c a b k (x * y⁻¹ * a)
      + c a b k (x * y⁻¹ * b) + c a b k (x * y⁻¹ * b⁻¹) := rfl
    rcases hy with rfl | hy
    · have e2 : x * y⁻¹ * y = x := by group
      rw [e2] at e
      omega
    · rw [Set.mem_singleton_iff] at hy
      subst hy
      have e2 : x * y⁻¹ * y = x := by group
      rw [e2] at e
      omega

lemma sum_c (a b : G) (k : ℕ) : ∑ x, c a b k x = 4 ^ k := by
  induction k with
  | zero => simp [c]
  | succ k ih =>
    have e1 : ∑ x, c a b k (x * a) = ∑ x, c a b k x :=
      Equiv.sum_comp (Equiv.mulRight a) (c a b k)
    have e2 : ∑ x, c a b k (x * b) = ∑ x, c a b k x :=
      Equiv.sum_comp (Equiv.mulRight b) (c a b k)
    have e3 : ∑ x, c a b k (x * b⁻¹) = ∑ x, c a b k x :=
      Equiv.sum_comp (Equiv.mulRight b⁻¹) (c a b k)
    simp only [c, Finset.sum_add_distrib]
    rw [e1, e2, e3, ih]
    ring

end regular

end OMA.MO132901

theorem OMA.solution : type_of% @OMA.S_mo_132901.main := by
  refine ⟨4096, ?_⟩
  intro G _ _ a b n _ hgen ha _ _ H
  classical
  have := Fintype.ofFinite G
  have haa : a * a = 1 := by
    have h := pow_orderOf_eq_one a
    rw [ha, pow_two] at h
    exact h
  have hinv : a⁻¹ = a := inv_eq_of_mul_eq_one_right haa
  have H' : ∀ μ : ℂ, Module.End.HasEigenvalue
      (OMA.MO132901.rho a + OMA.MO132901.rho b + OMA.MO132901.rho b⁻¹ :
        Module.End ℂ (EuclideanSpace ℂ G)) μ → ∃ q : ℚ, (q : ℂ) = μ :=
    fun μ h => H (EuclideanSpace ℂ G) OMA.MO132901.rho μ h
  have hpos : ∀ x : G, 1 ≤ OMA.MO132901.c a b 6 x := by
    intro x
    by_contra h
    obtain ⟨k, hk⟩ := OMA.MO132901.reach a b haa hgen x
    exact hk (OMA.MO132901.supp_any a b hinv H' x (by omega) k)
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ, Finset.card_eq_sum_ones]
  calc ∑ x : G, 1 ≤ ∑ x, OMA.MO132901.c a b 6 x := Finset.sum_le_sum (fun x _ => hpos x)
    _ = 4 ^ 6 := OMA.MO132901.sum_c a b 6
    _ = 4096 := by norm_num
