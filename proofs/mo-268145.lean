import OMAStatements.S_mo_268145

/-!
# Proof of the classification of maximal totally isotropic subspaces of `𝕆'` (MO 268145)

We prove that every maximal totally isotropic subspace `V ⊆ 𝕆'` of the real split octonion
algebra has the form `x * 𝕆'` or `𝕆' * x` for a nonzero zero-divisor `x`, uniquely up to
nonzero real scaling, and that the two families are disjoint.

Key steps:
1. Establish the bilinear form `octBilin` polarizing `octNorm`, the conjugation anti-automorphism
   `octConj`, and the composition-algebra identities `x̄(xy) = N(x) y`, `x(x̄y) = N(x) y`.
2. Show every totally isotropic subspace has dimension `≤ 4`, every maximal totally isotropic
   subspace has dimension `4`, and for nonzero null `x`, `range (L x) = ker (L x̄)` has dimension `4`.
3. Given a basis `v₀, v₁, v₂, v₃` of a `4`-dimensional totally isotropic subspace `V` and a
   dual totally isotropic basis `u₀, u₁, u₂, u₃`, form the Clifford endomorphisms
   `γ(a)(p, q) = (a * q, ā * p)` on `𝕆' × 𝕆'`. The 4-fold product `γ(v₀) γ(v₁) γ(v₂) γ(v₃)`
   is nonzero (using the commuting projections `Eᵢ = γ(uᵢ)γ(vᵢ)`, `Fᵢ = γ(vᵢ)γ(uᵢ)`), yielding
   a nonzero left or right annihilator of `V`, hence `V = x * 𝕆'` or `V = 𝕆' * x`.
4. Uniqueness up to `ℝˣ` and disjointness of `x * 𝕆'` and `𝕆' * y` follow from the coordinate
   identities for `z * (y * w) = 0` and `a * (w * b) = 0`.
-/

namespace OMA.P_mo_268145

open OMA.S_mo_268145

section AlgebraIdentities

/-- Conjugation in Zorn's split octonion algebra: `conj (a, u, v, b) = (b, -u, -v, a)`. -/
private def octConj (x : SplitOctonion) : SplitOctonion :=
  (x.2.2.2, -x.2.1, -x.2.2.1, x.1)

/-- Polarized symmetric bilinear form of `octNorm`: `B(x, y) = N(x + y) - N(x) - N(y)`. -/
private def octBilin (x y : SplitOctonion) : ℝ :=
  x.1 * y.2.2.2 + x.2.2.2 * y.1 - dot3 x.2.1 y.2.2.1 - dot3 x.2.2.1 y.2.1

private lemma octConj_conj (x : SplitOctonion) : octConj (octConj x) = x := by
  rcases x with ⟨a, u, v, b⟩
  simp [octConj]

private lemma octConj_zero : octConj 0 = 0 := by
  exact Prod.ext rfl (Prod.ext (by funext i; simp [octConj]) (Prod.ext (by funext i; simp [octConj]) rfl))

private lemma octConj_eq_zero_iff (x : SplitOctonion) : octConj x = 0 ↔ x = 0 := by
  constructor
  · intro h
    calc x = octConj (octConj x) := (octConj_conj x).symm
      _ = octConj 0 := by rw [h]
      _ = 0 := octConj_zero
  · rintro rfl; exact octConj_zero

private lemma octConj_add (x y : SplitOctonion) :
    octConj (x + y) = octConj x + octConj y := by
  rcases x with ⟨a, u, v, b⟩; rcases y with ⟨c, w, z, d⟩
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ rfl)) <;>
    (funext i; simp only [octConj, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.neg_apply]; ring)

private lemma octConj_smul (c : ℝ) (x : SplitOctonion) :
    octConj (c • x) = c • octConj x := by
  rcases x with ⟨a, u, v, b⟩
  simp [octConj]

private lemma octNorm_conj (x : SplitOctonion) : octNorm (octConj x) = octNorm x := by
  rcases x with ⟨a, u, v, b⟩
  simp only [octNorm, octConj, dot3, Pi.neg_apply]
  ring

private lemma octNorm_smul (c : ℝ) (x : SplitOctonion) : octNorm (c • x) = c ^ 2 * octNorm x := by
  rcases x with ⟨a, u, v, b⟩
  simp only [octNorm, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]
  ring

private lemma octNorm_add (x y : SplitOctonion) :
    octNorm (x + y) = octNorm x + octNorm y + octBilin x y := by
  rcases x with ⟨a, u, v, b⟩; rcases y with ⟨c, w, z, d⟩
  simp only [octNorm, octBilin, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  ring

private lemma octBilin_symm (x y : SplitOctonion) : octBilin x y = octBilin y x := by
  rcases x with ⟨a, u, v, b⟩; rcases y with ⟨c, w, z, d⟩
  simp only [octBilin, dot3]; ring

private lemma octBilin_self (x : SplitOctonion) : octBilin x x = 2 * octNorm x := by
  rcases x with ⟨a, u, v, b⟩
  simp only [octBilin, octNorm, dot3]; ring

private lemma octBilin_add_left (x₁ x₂ y : SplitOctonion) :
    octBilin (x₁ + x₂) y = octBilin x₁ y + octBilin x₂ y := by
  simp only [octBilin, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

private lemma octBilin_add_right (x y₁ y₂ : SplitOctonion) :
    octBilin x (y₁ + y₂) = octBilin x y₁ + octBilin x y₂ := by
  simp only [octBilin, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

private lemma octBilin_smul_left (c : ℝ) (x y : SplitOctonion) :
    octBilin (c • x) y = c * octBilin x y := by
  simp only [octBilin, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

private lemma octBilin_smul_right (c : ℝ) (x y : SplitOctonion) :
    octBilin x (c • y) = c * octBilin x y := by
  simp only [octBilin, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

private lemma octBilin_zero_left (y : SplitOctonion) : octBilin 0 y = 0 := by
  simp [octBilin, dot3]

private lemma octBilin_zero_right (x : SplitOctonion) : octBilin x 0 = 0 := by
  simp [octBilin, dot3]

private lemma octBilin_neg_left (x y : SplitOctonion) : octBilin (-x) y = -octBilin x y := by
  simpa using octBilin_smul_left (-1) x y

private lemma octBilin_sub_left (x₁ x₂ y : SplitOctonion) :
    octBilin (x₁ - x₂) y = octBilin x₁ y - octBilin x₂ y := by
  rw [sub_eq_add_neg, octBilin_add_left, octBilin_neg_left, sub_eq_add_neg]

private lemma octBilin_sum_left {ι : Type*} (s : Finset ι) (f : ι → SplitOctonion)
    (y : SplitOctonion) :
    octBilin (∑ i ∈ s, f i) y = ∑ i ∈ s, octBilin (f i) y := by
  classical
  induction s using Finset.induction with
  | empty => simp [octBilin_zero_left]
  | insert a s ha ih => simp [Finset.sum_insert ha, octBilin_add_left, ih]

private lemma octBilin_sum_right {ι : Type*} (s : Finset ι) (x : SplitOctonion)
    (f : ι → SplitOctonion) :
    octBilin x (∑ i ∈ s, f i) = ∑ i ∈ s, octBilin x (f i) := by
  rw [octBilin_symm, octBilin_sum_left]
  refine Finset.sum_congr rfl fun i _ => octBilin_symm _ _

private lemma forall_fin_three {P : Fin 3 → Prop} : (∀ i, P i) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h => ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i => by
    fin_cases i
    · exact h0
    · exact h1
    · exact h2⟩

private lemma octMul_add_left (x₁ x₂ y : SplitOctonion) :
    octMul (x₁ + x₂) y = octMul x₁ y + octMul x₂ y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

private lemma octMul_add_right (x y₁ y₂ : SplitOctonion) :
    octMul x (y₁ + y₂) = octMul x y₁ + octMul x y₂ := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.fst_add, Prod.snd_add, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octMul, dot3, Prod.fst_add, Prod.snd_add, Pi.add_apply]; ring

private lemma octMul_smul_left (c : ℝ) (x y : SplitOctonion) :
    octMul (c • x) y = c • octMul x y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octMul, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

private lemma octMul_smul_right (c : ℝ) (x y : SplitOctonion) :
    octMul x (c • y) = c • octMul x y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octMul, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octMul, cross3, Prod.smul_fst, Prod.smul_snd, Pi.add_apply, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octMul, dot3, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul]; ring

private lemma octMul_zero_left (y : SplitOctonion) : octMul 0 y = 0 := by
  simpa using octMul_smul_left 0 0 y

private lemma octMul_zero_right (x : SplitOctonion) : octMul x 0 = 0 := by
  simpa using octMul_smul_right 0 x 0

private lemma octConj_mul (x y : SplitOctonion) :
    octConj (octMul x y) = octMul (octConj y) (octConj x) := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octConj, octMul, dot3, Pi.neg_apply]; ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octConj, octMul, cross3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octConj, octMul, cross3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply,
        smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octConj, octMul, dot3, Pi.neg_apply]; ring

private lemma octNorm_mul (x y : SplitOctonion) :
    octNorm (octMul x y) = octNorm x * octNorm y := by
  simp only [octNorm, octMul, dot3, cross3, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

private lemma octMul_conj_mul_left (x y : SplitOctonion) :
    octMul (octConj x) (octMul x y) = octNorm x • y := by
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · simp only [octConj, octMul, octNorm, dot3, cross3, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octConj, octMul, octNorm, dot3, cross3, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · funext i; revert i; rw [forall_fin_three]; refine ⟨?_, ?_, ?_⟩ <;>
      (simp only [octConj, octMul, octNorm, dot3, cross3, Prod.smul_fst, Prod.smul_snd,
        Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.isValue]; ring)
  · simp only [octConj, octMul, octNorm, dot3, cross3, Prod.smul_fst, Prod.smul_snd,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma octMul_mul_conj_left (x y : SplitOctonion) :
    octMul x (octMul (octConj x) y) = octNorm x • y := by
  have h := octMul_conj_mul_left (octConj x) y
  rwa [octConj_conj, octNorm_conj] at h

private lemma octMul_mul_conj_right (x y : SplitOctonion) :
    octMul (octMul x y) (octConj y) = octNorm y • x := by
  have h := congr_arg octConj (octMul_mul_conj_left y (octConj x))
  simp only [octConj_mul, octConj_conj, octConj_smul] at h
  exact h

private lemma octMul_conj_mul_right (x y : SplitOctonion) :
    octMul (octMul x (octConj y)) y = octNorm y • x := by
  have h := octMul_mul_conj_right x (octConj y)
  rwa [octConj_conj, octNorm_conj] at h

private lemma polar_left₁ (x z y : SplitOctonion) :
    octMul (octConj x) (octMul z y) + octMul (octConj z) (octMul x y) = octBilin x z • y := by
  have h := octMul_conj_mul_left (x + z) y
  rw [octConj_add, octMul_add_left, octMul_add_left, octMul_add_right, octMul_add_right,
    octMul_conj_mul_left, octMul_conj_mul_left, octNorm_add, add_smul, add_smul] at h
  have h' : octNorm x • y + octMul (octConj x) (octMul z y) +
      (octMul (octConj z) (octMul x y) + octNorm z • y) =
      octNorm x • y + octNorm z • y + octBilin x z • y := h
  have h'' : (octNorm x • y + octNorm z • y) +
      (octMul (octConj x) (octMul z y) + octMul (octConj z) (octMul x y)) =
      (octNorm x • y + octNorm z • y) + octBilin x z • y := by
    calc (octNorm x • y + octNorm z • y) +
          (octMul (octConj x) (octMul z y) + octMul (octConj z) (octMul x y))
        = octNorm x • y + octMul (octConj x) (octMul z y) +
          (octMul (octConj z) (octMul x y) + octNorm z • y) := by abel
      _ = octNorm x • y + octNorm z • y + octBilin x z • y := h'
  exact add_left_cancel h''

private lemma polar_left₂ (x z y : SplitOctonion) :
    octMul x (octMul (octConj z) y) + octMul z (octMul (octConj x) y) = octBilin x z • y := by
  have h := polar_left₁ (octConj x) (octConj z) y
  simp only [octConj_conj] at h
  have hb : octBilin (octConj x) (octConj z) = octBilin x z := by
    simp only [octBilin, octConj, dot3, Pi.neg_apply]; ring
  rwa [hb] at h

/-- Left multiplication linear map `L x : y ↦ x * y`. -/
private def L (x : SplitOctonion) : SplitOctonion →ₗ[ℝ] SplitOctonion where
  toFun := octMul x
  map_add' := octMul_add_right x
  map_smul' := fun c y => by simpa using octMul_smul_right c x y

/-- Right multiplication linear map `R x : y ↦ y * x`. -/
private def R (x : SplitOctonion) : SplitOctonion →ₗ[ℝ] SplitOctonion where
  toFun := fun y => octMul y x
  map_add' := fun y₁ y₂ => octMul_add_left y₁ y₂ x
  map_smul' := fun c y => by simpa using octMul_smul_left c y x

private lemma finrank_splitOctonion : Module.finrank ℝ SplitOctonion = 8 := by
  simp only [SplitOctonion, Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun]

end AlgebraIdentities

section BilinearGeometry

/-- Orthogonal complement of a subspace `V` with respect to `octBilin`. -/
private def octPerp (V : Submodule ℝ SplitOctonion) : Submodule ℝ SplitOctonion where
  carrier := { w | ∀ v ∈ V, octBilin w v = 0 }
  add_mem' := fun {w₁ w₂} h₁ h₂ v hv => by rw [octBilin_add_left, h₁ v hv, h₂ v hv, add_zero]
  zero_mem' := fun v _ => octBilin_zero_left v
  smul_mem' := fun c {w} hw v hv => by rw [octBilin_smul_left, hw v hv, mul_zero]

/-- The linear map `x ↦ octBilin x ·` from `𝕆'` to its dual. -/
private def octBilinToDual : SplitOctonion →ₗ[ℝ] Module.Dual ℝ SplitOctonion where
  toFun x :=
    { toFun := octBilin x
      map_add' := octBilin_add_right x
      map_smul' := fun c y => by simpa using octBilin_smul_right c x y }
  map_add' x₁ x₂ := LinearMap.ext fun y => octBilin_add_left x₁ x₂ y
  map_smul' c x := LinearMap.ext fun y => by simpa using octBilin_smul_left c x y

private lemma octBilinToDual_injective : Function.Injective octBilinToDual := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have h : ∀ y, octBilin x y = 0 := fun y => by
    have := LinearMap.congr_fun hx y
    simpa [octBilinToDual] using this
  have hb : x.2.2.2 = 0 := by simpa [octBilin, dot3] using h (1, 0, 0, 0)
  have ha : x.1 = 0 := by simpa [octBilin, dot3] using h (0, 0, 0, 1)
  have hv : x.2.2.1 = 0 := by
    funext i; fin_cases i
    · have := h (0, ![1, 0, 0], 0, 0); simp [octBilin, dot3] at this; exact this
    · have := h (0, ![0, 1, 0], 0, 0); simp [octBilin, dot3] at this; exact this
    · have := h (0, ![0, 0, 1], 0, 0); simp [octBilin, dot3] at this; exact this
  have hu : x.2.1 = 0 := by
    funext i; fin_cases i
    · have := h (0, 0, ![1, 0, 0], 0); simp [octBilin, dot3] at this; exact this
    · have := h (0, 0, ![0, 1, 0], 0); simp [octBilin, dot3] at this; exact this
    · have := h (0, 0, ![0, 0, 1], 0); simp [octBilin, dot3] at this; exact this
  exact Prod.ext ha (Prod.ext hu (Prod.ext hv hb))

private lemma octBilinToDual_surjective : Function.Surjective octBilinToDual := by
  have hfin : Module.finrank ℝ SplitOctonion = Module.finrank ℝ (Module.Dual ℝ SplitOctonion) := by
    rw [Subspace.dual_finrank_eq]
  exact LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin |>.mp
    octBilinToDual_injective

/-- Restriction of `octBilin` to a subspace `V` gives a surjective linear map `𝕆' →ₗ Dual V`. -/
private def octBilinRestrict (V : Submodule ℝ SplitOctonion) :
    SplitOctonion →ₗ[ℝ] Module.Dual ℝ V :=
  (V.subtype.dualMap).comp octBilinToDual

private lemma octBilinRestrict_surjective (V : Submodule ℝ SplitOctonion) :
    Function.Surjective (octBilinRestrict V) := by
  intro f
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
  let g : Module.Dual ℝ SplitOctonion := f.comp (Submodule.projectionOnto V W hW)
  obtain ⟨x, hx⟩ := octBilinToDual_surjective g
  refine ⟨x, ?_⟩
  ext v
  have hx' := LinearMap.congr_fun hx (v : SplitOctonion)
  change octBilinToDual x (v : SplitOctonion) = f v
  rw [hx']
  dsimp only [g, LinearMap.comp_apply]
  rw [Submodule.projectionOnto_apply_left hW v]

private lemma ker_octBilinRestrict (V : Submodule ℝ SplitOctonion) :
    LinearMap.ker (octBilinRestrict V) = octPerp V := by
  ext w
  simp only [LinearMap.mem_ker, octPerp, Submodule.mem_mk, AddSubmonoid.mem_mk,
    AddSubsemigroup.mem_mk, Set.mem_setOf_eq]
  constructor
  · intro hw v hv
    have := LinearMap.congr_fun hw ⟨v, hv⟩
    simpa [octBilinRestrict, octBilinToDual] using this
  · intro hw
    ext ⟨v, hv⟩
    simpa [octBilinRestrict, octBilinToDual] using hw v hv

private lemma finrank_octPerp_add (V : Submodule ℝ SplitOctonion) :
    Module.finrank ℝ (octPerp V) + Module.finrank ℝ V = 8 := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (octBilinRestrict V)
  rw [LinearMap.range_eq_top.mpr (octBilinRestrict_surjective V), finrank_top,
    Subspace.dual_finrank_eq, ker_octBilinRestrict, finrank_splitOctonion] at hrn
  omega

private lemma le_octPerp_of_isotropic (V : Submodule ℝ SplitOctonion)
    (hV : ∀ v ∈ V, octNorm v = 0) : V ≤ octPerp V := by
  intro w hw v hv
  have h1 := octNorm_add w v
  rw [hV (w + v) (V.add_mem hw hv), hV w hw, hV v hv] at h1
  linarith

private lemma finrank_le_four_of_isotropic (V : Submodule ℝ SplitOctonion)
    (hV : ∀ v ∈ V, octNorm v = 0) : Module.finrank ℝ V ≤ 4 := by
  have hle : Module.finrank ℝ V ≤ Module.finrank ℝ (octPerp V) :=
    Submodule.finrank_mono (le_octPerp_of_isotropic V hV)
  have hadd := finrank_octPerp_add V
  omega

/-- For any nonzero null `x`, `range (L x) = ker (L x̄)` and both have dimension `4`. -/
private lemma range_L_eq_ker_L_conj (x : SplitOctonion) (hx0 : x ≠ 0) (hxN : octNorm x = 0) :
    LinearMap.range (L x) = LinearMap.ker (L (octConj x)) ∧
      Module.finrank ℝ (LinearMap.range (L x)) = 4 := by
  have hle : LinearMap.range (L x) ≤ LinearMap.ker (L (octConj x)) := by
    rintro _ ⟨y, rfl⟩
    change octMul (octConj x) (octMul x y) = 0
    rw [octMul_conj_mul_left, hxN, zero_smul]
  have hiso_range : ∀ z ∈ LinearMap.range (L x), octNorm z = 0 := by
    rintro _ ⟨y, rfl⟩
    change octNorm (octMul x y) = 0
    rw [octNorm_mul, hxN, zero_mul]
  have hiso_ker : ∀ y ∈ LinearMap.ker (L x), octNorm y = 0 := by
    intro y hy
    change octMul x y = 0 at hy
    have h1 := octMul_mul_conj_right x y
    rw [hy, octMul_zero_left] at h1
    by_contra hN
    have : x = 0 := (smul_eq_zero.mp h1.symm).resolve_left hN
    exact hx0 this
  have hiso_range_conj : ∀ z ∈ LinearMap.range (L (octConj x)), octNorm z = 0 := by
    rintro _ ⟨y, rfl⟩
    change octNorm (octMul (octConj x) y) = 0
    rw [octNorm_mul, octNorm_conj, hxN, zero_mul]
  have hiso_ker_conj : ∀ y ∈ LinearMap.ker (L (octConj x)), octNorm y = 0 := by
    intro y hy
    change octMul (octConj x) y = 0 at hy
    have h1 := octMul_mul_conj_right (octConj x) y
    rw [hy, octMul_zero_left] at h1
    by_contra hN
    have : octConj x = 0 := (smul_eq_zero.mp h1.symm).resolve_left hN
    exact hx0 ((octConj_eq_zero_iff x).mp this)
  have h1 : Module.finrank ℝ (LinearMap.range (L x)) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_range
  have h2 : Module.finrank ℝ (LinearMap.ker (L x)) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_ker
  have h3 : Module.finrank ℝ (LinearMap.ker (L (octConj x))) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_ker_conj
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (L x)
  rw [finrank_splitOctonion] at hrn1
  have hdim_range : Module.finrank ℝ (LinearMap.range (L x)) = 4 := by omega
  have hdim_ker_conj : Module.finrank ℝ (LinearMap.ker (L (octConj x))) = 4 := by
    have h4 : Module.finrank ℝ (LinearMap.range (L x)) ≤
        Module.finrank ℝ (LinearMap.ker (L (octConj x))) := Submodule.finrank_mono hle
    omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by omega), hdim_range⟩

/-- For any nonzero null `x`, `range (R x) = ker (R x̄)` and both have dimension `4`. -/
private lemma range_R_eq_ker_R_conj (x : SplitOctonion) (hx0 : x ≠ 0) (hxN : octNorm x = 0) :
    LinearMap.range (R x) = LinearMap.ker (R (octConj x)) ∧
      Module.finrank ℝ (LinearMap.range (R x)) = 4 := by
  have hle : LinearMap.range (R x) ≤ LinearMap.ker (R (octConj x)) := by
    rintro _ ⟨y, rfl⟩
    change octMul (octMul y x) (octConj x) = 0
    rw [octMul_mul_conj_right, hxN, zero_smul]
  have hiso_range : ∀ z ∈ LinearMap.range (R x), octNorm z = 0 := by
    rintro _ ⟨y, rfl⟩
    change octNorm (octMul y x) = 0
    rw [octNorm_mul, hxN, mul_zero]
  have hiso_ker : ∀ y ∈ LinearMap.ker (R x), octNorm y = 0 := by
    intro y hy
    change octMul y x = 0 at hy
    have h1 := octMul_conj_mul_left y x
    rw [hy, octMul_zero_right] at h1
    by_contra hN
    have : x = 0 := (smul_eq_zero.mp h1.symm).resolve_left hN
    exact hx0 this
  have hiso_range_conj : ∀ z ∈ LinearMap.range (R (octConj x)), octNorm z = 0 := by
    rintro _ ⟨y, rfl⟩
    change octNorm (octMul y (octConj x)) = 0
    rw [octNorm_mul, octNorm_conj, hxN, mul_zero]
  have hiso_ker_conj : ∀ y ∈ LinearMap.ker (R (octConj x)), octNorm y = 0 := by
    intro y hy
    change octMul y (octConj x) = 0 at hy
    have h1 := octMul_conj_mul_left y (octConj x)
    rw [hy, octMul_zero_right] at h1
    by_contra hN
    have : octConj x = 0 := (smul_eq_zero.mp h1.symm).resolve_left hN
    exact hx0 ((octConj_eq_zero_iff x).mp this)
  have h1 : Module.finrank ℝ (LinearMap.range (R x)) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_range
  have h2 : Module.finrank ℝ (LinearMap.ker (R x)) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_ker
  have h3 : Module.finrank ℝ (LinearMap.ker (R (octConj x))) ≤ 4 :=
    finrank_le_four_of_isotropic _ hiso_ker_conj
  have hrn1 := LinearMap.finrank_range_add_finrank_ker (R x)
  rw [finrank_splitOctonion] at hrn1
  have hdim_range : Module.finrank ℝ (LinearMap.range (R x)) = 4 := by omega
  have hdim_ker_conj : Module.finrank ℝ (LinearMap.ker (R (octConj x))) = 4 := by
    have h4 : Module.finrank ℝ (LinearMap.range (R x)) ≤
        Module.finrank ℝ (LinearMap.ker (R (octConj x))) := Submodule.finrank_mono hle
    omega
  exact ⟨Submodule.eq_of_le_of_finrank_eq hle (by omega), hdim_range⟩

/-- Given a linearly independent family `v : Fin r → SplitOctonion` spanning a totally isotropic
subspace `V`, there exists a totally isotropic dual family `u : Fin r → SplitOctonion`
satisfying `octBilin (u i) (v j) = δ_{ij}` and `octBilin (u i) (u j) = 0`. -/
private lemma exists_dual_isotropic {r : ℕ} (V : Submodule ℝ SplitOctonion)
    (hV : ∀ v ∈ V, octNorm v = 0) (b : Module.Basis (Fin r) ℝ V) :
    ∃ u : Fin r → SplitOctonion,
      (∀ i j, octBilin (u i) (b j : SplitOctonion) = if i = j then 1 else 0) ∧
      (∀ i j, octBilin (u i) (u j) = 0) := by
  have hV_perp : ∀ x ∈ V, ∀ y ∈ V, octBilin x y = 0 := fun x hx y hy =>
    le_octPerp_of_isotropic V hV hx y hy
  -- Pick raw dual vectors w_i via surjectivity of octBilinRestrict V
  have hw_ex : ∀ i : Fin r, ∃ w : SplitOctonion,
      ∀ j : Fin r, octBilin w (b j : SplitOctonion) = if i = j then 1 else 0 := by
    intro i
    obtain ⟨w, hw⟩ := octBilinRestrict_surjective V (b.coord i)
    refine ⟨w, fun j => ?_⟩
    have := LinearMap.congr_fun hw (b j)
    simpa [octBilinRestrict, octBilinToDual, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, eq_comm] using this
  choose w hw using hw_ex
  let u : Fin r → SplitOctonion := fun i =>
    w i - (1 / 2 : ℝ) • ∑ k : Fin r, octBilin (w i) (w k) • (b k : SplitOctonion)
  refine ⟨u, ?_, ?_⟩
  · intro i j
    simp only [u, octBilin_sub_left, octBilin_smul_left, octBilin_sum_left]
    have hzero : ∑ k : Fin r, octBilin (w i) (w k) *
        octBilin (b k : SplitOctonion) (b j : SplitOctonion) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hV_perp _ (b k).2 _ (b j).2, mul_zero]
    rw [hzero, mul_zero, sub_zero, hw i j]
  · intro i j
    have h1 : octBilin (u i) (w j) = (1 / 2 : ℝ) * octBilin (w i) (w j) := by
      simp only [u, octBilin_sub_left, octBilin_smul_left, octBilin_sum_left]
      have hsum : ∑ k : Fin r, octBilin (w i) (w k) *
          octBilin (b k : SplitOctonion) (w j) = octBilin (w i) (w j) := by
        have hterm : ∀ k : Fin r, octBilin (w i) (w k) *
            octBilin (b k : SplitOctonion) (w j) =
            if j = k then octBilin (w i) (w j) else 0 := by
          intro k
          rw [octBilin_symm (b k : SplitOctonion) (w j), hw j k]
          split_ifs with hjk
          · subst hjk; ring
          · ring
        simp [hterm]
      rw [hsum]; ring
    have h2 : octBilin (u i) (∑ k : Fin r, octBilin (w j) (w k) • (b k : SplitOctonion)) =
        octBilin (w j) (w i) := by
      rw [octBilin_sum_right]
      have hterm : ∀ k : Fin r, octBilin (u i) (octBilin (w j) (w k) • (b k : SplitOctonion)) =
          if i = k then octBilin (w j) (w i) else 0 := by
        intro k
        rw [octBilin_smul_right]
        have hu_bk : octBilin (u i) (b k : SplitOctonion) = if i = k then 1 else 0 := by
          simp only [u, octBilin_sub_left, octBilin_smul_left, octBilin_sum_left]
          have hz : ∑ m : Fin r, octBilin (w i) (w m) *
              octBilin (b m : SplitOctonion) (b k : SplitOctonion) = 0 :=
            Finset.sum_eq_zero fun m _ => by rw [hV_perp _ (b m).2 _ (b k).2, mul_zero]
          rw [hz, mul_zero, sub_zero, hw i k]
        rw [hu_bk]
        split_ifs with hik
        · subst hik; ring
        · ring
      simp [hterm]
    have hu_j : octBilin (u i) (u j) = octBilin (u i) (w j) -
        (1 / 2 : ℝ) * octBilin (u i) (∑ k : Fin r, octBilin (w j) (w k) • (b k : SplitOctonion)) := by
      rw [octBilin_symm (u i) (u j), octBilin_sub_left, octBilin_smul_left,
        octBilin_symm (w j), octBilin_symm _ (u i)]
    rw [hu_j, h1, h2, octBilin_symm (w j) (w i)]
    ring

/-- The standard `4`-dimensional totally isotropic subspace `Q = {(0, 0, v, b)}`. -/
private def stdIsoQ : Submodule ℝ SplitOctonion where
  carrier := { x | x.1 = 0 ∧ x.2.1 = 0 }
  add_mem' := fun {x y} hx hy => ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  zero_mem' := ⟨rfl, rfl⟩
  smul_mem' := fun c {x} hx => ⟨by simp [hx.1], by simp [hx.2]⟩

private lemma finrank_stdIsoQ : Module.finrank ℝ stdIsoQ = 4 := by
  let e : ((Fin 3 → ℝ) × ℝ) ≃ₗ[ℝ] stdIsoQ :=
    { toFun := fun p => ⟨(0, 0, p.1, p.2), ⟨rfl, rfl⟩⟩
      map_add' := fun _ _ => by apply Subtype.ext; ext <;> simp
      map_smul' := fun _ _ => by apply Subtype.ext; ext <;> simp
      invFun := fun x => (x.1.2.2.1, x.1.2.2.2)
      left_inv := fun _ => rfl
      right_inv := fun ⟨⟨a, u, v, b⟩, ha, hu⟩ => by
        apply Subtype.ext
        exact Prod.ext ha.symm (Prod.ext hu.symm rfl) }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_self]

/-- Every maximal totally isotropic subspace `V ⊆ 𝕆'` has dimension `4`. -/
private lemma finrank_eq_four_of_max (V : Submodule ℝ SplitOctonion)
    (hmax : IsMaxTotallyIsotropic V) : Module.finrank ℝ V = 4 := by
  have hle : Module.finrank ℝ V ≤ 4 := finrank_le_four_of_isotropic V hmax.1
  by_contra hne
  set r := Module.finrank ℝ V with hr_def
  have hr_lt : r < 4 := by omega
  let b := Module.finBasis ℝ V
  obtain ⟨u, huv, huu⟩ := exists_dual_isotropic V hmax.1 b
  have hvv : ∀ i j : Fin r, octBilin (b i : SplitOctonion) (b j : SplitOctonion) = 0 :=
    fun i j => le_octPerp_of_isotropic V hmax.1 (b i).2 _ (b j).2
  let H : Submodule ℝ SplitOctonion :=
    V ⊔ Submodule.span ℝ (Set.range u)
  let W : Submodule ℝ SplitOctonion := octPerp H
  have hV_le_H : V ≤ H := le_sup_left
  have hW_le_Vperp : W ≤ octPerp V := fun w hw v hv => hw v (hV_le_H hv)
  -- Disjoint H W
  have hdisj : Disjoint H W := by
    rw [Submodule.disjoint_def]
    intro x hxH hxW
    rcases Submodule.mem_sup.mp hxH with ⟨v, hv, y, hy, rfl⟩
    rw [Submodule.mem_span_range_iff_exists_fun] at hy
    rcases hy with ⟨c, rfl⟩
    have hv_rep : v = ∑ i : Fin r, (b.repr ⟨v, hv⟩ i) • (b i : SplitOctonion) := by
      have hsr := congr_arg Subtype.val (b.sum_repr ⟨v, hv⟩)
      simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hsr
      exact hsr.symm
    have hc0 : ∀ j : Fin r, c j = 0 := by
      intro j
      have h0 : octBilin (v + ∑ i : Fin r, c i • u i) (b j : SplitOctonion) = 0 :=
        hxW (b j : SplitOctonion) (hV_le_H (b j).2)
      rw [octBilin_add_left, le_octPerp_of_isotropic V hmax.1 hv _ (b j).2, zero_add,
        octBilin_sum_left] at h0
      have hsum : ∑ i : Fin r, octBilin (c i • u i) (b j : SplitOctonion) = c j := by
        have ht : ∀ i, octBilin (c i • u i) (b j : SplitOctonion) = if i = j then c j else 0 := by
          intro i; rw [octBilin_smul_left, huv i j]
          split_ifs with hij
          · subst hij; ring
          · ring
        simp [ht]
      rwa [hsum] at h0
    have hy0 : ∑ i : Fin r, c i • u i = 0 := Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
    rw [hy0, add_zero] at hxW ⊢
    have ha0 : ∀ j : Fin r, b.repr ⟨v, hv⟩ j = 0 := by
      intro j
      have h0 : octBilin v (u j) = 0 :=
        hxW (u j) (Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩))
      rw [hv_rep, octBilin_sum_left] at h0
      have hsum : ∑ i : Fin r, octBilin (b.repr ⟨v, hv⟩ i • (b i : SplitOctonion)) (u j) =
          b.repr ⟨v, hv⟩ j := by
        have ht : ∀ i, octBilin (b.repr ⟨v, hv⟩ i • (b i : SplitOctonion)) (u j) =
            if j = i then b.repr ⟨v, hv⟩ j else 0 := by
          intro i; rw [octBilin_smul_left, octBilin_symm, huv j i]
          split_ifs with hji
          · subst hji; ring
          · ring
        simp [ht]
      rwa [hsum] at h0
    rw [hv_rep]
    exact Finset.sum_eq_zero fun i _ => by rw [ha0 i, zero_smul]
  have hfinH : Module.finrank ℝ H ≤ 2 * r := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq V (Submodule.span ℝ (Set.range u))
    have h2 : Module.finrank ℝ (Submodule.span ℝ (Set.range u)) ≤ r := by
      have hcard := finrank_span_le_card (R := ℝ) (Set.range u)
      have hle_r : (Set.range u).toFinset.card ≤ r := by
        calc (Set.range u).toFinset.card = (Finset.univ.image u).card := by
              congr 1; ext x; simp
          _ ≤ Finset.univ.card := Finset.card_image_le
          _ = r := Fintype.card_fin r
      exact le_trans (by simpa using hcard) hle_r
    have hH_eq : H = V ⊔ Submodule.span ℝ (Set.range u) := rfl
    rw [← hH_eq] at h1
    omega
  have hfinW : 8 - 2 * r ≤ Module.finrank ℝ W := by
    have hadd : Module.finrank ℝ W + Module.finrank ℝ H = 8 := finrank_octPerp_add H
    omega
  -- Show W contains a nonzero isotropic vector z
  have hz_ex : ∃ z ∈ W, z ≠ 0 ∧ octNorm z = 0 := by
    by_contra hno
    push Not at hno
    -- Helper: if ∃ z1 > 0 and ∃ z2 < 0 in W, quadratic root gives nonzero isotropic vector in W
    have hsame_sign : (∀ z ∈ W, z ≠ 0 → 0 < octNorm z) ∨ (∀ z ∈ W, z ≠ 0 → octNorm z < 0) := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨⟨z₁, hz₁W, hz₁0, hz₁le⟩, ⟨z₂, hz₂W, hz₂0, hz₂ge⟩⟩
      have hz₁neg : octNorm z₁ < 0 := lt_of_le_of_ne hz₁le (hno z₁ hz₁W hz₁0)
      have hz₂pos : 0 < octNorm z₂ := lt_of_le_of_ne hz₂ge (Ne.symm (hno z₂ hz₂W hz₂0))
      let D : ℝ := (octBilin z₂ z₁) ^ 2 - 4 * octNorm z₂ * octNorm z₁
      have hDpos : 0 < D := by dsimp only [D]; nlinarith [sq_nonneg (octBilin z₂ z₁)]
      let t : ℝ := (-octBilin z₂ z₁ + Real.sqrt D) / (2 * octNorm z₁)
      let z : SplitOctonion := z₂ + t • z₁
      have hzW : z ∈ W := W.add_mem hz₂W (W.smul_mem t hz₁W)
      have hzN : octNorm z = 0 := by
        rw [octNorm_add, octNorm_smul, octBilin_smul_right]
        have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt (le_of_lt hDpos)
        have hne1 : (2 : ℝ) * octNorm z₁ ≠ 0 := by linarith
        have ht : 2 * octNorm z₁ * t = -octBilin z₂ z₁ + Real.sqrt D :=
          mul_div_cancel₀ _ hne1
        have h4 : 4 * octNorm z₁ * (octNorm z₂ + t ^ 2 * octNorm z₁ + t * octBilin z₂ z₁) = 0 := by
          calc 4 * octNorm z₁ * (octNorm z₂ + t ^ 2 * octNorm z₁ + t * octBilin z₂ z₁)
              = 4 * octNorm z₁ * octNorm z₂ + (2 * octNorm z₁ * t) ^ 2 +
                  2 * (2 * octNorm z₁ * t) * octBilin z₂ z₁ := by ring
            _ = 4 * octNorm z₁ * octNorm z₂ + (-octBilin z₂ z₁ + Real.sqrt D) ^ 2 +
                  2 * (-octBilin z₂ z₁ + Real.sqrt D) * octBilin z₂ z₁ := by rw [ht]
            _ = 4 * octNorm z₁ * octNorm z₂ + Real.sqrt D ^ 2 - (octBilin z₂ z₁) ^ 2 := by ring
            _ = 0 := by rw [hsq]; dsimp only [D]; ring
        have h4ne : (4 : ℝ) * octNorm z₁ ≠ 0 := by linarith
        exact (mul_eq_zero.mp h4).resolve_left h4ne
      have hz0 : z ≠ 0 := by
        intro hz
        have : z₂ = (-t) • z₁ := by
          calc z₂ = z₂ + t • z₁ - t • z₁ := by abel
            _ = 0 - t • z₁ := by rw [show z₂ + t • z₁ = z from rfl, hz]
            _ = (-t) • z₁ := by simp
        have hN2 : octNorm z₂ = (-t) ^ 2 * octNorm z₁ := by rw [this, octNorm_smul]
        nlinarith [sq_nonneg (-t)]
      exact hno z hzW hz0 hzN
    -- In either sign case, build a (8 - r >= 5)-dim definite subspace and intersect with stdIsoQ
    rcases hsame_sign with hpos | hneg
    · -- Positive definite case: Hplus = span (v_i + u_i)
      let e : Fin r → SplitOctonion := fun i => (b i : SplitOctonion) + u i
      have heH : ∀ i, e i ∈ H := fun i =>
        H.add_mem (hV_le_H (b i).2) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
      have he_bilin : ∀ i j, octBilin (e i) (e j) = if i = j then 2 else 0 := by
        intro i j
        simp only [e, octBilin_add_left, octBilin_add_right, hvv i j, huu i j, huv i j,
          octBilin_symm (b i : SplitOctonion) (u j), huv j i]
        by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
      have he_lin : LinearIndependent ℝ e := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : octBilin (∑ i, g i • e i) (e j) = 0 := by rw [hg, octBilin_zero_left]
        rw [octBilin_sum_left] at h0
        have hsum : ∑ i, octBilin (g i • e i) (e j) = 2 * g j := by
          have ht : ∀ i, octBilin (g i • e i) (e j) = if i = j then 2 * g j else 0 := by
            intro i; rw [octBilin_smul_left, he_bilin i j]
            split_ifs with hij
            · subst hij; ring
            · ring
          simp [ht]
        linarith
      let Hp : Submodule ℝ SplitOctonion := Submodule.span ℝ (Set.range e)
      have hHp_le_H : Hp ≤ H := Submodule.span_le.mpr (Set.range_subset_iff.mpr heH)
      have hdisj_HpW : Disjoint Hp W := hdisj.mono_left hHp_le_H
      have hfinHp : Module.finrank ℝ Hp = r := by
        rw [finrank_span_eq_card he_lin, Fintype.card_fin]
      have hfinSup : 5 ≤ Module.finrank ℝ ↥(Hp ⊔ W) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq Hp W
        rw [hdisj_HpW.eq_bot, finrank_bot, add_zero, hfinHp] at h1
        omega
      have hinf_pos : 0 < Module.finrank ℝ ↥((Hp ⊔ W) ⊓ stdIsoQ) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Hp ⊔ W) stdIsoQ
        have h2 : Module.finrank ℝ ↥((Hp ⊔ W) ⊔ stdIsoQ) ≤ 8 := by
          simpa [finrank_splitOctonion] using Submodule.finrank_le ((Hp ⊔ W) ⊔ stdIsoQ)
        rw [finrank_stdIsoQ] at h1
        omega
      have hnt : Nontrivial ↥((Hp ⊔ W) ⊓ stdIsoQ) := Module.nontrivial_of_finrank_pos hinf_pos
      obtain ⟨⟨q, hqHW, hqQ⟩, hqne⟩ := exists_ne (0 : ↥((Hp ⊔ W) ⊓ stdIsoQ))
      have hq0 : q ≠ 0 := fun h => hqne (Subtype.ext h)
      have hqN : octNorm q = 0 := by
        simp only [octNorm, dot3, hqQ.1, hqQ.2, Pi.zero_apply]; ring
      rcases Submodule.mem_sup.mp hqHW with ⟨hp, hhp, w, hwW, hqeq⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hhp
      rcases hhp with ⟨c, rfl⟩
      have hnorm_c : octNorm (∑ i, c i • e i) = ∑ i, (c i) ^ 2 := by
        have h2 : 2 * octNorm (∑ i, c i • e i) = 2 * ∑ i, (c i) ^ 2 := by
          rw [← octBilin_self, octBilin_sum_left]
          calc ∑ i, octBilin (c i • e i) (∑ j, c j • e j)
              = ∑ i, ∑ j, c i * (c j * octBilin (e i) (e j)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [octBilin_smul_left, octBilin_sum_right, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [octBilin_smul_right]
            _ = ∑ i, 2 * (c i) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have ht : ∀ j, c i * (c j * octBilin (e i) (e j)) =
                      if i = j then 2 * (c i) ^ 2 else 0 := by
                    intro j; rw [he_bilin i j]
                    split_ifs with hij
                    · subst hij; ring
                    · ring
                  simp [ht]
            _ = 2 * ∑ i, (c i) ^ 2 := by rw [Finset.mul_sum]
        linarith
      have hcross : octBilin (∑ i, c i • e i) w = 0 := by
        rw [octBilin_symm]
        exact hwW _ (H.sum_mem fun i _ => H.smul_mem (c i) (heH i))
      have hqNorm_pos : octNorm q = (∑ i, (c i) ^ 2) + octNorm w := by
        rw [← hqeq, octNorm_add, hnorm_c, hcross, add_zero]
      have hsum_nn : 0 ≤ ∑ i, (c i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
      have hw_nn : 0 ≤ octNorm w := by
        by_cases hw0 : w = 0
        · rw [hw0]; simp [octNorm, dot3]
        · exact le_of_lt (hpos w hwW hw0)
      have hsum0 : ∑ i, (c i) ^ 2 = 0 := by linarith
      have hwN0 : octNorm w = 0 := by linarith
      have hw0 : w = 0 := by
        by_contra h
        exact ne_of_gt (hpos w hwW h) hwN0
      have hc0 : ∀ i, c i = 0 := by
        intro i
        have hsq : (c i) ^ 2 = 0 := by
          have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum0 i
            (Finset.mem_univ i)
          exact this
        exact sq_eq_zero_iff.mp hsq
      have : q = 0 := by
        rw [← hqeq, hw0, add_zero]
        exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
      exact hq0 this
    · -- Negative definite case: Hminus = span (v_i - u_i)
      let e : Fin r → SplitOctonion := fun i => (b i : SplitOctonion) - u i
      have heH : ∀ i, e i ∈ H := fun i =>
        H.sub_mem (hV_le_H (b i).2) (Submodule.mem_sup_right (Submodule.subset_span ⟨i, rfl⟩))
      have he_bilin : ∀ i j, octBilin (e i) (e j) = if i = j then -2 else 0 := by
        intro i j
        have hsub : octBilin (e i) (e j) =
            octBilin (b i : SplitOctonion) (b j : SplitOctonion) -
            octBilin (b i : SplitOctonion) (u j) -
            octBilin (u i) (b j : SplitOctonion) + octBilin (u i) (u j) := by
          dsimp only [e]
          rw [octBilin_sub_left, octBilin_symm _ (_ - _), octBilin_sub_left,
            octBilin_symm _ (_ - _), octBilin_sub_left]
          rw [octBilin_symm (b j : SplitOctonion), octBilin_symm (u j),
            octBilin_symm (b j : SplitOctonion), octBilin_symm (u j)]
          ring
        rw [hsub, hvv i j, huu i j, octBilin_symm (b i : SplitOctonion) (u j), huv j i, huv i j]
        by_cases hij : i = j <;> simp [hij, eq_comm] <;> ring
      have he_lin : LinearIndependent ℝ e := by
        rw [Fintype.linearIndependent_iff]
        intro g hg j
        have h0 : octBilin (∑ i, g i • e i) (e j) = 0 := by rw [hg, octBilin_zero_left]
        rw [octBilin_sum_left] at h0
        have hsum : ∑ i, octBilin (g i • e i) (e j) = -2 * g j := by
          have ht : ∀ i, octBilin (g i • e i) (e j) = if i = j then -2 * g j else 0 := by
            intro i; rw [octBilin_smul_left, he_bilin i j]
            split_ifs with hij
            · subst hij; ring
            · ring
          simp [ht]
        linarith
      let Hm : Submodule ℝ SplitOctonion := Submodule.span ℝ (Set.range e)
      have hHm_le_H : Hm ≤ H := Submodule.span_le.mpr (Set.range_subset_iff.mpr heH)
      have hdisj_HmW : Disjoint Hm W := hdisj.mono_left hHm_le_H
      have hfinHm : Module.finrank ℝ Hm = r := by
        rw [finrank_span_eq_card he_lin, Fintype.card_fin]
      have hfinSup : 5 ≤ Module.finrank ℝ ↥(Hm ⊔ W) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq Hm W
        rw [hdisj_HmW.eq_bot, finrank_bot, add_zero, hfinHm] at h1
        omega
      have hinf_pos : 0 < Module.finrank ℝ ↥((Hm ⊔ W) ⊓ stdIsoQ) := by
        have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Hm ⊔ W) stdIsoQ
        have h2 : Module.finrank ℝ ↥((Hm ⊔ W) ⊔ stdIsoQ) ≤ 8 := by
          simpa [finrank_splitOctonion] using Submodule.finrank_le ((Hm ⊔ W) ⊔ stdIsoQ)
        rw [finrank_stdIsoQ] at h1
        omega
      have hnt : Nontrivial ↥((Hm ⊔ W) ⊓ stdIsoQ) := Module.nontrivial_of_finrank_pos hinf_pos
      obtain ⟨⟨q, hqHW, hqQ⟩, hqne⟩ := exists_ne (0 : ↥((Hm ⊔ W) ⊓ stdIsoQ))
      have hq0 : q ≠ 0 := fun h => hqne (Subtype.ext h)
      have hqN : octNorm q = 0 := by
        simp only [octNorm, dot3, hqQ.1, hqQ.2, Pi.zero_apply]; ring
      rcases Submodule.mem_sup.mp hqHW with ⟨hp, hhp, w, hwW, hqeq⟩
      rw [Submodule.mem_span_range_iff_exists_fun] at hhp
      rcases hhp with ⟨c, rfl⟩
      have hnorm_c : octNorm (∑ i, c i • e i) = -∑ i, (c i) ^ 2 := by
        have h2 : 2 * octNorm (∑ i, c i • e i) = -2 * ∑ i, (c i) ^ 2 := by
          rw [← octBilin_self, octBilin_sum_left]
          calc ∑ i, octBilin (c i • e i) (∑ j, c j • e j)
              = ∑ i, ∑ j, c i * (c j * octBilin (e i) (e j)) := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  rw [octBilin_smul_left, octBilin_sum_right, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun j _ => by rw [octBilin_smul_right]
            _ = ∑ i, -2 * (c i) ^ 2 := by
                  refine Finset.sum_congr rfl fun i _ => ?_
                  have ht : ∀ j, c i * (c j * octBilin (e i) (e j)) =
                      if i = j then -2 * (c i) ^ 2 else 0 := by
                    intro j; rw [he_bilin i j]
                    split_ifs with hij
                    · subst hij; ring
                    · ring
                  simp [ht]
            _ = -2 * ∑ i, (c i) ^ 2 := by rw [Finset.mul_sum]
        linarith
      have hcross : octBilin (∑ i, c i • e i) w = 0 := by
        rw [octBilin_symm]
        exact hwW _ (H.sum_mem fun i _ => H.smul_mem (c i) (heH i))
      have hqNorm_neg : octNorm q = -(∑ i, (c i) ^ 2) + octNorm w := by
        rw [← hqeq, octNorm_add, hnorm_c, hcross, add_zero]
      have hsum_nn : 0 ≤ ∑ i, (c i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (c i)
      have hw_np : octNorm w ≤ 0 := by
        by_cases hw0 : w = 0
        · rw [hw0]; simp [octNorm, dot3]
        · exact le_of_lt (hneg w hwW hw0)
      have hsum0 : ∑ i, (c i) ^ 2 = 0 := by linarith
      have hwN0 : octNorm w = 0 := by linarith
      have hw0 : w = 0 := by
        by_contra h
        exact ne_of_lt (hneg w hwW h) hwN0
      have hc0 : ∀ i, c i = 0 := by
        intro i
        have hsq : (c i) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (c j))).mp hsum0 i
            (Finset.mem_univ i)
        exact sq_eq_zero_iff.mp hsq
      have : q = 0 := by
        rw [← hqeq, hw0, add_zero]
        exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_smul]
      exact hq0 this
  -- Extend V by z ∈ W, contradicting maximality of V
  obtain ⟨z, hzW, hz0, hzN⟩ := hz_ex
  have hz_notV : z ∉ V := fun hzV =>
    hz0 (Submodule.disjoint_def.mp hdisj z (hV_le_H hzV) hzW)
  let V' : Submodule ℝ SplitOctonion := V ⊔ Submodule.span ℝ {z}
  have hV'_iso : ∀ x ∈ V', octNorm x = 0 := by
    intro x hx
    rcases Submodule.mem_sup.mp hx with ⟨v, hv, y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨c, rfl⟩
    rw [octNorm_add, hmax.1 v hv, octNorm_smul, hzN, mul_zero, add_zero, octBilin_smul_right,
      octBilin_symm, hW_le_Vperp hzW v hv, mul_zero, add_zero]
  have hV'_eq : V' = V := hmax.2 V' le_sup_left hV'_iso
  have : z ∈ V := by
    rw [← hV'_eq]
    exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton z))
  exact hz_notV this

end BilinearGeometry

section CliffordExistence

/-- The Clifford endomorphism `γ(a)(p, q) = (a * q, ā * p)` on `𝕆' × 𝕆'`. -/
private def gammaEnd (a : SplitOctonion) :
    Module.End ℝ (SplitOctonion × SplitOctonion) where
  toFun pq := (octMul a pq.2, octMul (octConj a) pq.1)
  map_add' pq₁ pq₂ := Prod.ext (octMul_add_right a pq₁.2 pq₂.2)
    (octMul_add_right (octConj a) pq₁.1 pq₂.1)
  map_smul' c pq := Prod.ext (by simpa using octMul_smul_right c a pq.2)
    (by simpa using octMul_smul_right c (octConj a) pq.1)

private lemma gammaEnd_anticomm (a b : SplitOctonion) :
    gammaEnd a * gammaEnd b + gammaEnd b * gammaEnd a = octBilin a b • (1 : Module.End ℝ _) := by
  apply LinearMap.ext
  rintro ⟨p, q⟩
  refine Prod.ext ?_ ?_
  · change octMul a (octMul (octConj b) p) + octMul b (octMul (octConj a) p) =
      octBilin a b • p
    exact polar_left₂ a b p
  · change octMul (octConj a) (octMul b q) + octMul (octConj b) (octMul a q) =
      octBilin a b • q
    exact polar_left₁ a b q

private lemma gammaEnd_sq (a : SplitOctonion) :
    gammaEnd a * gammaEnd a = octNorm a • (1 : Module.End ℝ _) := by
  apply LinearMap.ext
  rintro ⟨p, q⟩
  refine Prod.ext ?_ ?_
  · change octMul a (octMul (octConj a) p) = octNorm a • p
    exact octMul_mul_conj_left a p
  · change octMul (octConj a) (octMul a q) = octNorm a • q
    exact octMul_conj_mul_left a q

/-- For any `4`-dimensional totally isotropic subspace `V`, there exists a nonzero null `x`
with `(V : Set 𝕆') = leftMulSet x` or `(V : Set 𝕆') = rightMulSet x`. -/
private lemma exists_generator (V : Submodule ℝ SplitOctonion)
    (hV : ∀ v ∈ V, octNorm v = 0) (hdim : Module.finrank ℝ V = 4) :
    ∃ x : SplitOctonion, x ≠ 0 ∧ octNorm x = 0 ∧
      ((V : Set SplitOctonion) = leftMulSet x ∨ (V : Set SplitOctonion) = rightMulSet x) := by
  let b : Module.Basis (Fin 4) ℝ V :=
    (Module.finBasis ℝ V).reindex (finCongr hdim)
  obtain ⟨u, huv, huu⟩ := exists_dual_isotropic V hV b
  let v : Fin 4 → SplitOctonion := fun i => (b i : SplitOctonion)
  have hvv : ∀ i j : Fin 4, octBilin (v i) (v j) = 0 :=
    fun i j => le_octPerp_of_isotropic V hV (b i).2 _ (b j).2
  have hvN : ∀ i : Fin 4, octNorm (v i) = 0 := fun i => hV _ (b i).2
  have huN : ∀ i : Fin 4, octNorm (u i) = 0 := fun i => by
    have := octBilin_self (u i); rw [huu i i] at this; linarith
  -- Clifford relations on gV i = gammaEnd (v i) and gU i = gammaEnd (u i)
  let gV : Fin 4 → Module.End ℝ (SplitOctonion × SplitOctonion) := fun i => gammaEnd (v i)
  let gU : Fin 4 → Module.End ℝ (SplitOctonion × SplitOctonion) := fun i => gammaEnd (u i)
  have hVV : ∀ i j, gV i * gV j = -(gV j * gV i) := fun i j => by
    have h := gammaEnd_anticomm (v i) (v j)
    rw [hvv i j, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hUU : ∀ i j, gU i * gU j = -(gU j * gU i) := fun i j => by
    have h := gammaEnd_anticomm (u i) (u j)
    rw [huu i j, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hUV_ne : ∀ i j, i ≠ j → gU i * gV j = -(gV j * gU i) := fun i j hij => by
    have h := gammaEnd_anticomm (u i) (v j)
    rw [huv i j, if_neg hij, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hVU_ne : ∀ i j, i ≠ j → gV i * gU j = -(gU j * gV i) := fun i j hij => by
    have h := gammaEnd_anticomm (v i) (u j)
    rw [octBilin_symm, huv j i, if_neg hij.symm, zero_smul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hUV_eq : ∀ i, gU i * gV i + gV i * gU i = 1 := fun i => by
    have h := gammaEnd_anticomm (u i) (v i)
    rw [huv i i, if_pos rfl, one_smul] at h
    exact h
  have hVsq : ∀ i, gV i * gV i = 0 := fun i => by
    simpa [hvN i] using gammaEnd_sq (v i)
  have hUsq : ∀ i, gU i * gU i = 0 := fun i => by
    simpa [huN i] using gammaEnd_sq (u i)
  -- Projections E i = gU i * gV i and F i = gV i * gU i
  let E : Fin 4 → Module.End ℝ (SplitOctonion × SplitOctonion) := fun i => gU i * gV i
  let F : Fin 4 → Module.End ℝ (SplitOctonion × SplitOctonion) := fun i => gV i * gU i
  have hF_conj : ∀ i, F i = gV i * E i * gU i := fun i => by
    have h1 : gV i * gU i * gV i = gV i := by
      have h2 := congr_arg (· * gV i) (hUV_eq i)
      simp only [add_mul, one_mul, mul_assoc, hVsq i, mul_zero, zero_add] at h2
      simpa [mul_assoc] using h2
    calc F i = gV i * gU i := rfl
      _ = (gV i * gU i * gV i) * gU i := by rw [h1]
      _ = gV i * E i * gU i := by simp [E, mul_assoc]
  have end_neg_mul : ∀ a b : Module.End ℝ (SplitOctonion × SplitOctonion), (-a) * b = -(a * b) :=
    fun a b => neg_mul a b
  have end_mul_neg : ∀ a b : Module.End ℝ (SplitOctonion × SplitOctonion), a * (-b) = -(a * b) :=
    fun a b => mul_neg a b
  have hgV_comm_E : ∀ i j, i ≠ j → gV i * E j = E j * gV i := fun i j hij => by
    calc gV i * (gU j * gV j) = (gV i * gU j) * gV j := by rw [mul_assoc]
      _ = -(gU j * gV i) * gV j := by rw [hVU_ne i j hij]
      _ = -gU j * (gV i * gV j) := by simp only [mul_assoc, end_neg_mul]
      _ = -gU j * -(gV j * gV i) := by rw [hVV i j]
      _ = gU j * gV j * gV i := by simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
  have hgU_comm_E : ∀ i j, i ≠ j → gU i * E j = E j * gU i := fun i j hij => by
    calc gU i * (gU j * gV j) = (gU i * gU j) * gV j := by rw [mul_assoc]
      _ = -(gU j * gU i) * gV j := by rw [hUU i j]
      _ = -gU j * (gU i * gV j) := by simp only [mul_assoc, end_neg_mul]
      _ = -gU j * -(gV j * gU i) := by rw [hUV_ne i j hij]
      _ = gU j * gV j * gU i := by simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
  -- Prove gV 0 * gV 1 * gV 2 * gV 3 ≠ 0
  have hprod_ne : gV 0 * gV 1 * gV 2 * gV 3 ≠ 0 := by
    intro hP
    -- First show E 0 * E 1 * E 2 * E 3 = 0 by pulling gU's left and gV's right
    have hE0123 : E 0 * E 1 * E 2 * E 3 = 0 := by
      have hswap : E 0 * E 1 * E 2 * E 3 =
          (gU 0 * gU 1 * gU 2 * gU 3) * (gV 0 * gV 1 * gV 2 * gV 3) := by
        dsimp only [E]
        calc gU 0 * gV 0 * (gU 1 * gV 1) * (gU 2 * gV 2) * (gU 3 * gV 3)
            = gU 0 * (gV 0 * gU 1) * gV 1 * gU 2 * gV 2 * gU 3 * gV 3 := by simp only [mul_assoc]
          _ = -(gU 0 * gU 1 * gV 0 * (gV 1 * gU 2) * gV 2 * gU 3 * gV 3) := by
                rw [hVU_ne 0 1 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg]
          _ = gU 0 * gU 1 * (gV 0 * gU 2) * gV 1 * gV 2 * gU 3 * gV 3 := by
                rw [hVU_ne 1 2 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
          _ = -(gU 0 * gU 1 * gU 2 * gV 0 * gV 1 * (gV 2 * gU 3) * gV 3) := by
                rw [hVU_ne 0 2 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg]
          _ = gU 0 * gU 1 * gU 2 * gV 0 * (gV 1 * gU 3) * gV 2 * gV 3 := by
                rw [hVU_ne 2 3 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
          _ = -(gU 0 * gU 1 * gU 2 * (gV 0 * gU 3) * gV 1 * gV 2 * gV 3) := by
                rw [hVU_ne 1 3 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg]
          _ = (gU 0 * gU 1 * gU 2 * gU 3) * (gV 0 * gV 1 * gV 2 * gV 3) := by
                rw [hVU_ne 0 3 (by decide)]; simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
      rw [hswap, hP, mul_zero]
    -- Step-by-step elimination using E i + F i = 1 and F i = gV i * E i * gU i
    have hkill : ∀ (i : Fin 4) (X : Module.End ℝ (SplitOctonion × SplitOctonion)),
        gU i * X = X * gU i → E i * X = 0 → X = 0 := fun i X hcomm hEX => by
      have hFX : F i * X = 0 := by
        rw [hF_conj i, mul_assoc, mul_assoc, hcomm]
        calc gV i * (E i * (X * gU i)) = gV i * ((E i * X) * gU i) := by simp only [mul_assoc]
          _ = 0 := by rw [hEX, zero_mul, mul_zero]
      have h1 : (E i + F i) * X = 0 := by rw [add_mul, hEX, hFX, add_zero]
      rwa [hUV_eq i, one_mul] at h1
    have hE123 : E 1 * E 2 * E 3 = 0 := by
      refine hkill 0 (E 1 * E 2 * E 3) ?_ (by simpa [mul_assoc] using hE0123)
      have h1 := hgU_comm_E 0 1 (by decide)
      have h2 := hgU_comm_E 0 2 (by decide)
      have h3 := hgU_comm_E 0 3 (by decide)
      calc gU 0 * (E 1 * E 2 * E 3) = (gU 0 * E 1) * E 2 * E 3 := by simp only [mul_assoc]
        _ = E 1 * (gU 0 * E 2) * E 3 := by rw [h1]; simp only [mul_assoc]
        _ = E 1 * E 2 * (gU 0 * E 3) := by rw [h2]; simp only [mul_assoc]
        _ = E 1 * E 2 * E 3 * gU 0 := by rw [h3]; simp only [mul_assoc]
    have hE23 : E 2 * E 3 = 0 := by
      refine hkill 1 (E 2 * E 3) ?_ (by simpa [mul_assoc] using hE123)
      have h2 := hgU_comm_E 1 2 (by decide)
      have h3 := hgU_comm_E 1 3 (by decide)
      calc gU 1 * (E 2 * E 3) = (gU 1 * E 2) * E 3 := by simp only [mul_assoc]
        _ = E 2 * (gU 1 * E 3) := by rw [h2]; simp only [mul_assoc]
        _ = E 2 * E 3 * gU 1 := by rw [h3]; simp only [mul_assoc]
    have hE3 : E 3 = 0 := by
      refine hkill 2 (E 3) (hgU_comm_E 2 3 (by decide)) hE23
    have h1 : (1 : Module.End ℝ (SplitOctonion × SplitOctonion)) = 0 :=
      hkill 3 1 (by simp) (by simpa using hE3)
    have hval := LinearMap.congr_fun h1 ((1, 0, 0, 0), 0)
    simp at hval
  -- Extract nonzero element from gV 0 * gV 1 * gV 2 * gV 3
  have hex_pq : ∃ pq : SplitOctonion × SplitOctonion,
      (gV 0 * gV 1 * gV 2 * gV 3) pq ≠ 0 := by
    by_contra h
    push Not at h
    exact hprod_ne (LinearMap.ext h)
  obtain ⟨⟨p, q⟩, hpq⟩ := hex_pq
  -- Note (gV 0 * gV 1 * gV 2 * gV 3) (p, q) = (z1, z2)
  have hcomp : (gV 0 * gV 1 * gV 2 * gV 3) (p, q) =
      (octMul (v 0) (octMul (octConj (v 1)) (octMul (v 2) (octMul (octConj (v 3)) p))),
       octMul (octConj (v 0)) (octMul (v 1) (octMul (octConj (v 2)) (octMul (v 3) q)))) := rfl
  -- Note for every i : Fin 4, gV i * (gV 0 * gV 1 * gV 2 * gV 3) = 0
  have hkillV : ∀ i : Fin 4, gV i * (gV 0 * gV 1 * gV 2 * gV 3) = 0 := by
    intro i
    fin_cases i
    · calc gV 0 * (gV 0 * gV 1 * gV 2 * gV 3)
          = (gV 0 * gV 0) * gV 1 * gV 2 * gV 3 := by simp only [mul_assoc]
        _ = 0 := by rw [hVsq 0]; simp
    · calc gV 1 * (gV 0 * gV 1 * gV 2 * gV 3)
          = (gV 1 * gV 0) * gV 1 * gV 2 * gV 3 := by simp only [mul_assoc]
        _ = -(gV 0 * gV 1) * gV 1 * gV 2 * gV 3 := by rw [hVV 1 0]
        _ = -gV 0 * (gV 1 * gV 1) * gV 2 * gV 3 := by simp only [mul_assoc, end_neg_mul]
        _ = 0 := by rw [hVsq 1]; simp
    · calc gV 2 * (gV 0 * gV 1 * gV 2 * gV 3)
          = (gV 2 * gV 0) * gV 1 * gV 2 * gV 3 := by simp only [mul_assoc]
        _ = -(gV 0 * (gV 2 * gV 1)) * gV 2 * gV 3 := by rw [hVV 2 0]; simp only [mul_assoc, end_neg_mul]
        _ = gV 0 * gV 1 * (gV 2 * gV 2) * gV 3 := by rw [hVV 2 1]; simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
        _ = 0 := by rw [hVsq 2]; simp
    · calc gV 3 * (gV 0 * gV 1 * gV 2 * gV 3)
          = (gV 3 * gV 0) * gV 1 * gV 2 * gV 3 := by simp only [mul_assoc]
        _ = -(gV 0 * (gV 3 * gV 1)) * gV 2 * gV 3 := by rw [hVV 3 0]; simp only [mul_assoc, end_neg_mul]
        _ = gV 0 * gV 1 * (gV 3 * gV 2) * gV 3 := by rw [hVV 3 1]; simp only [mul_assoc, end_neg_mul, end_mul_neg, neg_neg]
        _ = -(gV 0 * gV 1 * gV 2 * (gV 3 * gV 3)) := by rw [hVV 3 2]; simp only [mul_assoc, end_neg_mul, end_mul_neg]
        _ = 0 := by rw [hVsq 3]; simp
  set z₁ := octMul (v 0) (octMul (octConj (v 1)) (octMul (v 2) (octMul (octConj (v 3)) p)))
  set z₂ := octMul (octConj (v 0)) (octMul (v 1) (octMul (octConj (v 2)) (octMul (v 3) q)))
  have hzz : (z₁, z₂) ≠ (0, 0) := by rwa [← hcomp]
  have h12 : z₁ ≠ 0 ∨ z₂ ≠ 0 := by
    by_contra h; push Not at h; exact hzz (Prod.ext h.1 h.2)
  rcases h12 with hz₁ | hz₂
  · -- z₁ ≠ 0 and for all w ∈ V, octMul (octConj w) z₁ = 0, so octMul (octConj z₁) w = 0!
    have hann_b : ∀ i : Fin 4, octMul (octConj (v i)) z₁ = 0 := by
      intro i
      have h := LinearMap.congr_fun (hkillV i) (p, q)
      change (octMul (v i) z₂, octMul (octConj (v i)) z₁) = (0, 0) at h
      exact congr_arg Prod.snd h
    have hann_V : ∀ w ∈ V, octMul (octConj z₁) w = 0 := by
      intro w hw
      have hrep : w = ∑ i : Fin 4, (b.repr ⟨w, hw⟩ i) • v i := by
        have hsr := congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩)
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hsr
        exact hsr.symm
      have hconj_w : octMul (octConj w) z₁ = 0 := by
        rw [hrep]
        have : ∀ s : Finset (Fin 4),
            octMul (octConj (∑ i ∈ s, b.repr ⟨w, hw⟩ i • v i)) z₁ = 0 := by
          intro s
          induction s using Finset.induction with
          | empty => rw [Finset.sum_empty, octConj_zero, octMul_zero_left]
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, octConj_add, octConj_smul, octMul_add_left,
              octMul_smul_left, hann_b a, ih, smul_zero, add_zero]
        exact this Finset.univ
      have hcw := congr_arg octConj hconj_w
      rw [octConj_mul, octConj_conj, octConj_zero] at hcw
      exact hcw
    have hz₁N : octNorm z₁ = 0 := by
      by_contra hN
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨⟨w, hw⟩, hwne⟩ := exists_ne (0 : V)
      have hw0 : w ≠ 0 := fun h => hwne (Subtype.ext h)
      have h1 := octMul_mul_conj_left z₁ w
      rw [hann_V w hw, octMul_zero_right] at h1
      exact hw0 ((smul_eq_zero.mp h1.symm).resolve_left hN)
    obtain ⟨hker, hdimR⟩ := range_L_eq_ker_L_conj z₁ hz₁ hz₁N
    have hle : V ≤ LinearMap.range (L z₁) := by
      rw [hker]
      intro w hw
      exact hann_V w hw
    have heq : V = LinearMap.range (L z₁) := Submodule.eq_of_le_of_finrank_eq hle (by omega)
    refine ⟨z₁, hz₁, hz₁N, Or.inl ?_⟩
    rw [heq]
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, leftMulSet, Set.mem_setOf_eq, L,
      LinearMap.coe_mk, AddHom.coe_mk, eq_comm]
  · -- z₂ ≠ 0 and for all w ∈ V, octMul w z₂ = 0!
    have hann_b : ∀ i : Fin 4, octMul (v i) z₂ = 0 := by
      intro i
      have h := LinearMap.congr_fun (hkillV i) (p, q)
      change (octMul (v i) z₂, octMul (octConj (v i)) z₁) = (0, 0) at h
      exact congr_arg Prod.fst h
    have hann_V : ∀ w ∈ V, octMul w z₂ = 0 := by
      intro w hw
      have hrep : w = ∑ i : Fin 4, (b.repr ⟨w, hw⟩ i) • v i := by
        have hsr := congr_arg Subtype.val (b.sum_repr ⟨w, hw⟩)
        simp only [AddSubmonoidClass.coe_finset_sum, SetLike.val_smul] at hsr
        exact hsr.symm
      rw [hrep]
      have : ∀ s : Finset (Fin 4), octMul (∑ i ∈ s, b.repr ⟨w, hw⟩ i • v i) z₂ = 0 := by
        intro s
        induction s using Finset.induction with
        | empty => simp [octMul_zero_left]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, octMul_add_left, octMul_smul_left, hann_b a, ih,
            smul_zero, add_zero]
      exact this Finset.univ
    have hz₂N : octNorm z₂ = 0 := by
      by_contra hN
      have hnt : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
      obtain ⟨⟨w, hw⟩, hwne⟩ := exists_ne (0 : V)
      have hw0 : w ≠ 0 := fun h => hwne (Subtype.ext h)
      have h1 := octMul_mul_conj_right w z₂
      rw [hann_V w hw, octMul_zero_left] at h1
      exact hw0 ((smul_eq_zero.mp h1.symm).resolve_left hN)
    have hcz₂0 : octConj z₂ ≠ 0 := fun h => hz₂ ((octConj_eq_zero_iff z₂).mp h)
    have hcz₂N : octNorm (octConj z₂) = 0 := by rwa [octNorm_conj]
    obtain ⟨hker, hdimR⟩ := range_R_eq_ker_R_conj (octConj z₂) hcz₂0 hcz₂N
    rw [octConj_conj] at hker
    have hle : V ≤ LinearMap.range (R (octConj z₂)) := by
      rw [hker]
      intro w hw
      exact hann_V w hw
    have heq : V = LinearMap.range (R (octConj z₂)) :=
      Submodule.eq_of_le_of_finrank_eq hle (by omega)
    refine ⟨octConj z₂, hcz₂0, hcz₂N, Or.inr ?_⟩
    rw [heq]
    ext y
    simp only [SetLike.mem_coe, LinearMap.mem_range, rightMulSet, Set.mem_setOf_eq, R,
      LinearMap.coe_mk, AddHom.coe_mk, eq_comm]

end CliffordExistence

section UniquenessAndDisjointness

/-- Basis elements of `𝕆'` as Zorn tuples. -/
private def e0 : SplitOctonion := (1, 0, 0, 0)
private def e1 : SplitOctonion := (0, ![1, 0, 0], 0, 0)
private def e2 : SplitOctonion := (0, ![0, 1, 0], 0, 0)
private def e3 : SplitOctonion := (0, ![0, 0, 1], 0, 0)
private def e4 : SplitOctonion := (0, 0, ![1, 0, 0], 0)
private def e5 : SplitOctonion := (0, 0, ![0, 1, 0], 0)
private def e6 : SplitOctonion := (0, 0, ![0, 0, 1], 0)
private def e7 : SplitOctonion := (0, 0, 0, 1)

/-- Coordinate extraction helper for `SplitOctonion` as `Fin 8 → ℝ`. -/
private def coords (x : SplitOctonion) : Fin 8 → ℝ :=
  ![x.1, x.2.1 0, x.2.1 1, x.2.1 2, x.2.2.1 0, x.2.2.1 1, x.2.2.1 2, x.2.2.2]

private lemma eq_of_coords (x y : SplitOctonion) (h : coords x = coords y) : x = y := by
  have h0 := congr_fun h 0
  have h1 := congr_fun h 1
  have h2 := congr_fun h 2
  have h3 := congr_fun h 3
  have h4 := congr_fun h 4
  have h5 := congr_fun h 5
  have h6 := congr_fun h 6
  have h7 := congr_fun h 7
  simp only [coords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3 h4 h5 h6 h7
  refine Prod.ext h0 (Prod.ext ?_ (Prod.ext ?_ h7))
  · funext i; fin_cases i <;> assumption
  · funext i; fin_cases i <;> assumption

private lemma coords_smul (c : ℝ) (x : SplitOctonion) (i : Fin 8) :
    coords (c • x) i = c * coords x i := by
  fin_cases i <;> simp [coords]

/-- Lemma A: If `z * (y * w) = 0` for all `w ∈ 𝕆'` and `y ≠ 0`, then `z = c • ȳ` for some `c`. -/
private lemma eq_smul_conj_of_mul_mul_eq_zero (z y : SplitOctonion) (hy : y ≠ 0)
    (h : ∀ w : SplitOctonion, octMul z (octMul y w) = 0) :
    ∃ c : ℝ, z = c • octConj y := by
  have h0 := h e0; have h1 := h e1; have h2 := h e2; have h3 := h e3
  have h4 := h e4; have h5 := h e5; have h6 := h e6; have h7 := h e7
  have eq_c : ∀ (w : SplitOctonion), octMul z (octMul y w) = 0 →
      (octMul z (octMul y w)).1 = 0 ∧
      (octMul z (octMul y w)).2.1 0 = 0 ∧ (octMul z (octMul y w)).2.1 1 = 0 ∧
      (octMul z (octMul y w)).2.1 2 = 0 ∧ (octMul z (octMul y w)).2.2.1 0 = 0 ∧
      (octMul z (octMul y w)).2.2.1 1 = 0 ∧ (octMul z (octMul y w)).2.2.1 2 = 0 ∧
      (octMul z (octMul y w)).2.2.2 = 0 := fun w hw => by rw [hw]; simp
  obtain ⟨q00, q01, q02, q03, q04, q05, q06, _⟩ := eq_c e0 h0
  obtain ⟨q10, _, q12, q13, _, q15, _, _⟩ := eq_c e1 h1
  obtain ⟨q20, q21, _, q23, _, _, q26, _⟩ := eq_c e2 h2
  obtain ⟨q30, q31, q32, _, q34, _, _, _⟩ := eq_c e3 h3
  obtain ⟨q40, _, q42, _, q44, _, _, _⟩ := eq_c e4 h4
  obtain ⟨q50, _, _, q53, _, q55, _, _⟩ := eq_c e5 h5
  obtain ⟨q60, q61, _, _, _, _, q66, _⟩ := eq_c e6 h6
  obtain ⟨_, _, _, _, _, _, _, q77⟩ := eq_c e7 h7
  simp only [octMul, dot3, cross3, e0, e1, e2, e3, e4, e5, e6, e7, Pi.zero_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, mul_one, one_mul] at q00 q01 q02 q03 q04 q05 q06 q10 q12 q13 q15 q20 q21 q23 q26 q30 q31 q32 q34 q40 q42 q44 q50 q53 q55 q60 q61 q66 q77
  have m01 : z.1 * (-y.2.1 0) = z.2.1 0 * y.2.2.2 := by linear_combination -q40
  have m02 : z.1 * (-y.2.1 1) = z.2.1 1 * y.2.2.2 := by linear_combination -q50
  have m03 : z.1 * (-y.2.1 2) = z.2.1 2 * y.2.2.2 := by linear_combination -q60
  have m04 : z.1 * (-y.2.2.1 0) = z.2.2.1 0 * y.2.2.2 := by linear_combination q53
  have m05 : z.1 * (-y.2.2.1 1) = z.2.2.1 1 * y.2.2.2 := by linear_combination q61
  have m06 : z.1 * (-y.2.2.1 2) = z.2.2.1 2 * y.2.2.2 := by linear_combination q42
  have m07 : z.1 * y.1 = z.2.2.2 * y.2.2.2 := by
    linear_combination q00 - (1 / 2 : ℝ) * q44 - (1 / 2 : ℝ) * q55 - (1 / 2 : ℝ) * q66 + (1 / 2 : ℝ) * q77
  have m12 : z.2.1 0 * (-y.2.1 1) = z.2.1 1 * (-y.2.1 0) := by linear_combination -q30
  have m13 : z.2.1 0 * (-y.2.1 2) = z.2.1 2 * (-y.2.1 0) := by linear_combination q20
  have m14 : z.2.1 0 * (-y.2.2.1 0) = z.2.2.1 0 * (-y.2.1 0) := by
    linear_combination (1 / 2 : ℝ) * q44 - (1 / 2 : ℝ) * q55 - (1 / 2 : ℝ) * q66 + (1 / 2 : ℝ) * q77
  have m15 : z.2.1 0 * (-y.2.2.1 1) = z.2.2.1 1 * (-y.2.1 0) := by linear_combination -q21
  have m16 : z.2.1 0 * (-y.2.2.1 2) = z.2.2.1 2 * (-y.2.1 0) := by linear_combination -q31
  have m17 : z.2.1 0 * y.1 = z.2.2.2 * (-y.2.1 0) := by linear_combination q26
  have m23 : z.2.1 1 * (-y.2.1 2) = z.2.1 2 * (-y.2.1 1) := by linear_combination -q10
  have m24 : z.2.1 1 * (-y.2.2.1 0) = z.2.2.1 0 * (-y.2.1 1) := by linear_combination -q12
  have m25 : z.2.1 1 * (-y.2.2.1 1) = z.2.2.1 1 * (-y.2.1 1) := by
    linear_combination -(1 / 2 : ℝ) * q44 + (1 / 2 : ℝ) * q55 - (1 / 2 : ℝ) * q66 + (1 / 2 : ℝ) * q77
  have m26 : z.2.1 1 * (-y.2.2.1 2) = z.2.2.1 2 * (-y.2.1 1) := by linear_combination -q32
  have m27 : z.2.1 1 * y.1 = z.2.2.2 * (-y.2.1 1) := by linear_combination q34
  have m34 : z.2.1 2 * (-y.2.2.1 0) = z.2.2.1 0 * (-y.2.1 2) := by linear_combination -q13
  have m35 : z.2.1 2 * (-y.2.2.1 1) = z.2.2.1 1 * (-y.2.1 2) := by linear_combination -q23
  have m36 : z.2.1 2 * (-y.2.2.1 2) = z.2.2.1 2 * (-y.2.1 2) := by
    linear_combination -(1 / 2 : ℝ) * q44 - (1 / 2 : ℝ) * q55 + (1 / 2 : ℝ) * q66 + (1 / 2 : ℝ) * q77
  have m37 : z.2.1 2 * y.1 = z.2.2.2 * (-y.2.1 2) := by linear_combination q15
  have m45 : z.2.2.1 0 * (-y.2.2.1 1) = z.2.2.1 1 * (-y.2.2.1 0) := by linear_combination q03
  have m46 : z.2.2.1 0 * (-y.2.2.1 2) = z.2.2.1 2 * (-y.2.2.1 0) := by linear_combination -q02
  have m47 : z.2.2.1 0 * y.1 = z.2.2.2 * (-y.2.2.1 0) := by linear_combination q04
  have m56 : z.2.2.1 1 * (-y.2.2.1 2) = z.2.2.1 2 * (-y.2.2.1 1) := by linear_combination q01
  have m57 : z.2.2.1 1 * y.1 = z.2.2.2 * (-y.2.2.1 1) := by linear_combination q05
  have m67 : z.2.2.1 2 * y.1 = z.2.2.2 * (-y.2.2.1 2) := by linear_combination q06
  have hmin : ∀ i j : Fin 8,
      coords z i * coords (octConj y) j = coords z j * coords (octConj y) i := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp [coords, octConj] <;>
      first | rfl | exact m01 | exact m01.symm | exact m02 | exact m02.symm |
        exact m03 | exact m03.symm | exact m04 | exact m04.symm |
        exact m05 | exact m05.symm | exact m06 | exact m06.symm |
        exact m07 | exact m07.symm | exact m12 | exact m12.symm |
        exact m13 | exact m13.symm | exact m14 | exact m14.symm |
        exact m15 | exact m15.symm | exact m16 | exact m16.symm |
        exact m17 | exact m17.symm | exact m23 | exact m23.symm |
        exact m24 | exact m24.symm | exact m25 | exact m25.symm |
        exact m26 | exact m26.symm | exact m27 | exact m27.symm |
        exact m34 | exact m34.symm | exact m35 | exact m35.symm |
        exact m36 | exact m36.symm | exact m37 | exact m37.symm |
        exact m45 | exact m45.symm | exact m46 | exact m46.symm |
        exact m47 | exact m47.symm | exact m56 | exact m56.symm |
        exact m57 | exact m57.symm | exact m67 | exact m67.symm
  -- Since y ≠ 0, octConj y ≠ 0, so some coordinate of octConj y is nonzero
  have hcy0 : octConj y ≠ 0 := fun hcy => hy ((octConj_eq_zero_iff y).mp hcy)
  have hex_k : ∃ k : Fin 8, coords (octConj y) k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hcy0 (eq_of_coords (octConj y) 0 (funext fun k => by
      rw [hall k]; fin_cases k <;> simp [coords]))
  obtain ⟨k, hk⟩ := hex_k
  refine ⟨coords z k / coords (octConj y) k, eq_of_coords _ _ (funext fun i => ?_)⟩
  rw [coords_smul]
  have hmk := hmin i k
  field_simp [hk]
  linarith

/-- Lemma B: If `a * (w * b) = 0` for all `w ∈ 𝕆'`, then `a = 0` or `b = 0`. -/
private lemma eq_zero_or_eq_zero_of_mul_mid_eq_zero (a b : SplitOctonion)
    (h : ∀ w : SplitOctonion, octMul a (octMul w b) = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  right
  have h0 := h e0; have h1 := h e1; have h2 := h e2; have h3 := h e3
  have h4 := h e4; have h5 := h e5; have h6 := h e6; have h7 := h e7
  have eq_c : ∀ (w : SplitOctonion), octMul a (octMul w b) = 0 →
      (octMul a (octMul w b)).1 = 0 ∧
      (octMul a (octMul w b)).2.1 0 = 0 ∧ (octMul a (octMul w b)).2.1 1 = 0 ∧
      (octMul a (octMul w b)).2.1 2 = 0 ∧ (octMul a (octMul w b)).2.2.1 0 = 0 ∧
      (octMul a (octMul w b)).2.2.1 1 = 0 ∧ (octMul a (octMul w b)).2.2.1 2 = 0 ∧
      (octMul a (octMul w b)).2.2.2 = 0 := fun w hw => by rw [hw]; simp
  obtain ⟨p00, p01, p02, p03, p04, p05, p06, p07⟩ := eq_c e0 h0
  obtain ⟨p10, p11, p12, p13, p14, p15, p16, p17⟩ := eq_c e1 h1
  obtain ⟨p20, p21, _, p23, p24, p25, p26, p27⟩ := eq_c e2 h2
  obtain ⟨p30, p31, p32, _, p34, p35, p36, p37⟩ := eq_c e3 h3
  obtain ⟨p40, p41, _, _, p44, p45, p46, p47⟩ := eq_c e4 h4
  obtain ⟨p50, _, p52, _, p54, p55, p56, p57⟩ := eq_c e5 h5
  obtain ⟨p60, _, _, p63, p64, p65, p66, p67⟩ := eq_c e6 h6
  obtain ⟨_, _, _, _, p74, p75, p76, p77⟩ := eq_c e7 h7
  simp only [octMul, dot3, cross3, e0, e1, e2, e3, e4, e5, e6, e7, Pi.zero_apply,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, zero_mul, add_zero, zero_add,
    sub_zero, zero_sub, mul_one, one_mul] at p00 p01 p02 p03 p04 p05 p06 p07 p10 p11 p12 p13 p14 p15 p16 p17 p20 p21 p23 p24 p25 p26 p27 p30 p31 p32 p34 p35 p36 p37 p40 p41 p44 p45 p46 p47 p50 p52 p54 p55 p56 p57 p60 p63 p64 p65 p66 p67 p74 p75 p76 p77
  have ha_ex : a.1 ≠ 0 ∨ a.2.1 0 ≠ 0 ∨ a.2.1 1 ≠ 0 ∨ a.2.1 2 ≠ 0 ∨
      a.2.2.1 0 ≠ 0 ∨ a.2.2.1 1 ≠ 0 ∨ a.2.2.1 2 ≠ 0 ∨ a.2.2.2 ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hall with ⟨c0, c1, c2, c3, c4, c5, c6, c7⟩
    apply ha
    refine Prod.ext c0 (Prod.ext ?_ (Prod.ext ?_ c7))
    · funext i; fin_cases i <;> assumption
    · funext i; fin_cases i <;> assumption
  have mkB : b.1 = 0 → b.2.1 0 = 0 → b.2.1 1 = 0 → b.2.1 2 = 0 →
      b.2.2.1 0 = 0 → b.2.2.1 1 = 0 → b.2.2.1 2 = 0 → b.2.2.2 = 0 → b = 0 := by
    intro b0 b1 b2 b3 b4 b5 b6 b7
    refine Prod.ext b0 (Prod.ext ?_ (Prod.ext ?_ b7))
    · funext i; fin_cases i <;> assumption
    · funext i; fin_cases i <;> assumption
  have zm : ∀ x y : ℝ, x ≠ 0 → x * y = 0 → y = 0 :=
    fun x y hx hxy => (mul_eq_zero.mp hxy).resolve_left hx
  rcases ha_ex with hA | hA | hA | hA | hA | hA | hA | hA
  · -- a.1 ≠ 0
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p00)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p01)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p02)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p03)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p10 + a.2.1 1 * b3 - a.2.1 2 * b2)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p11 + a.2.2.1 1 * b2 + a.2.2.1 2 * b3)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p20 - a.2.1 0 * b3 + a.2.1 2 * b1)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p30 + a.2.1 0 * b2 - a.2.1 1 * b1)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.1 0 ≠ 0
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p40)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p41)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination -p05 + a.2.1 2 * b1 + a.2.2.1 1 * b0)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p06 + a.2.1 1 * b1 - a.2.2.1 2 * b0)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p45)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p26 - a.2.2.1 2 * b5 + a.2.2.2 * b1)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p46)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination -p55 - a.2.1 2 * b6 + a.2.2.2 * b0)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.1 1 ≠ 0
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p50)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p52)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p04 + a.2.1 2 * b2 - a.2.2.1 0 * b0)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination -p06 + a.2.1 0 * b2 + a.2.2.1 2 * b0)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p54)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination -p16 + a.2.2.1 2 * b4 + a.2.2.2 * b2)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p56)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination -p44 - a.2.1 2 * b6 + a.2.2.2 * b0)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.1 2 ≠ 0
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p60)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p63)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination -p04 + a.2.1 1 * b3 + a.2.2.1 0 * b0)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p05 + a.2.1 0 * b3 - a.2.2.1 1 * b0)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p64)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p15 - a.2.2.1 1 * b4 + a.2.2.2 * b3)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination -p55 - a.2.1 0 * b4 + a.2.2.2 * b0)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p65)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.2.1 0 ≠ 0
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p12)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p13)
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p04 - a.2.1 1 * b3 + a.2.1 2 * b2)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p07 - a.2.2.1 1 * b2 - a.2.2.1 2 * b3)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p14)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p17)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p24 + a.2.1 2 * b7 - a.2.2.2 * b3)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p34 - a.2.1 1 * b7 + a.2.2.2 * b2)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.2.1 1 ≠ 0
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p21)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p23)
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p05 + a.2.1 0 * b3 - a.2.1 2 * b1)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p07 - a.2.2.1 0 * b1 - a.2.2.1 2 * b3)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p25)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p27)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p15 - a.2.1 2 * b7 + a.2.2.2 * b3)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p35 + a.2.1 0 * b7 - a.2.2.2 * b1)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.2.1 2 ≠ 0
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p31)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p32)
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p06 - a.2.1 0 * b2 + a.2.1 1 * b1)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p07 - a.2.2.1 0 * b1 - a.2.2.1 1 * b2)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p36)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p37)
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p16 + a.2.1 1 * b7 - a.2.2.2 * b2)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p26 - a.2.1 0 * b7 + a.2.2.2 * b1)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7
  · -- a.2.2.2 ≠ 0
    have b4 : b.2.2.1 0 = 0 := zm _ _ hA (by linear_combination p74)
    have b5 : b.2.2.1 1 = 0 := zm _ _ hA (by linear_combination p75)
    have b0 : b.1 = 0 := zm _ _ hA (by linear_combination p66 + a.2.1 0 * b4 + a.2.1 1 * b5)
    have b3 : b.2.1 2 = 0 := zm _ _ hA (by linear_combination p67 - a.2.2.1 0 * b5 + a.2.2.1 1 * b4)
    have b6 : b.2.2.1 2 = 0 := zm _ _ hA (by linear_combination p76)
    have b1 : b.2.1 0 = 0 := zm _ _ hA (by linear_combination p47 - a.2.2.1 1 * b6 + a.2.2.1 2 * b5)
    have b2 : b.2.1 1 = 0 := zm _ _ hA (by linear_combination p57 + a.2.2.1 0 * b6 - a.2.2.1 2 * b4)
    have b7 : b.2.2.2 = 0 := zm _ _ hA (by linear_combination p77)
    exact mkB b0 b1 b2 b3 b4 b5 b6 b7

private lemma unique_leftMulSet (x y : SplitOctonion) (hx0 : x ≠ 0) (hxN : octNorm x = 0)
    (hy0 : y ≠ 0) (heq : leftMulSet x = leftMulSet y) :
    ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  have hann : ∀ w : SplitOctonion, octMul (octConj x) (octMul y w) = 0 := by
    intro w
    have hmem : octMul y w ∈ leftMulSet x := by
      rw [heq]; exact ⟨w, rfl⟩
    rcases hmem with ⟨z, hz⟩
    rw [hz, octMul_conj_mul_left, hxN, zero_smul]
  obtain ⟨d, hd⟩ := eq_smul_conj_of_mul_mul_eq_zero (octConj x) y hy0 hann
  have hx_eq : x = d • y := by
    have := congr_arg octConj hd
    simpa [octConj_conj, octConj_smul] using this
  have hd0 : d ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hx_eq; exact hx0 hx_eq
  refine ⟨d⁻¹, inv_ne_zero hd0, ?_⟩
  rw [hx_eq, smul_smul, inv_mul_cancel₀ hd0, one_smul]

private lemma unique_rightMulSet (x y : SplitOctonion) (hx0 : x ≠ 0) (hxN : octNorm x = 0)
    (hy0 : y ≠ 0) (heq : rightMulSet x = rightMulSet y) :
    ∃ c : ℝ, c ≠ 0 ∧ y = c • x := by
  have hleft : leftMulSet (octConj x) = leftMulSet (octConj y) := by
    ext z
    simp only [leftMulSet, Set.mem_setOf_eq]
    have hiff : ∀ a : SplitOctonion,
        (∃ w, z = octMul (octConj a) w) ↔ octConj z ∈ rightMulSet a := by
      intro a; constructor
      · rintro ⟨w, rfl⟩; exact ⟨octConj w, by rw [octConj_mul, octConj_conj]⟩
      · rintro ⟨w, hw⟩
        refine ⟨octConj w, ?_⟩
        have := congr_arg octConj hw
        simpa [octConj_mul, octConj_conj] using this
    rw [hiff x, hiff y, heq]
  have hcx0 : octConj x ≠ 0 := fun h => hx0 ((octConj_eq_zero_iff x).mp h)
  have hcy0 : octConj y ≠ 0 := fun h => hy0 ((octConj_eq_zero_iff y).mp h)
  obtain ⟨c, hc0, hce⟩ := unique_leftMulSet (octConj x) (octConj y) hcx0
    (by rwa [octNorm_conj]) hcy0 hleft
  refine ⟨c, hc0, ?_⟩
  have := congr_arg octConj hce
  simpa [octConj_conj, octConj_smul] using this

private lemma leftMulSet_ne_rightMulSet (x y : SplitOctonion) (hx0 : x ≠ 0) (hxN : octNorm x = 0)
    (hy0 : y ≠ 0) : leftMulSet x ≠ rightMulSet y := by
  intro heq
  have hann : ∀ w : SplitOctonion, octMul (octConj x) (octMul w y) = 0 := by
    intro w
    have hmem : octMul w y ∈ leftMulSet x := by rw [heq]; exact ⟨w, rfl⟩
    rcases hmem with ⟨z, hz⟩
    rw [hz, octMul_conj_mul_left, hxN, zero_smul]
  rcases eq_zero_or_eq_zero_of_mul_mid_eq_zero (octConj x) y hann with hcx0 | hy
  · exact hx0 ((octConj_eq_zero_iff x).mp hcx0)
  · exact hy0 hy

end UniquenessAndDisjointness

theorem proof_main :
    (∀ V : Submodule ℝ SplitOctonion, IsMaxTotallyIsotropic V →
      ∃ x : SplitOctonion, x ≠ 0 ∧ octNorm x = 0 ∧
        (((V : Set SplitOctonion) = leftMulSet x ∧
            ∀ y : SplitOctonion, y ≠ 0 → octNorm y = 0 →
              (V : Set SplitOctonion) = leftMulSet y → ∃ c : ℝ, c ≠ 0 ∧ y = c • x) ∨
         ((V : Set SplitOctonion) = rightMulSet x ∧
            ∀ y : SplitOctonion, y ≠ 0 → octNorm y = 0 →
              (V : Set SplitOctonion) = rightMulSet y → ∃ c : ℝ, c ≠ 0 ∧ y = c • x))) ∧
    (∀ x y : SplitOctonion, x ≠ 0 → octNorm x = 0 → y ≠ 0 → octNorm y = 0 →
      leftMulSet x ≠ rightMulSet y) := by
  refine ⟨?_, fun x y hx0 hxN hy0 _ => leftMulSet_ne_rightMulSet x y hx0 hxN hy0⟩
  intro V hmax
  have hdim : Module.finrank ℝ V = 4 := finrank_eq_four_of_max V hmax
  obtain ⟨x, hx0, hxN, hLR⟩ := exists_generator V hmax.1 hdim
  refine ⟨x, hx0, hxN, ?_⟩
  rcases hLR with hL | hR
  · refine Or.inl ⟨hL, fun y hy0 _ hLy => ?_⟩
    exact unique_leftMulSet x y hx0 hxN hy0 (hL.symm.trans hLy)
  · refine Or.inr ⟨hR, fun y hy0 _ hRy => ?_⟩
    exact unique_rightMulSet x y hx0 hxN hy0 (hR.symm.trans hRy)

end OMA.P_mo_268145

theorem OMA.solution : type_of% @OMA.S_mo_268145.main := OMA.P_mo_268145.proof_main
