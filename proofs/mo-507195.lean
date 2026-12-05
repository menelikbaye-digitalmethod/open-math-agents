import OMAStatements.S_mo_507195
import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Units.Hom
import Mathlib.Data.Matrix.Block
import Mathlib.Data.Matrix.Reflection
import Mathlib.Data.Set.Notation
import Mathlib.LinearAlgebra.Matrix.Reindex
import Mathlib.RingTheory.Artinian.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators Pointwise commutatorElement
open OMA.S_mo_507195

namespace OMA.SurfaceCurveProof

noncomputable section

/-- Coordinates in the complex upper-unitriangular group of degree three. -/
private structure Heisenberg where
  x : ℂ
  y : ℂ
  z : ℂ

private theorem Heisenberg.ext_coords {a b : Heisenberg}
    (hx : a.x = b.x) (hy : a.y = b.y) (hz : a.z = b.z) : a = b := by
  cases a
  cases b
  congr

private instance : One Heisenberg := ⟨⟨0, 0, 0⟩⟩

private instance : Mul Heisenberg :=
  ⟨fun a b => ⟨a.x + b.x, a.y + b.y, a.z + b.z + a.x * b.y⟩⟩

private instance : Inv Heisenberg := ⟨fun a => ⟨-a.x, -a.y, -a.z + a.x * a.y⟩⟩

private theorem one_x : (1 : Heisenberg).x = 0 := rfl
private theorem one_y : (1 : Heisenberg).y = 0 := rfl
private theorem one_z : (1 : Heisenberg).z = 0 := rfl
private theorem mul_x (a b : Heisenberg) : (a * b).x = a.x + b.x := rfl
private theorem mul_y (a b : Heisenberg) : (a * b).y = a.y + b.y := rfl
private theorem mul_z (a b : Heisenberg) : (a * b).z = a.z + b.z + a.x * b.y := rfl
private theorem inv_x (a : Heisenberg) : a⁻¹.x = -a.x := rfl
private theorem inv_y (a : Heisenberg) : a⁻¹.y = -a.y := rfl
private theorem inv_z (a : Heisenberg) : a⁻¹.z = -a.z + a.x * a.y := rfl

private instance : Group Heisenberg where
  mul_assoc a b c := by
    apply Heisenberg.ext_coords <;> simp only [mul_x, mul_y, mul_z] <;> ring
  one_mul a := by
    apply Heisenberg.ext_coords <;> simp only [mul_x, mul_y, mul_z, one_x, one_y, one_z] <;> ring
  mul_one a := by
    apply Heisenberg.ext_coords <;> simp only [mul_x, mul_y, mul_z, one_x, one_y, one_z] <;> ring
  inv_mul_cancel a := by
    apply Heisenberg.ext_coords <;>
      simp only [mul_x, mul_y, mul_z, inv_x, inv_y, inv_z, one_x, one_y, one_z] <;> ring

private def corner : Multiplicative ℂ →* Heisenberg where
  toFun t := ⟨0, 0, t.toAdd⟩
  map_one' := rfl
  map_mul' s t := by
    apply Heisenberg.ext_coords
    · change 0 = 0 + 0
      simp
    · change 0 = 0 + 0
      simp
    · change s.toAdd + t.toAdd = s.toAdd + t.toAdd + 0 * 0
      ring

private theorem commutator_eq_corner (a b : Heisenberg) :
    ⁅a, b⁆ = corner (Multiplicative.ofAdd (a.x * b.y - b.x * a.y)) := by
  apply Heisenberg.ext_coords <;>
    simp only [commutatorElement_def, mul_x, mul_y, mul_z, inv_x, inv_y, inv_z] <;>
    dsimp [corner] <;> ring

private theorem lift_boundaryWord {g : ℕ} (k : ℕ) (a b : Fin g → Heisenberg) :
    FreeGroup.lift (Sum.elim a b) (boundaryWord g k) =
      corner (Multiplicative.ofAdd
        (∑ i : Fin g, if i.val < k then (a i).x * (b i).y - (b i).x * (a i).y else 0)) := by
  let w (i : Fin g) : ℂ :=
    if i.val < k then (a i).x * (b i).y - (b i).x * (a i).y else 0
  have h (i : Fin g) :
      FreeGroup.lift (Sum.elim a b)
        (if i.val < k then ⁅FreeGroup.of (Sum.inl (β := Fin g) i), FreeGroup.of (Sum.inr i)⁆ else 1) =
          corner (Multiplicative.ofAdd (w i)) := by
    split_ifs with hi
    · simp [w, hi, commutator_eq_corner]
    · simp [w, hi]
  rw [boundaryWord, map_list_prod]
  have hlist :
      (List.ofFn fun i : Fin g =>
        if i.val < k then ⁅FreeGroup.of (Sum.inl (β := Fin g) i), FreeGroup.of (Sum.inr i)⁆
          else 1).map (FreeGroup.lift (Sum.elim a b)) =
        (List.ofFn fun i : Fin g => Multiplicative.ofAdd (w i)).map corner := by
    rw [List.map_ofFn, List.map_ofFn]
    exact congrArg List.ofFn (funext h)
  rw [hlist, ← map_list_prod]
  congr 1
  apply Multiplicative.toAdd.injective
  change (Multiplicative.toAdd ((List.ofFn fun i : Fin g =>
    Multiplicative.ofAdd (w i)).prod)) = ∑ i : Fin g, w i
  rw [toAdd_list_sum, List.map_ofFn]
  exact List.sum_ofFn

private def liftSurface {g : ℕ} (a b : Fin g → Heisenberg)
    (h : (∑ i : Fin g, ((a i).x * (b i).y - (b i).x * (a i).y)) = 0) :
    SurfaceGroup g →* Heisenberg :=
  PresentedGroup.toGroup (f := Sum.elim a b) (by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    rw [hr, lift_boundaryWord]
    simp only [Fin.is_lt, if_true, h, ofAdd_zero, map_one])

private theorem liftSurface_boundary {g : ℕ} {a b : Fin g → Heisenberg} {h} (k : ℕ) :
    liftSurface a b h (PresentedGroup.mk _ (boundaryWord g k)) =
      corner (Multiplicative.ofAdd
        (∑ i : Fin g, if i.val < k then (a i).x * (b i).y - (b i).x * (a i).y else 0)) :=
  lift_boundaryWord k a b

private theorem sum_spike {g : ℕ} (k : ℕ) (j : Fin g) :
    (∑ i : Fin g, if i.val < k then (if i = j then (1 : ℂ) else 0) else 0) =
      if j.val < k then 1 else 0 := by
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · simp

private theorem standard_detected {g : ℕ} {γ : SurfaceGroup g} (hγ : IsStandardCurve γ) :
    ∃ f : SurfaceGroup g →* Heisenberg, f γ ≠ 1 := by
  classical
  rcases hγ with ⟨i, rfl⟩ | ⟨k, hk, hkg, rfl⟩
  · let a (j : Fin g) : Heisenberg := ⟨if j = i then 1 else 0, 0, 0⟩
    let b (_ : Fin g) : Heisenberg := ⟨0, 0, 0⟩
    let f := liftSurface a b (by simp [a, b])
    refine ⟨f, ?_⟩
    have hf : f (generator (.inl i)) = a i := by
      exact PresentedGroup.toGroup.of _
    intro heq
    have hx := congrArg Heisenberg.x (hf.symm.trans heq)
    change (if i = i then (1 : ℂ) else 0) = 0 at hx
    simp at hx
  · let first : Fin g := ⟨0, by omega⟩
    let next : Fin g := ⟨k, hkg⟩
    let a (i : Fin g) : Heisenberg :=
      ⟨(if i = first then 1 else 0) - (if i = next then 1 else 0), 0, 0⟩
    let b (_ : Fin g) : Heisenberg := ⟨0, 1, 0⟩
    have hw (l : ℕ) :
        (∑ i : Fin g, if i.val < l then (a i).x * (b i).y - (b i).x * (a i).y else 0) =
          (if first.val < l then (1 : ℂ) else 0) - (if next.val < l then 1 else 0) := by
      calc
        _ = ∑ i : Fin g,
            ((if i.val < l then (if i = first then (1 : ℂ) else 0) else 0) -
             (if i.val < l then (if i = next then (1 : ℂ) else 0) else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i.val < l <;> simp [hi, a, b]
        _ = _ := by rw [Finset.sum_sub_distrib, sum_spike, sum_spike]
    have hsum : (∑ i : Fin g, ((a i).x * (b i).y - (b i).x * (a i).y)) = 0 := by
      simpa [first, next, hkg, show 0 < g by omega] using hw g
    refine ⟨liftSurface a b hsum, ?_⟩
    rw [liftSurface_boundary, hw, if_pos (show first.val < k from hk),
      if_neg (show ¬ next.val < k by simp [next]), sub_zero]
    intro heq
    exact one_ne_zero (congrArg Heisenberg.z heq : (1 : ℂ) = 0)

private theorem simple_detected {g : ℕ} {γ : SurfaceGroup g} (hγ : IsEssentialSimple γ) :
    ∃ f : SurfaceGroup g →* Heisenberg, f γ ≠ 1 := by
  obtain ⟨δ, hδ, e, rfl | rfl⟩ := hγ
  · obtain ⟨f, hf⟩ := standard_detected hδ
    refine ⟨f.comp e.symm.toMonoidHom, ?_⟩
    simpa using hf
  · obtain ⟨f, hf⟩ := standard_detected hδ
    refine ⟨f.comp e.symm.toMonoidHom, ?_⟩
    simpa using hf

/-- Finitely many point evaluations suffice to detect the zero function on an
Artinian subspace of the function space. -/
private theorem finite_evaluations {ι : Type} (W : Submodule ℂ (ι → ℂ))
    [IsArtinian ℂ W] :
    ∃ s : Finset ι, ∀ f ∈ W, (∀ i ∈ s, f i = 0) → f = 0 := by
  classical
  let evaluate (i : ι) : W →ₗ[ℂ] ℂ := (LinearMap.proj i).comp W.subtype
  let K (s : Finset ι) : Submodule ℂ W := ⨅ i : s, LinearMap.ker (evaluate i)
  have mem_K (s : Finset ι) (v : W) : v ∈ K s ↔ ∀ i ∈ s, v.val i = 0 := by
    simp only [K, Submodule.mem_iInf, LinearMap.mem_ker, evaluate,
      LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply]
    exact Subtype.forall
  obtain ⟨_, ⟨s, rfl⟩, hmin⟩ :=
    wellFounded_lt.has_min (Set.range K) (Set.range_nonempty K)
  refine ⟨s, fun f hf hs => ?_⟩
  by_contra hzero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hzero
  let v : W := ⟨f, hf⟩
  have hv : v ∈ K s := (mem_K s v).2 hs
  have hvi : v ∉ K (insert i s) := fun h =>
    hi ((mem_K (insert i s) v).1 h i (Finset.mem_insert_self _ _))
  have hle : K (insert i s) ≤ K s := by
    intro w hw
    exact (mem_K s w).2 fun j hj =>
      (mem_K (insert i s) w).1 hw j (Finset.mem_insert_of_mem hj)
  exact hmin _ (Set.mem_range_self (insert i s)) (lt_of_le_of_ne hle fun h => hvi (h ▸ hv))

private abbrev Test (g : ℕ) := SurfaceGroup g →* Heisenberg

private def xCoeff {g : ℕ} (γ : SurfaceGroup g) (f : Test g) : ℂ := (f γ).x
private def yCoeff {g : ℕ} (γ : SurfaceGroup g) (f : Test g) : ℂ := (f γ).y
private def zCoeff {g : ℕ} (γ : SurfaceGroup g) (f : Test g) : ℂ := (f γ).z

private theorem coefficients_mul {g : ℕ} (a b : SurfaceGroup g) :
    xCoeff (a * b) = xCoeff a + xCoeff b ∧
    yCoeff (a * b) = yCoeff a + yCoeff b ∧
    zCoeff (a * b) = zCoeff a + zCoeff b + xCoeff a * yCoeff b := by
  refine ⟨?_, ?_, ?_⟩ <;> funext f <;>
    simp only [xCoeff, yCoeff, zCoeff, map_mul] <;> rfl

private theorem coefficients_inv {g : ℕ} (a : SurfaceGroup g) :
    xCoeff a⁻¹ = -xCoeff a ∧
    yCoeff a⁻¹ = -yCoeff a ∧
    zCoeff a⁻¹ = -zCoeff a + xCoeff a * yCoeff a := by
  refine ⟨?_, ?_, ?_⟩ <;> funext f <;>
    simp only [xCoeff, yCoeff, zCoeff, map_inv] <;> rfl

/-- The first two entries are linear in the generator entries. The corner
entry also uses products of pairs of these linear entries. -/
private theorem finite_tests (g : ℕ) :
    ∃ s : Finset (Test g), ∀ γ : SurfaceGroup g,
      (∀ f ∈ s, f γ = 1) → ∀ f : Test g, f γ = 1 := by
  classical
  let L : Set (Test g → ℂ) :=
    Set.range (fun i => xCoeff (generator (g := g) i)) ∪
      Set.range (fun i => yCoeff (generator (g := g) i))
  let Z : Set (Test g → ℂ) := Set.range (fun i => zCoeff (generator (g := g) i))
  let V := Submodule.span ℂ L
  let W := Submodule.span ℂ ((L ∪ Z) ∪ (L * L))
  have hL : L.Finite := (Set.finite_range _).union (Set.finite_range _)
  have hZ : Z.Finite := Set.finite_range _
  let : IsArtinian ℂ W := isArtinian_span_of_finite ℂ ((hL.union hZ).union (hL.mul hL))
  have hVW : V ≤ W :=
    Submodule.span_mono fun _ h => Or.inl (Or.inl h)
  have hVV : V * V ≤ W := by
    change Submodule.span ℂ L * Submodule.span ℂ L ≤ W
    rw [Submodule.span_mul_span]
    exact Submodule.span_mono fun _ h => Or.inr h
  let G : Subgroup (SurfaceGroup g) :=
    { carrier := {γ | xCoeff γ ∈ V ∧ yCoeff γ ∈ V ∧ zCoeff γ ∈ W}
      one_mem' := by
        have hx : xCoeff (1 : SurfaceGroup g) = 0 := by
          funext f
          rw [xCoeff, map_one]
          rfl
        have hy : yCoeff (1 : SurfaceGroup g) = 0 := by
          funext f
          rw [yCoeff, map_one]
          rfl
        have hz : zCoeff (1 : SurfaceGroup g) = 0 := by
          funext f
          rw [zCoeff, map_one]
          rfl
        exact ⟨hx.symm ▸ V.zero_mem, hy.symm ▸ V.zero_mem, hz.symm ▸ W.zero_mem⟩
      mul_mem' := by
        intro a b ha hb
        rcases ha with ⟨hax, hay, haz⟩
        rcases hb with ⟨hbx, hby, hbz⟩
        obtain ⟨hx, hy, hz⟩ := coefficients_mul a b
        exact ⟨hx.symm ▸ V.add_mem hax hbx, hy.symm ▸ V.add_mem hay hby,
          hz.symm ▸ W.add_mem (W.add_mem haz hbz) (hVV (Submodule.mul_mem_mul hax hby))⟩
      inv_mem' := by
        intro a ha
        rcases ha with ⟨hax, hay, haz⟩
        obtain ⟨hx, hy, hz⟩ := coefficients_inv a
        exact ⟨hx.symm ▸ V.neg_mem hax, hy.symm ▸ V.neg_mem hay,
          hz.symm ▸ W.add_mem (W.neg_mem haz) (hVV (Submodule.mul_mem_mul hax hay))⟩ }
  have hall (γ : SurfaceGroup g) : γ ∈ G :=
    PresentedGroup.generated_by _ G (fun i =>
      ⟨Submodule.subset_span (Or.inl ⟨i, rfl⟩),
       Submodule.subset_span (Or.inr ⟨i, rfl⟩),
       Submodule.subset_span (Or.inl (Or.inr ⟨i, rfl⟩))⟩) γ
  obtain ⟨s, hs⟩ := finite_evaluations W
  refine ⟨s, fun γ h f => ?_⟩
  obtain ⟨hx, hy, hz⟩ := hall γ
  apply Heisenberg.ext_coords
  · exact congrFun (hs (xCoeff γ) (hVW hx) fun i hi => congrArg Heisenberg.x (h i hi)) f
  · exact congrFun (hs (yCoeff γ) (hVW hy) fun i hi => congrArg Heisenberg.y (h i hi)) f
  · exact congrFun (hs (zCoeff γ) hz fun i hi => congrArg Heisenberg.z (h i hi)) f

private def matrixOf (a : Heisenberg) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1, a.x, a.z; 0, 1, a.y; 0, 0, 1]

private def matrixHom : Heisenberg →* Matrix (Fin 3) (Fin 3) ℂ where
  toFun := matrixOf
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matrixOf] <;> rfl
  map_mul' a b := by
    have hx : (a * b).x = a.x + b.x := rfl
    have hy : (a * b).y = a.y + b.y := rfl
    have hz : (a * b).z = a.z + b.z + a.x * b.y := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixOf, Matrix.mul_apply, Fin.sum_univ_three, hx, hy, hz] <;> ring

private theorem matrixHom_injective : Function.Injective matrixHom := by
  intro a b h
  exact Heisenberg.ext_coords
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 1) h)
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 1 2) h)
    (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M 0 2) h)

private theorem matrixHom_cube (a : Heisenberg) :
    (matrixHom a - 1) ^ 3 = 0 := by
  have h : matrixHom a - 1 = !![0, a.x, a.z; 0, 0, a.y; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [matrixHom, matrixOf]
  rw [h]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pow_succ, Matrix.mul_apply, Fin.sum_univ_three]

private theorem diagonalizable_cube_eq_one {n : ℕ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hA : (A - 1) ^ 3 = 0) (h : IsDiagonalizable A) : A = 1 := by
  obtain ⟨P, d, hd⟩ := h
  let D := Matrix.diagonal d
  have hc : P.val * (A - 1) = (D - 1) * P.val := by
    simpa [D, mul_sub, sub_mul] using congrArg (fun M => M - P.val) hd
  have hp (k : ℕ) : P.val * ((A - 1) ^ k) = ((D - 1) ^ k) * P.val := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', ← mul_assoc, hc, mul_assoc, ih, ← mul_assoc, ← pow_succ']
  have hd0 : (D - 1) ^ 3 = 0 := by
    have h := congrArg (fun M => M * P.inv) (hp 3)
    simpa [hA, mul_assoc, P.val_inv] using h.symm
  have hdsub : D - 1 = Matrix.diagonal (d - 1) := by
    change Matrix.diagonal d - 1 = _
    rw [← Matrix.diagonal_one, Matrix.diagonal_sub]
    rfl
  have hdiag : Matrix.diagonal ((d - 1) ^ 3) = 0 := by
    rw [hdsub, Matrix.diagonal_pow] at hd0
    exact hd0
  have hd1 : d = 1 := by
    funext i
    have hi : (d i - 1) ^ 3 = 0 := by
      simpa using congrArg (fun M : Matrix (Fin n) (Fin n) ℂ => M i i) hdiag
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hi)
  have h' := congrArg (fun M => P.inv * M) hd
  simpa [hd1, ← mul_assoc, P.inv_val] using h'

/-- Assemble the finite family of tests as one block-diagonal representation. -/
private theorem representation (g : ℕ) :
    ∃ n : ℕ, 3 ≤ n ∧
      ∃ ρ : SurfaceGroup g →* (Matrix (Fin n) (Fin n) ℂ)ˣ,
        ∀ γ : SurfaceGroup g, IsEssentialSimple γ → ¬ IsDiagonalizable (ρ γ).val := by
  classical
  obtain ⟨s, hs⟩ := finite_tests g
  let I := Option {f : Test g // f ∈ s}
  let test : I → Test g := fun i => i.elim 1 Subtype.val
  let n := Fintype.card (Fin 3 × I)
  let e : Fin 3 × I ≃ Fin n := Fintype.equivFin _
  let reindex := Matrix.reindexRingEquiv ℂ e
  let block := Matrix.blockDiagonalRingHom (Fin 3) I ℂ
  let B := reindex.toRingHom.comp block
  have hB : Function.Injective B := reindex.injective.comp Matrix.blockDiagonal_injective
  let family : SurfaceGroup g →* (I → Matrix (Fin 3) (Fin 3) ℂ) :=
    { toFun := fun γ i => matrixHom (test i γ)
      map_one' := by funext i; simp
      map_mul' := by intro a b; funext i; simp }
  let ρ := (B.toMonoidHom.comp family).toHomUnits
  refine ⟨n, ?_, ρ, ?_⟩
  · change 3 ≤ Fintype.card (Fin 3 × Option {f : Test g // f ∈ s})
    simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_option]
    omega
  · intro γ hγ hdiag
    have hfamily : (family γ - 1) ^ 3 = 0 := by
      funext i
      exact matrixHom_cube (test i γ)
    have hcube : ((ρ γ).val - 1) ^ 3 = 0 := by
      change (B (family γ) - 1) ^ 3 = 0
      simpa only [map_pow, map_sub, map_one, map_zero] using congrArg B hfamily
    have hone : (ρ γ).val = 1 := diagonalizable_cube_eq_one hcube hdiag
    have hEq : family γ = 1 := hB (by simpa [ρ] using hone)
    obtain ⟨f, hf⟩ := simple_detected hγ
    apply hf
    apply hs γ _ f
    intro i hi
    have h := congrFun hEq (some ⟨i, hi⟩)
    exact matrixHom_injective (h.trans matrixHom.map_one.symm)

end

end OMA.SurfaceCurveProof

theorem OMA.solution : type_of% @OMA.S_mo_507195.main := by
  intro g _
  exact OMA.SurfaceCurveProof.representation g
