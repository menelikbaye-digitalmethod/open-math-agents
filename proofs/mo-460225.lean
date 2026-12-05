import OMAStatements.S_mo_460225

namespace GrassmannExample
open Matrix
open scoped Kronecker

abbrev D := Fin 3
abbrev I := D ⊕ D
abbrev M3 := Matrix D D ℝ
abbrev M4 := Matrix (Fin 4) (Fin 4) ℝ
abbrev M6 := Matrix I I ℝ
abbrev SO := Matrix.specialOrthogonalGroup (Fin 4) ℝ

def first : I → Fin 4 := Sum.elim (fun _ => 0) ![2,3,1]
def second : I → Fin 4 := Sum.elim ![1,2,3] ![3,1,2]

def minor {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) (a b c d : Fin 4) : R := g a c * g b d - g a d * g b c

def compound {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Matrix I I R :=
  fun i j => minor g (first i) (second i) (first j) (second j)

private theorem compound_mul (g h : M4) : compound (g*h) = compound g * compound h := by
  have aux (a b c d : Fin 4) : minor (g*h) a b c d =
      ∑ k : I, minor g a b (first k) (second k) * minor h (first k) (second k) c d := by
    simp [minor, Matrix.mul_apply, Fintype.sum_sum_type, first,second, Fin.sum_univ_succ]
    ring
  exact Matrix.ext fun i j => aux _ _ _ _

private theorem compound_transpose (g : M4) : compound gᵀ = (compound g)ᵀ := by
  ext i j
  simp [compound, minor, transpose_apply, mul_comm]

private theorem compound_one : compound (1 : M4) = 1 := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    fin_cases i <;> fin_cases j <;>
    norm_num [compound,minor,first,second,Matrix.one_apply, Fin.ext_iff, Sum.inl_ne_inr, Sum.inr_ne_inl]

def dual : M6 := fromBlocks (0 : M3) 1 1 0

private theorem dual_mul (C : M6) (i j : I) : (dual*C) i j = C i.swap j := by
  rw [← C.fromBlocks_toBlocks,dual,fromBlocks_multiply]
  rcases i with i|i <;> rcases j with j|j <;> simp

def det4poly {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : R :=
    g 0 0 * (g 1 1 * (g 2 2*g 3 3-g 2 3*g 3 2) -
      g 1 2*(g 2 1*g 3 3-g 2 3*g 3 1)+g 1 3*(g 2 1*g 3 2-g 2 2*g 3 1))
    - g 0 1 * (g 1 0 * (g 2 2*g 3 3-g 2 3*g 3 2) -
      g 1 2*(g 2 0*g 3 3-g 2 3*g 3 0)+g 1 3*(g 2 0*g 3 2-g 2 2*g 3 0))
    + g 0 2 * (g 1 0 * (g 2 1*g 3 3-g 2 3*g 3 1) -
      g 1 1*(g 2 0*g 3 3-g 2 3*g 3 0)+g 1 3*(g 2 0*g 3 1-g 2 1*g 3 0))
    - g 0 3 * (g 1 0 * (g 2 1*g 3 2-g 2 2*g 3 1) -
      g 1 1*(g 2 0*g 3 2-g 2 2*g 3 0)+g 1 2*(g 2 0*g 3 1-g 2 1*g 3 0))

private theorem four_det (g : M4) : g.det = det4poly g := by
  rw [det_succ_row_zero]
  simp [det4poly,Fin.sum_univ_succ, det_fin_three, submatrix_apply]
  ring!

set_option maxHeartbeats 2000000 in
private theorem compound_dual (g : M4) :
    (compound g)ᵀ * (dual * compound g) = g.det • dual := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [dual_mul, transpose_apply, Matrix.smul_apply, smul_eq_mul,
    Fintype.sum_sum_type, Fin.sum_univ_succ, Finset.univ_eq_empty, Finset.sum_empty,
    add_zero, compound, first, second, minor, Sum.swap_inl, Sum.swap_inr]
  rcases i with i | i <;> rcases j with j | j <;> fin_cases i <;> fin_cases j <;>
    norm_num [dual,Matrix.one_apply,four_det,det4poly,Fin.ext_iff,Matrix.cons_val,Fin.isValue] <;> ring!

def plusBlock {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Matrix D D R := (compound g).toBlocks₁₁ + (compound g).toBlocks₁₂
def minusBlock {R : Type*} [CommRing R] (g : Matrix (Fin 4) (Fin 4) R) : Matrix D D R := (compound g).toBlocks₁₁ - (compound g).toBlocks₁₂

private theorem blocks (g : SO) :
    ∃ P Q : M3, compound g.val = fromBlocks P Q Q P := by
  obtain ⟨ho,hd⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp g.property
  have hc : compound g.val * (compound g.val)ᵀ = 1 := by
    rw [← compound_transpose, ← compound_mul, (Matrix.mem_orthogonalGroup_iff (Fin 4) ℝ).mp ho,compound_one]
  have h := congrArg (fun A => compound g.val * A) (compound_dual g.val)
  simp only [← Matrix.mul_assoc, hc, one_mul, hd, one_smul] at h
  let C := compound g.val
  change dual * C = C * dual at h
  rw [← C.fromBlocks_toBlocks, dual, fromBlocks_multiply, fromBlocks_multiply] at h
  have hh := fromBlocks_inj.mp h
  simp only [zero_mul,one_mul,zero_add,mul_zero,mul_one,add_zero] at hh
  refine ⟨C.toBlocks₁₁,C.toBlocks₁₂,?_⟩
  simpa only [hh.1,hh.2.1] using C.fromBlocks_toBlocks.symm

private theorem block_mul (g h : SO) :
    plusBlock (g*h).val = plusBlock g.val * plusBlock h.val ∧
    minusBlock (g*h).val = minusBlock g.val * minusBlock h.val := by
  obtain ⟨P,Q,hg⟩ := blocks g
  obtain ⟨R,T,hh⟩ := blocks h
  change (plusBlock (g.val*h.val) = _) ∧ (minusBlock (g.val*h.val) = _)
  simp only [plusBlock,minusBlock,compound_mul,hg,hh,fromBlocks_multiply,
    toBlocks_fromBlocks₁₁,toBlocks_fromBlocks₁₂]
  constructor <;> noncomm_ring

abbrev flat : D × D ≃ Fin 9 := finProdFinEquiv
noncomputable def tensor (A B : M3) : Matrix (Fin 9) (Fin 9) ℝ :=
  reindexAlgEquiv ℝ ℝ flat (A ⊗ₖ B)

noncomputable def rep : SO →* Matrix (Fin 9) (Fin 9) ℝ where
  toFun g := tensor (plusBlock g.val) (minusBlock g.val)
  map_one' := by
    change tensor (plusBlock 1) (minusBlock 1) = 1
    have hp : plusBlock (1 : M4) = 1 := by simp [plusBlock, compound_one, ← fromBlocks_one]
    have hm : minusBlock (1 : M4) = 1 := by simp [minusBlock, compound_one, ← fromBlocks_one]
    rw [hp,hm,tensor,one_kronecker_one,map_one]
  map_mul' g h := by
    simp only [tensor,(block_mul g h).1,(block_mul g h).2,mul_kronecker_mul,map_mul]

private theorem rep_entries (g : SO) (i j : Fin 9) :
    rep g i j = plusBlock g.val (flat.symm i).1 (flat.symm j).1 *
      minusBlock g.val (flat.symm i).2 (flat.symm j).2 := rfl

private theorem rep_cont : Continuous rep := by
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  simp only [rep_entries, plusBlock,minusBlock,Matrix.add_apply, Matrix.sub_apply,
    toBlocks₁₁,toBlocks₁₂, Matrix.of_apply,compound,minor]
  have entry (a b : Fin 4) : Continuous (fun g : SO => g.val a b) :=
    (continuous_apply b).comp ((continuous_apply a).comp continuous_subtype_val)
  repeat' first | exact entry _ _ | apply Continuous.sub | apply Continuous.mul | apply Continuous.add

-- Left and right unit-quaternion multiplications with coordinates
-- (0,e_i) or (1/2, ±1/2, ±1/2, ±1/2) supply independent axis signs and cycles.
def quaternion (left : Bool) (a x y z : ℚ) : Matrix (Fin 4) (Fin 4) ℚ :=
  let s : ℚ := if left then 1 else -1
  !![a,-x,-y,-z; x,a,-s*z,s*y; y,s*z,a,-s*x; z,-s*y,s*x,a]

def sample (left : Bool) (k : Fin 6) : Matrix (Fin 4) (Fin 4) ℚ :=
  if k.val < 3 then quaternion left 0 (if k.val=0 then 1 else 0)
    (if k.val=1 then 1 else 0) (if k.val=2 then 1 else 0)
  else if k.val = 3 then 1
  else
    let s : ℚ := if (left = true) ↔ (k.val = 4) then 1/2 else -1/2
    quaternion left (1/2) s s s

def axis {R : Type*} [Ring R] (k : Fin 6) : Matrix D D R :=
  fun i j => if k.val < 3 then (if i = j then (if i.val = k.val then 1 else -1) else 0)
    else if i = j + Fin.ofNat 3 (k.val - 3) then 1 else 0

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
private theorem sample_ok (left : Bool) (k : Fin 6) :
    let q := sample left k
    (∀ i j, (q*qᵀ) i j = (1 : Matrix (Fin 4) (Fin 4) ℚ) i j) ∧ det4poly q = 1 ∧
    (∀ i j, plusBlock q i j = (if left then axis k else 1) i j) ∧
    (∀ i j, minusBlock q i j = (if left then 1 else axis k) i j) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j
    cases left <;> fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp only [Matrix.mul_apply,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,
        add_zero,transpose_apply] <;> decide +kernel
  · cases left <;> fin_cases k <;> decide +kernel
  · intro i j
    cases left <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel
  · intro i j
    cases left <;> fin_cases k <;> fin_cases i <;> fin_cases j <;> decide +kernel

private theorem samples (left : Bool) (k : Fin 6) : ∃ g : SO,
    plusBlock g.val = (if left then axis k else 1) ∧
    minusBlock g.val = (if left then 1 else axis k) := by
  let q := sample left k
  let f := algebraMap ℚ ℝ
  let M : M4 := q.map f
  obtain ⟨horth,hdet,ha,hb⟩ := sample_ok left k
  have hq : q*qᵀ = 1 := Matrix.ext horth
  have ort : M * Mᵀ = 1 := by
    change q.map f * (q.map f)ᵀ = 1
    rw [← Matrix.transpose_map, ← Matrix.map_mul, hq, Matrix.map_one _ (map_zero f) (map_one f)]
  have d : M.det = 1 := by
    rw [four_det]
    simpa [M,q,f,det4poly] using congrArg f hdet
  have cast_axis : ((axis k : Matrix D D ℚ).map f) = (axis k : M3) := by
    ext i j
    change f ((axis k : Matrix D D ℚ) i j) = (axis k : M3) i j
    simp only [axis]
    split_ifs <;> simp
  have mapOne : (1 : Matrix D D ℚ).map f = 1 := Matrix.map_one _ (map_zero f) (map_one f)
  refine ⟨⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).mpr ort, d⟩⟩, ?_, ?_⟩
  · have he := congrArg (fun A : Matrix D D ℚ => A.map f) (Matrix.ext ha)
    have castA : (plusBlock q).map f = plusBlock M := by
      ext i j
      simp [M,plusBlock,compound,minor,toBlocks₁₁,toBlocks₁₂,Matrix.map_apply]
    cases left <;> simpa only [← castA, Bool.false_eq_true, if_false, if_true, cast_axis, mapOne] using he
  · have he := congrArg (fun A : Matrix D D ℚ => A.map f) (Matrix.ext hb)
    have castB : (minusBlock q).map f = minusBlock M := by
      ext i j
      simp [M,minusBlock,compound,minor,toBlocks₁₁,toBlocks₁₂,Matrix.map_apply]
    cases left <;> simpa only [← castB, Bool.false_eq_true, if_false, if_true, cast_axis, mapOne] using he

def row (j : Fin 9) : D := (flat.symm j).1
def col (j : Fin 9) : D := (flat.symm j).2

private theorem cell_eq {i j : Fin 9} : i = j ↔ row i = row j ∧ col i = col j :=
  ⟨fun h => by subst j; simp, fun h => flat.symm.injective (Prod.ext h.1 h.2)⟩

private theorem diagonal_entries (d e : D → ℝ) :
    tensor (diagonal d) (diagonal e) = diagonal (fun j => d (row j) * e (col j)) := by
  ext i j
  change diagonal d (row i) (row j) * diagonal e (col i) (col j) = _
  by_cases hr : row i = row j <;> by_cases hc : col i = col j <;>
    simp [diagonal_apply,cell_eq,hr,hc]

private theorem signs (left : Bool) (a : D) :
    ∃ g : SO, rep g = diagonal (fun j => if (if left then row j else col j) = a then 1 else -1) := by
  let k : Fin 6 := ⟨a.val, by omega⟩
  obtain ⟨g,hp,hm⟩ := samples left k
  have hak : (axis k : M3) = diagonal (fun i => if i = a then 1 else -1) := by
    ext i j
    simp [axis,k,a.isLt,Fin.ext_iff,diagonal_apply]
  have h1 : (1 : M3) = diagonal (fun _ => 1) := rfl
  refine ⟨g,?_⟩
  change tensor (plusBlock g.val) (minusBlock g.val) = _
  cases left <;> simp only [Bool.false_eq_true, if_false,if_true] at hp hm ⊢ <;>
    rw [hp,hm,hak,h1,diagonal_entries] <;> simp

private theorem shift_axes (i j : D) :
    ∃ k : Fin 6, ∀ a : D, (axis k : M3) a i = if a=j then 1 else 0 := by
  let d := j - i
  let k : Fin 6 := ⟨3 + d.val,by omega⟩
  refine ⟨k,fun a => ?_⟩
  have hd : i + d = j := by dsimp [d]; abel
  simp [axis,k,hd]

private theorem moves_cell (a b : Fin 9) :
    ∃ g : SO, ∀ i, rep g i a = if i = b then 1 else 0 := by
  obtain ⟨k,hk⟩ := shift_axes (row a) (row b)
  obtain ⟨l,hl⟩ := shift_axes (col a) (col b)
  obtain ⟨g,hg,hg'⟩ := samples true k
  obtain ⟨h,hh,hh'⟩ := samples false l
  refine ⟨g*h, fun i => ?_⟩
  rw [rep_entries, (block_mul g h).1, (block_mul g h).2, hg,hg',hh,hh']
  simp only [if_true, Bool.false_eq_true, if_false, mul_one, one_mul]
  change (axis k : M3) (row i) (row a) * (axis l : M3) (col i) (col a) = _
  simp only [hk,hl,cell_eq]
  split_ifs <;> simp_all

noncomputable def complexMatrix (M : Matrix (Fin 9) (Fin 9) ℝ) :
    Matrix (Fin 9) (Fin 9) ℂ := M.map Complex.ofRealHom

private theorem project_mem {W : Submodule ℂ (Fin 9 → ℂ)}
    (hW : ∀ g : SO, ∀ x ∈ W, (complexMatrix (rep g)) *ᵥ x ∈ W)
    (left : Bool) (a : D) {x : Fin 9 → ℂ} (hx : x ∈ W) :
    (fun j => if (if left then row j else col j) = a then x j else 0) ∈ W := by
  obtain ⟨g,hg⟩ := signs left a
  have hz := W.smul_mem (1/2 : ℂ) (W.add_mem hx (hW g x hx))
  exact (show (1/2 : ℂ) • (x + complexMatrix (rep g) *ᵥ x) =
      (fun j => if (if left then row j else col j) = a then x j else 0) from by
    rw [hg]
    funext j
    have hcast (d : Fin 9 → ℝ) :
        complexMatrix (diagonal d) = diagonal (fun i => (d i : ℂ)) := by
      ext r c
      by_cases he : r=c <;> simp [complexMatrix,Matrix.map_apply,he]
    rw [hcast]
    simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul,mulVec_diagonal]
    split_ifs <;> simp <;> ring) ▸ hz
private theorem irreducible_rep (W : Submodule ℂ (Fin 9 → ℂ))
    (hW : ∀ g : SO, ∀ x ∈ W, complexMatrix (rep g) *ᵥ x ∈ W) : W = ⊥ ∨ W = ⊤ := by
  classical
  by_cases h : W = ⊥
  · exact Or.inl h
  right
  obtain ⟨x,hx,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  obtain ⟨a,ha⟩ := Function.ne_iff.mp hn
  change x a ≠ 0 at ha
  have hr := project_mem hW true (row a) hx
  have hc := project_mem hW false (col a) hr
  have hunit : (Pi.single a (1 : ℂ)) ∈ W := by
    have hv := W.smul_mem ((x a)⁻¹) hc
    convert hv using 1
    funext j
    by_cases he : j=a
    · subst j
      simp [ha]
    · have hp := cell_eq.not.mp he
      by_cases hr' : row j = row a <;> by_cases hc' : col j = col a <;>
        simp_all
  have hall (b : Fin 9) : (Pi.single b (1 : ℂ)) ∈ W := by
    obtain ⟨g,hg⟩ := moves_cell a b
    have hw := hW g _ hunit
    convert hw using 1
    funext j
    simp [complexMatrix,Matrix.map_apply,hg,Pi.single_apply,eq_comm]
  apply top_unique
  intro v _
  have hsum := W.sum_mem (t := Finset.univ) (fun j _ => W.smul_mem (v j) (hall j))
  convert hsum using 1
  funext j
  simp [Finset.sum_apply,Pi.single_apply]

def supported (s : Finset (Fin 9)) : Submodule ℝ (Fin 9 → ℝ) where
  carrier := {x | ∀ j ∉ s, x j = 0}
  zero_mem' := by simp
  add_mem' := fun hx hy j hj => by simp [hx j hj,hy j hj]
  smul_mem' := fun c x hx j hj => by simp [hx j hj]

noncomputable def supportedEquiv (s : Finset (Fin 9)) : supported s ≃ₗ[ℝ] (s → ℝ) where
  toFun x j := x.val j.val
  invFun x := ⟨fun j => if hj : j ∈ s then x ⟨j,hj⟩ else 0,
    fun j hj => dif_neg hj⟩
  left_inv x := by
    apply Subtype.ext
    funext j
    by_cases h : j∈s <;> simp [h, x.property j]
  right_inv x := by funext j; simp [j.property]
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def small : Finset (Fin 9) := {0,1}
def large : Finset (Fin 9) := Finset.univ \ {5,8}
def vec (a b : ℝ) : Fin 9 → ℝ := Pi.single 0 a + Pi.single 1 b

private theorem vec_image (g : SO) (a b : ℝ) (i : Fin 9) :
    (rep g *ᵥ vec a b) i =
      plusBlock g.val (row i) 0 * (minusBlock g.val (col i) 0 * a + minusBlock g.val (col i) 1 * b) := by
  rw [vec, Matrix.mulVec_add]
  simp only [Pi.add_apply,Matrix.mulVec_single]
  change (_ * _ * a + _ * _ * b) = _
  dsimp [row,col]
  ring!

private theorem incidence (g : SO) :
    ∃ v : Fin 9 → ℝ, v ∈ supported small ∧ v ≠ 0 ∧ (rep g) *ᵥ v ∈ supported large := by
  let c := minusBlock g.val 2 0
  let d := minusBlock g.val 2 1
  obtain ⟨a,b,hn,hab⟩ : ∃ a b : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ c*a+d*b=0 := by
    by_cases h : c=0
    · exact ⟨1,0,Or.inl one_ne_zero,by simp [h]⟩
    · exact ⟨d,-c,Or.inr (neg_ne_zero.mpr h),by ring⟩
  refine ⟨vec a b, ?_, ?_, ?_⟩
  · intro j hj
    have h0 : j ≠ 0 := fun he => hj (he ▸ (by decide : (0 : Fin 9) ∈ small))
    have h1 : j ≠ 1 := fun he => hj (he ▸ (by decide : (1 : Fin 9) ∈ small))
    simp [vec,h0,h1]
  · intro he
    have h0 := congrFun he 0
    have h1 := congrFun he 1
    simp [vec] at h0 h1
    exact hn.elim (fun h => h h0) (fun h => h h1)
  · intro j hj
    have h : j=5 ∨ j=8 := by simp [large] at hj; tauto
    have hcol : col j = 2 := by rcases h with rfl|rfl <;> rfl
    rw [vec_image,hcol]
    change _ * (c * a + d * b) = 0
    rw [hab,mul_zero]

end GrassmannExample

open GrassmannExample in
theorem OMA.solution : type_of% @OMA.S_mo_460225.main := by
  intro hall
  apply hall 4 9 (by decide) (by decide) rep rep_cont irreducible_rep
  refine ⟨supported small, supported large, ?_, ?_, ?_, incidence⟩
  · rw [(supportedEquiv small).finrank_eq,Module.finrank_pi]
    decide
  · rw [(supportedEquiv large).finrank_eq,Module.finrank_pi]
    decide
  · have hs : small ⊆ large := by decide
    exact fun _ hx j hj => hx j (fun h => hj (hs h))
