import OMAStatements.S_mo_485911

open TensorProduct OMA.S_mo_485911 OMA.S_mo_485911.SweedlerAlg

namespace MO485911

section AlgHelpers

variable {k : Type*} [Field k]

lemma sw_ext {a b : SweedlerAlg k}
    (h1 : a.c1 = b.c1) (hg : a.cg = b.cg) (hx : a.cx = b.cx) (hgx : a.cgx = b.cgx) : a = b := by
  cases a; cases b; congr

@[simp] lemma zero_c1 : (0 : SweedlerAlg k).c1 = 0 := rfl
@[simp] lemma zero_cg : (0 : SweedlerAlg k).cg = 0 := rfl
@[simp] lemma zero_cx : (0 : SweedlerAlg k).cx = 0 := rfl
@[simp] lemma zero_cgx : (0 : SweedlerAlg k).cgx = 0 := rfl
@[simp] lemma one_c1 : (1 : SweedlerAlg k).c1 = 1 := rfl
@[simp] lemma one_cg : (1 : SweedlerAlg k).cg = 0 := rfl
@[simp] lemma one_cx : (1 : SweedlerAlg k).cx = 0 := rfl
@[simp] lemma one_cgx : (1 : SweedlerAlg k).cgx = 0 := rfl
@[simp] lemma g_c1 : (g : SweedlerAlg k).c1 = 0 := rfl
@[simp] lemma g_cg : (g : SweedlerAlg k).cg = 1 := rfl
@[simp] lemma g_cx : (g : SweedlerAlg k).cx = 0 := rfl
@[simp] lemma g_cgx : (g : SweedlerAlg k).cgx = 0 := rfl
@[simp] lemma x_c1 : (x : SweedlerAlg k).c1 = 0 := rfl
@[simp] lemma x_cg : (x : SweedlerAlg k).cg = 0 := rfl
@[simp] lemma x_cx : (x : SweedlerAlg k).cx = 1 := rfl
@[simp] lemma x_cgx : (x : SweedlerAlg k).cgx = 0 := rfl
@[simp] lemma gx_c1 : (gx : SweedlerAlg k).c1 = 0 := rfl
@[simp] lemma gx_cg : (gx : SweedlerAlg k).cg = 0 := rfl
@[simp] lemma gx_cx : (gx : SweedlerAlg k).cx = 0 := rfl
@[simp] lemma gx_cgx : (gx : SweedlerAlg k).cgx = 1 := rfl
@[simp] lemma add_c1 (a b : SweedlerAlg k) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma add_cg (a b : SweedlerAlg k) : (a + b).cg = a.cg + b.cg := rfl
@[simp] lemma add_cx (a b : SweedlerAlg k) : (a + b).cx = a.cx + b.cx := rfl
@[simp] lemma add_cgx (a b : SweedlerAlg k) : (a + b).cgx = a.cgx + b.cgx := rfl
@[simp] lemma neg_c1 (a : SweedlerAlg k) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_cg (a : SweedlerAlg k) : (-a).cg = -a.cg := rfl
@[simp] lemma neg_cx (a : SweedlerAlg k) : (-a).cx = -a.cx := rfl
@[simp] lemma neg_cgx (a : SweedlerAlg k) : (-a).cgx = -a.cgx := rfl
@[simp] lemma smul_c1 (r : k) (a : SweedlerAlg k) : (r • a).c1 = r * a.c1 := rfl
@[simp] lemma smul_cg (r : k) (a : SweedlerAlg k) : (r • a).cg = r * a.cg := rfl
@[simp] lemma smul_cx (r : k) (a : SweedlerAlg k) : (r • a).cx = r * a.cx := rfl
@[simp] lemma smul_cgx (r : k) (a : SweedlerAlg k) : (r • a).cgx = r * a.cgx := rfl
@[simp] lemma mul_c1 (a b : SweedlerAlg k) :
    (a * b).c1 = a.c1 * b.c1 + a.cg * b.cg := rfl
@[simp] lemma mul_cg (a b : SweedlerAlg k) :
    (a * b).cg = a.c1 * b.cg + a.cg * b.c1 := rfl
@[simp] lemma mul_cx (a b : SweedlerAlg k) :
    (a * b).cx = a.c1 * b.cx + a.cg * b.cgx + a.cx * b.c1 - a.cgx * b.cg := rfl
@[simp] lemma mul_cgx (a b : SweedlerAlg k) :
    (a * b).cgx = a.c1 * b.cgx + a.cg * b.cx - a.cx * b.cg + a.cgx * b.c1 := rfl
@[simp] lemma algebraMap_c1 (r : k) : (algebraMap k (SweedlerAlg k) r).c1 = r := rfl
@[simp] lemma algebraMap_cg (r : k) : (algebraMap k (SweedlerAlg k) r).cg = 0 := rfl
@[simp] lemma algebraMap_cx (r : k) : (algebraMap k (SweedlerAlg k) r).cx = 0 := rfl
@[simp] lemma algebraMap_cgx (r : k) : (algebraMap k (SweedlerAlg k) r).cgx = 0 := rfl

lemma g_mul_g : (g : SweedlerAlg k) * g = 1 := by
  apply sw_ext <;> simp

lemma x_mul_x : (x : SweedlerAlg k) * x = 0 := by
  apply sw_ext <;> simp

lemma g_mul_x : (g : SweedlerAlg k) * x = gx := by
  apply sw_ext <;> simp

lemma x_mul_g : (x : SweedlerAlg k) * g = -gx := by
  apply sw_ext <;> simp

lemma sw_decomp (a : SweedlerAlg k) :
    a = a.c1 • (1 : SweedlerAlg k) + a.cg • g + a.cx • x + a.cgx • gx := by
  apply sw_ext <;> simp

def coord1 (i : Fin 4) : SweedlerAlg k →ₗ[k] k where
  toFun a := match i with
    | ⟨0, _⟩ => a.c1
    | ⟨1, _⟩ => a.cg
    | ⟨2, _⟩ => a.cx
    | ⟨3, _⟩ => a.cgx
  map_add' a b := by
    cases a; cases b; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  map_smul' r a := by
    cases a; match i with | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl

@[simp] lemma coord1_0 (a : SweedlerAlg k) : coord1 0 a = a.c1 := rfl
@[simp] lemma coord1_1 (a : SweedlerAlg k) : coord1 1 a = a.cg := rfl
@[simp] lemma coord1_2 (a : SweedlerAlg k) : coord1 2 a = a.cx := rfl
@[simp] lemma coord1_3 (a : SweedlerAlg k) : coord1 3 a = a.cgx := rfl

def basis (i : Fin 4) : SweedlerAlg k :=
  match i with
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => g
  | ⟨2, _⟩ => x
  | ⟨3, _⟩ => gx

lemma sw_decomp_fin (a : SweedlerAlg k) : a = ∑ i : Fin 4, coord1 i a • basis i := by
  rw [Fin.sum_univ_four]
  exact sw_decomp a

def coord2 (i j : Fin 4) : SweedlerAlg k ⊗[k] SweedlerAlg k →ₗ[k] k :=
  TensorProduct.lift
    { toFun := fun a => coord1 i a • coord1 j
      map_add' := fun a b => by ext c; simp [add_mul]
      map_smul' := fun r a => by ext c; simp [mul_assoc] }

lemma coord2_tmul (i j : Fin 4) (a b : SweedlerAlg k) :
    coord2 i j (a ⊗ₜ[k] b) = coord1 i a * coord1 j b := by
  simp [coord2]

lemma tensor_decomp (z : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    z = ∑ i : Fin 4, ∑ j : Fin 4, coord2 i j z • (basis i ⊗ₜ[k] basis j) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    conv_lhs => rw [sw_decomp_fin a, sw_decomp_fin b]
    rw [TensorProduct.sum_tmul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [TensorProduct.tmul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', smul_smul, coord2_tmul, mul_comm]
  | add z₁ z₂ ih₁ ih₂ =>
    conv_lhs => rw [ih₁, ih₂]
    simp only [map_add, add_smul, Finset.sum_add_distrib]

lemma tensor_ext {z w : SweedlerAlg k ⊗[k] SweedlerAlg k}
    (h : ∀ i j : Fin 4, coord2 i j z = coord2 i j w) : z = w := by
  rw [tensor_decomp z, tensor_decomp w]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [h i j]

def coord3 (i j l : Fin 4) :
    SweedlerAlg k ⊗[k] (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] k :=
  TensorProduct.lift
    { toFun := fun a => coord1 i a • coord2 j l
      map_add' := fun a b => by ext c; simp [add_mul]
      map_smul' := fun r a => by ext c; simp [mul_assoc] }

lemma coord3_tmul (i j l : Fin 4) (a : SweedlerAlg k) (z : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord3 i j l (a ⊗ₜ[k] z) = coord1 i a * coord2 j l z := by
  simp [coord3]

lemma coord3_assoc_tmul (i j l : Fin 4) (z : SweedlerAlg k ⊗[k] SweedlerAlg k) (c : SweedlerAlg k) :
    coord3 i j l (TensorProduct.assoc k (SweedlerAlg k) (SweedlerAlg k) (SweedlerAlg k)
      (z ⊗ₜ[k] c)) = coord2 i j z * coord1 l c := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [TensorProduct.assoc_tmul, coord3_tmul, coord2_tmul, coord2_tmul, mul_assoc]
  | add z₁ z₂ ih₁ ih₂ =>
    simp only [TensorProduct.add_tmul, map_add, ih₁, ih₂, add_mul]

private lemma tensor_bilin_eq
    (F G : (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k]
      (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] k)
    (h : ∀ a b c d : SweedlerAlg k, F (a ⊗ₜ[k] b) (c ⊗ₜ[k] d) = G (a ⊗ₜ[k] b) (c ⊗ₜ[k] d))
    (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) : F z w = G z w := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul c d => exact h a b c d
    | add w₁ w₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, LinearMap.add_apply, ih₁, ih₂]

private def mulCoordL (i j : Fin 4) :
    (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] k :=
  (LinearMap.mul k (SweedlerAlg k ⊗[k] SweedlerAlg k)).compr₂ (coord2 i j)

private def bilinSum (terms : List (k × Fin 4 × Fin 4 × Fin 4 × Fin 4)) :
    (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] (SweedlerAlg k ⊗[k] SweedlerAlg k) →ₗ[k] k :=
  (terms.map fun t => t.1 • (coord2 t.2.1 t.2.2.1).smulRight (coord2 t.2.2.2.1 t.2.2.2.2)).sum

private lemma coord2_mul_00 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 0 0 (z * w) =
      coord2 0 0 z * coord2 0 0 w + coord2 0 1 z * coord2 0 1 w +
      coord2 1 0 z * coord2 1 0 w + coord2 1 1 z * coord2 1 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 0 0)
    (bilinSum [(1, 0, 0, 0, 0), (1, 0, 1, 0, 1), (1, 1, 0, 1, 0), (1, 1, 1, 1, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_02 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 0 2 (z * w) =
      coord2 0 0 z * coord2 0 2 w + coord2 0 1 z * coord2 0 3 w +
      coord2 0 2 z * coord2 0 0 w - coord2 0 3 z * coord2 0 1 w +
      coord2 1 0 z * coord2 1 2 w + coord2 1 1 z * coord2 1 3 w +
      coord2 1 2 z * coord2 1 0 w - coord2 1 3 z * coord2 1 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 0 2)
    (bilinSum [(1, 0, 0, 0, 2), (1, 0, 1, 0, 3), (1, 0, 2, 0, 0), (-1, 0, 3, 0, 1),
      (1, 1, 0, 1, 2), (1, 1, 1, 1, 3), (1, 1, 2, 1, 0), (-1, 1, 3, 1, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_03 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 0 3 (z * w) =
      coord2 0 0 z * coord2 0 3 w + coord2 0 1 z * coord2 0 2 w -
      coord2 0 2 z * coord2 0 1 w + coord2 0 3 z * coord2 0 0 w +
      coord2 1 0 z * coord2 1 3 w + coord2 1 1 z * coord2 1 2 w -
      coord2 1 2 z * coord2 1 1 w + coord2 1 3 z * coord2 1 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 0 3)
    (bilinSum [(1, 0, 0, 0, 3), (1, 0, 1, 0, 2), (-1, 0, 2, 0, 1), (1, 0, 3, 0, 0),
      (1, 1, 0, 1, 3), (1, 1, 1, 1, 2), (-1, 1, 2, 1, 1), (1, 1, 3, 1, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_12 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 1 2 (z * w) =
      coord2 0 0 z * coord2 1 2 w + coord2 0 1 z * coord2 1 3 w +
      coord2 0 2 z * coord2 1 0 w - coord2 0 3 z * coord2 1 1 w +
      coord2 1 0 z * coord2 0 2 w + coord2 1 1 z * coord2 0 3 w +
      coord2 1 2 z * coord2 0 0 w - coord2 1 3 z * coord2 0 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 1 2)
    (bilinSum [(1, 0, 0, 1, 2), (1, 0, 1, 1, 3), (1, 0, 2, 1, 0), (-1, 0, 3, 1, 1),
      (1, 1, 0, 0, 2), (1, 1, 1, 0, 3), (1, 1, 2, 0, 0), (-1, 1, 3, 0, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_13 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 1 3 (z * w) =
      coord2 0 0 z * coord2 1 3 w + coord2 0 1 z * coord2 1 2 w -
      coord2 0 2 z * coord2 1 1 w + coord2 0 3 z * coord2 1 0 w +
      coord2 1 0 z * coord2 0 3 w + coord2 1 1 z * coord2 0 2 w -
      coord2 1 2 z * coord2 0 1 w + coord2 1 3 z * coord2 0 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 1 3)
    (bilinSum [(1, 0, 0, 1, 3), (1, 0, 1, 1, 2), (-1, 0, 2, 1, 1), (1, 0, 3, 1, 0),
      (1, 1, 0, 0, 3), (1, 1, 1, 0, 2), (-1, 1, 2, 0, 1), (1, 1, 3, 0, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_20 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 2 0 (z * w) =
      coord2 0 0 z * coord2 2 0 w + coord2 0 1 z * coord2 2 1 w +
      coord2 1 0 z * coord2 3 0 w + coord2 1 1 z * coord2 3 1 w +
      coord2 2 0 z * coord2 0 0 w + coord2 2 1 z * coord2 0 1 w -
      coord2 3 0 z * coord2 1 0 w - coord2 3 1 z * coord2 1 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 2 0)
    (bilinSum [(1, 0, 0, 2, 0), (1, 0, 1, 2, 1), (1, 1, 0, 3, 0), (1, 1, 1, 3, 1),
      (1, 2, 0, 0, 0), (1, 2, 1, 0, 1), (-1, 3, 0, 1, 0), (-1, 3, 1, 1, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_21 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 2 1 (z * w) =
      coord2 0 0 z * coord2 2 1 w + coord2 0 1 z * coord2 2 0 w +
      coord2 1 0 z * coord2 3 1 w + coord2 1 1 z * coord2 3 0 w +
      coord2 2 0 z * coord2 0 1 w + coord2 2 1 z * coord2 0 0 w -
      coord2 3 0 z * coord2 1 1 w - coord2 3 1 z * coord2 1 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 2 1)
    (bilinSum [(1, 0, 0, 2, 1), (1, 0, 1, 2, 0), (1, 1, 0, 3, 1), (1, 1, 1, 3, 0),
      (1, 2, 0, 0, 1), (1, 2, 1, 0, 0), (-1, 3, 0, 1, 1), (-1, 3, 1, 1, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_30 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 3 0 (z * w) =
      coord2 0 0 z * coord2 3 0 w + coord2 0 1 z * coord2 3 1 w +
      coord2 1 0 z * coord2 2 0 w + coord2 1 1 z * coord2 2 1 w -
      coord2 2 0 z * coord2 1 0 w - coord2 2 1 z * coord2 1 1 w +
      coord2 3 0 z * coord2 0 0 w + coord2 3 1 z * coord2 0 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 3 0)
    (bilinSum [(1, 0, 0, 3, 0), (1, 0, 1, 3, 1), (1, 1, 0, 2, 0), (1, 1, 1, 2, 1),
      (-1, 2, 0, 1, 0), (-1, 2, 1, 1, 1), (1, 3, 0, 0, 0), (1, 3, 1, 0, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_31 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 3 1 (z * w) =
      coord2 0 0 z * coord2 3 1 w + coord2 0 1 z * coord2 3 0 w +
      coord2 1 0 z * coord2 2 1 w + coord2 1 1 z * coord2 2 0 w -
      coord2 2 0 z * coord2 1 1 w - coord2 2 1 z * coord2 1 0 w +
      coord2 3 0 z * coord2 0 1 w + coord2 3 1 z * coord2 0 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 3 1)
    (bilinSum [(1, 0, 0, 3, 1), (1, 0, 1, 3, 0), (1, 1, 0, 2, 1), (1, 1, 1, 2, 0),
      (-1, 2, 0, 1, 1), (-1, 2, 1, 1, 0), (1, 3, 0, 0, 1), (1, 3, 1, 0, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_22 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 2 2 (z * w) =
      coord2 0 0 z * coord2 2 2 w + coord2 0 1 z * coord2 2 3 w +
      coord2 0 2 z * coord2 2 0 w - coord2 0 3 z * coord2 2 1 w +
      coord2 1 0 z * coord2 3 2 w + coord2 1 1 z * coord2 3 3 w +
      coord2 1 2 z * coord2 3 0 w - coord2 1 3 z * coord2 3 1 w +
      coord2 2 0 z * coord2 0 2 w + coord2 2 1 z * coord2 0 3 w +
      coord2 2 2 z * coord2 0 0 w - coord2 2 3 z * coord2 0 1 w -
      coord2 3 0 z * coord2 1 2 w - coord2 3 1 z * coord2 1 3 w -
      coord2 3 2 z * coord2 1 0 w + coord2 3 3 z * coord2 1 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 2 2)
    (bilinSum [
      (1, 0, 0, 2, 2), (1, 0, 1, 2, 3), (1, 0, 2, 2, 0), (-1, 0, 3, 2, 1),
      (1, 1, 0, 3, 2), (1, 1, 1, 3, 3), (1, 1, 2, 3, 0), (-1, 1, 3, 3, 1),
      (1, 2, 0, 0, 2), (1, 2, 1, 0, 3), (1, 2, 2, 0, 0), (-1, 2, 3, 0, 1),
      (-1, 3, 0, 1, 2), (-1, 3, 1, 1, 3), (-1, 3, 2, 1, 0), (1, 3, 3, 1, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_23 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 2 3 (z * w) =
      coord2 0 0 z * coord2 2 3 w + coord2 0 1 z * coord2 2 2 w -
      coord2 0 2 z * coord2 2 1 w + coord2 0 3 z * coord2 2 0 w +
      coord2 1 0 z * coord2 3 3 w + coord2 1 1 z * coord2 3 2 w -
      coord2 1 2 z * coord2 3 1 w + coord2 1 3 z * coord2 3 0 w +
      coord2 2 0 z * coord2 0 3 w + coord2 2 1 z * coord2 0 2 w -
      coord2 2 2 z * coord2 0 1 w + coord2 2 3 z * coord2 0 0 w -
      coord2 3 0 z * coord2 1 3 w - coord2 3 1 z * coord2 1 2 w +
      coord2 3 2 z * coord2 1 1 w - coord2 3 3 z * coord2 1 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 2 3)
    (bilinSum [
      (1, 0, 0, 2, 3), (1, 0, 1, 2, 2), (-1, 0, 2, 2, 1), (1, 0, 3, 2, 0),
      (1, 1, 0, 3, 3), (1, 1, 1, 3, 2), (-1, 1, 2, 3, 1), (1, 1, 3, 3, 0),
      (1, 2, 0, 0, 3), (1, 2, 1, 0, 2), (-1, 2, 2, 0, 1), (1, 2, 3, 0, 0),
      (-1, 3, 0, 1, 3), (-1, 3, 1, 1, 2), (1, 3, 2, 1, 1), (-1, 3, 3, 1, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_32 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 3 2 (z * w) =
      coord2 0 0 z * coord2 3 2 w + coord2 0 1 z * coord2 3 3 w +
      coord2 0 2 z * coord2 3 0 w - coord2 0 3 z * coord2 3 1 w +
      coord2 1 0 z * coord2 2 2 w + coord2 1 1 z * coord2 2 3 w +
      coord2 1 2 z * coord2 2 0 w - coord2 1 3 z * coord2 2 1 w -
      coord2 2 0 z * coord2 1 2 w - coord2 2 1 z * coord2 1 3 w -
      coord2 2 2 z * coord2 1 0 w + coord2 2 3 z * coord2 1 1 w +
      coord2 3 0 z * coord2 0 2 w + coord2 3 1 z * coord2 0 3 w +
      coord2 3 2 z * coord2 0 0 w - coord2 3 3 z * coord2 0 1 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 3 2)
    (bilinSum [
      (1, 0, 0, 3, 2), (1, 0, 1, 3, 3), (1, 0, 2, 3, 0), (-1, 0, 3, 3, 1),
      (1, 1, 0, 2, 2), (1, 1, 1, 2, 3), (1, 1, 2, 2, 0), (-1, 1, 3, 2, 1),
      (-1, 2, 0, 1, 2), (-1, 2, 1, 1, 3), (-1, 2, 2, 1, 0), (1, 2, 3, 1, 1),
      (1, 3, 0, 0, 2), (1, 3, 1, 0, 3), (1, 3, 2, 0, 0), (-1, 3, 3, 0, 1)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

private lemma coord2_mul_33 (z w : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    coord2 3 3 (z * w) =
      coord2 0 0 z * coord2 3 3 w + coord2 0 1 z * coord2 3 2 w -
      coord2 0 2 z * coord2 3 1 w + coord2 0 3 z * coord2 3 0 w +
      coord2 1 0 z * coord2 2 3 w + coord2 1 1 z * coord2 2 2 w -
      coord2 1 2 z * coord2 2 1 w + coord2 1 3 z * coord2 2 0 w -
      coord2 2 0 z * coord2 1 3 w - coord2 2 1 z * coord2 1 2 w +
      coord2 2 2 z * coord2 1 1 w - coord2 2 3 z * coord2 1 0 w +
      coord2 3 0 z * coord2 0 3 w + coord2 3 1 z * coord2 0 2 w -
      coord2 3 2 z * coord2 0 1 w + coord2 3 3 z * coord2 0 0 w := by
  have h := tensor_bilin_eq (mulCoordL (k := k) 3 3)
    (bilinSum [
      (1, 0, 0, 3, 3), (1, 0, 1, 3, 2), (-1, 0, 2, 3, 1), (1, 0, 3, 3, 0),
      (1, 1, 0, 2, 3), (1, 1, 1, 2, 2), (-1, 1, 2, 2, 1), (1, 1, 3, 2, 0),
      (-1, 2, 0, 1, 3), (-1, 2, 1, 1, 2), (1, 2, 2, 1, 1), (-1, 2, 3, 1, 0),
      (1, 3, 0, 0, 3), (1, 3, 1, 0, 2), (-1, 3, 2, 0, 1), (1, 3, 3, 0, 0)])
    (fun a b c d => by
      simp [mulCoordL, bilinSum, Algebra.TensorProduct.tmul_mul_tmul, coord2_tmul]; ring)
    z w
  simp [mulCoordL, bilinSum] at h; rw [h]; ring

def signAut : SweedlerAlg k ≃ₐ[k] SweedlerAlg k where
  toFun a := ⟨a.c1, -a.cg, a.cx, -a.cgx⟩
  invFun a := ⟨a.c1, -a.cg, a.cx, -a.cgx⟩
  left_inv a := by cases a; apply sw_ext <;> simp
  right_inv a := by cases a; apply sw_ext <;> simp
  map_mul' a b := by apply sw_ext <;> (simp; try ring)
  map_add' a b := by apply sw_ext <;> (simp; try ring)
  commutes' r := by apply sw_ext <;> simp

@[simp] lemma signAut_apply (a : SweedlerAlg k) :
    signAut a = ⟨a.c1, -a.cg, a.cx, -a.cgx⟩ := rfl

def scaleAut (a b : k) (hd : a * a - b * b ≠ 0) : SweedlerAlg k ≃ₐ[k] SweedlerAlg k where
  toFun u := ⟨u.c1, u.cg, a * u.cx + b * u.cgx, b * u.cx + a * u.cgx⟩
  invFun u :=
    let d := a * a - b * b
    ⟨u.c1, u.cg, (a * u.cx - b * u.cgx) / d, (-b * u.cx + a * u.cgx) / d⟩
  left_inv u := by
    cases u
    apply sw_ext
    · rfl
    · rfl
    · dsimp only; rw [div_eq_iff hd]; ring
    · dsimp only; rw [div_eq_iff hd]; ring
  right_inv u := by
    cases u
    apply sw_ext
    · rfl
    · rfl
    · dsimp only; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]; ring
    · dsimp only; rw [mul_div_assoc', mul_div_assoc', ← add_div, div_eq_iff hd]; ring
  map_mul' u v := by apply sw_ext <;> (simp; try ring)
  map_add' u v := by apply sw_ext <;> (simp; try ring)
  commutes' r := by apply sw_ext <;> simp

@[simp] lemma scaleAut_apply (a b : k) (hd : a * a - b * b ≠ 0) (u : SweedlerAlg k) :
    scaleAut a b hd u = ⟨u.c1, u.cg, a * u.cx + b * u.cgx, b * u.cx + a * u.cgx⟩ := rfl

@[simp] lemma scaleAut_symm_apply (a b : k) (hd : a * a - b * b ≠ 0) (u : SweedlerAlg k) :
    (scaleAut a b hd).symm u =
      ⟨u.c1, u.cg, (a * u.cx - b * u.cgx) / (a * a - b * b),
       (-b * u.cx + a * u.cgx) / (a * a - b * b)⟩ := rfl

def shiftAut (c2 c1 : k) : SweedlerAlg k ≃ₐ[k] SweedlerAlg k where
  toFun u := ⟨u.c1, u.cg, u.cx + c2 * u.cg, u.cgx + c1 * u.cg⟩
  invFun u := ⟨u.c1, u.cg, u.cx - c2 * u.cg, u.cgx - c1 * u.cg⟩
  left_inv u := by apply sw_ext <;> (dsimp only; try ring)
  right_inv u := by apply sw_ext <;> (dsimp only; try ring)
  map_mul' u v := by apply sw_ext <;> (simp; try ring)
  map_add' u v := by apply sw_ext <;> (simp; try ring)
  commutes' r := by apply sw_ext <;> simp

@[simp] lemma shiftAut_apply (c2 c1 : k) (u : SweedlerAlg k) :
    shiftAut c2 c1 u = ⟨u.c1, u.cg, u.cx + c2 * u.cg, u.cgx + c1 * u.cg⟩ := rfl

@[simp] lemma shiftAut_symm_apply (c2 c1 : k) (u : SweedlerAlg k) :
    (shiftAut c2 c1).symm u = ⟨u.c1, u.cg, u.cx - c2 * u.cg, u.cgx - c1 * u.cg⟩ := rfl

lemma coord2_map_scaleAut_symm (a b : k) (hd : a * a - b * b ≠ 0)
    (z : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    (coord2 0 0 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) = coord2 0 0 z) ∧
    (coord2 0 1 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) = coord2 0 1 z) ∧
    (coord2 1 0 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) = coord2 1 0 z) ∧
    (coord2 1 1 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) = coord2 1 1 z) ∧
    (coord2 0 2 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (a * coord2 0 2 z - b * coord2 0 3 z) / (a * a - b * b)) ∧
    (coord2 0 3 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (-b * coord2 0 2 z + a * coord2 0 3 z) / (a * a - b * b)) ∧
    (coord2 1 2 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (a * coord2 1 2 z - b * coord2 1 3 z) / (a * a - b * b)) ∧
    (coord2 1 3 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (-b * coord2 1 2 z + a * coord2 1 3 z) / (a * a - b * b)) ∧
    (coord2 2 0 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (a * coord2 2 0 z - b * coord2 3 0 z) / (a * a - b * b)) ∧
    (coord2 3 0 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (-b * coord2 2 0 z + a * coord2 3 0 z) / (a * a - b * b)) ∧
    (coord2 2 1 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (a * coord2 2 1 z - b * coord2 3 1 z) / (a * a - b * b)) ∧
    (coord2 3 1 (Algebra.TensorProduct.map (scaleAut a b hd).symm.toAlgHom
        (scaleAut a b hd).symm.toAlgHom z) =
      (-b * coord2 2 1 z + a * coord2 3 1 z) / (a * a - b * b)) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, scaleAut_symm_apply,
      coord2_tmul, coord1_0, coord1_1, coord1_2, coord1_3]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    rcases ih₂ with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
    simp only [map_add, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

lemma coord2_map_shiftAut_symm (c2 c1 : k) (z : SweedlerAlg k ⊗[k] SweedlerAlg k) :
    (coord2 0 0 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 0 0 z) ∧
    (coord2 0 1 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 0 1 z) ∧
    (coord2 1 0 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 1 0 z) ∧
    (coord2 1 1 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 1 1 z) ∧
    (coord2 0 2 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 0 2 z - c2 * coord2 0 1 z) ∧
    (coord2 0 3 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 0 3 z - c1 * coord2 0 1 z) ∧
    (coord2 1 2 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 1 2 z - c2 * coord2 1 1 z) ∧
    (coord2 1 3 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 1 3 z - c1 * coord2 1 1 z) ∧
    (coord2 2 0 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 2 0 z - c2 * coord2 1 0 z) ∧
    (coord2 3 0 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 3 0 z - c1 * coord2 1 0 z) ∧
    (coord2 2 1 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 2 1 z - c2 * coord2 1 1 z) ∧
    (coord2 3 1 (Algebra.TensorProduct.map (shiftAut c2 c1).symm.toAlgHom
        (shiftAut c2 c1).symm.toAlgHom z) = coord2 3 1 z - c1 * coord2 1 1 z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    simp only [Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, shiftAut_symm_apply,
      coord2_tmul, coord1_0, coord1_1, coord1_2, coord1_3]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  | add z₁ z₂ ih₁ ih₂ =>
    rcases ih₁ with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    rcases ih₂ with ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12⟩
    simp only [map_add, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12,
      g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]
    refine ⟨trivial, trivial, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

end AlgHelpers

section Pullback

variable {k : Type*} [Field k] {H : Type*} [Ring H] [HopfAlgebra k H]

def Δe (e : SweedlerAlg k ≃ₐ[k] H) :
    SweedlerAlg k →ₐ[k] SweedlerAlg k ⊗[k] SweedlerAlg k :=
  (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).comp
    ((Bialgebra.comulAlgHom k H).comp e.toAlgHom)

def εe (e : SweedlerAlg k ≃ₐ[k] H) : SweedlerAlg k →ₐ[k] k :=
  (Bialgebra.counitAlgHom k H).comp e.toAlgHom

lemma εe_trans (φ : SweedlerAlg k ≃ₐ[k] SweedlerAlg k) (e : SweedlerAlg k ≃ₐ[k] H)
    (a : SweedlerAlg k) : εe (φ.trans e) a = εe e (φ a) := rfl

private lemma map_map_eq {A B C : Type*} [Ring A] [Ring B] [Ring C]
    [Algebra k A] [Algebra k B] [Algebra k C]
    (f : B →ₐ[k] C) (g : A →ₐ[k] B) (z : A ⊗[k] A) :
    Algebra.TensorProduct.map f f (Algebra.TensorProduct.map g g z) =
    Algebra.TensorProduct.map (f.comp g) (f.comp g) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [Algebra.TensorProduct.map_tmul]
  | add z₁ z₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]

lemma Δe_trans (φ : SweedlerAlg k ≃ₐ[k] SweedlerAlg k) (e : SweedlerAlg k ≃ₐ[k] H)
    (a : SweedlerAlg k) :
    Δe (φ.trans e) a =
      Algebra.TensorProduct.map φ.symm.toAlgHom φ.symm.toAlgHom (Δe e (φ a)) := by
  simp only [Δe, AlgHom.comp_apply]
  rw [map_map_eq]
  rfl

lemma Δe_counit_left (e : SweedlerAlg k ≃ₐ[k] H) (a : SweedlerAlg k) :
    LinearMap.rTensor (SweedlerAlg k) (εe e).toLinearMap (Δe e a) = 1 ⊗ₜ[k] a := by
  have h1 : LinearMap.rTensor H (CoalgebraStruct.counit (R := k) (A := H))
      (CoalgebraStruct.comul (e a)) = 1 ⊗ₜ[k] e a :=
    Coalgebra.rTensor_counit_comul (e a)
  have h2 := congrArg (LinearMap.lTensor k e.symm.toLinearMap) h1
  simp only [LinearMap.lTensor_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h2
  rw [← h2]
  have hcomp : LinearMap.rTensor (SweedlerAlg k) (εe e).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).toLinearMap =
      LinearMap.lTensor k e.symm.toLinearMap ∘ₗ
      LinearMap.rTensor H (CoalgebraStruct.counit (R := k) (A := H)) := by
    apply TensorProduct.ext'
    intro u v
    simp [εe]
  exact LinearMap.congr_fun hcomp (CoalgebraStruct.comul (e a))

lemma Δe_counit_right (e : SweedlerAlg k ≃ₐ[k] H) (a : SweedlerAlg k) :
    LinearMap.lTensor (SweedlerAlg k) (εe e).toLinearMap (Δe e a) = a ⊗ₜ[k] 1 := by
  have h1 : LinearMap.lTensor H (CoalgebraStruct.counit (R := k) (A := H))
      (CoalgebraStruct.comul (e a)) = e a ⊗ₜ[k] 1 :=
    Coalgebra.lTensor_counit_comul (e a)
  have h2 := congrArg (LinearMap.rTensor k e.symm.toLinearMap) h1
  simp only [LinearMap.rTensor_tmul, AlgEquiv.toLinearMap_apply, AlgEquiv.symm_apply_apply] at h2
  rw [← h2]
  have hcomp : LinearMap.lTensor (SweedlerAlg k) (εe e).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).toLinearMap =
      LinearMap.rTensor k e.symm.toLinearMap ∘ₗ
      LinearMap.lTensor H (CoalgebraStruct.counit (R := k) (A := H)) := by
    apply TensorProduct.ext'
    intro u v
    simp [εe]
  exact LinearMap.congr_fun hcomp (CoalgebraStruct.comul (e a))

lemma Δe_coassoc (e : SweedlerAlg k ≃ₐ[k] H) (a : SweedlerAlg k) :
    TensorProduct.assoc k (SweedlerAlg k) (SweedlerAlg k) (SweedlerAlg k)
      (LinearMap.rTensor (SweedlerAlg k) (Δe e).toLinearMap (Δe e a)) =
    LinearMap.lTensor (SweedlerAlg k) (Δe e).toLinearMap (Δe e a) := by
  have h := Coalgebra.coassoc_apply (R := k) (e a)
  let F : H ⊗[k] (H ⊗[k] H) →ₗ[k]
      SweedlerAlg k ⊗[k] (SweedlerAlg k ⊗[k] SweedlerAlg k) :=
    TensorProduct.map e.symm.toLinearMap
      (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap)
  have hF := congrArg F h
  have hL : (TensorProduct.assoc k (SweedlerAlg k) (SweedlerAlg k) (SweedlerAlg k)).toLinearMap ∘ₗ
      LinearMap.rTensor (SweedlerAlg k) (Δe e).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).toLinearMap =
      F ∘ₗ (TensorProduct.assoc k H H H).toLinearMap ∘ₗ
      LinearMap.rTensor H (CoalgebraStruct.comul (R := k) (A := H)) := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      LinearMap.rTensor_tmul, F]
    change (TensorProduct.assoc k _ _ _) ((TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
        (CoalgebraStruct.comul (e (e.symm u)))) ⊗ₜ[k] e.symm v) = _
    rw [AlgEquiv.apply_symm_apply]
    induction CoalgebraStruct.comul (R := k) u using TensorProduct.induction_on with
    | zero => simp
    | tmul p q => simp [TensorProduct.assoc_tmul]
    | add z₁ z₂ ih₁ ih₂ =>
      simp only [map_add, TensorProduct.add_tmul, ih₁, ih₂]
  have hR : LinearMap.lTensor (SweedlerAlg k) (Δe e).toLinearMap ∘ₗ
      (Algebra.TensorProduct.map e.symm.toAlgHom e.symm.toAlgHom).toLinearMap =
      F ∘ₗ LinearMap.lTensor H (CoalgebraStruct.comul (R := k) (A := H)) := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, Algebra.TensorProduct.map_tmul,
      LinearMap.lTensor_tmul, TensorProduct.map_tmul, F]
    change e.symm u ⊗ₜ[k] (TensorProduct.map e.symm.toLinearMap e.symm.toLinearMap
        (CoalgebraStruct.comul (e (e.symm v)))) = _
    rw [AlgEquiv.apply_symm_apply]
    rfl
  have h1 := LinearMap.congr_fun hL (CoalgebraStruct.comul (e a))
  have h2 := LinearMap.congr_fun hR (CoalgebraStruct.comul (e a))
  exact h1.trans (hF.trans h2.symm)

lemma εe_x_eq_zero (e : SweedlerAlg k ≃ₐ[k] H) : εe e x = 0 := by
  have hsq : εe e x * εe e x = 0 := by
    rw [← map_mul, x_mul_x, map_zero]
  exact mul_self_eq_zero.mp hsq

lemma εe_g_sq (e : SweedlerAlg k ≃ₐ[k] H) : εe e g * εe e g = 1 := by
  rw [← map_mul, g_mul_g, map_one]

lemma εe_eq_std (e : SweedlerAlg k ≃ₐ[k] H) (hg : εe e g = 1) (a : SweedlerAlg k) :
    εe e a = a.c1 + a.cg := by
  have hx : εe e x = 0 := εe_x_eq_zero e
  have hgx : εe e gx = 0 := by rw [← g_mul_x, map_mul, hg, hx, mul_zero]
  conv_lhs => rw [sw_decomp a]
  simp [map_add, map_smul, map_one, hg, hx, hgx]

lemma counit_left_coord (e : SweedlerAlg k ≃ₐ[k] H) (hg : εe e g = 1)
    (a : SweedlerAlg k) (j : Fin 4) :
    coord2 0 j (Δe e a) + coord2 1 j (Δe e a) = coord1 j a := by
  have hc := Δe_counit_left e a
  let ψ : k ⊗[k] SweedlerAlg k →ₗ[k] k :=
    TensorProduct.lift
      { toFun := fun r => r • coord1 j
        map_add' := fun r s => by ext c; simp [add_mul]
        map_smul' := fun r s => by ext c; simp [mul_assoc] }
  have hψ := congrArg ψ hc
  have hcomp : ψ ∘ₗ LinearMap.rTensor (SweedlerAlg k) (εe e).toLinearMap =
      coord2 0 j + coord2 1 j := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, LinearMap.rTensor_tmul, LinearMap.add_apply,
      coord2_tmul, coord1_0, coord1_1, ψ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, smul_eq_mul, AlgHom.toLinearMap_apply, εe_eq_std e hg]
    ring
  have hL := LinearMap.congr_fun hcomp (Δe e a)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hL
  rw [← hL, hψ]
  simp [ψ]

lemma counit_right_coord (e : SweedlerAlg k ≃ₐ[k] H) (hg : εe e g = 1)
    (a : SweedlerAlg k) (i : Fin 4) :
    coord2 i 0 (Δe e a) + coord2 i 1 (Δe e a) = coord1 i a := by
  have hc := Δe_counit_right e a
  let ψ : SweedlerAlg k ⊗[k] k →ₗ[k] k :=
    TensorProduct.lift
      { toFun := fun u => coord1 i u • LinearMap.id
        map_add' := fun u v => by ext; simp
        map_smul' := fun r u => by ext; simp }
  have hψ := congrArg ψ hc
  have hcomp : ψ ∘ₗ LinearMap.lTensor (SweedlerAlg k) (εe e).toLinearMap =
      coord2 i 0 + coord2 i 1 := by
    apply TensorProduct.ext'
    intro u v
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearMap.add_apply,
      coord2_tmul, coord1_0, coord1_1, ψ, TensorProduct.lift.tmul, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul, AlgHom.toLinearMap_apply,
      εe_eq_std e hg]
    ring
  have hL := LinearMap.congr_fun hcomp (Δe e a)
  simp only [LinearMap.comp_apply, LinearMap.add_apply] at hL
  rw [← hL, hψ]
  simp [ψ]

lemma step1_counit (e : SweedlerAlg k ≃ₐ[k] H) :
    ∃ e₁ : SweedlerAlg k ≃ₐ[k] H, εe e₁ g = 1 := by
  have hsq := εe_g_sq e
  have hfac : (εe e g - 1) * (εe e g + 1) = 0 := by linear_combination hsq
  rcases mul_eq_zero.mp hfac with h1 | hm1
  · exact ⟨e, sub_eq_zero.mp h1⟩
  · refine ⟨signAut.trans e, ?_⟩
    rw [εe_trans]
    have hsg : signAut (g : SweedlerAlg k) = -g := by apply sw_ext <;> simp
    rw [hsg, map_neg]
    linear_combination -hm1

lemma step2_deg0_and_B1 (h2 : (2 : k) ≠ 0) (e : SweedlerAlg k ≃ₐ[k] H) (hεg : εe e g = 1) :
    coord2 0 0 (Δe e x) = 0 ∧ coord2 0 1 (Δe e x) = 0 ∧
    coord2 1 0 (Δe e x) = 0 ∧ coord2 1 1 (Δe e x) = 0 ∧
    coord2 0 0 (Δe e g) = 0 ∧ coord2 0 1 (Δe e g) = 0 ∧
    coord2 1 0 (Δe e g) = 0 ∧ coord2 1 1 (Δe e g) = 1 ∧
    ∃ u v : k, u * (1 - u) + v * v = 0 ∧
      coord2 0 2 (Δe e x) = u ∧ coord2 1 2 (Δe e x) = 1 - u ∧
      coord2 0 3 (Δe e x) = v ∧ coord2 1 3 (Δe e x) = -v ∧
      coord2 2 0 (Δe e x) = 1 - u ∧ coord2 2 1 (Δe e x) = u ∧
      coord2 3 0 (Δe e x) = -v ∧ coord2 3 1 (Δe e x) = v := by
  set Dg := Δe e g
  set Dx := Δe e x
  -- Counitality for Dx
  have hb00_l : coord2 0 0 Dx + coord2 1 0 Dx = 0 := counit_left_coord e hεg x 0
  have hb01_l : coord2 0 1 Dx + coord2 1 1 Dx = 0 := counit_left_coord e hεg x 1
  have hb02_l : coord2 0 2 Dx + coord2 1 2 Dx = 1 := counit_left_coord e hεg x 2
  have hb03_l : coord2 0 3 Dx + coord2 1 3 Dx = 0 := counit_left_coord e hεg x 3
  have hb00_r : coord2 0 0 Dx + coord2 0 1 Dx = 0 := counit_right_coord e hεg x 0
  have hb20_r : coord2 2 0 Dx + coord2 2 1 Dx = 1 := counit_right_coord e hεg x 2
  have hb30_r : coord2 3 0 Dx + coord2 3 1 Dx = 0 := counit_right_coord e hεg x 3
  -- Step 2A: B0 = 0
  have hDx2 : Dx * Dx = 0 := by rw [← map_mul, x_mul_x, map_zero]
  have hb01_eq : coord2 0 1 Dx = -coord2 0 0 Dx := by linear_combination hb00_r
  have hb10_eq : coord2 1 0 Dx = -coord2 0 0 Dx := by linear_combination hb00_l
  have hb11_eq : coord2 1 1 Dx = coord2 0 0 Dx := by linear_combination hb01_l - hb00_r
  have hb00_sq : (2 * coord2 0 0 Dx) * (2 * coord2 0 0 Dx) = 0 := by
    have h00 := congrArg (coord2 0 0) hDx2
    rw [map_zero, coord2_mul_00, hb01_eq, hb10_eq, hb11_eq] at h00
    linear_combination h00
  have hb00 : coord2 0 0 Dx = 0 := by
    have h2b := mul_self_eq_zero.mp hb00_sq
    exact (mul_eq_zero.mp h2b).resolve_left h2
  have hb01 : coord2 0 1 Dx = 0 := by linear_combination hb00_r - hb00
  have hb10 : coord2 1 0 Dx = 0 := by linear_combination hb00_l - hb00
  have hb11 : coord2 1 1 Dx = 0 := by linear_combination hb01_l - hb01
  -- Counitality for Dg (deg 0)
  have ha00_l : coord2 0 0 Dg + coord2 1 0 Dg = 0 := counit_left_coord e hεg g 0
  have ha01_l : coord2 0 1 Dg + coord2 1 1 Dg = 1 := counit_left_coord e hεg g 1
  have ha00_r : coord2 0 0 Dg + coord2 0 1 Dg = 0 := counit_right_coord e hεg g 0
  have ha01_eq : coord2 0 1 Dg = -coord2 0 0 Dg := by linear_combination ha00_r
  have ha10_eq : coord2 1 0 Dg = -coord2 0 0 Dg := by linear_combination ha00_l
  have ha11_eq : coord2 1 1 Dg = 1 + coord2 0 0 Dg := by linear_combination ha01_l - ha00_r
  have hb12 : coord2 1 2 Dx = 1 - coord2 0 2 Dx := by linear_combination hb02_l
  have hb13 : coord2 1 3 Dx = -coord2 0 3 Dx := by linear_combination hb03_l
  have hb21 : coord2 2 1 Dx = 1 - coord2 2 0 Dx := by linear_combination hb20_r
  have hb31 : coord2 3 1 Dx = -coord2 3 0 Dx := by linear_combination hb30_r
  -- Step 2B: A0^2 = 1 -> a00 = 0 or 2 * a00 = -1
  have hDg2 : Dg * Dg = 1 := by rw [← map_mul, g_mul_g, map_one]
  have ha00_eq : (2 * coord2 0 0 Dg) * (1 + 2 * coord2 0 0 Dg) = 0 := by
    have h00 := congrArg (coord2 0 0) hDg2
    have h1 : coord2 0 0 (1 : SweedlerAlg k ⊗[k] SweedlerAlg k) = 1 := by
      simp [Algebra.TensorProduct.one_def, coord2_tmul]
    rw [h1, coord2_mul_00, ha01_eq, ha10_eq, ha11_eq] at h00
    linear_combination h00
  -- Step 2C: eliminate 2 * a00 = -1
  have ha00 : coord2 0 0 Dg = 0 := by
    rcases mul_eq_zero.mp ha00_eq with h0 | hm1
    · exact (mul_eq_zero.mp h0).resolve_left h2
    · exfalso
      have hAC : Dg * Dx + Dx * Dg = 0 := by
        rw [← map_mul, ← map_mul, ← map_add, g_mul_x, x_mul_g, add_neg_cancel, map_zero]
      have hac02 := congrArg (coord2 0 2) hAC
      have hac03 := congrArg (coord2 0 3) hAC
      have hac20 := congrArg (coord2 2 0) hAC
      have hac30 := congrArg (coord2 3 0) hAC
      simp only [map_add, map_zero, coord2_mul_02, coord2_mul_03, coord2_mul_20, coord2_mul_30,
        hb00, hb01, hb10, hb11, ha01_eq, ha10_eq, ha11_eq, hb12, hb13, hb21, hb31]
        at hac02 hac03 hac20 hac30
      have h2b02 : 2 * coord2 0 2 Dx = 1 := by
        linear_combination (2 * coord2 0 2 Dx - 1) * hm1 - hac02
      have hb03 : coord2 0 3 Dx = 0 := by
        have h2b : 2 * coord2 0 3 Dx = 0 := by
          linear_combination 2 * coord2 0 3 Dx * hm1 - hac03
        exact (mul_eq_zero.mp h2b).resolve_left h2
      have h2b20 : 2 * coord2 2 0 Dx = 1 := by
        linear_combination (2 * coord2 2 0 Dx - 1) * hm1 - hac20
      have hb30 : coord2 3 0 Dx = 0 := by
        have h2b : 2 * coord2 3 0 Dx = 0 := by
          linear_combination 2 * coord2 3 0 Dx * hm1 - hac30
        exact (mul_eq_zero.mp h2b).resolve_left h2
      have hx22 := congrArg (coord2 2 2) hDx2
      rw [map_zero, coord2_mul_22] at hx22
      simp only [hb00, hb01, hb10, hb11, hb12, hb13, hb21, hb31, hb03, hb30] at hx22
      have hcontra : (1 : k) = 0 := by
        linear_combination 2 * hx22 - 2 * coord2 2 0 Dx * h2b02 - h2b20
      exact one_ne_zero hcontra
  have ha01 : coord2 0 1 Dg = 0 := by linear_combination ha00_r - ha00
  have ha10 : coord2 1 0 Dg = 0 := by linear_combination ha00_l - ha00
  have ha11 : coord2 1 1 Dg = 1 := by linear_combination ha01_l - ha01
  -- Step 2D: B1^2 = 0
  have hx22 := congrArg (coord2 2 2) hDx2
  have hx23 := congrArg (coord2 2 3) hDx2
  have hx32 := congrArg (coord2 3 2) hDx2
  have hx33 := congrArg (coord2 3 3) hDx2
  simp only [map_zero, coord2_mul_22, coord2_mul_23, coord2_mul_32, coord2_mul_33,
    hb00, hb01, hb10, hb11, hb12, hb13, hb21, hb31] at hx22 hx23 hx32 hx33
  have hsum20 : 2 * (coord2 0 2 Dx + coord2 2 0 Dx - 1) = 0 := by
    linear_combination hx22 + hx33
  have hb20 : coord2 2 0 Dx = 1 - coord2 0 2 Dx := by
    have := (mul_eq_zero.mp hsum20).resolve_left h2
    linear_combination this
  have hsum30 : 2 * (coord2 0 3 Dx + coord2 3 0 Dx) = 0 := by
    linear_combination hx23 + hx32
  have hb30 : coord2 3 0 Dx = -coord2 0 3 Dx := by
    have := (mul_eq_zero.mp hsum30).resolve_left h2
    linear_combination this
  have huv : coord2 0 2 Dx * (1 - coord2 0 2 Dx) + coord2 0 3 Dx * coord2 0 3 Dx = 0 := by
    have h2uv : 2 * (coord2 0 2 Dx * (1 - coord2 0 2 Dx) + coord2 0 3 Dx * coord2 0 3 Dx) = 0 := by
      rw [hb20, hb30] at hx22
      linear_combination hx22
    exact (mul_eq_zero.mp h2uv).resolve_left h2
  refine ⟨hb00, hb01, hb10, hb11, ha00, ha01, ha10, ha11,
    coord2 0 2 Dx, coord2 0 3 Dx, huv, rfl, hb12, rfl, hb13, hb20, ?_, hb30, ?_⟩
  · linear_combination hb21 - hb20
  · linear_combination hb31 - hb30

lemma step3_normalize_B1 (h2 : (2 : k) ≠ 0) (e : SweedlerAlg k ≃ₐ[k] H) (hεg : εe e g = 1) :
    ∃ e₂ : SweedlerAlg k ≃ₐ[k] H,
      εe e₂ g = 1 ∧
      coord2 0 0 (Δe e₂ g) = 0 ∧ coord2 0 1 (Δe e₂ g) = 0 ∧
      coord2 1 0 (Δe e₂ g) = 0 ∧ coord2 1 1 (Δe e₂ g) = 1 ∧
      coord2 0 0 (Δe e₂ x) = 0 ∧ coord2 0 1 (Δe e₂ x) = 0 ∧
      coord2 1 0 (Δe e₂ x) = 0 ∧ coord2 1 1 (Δe e₂ x) = 0 ∧
      coord2 0 2 (Δe e₂ x) = 0 ∧ coord2 1 2 (Δe e₂ x) = 1 ∧
      coord2 0 3 (Δe e₂ x) = 0 ∧ coord2 1 3 (Δe e₂ x) = 0 ∧
      coord2 2 0 (Δe e₂ x) = 1 ∧ coord2 2 1 (Δe e₂ x) = 0 ∧
      coord2 3 0 (Δe e₂ x) = 0 ∧ coord2 3 1 (Δe e₂ x) = 0 := by
  rcases step2_deg0_and_B1 h2 e hεg with
    ⟨hb00, hb01, hb10, hb11, ha00, ha01, ha10, ha11, u, v, huv,
      hb02, hb12, hb03, hb13, hb20, hb21, hb30, hb31⟩
  have hex : ∃ a b : k, a * a - b * b ≠ 0 ∧
      a * u - b * v = 0 ∧ a * (1 - u) + b * v = a ∧
      a * v + b * (1 - u) = 0 ∧ -a * v + b * u = b := by
    by_cases hu : u = 1
    · subst hu
      have hv : v = 0 := mul_self_eq_zero.mp (by linear_combination huv)
      refine ⟨0, 1, by norm_num, ?_, ?_, ?_, ?_⟩ <;> simp [hv]
    · have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu
      refine ⟨1, v / (u - 1), ?_, ?_, ?_, ?_, ?_⟩
      · intro h0
        have hnum : (u - 1) * (u - 1) - v * v = 0 := by
          have := congrArg (fun t => t * ((u - 1) * (u - 1))) h0
          field_simp [hu1] at this
          linear_combination this
        have : u - 1 = 0 := by linear_combination -(hnum + huv)
        exact hu1 this
      · field_simp [hu1]; linear_combination -huv
      · field_simp [hu1]; linear_combination huv
      · field_simp [hu1]; ring
      · field_simp [hu1]; ring
  rcases hex with ⟨a, b, hd, hE1, hE2, hE3, hE4⟩
  let φ := scaleAut a b hd
  have hφg : φ g = g := by apply sw_ext <;> simp [φ]
  have hφx : φ x = a • x + b • gx := by apply sw_ext <;> simp [φ]
  refine ⟨φ.trans e, ?_, ?_⟩
  · rw [εe_trans, hφg, hεg]
  · have hΔg := coord2_map_scaleAut_symm a b hd (Δe e g)
    have hΔx := coord2_map_scaleAut_symm a b hd (Δe e (a • x + b • gx))
    rw [Δe_trans, hφg]
    rw [Δe_trans, hφx]
    have hDgx : Δe e gx = Δe e g * Δe e x := by rw [← g_mul_x, map_mul]
    have hgx00 : coord2 0 0 (Δe e gx) = 0 := by
      rw [hDgx, coord2_mul_00, hb00, hb01, hb10, hb11]; ring
    have hgx01 : coord2 0 1 (Δe e gx) = 0 := by
      have hc := counit_right_coord e hεg gx 0
      have h0 : coord1 0 (gx : SweedlerAlg k) = 0 := rfl
      rw [h0, hgx00, zero_add] at hc; exact hc
    have hgx10 : coord2 1 0 (Δe e gx) = 0 := by
      have hc := counit_left_coord e hεg gx 0
      have h0 : coord1 0 (gx : SweedlerAlg k) = 0 := rfl
      rw [h0, hgx00, zero_add] at hc; exact hc
    have hgx11 : coord2 1 1 (Δe e gx) = 0 := by
      have hc := counit_left_coord e hεg gx 1
      have h0 : coord1 1 (gx : SweedlerAlg k) = 0 := rfl
      rw [h0, hgx01, zero_add] at hc; exact hc
    have hgx02 : coord2 0 2 (Δe e gx) = -v := by
      rw [hDgx, coord2_mul_02, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb13]; ring
    have hgx12 : coord2 1 2 (Δe e gx) = v := by
      rw [hDgx, coord2_mul_12, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb03]; ring
    have hgx03 : coord2 0 3 (Δe e gx) = 1 - u := by
      rw [hDgx, coord2_mul_03, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb12]; ring
    have hgx13 : coord2 1 3 (Δe e gx) = u := by
      rw [hDgx, coord2_mul_13, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb02]; ring
    have hgx20 : coord2 2 0 (Δe e gx) = v := by
      rw [hDgx, coord2_mul_20, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb31]; ring
    have hgx21 : coord2 2 1 (Δe e gx) = -v := by
      rw [hDgx, coord2_mul_21, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb30]; ring
    have hgx30 : coord2 3 0 (Δe e gx) = u := by
      rw [hDgx, coord2_mul_30, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb21]; ring
    have hgx31 : coord2 3 1 (Δe e gx) = 1 - u := by
      rw [hDgx, coord2_mul_31, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb20]; ring
    have hz02 : coord2 0 2 (Δe e (a • x + b • gx)) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hb02, hgx02]; linear_combination hE1
    have hz12 : coord2 1 2 (Δe e (a • x + b • gx)) = a := by
      simp only [map_add, map_smul, smul_eq_mul, hb12, hgx12]; linear_combination hE2
    have hz03 : coord2 0 3 (Δe e (a • x + b • gx)) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hb03, hgx03]; linear_combination hE3
    have hz13 : coord2 1 3 (Δe e (a • x + b • gx)) = b := by
      simp only [map_add, map_smul, smul_eq_mul, hb13, hgx13]; linear_combination hE4
    have hz20 : coord2 2 0 (Δe e (a • x + b • gx)) = a := by
      simp only [map_add, map_smul, smul_eq_mul, hb20, hgx20]; linear_combination hE2
    have hz21 : coord2 2 1 (Δe e (a • x + b • gx)) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hb21, hgx21]; linear_combination hE1
    have hz30 : coord2 3 0 (Δe e (a • x + b • gx)) = b := by
      simp only [map_add, map_smul, smul_eq_mul, hb30, hgx30]; linear_combination hE4
    have hz31 : coord2 3 1 (Δe e (a • x + b • gx)) = 0 := by
      simp only [map_add, map_smul, smul_eq_mul, hb31, hgx31]; linear_combination hE3
    refine ⟨hΔg.1.trans ha00, hΔg.2.1.trans ha01, hΔg.2.2.1.trans ha10, hΔg.2.2.2.1.trans ha11,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hΔx.1]; simp [hb00, hgx00]
    · rw [hΔx.2.1]; simp [hb01, hgx01]
    · rw [hΔx.2.2.1]; simp [hb10, hgx10]
    · rw [hΔx.2.2.2.1]; simp [hb11, hgx11]
    · rw [hΔx.2.2.2.2.1, hz02, hz03]; simp
    · rw [hΔx.2.2.2.2.2.2.1, hz12, hz13]; exact div_self hd
    · rw [hΔx.2.2.2.2.2.1, hz02, hz03]; simp
    · rw [hΔx.2.2.2.2.2.2.2.1, hz12, hz13]; rw [div_eq_iff hd]; ring
    · rw [hΔx.2.2.2.2.2.2.2.2.1, hz20, hz30]; exact div_self hd
    · rw [hΔx.2.2.2.2.2.2.2.2.2.2.1, hz21, hz31]; simp
    · rw [hΔx.2.2.2.2.2.2.2.2.2.1, hz20, hz30]; rw [div_eq_iff hd]; ring
    · rw [hΔx.2.2.2.2.2.2.2.2.2.2.2, hz21, hz31]; simp

lemma step4_kill_A1_A2_B2 (h2 : (2 : k) ≠ 0) (e : SweedlerAlg k ≃ₐ[k] H)
    (hεg : εe e g = 1)
    (ha00 : coord2 0 0 (Δe e g) = 0) (ha01 : coord2 0 1 (Δe e g) = 0)
    (ha10 : coord2 1 0 (Δe e g) = 0) (ha11 : coord2 1 1 (Δe e g) = 1)
    (hb00 : coord2 0 0 (Δe e x) = 0) (hb01 : coord2 0 1 (Δe e x) = 0)
    (hb10 : coord2 1 0 (Δe e x) = 0) (hb11 : coord2 1 1 (Δe e x) = 0)
    (hb02 : coord2 0 2 (Δe e x) = 0) (hb12 : coord2 1 2 (Δe e x) = 1)
    (hb03 : coord2 0 3 (Δe e x) = 0) (hb13 : coord2 1 3 (Δe e x) = 0)
    (hb20 : coord2 2 0 (Δe e x) = 1) (hb21 : coord2 2 1 (Δe e x) = 0)
    (hb30 : coord2 3 0 (Δe e x) = 0) (hb31 : coord2 3 1 (Δe e x) = 0) :
    ∃ e₃ : SweedlerAlg k ≃ₐ[k] H,
      εe e₃ g = 1 ∧
      Δe e₃ g = g ⊗ₜ[k] g ∧
      Δe e₃ x = g ⊗ₜ[k] x + x ⊗ₜ[k] 1 := by
  have hD1 : Δe e 1 = (1 : SweedlerAlg k) ⊗ₜ[k] 1 := by
    rw [map_one, Algebra.TensorProduct.one_def]
  have hDgx : Δe e gx = Δe e g * Δe e x := by rw [← g_mul_x, map_mul]
  have hgx00 : coord2 0 0 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_00, hb00, hb01, hb10, hb11]; ring
  have hgx01 : coord2 0 1 (Δe e gx) = 0 := by
    have hc := counit_right_coord e hεg gx 0
    have h0 : coord1 0 (gx : SweedlerAlg k) = 0 := rfl
    rw [h0, hgx00, zero_add] at hc; exact hc
  have hgx10 : coord2 1 0 (Δe e gx) = 0 := by
    have hc := counit_left_coord e hεg gx 0
    have h0 : coord1 0 (gx : SweedlerAlg k) = 0 := rfl
    rw [h0, hgx00, zero_add] at hc; exact hc
  have hgx11 : coord2 1 1 (Δe e gx) = 0 := by
    have hc := counit_left_coord e hεg gx 1
    have h0 : coord1 1 (gx : SweedlerAlg k) = 0 := rfl
    rw [h0, hgx01, zero_add] at hc; exact hc
  have hgx02 : coord2 0 2 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_02, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb13]; ring
  have hgx12 : coord2 1 2 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_12, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb03]; ring
  have hgx03 : coord2 0 3 (Δe e gx) = 1 := by
    rw [hDgx, coord2_mul_03, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb12]; ring
  have hgx13 : coord2 1 3 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_13, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb02]; ring
  have hgx20 : coord2 2 0 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_20, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb31]; ring
  have hgx21 : coord2 2 1 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_21, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb30]; ring
  have hgx30 : coord2 3 0 (Δe e gx) = 0 := by
    rw [hDgx, coord2_mul_30, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb21]; ring
  have hgx31 : coord2 3 1 (Δe e gx) = 1 := by
    rw [hDgx, coord2_mul_31, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11, hb20]; ring
  -- Step 3B: Coassociativity of Δe e g at (0, 0, 2) and (0, 3, 0) gives a02 = 0 and a30 = 0
  have hca := Δe_coassoc e g
  have hca_coord : ∀ p q r : Fin 4,
      ∑ i : Fin 4, ∑ j : Fin 4,
        coord2 i j (Δe e g) * (coord2 p q (Δe e (basis i)) * coord1 r (basis j)) =
      ∑ i : Fin 4, ∑ j : Fin 4,
        coord2 i j (Δe e g) * (coord1 p (basis i) * coord2 q r (Δe e (basis j))) := by
    intro p q r
    have hEq := congrArg (coord3 p q r) hca
    conv_lhs at hEq => rw [tensor_decomp (Δe e g)]
    conv_rhs at hEq => rw [tensor_decomp (Δe e g)]
    simp only [map_sum, map_smul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
      AlgHom.toLinearMap_apply, coord3_assoc_tmul, coord3_tmul, smul_eq_mul] at hEq
    exact hEq
  have ha02 : coord2 0 2 (Δe e g) = 0 := by
    have h := hca_coord 0 0 2
    simp only [Fin.sum_univ_four, basis, hD1, coord2_tmul, ha00, ha01, ha10, ha11,
      hb00, hb02, hgx00, hgx02] at h
    simpa using h
  have ha30 : coord2 3 0 (Δe e g) = 0 := by
    have h := hca_coord 0 3 0
    simp only [Fin.sum_univ_four, basis, hD1, coord2_tmul, ha00, ha01, ha10, ha11,
      hb03, hb30, hgx03, hgx30] at h
    simpa using h
  have ha12 : coord2 1 2 (Δe e g) = 0 := by
    have hc := counit_left_coord e hεg g 2
    have h0 : coord1 2 (g : SweedlerAlg k) = 0 := rfl
    rw [h0, ha02, zero_add] at hc; exact hc
  have ha31 : coord2 3 1 (Δe e g) = 0 := by
    have hc := counit_right_coord e hεg g 3
    have h0 : coord1 3 (g : SweedlerAlg k) = 0 := rfl
    rw [h0, ha30, zero_add] at hc; exact hc
  have ha13 : coord2 1 3 (Δe e g) = -coord2 0 3 (Δe e g) := by
    have hc := counit_left_coord e hεg g 3
    have h0 : coord1 3 (g : SweedlerAlg k) = 0 := rfl
    rw [h0] at hc; linear_combination hc
  have ha21 : coord2 2 1 (Δe e g) = -coord2 2 0 (Δe e g) := by
    have hc := counit_right_coord e hεg g 2
    have h0 : coord1 2 (g : SweedlerAlg k) = 0 := rfl
    rw [h0] at hc; linear_combination hc
  -- Step 3C: Conjugate by shiftAut (-a20) (-a03) to kill A1
  set c2 := -coord2 2 0 (Δe e g)
  set c1 := -coord2 0 3 (Δe e g)
  let φ := shiftAut c2 c1
  let e₃ := φ.trans e
  have hφg : φ g = g + c2 • x + c1 • gx := by apply sw_ext <;> simp [φ]
  have hφx : φ x = x := by apply sw_ext <;> simp [φ]
  have hε₃g : εe e₃ g = 1 := by
    rw [εe_trans, hφg, εe_eq_std e hεg]
    simp
  have hDg' := coord2_map_shiftAut_symm c2 c1 (Δe e (g + c2 • x + c1 • gx))
  have hDx' := coord2_map_shiftAut_symm c2 c1 (Δe e x)
  have hg_eq : Δe e₃ g = Algebra.TensorProduct.map φ.symm.toAlgHom φ.symm.toAlgHom
      (Δe e (g + c2 • x + c1 • gx)) := by rw [Δe_trans, hφg]
  have hx_eq : Δe e₃ x = Algebra.TensorProduct.map φ.symm.toAlgHom φ.symm.toAlgHom (Δe e x) := by
    rw [Δe_trans, hφx]
  -- All degree-0 and degree-1 coordinates of Δe e₃ g and Δe e₃ x
  have g00 : coord2 0 0 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.1]; simp [ha00, hb00, hgx00]
  have g01 : coord2 0 1 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.1]; simp [ha01, hb01, hgx01]
  have g10 : coord2 1 0 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.1]; simp [ha10, hb10, hgx10]
  have g11 : coord2 1 1 (Δe e₃ g) = 1 := by
    rw [hg_eq, hDg'.2.2.2.1]; simp [ha11, hb11, hgx11]
  have g02 : coord2 0 2 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.1]; simp [ha02, hb02, hgx02, ha01, hb01, hgx01]
  have g03 : coord2 0 3 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.1]; simp [hb03, hgx03, ha01, hb01, hgx01, c1]
  have g12 : coord2 1 2 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.1]; simp [ha12, hb12, hgx12, ha11, hb11, hgx11]
  have g13 : coord2 1 3 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.2.1]; simp [ha13, hb13, hgx13, ha11, hb11, hgx11, c1]
  have g20 : coord2 2 0 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.2.2.1]; simp [hb20, hgx20, ha10, hb10, hgx10, c2]
  have g30 : coord2 3 0 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.2.2.2.1]; simp [ha30, hb30, hgx30, ha10, hb10, hgx10]
  have g21 : coord2 2 1 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.2.2.2.2.1]; simp [ha21, hb21, hgx21, ha11, hb11, hgx11, c2]
  have g31 : coord2 3 1 (Δe e₃ g) = 0 := by
    rw [hg_eq, hDg'.2.2.2.2.2.2.2.2.2.2.2]; simp [ha31, hb31, hgx31, ha11, hb11, hgx11]
  have x00 : coord2 0 0 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.1, hb00]
  have x01 : coord2 0 1 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.1, hb01]
  have x10 : coord2 1 0 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.1, hb10]
  have x11 : coord2 1 1 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.1, hb11]
  have x02 : coord2 0 2 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.1, hb02, hb01]; ring
  have x03 : coord2 0 3 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.2.1, hb03, hb01]; ring
  have x12 : coord2 1 2 (Δe e₃ x) = 1 := by rw [hx_eq, hDx'.2.2.2.2.2.2.1, hb12, hb11]; ring
  have x13 : coord2 1 3 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.2.2.2.1, hb13, hb11]; ring
  have x20 : coord2 2 0 (Δe e₃ x) = 1 := by rw [hx_eq, hDx'.2.2.2.2.2.2.2.2.1, hb20, hb10]; ring
  have x30 : coord2 3 0 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.2.2.2.2.2.1, hb30, hb10]; ring
  have x21 : coord2 2 1 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.2.2.2.2.2.2.1, hb21, hb11]; ring
  have x31 : coord2 3 1 (Δe e₃ x) = 0 := by rw [hx_eq, hDx'.2.2.2.2.2.2.2.2.2.2.2, hb31, hb11]; ring
  -- Step 4: Δe e₃ g ^ 2 = 1 -> A2 = 0; Δe e₃ g * Δe e₃ x + Δe e₃ x * Δe e₃ g = 0 -> B2 = 0
  have hDg3_sq : Δe e₃ g * Δe e₃ g = 1 := by rw [← map_mul, g_mul_g, map_one]
  have hAC3 : Δe e₃ g * Δe e₃ x + Δe e₃ x * Δe e₃ g = 0 := by
    rw [← map_mul, ← map_mul, ← map_add, g_mul_x, x_mul_g, add_neg_cancel, map_zero]
  have h1_22 : coord2 2 2 (1 : SweedlerAlg k ⊗[k] SweedlerAlg k) = 0 := by
    simp [Algebra.TensorProduct.one_def, coord2_tmul]
  have h1_23 : coord2 2 3 (1 : SweedlerAlg k ⊗[k] SweedlerAlg k) = 0 := by
    simp [Algebra.TensorProduct.one_def, coord2_tmul]
  have h1_32 : coord2 3 2 (1 : SweedlerAlg k ⊗[k] SweedlerAlg k) = 0 := by
    simp [Algebra.TensorProduct.one_def, coord2_tmul]
  have h1_33 : coord2 3 3 (1 : SweedlerAlg k ⊗[k] SweedlerAlg k) = 0 := by
    simp [Algebra.TensorProduct.one_def, coord2_tmul]
  have g33 : coord2 3 3 (Δe e₃ g) = 0 := by
    have h := congrArg (coord2 2 2) hDg3_sq
    rw [h1_22, coord2_mul_22, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21, g30, g31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 3 3 (Δe e₃ g) = 0)).resolve_left h2
  have g32 : coord2 3 2 (Δe e₃ g) = 0 := by
    have h := congrArg (coord2 2 3) hDg3_sq
    rw [h1_23, coord2_mul_23, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21, g30, g31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 3 2 (Δe e₃ g) = 0)).resolve_left h2
  have g23 : coord2 2 3 (Δe e₃ g) = 0 := by
    have h := congrArg (coord2 3 2) hDg3_sq
    rw [h1_32, coord2_mul_32, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21, g30, g31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 2 3 (Δe e₃ g) = 0)).resolve_left h2
  have g22 : coord2 2 2 (Δe e₃ g) = 0 := by
    have h := congrArg (coord2 3 3) hDg3_sq
    rw [h1_33, coord2_mul_33, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21, g30, g31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 2 2 (Δe e₃ g) = 0)).resolve_left h2
  have x33 : coord2 3 3 (Δe e₃ x) = 0 := by
    have h := congrArg (coord2 2 2) hAC3
    simp only [map_add, map_zero, coord2_mul_22, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21,
      g30, g31, g22, g23, g32, g33, x00, x01, x10, x11, x02, x03, x12, x13, x20, x21, x30, x31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 3 3 (Δe e₃ x) = 0)).resolve_left h2
  have x32 : coord2 3 2 (Δe e₃ x) = 0 := by
    have h := congrArg (coord2 2 3) hAC3
    simp only [map_add, map_zero, coord2_mul_23, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21,
      g30, g31, g22, g23, g32, g33, x00, x01, x10, x11, x02, x03, x12, x13, x20, x21, x30, x31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 3 2 (Δe e₃ x) = 0)).resolve_left h2
  have x23 : coord2 2 3 (Δe e₃ x) = 0 := by
    have h := congrArg (coord2 3 2) hAC3
    simp only [map_add, map_zero, coord2_mul_32, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21,
      g30, g31, g22, g23, g32, g33, x00, x01, x10, x11, x02, x03, x12, x13, x20, x21, x30, x31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 2 3 (Δe e₃ x) = 0)).resolve_left h2
  have x22 : coord2 2 2 (Δe e₃ x) = 0 := by
    have h := congrArg (coord2 3 3) hAC3
    simp only [map_add, map_zero, coord2_mul_33, g00, g01, g10, g11, g02, g03, g12, g13, g20, g21,
      g30, g31, g22, g23, g32, g33, x00, x01, x10, x11, x02, x03, x12, x13, x20, x21, x30, x31] at h
    exact (mul_eq_zero.mp (by linear_combination h : 2 * coord2 2 2 (Δe e₃ x) = 0)).resolve_left h2
  refine ⟨e₃, hε₃g, ?_, ?_⟩
  · apply tensor_ext
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using g00
    | ⟨0, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using g01
    | ⟨0, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using g02
    | ⟨0, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using g03
    | ⟨1, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using g10
    | ⟨1, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using g11
    | ⟨1, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using g12
    | ⟨1, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using g13
    | ⟨2, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using g20
    | ⟨2, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using g21
    | ⟨2, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using g22
    | ⟨2, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using g23
    | ⟨3, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using g30
    | ⟨3, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using g31
    | ⟨3, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using g32
    | ⟨3, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using g33
  · apply tensor_ext
    intro i j
    match i, j with
    | ⟨0, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using x00
    | ⟨0, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using x01
    | ⟨0, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using x02
    | ⟨0, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using x03
    | ⟨1, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using x10
    | ⟨1, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using x11
    | ⟨1, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using x12
    | ⟨1, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using x13
    | ⟨2, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using x20
    | ⟨2, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using x21
    | ⟨2, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using x22
    | ⟨2, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using x23
    | ⟨3, _⟩, ⟨0, _⟩ => simpa [coord2_tmul] using x30
    | ⟨3, _⟩, ⟨1, _⟩ => simpa [coord2_tmul] using x31
    | ⟨3, _⟩, ⟨2, _⟩ => simpa [coord2_tmul] using x32
    | ⟨3, _⟩, ⟨3, _⟩ => simpa [coord2_tmul] using x33

def bialgEquiv_of_std (e : SweedlerAlg k ≃ₐ[k] H)
    (hεg : εe e g = 1)
    (hΔg : Δe e g = g ⊗ₜ[k] g)
    (hΔx : Δe e x = g ⊗ₜ[k] x + x ⊗ₜ[k] 1) :
    BialgEquiv k (SweedlerAlg k) H := by
  refine BialgEquiv.ofAlgEquiv e ?_ ?_
  · apply AlgHom.ext
    intro a
    change εe e a = a.c1 + a.cg
    exact εe_eq_std e hεg a
  · apply AlgHom.ext
    intro a
    have hmap : ∀ u : SweedlerAlg k,
        Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (Δe e u) =
        Bialgebra.comulAlgHom k H (e u) := by
      intro u
      simp only [Δe, AlgHom.comp_apply]
      rw [map_map_eq]
      have hid : e.toAlgHom.comp e.symm.toAlgHom = AlgHom.id k H := by
        ext v; simp
      rw [hid, Algebra.TensorProduct.map_id, AlgHom.id_apply]
      rfl
    have h1 : Bialgebra.comulAlgHom k H (e 1) = e 1 ⊗ₜ[k] e 1 := by
      rw [map_one, map_one, Algebra.TensorProduct.one_def]
    have hg : Bialgebra.comulAlgHom k H (e g) = e g ⊗ₜ[k] e g := by
      rw [← hmap g, hΔg, Algebra.TensorProduct.map_tmul]
      rfl
    have hx : Bialgebra.comulAlgHom k H (e x) = e g ⊗ₜ[k] e x + e x ⊗ₜ[k] e 1 := by
      rw [← hmap x, hΔx, map_add, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.map_tmul]
      rfl
    have hgx : Bialgebra.comulAlgHom k H (e gx) = e 1 ⊗ₜ[k] e gx + e gx ⊗ₜ[k] e g := by
      rw [← g_mul_x, map_mul, map_mul, hg, hx, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, ← map_mul, g_mul_g, ← map_mul, g_mul_x,
        ← map_mul, mul_one]
    change Algebra.TensorProduct.map e.toAlgHom e.toAlgHom (stdComul a) =
      Bialgebra.comulAlgHom k H (e a)
    conv_rhs => rw [sw_decomp a]
    simp only [stdComul, LinearMap.coe_mk, AddHom.coe_mk, map_add, map_smul,
      Algebra.TensorProduct.map_tmul, AlgEquiv.toAlgHom_apply, h1, hg, hx, hgx]

end Pullback

theorem sol : type_of% @OMA.S_mo_485911.main := by
  intro k _ h2 H _ _ ⟨e0⟩
  rcases step1_counit e0.symm with ⟨e1, hε1⟩
  rcases step3_normalize_B1 h2 e1 hε1 with
    ⟨e2, hε2, ha00, ha01, ha10, ha11, hb00, hb01, hb10, hb11,
      hb02, hb12, hb03, hb13, hb20, hb21, hb30, hb31⟩
  rcases step4_kill_A1_A2_B2 h2 e2 hε2 ha00 ha01 ha10 ha11 hb00 hb01 hb10 hb11
      hb02 hb12 hb03 hb13 hb20 hb21 hb30 hb31 with ⟨e3, hε3, hΔg, hΔx⟩
  exact ⟨bialgEquiv_of_std e3 hε3 hΔg hΔx⟩

end MO485911

theorem OMA.solution : type_of% @OMA.S_mo_485911.main := MO485911.sol
