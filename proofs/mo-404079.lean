import OMAStatements.S_mo_404079
import Mathlib

-- Disproof: for every regular semisimple rotation rot c s, the class meets the codimension 2
-- affine subspace X 0 0 = X 1 1, X 1 1 - X 2 2 = (1 - c) / 3 in exactly 8 points, the rotations
-- with the same angle about the axes (+-2/3, +-2/3, +-1/3), each conjugated from rot c s explicitly.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_404079
open OMA.S_mo_404079

/-- The rotation with cosine `c` and sine `s` about the axis `(x, y, z)`. -/
def R (c s x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![c + (1 - c) * x * x, (1 - c) * x * y - s * z, (1 - c) * x * z + s * y;
     (1 - c) * y * x + s * z, c + (1 - c) * y * y, (1 - c) * y * z - s * x;
     (1 - c) * z * x - s * y, (1 - c) * z * y + s * x, c + (1 - c) * z * z]

lemma inv_eq {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) : h⁻¹ = h.transpose :=
  Matrix.inv_eq_left_inv hh.1

lemma adj_eq {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) : h.adjugate = h.transpose := by
  rw [← inv_eq hh, Matrix.inv_def, hh.2]
  simp

/-- Conjugating `rot c s` by `h` gives the rotation about the third column of `h`. -/
lemma conj_eq {h : Matrix (Fin 3) (Fin 3) ℂ} (hh : h ∈ SO3) (c s : ℂ) :
    h * rot c s * h⁻¹ = R c s (h 0 2) (h 1 2) (h 2 2) := by
  have hO : h * h.transpose = 1 := by
    rw [← inv_eq hh]
    exact Matrix.mul_nonsing_inv _ (by rw [hh.2]; exact isUnit_one)
  have hA := adj_eq hh
  rw [Matrix.adjugate_fin_three] at hA
  have o00 := congrFun (congrFun hO 0) 0
  have o01 := congrFun (congrFun hO 0) 1
  have o02 := congrFun (congrFun hO 0) 2
  have o10 := congrFun (congrFun hO 1) 0
  have o11 := congrFun (congrFun hO 1) 1
  have o12 := congrFun (congrFun hO 1) 2
  have o20 := congrFun (congrFun hO 2) 0
  have o21 := congrFun (congrFun hO 2) 1
  have o22 := congrFun (congrFun hO 2) 2
  have a20 := congrFun (congrFun hA 2) 0
  have a21 := congrFun (congrFun hA 2) 1
  have a22 := congrFun (congrFun hA 2) 2
  simp [Matrix.mul_apply, Fin.sum_univ_three] at o00 o01 o02 o10 o11 o12 o20 o21 o22
  simp at a20 a21 a22
  rw [inv_eq hh]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three, rot, R]
  · linear_combination c * o00
  · linear_combination c * o01 - s * a22
  · linear_combination c * o02 + s * a21
  · linear_combination c * o10 + s * a22
  · linear_combination c * o11
  · linear_combination c * o12 - s * a20
  · linear_combination c * o20 - s * a21
  · linear_combination c * o21 + s * a20
  · linear_combination c * o22

/-- An element of `SO(3, ℂ)` with third column `(x, y, z)` when `x ^ 2 = y ^ 2 = 4 / 9` and
`z ^ 2 = 1 / 9`. -/
noncomputable def hmat (x y z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![x * (27 * x * y * z / 4) / 2, x, x;
     -(y * (27 * x * y * z / 4)), -(y / 2), y;
     2 * z * (27 * x * y * z / 4), -(2 * z), z]

/-- The eight sign choices for the axis `(±2/3, ±2/3, ±1/3)`. -/
noncomputable def T : Finset (ℂ × ℂ × ℂ) :=
  ({2 / 3, -(2 / 3)} : Finset ℂ) ×ˢ (({2 / 3, -(2 / 3)} : Finset ℂ) ×ˢ ({1 / 3, -(1 / 3)} : Finset ℂ))

lemma T_card : T.card = 8 := by
  have h1 : (2 / 3 : ℂ) ≠ -(2 / 3) := by norm_num
  have h2 : (1 / 3 : ℂ) ≠ -(1 / 3) := by norm_num
  rw [T, Finset.card_product, Finset.card_product, Finset.card_pair h1, Finset.card_pair h2]

lemma mem_T {x y z : ℂ} : (x, y, z) ∈ T ↔
    (x = 2 / 3 ∨ x = -(2 / 3)) ∧ (y = 2 / 3 ∨ y = -(2 / 3)) ∧ (z = 1 / 3 ∨ z = -(1 / 3)) := by
  simp [T]

lemma hmat_mem {x y z : ℂ} (hp : (x, y, z) ∈ T) : hmat x y z ∈ SO3 := by
  rw [mem_T] at hp
  obtain ⟨hx, hy, hz⟩ := hp
  refine ⟨?_, ?_⟩
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      (ext i j; fin_cases i <;> fin_cases j <;>
        simp [hmat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num)
  · rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> rcases hz with rfl | rfl <;>
      (simp [hmat, Matrix.det_fin_three]; norm_num)

/-- The first linear form, `X ↦ X 0 0 - X 1 1`. -/
def form1 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun X := X 0 0 - X 1 1
  map_add' X Y := by simp; ring
  map_smul' a X := by simp; ring

/-- The second linear form, `X ↦ X 1 1 - X 2 2`. -/
def form2 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ where
  toFun X := X 1 1 - X 2 2
  map_add' X Y := by simp; ring
  map_smul' a X := by simp; ring

lemma lin_indep : LinearIndependent ℂ ![form1, form2] := by
  rw [LinearIndependent.pair_iff]
  intro a b hab
  have e1 := LinearMap.congr_fun hab !![1, 0, 0; 0, 0, 0; 0, 0, 0]
  have e2 := LinearMap.congr_fun hab !![0, 0, 0; 0, 0, 0; 0, 0, 1]
  simp [form1, form2] at e1 e2
  exact ⟨e1, e2⟩

lemma R_inj {c s : ℂ} (hs : s ≠ 0) {x y z x2 y2 z2 : ℂ} (h : R c s x y z = R c s x2 y2 z2) :
    x = x2 ∧ y = y2 ∧ z = z2 := by
  have e21 := congrFun (congrFun h 2) 1
  have e12 := congrFun (congrFun h 1) 2
  have e02 := congrFun (congrFun h 0) 2
  have e20 := congrFun (congrFun h 2) 0
  have e10 := congrFun (congrFun h 1) 0
  have e01 := congrFun (congrFun h 0) 1
  simp [R] at e21 e12 e02 e20 e10 e01
  have hx : s * (x - x2) = 0 := by linear_combination (e21 - e12) / 2
  have hy : s * (y - y2) = 0 := by linear_combination (e02 - e20) / 2
  have hz : s * (z - z2) = 0 := by linear_combination (e10 - e01) / 2
  rcases mul_eq_zero.1 hx with h1 | h1
  · exact absurd h1 hs
  rcases mul_eq_zero.1 hy with h2 | h2
  · exact absurd h2 hs
  rcases mul_eq_zero.1 hz with h3 | h3
  · exact absurd h3 hs
  exact ⟨by linear_combination h1, by linear_combination h2, by linear_combination h3⟩

lemma sq_cases {x a : ℂ} (h : x * x = a * a) : x = a ∨ x = -a := by
  have : (x - a) * (x + a) = 0 := by linear_combination h
  rcases mul_eq_zero.1 this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

/-- The section of the class of `rot c s` by the two hyperplanes is the 8 rotations about the
axes `(±2/3, ±2/3, ±1/3)`. -/
lemma section_eq {c s : ℂ} (hcs : c ^ 2 + s ^ 2 = 1) (hs : s ≠ 0) :
    cl (rot c s) ∩ {X | form1 X = 0 ∧ form2 X = (1 - c) / 3} =
      (fun p : ℂ × ℂ × ℂ => R c s p.1 p.2.1 p.2.2) '' (T : Set (ℂ × ℂ × ℂ)) := by
  have hc : 1 - c ≠ 0 := by
    intro h0
    have : s ^ 2 = 0 := by linear_combination hcs + (1 + c) * h0
    exact hs (pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this)
  ext X
  constructor
  · rintro ⟨⟨h, hh, rfl⟩, h1, h2⟩
    rw [conj_eq hh] at h1 h2 ⊢
    have hn := congrFun (congrFun hh.1 2) 2
    simp [Matrix.mul_apply, Fin.sum_univ_three] at hn
    simp [form1, form2, R] at h1 h2
    have hxy : (1 - c) * (h 0 2 * h 0 2 - h 1 2 * h 1 2) = 0 := by linear_combination h1
    have hyz : (1 - c) * (h 1 2 * h 1 2 - h 2 2 * h 2 2 - 1 / 3) = 0 := by
      linear_combination h2
    have hxy2 := (mul_eq_zero.1 hxy).resolve_left hc
    have hyz2 := (mul_eq_zero.1 hyz).resolve_left hc
    refine ⟨(h 0 2, h 1 2, h 2 2), ?_, rfl⟩
    rw [Finset.mem_coe, mem_T]
    refine ⟨sq_cases ?_, sq_cases ?_, sq_cases ?_⟩
    · linear_combination (hn + 2 * hxy2 + hyz2) / 3
    · linear_combination (hn - hxy2 + hyz2) / 3
    · linear_combination (hn - hxy2 - 2 * hyz2) / 3
  · rintro ⟨⟨x, y, z⟩, hp, rfl⟩
    have hm := hmat_mem hp
    refine ⟨⟨hmat x y z, hm, ?_⟩, ?_⟩
    · rw [conj_eq hm]
      simp [hmat]
    · rw [Finset.mem_coe, mem_T] at hp
      obtain ⟨hx, hy, hz⟩ := hp
      have hx2 : x * x = 4 / 9 := by rcases hx with rfl | rfl <;> norm_num
      have hy2 : y * y = 4 / 9 := by rcases hy with rfl | rfl <;> norm_num
      have hz2 : z * z = 1 / 9 := by rcases hz with rfl | rfl <;> norm_num
      simp [form1, form2, R]
      constructor
      · linear_combination (1 - c) * (hx2 - hy2)
      · linear_combination (1 - c) * (hy2 - hz2)

theorem solution : ¬ (∃ c s : ℂ, c ^ 2 + s ^ 2 = 1 ∧ s ≠ 0 ∧
    ∀ (f1 f2 : Matrix (Fin 3) (Fin 3) ℂ →ₗ[ℂ] ℂ) (a b : ℂ), LinearIndependent ℂ ![f1, f2] →
      (cl (rot c s) ∩ {X | f1 X = a ∧ f2 X = b}).Finite →
      (cl (rot c s) ∩ {X | f1 X = a ∧ f2 X = b}).ncard ≤ 2) := by
  rintro ⟨c, s, hcs, hs, H⟩
  have hset := section_eq hcs hs
  have hinj : Set.InjOn (fun p : ℂ × ℂ × ℂ => R c s p.1 p.2.1 p.2.2) (T : Set (ℂ × ℂ × ℂ)) := by
    rintro ⟨x, y, z⟩ _ ⟨x2, y2, z2⟩ _ h
    have h' : R c s x y z = R c s x2 y2 z2 := h
    obtain ⟨h1, h2, h3⟩ := R_inj hs h'
    simp [h1, h2, h3]
  have hfin : (cl (rot c s) ∩ {X | form1 X = 0 ∧ form2 X = (1 - c) / 3}).Finite := by
    rw [hset]
    exact T.finite_toSet.image _
  have h8 := H form1 form2 0 ((1 - c) / 3) lin_indep hfin
  rw [hset, hinj.ncard_image, Set.ncard_coe_finset, T_card] at h8
  norm_num at h8

end OMA.P_mo_404079

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_404079.main) := OMA.P_mo_404079.solution
