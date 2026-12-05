import OMAStatements.S_mo_307217
open OMA.S_mo_307217 Set

namespace ComplexBlocks

abbrev M := Matrix (Fin 4) (Fin 4) ℝ
abbrev P := Fin 4 → ℂ

def x : Fin 4 → ℝ := ![-1,0,0,0]
def y : Fin 4 → ℝ := ![0,0,-1,0]

def mat (p : P) : M :=
  !![(p 0).re, -(p 0).im, (p 2).re, -(p 2).im;
     (p 0).im, (p 0).re, (p 2).im, (p 2).re;
     (p 1).re, -(p 1).im, (p 3).re, -(p 3).im;
     (p 1).im, (p 1).re, (p 3).im, (p 3).re]

def detC (p : P) := p 0 * p 3 - p 1 * p 2

lemma det_mat (p : P) : (mat p).det = Complex.normSq (detC p) := by
  rw [Matrix.det_succ_row_zero]
  simp [mat,detC,Matrix.det_fin_three,Fin.sum_univ_four,Fin.succAbove,
    Matrix.submatrix_apply,Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

lemma equations (B : M) : B ∈ S x y ↔
    B 0 1 = -B 1 0 ∧ B 1 1 = B 0 0 ∧ B 2 1 = -B 3 0 ∧ B 3 1 = B 2 0 ∧
    B 0 3 = -B 1 2 ∧ B 1 3 = B 0 2 ∧ B 2 3 = -B 3 2 ∧ B 3 3 = B 2 2 := by
  simp [S,A,x,y,funext_iff,Fin.forall_fin_succ,
    Matrix.col_apply,Matrix.mul_apply,Fin.sum_univ_four,Pi.single_apply]
  constructor
  · rintro ⟨⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩
    exact ⟨⟨by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith,by linarith,by linarith⟩

lemma image_eq : mat '' {p | detC p ≠ 0} = S x y ∩ {B : M | B.det ≠ 0} := by
  ext B
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨(equations _).mpr (by simp [mat]),by simpa [det_mat] using hp⟩
  · rintro ⟨hB,hd⟩
    obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8⟩ := (equations _).mp hB
    let p : P := ![⟨B 0 0,B 1 0⟩,⟨B 2 0,B 3 0⟩,⟨B 0 2,B 1 2⟩,⟨B 2 2,B 3 2⟩]
    have h : mat p = B := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat,p,h1,h2,h3,h4,h5,h6,h7,h8]
    refine ⟨p,?_,h⟩
    change detC p ≠ 0
    change B.det ≠ 0 at hd
    rwa [← h,det_mat,ne_eq,Complex.normSq_eq_zero] at hd

lemma continuous_mat : Continuous mat := by
  apply continuous_matrix
  intro i j
  fin_cases i <;> fin_cases j <;> first
    | exact Complex.continuous_re.comp (continuous_apply _)
    | exact Complex.continuous_im.comp (continuous_apply _)
    | exact (Complex.continuous_im.comp (continuous_apply _)).neg

lemma connected_complex : IsConnected {p : P | detC p ≠ 0} := by
  refine ⟨⟨![1,0,0,1],by simp [detC]⟩,?_⟩
  apply isPreconnected_of_forall_pair
  intro p hp q hq
  let line (t : ℂ) : P := fun i => p i + t*(q i-p i)
  let c (i : Fin 4) := Polynomial.C (p i) + Polynomial.X * Polynomial.C (q i-p i)
  let D := c 0*c 3 - c 1*c 2
  have ev (t : ℂ) : D.eval t = detC (line t) := by simp [D,c,line,detC]
  have l0 : line 0 = p := by ext i; simp [line]
  have l1 : line 1 = q := by ext i; simp [line]
  have hn : D ≠ 0 := by
    intro h
    exact hp (by rw [← l0, ← ev, h]; simp)
  let Z := {t : ℂ | D.IsRoot t}
  have hc : IsPreconnected Zᶜ :=
    ((D.finite_setOfPred_isRoot hn).countable.isPathConnected_compl_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num)).isConnected.isPreconnected
  have hl : Continuous line := by unfold line; fun_prop
  refine ⟨line '' Zᶜ,?_,⟨0,?_,l0⟩,⟨1,?_,l1⟩,hc.image _ hl.continuousOn⟩
  · rintro _ ⟨t,ht,rfl⟩
    exact fun h => ht ((ev t).trans h)
  · change D.eval 0 ≠ 0
    simpa [ev,l0] using hp
  · change D.eval 1 ≠ 0
    simpa [ev,l1] using hq

end ComplexBlocks

open ComplexBlocks in
theorem OMA.solution : type_of% @OMA.S_mo_307217.main := by
  refine ⟨x,y,Or.inl ?_⟩
  let T := S x y ∩ {B : M | B.det ≠ 0}
  have hT : IsConnected T := by
    unfold T
    rw [← ComplexBlocks.image_eq]
    exact connected_complex.image mat continuous_mat.continuousOn
  let : ConnectedSpace T := isConnected_iff_connectedSpace.mp hT
  exact Nat.card_unique
