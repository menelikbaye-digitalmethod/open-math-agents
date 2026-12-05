import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1

/-!
# An inverse-matrix reduction of Caccetta–Häggkvist

The two questions concern a matrix whose positive entries give the arcs.
A counterexample yields a positive vector with strictly positive image under
C = I + k A - J. Restrict repeatedly to the positive support of a boundary
witness. On the resulting principal submatrix, moving along a direction with
nonnegative image cannot reach the boundary. Consequently this matrix is
invertible and its inverse is entrywise nonnegative. The cases k ≤ 2 are
discharged before the split. H1 asks for a directed triangle in this restricted
matrix class; H2 handles longer bounds. Neither hypothesis assumes the
original conjecture, or a cycle or degree bound on the original graph.

The minimum-support argument is related to the fractional total domination
reformulation (St-Louis, Gendron and Hertz, Total domination and the
Caccetta–Häggkvist conjecture). The diagonal correction and the sign-matrix formulation here
are included explicitly. 
-/

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2

open Finset OMA.S_opg_caccetta_haggkvist_conjecture
open scoped BigOperators Matrix

def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (M : Matrix I I ℝ),
    (∀ i, M i i = 0) → (∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
    ∃ a b c, 0 < M a b ∧ 0 < M b c ∧ 0 < M c a

def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] [DecidableEq I] (k : ℕ) (M : Matrix I I ℝ),
    4 ≤ k → (∀ i, M i i = 0) →
    (∀ i j, i ≠ j → M i j = -1 ∨ M i j = (k : ℝ) - 1) →
    (∀ i j, 0 < M i j → M j i ≤ 0) →
    IsUnit M → (∀ i j, 0 ≤ M⁻¹ i j) →
    ∃ t, t ≤ k ∧ 2 ≤ t ∧ ∃ c : Fin t → I, Function.Injective c ∧
      ∀ i, 0 < M (c i) (c (finRotate t i))

theorem monotone_of_boundaryObstruction {I : Type} [Fintype I] (M : Matrix I I ℝ)
    (ob : (∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) ∧
    (∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∃ i, y i = 0) → ¬ (∀ i, 0 < (M *ᵥ y) i))) (z : I → ℝ) (hz : ∀ i, 0 ≤ (M *ᵥ z) i) :
    ∀ i, 0 ≤ z i := by
  classical
  obtain ⟨⟨x, hx, hMx⟩, hbd⟩ := ob
  intro i
  by_contra! hneg
  let s := univ.filter (fun j => z j < 0)
  have hi : i ∈ s := by simpa [s] using hneg
  obtain ⟨j, hj, hmin⟩ := s.exists_min_image (fun l => x l / (-z l)) ⟨i, hi⟩
  have hjneg : z j < 0 := (mem_filter.mp hj).2
  let t := x j / (-z j)
  have ht : 0 < t := div_pos (hx j) (neg_pos.mpr hjneg)
  let y := x + t • z
  have hy (l : I) : 0 ≤ y l := by
    change 0 ≤ x l + t * z l
    by_cases h : z l < 0
    · have hm : t ≤ x l / (-z l) := hmin l (by simpa [s] using h)
      have := (le_div_iff₀ (neg_pos.mpr h)).mp hm
      linarith
    · exact add_nonneg (hx l).le (mul_nonneg ht.le (le_of_not_gt h))
  have hyj : y j = 0 := by
    have heq : t * (-z j) = x j := div_mul_cancel₀ _ (ne_of_gt (neg_pos.mpr hjneg))
    change x j + t * z j = 0
    linarith
  apply hbd y hy ⟨j, hyj⟩
  intro l
  change 0 < (M *ᵥ (x + t • z)) l
  rw [Matrix.mulVec_add, Matrix.mulVec_smul]
  exact add_pos_of_pos_of_nonneg (hMx l) (mul_nonneg ht.le (hz l))

theorem inverse_nonnegative_of_obstruction {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (ob : (∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) ∧
    (∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∃ i, y i = 0) → ¬ (∀ i, 0 < (M *ᵥ y) i))) :
    IsUnit M ∧ ∀ i j, 0 ≤ M⁻¹ i j := by
  have mon := monotone_of_boundaryObstruction M ob
  have inj : Function.Injective M.mulVec := by
    intro x y h
    have xy : ∀ i, 0 ≤ (M *ᵥ (x - y)) i := by simp [Matrix.mulVec_sub, h]
    have yx : ∀ i, 0 ≤ (M *ᵥ (y - x)) i := by simp [Matrix.mulVec_sub, h]
    funext i
    have h1 := mon _ xy i
    have h2 := mon _ yx i
    simp only [Pi.sub_apply] at h1 h2
    linarith
  have unit : IsUnit M := Matrix.mulVec_injective_iff_isUnit.mp inj
  refine ⟨unit, ?_⟩
  intro i j
  apply mon (fun a => M⁻¹ a j) _ i
  intro l
  change 0 ≤ (M * M⁻¹) l j
  rw [Matrix.mul_nonsing_inv M (M.isUnit_iff_isUnit_det.mp unit)]
  by_cases hl : l = j <;> simp [Matrix.one_apply, hl]

theorem inverse_nonnegative_submatrix (I : Type) [Fintype I] [Nonempty I] (M : Matrix I I ℝ)
    (start : ∃ x : I → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i) :
    ∃ (J : Type) (inst : Fintype J) (_ : Nonempty J) (deq : DecidableEq J) (e : J ↪ I),
      IsUnit (M.submatrix e e) ∧ ∀ i j, 0 ≤ (M.submatrix e e)⁻¹ i j := by
  classical
  by_cases h : (∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∃ i, y i = 0) → ¬ (∀ i, 0 < (M *ᵥ y) i))
  · exact ⟨I, inferInstance, inferInstance, inferInstance, Function.Embedding.refl _,
      inverse_nonnegative_of_obstruction M ⟨start,h⟩⟩
  have hb : ¬ (∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∃ i, y i = 0) →
      ¬ (∀ i, 0 < (M *ᵥ y) i)) := h
  push Not at hb
  obtain ⟨y, hnonneg, ⟨z, hz⟩, hMy⟩ := hb
  let P := fun i => y i ≠ 0
  have hne : Nonempty (Subtype P) := by
    by_contra! nh
    have hy : y = 0 := by
      funext i
      by_contra bad
      exact nh.false ⟨i, bad⟩
    simpa [hy] using hMy z
  let : Nonempty (Subtype P) := hne
  let incl : Subtype P ↪ I := Function.Embedding.subtype _
  have act (i : Subtype P) : ((M.submatrix incl incl) *ᵥ (fun j => y j.val)) i = (M *ᵥ y) i.val := by
    change (∑ j : Subtype P, M i.val j.val * y j.val) = ∑ j, M i.val j * y j
    have add := Fintype.sum_subtype_add_sum_subtype P (fun j => M i.val j * y j)
    have zero : (∑ j : {x // ¬ P x}, M i.val j.val * y j.val) = 0 := by
      apply sum_eq_zero
      intro j _
      have : y j.val = 0 := by simpa [P] using j.property
      simp [this]
    simpa only [zero, add_zero] using add
  have subStart : ∃ x : Subtype P → ℝ, (∀ i, 0 < x i) ∧
      ∀ i, 0 < ((M.submatrix incl incl) *ᵥ x) i :=
    ⟨fun i => y i.val, fun i => lt_of_le_of_ne (hnonneg i.val) (Ne.symm i.property),
      fun i => (act i).symm ▸ hMy i.val⟩
  obtain ⟨J, inst, hn, deq, e, b⟩ := inverse_nonnegative_submatrix _ (M.submatrix incl incl) subStart
  exact ⟨J, inst, hn, deq, e.trans incl, b⟩
termination_by Fintype.card I
decreasing_by
  exact Fintype.card_subtype_lt (fun h => h hz)

theorem digon {I : Type} (G : Digraph I) {a b : I}
    (hl : ∀ i, ¬ G.Adj i i) (ab : G.Adj a b) (ba : G.Adj b a) : HasDirectedCycleOfLength G 2 := by
  have ne : a ≠ b := by rintro rfl; exact hl _ ab
  refine ⟨by decide, ![a,b], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> first | exact ab | exact ba

theorem triangle {I : Type} (G : Digraph I) {a b c : I}
    (hl : ∀ i, ¬ G.Adj i i) (ab : G.Adj a b) (bc : G.Adj b c) (ca : G.Adj c a) :
    HasDirectedCycleOfLength G 3 := by
  have nab : a ≠ b := by rintro rfl; exact hl _ ab
  have nbc : b ≠ c := by rintro rfl; exact hl _ bc
  have nca : c ≠ a := by rintro rfl; exact hl _ ca
  refine ⟨by decide, ![a,b,c], ?_, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i
    fin_cases i <;> first | exact ab | exact bc | exact ca

theorem quadratic_nonpositive {I : Type} [Fintype I] (M : Matrix I I ℝ) (w : I → ℝ)
    (hn : ∀ i, 0 ≤ w i) (sk : ∀ i j, M i j + M j i ≤ 0) :
    ∑ i, w i * (M *ᵥ w) i ≤ 0 := by
  classical
  let t := ∑ i, ∑ j, w i * M i j * w j
  have h1 : ∑ i, w i * (M *ᵥ w) i = t := by
    simp [t, Matrix.mulVec, dotProduct, mul_sum, mul_assoc]
  have h2 : ∑ i, ∑ j, w i * M j i * w j = t := by
    conv_lhs => rw [sum_comm]
    simp [t, mul_comm, mul_left_comm]
  have h3 : ∑ i, ∑ j, (w i * M i j * w j + w i * M j i * w j) ≤ 0 := by
    apply sum_nonpos
    intro i _
    apply sum_nonpos
    intro j _
    calc
      _ = w i * (M i j + M j i) * w j := by ring
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (hn i) (sk i j)) (hn j)
  simp_rw [sum_add_distrib] at h3
  change t + _ ≤ 0 at h3
  rw [h2] at h3
  linarith

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1.H2 := by
  classical
  intro h1 h2 V _ _ G _ r hr hloop hd _
  let k := ⌈(Fintype.card V : ℚ) / r⌉₊
  change ∃ t, t ≤ k ∧ HasDirectedCycleOfLength G t
  by_contra noCycle
  have hrq : 0 < (r : ℚ) := by exact_mod_cast (show 0 < r by omega)
  have hc : Fintype.card V ≤ k * r := by
    exact_mod_cast (div_le_iff₀ hrq).mp (Nat.le_ceil ((Fintype.card V : ℚ) / r))
  have hrn : r < Fintype.card V := by
    let v := Classical.arbitrary V
    apply lt_of_le_of_lt (hd v)
    exact Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨v, mem_univ _, hloop v⟩)
  have hk : 2 ≤ k := by
    by_contra! hh
    have := Nat.mul_le_mul_right r (show k ≤ 1 by omega)
    simp only [one_mul] at this
    omega
  have oriented (i j : V) (h : G.Adj i j) : ¬ G.Adj j i :=
    fun back => noCycle ⟨2,hk,digon G hloop h back⟩
  let M : Matrix V V ℝ := fun i j =>
    (if i = j then 1 else 0) + (if G.Adj i j then (k : ℝ) else 0) - 1
  have start : ∃ x : V → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 < (M *ᵥ x) i := by
    refine ⟨fun _ => 1, fun _ => zero_lt_one, ?_⟩
    intro i
    have hi := hc.trans (Nat.mul_le_mul_left k (hd i))
    have hn : (Fintype.card V : ℝ) ≤ (k : ℝ) * (outdegree G i : ℝ) := by exact_mod_cast hi
    have row : (M *ᵥ (fun _ => (1 : ℝ))) i =
        1 + (k : ℝ) * outdegree G i - Fintype.card V := by
      simp [M, Matrix.mulVec, dotProduct, sum_sub_distrib, sum_add_distrib, outdegree,
        ← Finset.sum_filter, mul_comm]
    rw [row]
    linarith
  have hk3 : 3 ≤ k := by
    by_contra! lh
    have ek : k = 2 := by omega
    have sk (i j : V) : M i j + M j i ≤ 0 := by
      by_cases e : i = j
      · subst j; simp [M, hloop]
      · by_cases h : G.Adj i j
        · norm_num [M,e,Ne.symm e,h,oriented i j h,ek]
        · by_cases b : G.Adj j i <;> simp [M,e,Ne.symm e,h,b,ek] <;> norm_num
    obtain ⟨x,hx,hMx⟩ := start
    have low := quadratic_nonpositive M x (fun i => (hx i).le) sk
    have pos : 0 < ∑ i, x i * (M *ᵥ x) i :=
      sum_pos (fun i _ => mul_pos (hx i) (hMx i)) univ_nonempty
    linarith
  obtain ⟨I, inst, ne, deq, e, unit, nonneg⟩ := inverse_nonnegative_submatrix V M start
  let T := M.submatrix e e
  have diag (i : I) : T i i = 0 := by simp [T, M, Matrix.submatrix, hloop]
  have off (i j : I) (h : i ≠ j) : T i j = -1 ∨ T i j = (k : ℝ) - 1 := by
    by_cases adj : G.Adj (e i) (e j) <;> simp [T,M,Matrix.submatrix,h,adj]
  have pos (i j : I) : 0 < T i j ↔ G.Adj (e i) (e j) := by
    by_cases h : i = j
    · subst j; simp [diag,hloop]
    · by_cases adj : G.Adj (e i) (e j) <;> simp [T,M,Matrix.submatrix,h,adj] <;>
        exact_mod_cast (show 1 < k by omega)
  have ori (i j : I) (h : 0 < T i j) : T j i ≤ 0 :=
    le_of_not_gt (fun h' => oriented _ _ ((pos _ _).mp h) ((pos _ _).mp h'))
  by_cases three : k = 3
  · have entries (i j : I) (h : i ≠ j) : T i j = -1 ∨ T i j = 2 := by
      have := off i j h
      norm_num [three] at this
      exact this
    obtain ⟨a,b,c,ab,bc,ca⟩ := h1 I T diag entries ori unit nonneg
    exact noCycle ⟨3,hk3,triangle G hloop ((pos _ _).mp ab) ((pos _ _).mp bc) ((pos _ _).mp ca)⟩
  · obtain ⟨t,ht,ht2,c,inj,arcs⟩ := h2 I k T (by omega) diag off ori unit nonneg
    exact noCycle ⟨t,ht,ht2,e ∘ c,e.injective.comp inj,fun i => (pos _ _).mp (arcs i)⟩

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2
