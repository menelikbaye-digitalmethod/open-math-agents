import OMAStatements.S_mo_158066
import Mathlib
namespace Counter
open DirectSum
abbrev M := Matrix (Fin 2) (Fin 2) ℚ
def grade (n : ℤ) : Submodule ℚ M where
  carrier := {x | ∀ i j, (i.val : ℤ) - j.val ≠ n → x i j = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy i j h; simp [hx i j h, hy i j h]
  smul_mem' := by intro c x hx i j h; simp [hx i j h]
def part (n : ℤ) (x : M) : grade n :=
  ⟨fun i j => if (i.val : ℤ) - j.val = n then x i j else 0,
   by intro i j h; simp [h]⟩
lemma part_add (n : ℤ) (x y : M) : part n (x+y) = part n x + part n y := by
  ext i j
  change (if (i.val : ℤ) - j.val = n then x i j + y i j else 0) =
    (if (i.val : ℤ) - j.val = n then x i j else 0) +
    (if (i.val : ℤ) - j.val = n then y i j else 0)
  split <;> simp_all
lemma part_zero (n : ℤ) : part n 0 = 0 := by ext i j; simp [part]
lemma part_same (n : ℤ) (x : grade n) : part n x = x := by
  ext i j
  simp only [part]
  split
  · rfl
  · exact (x.property i j ‹_›).symm
lemma part_ne (n m : ℤ) (h : m ≠ n) (x : grade n) : part m x = 0 := by
  ext i j
  simp only [part]
  split
  · exact x.property i j (by omega)
  · rfl
noncomputable def D (x : M) : ⨁ n : ℤ, grade n :=
  DirectSum.of (fun n => grade n) 0 (part 0 x) +
  DirectSum.of (fun n => grade n) 1 (part 1 x) +
  DirectSum.of (fun n => grade n) (-1) (part (-1) x)
lemma D_add (x y : M) : D (x+y) = D x + D y := by
  simp only [D, part_add, map_add]
  abel
lemma D_zero : D 0 = 0 := by simp [D, part_zero]
lemma D_of (n : ℤ) (x : grade n) : D x = DirectSum.of (fun n => grade n) n x := by
  by_cases h0 : n = 0
  · subst n; simp [D, part_same, part_ne]
  by_cases h1 : n = 1
  · subst n; simp [D, part_same, part_ne]
  by_cases hm : n = -1
  · subst n; simp [D, part_same, part_ne]
  have hx : x = 0 := by
    ext i j
    apply x.property
    fin_cases i <;> fin_cases j <;> norm_num at * <;> omega
  subst x
  simp [D_zero]
noncomputable instance dec : DirectSum.Decomposition grade where
  decompose' := D
  left_inv := by
    intro x
    change DirectSum.coeAddMonoidHom grade (D x) = x
    simp only [D, map_add, DirectSum.coeAddMonoidHom_of]
    ext i j
    change (if (i.val : ℤ) - j.val = 0 then x i j else 0) +
      (if (i.val : ℤ) - j.val = 1 then x i j else 0) +
      (if (i.val : ℤ) - j.val = -1 then x i j else 0) = x i j
    fin_cases i <;> fin_cases j <;> simp
  right_inv := by
    intro x
    induction x using DirectSum.induction_on with
    | zero => simp [D_zero]
    | of n x => simpa using D_of n x
    | add x y hx hy => simpa [map_add, D_add, hx, hy]
instance gm : SetLike.GradedMonoid grade where
  one_mem := by
    intro i j hij
    simp only [Matrix.one_apply]
    split
    · subst j; simp at hij
    · rfl
  mul_mem := by
    intro n m x y hx hy i j hij
    change ∑ k : Fin 2, x i k * y k j = 0
    apply Finset.sum_eq_zero
    intro k hk
    by_cases h : (i.val : ℤ) - k.val = n
    · rw [hy k j (by omega), mul_zero]
    · rw [hx i k h, zero_mul]
noncomputable instance ga : GradedAlgebra grade := by
  first
  | exact { toDecomposition := dec, toGradedMonoid := gm }
  | infer_instance
open OMA.S_mo_158066
lemma euler_formula (x : M) : eulerDer grade x = (part 1 x : M) - (part (-1) x : M) := by
  have hv (n : ℤ) (y : grade n) :
      (DirectSum.toModule ℚ ℤ M (fun i => (i : ℚ) • (grade i).subtype))
        (DirectSum.of (fun n => grade n) n y) = (n : ℚ) • (y : M) := by
    change (DirectSum.toModule ℚ ℤ M (fun i => (i : ℚ) • (grade i).subtype))
      (DirectSum.lof ℚ ℤ (fun n => grade n) n y) = _
    simp
  change (DirectSum.toModule ℚ ℤ M (fun i => (i : ℚ) • (grade i).subtype)) (D x) = _
  simp only [D, map_add, hv]
  simp [sub_eq_add_neg]
def a : M := !![0, 0; 0, 1]
lemma a_mem : a ∈ grade 0 := by
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [a] at *
lemma inner (x : M) : eulerDer grade x = a * x - x * a := by
  rw [euler_formula]
  ext i j
  change (if (i.val : ℤ) - j.val = 1 then x i j else 0) -
    (if (i.val : ℤ) - j.val = -1 then x i j else 0) =
    (∑ k : Fin 2, a i k * x k j) - ∑ k : Fin 2, x i k * a k j
  fin_cases i <;> fin_cases j <;> simp [a, Fin.sum_univ_two]
lemma nonzero : eulerDer grade ≠ 0 := by
  intro h
  have hh := congrArg (fun f : M →ₗ[ℚ] M => f !![0,0;1,0] 1 0) h
  rw [euler_formula] at hh
  change (if (1 : ℤ) - 0 = 1 then (1 : ℚ) else 0) -
    (if (1 : ℤ) - 0 = -1 then (1 : ℚ) else 0) = 0 at hh
  norm_num at hh
end Counter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_158066.main) := by
  intro h
  exact (h ℚ Counter.M Counter.grade).2.2 Counter.nonzero
    ⟨Counter.a, Counter.a_mem, Counter.inner⟩
