import OMAStatements.S_mo_369017
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.NormNum

namespace OMA.S_mo_369017

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

private theorem corner_add {E : Type*} [Ring E] {l r x y : E}
    (hx : Corner l r x) (hy : Corner l r y) : Corner l r (x + y) :=
  ⟨by rw [mul_add, hx.1, hy.1], by rw [add_mul, hx.2, hy.2]⟩

private theorem corner_sub {E : Type*} [Ring E] {l r x y : E}
    (hx : Corner l r x) (hy : Corner l r y) : Corner l r (x - y) :=
  ⟨by rw [mul_sub, hx.1, hy.1], by rw [sub_mul, hx.2, hy.2]⟩

private theorem corner_mul {E : Type*} [Ring E] {l m r x y : E}
    (hx : Corner l m x) (hy : Corner m r y) : Corner l r (x * y) :=
  ⟨by rw [← mul_assoc, hx.1], by rw [mul_assoc, hy.2]⟩

private theorem homogeneous_add {G : ℤ → Submodule R V} {k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G k x) (hy : Homogeneous G k y) : Homogeneous G k (x + y) :=
  fun n v hv ↦ (G (n + k)).add_mem (hx n v hv) (hy n v hv)

private theorem homogeneous_sub {G : ℤ → Submodule R V} {k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G k x) (hy : Homogeneous G k y) : Homogeneous G k (x - y) :=
  fun n v hv ↦ (G (n + k)).sub_mem (hx n v hv) (hy n v hv)

private theorem homogeneous_mul {G : ℤ → Submodule R V} {j k : ℤ} {x y : Module.End R V}
    (hx : Homogeneous G j x) (hy : Homogeneous G k y) : Homogeneous G (k + j) (x * y) := by
  intro n v hv
  simpa only [add_assoc, Module.End.mul_apply] using hx (n + k) (y v) (hy n v hv)

private theorem graded_add {G : ℤ → Submodule R V} {l r x y : Module.End R V} {k : ℤ}
    (hx : GradedCorner G l r k x) (hy : GradedCorner G l r k y) :
    GradedCorner G l r k (x + y) :=
  ⟨corner_add hx.1 hy.1, homogeneous_add hx.2 hy.2⟩

private theorem graded_sub {G : ℤ → Submodule R V} {l r x y : Module.End R V} {k : ℤ}
    (hx : GradedCorner G l r k x) (hy : GradedCorner G l r k y) :
    GradedCorner G l r k (x - y) :=
  ⟨corner_sub hx.1 hy.1, homogeneous_sub hx.2 hy.2⟩

private theorem graded_mul {G : ℤ → Submodule R V} {l m r x y : Module.End R V} {j k : ℤ}
    (hx : GradedCorner G l m j x) (hy : GradedCorner G m r k y) :
    GradedCorner G l r (k + j) (x * y) :=
  ⟨corner_mul hx.1 hy.1, homogeneous_mul hx.2 hy.2⟩

private theorem inverse_homogeneous {G : ℤ → Submodule R V}
    (internal : DirectSum.IsInternal G) {w u : Module.End R V}
    (hw : Homogeneous G 0 w) (left : u * w = 1) (right : w * u = 1) :
    Homogeneous G 0 u := by
  let equiv := LinearEquiv.ofBijective (DirectSum.coeLinearMap G) internal
  let project (n : ℤ) : Module.End R V :=
    (G n).subtype.comp ((DirectSum.component R ℤ (fun n ↦ G n) n).comp equiv.symm.toLinearMap)
  have value_self {n : ℤ} {x : V} (hx : x ∈ G n) : project n x = x := by
    change ((equiv.symm x n : G n) : V) = x
    exact congrArg Subtype.val (internal.ofBijective_coeLinearMap_of_mem hx)
  have value_other {n k : ℤ} {x : V} (hne : k ≠ n) (hx : x ∈ G k) : project n x = 0 := by
    change ((equiv.symm x n : G n) : V) = 0
    exact congrArg Subtype.val (internal.ofBijective_coeLinearMap_of_mem_ne hne hx)
  have commutes (n : ℤ) (x : V) : project n (w x) = w (project n x) := by
    obtain ⟨y, rfl⟩ := equiv.surjective x
    change project n (w (DirectSum.coeLinearMap G y)) =
      w (project n (DirectSum.coeLinearMap G y))
    induction y using DirectSum.induction_on with
    | zero => simp
    | of k y =>
      rw [DirectSum.coeLinearMap_of]
      have hy : w y ∈ G k := by simpa using hw k y y.property
      by_cases hnk : k = n
      · subst k
        rw [value_self y.property, value_self hy]
      · rw [value_other hnk y.property, value_other hnk hy, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
  have left_apply (x : V) : u (w x) = x := LinearMap.congr_fun left x
  have right_apply (x : V) : w (u x) = x := LinearMap.congr_fun right x
  have injective : Function.Injective w := Function.LeftInverse.injective left_apply
  intro n x hx
  have eq : project n (u x) = u x := by
    apply injective
    rw [← commutes, right_apply, value_self hx]
  rw [add_zero, ← eq]
  exact (equiv.symm (u x) n).property

private theorem transfer_formula {G : ℤ → Submodule R V} {e d b i f h p t u : Module.End R V}
    (data : Initial G e d b i f h p)
    (t_grade : GradedCorner G e e (-1) t) (perturbed_sq : (d + t) * (d + t) = 0)
    (internal : DirectSum.IsInternal G)
    (inv_left : u * (1 + t * h) = 1) (inv_right : (1 + t * h) * u = 1) :
    Formula G e d b i f h p t u := by
  let a := u * t
  let q := (1 - e) - f * i
  let B := b + f * a * i
  let I := i - h * a * i
  let F := f - f * a * h
  let H := h - h * a * h
  let P := q * p * q + f * a * h ^ 3 * a * i
  change Transfer G e (d + t) B I F H P ∧ (h * h = 0 → H * I = 0 ∧ F * H = 0)

  have one_grade : Homogeneous G 0 (1 : Module.End R V) :=
    fun n _ hv ↦ by simpa using hv
  have u_grade : Homogeneous G 0 u :=
    inverse_homogeneous internal
      (homogeneous_add one_grade (homogeneous_mul t_grade.2 data.h_grade.2))
      inv_left inv_right
  have left_resolvent : (1 + t * h) * a = t := by
    rw [show a = u * t from rfl, ← mul_assoc, inv_right, one_mul]
  have right_resolvent : a * (1 + h * t) = t := by
    calc
      a * (1 + h * t) = u * ((1 + t * h) * t) := by dsimp [a]; noncomm_ring
      _ = t := by rw [← mul_assoc, inv_left, one_mul]
  have left_eq : a + t * h * a = t := by
    simpa only [add_mul, one_mul, mul_assoc] using left_resolvent
  have right_eq : a + a * h * t = t := by
    simpa only [mul_add, mul_one, mul_assoc] using right_resolvent
  have e_a : e * a = a := by
    have eq : a = t - t * h * a := by
      linear_combination (norm := noncomm_ring) left_eq
    calc
      e * a = e * (t - t * h * a) := congrArg (e * ·) eq
      _ = t - t * h * a := by
        linear_combination (norm := noncomm_ring) t_grade.1.1 - t_grade.1.1 * h * a
      _ = a := eq.symm
  have a_e : a * e = a := by
    dsimp [a]
    rw [mul_assoc, t_grade.1.2]
  have a_grade : GradedCorner G e e (-1) a :=
    ⟨⟨e_a, a_e⟩, by simpa using homogeneous_mul u_grade t_grade.2⟩
  have right_inv : (1 + h * t) * (1 - h * a) = 1 := by
    linear_combination (norm := noncomm_ring) -(h * left_eq)

  have key : d * a + a * d + a * (i * f) * a = 0 := by
    let c := d * a + a * d + a * (i * f) * a
    change c = 0
    have cleared : (1 + t * h) * c * (1 + h * t) = 0 := by
      calc
        (1 + t * h) * c * (1 + h * t) =
            (1 + t * h) * d * (a * (1 + h * t)) +
            ((1 + t * h) * a) * d * (1 + h * t) +
            ((1 + t * h) * a) * (i * f) * (a * (1 + h * t)) := by
              dsimp [c]; noncomm_ring
        _ = 0 := by
          rw [left_resolvent, right_resolvent, data.hom_A]
          linear_combination (norm := noncomm_ring) perturbed_sq - data.d_sq +
            t * t_grade.1.1
    calc
      c = u * ((1 + t * h) * c * (1 + h * t)) * (1 - h * a) := by
        symm
        rw [← mul_assoc u, ← mul_assoc u, inv_left, one_mul, mul_assoc c, right_inv, mul_one]
      _ = 0 := by simp [cleared]

  have m_sq : (1 - e) * (1 - e) = 1 - e := by
    linear_combination (norm := noncomm_ring) data.projection
  have m_grade : GradedCorner G (1 - e) (1 - e) 0 (1 - e) :=
    ⟨⟨m_sq, m_sq⟩, homogeneous_sub (fun n _ hv ↦ by simpa using hv) data.projection_degree⟩
  have q_grade : GradedCorner G (1 - e) (1 - e) 0 q :=
    graded_sub m_grade (graded_mul data.f_grade data.i_grade)
  have h3_grade : GradedCorner G e e 3 (h ^ 3) := by
    have degree : (1 : ℤ) + (1 + 1) = 3 := by decide
    rw [← degree]
    simpa only [pow_succ, pow_zero, one_mul] using graded_mul (graded_mul data.h_grade data.h_grade)
      data.h_grade

  have ifi : i * f * i = i := by
    rw [show i * f = _ from data.hom_A]
    have hdi : h * d * i = 0 := by rw [mul_assoc, data.chain_i, ← mul_assoc, data.h_i, zero_mul]
    linear_combination (norm := noncomm_ring) data.i_grade.1.1 -
      d * data.h_i - hdi
  have fif : f * i * f = f := by
    rw [mul_assoc, data.hom_A]
    have fdh : f * d * h = 0 := by rw [← data.chain_f, mul_assoc, data.f_h, mul_zero]
    linear_combination (norm := noncomm_ring) data.f_grade.1.2 - fdh - data.f_h * d
  have iq : i * q = 0 := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) data.i_grade.1.2 - ifi
  have qf : q * f = 0 := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) data.f_grade.1.1 - fif
  have q_sq : q * q = q := by
    calc
      q * q = q * ((1 - e) - f * i) := rfl
      _ = q * (1 - e) - (q * f) * i := by rw [mul_sub, mul_assoc]
      _ = q := by rw [q_grade.1.2, qf, zero_mul, sub_zero]
  have bq : b * q = q * b := by
    dsimp [q]
    linear_combination (norm := noncomm_ring) data.b_grade.1.2 - data.b_grade.1.1 -
      data.chain_f * i - f * data.chain_i
  have Bq : B * q = q * b := by
    dsimp [B]
    linear_combination (norm := noncomm_ring) bq + f * a * iq
  have qB : q * B = b * q := by
    dsimp [B]
    linear_combination (norm := noncomm_ring) -bq + qf * a * i
  have q_boundary : B * (q * p * q) + (q * p * q) * B = q := by
    calc
      B * (q * p * q) + (q * p * q) * B = (B * q) * p * q + q * p * (q * B) := by
        noncomm_ring
      _ = q * (b * p + p * b) * q := by rw [Bq, qB]; noncomm_ring
      _ = q := by
        rw [show b * p + p * b = q by
          dsimp [q]
          linear_combination (norm := noncomm_ring) data.hom_M]
        rw [q_sq, q_sq]
  have h_cube : d * h ^ 3 + h ^ 3 * d = h * h := by
    have dh : d * h + h * d = e - i * f := by
      linear_combination (norm := noncomm_ring) data.hom_A
    calc
      d * h ^ 3 + h ^ 3 * d =
          (d * h + h * d) * h * h - h * (d * h + h * d) * h +
            h * h * (d * h + h * d) := by noncomm_ring
      _ = h * h := by
        rw [dh]
        linear_combination (norm := noncomm_ring)
          data.h_grade.1.1 * h - h * data.h_grade.1.1 + h * data.h_grade.1.2 -
            i * data.f_h * h + h * i * data.f_h - h * data.h_i * f
  have left_boundary : B * (f * a) = -(f * a) * d := by
    dsimp [B]
    linear_combination (norm := noncomm_ring) f * key + data.chain_f * a
  have right_boundary : (a * i) * B = -d * (a * i) := by
    dsimp [B]
    linear_combination (norm := noncomm_ring) key * i - a * data.chain_i
  have P_boundary : B * P + P * B = q - f * a * h * h * a * i := by
    calc
      B * P + P * B =
          (B * (q * p * q) + (q * p * q) * B) +
          (B * (f * a)) * h ^ 3 * (a * i) + (f * a) * h ^ 3 * ((a * i) * B) := by
        dsimp [P]; noncomm_ring
      _ = q - (f * a) * (d * h ^ 3 + h ^ 3 * d) * (a * i) := by
        rw [q_boundary, left_boundary, right_boundary]
        noncomm_ring
      _ = q - f * a * h * h * a * i := by rw [h_cube]; noncomm_ring

  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact graded_add data.b_grade (graded_mul (graded_mul data.f_grade a_grade) data.i_grade)
  · exact graded_sub data.i_grade (graded_mul (graded_mul data.h_grade a_grade) data.i_grade)
  · exact graded_sub data.f_grade (graded_mul (graded_mul data.f_grade a_grade) data.h_grade)
  · exact graded_sub data.h_grade (graded_mul (graded_mul data.h_grade a_grade) data.h_grade)
  · exact graded_add (graded_mul (graded_mul q_grade data.p_grade) q_grade)
      (graded_mul (graded_mul (graded_mul (graded_mul data.f_grade a_grade) h3_grade)
        a_grade) data.i_grade)
  · dsimp [B]
    linear_combination (norm := noncomm_ring) data.b_sq + f * key * i +
      data.chain_f * a * i - f * a * data.chain_i
  · dsimp [I, B]
    linear_combination (norm := noncomm_ring) data.chain_i - left_eq * i -
      data.hom_A * a * i - e_a * i + h * key * i - h * a * data.chain_i
  · dsimp [F, B]
    linear_combination (norm := noncomm_ring) data.chain_f + f * right_eq +
      f * a * data.hom_A + f * a_e - f * key * h - data.chain_f * a * h
  · dsimp [I, F, H]
    linear_combination (norm := noncomm_ring) data.hom_A - left_eq * h - h * right_eq -
      h * a * data.hom_A - data.hom_A * a * h - h * a_e - e_a * h + h * key * h
  · rw [P_boundary]
    dsimp [F, I, q]
    linear_combination (norm := noncomm_ring) -data.f_h * a * i - f * a * data.h_i
  · intro h_sq
    constructor
    · dsimp [H, I]
      linear_combination (norm := noncomm_ring) data.h_i - h_sq * a * i -
        h * a * data.h_i + h * a * h_sq * a * i
    · dsimp [H, F]
      linear_combination (norm := noncomm_ring) data.f_h - data.f_h * a * h -
        f * a * h_sq + f * a * h_sq * a * h

end OMA.S_mo_369017

namespace OMA.S_mo_369017

-- The first three coordinates are M. Each complex has one common homology class.
-- A has two contractible pairs in degrees 1 and 0. M has one in degrees 3 and 2.
private abbrev ExampleModule := Fin 8 → ℚ
private abbrev ExampleEnd := Module.End ℚ ExampleModule

private def weight : Fin 8 → ℤ := ![0, 2, 3, 0, 0, 0, 1, 1]

private def exampleGrade (n : ℤ) : Submodule ℚ ExampleModule where
  carrier := {v | ∀ j, weight j ≠ n → v j = 0}
  zero_mem' := by simp
  add_mem' := by
    intro v w hv hw j hj
    change v j + w j = 0
    rw [hv j hj, hw j hj, add_zero]
  smul_mem' := by
    intro c v hv j hj
    change c * v j = 0
    rw [hv j hj, mul_zero]

private theorem example_internal : DirectSum.IsInternal exampleGrade := by
  classical
  rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
  constructor
  · rw [iSupIndep_def]
    intro n
    rw [Submodule.disjoint_def]
    intro v hv hv'
    funext j
    by_cases hj : weight j = n
    · have hle : (⨆ m, ⨆ _ : m ≠ n, exampleGrade m) ≤
          LinearMap.ker (LinearMap.proj j : ExampleModule →ₗ[ℚ] ℚ) := by
        refine iSup_le fun m ↦ iSup_le fun hm w hw ↦ ?_
        exact hw j (hj.trans_ne hm.symm)
      exact hle hv'
    · exact hv j hj
  · apply top_unique
    intro v _
    have sum_coordinates : (∑ j : Fin 8, Pi.single j (v j)) = v := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← sum_coordinates]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    apply le_iSup exampleGrade (weight j)
    intro l hl
    have ne : j ≠ l := fun h ↦ hl (congrArg weight h.symm)
    simp [ne]

private def coordinate (j : Fin 8) : ExampleModule →ₗ[ℚ] ℚ := LinearMap.proj j

private def exampleE : ExampleEnd :=
  LinearMap.pi ![0, 0, 0, coordinate 3, coordinate 4, coordinate 5, coordinate 6, coordinate 7]

private def exampleD : ExampleEnd :=
  LinearMap.pi ![0, 0, 0, 0, coordinate 6, coordinate 7, 0, 0]

private def cancelledDifferential : ExampleEnd :=
  LinearMap.pi ![0, 0, 0, 0, coordinate 6, 0, 0, 0]

private def exampleB : ExampleEnd :=
  LinearMap.pi ![0, coordinate 2, 0, 0, 0, 0, 0, 0]

private def exampleI : ExampleEnd :=
  LinearMap.pi ![0, 0, 0, coordinate 0, 0, 0, 0, 0]

private def exampleF : ExampleEnd :=
  LinearMap.pi ![coordinate 3, 0, 0, 0, 0, 0, 0, 0]

private def exampleH : ExampleEnd :=
  LinearMap.pi ![0, 0, 0, 0, 0, 0, coordinate 4, coordinate 5]

private def exampleP : ExampleEnd :=
  LinearMap.pi ![0, 0, coordinate 1, 0, 0, 0, 0, 0]

private theorem example_initial :
    Initial exampleGrade exampleE exampleD exampleB exampleI exampleF exampleH exampleP := by
  have he : Homogeneous exampleGrade 0 exampleE := by
    intro n v hv j hj
    have hcoord := hv j (by simpa only [add_zero] using hj)
    fin_cases j <;> simp_all [exampleE, coordinate]
  have hd : Homogeneous exampleGrade (-1) exampleD := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleD, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simp [weight] at hj ⊢; omega)
  have hb : Homogeneous exampleGrade (-1) exampleB := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleB, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simp [weight] at hj ⊢; omega)
  have hi : Homogeneous exampleGrade 0 exampleI := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleI, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simpa [weight] using hj)
  have hf : Homogeneous exampleGrade 0 exampleF := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleF, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simpa [weight] using hj)
  have hh : Homogeneous exampleGrade 1 exampleH := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleH, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simp [weight] at hj ⊢; omega)
  have hp : Homogeneous exampleGrade 1 exampleP := by
    intro n v hv j hj
    fin_cases j <;> simp only [exampleP, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simp [weight] at hj ⊢; omega)
  refine ⟨?_, he, ⟨⟨?_, ?_⟩, hd⟩, ⟨⟨?_, ?_⟩, hb⟩, ⟨⟨?_, ?_⟩, hi⟩,
    ⟨⟨?_, ?_⟩, hf⟩, ⟨⟨?_, ?_⟩, hh⟩, ⟨⟨?_, ?_⟩, hp⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply LinearMap.ext
    intro v
    funext j
    fin_cases j <;> simp [exampleE, exampleD, exampleB, exampleI, exampleF, exampleH, exampleP,
      coordinate, Module.End.mul_apply, LinearMap.sub_apply, Pi.sub_apply, Pi.add_apply]

private theorem example_obstruction {B I F H P : ExampleEnd}
    (hyp : Transfer exampleGrade exampleE (exampleD + (-cancelledDifferential)) B I F H P) :
    False := by
  let v : ExampleModule := Pi.single (6 : Fin 8) 1
  have v_grade : v ∈ exampleGrade 1 := by
    intro j hj
    have j_ne : (6 : Fin 8) ≠ j := by
      intro eq
      subst j
      exact hj (by decide)
    simp [v, j_ne]
  have F_grade : F v ∈ exampleGrade 1 := hyp.F_grade.2 1 v v_grade
  have support : (1 - exampleE) (F v) = F v := LinearMap.congr_fun hyp.F_grade.1.1 v
  have F_zero : F v = 0 := by
    funext j
    have eq := congrFun support j
    fin_cases j
    all_goals
      first
      | exact F_grade _ (by decide)
      | simpa [exampleE, coordinate, Pi.sub_apply] using eq.symm
  have cycle : (exampleD + (-cancelledDifferential)) v = 0 := by
    funext j
    fin_cases j <;> simp [v, exampleD, cancelledDifferential, coordinate, Pi.add_apply]
  have no_boundary (w : ExampleModule) :
      ((exampleD + (-cancelledDifferential)) w) (6 : Fin 8) = 0 := by
    simp [exampleD, cancelledDifferential, coordinate, Pi.add_apply]
  have eq := congrFun (LinearMap.congr_fun hyp.hom_A v) (6 : Fin 8)
  change (I (F v)) 6 = (exampleE v) 6 -
    ((exampleD + (-cancelledDifferential)) (H v) +
      H ((exampleD + (-cancelledDifferential)) v)) 6 at eq
  rw [F_zero, cycle, map_zero H, add_zero, no_boundary] at eq
  simp [v, exampleE, coordinate] at eq

private theorem corner_neg {E : Type*} [Ring E] {l r x : E} (hx : Corner l r x) :
    Corner l r (-x) :=
  ⟨by rw [mul_neg, hx.1], by rw [neg_mul, hx.2]⟩

private theorem square_zero_negation {E : Type*} [Ring E] {d c : E}
    (left : d * c = 0) (right : c * d = 0) (square : c * c = 0) :
    d * (-c) + (-c) * d = 0 ∧ (-c) * (-c) = 0 := by
  simp [left, right, square]

private theorem example_perturbation :
    GradedCorner exampleGrade exampleE exampleE (-1) (-cancelledDifferential) ∧
    exampleD * (-cancelledDifferential) + (-cancelledDifferential) * exampleD = 0 ∧
    (-cancelledDifferential) * (-cancelledDifferential) = 0 := by
  have grade : Homogeneous exampleGrade (-1) cancelledDifferential := by
    intro n v hv j hj
    fin_cases j <;> simp only [cancelledDifferential, coordinate, LinearMap.pi_apply]
    all_goals first | rfl | (apply hv; simp [weight] at hj ⊢; omega)
  have support : Corner exampleE exampleE cancelledDifferential := by
    constructor
    all_goals
      apply LinearMap.ext
      intro v
      funext j
      fin_cases j <;> simp [exampleE, cancelledDifferential, coordinate, Module.End.mul_apply]
  refine ⟨⟨corner_neg support, fun n v hv ↦ (exampleGrade (n + (-1))).neg_mem (grade n v hv)⟩,
    square_zero_negation ?_ ?_ ?_⟩
  all_goals
    apply LinearMap.ext
    intro v
    funext j
    fin_cases j <;> simp [exampleD, cancelledDifferential, coordinate, Module.End.mul_apply]

end OMA.S_mo_369017

open OMA.S_mo_369017 in
theorem OMA.solution : type_of% @OMA.S_mo_369017.main := by
  constructor
  · intro R V _ _ _ G internal e d b i f h p t u data ht ht_sq hleft hright
    exact transfer_formula data ht ht_sq internal hleft hright
  · intro unrestricted
    obtain ⟨perturbation_grade, anticommute, perturbation_sq⟩ := example_perturbation
    have non_strict : exampleF * exampleI ≠ 1 - exampleE := by
      intro eq
      have coordinate_eq :=
        congrFun (LinearMap.congr_fun eq (Pi.single (1 : Fin 8) (1 : ℚ))) (1 : Fin 8)
      norm_num [exampleF, exampleI, exampleE, coordinate, Module.End.mul_apply,
        Pi.sub_apply, Pi.single_apply] at coordinate_eq
    obtain ⟨B, I, F, H, P, data⟩ :=
      unrestricted exampleGrade example_internal
        exampleE exampleD exampleB exampleI exampleF exampleH exampleP (-cancelledDifferential)
        example_initial non_strict perturbation_grade anticommute perturbation_sq
    exact example_obstruction data
