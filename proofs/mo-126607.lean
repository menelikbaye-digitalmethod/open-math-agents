import OMAStatements.S_mo_126607
import Mathlib

namespace MO126607

/-- The real Pauli group on two qubits, `± X^a Z^b ⊗ X^c Z^d` (the extraspecial group `2^{1+4}_+`
of order 32), with `(s, v) (s', v') = (s + s' + b c' + d e', v + v')` where `v = (a, b, c, d)`,
`v' = (c', ·, e', ·)` read as `(a', b', c', d')`. -/
structure P where
  s : ZMod 2
  a : ZMod 2
  b : ZMod 2
  c : ZMod 2
  d : ZMod 2
deriving DecidableEq, Fintype

theorem P.ext' {x y : P} (h0 : x.s = y.s) (h1 : x.a = y.a) (h2 : x.b = y.b) (h3 : x.c = y.c)
    (h4 : x.d = y.d) : x = y := by
  cases x; cases y; simp_all

instance : Mul P := ⟨fun x y => ⟨x.s + y.s + x.b * y.a + x.d * y.c, x.a + y.a, x.b + y.b,
  x.c + y.c, x.d + y.d⟩⟩
instance : One P := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Inv P := ⟨fun x => ⟨x.s + x.b * x.a + x.d * x.c, x.a, x.b, x.c, x.d⟩⟩

@[simp] lemma mul_s (x y : P) : (x * y).s = x.s + y.s + x.b * y.a + x.d * y.c := rfl
@[simp] lemma mul_a (x y : P) : (x * y).a = x.a + y.a := rfl
@[simp] lemma mul_b (x y : P) : (x * y).b = x.b + y.b := rfl
@[simp] lemma mul_c (x y : P) : (x * y).c = x.c + y.c := rfl
@[simp] lemma mul_d (x y : P) : (x * y).d = x.d + y.d := rfl

lemma two_eq (t : ZMod 2) : t + t = 0 := by
  fin_cases t <;> decide

instance : Group P where
  mul_assoc x y z := by apply P.ext' <;> simp <;> ring
  one_mul x := by apply P.ext' <;> simp [show (1 : P) = ⟨0, 0, 0, 0, 0⟩ from rfl]
  mul_one x := by apply P.ext' <;> simp [show (1 : P) = ⟨0, 0, 0, 0, 0⟩ from rfl]
  inv_mul_cancel x := by
    apply P.ext' <;>
      simp [show (1 : P) = ⟨0, 0, 0, 0, 0⟩ from rfl, show ∀ y : P, y⁻¹ =
        ⟨y.s + y.b * y.a + y.d * y.c, y.a, y.b, y.c, y.d⟩ from fun _ => rfl]
    · have := two_eq (x.s + x.b * x.a + x.d * x.c); rw [← this]; ring
    all_goals exact two_eq _

lemma center_iff (x : P) : x ∈ Subgroup.center P ↔ (x.a = 0 ∧ x.b = 0 ∧ x.c = 0 ∧ x.d = 0) := by
  rw [Subgroup.mem_center_iff]
  revert x
  decide

theorem solution : type_of% @OMA.S_mo_126607.main := by
  refine ⟨P, inferInstance, inferInstance, ?_, ?_⟩
  · exact ⟨⟨0, 1, 0, 0, 0⟩, ⟨0, 0, 1, 0, 0⟩, by decide⟩
  · simp only [center_iff]
    decide

end MO126607

theorem OMA.solution : type_of% @OMA.S_mo_126607.main := MO126607.solution
