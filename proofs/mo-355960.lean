import OMAStatements.S_mo_355960
import Mathlib
open OMA.S_mo_355960

theorem OMA.solution : type_of% @OMA.S_mo_355960.main := by
  classical
  intro m n A b
  constructor
  · intro hs
    let e := Set.Infinite.natEmbedding _ hs
    let x (k : ℕ) : Fin n → ℤ := (e k).val
    have hx (k : ℕ) : Feasible m n A b (x k) := (e k).property
    let slack (k : ℕ) (i : Fin m) := (b i - A.mulVec (x k) i).toNat
    obtain ⟨p, q, hpq, hle⟩ := wellQuasiOrdered_le slack
    refine ⟨x p, hx p, x q - x p, ?_, ?_⟩
    · intro hz
      have he : e q = e p := Subtype.ext (sub_eq_zero.mp hz)
      exact hpq.ne (e.injective he).symm
    · intro i
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      have hh := hle i
      change (b i - A.mulVec (x p) i).toNat ≤ (b i - A.mulVec (x q) i).toNat at hh
      have hq := hx q i
      have hp := hx p i
      omega
  · rintro ⟨x, hx, v, hv, hd⟩
    have hcoord : ∃ j, v j ≠ 0 := by
      by_contra! hh
      exact hv (funext hh)
    obtain ⟨j, hj⟩ := hcoord
    let f (k : ℕ) := x + (k : ℤ) • v
    have hinj : Function.Injective f := by
      intro p q he
      have he' := congrFun he j
      change x j + (p : ℤ) * v j = x j + (q : ℤ) * v j at he'
      exact_mod_cast (mul_right_cancel₀ hj (add_left_cancel he'))
    apply (Set.infinite_range_of_injective hinj).mono
    apply Set.range_subset_iff.mpr
    intro k i
    change A.mulVec (x + (k : ℤ) • v) i ≤ b i
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact le_trans (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) (hd i))) (hx i)