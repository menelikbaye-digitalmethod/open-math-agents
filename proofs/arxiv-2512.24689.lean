import OMAStatements.S_arxiv_2512_24689
import Mathlib

open OMA.S_arxiv_2512_24689

theorem OMA.solution : type_of% @OMA.S_arxiv_2512_24689.main := by
  intro F K _ _ _ _ _ f hf k
  classical
  obtain ⟨v, hv⟩ : ∃ v, f v ≠ 0 := by
    by_contra h
    push_neg at h
    exact hf (LinearMap.ext h)
  have hx0 : f ((k / f v) • v) = k := by
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]
  let e : {x : K | f x = k} ≃ LinearMap.ker f :=
    { toFun := fun x => ⟨x.1 - (k / f v) • v, by
        rw [LinearMap.mem_ker, map_sub, hx0, x.2.out, sub_self]⟩
      invFun := fun y => ⟨y.1 + (k / f v) • v, by
        show f _ = k
        rw [map_add, hx0, LinearMap.mem_ker.mp y.2, zero_add]⟩
      left_inv := fun x => by ext; simp
      right_inv := fun y => by ext; simp }
  have hr : Module.finrank F (LinearMap.range f) = 1 := by
    apply le_antisymm
    · calc Module.finrank F (LinearMap.range f) ≤ Module.finrank F F :=
            Submodule.finrank_le _
        _ = 1 := Module.finrank_self F
    · rw [Nat.one_le_iff_ne_zero, Ne, Submodule.finrank_eq_zero, LinearMap.range_eq_bot]
      exact hf
  have hrn := f.finrank_range_add_finrank_ker
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := F)]
  congr 1
  omega
