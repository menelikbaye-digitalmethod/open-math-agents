import OMAStatements.S_mo_382202
import Mathlib

open OMA.S_mo_382202

theorem OMA.solution : type_of% @OMA.S_mo_382202.main := by
  classical
  intro k _ _ G _ N _ _ V _ _ _ ρ m a ha hd
  let := Fintype.ofFinite N
  let t := (Fintype.card N : k)⁻¹
  let b (x : Fin (m+1) → N) := t • ∑ h : N, a (Fin.cons h x)
  refine ⟨V, inferInstance, inferInstance, inferInstance, ρ, LinearMap.id, Function.injective_id, fun _ _ => rfl, b, ?_, ?_⟩
  · intro g x
    change t • (∑ h : N, a (Fin.cons h (fun i => g * x i))) = (ρ.comp N.subtype) g (t • ∑ h : N, a (Fin.cons h x))
    rw [map_smul, map_sum]
    congr 1
    rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun h : N => a (Fin.cons h (fun i => g * x i)))]
    apply Finset.sum_congr rfl
    intro h _
    rw [← ha]
    congr 1
    funext i
    cases i using Fin.cases <;> simp
  · intro x
    have hc (h : N) : (∑ i : Fin (m+2), (-1 : ℤ)^i.val • a (Fin.cons h (x ∘ i.succAbove))) = a x := by
      have he : differential a (Fin.cons h x) = 0 := congrFun hd _
      unfold differential at he
      rw [Fin.sum_univ_succ] at he
      have e0 : Fin.cons h x ∘ (0 : Fin (m+3)).succAbove = x := by funext j; simp
      have es (i : Fin (m+2)) : Fin.cons h x ∘ i.succ.succAbove = Fin.cons h (x ∘ i.succAbove) := by
        funext j
        cases j using Fin.cases <;> simp [Fin.succ_succAbove_succ]
      simp only [e0, es, Fin.val_zero, pow_zero, one_zsmul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, Finset.sum_neg_distrib] at he
      exact (eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using he)).symm
    change (∑ i : Fin (m+2), (-1 : ℤ)^i.val • (t • ∑ h : N, a (Fin.cons h (x ∘ i.succAbove)))) = a x
    simp_rw [smul_comm ((-1 : ℤ)^_) t, Finset.smul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.smul_sum, hc]
    simp [t, ← Nat.cast_smul_eq_nsmul k, smul_smul, Nat.cast_ne_zero]
