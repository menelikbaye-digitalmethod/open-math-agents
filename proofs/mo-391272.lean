import OMAStatements.S_mo_391272
import Mathlib

-- Credit: @menelikbaye-digitalmethod

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_391272.main := by
  intro d L I degree counts n k
  let node (i : Fin (d+1)) : ℚ := -((i.val+1 : ℕ) : ℚ)
  have inj : Function.Injective node := by
    intro i j e
    apply Fin.ext
    have h : (i.val+1 : ℕ) = j.val+1 := by exact_mod_cast neg_inj.mp e
    omega
  have interp : L = Lagrange.interpolate Finset.univ node
      (fun i => (-1 : ℚ)^d * I (i.val+1)) := by
    apply Lagrange.eq_interpolate_of_eval_eq (s := Finset.univ) (v := node)
      (r := fun i => (-1 : ℚ)^d * I (i.val+1)) (f := L) inj.injOn
    · simpa only [Finset.card_univ, Fintype.card_fin] using
        (L.degree_le_natDegree.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_of_le degree)) :
          L.degree < ((d+1 : ℕ) : WithBot ℕ))
    · intro i _
      exact counts (i.val+1) (Nat.succ_pos _)
  let t : ℚ := -(n : ℚ)
  let e := taylorEquiv t
  have shift : e (X-C t) = X := by
    change taylor t (X-C t) = X
    rw [map_sub, taylor_X, taylor_C, add_sub_cancel_right]
  change (X-C t)^k ∣ L ↔ ∀ j < k, (taylor t (Lagrange.interpolate _ node _)).coeff j = 0
  rw [← interp, ← X_pow_dvd_iff]
  change (X-C t)^k ∣ L ↔ X^k ∣ e L
  constructor
  · rintro ⟨q,h⟩
    exact ⟨e q, by rw [h, map_mul, map_pow, shift]⟩
  · rintro ⟨q,h⟩
    refine ⟨e.symm q, e.injective ?_⟩
    rw [h, map_mul, map_pow, shift, e.apply_symm_apply]
