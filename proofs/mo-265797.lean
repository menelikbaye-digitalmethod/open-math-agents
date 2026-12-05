import OMAStatements.S_mo_265797
import Mathlib

open OMA.S_mo_265797

theorem OMA.solution : type_of% @OMA.S_mo_265797.main := by
  classical
  constructor
  · intro R _ _ _
    have h2 : (2 : R) = 0 := CharP.cast_eq_zero R 2
    have hz (x : R) (hx : x ^ 2 = 0) : x = 0 := IsNilpotent.eq_zero ⟨2, hx⟩
    constructor
    · exact ⟨fun x y => Subtype.ext ((hz x.val x.property).trans (hz y.val y.property).symm)⟩
    · have hu (u : Mu R) : u.val = 1 := by
        apply Units.ext
        have h : (u.val : R)^2 = 1 := by
          simpa using congrArg (fun a : Rˣ => (a : R)) u.property
        have hh : ((u.val : R) - 1)^2 = 0 := by
          calc
            _ = (u.val : R)^2 - 2*(u.val : R) + 1 := by ring
            _ = 0 := by rw [h, h2, zero_mul, sub_zero]; simpa only [one_add_one_eq_two] using h2
        exact sub_eq_zero.mp (hz _ hh)
      exact ⟨fun x y => Subtype.ext ((hu x).trans (hu y).symm)⟩
  · intro k _ _
    let e : DualNumber k := DualNumber.eps
    have he : e ^ 2 = 0 := by simpa only [pow_two] using (DualNumber.eps_mul_eps (R := k))
    have hn : e ≠ 0 := by
      intro h
      have hh := congrArg (@TrivSqZeroExt.snd k k) h
      change (1 : k) = 0 at hh
      exact one_ne_zero hh
    have h2k : (2 : k) = 0 := CharP.cast_eq_zero k 2
    have h2 : (2 : DualNumber k) = 0 := by
      simpa only [map_ofNat, map_zero] using congrArg (TrivSqZeroExt.inlAlgHom k k k) h2k
    have hs : (1 + e)^2 = 1 := by rw [add_sq, h2, zero_mul, zero_mul, add_zero, he, add_zero, one_pow]
    let u : (DualNumber k)ˣ := Units.mkOfMulEqOne (1+e) (1+e) (by simpa only [pow_two] using hs)
    have hu : u^2 = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_one]
      exact hs
    refine ⟨⟨⟨⟨e, he⟩, ⟨0, by simp⟩, ?_⟩⟩, ⟨⟨⟨u, hu⟩, ⟨1, by simp⟩, ?_⟩⟩, ?_⟩
    · intro h
      exact hn (congrArg Subtype.val h)
    · intro h
      have hh : 1 + e = 1 := congrArg (fun a : Mu (DualNumber k) => (a.val : DualNumber k)) h
      exact hn (add_left_cancel (hh.trans (add_zero 1).symm))
    · let f (b : Bool) : ConstantTwo k := if b then ⟨1, by simp⟩ else ⟨0, by simp⟩
      have hi : Function.Injective f := by
        intro a b h
        cases a <;> cases b
        · rfl
        · have hh : (0 : k) = 1 := by
            simpa [f] using congrArg (fun z : ConstantTwo k => z.val) h
          exact False.elim (zero_ne_one hh)
        · have hh : (1 : k) = 0 := by
            simpa [f] using congrArg (fun z : ConstantTwo k => z.val) h
          exact False.elim (one_ne_zero hh)
        · rfl
      have hsur : Function.Surjective f := by
        intro x
        have hx : x.val * (x.val - 1) = 0 := by
          rw [mul_sub, mul_one, ← pow_two, x.property, sub_self]
        rcases mul_eq_zero.mp hx with h | h
        · exact ⟨false, Subtype.ext h.symm⟩
        · exact ⟨true, Subtype.ext (sub_eq_zero.mp h).symm⟩
      exact ⟨(Equiv.ofBijective f ⟨hi, hsur⟩).symm⟩
