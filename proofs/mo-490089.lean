import OMAStatements.S_mo_490089
import Mathlib

open OMA.S_mo_490089

theorem OMA.solution : type_of% @OMA.S_mo_490089.main := by
  intro n
  rw [eq_top_iff, ← Equiv.Perm.closure_isSwap]
  refine Subgroup.closure_mono ?_
  rintro _ ⟨a, b, hab, rfl⟩
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => hab (Fin.ext (by subst h; omega))
  let f : Fin (2 ^ n) ≃ (Fin n → Bool) := Fintype.equivOfCardEq (by simp)
  let m : Fin n := ⟨n - 1, by omega⟩
  let s := Function.update (f a) m (!(f a m))
  have hsa : s ≠ f a := fun h => by simpa [s] using congrFun h m
  let e := f.trans (Equiv.swap (f b) s)
  have hea : e a = f a := Equiv.swap_apply_of_ne_of_ne (fun h => hab (f.injective h)) hsa.symm
  have heb : e b = s := Equiv.swap_apply_left (f b) s
  have key (z : Fin (2 ^ n)) {i : Fin n} (hi : i ≠ m) : e (Equiv.swap a b z) i = e z i := by
    rcases eq_or_ne z a with rfl | hza; { simp [hea, heb, s, hi] }
    rcases eq_or_ne z b with rfl | hzb; { simp [hea, heb, s, hi] }
    rw [Equiv.swap_apply_of_ne_of_ne hza hzb]
  refine ⟨e, fun d x y hxy i hi => ?_⟩
  by_cases hm : i = m
  · have hi' : i.1 = n - 1 := by rw [hm]
    rw [e.injective (funext fun j => hxy j (by have := j.2; omega))]
  · rw [key x hm, key y hm]; exact hxy i hi
