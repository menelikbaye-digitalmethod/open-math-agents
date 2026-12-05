import OMAStatements.S_mo_486686
import Mathlib
open OMA.S_mo_486686
 theorem OMA.solution : type_of% @OMA.S_mo_486686.main := by
  intro n hn U hU p hp g hs sym pos herm C L tors hc hl
  have jj (v : V n) : J (J v) = -v := by simp [J, smul_smul]
  have cx (a b : V n) : C (J a) b = J (C a b) := by simp [J]
  have cy (a b : V n) : C a (J b) = J (C a b) := by simp [J]
  have eqd (a b v : V n) : D (fun q => g q (J a) (J b)) p v = D (fun q => g q a b) p v := by
    have he : (fun q => g q (J a) (J b)) =ᶠ[nhds p] (fun q => g q a b) := Filter.mem_of_superset (hU.mem_nhds hp) (fun q hq => herm q hq a b)
    unfold D
    rw [he.fderiv_eq]
  have ident (x y z : V n) : g p (C x y) z = g p (L x y) z - domega (fun q a b => g q a b) p (J x) y z / 2 := by
    unfold domega
    change g p (C x y) z = g p (L x y) z - (D (fun q => g q (J y) z) p (J x) + D (fun q => g q (J z) (J x)) p y + D (fun q => g q (J (J x)) y) p z) / 2
    rw [eqd, hc (J x), cx, cy, jj, cx, herm p hp, jj, hl y, hl z]
    simp only [map_neg, LinearMap.neg_apply]
    have h := (hc x y z).symm.trans (hl x y z)
    rw [tors y z, tors y x, tors z x, sym p hp z (L x y), sym p hp x (L z y), sym p hp (L x z) y]
    linarith
  refine ⟨ident, ?_, ?_, ?_⟩
  · intro closed x y
    by_contra h
    have hpos := pos p hp (C x y - L x y) (sub_ne_zero.mpr h)
    have he := ident x y (C x y - L x y)
    rw [closed] at he
    rw [map_sub (g p), LinearMap.sub_apply] at hpos
    linarith
  · intro v w
    have he := herm p hp (J v) w
    simp only [jj, map_neg, LinearMap.neg_apply] at he
    apply Complex.ext <;> simp [gc, hol, herm p hp] <;> linarith
  · intro v hv h
    have he := congrArg Complex.re h
    simp [gc, hol, herm p hp] at he
    linarith [pos p hp v hv]
