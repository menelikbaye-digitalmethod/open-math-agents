import OMAStatements.S_mo_79087
import Mathlib
open OMA.S_mo_79087
private abbrev k := ZMod 2
private abbrev D := QuadraticAlgebra k 0 0
private def e : D := ⟨0,1⟩
private abbrev R := QuadraticAlgebra D e 0
private def s (a : R) : R := ⟨a.re + e*a.im, a.im⟩
private instance : Fintype D := Fintype.ofEquiv (k × k) ⟨fun p => ⟨p.1,p.2⟩, fun a => (a.re,a.im), fun _ => rfl, fun _ => rfl⟩
private instance : Fintype R := Fintype.ofEquiv (D × D) ⟨fun p => ⟨p.1,p.2⟩, fun a => (a.re,a.im), fun _ => rfl, fun _ => rfl⟩
private def sig : R ≃+* R where
  toFun := s
  invFun := s
  left_inv := by decide
  right_inv := by decide
  map_mul' := by decide
  map_add' := by decide
private def aug : R →+* k where
  toFun a := a.re.re
  map_one' := by decide
  map_zero' := by decide
  map_mul' := by decide
  map_add' := by decide
private def rho : D →+* k where
  toFun a := a.re
  map_one' := by decide
  map_zero' := by decide
  map_mul' := by decide
  map_add' := by decide
private def f : fixed sig →+* D where
  toFun a := a.val.re
  map_one' := by decide
  map_zero' := by decide
  map_mul' := by
    have aux : ∀ a b : R, s a = a → s b = b → (a*b).re = a.re*b.re := by decide
    exact fun a b => aux _ _ a.property b.property
  map_add' := by intro a b; rfl
private def y : R := ⟨0,1⟩
private def z : fixed sig := ⟨y^2, by change s (y^2) = y^2; decide⟩
theorem OMA.solution : type_of% @OMA.S_mo_79087.main := by
  refine ⟨R, inferInstance, sig, RingHom.ker aug, ?_, ?_, ?_⟩
  · exact sig.left_inv
  · change ∀ x : R, aug x = 0 → aug (s x) = 0
    decide
  intro B C _ _ E F h hh hinj
  classical
  have nil : (RingHom.ker rho) ^ 2 = 0 := by
    apply le_antisymm _ bot_le
    rw [pow_two, Ideal.mul_le]
    exact (by decide : ∀ a : D, rho a = 0 → ∀ b : D, rho b = 0 → a*b = 0)
  letI : CharP D 2 := ⟨fun n => by
    rw [← map_natCast (algebraMap k D), ← map_zero (algebraMap k D), (show Function.Injective (algebraMap k D) from QuadraticAlgebra.C_injective).eq_iff]
    exact CharP.cast_eq_zero_iff k 2 n⟩
  
  let q := DividedPowers.CharP.dividedPowers D 2 nil
  obtain ⟨v,hv,-⟩ := F.universal (RingHom.ker rho) q f (fun _ ha => ha)
  have hy : E.map y ∈ E.K := E.mem (show aug y = 0 by decide)
  have hp := E.pd.factorial_mul_dpow_eq_pow (n := 2) hy
  have two : (2:B) = 0 := by
    have t := congrArg E.map (show (2:R) = 0 by decide)
    rw [map_ofNat, map_zero] at t
    exact t
  have hy2 : E.map y ^ 2 = 0 := by simpa [Nat.factorial,two] using hp.symm
  have hz : h (F.map z) = 0 := by simpa [z] using (DFunLike.congr_fun hh z).trans (show E.map (y^2) = 0 by rw [map_pow,hy2])
  have hzero := hinj (hz.trans h.map_zero.symm)
  have hvz := DFunLike.congr_fun hv.1 z
  change v (F.map z) = f z at hvz
  rw [hzero,map_zero] at hvz
  exact (by decide : (0:D) ≠ f z) hvz
