import OMAStatements.S_mo_53097
import Mathlib
open Polynomial OMA.S_mo_53097
noncomputable section
private abbrev R := ℤ[X]
private def c : R →+* ℤ := constantCoeff
private def P : Ideal R := RingHom.ker (Polynomial.mapRingHom (Int.castRingHom (ZMod 2)))
private def Q : Ideal R := RingHom.ker ((Int.castRingHom (ZMod 2)).comp c)
private instance : P.IsPrime := RingHom.ker_isPrime _
private instance : Q.IsPrime := RingHom.ker_isPrime _
private def s : Q := ⟨2, by simp [Q, RingHom.mem_ker, c]; decide⟩
private lemma inc : P ≤ Q := by
  intro f hf
  change Polynomial.map _ f = 0 at hf
  have h := congrArg (fun g : (ZMod 2)[X] => g.coeff 0) hf
  change ((f.coeff 0 : ℤ) : ZMod 2) = 0
  simpa [coeff_map] using h
private lemma evenC {f : R} (hf : f ∈ Q) : 2 ∣ c f := by
  change ((c f : ℤ) : ZMod 2) = 0 at hf
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hf
private lemma mult4 {v : Q} (hv : v ∈ Q • (⊤ : Submodule R Q)) : 4 ∣ c v.val := by
  refine Submodule.smul_induction_on (p := fun z : Q => 4 ∣ c z.val) hv ?_ ?_
  · intro a ha b hb
    obtain ⟨i, hi⟩ := evenC ha
    obtain ⟨j, hj⟩ := evenC b.property
    change 4 ∣ c (a * b.val)
    rw [map_mul, hi, hj]
    exact ⟨i*j, by ring⟩
  · intro x y ih ij
    change 4 ∣ c (x.val + y.val)
    rw [map_add]
    exact dvd_add ih ij
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_53097.main) := by
  intro H
  let p : PrimeSpectrum R := ⟨P, inferInstance⟩
  let q : PrimeSpectrum R := ⟨Q, inferInstance⟩
  have hp : p ∈ zeros s := by
    refine ⟨X, ?_, ?_⟩
    · simp [p, P, RingHom.mem_ker]
    · let b : Q := ⟨X, by simp [Q, c, RingHom.mem_ker]⟩
      have hb : (2 : R) • b ∈ P • (⊤ : Submodule R Q) := Submodule.smul_mem_smul (by simp [P, RingHom.mem_ker]; exact CharP.cast_eq_zero _ 2) (by trivial)
      have eqn : (X : R) • s = (2 : R) • b := Subtype.ext (mul_comm _ _)
      exact eqn.symm ▸ hb
  have hspec : p ⤳ q := (PrimeSpectrum.le_iff_specializes p q).mp inc
  obtain ⟨a, ha, hv⟩ := hspec.mem_closed (H R Q s) hp
  have hd := mult4 hv
  change 4 ∣ c (a * 2) at hd
  rw [map_mul, map_ofNat] at hd
  apply ha
  change ((c a : ℤ) : ZMod 2) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr
  omega
