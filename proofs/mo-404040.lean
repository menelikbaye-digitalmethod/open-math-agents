import OMAStatements.S_mo_404040
import Mathlib

open OMA.S_mo_404040

theorem OMA.solution : type_of% @OMA.S_mo_404040.main := by
  intro n hn ⟨e⟩
  let B := squareRing n
  let g : B →+* ℤ := (RingHom.snd ℤ ℤ).comp B.subtype
  let P : PrimeSpectrum B := ⟨RingHom.ker g, RingHom.ker_isPrime g⟩
  letI : P.asIdeal.IsPrime := P.isPrime
  have hout : ¬ RingHom.ker (first n) ≤ P.asIdeal := by
    let t : B := ⟨(0, (n : ℤ)), by change ((0 : ℤ) : ZMod n) = ((n : ℤ) : ZMod n); simp⟩
    intro h
    have ht := h (show t ∈ RingHom.ker (first n) from rfl)
    change (n : ℤ) = 0 at ht
    omega
  have hall (v : supported n) : v = 1 := by
    let u : Bˣ := v.val
    have hloc := v.property P hout
    have heq : algebraMap B (Localization.AtPrime P.asIdeal) (u : B) = algebraMap B _ 1 := by
      rw [map_one]; exact congrArg Units.val hloc
    obtain ⟨c,hc⟩ := (IsLocalization.eq_iff_exists P.asIdeal.primeCompl (Localization.AtPrime P.asIdeal)).mp heq
    have hne : g c.val ≠ 0 := c.property
    have hprod := congrArg g hc
    simp only [map_mul, map_one, mul_one] at hprod
    have hs : g (u : B) = 1 := by rcases mul_eq_zero.mp (show g c.val * (g (u : B) - 1) = 0 by rw [mul_sub, mul_one, hprod, sub_self]) with h|h <;> omega
    have hcompat := (u : B).property
    change ((first n (u : B) : ℤ) : ZMod n) = ((g (u : B) : ℤ) : ZMod n) at hcompat
    rw [hs] at hcompat
    have hf : first n (u : B) = 1 := by
      rcases Int.units_eq_one_or (Units.map (first n).toMonoidHom u) with h|h
      · exact congrArg Units.val h
      · have hm : first n (u : B) = -1 := congrArg Units.val h
        rw [hm] at hcompat
        have hz : ((2 : ℤ) : ZMod n) = 0 := by push_cast at hcompat ⊢; linear_combination -hcompat
        have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd 2 n).mp hz
        have := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hd
        omega
    apply Subtype.ext
    apply Units.ext
    apply Subtype.ext
    exact Prod.ext hf hs
  have h := congrArg e (hall (e.symm (-1)))
  simp at h
