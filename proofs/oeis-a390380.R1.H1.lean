import OMAReductions.R_oeis_a390380_R1

/-! A finite square test for the exception at 6563. -/

namespace OMA.A390380Exception

private theorem castSq (a : ℤ) : ((a.natAbs ^ 2 : ℕ) : ℤ) = a ^ 2 := by
  rw [Nat.cast_pow, Int.natCast_natAbs, sq_abs]

private theorem absBound (a : ℤ) (ha : a ^ 2 ≤ 6563) : a.natAbs < 82 := by
  have hs : a.natAbs ^ 2 ≤ 6563 := by
    exact_mod_cast (show ((a.natAbs ^ 2 : ℕ) : ℤ) ≤ 6563 by rwa [castSq])
  by_contra! h
  have ht := Nat.pow_le_pow_left h 2
  norm_num at ht
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 10000 in
private theorem checked : ∀ x y : Fin 82,
    (x.val ^ 2 + y.val ^ 2 - 6563).sqrt ^ 2 + 6563 ≠ x.val ^ 2 + y.val ^ 2 := by
  decide +kernel

set_option maxRecDepth 10000 in
theorem exception : OMA.R_oeis_a390380_R1.H1 := by
  rintro ⟨x, y, z, hx, hy, _, he⟩
  have hsum : x.natAbs ^ 2 + y.natAbs ^ 2 = 6563 + z.natAbs ^ 2 := by
    have hZ : ((x.natAbs ^ 2 : ℕ) : ℤ) + ((y.natAbs ^ 2 : ℕ) : ℤ) =
        6563 + ((z.natAbs ^ 2 : ℕ) : ℤ) := by
      rw [castSq, castSq, castSq]
      linarith only [he]
    exact_mod_cast hZ
  have hdiff : x.natAbs ^ 2 + y.natAbs ^ 2 - 6563 = z.natAbs ^ 2 := by omega
  have hno := checked ⟨x.natAbs, absBound x hx⟩ ⟨y.natAbs, absBound y hy⟩
  dsimp only at hno
  exact hno (by simpa only [hdiff, Nat.sqrt_eq', Nat.add_comm] using hsum.symm)

end OMA.A390380Exception

theorem OMA.solution : OMA.R_oeis_a390380_R1.H1 :=
  OMA.A390380Exception.exception
