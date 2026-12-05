import OMAReductions.R_oeis_a354074_R1
import Mathlib
theorem OMA.solution : OMA.R_oeis_a354074_R1.H2 := by
  intro d p hd hp hN
  have hpp := Nat.prime_of_mem_primeFactors hp
  have := hpp.two_le
  obtain ⟨m, hm⟩ : ∃ m, (p-1)*d+1 = p^m := ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) fun hq h => Finset.mem_singleton.1 (hN ▸ Nat.mem_primeFactors.2 ⟨hq, h, by omega⟩)⟩
  have e : ∑ j ∈ Finset.range m, p^j = d := by
    rw [Nat.geomSum_eq (by omega), ← hm]; simp; exact Nat.mul_div_cancel_left d (by omega)
  rcases m with _|_|m
  iterate 2 simp at e; omega
  exact ⟨m+1, by omega, e⟩
