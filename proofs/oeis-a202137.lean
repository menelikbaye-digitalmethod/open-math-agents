import OMAStatements.S_oeis_a202137
open Nat
-- k = 6 M^2 + 1 with M = (24 L + 1)! = d c, d = 24 i + 25: then 24 (k + i) + 1 = (12 M)^2 + d
-- lies strictly between consecutive squares and has the proper divisor d.
theorem OMA.solution : type_of% @OMA.S_oeis_a202137.main := fun L => ⟨6 * (24*L+1)! ^ 2 + 1, fun i _ => by
  obtain ⟨_|c, h⟩ := dvd_factorial (by omega) (by omega : 24*i+25 ≤ 24*L+1)
  · cases factorial_ne_zero _ h
  rw [h]
  exact ⟨fun ⟨r, _⟩ => by by_cases r ≤ 12*(24*i+25)*(c+1) <;> nlinarith,
    not_prime_of_dvd_of_lt ⟨144*(24*i+25)*(c+1)^2+1, by ring⟩ (by omega : 2 ≤ 24*i+25) (by ring_nf; omega)⟩⟩
