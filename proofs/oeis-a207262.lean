import OMAStatements.S_oeis_a207262
import Mathlib

open ArithmeticFunction Nat Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a207262.main := by
  intro t
  dsimp only
  rw [show 4*t+2 = 2*(2*t+1) by omega]
  generalize h : 2*t+1 = n
  have hn : ¬2 ∣ n := by omega
  have f : (2*n).divisors.filter (fun d => ¬2 ∣ d) = n.divisors := by
    ext d
    simp only [mem_filter, mem_divisors]
    constructor
    · rintro ⟨⟨hd,_⟩,h2⟩
      exact ⟨(prime_two.coprime_iff_not_dvd.2 h2).symm.dvd_of_dvd_mul_left hd, by omega⟩
    · rintro ⟨hd,_⟩
      exact ⟨⟨dvd_mul_of_dvd_right hd 2, by omega⟩, fun h2 => hn (h2.trans hd)⟩
  rw [f, ← sigma_apply, ← sigma_apply,
    isMultiplicative_sigma.map_mul_of_coprime (prime_two.coprime_iff_not_dvd.2 hn),
    sigma_apply (n := 2), prime_two.divisors]
  simp [add_comm]
