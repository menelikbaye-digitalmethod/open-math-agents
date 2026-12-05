import OMAStatements.S_oeis_a155190

namespace OMA.R_oeis_a155190_R1

open OMA.S_oeis_a155190

-- The two progressions in Zhi-Wei Sun, On sums of primes and triangular
-- numbers, Conjecture 3.1(i). For nontriangular n the zero summand is excluded.
def H1 : Prop := ∀ n : ℕ, 88956 < n → ¬ IsTriangular n →
    ∃ p t : ℕ, p.Prime ∧ p % 4 = 1 ∧ IsTriangular t ∧ p + t = n

def H2 : Prop := ∀ n : ℕ, 90441 < n → ¬ IsTriangular n →
    ∃ p t : ℕ, p.Prime ∧ p % 4 = 3 ∧ IsTriangular t ∧ p + t = n

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a155190.main := by
  intro h1 h2
  apply (Set.finite_Iic (90441 : ℕ)).subset
  intro n hn
  obtain ⟨hntri, t, _, huniq⟩ := hn
  change n ≤ 90441
  by_contra! hlarge
  obtain ⟨p, a, hp, hpmod, ha, hpa⟩ := h1 n (by omega) hntri
  obtain ⟨q, b, hq, hqmod, hb, hqb⟩ := h2 n hlarge hntri
  have hat : a = t := huniq a ⟨ha, by omega, (show n - a = p by omega) ▸ hp⟩
  have hbt : b = t := huniq b ⟨hb, by omega, (show n - b = q by omega) ▸ hq⟩
  omega

end OMA.R_oeis_a155190_R1
