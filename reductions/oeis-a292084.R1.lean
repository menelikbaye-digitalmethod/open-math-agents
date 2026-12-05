import OMAStatements.S_oeis_a292084

-- Reduction oeis-a292084.R1 of A292084: a(n) = least prime p such that 2*p + 1 equals (2*n - 1)*q where q is a prime, or 0 if no such p exists.
-- Credit: @eilamc14
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a292084_R1

open OMA.S_oeis_a292084

def H1 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 0 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 1 ∧ q ≤ 4 * n - 3 ∧
    2 * p + 1 = (2 * n - 1) * q

def H2 : Prop := ∀ n : ℕ, 1 < n → n % 2 = 1 →
  ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q % 4 = 3 ∧ q ≤ 4 * n - 3 ∧
    2 * p + 1 = (2 * n - 1) * q

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a292084.main := by
  intro he ho n hn
  constructor
  · have hex : ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ q ≤ 4 * n - 3 ∧
        2 * p + 1 = (2 * n - 1) * q := by
      have hp : n % 2 = 0 ∨ n % 2 = 1 := by omega
      rcases hp with h | h
      · obtain ⟨p,q,hp,hq,_,hb,heq⟩ := he n hn h
        exact ⟨p,q,hp,hq,hb,heq⟩
      · obtain ⟨p,q,hp,hq,_,hb,heq⟩ := ho n hn h
        exact ⟨p,q,hp,hq,hb,heq⟩
    obtain ⟨p,q,hp,hq,hb,heq⟩ := hex
    refine ⟨p, ⟨hp,q,hq,heq⟩, ?_⟩
    have hmul := Nat.mul_le_mul_left (2*n-1) hb
    rw [← heq] at hmul
    have hpoly : (2*n-1)*(4*n-3) + 10*n = 8*n^2+3 := by
      zify [show 1 ≤ 2*n by omega, show 3 ≤ 4*n by omega]
      ring
    have hsub : 5*n ≤ 4*n^2 := by
      have h := Nat.mul_le_mul_left n (show 2 ≤ n by omega)
      nlinarith
    omega
  · intro p hp
    obtain ⟨hprime,q,hq,heq⟩ := hp
    by_contra! h
    have hsmall : (2*p+1).Prime := by
      interval_cases p <;> norm_num at *
    have hd : 2*n-1 ∣ 2*p+1 := ⟨q,heq⟩
    rcases (Nat.dvd_prime hsmall).mp hd with ha | ha
    · omega
    · have hq2 := hq.two_le
      have hm := Nat.mul_le_mul_left (2*n-1) hq2
      omega

end OMA.R_oeis_a292084_R1
