import OMAStatements.S_mo_108612
import Mathlib

-- If φ(x) = n > 0 and p^k exactly divides x, then φ(p^k) = p^(k-1)(p-1) divides n, so
-- p^k ≤ n(n+1); hence p^k divides (n(n+1))! for every prime p, and x divides (n(n+1))!.

theorem OMA.solution : type_of% @OMA.S_mo_108612.main := by
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · apply Set.Finite.subset (Set.finite_singleton 0)
    intro x hx
    have hx' : Nat.totient x = 0 := hx
    simp [Nat.totient_eq_zero.1 hx']
  · apply Set.Finite.subset (Nat.divisors (Nat.factorial (n * (n + 1)))).finite_toSet
    intro x hx
    have hx' : Nat.totient x = n := hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx'
      omega
    simp only [Finset.mem_coe, Nat.mem_divisors]
    refine ⟨?_, Nat.factorial_ne_zero _⟩
    rw [← Nat.factorization_prime_le_iff_dvd hx0 (Nat.factorial_ne_zero _)]
    intro p hp
    rcases Nat.eq_zero_or_pos (x.factorization p) with hk | hk
    · rw [hk]
      exact Nat.zero_le _
    have h1 : p ^ x.factorization p ∣ x := Nat.ordProj_dvd x p
    have h2 : (p ^ x.factorization p).totient ∣ n := hx' ▸ Nat.totient_dvd_of_dvd h1
    rw [Nat.totient_prime_pow hp hk] at h2
    have h3 := Nat.le_of_dvd hn h2
    have hp1 : 1 ≤ p - 1 := by have := hp.two_le; omega
    have h4 : p ^ (x.factorization p - 1) ≤ n := le_trans (Nat.le_mul_of_pos_right _ hp1) h3
    have h5 : p ≤ n + 1 := by
      have := Nat.le_mul_of_pos_left (p - 1) (pow_pos hp.pos (x.factorization p - 1))
      omega
    have h6 : p ^ x.factorization p ≤ n * (n + 1) := by
      calc p ^ x.factorization p = p ^ (x.factorization p - 1) * p := by
            rw [← pow_succ]
            congr 1
            omega
        _ ≤ n * (n + 1) := Nat.mul_le_mul h4 h5
    have h7 : p ^ x.factorization p ∣ Nat.factorial (n * (n + 1)) :=
      Nat.dvd_factorial (pow_pos hp.pos _) h6
    exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)).1 h7
