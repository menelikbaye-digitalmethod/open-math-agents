import OMAStatements.S_oeis_a186707

-- Problem: A186707 (partial sums of the hcp crystal ball sequence): under the Bunyakovsky
-- conjecture the sequence contains infinitely many primes.
-- Upstream: statements/oeis-a186707.lean (statement by Sudharsan Rajendiran; the observation is
-- due to Charles R Greathouse IV, OEIS comment of Aug 21 2011).
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- AI-assisted: this proof was found with Claude (Claude Code); it does not port an earlier proof.
--
-- Proof sketch. Since 14n(n^3+4n^2+6n+4) = 14((n+1)^4 - 1), on even arguments
-- a(2j) = f(j) with f = 14X^4 + 28X^3 + 21X^2 + 7X + 1. The reverse of f is
-- X^4 + 7X^3 + 21X^2 + 28X + 14, which is Eisenstein at 7, hence irreducible; as f(0) = 1, a
-- factorisation of f reverses to a factorisation of the reverse, so f is irreducible. Also
-- f(0) = 1 has no prime divisor and the leading coefficient is 14 > 0. The hypothesis gives
-- infinitely many j with f(j) prime, and j -> 2j is injective.

namespace OMA.P186707
open OMA.S_oeis_a186707 Polynomial

noncomputable def f : Polynomial ℤ := C 14 * X ^ 4 + C 28 * X ^ 3 + C 21 * X ^ 2 + C 7 * X + C 1

noncomputable def g : Polynomial ℤ := X ^ 4 + C 7 * X ^ 3 + C 21 * X ^ 2 + C 28 * X + C 14

theorem f_deg : f.natDegree = 4 := by unfold f; compute_degree!

theorem g_deg : g.natDegree = 4 := by unfold g; compute_degree!

theorem g_monic : g.Monic := by
  show g.leadingCoeff = 1
  rw [leadingCoeff, g_deg]
  simp [g, coeff_X]

theorem prime7 : Prime (7 : ℤ) := Int.prime_iff_natAbs_prime.2 (by norm_num)

theorem g_irr : Irreducible g := by
  refine irreducible_of_eisenstein_criterion (P := Ideal.span {(7 : ℤ)})
    ((Ideal.span_singleton_prime (by norm_num)).2 prime7) ?_ ?_ ?_ ?_ g_monic.isPrimitive
  · rw [g_monic.leadingCoeff, Ideal.mem_span_singleton]; norm_num
  · intro n hn
    have hn' : n < 4 := by rw [← g_deg]; exact coe_lt_degree.1 hn
    rw [Ideal.mem_span_singleton]
    interval_cases n <;> simp [g, coeff_X]
  · exact natDegree_pos_iff_degree_pos.1 (by rw [g_deg]; norm_num)
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    simp [g, coeff_X]

theorem f_rev : f.reverse = g := by
  ext n
  rw [coeff_reverse, f_deg]
  rcases Nat.lt_or_ge 4 n with h | h
  · rw [revAt_eq_self_of_lt h, coeff_eq_zero_of_natDegree_lt (by rw [f_deg]; exact h),
      coeff_eq_zero_of_natDegree_lt (by rw [g_deg]; exact h)]
  · rw [revAt_le h]
    interval_cases n <;> simp [f, g, coeff_X, coeff_one]

theorem unit_of (p : Polynomial ℤ) (c : ℤ) (hc : p.coeff 0 * c = 1) (h : IsUnit p.reverse) :
    IsUnit p := by
  have h0 : p.coeff 0 ≠ 0 := by
    intro h0
    rw [h0] at hc
    simp at hc
  have hd : p.reverse.natDegree = 0 := natDegree_eq_zero_of_isUnit h
  rw [reverse_natDegree, natTrailingDegree_eq_zero.2 (Or.inr h0)] at hd
  rw [eq_C_of_natDegree_eq_zero hd]
  exact isUnit_C.2 (IsUnit.of_mul_eq_one _ hc)

theorem f_irr : Irreducible f := by
  constructor
  · intro hu
    have := natDegree_eq_zero_of_isUnit hu
    rw [f_deg] at this
    omega
  · intro p q hpq
    have h1 : g = p.reverse * q.reverse := by rw [← f_rev, hpq, reverse_mul_of_domain]
    have hc : p.coeff 0 * q.coeff 0 = 1 := by
      rw [← mul_coeff_zero, ← hpq]
      simp [f]
    rcases g_irr.isUnit_or_isUnit h1 with h | h
    · exact Or.inl (unit_of p _ hc h)
    · exact Or.inr (unit_of q _ (by rw [mul_comm]; exact hc) h)

theorem f_lead : 0 < f.leadingCoeff := by
  rw [leadingCoeff, f_deg]
  simp [f, coeff_X, coeff_one]

theorem a_even (j : ℕ) : a (2 * j) = f.eval (j : ℤ) := by
  have h : (14 * ((2 * j : ℕ) : ℤ) * (((2 * j : ℕ) : ℤ) ^ 3 + 4 * ((2 * j : ℕ) : ℤ) ^ 2
      + 6 * ((2 * j : ℕ) : ℤ) + 4) + 15 + (-1) ^ (2 * j))
      = 16 * (14 * (j : ℤ) ^ 4 + 28 * (j : ℤ) ^ 3 + 21 * (j : ℤ) ^ 2 + 7 * (j : ℤ) + 1) := by
    rw [Even.neg_one_pow (even_two_mul j)]
    push_cast
    ring
  unfold a
  rw [h, Int.mul_ediv_cancel_left _ (by norm_num)]
  simp [f]

end OMA.P186707

open OMA.S_oeis_a186707 OMA.P186707 in
theorem OMA.solution : type_of% @OMA.S_oeis_a186707.main := by
  intro hB
  have h := hB f f_irr f_lead (fun p hp => ⟨0, by
    have h1 : f.eval ((0 : ℕ) : ℤ) = 1 := by simp [f]
    rw [h1]
    intro hd
    have h2 : p ∣ 1 := by exact_mod_cast hd
    exact hp.one_lt.ne' (Nat.dvd_one.1 h2)⟩)
  have hinj : Set.InjOn (fun j : ℕ => 2 * j) {n : ℕ | ∃ q : ℕ, q.Prime ∧ f.eval (n : ℤ) = q} := by
    intro x _ y _ hxy
    simp only at hxy
    omega
  refine (h.image hinj).mono ?_
  rintro _ ⟨j, ⟨q, hq, hj⟩, rfl⟩
  exact ⟨q, hq, by rw [← hj]; exact a_even j⟩
