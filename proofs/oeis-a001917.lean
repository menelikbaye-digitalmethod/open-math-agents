import OMAStatements.S_oeis_a001917

private lemma order_certificate (m : ℕ)
    (h : 2^364 % m = 1 % m ∧ 2^182 % m ≠ 1 % m ∧
      2^52 % m ≠ 1 % m ∧ 2^28 % m ≠ 1 % m) : orderOf (2 : ZMod m) = 364 := by
  have cast_pow (e : ℕ) : (2 : ZMod m)^e = 1 ↔ 2^e % m = 1 % m := by
    simpa only [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] using
      ZMod.natCast_eq_natCast_iff' (2^e) 1 m
  apply orderOf_eq_of_pow_and_pow_div_prime (by decide) ((cast_pow 364).2 h.1)
  intro p hp hdvd
  have hm := hp.mem_primeFactors hdvd (by decide : (364 : ℕ) ≠ 0)
  rw [show (364 : ℕ).primeFactors = ({2, 7, 13} : Finset ℕ) by decide +kernel] at hm
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with (rfl | rfl | rfl)
  · exact mt (cast_pow 182).1 h.2.1
  · exact mt (cast_pow 52).1 h.2.2.1
  · exact mt (cast_pow 28).1 h.2.2.2

-- The order of 2 is 364 both modulo 1093 and modulo its square.
open OMA.S_oeis_a001917 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a001917.main) := by
  intro h
  have hp : Nat.Prime 1093 := by norm_num
  have h₁ : orderOf (2 : ZMod 1093) = 364 := order_certificate _ (by decide +kernel)
  have h₂ : orderOf (2 : ZMod (1093^2)) = 364 := order_certificate _ (by decide +kernel)
  have lower (p : ℕ) (hp : p.Prime) (ord : orderOf (2 : ZMod (p^2)) = 364) :
      p^(2-1) * (p-1) / 364 ≤ cosets (p^2) := by
    rw [← Nat.totient_prime_pow hp two_pos, ← ord]
    exact Finset.single_le_sum (fun d _ => Nat.zero_le (d.totient / orderOf (2 : ZMod d)))
      (Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, (pow_pos hp.pos 2).ne'⟩,
        one_lt_pow₀ hp.one_lt two_ne_zero⟩)
  have count := h 1093 2 hp (by decide) (by decide)
  rw [primeTerm, h₁] at count
  exact (by decide : ¬3279 ≤ 6)
    (Eq.mp (congrArg (3279 ≤ ·) count.symm) (lower 1093 hp h₂))
