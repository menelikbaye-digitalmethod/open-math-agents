import OMAStatements.S_oeis_a301534

/-!
# A counterexample to Zhi-Wei Sun’s conjecture for primes congruent to 7 modulo 12

Steven Enamakel’s November 2026 research archive reports the counterexample
28,662,666,283. Michael D. Hirschhorn gives the representation formula for
x² + 3y² in Three Classical Results on Representations of a Number.
We verify the prime and an obstructing prime divisor for each remainder.
-/

namespace SunThree

/-- The prime factors of the group order supply the tests in Édouard Lucas's criterion. -/
private theorem checkLucas (p : ℕ) (a : ZMod p) (factors : List ℕ)
    (hprod : factors.prod = p - 1) (ha : a ^ (p - 1) = 1)
    (hf : ∀ q ∈ factors, Nat.Prime q ∧ a ^ ((p - 1) / q) ≠ 1) : Nat.Prime p := by
  apply lucas_primality p a ha
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Nat.prime_iff.mp hq).dvd_prod_iff.mp hdiv
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (hf r hr).1).mp hqr
  exact (hf q hr).2

theorem witnessPrime : Nat.Prime 28662666283 := by
  apply checkLucas _ 5 [2, 3, 3, 113, 151, 93323] (by decide) (by reduce_mod_char)
  intro q h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    constructor
    · norm_num
    · reduce_mod_char
      decide

/-- At a prime where negative three is a nonsquare, a zero of the form has both coordinates zero. -/
theorem bad_norm {p m : ℕ} (hp : p.Prime) (hj : jacobiSym (-3) p = -1)
    (hp1 : p ∣ m) (hp2 : ¬ p ^ 2 ∣ m) (x y : ℕ) : x ^ 2 + 3 * y ^ 2 ≠ m := by
  rintro rfl
  let : Fact p.Prime := ⟨hp⟩
  have h := (ZMod.natCast_eq_zero_iff _ p).2 hp1
  push_cast at h
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-3 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -h
    exact ZMod.nonsquare_of_jacobiSym_eq_neg_one hj (by simpa using hs)
  have hx : (x : ZMod p) = 0 := by simpa [hy] using h
  obtain ⟨u, hu⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hx
  obtain ⟨v, hv⟩ := (ZMod.natCast_eq_zero_iff _ p).1 hy
  apply hp2
  exact ⟨u ^ 2 + 3 * v ^ 2, by rw [hu, hv]; ring⟩

private def candidates : List ℕ :=
  [11, 17, 23, 29, 47, 71, 89, 101, 113, 149, 167, 233, 383, 389, 467, 641,
   911, 1637, 1823, 51839, 67409, 104549, 150779]

private theorem prime_obstruction {q : ℕ} (hq : q ∈ candidates) :
    q.Prime ∧ jacobiSym (-3) q = -1 := by
  simp only [candidates, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num

/- Every possible exponent has a prime that divides the remainder exactly once. -/
private theorem finite_check : ∀ z : Fin 31,
    let r := 28662666283 - 15 * 2 ^ z.val
    candidates.any (fun q => decide (q ∣ r ∧ ¬ q^2 ∣ r)) = true := by
  decide +kernel

theorem no_representation (x y z : ℕ) :
    x^2 + 3*y^2 + 15*2^z ≠ 28662666283 := by
  intro he
  have hz : z < 31 := by
    by_contra! hlarge
    have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) hlarge
    change 2147483648 ≤ 2^z at hpow
    omega
  have heq : 28662666283 - 15*2^z = x^2 + 3*y^2 := by omega
  obtain ⟨q, hq, hdiv⟩ := List.any_eq_true.mp (finite_check ⟨z, hz⟩)
  have hcert : q ∣ 28662666283 - 15*2^z ∧ ¬ q^2 ∣ 28662666283 - 15*2^z :=
    of_decide_eq_true hdiv
  have hprime := prime_obstruction hq
  exact bad_norm hprime.1 hprime.2 hcert.1 hcert.2 x y heq.symm

end SunThree

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a301534.main) := by
  intro conjecture
  obtain ⟨x, y, z, he⟩ :=
    conjecture 28662666283 SunThree.witnessPrime (by decide) (by decide)
  exact SunThree.no_representation x y z he
