import OMAStatements.S_oeis_a116020

-- Reduction oeis-a116020.R1 of A116020: Numbers n such that sigma(n) - phi(n) is a repdigit greater than 2.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Write P(n) = 4 * 10^n + 1 and Q(n) = (4 * 10^n - 13) / 9.
-- Proved here:
-- * n = 1, 2, 3 give exactly 123, 17243, 1772443 (and these are in the set).
-- * For n >= 4 with P(n), Q(n) both prime:
--   n mod 4 = 0: P(n) = 4 x^4 + 1 = (2x^2 + 2x + 1)(2x^2 - 2x + 1) with x = 10^(n/4).
--   n mod 3 = 1: 3 divides Q(n).          n mod 6 = 5: 7 divides P(n).
--   n mod 5 = 1: 41 divides P(n).         n mod 18 = 15: 19 divides Q(n).
--   n mod 22 = 17: 23 divides P(n).       n mod 22 = 18: 23 divides Q(n).
--   n mod 21 = 2: 43 divides Q(n).        n mod 13 = 7: 53 divides P(n).
-- Left open: the surviving even classes (n mod 4 = 2) in H1 and odd classes (n mod 6 = 3) in H2.

namespace OMA.R_oeis_a116020_R1

/-- No even `n ≥ 4` outside the proved residue classes makes both numbers prime. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 4 = 2 → n % 3 ≠ 1 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 21 ≠ 2 →
    n % 22 ≠ 18 → ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

/-- No odd `n ≥ 4` outside the proved residue classes makes both numbers prime. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n % 6 = 3 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 18 ≠ 15 → n % 21 ≠ 2 →
    n % 22 ≠ 17 → ¬ ((4 * 10 ^ n + 1).Prime ∧ ((4 * 10 ^ n - 13) / 9).Prime)

lemma pmod (n k r : ℕ) (hk : 10 ^ k % r = 1) : 10 ^ n % r = 10 ^ (n % k) % r := by
  conv_lhs => rw [← Nat.div_add_mod n k, pow_add, pow_mul]
  rw [Nat.mul_mod, Nat.pow_mod, hk, one_pow, ← Nat.mul_mod, one_mul]

lemma np {x r : ℕ} (hx : x.Prime) (hd : r ∣ x) (h1 : r ≠ 1) (hlt : r < x) : False := by
  rcases hx.eq_one_or_self_of_dvd r hd with h | h <;> omega

lemma alg4 (t : ℕ) (ht : 1 ≤ t) : ¬ (4 * 10 ^ (4 * t) + 1).Prime := by
  obtain ⟨y, hy⟩ : ∃ y, 10 ^ t = y + 1 := ⟨10 ^ t - 1, by have := Nat.one_le_pow t 10 (by norm_num); omega⟩
  have hy9 : 9 ≤ y := by
    have : 10 ≤ 10 ^ t := by
      calc 10 = 10 ^ 1 := by norm_num
        _ ≤ 10 ^ t := Nat.pow_le_pow_right (by norm_num) ht
    omega
  have e : 4 * 10 ^ (4 * t) + 1 = (2 * (y + 1) ^ 2 + 2 * (y + 1) + 1) * (2 * (y + 1) * y + 1) := by
    rw [mul_comm 4 t, pow_mul, hy]
    ring
  rw [e]
  intro hP
  rcases Nat.prime_mul_iff.mp hP with ⟨_, h⟩ | ⟨_, h⟩ <;> nlinarith

lemma core (n : ℕ) (hn : 4 ≤ n) (hP : (4 * 10 ^ n + 1).Prime)
    (hQ : ((4 * 10 ^ n - 13) / 9).Prime) :
    n % 4 ≠ 0 ∧ n % 3 ≠ 1 ∧ n % 6 ≠ 5 ∧ n % 5 ≠ 1 ∧ n % 18 ≠ 15 ∧ n % 22 ≠ 17 ∧
      n % 22 ≠ 18 ∧ n % 21 ≠ 2 ∧ n % 13 ≠ 7 := by
  have h4 : n % 4 ≠ 0 := by
    intro h
    obtain ⟨t, rfl⟩ : ∃ t, n = 4 * t := ⟨n / 4, by omega⟩
    exact alg4 t (by omega) hP
  have hbig : 10000 ≤ 10 ^ n := by
    calc 10000 = 10 ^ 4 := by norm_num
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have m9 := pmod n 1 9 (by norm_num)
  have m27 := pmod n 3 27 (by norm_num)
  have m7 := pmod n 6 7 (by norm_num)
  have m41 := pmod n 5 41 (by norm_num)
  have m19 := pmod n 18 19 (by norm_num)
  have m23 := pmod n 22 23 (by norm_num)
  have m43 := pmod n 21 43 (by norm_num)
  have m53 := pmod n 13 53 (by norm_num)
  rw [Nat.mod_one, pow_zero] at m9
  have r3 : n % 3 < 3 := Nat.mod_lt _ (by norm_num)
  have r6 : n % 6 < 6 := Nat.mod_lt _ (by norm_num)
  have r5 : n % 5 < 5 := Nat.mod_lt _ (by norm_num)
  have r18 : n % 18 < 18 := Nat.mod_lt _ (by norm_num)
  have r22 : n % 22 < 22 := Nat.mod_lt _ (by norm_num)
  have r21 : n % 21 < 21 := Nat.mod_lt _ (by norm_num)
  have r13 : n % 13 < 13 := Nat.mod_lt _ (by norm_num)
  generalize 10 ^ n = T at hP hQ hbig m9 m27 m7 m41 m19 m23 m43 m53
  refine ⟨h4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    rw [h] at m27
    norm_num at m27
    exact np hQ (r := 3) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m7
    norm_num at m7
    exact np hP (r := 7) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m41
    norm_num at m41
    exact np hP (r := 41) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m19
    norm_num at m19
    exact np hQ (r := 19) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m23
    norm_num at m23
    exact np hP (r := 23) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m23
    norm_num at m23
    exact np hQ (r := 23) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m43
    norm_num at m43
    exact np hQ (r := 43) (by omega) (by norm_num) (by omega)
  · intro h
    rw [h] at m53
    norm_num at m53
    exact np hP (r := 53) (by omega) (by norm_num) (by omega)

lemma parity (n : ℕ) (c4 : n % 4 ≠ 0) (c3 : n % 3 ≠ 1) (c6 : n % 6 ≠ 5) :
    n % 4 = 2 ∨ n % 6 = 3 := by
  omega

lemma fwd (hA : H1) (hB : H2) (n : ℕ) (hn : 1 ≤ n) (hp : (4 * 10 ^ n + 1).Prime)
    (hq : ((4 * 10 ^ n - 13) / 9).Prime) : n = 1 ∨ n = 2 ∨ n = 3 := by
  rcases Nat.lt_or_ge n 4 with h | h4
  · omega
  · exfalso
    obtain ⟨c4, c3, c6, c5, c18, c22a, c22b, c21, c13⟩ := core n h4 hp hq
    rcases parity n c4 c3 c6 with e | e
    · exact hA n h4 e c3 c5 c13 c21 c22b ⟨hp, hq⟩
    · exact hB n h4 e c5 c13 c18 c21 c22a ⟨hp, hq⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a116020.main := by
  intro hA hB
  apply Set.ext
  intro m
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
    OMA.S_oeis_a116020.p, OMA.S_oeis_a116020.q]
  constructor
  · rintro ⟨n, hn, hp, hq, rfl⟩
    rcases fwd hA hB n hn hp hq with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · rintro (rfl | rfl | rfl)
    · exact ⟨1, le_refl _, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨2, by norm_num, by norm_num, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num, by norm_num, by norm_num⟩

end OMA.R_oeis_a116020_R1
