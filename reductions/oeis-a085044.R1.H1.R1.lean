import OMAReductions.R_oeis_a085044_R1

-- Reduction oeis-a085044.R1.H1.R1 of step H1 of oeis-a085044.R1 (A085044, n = 2 mod 4).
-- Credit: @rhgndf

/-!
Write `τ` for the number of divisors. Call `(p, q)` a *good pair* if `p` and `q` are odd primes
with `p + 1 = 2 q`, for instance `(5, 3)`, `(13, 7)`, `(37, 19)`, `(61, 31)`, `(73, 37)`.
For a good pair, `τ 2 + τ (2 p) = 2 + 4 = 6 = τ (4 q) = τ (2 + 2 p)`.
Let `n ≡ 2 (mod 4)` and apply the `lift` lemma of the parent reduction to this seed:

* if `p ∤ n` and `q ∤ n`, then `k = p n` works (`n = 2 m`, `k = 2 p m`, `n + k = 4 q m`);
* if `p ∣ n`, `p ^ 2 ∤ n` and `q ∤ n`, then `k = n / p` works (`n = 2 p m`, `k = 2 m`,
  `n + k = 4 q m`).

So a good pair settles every `n ≡ 2 (mod 4)` with `q ∤ n` and `p ^ 2 ∤ n` (lemma `pair`), whatever
the other prime factors of `n` are. In particular the exponents of `3` and `5`, which the parent
step is about, play no role for the pairs `(13, 7)` and `(37, 19)`.

Using the three pairs `(5, 3)`, `(13, 7)`, `(37, 19)`, what is left is: `n ≡ 2 (mod 4)` with
(`3 ∣ n` or `5 ^ 2 ∣ n`) and (`7 ∣ n` or `13 ^ 2 ∣ n`) and (`19 ∣ n` or `37 ^ 2 ∣ n`).
H1 is the main case `3 * 7 * 19 ∣ n`; H2, H3, H4 are the three thin cases with a square factor.
-/

namespace OMA.R_oeis_a085044_R1_H1_R1

/-- Main case: `n ≡ 2 (mod 4)` divisible by `3`, `7` and `19`. -/
def H1 : Prop := ∀ n : ℕ, n % 4 = 2 → 3 ∣ n → 7 ∣ n → 19 ∣ n →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 2 (mod 4)` divisible by `5 ^ 2`, by `7` or `13 ^ 2`, and by `19` or `37 ^ 2`. -/
def H2 : Prop := ∀ n : ℕ, n % 4 = 2 → 5 ^ 2 ∣ n → (7 ∣ n ∨ 13 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 2 (mod 4)` divisible by `13 ^ 2`, by `3` or `5 ^ 2`, and by `19` or `37 ^ 2`. -/
def H3 : Prop := ∀ n : ℕ, n % 4 = 2 → 13 ^ 2 ∣ n → (3 ∣ n ∨ 5 ^ 2 ∣ n) → (19 ∣ n ∨ 37 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `n ≡ 2 (mod 4)` divisible by `37 ^ 2`, by `3` or `5 ^ 2`, and by `7` or `13 ^ 2`. -/
def H4 : Prop := ∀ n : ℕ, n % 4 = 2 → 37 ^ 2 ∣ n → (3 ∣ n ∨ 5 ^ 2 ∣ n) → (7 ∣ n ∨ 13 ^ 2 ∣ n) →
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card

/-- `τ p = 2` for a prime `p`. -/
lemma tau_prime (p : ℕ) (hp : p.Prime) : p.divisors.card = 2 := by
  rw [Nat.Prime.divisors hp]
  exact Finset.card_pair (Nat.Prime.one_lt hp).ne

/-- `τ 4 = 3`. -/
lemma tau_four : (4 : ℕ).divisors.card = 3 := by decide

/-- The seed of a good pair: `τ 2 + τ (2 p) = τ (2 + 2 p)`, that is `2 + 4 = 6`. -/
lemma seed (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 = 2 * q) (hq2 : q ≠ 2) :
    (2 : ℕ).divisors.card + (2 * p).divisors.card = (2 + 2 * p).divisors.card := by
  have hp2 : (2 : ℕ) ≠ p := by omega
  have c2p : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).2 hp2
  have c2q : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).2 (Ne.symm hq2)
  have c4q : Nat.Coprime 4 q := Nat.Coprime.mul_left c2q c2q
  have e : 2 + 2 * p = 4 * q := by omega
  rw [e, Nat.Coprime.card_divisors_mul c2p, Nat.Coprime.card_divisors_mul c4q,
    tau_prime 2 Nat.prime_two, tau_prime p hp, tau_prime q hq, tau_four]

/-- Good pair, `p ∤ n`, `q ∤ n`: `k = p n`. Here `n = 2 m`. -/
lemma case_mul (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 = 2 * q) (hq2 : q ≠ 2)
    (c2 : Nat.Coprime 2 m) (cp : Nat.Coprime p m) (cq : Nat.Coprime q m) :
    ∃ k : ℕ, 1 ≤ k ∧ (2 * m).divisors.card + k.divisors.card = (2 * m + k).divisors.card := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at c2
  have e : 2 + 2 * p = 2 * 2 * q := by omega
  have cs : Nat.Coprime (2 + 2 * p) m := by
    rw [e]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 c2) cq
  refine ⟨2 * p * m, Nat.one_le_iff_ne_zero.2
    (Nat.mul_ne_zero (Nat.mul_ne_zero (by norm_num) (Nat.Prime.ne_zero hp)) hm), ?_⟩
  exact OMA.R_oeis_a085044_R1.lift 2 (2 * p) m c2 (Nat.Coprime.mul_left c2 cp) cs
    (seed p q hp hq hpq hq2)

/-- Good pair, `p ∣ n`, `p ^ 2 ∤ n`, `q ∤ n`: `k = n / p`. Here `n = 2 p m`. -/
lemma case_div (p q m : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 = 2 * q) (hq2 : q ≠ 2)
    (c2 : Nat.Coprime 2 m) (cp : Nat.Coprime p m) (cq : Nat.Coprime q m) :
    ∃ k : ℕ, 1 ≤ k ∧
      (2 * p * m).divisors.card + k.divisors.card = (2 * p * m + k).divisors.card := by
  have hm : m ≠ 0 := by
    rintro rfl
    simp at c2
  have e : 2 * p + 2 = 2 * 2 * q := by omega
  have cs : Nat.Coprime (2 * p + 2) m := by
    rw [e]
    exact Nat.Coprime.mul_left (Nat.Coprime.mul_left c2 c2) cq
  have h := seed p q hp hq hpq hq2
  rw [add_comm (2 : ℕ).divisors.card, add_comm 2 (2 * p)] at h
  refine ⟨2 * m, Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by norm_num) hm), ?_⟩
  exact OMA.R_oeis_a085044_R1.lift (2 * p) 2 m (Nat.Coprime.mul_left c2 cp) c2 cs h

/-- A good pair `(p, q)` settles every `n ≡ 2 (mod 4)` with `q ∤ n` and `p ^ 2 ∤ n`. -/
lemma pair (p q n : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p + 1 = 2 * q) (hq2 : q ≠ 2)
    (hn : n % 4 = 2) (hqn : ¬ q ∣ n) (hpn : ¬ p ^ 2 ∣ n) :
    ∃ k : ℕ, 1 ≤ k ∧ n.divisors.card + k.divisors.card = (n + k).divisors.card := by
  obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m := ⟨n / 2, by omega⟩
  have c2 : Nat.Coprime 2 m := (Nat.Prime.coprime_iff_not_dvd Nat.prime_two).2 (by omega)
  have cq : Nat.Coprime q m :=
    (Nat.Prime.coprime_iff_not_dvd hq).2 (fun h => hqn (Dvd.dvd.mul_left h 2))
  by_cases hpm : p ∣ m
  · obtain ⟨r, rfl⟩ := hpm
    have c2r : Nat.Coprime 2 r := Nat.Coprime.coprime_mul_left_right c2
    have cqr : Nat.Coprime q r := Nat.Coprime.coprime_mul_left_right cq
    have cpr : Nat.Coprime p r := by
      refine (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => hpn ?_)
      obtain ⟨s, rfl⟩ := h
      exact ⟨2 * s, by ring⟩
    have e : 2 * (p * r) = 2 * p * r := by ring
    rw [e]
    exact case_div p q r hp hq hpq hq2 c2r cpr cqr
  · exact case_mul p q m hp hq hpq hq2 c2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm) cq

lemma p7 : Nat.Prime 7 := by norm_num
lemma p13 : Nat.Prime 13 := by norm_num
lemma p19 : Nat.Prime 19 := by norm_num
lemma p37 : Nat.Prime 37 := by norm_num

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a085044_R1.H1 := by
  intro h1 h2 h3 h4 n hn _
  by_cases a : 3 ∣ n ∨ 5 ^ 2 ∣ n
  · by_cases b : 7 ∣ n ∨ 13 ^ 2 ∣ n
    · by_cases c : 19 ∣ n ∨ 37 ^ 2 ∣ n
      · by_cases s5 : 5 ^ 2 ∣ n
        · exact h2 n hn s5 b c
        · by_cases s13 : 13 ^ 2 ∣ n
          · exact h3 n hn s13 a c
          · by_cases s37 : 37 ^ 2 ∣ n
            · exact h4 n hn s37 a b
            · exact h1 n hn (a.resolve_right s5) (b.resolve_right s13) (c.resolve_right s37)
      · rw [not_or] at c
        exact pair 37 19 n p37 p19 (by norm_num) (by norm_num) hn c.1 c.2
    · rw [not_or] at b
      exact pair 13 7 n p13 p7 (by norm_num) (by norm_num) hn b.1 b.2
  · rw [not_or] at a
    exact pair 5 3 n Nat.prime_five Nat.prime_three (by norm_num) (by norm_num) hn a.1 a.2

end OMA.R_oeis_a085044_R1_H1_R1
