import OMAStatements.S_oeis_a069869

/-!
# Reduction of A069869 (`n` with no partition whose concatenation is prime)

Concatenation multiplies earlier parts by powers of `10 ≡ 1 (mod 3)`, so the concatenation of
a partition of `n` is `≡ n (mod 3)`, and it is at least `n`. Hence for `n = 3k` with `k > 1`
every concatenation is a multiple of `3` that exceeds `3`, and no partition of `1` gives a
prime. Conversely, a prime `n` is its own one-part partition and `n = 3k` with `k > 1` is
excluded, so the open direction concerns composite `n` prime to `3`; it is split by `n mod 3`.
-/

namespace OMA.R_oeis_a069869_R1

open OMA.S_oeis_a069869

/-- Composite `n ≡ 1 (mod 3)` have a partition with prime concatenation. -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 3 = 1 → HasPartitionPrime n

/-- Composite `n ≡ 2 (mod 3)` have a partition with prime concatenation. -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ¬ n.Prime → n % 3 = 2 → HasPartitionPrime n

theorem concat_cons (a : ℕ) (L : List ℕ) :
    concat10 (a :: L) = concat10 L +
      10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a := by
  unfold concat10
  rw [List.flatMap_cons, List.reverse_append, List.reverse_reverse, Nat.ofDigits_append,
    Nat.ofDigits_digits]

theorem concat_nil : concat10 [] = 0 := by simp [concat10]

theorem concat_single (n : ℕ) : concat10 [n] = n := by
  rw [concat_cons, concat_nil]; simp

theorem concat_ge (L : List ℕ) : L.sum ≤ concat10 L := by
  induction L with
  | nil => simp [concat_nil]
  | cons a L ih =>
    rw [concat_cons, List.sum_cons]
    have : a ≤ 10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a :=
      Nat.le_mul_of_pos_left a (Nat.pow_pos (by norm_num))
    omega

theorem concat_mod (L : List ℕ) : concat10 L % 3 = L.sum % 3 := by
  induction L with
  | nil => simp [concat_nil]
  | cons a L ih =>
    rw [concat_cons, List.sum_cons]
    have h10 : 10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) % 3 = 1 := by
      rw [Nat.pow_mod]; simp
    have : (10 ^ ((L.flatMap (fun m => (Nat.digits 10 m).reverse)).reverse.length) * a) % 3 =
        a % 3 := by
      rw [Nat.mul_mod, h10, one_mul, Nat.mod_mod]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069869.main := by
  intro h1 h2 n hn
  constructor
  · intro hno
    by_contra hc
    push Not at hc
    obtain ⟨hn1, hk⟩ := hc
    apply hno
    by_cases hp : n.Prime
    · refine ⟨[n], ?_, by simp, by rwa [concat_single]⟩
      intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      omega
    · rcases (by omega : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2) with h | h | h
      · exfalso
        have h3 : n ≠ 3 := by rintro rfl; exact hp Nat.prime_three
        exact hk (n / 3) (by omega) (by omega)
      · exact h1 n (by omega) hp h
      · exact h2 n (by omega) hp h
  · rintro (rfl | ⟨k, hk, rfl⟩) ⟨L, hpos, hsum, hprime⟩
    · rcases L with _ | ⟨a, _ | ⟨b, t⟩⟩
      · simp at hsum
      · simp only [List.sum_cons, List.sum_nil, add_zero] at hsum
        subst hsum
        rw [concat_single] at hprime
        exact Nat.not_prime_one hprime
      · have ha := hpos a (by simp)
        have hb := hpos b (by simp)
        simp only [List.sum_cons] at hsum
        omega
    · have hmod := concat_mod L
      have hge := concat_ge L
      rw [hsum] at hmod hge
      have h3 : 3 ∣ concat10 L := by omega
      rcases Nat.Prime.eq_one_or_self_of_dvd hprime 3 h3 with h | h
      · omega
      · omega

end OMA.R_oeis_a069869_R1
