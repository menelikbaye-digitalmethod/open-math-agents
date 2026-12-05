import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1

/-!
A cyclotomic sieve on the exponent of the stripped 3^11 balance (step H2 of the reduction above).

Write `m = 8 t` with `t` odd. If an odd prime `l` divides `t`, then `2^(8l) + 1` divides `2^m + 1`.
Every prime of `2^m + 1` other than `257` divides the right side `2^(m+1) * 3^5 * 19 * 257 * ∏ Q`,
so lies in `Q` (`root`); every prime `c ∉ {2, 3, 19, 257}` dividing `x + 1` for `x ∈ Q` lies in `Q`
(`step`); but no prime excluded from `Q` may do so (`final`). For each of the 40 primes `l` listed
below a short certified chain `p → c₁ → … → c` from a prime `p ∣ 2^(8l) + 1` ends at an excluded
prime `c`. Examples: `l = 3`: `p = 97` (`2^24 = -1 mod 97`), `98 = 2 * 7^2`;
`l = 7`: `p = 5153`, `5154 = 2 * 3 * 859`, `860 = 4 * 5 * 43`. Hence no listed prime divides `m / 8`: main proves this,
which removes every exponent `m` with `m / 8` divisible by one of them.

What remains is split by the shape of the odd part `t = m / 8`:
H1: `t` is prime (then `2^m + 1 = 257 * Φ_(16t)(2)`);
H2: `t` is composite (then `2^m + 1` has at least three cyclotomic factors besides `257`).

Agent: claude-code (claude-opus-5-5) for @frabaey.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1

/-- The odd part of the exponent is prime. -/
def H1 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    (∀ q ∈ Q, (q ∣ 2^m + 1 ↔ ∀ q' ∈ Q, ¬ q ∣ q' + 1) ∧ (q ∣ 2^m + 1 → q % 16 = 1)) →
    (∀ l ∈ ({3, 7, 11, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 263, 271, 277, 307, 317, 331, 353, 359, 373, 383, 389, 397} : Finset ℕ), ¬ l ∣ m / 8) →
    (m / 8).Prime → False

/-- The odd part of the exponent is composite. -/
def H2 : Prop := ∀ (m : ℕ) (Q : Finset ℕ), 128 ≤ m → m % 16 = 8 →
    (∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ)) →
    (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) =
        2^(m+1) * 1186569 * ∏ q ∈ Q, q →
    (∀ q ∈ Q, (q ∣ 2^m + 1 ↔ ∀ q' ∈ Q, ¬ q ∣ q' + 1) ∧ (q ∣ 2^m + 1 → q % 16 = 1)) →
    (∀ l ∈ ({3, 7, 11, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 263, 271, 277, 307, 317, 331, 353, 359, 373, 383, 389, 397} : Finset ℕ), ¬ l ∣ m / 8) →
    ¬ (m / 8).Prime → False

variable {m : ℕ} {Q : Finset ℕ}

/-- A prime dividing the right side, outside `{2, 3, 19, 257}`, lies in `Q`. -/
lemma inQ (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (r : ℕ) (hr : r.Prime) (hrb : r ∉ ({2, 3, 19, 257} : Finset ℕ))
    (h : r ∣ 2 ^ (m + 1) * 1186569 * ∏ q ∈ Q, q) : r ∈ Q := by
  have hK : (1186569 : ℕ) = 3 ^ 5 * 19 * 257 := by norm_num
  have hrq : Prime r := hr.prime
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hrb
  obtain ⟨h2, h3, h19, h257⟩ := hrb
  rcases hrq.dvd_or_dvd h with h | h
  · rcases hrq.dvd_or_dvd h with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp (hr.dvd_of_dvd_pow h)) h2
    · rw [hK] at h
      rcases hrq.dvd_or_dvd h with h | h
      · rcases hrq.dvd_or_dvd h with h | h
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_three).mp (hr.dvd_of_dvd_pow h)) h3
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h) h19
      · exact absurd ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp h) h257
  · obtain ⟨q, hq, hrq'⟩ := (hrq.dvd_finsetProd_iff _).mp h
    rwa [(Nat.prime_dvd_prime_iff_eq hr (hQ q hq).1).mp hrq']

/-- If `l ∣ m / 8` and the prime `p ∉ {2, 3, 19, 257}` divides `2^(8l) + 1`, then `p ∈ Q`. -/
lemma root (h8 : m % 16 = 8)
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (E : (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) = 2^(m+1) * 1186569 * ∏ q ∈ Q, q)
    (l p : ℕ) (hl : l % 2 = 1) (hp : p.Prime) (hpow : (2 ^ (8 * l) + 1) % p = 0)
    (hpb : p ∉ ({2, 3, 19, 257} : Finset ℕ)) (hd : l ∣ m / 8) : p ∈ Q := by
  obtain ⟨t, ht⟩ : ∃ t, m = 8 * t := ⟨m / 8, by omega⟩
  have htodd : t % 2 = 1 := by omega
  have hmt : m / 8 = t := by omega
  rw [hmt] at hd
  obtain ⟨s, hs⟩ := hd
  have hsodd : s % 2 = 1 := by
    rcases Nat.even_or_odd s with ⟨r, hr⟩ | ⟨r, hr⟩
    · exfalso
      have e : t = 2 * (l * r) := by rw [hs, hr]; ring
      omega
    · omega
  have hpm : p ∣ 2 ^ m + 1 := by
    have h1 : p ∣ 2 ^ (8 * l) + 1 := Nat.dvd_of_mod_eq_zero hpow
    obtain ⟨r, hr⟩ : ∃ r, s = 2 * r + 1 := ⟨s / 2, by omega⟩
    have e : m = (8 * l) * (2 * r + 1) := by rw [ht, hs, hr]; ring
    have h2 : 2 ^ (8 * l) + 1 ∣ (2 ^ (8 * l)) ^ (2 * r + 1) + 1 := by
      simpa only [one_pow] using Odd.nat_add_dvd_pow_add_pow (2 ^ (8 * l)) 1 (⟨r, rfl⟩ : Odd (2 * r + 1))
    rw [e, pow_mul]
    exact h1.trans h2
  have hpL : p ∣ (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpm _) _
  exact inQ hQ p hp hpb (E ▸ hpL)

/-- A prime `c ∉ {2, 3, 19, 257}` dividing `x + 1` for some `x ∈ Q` lies in `Q`. -/
lemma step
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (E : (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) = 2^(m+1) * 1186569 * ∏ q ∈ Q, q)
    {x : ℕ} (hx : x ∈ Q) (c : ℕ) (hc : c.Prime) (hcb : c ∉ ({2, 3, 19, 257} : Finset ℕ))
    (hd : c ∣ x + 1) : c ∈ Q := by
  have hcL : c ∣ (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) :=
    dvd_mul_of_dvd_right (hd.trans (Finset.dvd_prod_of_mem (fun q => q + 1) hx)) _
  exact inQ hQ c hc hcb (E ▸ hcL)

/-- No excluded prime divides `x + 1` for `x ∈ Q`. -/
lemma final
    (hQ : ∀ q ∈ Q, q.Prime ∧ q ≠ 2 ∧ q ≠ 3 ∧ q ∉ ({5,7,11,17,19,43,67,83,257,331,661} : Finset ℕ))
    (E : (2^m + 1) * 2097152 * ∏ q ∈ Q, (q+1) = 2^(m+1) * 1186569 * ∏ q ∈ Q, q)
    {x : ℕ} (hx : x ∈ Q) (c : ℕ) (hc : c.Prime) (hcE : c ∈ ({5,7,11,17,43,67,83,331,661} : Finset ℕ))
    (hd : c ∣ x + 1) : False := by
  have hcb : c ∉ ({2, 3, 19, 257} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcE
    rcases hcE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  apply (hQ c (step hQ E hx c hc hcb hd)).2.2.2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hcE
  rcases hcE with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 m Q hm h8 hQ E hs
  have hL : ∀ l ∈ ({3, 7, 11, 19, 29, 31, 37, 43, 47, 67, 89, 97, 101, 103, 107, 113, 131, 163, 173, 179, 191, 193, 211, 223, 227, 229, 233, 239, 263, 271, 277, 307, 317, 331, 353, 359, 373, 383, 389, 397} : Finset ℕ), ¬ l ∣ m / 8 := by
    intro l hl hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact final hQ E (root h8 hQ E 3 97 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 7 5153 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 859 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (step hQ E (root h8 hQ E 11 229153 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 114577 (by norm_num) (by decide) (by norm_num)) 59 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (step hQ E (root h8 hQ E 19 27361 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 13681 (by norm_num) (by decide) (by norm_num)) 6841 (by norm_num) (by decide) (by norm_num)) 11 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 29 929 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 31 8929 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 37 80513 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 43 4129 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 47 3308801 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 67 4289 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 89 59170049 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 97 782209 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 101 203617 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 1669 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 103 19777 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 11 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 107 1489441 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 744721 (by norm_num) (by decide) (by norm_num)) 11 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 113 3617 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 67 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 131 1211489 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 163 41729 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 173 166081 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 179 6925153 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 17 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 191 6113 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 1019 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 193 37057 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 211 94529 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 223 784961 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 43609 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 227 50849 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 229 43969 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 233 7457 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 11 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 239 7649 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 263 58913 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 1091 (by norm_num) (by decide) (by norm_num)) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 271 24403009 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 277 17729 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (root h8 hQ E 307 95096321 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 89 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (step hQ E (root h8 hQ E 317 40577 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 6763 (by norm_num) (by decide) (by norm_num)) 89 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 331 275393 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 353 33889 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 359 11489 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (step hQ E (root h8 hQ E 373 23873 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 173 (by norm_num) (by decide) (by norm_num)) 29 (by norm_num) (by decide) (by norm_num)) 5 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 383 122561 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 11 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (step hQ E (step hQ E (step hQ E (root h8 hQ E 389 149377 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 3931 (by norm_num) (by decide) (by norm_num)) 983 (by norm_num) (by decide) (by norm_num)) 41 (by norm_num) (by decide) (by norm_num)) 7 (by norm_num) (by decide) (by norm_num)
    · exact final hQ E (root h8 hQ E 397 38113 (by norm_num) (by norm_num) (by decide +kernel) (by decide) hd) 17 (by norm_num) (by decide) (by norm_num)
  by_cases hpr : (m / 8).Prime
  · exact h1 m Q hm h8 hQ E hs hL hpr
  · exact h2 m Q hm h8 hQ E hs hL hpr

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R1_H2_R1_H2_R1_H2_R1
