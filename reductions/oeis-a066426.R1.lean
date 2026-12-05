import OMAStatements.S_oeis_a066426

-- Reduction oeis-a066426.R1 of A066426: Conjectured values for a(n) = least natural number k such that phi(n+k) = phi(n) + phi(k), if k exists; otherwise 0.
-- Credit: @Value-DD
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Proved here:
-- * For every m, 2 ^ w(m) divides phi(m), where w(m) is the number of distinct odd prime
--   factors of m (each odd prime p dividing m contributes the even factor p - 1).
-- * Hence if phi(n+k) = phi(n) + phi(k) and both k and n+k have at least j distinct odd prime
--   factors, then 2 ^ j divides phi(n). Since phi(3) = 2, phi(15) = 8, phi(21) = 12, this rules
--   out every k for which k and n+k both have at least 4 (n = 15) or 3 (n = 21) distinct odd
--   prime factors.
-- * n = 15, also mod 3: 3 does not divide phi(15) = 8, so 3 fails to divide phi(k) or
--   phi(15+k); that number then has no prime factor ≡ 1 mod 3 and is not divisible by 9.
-- * n = 3 in full structure: if 4 does not divide phi(m) then m is 1, 2, 4, p^a or 2 p^a with
--   p prime, p ≡ 3 mod 4. So a solution k needs 4 not dividing phi(k) or phi(3+k), hence k or
--   3+k has that shape; k = 1, 2 fail by parity and k = 4 is covered by 3 + 4 = 7.
-- Left open: k such that k or n+k has few distinct odd prime factors. By Landau's theorem on
-- numbers with a bounded number of prime factors these k have density zero (not proved here).

namespace OMA.R_oeis_a066426_R1

/-- `n = 3`: no `k ≥ 3` such that `k` or `3 + k` is `p ^ a` or `2 * p ^ a` for a prime
`p ≡ 3 mod 4` satisfies `phi(3 + k) = phi(3) + phi(k)`. -/
def H1 : Prop :=
  ∀ k p a : ℕ, 3 ≤ k → p.Prime → p % 4 = 3 →
    (k = p ^ a ∨ k = 2 * p ^ a ∨ 3 + k = p ^ a ∨ 3 + k = 2 * p ^ a) →
      Nat.totient (3 + k) ≠ Nat.totient 3 + Nat.totient k

/-- `n = 15`: no `k ≥ 1` such that `k` or `15 + k` has at most three distinct odd prime factors,
and `k` or `15 + k` has no prime factor `≡ 1 mod 3` and is not divisible by `9`, satisfies
`phi(15 + k) = phi(15) + phi(k)`. -/
def H2 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ((k.primeFactors.erase 2).card ≤ 3 ∨ ((15 + k).primeFactors.erase 2).card ≤ 3) →
    (((∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 1) ∧ ¬ 9 ∣ k) ∨
      ((∀ p : ℕ, p.Prime → p ∣ 15 + k → p % 3 ≠ 1) ∧ ¬ 9 ∣ 15 + k)) →
      Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k

/-- `n = 21`: no `k ≥ 1` such that `k` or `21 + k` has at most two distinct odd prime factors
satisfies `phi(21 + k) = phi(21) + phi(k)`. -/
def H3 : Prop :=
  ∀ k : ℕ, 1 ≤ k →
    ((k.primeFactors.erase 2).card ≤ 2 ∨ ((21 + k).primeFactors.erase 2).card ≤ 2) →
      Nat.totient (21 + k) ≠ Nat.totient 21 + Nat.totient k

/-- `2 ^ (number of distinct odd prime factors of m)` divides `phi(m)`. -/
lemma two_pow_dvd_totient (m : ℕ) : 2 ^ (m.primeFactors.erase 2).card ∣ Nat.totient m := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  apply Dvd.dvd.mul_left
  have h1 : 2 ^ (m.primeFactors.erase 2).card = ∏ _p ∈ m.primeFactors.erase 2, (2 : ℕ) := by
    rw [Finset.prod_const]
  rw [h1]
  refine (Finset.prod_dvd_prod_of_dvd (fun _ => (2 : ℕ)) (fun p => p - 1) ?_).trans
    (Finset.prod_dvd_prod_of_subset _ _ (fun p => p - 1) (Finset.erase_subset _ _))
  intro p hp
  have hp' := Finset.mem_erase.mp hp
  have hpr := Nat.prime_of_mem_primeFactors hp'.2
  rcases hpr.eq_two_or_odd with h | h
  · exact absurd h hp'.1
  · show 2 ∣ p - 1
    omega

/-- If `phi(n+k) = phi(n) + phi(k)` and `2 ^ j` does not divide `phi(n)`, then `k` or `n + k`
has fewer than `j` distinct odd prime factors. -/
lemma key (n k j : ℕ) (hn : ¬ 2 ^ j ∣ Nat.totient n)
    (h : Nat.totient (n + k) = Nat.totient n + Nat.totient k) :
    (k.primeFactors.erase 2).card < j ∨ ((n + k).primeFactors.erase 2).card < j := by
  by_contra hc
  simp only [not_or, not_lt] at hc
  have h1 : 2 ^ j ∣ Nat.totient k := (pow_dvd_pow 2 hc.1).trans (two_pow_dvd_totient k)
  have h2 : 2 ^ j ∣ Nat.totient (n + k) :=
    (pow_dvd_pow 2 hc.2).trans (two_pow_dvd_totient (n + k))
  rw [h] at h2
  have h3 := Nat.dvd_sub h2 h1
  rw [Nat.add_sub_cancel] at h3
  exact hn h3

/-- If `M` does not divide `phi(n)` and `phi(n+k) = phi(n) + phi(k)`, then `M` fails to divide
`phi(k)` or `phi(n+k)`. -/
lemma key2 (n k M : ℕ) (hn : ¬ M ∣ Nat.totient n)
    (h : Nat.totient (n + k) = Nat.totient n + Nat.totient k) :
    ¬ M ∣ Nat.totient k ∨ ¬ M ∣ Nat.totient (n + k) := by
  by_contra hc
  simp only [not_or, not_not] at hc
  have h2 := hc.2
  rw [h] at h2
  have h3 := Nat.dvd_sub h2 hc.1
  rw [Nat.add_sub_cancel] at h3
  exact hn h3

/-- Classical structure: if `4` does not divide `phi(m)`, then `m` is `1`, `2`, `4`, `p ^ a`
or `2 * p ^ a` for a prime `p ≡ 3 mod 4`. -/
lemma small_of_not_four_dvd (m : ℕ) (hm : m ≠ 0) (h4 : ¬ 4 ∣ Nat.totient m) :
    m = 1 ∨ m = 2 ∨ m = 4 ∨
      ∃ p a : ℕ, p.Prime ∧ p % 4 = 3 ∧ (m = p ^ a ∨ m = 2 * p ^ a) := by
  have hodd : ∀ p, p.Prime → p ∣ m → p ≠ 2 → p % 4 = 3 := by
    intro p hp hpm hp2
    have hd : p - 1 ∣ Nat.totient m := by
      have := Nat.totient_dvd_of_dvd hpm
      rwa [Nat.totient_prime hp] at this
    rcases hp.eq_two_or_odd with h | h
    · exact absurd h hp2
    · by_contra hne
      have h41 : 4 ∣ p - 1 := by omega
      exact h4 (h41.trans hd)
  have hcard : (m.primeFactors.erase 2).card ≤ 1 := by
    by_contra hc
    have : 2 ^ 2 ∣ Nat.totient m := (pow_dvd_pow 2 (by omega)).trans (two_pow_dvd_totient m)
    exact h4 (by simpa using this)
  have huniq : ∀ p q, p.Prime → q.Prime → p ∣ m → q ∣ m → p ≠ 2 → q ≠ 2 → p = q := by
    intro p q hp hq hpm hqm hp2 hq2
    exact Finset.card_le_one.mp hcard p
      (Finset.mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr ⟨hp, hpm, hm⟩⟩) q
      (Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqm, hm⟩⟩)
  have h8 : ¬ 2 ^ 3 ∣ m := by
    intro h
    have := Nat.totient_dvd_of_dvd h
    rw [Nat.totient_prime_pow Nat.prime_two (by norm_num)] at this
    exact h4 (by simpa using this)
  obtain ⟨e, o, ho, rfl⟩ := Nat.exists_eq_two_pow_mul_odd hm
  have ho' : o % 2 = 1 := Nat.odd_iff.mp ho
  have he : e ≤ 2 := by
    by_contra he
    exact h8 ((pow_dvd_pow 2 (by omega : 3 ≤ e)).trans (Dvd.intro _ rfl))
  have ho0 : o ≠ 0 := by
    rintro rfl
    omega
  by_cases ho1 : o = 1
  · subst ho1
    interval_cases e <;> simp
  · obtain ⟨p, hp, hpo⟩ := Nat.exists_prime_and_dvd ho1
    have hp2 : p ≠ 2 := by
      rintro rfl
      omega
    have hpm : p ∣ 2 ^ e * o := Dvd.dvd.mul_left hpo _
    have hp3 := hodd p hp hpm hp2
    have hpow : o = p ^ o.primeFactorsList.length := by
      refine Nat.eq_prime_pow_of_unique_prime_dvd ho0 (fun {d} hd hdo => ?_)
      have hd2 : d ≠ 2 := by
        rintro rfl
        omega
      exact huniq d p hd hp (Dvd.dvd.mul_left hdo _) hpm hd2 hp2
    have he2 : e ≠ 2 := by
      rintro rfl
      have hdvd : 2 ^ 2 * p ∣ 2 ^ 2 * o := Nat.mul_dvd_mul (dvd_refl _) hpo
      have hcop : Nat.Coprime (2 ^ 2) p :=
        Nat.Coprime.pow_left 2 ((Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2))
      have e1 : Nat.totient (2 ^ 2 * p) = 2 * (p - 1) := by
        rw [Nat.totient_mul hcop, Nat.totient_prime_pow Nat.prime_two (by norm_num),
          Nat.totient_prime hp]
        norm_num
      have hd := Nat.totient_dvd_of_dvd hdvd
      rw [e1] at hd
      have h42 : 4 ∣ 2 * (p - 1) := by omega
      exact h4 (h42.trans hd)
    right; right; right
    refine ⟨p, o.primeFactorsList.length, hp, hp3, ?_⟩
    rcases (by omega : e = 0 ∨ e = 1) with rfl | rfl
    · left
      rw [pow_zero, one_mul, ← hpow]
    · right
      rw [pow_one, ← hpow]

/-- If `3` does not divide `phi(m)`, then no prime `p ≡ 1 mod 3` divides `m` and `9` does not
divide `m`. -/
lemma three_cond (m : ℕ) (h : ¬ 3 ∣ Nat.totient m) :
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 ≠ 1) ∧ ¬ 9 ∣ m := by
  constructor
  · intro p hp hpm h1
    have hd : p - 1 ∣ Nat.totient m := by
      have := Nat.totient_dvd_of_dvd hpm
      rwa [Nat.totient_prime hp] at this
    have h3 : 3 ∣ p - 1 := by
      have := hp.two_le
      omega
    exact h (h3.trans hd)
  · intro h9
    have hd := Nat.totient_dvd_of_dvd h9
    have e9 : Nat.totient 9 = 6 := by
      have h93 : (9 : ℕ) = 3 ^ 2 := by norm_num
      rw [h93, Nat.totient_prime_pow Nat.prime_three (by norm_num)]
      norm_num
    rw [e9] at hd
    exact h ((by norm_num : 3 ∣ 6).trans hd)

lemma phi3 : Nat.totient 3 = 2 := by
  rw [Nat.totient_prime Nat.prime_three]

lemma phi15 : Nat.totient 15 = 8 := by
  have h : (15 : ℕ) = 3 * 5 := by norm_num
  rw [h, Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_three,
    Nat.totient_prime Nat.prime_five]

lemma phi21 : Nat.totient 21 = 12 := by
  have h : (21 : ℕ) = 3 * 7 := by norm_num
  rw [h, Nat.totient_mul (by norm_num), Nat.totient_prime Nat.prime_three,
    Nat.totient_prime (by norm_num : Nat.Prime 7)]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a066426.main := by
  intro h1 h2 h3 n hn
  rintro ⟨k, hk, hhom⟩
  unfold OMA.S_oeis_a066426.Homomorphic at hhom
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl
  · rw [phi3] at hhom
    -- k = 1, 2: phi(k) = 1 is odd while phi(3 + k) is even.
    by_cases hk2 : k ≤ 2
    · have hev := Nat.totient_even (by omega : 2 < 3 + k)
      have hk1 : Nat.totient k = 1 := by
        interval_cases k
        · exact Nat.totient_one
        · exact Nat.totient_two
      rw [hhom, hk1] at hev
      exact absurd hev (by decide)
    have hc := key2 3 k 4 (by rw [phi3]; norm_num) (by rw [phi3]; exact hhom)
    have hne : ∀ m, 3 ≤ m → m ≠ 0 := fun m hm => by omega
    -- Apply H1 to a witness `p ^ a` or `2 * p ^ a`.
    have fin : ∀ p a : ℕ, p.Prime → p % 4 = 3 →
        (k = p ^ a ∨ k = 2 * p ^ a ∨ 3 + k = p ^ a ∨ 3 + k = 2 * p ^ a) → False := by
      intro p a hp hp3 hor
      exact h1 k p a (by omega) hp hp3 hor (by rw [phi3]; exact hhom)
    rcases hc with hc | hc
    · rcases small_of_not_four_dvd k (hne k (by omega)) hc with h | h | h | ⟨p, a, hp, hp3, h⟩
      · omega
      · omega
      · subst h
        exact fin 7 1 (by norm_num) (by norm_num) (Or.inr (Or.inr (Or.inl (by norm_num))))
      · rcases h with h | h
        · exact fin p a hp hp3 (Or.inl h)
        · exact fin p a hp hp3 (Or.inr (Or.inl h))
    · rcases small_of_not_four_dvd (3 + k) (hne (3 + k) (by omega)) hc with
        h | h | h | ⟨p, a, hp, hp3, h⟩
      · omega
      · omega
      · omega
      · rcases h with h | h
        · exact fin p a hp hp3 (Or.inr (Or.inr (Or.inl h)))
        · exact fin p a hp hp3 (Or.inr (Or.inr (Or.inr h)))
  · have hc := key 15 k 4 (by rw [phi15]; norm_num) hhom
    have hc3 := key2 15 k 3 (by rw [phi15]; norm_num) hhom
    exact h2 k hk (by omega)
      (hc3.elim (fun h => Or.inl (three_cond _ h)) (fun h => Or.inr (three_cond _ h))) hhom
  · have hc := key 21 k 3 (by rw [phi21]; norm_num) hhom
    exact h3 k hk (by omega) hhom

end OMA.R_oeis_a066426_R1
