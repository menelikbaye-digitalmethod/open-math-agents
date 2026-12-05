import OMAReductions.R_oeis_a219966_R1

-- Credit: @csjune
namespace OMA.R_oeis_a219966_R1_H2_R2

private theorem prime_of_sieve {k C : ℕ} (hk : 2 ≤ k) (hC : k ≤ C)
    (sift : ∀ l : ℕ, l.Prime → l ≤ C.sqrt → l ∣ k → k = l) : k.Prime := by
  by_contra hn
  have hp := Nat.minFac_prime (by omega : k ≠ 1)
  have hbound := Nat.le_sqrt'.mpr ((Nat.minFac_sq_le_self (by omega : 0 < k) hn).trans hC)
  exact ((Nat.not_prime_iff_minFac_lt hk).mp hn).ne
    (sift k.minFac hp hbound (Nat.minFac_dvd k)).symm

private theorem shift_iff {p t n l : ℕ} (eq : p + t = n) : n ≡ t [MOD l] ↔ l ∣ p := by
  subst n
  simpa only [Nat.zero_add, Nat.modEq_zero_iff_dvd] using
    (Nat.ModEq.add_iff_right (n := l) (a := p) (b := 0) (Nat.ModEq.refl t))

/-- Any finite collection of primes can be avoided by all three forms
simultaneously, with an arbitrarily large prime as the middle variable. -/
def H1 : Prop :=
  ∀ (n B : ℕ) (s : Finset ℕ), (∀ l ∈ s, Nat.Prime l) →
    ∃ q > B, q.Prime ∧ ∀ l ∈ s, (¬l ∣ q) ∧ (¬l ∣ q + 6) ∧ ¬n ≡ (1 + n % 2) * q [MOD l]

/-- The least prime surviving the square-root sieve is in the required interval.
A form equal to its small prime divisor is retained. -/
def H2 : Prop :=
  ∀ n : ℕ, 1011 < n →
    let c := 1 + n % 2
    let S := {q : ℕ | q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ (n + 6).sqrt →
      (l ∣ q + 6 → q + 6 = l) ∧ (n ≡ c * q [MOD l] → n = c * q + l)}
    2 * sInf S ≤ n ∧ c * sInf S + 2 ≤ n

/-- The two bounds together are necessary and sufficient, including cases
where one of the prime values lies below the sieve threshold. -/
theorem bounds_iff (n c : ℕ) (S : Set ℕ) (hne : S.Nonempty)
    (hS : ∀ q : ℕ, q ∈ S ↔ q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ (n + 6).sqrt →
      (l ∣ q + 6 → q + 6 = l) ∧ (n ≡ c * q [MOD l] → n = c * q + l)) :
    (2 * sInf S ≤ n ∧ c * sInf S + 2 ≤ n) ↔
      ∃ p q : ℕ, p + c * q = n ∧ 2 * q ≤ n ∧ p.Prime ∧ q.Prime ∧ (q + 6).Prime := by
  constructor
  · rintro ⟨hhalf, ht⟩
    let q := sInf S
    let p := n - c * q
    have hq := (hS q).mp (Nat.sInf_mem hne)
    have hbound : c * q + 2 ≤ n := ht
    have heq : p + c * q = n := by dsimp [p]; omega
    refine ⟨p, q, heq, hhalf, ?_, hq.1, ?_⟩
    · apply prime_of_sieve (C := n + 6) (by omega) (by omega)
      intro l hl hlim hd
      have := (hq.2 l hl hlim).2 ((shift_iff heq).mpr hd)
      omega
    · apply prime_of_sieve (C := n + 6) (by omega) (by change 2 * q ≤ n at hhalf; omega)
      exact fun l hl hlim => (hq.2 l hl hlim).1
  · rintro ⟨p, q, heq, hhalf, hp, hq, hq6⟩
    have survives : q ∈ S := by
      apply (hS q).mpr
      refine ⟨hq, fun l hl _ => ⟨fun hd => ((Nat.prime_dvd_prime_iff_eq hl hq6).mp hd).symm, ?_⟩⟩
      intro hmod
      have hpl := (Nat.prime_dvd_prime_iff_eq hl hp).mp ((shift_iff heq).mp hmod)
      omega
    have hle := Nat.sInf_le survives
    exact ⟨(Nat.mul_le_mul_left 2 hle).trans hhalf, by
      have hmul := Nat.mul_le_mul_left c hle
      have := hp.two_le
      omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a219966_R1.H2 := by
  intro localPrimes bounds n _ hn
  let c := 1 + n % 2
  let S := {q : ℕ | q.Prime ∧ ∀ l : ℕ, l.Prime → l ≤ (n + 6).sqrt →
    (l ∣ q + 6 → q + 6 = l) ∧ (n ≡ c * q [MOD l] → n = c * q + l)}
  let s := (Finset.range ((n + 6).sqrt + 1)).filter Nat.Prime
  obtain ⟨q, _, hq, hs⟩ := localPrimes n 0 s (fun _ hl => (Finset.mem_filter.mp hl).2)
  have hne : S.Nonempty := by
    refine ⟨q, hq, ?_⟩
    intro l hl hlim
    have hl' : l ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hlim), hl⟩
    exact ⟨fun hd => ((hs l hl').2.1 hd).elim, fun hmod => ((hs l hl').2.2 hmod).elim⟩
  obtain ⟨p, q, eq, half, hp, hq, hq6⟩ :=
    (bounds_iff n c S hne (fun _ => Iff.rfl)).mp (bounds n hn)
  exact ⟨p, q, by simpa only [c, Nat.add_mul, Nat.one_mul, Nat.add_assoc] using eq, half, hp, hq, hq6⟩

end OMA.R_oeis_a219966_R1_H2_R2
