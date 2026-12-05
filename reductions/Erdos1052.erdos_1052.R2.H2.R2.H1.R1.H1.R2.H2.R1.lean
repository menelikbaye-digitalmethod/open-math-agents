import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2

/-!
# 2-adic rigidity, quadratic reciprocity, and Mersenne-child obstructions for seed prime pairs

We reduce `Erdos1052.erdos_1052.R2.H2.R2.H1.R1.H1.R2.H2` (pure S-escaping shift children of two
distinct seed primes `p, r ∈ S` dividing `2^a + 1`) across the three Graham 2-adic regimes
(`Odd a`, `a % 4 = 2`, and `4 ∣ a`), proving unconditional arithmetic and structural obstructions:

1. **Exact 2-adic order rigidity** (`two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one`,
   `even_seed_prime_shift_props`): for any odd prime `p ∣ 2^a + 1` with `a > 0`,
   `2 ^ (a.factorization 2 + 1) ∣ p - 1`. Whenever `2 ∣ a`, this forces `p % 4 = 1`, exact halving
   `1 + p = 2 * ordCompl[2] (1 + p)`, and `2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1`.
2. **Odd-exponent quadratic reciprocity and mod-24 restriction** (`odd_seed_prime_mod_eight`,
   `odd_seed_prime_mod_twentyfour`): when `Odd a`, `(-2)` is a quadratic residue modulo `p`, so
   `p % 8 = 1 ∨ p % 8 = 3` and `1 + p ∈ {2 * ordCompl[2] (1 + p), 4 * ordCompl[2] (1 + p)}`.
   Combined with `3 ∣ 2^a + 1` and seed-coprimality of the shift child, `p % 24 = 1 ∨ p % 24 = 19`.
3. **Singly-even mod-5 exclusion** (`singly_even_mod_five_exclusion`): when `a % 4 = 2`,
   `5 ∣ 2^a + 1` forces `p % 5 ≠ 4` alongside `p % 4 = 1` and `1 + p = 2 * ordCompl[2] (1 + p)`.
4. **Doubly-even Mersenne-child obstructions** (`even_card_primeFactors_of_all_mersenne_of_four_dvd`,
   `prime_child_cascade_of_four_dvd`, `three_not_dvd_all_mersenne_of_eight_dvd`): when `4 ∣ a`,
   `ordCompl[2] (1 + p) % 4 = 1`. Thus no prime shift-child can be Mersenne (a prime shift-child
   must cascade with `1 + d_p = 2 * ordCompl[2] (1 + d_p) > 2` and
   `2 ^ (a.factorization 2 - 1) ∣ ordCompl[2] (1 + d_p) - 1`), any composite shift-child whose prime
   factors are all Mersenne must have an even number of prime factors, and when `8 ∣ a` no all-Mersenne
   shift-child can be divisible by `3`.
5. **Depth-2 residual divisibility, unique support parents, and fixed-core hit budget**
   (`residual_depth_two_divisibility`, `unique_support_parent`, `core_hit_card_le`): cancelling
   `p * r * ordCompl[2] (1 + p) * ordCompl[2] (1 + r)` from `seed_divisibility` leaves an exact
   divisibility for the grandchildren of `p, r` into `c * ∏ q ∈ T \ D, q`; every support prime has
   at most one support parent; and the number of core-hitting primes in `S` is at most
   `∑ l ∈ c.primeFactors, c.factorization l`.

Credit: @cole-dexter
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1

/-- Odd-exponent regime (Odd a): quadratic reciprocity and 3 | 2^a + 1 force p, r ≡ 1 or 19 (mod 24),
2-adic valuation of 1 + p and 1 + r is at most 2, and depth-2 residual divisibility holds. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → Odd a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      (p % 24 = 1 ∨ p % 24 = 19) → (r % 24 = 1 ∨ r % 24 = 19) →
      (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) →
      (1 + r = 2 * ordCompl[2] (1 + r) ∨ 1 + r = 4 * ordCompl[2] (1 + r)) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      min p r ≤ B

/-- Singly-even exponent regime (a % 4 = 2): 4 | p - 1, 4 | r - 1, 5 | 2^a + 1 excludes p, r ≡ 4 (mod 5),
exact halving holds for both 1 + p and 1 + r, and depth-2 residual divisibility holds. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → a % 4 = 2 → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      p % 4 = 1 → r % 4 = 1 → p % 5 ≠ 4 → r % 5 ≠ 4 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      min p r ≤ B

/-- Doubly-even exponent regime (4 | a): higher 2-adic order rigidity holds for both seed primes and
their shift children, Fermat-factor coprimality holds, all-Mersenne shift children must have an even
number of prime factors, and depth-2 residual divisibility holds. -/
def H3 : Prop :=
  ∀ c : ℕ, Odd c → (∀ q ∈ c.primeFactors, 2 ≤ c.factorization q) →
    ∃ B : ℕ, ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2^a*c
      let u := ∏ q ∈ b.primeFactors, (1+q^b.factorization q)
      5 ≤ a → 4 ∣ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
      (∀ q ∈ S, q.Prime ∧ ¬q ∣ b) →
      u*(∏ q ∈ S, (1+q)) = (2*b)*(∏ q ∈ S, q) →
      ∀ p r : ℕ, p.Prime → r.Prime → p*r ∣ 2^a+1 → p ∈ S → r ∈ S → p ≠ r →
      3 < p → 3 < r →
      1 < ordCompl[2] (1 + p) → 1 < ordCompl[2] (1 + r) →
      Nat.Coprime (1 + p) c → Nat.Coprime (1 + r) c →
      Nat.Coprime (ordCompl[2] (1 + p)) (ordCompl[2] (1 + r)) →
      Nat.Coprime (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) (2^a + 1) →
      Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)) →
      ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q →
      2 ^ (a.factorization 2 + 1) ∣ p - 1 → 2 ^ (a.factorization 2 + 1) ∣ r - 1 →
      1 + p = 2 * ordCompl[2] (1 + p) → 1 + r = 2 * ordCompl[2] (1 + r) →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 →
      2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + r) - 1 →
      Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) →
      Nat.Coprime (1 + r) (2 ^ (2 ^ a.factorization 2) + 1) →
      (∏ q ∈ (ordCompl[2] (1 + p)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + p)).primeFactors.card) →
      (∏ q ∈ (ordCompl[2] (1 + r)).primeFactors, ordCompl[2] (1 + q) = 1 →
        Even (ordCompl[2] (1 + r)).primeFactors.card) →
      ((2^a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
        c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q →
      min p r ≤ B

/-- Every odd prime p dividing 2^a + 1 satisfies 2 ^ (a.factorization 2 + 1) | p - 1. -/
lemma two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (hdvd : p ∣ 2 ^ a + 1) :
    2 ^ (a.factorization 2 + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2d : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have hle := Nat.le_of_dvd (by decide) h2d
    have hp_ge := hp.two_le
    omega
  let x : (ZMod p)ˣ := Units.mk0 (2 : ZMod p) h2ne
  have hxa_neg : (x ^ a : ZMod p) = -1 := by
    change (2 : ZMod p) ^ a = -1
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    exact eq_neg_of_add_eq_zero_left h0
  have hxa_ne_one : x ^ a ≠ 1 := by
    intro h1
    have hv : (1 : ZMod p) = -1 := by
      have := congrArg Units.val h1
      rw [Units.val_one] at this
      exact this.symm.trans hxa_neg
    have h2zero : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination hv
      simpa [one_add_one_eq_two] using this
    exact h2ne h2zero
  have hx2a : x ^ (2 * a) = 1 := by
    apply Units.ext
    rw [pow_mul', Units.val_pow_eq_pow_val, Units.val_one]
    change ((x ^ a : ZMod p)) ^ 2 = 1
    rw [hxa_neg]
    norm_num
  have hord_dvd_2a : orderOf x ∣ 2 * a := orderOf_dvd_iff_pow_eq_one.mpr hx2a
  have hord_not_dvd_a : ¬ orderOf x ∣ a := fun h => hxa_ne_one (orderOf_dvd_iff_pow_eq_one.mp h)
  have hord_ne : orderOf x ≠ 0 := (Nat.pos_of_dvd_of_pos hord_dvd_2a (by omega)).ne'
  have hval_le : (orderOf x).factorization ≤ (2 * a).factorization :=
    (Nat.factorization_le_iff_dvd hord_ne (by omega)).mpr hord_dvd_2a
  have hval2_2a : (2 * a).factorization 2 = a.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by decide) ha.ne', Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  have hval2_ord : a.factorization 2 + 1 ≤ (orderOf x).factorization 2 := by
    by_contra! hlt
    apply hord_not_dvd_a
    rw [← Nat.factorization_le_iff_dvd hord_ne ha.ne']
    intro q
    by_cases hq2 : q = 2
    · subst q; omega
    · have hq := hval_le q
      rw [Nat.factorization_mul (by decide) ha.ne', Finsupp.add_apply,
        Nat.prime_two.factorization, Finsupp.single_eq_of_ne hq2, zero_add] at hq
      exact hq
  have hpow_dvd_ord : 2 ^ (a.factorization 2 + 1) ∣ orderOf x :=
    (Nat.pow_dvd_pow 2 hval2_ord).trans (Nat.ordProj_dvd (orderOf x) 2)
  have hord_dvd_card : orderOf x ∣ Fintype.card (ZMod p)ˣ := orderOf_dvd_card
  rw [ZMod.card_units p] at hord_dvd_card
  exact hpow_dvd_ord.trans hord_dvd_card

/-- When 2 | a and p > 2 is prime dividing 2^a + 1, we have p % 4 = 1, exact halving
1 + p = 2 * ordCompl[2] (1 + p), and 2 ^ (a.factorization 2) | ordCompl[2] (1 + p) - 1. -/
lemma even_seed_prime_shift_props {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (heven : 2 ∣ a) (hdvd : p ∣ 2 ^ a + 1) :
    p % 4 = 1 ∧
    1 + p = 2 * ordCompl[2] (1 + p) ∧
    2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 := by
  have ht : 1 ≤ a.factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization ha.ne').mp heven
  have hpow := two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one hp hp2 ha hdvd
  have h4 : 4 ∣ p - 1 := (Nat.pow_dvd_pow 2 (show 2 ≤ a.factorization 2 + 1 by omega)).trans hpow
  have hp_ge3 : 3 ≤ p := by have := hp.two_le; omega
  have hp4 : p % 4 = 1 := by obtain ⟨k, hk⟩ := h4; omega
  have h2dvd : 2 ∣ 1 + p := by omega
  have h4ndvd : ¬ 4 ∣ 1 + p := by omega
  have hval1 : (1 + p).factorization 2 = 1 := by
    have hge1 : 1 ≤ (1 + p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp h2dvd
    have hlt2 : (1 + p).factorization 2 < 2 := by
      by_contra! hge2
      exact h4ndvd ((Nat.pow_dvd_pow 2 hge2).trans (Nat.ordProj_dvd (1 + p) 2))
    omega
  have hhalf : 1 + p = 2 * ordCompl[2] (1 + p) := by
    calc 1 + p = 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) :=
          (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
      _ = 2 * ordCompl[2] (1 + p) := by congr 1; rw [hval1, pow_one]
  have hd_cong : 2 ^ (a.factorization 2) ∣ ordCompl[2] (1 + p) - 1 := by
    obtain ⟨k, hk⟩ := hpow
    refine ⟨k, ?_⟩
    have hp_eq : p = 2 ^ (a.factorization 2 + 1) * k + 1 := by omega
    have h1p : 1 + p = 2 * (2 ^ (a.factorization 2) * k + 1) := by
      rw [hp_eq, pow_succ]
      ring
    have hd_eq : ordCompl[2] (1 + p) = 2 ^ (a.factorization 2) * k + 1 := by omega
    omega
  exact ⟨hp4, hhalf, hd_cong⟩

/-- When a is odd and p > 2 is prime dividing 2^a + 1, (-2) is a quadratic residue mod p,
forcing p % 8 = 1 or p % 8 = 3, hence 1 + p = 2 * ordCompl[2] (1 + p) or 4 * ordCompl[2] (1 + p). -/
lemma odd_seed_prime_mod_eight {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : Odd a) (hdvd : p ∣ 2 ^ a + 1) :
    (p % 8 = 1 ∨ p % 8 = 3) ∧
    (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨k, rfl⟩ := ha
  have hsq : IsSquare (-2 : ZMod p) := by
    refine ⟨(2 : ZMod p) ^ (k + 1), ?_⟩
    have h0 : ((2 ^ (2 * k + 1) + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at h0
    have hmul : (2 : ZMod p) ^ (k + 1) * (2 : ZMod p) ^ (k + 1) = 2 * (2 : ZMod p) ^ (2 * k + 1) := by
      rw [← pow_add, ← pow_succ']
      congr 1
      omega
    rw [hmul]
    linear_combination -2 * h0
  have hmod8 : p % 8 = 1 ∨ p % 8 = 3 := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
  refine ⟨hmod8, ?_⟩
  rcases hmod8 with h1 | h3
  · left
    have hge1 : 1 ≤ (1 + p).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by omega)
    have hlt2 : (1 + p).factorization 2 < 2 := by
      by_contra! hge2
      have h4 : 4 ∣ 1 + p := (Nat.pow_dvd_pow 2 hge2).trans (Nat.ordProj_dvd (1 + p) 2)
      omega
    have hval : (1 + p).factorization 2 = 1 := by omega
    calc 1 + p = 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) :=
          (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
      _ = 2 * ordCompl[2] (1 + p) := by congr 1; rw [hval, pow_one]
  · right
    have hge2 : 2 ≤ (1 + p).factorization 2 := by
      have h4 : 2 ^ 2 ∣ 1 + p := by omega
      have hle := (Nat.factorization_le_iff_dvd (by decide : 2 ^ 2 ≠ 0) (by omega)).mpr h4 2
      rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hle
      exact hle
    have hlt3 : (1 + p).factorization 2 < 3 := by
      by_contra! hge3
      have h8 : 8 ∣ 1 + p := (Nat.pow_dvd_pow 2 hge3).trans (Nat.ordProj_dvd (1 + p) 2)
      omega
    have hval : (1 + p).factorization 2 = 2 := by omega
    calc 1 + p = 2 ^ (1 + p).factorization 2 * ordCompl[2] (1 + p) :=
          (Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2).symm
      _ = 4 * ordCompl[2] (1 + p) := by congr 1; rw [hval]; decide

/-- For Odd a and prime p > 3 dividing 2^a + 1 with ordCompl[2] (1 + p) coprime to 2^a + 1,
both quadratic reciprocity mod 8 and 3 | 2^a + 1 force p % 24 = 1 or p % 24 = 19. -/
lemma odd_seed_prime_mod_twentyfour {p a : ℕ}
    (hp : p.Prime) (hp3 : 3 < p) (ha : Odd a) (hdvd : p ∣ 2 ^ a + 1)
    (hcop : Nat.Coprime (ordCompl[2] (1 + p)) (2 ^ a + 1)) :
    (p % 24 = 1 ∨ p % 24 = 19) ∧
    (1 + p = 2 * ordCompl[2] (1 + p) ∨ 1 + p = 4 * ordCompl[2] (1 + p)) := by
  have h3seed : 3 ∣ 2 ^ a + 1 := by
    simpa using ha.nat_add_dvd_pow_add_pow 2 1
  have h3nd : ¬ 3 ∣ ordCompl[2] (1 + p) := fun h3d =>
    Nat.prime_three.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h3d h3seed)
  have h3n1p : ¬ 3 ∣ 1 + p := by
    intro h3
    have hself := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [← hself] at h3
    have hcop32 : Nat.Coprime 3 (2 ^ (1 + p).factorization 2) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by decide)).pow_right _
    exact h3nd (hcop32.dvd_of_dvd_mul_left h3)
  have h3np : ¬ 3 ∣ p := fun h3 => by
    have := (hp.dvd_iff_eq (by decide)).mp h3
    omega
  have hp_mod3_0 : p % 3 ≠ 0 := fun h => h3np (Nat.dvd_of_mod_eq_zero h)
  have hp_mod3_2 : (1 + p) % 3 ≠ 0 := fun h => h3n1p (Nat.dvd_of_mod_eq_zero h)
  have hp3_1 : p % 3 = 1 := by
    have hlt3 : p % 3 < 3 := Nat.mod_lt p (by decide)
    have hadd : (1 + p) % 3 = (1 + p % 3) % 3 := by rw [Nat.add_mod]
    rw [hadd] at hp_mod3_2
    have h3 : ∀ m < 3, m ≠ 0 → (1 + m) % 3 ≠ 0 → m = 1 := by decide
    exact h3 (p % 3) hlt3 hp_mod3_0 hp_mod3_2
  obtain ⟨hmod8, hshift⟩ := odd_seed_prime_mod_eight hp (by omega) ha hdvd
  refine ⟨?_, hshift⟩
  have h24_8 : (p % 24) % 8 = p % 8 := Nat.mod_mod_of_dvd p (by decide)
  have h24_3 : (p % 24) % 3 = p % 3 := Nat.mod_mod_of_dvd p (by decide)
  have hlt24 : p % 24 < 24 := Nat.mod_lt p (by decide)
  have hcrt1 : ∀ m < 24, m % 8 = 1 → m % 3 = 1 → m = 1 := by decide
  have hcrt19 : ∀ m < 24, m % 8 = 3 → m % 3 = 1 → m = 19 := by decide
  rcases hmod8 with h1 | h3
  · exact Or.inl (hcrt1 (p % 24) hlt24 (h24_8.trans h1) (h24_3.trans hp3_1))
  · exact Or.inr (hcrt19 (p % 24) hlt24 (h24_8.trans h3) (h24_3.trans hp3_1))

/-- When a % 4 = 2, 5 divides 2^a + 1, so coprimality of ordCompl[2] (1 + p) with 2^a + 1
excludes p % 5 = 4. -/
lemma singly_even_mod_five_exclusion {p a : ℕ}
    (ha4 : a % 4 = 2) (hcop : Nat.Coprime (ordCompl[2] (1 + p)) (2 ^ a + 1)) :
    p % 5 ≠ 4 := by
  have ha_eq : a = 2 * (2 * (a / 4) + 1) := by omega
  have h5seed : 5 ∣ 2 ^ a + 1 := by
    rw [ha_eq, pow_mul]
    have hodd : Odd (2 * (a / 4) + 1) := ⟨a / 4, rfl⟩
    have h := hodd.nat_add_dvd_pow_add_pow 4 1
    simpa [show (2 : ℕ) ^ 2 = 4 by decide] using h
  have h5nd : ¬ 5 ∣ ordCompl[2] (1 + p) := fun h5d =>
    Nat.prime_five.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd h5d h5seed)
  have h5n1p : ¬ 5 ∣ 1 + p := by
    intro h5
    have hself := Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2
    rw [← hself] at h5
    have hcop52 : Nat.Coprime 5 (2 ^ (1 + p).factorization 2) :=
      (Nat.prime_five.coprime_iff_not_dvd.mpr (by decide)).pow_right _
    exact h5nd (hcop52.dvd_of_dvd_mul_left h5)
  omega

/-- The base Fermat factor 2 ^ (2 ^ (a.factorization 2)) + 1 divides 2 ^ a + 1 for every a > 0. -/
lemma fermat_factor_dvd_two_pow_add_one {a : ℕ} (ha : 0 < a) :
    2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := by
  have hodd : Odd (ordCompl[2] a) := Nat.not_even_iff_odd.mp fun he =>
    Nat.not_dvd_ordCompl Nat.prime_two ha.ne' (even_iff_two_dvd.mp he)
  have h := hodd.nat_add_dvd_pow_add_pow (2 ^ (2 ^ a.factorization 2)) 1
  simpa only [one_pow, ← pow_mul, Nat.ordProj_mul_ordCompl_eq_self a 2] using h

/-- For a > 0, coprimality of ordCompl[2] (1 + p) with 2^a + 1 implies coprimality of 1 + p
with the base Fermat factor 2 ^ (2 ^ (a.factorization 2)) + 1. -/
lemma coprime_shift_fermat_factor {p a : ℕ} (ha : 0 < a)
    (hcop : Nat.Coprime (ordCompl[2] (1 + p)) (2 ^ a + 1)) :
    Nat.Coprime (1 + p) (2 ^ (2 ^ a.factorization 2) + 1) := by
  have hF_dvd : 2 ^ (2 ^ a.factorization 2) + 1 ∣ 2 ^ a + 1 := fermat_factor_dvd_two_pow_add_one ha
  have hcop_d : Nat.Coprime (ordCompl[2] (1 + p)) (2 ^ (2 ^ a.factorization 2) + 1) :=
    hcop.coprime_dvd_right hF_dvd
  have hF_odd : Odd (2 ^ (2 ^ a.factorization 2) + 1) :=
    (even_two.pow_of_ne_zero (Nat.two_pow_pos _).ne').add_odd odd_one
  have hcop_2 : Nat.Coprime (2 ^ (1 + p).factorization 2) (2 ^ (2 ^ a.factorization 2) + 1) :=
    (Nat.coprime_two_left.mpr hF_odd).pow_left _
  rw [← Nat.ordProj_mul_ordCompl_eq_self (1 + p) 2]
  exact hcop_2.mul_left hcop_d

/-- Every odd prime q with ordCompl[2] (1 + q) = 1 (a Mersenne prime) satisfies q % 4 = 3. -/
lemma mod_four_eq_three_of_mersenne_prime {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hm : ordCompl[2] (1 + q) = 1) : q % 4 = 3 := by
  have hpow : 1 + q = 2 ^ (1 + q).factorization 2 := by
    have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
    rw [hm, mul_one] at h
    exact h.symm
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hu2 : 2 ≤ (1 + q).factorization 2 := by
    by_contra! hlt
    have hle : 2 ^ (1 + q).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h4 : 4 ∣ 1 + q := by
    rw [hpow]
    exact Nat.pow_dvd_pow 2 hu2
  omega

/-- Mersenne-child parity obstruction for 4 | a: if a squarefree odd shift child d satisfies
4 | d - 1 and every prime factor of d is a Mersenne prime, then d has an even number of prime factors. -/
lemma even_card_primeFactors_of_all_mersenne_of_four_dvd {d : ℕ}
    (hodd : Odd d) (hsq : Squarefree d) (hd4 : 4 ∣ d - 1)
    (hmers : ∏ q ∈ d.primeFactors, ordCompl[2] (1 + q) = 1) :
    Even d.primeFactors.card := by
  have hd_pos : 0 < d := hodd.pos
  have hprod : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hsq
  have hq_mod4 : ∀ q ∈ d.primeFactors, (q : ZMod 4) = -1 := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hq
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqd)
    have hq_one : ordCompl[2] (1 + q) = 1 := by
      have hdvd_prod : ordCompl[2] (1 + q) ∣ ∏ x ∈ d.primeFactors, ordCompl[2] (1 + x) :=
        Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hq
      rw [hmers] at hdvd_prod
      exact Nat.dvd_one.mp hdvd_prod
    have hm4 : q % 4 = 3 := mod_four_eq_three_of_mersenne_prime hqp hq2 hq_one
    have hcast : (q : ZMod 4) = ((q % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod q 4).symm
    rw [hcast, hm4]
    decide
  have hd_mod4 : (d : ZMod 4) = 1 := by
    have hm1 : d % 4 = 1 := by obtain ⟨k, hk⟩ := hd4; omega
    have hcast : (d : ZMod 4) = ((d % 4 : ℕ) : ZMod 4) := (ZMod.natCast_mod d 4).symm
    rw [hcast, hm1]
    decide
  have hpow : ((-1 : ZMod 4) ^ d.primeFactors.card) = 1 := by
    calc (-1 : ZMod 4) ^ d.primeFactors.card
        = ∏ _q ∈ d.primeFactors, (-1 : ZMod 4) := (Finset.prod_const _).symm
      _ = ∏ q ∈ d.primeFactors, (q : ZMod 4) := Finset.prod_congr rfl fun q hq => (hq_mod4 q hq).symm
      _ = ((∏ q ∈ d.primeFactors, q : ℕ) : ZMod 4) := by push_cast; rfl
      _ = (d : ZMod 4) := by rw [hprod]
      _ = 1 := hd_mod4
  by_contra hnot
  rw [Nat.not_even_iff_odd] at hnot
  rw [hnot.neg_one_pow] at hpow
  exact (by decide : (-1 : ZMod 4) ≠ 1) hpow

/-- Doubly-even prime-child cascade: when 4 | a and d = ordCompl[2] (1 + p) is prime for a seed
prime p | 2^a + 1, d cannot be Mersenne; instead 1 + d = 2 * ordCompl[2] (1 + d),
1 < ordCompl[2] (1 + d), and 2 ^ (a.factorization 2 - 1) | ordCompl[2] (1 + d) - 1. -/
lemma prime_child_cascade_of_four_dvd {p a : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (ha : 0 < a) (ha4 : 4 ∣ a) (hdvd : p ∣ 2 ^ a + 1)
    (hdprime : (ordCompl[2] (1 + p)).Prime) :
    let d := ordCompl[2] (1 + p)
    1 + d = 2 * ordCompl[2] (1 + d) ∧
    1 < ordCompl[2] (1 + d) ∧
    2 ^ (a.factorization 2 - 1) ∣ ordCompl[2] (1 + d) - 1 := by
  intro d
  have ht2 : 2 ≤ a.factorization 2 := by
    have h4 : 2 ^ 2 ∣ a := by simpa using ha4
    have hle := (Nat.factorization_le_iff_dvd (by decide : 2 ^ 2 ≠ 0) ha.ne').mpr h4 2
    rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hle
    exact hle
  have h2a : 2 ∣ a := dvd_trans (by decide) ha4
  obtain ⟨_, _, hd_cong⟩ := even_seed_prime_shift_props hp hp2 ha h2a hdvd
  have hd4 : 4 ∣ d - 1 := (Nat.pow_dvd_pow 2 ht2).trans hd_cong
  have hd_ge5 : 5 ≤ d := by
    have h2 := hdprime.two_le
    obtain ⟨k, hk⟩ := hd4
    have hk1 : 1 ≤ k := by
      by_contra! hk0
      have : k = 0 := by omega
      have hd1 : d = 1 := by omega
      exact hdprime.ne_one hd1
    omega
  have hval1 : (1 + d).factorization 2 = 1 := by
    have hge1 : 1 ≤ (1 + d).factorization 2 :=
      (Nat.prime_two.dvd_iff_one_le_factorization (by omega)).mp (by obtain ⟨k, hk⟩ := hd4; omega)
    have hlt2 : (1 + d).factorization 2 < 2 := by
      by_contra! hge2
      have h4d : 4 ∣ 1 + d := (Nat.pow_dvd_pow 2 hge2).trans (Nat.ordProj_dvd (1 + d) 2)
      obtain ⟨k, hk⟩ := hd4
      omega
    omega
  have hhalf : 1 + d = 2 * ordCompl[2] (1 + d) := by
    calc 1 + d = 2 ^ (1 + d).factorization 2 * ordCompl[2] (1 + d) :=
          (Nat.ordProj_mul_ordCompl_eq_self (1 + d) 2).symm
      _ = 2 * ordCompl[2] (1 + d) := by congr 1; rw [hval1, pow_one]
  obtain ⟨k, hk⟩ := hd_cong
  have hpow_split : 2 ^ (a.factorization 2) = 2 * 2 ^ (a.factorization 2 - 1) := by
    conv_lhs => rw [show a.factorization 2 = a.factorization 2 - 1 + 1 by omega, pow_succ, mul_comm]
  have hd_eq : d = 2 * 2 ^ (a.factorization 2 - 1) * k + 1 := by
    rw [← hpow_split]; omega
  have hgd_eq : ordCompl[2] (1 + d) = 2 ^ (a.factorization 2 - 1) * k + 1 := by
    have h1d : 1 + d = 2 * (2 ^ (a.factorization 2 - 1) * k + 1) := by rw [hd_eq]; ring
    omega
  refine ⟨hhalf, by omega, ⟨k, by omega⟩⟩

/-- When 8 | a, a squarefree odd shift-child d satisfying 8 | d - 1 and 3 | d cannot have all
its prime factors be Mersenne primes. -/
lemma three_not_dvd_all_mersenne_of_eight_dvd {d : ℕ}
    (hodd : Odd d) (hsq : Squarefree d) (hd8 : 8 ∣ d - 1) (h3d : 3 ∣ d) :
    ∏ q ∈ d.primeFactors, ordCompl[2] (1 + q) ≠ 1 := by
  intro hmers
  have hd_pos : 0 < d := hodd.pos
  have h3mem : 3 ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3d, hd_pos.ne'⟩
  have hprod : ∏ q ∈ d.primeFactors, q = d := Nat.prod_primeFactors_of_squarefree hsq
  have hq_mod8 : ∀ q ∈ d.primeFactors.erase 3, (q : ZMod 8) = -1 := by
    intro q hq
    obtain ⟨hq3, hqd_mem⟩ := Finset.mem_erase.mp hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqd_mem
    have hqd : q ∣ d := Nat.dvd_of_mem_primeFactors hqd_mem
    have hq2 : q ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hqd)
    have hq_one : ordCompl[2] (1 + q) = 1 := by
      have hdvd_prod : ordCompl[2] (1 + q) ∣ ∏ x ∈ d.primeFactors, ordCompl[2] (1 + x) :=
        Finset.dvd_prod_of_mem (fun x => ordCompl[2] (1 + x)) hqd_mem
      rw [hmers] at hdvd_prod
      exact Nat.dvd_one.mp hdvd_prod
    have hpow : 1 + q = 2 ^ (1 + q).factorization 2 := by
      have h := Nat.ordProj_mul_ordCompl_eq_self (1 + q) 2
      rw [hq_one, mul_one] at h
      exact h.symm
    have hq5 : 5 ≤ q := by
      have hq_odd := hqp.odd_of_ne_two hq2
      obtain ⟨m, hm⟩ := hq_odd
      have := hqp.two_le
      omega
    have hu3 : 3 ≤ (1 + q).factorization 2 := by
      by_contra! hlt
      have hle : 2 ^ (1 + q).factorization 2 ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have h8 : 8 ∣ 1 + q := by
      rw [hpow]
      exact Nat.pow_dvd_pow 2 hu3
    have hm8 : q % 8 = 7 := by omega
    have hcast : (q : ZMod 8) = ((q % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod q 8).symm
    rw [hcast, hm8]
    decide
  have hd_mod8 : (d : ZMod 8) = 1 := by
    have hm1 : d % 8 = 1 := by obtain ⟨k, hk⟩ := hd8; omega
    have hcast : (d : ZMod 8) = ((d % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod d 8).symm
    rw [hcast, hm1]
    decide
  have hval : (3 : ZMod 8) * (-1 : ZMod 8) ^ (d.primeFactors.erase 3).card = 1 := by
    calc (3 : ZMod 8) * (-1 : ZMod 8) ^ (d.primeFactors.erase 3).card
        = (3 : ZMod 8) * ∏ _q ∈ d.primeFactors.erase 3, (-1 : ZMod 8) := by rw [Finset.prod_const]
      _ = (3 : ZMod 8) * ∏ q ∈ d.primeFactors.erase 3, (q : ZMod 8) := by
          congr 1; exact Finset.prod_congr rfl fun q hq => (hq_mod8 q hq).symm
      _ = ((3 * ∏ q ∈ d.primeFactors.erase 3, q : ℕ) : ZMod 8) := by push_cast; rfl
      _ = ((∏ q ∈ d.primeFactors, q : ℕ) : ZMod 8) := by
          rw [Finset.mul_prod_erase d.primeFactors (fun x => x) h3mem]
      _ = (d : ZMod 8) := by rw [hprod]
      _ = 1 := hd_mod8
  rcases Nat.even_or_odd (d.primeFactors.erase 3).card with he | ho
  · rw [he.neg_one_pow] at hval
    exact (by decide : (3 : ZMod 8) * 1 ≠ 1) hval
  · rw [ho.neg_one_pow] at hval
    exact (by decide : (3 : ZMod 8) * (-1) ≠ 1) hval

/-- Depth-2 residual divisibility: cancelling both seed primes p, r and their escaping shift children
ordCompl[2] (1 + p) * ordCompl[2] (1 + r) from seed_divisibility yields an exact divisibility
governing all remaining shift children (including the grandchildren of p and r). -/
lemma residual_depth_two_divisibility {a c p r : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hc : Odd c)
    (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q)
    (hpr : p * r ∣ 2 ^ a + 1) (hpS : p ∈ S) (hrS : r ∈ S) (hne : p ≠ r)
    (hsq : Squarefree (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)))
    (hdvd : ordCompl[2] (1 + p) * ordCompl[2] (1 + r) ∣ ∏ q ∈ (S.erase p).erase r, q) :
    ((2 ^ a + 1) / (p * r)) * (∏ q ∈ (S.erase p).erase r, ordCompl[2] (1 + q)) ∣
      c * ∏ q ∈ ((S.erase p).erase r) \ (ordCompl[2] (1 + p) * ordCompl[2] (1 + r)).primeFactors, q := by
  let dp := ordCompl[2] (1 + p)
  let dr := ordCompl[2] (1 + r)
  let T := (S.erase p).erase r
  let D := (dp * dr).primeFactors
  have hseed : (2 ^ a + 1) * (∏ q ∈ S, ordCompl[2] (1 + q)) ∣ c * ∏ q ∈ S, q :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2.seed_divisibility ha hc S hbal
  have hrSp : r ∈ S.erase p := Finset.mem_erase.mpr ⟨hne.symm, hrS⟩
  have hDT : D ⊆ T := by
    intro q hq
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqT : q ∣ ∏ x ∈ T, x := (Nat.dvd_of_mem_primeFactors hq).trans hdvd
    obtain ⟨x, hxT, hqx⟩ := (hqp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hqT
    have hxp : x.Prime := (hS x (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hxT))).1
    exact ((hxp.dvd_iff_eq hqp.ne_one).mp hqx) ▸ hxT
  have hprod_D : ∏ q ∈ D, q = dp * dr := Nat.prod_primeFactors_of_squarefree hsq
  have hprod_T : ∏ q ∈ T, q = (dp * dr) * ∏ q ∈ T \ D, q := by
    rw [← hprod_D, mul_comm, Finset.prod_sdiff hDT]
  have hprod_S : ∏ q ∈ S, q = (p * r * (dp * dr)) * ∏ q ∈ T \ D, q := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp]
    change p * (r * ∏ q ∈ T, q) = _
    rw [hprod_T]
    ring
  have hdem_S : ∏ q ∈ S, ordCompl[2] (1 + q) = (dp * dr) * ∏ q ∈ T, ordCompl[2] (1 + q) := by
    rw [← Finset.mul_prod_erase S _ hpS, ← Finset.mul_prod_erase (S.erase p) _ hrSp]
    change dp * (dr * ∏ q ∈ T, ordCompl[2] (1 + q)) = _
    ring
  have hseed_eq : 2 ^ a + 1 = (p * r) * ((2 ^ a + 1) / (p * r)) := (Nat.mul_div_cancel' hpr).symm
  have hpos : 0 < p * r * (dp * dr) := by
    have hp0 : 0 < p := (hS p hpS).1.pos
    have hr0 : 0 < r := (hS r hrS).1.pos
    have hdp0 : 0 < dp := Nat.ordCompl_pos 2 (by omega : 1 + p ≠ 0)
    have hdr0 : 0 < dr := Nat.ordCompl_pos 2 (by omega : 1 + r ≠ 0)
    positivity
  apply Nat.dvd_of_mul_dvd_mul_left hpos
  have hlhs : (p * r * (dp * dr)) * (((2 ^ a + 1) / (p * r)) * ∏ q ∈ T, ordCompl[2] (1 + q)) =
      (2 ^ a + 1) * ∏ q ∈ S, ordCompl[2] (1 + q) := by
    conv_rhs => rw [hseed_eq, hdem_S]
    ring
  have hrhs : (p * r * (dp * dr)) * (c * ∏ q ∈ T \ D, q) = c * ∏ q ∈ S, q := by
    rw [hprod_S]
    ring
  rw [hlhs, hrhs]
  exact hseed

/-- Unique support parent: every prime q in S divides 1 + x for at most one x in S. -/
lemma unique_support_parent {a c q x y : ℕ} {S : Finset ℕ}
    (ha : 0 < a) (hS : ∀ t ∈ S, t.Prime ∧ ¬ t ∣ 2 ^ a * c)
    (hbal : (∏ t ∈ (2 ^ a * c).primeFactors, (1 + t ^ (2 ^ a * c).factorization t)) *
      (∏ t ∈ S, (1 + t)) = (2 * (2 ^ a * c)) * ∏ t ∈ S, t)
    (hqS : q ∈ S) (hxS : x ∈ S) (hyS : y ∈ S) (hx : q ∣ 1 + x) (hy : q ∣ 1 + y) :
    x = y := by
  by_contra hne
  have hySx : y ∈ S.erase x := Finset.mem_erase.mpr ⟨Ne.symm hne, hyS⟩
  have hprod_div : (1 + x) * (1 + y) ∣ ∏ t ∈ S, (1 + t) := by
    rw [← Finset.mul_prod_erase S _ hxS, ← Finset.mul_prod_erase (S.erase x) _ hySx, ← mul_assoc]
    exact dvd_mul_right _ _
  have hq2 : q * q ∣ (2 * (2 ^ a * c)) * ∏ t ∈ S, t := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right ((Nat.mul_dvd_mul hx hy).trans hprod_div) _
  have hqp : q.Prime := (hS q hqS).1
  have hqn : ¬ q ∣ 2 ^ a * c := (hS q hqS).2
  have hq2ne : q ≠ 2 := by
    rintro rfl
    exact hqn (dvd_mul_of_dvd_left (dvd_pow_self 2 ha.ne') c)
  have hcop_2 : Nat.Coprime q 2 := hqp.coprime_iff_not_dvd.mpr fun hd =>
    hq2ne ((Nat.prime_two.dvd_iff_eq hqp.ne_one).mp hd).symm
  have hcop_b : Nat.Coprime q (2 ^ a * c) := hqp.coprime_iff_not_dvd.mpr hqn
  have hcop_2b : Nat.Coprime (q * q) (2 * (2 ^ a * c)) :=
    (hcop_2.mul_right hcop_b).mul_left (hcop_2.mul_right hcop_b)
  have hq2S : q * q ∣ ∏ t ∈ S, t := hcop_2b.dvd_of_dvd_mul_left hq2
  have hsqS : Squarefree (∏ t ∈ S, t) :=
    OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.squarefree_prod_primes fun t ht => (hS t ht).1
  exact hqp.not_isUnit (hsqS q hq2S)

/-- Fixed-core hit budget: in any fixed-core completion S of 2^a * c, the number of support primes
q in S with 1 + q sharing a prime factor with c is bounded by Omega(c) = ∑ l ∈ c.primeFactors, c.factorization l. -/
lemma core_hit_card_le {a c : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hS : ∀ q ∈ S, q.Prime ∧ ¬ q ∣ 2 ^ a * c)
    (hbal : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ q ∈ S, (1 + q)) = (2 * (2 ^ a * c)) * ∏ q ∈ S, q) :
    (S.filter (fun q => ¬ Nat.Coprime (1 + q) c)).card ≤
      ∑ l ∈ c.primeFactors, c.factorization l := by
  let H := S.filter (fun q => ¬ Nat.Coprime (1 + q) c)
  have h1 : ∀ q ∈ H, 1 ≤ ∑ l ∈ c.primeFactors, (1 + q).factorization l := by
    intro q hq
    have hncop : ¬ Nat.Coprime (1 + q) c := (Finset.mem_filter.mp hq).2
    have hne1 : Nat.gcd (1 + q) c ≠ 1 := hncop
    obtain ⟨l, hlp, hlg⟩ := Nat.exists_prime_and_dvd hne1
    have hlq : l ∣ 1 + q := hlg.trans (Nat.gcd_dvd_left _ _)
    have hlc : l ∣ c := hlg.trans (Nat.gcd_dvd_right _ _)
    have hlmem : l ∈ c.primeFactors := Nat.mem_primeFactors.mpr ⟨hlp, hlc, hc.pos.ne'⟩
    have hpos : 1 ≤ (1 + q).factorization l := (hlp.dvd_iff_one_le_factorization (by omega)).mp hlq
    exact hpos.trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hlmem)
  have hcard_le : H.card ≤ ∑ l ∈ c.primeFactors, (∏ q ∈ H, (1 + q)).factorization l := by
    calc H.card = ∑ _q ∈ H, 1 := by simp
      _ ≤ ∑ q ∈ H, ∑ l ∈ c.primeFactors, (1 + q).factorization l := Finset.sum_le_sum h1
      _ = ∑ l ∈ c.primeFactors, ∑ q ∈ H, (1 + q).factorization l := Finset.sum_comm
      _ = ∑ l ∈ c.primeFactors, (∏ q ∈ H, (1 + q)).factorization l := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Nat.factorization_prod (fun q _ => by omega), Finsupp.finsetSum_apply]
  have hprod_ne : (∏ q ∈ H, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hrhs_ne : (2 * (2 ^ a * c)) * ∏ q ∈ S, q ≠ 0 :=
    Nat.mul_ne_zero (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'))
      (Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero)
  have hdvd_rhs : (∏ q ∈ H, (1 + q)) ∣ (2 * (2 ^ a * c)) * ∏ q ∈ S, q := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right
      (Finset.prod_dvd_prod_of_subset H S (fun q => 1 + q) (Finset.filter_subset _ _)) _
  have hval_le : ∀ l ∈ c.primeFactors, (∏ q ∈ H, (1 + q)).factorization l ≤ c.factorization l := by
    intro l hl
    have hlp : l.Prime := Nat.prime_of_mem_primeFactors hl
    have hlc : l ∣ c := Nat.dvd_of_mem_primeFactors hl
    have hl2 : l ≠ 2 := by
      rintro rfl
      exact (Nat.not_even_iff_odd.mpr hc) (even_iff_two_dvd.mpr hlc)
    have hlnS : ¬ l ∣ ∏ q ∈ S, q := by
      intro hd
      obtain ⟨q, hqS, hlq⟩ := (hlp.prime.dvd_finsetProd_iff (fun x : ℕ => x)).mp hd
      have heq : l = q := ((hS q hqS).1.dvd_iff_eq hlp.ne_one).mp hlq |>.symm
      exact (hS q hqS).2 (heq ▸ dvd_mul_of_dvd_right hlc (2 ^ a))
    have hstep := (Nat.factorization_le_iff_dvd hprod_ne hrhs_ne).mpr hdvd_rhs l
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by decide) (Nat.mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'))
        (Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero),
      Nat.factorization_mul (by decide) (Nat.mul_ne_zero (Nat.two_pow_pos a).ne' hc.pos.ne'),
      Nat.factorization_mul (Nat.two_pow_pos a).ne' hc.pos.ne',
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
      Nat.prime_two.factorization_pow, Finsupp.single_eq_of_ne hl2,
      Nat.prime_two.factorization, Finsupp.single_eq_of_ne hl2,
      Nat.factorization_eq_zero_of_not_dvd hlnS] at hstep
    omega
  exact hcard_le.trans (Finset.sum_le_sum hval_le)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2.H2 := by
  intro h1 h2 h3 c hc hpow
  obtain ⟨B₁, hB₁⟩ := h1 c hc hpow
  obtain ⟨B₂, hB₂⟩ := h2 c hc hpow
  obtain ⟨B₃, hB₃⟩ := h3 c hc hpow
  refine ⟨max (max B₁ B₂) B₃, ?_⟩
  intro a S b u ha hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
    hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd
  have ha0 : 0 < a := by omega
  have hp_seed : p ∣ 2 ^ a + 1 := (dvd_mul_right p r).trans hpr
  have hr_seed : r ∣ 2 ^ a + 1 := (dvd_mul_left r p).trans hpr
  have hcop_dp_seed : Nat.Coprime (ordCompl[2] (1 + p)) (2 ^ a + 1) :=
    (Nat.coprime_mul_iff_left.mp hcop_seed).1
  have hcop_dr_seed : Nat.Coprime (ordCompl[2] (1 + r)) (2 ^ a + 1) :=
    (Nat.coprime_mul_iff_left.mp hcop_seed).2
  have hres := residual_depth_two_divisibility ha0 hc hS heq hpr hpS hrS hne hsq hdvd
  rcases Nat.even_or_odd a with ha_even | ha_odd
  · have h2a : 2 ∣ a := even_iff_two_dvd.mp ha_even
    by_cases ha4 : 4 ∣ a
    · have hp_ord := two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one hp (by omega) ha0 hp_seed
      have hr_ord := two_pow_succ_val_dvd_pred_of_dvd_two_pow_add_one hr (by omega) ha0 hr_seed
      obtain ⟨_, hp_half, hdp_cong⟩ := even_seed_prime_shift_props hp (by omega) ha0 h2a hp_seed
      obtain ⟨_, hr_half, hdr_cong⟩ := even_seed_prime_shift_props hr (by omega) ha0 h2a hr_seed
      have hcop_pF := coprime_shift_fermat_factor ha0 hcop_dp_seed
      have hcop_rF := coprime_shift_fermat_factor ha0 hcop_dr_seed
      have ht2 : 2 ≤ a.factorization 2 := by
        have h4 : 2 ^ 2 ∣ a := by simpa using ha4
        have hle := (Nat.factorization_le_iff_dvd (by decide : 2 ^ 2 ≠ 0) ha0.ne').mpr h4 2
        rw [Nat.prime_two.factorization_pow, Finsupp.single_eq_same] at hle
        exact hle
      have hdp4 : 4 ∣ ordCompl[2] (1 + p) - 1 := (Nat.pow_dvd_pow 2 ht2).trans hdp_cong
      have hdr4 : 4 ∣ ordCompl[2] (1 + r) - 1 := (Nat.pow_dvd_pow 2 ht2).trans hdr_cong
      have hdp_odd : Odd (ordCompl[2] (1 + p)) := Nat.not_even_iff_odd.mp fun he =>
        Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + p ≠ 0) (even_iff_two_dvd.mp he)
      have hdr_odd : Odd (ordCompl[2] (1 + r)) := Nat.not_even_iff_odd.mp fun he =>
        Nat.not_dvd_ordCompl Nat.prime_two (by omega : 1 + r ≠ 0) (even_iff_two_dvd.mp he)
      have hsq_p : Squarefree (ordCompl[2] (1 + p)) := hsq.squarefree_of_dvd (dvd_mul_right _ _)
      have hsq_r : Squarefree (ordCompl[2] (1 + r)) := hsq.squarefree_of_dvd (dvd_mul_left _ _)
      have hmers_p := even_card_primeFactors_of_all_mersenne_of_four_dvd hdp_odd hsq_p hdp4
      have hmers_r := even_card_primeFactors_of_all_mersenne_of_four_dvd hdr_odd hsq_r hdr4
      exact (hB₃ a S ha ha4 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
        hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp_ord hr_ord hp_half hr_half
        hdp_cong hdr_cong hcop_pF hcop_rF hmers_p hmers_r hres).trans (le_max_right _ _)
    · have ha4_2 : a % 4 = 2 := by obtain ⟨k, hk⟩ := h2a; omega
      obtain ⟨hp4, hp_half, _⟩ := even_seed_prime_shift_props hp (by omega) ha0 h2a hp_seed
      obtain ⟨hr4, hr_half, _⟩ := even_seed_prime_shift_props hr (by omega) ha0 h2a hr_seed
      have hp5 := singly_even_mod_five_exclusion ha4_2 hcop_dp_seed
      have hr5 := singly_even_mod_five_exclusion ha4_2 hcop_dr_seed
      exact (hB₂ a S ha ha4_2 hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
        hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp4 hr4 hp5 hr5 hp_half hr_half hres).trans
        ((le_max_right B₁ B₂).trans (le_max_left _ B₃))
  · obtain ⟨hp24, hp_shift⟩ := odd_seed_prime_mod_twentyfour hp hp3 ha_odd hp_seed hcop_dp_seed
    obtain ⟨hr24, hr_shift⟩ := odd_seed_prime_mod_twentyfour hr hr3 ha_odd hr_seed hcop_dr_seed
    exact (hB₁ a S ha ha_odd hcard hsub hS heq p r hp hr hpr hpS hrS hne hp3 hr3 hdp hdr
      hcop_pc hcop_rc hcop_dr hcop_seed hsq hdvd hp24 hr24 hp_shift hr_shift hres).trans
      ((le_max_left B₁ B₂).trans (le_max_left _ B₃))

end OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R1_H1_R2_H2_R1
