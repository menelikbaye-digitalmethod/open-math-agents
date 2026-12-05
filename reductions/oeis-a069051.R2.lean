import OMAStatements.S_oeis_a069051

/-!
# A069051: everything but the unknown Wieferich primes

**Second conjunct, proved in full.** If `b ^ n ≡ b (mod (n-1)n)` for every integer `b`, then
`(n-1)n` is squarefree (take `b = p`) and every prime `p ∣ (n-1)n` has `p - 1 ∣ n - 1` (a generator
of `(ZMod p)ˣ`). So `m = n - 1` is squarefree with `q - 1 ∣ m` for each prime `q ∣ m`; by strong
induction every such prime is 2, 3, 7 or 43, so `m ∣ 1806`, and of the divisors of 1806 only
1, 2, 6, 42 survive (`13 ∣ 1807`, `12 ∤ 1806`). The converse is Fermat's little theorem.

**First conjunct, reduced to Wieferich primes above 3511.** Let `m = n - 1 ∣ 2(2^m - 1)` and
suppose `p² ∣ (2^n - 2)/m`. Then `p` is odd (`2^m - 1` is odd) and `p^(2 + v_p(m)) ∣ 2^m - 1`.
With `g = gcd(m, p - 1)` we have `2^g ≡ 1 (mod p)`, and lifting the exponent along `m = g·k`
(`p ∤ g`) gives `v_p(2^g - 1) ≥ 2`: so `p` is a Wieferich prime and `p ∣ 2^(n-1) - 1`.
Below 3512 the only Wieferich primes are 1093 and 3511 (checked by `decide +kernel`). For 1093
every such `g` is a multiple of 4, and for 3511 of 5 (then `5 ∣ 2^m - 1` forces `4 ∣ m`); both
contradict `4 ∤ m`, which holds because `m ∣ 2·odd`. What is left is exactly the statement that
no Wieferich prime above 3511 divides `2^(n-1) - 1` for such an `n` (H1: `n` prime, H2: `n`
composite). Conversely a Wieferich prime of that kind would make the quotient non-squarefree, so
H1 ∧ H2 is equivalent to the first conjunct.
-/

namespace OMA.R_oeis_a069051_R2

def H1 : Prop :=
  ∀ p n : ℕ, 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

def H2 : Prop :=
  ∀ p n : ℕ, 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
    1 < n → ¬ n.Prime → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1

/-- Fermat: if `p - 1 ∣ n - 1` then `p ∣ b ^ n - b`. -/
lemma fermat_dvd {p n : ℕ} (hp : p.Prime) (hd : p - 1 ∣ n - 1) (hn : 1 ≤ n) (b : ℤ) :
    (p : ℤ) ∣ b ^ n - b := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  push_cast
  rw [sub_eq_zero]
  obtain ⟨k, hk⟩ := hd
  by_cases hb : (b : ZMod p) = 0
  · rw [hb, zero_pow (by omega)]
  · have h : (b : ZMod p) ^ n = (b : ZMod p) * ((b : ZMod p) ^ (p - 1)) ^ k := by
      rw [← pow_mul, ← hk, ← pow_succ']
      congr 1
      omega
    rw [h, ZMod.pow_card_sub_one_eq_one hb, one_pow, mul_one]

/-- Korselt-type criterion: every prime `p ∣ N` has `p - 1 ∣ n - 1`. -/
lemma prime_sub_one_dvd {n N p : ℕ} (hC : ∀ b : ℤ, b ^ n ≡ b [ZMOD (N : ℤ)]) (hn : 1 ≤ n)
    (hp : p.Prime) (hpN : p ∣ N) : p - 1 ∣ n - 1 := by
  have := Fact.mk hp
  have hx : ∀ x : ZMod p, x ^ n = x := by
    intro x
    obtain ⟨b, rfl⟩ := ZMod.intCast_surjective x
    have h1 : b ^ n ≡ b [ZMOD (p : ℤ)] := (hC b).of_dvd (Int.natCast_dvd_natCast.mpr hpN)
    have h2 := (ZMod.intCast_eq_intCast_iff (b ^ n) b p).mpr h1
    push_cast at h2
    exact h2
  have hu : ∀ g : (ZMod p)ˣ, g ^ (n - 1) = 1 := by
    intro g
    have h2 : (g : ZMod p) ^ (n - 1) = 1 := by
      have h3 : (g : ZMod p) ^ (n - 1) * g = 1 * g := by
        rw [← pow_succ, Nat.sub_add_cancel hn, one_mul]
        exact hx g
      exact mul_right_cancel₀ g.ne_zero h3
    ext
    simpa using h2
  have hexp := Monoid.exponent_dvd_of_forall_pow_eq_one hu
  rwa [IsCyclic.exponent_eq_card, Nat.card_eq_fintype_card, ZMod.card_units] at hexp

/-- If `b ^ n ≡ b (mod N)` for all `b` and `2 ≤ n`, then `N` is squarefree. -/
lemma squarefree_mod {n N : ℕ} (hC : ∀ b : ℤ, b ^ n ≡ b [ZMOD (N : ℤ)]) (hn : 2 ≤ n) :
    Squarefree N := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have h1 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) - (p : ℤ) ^ n :=
    (Int.natCast_dvd_natCast.mpr hpp).trans (Int.modEq_iff_dvd.mp (hC p))
  have h2 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) ^ n := by
    push_cast
    rw [← pow_two]
    exact pow_dvd_pow _ hn
  have h3 : ((p * p : ℕ) : ℤ) ∣ (p : ℤ) := by
    have h4 := dvd_add h1 h2
    simpa using h4
  have h4 : p * p ∣ p := Int.natCast_dvd_natCast.mp h3
  have h5 := Nat.le_of_dvd hp.pos h4
  nlinarith [hp.two_le]

/-- A squarefree number whose primes are among 2, 3, 7, 43 divides 1806. -/
lemma dvd_1806 {a : ℕ} (ha : Squarefree a)
    (hS : ∀ r, r.Prime → r ∣ a → r ∈ ({2, 3, 7, 43} : Finset ℕ)) : a ∣ 1806 := by
  rw [← Nat.prod_primeFactors_of_squarefree ha]
  have hsub : a.primeFactors ⊆ {2, 3, 7, 43} := fun r hr =>
    hS r (Nat.prime_of_mem_primeFactors hr) (Nat.dvd_of_mem_primeFactors hr)
  have h := Finset.prod_dvd_prod_of_subset _ _ (fun x : ℕ => x) hsub
  have h1806 : ∏ x ∈ ({2, 3, 7, 43} : Finset ℕ), x = 1806 := by decide
  rwa [h1806] at h

/-- A prime `q` with `q - 1 ∣ 1806` is 2, 3, 7 or 43. -/
lemma prime_of_dvd_1806 {q : ℕ} (hq : q.Prime) (hd : q - 1 ∣ 1806) :
    q ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  have h2 := hq.two_le
  by_cases h43 : 43 ∣ q - 1
  · obtain ⟨e, he⟩ := h43
    have he42 : e ∣ 42 := by
      have h' : 43 * e ∣ 43 * 42 := by
        rw [← he]
        simpa using hd
      exact (mul_dvd_mul_iff_left (by norm_num : (43 : ℕ) ≠ 0)).mp h'
    have hle : e ≤ 42 := Nat.le_of_dvd (by norm_num) he42
    have hq' : q = 43 * e + 1 := by omega
    subst hq'
    interval_cases e <;> revert he42 hq <;> norm_num
  · have hcop : Nat.Coprime (q - 1) 43 :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h43)
    have h42 : q - 1 ∣ 42 := hcop.dvd_of_dvd_mul_right (by simpa using hd)
    have hle : q ≤ 43 := by
      have := Nat.le_of_dvd (by norm_num) h42
      omega
    interval_cases q <;> revert hq h42 <;> norm_num

/-- If `m` is squarefree and `q - 1 ∣ m` for every prime `q ∣ m`, the primes of `m` are 2, 3, 7, 43. -/
lemma primes_of_m {m : ℕ} (hsq : Squarefree m) (hP : ∀ q, q.Prime → q ∣ m → q - 1 ∣ m) :
    ∀ q, q.Prime → q ∣ m → q ∈ ({2, 3, 7, 43} : Finset ℕ) := by
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    intro hq hqm
    have h1 := hP q hq hqm
    have hsq1 : Squarefree (q - 1) := Squarefree.squarefree_of_dvd h1 hsq
    apply prime_of_dvd_1806 hq
    apply dvd_1806 hsq1
    intro r hr hrd
    have hpos : 0 < q - 1 := by
      have := hq.two_le
      omega
    have hrle : r ≤ q - 1 := Nat.le_of_dvd hpos hrd
    exact ih r (by omega) hr (hrd.trans h1)

/-- The second conjunct of the statement. -/
lemma congruence_part (n : ℕ) (hn : 1 < n) :
    ((∀ b : ℤ, b ^ n ≡ b [ZMOD (((n - 1) * n : ℕ) : ℤ)]) ↔
      n = 2 ∨ n = 3 ∨ n = 7 ∨ n = 43) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : m + 1 - 1 = m := by omega
  rw [hm1]
  constructor
  · intro hC
    have hsqN := squarefree_mod hC (by omega)
    have hsq : Squarefree m := Squarefree.squarefree_of_dvd (dvd_mul_right m (m + 1)) hsqN
    have hP : ∀ q, q.Prime → q ∣ m → q - 1 ∣ m := fun q hq hqm => by
      have := prime_sub_one_dvd hC (by omega) hq (dvd_mul_of_dvd_left hqm (m + 1))
      rwa [hm1] at this
    have hP' : ∀ q, q.Prime → q ∣ m + 1 → q - 1 ∣ m := fun q hq hqm => by
      have := prime_sub_one_dvd hC (by omega) hq (dvd_mul_of_dvd_right hqm m)
      rwa [hm1] at this
    have hd : m ∣ 1806 := dvd_1806 hsq (primes_of_m hsq hP)
    by_cases h43 : 43 ∣ m
    · have h42 : 42 ∣ m := by simpa using hP 43 (by norm_num) h43
      have h1806 : 1806 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h42 h43
      have hm : m = 1806 := Nat.dvd_antisymm hd h1806
      subst hm
      have h13 := hP' 13 (by norm_num) (by norm_num)
      norm_num at h13
    · have hd42 : m ∣ 42 := by
        have hcop : Nat.Coprime m 43 :=
          Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h43)
        exact hcop.dvd_of_dvd_mul_right (by simpa using hd)
      by_cases h7 : 7 ∣ m
      · have h6 : 6 ∣ m := by simpa using hP 7 (by norm_num) h7
        have h42 : 42 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h6 h7
        have hm : m = 42 := Nat.dvd_antisymm hd42 h42
        subst hm
        norm_num
      · have hd6 : m ∣ 6 := by
          have hcop : Nat.Coprime m 7 :=
            Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7)
          exact hcop.dvd_of_dvd_mul_right (by simpa using hd42)
        by_cases h3 : 3 ∣ m
        · have h2 : 2 ∣ m := by simpa using hP 3 (by norm_num) h3
          have h6 : 6 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2 h3
          have hm : m = 6 := Nat.dvd_antisymm hd6 h6
          subst hm
          norm_num
        · have hd2 : m ∣ 2 := by
            have hcop : Nat.Coprime m 3 :=
              Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h3)
            exact hcop.dvd_of_dvd_mul_right (by simpa using hd6)
          rcases (Nat.dvd_prime Nat.prime_two).mp hd2 with hm | hm <;> subst hm <;> norm_num
  · intro hcase b
    apply Int.ModEq.symm
    rw [Int.modEq_iff_dvd]
    have hmn : 1 ≤ m + 1 := by omega
    have f := fun (p : ℕ) (hp : p.Prime) (hd : p - 1 ∣ m) => fermat_dvd (n := m + 1) hp
      (by rwa [hm1]) hmn b
    have cop : ∀ x y : ℤ, Int.gcd x y = 1 → IsCoprime x y := fun x y h =>
      Int.isCoprime_iff_gcd_eq_one.mpr h
    rcases hcase with h | h | h | h
    · obtain rfl : m = 1 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      norm_num at h2 ⊢
      exact h2
    · obtain rfl : m = 2 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      norm_num at h2 h3 ⊢
      have := IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3
      norm_num at this
      exact this
    · obtain rfl : m = 6 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      have h7 := f 7 (by norm_num) (by norm_num)
      norm_num at h2 h3 h7 ⊢
      have := IsCoprime.mul_dvd (cop (2 * 3) 7 (by rfl))
        (IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3) h7
      norm_num at this
      exact this
    · obtain rfl : m = 42 := by omega
      have h2 := f 2 Nat.prime_two (by norm_num)
      have h3 := f 3 Nat.prime_three (by norm_num)
      have h7 := f 7 (by norm_num) (by norm_num)
      have h43 := f 43 (by norm_num) (by norm_num)
      norm_num at h2 h3 h7 h43 ⊢
      have := IsCoprime.mul_dvd (cop (2 * 3 * 7) 43 (by rfl))
        (IsCoprime.mul_dvd (cop (2 * 3) 7 (by rfl))
          (IsCoprime.mul_dvd (cop 2 3 (by rfl)) h2 h3) h7) h43
      norm_num at this
      exact this

set_option maxRecDepth 100000 in
/-- The only Wieferich primes below 3512 are 1093 and 3511. -/
lemma wieferich_small : ∀ p < 3512, 2 ≤ p → p ^ 2 ∣ 2 ^ (p - 1) - 1 → p = 1093 ∨ p = 3511 := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Mod `1093²`, every `g ∣ 1092` with `2^g ≡ 1` is a multiple of 4 (the order of 2 is 364). -/
lemma order_1093 : ∀ g < 1093, g ∣ 1092 → 1093 ^ 2 ∣ 2 ^ g - 1 → 4 ∣ g := by
  decide +kernel

set_option maxRecDepth 100000 in
/-- Mod `3511²`, every `g ∣ 3510` with `2^g ≡ 1` is a multiple of 5 (the order of 2 is 1755). -/
lemma order_3511 : ∀ g < 3511, g ∣ 3510 → 3511 ^ 2 ∣ 2 ^ g - 1 → 5 ∣ g := by
  decide +kernel

lemma two_pow_sub_one_odd {m : ℕ} (hm : 0 < m) : ¬ 2 ∣ 2 ^ m - 1 := by
  have h2 : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

lemma zmod_two_pow_eq_one {p g : ℕ} [Fact p.Prime] :
    (2 : ZMod p) ^ g = 1 ↔ p ∣ 2 ^ g - 1 := by
  rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub Nat.one_le_two_pow, sub_eq_zero]
  push_cast
  rfl

/-- Lifting the exponent: an odd prime whose square divides `2(2^m - 1)/m` is Wieferich-like. -/
lemma key {m p : ℕ} (hm : 0 < m) (hp : p.Prime) (hpq : p ^ 2 * m ∣ 2 * (2 ^ m - 1)) :
    p ∣ 2 ^ m - 1 ∧ ∃ g, g ∣ m ∧ g ∣ p - 1 ∧ p ^ 2 ∣ 2 ^ g - 1 := by
  have := Fact.mk hp
  have hodd := two_pow_sub_one_odd hm
  have hp2 : p ≠ 2 := by
    rintro rfl
    have h4 : 4 ∣ 2 * (2 ^ m - 1) := (dvd_mul_right (2 ^ 2) m).trans hpq
    omega
  have hp1 : Odd p := hp.odd_of_ne_two hp2
  have hcop : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
  have hA0 : 2 ^ m - 1 ≠ 0 := fun h => hodd (h ▸ dvd_zero 2)
  set v := padicValNat p m with hv
  have hpv : p ^ (2 + v) ∣ 2 ^ m - 1 := by
    have h1 : p ^ (2 + v) ∣ p ^ 2 * m := by
      rw [pow_add]
      exact mul_dvd_mul_left _ pow_padicValNat_dvd
    exact (Nat.Coprime.pow_left _ hcop).dvd_of_dvd_mul_left (h1.trans hpq)
  have hvA : 2 + v ≤ padicValNat p (2 ^ m - 1) := (padicValNat_dvd_iff_le hA0).mp hpv
  have hpA : p ∣ 2 ^ m - 1 := (dvd_pow_self p (by omega)).trans hpv
  refine ⟨hpA, ?_⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    have := Nat.le_of_dvd (by norm_num) h'
    have := hp.two_le
    omega
  have h2m : (2 : ZMod p) ^ m = 1 := zmod_two_pow_eq_one.mpr hpA
  have h2p : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set g := Nat.gcd m (p - 1) with hg
  have hgpos : 0 < g := Nat.gcd_pos_of_pos_left _ hm
  have h2g : (2 : ZMod p) ^ g = 1 := pow_gcd_eq_one.mpr ⟨h2m, h2p⟩
  have hpg : p ∣ 2 ^ g - 1 := zmod_two_pow_eq_one.mp h2g
  obtain ⟨k, hk⟩ : g ∣ m := Nat.gcd_dvd_left m (p - 1)
  have hk0 : k ≠ 0 := by
    rintro rfl
    omega
  have hnotdvd : ¬ p ∣ 2 ^ g := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
    (hp.dvd_of_dvd_pow h))
  have hlt : 1 < 2 ^ g := Nat.one_lt_two_pow hgpos.ne'
  have hlte := padicValNat.pow_sub_pow (x := 2 ^ g) (y := 1) hp1 hlt hpg hnotdvd hk0
  rw [one_pow, ← pow_mul, ← hk] at hlte
  have hpg_not : ¬ p ∣ g := by
    intro h
    have h1 := Nat.le_of_dvd hgpos h
    have h2 := Nat.le_of_dvd (by have := hp.two_le; omega) (Nat.gcd_dvd_right m (p - 1))
    omega
  have hvm : v = padicValNat p k := by
    rw [hv, hk, padicValNat.mul hgpos.ne' hk0, padicValNat.eq_zero_of_not_dvd hpg_not, zero_add]
  have hge : 2 ≤ padicValNat p (2 ^ g - 1) := by omega
  refine ⟨g, Nat.gcd_dvd_left m (p - 1), Nat.gcd_dvd_right m (p - 1), ?_⟩
  exact (padicValNat_dvd_iff_le (by omega)).mpr hge

/-- `2^m mod 5` has period 4, so `5 ∣ 2^m - 1` forces `4 ∣ m`. -/
lemma four_dvd_of_five {m : ℕ} (h : 5 ∣ 2 ^ m - 1) : 4 ∣ m := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hmod : 2 ^ m % 5 = 2 ^ (m % 4) % 5 := by
    conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod]
    norm_num
  have hr : m % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases hm4 : m % 4 <;> simp at hmod <;> omega

/-- The first conjunct, from the Wieferich hypothesis. -/
lemma squarefree_part
    (H : ∀ p n : ℕ, 3511 < p → p.Prime → p ^ 2 ∣ 2 ^ (p - 1) - 1 →
      1 < n → n - 1 ∣ 2 ^ n - 2 → ¬ p ∣ 2 ^ (n - 1) - 1)
    (n : ℕ) (hn : 1 < n) (hd : n - 1 ∣ 2 ^ n - 2) : Squarefree ((2 ^ n - 2) / (n - 1)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm1 : m + 1 - 1 = m := by omega
  have hm : 0 < m := by omega
  have h2n : 2 ^ (m + 1) - 2 = 2 * (2 ^ m - 1) := by
    rw [pow_succ]
    omega
  rw [hm1, h2n] at hd ⊢
  have hodd := two_pow_sub_one_odd hm
  have hnot4 : ¬ 4 ∣ m := fun h4 => by
    have := h4.trans hd
    omega
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hpq : p ^ 2 * m ∣ 2 * (2 ^ m - 1) := by
    rw [sq, ← Nat.div_mul_cancel hd]
    exact mul_dvd_mul_right hpp m
  obtain ⟨hpA, g, hgm, hgp, hpg⟩ := key hm hp hpq
  have hW : p ^ 2 ∣ 2 ^ (p - 1) - 1 := by
    obtain ⟨j, hj⟩ := hgp
    have := Nat.sub_dvd_pow_sub_pow (2 ^ g) 1 j
    rw [one_pow, ← pow_mul, ← hj] at this
    exact hpg.trans this
  by_cases hbig : 3511 < p
  · exact H p (m + 1) hbig hp hW hn (by rw [hm1, h2n]; exact hd) (by rw [hm1]; exact hpA)
  · have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hgm hm
    rcases wieferich_small p (by omega) hp.two_le hW with rfl | rfl
    · have hg4 := order_1093 g (by have := Nat.le_of_dvd (by norm_num) hgp; omega)
        (by simpa using hgp) hpg
      exact hnot4 (hg4.trans hgm)
    · have hg5 := order_3511 g (by have := Nat.le_of_dvd (by norm_num) hgp; omega)
        (by simpa using hgp) hpg
      have h5 : 5 ∣ 2 * (2 ^ m - 1) := (hg5.trans hgm).trans hd
      have h5' : 5 ∣ 2 ^ m - 1 := (Nat.Coprime.dvd_of_dvd_mul_left (by norm_num) h5)
      exact hnot4 (four_dvd_of_five h5')

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069051.main := by
  intro h1 h2
  refine ⟨squarefree_part fun p n hbig hp hW hn hd => ?_, congruence_part⟩
  by_cases hnp : n.Prime
  · exact h1 p n hbig hp hW hnp hd
  · exact h2 p n hbig hp hW hn hnp hd

end OMA.R_oeis_a069051_R2
