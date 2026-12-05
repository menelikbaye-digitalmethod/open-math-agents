import OMAStatements.S_oeis_a262145
import Mathlib

/-!
Proof that for every `m ≥ 1`, the power series `E(x) = exp(∑_{n ≥ 1} T(n + m) x^n / n)`
has integer coefficients, where `T(n) = (-1)^(n+1) 2^(2n) (2^(2n) - 1) B(2n) / (2n)` are the
tangent numbers.

1. For every prime `p` and `n ≥ 1`, `T(n)` is `p`-integral (`T(n) ∈ ℤ`) and satisfies the Dwork
   congruence `v_p(T(p * k + m) - T(k + m)) ≥ v_p(p * k) = v_p(k) + 1`:
   - For `p = 2`, von Staudt-Clausen gives `2 * B(2n) ∈ ℤ_(2)`, and `2^(2n - 2) / n` carries
     at least `n - 1` factors of `2`, so both `T(2k + m)` and `T(k + m)` are individually
     divisible by `2^(v_2(k) + 1)`.
   - For odd primes `p`, Faulhaber's formula and Voronoi's identity at `N = p^M` (with `a = 2`)
     give `(2^(2n) - 1) B(2n) / (2n) ≡ ∑_{u < N, u odd} u^(2n - 1) (mod p^e)` for large `M`,
     from which `p`-integrality and the Dwork congruence follow by Euler's totient theorem.
2. By Dwork's lemma, `F(x) = E(x)^p / E(x^p) = exp(p * G(x))` has `G(x) ∈ ℤ_(p)[[x]]`, hence
   `F(x) ≡ 1 (mod p ℤ_(p)[[x]])`. Comparing coefficients in `E(x)^p = F(x) * E(x^p)` and
   using Fermat's little theorem `a^p ≡ a (mod p ℤ_(p))` yields `E(x) ∈ ℤ_(p)[[x]]` for every
   prime `p`, and thus `E(x) ∈ ℤ[[x]]`.
-/

namespace OeisA262145Proof

open OMA.S_oeis_a262145 Finset PowerSeries

/-! ### p-adic integrality and divisibility over ℚ -/

private def pInt (p : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  Rat.padicValuation p x ≤ 1

private def pDvd (p e : ℕ) [Fact p.Prime] (x : ℚ) : Prop :=
  pInt p (x / (p : ℚ) ^ e)

private lemma pInt_zero (p : ℕ) [Fact p.Prime] : pInt p 0 := by
  simp [pInt]

private lemma pInt_one (p : ℕ) [Fact p.Prime] : pInt p 1 := by
  simp [pInt]

private lemma pInt_int (p : ℕ) [Fact p.Prime] (z : ℤ) : pInt p z :=
  Int.padicValuation_le_one p z

private lemma pInt_nat (p : ℕ) [Fact p.Prime] (n : ℕ) : pInt p n :=
  mod_cast pInt_int p n

private lemma pInt_neg {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) : pInt p (-x) := by
  simpa [pInt] using hx

private lemma pInt_add {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x + y) :=
  (Rat.padicValuation p).map_add_le hx hy

private lemma pInt_sub {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x - y) :=
  (Rat.padicValuation p).map_sub_le hx hy

private lemma pInt_mul {p : ℕ} [Fact p.Prime] {x y : ℚ} (hx : pInt p x) (hy : pInt p y) :
    pInt p (x * y) :=
  ((Rat.padicValuation p).map_mul x y).trans_le (mul_le_one' hx hy)

private lemma pInt_pow {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) (k : ℕ) :
    pInt p (x ^ k) := by
  induction k with
  | zero => simp [pInt_one]
  | succ k ih => rw [pow_succ]; exact pInt_mul ih hx

private lemma pInt_sum {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pInt p (f i)) : pInt p (∑ i ∈ s, f i) :=
  (Rat.padicValuation p).map_sum_le hf

private lemma pInt_coprime_div {p : ℕ} [Fact p.Prime] (a : ℤ) {b : ℕ} (hb : b.Coprime p) :
    pInt p ((a : ℚ) / (b : ℚ)) := by
  rw [pInt, Rat.padicValuation_le_one_iff]
  by_cases hb0 : b = 0
  · subst hb0
    exfalso
    exact (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp hb)
  · have hdvd : ((a : ℚ) / (b : ℚ)).den ∣ b := by
      have hq : (a : ℚ) / (b : ℚ) = Rat.divInt a b := by
        simp [Rat.divInt_eq_div]
      rw [hq]
      exact Int.natCast_dvd_natCast.mp (Rat.den_dvd a b)
    exact (Nat.Prime.coprime_iff_not_dvd Fact.out).mp (hb.coprime_dvd_left hdvd).symm

private lemma pInt_div_of_coprime {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x)
    {b : ℕ} (hb : b.Coprime p) : pInt p (x / b) := by
  rw [div_eq_mul_one_div]
  exact pInt_mul hx (by simpa using pInt_coprime_div 1 hb)

private lemma pDvd_zero_iff {p : ℕ} [Fact p.Prime] (x : ℚ) : pDvd p 0 x ↔ pInt p x := by
  simp [pDvd]

private lemma pDvd_mono {p e₁ e₂ : ℕ} [Fact p.Prime] {x : ℚ} (h : e₁ ≤ e₂)
    (hx : pDvd p e₂ x) : pDvd p e₁ x := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd at hx ⊢
  have heq : x / (p : ℚ) ^ e₁ = (x / (p : ℚ) ^ e₂) * (p : ℚ) ^ (e₂ - e₁) := by
    rw [div_mul_eq_mul_div, div_eq_div_iff (pow_ne_zero e₁ hp_ne) (pow_ne_zero e₂ hp_ne),
      mul_assoc, ← pow_add, Nat.sub_add_cancel h]
  rw [heq]
  exact pInt_mul hx (pInt_pow (pInt_nat p p) _)

private lemma pDvd_add {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pDvd p e y) : pDvd p e (x + y) := by
  unfold pDvd at hx hy ⊢
  rw [add_div]
  exact pInt_add hx hy

private lemma pDvd_sub {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pDvd p e y) : pDvd p e (x - y) := by
  unfold pDvd at hx hy ⊢
  rw [sub_div]
  exact pInt_sub hx hy

private lemma pDvd_sum {p e : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, pDvd p e (f i)) : pDvd p e (∑ i ∈ s, f i) := by
  unfold pDvd at hf ⊢
  rw [sum_div]
  exact pInt_sum s _ hf

private lemma pDvd_mul {p e₁ e₂ : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e₁ x) (hy : pDvd p e₂ y) : pDvd p (e₁ + e₂) (x * y) := by
  unfold pDvd at hx hy ⊢
  rw [pow_add, ← div_mul_div_comm]
  exact pInt_mul hx hy

private lemma pDvd_mul_left {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pInt p x) (hy : pDvd p e y) : pDvd p e (x * y) := by
  simpa using pDvd_mul ((pDvd_zero_iff x).mpr hx) hy

private lemma pDvd_mul_right {p e : ℕ} [Fact p.Prime] {x y : ℚ}
    (hx : pDvd p e x) (hy : pInt p y) : pDvd p e (x * y) := by
  simpa using pDvd_mul hx ((pDvd_zero_iff y).mpr hy)

private lemma pDvd_pow_nat {p e : ℕ} [Fact p.Prime] (k : ℕ) (hk : e ≤ k) :
    pDvd p e ((p : ℚ) ^ k) := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd
  have heq : (p : ℚ) ^ k / (p : ℚ) ^ e = (p : ℚ) ^ (k - e) := by
    rw [div_eq_iff (pow_ne_zero e hp_ne), ← pow_add, Nat.sub_add_cancel hk]
  rw [heq]
  exact pInt_pow (pInt_nat p p) _

private lemma pDvd_int_of_dvd {p e : ℕ} [Fact p.Prime] {z : ℤ} (hz : ((p ^ e : ℕ) : ℤ) ∣ z) :
    pDvd p e (z : ℚ) := by
  obtain ⟨q, rfl⟩ := hz
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd
  push_cast
  rw [mul_div_cancel_left₀ _ (pow_ne_zero e hp_ne)]
  exact pInt_int p q

private lemma pDvd_of_pDvd_div_nat {p e N : ℕ} [Fact p.Prime] {x : ℚ} (hN : N ≠ 0)
    (hx : pDvd p (e + N.factorization p) x) : pDvd p e (x / N) := by
  set a := N.factorization p
  set N' := N / p ^ a
  have hN'_cop : N'.Coprime p := (Nat.coprime_ordCompl Fact.out hN).symm
  have hdecomp : p ^ a * N' = N := Nat.ordProj_mul_ordCompl_eq_self N p
  have heq : (x / (N : ℚ)) / (p : ℚ) ^ e = (x / (p : ℚ) ^ (e + a)) / (N' : ℚ) := by
    rw [← hdecomp]
    push_cast
    rw [pow_add]
    ring
  unfold pDvd at hx ⊢
  rw [heq]
  exact pInt_div_of_coprime hx hN'_cop

private lemma pDvd_mul_cancel_prime {p : ℕ} [Fact p.Prime] {x : ℚ}
    (hx : pDvd p 1 ((p : ℚ) * x)) : pInt p x := by
  have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  unfold pDvd at hx
  simpa [pow_one, mul_div_cancel_left₀ x hp_ne] using hx

private lemma factorization_le_sub_one {p n : ℕ} [Fact p.Prime] (hn : 0 < n) :
    n.factorization p ≤ n - 1 := by
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hpow : p ^ (n.factorization p) ≤ n := Nat.le_of_dvd hn (Nat.ordProj_dvd n p)
  have hlt : n.factorization p < 2 ^ (n.factorization p) := Nat.lt_pow_self (by decide)
  have h2le : 2 ^ (n.factorization p) ≤ p ^ (n.factorization p) :=
    Nat.pow_le_pow_left hp2 _
  omega

private lemma pInt_fermat {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : pInt p x) :
    pDvd p 1 (x ^ p - x) := by
  rw [pInt, Rat.padicValuation_le_one_iff] at hx
  have hden_ne : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr x.den_nz
  have hcop : Nat.Coprime x.den p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr hx |>.symm
  have hx_eq : x = (x.num : ℚ) / (x.den : ℚ) := (Rat.num_div_den x).symm
  have hdiff : x ^ p - x =
      ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) / ((x.den ^ p : ℕ) : ℚ) := by
    conv_lhs => rw [hx_eq, div_pow]
    have h1 : (x.den : ℚ) ^ p = (x.den : ℚ) * (x.den : ℚ) ^ (p - 1) := by
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      conv_lhs => rw [show p = 1 + (p - 1) by omega, pow_add, pow_one]
    push_cast
    rw [div_sub_div _ _ (pow_ne_zero p hden_ne) hden_ne, div_eq_div_iff
      (mul_ne_zero (pow_ne_zero p hden_ne) hden_ne) (pow_ne_zero p hden_ne), h1]
    ring
  rw [hdiff]
  have hdvd : ((p : ℕ) : ℤ) ∣ x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    have hden_unit : IsUnit ((x.den : ℕ) : ZMod p) := by
      rw [ZMod.isUnit_iff_coprime]
      exact hcop
    obtain ⟨u, hu⟩ := hden_unit
    have hpow_u : ((x.den : ZMod p) ^ (p - 1)) = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.units_pow_card_sub_one_eq_one, Units.val_one]
    have hnum_pow : (x.num : ZMod p) ^ p = (x.num : ZMod p) := ZMod.pow_card _
    rw [hnum_pow, hpow_u, mul_one, sub_self]
  have h1 : pDvd p 1 ((x.num ^ p - x.num * (x.den : ℤ) ^ (p - 1) : ℤ) : ℚ) :=
    pDvd_int_of_dvd (p := p) (e := 1) (by simpa using hdvd)
  have hcop_pow : (x.den ^ p).Coprime p := hcop.pow_left p
  unfold pDvd at h1 ⊢
  rw [div_right_comm]
  exact pInt_div_of_coprime h1 hcop_pow

/-! ### Bernoulli p-integrality, Voronoi identity, and Dwork congruences for tangent -/

private lemma pInt_prime_mul_bernoulli (p : ℕ) [Fact p.Prime] (i : ℕ) :
    pInt p (p * bernoulli i) := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp [pInt_nat]
  rcases eq_or_ne i 1 with rfl | hi1
  · rw [bernoulli_one]
    by_cases hp2 : p = 2
    · subst hp2; norm_num; exact pInt_int 2 (-1)
    · have hcop : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) Fact.out).mpr (Ne.symm hp2)
      rw [mul_div_assoc', show (p : ℚ) * (-1) = ((-p : ℤ) : ℚ) by push_cast; ring]
      exact pInt_coprime_div (-p) hcop
  rcases Nat.even_or_odd i with ⟨k, hk⟩ | hodd
  · have hi_eq : i = 2 * k := by omega
    subst hi_eq
    have hvs := Bernoulli.vonStaudt_clausen k
    rw [Set.mem_range] at hvs
    obtain ⟨z, hz⟩ := hvs
    have heq : (p : ℚ) * bernoulli (2 * k) = (p : ℚ) * z -
        ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
          (p : ℚ) / (q : ℚ) := by
      have hz' : bernoulli (2 * k) = z -
          ∑ q ∈ (range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k),
            (1 : ℚ) / q := eq_sub_of_add_eq hz.symm
      rw [hz', mul_sub, mul_sum]
      congr 1
      refine sum_congr rfl fun q _ => ?_
      ring
    rw [heq]
    refine pInt_sub (pInt_mul (pInt_nat p p) (pInt_int p z)) (pInt_sum _ _ fun q hq => ?_)
    rw [mem_filter] at hq
    have hq_prime : q.Prime := hq.2.1
    by_cases hqp : q = p
    · subst hqp
      have hp_ne : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
      rw [div_self hp_ne]
      exact pInt_one q
    · have hcop : q.Coprime p := (Nat.coprime_primes hq_prime Fact.out).mpr hqp
      exact pInt_coprime_div p hcop
  · have hlt : 1 < i := by omega
    rw [bernoulli_eq_zero_of_odd hodd hlt, mul_zero]
    exact pInt_zero p

private lemma tangent_pDvd_two (n : ℕ) (hn : 0 < n) :
    pDvd 2 (n - 1) (tangent n) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  unfold tangent
  have h2b : pInt 2 (2 * bernoulli (2 * n)) := pInt_prime_mul_bernoulli 2 (2 * n)
  have hfac : n.factorization 2 ≤ n - 1 := factorization_le_sub_one hn
  have hpow_dvd : pDvd 2 ((n - 1) + n.factorization 2) ((2 : ℚ) ^ (2 * n - 2)) :=
    pDvd_pow_nat (p := 2) (2 * n - 2) (by omega)
  have hdiv_n : pDvd 2 (n - 1) ((2 : ℚ) ^ (2 * n - 2) / (n : ℚ)) :=
    pDvd_of_pDvd_div_nat (Nat.ne_of_gt hn) hpow_dvd
  have h_eq : (-1 : ℚ) ^ (n + 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n) =
      (-1 : ℚ) ^ (n + 1) * (2 ^ (2 * n) - 1) * ((2 : ℚ) ^ (2 * n - 2) / n) *
        (2 * bernoulli (2 * n)) := by
    have hn_ne : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have h2n : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n - 2) * 2 * 2 := by
      conv_lhs => rw [show 2 * n = (2 * n - 2) + 1 + 1 by omega, pow_add, pow_add, pow_one]
    rw [h2n]
    field_simp [hn_ne]
  rw [h_eq]
  refine pDvd_mul_right ?_ h2b
  refine pDvd_mul_left (pInt_mul (pInt_pow (pInt_int 2 (-1)) _)
    (pInt_sub (pInt_pow (pInt_nat 2 2) _) (pInt_one 2))) hdiv_n

private lemma tangent_dwork_two (m k : ℕ) (hm : 1 ≤ m) (hk : 1 ≤ k) :
    pDvd 2 (k.factorization 2 + 1) (tangent (2 * k + m) - tangent (k + m)) := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hfac_k : k.factorization 2 + 1 ≤ k := by
    have := factorization_le_sub_one (p := 2) hk
    omega
  have h1 := pDvd_mono (by omega : k.factorization 2 + 1 ≤ 2 * k + m - 1)
    (tangent_pDvd_two (2 * k + m) (by omega))
  have h2 := pDvd_mono (by omega : k.factorization 2 + 1 ≤ k + m - 1)
    (tangent_pDvd_two (k + m) (by omega))
  exact pDvd_sub h1 h2

private lemma sum_range_double_mod_eq {N r : ℕ} (hodd : Odd N) :
    (∑ j ∈ range N, (j : ℚ) ^ r) = ∑ j ∈ range N, (((2 * j) % N : ℕ) : ℚ) ^ r := by
  have hN_pos : 0 < N := hodd.pos
  obtain ⟨t, ht⟩ := hodd
  symm
  refine Finset.sum_bij' (fun j _ => (2 * j) % N) (fun u _ => ((t + 1) * u) % N)
    (fun j _ => mem_range.mpr (Nat.mod_lt _ hN_pos))
    (fun u _ => mem_range.mpr (Nat.mod_lt _ hN_pos))
    (fun j hj => ?_) (fun u hu => ?_) (fun _ _ => rfl)
  · have hj' : j < N := mem_range.mp hj
    rw [Nat.mul_mod_mod]
    have hmul : (t + 1) * (2 * j) = (2 * t + 1) * j + j := by ring
    rw [← ht] at hmul
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hj']
  · have hu' : u < N := mem_range.mp hu
    rw [Nat.mul_mod_mod]
    have hmul : 2 * ((t + 1) * u) = (2 * t + 1) * u + u := by ring
    rw [← ht] at hmul
    rw [hmul, Nat.mul_add_mod, Nat.mod_eq_of_lt hu']

private lemma voronoi_bernoulli_cong {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (n e M : ℕ) (hn : 0 < n) (hM : e + 4 * n + 1 ≤ M) :
    pDvd p e ((2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n) -
      ∑ u ∈ (range (p ^ M)).filter Odd, (u : ℚ) ^ (2 * n - 1)) := by
  set r := 2 * n
  set N := p ^ M
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hN_odd : Odd N := hp_odd.pow
  have hN_pos : 0 < N := hN_odd.pos
  have hN_ne : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos)
  have hr_pos : 0 < r := by omega
  have hr_ne : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hr_pos)
  -- Step 1: Faulhaber approximation
  have hfaul : pDvd p e
      ((2 ^ r - 1) * ((∑ j ∈ range N, (j : ℚ) ^ r) / N - bernoulli r) / r) := by
    have hsum_eq : (∑ j ∈ range N, (j : ℚ) ^ r) / N - bernoulli r =
        ∑ i ∈ range r, bernoulli i * ((r + 1).choose i) * (N : ℚ) ^ (r - i) / (r + 1) := by
      rw [sum_range_pow N r, sum_range_succ, Nat.choose_succ_self_right,
        show r + 1 - r = 1 by omega, pow_one, add_div]
      have hr1_ne : (r + 1 : ℚ) ≠ 0 := by positivity
      have hlast : bernoulli r * (r + 1 : ℚ) * (N : ℚ) / (r + 1) / (N : ℚ) = bernoulli r := by
        field_simp [hN_ne, hr1_ne]
      have hlast' : bernoulli r * ↑(r + 1) * ↑N / (↑r + 1) / ↑N = bernoulli r := by
        push_cast; exact hlast
      rw [hlast', add_sub_cancel_right, sum_div]
      refine sum_congr rfl fun i hi => ?_
      have hi_lt : i < r := mem_range.mp hi
      have hpow : (N : ℚ) ^ (r + 1 - i) = (N : ℚ) ^ (r - i) * N := by
        conv_lhs => rw [show r + 1 - i = (r - i) + 1 by omega, pow_succ]
      rw [hpow]
      field_simp [hN_ne]
    rw [hsum_eq, mul_sum, sum_div]
    refine pDvd_sum _ _ fun i hi => ?_
    have hi_lt : i < r := mem_range.mp hi
    have hterm_eq : (2 ^ r - 1 : ℚ) * (bernoulli i * ((r + 1).choose i) * (N : ℚ) ^ (r - i) /
        (r + 1)) / r =
        ((2 ^ r - 1) * (p * bernoulli i) * ((r + 1).choose i)) *
          (((p : ℚ) ^ (M * (r - i) - 1)) / ((r * (r + 1) : ℕ) : ℚ)) := by
      have hp_ne : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
      have hpow : (N : ℚ) ^ (r - i) = (p : ℚ) ^ (M * (r - i) - 1) * p := by
        have h1 : 1 ≤ M * (r - i) := Nat.mul_pos (by omega) (by omega)
        rw [show (N : ℚ) = (p : ℚ) ^ M by push_cast [N]; rfl, ← pow_mul]
        conv_lhs => rw [show M * (r - i) = (M * (r - i) - 1) + 1 by omega, pow_add, pow_one]
      rw [hpow]
      push_cast
      field_simp [hp_ne, hr_ne]
    rw [hterm_eq]
    refine pDvd_mul_left ?_ ?_
    · exact pInt_mul (pInt_mul (pInt_sub (pInt_pow (pInt_nat p 2) _) (pInt_one p))
        (pInt_prime_mul_bernoulli p i)) (pInt_nat p _)
    · have hfac_rr1 : (r * (r + 1)).factorization p ≤ 2 * r := by
        have h1 := factorization_le_sub_one (p := p) hr_pos
        have h2 := factorization_le_sub_one (p := p) (by omega : 0 < r + 1)
        rw [Nat.factorization_mul (Nat.ne_of_gt hr_pos) (by omega), Finsupp.add_apply]
        omega
      have hpow_le : e + (r * (r + 1)).factorization p ≤ M * (r - i) - 1 := by
        have h1 : M ≤ M * (r - i) := Nat.le_mul_of_pos_right M (by omega)
        omega
      exact pDvd_of_pDvd_div_nat (by positivity) (pDvd_pow_nat (p := p) _ hpow_le)
  -- Step 2: Voronoi decomposition of `(2^r - 1) * ∑ j^r`
  have hvor_sum : (2 ^ r - 1 : ℚ) * (∑ j ∈ range N, (j : ℚ) ^ r) / (r * N) -
      ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1) =
      ∑ j ∈ (range N).filter (fun j => N < 2 * j),
        ∑ t ∈ Icc 2 r, ((r.choose t : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - t) *
          (N : ℚ) ^ (t - 1)) / r := by
    have hLHS : (2 ^ r - 1 : ℚ) * (∑ j ∈ range N, (j : ℚ) ^ r) =
        ∑ j ∈ range N, ((2 * j : ℚ) ^ r - (((2 * j) % N : ℕ) : ℚ) ^ r) := by
      rw [sub_mul, one_mul, mul_sum]
      conv_lhs => arg 2; rw [sum_range_double_mod_eq hN_odd]
      rw [← sum_sub_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [mul_pow]
    have hsplit : (∑ j ∈ range N, ((2 * j : ℚ) ^ r - (((2 * j) % N : ℕ) : ℚ) ^ r)) =
        ∑ j ∈ (range N).filter (fun j => N < 2 * j),
          ((2 * j : ℚ) ^ r - ((2 * j - N : ℕ) : ℚ) ^ r) := by
      rw [← sum_filter_add_sum_filter_not (range N) (fun j => N < 2 * j)]
      have hzero : (∑ j ∈ (range N).filter (fun j => ¬ N < 2 * j),
          ((2 * j : ℚ) ^ r - (((2 * j) % N : ℕ) : ℚ) ^ r)) = 0 := by
        refine sum_eq_zero fun j hj => ?_
        rw [mem_filter] at hj
        have h2j : 2 * j < N := by
          have : 2 * j ≠ N := by
            intro heq
            rcases hN_odd with ⟨t, ht⟩
            omega
          omega
        rw [Nat.mod_eq_of_lt h2j]
        push_cast
        ring
      rw [hzero, add_zero]
      refine sum_congr rfl fun j hj => ?_
      rw [mem_filter, mem_range] at hj
      have hmod : (2 * j) % N = 2 * j - N := by
        have hlt : 2 * j - N < N := by omega
        conv_lhs => rw [show 2 * j = N + (2 * j - N) by omega, Nat.add_mod_left,
          Nat.mod_eq_of_lt hlt]
      rw [hmod]
    have hbin : ∀ j ∈ (range N).filter (fun j => N < 2 * j),
        (2 * j : ℚ) ^ r - ((2 * j - N : ℕ) : ℚ) ^ r =
          (r : ℚ) * (N : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - 1) +
            ∑ t ∈ Icc 2 r, (r.choose t : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - t) *
              (N : ℚ) ^ t := by
      intro j hj
      rw [mem_filter] at hj
      have h2j_eq : (2 * j : ℚ) = (N : ℚ) + ((2 * j - N : ℕ) : ℚ) := by
        have hle : N ≤ 2 * j := le_of_lt hj.2
        norm_cast; omega
      rw [h2j_eq, add_pow]
      rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < r + 1),
        sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 1)]
      simp only [Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
        Nat.choose_one_right, pow_one, show Ico (1 + 1) (r + 1) = Icc 2 r from by ext x; simp]
      have hsub_eq : (∑ t ∈ Icc 2 r, (N : ℚ) ^ t * ((2 * j - N : ℕ) : ℚ) ^ (r - t) *
          (r.choose t : ℚ)) =
          ∑ t ∈ Icc 2 r, (r.choose t : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - t) * (N : ℚ) ^ t := by
        refine sum_congr rfl fun t _ => by ring
      rw [hsub_eq]
      ring
    have hbij : (∑ j ∈ (range N).filter (fun j => N < 2 * j),
          ((2 * j - N : ℕ) : ℚ) ^ (r - 1)) =
        ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1) := by
      refine Finset.sum_bij' (fun j _ => 2 * j - N) (fun u _ => (u + N) / 2)
        (fun j hj => ?_) (fun u hu => ?_) (fun j hj => ?_) (fun u hu => ?_) (fun _ _ => rfl)
      · rw [mem_filter, mem_range] at hj ⊢
        refine ⟨by omega, ?_⟩
        rcases hN_odd with ⟨t, ht⟩
        refine ⟨j - t - 1, by omega⟩
      · rw [mem_filter, mem_range] at hu ⊢
        rcases hN_odd with ⟨t, ht⟩
        rcases hu.2 with ⟨s, hs⟩
        refine ⟨by omega, by omega⟩
      · rw [mem_filter, mem_range] at hj
        omega
      · rw [mem_filter, mem_range] at hu
        rcases hN_odd with ⟨t, ht⟩
        rcases hu.2 with ⟨s, hs⟩
        omega
    rw [hLHS, hsplit]
    have hcongr := sum_congr rfl hbin
    rw [hcongr, sum_add_distrib, add_div]
    have hfirst : (∑ j ∈ (range N).filter (fun j => N < 2 * j),
        (r : ℚ) * (N : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - 1)) / ((r : ℚ) * N) =
        ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1) := by
      rw [← mul_sum, mul_div_cancel_left₀ _ (mul_ne_zero hr_ne hN_ne), hbij]
    rw [hfirst, add_sub_cancel_left, sum_div]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div]
    refine sum_congr rfl fun t ht => ?_
    rw [mem_Icc] at ht
    have hpow : (N : ℚ) ^ t = (N : ℚ) ^ (t - 1) * N := by
      conv_lhs => rw [show t = (t - 1) + 1 by omega, pow_succ]
    rw [hpow]
    field_simp [hr_ne, hN_ne]
  have hvor_dvd : pDvd p e ((2 ^ r - 1 : ℚ) * (∑ j ∈ range N, (j : ℚ) ^ r) / (r * N) -
      ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1)) := by
    rw [hvor_sum]
    refine pDvd_sum _ _ fun j _ => pDvd_sum _ _ fun t ht => ?_
    rw [mem_Icc] at ht
    have hterm_eq : (r.choose t : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - t) * (N : ℚ) ^ (t - 1) / r =
        ((r.choose t : ℚ) * ((2 * j - N : ℕ) : ℚ) ^ (r - t)) *
          ((p : ℚ) ^ (M * (t - 1)) / (r : ℚ)) := by
      rw [show (N : ℚ) = (p : ℚ) ^ M by push_cast [N]; rfl, ← pow_mul]
      ring
    rw [hterm_eq]
    refine pDvd_mul_left (pInt_mul (pInt_nat p _) (pInt_pow (pInt_nat p _) _)) ?_
    have hfac_r : r.factorization p ≤ r := le_trans (factorization_le_sub_one hr_pos) (by omega)
    have hpow_le : e + r.factorization p ≤ M * (t - 1) := by
      have h1 : M ≤ M * (t - 1) := Nat.le_mul_of_pos_right M (by omega)
      omega
    exact pDvd_of_pDvd_div_nat (Nat.ne_of_gt hr_pos) (pDvd_pow_nat (p := p) _ hpow_le)
  have hcombine : (2 ^ r - 1 : ℚ) * bernoulli r / r -
      ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1) =
      ((2 ^ r - 1 : ℚ) * (∑ j ∈ range N, (j : ℚ) ^ r) / (r * N) -
        ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (r - 1)) -
      (2 ^ r - 1 : ℚ) * ((∑ j ∈ range N, (j : ℚ) ^ r) / N - bernoulli r) / r := by
    field_simp [hN_ne, hr_ne]
    ring
  have hrc : (r : ℚ) = 2 * n := by dsimp [r]; push_cast; rfl
  rw [← hrc, hcombine]
  exact pDvd_sub hvor_dvd hfaul

private lemma tangent_pInt_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) (hn : 0 < n) :
    pInt p (tangent n) := by
  rw [← pDvd_zero_iff]
  have hvor := voronoi_bernoulli_cong (p := p) hp2 n 0 (4 * n + 1) hn (by omega)
  have hsum_int : pDvd p 0
      (∑ u ∈ (range (p ^ (4 * n + 1))).filter Odd, (u : ℚ) ^ (2 * n - 1)) := by
    rw [pDvd_zero_iff]
    exact pInt_sum _ _ fun u _ => pInt_pow (pInt_nat p u) _
  have hquot : pDvd p 0 ((2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n)) := by
    have := pDvd_add hvor hsum_int
    simpa using this
  unfold tangent
  rw [show (-1 : ℚ) ^ (n + 1) * 2 ^ (2 * n) * (2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n) =
      ((-1 : ℚ) ^ (n + 1) * 2 ^ (2 * n)) * ((2 ^ (2 * n) - 1) * bernoulli (2 * n) / (2 * n))
      by ring]
  exact pDvd_mul_left (pInt_mul (pInt_pow (pInt_int p (-1)) _) (pInt_pow (pInt_nat p 2) _)) hquot

private lemma tangent_int (n : ℕ) (hn : 0 < n) : ∃ z : ℤ, tangent n = z := by
  refine ⟨(tangent n).num, (Rat.coe_int_num_of_den_eq_one ?_).symm⟩
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact p.Prime := ⟨hp⟩
  have hp_int : pInt p (tangent n) := by
    by_cases hp2 : p = 2
    · subst hp2
      exact (pDvd_zero_iff _).mp (pDvd_mono (Nat.zero_le _) (tangent_pDvd_two n hn))
    · exact tangent_pInt_odd hp2 n hn
  rw [pInt, Rat.padicValuation_le_one_iff] at hp_int
  exact hp_int hdvd

private lemma coprime_pow_sub_pow_dvd {p e a x y : ℕ} [Fact p.Prime]
    (ha : a.Coprime p) (hdvd : (p - 1) * p ^ (e - 1) ∣ y) :
    ((p ^ e : ℕ) : ℤ) ∣ ((a : ℤ) ^ (x + y) - (a : ℤ) ^ x) := by
  by_cases he0 : e = 0
  · subst he0; simp
  have ha_pos : 0 < a := by
    by_contra ha0
    have ha_eq : a = 0 := by omega
    subst ha_eq
    exact (Fact.out : p.Prime).ne_one ((Nat.coprime_zero_left p).mp ha)
  have htot : Nat.totient (p ^ e) = p ^ (e - 1) * (p - 1) :=
    Nat.totient_prime_pow (Fact.out : p.Prime) (Nat.pos_of_ne_zero he0)
  have hy' : Nat.totient (p ^ e) ∣ y := by
    rw [htot, mul_comm]
    exact hdvd
  obtain ⟨q, hq⟩ := hy'
  have hmod : a ^ (p ^ e).totient ≡ 1 [MOD p ^ e] :=
    Nat.ModEq.pow_totient (ha.pow_right e)
  have hmod_y : a ^ y ≡ 1 [MOD p ^ e] := by
    rw [hq, pow_mul]
    simpa using hmod.pow q
  have hdvd_y : p ^ e ∣ a ^ y - 1 :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow y a ha_pos)).mp hmod_y.symm
  have hdvd_yz : ((p ^ e : ℕ) : ℤ) ∣ ((a ^ y - 1 : ℕ) : ℤ) := Int.natCast_dvd_natCast.mpr hdvd_y
  have hrew : (a : ℤ) ^ (x + y) - (a : ℤ) ^ x = (a : ℤ) ^ x * (((a ^ y - 1 : ℕ) : ℤ)) := by
    have h1 : 1 ≤ a ^ y := Nat.one_le_pow y a ha_pos
    zify [h1]
    rw [pow_add]
    ring
  rw [hrew]
  exact dvd_mul_of_dvd_right hdvd_yz _

private lemma tangent_dwork_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m k : ℕ)
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    pDvd p (k.factorization p + 1) (tangent (p * k + m) - tangent (k + m)) := by
  set e := k.factorization p + 1
  set M := e + 4 * (p * k + m) + 1
  set N := p ^ M
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp2
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hle_pk : k + m ≤ p * k + m := Nat.add_le_add_right (Nat.le_mul_of_pos_left k hp_pos) m
  have h1 := voronoi_bernoulli_cong (p := p) hp2 (p * k + m) e M (by omega) (by omega)
  have h2 := voronoi_bernoulli_cong (p := p) hp2 (k + m) e M (by omega) (by omega)
  set S₁ := ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (2 * (p * k + m) - 1)
  set S₂ := ∑ u ∈ (range N).filter Odd, (u : ℚ) ^ (2 * (k + m) - 1)
  set c₁ := (-1 : ℚ) ^ (p * k + m + 1) * 2 ^ (2 * (p * k + m))
  set c₂ := (-1 : ℚ) ^ (k + m + 1) * 2 ^ (2 * (k + m))
  have hc_sign : (-1 : ℚ) ^ (p * k + m + 1) = (-1 : ℚ) ^ (k + m + 1) := by
    have hp_mod : p % 2 = 1 := Nat.odd_iff.mp hp_odd
    have hpar : (p * k + m + 1) % 2 = (k + m + 1) % 2 := by
      simp [Nat.add_mod, Nat.mul_mod, hp_mod]
    rw [neg_one_pow_eq_ite, neg_one_pow_eq_ite]
    simp [Nat.even_iff, hpar]
  have hdvd_k : (p - 1) * p ^ (e - 1) ∣ 2 * (p - 1) * k := by
    have hpk : p ^ (e - 1) ∣ k := Nat.ordProj_dvd k p
    obtain ⟨q, hq⟩ := hpk
    refine ⟨2 * q, ?_⟩
    calc 2 * (p - 1) * k = 2 * (p - 1) * (p ^ (e - 1) * q) := by rw [hq]
      _ = (p - 1) * p ^ (e - 1) * (2 * q) := by ring
  have h2_cop : Nat.Coprime 2 p := (Nat.coprime_primes (by decide) Fact.out).mpr (Ne.symm hp2)
  have hc_diff : pDvd p e (c₁ - c₂) := by
    have h2_exp : 2 * (p * k + m) = 2 * (k + m) + 2 * (p - 1) * k := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      zify [hp1]; ring
    have hdvd_2 : ((p ^ e : ℕ) : ℤ) ∣
        ((2 : ℤ) ^ (2 * (p * k + m)) - (2 : ℤ) ^ (2 * (k + m))) := by
      rw [h2_exp]
      exact coprime_pow_sub_pow_dvd h2_cop hdvd_k
    have hrew : c₁ - c₂ = (-1 : ℚ) ^ (k + m + 1) *
        (((2 : ℤ) ^ (2 * (p * k + m)) - (2 : ℤ) ^ (2 * (k + m)) : ℤ) : ℚ) := by
      dsimp [c₁, c₂]
      rw [hc_sign]
      push_cast
      ring
    rw [hrew]
    exact pDvd_mul_left (pInt_pow (pInt_int p (-1)) _) (pDvd_int_of_dvd hdvd_2)
  have hS_diff : pDvd p e (S₁ - S₂) := by
    dsimp [S₁, S₂]
    rw [← sum_sub_distrib]
    refine pDvd_sum _ _ fun u _ => ?_
    by_cases hpu : p ∣ u
    · obtain ⟨q, rfl⟩ := hpu
      have he1 : e ≤ 2 * (k + m) - 1 := by
        have := factorization_le_sub_one (p := p) hk
        omega
      have he2 : e ≤ 2 * (p * k + m) - 1 := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
        have : k ≤ p * k := Nat.le_mul_of_pos_left k hp1
        omega
      have h_u1 : pDvd p e (((p * q : ℕ) : ℚ) ^ (2 * (p * k + m) - 1)) := by
        push_cast
        rw [mul_pow]
        exact pDvd_mul_right (pDvd_pow_nat _ he2) (pInt_pow (pInt_nat p q) _)
      have h_u2 : pDvd p e (((p * q : ℕ) : ℚ) ^ (2 * (k + m) - 1)) := by
        push_cast
        rw [mul_pow]
        exact pDvd_mul_right (pDvd_pow_nat _ he1) (pInt_pow (pInt_nat p q) _)
      exact pDvd_sub h_u1 h_u2
    · have hucop : u.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpu).symm
      have hu_exp : 2 * (p * k + m) - 1 = (2 * (k + m) - 1) + 2 * (p - 1) * k := by
        have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
        zify [hp1, show 1 ≤ 2 * (k + m) by omega, show 1 ≤ 2 * (p * k + m) by omega]
        ring
      have hdvd_u : ((p ^ e : ℕ) : ℤ) ∣
          ((u : ℤ) ^ (2 * (p * k + m) - 1) - (u : ℤ) ^ (2 * (k + m) - 1)) := by
        rw [hu_exp]
        exact coprime_pow_sub_pow_dvd hucop hdvd_k
      exact_mod_cast pDvd_int_of_dvd hdvd_u
  have hT1 : pDvd p e (tangent (p * k + m) - c₁ * S₁) := by
    have heq : tangent (p * k + m) - c₁ * S₁ = c₁ *
        ((2 ^ (2 * (p * k + m)) - 1) * bernoulli (2 * (p * k + m)) / (2 * ↑(p * k + m)) - S₁) := by
      unfold tangent
      dsimp [c₁, S₁]
      ring
    rw [heq]
    exact pDvd_mul_left (pInt_mul (pInt_pow (pInt_int p (-1)) _) (pInt_pow (pInt_nat p 2) _)) h1
  have hT2 : pDvd p e (tangent (k + m) - c₂ * S₂) := by
    have heq : tangent (k + m) - c₂ * S₂ = c₂ *
        ((2 ^ (2 * (k + m)) - 1) * bernoulli (2 * (k + m)) / (2 * ↑(k + m)) - S₂) := by
      unfold tangent
      dsimp [c₂, S₂]
      ring
    rw [heq]
    exact pDvd_mul_left (pInt_mul (pInt_pow (pInt_int p (-1)) _) (pInt_pow (pInt_nat p 2) _)) h2
  have hcS : pDvd p e (c₁ * S₁ - c₂ * S₂) := by
    have heq : c₁ * S₁ - c₂ * S₂ = (c₁ - c₂) * S₁ + c₂ * (S₁ - S₂) := by ring
    rw [heq]
    have hS1_int : pInt p S₁ := pInt_sum _ _ fun u _ => pInt_pow (pInt_nat p u) _
    have hc2_int : pInt p c₂ :=
      pInt_mul (pInt_pow (pInt_int p (-1)) _) (pInt_pow (pInt_nat p 2) _)
    exact pDvd_add (pDvd_mul_right hc_diff hS1_int) (pDvd_mul_left hc2_int hS_diff)
  have hfinal : tangent (p * k + m) - tangent (k + m) =
      (tangent (p * k + m) - c₁ * S₁) + (c₁ * S₁ - c₂ * S₂) - (tangent (k + m) - c₂ * S₂) := by
    ring
  rw [hfinal]
  exact pDvd_sub (pDvd_add hT1 hcS) hT2

/-! ### Dwork's lemma via formal power series ODEs -/

private lemma coeff_X_mul_derivative (f : PowerSeries ℚ) (n : ℕ) :
    coeff n (X * derivative ℚ f) = (n : ℚ) * coeff n f := by
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ n =>
      rw [coeff_succ_X_mul, coeff_derivative]
      push_cast
      ring

private lemma ode_unique {Y₁ Y₂ H : PowerSeries ℚ} (hc : constantCoeff Y₁ = constantCoeff Y₂)
    (hH0 : constantCoeff H = 0)
    (h1 : X * derivative ℚ Y₁ = Y₁ * H) (h2 : X * derivative ℚ Y₂ = Y₂ * H) :
    Y₁ = Y₂ := by
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simpa [coeff_zero_eq_constantCoeff] using hc
      | succ n =>
          have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
          have he1 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₁ = coeff (n + 1) (Y₁ * H) := by
            rw [← coeff_X_mul_derivative, h1]
          have he2 : ((n + 1 : ℕ) : ℚ) * coeff (n + 1) Y₂ = coeff (n + 1) (Y₂ * H) := by
            rw [← coeff_X_mul_derivative, h2]
          have hmul_eq : coeff (n + 1) (Y₁ * H) = coeff (n + 1) (Y₂ * H) := by
            rw [coeff_mul, coeff_mul]
            refine sum_congr rfl fun ij hij => ?_
            rw [HasAntidiagonal.mem_antidiagonal] at hij
            cases hij_snd : ij.2 with
            | zero =>
                have hH0' : coeff 0 H = 0 := by simpa [coeff_zero_eq_constantCoeff] using hH0
                simp [hH0']
            | succ k =>
                have hi_lt : ij.1 < n + 1 := by omega
                rw [ih ij.1 hi_lt]
          rw [hmul_eq, ← he2] at he1
          exact mul_left_cancel₀ hn_ne he1

private lemma pInt_coeff_mul {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (hB : ∀ n, pInt p (coeff n B)) (n : ℕ) :
    pInt p (coeff n (A * B)) := by
  rw [coeff_mul]
  exact pInt_sum _ _ fun ij _ => pInt_mul (hA ij.1) (hB ij.2)

private lemma pInt_coeff_pow {p : ℕ} [Fact p.Prime] {A : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (k n : ℕ) :
    pInt p (coeff n (A ^ k)) := by
  induction k generalizing n with
  | zero =>
      rw [pow_zero, coeff_one]
      split_ifs <;> [exact pInt_one p; exact pInt_zero p]
  | succ k ih =>
      rw [pow_succ]
      exact pInt_coeff_mul ih hA n

private lemma pDvd_coeff_pow_add_sub {p : ℕ} [Fact p.Prime] {A B : PowerSeries ℚ}
    (hA : ∀ n, pInt p (coeff n A)) (hB : ∀ n, pInt p (coeff n B)) (n : ℕ) :
    pDvd p 1 (coeff n ((A + B) ^ p - A ^ p - B ^ p)) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  have hexp : (A + B) ^ p - A ^ p - B ^ p =
      ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) := by
    rw [add_pow]
    rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1), sum_Ico_succ_top hp_pos]
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero,
      Nat.choose_self, Nat.sub_self, mul_one,
      show Ico 1 p = Ioo 0 p from by ext x; simp only [mem_Ico, mem_Ioo]; omega]
    have hsmul : ∑ k ∈ Ioo 0 p, A ^ k * B ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ) =
        ∑ k ∈ Ioo 0 p, (p.choose k) • (A ^ k * B ^ (p - k)) :=
      sum_congr rfl fun k _ => by rw [mul_comm, nsmul_eq_mul]
    rw [← hsmul]
    ring
  rw [hexp, map_sum]
  refine pDvd_sum _ _ fun k hk => ?_
  rw [mem_Ioo] at hk
  have hdvd_ch : p ∣ p.choose k := (Fact.out : p.Prime).dvd_choose_self hk.1.ne' hk.2
  rw [map_nsmul, nsmul_eq_mul]
  exact pDvd_mul (pDvd_int_of_dvd (by simpa using Int.natCast_dvd_natCast.mpr hdvd_ch))
    ((pDvd_zero_iff _).mpr (pInt_coeff_mul (pInt_coeff_pow hA k) (pInt_coeff_pow hB (p - k)) n))

private noncomputable def truncPS (n : ℕ) (E : PowerSeries ℚ) : PowerSeries ℚ :=
  ∑ j ∈ range n, C (coeff j E) * X ^ j

private lemma constantCoeff_truncPS {n : ℕ} (hn : 0 < n) (E : PowerSeries ℚ) :
    constantCoeff (truncPS n E) = constantCoeff E := by
  unfold truncPS
  rw [map_sum]
  rw [← Finset.add_sum_erase _ _ (mem_range.mpr hn)]
  have h0 : constantCoeff (C (coeff 0 E) * X ^ 0) = constantCoeff E := by
    simp [coeff_zero_eq_constantCoeff]
  have hrest : ∑ j ∈ (range n).erase 0, constantCoeff (C (coeff j E) * X ^ j) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [mem_erase] at hj
    simp [hj.1]
  rw [h0, hrest, add_zero]

private lemma coeff_truncPS {n k : ℕ} (E : PowerSeries ℚ) :
    coeff k (truncPS n E) = if k < n then coeff k E else 0 := by
  unfold truncPS
  rw [map_sum]
  simp_rw [coeff_C_mul_X_pow]
  by_cases hk : k < n
  · rw [if_pos hk, sum_eq_single k]
    · simp
    · intro j _ hjk; simp [hjk.symm]
    · intro h; exact False.elim (h (mem_range.mpr hk))
  · rw [if_neg hk]
    refine sum_eq_zero fun j hj => ?_
    rw [mem_range] at hj
    rw [if_neg (by omega)]

private lemma pDvd_coeff_truncPS_pow {p : ℕ} [Fact p.Prime] (E : PowerSeries ℚ) (n : ℕ)
    (hE : ∀ j < n, pInt p (coeff j E)) :
    ∀ m, pDvd p 1 (coeff m ((truncPS n E) ^ p -
      ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j))) := by
  induction n with
  | zero =>
      intro m
      simp only [truncPS, range_zero, sum_empty, zero_pow (Fact.out : p.Prime).ne_zero,
        sub_zero, map_zero]
      unfold pDvd
      simp [pInt_zero]
  | succ n ih =>
      intro m
      have ih' := ih (fun j hj => hE j (by omega))
      have htrunc : truncPS (n + 1) E = truncPS n E + C (coeff n E) * X ^ n := by
        unfold truncPS
        rw [sum_range_succ]
      have hsum_frob : ∑ j ∈ range (n + 1), C (coeff j E ^ p) * X ^ (p * j) =
          (∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) +
            (C (coeff n E) * X ^ n) ^ p := by
        rw [sum_range_succ, mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul, mul_comm n p]
      rw [htrunc, hsum_frob]
      have hsplit : (truncPS n E + C (coeff n E) * X ^ n) ^ p -
          ((∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) + (C (coeff n E) * X ^ n) ^ p) =
          ((truncPS n E + C (coeff n E) * X ^ n) ^ p - (truncPS n E) ^ p -
            (C (coeff n E) * X ^ n) ^ p) +
          ((truncPS n E) ^ p - ∑ j ∈ range n, C (coeff j E ^ p) * X ^ (p * j)) := by
        ring
      rw [hsplit, map_add]
      refine pDvd_add ?_ (ih' m)
      refine pDvd_coeff_pow_add_sub ?_ ?_ m
      · intro k
        rw [coeff_truncPS]
        split_ifs with hk
        · exact hE k (by omega)
        · exact pInt_zero p
      · intro k
        rw [coeff_C_mul_X_pow]
        split_ifs with hk
        · exact hE n (Nat.lt_succ_self n)
        · exact pInt_zero p

private lemma coeff_pow_eq_coeff_truncPS_add {p n : ℕ} [Fact p.Prime] (hn : 0 < n)
    (E : PowerSeries ℚ) (hE0 : constantCoeff E = 1) :
    coeff n (E ^ p) = coeff n ((truncPS n E) ^ p) + (p : ℚ) * coeff n E := by
  let Q := truncPS n E
  let A := Q + C (coeff n E) * X ^ n
  have hdiff_zero : ∀ k ≤ n, coeff k (E - A) = 0 := by
    intro k hk
    rw [map_sub, map_add, coeff_truncPS, coeff_C_mul_X_pow]
    rcases lt_or_eq_of_le hk with hlt | hk_eq
    · rw [if_pos hlt, if_neg (by omega)]; ring
    · subst hk_eq; rw [if_neg (lt_irrefl k), if_pos rfl]; ring
  have hpow_diff : coeff n (E ^ p) = coeff n (A ^ p) := by
    rw [← sub_eq_zero, ← map_sub]
    obtain ⟨W, hW⟩ := sub_dvd_pow_sub_pow E A p
    rw [hW, coeff_mul]
    refine sum_eq_zero fun ij hij => ?_
    rw [HasAntidiagonal.mem_antidiagonal] at hij
    rw [hdiff_zero ij.1 (by omega), zero_mul]
  rw [hpow_diff]
  dsimp [A]
  rw [add_comm Q _, add_pow, map_sum]
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  rw [Finset.range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < p + 1),
    sum_eq_sum_Ico_succ_bot (by omega : 1 < p + 1)]
  have hk0 : coeff n ((C (coeff n E) * X ^ n) ^ 0 * Q ^ (p - 0) * ((p.choose 0 : ℕ) : PowerSeries ℚ)) =
      coeff n (Q ^ p) := by simp
  have hk1 : coeff n ((C (coeff n E) * X ^ n) ^ 1 * Q ^ (p - 1) * ((p.choose 1 : ℕ) : PowerSeries ℚ)) =
      (p : ℚ) * coeff n E := by
    simp only [Nat.choose_one_right, pow_one]
    rw [mul_comm _ (p : PowerSeries ℚ), ← nsmul_eq_mul, map_nsmul, nsmul_eq_mul,
      mul_assoc (C (coeff n E))]
    have hcQ0 : constantCoeff (Q ^ (p - 1)) = 1 := by
      rw [map_pow, constantCoeff_truncPS hn, hE0, one_pow]
    have hmul : coeff n (C (coeff n E) * (X ^ n * Q ^ (p - 1))) = coeff n E := by
      have hxpow : coeff (0 + n) (X ^ n * Q ^ (p - 1)) = coeff 0 (Q ^ (p - 1)) :=
        coeff_X_pow_mul ..
      rw [zero_add] at hxpow
      rw [coeff_C_mul, hxpow, coeff_zero_eq_constantCoeff, hcQ0, mul_one]
    rw [hmul]
  have hrest : ∑ k ∈ Ico 2 (p + 1),
      coeff n ((C (coeff n E) * X ^ n) ^ k * Q ^ (p - k) * ((p.choose k : ℕ) : PowerSeries ℚ)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    rw [mem_Ico] at hk
    rw [mul_pow, ← map_pow (C : ℚ →+* PowerSeries ℚ), ← pow_mul,
      mul_comm _ ((p.choose k : ℕ) : PowerSeries ℚ), ← nsmul_eq_mul,
      map_nsmul, nsmul_eq_mul, coeff_mul]
    have hzero_term : ∀ ij ∈ antidiagonal n,
        coeff ij.1 (C (coeff n E ^ k) * X ^ (n * k)) * coeff ij.2 (Q ^ (p - k)) = 0 := by
      intro ij hij
      rw [HasAntidiagonal.mem_antidiagonal] at hij
      rw [coeff_C_mul_X_pow]
      have hne : ij.1 ≠ n * k := by nlinarith
      rw [if_neg hne, zero_mul]
    rw [sum_eq_zero hzero_term, mul_zero]
  rw [hk0, hk1, hrest, add_zero]

private lemma dwork_lemma {p : ℕ} [Fact p.Prime] {c : ℕ → ℚ} (hc0 : c 0 = 0)
    (hc_int : ∀ n, pInt p (c n))
    (hc_dwork : ∀ k, 1 ≤ k → pDvd p (k.factorization p + 1) (c (p * k) - c k))
    {E : PowerSeries ℚ} (hE0 : constantCoeff E = 1)
    (hODE : X * derivative ℚ E = E * PowerSeries.mk c) :
    ∀ n, pInt p (coeff n E) := by
  set C_ser : PowerSeries ℚ := PowerSeries.mk c
  let g : ℕ → ℚ := fun n =>
    if n = 0 then 0 else if p ∣ n then (c n - c (n / p)) / n else c n / n
  let G_ser : PowerSeries ℚ := PowerSeries.mk g
  have hG_int : ∀ n, pInt p (coeff n G_ser) := by
    intro n
    rw [coeff_mk]
    dsimp [g]
    split_ifs with hn0 hpdvd
    · exact pInt_zero p
    · obtain ⟨k, rfl⟩ := hpdvd
      have hk_pos : 1 ≤ k := by
        by_contra hk0
        have hk_eq : k = 0 := by omega
        subst hk_eq
        exact hn0 (mul_zero p)
      have hp_pos : 0 < p := (Fact.out : p.Prime).pos
      rw [Nat.mul_div_cancel_left k hp_pos]
      have hdvd := hc_dwork k hk_pos
      have hfac : (p * k).factorization p = k.factorization p + 1 := by
        rw [Nat.factorization_mul (Fact.out : p.Prime).ne_zero (by omega),
          Finsupp.add_apply, (Fact.out : p.Prime).factorization_self, add_comm]
      rw [← hfac] at hdvd
      have hpk_ne : p * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp_pos hk_pos)
      have hdvd' : pDvd p (0 + (p * k).factorization p) (c (p * k) - c k) := by
        rw [zero_add]
        exact hdvd
      have h0 := pDvd_of_pDvd_div_nat hpk_ne hdvd'
      rwa [pDvd_zero_iff] at h0
    · have hn_cop : n.Coprime p := ((Fact.out : p.Prime).coprime_iff_not_dvd.mpr hpdvd).symm
      exact pInt_div_of_coprime (hc_int n) hn_cop
  have hG0 : constantCoeff G_ser = 0 := by simp [G_ser, g]
  have hhas : HasSubst ((p : ℚ) • G_ser) :=
    HasSubst.of_constantCoeff_zero (by
      change MvPowerSeries.constantCoeff ((p : ℚ) • G_ser) = 0
      rw [MvPowerSeries.constantCoeff_smul]
      have : MvPowerSeries.constantCoeff G_ser = 0 := hG0
      rw [this, smul_zero])
  let F : PowerSeries ℚ := (exp ℚ).subst ((p : ℚ) • G_ser)
  have hF0 : constantCoeff F = 1 := by
    rw [← coeff_zero_eq_constantCoeff, coeff_subst' hhas]
    rw [finsum_eq_single _ 0]
    · simp
    · intro k hk
      have hpow0 : constantCoeff (((p : ℚ) • G_ser) ^ k) = 0 := by
        rw [map_pow, constantCoeff_smul, hG0, smul_zero, zero_pow hk]
      rw [coeff_zero_eq_constantCoeff, hpow0, smul_zero]
  have hF_dvd : ∀ n, 1 ≤ n → pDvd p 1 (coeff n F) := by
    intro n hn
    rw [coeff_subst' hhas]
    have hsum : finsum (fun k => coeff k (exp ℚ) • coeff n (((p : ℚ) • G_ser) ^ k)) =
        ∑ k ∈ Icc 1 n, coeff k (exp ℚ) * ((p : ℚ) ^ k * coeff n (G_ser ^ k)) := by
      rw [finsum_eq_sum_of_support_subset _ (s := Icc 1 n)]
      · refine sum_congr rfl fun k _ => ?_
        rw [smul_eq_mul, smul_pow, coeff_smul, smul_eq_mul]
      · intro k hk
        rw [Function.mem_support] at hk
        rw [Finset.mem_coe, mem_Icc]
        by_contra hnot
        apply hk
        cases k with
        | zero => simp [Nat.ne_of_gt hn]
        | succ k =>
            have hlt : n < k + 1 := by omega
            have hord : coeff n (((p : ℚ) • G_ser) ^ (k + 1)) = 0 := by
              rw [smul_pow, coeff_smul, smul_eq_mul]
              have hG_pow : coeff n (G_ser ^ (k + 1)) = 0 := by
                have hX : G_ser = X * PowerSeries.mk (fun j => g (j + 1)) := by
                  ext j
                  cases j with
                  | zero => simp [G_ser, g]
                  | succ j => simp [G_ser]
                rw [hX, mul_pow, coeff_mul]
                refine sum_eq_zero fun ij hij => ?_
                rw [HasAntidiagonal.mem_antidiagonal] at hij
                rw [coeff_X_pow, if_neg (by omega), zero_mul]
              rw [hG_pow, mul_zero]
            simp [hord]
    rw [hsum]
    refine pDvd_sum _ _ fun k hk => ?_
    rw [mem_Icc] at hk
    rw [coeff_exp, Algebra.algebraMap_self, RingHom.id_apply, one_div]
    have hterm_eq : (Nat.factorial k : ℚ)⁻¹ * ((p : ℚ) ^ k * coeff n (G_ser ^ k)) =
        ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) * coeff n (G_ser ^ k) := by
      have hk_pow : (p : ℚ) ^ k = p * (p : ℚ) ^ (k - 1) := by
        conv_lhs => rw [show k = 1 + (k - 1) by omega, pow_add, pow_one]
      rw [hk_pow]
      ring
    rw [hterm_eq]
    have hfac_lt : (Nat.factorial k).factorization p ≤ k - 1 := by
      have h1 : p ^ (Nat.factorial k).factorization p ∣ Nat.factorial k := Nat.ordProj_dvd _ p
      have h2 := (padicValNat_dvd_iff_le (Nat.factorial_ne_zero k)).mp h1
      have h3 := padicValNat_factorial_lt_of_ne_zero p (by omega : k ≠ 0)
      omega
    have hpk_int : pInt p ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ)) := by
      have := pDvd_of_pDvd_div_nat (p := p) (e := 0) (Nat.factorial_ne_zero k)
        (pDvd_pow_nat (k - 1) (by omega))
      rwa [pDvd_zero_iff] at this
    have hG_pow_int : pInt p (coeff n (G_ser ^ k)) := pInt_coeff_pow hG_int k n
    have h1 : pDvd p 1 ((p : ℚ) * ((p : ℚ) ^ (k - 1) / (Nat.factorial k : ℚ))) := by
      simpa using pDvd_mul (pDvd_pow_nat 1 le_rfl) ((pDvd_zero_iff _).mpr hpk_int)
    exact pDvd_mul_right h1 hG_pow_int
  have hG_ode : X * derivative ℚ G_ser = C_ser - C_ser.subst (X ^ p) := by
    ext n
    rw [coeff_X_mul_derivative, map_sub, coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
      Algebra.algebraMap_self, RingHom.id_apply]
    cases n with
    | zero => simp [C_ser, hc0]
    | succ n =>
        have hn_ne : ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
        dsimp [G_ser, C_ser]
        rw [coeff_mk, coeff_mk]
        dsimp [g]
        split_ifs with hpdvd
        · rw [coeff_mk, mul_div_cancel₀ _ hn_ne]
        · rw [sub_zero, mul_div_cancel₀ _ hn_ne]
  have hF_ode : X * derivative ℚ F = F * ((p : ℚ) • (C_ser - C_ser.subst (X ^ p))) := by
    have hder : derivative ℚ F = (derivative ℚ (exp ℚ)).subst ((p : ℚ) • G_ser) *
        derivative ℚ ((p : ℚ) • G_ser) := derivative_subst hhas
    rw [derivative_exp] at hder
    have hX : X * derivative ℚ F = F * (X * derivative ℚ ((p : ℚ) • G_ser)) := by
      rw [hder]; ring
    rw [hX, Derivation.map_smul, mul_smul_comm, hG_ode]
  have hEp_sub_ode : X * derivative ℚ (E.subst (X ^ p)) =
      E.subst (X ^ p) * ((p : ℚ) • C_ser.subst (X ^ p)) := by
    have hp_ne : p ≠ 0 := (Fact.out : p.Prime).ne_zero
    have hhas_p : HasSubst (X ^ p : PowerSeries ℚ) := .X_pow hp_ne
    have hder : derivative ℚ (E.subst (X ^ p)) = (derivative ℚ E).subst (X ^ p) *
        derivative ℚ (X ^ p) := derivative_subst hhas_p
    rw [derivative_pow, derivative_X, mul_one] at hder
    have hX : X * derivative ℚ (E.subst (X ^ p)) =
        (p : ℚ) • ((X * derivative ℚ E).subst (X ^ p)) := by
      rw [hder]
      have hXp : X * ((p : PowerSeries ℚ) * X ^ (p - 1)) = (p : ℚ) • (X ^ p : PowerSeries ℚ) := by
        rw [← mul_assoc, mul_comm X (p : PowerSeries ℚ), mul_assoc, ← pow_succ',
          show (p - 1) + 1 = p by omega]
        simp [Algebra.smul_def]
      rw [mul_left_comm, hXp, mul_smul_comm]
      congr 1
      rw [subst_mul hhas_p, subst_X hhas_p, mul_comm]
    rw [hX, hODE, subst_mul hhas_p, mul_smul_comm]
  have hFE_eq : E ^ p = F * E.subst (X ^ p) := by
    have hp_pos : 0 < p := (Fact.out : p.Prime).pos
    refine ode_unique (H := (p : ℚ) • C_ser) ?_ ?_ ?_ ?_
    · rw [map_pow, hE0, one_pow, map_mul, hF0,
        constantCoeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
        Algebra.algebraMap_self, RingHom.id_apply, hE0, mul_one]
    · simp [C_ser, hc0]
    · rw [derivative_pow]
      have hEpow : E ^ (p - 1) * E = E ^ p := by
        rw [← pow_succ, show p - 1 + 1 = p by omega]
      calc X * ((p : PowerSeries ℚ) * E ^ (p - 1) * derivative ℚ E)
          = (p : PowerSeries ℚ) * E ^ (p - 1) * (X * derivative ℚ E) := by ring
        _ = (p : PowerSeries ℚ) * E ^ (p - 1) * (E * C_ser) := by rw [hODE]
        _ = (p : PowerSeries ℚ) * (E ^ (p - 1) * E) * C_ser := by ring
        _ = E ^ p * ((p : ℚ) • C_ser) := by rw [hEpow]; simp [Algebra.smul_def]; ring
    · simp only [Derivation.leibniz, smul_eq_mul, mul_add]
      rw [mul_left_comm X F, hEp_sub_ode, mul_left_comm X (E.subst (X ^ p)), hF_ode]
      simp only [Algebra.smul_def]
      ring
  -- Strong induction on n for `pInt p (coeff n E)`
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero =>
          rw [coeff_zero_eq_constantCoeff, hE0]
          exact pInt_one p
      | succ n =>
          set m := n + 1
          have hm_pos : 0 < m := Nat.succ_pos n
          have hLHS := coeff_pow_eq_coeff_truncPS_add (p := p) hm_pos E hE0
          have hfrob := pDvd_coeff_truncPS_pow E m ih m
          have hLHS_cong : pDvd p 1 (coeff m (E ^ p) -
              (if p ∣ m then coeff (m / p) E ^ p else 0) - (p : ℚ) * coeff m E) := by
            have hsum_frob : coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) =
                if p ∣ m then coeff (m / p) E ^ p else 0 := by
              rw [map_sum]
              simp_rw [coeff_C_mul_X_pow]
              split_ifs with hpm
              · obtain ⟨k, hk_eq⟩ := hpm
                have hk_lt : k < m := by
                  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
                  nlinarith
                have hk_div : m / p = k := by
                  rw [hk_eq, Nat.mul_div_cancel_left k (Fact.out : p.Prime).pos]
                rw [hk_div, sum_eq_single k]
                · simp [hk_eq]
                · intro j _ hjk
                  rw [if_neg]
                  intro heq
                  apply hjk
                  have := congr_arg (· / p) heq
                  simpa [hk_eq, Nat.mul_div_cancel_left _ (Fact.out : p.Prime).pos] using this.symm
                · intro h; exact False.elim (h (mem_range.mpr hk_lt))
              · refine sum_eq_zero fun j _ => ?_
                rw [if_neg]
                intro heq
                exact hpm ⟨j, heq⟩
            rw [← hsum_frob]
            have heq : coeff m (E ^ p) -
                coeff m (∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) - (p : ℚ) * coeff m E =
                coeff m ((truncPS m E) ^ p -
                  ∑ j ∈ range m, C (coeff j E ^ p) * X ^ (p * j)) := by
              rw [hLHS, map_sub]
              ring
            rw [heq]
            exact hfrob
          have hRHS_cong : pDvd p 1 (coeff m (F * E.subst (X ^ p)) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            rw [coeff_mul]
            have hmem0 : ((0, m) : ℕ × ℕ) ∈ antidiagonal m :=
              HasAntidiagonal.mem_antidiagonal.mpr (zero_add m)
            rw [← Finset.add_sum_erase _ _ hmem0]
            have h0 : coeff 0 F * coeff m (E.subst (X ^ p)) =
                if p ∣ m then coeff (m / p) E else 0 := by
              rw [coeff_zero_eq_constantCoeff, hF0, one_mul,
                coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
            rw [h0, add_sub_cancel_left]
            refine pDvd_sum _ _ fun ij hij => ?_
            rw [mem_erase, HasAntidiagonal.mem_antidiagonal] at hij
            have hij1_pos : 1 ≤ ij.1 := by
              by_contra h01
              have hij1_eq : ij.1 = 0 := by omega
              have hij2_eq : ij.2 = m := by omega
              exact hij.1 (Prod.ext hij1_eq hij2_eq)
            have hFj : pDvd p 1 (coeff ij.1 F) := hF_dvd ij.1 hij1_pos
            have hEj : pInt p (coeff ij.2 (E.subst (X ^ p))) := by
              rw [coeff_subst_X_pow (Fact.out : p.Prime).ne_zero,
                Algebra.algebraMap_self, RingHom.id_apply]
              split_ifs with hpm
              · refine ih _ ?_
                have : ij.2 < m := by omega
                exact lt_of_le_of_lt (Nat.div_le_self _ _) this
              · exact pInt_zero p
            exact pDvd_mul_right hFj hEj
          have hFerm : pDvd p 1 ((if p ∣ m then coeff (m / p) E ^ p else 0) -
              (if p ∣ m then coeff (m / p) E else 0)) := by
            split_ifs with hpm
            · refine pInt_fermat (ih _ ?_)
              have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
              exact Nat.div_lt_self hm_pos hp2
            · simp only [sub_self]
              unfold pDvd
              simp [pInt_zero]
          have hpe : pDvd p 1 ((p : ℚ) * coeff m E) := by
            have heq : (p : ℚ) * coeff m E =
                (coeff m (F * E.subst (X ^ p)) - (if p ∣ m then coeff (m / p) E else 0)) -
                ((if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (if p ∣ m then coeff (m / p) E else 0)) -
                (coeff m (E ^ p) - (if p ∣ m then coeff (m / p) E ^ p else 0) -
                  (p : ℚ) * coeff m E) := by
              rw [hFE_eq]
              ring
            rw [heq]
            exact pDvd_sub (pDvd_sub hRHS_cong hFerm) hLHS_cong
          exact pDvd_mul_cancel_prime hpe

theorem solution_main : ∀ m : ℕ, 1 ≤ m → ∀ E : PowerSeries ℚ, constantCoeff E = 1 →
    X * derivative ℚ E = E * (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else tangent (n + m)) →
    ∀ n : ℕ, ∃ z : ℤ, PowerSeries.coeff n E = z := by
  intro m hm E hE0 hODE n
  refine ⟨(PowerSeries.coeff n E).num, (Rat.coe_int_num_of_den_eq_one ?_).symm⟩
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  have : Fact p.Prime := ⟨hp⟩
  let c : ℕ → ℚ := fun k => if k = 0 then 0 else tangent (k + m)
  have hc0 : c 0 = 0 := if_pos rfl
  have hc_int : ∀ k, pInt p (c k) := by
    intro k
    dsimp [c]
    split_ifs with hk0
    · exact pInt_zero p
    · obtain ⟨z, hz⟩ := tangent_int (k + m) (by omega)
      rw [hz]
      exact pInt_int p z
  have hc_dwork : ∀ k, 1 ≤ k → pDvd p (k.factorization p + 1) (c (p * k) - c k) := by
    intro k hk
    have hpk0 : p * k ≠ 0 := Nat.ne_of_gt (Nat.mul_pos hp.pos hk)
    have hk0 : k ≠ 0 := by omega
    dsimp [c]
    rw [if_neg hpk0, if_neg hk0]
    by_cases hp2 : p = 2
    · subst hp2
      exact tangent_dwork_two m k hm hk
    · exact tangent_dwork_odd hp2 m k hm hk
  have hp_int := dwork_lemma hc0 hc_int hc_dwork hE0 hODE n
  rw [pInt, Rat.padicValuation_le_one_iff] at hp_int
  exact hp_int hdvd

end OeisA262145Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a262145.main :=
  OeisA262145Proof.solution_main
