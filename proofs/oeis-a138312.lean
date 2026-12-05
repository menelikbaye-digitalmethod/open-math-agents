import OMAStatements.S_oeis_a138312
import Mathlib


namespace OMA.P_oeis_a138312

open Filter Topology Finset ArithmeticFunction

/-- f(n) = n mu(n)^2 / phi(n). -/
noncomputable def fA : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ) * ((moebius n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ), by simp⟩

lemma fA_apply (n : ℕ) : fA n = (n : ℝ) * ((moebius n : ℤ) : ℝ) ^ 2 / (n.totient : ℝ) := rfl

lemma fA_mult : fA.IsMultiplicative := by
  refine ⟨by simp [fA_apply], fun {m n} hmn => ?_⟩
  simp only [fA_apply]
  rw [isMultiplicative_moebius.map_mul_of_coprime hmn, Nat.totient_mul hmn]
  push_cast
  rw [div_mul_div_comm]
  ring

/-- g = mu * f. -/
noncomputable def gA : ArithmeticFunction ℝ :=
  ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * fA

lemma gA_mult : gA.IsMultiplicative := isMultiplicative_moebius.intCast.mul fA_mult

lemma zeta_gA : ((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℝ) * gA = fA := by
  rw [gA, ← mul_assoc, coe_zeta_mul_coe_moebius, one_mul]

lemma sum_gA (k : ℕ) : ∑ d ∈ k.divisors, gA d = fA k := by
  rw [← coe_zeta_mul_apply, zeta_gA]

lemma fA_one : fA 1 = 1 := by simp [fA_apply]

lemma fA_prime {p : ℕ} (hp : p.Prime) : fA p = (p : ℝ) / ((p : ℝ) - 1) := by
  rw [fA_apply, moebius_apply_prime hp, Nat.totient_prime hp]
  have : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  push_cast [Nat.cast_sub hp.one_lt.le]
  ring

lemma fA_prime_pow {p k : ℕ} (hp : p.Prime) (hk : 2 ≤ k) : fA (p ^ k) = 0 := by
  rw [fA_apply, moebius_apply_prime_pow hp (by omega)]
  have : k ≠ 1 := by omega
  simp [this]

lemma gA_prime_pow_succ {p : ℕ} (hp : p.Prime) (k : ℕ) :
    gA (p ^ (k + 1)) = fA (p ^ (k + 1)) - fA (p ^ k) := by
  rw [gA, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y =>
    ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) x * fA y),
    Nat.divisors_prime_pow hp, Finset.sum_map]
  rw [Finset.sum_range_succ', Finset.sum_range_succ']
  have hz : ∀ i ∈ range k, ((moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ)
      ((⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) (i + 1 + 1)) *
      fA (p ^ (k + 1) / (⟨(p ^ ·), Nat.pow_right_injective hp.two_le⟩ : ℕ ↪ ℕ) (i + 1 + 1)) = 0 := by
    intro i _
    simp only [Function.Embedding.coeFn_mk, intCoe_apply]
    rw [moebius_apply_prime_pow hp (by omega)]
    simp
  rw [Finset.sum_eq_zero hz]
  simp only [Function.Embedding.coeFn_mk, intCoe_apply, pow_zero, zero_add, pow_one,
    moebius_apply_one, moebius_apply_prime hp, Nat.div_one]
  rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  push_cast
  ring

/-- a(d) = g(d)/d. -/
noncomputable def a (d : ℕ) : ℝ := gA d / d

lemma a_zero : a 0 = 0 := by simp [a]

lemma a_one : a 1 = 1 := by
  simp [a, gA_mult.map_one]

lemma a_mul {m n : ℕ} (h : m.Coprime n) : a (m * n) = a m * a n := by
  simp only [a, gA_mult.map_mul_of_coprime h]
  push_cast
  rw [div_mul_div_comm]

/-- c_p = 1/(p(p-1)). -/
noncomputable def c (p : ℕ) : ℝ := 1 / ((p : ℝ) * ((p : ℝ) - 1))

lemma a_p {p : ℕ} (hp : p.Prime) : a p = c p := by
  have h := gA_prime_pow_succ hp 0
  simp only [zero_add, pow_one, pow_zero] at h
  rw [a, h, fA_prime hp, fA_one, c]
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  ring

lemma a_p2 {p : ℕ} (hp : p.Prime) : a (p ^ 2) = -c p := by
  have h := gA_prime_pow_succ hp 1
  simp only [pow_one] at h
  rw [a, h, fA_prime hp, fA_prime_pow hp le_rfl, c]
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ) ≠ 0 := by linarith
  push_cast
  field_simp
  ring

lemma a_pk {p k : ℕ} (hp : p.Prime) (hk : 3 ≤ k) : a (p ^ k) = 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [a, gA_prime_pow_succ hp j, fA_prime_pow hp (by omega), fA_prime_pow hp (by omega)]
  simp

/-- mu(k)^2/phi(k) = sum_{d | k} a(d) / (k/d). -/
noncomputable def inv : ArithmeticFunction ℝ := ⟨fun n => (n : ℝ)⁻¹, by simp⟩

noncomputable def aA : ArithmeticFunction ℝ := ⟨a, a_zero⟩

lemma aA_inv (k : ℕ) (hk : 0 < k) :
    (aA * inv) k = ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) := by
  have hf := sum_gA k
  rw [fA_apply] at hf
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have : ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) = (∑ d ∈ k.divisors, gA d) / k := by
    rw [hf]; field_simp
  rw [this, mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => aA x * inv y), Finset.sum_div]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdk : d ∣ k := Nat.dvd_of_mem_divisors hd
  have hd0 : (d : ℝ) ≠ 0 := by
    have := Nat.pos_of_mem_divisors hd; exact_mod_cast this.ne'
  change a d * ((k / d : ℕ) : ℝ)⁻¹ = gA d / k
  rw [Nat.cast_div hdk hd0, a]
  field_simp

lemma F_eq (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) =
      ∑ d ∈ Finset.Icc 1 n, a d * (harmonic (n / d) : ℝ) := by
  have hI : ∀ m, Finset.Icc 1 m = Finset.Ioc 0 m := fun m => by ext; simp; omega
  have h1 : ∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ) =
      ∑ k ∈ Finset.Ioc 0 n, (aA * inv) k := by
    rw [hI]
    refine Finset.sum_congr rfl fun k hk => (aA_inv k (Finset.mem_Ioc.1 hk).1).symm
  rw [h1, sum_Ioc_mul_eq_sum_sum, hI]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [harmonic_eq_sum_Icc, hI]
  push_cast
  rfl


section Div

variable (b : ℕ → ℝ) (hb : ∀ {m n : ℕ}, m.Coprime n → b (m * n) = b m * b n)
include hb

lemma D_mul {m n : ℕ} (h : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, b d = (∑ d ∈ m.divisors, b d) * ∑ d ∈ n.divisors, b d := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors,
    Finset.sum_product, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => ?_
  exact hb (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)
    (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hy) h))

lemma L_mul {m n : ℕ} (h : m.Coprime n) :
    ∑ d ∈ (m * n).divisors, b d * Real.log d =
      (∑ d ∈ m.divisors, b d * Real.log d) * (∑ d ∈ n.divisors, b d) +
      (∑ d ∈ m.divisors, b d) * ∑ d ∈ n.divisors, b d * Real.log d := by
  rw [Nat.divisors_mul, Finset.mul_def, Finset.sum_image h.mul_injOn_divisors,
    Finset.sum_product, Finset.sum_mul_sum, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [hb (Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_divisors hx)
    (Nat.Coprime.coprime_dvd_right (Nat.dvd_of_mem_divisors hy) h))]
  have hx0 : (x : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hx).ne'
  have hy0 : (y : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hy).ne'
  push_cast
  rw [Real.log_mul hx0 hy0]
  ring

end Div

lemma D_p2 (b : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ 2).divisors, b d = b 1 + b p + b (p ^ 2) := by
  rw [Nat.divisors_prime_pow hp 2, Finset.sum_map]
  simp [Finset.sum_range_succ]

lemma L_p2 (b : ℕ → ℝ) {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ (p ^ 2).divisors, b d * Real.log d = b p * Real.log p + b (p ^ 2) * (2 * Real.log p) := by
  rw [Nat.divisors_prime_pow hp 2, Finset.sum_map]
  simp [Finset.sum_range_succ, Real.log_pow]

/-- Q s = prod_{p in s} p^2. -/
def Q (s : Finset ℕ) : ℕ := ∏ p ∈ s, p ^ 2

lemma Q_insert {p : ℕ} {s : Finset ℕ} (h : p ∉ s) : Q (insert p s) = p ^ 2 * Q s := by
  simp [Q, Finset.prod_insert h]

lemma Q_coprime {p : ℕ} {s : Finset ℕ} (hp : p.Prime) (hs : ∀ q ∈ s, q.Prime) (hps : p ∉ s) :
    (p ^ 2).Coprime (Q s) :=
  Nat.Coprime.prod_right fun q hq => Nat.Coprime.pow 2 2
    ((Nat.coprime_primes hp (hs q hq)).2 (fun h => hps (h ▸ hq)))

lemma c_pos {p : ℕ} (hp : p.Prime) : 0 < c p := by
  have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  unfold c; apply div_pos one_pos; nlinarith

lemma Da (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) : ∑ d ∈ (Q s).divisors, a d = 1 := by
  induction s using Finset.induction_on with
  | empty => simp [Q, a_one]
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Q_insert hps, D_mul a (fun h => a_mul h) (Q_coprime hp hs' hps), ih hs', D_p2 a hp,
      a_one, a_p hp, a_p2 hp]
    ring

lemma La (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∑ d ∈ (Q s).divisors, a d * Real.log d = -∑ p ∈ s, c p * Real.log p := by
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Q_insert hps, L_mul a (fun h => a_mul h) (Q_coprime hp hs' hps), ih hs', Da s hs',
      D_p2 a hp, L_p2 a hp, a_one, a_p hp, a_p2 hp, Finset.sum_insert hps]
    ring

lemma abs_a_mul {m n : ℕ} (h : m.Coprime n) : |a (m * n)| = |a m| * |a n| := by
  rw [a_mul h, abs_mul]

lemma Dabs (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∑ d ∈ (Q s).divisors, |a d| ≤ Real.exp (2 * ∑ p ∈ s, c p) := by
  induction s using Finset.induction_on with
  | empty => simp [Q, a_one]
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Q_insert hps, D_mul (fun d => |a d|) (fun h => abs_a_mul h) (Q_coprime hp hs' hps),
      D_p2 (fun d => |a d|) hp, Finset.sum_insert hps]
    simp only [a_one, a_p hp, a_p2 hp, abs_neg, abs_one, abs_of_pos (c_pos hp)]
    have h1 : 1 + c p + c p ≤ Real.exp (2 * c p) := by
      have := Real.add_one_le_exp (2 * c p); linarith
    have h0 : 0 ≤ ∑ d ∈ (Q s).divisors, |a d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    calc (1 + c p + c p) * ∑ d ∈ (Q s).divisors, |a d|
        ≤ Real.exp (2 * c p) * Real.exp (2 * ∑ p ∈ s, c p) :=
          mul_le_mul h1 (ih hs') h0 (Real.exp_pos _).le
      _ = Real.exp (2 * (c p + ∑ p ∈ s, c p)) := by rw [← Real.exp_add]; ring_nf

lemma Labs (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    ∑ d ∈ (Q s).divisors, |a d| * Real.log d ≤
      (∑ d ∈ (Q s).divisors, |a d|) * ∑ p ∈ s, 3 * (c p * Real.log p) := by
  induction s using Finset.induction_on with
  | empty => simp [Q]
  | insert p s hps ih =>
    have hp := hs p (Finset.mem_insert_self p s)
    have hs' : ∀ q ∈ s, q.Prime := fun q hq => hs q (Finset.mem_insert_of_mem hq)
    rw [Q_insert hps, D_mul (fun d => |a d|) (fun h => abs_a_mul h) (Q_coprime hp hs' hps),
      L_mul (fun d => |a d|) (fun h => abs_a_mul h) (Q_coprime hp hs' hps),
      D_p2 (fun d => |a d|) hp, L_p2 (fun d => |a d|) hp, Finset.sum_insert hps]
    simp only [a_one, a_p hp, a_p2 hp, abs_neg, abs_one, abs_of_pos (c_pos hp)]
    have h0 : 0 ≤ ∑ d ∈ (Q s).divisors, |a d| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    have hc := c_pos hp
    have hl : 0 ≤ Real.log p := Real.log_natCast_nonneg p
    have hcl : 0 ≤ c p * Real.log p := mul_nonneg hc.le hl
    have ih' := ih hs'
    have hS : 0 ≤ ∑ p ∈ s, 3 * (c p * Real.log p) :=
      Finset.sum_nonneg fun q hq => by
        have := c_pos (hs' q hq); have := Real.log_natCast_nonneg q; positivity
    nlinarith [mul_le_mul_of_nonneg_left ih' (by positivity : (0:ℝ) ≤ 1 + c p + c p),
      mul_nonneg h0 hcl, mul_nonneg (mul_nonneg h0 hcl) hc.le, mul_nonneg h0 hS]


lemma a_ne_zero_dvd {d N : ℕ} (had : a d ≠ 0) (hdN : d < N) :
    d ∈ (Q (Nat.primesBelow N)).divisors := by
  have hd : d ≠ 0 := by rintro rfl; exact had a_zero
  have hfac := Nat.multiplicative_factorization a (fun x y h => a_mul h) a_one hd
  have hle : ∀ p ∈ d.primeFactors, d.factorization p ≤ 2 := by
    intro p hp
    by_contra hlt
    apply had
    rw [hfac, Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_eq_zero hp (a_pk (Nat.prime_of_mem_primeFactors hp) (by omega))
  have hQ : Q (Nat.primesBelow N) ≠ 0 := by
    unfold Q
    exact Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.mem_primesBelow.1 hp).2.ne_zero
  refine Nat.mem_divisors.2 ⟨?_, hQ⟩
  have h1 : d ∣ ∏ p ∈ d.primeFactors, p ^ 2 := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
    rw [Finsupp.prod, Nat.support_factorization]
    exact Finset.prod_dvd_prod_of_dvd _ _ fun p hp => pow_dvd_pow p (hle p hp)
  refine h1.trans (Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_)
  exact Nat.mem_primesBelow.2 ⟨lt_of_le_of_lt (Nat.le_of_dvd (Nat.pos_of_ne_zero hd)
    (Nat.dvd_of_mem_primeFactors hp)) hdN, Nat.prime_of_mem_primeFactors hp⟩

/-- T N = divisors of Q(primes below N), together with range N. -/
def T (N : ℕ) : Finset ℕ := (Q (Nat.primesBelow N)).divisors ∪ range N

lemma sum_T (y : ℕ → ℝ) (hy : ∀ d, a d = 0 → y d = 0) (N : ℕ) :
    ∑ d ∈ T N, y d = ∑ d ∈ (Q (Nat.primesBelow N)).divisors, y d := by
  symm
  apply Finset.sum_subset Finset.subset_union_left
  intro d hd hnd
  apply hy
  by_contra hne
  rcases Finset.mem_union.1 hd with h1 | h1
  · exact hnd h1
  · exact hnd (a_ne_zero_dvd hne (Finset.mem_range.1 h1))

lemma primes_below (N : ℕ) : ∀ q ∈ Nat.primesBelow N, q.Prime :=
  fun q hq => (Nat.mem_primesBelow.1 hq).2

/-- n^(-3/2). -/
noncomputable def β (n : ℕ) : ℝ := ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹

lemma summable_β : Summable β := Real.summable_nat_rpow_inv.2 (by norm_num)

lemma β_nonneg (n : ℕ) : 0 ≤ β n := by unfold β; positivity

/-- log n / (n (n-1)). -/
noncomputable def h (n : ℕ) : ℝ := Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma h_nonneg (n : ℕ) : 0 ≤ h n := by
  unfold h
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp
  · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply div_nonneg (Real.log_natCast_nonneg n); nlinarith

lemma h_le (n : ℕ) : h n ≤ 4 * β n := by
  rcases Nat.lt_or_ge n 2 with hn | hn
  · interval_cases n <;> simp [h, β]
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hlog : Real.log n ≤ 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
    have := Real.log_le_rpow_div hn0.le (by norm_num : (0 : ℝ) < 1 / 2)
    linarith [show (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) by ring]
  have hpow : (n : ℝ) ^ (3 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) = (n : ℝ) ^ 2 := by
    rw [← Real.rpow_add hn0]; norm_num
  have hp32 : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := by positivity
  have hp12 : 0 < (n : ℝ) ^ (1 / 2 : ℝ) := by positivity
  unfold h β
  rw [div_le_iff₀ (by nlinarith)]
  have e1 : 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ * ((n : ℝ) * ((n : ℝ) - 1))
      = 4 * ((n : ℝ) * ((n : ℝ) - 1)) / (n : ℝ) ^ (3 / 2 : ℝ) := by ring
  rw [e1, le_div_iff₀ hp32]
  nlinarith [mul_le_mul_of_nonneg_right hlog hp32.le]

lemma c_log (p : ℕ) : c p * Real.log p = h p := by unfold c h; ring

lemma c_le {n : ℕ} (hn : 2 ≤ n) : c n ≤ 2 * (1 / (n : ℝ) ^ 2) := by
  have h2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold c
  rw [div_le_iff₀ (by nlinarith)]
  rw [show 2 * (1 / (n : ℝ) ^ 2) * ((n : ℝ) * ((n : ℝ) - 1)) = 2 * ((n : ℝ) - 1) / n by
    field_simp]
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma summable_sq2 : Summable (fun n : ℕ => 2 * (1 / (n : ℝ) ^ 2)) :=
  (Real.summable_one_div_nat_pow.2 one_lt_two).mul_left 2

/-- constants of the bounds. -/
noncomputable def K1 : ℝ := ∑' n : ℕ, 2 * (1 / (n : ℝ) ^ 2)
noncomputable def K2 : ℝ := ∑' n : ℕ, 3 * (4 * β n)

lemma sumc_le (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) : ∑ p ∈ s, c p ≤ K1 := by
  calc ∑ p ∈ s, c p ≤ ∑ p ∈ s, 2 * (1 / (p : ℝ) ^ 2) :=
        Finset.sum_le_sum fun p hp => c_le (hs p hp).two_le
    _ ≤ K1 := summable_sq2.sum_le_tsum s (fun _ _ => by positivity)

lemma sumh_le (s : Finset ℕ) : ∑ p ∈ s, 3 * (c p * Real.log p) ≤ K2 := by
  calc ∑ p ∈ s, 3 * (c p * Real.log p) ≤ ∑ p ∈ s, 3 * (4 * β p) :=
        Finset.sum_le_sum fun p _ => by rw [c_log]; linarith [h_le p]
    _ ≤ K2 := (summable_β.mul_left 4 |>.mul_left 3).sum_le_tsum s
        (fun n _ => by have := β_nonneg n; positivity)

lemma K2_nonneg : 0 ≤ K2 := tsum_nonneg fun n => by have := β_nonneg n; positivity

lemma DQ_le (N : ℕ) : ∑ d ∈ (Q (Nat.primesBelow N)).divisors, |a d| ≤ Real.exp (2 * K1) :=
  (Dabs _ (primes_below N)).trans (Real.exp_le_exp.2 (by linarith [sumc_le _ (primes_below N)]))

lemma LQ_le (N : ℕ) : ∑ d ∈ (Q (Nat.primesBelow N)).divisors, |a d| * Real.log d ≤
    Real.exp (2 * K1) * K2 := by
  refine (Labs _ (primes_below N)).trans ?_
  have h0 : 0 ≤ ∑ d ∈ (Q (Nat.primesBelow N)).divisors, |a d| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hS : 0 ≤ ∑ p ∈ Nat.primesBelow N, 3 * (c p * Real.log p) :=
    Finset.sum_nonneg fun q hq => by
      have := c_pos (primes_below N q hq); have := Real.log_natCast_nonneg q; positivity
  exact mul_le_mul (DQ_le N) (sumh_le _) hS (Real.exp_pos _).le

lemma summable_absa : Summable (fun d => |a d|) := by
  refine summable_of_sum_range_le (c := Real.exp (2 * K1)) (fun _ => abs_nonneg _) fun N => ?_
  calc ∑ d ∈ range N, |a d| ≤ ∑ d ∈ T N, |a d| :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun _ _ _ => abs_nonneg _)
    _ = _ := sum_T (fun d => |a d|) (fun d hd => by simp [hd]) N
    _ ≤ _ := DQ_le N

lemma summable_absalog : Summable (fun d => |a d| * Real.log d) := by
  refine summable_of_sum_range_le (c := Real.exp (2 * K1) * K2)
    (fun d => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)) fun N => ?_
  calc ∑ d ∈ range N, |a d| * Real.log d ≤ ∑ d ∈ T N, |a d| * Real.log d :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
          (fun d _ _ => mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d))
    _ = _ := sum_T (fun d => |a d| * Real.log d) (fun d hd => by simp [hd]) N
    _ ≤ _ := LQ_le N

lemma summable_a : Summable a := summable_absa.of_abs

lemma summable_alog : Summable (fun d => a d * Real.log d) := by
  refine summable_absalog.of_norm_bounded (fun d => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg d)]

lemma tsum_of_T (y : ℕ → ℝ) (hs : Summable y) (hy : ∀ d, a d = 0 → y d = 0) (V : ℕ → ℝ)
    (hV : ∀ N, ∑ d ∈ (Q (Nat.primesBelow N)).divisors, y d = V N) (v : ℝ)
    (hv : Tendsto V atTop (𝓝 v)) : ∑' d, y d = v := by
  have hT : Tendsto T atTop atTop :=
    tendsto_atTop_mono (fun N => Finset.subset_union_right) tendsto_finset_range
  have h1 := (hs.hasSum).comp hT
  have h2 : (fun s : Finset ℕ => ∑ d ∈ s, y d) ∘ T = V := funext fun N => by
    simp only [Function.comp]; rw [sum_T y hy, hV]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 hv

lemma tsum_a : ∑' d, a d = 1 :=
  tsum_of_T a summable_a (fun _ h => h) (fun _ => 1) (fun N => Da _ (primes_below N)) 1
    tendsto_const_nhds

/-- the prime sum S. -/
noncomputable def Sp : ℝ := ∑' p : Nat.Primes, h p

lemma tsum_alog : ∑' d, a d * Real.log d = -Sp := by
  let e : ℕ → ℝ := fun n => if n.Prime then h n else 0
  have hsh : Summable h := (summable_β.mul_left 4).of_nonneg_of_le h_nonneg h_le
  have hse : Summable e := hsh.of_nonneg_of_le (fun n => by
    simp only [e]; split_ifs <;> simp [h_nonneg]) (fun n => by
    simp only [e]; split_ifs <;> simp [h_nonneg])
  have hes : ∑' n, e n = Sp := by
    rw [Sp, ← (Subtype.val_injective (p := Nat.Prime)).tsum_eq (f := e)]
    · exact tsum_congr fun p => by simp [e, p.prop]
    · intro n hn
      simp only [Function.mem_support, e] at hn
      split_ifs at hn with hp
      · exact ⟨⟨n, hp⟩, rfl⟩
      · exact absurd rfl hn
  refine tsum_of_T _ summable_alog (fun d hd => by simp [hd])
    (fun N => -∑ n ∈ range N, e n) (fun N => ?_) (-Sp) ?_
  · rw [La _ (primes_below N), Nat.primesBelow, Finset.sum_filter]
    simp only [e, c_log]
  · rw [← hes]; exact hse.hasSum.tendsto_sum_nat.neg


lemma fin_tsum (u : ℕ → ℝ) (s : Finset ℕ) :
    ∑ d ∈ s, u d = ∑' d, if d ∈ s then u d else 0 := by
  rw [tsum_eq_sum (s := s)]
  · exact Finset.sum_congr rfl fun d hd => by simp [hd]
  · intro d hd; simp [hd]

lemma Icc_sum (u : ℕ → ℝ) (hu : u 0 = 0) (n : ℕ) :
    ∑ d ∈ Icc 1 n, u d = ∑ d ∈ range (n + 1), u d := by
  have : Icc 1 n = (range (n + 1)).erase 0 := by ext d; simp; omega
  rw [this, Finset.sum_erase _ hu]

lemma A_tendsto : Tendsto (fun n : ℕ => ∑ d ∈ Icc 1 n, a d) atTop (𝓝 1) := by
  simp_rw [Icc_sum a a_zero]
  rw [← tsum_a]
  exact summable_a.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma alog_tendsto : Tendsto (fun n : ℕ => ∑ d ∈ Icc 1 n, a d * Real.log d) atTop (𝓝 (-Sp)) := by
  simp_rw [Icc_sum (fun d => a d * Real.log d) (by simp [a_zero])]
  rw [← tsum_alog]
  exact summable_alog.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)

lemma R_tendsto : Tendsto (fun n : ℕ => ∑ d ∈ Icc 1 n, |a d| * ((d : ℝ) / n)) atTop (𝓝 0) := by
  simp_rw [fin_tsum (fun d => |a d| * ((d : ℝ) / _))]
  suffices hs : Tendsto (fun n : ℕ => ∑' d, if d ∈ Icc 1 n then |a d| * ((d : ℝ) / n) else 0)
      atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) by rwa [tsum_zero] at hs
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => |a d|) summable_absa
    (fun d => ?_) ?_
  · have h0 : Tendsto (fun n : ℕ => |a d| * ((d : ℝ) / n)) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := (d : ℝ)).div_atTop
        tendsto_natCast_atTop_atTop).const_mul (|a d|)
    refine squeeze_zero (fun n => ?_) (fun n => ?_) h0
    · split_ifs <;> positivity
    · split_ifs
      · exact le_rfl
      · positivity
  · refine Eventually.of_forall fun n d => ?_
    split_ifs with hd
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      have hd' := Finset.mem_Icc.1 hd
      have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have : (d : ℝ) / n ≤ 1 := by
        rw [div_le_one hn]; exact_mod_cast hd'.2
      exact mul_le_of_le_one_right (abs_nonneg _) this
    · simp

lemma tail_tendsto : Tendsto (fun n : ℕ => (1 - ∑ d ∈ Icc 1 n, a d) * Real.log n) atTop (𝓝 0) := by
  have hrepr : ∀ n : ℕ, (1 - ∑ d ∈ Icc 1 n, a d) * Real.log n =
      ∑' d, (a d - if d ∈ Icc 1 n then a d else 0) * Real.log n := by
    intro n
    rw [tsum_mul_right, summable_a.tsum_sub
      (summable_of_ne_finset_zero (s := Icc 1 n) fun d hd => by simp [hd]), tsum_a, ← fin_tsum]
  simp_rw [hrepr]
  suffices hs : Tendsto (fun n : ℕ => ∑' d, (a d - if d ∈ Icc 1 n then a d else 0) * Real.log n)
      atTop (𝓝 (∑' _ : ℕ, (0 : ℝ))) by rwa [tsum_zero] at hs
  refine tendsto_tsum_of_dominated_convergence (bound := fun d => |a d| * Real.log d)
    summable_absalog (fun d => ?_) ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop d] with n hn
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [a_zero]
    · have : d ∈ Icc 1 n := Finset.mem_Icc.2 ⟨hd, hn⟩
      simp [this]
  · refine Eventually.of_forall fun n d => ?_
    split_ifs with hd
    · simp only [sub_self, zero_mul, norm_zero]
      exact mul_nonneg (abs_nonneg _) (Real.log_natCast_nonneg d)
    · rw [sub_zero, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.log_natCast_nonneg n)]
      rcases Nat.eq_zero_or_pos d with rfl | hd0
      · simp [a_zero]
      have hdn : n < d := by
        by_contra hcon; exact hd (Finset.mem_Icc.2 ⟨hd0, by omega⟩)
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · simp [Real.log_natCast_nonneg]
      · exact Real.log_le_log (by exact_mod_cast hn0) (by exact_mod_cast hdn.le)

lemma harm_err (m : ℕ) (hm : 1 ≤ m) (x : ℝ) (h1 : (m : ℝ) ≤ x) (h2 : x < m + 1) :
    |(harmonic m : ℝ) - Real.log x - Real.eulerMascheroniConstant| ≤ 1 / m := by
  have hA := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' m
  have hB := Real.eulerMascheroniSeq_lt_eulerMascheroniConstant m
  have hm0 : m ≠ 0 := by omega
  simp only [Real.eulerMascheroniSeq', hm0, if_false, Real.eulerMascheroniSeq] at hA hB
  have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hl1 : Real.log m ≤ Real.log x := Real.log_le_log hmpos h1
  have hl2 : Real.log x ≤ Real.log (m + 1) := Real.log_le_log (by linarith) h2.le
  have hl3 : Real.log (m + 1) - Real.log m ≤ 1 / m := by
    rw [← Real.log_div (by linarith) hmpos.ne']
    have := Real.log_le_sub_one_of_pos (show 0 < ((m : ℝ) + 1) / m by positivity)
    have e : ((m : ℝ) + 1) / m - 1 = 1 / m := by field_simp; ring
    linarith
  rw [abs_le]; constructor <;> linarith

lemma E_bound (n d : ℕ) (hd : 1 ≤ d) (hdn : d ≤ n) :
    |(harmonic (n / d) : ℝ) - (Real.log n - Real.log d) - Real.eulerMascheroniConstant| ≤
      2 * ((d : ℝ) / n) := by
  have hm : 1 ≤ n / d := (Nat.one_le_div_iff (by omega)).2 hdn
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d := Nat.cast_div_le
  have hx2 : (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := by
    have h := Nat.lt_floor_add_one ((n : ℝ) / (d : ℝ))
    rw [Nat.floor_div_eq_div] at h
    exact h
  have he := harm_err (n / d) hm ((n : ℝ) / d) hx1 hx2
  rw [Real.log_div hn0.ne' hd0.ne'] at he
  refine he.trans ?_
  have hm' : (1 : ℝ) ≤ ((n / d : ℕ) : ℝ) := by exact_mod_cast hm
  rw [div_lt_iff₀ hd0] at hx2
  rw [div_le_iff₀ (by linarith), mul_comm, ← mul_assoc, mul_div_assoc', le_div_iff₀ hn0]
  nlinarith

theorem key : Tendsto (fun n : ℕ => (∑ k ∈ Finset.Icc 1 n,
    ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ)) - (harmonic n : ℝ)) atTop (𝓝 Sp) := by
  set γ := Real.eulerMascheroniConstant
  let E : ℕ → ℕ → ℝ := fun n d => (harmonic (n / d) : ℝ) - (Real.log n - Real.log d) - γ
  have hdec : ∀ n : ℕ, (∑ k ∈ Finset.Icc 1 n, ((moebius k : ℤ) : ℝ) ^ 2 / (k.totient : ℝ)) -
      (harmonic n : ℝ) = ∑ d ∈ Icc 1 n, a d * E n d
        - (1 - ∑ d ∈ Icc 1 n, a d) * Real.log n + ((∑ d ∈ Icc 1 n, a d) - 1) * γ
        + (Real.log n + γ - harmonic n) - ∑ d ∈ Icc 1 n, a d * Real.log d := by
    intro n
    rw [F_eq]
    simp only [E, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    ring
  simp_rw [hdec]
  have h1 : Tendsto (fun n : ℕ => ∑ d ∈ Icc 1 n, a d * E n d) atTop (𝓝 0) := by
    have hR : Tendsto (fun n : ℕ => 2 * ∑ d ∈ Icc 1 n, |a d| * ((d : ℝ) / n)) atTop (𝓝 0) := by
      have := R_tendsto.const_mul 2
      rwa [mul_zero] at this
    refine squeeze_zero_norm (fun n => ?_) hR
    · rw [Finset.mul_sum]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun d hd => ?_)
      have hd' := Finset.mem_Icc.1 hd
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      calc |a d| * |E n d| ≤ |a d| * (2 * ((d : ℝ) / n)) :=
            mul_le_mul_of_nonneg_left (E_bound n d hd'.1 hd'.2) (abs_nonneg _)
        _ = 2 * (|a d| * ((d : ℝ) / n)) := by ring
  have h2 := tail_tendsto
  have h3 : Tendsto (fun n : ℕ => ((∑ d ∈ Icc 1 n, a d) - 1) * γ) atTop (𝓝 0) := by
    simpa using (A_tendsto.sub_const 1).mul_const γ
  have h4 : Tendsto (fun n : ℕ => Real.log n + γ - harmonic n) atTop (𝓝 0) := by
    have := (Real.tendsto_harmonic_sub_log).const_sub γ
    rw [sub_self] at this
    refine this.congr fun n => ?_
    ring
  have h5 := alog_tendsto
  have := (((h1.sub h2).add h3).add h4).sub h5
  simpa using this

lemma B3_eq : OMA.S_oeis_a138312.B3 - Real.eulerMascheroniConstant = Sp := by
  simp [OMA.S_oeis_a138312.B3, Sp, h]

end OMA.P_oeis_a138312

theorem OMA.solution : type_of% @OMA.S_oeis_a138312.main := by
  rw [OMA.P_oeis_a138312.B3_eq]
  exact OMA.P_oeis_a138312.key
