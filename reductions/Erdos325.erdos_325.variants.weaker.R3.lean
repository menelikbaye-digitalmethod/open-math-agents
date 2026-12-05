import FormalConjectures.ErdosProblems.«325»

-- Reduction Erdos325.erdos_325.variants.weaker.R3 of Erdős Problem 325 — weaker
-- A second reduction of the same statement: R2 (merged) isolates an integer core. This file isolates the disjoint collisions.
-- Credit: @palvimaki
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
Sums of three `k`-th powers: only the disjoint collisions matter

The target asks for `f_{k,3}(x) ≫ x^(3/k - ε)` for every `k ≥ 3`, where `f_{k,3}(x)` counts the
`n ≤ x` that are sums of three `k`-th powers.

Write `D_k(B)` for the number of pairs of triples in `[1, B]^3` with equal sums of `k`-th powers in
which no entry of one triple is an entry of the other triple (the disjoint collisions).

* `H1` (open core): `D_k(B) = O(B^(3 + ε))` for every `ε > 0` and the exponents `3 ≤ k < 26`.
* `H2` (known, deep): `D_k(B) = O(B^(3 - δ))` for some `δ > 0` and `k ≥ 26`. A disjoint pair is not
  a permutation, so this follows from P. Salberger, *Counting rational points on hypersurfaces of
  low dimension*, Ann. Sci. École Norm. Sup. 38 (2005), 93-115, Corollary 4.6 and Remark 4.7. For
  `k ≥ 33` it follows from T. D. Browning and D. R. Heath-Brown, *Equal sums of three powers*,
  Invent. Math. 157 (2004), 553-573.

`main` adds an elementary bound. The collisions of two triples that share an entry are
`O(B^(3 + ε))` for every `ε > 0` and every `k ≥ 3`: a shared entry leaves two powers, and an
integer `n` has at most `c_N * n^(1/N)` divisors. With Cauchy-Schwarz the `B^3` triples then have
`≫ B^(3 - δ)` distinct sums, all at most `3 B^k`. Taking `B = ⌊x^(1/k) / 3⌋` gives
`f_{k,3}(x) ≫ x^(3/k - ε)`.
-/

namespace OMA.R_Erdos325_erdos_325_variants_weaker_R3

open Asymptotics Filter Finset

/-- The step `(a + 1) ^ k - a ^ k` as a binomial sum. -/
private lemma step_eq (k a : ℕ) :
    (a + 1) ^ k - a ^ k = ∑ i ∈ Finset.range k, k.choose i * a ^ i := by
  have h1 : (a + 1) ^ k = (∑ i ∈ Finset.range k, a ^ i * k.choose i) + a ^ k := by
    rw [add_pow, Finset.sum_range_succ]
    simp only [Nat.cast_one, Nat.cast_id, one_pow, mul_one, Nat.sub_self, Nat.choose_self]
  rw [h1, Nat.add_sub_cancel_right]
  exact Finset.sum_congr rfl fun i _ => mul_comm (a ^ i) (k.choose i)

/-- For `k ≥ 2` the step `(a + 1) ^ k - a ^ k` is strictly increasing in `a`. -/
private lemma step_lt (k a b : ℕ) (hk : 2 ≤ k) (hab : a < b) :
    (a + 1) ^ k - a ^ k < (b + 1) ^ k - b ^ k := by
  rw [step_eq, step_eq]
  apply Finset.sum_lt_sum
  · intro i _
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hab.le i)
  · refine ⟨1, Finset.mem_range.mpr (by omega), ?_⟩
    simp only [Nat.choose_one_right, pow_one]
    exact Nat.mul_lt_mul_of_pos_left hab (by omega)

/-- The map `y ↦ (y + h) ^ k - y ^ k` is strictly increasing at successor steps. -/
private lemma succ_lt (k y h : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h) :
    (y + h) ^ k - y ^ k < (y + h + 1) ^ k - (y + 1) ^ k := by
  have h1 := step_lt k y (y + h) hk (Nat.lt_add_of_pos_right (by omega))
  have h2 : y ^ k ≤ (y + h) ^ k := Nat.pow_le_pow_left (Nat.le_add_right y h) k
  have h3 : (y + 1) ^ k ≤ (y + h + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  have h4 : y ^ k ≤ (y + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ y) k
  have h5 : (y + h) ^ k ≤ (y + h + 1) ^ k := Nat.pow_le_pow_left (by omega) k
  omega

/-- For `k ≥ 2` and `h ≥ 1` the function `y ↦ (y + h) ^ k - y ^ k` is strictly increasing. -/
private lemma pow_sub_pow_lt (k y y' h : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h) (hlt : y < y') :
    (y + h) ^ k - y ^ k < (y' + h) ^ k - y' ^ k := by
  have H : StrictMono (fun n : ℕ => (n + h) ^ k - n ^ k) :=
    strictMono_nat_of_lt_succ (fun n => by
      rw [Nat.add_right_comm]
      exact succ_lt k n h hk hh)
  exact H hlt

/-- Small primes, real version: the `N`-th power of `e + 1` is at most `N ^ N` times `2 ^ e`. -/
private lemma small_prime_real (N e : ℕ) (hN : 1 ≤ N) :
    ((e + 1 : ℕ) : ℝ) ^ N ≤ ((N ^ N : ℕ) : ℝ) * (2 : ℝ) ^ (e : ℕ) := by
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hq : e / N < 2 ^ (e / N) := Nat.lt_two_pow_self
  have hqR : ((e / N : ℕ) : ℝ) ≤ (e : ℝ) / (N : ℝ) := Nat.cast_div_le
  have hmod : e % N < N := Nat.mod_lt e (by omega)
  have hdiv : N * (e / N) + e % N = e := Nat.div_add_mod e N
  have h1 : e + 1 ≤ N * (e / N) + N := by omega
  have h2 : N * (e / N) + N = N * (e / N + 1) := by ring
  have h3 : N * (e / N + 1) ≤ N * 2 ^ (e / N) :=
    Nat.mul_le_mul_left N (by omega)
  have h4 : e + 1 ≤ N * 2 ^ (e / N) := by omega
  have h4' : ((e + 1 : ℕ) : ℝ) ≤ ((N * 2 ^ (e / N) : ℕ) : ℝ) := by exact_mod_cast h4
  rw [Nat.cast_mul, Nat.cast_pow] at h4'
  have h4R : ((e + 1 : ℕ) : ℝ) ≤ (N : ℝ) * (2 : ℝ) ^ ((e / N : ℕ) : ℝ) := by
    rwa [← Real.rpow_natCast] at h4'
  have h5 : ((2 : ℝ) ^ ((e / N : ℕ) : ℝ)) ≤ (2 : ℝ) ^ ((e : ℝ) / (N : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hqR
  have h6 : ((e + 1 : ℕ) : ℝ) ≤ (N : ℝ) * ((2 : ℝ) ^ ((e : ℝ) / (N : ℝ))) :=
    h4R.trans (mul_le_mul_of_nonneg_left h5 (by positivity))
  have h7 : ((e + 1 : ℕ) : ℝ) ^ N
      ≤ ((N : ℝ) * ((2 : ℝ) ^ ((e : ℝ) / (N : ℝ)))) ^ N :=
    pow_le_pow_left₀ (by positivity) h6 N
  have hId : ((N : ℝ) * ((2 : ℝ) ^ ((e : ℝ) / (N : ℝ)))) ^ N
      = ((N ^ N : ℕ) : ℝ) * (2 : ℝ) ^ (e : ℕ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast (x := (2 : ℝ)) (by norm_num) ((e : ℝ) / (N : ℝ)) N,
      div_mul_cancel₀ ((e : ℝ)) hN0.ne', ← Real.rpow_natCast (2 : ℝ) e, Nat.cast_pow]
  rw [hId] at h7
  exact h7

/-- Small primes: the `N`-th power of `e + 1` is at most `N ^ N` times `2 ^ e`. -/
private lemma small_prime (N e : ℕ) (hN : 1 ≤ N) : (e + 1) ^ N ≤ N ^ N * 2 ^ e := by
  have h := small_prime_real N e hN
  have h' : (((e + 1) ^ N : ℕ) : ℝ) ≤ ((N ^ N * 2 ^ e : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_pow (e + 1) N, Nat.cast_pow 2 e]
    exact h
  exact Nat.cast_le.mp h'

/-- Large primes: for `2 ^ N ≤ p`, the `N`-th power of `e + 1` is at most `p ^ e`. -/
private lemma big_prime (N e p : ℕ) (hp : 2 ^ N ≤ p) : (e + 1) ^ N ≤ p ^ e := by
  have h1 : e + 1 ≤ 2 ^ e := Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := e))
  calc (e + 1) ^ N ≤ (2 ^ e) ^ N := Nat.pow_le_pow_left h1 N
    _ = (2 ^ N) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    _ ≤ p ^ e := Nat.pow_le_pow_left hp e

/-- Each prime factor `p` with exponent `e` contributes `(e + 1) ^ N ≤ c * p ^ e`. -/
private lemma per_prime (N e p : ℕ) (hN : 1 ≤ N) (hp : 2 ≤ p) :
    (e + 1) ^ N ≤ (if p < 2 ^ N then N ^ N else 1) * p ^ e := by
  by_cases h : p < 2 ^ N
  · rw [if_pos h]
    calc (e + 1) ^ N ≤ N ^ N * 2 ^ e := small_prime N e hN
      _ ≤ N ^ N * p ^ e := Nat.mul_le_mul_left (N ^ N) (Nat.pow_le_pow_left hp e)
  · rw [if_neg h]
    have hp2 : 2 ^ N ≤ p := by omega
    calc (e + 1) ^ N ≤ p ^ e := big_prime N e p hp2
      _ = 1 * p ^ e := (one_mul _).symm

/-- The product of the constants is at most `(N ^ N) ^ (2 ^ N)`. -/
private lemma const_prod (N : ℕ) (hN : 1 ≤ N) (S : Finset ℕ) :
    ∏ p ∈ S, (if p < 2 ^ N then N ^ N else 1) ≤ (N ^ N) ^ (2 ^ N) := by
  have h1 : (∏ p ∈ S, (if p < 2 ^ N then N ^ N else 1))
      = (N ^ N) ^ ((S.filter (fun p => p < 2 ^ N)).card) := by
    rw [← Finset.prod_filter, Finset.prod_const]
  have h2 : (S.filter (fun p => p < 2 ^ N)) ⊆ Finset.Iio (2 ^ N) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_Iio.mpr hp.2
  have h3 : (S.filter (fun p => p < 2 ^ N)).card ≤ 2 ^ N :=
    le_trans (Finset.card_le_card h2) (Nat.card_Iio (2 ^ N)).le
  have h4 : 1 ≤ N ^ N := Nat.one_le_pow N N (by omega)
  rw [h1]
  exact Nat.pow_le_pow_right (by omega) h3

/-- The `N`-th power of the number of divisors of `n` is at most a constant times `n`. -/
private lemma divisor_bound (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ^ N ≤ (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) * (n : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  have hcard : n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
    Nat.card_divisors hn0
  have hprod : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    (Nat.prod_primeFactors_pow_factorization hn0).symm
  have key : (n.divisors.card) ^ N ≤ (N ^ N) ^ (2 ^ N) * n := by
    rw [hcard, ← Finset.prod_pow]
    calc (∏ p ∈ n.primeFactors, (n.factorization p + 1) ^ N)
        ≤ ∏ p ∈ n.primeFactors,
            ((if p < 2 ^ N then N ^ N else 1) * p ^ n.factorization p) := by
          apply Finset.prod_le_prod'
          intro p hp
          have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
          exact per_prime N (n.factorization p) p hN hp2
      _ = (∏ p ∈ n.primeFactors, (if p < 2 ^ N then N ^ N else 1)) *
            (∏ p ∈ n.primeFactors, p ^ n.factorization p) :=
        Finset.prod_mul_distrib
      _ ≤ (N ^ N) ^ (2 ^ N) * n := by
        rw [hprod]
        exact Nat.mul_le_mul_right n (const_prod N hN n.primeFactors)
  have keyR : (((n.divisors.card) ^ N : ℕ) : ℝ) ≤ (((N ^ N) ^ (2 ^ N) * n : ℕ) : ℝ) := by
    exact_mod_cast key
  rw [Nat.cast_pow, Nat.cast_mul] at keyR
  exact keyR

/-- Cauchy-Schwarz: a map on a finite set has few values only if it has many collisions. -/
lemma card_sq_le_card_image_mul {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℕ) :
    S.card ^ 2 ≤ (S.image f).card * ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card := by
  have h1 : S.card = ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card :=
    card_eq_sum_card_fiberwise (fun a ha => mem_coe.2 (mem_image_of_mem f (mem_coe.1 ha)))
  have h2 : ((S ×ˢ S).filter (fun p => f p.1 = f p.2)).card
      = ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card ^ 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p : α × α => f p.1) (t := S.image f)]
    · refine sum_congr rfl fun n _ => ?_
      rw [sq, ← card_product]
      congr 1
      ext ⟨a, b⟩
      simp only [mem_filter, mem_product]
      constructor
      · rintro ⟨⟨⟨ha, hb⟩, hab⟩, hn⟩
        exact ⟨⟨ha, hn⟩, hb, hab.symm.trans hn⟩
      · rintro ⟨⟨ha, hna⟩, hb, hnb⟩
        exact ⟨⟨⟨ha, hb⟩, hna.trans hnb.symm⟩, hna⟩
    · intro p hp
      have hp' := (mem_filter.1 (mem_coe.1 hp)).1
      exact mem_coe.2 (mem_image_of_mem f (mem_product.1 hp').1)
  rw [h2]
  calc S.card ^ 2 = (∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card) ^ 2 := by rw [← h1]
    _ ≤ (S.image f).card * ∑ n ∈ S.image f, (S.filter (fun a => f a = n)).card ^ 2 := by
        simpa using sq_sum_le_card_mul_sum_sq (s := S.image f)
          (f := fun n => (S.filter (fun a => f a = n)).card)

/-- The cube `[1, B]^3` has `B ^ 3` points. -/
lemma card_cube (B : ℕ) : (Fintype.piFinset fun _ : Fin 3 => Icc 1 B).card = B ^ 3 := by
  simp

/-- Two functions on `Fin 3` that agree at `i` and at the two other points are equal. -/
lemma eq_of_succAbove (i : Fin 3) (t u : Fin 3 → ℕ) (hi : t i = u i)
    (h : ∀ l : Fin 2, t (i.succAbove l) = u (i.succAbove l)) : t = u := by
  funext x
  by_cases hx : x = i
  · subst hx
    exact hi
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hx
    exact h l

/-- The sums of three `k`-th powers of integers in `[1, B]` are counted by the target. -/
lemma card_image_le (k B x : ℕ) (h : 3 * B ^ k ≤ x) :
    ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B).image (fun t : Fin 3 → ℕ => ∑ l, t l ^ k)).card ≤
      Erdos325.cardIsSumThreePowerBelow k x := by
  unfold Erdos325.cardIsSumThreePowerBelow
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Iic x).subset fun n hn => hn.1)
  intro n hn
  obtain ⟨t, ht, rfl⟩ := mem_image.1 (mem_coe.1 hn)
  have ht1 : t 0 ∈ Icc 1 B := Fintype.mem_piFinset.1 ht 0
  have ht2 : t 1 ∈ Icc 1 B := Fintype.mem_piFinset.1 ht 1
  have ht3 : t 2 ∈ Icc 1 B := Fintype.mem_piFinset.1 ht 2
  simp only [mem_Icc] at ht1 ht2 ht3
  have ha := Nat.pow_le_pow_left ht1.2 k
  have hb := Nat.pow_le_pow_left ht2.2 k
  have hc := Nat.pow_le_pow_left ht3.2 k
  refine ⟨?_, t 0, t 1, t 2, ?_⟩
  · show (∑ l, t l ^ k) ≤ x
    rw [Fin.sum_univ_three]
    omega
  · simp only [Fin.sum_univ_three]

/-- The choice `B = ⌊x^(1/k) / 3⌋`. -/
lemma exists_B (k : ℕ) (hk : 1 ≤ k) (x : ℕ) (hx : 6 ^ k ≤ x) :
    ∃ B : ℕ, 1 ≤ B ∧ 3 * B ^ k ≤ x ∧ (x : ℝ) ^ (3 / k : ℝ) ≤ 216 * (B : ℝ) ^ 3 := by
  have hk0 : k ≠ 0 := by omega
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (x : ℝ) ^ ((k : ℝ)⁻¹) := ⟨_, rfl⟩
  have hyk : y ^ k = x := by rw [hy]; exact Real.rpow_inv_natCast_pow hx0 hk0
  have hy0 : 0 ≤ y := by rw [hy]; exact Real.rpow_nonneg hx0 _
  have hy6 : 6 ≤ y := by
    have h6 : ((6 : ℝ) ^ k) ^ ((k : ℝ)⁻¹) = 6 := Real.pow_rpow_inv_natCast (by norm_num) hk0
    rw [hy, ← h6]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hx) (by positivity)
  have hfl : (⌊y / 3⌋₊ : ℝ) ≤ y / 3 := Nat.floor_le (by positivity)
  have hlt : y / 3 < ⌊y / 3⌋₊ + 1 := Nat.lt_floor_add_one _
  have hB1 : 1 ≤ ⌊y / 3⌋₊ := Nat.le_floor (by push_cast; linarith)
  have hB1' : (1 : ℝ) ≤ ⌊y / 3⌋₊ := by exact_mod_cast hB1
  refine ⟨⌊y / 3⌋₊, hB1, ?_, ?_⟩
  · have h1 : (3 * (⌊y / 3⌋₊ : ℝ)) ^ k ≤ y ^ k :=
      pow_le_pow_left₀ (by positivity) (by linarith) k
    have h2 : 3 * (⌊y / 3⌋₊ : ℝ) ^ k ≤ (3 * (⌊y / 3⌋₊ : ℝ)) ^ k := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hk0) (by positivity)
    have h3 : 3 * (⌊y / 3⌋₊ : ℝ) ^ k ≤ x := (h2.trans h1).trans hyk.le
    exact_mod_cast h3
  · have hxy : (x : ℝ) ^ (3 / k : ℝ) = y ^ 3 := by
      rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul hx0]
      congr 1
      push_cast
      ring
    rw [hxy]
    calc y ^ 3 ≤ (6 * (⌊y / 3⌋₊ : ℝ)) ^ 3 := pow_le_pow_left₀ hy0 (by linarith) 3
      _ = 216 * (⌊y / 3⌋₊ : ℝ) ^ 3 := by ring

/-- The divisor bound as a real bound with the power `1 / N` saved. -/
lemma divisor_root (N n : ℕ) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    (n.divisors.card : ℝ) ≤
      (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
  have hN0 : N ≠ 0 := by
    omega
  have hnR : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hcR : (0 : ℝ) ≤ (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hexp : ((1 : ℝ) / (N : ℝ)) * (N : ℝ) = 1 := by
    field_simp
  have key : ((((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) *
      (n : ℝ) ^ ((1 : ℝ) / (N : ℝ))) ^ N =
      (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) * (n : ℝ) := by
    rw [mul_pow, ← Real.rpow_mul_natCast hcR _ N, hexp, ← Real.rpow_mul_natCast hnR _ N, hexp]
    simp only [Real.rpow_one]
  refine le_of_pow_le_pow_left₀ hN0 (by positivity) ?_
  rw [key]
  exact_mod_cast divisor_bound N n hN hn

/-- If `x ^ k + y ^ k = z ^ k + w ^ k` and `z < x`, then `h = w - y` is positive, `h` divides
`x ^ k - z ^ k`, and `(y + h) ^ k - y ^ k = x ^ k - z ^ k`. -/
lemma fiber_arith (k x y z w : ℕ) (hk : 1 ≤ k) (hlt : z < x)
    (h : x ^ k + y ^ k = z ^ k + w ^ k) :
    0 < w - y ∧ w - y ∣ x ^ k - z ^ k ∧ (y + (w - y)) ^ k - y ^ k = x ^ k - z ^ k ∧
      x ^ k - z ^ k ≠ 0 := by
  have hk0 : k ≠ 0 := by
    omega
  have hxz : z ^ k < x ^ k := Nat.pow_lt_pow_left hlt hk0
  have hyw : y < w := by
    by_contra hc
    push Not at hc
    have := Nat.pow_le_pow_left hc k
    omega
  have hsub : y + (w - y) = w := by
    omega
  have hdvd : w - y ∣ w ^ k - y ^ k := Nat.sub_dvd_pow_sub_pow w y k
  have heq : (y + (w - y)) ^ k - y ^ k = x ^ k - z ^ k := by
    rw [hsub]
    omega
  refine ⟨by omega, ?_, heq, by omega⟩
  rw [← heq, hsub]
  exact hdvd

/-- For `k ≥ 2` and `h ≥ 1`, a solution `y` of `(y + h) ^ k - y ^ k = x ^ k - z ^ k` is unique. -/
lemma fiber_unique (k x z y y' h : ℕ) (hk : 2 ≤ k) (hh : 1 ≤ h)
    (hy : (y + h) ^ k - y ^ k = x ^ k - z ^ k)
    (hy' : (y' + h) ^ k - y' ^ k = x ^ k - z ^ k) : y = y' := by
  rcases lt_trichotomy y y' with hlt | heq | hgt
  · exact absurd hy (by linarith [pow_sub_pow_lt k y y' h hk hh hlt])
  · exact heq
  · exact absurd hy' (by linarith [pow_sub_pow_lt k y' y h hk hh hgt])

/-- Two pairs `(x, y)`, `(z, w)` in `[1, B]^2` with `x ^ k + y ^ k = z ^ k + w ^ k`: at most
`B ^ 2 * (1 + 2 * c * B ^ (k / N))`, where `c` bounds the number of divisors of `n` by
`c * n ^ (1 / N)`. -/
lemma two_power_count (k B N : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)))
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∈ T ↔
      (q ∈ (Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B) ∧
        q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)) :
    (T.card : ℝ) ≤ (B : ℝ) ^ 2 * (1 + 2 * c * (B : ℝ) ^ ((k : ℝ) / (N : ℝ))) := by
  have hk1 : 1 ≤ k := by
    omega
  have hk0 : k ≠ 0 := by
    omega
  have hmem : ∀ q ∈ T,
      q.1.1 ∈ Icc 1 B ∧ q.1.2 ∈ Icc 1 B ∧ q.2.1 ∈ Icc 1 B ∧ q.2.2 ∈ Icc 1 B := by
    intro q hq
    obtain ⟨h1, -⟩ := (hT q).1 hq
    have h2 := mem_product.1 h1
    have h3 := mem_product.1 h2.1
    have h4 := mem_product.1 h2.2
    exact ⟨h3.1, h3.2, h4.1, h4.2⟩
  have hsplit : T ⊆ (T.filter fun q => q.2.1 = q.1.1) ∪
      ((T.filter fun q => q.2.1 < q.1.1) ∪ (T.filter fun q => q.1.1 < q.2.1)) := by
    intro q hq
    rcases lt_trichotomy q.2.1 q.1.1 with hlt | heq | hgt
    · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨hq, hlt⟩))
    · exact mem_union_left _ (mem_filter.2 ⟨hq, heq⟩)
    · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨hq, hgt⟩))
  have h01 : (T.filter (fun q => q.2.1 = q.1.1)).card ≤ B ^ 2 := by
    refine (Finset.card_le_card_of_injOn (t := (Icc 1 B) ×ˢ (Icc 1 B))
      (fun q : (ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.1.2)) ?_ ?_).trans ?_
    · intro q hq
      obtain ⟨hq1, -⟩ := mem_filter.1 hq
      have hm := hmem q hq1
      exact mem_product.2 ⟨hm.1, hm.2.1⟩
    · intro q hq q' hq' hmap
      obtain ⟨hq1, hzz⟩ := mem_filter.1 hq
      obtain ⟨hq1', hzz'⟩ := mem_filter.1 hq'
      obtain ⟨-, heq⟩ := (hT q).1 hq1
      obtain ⟨-, heq'⟩ := (hT q').1 hq1'
      have hxx : q.1.1 = q'.1.1 := congrArg Prod.fst hmap
      have hyy : q.1.2 = q'.1.2 := congrArg Prod.snd hmap
      have hww : q.2.2 = q'.2.2 := by
        have e1 : q.2.2 ^ k = q.1.2 ^ k := by
          rw [hzz] at heq
          omega
        have e2 : q'.2.2 ^ k = q'.1.2 ^ k := by
          rw [hzz'] at heq'
          omega
        have e3 : q.2.2 ^ k = q'.2.2 ^ k := by
          rw [e1, e2, hyy]
        exact Nat.pow_left_injective hk0 e3
      have hzz2 : q.2.1 = q'.2.1 := by
        rw [hzz, hzz', hxx]
      exact Prod.ext (Prod.ext hxx hyy) (Prod.ext hzz2 hww)
    · exact le_of_eq (by simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel, sq])
  obtain ⟨P, hPdef⟩ : ∃ P : Finset (ℕ × ℕ × ℕ),
      P = (Icc 1 B ×ˢ Icc 1 B).biUnion
        (fun a : ℕ × ℕ => (a.1 ^ k - a.2 ^ k : ℕ).divisors.image (fun h => (a.1, a.2, h))) :=
    ⟨_, rfl⟩
  have h02 : (T.filter (fun q : (ℕ × ℕ) × ℕ × ℕ => q.2.1 < q.1.1)).card ≤ P.card := by
    rw [hPdef]
    refine Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × ℕ × ℕ => (q.1.1, q.2.1, q.2.2 - q.1.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq1, hlt⟩ := mem_filter.1 hq
      obtain ⟨-, heq⟩ := (hT q).1 hq1
      have hm := hmem q hq1
      obtain ⟨-, hdvd, -, hne⟩ := fiber_arith k q.1.1 q.1.2 q.2.1 q.2.2 hk1 hlt heq
      refine mem_biUnion.2 ⟨(q.1.1, q.2.1), mem_product.2 ⟨hm.1, hm.2.2.1⟩, ?_⟩
      exact mem_image.2 ⟨q.2.2 - q.1.2, Nat.mem_divisors.2 ⟨hdvd, hne⟩, rfl⟩
    · intro q hq q' hq' hmap
      obtain ⟨hq1, hlt⟩ := mem_filter.1 hq
      obtain ⟨-, heq⟩ := (hT q).1 hq1
      obtain ⟨hq1', hlt'⟩ := mem_filter.1 hq'
      obtain ⟨-, heq'⟩ := (hT q').1 hq1'
      obtain ⟨hpos, -, heqA, -⟩ := fiber_arith k q.1.1 q.1.2 q.2.1 q.2.2 hk1 hlt heq
      obtain ⟨hpos', -, heqA', -⟩ := fiber_arith k q'.1.1 q'.1.2 q'.2.1 q'.2.2 hk1 hlt' heq'
      have hmap' : (q.1.1, q.2.1, q.2.2 - q.1.2) = (q'.1.1, q'.2.1, q'.2.2 - q'.1.2) := hmap
      injection hmap' with hxx hpair
      injection hpair with hzz hH
      rw [← hxx, ← hzz] at heqA'
      have hy : q.1.2 = q'.1.2 :=
        fiber_unique k q.1.1 q.2.1 q.1.2 q'.1.2 (q.2.2 - q.1.2) hk (by omega) heqA
          (by rw [hH]; exact heqA')
      have hw : q.2.2 = q'.2.2 := by
        omega
      exact Prod.ext (Prod.ext hxx hy) (Prod.ext hzz hw)
  have h03 : (T.filter (fun q : (ℕ × ℕ) × ℕ × ℕ => q.1.1 < q.2.1)).card ≤ P.card := by
    rw [hPdef]
    refine Finset.card_le_card_of_injOn
      (fun q : (ℕ × ℕ) × ℕ × ℕ => (q.2.1, q.1.1, q.1.2 - q.2.2)) ?_ ?_
    · intro q hq
      obtain ⟨hq1, hlt⟩ := mem_filter.1 hq
      obtain ⟨-, heq⟩ := (hT q).1 hq1
      have hm := hmem q hq1
      obtain ⟨-, hdvd, -, hne⟩ := fiber_arith k q.2.1 q.2.2 q.1.1 q.1.2 hk1 hlt (by omega)
      refine mem_biUnion.2 ⟨(q.2.1, q.1.1), mem_product.2 ⟨hm.2.2.1, hm.1⟩, ?_⟩
      exact mem_image.2 ⟨q.1.2 - q.2.2, Nat.mem_divisors.2 ⟨hdvd, hne⟩, rfl⟩
    · intro q hq q' hq' hmap
      obtain ⟨hq1, hlt⟩ := mem_filter.1 hq
      obtain ⟨-, heq⟩ := (hT q).1 hq1
      obtain ⟨hq1', hlt'⟩ := mem_filter.1 hq'
      obtain ⟨-, heq'⟩ := (hT q').1 hq1'
      obtain ⟨hpos, -, heqA, -⟩ := fiber_arith k q.2.1 q.2.2 q.1.1 q.1.2 hk1 hlt (by omega)
      obtain ⟨hpos', -, heqA', -⟩ := fiber_arith k q'.2.1 q'.2.2 q'.1.1 q'.1.2 hk1 hlt' (by omega)
      have hmap' : (q.2.1, q.1.1, q.1.2 - q.2.2) = (q'.2.1, q'.1.1, q'.1.2 - q'.2.2) := hmap
      injection hmap' with hzz hpair
      injection hpair with hxx hH
      rw [← hzz, ← hxx] at heqA'
      have hw : q.2.2 = q'.2.2 :=
        fiber_unique k q.2.1 q.1.1 q.2.2 q'.2.2 (q.1.2 - q.2.2) hk (by omega) heqA
          (by rw [hH]; exact heqA')
      have hy : q.1.2 = q'.1.2 := by
        omega
      exact Prod.ext (Prod.ext hxx hy) (Prod.ext hzz hw)
  have hP : (P.card : ℝ) ≤ (B : ℝ) ^ 2 * (c * ((B ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ))) := by
    rw [hPdef]
    have h1 : ((Icc 1 B ×ˢ Icc 1 B).biUnion
        (fun a : ℕ × ℕ => (a.1 ^ k - a.2 ^ k : ℕ).divisors.image (fun h => (a.1, a.2, h)))).card ≤
        ∑ a ∈ Icc 1 B ×ˢ Icc 1 B,
          ((a.1 ^ k - a.2 ^ k : ℕ).divisors.image (fun h => (a.1, a.2, h))).card :=
      card_biUnion_le
    have h1' := (Nat.cast_le (α := ℝ)).2 h1
    push_cast at h1'
    refine h1'.trans ?_
    have hB : ∀ a : ℕ × ℕ, a ∈ Icc 1 B ×ˢ Icc 1 B →
        c * ((a.1 ^ k - a.2 ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) ≤
          c * (((B ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ))) :=
      fun a ha => mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _)
          (by
            have ha1 : 1 ≤ a.1 ∧ a.1 ≤ B := by
              simpa using (mem_product.1 ha).1
            have hle : a.1 ^ k - a.2 ^ k ≤ B ^ k := by
              have := Nat.pow_le_pow_left ha1.2 k
              omega
            exact_mod_cast hle)
          (div_nonneg (by norm_num) (Nat.cast_nonneg N))) hc0
    have hC : (∑ a ∈ Icc 1 B ×ˢ Icc 1 B, c * (((B ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)))) =
        ((B : ℝ) ^ 2) * (c * (((B ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)))) := by
      rw [sum_const, card_product, Nat.card_Icc]
      simp only [nsmul_eq_mul]
      push_cast
      ring
    exact (Finset.sum_le_sum fun a _ =>
      (Nat.cast_le.2 Finset.card_image_le).trans (hc _)).trans
        ((Finset.sum_le_sum hB).trans (le_of_eq hC))
  have hBk : ((B ^ k : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) = (B : ℝ) ^ ((k : ℝ) / (N : ℝ)) := by
    have hBpos : (0 : ℝ) < (B : ℝ) := by
      exact_mod_cast (show 0 < B by omega)
    rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]
    congr 1
    ring
  rw [hBk] at hP
  have hsum : T.card ≤ B ^ 2 + (P.card + P.card) :=
    ((card_le_card hsplit).trans (card_union_le _ _)).trans
      ((Nat.add_le_add_left (card_union_le _ _) _).trans
        (Nat.add_le_add h01 (Nat.add_le_add h02 h03)))
  have hsum' := (Nat.cast_le (α := ℝ)).2 hsum
  push_cast at hsum'
  calc (T.card : ℝ) ≤ (B : ℝ) ^ 2 + ((P.card : ℝ) + (P.card : ℝ)) := hsum'
    _ ≤ (B : ℝ) ^ 2 + ((B : ℝ) ^ 2 * (c * (B : ℝ) ^ ((k : ℝ) / (N : ℝ))) +
        (B : ℝ) ^ 2 * (c * (B : ℝ) ^ ((k : ℝ) / (N : ℝ)))) := by
      linarith
    _ = (B : ℝ) ^ 2 * (1 + 2 * c * (B : ℝ) ^ ((k : ℝ) / (N : ℝ))) := by
      ring

/-- A triple with the entry `v` at the position `i` and a triple with the entry `v` at the
position `j` that have equal sums of `k`-th powers give a pair of pairs with equal sums. -/
lemma fiber_card_le (k B : ℕ) (i j : Fin 3) (v : ℕ) (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∈ T ↔
      (q ∈ (Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B) ∧
        q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)) :
    (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = v ∧ p.2 j = v).card ≤ T.card := by
  refine Finset.card_le_card_of_injOn
    (fun p => ((p.1 (i.succAbove 0), p.1 (i.succAbove 1)), (p.2 (j.succAbove 0), p.2 (j.succAbove 1)))) ?_ ?_
  · intro p hp
    obtain ⟨hmem, heq, hi, hj⟩ := mem_filter.1 hp
    obtain ⟨h1, h2⟩ := mem_product.1 hmem
    have h1i : ∀ l : Fin 2, p.1 (i.succAbove l) ∈ Icc 1 B := fun l => Fintype.mem_piFinset.1 h1 _
    have h2j : ∀ l : Fin 2, p.2 (j.succAbove l) ∈ Icc 1 B := fun l => Fintype.mem_piFinset.1 h2 _
    refine Finset.mem_coe.2 ((hT _).2 ⟨mem_product.2 ⟨mem_product.2 ⟨h1i 0, h1i 1⟩,
      mem_product.2 ⟨h2j 0, h2j 1⟩⟩, ?_⟩)
    have e1 := Fin.sum_univ_succAbove (fun l => p.1 l ^ k) i
    have e2 := Fin.sum_univ_succAbove (fun l => p.2 l ^ k) j
    simp only [Fin.sum_univ_two] at e1 e2
    rw [hi] at e1
    rw [hj] at e2
    rw [heq] at e1
    show p.1 (i.succAbove 0) ^ k + p.1 (i.succAbove 1) ^ k =
      p.2 (j.succAbove 0) ^ k + p.2 (j.succAbove 1) ^ k
    linarith
  · intro p hp q hq hmap
    obtain ⟨-, heq, hi, hj⟩ := mem_filter.1 hp
    obtain ⟨-, heq', hi', hj'⟩ := mem_filter.1 hq
    have hA := congrArg Prod.fst hmap
    have hB := congrArg Prod.snd hmap
    have a1 := congrArg Prod.fst hA
    have a2 := congrArg Prod.snd hA
    have b1 := congrArg Prod.fst hB
    have b2 := congrArg Prod.snd hB
    have ht : p.1 = q.1 :=
      eq_of_succAbove i p.1 q.1 (hi.trans hi'.symm) (fun l => by fin_cases l <;> assumption)
    have hu : p.2 = q.2 :=
      eq_of_succAbove j p.2 q.2 (hj.trans hj'.symm) (fun l => by fin_cases l <;> assumption)
    exact Prod.ext ht hu

/-- The colliding pairs of triples in `[1, B]^3` that share the entry `v` at the positions `i`
and `j` are at most `B` times the number of the pairs of pairs with equal sums of `k`-th powers. -/
lemma fiber_sum_le (k B : ℕ) (i j : Fin 3) (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∈ T ↔
      (q ∈ (Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B) ∧
        q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)) :
    (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = p.2 j).card ≤ B * T.card := by
  have hsub : (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = p.2 j) ⊆ (Icc 1 B).biUnion
      (fun v => ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = v ∧ p.2 j = v) := by
    intro p hp
    obtain ⟨hmem, heq, hi⟩ := mem_filter.1 hp
    have hv : p.1 i ∈ Icc 1 B := Fintype.mem_piFinset.1 (mem_product.1 hmem).1 i
    exact mem_biUnion.2 ⟨p.1 i, hv, mem_filter.2 ⟨hmem, heq, rfl, hi.symm⟩⟩
  calc _ ≤ ((Icc 1 B).biUnion
        (fun v => ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = v ∧ p.2 j = v)).card :=
      card_le_card hsub
    _ ≤ ∑ v ∈ Icc 1 B, ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = v ∧ p.2 j = v)).card :=
      card_biUnion_le (s := Icc 1 B) (t := fun v => ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 i = v ∧ p.2 j = v)
    _ ≤ ∑ v ∈ Icc 1 B, T.card :=
      sum_le_sum (fun v _ => fiber_card_le k B i j v T hT)
    _ = B * T.card := by
      simp

/-- The colliding pairs of triples in `[1, B]^3` that share an entry are at most the sum, over the
9 pairs of positions, of the colliding pairs that share an entry at these positions. -/
lemma shared_le_union (k B : ℕ) :
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
      (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card) ≤
      ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)), ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2)).card := by
  have hsub : (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j) ⊆
      (univ.biUnion (fun ij : Fin 3 × Fin 3 =>
        ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2)) := by
    intro p hp
    obtain ⟨hmem, heq, i, j, hij⟩ := mem_filter.1 hp
    exact mem_biUnion.2 ⟨(i, j), mem_univ _, mem_filter.2 ⟨hmem, heq, hij⟩⟩
  calc _ ≤ ((univ.biUnion (fun ij : Fin 3 × Fin 3 =>
          ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
            (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
          fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
            (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2))).card :=
      card_le_card hsub
    _ ≤ ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)), ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2)).card :=
      card_biUnion_le (s := (univ : Finset (Fin 3 × Fin 3))) (t := fun ij : Fin 3 × Fin 3 =>
          ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
            (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
          fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
            (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2)

/-- The colliding pairs of triples in `[1, B]^3` that share an entry are at most `9 * B` times the
number of the pairs of pairs with equal sums of `k`-th powers. -/
lemma shared_le (k B : ℕ) (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∈ T ↔
      (q ∈ (Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B) ∧
        q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k)) :
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card : ℝ) ≤
      (B : ℝ) * 9 * ((T.card : ℝ)) := by
  have hmain : ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
      (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card) ≤
      B * 9 * T.card := by
    calc _ ≤ ∑ ij ∈ (univ : Finset (Fin 3 × Fin 3)), ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
            (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
          fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
            (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ p.1 ij.1 = p.2 ij.2)).card :=
        shared_le_union k B
      _ ≤ ∑ ij : Fin 3 × Fin 3, B * T.card :=
        sum_le_sum (fun ij _ => fiber_sum_le k B ij.1 ij.2 T hT)
      _ = B * 9 * T.card := by
        rw [show (∑ ij : Fin 3 × Fin 3, (B * T.card : ℕ)) = 9 * (B * T.card) by simp]
        ring
  exact_mod_cast hmain

/-- Cauchy-Schwarz: if all the collisions in a set of `B ^ 3` points are at most `D * B ^ (3 + δ)`,
then the points have at least `B ^ (3 - δ) / D` distinct values. -/
lemma cube_le_card_image (B : ℕ) (hB : 1 ≤ B) (S : Finset (Fin 3 → ℕ)) (f : (Fin 3 → ℕ) → ℕ)
    (hS : S.card = B ^ 3) (δ D : ℝ)
    (h : (((S ×ˢ S).filter fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => f p.1 = f p.2).card : ℝ) ≤
      D * (B : ℝ) ^ (3 + δ)) :
    (B : ℝ) ^ (3 - δ) ≤ D * ((S.image f).card : ℝ) := by
  have hbp : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast (show 0 < B by omega)
  have hCS := card_sq_le_card_image_mul S f
  rw [hS] at hCS
  have h1 : ((B : ℝ) ^ 3) ^ 2 ≤
      ((S.image f).card : ℝ) * (((S ×ˢ S).filter fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => f p.1 = f p.2).card : ℝ) := by
    exact_mod_cast hCS
  have h2 : ((B : ℝ) ^ 3) ^ 2 ≤ ((S.image f).card : ℝ) * (D * (B : ℝ) ^ (3 + δ)) :=
    h1.trans (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (S.image f).card))
  have hkey : (B : ℝ) ^ (3 - δ) * (B : ℝ) ^ (3 + δ) = (B : ℝ) ^ 6 := by
    rw [← Real.rpow_add hbp, show 3 - δ + (3 + δ) = ((6 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  refine le_of_mul_le_mul_left (a := (B : ℝ) ^ (3 + δ)) ?_ (Real.rpow_pos_of_pos hbp _)
  calc (B : ℝ) ^ (3 + δ) * (B : ℝ) ^ (3 - δ) = (B : ℝ) ^ 6 := by rw [mul_comm]; exact hkey
    _ = ((B : ℝ) ^ 3) ^ 2 := by
      ring
    _ ≤ ((S.image f).card : ℝ) * (D * (B : ℝ) ^ (3 + δ)) := h2
    _ = (B : ℝ) ^ (3 + δ) * (D * ((S.image f).card : ℝ)) := by
      ring

/-- All the collisions in `[1, B]^3` are at most `(9 + 18 * c + C) * B ^ (3 + δ)`: the disjoint
collisions are in `Q` and have a bound with an exponent `f ≤ 3 + δ`, and the collisions with a
shared entry are few. -/
lemma collisions_le (k B N : ℕ) (hk : 2 ≤ k) (hB : 1 ≤ B) (hN : 1 ≤ N) (c : ℝ) (hc0 : 0 ≤ c)
    (hc : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)))
    (Q : Finset ((Fin 3 → ℕ) × (Fin 3 → ℕ)))
    (hQ : ∀ p ∈ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B),
      (∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j) →
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k → p ∈ Q)
    (C δ f : ℝ) (hkN : (k : ℝ) / (N : ℝ) ≤ δ) (hC0 : 0 ≤ C)
    (hf : f ≤ 3 + δ) (hcard : (Q.card : ℝ) ≤ C * (B : ℝ) ^ f) :
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).card : ℝ) ≤
      (9 + 18 * c + C) * (B : ℝ) ^ (3 + δ) := by
  have hb1 : (1 : ℝ) ≤ (B : ℝ) := by
    exact_mod_cast hB
  have hbp : (0 : ℝ) < (B : ℝ) := by
    linarith
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ((ℕ × ℕ) × (ℕ × ℕ)),
      T = ((Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B)).filter
        (fun q : (ℕ × ℕ) × (ℕ × ℕ) => q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k) :=
    ⟨_, rfl⟩
  have hT : ∀ q : (ℕ × ℕ) × (ℕ × ℕ), q ∈ T ↔
      (q ∈ (Icc 1 B ×ˢ Icc 1 B) ×ˢ (Icc 1 B ×ˢ Icc 1 B) ∧
        q.1.1 ^ k + q.1.2 ^ k = q.2.1 ^ k + q.2.2 ^ k) := by
    intro q
    simp only [hTdef, Finset.mem_filter]
  have hTc := two_power_count k B N hk hB c hc0 hc T hT
  have hsh := shared_le k B T hT
  have hsplit : ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).card : ℝ) =
      ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card : ℝ) +
      (((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ¬ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card : ℝ) := by
    have h := Finset.card_filter_add_card_filter_not
      (s := ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k)
      (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j)
    have hEq : ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).filter
        (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j)) =
        (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j) :=
      by ext p; simp only [Finset.mem_filter]; tauto
    rw [hEq] at h
    exact_mod_cast h.symm
  have hndc : (((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ¬ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card : ℝ) ≤
      C * (B : ℝ) ^ (3 + δ) := by
    have hsub : ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
          (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k).filter
        fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) => ¬ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j) ⊆ Q := by
      intro p hp
      obtain ⟨hp1, hdis⟩ := mem_filter.1 hp
      obtain ⟨hmem, heq⟩ := mem_filter.1 hp1
      push Not at hdis
      exact hQ p hmem hdis heq
    exact ((Nat.cast_le (α := ℝ)).2 (card_le_card hsub)).trans
      (hcard.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1 hf) hC0))
  have hb3 : ((B : ℝ) * (B : ℝ) ^ 2) = (B : ℝ) ^ 3 := by
    ring
  have hmul : ((B : ℝ) * (B : ℝ) ^ 2) * ((B : ℝ) ^ ((k : ℝ) / (N : ℝ))) =
      (B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ)) := by
    have h1 : ((B : ℝ) ^ ((3 : ℕ) : ℝ)) * ((B : ℝ) ^ ((k : ℝ) / (N : ℝ))) =
        (B : ℝ) ^ (((3 : ℕ) : ℝ) + (k : ℝ) / (N : ℝ)) := (Real.rpow_add hbp _ _).symm
    calc ((B : ℝ) * (B : ℝ) ^ 2) * ((B : ℝ) ^ ((k : ℝ) / (N : ℝ))) =
          ((B : ℝ) ^ 3) * ((B : ℝ) ^ ((k : ℝ) / (N : ℝ))) := by ring
      _ = ((B : ℝ) ^ ((3 : ℕ) : ℝ)) * ((B : ℝ) ^ ((k : ℝ) / (N : ℝ))) := by
        rw [← Real.rpow_natCast B 3]
      _ = (B : ℝ) ^ (((3 : ℕ) : ℝ) + (k : ℝ) / (N : ℝ)) := h1
      _ = (B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ)) := by
        simp
  have he3 : (B : ℝ) ^ 3 ≤ (B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ)) := by
    have hNp : (0 : ℝ) < (N : ℝ) := by
      exact_mod_cast (show 0 < N by omega)
    have h1 : 0 ≤ (k : ℝ) / (N : ℝ) := by
      positivity
    have h := Real.rpow_le_rpow_of_exponent_le hb1
      (show ((3 : ℕ) : ℝ) ≤ 3 + (k : ℝ) / (N : ℝ) by push_cast; linarith)
    rwa [Real.rpow_natCast] at h
  have heg : (B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ)) ≤ (B : ℝ) ^ (3 + δ) :=
    Real.rpow_le_rpow_of_exponent_le hb1 (show 3 + (k : ℝ) / (N : ℝ) ≤ 3 + δ by linarith)
  have hfinal : (9 + 18 * c + C) * ((B : ℝ) ^ (3 + δ)) =
      9 * (B : ℝ) ^ (3 + δ) + 18 * c * ((B : ℝ) ^ (3 + δ)) + C * ((B : ℝ) ^ (3 + δ)) := by
    ring
  have hstep : 9 * (B : ℝ) ^ 3 + 18 * c * ((B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ))) ≤
      9 * (B : ℝ) ^ (3 + δ) + 18 * c * ((B : ℝ) ^ (3 + δ)) :=
    add_le_add (mul_le_mul_of_nonneg_left (he3.trans heg) (by norm_num))
      (mul_le_mul_of_nonneg_left heg (by positivity))
  have hsh' : ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∃ i : Fin 3, ∃ j : Fin 3, p.1 i = p.2 j).card : ℝ) ≤
      9 * (B : ℝ) ^ 3 + 18 * c * ((B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ))) := by
    calc _ ≤ (B : ℝ) * 9 * ((T.card : ℝ)) := hsh
      _ ≤ (B : ℝ) * 9 * ((B : ℝ) ^ 2 * (1 + 2 * c * (B : ℝ) ^ ((k : ℝ) / (N : ℝ)))) :=
        mul_le_mul_of_nonneg_left hTc (by positivity)
      _ = 9 * ((B : ℝ) * (B : ℝ) ^ 2) +
          18 * c * (((B : ℝ) * (B : ℝ) ^ 2) * (B : ℝ) ^ ((k : ℝ) / (N : ℝ))) := by
        ring
      _ = 9 * (B : ℝ) ^ 3 + 18 * c * (B : ℝ) ^ (3 + (k : ℝ) / (N : ℝ)) := by
        rw [hmul, hb3]
  rw [hsplit]
  linarith

/-- From a bound `C * B ^ e` on the disjoint collisions with `e ≤ 3 + k * ε`: the bound of the
target holds for this `ε` and `k`. -/
lemma target_of_bounds (k : ℕ) (hk : 3 ≤ k) (C e : ℝ)
    (hC : ∀ B : ℕ, 1 ≤ B →
      ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
      fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
        (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
      C * (B : ℝ) ^ e)
    (ε : ℝ) (hε : 0 < ε) (he : e ≤ 3 + (k : ℝ) * ε) :
    (fun x : ℕ => (x : ℝ) ^ ((3 / k : ℝ) - ε)) =O[atTop]
      (fun x => (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) := by
  have hk1 : 1 ≤ k := by
    omega
  have hk2 : 2 ≤ k := by
    omega
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  have hCge : 0 ≤ C := by
    have h := hC 1 (by norm_num)
    have h1 : ((1 : ℕ) : ℝ) ^ e = 1 := by
      rw [Nat.cast_one, Real.one_rpow]
    rw [h1, mul_one] at h
    exact (Nat.cast_nonneg _).trans h
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = Nat.ceil ((1 : ℝ) / ε) := ⟨_, rfl⟩
  have hN0 : 0 < N := by
    rw [hN]
    exact Nat.ceil_pos.2 (div_pos (by norm_num) hε)
  have hN1 : 1 ≤ N := by
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    exact_mod_cast hN0
  have hNle : (1 : ℝ) / ε ≤ (N : ℝ) := by
    rw [hN]
    exact Nat.le_ceil ((1 : ℝ) / ε)
  have hinv : (1 : ℝ) / (N : ℝ) ≤ ε := by
    rw [div_le_iff₀ hNpos]
    have h1 : (1 : ℝ) / ε * ε = 1 := by
      field_simp
    calc 1 = (1 : ℝ) / ε * ε := h1.symm
      _ ≤ (N : ℝ) * ε := mul_le_mul_of_nonneg_right hNle hε.le
      _ = ε * (N : ℝ) := mul_comm _ _
  have hkN : (k : ℝ) / (N : ℝ) ≤ (k : ℝ) * ε := by
    have h1 : (k : ℝ) / (N : ℝ) = (k : ℝ) * ((1 : ℝ) / (N : ℝ)) := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_left hinv hkR.le
  obtain ⟨c, hcdef⟩ : ∃ c : ℝ, c = (((N ^ N) ^ (2 ^ N) : ℕ) : ℝ) ^ ((1 : ℝ) / (N : ℝ)) :=
    ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by
    rw [hcdef]
    exact Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hc : ∀ n : ℕ, (n.divisors.card : ℝ) ≤ c * (n : ℝ) ^ ((1 : ℝ) / (N : ℝ)) := by
    intro n
    by_cases hn : 1 ≤ n
    · rw [hcdef]
      exact divisor_root N n hN1 hn
    · have hn0 : n = 0 := by
        omega
      subst hn0
      rw [Nat.divisors_zero]
      simp only [Finset.card_empty, Nat.cast_zero]
      exact mul_nonneg hc0 (Real.rpow_nonneg (le_refl 0) _)
  refine IsBigO.of_bound (216 * (9 + 18 * c + C)) ?_
  filter_upwards [eventually_ge_atTop (6 ^ k)] with x hx
  obtain ⟨B, hB1, hBx, hxB⟩ := exists_B k hk1 x hx
  have hB0 : 0 < B := by
    omega
  have hbp : (0 : ℝ) < (B : ℝ) := by
    exact_mod_cast hB0
  have hQ : ∀ p ∈ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
      (Fintype.piFinset fun _ : Fin 3 => Icc 1 B),
      (∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j) →
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k →
      p ∈ ((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ
        (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
        (fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
          (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j) := by
    intro p hp hdis heq
    exact Finset.mem_filter.2 ⟨hp, heq, hdis⟩
  have hAll := collisions_le k B N hk2 hB1 hN1 c hc0 hc _ hQ C ((k : ℝ) * ε) e hkN hCge
    he (hC B hB1)
  have h1 : (B : ℝ) ^ (3 - (k : ℝ) * ε) ≤
      (9 + 18 * c + C) *
        (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B).image (fun t : Fin 3 → ℕ => ∑ l, t l ^ k)).card : ℝ) :=
    cube_le_card_image B hB1 (Fintype.piFinset fun _ : Fin 3 => Icc 1 B) (fun t : Fin 3 → ℕ => ∑ l, t l ^ k)
      (card_cube B) ((k : ℝ) * ε) (9 + 18 * c + C) hAll
  have h3 : (((Fintype.piFinset fun _ : Fin 3 => Icc 1 B).image (fun t : Fin 3 → ℕ => ∑ l, t l ^ k)).card : ℝ) ≤
      (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
    exact_mod_cast card_image_le k B x hBx
  have hx1pos : (0 : ℝ) < (x : ℝ) := by
    have h2 : 0 < x := by
      have := Nat.pow_pos (n := k) hB0
      omega
    exact_mod_cast h2
  have hcp : (0 : ℝ) ≤ 9 + 18 * c + C := by
    positivity
  have htx : (((3 * B ^ k : ℕ) : ℝ)) ≤ (x : ℝ) := by
    exact_mod_cast hBx
  have hpow : (((3 * B ^ k : ℕ) : ℝ)) ^ ε ≤ (x : ℝ) ^ ε :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) htx hε.le
  have hbk : ((B : ℝ) ^ ((k : ℕ) : ℝ)) ≤ (((3 * B ^ k : ℕ) : ℝ)) := by
    rw [Real.rpow_natCast]
    exact_mod_cast (show B ^ k ≤ 3 * B ^ k by omega)
  have htb : (B : ℝ) ^ ((k : ℝ) * ε) ≤ (((3 * B ^ k : ℕ) : ℝ)) ^ ε := by
    calc (B : ℝ) ^ ((k : ℝ) * ε) = ((B : ℝ) ^ ((k : ℕ) : ℝ)) ^ ε :=
        Real.rpow_mul (Nat.cast_nonneg B) _ _
      _ ≤ (((3 * B ^ k : ℕ) : ℝ)) ^ ε :=
        Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg B) _) hbk hε.le
  have e1 : ((x : ℝ) ^ ((3 / k : ℝ) - ε)) * ((((3 * B ^ k : ℕ) : ℝ)) ^ ε) ≤ 216 * (B : ℝ) ^ 3 := by
    have hxε : (0 : ℝ) < (x : ℝ) ^ ε := Real.rpow_pos_of_pos hx1pos ε
    rw [Real.rpow_sub hx1pos]
    calc (((x : ℝ) ^ (3 / k : ℝ)) / (x : ℝ) ^ ε) * ((((3 * B ^ k : ℕ) : ℝ)) ^ ε) =
        ((x : ℝ) ^ (3 / k : ℝ)) * (((((3 * B ^ k : ℕ) : ℝ)) ^ ε) / (x : ℝ) ^ ε) := by
          field_simp
      _ ≤ ((x : ℝ) ^ (3 / k : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left
          ((div_le_iff₀ hxε).2 (by rw [one_mul]; exact hpow))
          (Real.rpow_nonneg hx1pos.le _)
      _ = (x : ℝ) ^ (3 / k : ℝ) := mul_one _
      _ ≤ 216 * (B : ℝ) ^ 3 := hxB
  have hkey : ((B : ℝ) ^ (3 - (k : ℝ) * ε)) * ((B : ℝ) ^ ((k : ℝ) * ε)) = (B : ℝ) ^ 3 := by
    rw [← Real.rpow_add hbp, show 3 - (k : ℝ) * ε + (k : ℝ) * ε = ((3 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have hY : ((x : ℝ) ^ ((3 / k : ℝ) - ε)) ≤ 216 * ((B : ℝ) ^ (3 - (k : ℝ) * ε)) := by
    refine le_of_mul_le_mul_left (a := (B : ℝ) ^ ((k : ℝ) * ε)) ?_ (Real.rpow_pos_of_pos hbp _)
    calc ((B : ℝ) ^ ((k : ℝ) * ε)) * ((x : ℝ) ^ ((3 / k : ℝ) - ε)) ≤
        ((((3 * B ^ k : ℕ) : ℝ)) ^ ε) * ((x : ℝ) ^ ((3 / k : ℝ) - ε)) :=
          mul_le_mul_of_nonneg_right htb (Real.rpow_nonneg hx1pos.le _)
      _ = ((x : ℝ) ^ ((3 / k : ℝ) - ε)) * ((((3 * B ^ k : ℕ) : ℝ)) ^ ε) := mul_comm _ _
      _ ≤ 216 * (B : ℝ) ^ 3 := e1
      _ = 216 * (((B : ℝ) ^ (3 - (k : ℝ) * ε)) * ((B : ℝ) ^ ((k : ℝ) * ε))) := by
        rw [hkey]
      _ = ((B : ℝ) ^ ((k : ℝ) * ε)) * (216 * ((B : ℝ) ^ (3 - (k : ℝ) * ε))) := by
        ring
  have hS := le_trans h1 (mul_le_mul_of_nonneg_left h3 hcp)
  have h2' : 216 * ((B : ℝ) ^ (3 - (k : ℝ) * ε)) ≤
      216 * ((9 + 18 * c + C) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) :=
    mul_le_mul_of_nonneg_left hS (by norm_num)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc ((x : ℝ) ^ ((3 / k : ℝ) - ε)) ≤ 216 * ((B : ℝ) ^ (3 - (k : ℝ) * ε)) := hY
    _ ≤ 216 * ((9 + 18 * c + C) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ)) := h2'
    _ = 216 * (9 + 18 * c + C) * (Erdos325.cardIsSumThreePowerBelow k x : ℝ) := by
      ring

/-- The open core: for `3 ≤ k < 26` and every `ε > 0`, the disjoint collisions are `O(B ^ (3 + ε))`. -/
def H1 : Prop :=
  ∀ ε > (0 : ℝ), ∀ k : ℕ, 3 ≤ k → k < 26 → ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 + ε)

/-- Salberger (2005), after Browning and Heath-Brown (2004): for `k ≥ 26` the disjoint collisions
are `O(B ^ (3 - δ))` for some `δ > 0`. -/
def H2 : Prop :=
  ∀ k : ℕ, 26 ≤ k → ∃ δ > (0 : ℝ), ∃ C : ℝ, ∀ B : ℕ, 1 ≤ B →
    ((((Fintype.piFinset fun _ : Fin 3 => Icc 1 B) ×ˢ (Fintype.piFinset fun _ : Fin 3 => Icc 1 B)).filter
    fun p : (Fin 3 → ℕ) × (Fin 3 → ℕ) =>
      (∑ l, p.1 l ^ k) = ∑ l, p.2 l ^ k ∧ ∀ i : Fin 3, ∀ j : Fin 3, p.1 i ≠ p.2 j).card : ℝ) ≤
    C * (B : ℝ) ^ (3 - δ)

theorem main : H1 → H2 → type_of% @Erdos325.erdos_325.variants.weaker := by
  intro h1 h2 ε hε k hk
  have hkR : (0 : ℝ) < (k : ℝ) := by
    exact_mod_cast (show 0 < k by omega)
  by_cases hk26 : k < 26
  · obtain ⟨C, hC⟩ := h1 ((k : ℝ) * ε) (mul_pos hkR hε) k hk hk26
    exact target_of_bounds k hk C (3 + (k : ℝ) * ε) hC ε hε (le_refl _)
  · obtain ⟨δ, hδ, C, hC⟩ := h2 k (by omega)
    have hprod : (0 : ℝ) < (k : ℝ) * ε := mul_pos hkR hε
    exact target_of_bounds k hk C (3 - δ) hC ε hε (by linarith)

end OMA.R_Erdos325_erdos_325_variants_weaker_R3
