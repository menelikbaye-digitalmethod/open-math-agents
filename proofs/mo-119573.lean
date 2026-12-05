import OMAStatements.S_mo_119573
import Mathlib

/-!
Disproof of mo-119573 (distinct multiples of the primes in `(n/2, n]` in an interval of length
`c n`): no constant `c` works.

Route. Fix `c`, put `K = 2 c + 1`, `b = 24 (K + 1) ^ 2`, `B = 2 ^ b` and `n = B ^ (K + 1)`.
For a number `p` let `W p = ∑ k < K, (p % B ^ K - p % B ^ k)`; in base `B` this is
`∑ i < K, (i + 1) * digit i * B ^ i`. Then `W p ≤ K * B ^ K < p` for every prime `p` in
`(n/2, n]`. By the Chinese remainder theorem there is `x` with `x ≡ W p (mod p)` for all these
primes. A multiple of `p` in `(x, x + c n]` has the form `x + (l * p - W p)` with `1 ≤ l < K`,
and `l * p - W p` does not depend on the base `B` digit of `p` in position `l - 1` (`W_key`).
So distinct multiples give an injection of the primes of `(n/2, n]` into a set of at most
`2 K B ^ K` triples `(l - 1, p / B ^ l, p % B ^ (l - 1))`.
On the other hand the central binomial coefficient argument of Mathlib's proof of Bertrand's
postulate, with the primes of `(m, 2m]` kept instead of excluded (`centralBinom_le_count`), gives
`2 m < 3 s (sqrt (2 m) + N + 1)` for `2 m = 2 ^ s` and `N` the number of primes in `(m, 2m]`
(`count_lower`). With `2 m = n` this contradicts `N ≤ 2 K B ^ K`, since `6 b (K + 1) ^ 2 < 2 ^ b`.
-/

open OMA.S_mo_119573

namespace OMA.P_mo_119573

/-- Upper bound for the central binomial coefficient, counting the primes in `(m, 2m]`. -/
private theorem centralBinom_le_count (m : ℕ) (hm : 2 < m) :
    Nat.centralBinom m ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) *
      (2 * m) ^ ({p ∈ Finset.Ioc m (2 * m) | p.Prime} : Finset ℕ).card := by
  have m_pos : 0 < m := by omega
  have n2_pos : 1 ≤ 2 * m := by omega
  set S : Finset ℕ := {p ∈ Finset.range (2 * m / 3 + 1) | Nat.Prime p} with hS
  set T : Finset ℕ := {p ∈ Finset.Ioc m (2 * m) | p.Prime} with hT
  set f : ℕ → ℕ := fun x => x ^ m.centralBinom.factorization x with hf
  have hdisj : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro p hp hp'
    simp only [hS, hT, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hp hp'
    omega
  have h1 : ∏ p ∈ S ∪ T, f p = ∏ p ∈ Finset.range (2 * m + 1), f p := by
    apply Finset.prod_subset
    · intro p hp
      simp only [hS, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
        Finset.mem_Ioc] at hp ⊢
      omega
    · intro p hp hnp
      simp only [hS, hT, Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc,
        not_or, not_and] at hp hnp
      by_cases hpp : p.Prime
      · have hple : p ≤ m := by
          by_contra hcon
          exact hnp.2 ⟨by omega, by omega⟩ hpp
        have h3 : 2 * m < 3 * p := by
          by_contra hcon
          exact hnp.1 (by omega) hpp
        simp only [hf]
        rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hm hple h3, Nat.pow_zero]
      · simp only [hf]
        rw [Nat.factorization_eq_zero_of_not_prime _ hpp, Nat.pow_zero]
  have hSle : ∏ p ∈ S, f p ≤ (2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) := by
    rw [← Finset.prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * m))]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (?_ : f p ≤ 2 * m)).trans ?_
      · exact Nat.pow_factorization_choose_le (mul_pos two_pos m_pos)
      have hc : (Finset.Icc 1 (Nat.sqrt (2 * m))).card = Nat.sqrt (2 * m) := by
        rw [Nat.card_Icc, Nat.add_sub_cancel]
      rw [Finset.prod_const]
      refine pow_right_mono₀ n2_pos ((Finset.card_le_card fun x hx => ?_).trans hc.le)
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hx
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.1 h1).2.one_lt.le, h2⟩
    · refine le_trans ?_ (primorial_le_four_pow (2 * m / 3))
      refine (Finset.prod_le_prod' fun p hp => (?_ : f p ≤ p)).trans ?_
      · obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hp
        refine (pow_right_mono₀ (Finset.mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
      refine Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _) ?_
      exact fun p hp _ => (Finset.mem_filter.1 hp).2.one_lt.le
  have hTle : ∏ p ∈ T, f p ≤ (2 * m) ^ T.card :=
    Finset.prod_le_pow_card _ _ _ fun p _ =>
      (Nat.pow_factorization_choose_le (mul_pos two_pos m_pos) : f p ≤ 2 * m)
  calc Nat.centralBinom m = ∏ p ∈ Finset.range (2 * m + 1), f p :=
        (m.prod_pow_factorization_centralBinom).symm
    _ = ∏ p ∈ S ∪ T, f p := h1.symm
    _ = (∏ p ∈ S, f p) * ∏ p ∈ T, f p := Finset.prod_union hdisj
    _ ≤ _ := Nat.mul_le_mul hSle hTle

/-- A lower bound for the number of primes in `(m, 2m]` when `2m` is a power of two. -/
private theorem count_lower (s m : ℕ) (hm : 4 ≤ m) (hs : 2 * m = 2 ^ s) :
    2 * m < 3 * s * (Nat.sqrt (2 * m) +
      ({p ∈ Finset.Ioc m (2 * m) | p.Prime} : Finset ℕ).card + 1) := by
  have h1 : 4 ^ m < m * Nat.centralBinom m := Nat.four_pow_lt_mul_centralBinom m hm
  have h2 := centralBinom_le_count m (by omega)
  generalize ({p ∈ Finset.Ioc m (2 * m) | p.Prime} : Finset ℕ).card = N at h2 ⊢
  have h3 : 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) <
      (2 * m) ^ (Nat.sqrt (2 * m) + N + 1) * 4 ^ (2 * m / 3) := by
    calc 4 ^ (m - 2 * m / 3) * 4 ^ (2 * m / 3) = 4 ^ m := by
          rw [← pow_add]; congr 1; omega
      _ < m * Nat.centralBinom m := h1
      _ ≤ (2 * m) * ((2 * m) ^ Nat.sqrt (2 * m) * 4 ^ (2 * m / 3) * (2 * m) ^ N) :=
          Nat.mul_le_mul (by omega) h2
      _ = _ := by ring
  have h5 := Nat.lt_of_mul_lt_mul_right h3
  have h6 : 2 ^ (2 * (m - 2 * m / 3)) < 2 ^ (s * (Nat.sqrt (2 * m) + N + 1)) := by
    calc 2 ^ (2 * (m - 2 * m / 3)) = 4 ^ (m - 2 * m / 3) := by rw [pow_mul]; norm_num
      _ < (2 * m) ^ (Nat.sqrt (2 * m) + N + 1) := h5
      _ = _ := by rw [pow_mul, ← hs]
  have h7 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h6
  have h8 : 2 * m ≤ 3 * (2 * (m - 2 * m / 3)) := by omega
  calc 2 * m ≤ 3 * (2 * (m - 2 * m / 3)) := h8
    _ < 3 * (s * (Nat.sqrt (2 * m) + N + 1)) := by omega
    _ = _ := by ring

/-- `W B K p = ∑ i < K, (i + 1) * (digit i of p in base B) * B ^ i`, written with remainders. -/
private def W (B K p : ℕ) : ℕ := ∑ k ∈ Finset.range K, (p % B ^ K - p % B ^ k)

private theorem mod_le_mod (B p : ℕ) {k K : ℕ} (hk : k ≤ K) : p % B ^ k ≤ p % B ^ K := by
  rw [← Nat.mod_mod_of_dvd p (pow_dvd_pow B hk)]
  exact Nat.mod_le _ _

private theorem W_le (B K p : ℕ) (hB : 0 < B) : W B K p ≤ K * B ^ K := by
  unfold W
  calc ∑ k ∈ Finset.range K, (p % B ^ K - p % B ^ k) ≤ ∑ _k ∈ Finset.range K, B ^ K :=
        Finset.sum_le_sum fun k _ => (Nat.sub_le _ _).trans (Nat.mod_lt _ (pow_pos hB K)).le
    _ = K * B ^ K := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem W_add (B K p : ℕ) :
    W B K p + ∑ k ∈ Finset.range K, p % B ^ k = K * (p % B ^ K) := by
  unfold W
  rw [← Finset.sum_add_distrib]
  calc ∑ k ∈ Finset.range K, (p % B ^ K - p % B ^ k + p % B ^ k)
      = ∑ _k ∈ Finset.range K, p % B ^ K :=
        Finset.sum_congr rfl fun k hk =>
          Nat.sub_add_cancel (mod_le_mod B p (Finset.mem_range.1 hk).le)
    _ = K * (p % B ^ K) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]

private theorem arith_key (j c p q a a' L Rp Rq Wp Wq : ℕ) (ha : a + q = a' + p)
    (hR : Rp + c * q = Rq + c * p) (hWp : Wp + (L + Rp) = (c + j + 1) * a)
    (hWq : Wq + (L + Rq) = (c + j + 1) * a') : (j + 1) * p + Wq = (j + 1) * q + Wp := by
  zify at *
  linear_combination hWq - hWp + hR - ((c : ℤ) + j + 1) * ha

/-- If `p` and `q` differ only in the base `B` digit in position `j < K`, then
`(j + 1) * p - W p = (j + 1) * q - W q`. -/
private theorem W_key (B K j p q : ℕ) (hj : j < K) (hlo : p % B ^ j = q % B ^ j)
    (hhi : p / B ^ (j + 1) = q / B ^ (j + 1)) :
    (j + 1) * p + W B K q = (j + 1) * q + W B K p := by
  have hsmall : ∀ k, k ≤ j → p % B ^ k = q % B ^ k := by
    intro k hk
    rw [← Nat.mod_mod_of_dvd p (pow_dvd_pow B hk), ← Nat.mod_mod_of_dvd q (pow_dvd_pow B hk), hlo]
  have hbig : ∀ k, j + 1 ≤ k → p % B ^ k + q = q % B ^ k + p := by
    intro k hk
    have hdiv : p / B ^ k = q / B ^ k := by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hk
      rw [pow_add, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hhi]
    have h1 := Nat.mod_add_div p (B ^ k)
    have h2 := Nat.mod_add_div q (B ^ k)
    rw [hdiv] at h1
    omega
  obtain ⟨c, rfl⟩ : ∃ c, K = c + j + 1 := ⟨K - j - 1, by omega⟩
  have hsplit : ∀ r : ℕ, ∑ k ∈ Finset.range (c + j + 1), r % B ^ k =
      ∑ k ∈ Finset.range (j + 1), r % B ^ k +
        ∑ k ∈ Finset.Ico (j + 1) (c + j + 1), r % B ^ k :=
    fun r => (Finset.sum_range_add_sum_Ico _ (by omega)).symm
  have hL : ∑ k ∈ Finset.range (j + 1), p % B ^ k = ∑ k ∈ Finset.range (j + 1), q % B ^ k :=
    Finset.sum_congr rfl fun k hk => hsmall k (by have := Finset.mem_range.1 hk; omega)
  have hR : ∑ k ∈ Finset.Ico (j + 1) (c + j + 1), p % B ^ k + c * q =
      ∑ k ∈ Finset.Ico (j + 1) (c + j + 1), q % B ^ k + c * p := by
    have e : ∀ r : ℕ, c * r = ∑ _k ∈ Finset.Ico (j + 1) (c + j + 1), r := by
      intro r
      rw [Finset.sum_const, Nat.card_Ico, smul_eq_mul]
      congr 1
      omega
    rw [e q, e p, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k hk => hbig k (Finset.mem_Ico.1 hk).1
  have hWp := W_add B (c + j + 1) p
  have hWq := W_add B (c + j + 1) q
  rw [hsplit] at hWp hWq
  rw [hL] at hWp
  exact arith_key j c p q _ _ _ _ _ _ _ (hbig _ (by omega)) hR hWp hWq

private theorem no_const (c : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → ∀ x : ℕ, ∃ f : ℕ → ℕ, Set.InjOn f (Pr n) ∧
      ∀ p ∈ Pr n, p ∣ f p ∧ x < f p ∧ f p ≤ x + c * n) : False := by
  obtain ⟨K, hK⟩ : ∃ K, K = 2 * c + 1 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b, b = 24 * (K + 1) ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B, B = 2 ^ b := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by omega
  have hbig : 6 * b * (K + 1) ^ 2 < B := by
    have h1 : 12 * (K + 1) ^ 2 < 2 ^ (12 * (K + 1) ^ 2) := Nat.lt_two_pow_self
    have h2 := Nat.pow_lt_pow_left h1 (two_ne_zero)
    rw [← pow_mul] at h2
    rw [hB, hb]
    calc 6 * (24 * (K + 1) ^ 2) * (K + 1) ^ 2 = (12 * (K + 1) ^ 2) ^ 2 := by ring
      _ < 2 ^ (12 * (K + 1) ^ 2 * 2) := h2
      _ = 2 ^ (24 * (K + 1) ^ 2) := by congr 1; ring
  have hBpos : 0 < B := by rw [hB]; positivity
  have hK2 : K + 1 ≤ (K + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
  have hb24 : 24 ≤ b := by rw [hb]; nlinarith
  have h2K : 2 * K ≤ B := by nlinarith
  have hsK : 48 ≤ b * (K + 1) := by nlinarith
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (b * (K + 1) - 1) := ⟨_, rfl⟩
  have hn : B ^ (K + 1) = 2 * m := by
    rw [hB, hm, ← pow_mul, ← pow_succ']
    congr 1
    omega
  have hm4 : 4 ≤ m := by
    rw [hm]
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (b * (K + 1) - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hBK : 0 < B ^ K := pow_pos hBpos K
  -- the primes in `(m, 2m]`
  set P : Finset ℕ := {p ∈ Finset.Ioc m (2 * m) | p.Prime} with hP
  have hPmem : ∀ p ∈ P, p.Prime ∧ m < p ∧ p ≤ 2 * m := by
    intro p hp
    simp only [hP, Finset.mem_filter, Finset.mem_Ioc] at hp
    exact ⟨hp.2, hp.1.1, hp.1.2⟩
  have hPr : ∀ p ∈ P, p ∈ Pr (2 * m) := by
    intro p hp
    obtain ⟨h1, h2, h3⟩ := hPmem p hp
    exact ⟨h1, by omega, h3⟩
  -- the Chinese remainder theorem
  obtain ⟨x, hx⟩ := Nat.chineseRemainderOfFinset (W B K) (fun p => p) P
    (fun p hp => (hPmem p hp).1.ne_zero)
    (fun p hp q hq hne =>
      (Nat.coprime_primes (hPmem p (Finset.mem_coe.1 hp)).1 (hPmem q (Finset.mem_coe.1 hq)).1).2
        hne)
  have hx' : ∀ p ∈ P, x ≡ W B K p [MOD p] := hx
  obtain ⟨f, hinj, hf⟩ := h (2 * m) (by omega) x
  have hWlt : ∀ p ∈ P, W B K p < p := by
    intro p hp
    have h1 := W_le B K p hBpos
    have h2 : 2 * (K * B ^ K) ≤ 2 * m := by
      calc 2 * (K * B ^ K) = (2 * K) * B ^ K := by ring
        _ ≤ B * B ^ K := Nat.mul_le_mul_right _ h2K
        _ = B ^ (K + 1) := by ring
        _ = 2 * m := hn
    have h3 := (hPmem p hp).2.1
    omega
  have hdvd : ∀ p ∈ P, p ∣ f p - x + W B K p := by
    intro p hp
    obtain ⟨hpf, hxf, -⟩ := hf p (hPr p hp)
    have h1 : f p - x + W B K p ≡ f p - x + x [MOD p] := Nat.ModEq.add_left _ (hx' p hp).symm
    rw [Nat.sub_add_cancel hxf.le] at h1
    exact (Nat.modEq_zero_iff_dvd).1 (h1.trans ((Nat.modEq_zero_iff_dvd).2 hpf))
  obtain ⟨l, hl⟩ : ∃ l : ℕ → ℕ, ∀ p ∈ P, f p - x + W B K p = p * l p :=
    ⟨fun p => (f p - x + W B K p) / p, fun p hp => (Nat.mul_div_cancel' (hdvd p hp)).symm⟩
  have hlpos : ∀ p ∈ P, 1 ≤ l p := by
    intro p hp
    obtain ⟨-, hxf, -⟩ := hf p (hPr p hp)
    have h1 := hl p hp
    by_contra hcon
    have h0 : l p = 0 := by omega
    rw [h0, Nat.mul_zero] at h1
    omega
  have hllt : ∀ p ∈ P, l p < K := by
    intro p hp
    obtain ⟨-, hxf, hle⟩ := hf p (hPr p hp)
    have h1 := hl p hp
    have h2 := hWlt p hp
    obtain ⟨-, hmp, -⟩ := hPmem p hp
    have h4 : f p - x ≤ c * (2 * m) := by omega
    have h5 : c * (2 * m) ≤ c * (2 * p) := Nat.mul_le_mul_left c (by omega)
    have h3 : p * l p < p * K := by
      rw [hK]
      nlinarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- the injection
  set g : ℕ → ℕ × ℕ × ℕ := fun p => (l p - 1, p / B ^ l p, p % B ^ (l p - 1)) with hg
  set T : Finset (ℕ × ℕ × ℕ) := (Finset.range K).biUnion
    (fun j => ({j} : Finset ℕ) ×ˢ (Finset.range (B ^ (K - j) + 1) ×ˢ Finset.range (B ^ j)))
    with hT
  have hmaps : ∀ p ∈ P, g p ∈ T := by
    intro p hp
    have h1 := hlpos p hp
    have h2 := hllt p hp
    obtain ⟨-, -, hp2⟩ := hPmem p hp
    simp only [hT, hg, Finset.mem_biUnion, Finset.mem_product, Finset.mem_singleton,
      Finset.mem_range]
    refine ⟨l p - 1, by omega, rfl, ?_, Nat.mod_lt _ (pow_pos hBpos _)⟩
    rw [Nat.lt_succ_iff]
    apply Nat.div_le_of_le_mul
    rw [← pow_add, show l p + (K - (l p - 1)) = K + 1 by omega, hn]
    exact hp2
  have hginj : Set.InjOn g P := by
    intro p hp q hq hpq
    have hp' := Finset.mem_coe.1 hp
    have hq' := Finset.mem_coe.1 hq
    simp only [hg, Prod.mk.injEq] at hpq
    obtain ⟨e1, e2, e3⟩ := hpq
    have hp1 := hlpos p hp'
    have hq1 := hlpos q hq'
    have hpK := hllt p hp'
    have hleq : l q = l p := by omega
    rw [hleq] at e2 e3
    have hsucc : l p - 1 + 1 = l p := by omega
    have hkey := W_key B K (l p - 1) p q (by omega) e3 (by rw [hsucc]; exact e2)
    rw [hsucc] at hkey
    have h1 := hl p hp'
    have h2 := hl q hq'
    rw [hleq] at h2
    obtain ⟨-, hxp, -⟩ := hf p (hPr p hp')
    obtain ⟨-, hxq, -⟩ := hf q (hPr q hq')
    have h3 : f p - x = f q - x := by nlinarith
    exact hinj (hPr p hp') (hPr q hq') (by omega)
  have hcard : P.card ≤ K * (2 * B ^ K) := by
    calc P.card ≤ T.card := Finset.card_le_card_of_injOn g hmaps hginj
      _ ≤ ∑ j ∈ Finset.range K, (({j} : Finset ℕ) ×ˢ
            (Finset.range (B ^ (K - j) + 1) ×ˢ Finset.range (B ^ j))).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _j ∈ Finset.range K, 2 * B ^ K := by
          apply Finset.sum_le_sum
          intro j hj
          rw [Finset.mem_range] at hj
          rw [Finset.card_product, Finset.card_product, Finset.card_singleton, Finset.card_range,
            Finset.card_range, one_mul]
          have h1 : B ^ (K - j) * B ^ j = B ^ K := by
            rw [← pow_add]
            congr 1
            omega
          have h2 : B ^ j ≤ B ^ K := Nat.pow_le_pow_right hBpos hj.le
          nlinarith
      _ = K * (2 * B ^ K) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
  -- the count of primes
  have hcount : 2 * m < 3 * (b * (K + 1)) * (Nat.sqrt (2 * m) + P.card + 1) :=
    count_lower (b * (K + 1)) m hm4 (by rw [← hn, hB, ← pow_mul])
  have hsqrt : Nat.sqrt (2 * m) ≤ B ^ K := by
    rw [← hn]
    calc Nat.sqrt (B ^ (K + 1)) ≤ Nat.sqrt ((B ^ K) ^ 2) :=
          Nat.sqrt_le_sqrt (by rw [← pow_mul]; exact Nat.pow_le_pow_right hBpos (by omega))
      _ = B ^ K := Nat.sqrt_eq' _
  have h9 : 2 * m < 6 * b * (K + 1) ^ 2 * B ^ K := by
    calc 2 * m < 3 * (b * (K + 1)) * (Nat.sqrt (2 * m) + P.card + 1) := hcount
      _ ≤ 3 * (b * (K + 1)) * (B ^ K + K * (2 * B ^ K) + B ^ K) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = 6 * b * (K + 1) ^ 2 * B ^ K := by ring
  have h10 : 6 * b * (K + 1) ^ 2 * B ^ K < B * B ^ K := Nat.mul_lt_mul_of_pos_right hbig hBK
  have h11 : B * B ^ K = 2 * m := by rw [← hn]; ring
  omega

end OMA.P_mo_119573

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_119573.main) := by
  rintro ⟨c, h⟩
  exact OMA.P_mo_119573.no_const c h
