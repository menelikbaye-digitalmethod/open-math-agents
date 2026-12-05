import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3

/-!
# Admissibility floor and prime-31 parity split when `2 ≤ (S.erase 3967).card`

Reduction of `Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R3.H2`.

Because `2 ≤ (S.erase 3967).card ≤ S.card`, the single-factor admissibility bound
forces `2626 ≤ z` for every `z ∈ S`, ensuring all core primes `{3, 5, 7, 19, 31, 223, 607}`
appear with exponent `1` in `n`. Whenever `3967 ∈ S`, `3 ≤ S.card ≤ 4` and the
two-prime admissibility product on `{3967, z}` forces `15292 ≤ z` for every
`z ∈ S.erase 3967`.

Splitting on the parity of `n.factorization 3967` via `3967 ≡ -1 (mod 31)`:
- `H1` (odd exponent): `1 + 3967^e` supplies the unique factor `31` of `2n`,
  forbidding `31 ∣ 1 + q^{v_q(n)}` for `q ≠ 3967` and `31 ∣ e` (via `ZMod 961`),
  while the `z ≥ 2626` floor eliminates 18 odd prime divisors of `e`:
  `{3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 59, 71, 73, 79, 173, 193, 233}`.
- `H2` (even exponent): forces `3967 ∈ S`, `S.card ∈ {3, 4}`, and `15292 ≤ z`
  for all `z ∈ S.erase 3967`, which eliminates four new 2-adic exponent layers
  (`% 16 = 8`, `% 128 = 64`, `% 256 = 128`, `% 512 = 256` via `17, 2689, 257, 13313 ∉ S`),
  collapsing `v_3967(n)` to `% 8 = 4 ∨ % 1024 = 512 ∨ 2048 ∣ v_3967(n)`, and
  forces an external prime supplier `q ∉ {2, 3, 5, 7, 19, 31, 223, 607, 3967}` of `31`.

Credit: @ApolloLaboratory
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    2 ≤ (S.erase 3967).card →
    (3967 ∈ S → (S.card = 3 ∨ S.card = 4) ∧ ∀ z ∈ S.erase 3967, 15292 ≤ z) →
    Odd (n.factorization 3967) →
    (∀ d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 59, 71, 73, 79, 173, 193, 233} : Finset ℕ),
      ¬ d ∣ n.factorization 3967) →
    (∀ q ∈ n.primeFactors, q ≠ 3967 → ¬ 31 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 2626 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n →
    ¬ 433 ∣ n → ¬ 991 ∣ n → ¬ 1213 ∣ n → ¬ 1783 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    3967 ∈ S →
    (S.card = 3 ∨ S.card = 4) →
    (∀ z ∈ S.erase 3967, 15292 ≤ z) →
    (n.factorization 3967 % 8 = 4 ∨ n.factorization 3967 % 1024 = 512 ∨
      2048 ∣ n.factorization 3967) →
    (∃ q ∈ n.primeFactors, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∧
      31 ∣ 1 + q ^ n.factorization q) →
    padicValNat 2 n ≤ A

theorem two_prime_floor {S : Finset ℕ} {z : ℕ}
    (h3967 : 3967 ∈ S) (hz : z ∈ S.erase 3967) (hcard3 : 3 ≤ S.card)
    (hs : ∀ q ∈ S, S.card + 3 ≤ q)
    (hprod : ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) :
    15292 ≤ z := by
  obtain ⟨hzne, hzs⟩ := Finset.mem_erase.mp hz
  have pos (q : ℕ) (hq : q ∈ S) : 0 < (q : ℚ) - 2 - S.card := by
    have h : (S.card : ℚ) + 3 ≤ q := by exact_mod_cast hs q hq
    linarith
  have lower (q : ℕ) (hq : q ∈ S) : 1 ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    rw [le_div_iff₀ (pos q hq)]
    have hc : (0 : ℚ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have grow (q : ℕ) (hq : q ∈ S) :
      ((q : ℚ) + 1) / ((q : ℚ) - 5) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ)) := by
    apply div_le_div_of_nonneg_left (by positivity) (pos q hq)
    have hc3 : (3 : ℚ) ≤ S.card := by exact_mod_cast hcard3
    linarith
  have hz6 : 6 ≤ z := (Nat.add_le_add_right hcard3 3).trans (hs z hzs)
  have hsub : ({3967, z} : Finset ℕ) ⊆ S := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact h3967
    · exact (Finset.mem_singleton.mp hx) ▸ hzs
  have hb := Finset.prod_le_prod_of_subset_of_one_le
    (f := fun q : ℕ => ((q : ℚ) + 1) / ((q : ℚ) - 2 - (S.card : ℚ))) hsub
    (fun q hq => zero_le_one.trans (lower q (hsub hq))) (fun q hq _ => lower q hq)
  rw [Finset.prod_pair hzne.symm] at hb
  have hmul : (((3967 : ℚ) + 1) / ((3967 : ℚ) - 5)) * (((z : ℚ) + 1) / ((z : ℚ) - 5)) ≤
      2101 / 2097 := by
    have hnn : 0 ≤ ((z : ℚ) + 1) / ((z : ℚ) - 5) := by
      have hz6q : (6 : ℚ) ≤ z := by exact_mod_cast hz6
      exact div_nonneg (by positivity) (by linarith)
    exact (mul_le_mul (grow 3967 h3967) (grow z hzs) hnn
      (zero_le_one.trans (lower 3967 h3967))).trans (hb.trans hprod)
  have hz5 : 0 < (z : ℚ) - 5 := by
    have hz6q : (6 : ℚ) ≤ z := by exact_mod_cast hz6
    linarith
  have hlin : ((3967 : ℚ) + 1) * ((z : ℚ) + 1) * 2097 ≤
      2101 * (((3967 : ℚ) - 5) * ((z : ℚ) - 5)) := by
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)] at hmul
    linarith
  have hzq : (15292 : ℚ) ≤ z := by
    by_contra! hlt
    have hzlt : z < 15292 := by exact_mod_cast hlt
    have hzle : z ≤ 15291 := by omega
    have hzleq : (z : ℚ) ≤ 15291 := by exact_mod_cast hzle
    linarith
  exact_mod_cast hzq

private theorem plus_dvd_of_up {n p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Prime) (hq2 : q ≠ 2)
    (hd : q ∣ 1 + p ^ n.factorization p) : q ∣ n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
  have hf := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hf
  exact (hq.dvd_mul.mp (hd.trans hf)).resolve_left
    (fun h => hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h))

private theorem simple_of_not_mem {n q : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqn : q ∣ n) (hnotS : q ∉ S) :
    n.factorization q = 1 := by
  have hpos := hq.factorization_pos_of_dvd hn.2.ne' hqn
  by_contra! hne
  exact hnotS ((hS q).mpr ⟨hq, hq2,
    (hq.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)

private theorem no_second_simple_supplier {n p u v : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n) (hnotp : p ∉ S)
    (hu : u.Prime) (hu2 : u ≠ 2) (hun : u ∣ n) (hnotu : u ∉ S) (hpu : p ≠ u)
    (hv : v.Prime) (hv2 : v ≠ 2) (hvn : v ∣ n) (hnotv : v ∉ S)
    (hvp : v ∣ 1 + p) (hvu : v ∣ 1 + u) : False := by
  have hpe := simple_of_not_mem hn hS hp hp2 hpn hnotp
  have hue := simple_of_not_mem hn hS hu hu2 hun hnotu
  have hve := simple_of_not_mem hn hS hv hv2 hvn hnotv
  have hsub : ({p, u} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact Nat.mem_primeFactors.mpr ⟨hp, hpn, hn.2.ne'⟩
    · rw [Finset.mem_singleton.mp hx]
      exact Nat.mem_primeFactors.mpr ⟨hu, hun, hn.2.ne'⟩
  have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Finset.prod_pair hpu,
    hpe, hue, pow_one, pow_one] at hdvd
  have hsq : v ^ 2 ∣ 2 * n := by simpa [pow_two] using (Nat.mul_dvd_mul hvp hvu).trans hdvd
  have hcop : (v ^ 2).Coprime 2 :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (fun h => hv2 ((hv.dvd_iff_eq (by decide : 2 ≠ 1)).mp h))).symm).pow_left 2
  have hv2n : v ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
  have hle := (hv.pow_dvd_iff_le_factorization hn.2.ne').mp hv2n
  omega

private theorem odd_power_dvd_3967 {m d e : ℕ} [NeZero m]
    (hodd : Odd e) (hdvd : d ∣ e) (hmod : (3967 : ZMod m) ^ d = -1) :
    m ∣ 1 + 3967 ^ e := by
  obtain ⟨k, rfl⟩ := hdvd
  obtain ⟨j, hj⟩ : Odd k := (Nat.odd_mul.mp hodd).2
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  rw [pow_mul, hmod, hj, pow_add, pow_mul]
  norm_num

private theorem even_layer_dvd_3967 {p k r e : ℕ} [NeZero p]
    (he : e % k = r) (hk : (3967 : ZMod p) ^ k = 1) (hr : 1 + (3967 : ZMod p) ^ r = 0) :
    p ∣ 1 + 3967 ^ e := by
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  push_cast
  have h : e = r + k * (e / k) := by rw [← he, Nat.mod_add_div]
  rw [h, pow_add, pow_mul, hk, one_pow, mul_one]
  exact hr

private theorem not_dvd_31_two_pow (m : ℕ) : ¬ 31 ∣ 1 + 2 ^ m := by
  intro hd
  have hz : ((1 + 2 ^ m : ℕ) : ZMod 31) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hm : m = m % 5 + 5 * (m / 5) := (Nat.mod_add_div m 5).symm
  have h5 : (2 : ZMod 31) ^ 5 = 1 := by decide
  rw [hm, pow_add, pow_mul, h5, one_pow, mul_one] at hz
  have hlt : m % 5 < 5 := Nat.mod_lt m (by decide)
  generalize m % 5 = r at hlt hz
  interval_cases r <;> revert hz <;> decide

private theorem floor_2626_of_bound {c z : ℕ} (hc : 2 ≤ c)
    (hb : 2101 * (c + 3) ≤ 4 * (z + 1)) : 2626 ≤ z := by omega

private theorem card_three_or_four {a b : ℕ} (ha : 2 ≤ a) (hab : a + 1 = b)
    (hb : 2101 * (b + 3) ≤ 4 * (3967 + 1)) : 3 ≤ b ∧ (b = 3 ∨ b = 4) := by omega

private theorem two_le_of_pos_even {e : ℕ} (hpos : 0 < e) (heven : Even e) : 2 ≤ e := by
  obtain ⟨k, hk⟩ := heven
  omega

private theorem step_mod_two {e m : ℕ} (hm0 : 0 < m) (hm : e % m = 0) (h2m : e % (2 * m) ≠ m) :
    e % (2 * m) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.dvd_of_mod_eq_zero hm
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have heq : m * (j + j) = (2 * m) * j := by ring
    rw [heq, Nat.mul_mod_right]
  · exfalso
    apply h2m
    have heq : m * (2 * j + 1) = m + (2 * m) * j := by ring
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega : m < 2 * m)]

private theorem collapse_even_layers {e : ℕ} (heven : Even e)
    (h4 : e % 4 ≠ 2) (h16 : e % 16 ≠ 8) (h32 : e % 32 ≠ 16) (h64 : e % 64 ≠ 32)
    (h128 : e % 128 ≠ 64) (h256 : e % 256 ≠ 128) (h512 : e % 512 ≠ 256)
    (h2048 : e % 2048 ≠ 1024) :
    e % 8 = 4 ∨ e % 1024 = 512 ∨ 2048 ∣ e := by
  have d2 : e % 2 = 0 := by obtain ⟨k, hk⟩ := heven; omega
  have d4 : e % 4 = 0 := step_mod_two (by decide) d2 h4
  by_cases c8 : e % 8 = 4
  · exact Or.inl c8
  · have d8 : e % 8 = 0 := step_mod_two (by decide) d4 c8
    have d16 : e % 16 = 0 := step_mod_two (by decide) d8 h16
    have d32 : e % 32 = 0 := step_mod_two (by decide) d16 h32
    have d64 : e % 64 = 0 := step_mod_two (by decide) d32 h64
    have d128 : e % 128 = 0 := step_mod_two (by decide) d64 h128
    have d256 : e % 256 = 0 := step_mod_two (by decide) d128 h256
    have d512 : e % 512 = 0 := step_mod_two (by decide) d256 h512
    by_cases c1024 : e % 1024 = 512
    · exact Or.inr (Or.inl c1024)
    · have d1024 : e % 1024 = 0 := step_mod_two (by decide) d512 c1024
      have d2048 : e % 2048 = 0 := step_mod_two (by decide) d1024 h2048
      exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero d2048))

theorem main :
    H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3.H2 := by
  rintro ⟨A₁, hA₁⟩ ⟨A₂, hA₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hns S hS hadm hcap h4 h3 h5 h7 h19 hres h16 h64 h31 hsmall
    h607 h223 h433 h991 h1213 h1783 h3967 he6 he4 he32 he64 he2048 herase
  have hcard2 : 2 ≤ S.card := herase.trans (Finset.card_erase_le)
  have h2626 (z : ℕ) (hz : z ∈ S) : 2626 ≤ z :=
    floor_2626_of_bound hcard2
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3.cardinal_bound
        hz (fun q hq => (hadm q hq).2) hcap)
  have hadm' (z : ℕ) (hz : z ∈ S) : 2626 ≤ z ∧ S.card + 3 ≤ z := ⟨h2626 z hz, (hadm z hz).2⟩
  have notS_of_lt {p : ℕ} (hlt : p < 2626) : p ∉ S := fun h => (h2626 p h).not_gt hlt
  have h3967_info (hm : 3967 ∈ S) :
      (S.card = 3 ∨ S.card = 4) ∧ ∀ z ∈ S.erase 3967, 15292 ≤ z := by
    obtain ⟨hcard3, h34⟩ := card_three_or_four herase (Finset.card_erase_add_one hm)
      (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3.cardinal_bound
        hm (fun q hq => (hadm q hq).2) hcap)
    exact ⟨h34, fun z hz => two_prime_floor hm hz hcard3 (fun q hq => (hadm q hq).2) hcap⟩
  have kill_small152 {p : ℕ} (hp : p.Prime) (hpn : p ∣ n) (hlt : p < 152)
      (hne : p ≠ 2 ∧ p ≠ 3 ∧ p ≠ 5 ∧ p ≠ 7 ∧ p ≠ 19 ∧ p ≠ 31) : False := by
    rcases hsmall p hp hpn hlt with rfl | rfl | rfl | rfl | rfl | rfl
    · exact hne.1 rfl
    · exact hne.2.1 rfl
    · exact hne.2.2.1 rfl
    · exact hne.2.2.2.1 rfl
    · exact hne.2.2.2.2.1 rfl
    · exact hne.2.2.2.2.2 rfl
  have kill_3 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp5 : p ≠ 5)
      (hpn : p ∣ n) (hnotp : p ∉ S) (hd3 : 3 ∣ 1 + p) : False :=
    no_second_simple_supplier hn hS hp hp2 hpn hnotp
      (by decide) (by decide) h5 (notS_of_lt (by decide)) hp5
      (by decide) (by decide) h3 (notS_of_lt (by decide)) hd3 (by decide)
  have kill_5 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp19 : p ≠ 19)
      (hpn : p ∣ n) (hnotp : p ∉ S) (hd5 : 5 ∣ 1 + p) : False :=
    no_second_simple_supplier hn hS hp hp2 hpn hnotp
      (by decide) (by decide) h19 (notS_of_lt (by decide)) hp19
      (by decide) (by decide) h5 (notS_of_lt (by decide)) hd5 (by decide)
  have kill_7 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp223 : p ≠ 223)
      (hpn : p ∣ n) (hnotp : p ∉ S) (hd7 : 7 ∣ 1 + p) : False :=
    no_second_simple_supplier hn hS hp hp2 hpn hnotp
      (by norm_num) (by decide) h223 (notS_of_lt (by decide)) hp223
      (by decide) (by decide) h7 (notS_of_lt (by decide)) hd7 (by decide)
  rcases Nat.even_or_odd (n.factorization 3967) with heven | hodd
  · -- Even branch (H2)
    have hpos3967 : 0 < n.factorization 3967 :=
      (by norm_num : Nat.Prime 3967).factorization_pos_of_dvd hn.2.ne' h3967
    have hm3967 : 3967 ∈ S :=
      (hS 3967).mpr ⟨by norm_num, by decide,
        ((by norm_num : Nat.Prime 3967).pow_dvd_iff_le_factorization hn.2.ne').mpr
          (two_le_of_pos_even hpos3967 heven)⟩
    obtain ⟨hcard34, h15292⟩ := h3967_info hm3967
    have notS_15292 {p : ℕ} (hne3967 : p ≠ 3967) (hlt : p < 15292) : p ∉ S := by
      intro hps
      exact (h15292 p (Finset.mem_erase.mpr ⟨hne3967, hps⟩)).not_gt hlt
    have he16 : n.factorization 3967 % 16 ≠ 8 := by
      intro he
      have hd := plus_dvd_of_up hn (by norm_num) h3967 (by norm_num : Nat.Prime 17) (by decide)
        (even_layer_dvd_3967 he (by reduce_mod_char) (by reduce_mod_char))
      exact kill_small152 (by norm_num) hd (by decide) (by decide)
    have he128 : n.factorization 3967 % 128 ≠ 64 := by
      intro he
      have hd := plus_dvd_of_up hn (by norm_num) h3967 (by norm_num : Nat.Prime 2689) (by decide)
        (even_layer_dvd_3967 he (by reduce_mod_char) (by reduce_mod_char))
      exact kill_5 (by norm_num) (by decide) (by decide) hd
        (notS_15292 (by decide) (by decide)) (by decide)
    have he256 : n.factorization 3967 % 256 ≠ 128 := by
      intro he
      have hd := plus_dvd_of_up hn (by norm_num) h3967 (by norm_num : Nat.Prime 257) (by decide)
        (even_layer_dvd_3967 he (by reduce_mod_char) (by reduce_mod_char))
      exact kill_3 (by norm_num) (by decide) (by decide) hd
        (notS_15292 (by decide) (by decide)) (by decide)
    have he512 : n.factorization 3967 % 512 ≠ 256 := by
      intro he
      have hd := plus_dvd_of_up hn (by norm_num) h3967 (by norm_num : Nat.Prime 13313) (by decide)
        (even_layer_dvd_3967 he (by reduce_mod_char) (by reduce_mod_char))
      exact kill_3 (by norm_num) (by decide) (by decide) hd
        (notS_15292 (by decide) (by decide)) (by decide)
    have hlayers := collapse_even_layers heven he4 he16 he32 he64 he128 he256 he512 he2048
    have hsup31 : ∃ q ∈ n.primeFactors, q ∉ ({2, 3, 5, 7, 19, 31, 223, 607, 3967} : Finset ℕ) ∧
        31 ∣ 1 + q ^ n.factorization q := by
      have h31_2n : 31 ∣ 2 * n := dvd_mul_of_dvd_right h31 2
      rw [← OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at h31_2n
      obtain ⟨q, hqp, hq31⟩ := ((by decide : Nat.Prime 31).prime.dvd_finsetProd_iff _).mp h31_2n
      refine ⟨q, hqp, ?_, hq31⟩
      intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact not_dvd_31_two_pow (n.factorization 2) hq31
      · rw [simple_of_not_mem hn hS (by decide) (by decide) h3 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 3 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by decide) (by decide) h5 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 5 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by decide) (by decide) h7 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 7 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by decide) (by decide) h19 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 19 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by decide) (by decide) h31 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 31 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by norm_num) (by decide) h223 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 223 ^ 1) hq31
      · rw [simple_of_not_mem hn hS (by norm_num) (by decide) h607 (notS_of_lt (by decide))] at hq31
        exact (by decide : ¬ 31 ∣ 1 + 607 ^ 1) hq31
      · obtain ⟨k, hk⟩ := heven
        have hz : ((1 + 3967 ^ n.factorization 3967 : ℕ) : ZMod 31) = 0 :=
          (ZMod.natCast_eq_zero_iff _ _).mpr hq31
        push_cast at hz
        have hsq : (3967 : ZMod 31) ^ 2 = 1 := by decide
        rw [hk, ← two_mul, pow_mul, hsq, one_pow] at hz
        exact (by decide : (1 + 1 : ZMod 31) ≠ 0) hz
    exact (hA₂ n hn hns S hS hadm' hcap h16 h64 h3 h5 h7 h19 h31 h223 h607 h3967
      h433 h991 h1213 h1783 hsmall hres hm3967 hcard34 h15292 hlayers hsup31).trans
      (le_max_right A₁ A₂)
  · -- Odd branch (H1)
    have h31_3967 : 31 ∣ 1 + 3967 ^ n.factorization 3967 :=
      odd_power_dvd_3967 hodd (one_dvd _) (by reduce_mod_char)
    have hno_other_31 (q : ℕ) (hqp : q ∈ n.primeFactors) (hqne : q ≠ 3967) :
        ¬ 31 ∣ 1 + q ^ n.factorization q := by
      intro hq31
      have hsub : ({3967, q} : Finset ℕ) ⊆ n.primeFactors := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Nat.mem_primeFactors.mpr ⟨by norm_num, h3967, hn.2.ne'⟩
        · exact (Finset.mem_singleton.mp hx) ▸ hqp
      have hdvd := Finset.prod_dvd_prod_of_subset _ _ (fun r => 1 + r ^ n.factorization r) hsub
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn, Finset.prod_pair hqne.symm] at hdvd
      have hsq : 31 ^ 2 ∣ 2 * n :=
        by simpa [pow_two] using (Nat.mul_dvd_mul h31_3967 hq31).trans hdvd
      have hcop : ((31 : ℕ) ^ 2).Coprime 2 := by decide
      have h31sq : 31 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hsq
      exact notS_of_lt (by decide : 31 < 2626)
        ((hS 31).mpr ⟨by decide, by decide, h31sq⟩)
    have hnot31_exp : ¬ 31 ∣ n.factorization 3967 := by
      intro hd31
      have : NeZero 961 := ⟨by decide⟩
      have h961 : 961 ∣ 1 + 3967 ^ n.factorization 3967 :=
        odd_power_dvd_3967 hodd hd31 (by reduce_mod_char)
      have hmem := Nat.mem_primeFactors.mpr ⟨by norm_num, h3967, hn.2.ne'⟩
      have hf := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hmem
      rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] at hf
      have hsq : 31 ^ 2 ∣ 2 * n := h961.trans hf
      have hcop : ((31 : ℕ) ^ 2).Coprime 2 := by decide
      exact notS_of_lt (by decide : 31 < 2626)
        ((hS 31).mpr ⟨by decide, by decide, hcop.dvd_of_dvd_mul_left hsq⟩)
    have hno_odd_divs (d : ℕ)
        (hd_mem : d ∈ ({3, 5, 11, 13, 17, 23, 29, 31, 41, 47, 53, 59, 71, 73, 79, 173, 193, 233} : Finset ℕ)) :
        ¬ d ∣ n.factorization 3967 := by
      intro hdvd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd_mem
      rcases hd_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact kill_5 (by norm_num : Nat.Prime 619) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 11)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 23)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 79)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_7 (by norm_num : Nat.Prime 307) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 47)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 59)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact hnot31_exp hdvd
      · exact kill_small152 (by norm_num : Nat.Prime 83)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 2069) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_small152 (by norm_num : Nat.Prime 107)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (by decide) (by decide)
      · exact kill_7 (by norm_num : Nat.Prime 1063) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 569) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 293) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 2213) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 347) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 773) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
      · exact kill_3 (by norm_num : Nat.Prime 467) (by decide) (by decide)
          (plus_dvd_of_up hn (by norm_num) h3967 (by norm_num) (by decide)
            (odd_power_dvd_3967 hodd hdvd (by reduce_mod_char)))
          (notS_of_lt (by decide)) (by decide)
    exact (hA₁ n hn hns S hS hadm' hcap h16 h64 h3 h5 h7 h19 h31 h223 h607 h3967
      h433 h991 h1213 h1783 hsmall hres herase h3967_info hodd hno_odd_divs hno_other_31).trans
      (le_max_left A₁ A₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R3_H2_R1
