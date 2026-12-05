import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H3.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H3

/-!
# Only z = 17 and z = 257 remain

Setting of the step H3: `n` unitary perfect, `z` the only odd prime with `z ^ 2 ∣ n`, `7 ≤ z < 2100`, the exponent
`a` of 2 at least 10 and divisible by 4, and the list of excluded 2-adic residues of `a`.

As `a` is even, `2 ^ a + 1 = 2 mod 3`, so it has a prime factor `= 2 mod 3`.

* Proved here: if `2 ^ a + 1` has a prime factor `t = 2 mod 3` with `t ≠ z`, there is no such `n`, for every
  prime `z ≥ 7`. `t` is a simple prime of `n`, it is the only simple prime `p` with `3 ∣ p + 1`, it divides no
  `p + 1`, `9` does not divide `t + 1`, hence `t ≥ 257` (Fermat in base 16 and a finite table). The path weights
  of `master_gen` (ancestor file) with the weight `4/3 (1 + 1/t)` at 3 and `1 + 1/t` at `t` then give a product
  below 2 (tables of z-leaves for `z < 31`). This covers every `z = 1 mod 3`.
* Otherwise every prime factor `t ≠ z` of `2 ^ a + 1` is `1 mod 3`, so `z ∣ 2 ^ a + 1` (and `z = 2 mod 3`).
  If `z ∣ 2 ^ a + 1`, `w` is odd and `z - 1 ∣ a * w`, then `2 ^ (a * w)` is `-1` and `1` modulo `z`: impossible.
  With the 2-adic hypotheses of H3 this leaves only `z = 17` with `a % 8 = 4` and `z = 257` with `a % 16 = 8`.

H1 is the case `z = 17`, H2 the case `z = 257`; each keeps the hypotheses of H3 that are not implied by the
others and adds the derived facts (the residue of `a`, the parity of the exponent of 257, and the residue
`1 mod 3` of every other prime factor of `2 ^ a + 1`).

The proof of the closed case is adapted from the merged proof file
proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R4.H1.lean (odd_core, odd_top, zmass_split, fiber_shift,
zmass_table, zmass_fin) and uses the lemmas master_gen, facts, kernel_balance of the ancestor reductions.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4_H3_R1

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    (Odd (n.factorization 17) → n.factorization 17 % 6 = 1) →
    10 ≤ padicValNat 2 n → padicValNat 2 n % 8 = 4 →
    (∀ t : ℕ, t.Prime → t ∣ 2 ^ padicValNat 2 n + 1 → t ≠ 17 → t % 3 = 1) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 257) →
    Even (n.factorization 257) →
    10 ≤ padicValNat 2 n → padicValNat 2 n % 16 = 8 →
    (∀ t : ℕ, t.Prime → t ∣ 2 ^ padicValNat 2 n + 1 → t ≠ 257 → t % 3 = 1) →
    padicValNat 2 n ≤ A

section closed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

-- Fermat's little theorem for the base 16.
theorem sixteen_pow_mod {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    16 ^ k % p = 16 ^ (k % (p - 1)) % p := by
  have hcop : Nat.Coprime 16 p := by
    have h2 : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two hp).mpr (Ne.symm hp2)
    have h := Nat.Coprime.pow_left 4 h2
    norm_num at h
    exact h
  have hf : 16 ^ (p - 1) ≡ 1 [MOD p] := by
    have h := Nat.ModEq.pow_totient hcop
    rwa [Nat.totient_prime hp] at h
  have hk : k = (p - 1) * (k / (p - 1)) + k % (p - 1) := (Nat.div_add_mod k (p - 1)).symm
  have h1 : (16 ^ (p - 1)) ^ (k / (p - 1)) * 16 ^ (k % (p - 1)) ≡
      1 ^ (k / (p - 1)) * 16 ^ (k % (p - 1)) [MOD p] := (hf.pow _).mul_right _
  rw [one_pow, one_mul, ← pow_mul, ← pow_add, ← hk] at h1
  exact h1

-- No prime p < 257 with p % 3 = 2, other than 2 and 17, divides a number 16^i + 1.
theorem small_table : ∀ p : Fin 257, p.val % 3 = 2 → p.val ≠ 2 → p.val ≠ 17 → p.val.Prime →
    ∀ i : Fin 256, i.val < p.val - 1 → (16 ^ i.val + 1) % p.val ≠ 0 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem t_large {t k : ℕ} (ht : t.Prime) (h3 : t % 3 = 2) (h2 : t ≠ 2) (h17 : t ≠ 17)
    (hd : t ∣ 16 ^ k + 1) : 257 ≤ t := by
  by_contra hlt
  push Not at hlt
  have hmod := sixteen_pow_mod ht h2 k
  have h0 : (16 ^ k + 1) % t = 0 := Nat.mod_eq_zero_of_dvd hd
  have ht1 := ht.two_le
  have hr : k % (t - 1) < t - 1 := Nat.mod_lt _ (by omega)
  refine small_table ⟨t, hlt⟩ h3 h2 h17 ht ⟨k % (t - 1), by omega⟩ hr ?_
  show (16 ^ (k % (t - 1)) + 1) % t = 0
  rw [Nat.add_mod, ← hmod, ← Nat.add_mod]
  exact h0

-- Adapted from odd_core of the merged proof file of the step ...H4.R4.H1: there no simple prime p has
-- 3 | p + 1; here exactly one, t, has it, and the weight of 3 becomes 4/3 (1 + 1/t).
theorem t_core {m K K' t : ℕ} {N P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) (hm : 10 ≤ m)
    (ht257 : 257 ≤ t) (htu : ∀ p ∈ P, 3 ∣ p + 1 → p = t) (htc : ∀ p ∈ P, ¬ t ∣ p + 1)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7P : 7 ∈ P → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hΛ : ∀ L : Finset ℕ, L ⊆ P →
      (∀ q ∈ L, (∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ q + 1 → c ∈ N) ∧ ¬ ∃ k, q + 1 = 2 ^ k) →
      (K' : ℚ) / K * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M) : False := by
  classical
  have htq : (257 : ℚ) ≤ t := by exact_mod_cast ht257
  have hti0 : (0 : ℚ) ≤ 1 / (t : ℚ) := by positivity
  have hti : 1 / (t : ℚ) ≤ 1 / 257 := one_div_le_one_div_of_le (by norm_num) htq
  let β : ℕ → ℚ := fun q => if q = 3 then 4 / 3 * (1 + 1 / (t : ℚ)) else
    if q = t then 1 + 1 / (t : ℚ) else if q = 7 then b7 else
    if q = 13 then 56 / 51 else ((q : ℚ) + 1) / ((q : ℚ) - 1)
  have hβ3 : β 3 = 4 / 3 * (1 + 1 / (t : ℚ)) := by simp [β]
  have hβt : β t = 1 + 1 / (t : ℚ) := by simp [β, show t ≠ 3 by omega]
  have hβ7 : β 7 = b7 := by simp [β, show (7 : ℕ) ≠ t by omega]
  have hβ13 : β 13 = 56 / 51 := by simp [β, show (13 : ℕ) ≠ t by omega]
  have hβB : ∀ q : ℕ, q ≠ 3 → q ≠ t → q ≠ 7 → q ≠ 13 → β q = ((q : ℚ) + 1) / ((q : ℚ) - 1) :=
    fun q h3 ht h7 h13 => by simp [β, h3, ht, h7, h13]
  have hB : ∀ p ∈ P, 1 + 1 / (p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    intro p hp
    by_cases hp3 : p = 3
    · subst hp3
      rw [hβ3]
      have e1 : 1 + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
      have e2 : (((3 : ℕ) : ℚ) + 1) / (((3 : ℕ) : ℚ) - 1) = 2 := by norm_num
      rw [e1, e2]
      constructor
      · linarith
      · linarith
    by_cases hpt : p = t
    · subst hpt
      rw [hβt]
      exact ⟨le_refl _, one_add_le_B (hP p hp).1.two_le⟩
    by_cases hp7 : p = 7
    · subst hp7
      rw [hβ7]
      obtain ⟨h1, h2⟩ := h7P hp
      constructor
      · have e : 1 + 1 / ((7 : ℕ) : ℚ) = 8 / 7 := by norm_num
        rw [e]
        linarith
      · have e : (((7 : ℕ) : ℚ) + 1) / (((7 : ℕ) : ℚ) - 1) = 4 / 3 := by norm_num
        rw [e]
        exact h2
    by_cases hp13 : p = 13
    · subst hp13
      rw [hβ13]
      norm_num
    · rw [hβB p hp3 hpt hp7 hp13]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_refl _⟩
  obtain ⟨L, hLP, hLleaf, hmain⟩ := master_gen hP hK hK0 E β hB
    (fun p hp c hc hcd _ hne => by
      have hpp := (hP p hp).1
      have hup := (hB p hp).2
      by_cases hc3 : c = 3
      · subst hc3
        have hpt := htu p hp hcd
        subst hpt
        rw [hβ3, hβt]
        have e1 : 1 + 1 / ((3 : ℕ) : ℚ) = 4 / 3 := by norm_num
        rw [e1]
      by_cases hct : c = t
      · subst hct
        exact absurd hcd (htc p hp)
      by_cases hc7 : c = 7
      · subst hc7
        have hb := (h7P hc).1
        rw [hβ7]
        by_cases hp13 : p = 13
        · subst hp13
          rw [hβ13]
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * (56 / 51) = 64 / 51 := by norm_num
          rw [e]
          exact hb
        · have far : 41 ≤ p := by
            by_contra! small
            obtain ⟨j, hj⟩ := hcd
            have near : j < 6 := by omega
            have key := (by decide +kernel :
              ∀ i : Fin 6, (7 * i.val - 1).Prime → 7 * i.val - 1 = 13) ⟨j, near⟩
            have hpr : (7 * (⟨j, near⟩ : Fin 6).val - 1).Prime := by
              simpa only [← hj, Nat.add_sub_cancel] using hpp
            have e13 : 7 * j - 1 = 13 := key hpr
            exact hp13 (by omega)
          refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 41) (by norm_num) far hup ?_
          have e : (1 + 1 / ((7 : ℕ) : ℚ)) * ((((41 : ℕ) : ℚ) + 1) / (((41 : ℕ) : ℚ) - 1)) = 6 / 5 := by
            norm_num
          rw [e]
          linarith
      by_cases hc13 : c = 13
      · subst hc13
        rw [hβ13]
        have far : 103 ≤ p := by
          by_contra! small
          obtain ⟨j, hj⟩ := hcd
          have near : j < 8 := by omega
          have bad := (by decide +kernel : ∀ i : Fin 8, ¬ (13 * i.val - 1).Prime) ⟨j, near⟩
          exact bad (by simpa only [← hj, Nat.add_sub_cancel] using hpp)
        refine OMA.R_Erdos1052_erdos_1052_R1_H2_R1.step_ge (t := 103) (by norm_num) far hup ?_
        norm_num
      · exact absurd (hβB c hc3 hct hc7 hc13) hne)
  have hβpos : ∀ q ∈ L, 0 < β q := fun q hq => by
    have h0 : (0 : ℚ) ≤ 1 / (q : ℚ) := by positivity
    linarith [(hB q (hLP hq)).1]
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hKr0 : (0 : ℚ) ≤ (K' : ℚ) / K := div_nonneg (Nat.cast_nonneg _) hKq.le
  have hsplit := Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k, q + 1 = 2 ^ k) β
  have hrest := hΛ (L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k))
    ((Finset.filter_subset _ _).trans hLP)
    (fun q hq => ⟨hLleaf q (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩)
  have hrest' : (K' : ℚ) / K * ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q ≤ M := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hKr0) hrest
    exact Finset.prod_le_prod (fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le)
      (fun q hq => (hB q (hLP (Finset.mem_filter.mp hq).1)).2)
  have hmers : ∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q ≤
      (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) := by
    refine mersenne_bound β _ (fun q hq => (hP q (hLP (Finset.mem_filter.mp hq).1)).1)
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => ⟨hβpos q (Finset.mem_filter.mp hq).1,
        (hB q (hLP (Finset.mem_filter.mp hq).1)).2⟩) ?_
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by omega) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    refine ⟨?_, hb7, by norm_num, by norm_num⟩
    nlinarith
  have hb : (0 : ℚ) ≤ b7 := by linarith
  have hvals : (β 3 * β 7 * β 31 * β 127) * (2048 / 2047) ≤
      (4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) := by
    rw [hβ3, hβ7, hβB 31 (by norm_num) (by omega) (by norm_num) (by norm_num),
      hβB 127 (by norm_num) (by omega) (by norm_num) (by norm_num)]
    have e31 : (((31 : ℕ) : ℚ) + 1) / (((31 : ℕ) : ℚ) - 1) = 32 / 30 := by norm_num
    have e127 : (((127 : ℕ) : ℚ) + 1) / (((127 : ℕ) : ℚ) - 1) = 128 / 126 := by norm_num
    rw [e31, e127]
    nlinarith [mul_le_mul_of_nonneg_right hti hb]
  have hmers' := hmers.trans hvals
  have hb70 : (0 : ℚ) ≤ (4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hb) (by norm_num))
      (by norm_num)) (by norm_num)
  have hrest0 : (0 : ℚ) ≤ ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q :=
    Finset.prod_nonneg fun q hq => (hβpos q (Finset.mem_filter.mp hq).1).le
  have hT : 1 + 1 / (2 : ℚ) ^ m ≤ 1025 / 1024 := by
    have h2 : (2 : ℚ) ^ 10 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    have : 1 / (2 : ℚ) ^ m ≤ 1 / (2 : ℚ) ^ 10 := one_div_le_one_div_of_le (by positivity) h2
    norm_num at this ⊢
    linarith
  have hL1 : (K' : ℚ) / K * ∏ q ∈ L, β q ≤
      (4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M := by
    rw [← hsplit]
    calc (K' : ℚ) / K * ((∏ q ∈ L.filter (fun q => ∃ k, q + 1 = 2 ^ k), β q) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q)
        ≤ (K' : ℚ) / K * (((4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047)) *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmers' hrest0) hKr0
      _ = (4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * ((K' : ℚ) / K *
            ∏ q ∈ L.filter (fun q => ¬ ∃ k, q + 1 = 2 ^ k), β q) := by ring
      _ ≤ (4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M :=
          mul_le_mul_of_nonneg_left hrest' hb70
  have hfin : (2 : ℚ) ≤ 1025 / 1024 *
      ((4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) := by
    refine hmain.trans ?_
    rw [mul_assoc]
    exact mul_le_mul hT hL1 (mul_nonneg hKr0
      (Finset.prod_nonneg fun q hq => (hβpos q hq).le)) (by norm_num)
  exact absurd hfin (not_le.mpr hM)

-- Adapted from odd_top of the same merged proof file: from the unitary perfect number to t_core, for a prime
-- t = 2 mod 3, t ≠ z, dividing 2^a + 1 (any residue of z modulo 3).
theorem t_top {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (hzlo : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ht : t.Prime) (ht3 : t % 3 = 2) (htz : t ≠ z) (htd : t ∣ 2 ^ padicValNat 2 n + 1)
    (b7 M : ℚ) (hb7 : 1 ≤ b7) (h7z : z ≠ 7 → 64 / 51 ≤ b7 ∧ b7 ≤ 4 / 3)
    (hM : 1025 / 1024 * ((4 / 3) * (258 / 257) * b7 * (32 / 30) * (128 / 126) * (2048 / 2047) * M) < 2)
    (hmass : ∀ L : Finset ℕ, (∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) →
      (1 + 1 / ((z : ℚ)) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M)
    (h4 : 4 ∣ padicValNat 2 n) (hm10 : 10 ≤ padicValNat 2 n) : False := by
  have hn0 : n ≠ 0 := h.2.ne'
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  rw [← hfac] at h4 hm10 htd
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have hz2 : z ≠ 2 := by omega
  obtain ⟨hzn, hsim⟩ := simple_of_unique_repeated hn0 hS
  have hzpf : z ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hz, hzn, hn0⟩
  have hze : 2 ≤ n.factorization z :=
    (hz.pow_dvd_iff_le_factorization hn0).mp ((hS z).mpr rfl).2.2
  have hs' : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ ({z} : Finset ℕ) → n.factorization r = 1 :=
    fun r hr hr2 hrN => hsim r hr hr2 (fun e => hrN (Finset.mem_singleton.mpr e))
  have E := kernel_balance (N := {z}) h h2 hs'
  have hP : ∀ p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({z} : Finset ℕ)),
      p.Prime ∧ p ≠ 2 := fun p hp => by
    have h1 := (Finset.mem_filter.mp hp).1
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase h1), Finset.ne_of_mem_erase h1⟩
  rw [filter_mem_singleton hzpf hz2, Finset.prod_singleton, Finset.prod_singleton] at E
  have hK : ∀ c : ℕ, c.Prime → c ∣ z ^ n.factorization z → c ∈ ({z} : Finset ℕ) := fun c hc hd =>
    Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hc hz).mp (hc.dvd_of_dvd_pow hd))
  have hzq : (7 : ℚ) ≤ z := by exact_mod_cast hzlo
  have hpow : (z : ℚ) ^ 2 ≤ (z : ℚ) ^ n.factorization z := pow_le_pow_right₀ (by linarith) hze
  have hpow0 : (0 : ℚ) < (z : ℚ) ^ 2 := by positivity
  have hratio : ((1 + z ^ n.factorization z : ℕ) : ℚ) / ((z ^ n.factorization z : ℕ) : ℚ) ≤
      1 + 1 / (z : ℚ) ^ 2 := by
    push_cast
    rw [div_le_iff₀ (by linarith)]
    have h1 : 1 / (z : ℚ) ^ 2 * (z : ℚ) ^ n.factorization z ≥ 1 := by
      rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpow0]
      linarith
    nlinarith
  have h3N : 3 ∉ ({z} : Finset ℕ) := fun h' => by
    have := Finset.mem_singleton.mp h'
    omega
  obtain ⟨-, S2, S3, S4, -, S6, -, -⟩ := facts hP hK E
  have h16 : 2 ^ n.factorization 2 = 16 ^ (n.factorization 2 / 4) := by
    rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul]
    congr 1
    omega
  have htd16 : t ∣ 16 ^ (n.factorization 2 / 4) + 1 := by
    rw [← h16]
    exact htd
  have hev : 2 ∣ 16 ^ (n.factorization 2 / 4) := dvd_pow (by norm_num) (by omega)
  have ht2 : t ≠ 2 := by
    rintro rfl
    exact absurd ((Nat.dvd_add_right hev).mp htd16) (by norm_num)
  have htN : t ∉ ({z} : Finset ℕ) := fun h' => htz (Finset.mem_singleton.mp h')
  have htP := S2 t ht ht2 htN htd
  have ht3d : 3 ∣ t + 1 := by omega
  have h17 : t ≠ 17 := by
    rintro rfl
    exact S6 3 Nat.prime_three (by norm_num) h3N 17 htP (by norm_num)
  have ht257 := t_large ht ht3 ht2 h17 htd16
  refine t_core (N := {z}) (t := t) hP hK (pow_pos hz.pos _) E hm10 ht257
    (fun p hp hd => S3 3 Nat.prime_three (by norm_num) h3N p hp t htP hd ht3d)
    (S4 t ht ht2 htN htd) b7 M hb7 ?_ hM (fun L hLP hL => ?_)
  · intro h7
    refine h7z ?_
    rintro rfl
    exact (Finset.mem_filter.mp h7).2 (Finset.mem_singleton_self 7)
  · have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hP q (hLP hq)).1
    have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq =>
      zleaf_form hz hz2 (hLp q hq) (hP q (hLP hq)).2 (hL q hq).1 (hL q hq).2
    have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
      Finset.prod_nonneg fun q hq => B_nonneg (hLp q hq).one_lt.le
    exact (mul_le_mul_of_nonneg_right hratio hprod0).trans
      (hmass L (fun q hq => ⟨hLp q hq, hform q hq⟩))

-- The z-leaves (copied from the merged proof file ...H4.R4.H1): a finite set X of listed leaves, the leaves
-- 2^k u - 1, and the leaves with z^2 | q + 1.
theorem zmass_split {z u : ℕ} (hz4 : 4 ≤ z) (hu : 3 ≤ u) (X L : Finset ℕ)
    (hX : ∀ x ∈ X, 2 ≤ x)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j)
    (hone : ∀ q ∈ L, ∀ k, 1 ≤ k → q + 1 = 2 ^ k * z →
      q ∈ X ∨ ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  classical
  have hLp : ∀ q ∈ L, q.Prime := fun q hq => (hL q hq).1
  have hform : ∀ q ∈ L, ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j := fun q hq => (hL q hq).2
  choose! K J hKJ using hform
  have hB1 : ∀ x : ℕ, 2 ≤ x → (1 : ℚ) ≤ ((x : ℚ) + 1) / ((x : ℚ) - 1) := by
    intro x hx
    have hx' : (2 : ℚ) ≤ x := by exact_mod_cast hx
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hnn : ∀ S : Finset ℕ, S ⊆ L → (0 : ℚ) ≤ ∏ q ∈ S, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    fun S hS => Finset.prod_nonneg fun q hq => B_nonneg (hLp q (hS hq)).one_lt.le
  have sA := Finset.prod_filter_mul_prod_filter_not L (fun q => q ∈ X)
    (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have s1 := Finset.prod_filter_mul_prod_filter_not (L.filter (fun q => ¬ q ∈ X))
    (fun q => J q = 1) (fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
  have hRL : L.filter (fun q => ¬ q ∈ X) ⊆ L := Finset.filter_subset _ _
  have hA : ∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_le_prod_of_subset_of_one_le
      (f := fun q : ℕ => (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => B_nonneg (hLp q (Finset.mem_filter.mp hq).1).one_lt.le)
      (fun x hx _ => hB1 x (hX x hx))
  have hb2 := zleaf_bound (z := z) hz4 2 (by norm_num)
    ((L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1))
    (fun q hq => by
      obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
      obtain ⟨hk, hj, he⟩ := hKJ q (hRL hqR)
      exact ⟨K q, J q, hk, by omega, he⟩)
  have hb1 : ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    refine fiber_bound hu _ (fun q hq => ?_)
    obtain ⟨hqR, hJ⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqL, hqX⟩ := Finset.mem_filter.mp hqR
    obtain ⟨hk, hj, he⟩ := hKJ q hqL
    rw [hJ, pow_one] at he
    rcases hone q hqL (K q) hk he with h | h
    · exact absurd h hqX
    · exact h
  have hPX0 : (0 : ℚ) ≤ ∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1)) :=
    Finset.prod_nonneg fun x hx => le_trans zero_le_one (hB1 x (hX x hx))
  have hu0 : (0 : ℚ) ≤ (u : ℚ) / ((u : ℚ) - 2) := by
    have hu' : (3 : ℚ) ≤ u := by exact_mod_cast hu
    exact div_nonneg (by linarith) (by linarith)
  rw [← sA, ← s1]
  calc (∏ q ∈ L.filter (fun q => q ∈ X), (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
        ((∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1))) *
          ∏ q ∈ (L.filter (fun q => ¬ q ∈ X)).filter (fun q => ¬ J q = 1),
            (((q : ℚ) + 1) / ((q : ℚ) - 1)))
      ≤ (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
        (((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) :=
        mul_le_mul hA (mul_le_mul hb1 hb2
          (hnn _ ((Finset.filter_subset _ _).trans hRL)) hu0)
          (mul_nonneg (hnn _ ((Finset.filter_subset _ _).trans hRL))
            (hnn _ ((Finset.filter_subset _ _).trans hRL))) hPX0
    _ = _ := by ring

theorem fiber_shift {q k z K0 u : ℕ} (hu : u = 2 ^ K0 * z) (hge : K0 < k)
    (he : q + 1 = 2 ^ k * z) : ∃ k', 1 ≤ k' ∧ q + 1 = 2 ^ k' * u := by
  refine ⟨k - K0, by omega, ?_⟩
  have hk : k = (k - K0) + K0 := by omega
  rw [hu, he, ← mul_assoc, ← pow_add, ← hk]

theorem zmass_table {z K0 u : ℕ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X L : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) * ((u : ℚ) / ((u : ℚ) - 2)) *
        ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3)) := by
  refine zmass_split hz4 hu3 X L hX hL (fun q hq k hk he => ?_)
  rcases Nat.lt_or_ge K0 k with hgt | hle
  · exact Or.inr (fiber_shift hu hgt he)
  · left
    have e : 2 ^ k * z - 1 = q := by omega
    have hpr : (2 ^ k * z - 1).Prime := by
      rw [e]
      exact (hL q hq).1
    have hmem : 2 ^ k * z - 1 ∈ X := hdec ⟨k, by omega⟩ hk hpr
    rw [e] at hmem
    exact hmem

theorem zmass_fin {z K0 u : ℕ} {M : ℚ} (hz4 : 4 ≤ z) (hu3 : 3 ≤ u) (hu : u = 2 ^ K0 * z)
    (X : Finset ℕ) (hX : ∀ x ∈ X, 2 ≤ x)
    (hdec : ∀ i : Fin (K0 + 1), 1 ≤ i.val → (2 ^ i.val * z - 1).Prime → 2 ^ i.val * z - 1 ∈ X)
    (hnum : (1 + 1 / (z : ℚ) ^ 2) * ((∏ x ∈ X, (((x : ℚ) + 1) / ((x : ℚ) - 1))) *
      ((u : ℚ) / ((u : ℚ) - 2)) * ((z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3))) ≤ M)
    (L : Finset ℕ) (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ M :=
  (mul_le_mul_of_nonneg_left (zmass_table hz4 hu3 hu X L hX hdec hL) (by positivity)).trans hnum

-- For z >= 31 no table is needed.
theorem zmass_big {z : ℕ} (hz : 31 ≤ z) (L : Finset ℕ)
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * z ^ j) :
    (1 + 1 / (z : ℚ) ^ 2) * ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      962 / 961 * (31 / 29 * (961 / 958)) := by
  have h := zmass_split (z := z) (u := z) (by omega) (by omega) ∅ L (by simp) hL
    (fun q hq k hk he => Or.inr ⟨k, hk, he⟩)
  rw [Finset.prod_empty, one_mul] at h
  have hzq : (31 : ℚ) ≤ z := by exact_mod_cast hz
  have hsq : (961 : ℚ) ≤ (z : ℚ) ^ 2 := by nlinarith [hzq]
  have h1 : (z : ℚ) / ((z : ℚ) - 2) ≤ 31 / 29 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h2 : (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) ≤ 961 / 958 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h3 : 1 + 1 / (z : ℚ) ^ 2 ≤ 962 / 961 := by
    have : 1 / (z : ℚ) ^ 2 ≤ 1 / 961 := one_div_le_one_div_of_le (by norm_num) hsq
    linarith
  have hprod0 : (0 : ℚ) ≤ ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) :=
    Finset.prod_nonneg fun q hq => B_nonneg (hL q hq).1.one_lt.le
  have h20 : (0 : ℚ) ≤ (z : ℚ) ^ 2 / ((z : ℚ) ^ 2 - 3) := div_nonneg (by positivity) (by linarith)
  exact mul_le_mul h3 (h.trans (mul_le_mul h1 h2 h20 (by norm_num))) hprod0 (by norm_num)

theorem small_cases {z : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 31) :
    z = 7 ∨ z = 11 ∨ z = 13 ∨ z = 17 ∨ z = 19 ∨ z = 23 ∨ z = 29 := by
  interval_cases z <;> first | omega | exact absurd hz (by norm_num)

-- The closed case: a prime t = 2 mod 3, other than z, divides 2^a + 1.
theorem t_all {n z t : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hz : z.Prime) (h7 : 7 ≤ z)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = z)
    (ht : t.Prime) (ht3 : t % 3 = 2) (htz : t ≠ z) (htd : t ∣ 2 ^ padicValNat 2 n + 1)
    (h4 : 4 ∣ padicValNat 2 n) (hm : 10 ≤ padicValNat 2 n) : False := by
  rcases Nat.lt_or_ge z 31 with hlt | hge
  · obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl := small_cases hz h7 hlt
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd 1 (2450 / 1863) (by norm_num)
        (fun hne => absurd rfl hne) (by norm_num)
        (zmass_fin (z := 7) (K0 := 3) (u := 56) (by norm_num) (by norm_num) (by norm_num) {13}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (236192 / 216825) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 11) (K0 := 5) (u := 352) (by norm_num) (by norm_num) (by norm_num) {43}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (442 / 415) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 13) (K0 := 2) (u := 52) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (2465 / 2288) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 17) (K0 := 1) (u := 34) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (65341 / 59607) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 19) (K0 := 2) (u := 76) (by norm_num) (by norm_num) (by norm_num) {37}
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_singleton])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (6095 / 5786) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 23) (K0 := 1) (u := 46) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) h4 hm
    · exact t_top h hz (by norm_num) hS ht ht3 htz htd (64 / 51) (12209 / 11732) (by norm_num)
        (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num)
        (zmass_fin (z := 29) (K0 := 1) (u := 58) (by norm_num) (by norm_num) (by norm_num) ∅
          (by decide) (by decide +kernel) (by norm_num [Finset.prod_empty])) h4 hm
  · exact t_top h hz h7 hS ht ht3 htz htd (64 / 51) (962 / 961 * (31 / 29 * (961 / 958)))
      (by norm_num) (fun _ => ⟨le_refl _, by norm_num⟩) (by norm_num) (zmass_big hge) h4 hm

end closed

-- If z | 2^a + 1, w is odd and z - 1 | a w, then 2^(a w) is both -1 and 1 modulo z.
theorem dvd_contra {z a w : ℕ} (hz : z.Prime) (hz2 : z ≠ 2) (hd : z ∣ 2 ^ a + 1) (hw : Odd w)
    (hzw : z - 1 ∣ a * w) : False := by
  have := Fact.mk hz
  have h1 : (2 : ZMod z) ^ a = -1 := by
    have h0 : ((2 ^ a + 1 : ℕ) : ZMod z) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at h0
    linear_combination h0
  have h2 : (2 : ZMod z) ≠ 0 := by
    intro h0
    have h0' : ((2 : ℕ) : ZMod z) = 0 := by exact_mod_cast h0
    have hdv : z ∣ 2 := (ZMod.natCast_eq_zero_iff _ _).mp h0'
    exact hz2 ((Nat.prime_dvd_prime_iff_eq hz Nat.prime_two).mp hdv)
  have h3 : (2 : ZMod z) ^ (z - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2
  obtain ⟨c, hc⟩ := hzw
  have h4 : (2 : ZMod z) ^ (a * w) = 1 := by rw [hc, pow_mul, h3, one_pow]
  have h5 : (2 : ZMod z) ^ (a * w) = -1 := by rw [pow_mul, h1, hw.neg_one_pow]
  have h6 : (1 : ZMod z) = -1 := h4.symm.trans h5
  exact h2 (by linear_combination h6)

theorem two_adic {a : ℕ}
    (hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} :
      Finset ℕ), a % 2 ^ (r + 1) ≠ 2 ^ r) :
    a % 32 ≠ 16 ∧ a % 64 ≠ 32 ∧ a % 128 ≠ 64 ∧ a % 256 ≠ 128 ∧ a % 512 ≠ 256 ∧ a % 1024 ≠ 512 ∧
      a % 2048 ≠ 1024 :=
  ⟨by simpa using hr 4 (by simp), by simpa using hr 5 (by simp), by simpa using hr 6 (by simp),
    by simpa using hr 7 (by simp), by simpa using hr 8 (by simp), by simpa using hr 9 (by simp),
    by simpa using hr 10 (by simp)⟩

theorem dvd_16 {a : ℕ} (h4 : 4 ∣ a) (h8 : a % 8 ≠ 4) (h16 : a % 16 ≠ 8) : 16 ∣ a := by
  omega

theorem dvd_256 {a : ℕ} (h16 : 16 ∣ a) (r5 : a % 32 ≠ 16) (r6 : a % 64 ≠ 32) (r7 : a % 128 ≠ 64)
    (r8 : a % 256 ≠ 128) : 256 ∣ a := by
  omega

theorem dvd_2048 {a : ℕ} (h256 : 256 ∣ a) (r9 : a % 512 ≠ 256) (r10 : a % 1024 ≠ 512)
    (r11 : a % 2048 ≠ 1024) : 2048 ∣ a := by
  omega

-- With the 2-adic hypotheses of H3, z | 2^a + 1 leaves only z = 17 and z = 257.
theorem z_cases {z a : ℕ} (hz : z.Prime) (h7 : 7 ≤ z) (hlt : z < 2100) (hd : z ∣ 2 ^ a + 1)
    (h4 : 4 ∣ a) (h8 : z ≠ 17 → a % 8 ≠ 4) (h16 : z ≠ 11 → z ≠ 43 → z ≠ 257 → a % 16 ≠ 8)
    (hr : ∀ r ∈ ({4, 5, 6, 7, 8, 9, 10, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} :
      Finset ℕ), a % 2 ^ (r + 1) ≠ 2 ^ r) :
    (z = 17 ∧ a % 8 = 4) ∨ (z = 257 ∧ a % 16 = 8) := by
  have hz2 : z ≠ 2 := by omega
  have hno : ∀ w : ℕ, Odd w → z - 1 ∣ a * w → False := fun w hw hzw => dvd_contra hz hz2 hd hw hzw
  obtain ⟨r5, r6, r7, r8, r9, r10, r11⟩ := two_adic hr
  by_cases h11 : z = 11
  · subst h11
    exact (hno 5 ⟨2, rfl⟩ (by omega)).elim
  by_cases h43 : z = 43
  · subst h43
    exact (hno 21 ⟨10, rfl⟩ (by omega)).elim
  by_cases h17 : z = 17
  · subst h17
    left
    refine ⟨rfl, ?_⟩
    by_contra hne
    have h := dvd_16 h4 hne (h16 (by norm_num) (by norm_num) (by norm_num))
    exact hno 1 odd_one (by rw [mul_one]; exact h)
  by_cases h257 : z = 257
  · subst h257
    right
    refine ⟨rfl, ?_⟩
    by_contra hne
    have h := dvd_256 (dvd_16 h4 (h8 (by norm_num)) hne) r5 r6 r7 r8
    exact hno 1 odd_one (by rw [mul_one]; exact h)
  exfalso
  have ha : 2 ^ 11 ∣ a :=
    dvd_2048 (dvd_256 (dvd_16 h4 (h8 h17) (h16 h11 h43 h257)) r5 r6 r7 r8) r9 r10 r11
  obtain ⟨k, m, hm, hkm⟩ := Nat.exists_eq_two_pow_mul_odd (n := z - 1) (by omega)
  have hk : k ≤ 11 := by
    by_contra hk
    have h1 : 2 ^ 12 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ k ≤ 2 ^ k * m := Nat.le_mul_of_pos_right _ hm.pos
    omega
  refine hno m hm ?_
  rw [hkm]
  exact mul_dvd_mul_right ((pow_dvd_pow 2 hk).trans ha) m

theorem three_dvd_of_odd {e : ℕ} (he : Odd e) : 3 ∣ 1 + 257 ^ e := by
  have h := Odd.nat_add_dvd_pow_add_pow 1 257 he
  rw [one_pow] at h
  exact (by norm_num : 3 ∣ 1 + 257).trans h

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4.H3 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, fun n hn z hz h7 hlt hS h6 _ _ _ _ _ _ _ h8 h16 _ hr hm h4 h89 => ?_⟩
  by_cases hex : ∃ t : ℕ, t.Prime ∧ t % 3 = 2 ∧ t ≠ z ∧ t ∣ 2 ^ padicValNat 2 n + 1
  · obtain ⟨t, ht, ht3, htz, htd⟩ := hex
    exact (t_all hn hz h7 hS ht ht3 htz htd h4 hm).elim
  push Not at hex
  have hmod : (2 ^ padicValNat 2 n + 1) % 3 = 2 := by
    obtain ⟨k, hk⟩ := h4
    rw [hk, pow_mul, Nat.add_mod, Nat.pow_mod]
    norm_num
  have hall : ∀ t : ℕ, t.Prime → t ∣ 2 ^ padicValNat 2 n + 1 → t ≠ z → t % 3 = 1 := by
    intro t ht htd htz
    have h2 : t % 3 ≠ 2 := fun h => hex t ht h htz htd
    have h0 : t % 3 ≠ 0 := by
      intro h0
      have h3 : t = 3 :=
        ((Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp (Nat.dvd_of_mod_eq_zero h0)).symm
      subst h3
      omega
    omega
  have hzd : z ∣ 2 ^ padicValNat 2 n + 1 := by
    obtain ⟨t, ht, htd, ht3⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.exists_prime_mod3 _ hmod
    by_contra hzd
    have h1 := hall t ht htd (fun e => hzd (e ▸ htd))
    omega
  rcases z_cases hz h7 hlt hzd h4 h8 h16 hr with ⟨rfl, ha⟩ | ⟨rfl, ha⟩
  · exact (hA n hn hS (h6 (by norm_num)) hm ha hall).trans (le_max_left _ _)
  · have heven : Even (n.factorization 257) := by
      by_contra hodd
      have h3 := h89 (three_dvd_of_odd (Nat.not_even_iff_odd.mp hodd))
      omega
    exact (hB n hn hS heven hm ha hall).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R4_H3_R1
