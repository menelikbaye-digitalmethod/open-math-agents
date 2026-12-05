import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3

/-! # Cunningham-vs-wide chain decomposition and `1531` cutoff for `R3.H2`

Decomposes ascending simple-prime chains `l` (`q ∣ p + 1 ∧ 2 * q ≤ p + 1`, `3 < q`) in the
sole-repeated-prime-`3`, `5 ∣ n` branch:
1. Every chain edge satisfies `2 * q ∣ p + 1`, hence splits into a pure Cunningham step
   (`p + 1 = 2 * q`) or a wide step (`2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1`).
2. Any 4-term Cunningham chain `[q0, q1, q2, q3]` of primes `> 3` forces `q0 % 30 = 1` and
   `1531 ≤ q0` (`cunningham4_cutoff`), so trimming at most `3` trailing elements reduces arbitrary
   pure Cunningham chains to `(q % 30 = 1 ∧ 1531 ≤ q)` chains (`H1`).
3. Classifies the unique unitary-product source of `5 ∣ n` into power-seed supply
   (`(a % 4 = 2 ∧ e % 4 ≠ 2) ∨ (e % 4 = 2 ∧ a % 4 ≠ 2)` with `∀ p > 3, ¬ 5 ∣ p + 1`, `H2`) vs
   a unique simple prime supplier `19 ≤ q5` with `10 ∣ q5 + 1` (`H3`), and bounds total chain
   length by `(W + 1) * (C + 3)` via `wide_bound_chain`.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R1.H1.R1.H1.R2.H1.R3.H2
-- Credit: @ALavault

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1

open Finset

lemma edge_dichotomy {q p : ℕ} (hq : q.Prime) (hq3 : 3 < q) (hp : p.Prime) (hp3 : 3 < p)
    (hdvd : q ∣ p + 1) : 2 * q ∣ p + 1 ∧ (p + 1 = 2 * q ∨ 4 * q ≤ p + 1) := by
  have h2p : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := hp.odd_of_ne_two (by omega)
    exact ⟨k + 1, by omega⟩
  have hcop : Nat.Coprime 2 q := (Nat.coprime_primes Nat.prime_two hq).mpr (by omega)
  have h2q : 2 * q ∣ p + 1 := hcop.mul_dvd_of_dvd_of_dvd h2p hdvd
  refine ⟨h2q, ?_⟩
  obtain ⟨m, hm⟩ := h2q
  have hmpos : 1 ≤ m := by
    by_contra h0
    have hm0 : m = 0 := by omega
    rw [hm0, mul_zero] at hm
    omega
  by_cases hm1 : m = 1
  · left; rw [hm, hm1, mul_one]
  · right
    have hm2 : 2 ≤ m := by omega
    calc 4 * q = 2 * q * 2 := by ring
      _ ≤ 2 * q * m := Nat.mul_le_mul_left (2 * q) hm2
      _ = p + 1 := hm.symm

lemma not_prime_of_mod_zero {d q : ℕ} (hq : q.Prime) (h1 : 1 < d) (hlt : d < q) (hm : q % d = 0) :
    False := by
  rcases hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hm) with rfl | rfl <;> omega

lemma cunningham4_below_1531 :
    (List.range 50).all (fun j =>
      let q0 := 30 * (j + 1) + 1
      let q1 := 2 * q0 - 1
      let q2 := 2 * q1 - 1
      let q3 := 2 * q2 - 1
      ([7, 11, 13, 17, 19, 23, 29, 31] : List ℕ).any (fun d =>
        decide ((1 < d ∧ d < q0 ∧ q0 % d = 0) ∨ (1 < d ∧ d < q1 ∧ q1 % d = 0) ∨
          (1 < d ∧ d < q2 ∧ q2 % d = 0) ∨ (1 < d ∧ d < q3 ∧ q3 % d = 0)))) = true := by decide

lemma cunningham4_cutoff {q0 q1 q2 q3 : ℕ}
    (hq0 : q0.Prime) (hq0_gt : 3 < q0) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq3 : q3.Prime)
    (he1 : q1 + 1 = 2 * q0) (he2 : q2 + 1 = 2 * q1) (he3 : q3 + 1 = 2 * q2) :
    q0 % 30 = 1 ∧ 1531 ≤ q0 := by
  have hq0_2 : q0 % 2 = 1 := Nat.odd_iff.mp (hq0.odd_of_ne_two (by omega))
  have hq0_30 : q0 % 3 ≠ 0 := fun h0 => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq0).mp (Nat.dvd_of_mod_eq_zero h0)
    omega
  have hq0_3 : q0 % 3 = 1 := by
    by_contra hne1
    have h2 : q0 % 3 = 2 := by omega
    have hd3 : 3 ∣ q1 := Nat.dvd_of_mod_eq_zero (by omega)
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq1).mp hd3
    omega
  have hq0_5 : q0 % 5 = 1 := by
    by_contra hne1
    have hcases : q0 % 5 = 0 ∨ q0 % 5 = 2 ∨ q0 % 5 = 3 ∨ q0 % 5 = 4 := by omega
    rcases hcases with h0 | h2 | h3 | h4
    · have heq5 : 5 = q0 :=
        (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq0).mp (Nat.dvd_of_mod_eq_zero h0)
      have hq1_9 : q1 = 9 := by omega
      rw [hq1_9] at hq1
      exact absurd hq1 (by decide)
    · have hd5 : 5 ∣ q2 := Nat.dvd_of_mod_eq_zero (by omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq2).mp hd5
      omega
    · have hd5 : 5 ∣ q1 := Nat.dvd_of_mod_eq_zero (by omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq1).mp hd5
      omega
    · have hd5 : 5 ∣ q3 := Nat.dvd_of_mod_eq_zero (by omega)
      have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 5) hq3).mp hd5
      omega
  have hdiv2 : (q0 / 2) % 3 = 0 := by omega
  have hq0_6 : q0 = 6 * ((q0 / 2) / 3) + 1 := by omega
  have hdiv6 : ((q0 / 2) / 3) % 5 = 0 := by omega
  let k := ((q0 / 2) / 3) / 5
  have hq0_30_eq : q0 = 30 * k + 1 := by dsimp only [k]; omega
  refine ⟨by omega, ?_⟩
  by_contra hlt
  have hk_sub : k - 1 < 50 := by omega
  have hall := List.all_eq_true.mp cunningham4_below_1531 (k - 1) (List.mem_range.mpr hk_sub)
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp hall
  simp only [decide_eq_true_eq] at hd
  have e0 : 30 * (k - 1 + 1) + 1 = q0 := by omega
  rw [e0] at hd
  have e1 : 2 * q0 - 1 = q1 := by omega
  rw [e1] at hd
  have e2 : 2 * q1 - 1 = q2 := by omega
  rw [e2] at hd
  have e3 : 2 * q2 - 1 = q3 := by omega
  rw [e3] at hd
  rcases hd with ⟨h1, hlt0, hm⟩ | ⟨h1, hlt1, hm⟩ | ⟨h1, hlt2, hm⟩ | ⟨h1, hlt3, hm⟩
  · exact not_prime_of_mod_zero hq0 h1 hlt0 hm
  · exact not_prime_of_mod_zero hq1 h1 hlt1 hm
  · exact not_prime_of_mod_zero hq2 h1 hlt2 hm
  · exact not_prime_of_mod_zero hq3 h1 hlt3 hm

lemma cunningham_trim3 {S : Finset ℕ}
    (hS : ∀ q ∈ S, q.Prime ∧ 3 < q) :
    ∀ c : List ℕ,
      (∀ x ∈ c, x ∈ S) →
      c.IsChain (fun q p => p + 1 = 2 * q) →
      ∃ c0 : List ℕ, c.length ≤ c0.length + 3 ∧
        (c0 = [] ∨ c0.head? = c.head?) ∧
        (∀ q ∈ c0, q ∈ S ∧ q % 30 = 1 ∧ 1531 ≤ q) ∧
        c0.IsChain (fun q p => p + 1 = 2 * q)
  | [], _, _ => ⟨[], by simp, Or.inl rfl, by simp, .nil⟩
  | [_], _, _ => ⟨[], by simp, Or.inl rfl, by simp, .nil⟩
  | [_, _], _, _ => ⟨[], by simp, Or.inl rfl, by simp, .nil⟩
  | [_, _, _], _, _ => ⟨[], by simp, Or.inl rfl, by simp, .nil⟩
  | q0 :: q1 :: q2 :: q3 :: rest, hmem, hch => by
    obtain ⟨he1, hch1⟩ := List.isChain_cons_cons.mp hch
    obtain ⟨he2, hch2⟩ := List.isChain_cons_cons.mp hch1
    obtain ⟨he3, _⟩ := List.isChain_cons_cons.mp hch2
    have hq0S : q0 ∈ S := hmem q0 (by simp)
    have hq1S : q1 ∈ S := hmem q1 (by simp)
    have hq2S : q2 ∈ S := hmem q2 (by simp)
    have hq3S : q3 ∈ S := hmem q3 (by simp)
    obtain ⟨hm30, h1531⟩ := cunningham4_cutoff (hS q0 hq0S).1 (hS q0 hq0S).2
      (hS q1 hq1S).1 (hS q2 hq2S).1 (hS q3 hq3S).1 he1 he2 he3
    obtain ⟨c0', hlen', hhead', hmem', hch'⟩ :=
      cunningham_trim3 hS (q1 :: q2 :: q3 :: rest)
        (fun x hx => hmem x (List.mem_cons_of_mem q0 hx)) hch1
    rcases c0' with _ | ⟨y, ys⟩
    · refine ⟨[q0], by simp at hlen' ⊢; omega, Or.inr rfl, ?_, .singleton q0⟩
      intro q hq
      rw [List.mem_singleton.mp hq]
      exact ⟨hq0S, hm30, h1531⟩
    · have hy : y = q1 := by
        rcases hhead' with hnil | hh
        · simp at hnil
        · simpa using hh
      rw [hy] at hlen' hmem' hch'
      refine ⟨q0 :: q1 :: ys, by simp at hlen' ⊢; omega, Or.inr rfl, ?_,
        List.isChain_cons_cons.mpr ⟨he1, hch'⟩⟩
      intro q hq
      rcases List.mem_cons.mp hq with hqq0 | htail
      · rw [hqq0]; exact ⟨hq0S, hm30, h1531⟩
      · exact hmem' q htail

lemma split_chain_step {S : Finset ℕ} :
    ∀ (k : ℕ) (l : List ℕ),
      (∀ x ∈ l, x ∈ S) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      k + 1 ≤ l.length →
      (∃ c : List ℕ, c.length = k + 1 ∧ c.head? = l.head? ∧ (∀ x ∈ c, x ∈ S) ∧
        c.IsChain (fun q p => p + 1 = 2 * q)) ∨
      (∃ l' : List ℕ, l.length ≤ k + l'.length ∧ (∀ x ∈ l', x ∈ S) ∧
        l'.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) ∧
        (l'.zip l'.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) + 1 ≤
          (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)))
  | 0, [], _, _, hlen => by simp at hlen
  | 0, x :: rest, hmem, _, _ =>
    Or.inl ⟨[x], rfl, rfl, fun y hy => by rw [List.mem_singleton.mp hy]; exact hmem x (by simp),
      .singleton x⟩
  | k + 1, [], _, _, hlen => by simp at hlen
  | k + 1, [_], _, _, hlen => by simp at hlen
  | k + 1, x :: y :: rest, hmem, hch, hlen => by
    obtain ⟨hxy, hrest⟩ := List.isChain_cons_cons.mp hch
    have hmem_tail : ∀ z ∈ y :: rest, z ∈ S := fun z hz => hmem z (List.mem_cons_of_mem x hz)
    by_cases h4 : 4 * x ≤ y + 1
    · right
      refine ⟨y :: rest, by simp, hmem_tail, hrest, ?_⟩
      simp [h4]
    · have hyx : y + 1 = 2 * x := by
        rcases hxy with heq | ⟨_, hge⟩
        · exact heq
        · exfalso; exact h4 hge
      have hlen' : k + 1 ≤ (y :: rest).length := by simp at hlen ⊢; omega
      rcases split_chain_step k (y :: rest) hmem_tail hrest hlen' with
        ⟨c, hclen, hchead, hcS, hcch⟩ | ⟨l', hllen, hl'S, hl'ch, hcnt⟩
      · rcases c with _ | ⟨z, zs⟩
        · simp at hclen
        · have hz : z = y := by simpa using hchead
          subst hz
          left
          refine ⟨x :: z :: zs, by simpa using hclen, rfl, ?_, List.isChain_cons_cons.mpr ⟨hyx, hcch⟩⟩
          intro u hu
          rcases List.mem_cons.mp hu with hux | hut
          · rw [hux]; exact hmem x (by simp)
          · exact hcS u hut
      · right
        refine ⟨l', by simp at hllen ⊢; omega, hl'S, hl'ch, ?_⟩
        simp [h4] at hcnt ⊢
        omega

lemma wide_bound_chain {S : Finset ℕ} (K : ℕ)
    (hnoK : ∀ c : List ℕ, c.length = K + 1 → (∀ x ∈ c, x ∈ S) →
      ¬ c.IsChain (fun q p => p + 1 = 2 * q)) :
    ∀ (W : ℕ) (l : List ℕ),
      (∀ x ∈ l, x ∈ S) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ W →
      l.length ≤ (W + 1) * K
  | 0, l, hl, hch, hcnt => by
    by_contra! hgt
    have hlen : K + 1 ≤ l.length := by omega
    rcases split_chain_step K l hl hch hlen with ⟨c, hclen, _, hcS, hcch⟩ | ⟨l', _, _, _, hc'⟩
    · exact hnoK c hclen hcS hcch
    · omega
  | W + 1, l, hl, hch, hcnt => by
    by_contra! hgt
    have hlen : K + 1 ≤ l.length := by
      rcases Nat.eq_zero_or_pos K with rfl | hKpos
      · simp at hgt; omega
      · nlinarith
    rcases split_chain_step K l hl hch hlen with
      ⟨c, hclen, _, hcS, hcch⟩ | ⟨l', hllen, hl'S, hl'ch, hc'⟩
    · exact hnoK c hclen hcS hcch
    · have ih := wide_bound_chain K hnoK W l' hl'S hl'ch (by omega)
      nlinarith

lemma five_dvd_one_add_two_pow {a : ℕ} : 5 ∣ 1 + 2 ^ a ↔ a % 4 = 2 := by
  have hdiv : a = 4 * (a / 4) + a % 4 := (Nat.div_add_mod a 4).symm
  have hk : (2 ^ 4) ^ (a / 4) % 5 = 1 := by rw [Nat.pow_mod]; simp
  have hm : 2 ^ a % 5 = 2 ^ (a % 4) % 5 := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, hk, one_mul, Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]
  have hlt : a % 4 < 4 := Nat.mod_lt a (by decide)
  generalize a % 4 = r at hlt ⊢
  interval_cases r <;> decide

lemma five_dvd_one_add_three_pow {e : ℕ} : 5 ∣ 1 + 3 ^ e ↔ e % 4 = 2 := by
  have hdiv : e = 4 * (e / 4) + e % 4 := (Nat.div_add_mod e 4).symm
  have hk : (3 ^ 4) ^ (e / 4) % 5 = 1 := by rw [Nat.pow_mod]; simp
  have hm : 3 ^ e % 5 = 3 ^ (e % 4) % 5 := by
    conv_lhs => rw [hdiv, pow_add, pow_mul, Nat.mul_mod, hk, one_mul, Nat.mod_mod]
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hm]
  have hlt : e % 4 < 4 := Nat.mod_lt e (by decide)
  generalize e % 4 = r at hlt ⊢
  interval_cases r <;> decide

lemma five_source_classify {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) (h5 : 5 ∣ n) :
    (((padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 ≠ 2) ∨
      (n.factorization 3 % 4 = 2 ∧ padicValNat 2 n % 4 ≠ 2)) ∧
      ∀ p ∈ n.primeFactors, 3 < p → ¬ 5 ∣ p + 1) ∨
    (padicValNat 2 n % 4 ≠ 2 ∧ n.factorization 3 % 4 ≠ 2 ∧
      ∃ q5 ∈ n.primeFactors, 19 ≤ q5 ∧ 10 ∣ q5 + 1 ∧
        ∀ p ∈ n.primeFactors, 3 < p → 5 ∣ p + 1 → p = q5) := by
  have hn0 := hn.2.ne'
  have hbal := OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn
  have h5d : 5 ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
    rw [hbal]; exact dvd_mul_of_dvd_right h5 2
  obtain ⟨s, hs, hsd⟩ := (by decide : Nat.Prime 5).prime.exists_mem_finset_dvd h5d
  have hunique : ∀ a ∈ n.primeFactors, ∀ b ∈ n.primeFactors,
      5 ∣ 1 + a ^ n.factorization a → 5 ∣ 1 + b ^ n.factorization b → a = b := by
    intro a ha b hb da db
    by_contra hab
    have hsub : ({a, b} : Finset ℕ) ⊆ n.primeFactors := by
      intro z hz; simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact ha
      · exact hb
    have hboth := Finset.prod_dvd_prod_of_subset _ _ (fun p => 1 + p ^ n.factorization p) hsub
    have h25_2n : 5 ^ 2 ∣ 2 * n := by
      rw [← hbal, sq]
      exact (mul_dvd_mul da db).trans (by simpa [hab] using hboth)
    have hcop : Nat.Coprime (5 ^ 2) 2 :=
      ((Nat.coprime_primes (by decide) Nat.prime_two).mpr (by decide)).pow_left 2
    have h25 : 5 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left h25_2n
    have heq := (rep 5).mp ⟨by decide, by decide, h25⟩
    omega
  have hsimple : ∀ p ∈ n.primeFactors, 3 < p → n.factorization p = 1 := by
    intro p hp hp3
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpos := hpr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    by_contra hne
    have hsq := (hpr.pow_dvd_iff_le_factorization hn0).mpr (by omega : 2 ≤ n.factorization p)
    have := (rep p).mp ⟨hpr, by omega, hsq⟩
    omega
  have hm2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn, hn0⟩
  have hf2 : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  by_cases hs3 : 3 < s
  · right
    have hno2 : padicValNat 2 n % 4 ≠ 2 := by
      intro ha4
      have hd2 : 5 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hf2]; exact five_dvd_one_add_two_pow.mpr ha4
      have heq := hunique 2 hm2 s hs hd2 hsd
      omega
    have hno3 : n.factorization 3 % 4 ≠ 2 := by
      intro he4
      by_cases hm3 : 3 ∈ n.primeFactors
      · have hd3 : 5 ∣ 1 + 3 ^ n.factorization 3 := five_dvd_one_add_three_pow.mpr he4
        have heq := hunique 3 hm3 s hs hd3 hsd
        omega
      · have hf30 : n.factorization 3 = 0 := by
          by_contra hnz
          exact hm3 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hnz)
        omega
    have hs1 := hsimple s hs hs3
    have h5s : 5 ∣ s + 1 := by rw [hs1, pow_one, add_comm] at hsd; exact hsd
    have hsp := Nat.prime_of_mem_primeFactors hs
    have h2s : 2 ∣ s + 1 := by
      obtain ⟨k, hk⟩ := hsp.odd_of_ne_two (by omega)
      exact ⟨k + 1, by omega⟩
    have h10s : 10 ∣ s + 1 :=
      ((Nat.coprime_primes Nat.prime_two (by decide)).mpr (by decide)).mul_dvd_of_dvd_of_dvd h2s h5s
    have hs19 : 19 ≤ s := by
      obtain ⟨k, hk⟩ := h10s
      have hkpos : 1 ≤ k := by
        by_contra h0
        have hk0 : k = 0 := by omega
        rw [hk0, mul_zero] at hk
        omega
      have hkne1 : k ≠ 1 := by
        rintro rfl
        have hs9 : s = 9 := by omega
        rw [hs9] at hsp
        exact absurd hsp (by decide)
      omega
    refine ⟨hno2, hno3, s, hs, hs19, h10s, fun p hp hp3 h5p => ?_⟩
    have hp1 := hsimple p hp hp3
    have h5pow : 5 ∣ 1 + p ^ n.factorization p := by rw [hp1, pow_one, add_comm]; exact h5p
    exact hunique p hp s hs h5pow hsd
  · left
    have hsp_le := (Nat.prime_of_mem_primeFactors hs).two_le
    have hscases : s = 2 ∨ s = 3 := by omega
    have hnop : ∀ p ∈ n.primeFactors, 3 < p → ¬ 5 ∣ p + 1 := by
      intro p hp hp3 h5p
      have hp1 := hsimple p hp hp3
      have h5pow : 5 ∣ 1 + p ^ n.factorization p := by rw [hp1, pow_one, add_comm]; exact h5p
      have heq := hunique p hp s hs h5pow hsd
      omega
    refine ⟨?_, hnop⟩
    rcases hscases with rfl | rfl
    · left
      have ha4 : padicValNat 2 n % 4 = 2 := by
        rw [← hf2]; exact five_dvd_one_add_two_pow.mp hsd
      refine ⟨ha4, fun he4 => ?_⟩
      by_cases hm3 : 3 ∈ n.primeFactors
      · have hd3 : 5 ∣ 1 + 3 ^ n.factorization 3 := five_dvd_one_add_three_pow.mpr he4
        have heq := hunique 2 hs 3 hm3 hsd hd3
        omega
      · have hf30 : n.factorization 3 = 0 := by
          by_contra hnz
          exact hm3 (by rw [← Nat.support_factorization, Finsupp.mem_support_iff]; exact hnz)
        omega
    · right
      have he4 : n.factorization 3 % 4 = 2 := five_dvd_one_add_three_pow.mp hsd
      refine ⟨he4, fun ha4 => ?_⟩
      have hd2 : 5 ∣ 1 + 2 ^ n.factorization 2 := by
        rw [hf2]; exact five_dvd_one_add_two_pow.mpr ha4
      have heq := hunique 2 hm2 3 hs hd2 hsd
      omega

lemma not_gt_of_le {a b C : ℕ} (h1 : a ≤ b + 3) (h2 : b ≤ C) (heq : a = (C + 3) + 1) :
    False := by omega

def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ∀ c : List ℕ, (∀ q ∈ c, q ∈ n.primeFactors ∧ q % 30 = 1 ∧ 1531 ≤ q) →
      c.IsChain (fun q p => p + 1 = 2 * q) → c.length ≤ C

def H2 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    ((padicValNat 2 n % 4 = 2 ∧ n.factorization 3 % 4 ≠ 2) ∨
     (n.factorization 3 % 4 = 2 ∧ padicValNat 2 n % 4 ≠ 2)) →
    (∀ p ∈ n.primeFactors, 3 < p → ¬ 5 ∣ p + 1) →
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ n.primeFactors ∧ 3 < q) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ W

def H3 : Prop :=
  ∃ W : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    5 ∣ n →
    800 < n.factorization 3 →
    (∀ d ∈ ({502, 503, 508, 509, 512, 514, 521, 523, 524, 526, 538, 541, 542, 547, 548, 554, 556, 557,
        562, 563, 566, 569, 571, 586, 587, 593, 596, 599, 601, 604, 607, 613, 614, 617, 619,
        622, 626, 628, 631, 634, 641, 643, 647, 652, 653, 659, 661, 662, 668, 673, 674, 677,
        683, 691, 692, 694, 698, 701, 706, 709, 716, 718, 719, 724, 727, 733, 734, 739, 743,
        746, 751, 757, 758, 761, 766, 769, 772, 773, 778, 787, 788, 794, 796, 797} : Finset ℕ),
      n.factorization 3 % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 4 ≠ 2 → n.factorization 3 % 4 ≠ 2 →
    (∃ q5 ∈ n.primeFactors, 19 ≤ q5 ∧ 10 ∣ q5 + 1 ∧
      ∀ p ∈ n.primeFactors, 3 < p → 5 ∣ p + 1 → p = q5) →
    ∀ l : List ℕ, (∀ q ∈ l, q ∈ n.primeFactors ∧ 3 < q) →
      l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) →
      (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ W

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3.H2 := by
  rintro ⟨C, hC⟩ ⟨W1, hW1⟩ ⟨W2, hW2⟩
  refine ⟨(max W1 W2 + 1) * (C + 3), ?_⟩
  intro n hn rep h5 he800 res3 res2 l hl hchain
  let S := n.primeFactors.filter (fun q => 3 < q)
  have hS : ∀ q ∈ S, q.Prime ∧ 3 < q := fun q hq =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1, (mem_filter.mp hq).2⟩
  have hlS : ∀ x ∈ l, x ∈ S := fun x hx => mem_filter.mpr (hl x hx)
  have hch_split : l.IsChain (fun q p => p + 1 = 2 * q ∨ (2 * q ∣ p + 1 ∧ 4 * q ≤ p + 1)) := by
    refine hchain.imp_of_mem_imp fun q p hq hp hedge => ?_
    obtain ⟨h2q, hcases⟩ := edge_dichotomy (hS q (hlS q hq)).1 (hS q (hlS q hq)).2
      (hS p (hlS p hp)).1 (hS p (hlS p hp)).2 hedge.1
    rcases hcases with heq | h4
    · exact Or.inl heq
    · exact Or.inr ⟨h2q, h4⟩
  have hnoK : ∀ c : List ℕ, c.length = (C + 3) + 1 → (∀ x ∈ c, x ∈ S) →
      ¬ c.IsChain (fun q p => p + 1 = 2 * q) := by
    intro c hclen hcS hcch
    obtain ⟨c0, htrim, _, hc0mem, hc0ch⟩ := cunningham_trim3 hS c hcS hcch
    have hc0bound := hC n hn rep h5 he800 res3 res2 c0
      (fun q hq => ⟨(mem_filter.mp (hc0mem q hq).1).1, (hc0mem q hq).2.1, (hc0mem q hq).2.2⟩) hc0ch
    exact not_gt_of_le htrim hc0bound hclen
  have hW : (l.zip l.tail).countP (fun qp => decide (4 * qp.1 ≤ qp.2 + 1)) ≤ max W1 W2 := by
    rcases five_source_classify hn rep h5 with ⟨hmod, hnop⟩ | ⟨ha4, he4, hex5⟩
    · exact (hW1 n hn rep h5 he800 res3 res2 hmod hnop l hl hch_split).trans (le_max_left _ _)
    · exact (hW2 n hn rep h5 he800 res3 res2 ha4 he4 hex5 l hl hch_split).trans (le_max_right _ _)
  exact wide_bound_chain (C + 3) hnoK (max W1 W2) l hlS hch_split hW

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R2_H1_R3_H2_R1
