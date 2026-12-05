import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3
-- Credit: @joshuadc11

/-!
Successor-forest + rational product-gap reduction for the `3^7` kernel with `2^20 ∣ padicValNat 2 n`.
Proves:
1. Every prime factor `q` of `2^a + 1` satisfies `2^21 ∣ q - 1` (hence `q ≥ 2097153`).
2. In the simple odd support `P`, every leaf `l` satisfies `3 ∣ l + 1` or `l + 1 = 2^e`, at most 7
   primes in `P` satisfy `3 ∣ p + 1`, and unique parentage (`facts.S3`) gives
   `P.card ≤ (7 + M) * (D + 1)` whenever Mersenne primes in `P` are bounded by `M` and successor
   chains in `P` have length at most `D`.
3. Rational product-gap theorem: any bounded-cardinality set `P` with `∏ p ∈ P, (1 + 1 / p) < 2187 / 1094`
   stays bounded away from `2187 / 1094`, uniformly bounding `a`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2

open scoped BigOperators

/-- Uniform bound on the number of Mersenne primes `p = 2^e - 1` in the simple odd support `P`
satisfying the `3^7` unitary perfect balance equation with `2^20 ∣ a`. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    0 < a → 1048576 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2097152 ∣ q - 1) →
    (P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card ≤ M

/-- Uniform bound on the length of successor chains `c 0, ..., c k` in the simple odd support `P`
(where `c (i + 1) ∣ c i + 1`) satisfying the `3^7` unitary perfect balance equation with `2^20 ∣ a`. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
    0 < a → 1048576 ∣ a →
    (∀ p ∈ P, p.Prime ∧ p ≠ 2) → 3 ∉ P →
    (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ a + 1 → 2097152 ∣ q - 1) →
    ∀ (k : ℕ) (c : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), c i ∈ P) →
      (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) →
      k ≤ D

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main

private lemma prime_pow_add_one_dvd_pow2 {a q : ℕ} (ha : 0 < a) (h20 : 1048576 ∣ a)
    (hq : q.Prime) (hdvd : q ∣ 2 ^ a + 1) : 2097152 ∣ q - 1 := by
  have hq2 : q ≠ 2 := by
    rintro rfl
    have hmod : (2 ^ a + 1) % 2 = 1 := by
      have : 2 ^ a % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp (dvd_pow_self 2 ha.ne')
      omega
    omega
  have ha0 : a ≠ 0 := ha.ne'
  let s : ℕ := padicValNat 2 a
  have hs20 : 20 ≤ s := by
    have h2 : 2 ^ 20 ∣ a := by simpa [show (2 : ℕ) ^ 20 = 1048576 by norm_num] using h20
    exact (padicValNat_dvd_iff_le ha0).mp h2
  have hs_dvd : 2 ^ s ∣ a := pow_padicValNat_dvd
  obtain ⟨u, hu⟩ := hs_dvd
  have hu_odd : Odd u := by
    rw [Nat.odd_iff]
    by_contra h
    have h2u : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨v, rfl⟩ := h2u
    have hpow : 2 ^ (s + 1) ∣ a := ⟨v, by rw [hu, pow_succ]; ring⟩
    have := (padicValNat_dvd_iff_le ha0).mp hpow
    omega
  have : Fact q.Prime := ⟨hq⟩
  have h2q : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hd : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp h0
    have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd
    exact hq2 this
  let x : (ZMod q)ˣ := Units.mk0 ((2 : ZMod q) ^ u) (pow_ne_zero u h2q)
  have hpow_neg1 : x ^ (2 ^ s) = -1 := by
    ext
    simp only [x, Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_neg, Units.val_one]
    rw [← pow_mul, mul_comm u (2 ^ s), ← hu]
    have hcast : ((2 ^ a + 1 : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hcast
    exact eq_neg_of_add_eq_zero_left hcast
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hneg1 : (-1 : (ZMod q)ˣ) ≠ 1 := by
    intro h
    have hval : (-1 : ZMod q) = 1 := congrArg Units.val h
    have h2z : ((2 : ℕ) : ZMod q) = 0 := by
      have : (1 : ZMod q) + 1 = 0 := by linear_combination -hval
      simpa [one_add_one_eq_two] using this
    exact h2q h2z
  have hpow_ne1 : x ^ (2 ^ s) ≠ 1 := by rw [hpow_neg1]; exact hneg1
  have hpow_eq1 : x ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ, pow_mul, hpow_neg1]
    norm_num
  have hord : orderOf x = 2 ^ (s + 1) := orderOf_eq_prime_pow hpow_ne1 hpow_eq1
  have hdvd_card : orderOf x ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
  rw [hord, ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
  exact (pow_dvd_pow 2 (by omega : 21 ≤ s + 1)).trans hdvd_card

private lemma leaf_three_or_mersenne {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    {l : ℕ} (hlP : l ∈ P) (hleaf : ∀ q ∈ P, ¬ q ∣ l + 1) :
    3 ∣ l + 1 ∨ ∃ e ≤ l + 1, l + 1 = 2 ^ e := by
  by_cases h3 : 3 ∣ l + 1
  · exact Or.inl h3
  · right
    have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
      prime_dvd_prime_pow Nat.prime_three
    obtain ⟨S1, _⟩ := facts hP hK E
    have hpf : ∀ q ∈ (l + 1).primeFactors, q = 2 := by
      intro q hq
      have hqp := Nat.prime_of_mem_primeFactors hq
      have hqd := Nat.dvd_of_mem_primeFactors hq
      by_contra hq2
      have hq3 : q ≠ 3 := by
        rintro rfl
        exact h3 hqd
      have hqP : q ∈ P := S1 q hqp hq2 (fun hm => hq3 (Finset.mem_singleton.mp hm)) l hlP hqd
      exact hleaf q hqP hqd
    have hl0 : l + 1 ≠ 0 := Nat.succ_ne_zero l
    have hprod : ∏ q ∈ (l + 1).primeFactors, q ^ (l + 1).factorization q = l + 1 :=
      Nat.prod_factorization_pow_eq_self hl0
    have heq : l + 1 = 2 ^ (l + 1).factorization 2 := by
      conv_lhs => rw [← hprod]
      by_cases h2 : 2 ∈ (l + 1).primeFactors
      · have hsub : (l + 1).primeFactors = {2} := by
          ext q
          simp only [Finset.mem_singleton]
          exact ⟨hpf q, fun e => e ▸ h2⟩
        rw [hsub, Finset.prod_singleton]
      · have hsub : (l + 1).primeFactors = ∅ := by
          ext q
          simp only [Finset.notMem_empty, iff_false]
          intro hq
          exact h2 (hpf q hq ▸ hq)
        rw [hsub, Finset.prod_empty]
        have hf0 : (l + 1).factorization 2 = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using h2)
        rw [hf0, pow_zero]
    refine ⟨(l + 1).factorization 2, ?_, heq⟩
    calc (l + 1).factorization 2 ≤ 2 ^ (l + 1).factorization 2 :=
          (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      _ = l + 1 := heq.symm

private lemma three_dvd_card_le {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    (P.filter (fun p => 3 ∣ p + 1)).card ≤ 7 := by
  by_contra hgt
  have h8 : 8 ≤ (P.filter (fun p => 3 ∣ p + 1)).card := by omega
  let T := P.filter (fun p => 3 ∣ p + 1)
  have hTsub : T ⊆ P := Finset.filter_subset _ _
  have hdvdT : 3 ^ T.card ∣ ∏ p ∈ T, (p + 1) := by
    calc 3 ^ T.card = ∏ _p ∈ T, 3 := by rw [Finset.prod_const]
      _ ∣ ∏ p ∈ T, (p + 1) := Finset.prod_dvd_prod_of_dvd _ _ fun p hp =>
        (Finset.mem_filter.mp hp).2
  have hdvd8 : 3 ^ (7 + 1) ∣ (2 ^ a + 1) * ∏ p ∈ T, (p + 1) :=
    ((pow_dvd_pow 3 h8).trans hdvdT).mul_left _
  exact budget_kernel3 hP h3P E hTsub hdvd8

private lemma exists_chain_to_leaf {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) :
    ∀ x ∈ P, ∃ (k : ℕ) (l : ℕ) (c : Fin (k + 1) → ℕ),
      l ∈ P ∧ (∀ q ∈ P, ¬ q ∣ l + 1) ∧
      c 0 = x ∧ c (Fin.last k) = l ∧
      (∀ i : Fin (k + 1), c i ∈ P) ∧ (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) := by
  intro x
  induction x using Nat.strong_induction_on with
  | h x ih =>
    intro hxP
    classical
    by_cases hleaf : ∀ q ∈ P, ¬ q ∣ x + 1
    · exact ⟨0, x, fun _ => x, hxP, hleaf, rfl, rfl, fun _ => hxP, fun i => Fin.elim0 i⟩
    · push Not at hleaf
      obtain ⟨y, hyP, hydvd⟩ := hleaf
      obtain ⟨hyp, hy2⟩ := hP y hyP
      obtain ⟨hxp, hx2⟩ := hP x hxP
      have hyodd : y % 2 = 1 := by
        rcases hyp.eq_two_or_odd with h | h
        · exact absurd h hy2
        · exact h
      have hxodd : x % 2 = 1 := by
        rcases hxp.eq_two_or_odd with h | h
        · exact absurd h hx2
        · exact h
      have h2x : 2 ∣ x + 1 := by omega
      have hcop : Nat.Coprime 2 y := by
        rw [Nat.coprime_two_left]
        exact Nat.odd_iff.mpr hyodd
      have h2y : 2 * y ∣ x + 1 := hcop.mul_dvd_of_dvd_of_dvd h2x hydvd
      have hle : 2 * y ≤ x + 1 := Nat.le_of_dvd (Nat.succ_pos x) h2y
      have hy3 : 3 ≤ y := by have := hyp.two_le; omega
      have hyx : y < x := by omega
      obtain ⟨k, l, c, hlP, hl, hc0, hcl, hcP, hcc⟩ := ih y hyx hyP
      refine ⟨k + 1, l, Fin.cons x c, hlP, hl, rfl, ?_, ?_, ?_⟩
      · rw [← Fin.succ_last k, Fin.cons_succ, hcl]
      · intro i
        refine Fin.cases hxP (fun j => hcP j) i
      · intro i
        refine Fin.cases ?_ (fun j => hcc j) i
        simp [hc0, hydvd]

private lemma chain_head_unique {a : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ (k : ℕ) (c₁ c₂ : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), c₁ i ∈ P) → (∀ i : Fin (k + 1), c₂ i ∈ P) →
      (∀ i : Fin k, c₁ i.succ ∣ c₁ i.castSucc + 1) →
      (∀ i : Fin k, c₂ i.succ ∣ c₂ i.castSucc + 1) →
      c₁ (Fin.last k) = c₂ (Fin.last k) → c₁ 0 = c₂ 0 := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨_, _, S3, _⟩ := facts hP hK E
  intro k
  induction k with
  | zero =>
    intro c₁ c₂ _ _ _ _ hlast
    simpa using hlast
  | succ k ih =>
    intro c₁ c₂ hc₁P hc₂P hc₁d hc₂d hlast
    have hchild : c₁ (Fin.last k).succ = c₂ (Fin.last k).succ := by
      simpa [Fin.succ_last] using hlast
    have hd₁ : c₁ (Fin.last k).succ ∣ c₁ (Fin.last k).castSucc + 1 := hc₁d (Fin.last k)
    have hd₂ : c₁ (Fin.last k).succ ∣ c₂ (Fin.last k).castSucc + 1 := hchild ▸ hc₂d (Fin.last k)
    have hcp := hP _ (hc₁P (Fin.last k).succ)
    have hc3 : c₁ (Fin.last k).succ ∉ ({3} : Finset ℕ) := by
      intro hm
      exact h3P ((Finset.mem_singleton.mp hm) ▸ hc₁P (Fin.last k).succ)
    have hprev : c₁ (Fin.last k).castSucc = c₂ (Fin.last k).castSucc :=
      S3 _ hcp.1 hcp.2 hc3 _ (hc₁P (Fin.last k).castSucc) _ (hc₂P (Fin.last k).castSucc) hd₁ hd₂
    have h0 := ih (fun i => c₁ i.castSucc) (fun i => c₂ i.castSucc)
      (fun i => hc₁P i.castSucc) (fun i => hc₂P i.castSucc)
      (fun i => hc₁d i.castSucc) (fun i => hc₂d i.castSucc) hprev
    simpa using h0

private lemma card_le_of_forest {a M D : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p)
    (hM : (P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card ≤ M)
    (hD : ∀ (k : ℕ) (c : Fin (k + 1) → ℕ),
      (∀ i : Fin (k + 1), c i ∈ P) → (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) → k ≤ D) :
    P.card ≤ (7 + M) * (D + 1) := by
  classical
  let L := P.filter (fun l => ∀ q ∈ P, ¬ q ∣ l + 1)
  have hLsub : L ⊆ P.filter (fun p => 3 ∣ p + 1) ∪
      P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e) := by
    intro l hl
    obtain ⟨hlP, hlleaf⟩ := Finset.mem_filter.mp hl
    rcases leaf_three_or_mersenne hP h3P E hlP hlleaf with h3 | hm
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hlP, h3⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hlP, hm⟩)
  have hLcard : L.card ≤ 7 + M := by
    calc L.card ≤ (P.filter (fun p => 3 ∣ p + 1) ∪
          P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card := Finset.card_le_card hLsub
      _ ≤ (P.filter (fun p => 3 ∣ p + 1)).card +
          (P.filter (fun p => ∃ e ≤ p + 1, p + 1 = 2 ^ e)).card := Finset.card_union_le _ _
      _ ≤ 7 + M := Nat.add_le_add (three_dvd_card_le hP h3P E) hM
  have hex : ∀ x ∈ P, ∃ (k : ℕ) (l : ℕ) (c : Fin (k + 1) → ℕ),
      l ∈ L ∧ c 0 = x ∧ c (Fin.last k) = l ∧
      (∀ i : Fin (k + 1), c i ∈ P) ∧ (∀ i : Fin k, c i.succ ∣ c i.castSucc + 1) := by
    intro x hxP
    obtain ⟨k, l, c, hlP, hlleaf, hc0, hcl, hcP, hcc⟩ := exists_chain_to_leaf hP x hxP
    exact ⟨k, l, c, Finset.mem_filter.mpr ⟨hlP, hlleaf⟩, hc0, hcl, hcP, hcc⟩
  choose! K Lf C hLmem hC0 hCl hCP hCc using hex
  have hcard : P.card ≤ (L ×ˢ Finset.range (D + 1)).card := by
    refine Finset.card_le_card_of_injOn (fun x => (Lf x, K x)) ?_ ?_
    · intro x hx
      rw [Finset.mem_coe] at hx ⊢
      refine Finset.mem_product.mpr ⟨hLmem x hx, Finset.mem_range.mpr ?_⟩
      exact Nat.lt_succ_of_le (hD (K x) (C x) (hCP x hx) (hCc x hx))
    · intro x hx y hy heq
      rw [Finset.mem_coe] at hx hy
      have hKeq : K x = K y := congrArg Prod.snd heq
      have hLeq : Lf x = Lf y := congrArg Prod.fst heq
      let c₁ : Fin (K x + 1) → ℕ := C x
      let c₂ : Fin (K x + 1) → ℕ := fun i => C y (Fin.cast (by rw [hKeq]) i)
      have huniq := chain_head_unique hP h3P E (K x) c₁ c₂ (hCP x hx)
        (fun i => hCP y hy _) (hCc x hx) (fun i => by simpa [c₂] using hCc y hy _)
        (by
          have h1 : c₁ (Fin.last (K x)) = Lf x := hCl x hx
          have h2 : c₂ (Fin.last (K x)) = Lf y := by
            dsimp [c₂]
            rw [show Fin.cast (by rw [hKeq]) (Fin.last (K x)) = Fin.last (K y) from by
              ext; exact hKeq]
            exact hCl y hy
          rw [h1, h2, hLeq])
      rw [← hC0 x hx, ← hC0 y hy]
      simpa [c₁, c₂] using huniq
  rw [Finset.card_product, Finset.card_range] at hcard
  exact hcard.trans (Nat.mul_le_mul_right (D + 1) hLcard)

private lemma one_add_pow_upper_q {x : ℚ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (k : ℕ) :
    (1 + x) ^ k ≤ 1 + ((2 : ℚ) ^ k - 1) * x := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hC : 0 ≤ (2 : ℚ) ^ k - 1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num) (n := k))
    rw [pow_succ, pow_succ (2 : ℚ)]
    refine (mul_le_mul_of_nonneg_right ih (by positivity)).trans ?_
    nlinarith [mul_nonneg hC (mul_nonneg hx0 (sub_nonneg.mpr hx1))]

private lemma rational_gap_bound : ∀ (K : ℕ) (X : ℚ), 1 < X →
    ∃ δ : ℚ, 0 < δ ∧ ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K →
      (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X → (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
  intro K
  induction K with
  | zero =>
    intro X hX
    refine ⟨X - 1, sub_pos.mpr hX, fun P _ hcard _ => ?_⟩
    rw [Finset.card_eq_zero.mp (Nat.le_zero.mp hcard), Finset.prod_empty]
    linarith
  | succ K ih =>
    intro X hX
    have hboundM : ∀ M : ℕ, ∃ δ > 0, ∀ P : Finset ℕ, (∀ p ∈ P, 1 ≤ p) → P.card ≤ K + 1 →
        (∃ p ∈ P, p ≤ M) → (∏ p ∈ P, (1 + (1 : ℚ) / p)) < X →
        (∏ p ∈ P, (1 + (1 : ℚ) / p)) ≤ X - δ := by
      intro M
      induction M with
      | zero =>
        refine ⟨1, one_pos, fun P h1 _ ⟨p, hp, hp0⟩ _ => ?_⟩
        have := h1 p hp
        omega
      | succ M ihM =>
        obtain ⟨δ₁, hδ₁, hM1⟩ := ihM
        by_cases hXm : 1 < X / (1 + (1 : ℚ) / ((M : ℚ) + 1))
        · obtain ⟨δ₂, hδ₂, hK⟩ := ih (X / (1 + (1 : ℚ) / ((M : ℚ) + 1))) hXm
          refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact (hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt).trans (sub_le_sub_left (min_le_left _ _) X)
          · have hpeq : p = M + 1 := by omega
            subst hpeq
            have hcard' : (P.erase (M + 1)).card ≤ K := by
              have := Finset.card_erase_add_one hp
              omega
            have h1' : ∀ q ∈ P.erase (M + 1), 1 ≤ q := fun q hq => h1 q (Finset.mem_of_mem_erase hq)
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hfac_ge1 : (1 : ℚ) ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
              linarith
            have hprod_eq : ∏ q ∈ P, (1 + (1 : ℚ) / q) =
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) * ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              rfl
            have hlt' : ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) <
                X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) := by
              rw [lt_div_iff₀ hfac_pos, mul_comm, ← hprod_eq]
              exact hlt
            have hle' := hK (P.erase (M + 1)) h1' hcard' hlt'
            have hmul : ∏ q ∈ P, (1 + (1 : ℚ) / q) ≤
                (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                  (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) := by
              rw [hprod_eq]
              exact mul_le_mul_of_nonneg_left hle' hfac_pos.le
            have hsim : (1 + (1 : ℚ) / ((M : ℚ) + 1)) *
                (X / (1 + (1 : ℚ) / ((M : ℚ) + 1)) - δ₂) =
                X - (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ := by
              have hne : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ≠ 0 := by positivity
              field_simp [hne]
            rw [hsim] at hmul
            have hδ2' : min δ₁ δ₂ ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) * δ₂ :=
              (min_le_right δ₁ δ₂).trans (le_mul_of_one_le_left hδ₂.le hfac_ge1)
            linarith
        · refine ⟨δ₁, hδ₁, fun P h1 hcard ⟨p, hp, hple⟩ hlt => ?_⟩
          by_cases hleM : p ≤ M
          · exact hM1 P h1 hcard ⟨p, hp, hleM⟩ hlt
          · exfalso
            have hpeq : p = M + 1 := by omega
            subst hpeq
            have hfac_pos : (0 : ℚ) < 1 + (1 : ℚ) / ((M : ℚ) + 1) := by positivity
            have hrest : (1 : ℚ) ≤ ∏ q ∈ P.erase (M + 1), (1 + (1 : ℚ) / q) :=
              Finset.one_le_prod fun q _ => by
                have : (0 : ℚ) ≤ 1 / q := by positivity
                linarith
            have hprod_ge : 1 + (1 : ℚ) / ((M : ℚ) + 1) ≤ ∏ q ∈ P, (1 + (1 : ℚ) / q) := by
              rw [← Finset.mul_prod_erase P (fun q => 1 + (1 : ℚ) / q) hp]
              push_cast
              exact le_mul_of_one_le_right hfac_pos.le hrest
            have hXle : X ≤ 1 + (1 : ℚ) / ((M : ℚ) + 1) := by
              rw [not_lt, div_le_one hfac_pos] at hXm
              exact hXm
            linarith
    let C : ℚ := (2 : ℚ) ^ (K + 1) - 1
    have hCpos : 0 < C := by
      have : (2 : ℚ) ≤ (2 : ℚ) ^ (K + 1) := by
        calc (2 : ℚ) = (2 : ℚ) ^ 1 := by ring
          _ ≤ (2 : ℚ) ^ (K + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      dsimp [C]; linarith
    obtain ⟨M, hM⟩ := exists_nat_gt (2 * C / (X - 1))
    have hMpos : (0 : ℚ) < (M : ℚ) + 1 := by positivity
    have hx_le : (1 : ℚ) / ((M : ℚ) + 1) ≤ (X - 1) / (2 * C) := by
      have hX1 : 0 < X - 1 := sub_pos.mpr hX
      rw [div_le_div_iff₀ hMpos (by positivity)]
      have h1 : 2 * C / (X - 1) < (M : ℚ) + 1 := hM.trans (by linarith)
      rw [div_lt_iff₀ hX1] at h1
      linarith
    have hx1 : (1 : ℚ) / ((M : ℚ) + 1) ≤ 1 := by
      rw [div_le_one hMpos]
      linarith [show (0 : ℚ) ≤ M from by positivity]
    have htail : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) ≤ (1 + X) / 2 := by
      calc (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1)
          ≤ 1 + C * ((1 : ℚ) / ((M : ℚ) + 1)) :=
            one_add_pow_upper_q (by positivity) hx1 (K + 1)
        _ ≤ 1 + C * ((X - 1) / (2 * C)) :=
            add_le_add_right (mul_le_mul_of_nonneg_left hx_le hCpos.le) 1
        _ = (1 + X) / 2 := by field_simp [hCpos.ne']; ring
    obtain ⟨δ₁, hδ₁, hMbound⟩ := hboundM M
    refine ⟨min δ₁ ((X - 1) / 2), lt_min hδ₁ (by linarith), fun P h1 hcard hlt => ?_⟩
    by_cases hsmall : ∃ p ∈ P, p ≤ M
    · exact (hMbound P h1 hcard hsmall hlt).trans (sub_le_sub_left (min_le_left _ _) X)
    · push Not at hsmall
      have hprod_le : ∏ p ∈ P, (1 + (1 : ℚ) / p) ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card := by
        rw [← Finset.prod_const]
        refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
        have hpM : (M : ℚ) + 1 ≤ p := by exact_mod_cast hsmall p hp
        exact add_le_add_right (one_div_le_one_div_of_le hMpos hpM) 1
      have hcard_le : (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ P.card ≤
          (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) :=
        pow_le_pow_right₀ (by
          have : (0 : ℚ) ≤ 1 / ((M : ℚ) + 1) := by positivity
          linarith) hcard
      have h1X : (1 + X) / 2 = X - (X - 1) / 2 := by ring
      calc ∏ p ∈ P, (1 + (1 : ℚ) / p)
          ≤ (1 + (1 : ℚ) / ((M : ℚ) + 1)) ^ (K + 1) := hprod_le.trans hcard_le
        _ ≤ X - (X - 1) / 2 := htail.trans_eq h1X
        _ ≤ X - min δ₁ ((X - 1) / 2) := sub_le_sub_left (min_le_right _ _) X

private lemma bound_a_of_card {K : ℕ} :
    ∃ A : ℕ, ∀ (a : ℕ) (P : Finset ℕ),
      (∀ p ∈ P, p.Prime ∧ p ≠ 2) → P.card ≤ K →
      (2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p →
      a ≤ A := by
  obtain ⟨δ, hδ, hgap⟩ := rational_gap_bound K ((2187 : ℚ) / 1094) (by norm_num)
  refine ⟨Nat.ceil (((2187 : ℚ) / 1094) / δ), fun a P hP hcard E => ?_⟩
  have h1 : ∀ p ∈ P, 1 ≤ p := fun p hp => (hP p hp).1.one_lt.le
  have hP0 : (∏ p ∈ P, (p : ℚ)) ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    exact_mod_cast (hP p hp).1.pos.ne'
  have hprod_q : ∏ p ∈ P, (1 + (1 : ℚ) / p) =
      (∏ p ∈ P, ((p : ℚ) + 1)) / (∏ p ∈ P, (p : ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (hP p hp).1.pos.ne'
    field_simp
  have hEq : (((2 ^ a + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) : ℕ) : ℚ) =
      ((2 ^ (a + 1) * 3 ^ 7 * ∏ p ∈ P, p : ℕ) : ℚ) := by exact_mod_cast E
  push_cast at hEq
  have h2a0 : ((2 : ℚ) ^ a + 1) ≠ 0 := by positivity
  have hprod_val : ∏ p ∈ P, (1 + (1 : ℚ) / p) =
      ((2187 : ℚ) / 1094) * ((2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1)) := by
    rw [hprod_q, div_eq_iff hP0]
    field_simp [h2a0]
    rw [pow_succ] at hEq
    linarith
  have hlt : ∏ p ∈ P, (1 + (1 : ℚ) / p) < (2187 : ℚ) / 1094 := by
    rw [hprod_val]
    have hfrac : (2 : ℚ) ^ a / ((2 : ℚ) ^ a + 1) < 1 := by
      rw [div_lt_one (by positivity)]
      linarith
    nlinarith [show (0 : ℚ) < 2187 / 1094 by norm_num]
  have hle := hgap P h1 hcard hlt
  have hdiff : (2187 : ℚ) / 1094 - ∏ p ∈ P, (1 + (1 : ℚ) / p) =
      ((2187 : ℚ) / 1094) / ((2 : ℚ) ^ a + 1) := by
    rw [hprod_val]
    field_simp [h2a0]
    ring
  have hδle : δ ≤ ((2187 : ℚ) / 1094) / ((2 : ℚ) ^ a + 1) := by linarith
  have h2ale : (2 : ℚ) ^ a + 1 ≤ ((2187 : ℚ) / 1094) / δ := by
    rw [le_div_iff₀ hδ]
    rw [le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ a + 1)] at hδle
    linarith
  have ha_lt : (a : ℚ) ≤ (2 : ℚ) ^ a + 1 := by
    have : a ≤ 2 ^ a + 1 := (Nat.lt_pow_self (by norm_num : 1 < 2)).le.trans (Nat.le_succ _)
    exact_mod_cast this
  exact Nat.cast_le.mp (ha_lt.trans (h2ale.trans (Nat.le_ceil _)))

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  rintro ⟨M, hM⟩ ⟨D, hD⟩
  obtain ⟨A, hA⟩ := bound_a_of_card (K := (7 + M) * (D + 1))
  refine ⟨A, fun n hn hiff he h20 => ?_⟩
  have hn0 : n ≠ 0 := hn.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha_eq : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2n : 2 ∣ n := two_dvd_of_isUnitaryPerfect hn
  have ha_pos : 0 < padicValNat 2 n := by
    rw [← ha_eq]
    exact Nat.Prime.factorization_pos_of_dvd Nat.prime_two hn0 h2n
  obtain ⟨hP, E⟩ := kernel_balance_one hn h3pf (by norm_num) hsimple
  set P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ))
  have h3P : 3 ∉ P := by simp [P]
  rw [he, ha_eq] at E
  have h20' : 1048576 ∣ padicValNat 2 n := h20
  have hseed : ∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → 2097152 ∣ q - 1 :=
    fun q hq hd => prime_pow_add_one_dvd_pow2 ha_pos h20' hq hd
  have hM' := hM (padicValNat 2 n) P ha_pos h20' hP h3P E hseed
  have hD' := hD (padicValNat 2 n) P ha_pos h20' hP h3P E hseed
  have hcard : P.card ≤ (7 + M) * (D + 1) := card_le_of_forest hP h3P E hM' hD'
  exact hA (padicValNat 2 n) P hP hcard E

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R2
