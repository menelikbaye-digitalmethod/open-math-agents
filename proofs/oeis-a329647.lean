import OMAStatements.S_oeis_a329647

open scoped BigOperators

namespace OMA.A329647Proof

open OMA.S_oeis_a329647

/-- Bitwise OR of the prime-factor exponents of `m` (OEIS A267116). -/
private def a267116 (m : ℕ) : ℕ :=
  (m.primeFactors.sort (· ≤ ·)).foldl (fun acc p => acc ||| m.factorization p) 0

/-- The bitwise-OR analogue `A329616(n) = A267116(A108951(n))`. -/
private def orv (n : ℕ) : ℕ :=
  a267116 (a108951 n)

/-! ### Bitwise OR helpers -/

private lemma foldl_or_testBit (l : List ℕ) (f : ℕ → ℕ) (init b : ℕ) :
    (l.foldl (fun acc x => acc ||| f x) init).testBit b =
      (init.testBit b || l.any (fun x => (f x).testBit b)) := by
  induction l generalizing init with
  | nil => simp
  | cons a t ih =>
    simp only [List.foldl_cons, List.any_cons]
    rw [ih, Nat.testBit_or, Bool.or_assoc]

private lemma a267116_testBit (m b : ℕ) :
    (a267116 m).testBit b = true ↔ ∃ p ∈ m.primeFactors, (m.factorization p).testBit b = true := by
  unfold a267116
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Finset.mem_sort]

private lemma le_of_testBit_true {x b : ℕ} (h : x.testBit b = true) : 2 ^ b ≤ x := by
  rw [Nat.testBit_eq_decide_div_mod_eq] at h
  have h1 : x / 2 ^ b % 2 = 1 := by simpa using h
  have hpos : 0 < x / 2 ^ b := Nat.pos_of_ne_zero (fun h0 => by simp [h0] at h1)
  have hle : 1 ≤ x / 2 ^ b := hpos
  calc 2 ^ b = 1 * 2 ^ b := (one_mul _).symm
    _ ≤ (x / 2 ^ b) * 2 ^ b := Nat.mul_le_mul_right _ hle
    _ ≤ x := Nat.div_mul_le_self x (2 ^ b)

private lemma lt_two_pow_of_testBit_false {x t : ℕ} (h : ∀ b, t ≤ b → x.testBit b = false) :
    x < 2 ^ t := by
  by_contra hge
  push_neg at hge
  have hx0 : x ≠ 0 := by
    have : 0 < 2 ^ t := by positivity
    omega
  have hlog : t ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by omega) hge
  have hbit : x.testBit (Nat.log 2 x) = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have hlo : 2 ^ Nat.log 2 x ≤ x := Nat.pow_log_le_self 2 hx0
    have hhi : x < 2 ^ (Nat.log 2 x + 1) := Nat.lt_pow_succ_log_self (by omega) x
    have hq : x / 2 ^ Nat.log 2 x = 1 := by
      have h1 : 1 ≤ x / 2 ^ Nat.log 2 x := Nat.div_pos hlo (by positivity)
      have h2 : x / 2 ^ Nat.log 2 x < 2 := by
        rw [Nat.div_lt_iff_lt_mul (by positivity)]
        simpa [pow_succ, mul_comm] using hhi
      omega
    simp [hq]
  have hf := h (Nat.log 2 x) hlog
  rw [hbit] at hf
  exact Bool.noConfusion hf

private lemma le_two_mul_of_testBit_bound {x M : ℕ}
    (h : ∀ b, x.testBit b = true → 2 ^ b ≤ M) : x ≤ 2 * M := by
  by_cases hM : M = 0
  · subst hM
    have hx0 : x = 0 := by
      apply Nat.eq_of_testBit_eq
      intro b
      simp only [Nat.zero_testBit]
      cases hxb : x.testBit b with
      | false => rfl
      | true =>
        have hle := h b hxb
        have : 0 < 2 ^ b := by positivity
        omega
    omega
  · have hlt : x < 2 ^ (Nat.log 2 M + 1) := by
      apply lt_two_pow_of_testBit_false
      intro b hb
      cases hxb : x.testBit b with
      | false => rfl
      | true =>
        have h1 : 2 ^ b ≤ M := h b hxb
        have h2 : M < 2 ^ (Nat.log 2 M + 1) := Nat.lt_pow_succ_log_self (by omega) M
        have h3 : 2 ^ (Nat.log 2 M + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hb
        omega
    have hlog : 2 ^ Nat.log 2 M ≤ M := Nat.pow_log_le_self 2 hM
    have : 2 ^ (Nat.log 2 M + 1) = 2 * 2 ^ Nat.log 2 M := by ring
    omega

private lemma mod_two_eq_ite_testBit (x : ℕ) : x % 2 = if x.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero]
  have : x % 2 < 2 := Nat.mod_lt x (by omega)
  interval_cases (x % 2) <;> rfl

private lemma or_add_and (a b : ℕ) : (a ||| b) + (a &&& b) = a + b := by
  induction hn : a + b using Nat.strong_induction_on generalizing a b with
  | h s ih =>
    by_cases h0 : a = 0 ∧ b = 0
    · rcases h0 with ⟨rfl, rfl⟩; subst hn; rfl
    · have hdiv_lt : a / 2 + b / 2 < s := by omega
      have hih := ih (a / 2 + b / 2) hdiv_lt (a / 2) (b / 2) rfl
      have hor_div : (a ||| b) / 2 = a / 2 ||| b / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [Nat.testBit_div_two, Nat.testBit_or]
      have hand_div : (a &&& b) / 2 = a / 2 &&& b / 2 := by
        apply Nat.eq_of_testBit_eq; intro k
        simp [Nat.testBit_div_two, Nat.testBit_and]
      have hor_mod : (a ||| b) % 2 = if (a.testBit 0 || b.testBit 0) then 1 else 0 := by
        rw [mod_two_eq_ite_testBit, Nat.testBit_or]
      have hand_mod : (a &&& b) % 2 = if (a.testBit 0 && b.testBit 0) then 1 else 0 := by
        rw [mod_two_eq_ite_testBit, Nat.testBit_and]
      have ha_mod := mod_two_eq_ite_testBit a
      have hb_mod := mod_two_eq_ite_testBit b
      have hmod : (a ||| b) % 2 + (a &&& b) % 2 = a % 2 + b % 2 := by
        rw [hor_mod, hand_mod, ha_mod, hb_mod]
        cases a.testBit 0 <;> cases b.testBit 0 <;> rfl
      omega

private lemma or_le_add (a b : ℕ) : a ||| b ≤ a + b := by
  have h := or_add_and a b
  omega

private lemma pow_two_or_of_lt {r b : ℕ} (hb : b < 2 ^ r) : 2 ^ r ||| b = 2 ^ r + b := by
  have hand : 2 ^ r &&& b = 0 := by
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
    by_cases hkr : r = k
    · subst hkr
      have hbf : b.testBit r = false := Nat.testBit_lt_two_pow hb
      simp [hbf]
    · simp [hkr]
  have h := or_add_and (2 ^ r) b
  omega

/-! ### Factorization of `S_oeis_a329647.primorial` and `a108951` -/

private lemma primorial_pos (n : ℕ) : 0 < S_oeis_a329647.primorial n := by
  unfold S_oeis_a329647.primorial
  apply Finset.prod_pos
  intro p hp
  exact (Finset.mem_filter.mp hp).2.pos

private lemma primorial_factorization (n q : ℕ) :
    (S_oeis_a329647.primorial n).factorization q = if q.Prime ∧ q ≤ n then 1 else 0 := by
  unfold S_oeis_a329647.primorial
  rw [Nat.factorization_prod (fun p hp => (Finset.mem_filter.mp hp).2.ne_zero)]
  simp only [Finsupp.finset_sum_apply]
  have hterm : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime,
      p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    have hpp : p.Prime := (Finset.mem_filter.mp hp).2
    rw [hpp.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hq : q.Prime ∧ q ≤ n
  · have hmem : q ∈ (Finset.Icc 1 n).filter Nat.Prime :=
      Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hq.1.one_le, hq.2⟩, hq.1⟩
    simp [hq, hmem]
  · have hnot : q ∉ (Finset.Icc 1 n).filter Nat.Prime := by
      intro hm
      have hf := Finset.mem_filter.mp hm
      exact hq ⟨hf.2, (Finset.mem_Icc.mp hf.1).2⟩
    simp [hq, hnot]

private lemma a108951_pos (n : ℕ) : 0 < a108951 n := by
  unfold a108951
  apply Finset.prod_pos
  intro p _
  exact pow_pos (primorial_pos p) _

/-- Suffix sum of prime exponents of `n` starting from threshold `q`. -/
private def S (n q : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors.filter (q ≤ ·), n.factorization p

private lemma a108951_factorization (n q : ℕ) :
    (a108951 n).factorization q = if q.Prime then S n q else 0 := by
  unfold a108951
  rw [Nat.factorization_prod (fun p _ => pow_ne_zero _ (primorial_pos p).ne')]
  simp only [Finsupp.finset_sum_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    primorial_factorization]
  by_cases hq : q.Prime
  · simp only [hq, true_and, ↓reduceIte, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    rfl
  · simp [hq]

private lemma S_anti {n q1 q2 : ℕ} (h : q1 ≤ q2) : S n q2 ≤ S n q1 := by
  unfold S
  apply Finset.sum_le_sum_of_subset
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, le_trans h hp.2⟩

private lemma orv_testBit (n b : ℕ) :
    (orv n).testBit b = true ↔ ∃ q : ℕ, q.Prime ∧ (S n q).testBit b = true := by
  unfold orv
  rw [a267116_testBit]
  constructor
  · rintro ⟨q, hqm, hbit⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hqm
    rw [a108951_factorization, if_pos hqp] at hbit
    exact ⟨q, hqp, hbit⟩
  · rintro ⟨q, hqp, hbit⟩
    have hpos : 0 < S n q := by
      have := le_of_testBit_true hbit
      have : 0 < 2 ^ b := by positivity
      omega
    have hfac : (a108951 n).factorization q ≠ 0 := by
      rw [a108951_factorization, if_pos hqp]
      omega
    refine ⟨q, Nat.mem_primeFactors.mpr ⟨hqp, ?_, (a108951_pos n).ne'⟩, ?_⟩
    · exact Nat.dvd_of_factorization_pos hfac
    · rw [a108951_factorization, if_pos hqp]
      exact hbit

/-! ### Explicit decomposition at primes `2, 3, 5, 7, 11, 13` -/

private lemma S_split {n q1 q2 : ℕ} (hq1 : q1.Prime) (h12 : q1 < q2)
    (hno : ∀ p : ℕ, p.Prime → q1 < p → p < q2 → False) :
    S n q1 = n.factorization q1 + S n q2 := by
  unfold S
  have hpart : n.primeFactors.filter (q1 ≤ ·) =
      (n.primeFactors.filter (· = q1)) ∪ (n.primeFactors.filter (q2 ≤ ·)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hp, hge⟩
      by_cases heq : p = q1
      · left; exact ⟨hp, heq⟩
      · right
        refine ⟨hp, ?_⟩
        by_contra hlt
        push_neg at hlt
        exact hno p (Nat.prime_of_mem_primeFactors hp) (by omega) hlt
    · rintro (⟨hp, rfl⟩ | ⟨hp, hge⟩)
      · exact ⟨hp, le_refl _⟩
      · exact ⟨hp, by omega⟩
  have hdisj : Disjoint (n.primeFactors.filter (· = q1)) (n.primeFactors.filter (q2 ≤ ·)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    rw [Finset.mem_filter] at hp1 hp2
    omega
  rw [hpart, Finset.sum_union hdisj]
  congr 1
  by_cases hmem : q1 ∈ n.primeFactors
  · have hsing : n.primeFactors.filter (· = q1) = {q1} := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ hmem, h⟩⟩
    rw [hsing, Finset.sum_singleton]
  · have hemp : n.primeFactors.filter (· = q1) = ∅ := by
      ext p
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hp heq; subst heq; exact hmem hp
    rw [hemp, Finset.sum_empty]
    symm
    exact Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hmem)

private lemma S_2_eq (n : ℕ) : S n 2 = n.factorization 2 + S n 3 :=
  S_split (by norm_num) (by omega) (fun p _ h1 h2 => by omega)

private lemma S_3_eq (n : ℕ) : S n 3 = n.factorization 3 + S n 5 :=
  S_split (by norm_num) (by omega) (fun p hp h1 h2 => by
    have : p = 4 := by omega
    subst this; norm_num at hp)

private lemma S_5_eq (n : ℕ) : S n 5 = n.factorization 5 + S n 7 :=
  S_split (by norm_num) (by omega) (fun p hp h1 h2 => by
    have : p = 6 := by omega
    subst this; norm_num at hp)

private lemma S_7_eq (n : ℕ) : S n 7 = n.factorization 7 + S n 11 :=
  S_split (by norm_num) (by omega) (fun p hp h1 h2 => by
    interval_cases p <;> norm_num at hp)

private lemma S_11_eq (n : ℕ) : S n 11 = n.factorization 11 + S n 13 :=
  S_split (by norm_num) (by omega) (fun p hp h1 h2 => by
    have : p = 12 := by omega
    subst this; norm_num at hp)

private lemma prime_lt_13 {p : ℕ} (hp : p.Prime) (hlt : p < 13) :
    p ∈ ({2, 3, 5, 7, 11} : Finset ℕ) := by
  have h2 := hp.two_le
  interval_cases p <;> first | decide | norm_num at hp

private lemma prod_filter_ge_13_ge {n : ℕ} :
    13 ^ S n 13 ≤ ∏ p ∈ n.primeFactors.filter (13 ≤ ·), p ^ n.factorization p := by
  unfold S
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod'
  intro p hp
  exact Nat.pow_le_pow_left (Finset.mem_filter.mp hp).2 _

private lemma n_ge_six_primes {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
      7 ^ n.factorization 7 * 11 ^ n.factorization 11 * 13 ^ S n 13 ≤ n := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
    have h := Nat.factorization_prod_pow_eq_self (by omega : n ≠ 0)
    simpa [Finsupp.prod, Nat.support_factorization] using h
  have hsplit := Finset.prod_filter_mul_prod_filter_not n.primeFactors (13 ≤ ·)
    (fun p => p ^ n.factorization p)
  have hsmall : ∏ p ∈ n.primeFactors.filter (fun p => ¬ 13 ≤ p), p ^ n.factorization p =
      2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
        7 ^ n.factorization 7 * 11 ^ n.factorization 11 := by
    have hsub : n.primeFactors.filter (fun p => ¬ 13 ≤ p) ⊆ ({2, 3, 5, 7, 11} : Finset ℕ) := by
      intro p hp
      rw [Finset.mem_filter] at hp
      exact prime_lt_13 (Nat.prime_of_mem_primeFactors hp.1) (by omega)
    rw [Finset.prod_subset hsub]
    · rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide),
        Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
      ring
    · intro p hp hnot
      have hnotmem : p ∉ n.primeFactors := by
        intro hm
        apply hnot
        rw [Finset.mem_filter]
        refine ⟨hm, ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl <;> omega
      have hz : n.factorization p = 0 :=
        Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hnotmem)
      rw [hz, pow_zero]
  calc 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
        7 ^ n.factorization 7 * 11 ^ n.factorization 11 * 13 ^ S n 13
      ≤ 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 5 ^ n.factorization 5 *
        7 ^ n.factorization 7 * 11 ^ n.factorization 11 *
        ∏ p ∈ n.primeFactors.filter (13 ≤ ·), p ^ n.factorization p :=
        Nat.mul_le_mul_left _ prod_filter_ge_13_ge
    _ = (∏ p ∈ n.primeFactors.filter (13 ≤ ·), p ^ n.factorization p) *
        (∏ p ∈ n.primeFactors.filter (fun p => ¬ 13 ≤ p), p ^ n.factorization p) := by
        rw [hsmall, mul_comm]
    _ = n := by rw [hsplit, hprod]

/-! ### Tail bitwise OR `R_at k n` and the 4-prime certificate -/

private def R_at (k n : ℕ) : ℕ :=
  (((a108951 n).primeFactors.filter (k ≤ ·)).sort (· ≤ ·)).foldl
    (fun acc p => acc ||| S n p) 0

private lemma R_at_testBit (k n b : ℕ) :
    (R_at k n).testBit b = true ↔ ∃ q : ℕ, q.Prime ∧ k ≤ q ∧ (S n q).testBit b = true := by
  unfold R_at
  rw [foldl_or_testBit]
  simp only [Nat.zero_testBit, Bool.false_or, List.any_eq_true, Finset.mem_sort, Finset.mem_filter]
  constructor
  · rintro ⟨q, ⟨hqm, hkq⟩, hbit⟩
    exact ⟨q, Nat.prime_of_mem_primeFactors hqm, hkq, hbit⟩
  · rintro ⟨q, hqp, hkq, hbit⟩
    have hpos : 0 < S n q := by
      have := le_of_testBit_true hbit
      have : 0 < 2 ^ b := by positivity
      omega
    have hfac : (a108951 n).factorization q ≠ 0 := by
      rw [a108951_factorization, if_pos hqp]; omega
    refine ⟨q, ⟨Nat.mem_primeFactors.mpr ⟨hqp, Nat.dvd_of_factorization_pos hfac,
      (a108951_pos n).ne'⟩, hkq⟩, hbit⟩

private lemma R_at_le_two_mul_S (k n : ℕ) : R_at k n ≤ 2 * S n k := by
  apply le_two_mul_of_testBit_bound
  intro b hb
  rcases (R_at_testBit k n b).mp hb with ⟨q, _, hkq, hbit⟩
  exact le_trans (le_of_testBit_true hbit) (S_anti hkq)

private lemma R_at_split {k1 k2 n : ℕ} (hk1 : k1.Prime) (h12 : k1 < k2)
    (hno : ∀ p : ℕ, p.Prime → k1 < p → p < k2 → False) :
    R_at k1 n = S n k1 ||| R_at k2 n := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  rw [R_at_testBit, Bool.or_eq_true, R_at_testBit]
  constructor
  · rintro ⟨q, hqp, hge, hbit⟩
    by_cases heq : q = k1
    · left; subst heq; exact hbit
    · right
      refine ⟨q, hqp, ?_, hbit⟩
      by_contra hlt; push_neg at hlt
      exact hno q hqp (by omega) hlt
  · rintro (hbit | ⟨q, hqp, hge, hbit⟩)
    · exact ⟨k1, hk1, le_refl _, hbit⟩
    · exact ⟨q, hqp, by omega, hbit⟩

private lemma orv_eq_or (n : ℕ) :
    orv n = S n 2 ||| (S n 3 ||| R_at 5 n) := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_or, Nat.testBit_or]
  apply Bool.eq_iff_iff.mpr
  rw [orv_testBit, Bool.or_eq_true, Bool.or_eq_true, R_at_testBit]
  constructor
  · rintro ⟨q, hqp, hbit⟩
    have hq2 := hqp.two_le
    by_cases h2 : q = 2
    · left; subst h2; exact hbit
    · by_cases h3 : q = 3
      · right; left; subst h3; exact hbit
      · right; right
        have hq5 : 5 ≤ q := by
          by_contra hlt; push_neg at hlt
          have : q = 4 := by omega
          subst this; norm_num at hqp
        exact ⟨q, hqp, hq5, hbit⟩
  · rintro (hbit | hbit | ⟨q, hqp, _, hbit⟩)
    · exact ⟨2, by norm_num, hbit⟩
    · exact ⟨3, by norm_num, hbit⟩
    · exact ⟨q, hqp, hbit⟩

private lemma R5_linear_bound (n : ℕ) :
    35 * R_at 5 n ≤ 44 * n.factorization 5 + 73 * n.factorization 7 +
      112 * n.factorization 11 + 126 * S n 13 := by
  have h5 : R_at 5 n ≤ 2 * S n 5 := R_at_le_two_mul_S 5 n
  have hsp1 : R_at 5 n = S n 5 ||| R_at 7 n :=
    R_at_split (by norm_num) (by omega) (fun p hp h1 h2 => by interval_cases p <;> norm_num at hp)
  have hsp2 : R_at 7 n = S n 7 ||| R_at 11 n :=
    R_at_split (by norm_num) (by omega) (fun p hp h1 h2 => by interval_cases p <;> norm_num at hp)
  have hsp3 : R_at 11 n = S n 11 ||| R_at 13 n :=
    R_at_split (by norm_num) (by omega) (fun p hp h1 h2 => by interval_cases p <;> norm_num at hp)
  have h7 : R_at 5 n ≤ S n 5 + 2 * S n 7 := by
    rw [hsp1]
    exact le_trans (or_le_add _ _) (Nat.add_le_add_left (R_at_le_two_mul_S 7 n) _)
  have h11 : R_at 5 n ≤ S n 5 + S n 7 + 2 * S n 11 := by
    rw [hsp1, hsp2]
    have h1 := or_le_add (S n 5) (S n 7 ||| R_at 11 n)
    have h2 := or_le_add (S n 7) (R_at 11 n)
    have h3 := R_at_le_two_mul_S 11 n
    omega
  have h13 : R_at 5 n ≤ S n 5 + S n 7 + S n 11 + 2 * S n 13 := by
    rw [hsp1, hsp2, hsp3]
    have h1 := or_le_add (S n 5) (S n 7 ||| (S n 11 ||| R_at 13 n))
    have h2 := or_le_add (S n 7) (S n 11 ||| R_at 13 n)
    have h3 := or_le_add (S n 11) (R_at 13 n)
    have h4 := R_at_le_two_mul_S 13 n
    omega
  have hs5 := S_5_eq n
  have hs7 := S_7_eq n
  have hs11 := S_11_eq n
  omega

private lemma key_n_bound {n : ℕ} (hn : 1 ≤ n) :
    2 ^ S n 2 * 3 ^ (S n 3 + R_at 5 n) ≤ n * 2 ^ (S n 3 + R_at 5 n) := by
  set e2 := n.factorization 2
  set e3 := n.factorization 3
  set e5 := n.factorization 5
  set e7 := n.factorization 7
  set e11 := n.factorization 11
  set s13 := S n 13
  set M := 44 * e5 + 73 * e7 + 112 * e11 + 126 * s13
  have hM : 35 * R_at 5 n ≤ M := R5_linear_bound n
  have h5 : 3 ^ 79 ≤ 5 ^ 35 * 2 ^ 44 := by norm_num
  have h7 : 3 ^ 108 ≤ 7 ^ 35 * 2 ^ 73 := by norm_num
  have h11 : 3 ^ 147 ≤ 11 ^ 35 * 2 ^ 112 := by norm_num
  have h13 : 3 ^ 161 ≤ 13 ^ 35 * 2 ^ 126 := by norm_num
  have hp5 : (3 ^ 79) ^ e5 ≤ (5 ^ 35 * 2 ^ 44) ^ e5 := Nat.pow_le_pow_left h5 e5
  have hp7 : (3 ^ 108) ^ e7 ≤ (7 ^ 35 * 2 ^ 73) ^ e7 := Nat.pow_le_pow_left h7 e7
  have hp11 : (3 ^ 147) ^ e11 ≤ (11 ^ 35 * 2 ^ 112) ^ e11 := Nat.pow_le_pow_left h11 e11
  have hp13 : (3 ^ 161) ^ s13 ≤ (13 ^ 35 * 2 ^ 126) ^ s13 := Nat.pow_le_pow_left h13 s13
  have hprod :
      (3 ^ 79) ^ e5 * (3 ^ 108) ^ e7 * (3 ^ 147) ^ e11 * (3 ^ 161) ^ s13 ≤
      (5 ^ 35 * 2 ^ 44) ^ e5 * (7 ^ 35 * 2 ^ 73) ^ e7 *
        (11 ^ 35 * 2 ^ 112) ^ e11 * (13 ^ 35 * 2 ^ 126) ^ s13 :=
    Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hp5 hp7) hp11) hp13
  have hs2 : S n 2 = e2 + S n 3 := S_2_eq n
  have hs3 : S n 3 = e3 + S n 5 := S_3_eq n
  have hs5 : S n 5 = e5 + e7 + e11 + s13 := by
    have := S_5_eq n; have := S_7_eq n; have := S_11_eq n; omega
  have hL : (3 ^ 79) ^ e5 * (3 ^ 108) ^ e7 * (3 ^ 147) ^ e11 * (3 ^ 161) ^ s13 =
      3 ^ (35 * S n 5 + M) := by
    simp only [← pow_mul, ← pow_add]
    congr 1; omega
  have hR : (5 ^ 35 * 2 ^ 44) ^ e5 * (7 ^ 35 * 2 ^ 73) ^ e7 *
      (11 ^ 35 * 2 ^ 112) ^ e11 * (13 ^ 35 * 2 ^ 126) ^ s13 =
      (5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ s13) ^ 35 * 2 ^ M := by
    simp only [mul_pow, ← pow_mul]
    rw [show M = 44 * e5 + 73 * e7 + 112 * e11 + 126 * s13 from rfl,
      pow_add, pow_add, pow_add,
      mul_comm 35 e5, mul_comm 35 e7, mul_comm 35 e11, mul_comm 35 s13]
    ring
  rw [hL, hR] at hprod
  have h6 := n_ge_six_primes hn
  have h6p : (2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ s13) ^ 35 ≤ n ^ 35 :=
    Nat.pow_le_pow_left h6 35
  have h35_step :
      (2 ^ e2 * 3 ^ e3) ^ 35 * 3 ^ (35 * S n 5 + M) ≤ n ^ 35 * 2 ^ M := by
    calc (2 ^ e2 * 3 ^ e3) ^ 35 * 3 ^ (35 * S n 5 + M)
        ≤ (2 ^ e2 * 3 ^ e3) ^ 35 * ((5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ s13) ^ 35 * 2 ^ M) :=
          Nat.mul_le_mul_left _ hprod
      _ = (2 ^ e2 * 3 ^ e3 * 5 ^ e5 * 7 ^ e7 * 11 ^ e11 * 13 ^ s13) ^ 35 * 2 ^ M := by ring
      _ ≤ n ^ 35 * 2 ^ M := Nat.mul_le_mul_right _ h6p
  have hpow35 : (2 ^ S n 2 * 3 ^ (S n 3 + R_at 5 n)) ^ 35 ≤
      (n * 2 ^ (S n 3 + R_at 5 n)) ^ 35 := by
    have hdiff : 2 ^ (M - 35 * R_at 5 n) ≤ 3 ^ (M - 35 * R_at 5 n) :=
      Nat.pow_le_pow_left (by omega) _
    have hcancel : (2 ^ S n 2 * 3 ^ (S n 3 + R_at 5 n)) ^ 35 * 2 ^ (M - 35 * R_at 5 n) ≤
        (n * 2 ^ (S n 3 + R_at 5 n)) ^ 35 * 2 ^ (M - 35 * R_at 5 n) := by
      calc (2 ^ S n 2 * 3 ^ (S n 3 + R_at 5 n)) ^ 35 * 2 ^ (M - 35 * R_at 5 n)
          ≤ (2 ^ S n 2 * 3 ^ (S n 3 + R_at 5 n)) ^ 35 * 3 ^ (M - 35 * R_at 5 n) :=
            Nat.mul_le_mul_left _ hdiff
        _ = 2 ^ (35 * S n 3) * ((2 ^ e2 * 3 ^ e3) ^ 35 * 3 ^ (35 * S n 5 + M)) := by
            simp only [mul_pow, ← pow_mul]
            rw [mul_assoc (2 ^ (S n 2 * 35)), ← pow_add,
              show S n 2 * 35 = 35 * S n 3 + e2 * 35 by omega,
              show (S n 3 + R_at 5 n) * 35 + (M - 35 * R_at 5 n) =
                e3 * 35 + (35 * S n 5 + M) by omega,
              pow_add, pow_add]
            ring
        _ ≤ 2 ^ (35 * S n 3) * (n ^ 35 * 2 ^ M) := Nat.mul_le_mul_left _ h35_step
        _ = (n * 2 ^ (S n 3 + R_at 5 n)) ^ 35 * 2 ^ (M - 35 * R_at 5 n) := by
            simp only [mul_pow, ← pow_mul]
            have h1 : 35 * S n 3 + M = 35 * (S n 3 + R_at 5 n) + (M - 35 * R_at 5 n) := by omega
            rw [mul_comm (n ^ 35), ← mul_assoc, ← pow_add, h1, pow_add]
            ring
    exact Nat.le_of_mul_le_mul_right hcancel (by positivity)
  by_contra hlt
  push_neg at hlt
  have := Nat.pow_lt_pow_left hlt (by omega : 35 ≠ 0)
  omega

/-! ### Record positions `recPos v` and proof of the conjecture -/

private def recPos (v : ℕ) : ℕ :=
  if v = 0 then 1
  else 2 ^ (2 ^ Nat.log 2 v - (v - 2 ^ Nat.log 2 v)) * 3 ^ (v - 2 ^ Nat.log 2 v)

private lemma recPos_pos (v : ℕ) : 1 ≤ recPos v := by
  unfold recPos
  split_ifs
  · omega
  · have hpos : 0 < 2 ^ (2 ^ Nat.log 2 v - (v - 2 ^ Nat.log 2 v)) * 3 ^ (v - 2 ^ Nat.log 2 v) := by
      positivity
    omega

private lemma recPos_strictMono : StrictMono recPos := by
  apply strictMono_nat_of_lt_succ
  intro v
  unfold recPos
  by_cases hv : v = 0
  · subst hv; norm_num
  · have hv1 : v + 1 ≠ 0 := by omega
    simp only [hv, hv1, ↓reduceIte]
    set r := Nat.log 2 v
    have hlo : 2 ^ r ≤ v := Nat.pow_log_le_self 2 hv
    have hhi : v < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) v
    by_cases htop : v + 1 < 2 ^ (r + 1)
    · have hlog1 : Nat.log 2 (v + 1) = r := by
        apply le_antisymm
        · exact Nat.le_of_lt_succ (Nat.log_lt_of_lt_pow hv1 htop)
        · exact Nat.le_log_of_pow_le (by omega) (by omega)
      rw [hlog1]
      set b := v - 2 ^ r
      have hb : b + 1 < 2 ^ r := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      have hb1 : v + 1 - 2 ^ r = b + 1 := by omega
      rw [hb1]
      set a := 2 ^ r - (b + 1)
      have ha : 2 ^ r - b = a + 1 := by omega
      rw [ha, pow_succ, pow_succ]
      have hpos : 0 < 2 ^ a * 3 ^ b := by positivity
      nlinarith
    · have heq : v + 1 = 2 ^ (r + 1) := by omega
      have hlog1 : Nat.log 2 (v + 1) = r + 1 := by
        rw [heq, Nat.log_pow (by omega)]
      rw [hlog1, heq, Nat.sub_self, Nat.sub_zero, pow_zero, mul_one]
      have hsub : v - 2 ^ r = 2 ^ r - 1 := by
        have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
        omega
      rw [hsub]
      have h1 : 2 ^ r - (2 ^ r - 1) = 1 := by
        have : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      rw [h1, pow_one]
      have h3lt4 : 3 ^ (2 ^ r) < 4 ^ (2 ^ r) :=
        Nat.pow_lt_pow_left (by omega) (by positivity)
      have h23 : 2 * 3 ^ (2 ^ r - 1) < 3 ^ (2 ^ r) := by
        have h1le : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        have hsplit : 3 ^ (2 ^ r) = 3 * 3 ^ (2 ^ r - 1) := by
          conv_lhs => rw [show 2 ^ r = (2 ^ r - 1) + 1 by omega, pow_succ]
          ring
        have hpos : 0 < 3 ^ (2 ^ r - 1) := by positivity
        omega
      have h4eq : 4 ^ (2 ^ r) = 2 ^ (2 ^ (r + 1)) := by
        rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * 2 ^ r = 2 ^ (r + 1) by ring]
      omega

private lemma orv_recPos (v : ℕ) : orv (recPos v) = v := by
  unfold recPos
  by_cases hv : v = 0
  · subst hv
    simp [orv, a108951, a267116]
  · simp only [hv, ↓reduceIte]
    set r := Nat.log 2 v
    set b := v - 2 ^ r
    set a := 2 ^ r - b
    have hlo : 2 ^ r ≤ v := Nat.pow_log_le_self 2 hv
    have hhi : v < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) v
    have hb_lt : b < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    set m := 2 ^ a * 3 ^ b
    have hm_ne : m ≠ 0 := by positivity
    have hf : ∀ p : ℕ, m.factorization p =
        (if p = 2 then a else 0) + (if p = 3 then b else 0) := by
      intro p
      dsimp only [m]
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, (by norm_num : Nat.Prime 2).factorization,
        (by norm_num : Nat.Prime 3).factorization, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hS5 : ∀ q : ℕ, 5 ≤ q → S m q = 0 := by
      intro q hq
      unfold S
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hf p]
      have : p ≠ 2 := by omega
      have : p ≠ 3 := by omega
      simp [*]
    have hR5 : R_at 5 m = 0 := by
      apply Nat.eq_of_testBit_eq
      intro k
      rw [Nat.zero_testBit]
      cases h : (R_at 5 m).testBit k with
      | false => rfl
      | true =>
        rcases (R_at_testBit 5 m k).mp h with ⟨q, _, hq5, hbit⟩
        rw [hS5 q hq5, Nat.zero_testBit] at hbit
        exact Bool.noConfusion hbit
    have hS3 : S m 3 = b := by
      rw [S_3_eq, hS5 5 (le_refl _), hf 3]; simp
    have hS2 : S m 2 = 2 ^ r := by
      rw [S_2_eq, hS3, hf 2]; simp; omega
    rw [orv_eq_or, hS2, hS3, hR5, Nat.or_zero, pow_two_or_of_lt hb_lt]
    omega

private lemma recPos_le_of_orv {n : ℕ} (hn : 1 ≤ n) : recPos (orv n) ≤ n := by
  set v := orv n
  by_cases hv : v = 0
  · simp [recPos, hv, hn]
  · unfold recPos
    simp only [hv, ↓reduceIte]
    set r := Nat.log 2 v
    set b := v - 2 ^ r
    have hlo : 2 ^ r ≤ v := Nat.pow_log_le_self 2 hv
    have hhi : v < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) v
    have hb_lt : b < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    -- Show S n 2 >= 2^r
    have hbit_r : v.testBit r = true := by
      rw [Nat.testBit_eq_decide_div_mod_eq]
      have hq : v / 2 ^ r = 1 := by
        have h1 : 1 ≤ v / 2 ^ r := Nat.div_pos hlo (by positivity)
        have h2 : v / 2 ^ r < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          simpa [pow_succ, mul_comm] using hhi
        omega
      simp [hq]
    have hS2_ge : 2 ^ r ≤ S n 2 := by
      rcases (orv_testBit n r).mp hbit_r with ⟨q, hqp, hqbit⟩
      exact le_trans (le_of_testBit_true hqbit) (S_anti hqp.two_le)
    set c := S n 2 - 2 ^ r
    set u := S n 3 + R_at 5 n
    -- Show b <= c + u
    have hb_le : b ≤ c + u := by
      set y := S n 3 ||| R_at 5 n
      have hy_le : y ≤ u := or_le_add _ _
      by_cases hy : 2 ^ r ≤ y
      · omega
      · push_neg at hy
        have hv_eq : v = (2 ^ r + c) ||| y := by
          dsimp only [v, y]
          rw [orv_eq_or, show S n 2 = 2 ^ r + c by omega]
        have hc_lt : c < 2 ^ r := by
          by_contra hge; push_neg at hge
          have h2r : 2 ^ (r + 1) ≤ S n 2 := by
            have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
            omega
          have hlogS : r + 1 ≤ Nat.log 2 (S n 2) := Nat.le_log_of_pow_le (by omega) h2r
          have hS2_ne : S n 2 ≠ 0 := by
            have : 0 < 2 ^ (r + 1) := by positivity
            omega
          have hbitS : (S n 2).testBit (Nat.log 2 (S n 2)) = true := by
            rw [Nat.testBit_eq_decide_div_mod_eq]
            have h1 := Nat.pow_log_le_self 2 hS2_ne
            have h2 : S n 2 < 2 ^ (Nat.log 2 (S n 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (S n 2)
            have hq : S n 2 / 2 ^ Nat.log 2 (S n 2) = 1 := by
              have ha : 1 ≤ S n 2 / 2 ^ Nat.log 2 (S n 2) := Nat.div_pos h1 (by positivity)
              have hb' : S n 2 / 2 ^ Nat.log 2 (S n 2) < 2 := by
                rw [Nat.div_lt_iff_lt_mul (by positivity)]
                simpa [pow_succ, mul_comm] using h2
              omega
            simp [hq]
          have hbitv : v.testBit (Nat.log 2 (S n 2)) = true :=
            (orv_testBit n _).mpr ⟨2, by norm_num, hbitS⟩
          have hvge := le_of_testBit_true hbitv
          have hpow : 2 ^ (r + 1) ≤ 2 ^ Nat.log 2 (S n 2) :=
            Nat.pow_le_pow_right (by omega) hlogS
          omega
        have hor_eq : (2 ^ r + c) ||| y = 2 ^ r + (c ||| y) := by
          rw [← pow_two_or_of_lt hc_lt, Nat.or_assoc, pow_two_or_of_lt]
          apply lt_two_pow_of_testBit_false
          intro k hk
          rw [Nat.testBit_or, Nat.testBit_lt_two_pow (lt_of_lt_of_le hc_lt (Nat.pow_le_pow_right (by omega) hk)),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hk))]
          rfl
        rw [hor_eq] at hv_eq
        have hcy : c ||| y ≤ c + y := or_le_add c y
        omega
    -- Deduce 2^(2^r - b) * 3^b <= n from key_n_bound
    have hkey : 2 ^ (2 ^ r + c) * 3 ^ u ≤ n * 2 ^ u := by
      have := key_n_bound hn
      rwa [show S n 2 = 2 ^ r + c by omega] at this
    have hmul : 2 ^ (2 ^ r) * 3 ^ b ≤ n * 2 ^ b := by
      by_cases hbu : b ≤ u
      · have h23 : 2 ^ (u - b) ≤ 3 ^ (u - b) := Nat.pow_le_pow_left (by omega) _
        have hstep : (2 ^ (2 ^ r) * 3 ^ b) * 2 ^ (u - b) ≤ (n * 2 ^ b) * 2 ^ (u - b) := by
          calc (2 ^ (2 ^ r) * 3 ^ b) * 2 ^ (u - b)
              ≤ (2 ^ (2 ^ r) * 3 ^ b) * 3 ^ (u - b) := Nat.mul_le_mul_left _ h23
            _ = 2 ^ (2 ^ r) * 3 ^ u := by
                rw [mul_assoc, ← pow_add, show b + (u - b) = u by omega]
            _ ≤ 2 ^ (2 ^ r) * 2 ^ c * 3 ^ u := by
                have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
                calc 2 ^ (2 ^ r) * 3 ^ u = 2 ^ (2 ^ r) * 1 * 3 ^ u := by ring
                  _ ≤ 2 ^ (2 ^ r) * 2 ^ c * 3 ^ u :=
                    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h1)
            _ = 2 ^ (2 ^ r + c) * 3 ^ u := by rw [← pow_add]
            _ ≤ n * 2 ^ u := hkey
            _ = (n * 2 ^ b) * 2 ^ (u - b) := by
                rw [mul_assoc, ← pow_add, show b + (u - b) = u by omega]
        exact Nat.le_of_mul_le_mul_right hstep (by positivity)
      · push_neg at hbu
        have h34 : 3 ^ (b - u) ≤ 4 ^ (b - u) := Nat.pow_le_pow_left (by omega) _
        have h42 : 4 ^ (b - u) = 2 ^ (2 * (b - u)) := by
          rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        have h2le : 2 ^ (2 * (b - u)) ≤ 2 ^ (c + (b - u)) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        calc 2 ^ (2 ^ r) * 3 ^ b
            = 2 ^ (2 ^ r) * (3 ^ u * 3 ^ (b - u)) := by
              rw [← pow_add, show u + (b - u) = b by omega]
          _ ≤ 2 ^ (2 ^ r) * (3 ^ u * 2 ^ (c + (b - u))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (le_trans h34 (h42 ▸ h2le)))
          _ = (2 ^ (2 ^ r + c) * 3 ^ u) * 2 ^ (b - u) := by
              rw [pow_add, pow_add]; ring
          _ ≤ (n * 2 ^ u) * 2 ^ (b - u) := Nat.mul_le_mul_right _ hkey
          _ = n * 2 ^ b := by
              rw [mul_assoc, ← pow_add, show u + (b - u) = b by omega]
    have hmul' : (2 ^ (2 ^ r - b) * 3 ^ b) * 2 ^ b ≤ n * 2 ^ b := by
      have heq : (2 ^ (2 ^ r - b) * 3 ^ b) * 2 ^ b = 2 ^ (2 ^ r) * 3 ^ b := by
        rw [mul_right_comm, ← pow_add, show 2 ^ r - b + b = 2 ^ r by omega]
      rwa [heq]
    exact Nat.le_of_mul_le_mul_right hmul' (by positivity)

/-! ### From the bitwise OR to the bitwise XOR -/

private lemma foldl_xor_testBit_imp (l : List ℕ) (f : ℕ → ℕ) (x y b : ℕ)
    (h : x.testBit b = true → y.testBit b = true) :
    (l.foldl (fun acc p => acc ^^^ f p) x).testBit b = true →
      (l.foldl (fun acc p => acc ||| f p) y).testBit b = true := by
  induction l generalizing x y with
  | nil => simpa using h
  | cons a t ih =>
    simp only [List.foldl_cons]
    apply ih
    intro hx
    rw [Nat.testBit_xor] at hx
    rw [Nat.testBit_or]
    cases hxb : x.testBit b <;> cases hfb : (f a).testBit b <;> cases hyb : y.testBit b <;>
      simp_all

private lemma a329647_le_orv (n : ℕ) : a329647 n ≤ orv n := by
  unfold a329647 orv a268387 a267116
  apply Nat.le_of_testBit
  intro b hb
  exact foldl_xor_testBit_imp _ _ 0 0 b (fun h => h) hb

private lemma pow_two_xor_of_lt {r b : ℕ} (hb : b < 2 ^ r) : 2 ^ r ^^^ b = 2 ^ r ||| b := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow]
  by_cases hkr : r = k
  · subst hkr
    simp [Nat.testBit_lt_two_pow hb]
  · simp [hkr]

private lemma a329647_recPos (v : ℕ) : a329647 (recPos v) = v := by
  unfold recPos
  by_cases hv : v = 0
  · subst hv
    simp [a329647, a108951, a268387]
  · simp only [hv, ↓reduceIte]
    set r := Nat.log 2 v
    set b := v - 2 ^ r
    set a := 2 ^ r - b
    have hlo : 2 ^ r ≤ v := Nat.pow_log_le_self 2 hv
    have hhi : v < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by omega) v
    have hb_lt : b < 2 ^ r := by
      have : 2 ^ (r + 1) = 2 * 2 ^ r := by ring
      omega
    set m := 2 ^ a * 3 ^ b
    have hf : ∀ p : ℕ, m.factorization p =
        (if p = 2 then a else 0) + (if p = 3 then b else 0) := by
      intro p
      dsimp only [m]
      rw [Nat.factorization_mul (by positivity) (by positivity), Finsupp.add_apply,
        Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, (by norm_num : Nat.Prime 2).factorization,
        (by norm_num : Nat.Prime 3).factorization, Finsupp.single_apply, Finsupp.single_apply]
      split_ifs <;> omega
    have hS5 : ∀ q : ℕ, 5 ≤ q → S m q = 0 := by
      intro q hq
      unfold S
      apply Finset.sum_eq_zero
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [hf p]
      have : p ≠ 2 := by omega
      have : p ≠ 3 := by omega
      simp [*]
    have hS3 : S m 3 = b := by
      rw [S_3_eq, hS5 5 (le_refl _), hf 3]; simp
    have hS2 : S m 2 = 2 ^ r := by
      rw [S_2_eq, hS3, hf 2]; simp; omega
    have hF : ∀ q : ℕ, (a108951 m).factorization q =
        (if q = 2 then 2 ^ r else 0) + (if q = 3 then b else 0) := by
      intro q
      rw [a108951_factorization]
      by_cases hq : q.Prime
      · rw [if_pos hq]
        by_cases h2 : q = 2
        · subst h2; rw [hS2]; simp
        · by_cases h3 : q = 3
          · subst h3; rw [hS3]; simp
          · have hq5 : 5 ≤ q := by
              have := hq.two_le
              by_contra hlt
              have : q = 4 := by omega
              subst this; norm_num at hq
            rw [hS5 q hq5]; simp [h2, h3]
      · rw [if_neg hq]
        have h2 : q ≠ 2 := fun h => hq (h ▸ Nat.prime_two)
        have h3 : q ≠ 3 := fun h => hq (h ▸ Nat.prime_three)
        simp [h2, h3]
    unfold a329647 a268387
    by_cases hb0 : b = 0
    · have hpf : (a108951 m).primeFactors = {2} := by
        ext q
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hF q, Finset.mem_singleton]
        by_cases h2 : q = 2
        · subst h2; simp
        · have h3 : (if q = 3 then b else 0) = 0 := by split_ifs <;> omega
          simp [h2, h3]
      rw [hpf, Finset.sort_singleton]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
      rw [hF 2]
      simp
      omega
    · have hpf : (a108951 m).primeFactors = {2, 3} := by
        ext q
        rw [← Nat.support_factorization, Finsupp.mem_support_iff, hF q, Finset.mem_insert,
          Finset.mem_singleton]
        by_cases h2 : q = 2
        · subst h2; simp
        · by_cases h3 : q = 3
          · subst h3; simp [hb0]
          · simp [h2, h3]
      have hsort : ({2, 3} : Finset ℕ).sort (· ≤ ·) = [2, 3] := by
        rw [Finset.sort_insert _ (by simp) (by simp), Finset.sort_singleton]
      rw [hpf, hsort]
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_xor]
      rw [hF 2, hF 3]
      simp only [if_true, if_false, show (2 : ℕ) ≠ 3 by omega, show (3 : ℕ) ≠ 2 by omega,
        add_zero, zero_add]
      rw [pow_two_xor_of_lt hb_lt, pow_two_or_of_lt hb_lt]
      omega

private lemma recPos_le_of_a329647 {n : ℕ} (hn : 1 ≤ n) : recPos (a329647 n) ≤ n :=
  le_trans (recPos_strictMono.monotone (a329647_le_orv n)) (recPos_le_of_orv hn)

theorem main_proof :
    (∀ v : ℕ, ∃ k : ℕ, IsFirstOcc a329647 v k ∧ IsRecordPos a329647 k) ∧
    (∀ k : ℕ, IsRecordPos a329647 k ↔ ∃ v : ℕ, IsFirstOcc a329647 v k) := by
  have hfirst_rec : ∀ v : ℕ, IsFirstOcc a329647 v (recPos v) ∧ IsRecordPos a329647 (recPos v) := by
    intro v
    have hlt_before : ∀ j : ℕ, 1 ≤ j → j < recPos v → a329647 j < v := by
      intro j hj1 hjlt
      by_contra hge
      push_neg at hge
      have h1 : recPos v ≤ recPos (a329647 j) := recPos_strictMono.monotone hge
      have h2 : recPos (a329647 j) ≤ j := recPos_le_of_a329647 hj1
      omega
    refine ⟨⟨recPos_pos v, a329647_recPos v, fun j hj1 hjlt => ne_of_lt (hlt_before j hj1 hjlt)⟩,
      ⟨recPos_pos v, fun j hj1 hjlt => by rw [a329647_recPos]; exact hlt_before j hj1 hjlt⟩⟩
  refine ⟨fun v => ⟨recPos v, hfirst_rec v⟩, fun k => ⟨?_, ?_⟩⟩
  · intro hk
    exact ⟨a329647 k, hk.1, rfl, fun j hj1 hjlt => ne_of_lt (hk.2 j hj1 hjlt)⟩
  · rintro ⟨v, hfv⟩
    have heq : k = recPos v := by
      have hrv := (hfirst_rec v).1
      rcases lt_trichotomy k (recPos v) with hlt | heq | hgt
      · exact absurd hfv.2.1 (hrv.2.2 k hfv.1 hlt)
      · exact heq
      · exact absurd hrv.2.1 (hfv.2.2 (recPos v) hrv.1 hgt)
    rw [heq]
    exact (hfirst_rec v).2

end OMA.A329647Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a329647.main :=
  OMA.A329647Proof.main_proof
