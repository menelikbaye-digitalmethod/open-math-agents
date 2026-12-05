import OMAStatements.S_oeis_a329051

/-!
# Disproof of OEIS A329051

We disprove the conjecture by showing that `m = 268` is never the value of a first occurrence
in `A329040`: specifically, `a (2239 ^ 2) ≥ 269`, whereas `a k ≤ 267` for all `1 ≤ k < 2239 ^ 2`.
-/

namespace OMA.S_oeis_a329051.Disproof

open OMA.S_oeis_a329051

/-! ### Fast verified primality and binary-split prime range functions -/

private def isPrimeFast (n : ℕ) : Bool :=
  if n ≤ 67 then
    n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 ||
    n == 19 || n == 23 || n == 29 || n == 31 || n == 37 || n == 41 ||
    n == 43 || n == 47 || n == 53 || n == 59 || n == 61 || n == 67
  else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
    n % 13 != 0 && n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 &&
    n % 31 != 0 && n % 37 != 0 && n % 41 != 0 && n % 43 != 0 && n % 47 != 0 &&
    n % 53 != 0 && n % 59 != 0 && n % 61 != 0 && n % 67 != 0

private def countPrimesRange (lo hi : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if lo ≤ x && x < hi && isPrimeFast x then 1 else 0
  | d + 1, x =>
    if x + 2 ^ (d + 1) ≤ lo || hi ≤ x then 0
    else countPrimesRange lo hi d x + countPrimesRange lo hi d (x + 2 ^ d)

private def prodPrimesRange (lo hi : ℕ) : ℕ → ℕ → ℕ
  | 0, x => if lo ≤ x && x < hi && isPrimeFast x then x else 1
  | d + 1, x =>
    if x + 2 ^ (d + 1) ≤ lo || hi ≤ x then 1
    else prodPrimesRange lo hi d x * prodPrimesRange lo hi d (x + 2 ^ d)

private def allDigitsNonzero (lo hi : ℕ) : ℕ → ℕ → ℕ → Bool × ℕ
  | 0, x, M =>
    if lo ≤ x && x < hi && isPrimeFast x then (M % x != 0, M / x)
    else (true, M)
  | d + 1, x, M =>
    if x + 2 ^ (d + 1) ≤ lo || hi ≤ x then (true, M)
    else
      match allDigitsNonzero lo hi d x M with
      | (ok1, M1) =>
        match allDigitsNonzero lo hi d (x + 2 ^ d) M1 with
        | (ok2, M2) => (ok1 && ok2, M2)

private theorem small_prime_iff : ∀ n < 68, isPrimeFast n = true ↔ Nat.Prime n := by decide

private theorem small_prime_cases : ∀ p < 68, isPrimeFast p = true →
    p ∈ ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67] : List ℕ) := by
  decide

private theorem small_prime_dvd_of_fast {p n : ℕ} (hp : p < 68) (hpf : isPrimeFast p = true)
    (hn : 67 < n) (hnf : isPrimeFast n = true) : n % p ≠ 0 := by
  have hn' : ¬ n ≤ 67 := by omega
  unfold isPrimeFast at hnf
  rw [if_neg hn'] at hnf
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hnf
  rcases hnf with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h2, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩,
    h23⟩, h29⟩, h31⟩, h37⟩, h41⟩, h43⟩, h47⟩, h53⟩, h59⟩, h61⟩, h67⟩
  have hmem := small_prime_cases p hp hpf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

private theorem prime_mod_ne_zero {n p : ℕ} (hn : n.Prime) (hp : p.Prime) (hlt : p < n) :
    n % p ≠ 0 := by
  intro h
  have hdvd : p ∣ n := Nat.dvd_of_mod_eq_zero h
  rcases hn.eq_one_or_self_of_dvd p hdvd with rfl | rfl
  · exact Nat.not_prime_one hp
  · omega

private theorem isPrimeFast_iff {n : ℕ} (hn : n < 4489) :
    isPrimeFast n = true ↔ Nat.Prime n := by
  by_cases h67 : n ≤ 67
  · exact small_prime_iff n (by omega)
  · have h67' : 67 < n := by omega
    constructor
    · intro hnf
      by_contra hnp
      have hn0 : 0 < n := by omega
      have hqm : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self hn0 hnp
      have hqp : n.minFac.Prime := Nat.minFac_prime (by omega)
      have hqlt : n.minFac < 68 := by nlinarith
      have hqf : isPrimeFast n.minFac = true := (small_prime_iff n.minFac hqlt).mpr hqp
      have hmod0 : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n)
      exact small_prime_dvd_of_fast hqlt hqf h67' hnf hmod0
    · intro hnp
      unfold isPrimeFast
      rw [if_neg h67]
      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩,
        ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
        exact prime_mod_ne_zero hnp (by decide) (by omega)

private theorem Ico_split_pow (x d : ℕ) :
    Disjoint (Finset.Ico x (x + 2 ^ d)) (Finset.Ico (x + 2 ^ d) (x + 2 ^ (d + 1))) ∧
    Finset.Ico x (x + 2 ^ (d + 1)) =
      Finset.Ico x (x + 2 ^ d) ∪ Finset.Ico (x + 2 ^ d) (x + 2 ^ (d + 1)) := by
  have h1 : x ≤ x + 2 ^ d := Nat.le_add_right _ _
  have h2 : x + 2 ^ d ≤ x + 2 ^ (d + 1) := by
    have : 2 ^ d ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  refine ⟨Finset.Ico_disjoint_Ico_consecutive x (x + 2 ^ d) (x + 2 ^ (d + 1)), ?_⟩
  exact (Finset.Ico_union_Ico_eq_Ico h1 h2).symm

private theorem filter_Ico_empty_of_out {lo hi a b : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : b ≤ lo ∨ hi ≤ a) :
    ((Finset.Ico a b).filter (fun n => lo ≤ n ∧ n < hi ∧ P n)) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro n hn
  rw [Finset.mem_Ico] at hn
  omega

private theorem countPrimesRange_eq (lo hi d x : ℕ) :
    countPrimesRange lo hi d x =
      ((Finset.Ico x (x + 2 ^ d)).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true)).card := by
  induction d generalizing x with
  | zero =>
    simp only [countPrimesRange, pow_zero]
    have hIco : Finset.Ico x (x + 1) = {x} := Nat.Ico_succ_singleton x
    rw [hIco]
    by_cases h : lo ≤ x ∧ x < hi ∧ isPrimeFast x = true
    · have hc : (lo ≤ x && x < hi && isPrimeFast x) = true := by simp [h]
      rw [if_pos hc]
      simp [Finset.filter_singleton, h]
    · have hc : ¬ ((lo ≤ x && x < hi && isPrimeFast x) = true) := by simpa [and_assoc] using h
      rw [if_neg hc]
      simp [Finset.filter_singleton, h]
  | succ d ih =>
    unfold countPrimesRange
    split_ifs with hout
    · rw [filter_Ico_empty_of_out (by simpa using hout), Finset.card_empty]
    · have ⟨hdisj, hunion⟩ := Ico_split_pow x d
      have hpow : x + 2 ^ d + 2 ^ d = x + 2 ^ (d + 1) := by
        rw [pow_succ, mul_two, add_assoc]
      rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter hdisj), ih x, ih (x + 2 ^ d), hpow]

private theorem prodPrimesRange_eq (lo hi d x : ℕ) :
    prodPrimesRange lo hi d x =
      ∏ n ∈ (Finset.Ico x (x + 2 ^ d)).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true), n := by
  induction d generalizing x with
  | zero =>
    simp only [prodPrimesRange, pow_zero]
    have hIco : Finset.Ico x (x + 1) = {x} := Nat.Ico_succ_singleton x
    rw [hIco]
    by_cases h : lo ≤ x ∧ x < hi ∧ isPrimeFast x = true
    · have hc : (lo ≤ x && x < hi && isPrimeFast x) = true := by simp [h]
      rw [if_pos hc]
      simp [Finset.filter_singleton, h]
    · have hc : ¬ ((lo ≤ x && x < hi && isPrimeFast x) = true) := by simpa [and_assoc] using h
      rw [if_neg hc]
      simp [Finset.filter_singleton, h]
  | succ d ih =>
    unfold prodPrimesRange
    split_ifs with hout
    · rw [filter_Ico_empty_of_out (by simpa using hout), Finset.prod_empty]
    · have ⟨hdisj, hunion⟩ := Ico_split_pow x d
      have hpow : x + 2 ^ d + 2 ^ d = x + 2 ^ (d + 1) := by
        rw [pow_succ, mul_two, add_assoc]
      rw [hunion, Finset.filter_union, Finset.prod_union
        (Finset.disjoint_filter_filter hdisj), ih x, ih (x + 2 ^ d), hpow]

private theorem filter_Ico_zero_8192 {lo hi : ℕ} (hhi : hi ≤ 4489) :
    (Finset.Ico 0 (0 + 2 ^ 13)).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true) =
      (Finset.Ico lo hi).filter Nat.Prime := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ico, zero_add]
  constructor
  · rintro ⟨hn8, hlo, hhi', hpf⟩
    exact ⟨⟨hlo, hhi'⟩, (isPrimeFast_iff (by omega)).mp hpf⟩
  · rintro ⟨⟨hlo, hhi'⟩, hp⟩
    refine ⟨⟨Nat.zero_le _, by omega⟩, hlo, hhi', (isPrimeFast_iff (by omega)).mpr hp⟩

private theorem countPrimesRange_eq_card {lo hi : ℕ} (hhi : hi ≤ 4489) :
    countPrimesRange lo hi 13 0 = ((Finset.Ico lo hi).filter Nat.Prime).card := by
  rw [countPrimesRange_eq, filter_Ico_zero_8192 hhi]

private theorem prodPrimesRange_eq_prod {lo hi : ℕ} (hhi : hi ≤ 4489) :
    prodPrimesRange lo hi 13 0 = ∏ n ∈ (Finset.Ico lo hi).filter Nat.Prime, n := by
  rw [prodPrimesRange_eq, filter_Ico_zero_8192 hhi]

private theorem allDigitsNonzero_snd (lo hi d x M : ℕ) :
    (allDigitsNonzero lo hi d x M).2 =
      M / (∏ n ∈ (Finset.Ico x (x + 2 ^ d)).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true), n) := by
  induction d generalizing x M with
  | zero =>
    simp only [allDigitsNonzero, pow_zero]
    have hIco : Finset.Ico x (x + 1) = {x} := Nat.Ico_succ_singleton x
    rw [hIco]
    by_cases h : lo ≤ x ∧ x < hi ∧ isPrimeFast x = true
    · have hc : (lo ≤ x && x < hi && isPrimeFast x) = true := by simp [h]
      rw [if_pos hc]
      simp [Finset.filter_singleton, h]
    · have hc : ¬ ((lo ≤ x && x < hi && isPrimeFast x) = true) := by simpa [and_assoc] using h
      rw [if_neg hc]
      simp [Finset.filter_singleton, h]
  | succ d ih =>
    unfold allDigitsNonzero
    split_ifs with hout
    · rw [filter_Ico_empty_of_out (by simpa using hout), Finset.prod_empty, Nat.div_one]
    · have ⟨hdisj, hunion⟩ := Ico_split_pow x d
      have hpow : x + 2 ^ d + 2 ^ d = x + 2 ^ (d + 1) := by
        rw [pow_succ, mul_two, add_assoc]
      dsimp only
      rw [ih (x + 2 ^ d), ih x, Nat.div_div_eq_div_mul, hpow, hunion, Finset.filter_union,
        Finset.prod_union (Finset.disjoint_filter_filter hdisj)]

private theorem allDigitsNonzero_fst (lo hi d x M : ℕ)
    (hok : (allDigitsNonzero lo hi d x M).1 = true) :
    ∀ p ∈ (Finset.Ico x (x + 2 ^ d)).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true),
      (M / (∏ q ∈ (Finset.Ico x p).filter (fun n => lo ≤ n ∧ n < hi ∧ isPrimeFast n = true), q)) % p ≠ 0 := by
  induction d generalizing x M with
  | zero =>
    intro p hp
    simp only [pow_zero, Finset.mem_filter, Finset.mem_Ico] at hp
    have hpx : p = x := by omega
    subst hpx
    have hIco : Finset.Ico p p = ∅ := Finset.Ico_self p
    rw [hIco, Finset.filter_empty, Finset.prod_empty, Nat.div_one]
    unfold allDigitsNonzero at hok
    have hc : (lo ≤ p && p < hi && isPrimeFast p) = true := by
      simp [hp.2.1, hp.2.2.1, hp.2.2.2]
    rw [if_pos hc] at hok
    simpa using hok
  | succ d ih =>
    intro p hp
    unfold allDigitsNonzero at hok
    split_ifs at hok with hout
    · rw [filter_Ico_empty_of_out (by simpa using hout)] at hp
      simp at hp
    · dsimp only at hok
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hok1, hok2⟩
      simp only [Finset.mem_filter, Finset.mem_Ico] at hp
      by_cases hlt : p < x + 2 ^ d
      · apply ih x M hok1 p
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hp.1.1, hlt⟩, hp.2⟩
      · have hle : x + 2 ^ d ≤ p := by omega
        have hxp : x ≤ x + 2 ^ d := Nat.le_add_right _ _
        have hIco : Finset.Ico x p = Finset.Ico x (x + 2 ^ d) ∪ Finset.Ico (x + 2 ^ d) p :=
          (Finset.Ico_union_Ico_eq_Ico hxp hle).symm
        have hdisj := Finset.Ico_disjoint_Ico_consecutive x (x + 2 ^ d) p
        rw [hIco, Finset.filter_union, Finset.prod_union (Finset.disjoint_filter_filter hdisj),
          ← Nat.div_div_eq_div_mul, ← allDigitsNonzero_snd lo hi d x M]
        apply ih (x + 2 ^ d) (allDigitsNonzero lo hi d x M).2 hok2 p
        simp only [Finset.mem_filter, Finset.mem_Ico]
        exact ⟨⟨hle, by omega⟩, hp.2⟩

/-! ### Structural lemmas on `infl`, `pr`, `nz`, `primorial`, and `Nat.count`/`Nat.nth` -/

private theorem primorial_pos (n : ℕ) : 0 < primorial n := by
  unfold primorial
  exact Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos

private theorem infl_one : infl 1 = 1 := by
  simp [infl]

private theorem infl_prime {p : ℕ} (hp : p.Prime) : infl p = primorial p := by
  simp [infl, hp.factorization]

private theorem infl_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    infl (m * n) = infl m * infl n := by
  unfold infl
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index (by intro _ _; simp) (by intro _ _ _ _; rw [pow_add])

private theorem infl_le_pow {m C : ℕ} (hm : m ≠ 0)
    (hC : ∀ p, p.Prime → p ∣ m → primorial p ≤ p ^ C) :
    infl m ≤ m ^ C := by
  unfold infl
  calc m.factorization.prod (fun p e => primorial p ^ e)
      ≤ m.factorization.prod (fun p e => (p ^ C) ^ e) := by
        apply Finset.prod_le_prod'
        intro p hp
        have hpm : p ∈ m.primeFactors := Nat.support_factorization m ▸ hp
        exact Nat.pow_le_pow_left (hC p (Nat.prime_of_mem_primeFactors hpm)
          (Nat.dvd_of_mem_primeFactors hpm)) _
    _ = m.factorization.prod (fun p e => (p ^ e) ^ C) := by
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp only
        rw [← pow_mul, mul_comm, pow_mul]
    _ = (m.factorization.prod (fun p e => p ^ e)) ^ C := by
        simp [Finsupp.prod, Finset.prod_pow]
    _ = m ^ C := by rw [Nat.prod_factorization_pow_eq_self hm]

private theorem nth_prime_prime (i : ℕ) : (Nat.nth Nat.Prime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem pr_pos (i : ℕ) : 0 < pr i := by
  induction i with
  | zero => simp [pr]
  | succ i ih => exact Nat.mul_pos ih (nth_prime_prime i).pos

private theorem pr_mono : Monotone pr := by
  intro a b hab
  induction b with
  | zero =>
    obtain rfl : a = 0 := Nat.le_zero.mp hab
    exact le_rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · calc pr a ≤ pr b := ih (Nat.lt_succ_iff.mp hlt)
        _ ≤ pr b * Nat.nth Nat.Prime b :=
          Nat.le_mul_of_pos_right _ (nth_prime_prime b).pos

private theorem pr_eq_prod_range (k : ℕ) :
    pr k = ∏ j ∈ Finset.range k, Nat.nth Nat.Prime j := by
  induction k with
  | zero => simp [pr]
  | succ k ih => rw [pr, ih, Finset.prod_range_succ]

private theorem pr_add (s k : ℕ) :
    pr (s + k) = pr s * ∏ j ∈ Finset.range k, Nat.nth Nat.Prime (s + j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [← add_assoc, pr, ih, Finset.prod_range_succ, mul_assoc]

private theorem pr_count_eq_prod (b : ℕ) :
    pr (Nat.count Nat.Prime b) = ∏ p ∈ (Finset.range b).filter Nat.Prime, p := by
  induction b with
  | zero => simp [pr]
  | succ b ih =>
    rw [Finset.range_add_one]
    by_cases hb : b.Prime
    · rw [Nat.count_succ, if_pos hb, pr, ih, Finset.filter_insert,
        if_pos hb, Finset.prod_insert (by simp), mul_comm, Nat.nth_count hb]
    · rw [Nat.count_succ, if_neg hb, add_zero, ih, Finset.filter_insert, if_neg hb]

private theorem primorial_eq_pr_count (n : ℕ) :
    primorial n = pr (Nat.count Nat.Prime (n + 1)) := by
  rw [primorial, pr_count_eq_prod]

private theorem pr_count_mul_Ico {a b : ℕ} (hab : a ≤ b) :
    pr (Nat.count Nat.Prime a) * (∏ p ∈ (Finset.Ico a b).filter Nat.Prime, p) =
      pr (Nat.count Nat.Prime b) := by
  rw [pr_count_eq_prod, pr_count_eq_prod]
  have hdisj := Finset.Ico_disjoint_Ico_consecutive 0 a b
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab).symm
  rw [hunion, Finset.filter_union, Finset.prod_union]
  apply Finset.disjoint_filter_filter
  simpa [Nat.Ico_zero_eq_range] using hdisj

private theorem prod_Ico_eq_prod_nth {a b : ℕ} (hab : a ≤ b) :
    (∏ p ∈ (Finset.Ico a b).filter Nat.Prime, p) =
      ∏ j ∈ Finset.range (Nat.count Nat.Prime b - Nat.count Nat.Prime a),
        Nat.nth Nat.Prime (Nat.count Nat.Prime a + j) := by
  have hmul : pr (Nat.count Nat.Prime a) * (∏ p ∈ (Finset.Ico a b).filter Nat.Prime, p) =
      pr (Nat.count Nat.Prime a) *
        (∏ j ∈ Finset.range (Nat.count Nat.Prime b - Nat.count Nat.Prime a),
          Nat.nth Nat.Prime (Nat.count Nat.Prime a + j)) := by
    rw [pr_count_mul_Ico hab, ← pr_add,
      Nat.add_sub_of_le (Nat.count_monotone Nat.Prime hab)]
  exact Nat.eq_of_mul_eq_mul_left (pr_pos _) hmul

private theorem count_add_Ico {a b : ℕ} (hab : a ≤ b) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a + ((Finset.Ico a b).filter Nat.Prime).card := by
  rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
  have hdisj := Finset.Ico_disjoint_Ico_consecutive 0 a b
  have hunion : Finset.range b = Finset.range a ∪ Finset.Ico a b := by
    rw [← Nat.Ico_zero_eq_range, ← Nat.Ico_zero_eq_range]
    exact (Finset.Ico_union_Ico_eq_Ico (Nat.zero_le a) hab).symm
  rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint]
  apply Finset.disjoint_filter_filter
  simpa [Nat.Ico_zero_eq_range] using hdisj

private theorem lt_nth_count_succ (p : ℕ) :
    p < Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) := by
  by_contra hle
  push Not at hle
  have hlt : Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) < p + 1 := Nat.lt_succ_of_le hle
  have hcnt := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (Nat.count Nat.Prime (p + 1))
  have hmono : Nat.count Nat.Prime (Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) + 1) ≤
      Nat.count Nat.Prime (p + 1) := Nat.count_monotone Nat.Prime hlt
  rw [Nat.count_succ_eq_succ_count_iff.mpr (nth_prime_prime _), hcnt] at hmono
  omega

private theorem primorial_le_pow_count {d B : ℕ} (hd1 : 1 ≤ d) (hdB : d ≤ B) :
    primorial d ≤ d ^ Nat.count Nat.Prime (B + 1) := by
  unfold primorial
  calc ∏ p ∈ (Finset.range (d + 1)).filter Nat.Prime, p
      ≤ d ^ ((Finset.range (d + 1)).filter Nat.Prime).card := by
        apply Finset.prod_le_pow_card
        intro p hp
        have := (Finset.mem_filter.mp hp).1
        rw [Finset.mem_range] at this
        omega
    _ = d ^ Nat.count Nat.Prime (d + 1) := by rw [Nat.count_eq_card_filter_range]
    _ ≤ d ^ Nat.count Nat.Prime (B + 1) :=
        Nat.pow_le_pow_right hd1 (Nat.count_monotone Nat.Prime (by omega))

private theorem digit_zero_of_lt {N s i : ℕ} (hdvd : pr s ∣ N) (hi : i < s) :
    (N / pr i) % Nat.nth Nat.Prime i = 0 := by
  have hs : s = i + 1 + (s - (i + 1)) := by omega
  have hdvd' : pr (i + 1) ∣ N := by
    rw [hs, pr_add] at hdvd
    exact dvd_trans (dvd_mul_right _ _) hdvd
  rw [pr] at hdvd'
  rcases hdvd' with ⟨k, hk⟩
  rw [hk, mul_assoc, Nat.mul_div_cancel_left _ (pr_pos i), Nat.mul_mod_right]

private theorem digit_zero_of_ge {N t i : ℕ} (hlt : N < pr t) (hi : t ≤ i) :
    (N / pr i) % Nat.nth Nat.Prime i = 0 := by
  have hle : pr t ≤ pr i := pr_mono hi
  rw [Nat.div_eq_of_lt (lt_of_lt_of_le hlt hle), Nat.zero_mod]

private theorem nz_le_sub {N s t : ℕ} (hdvd : pr s ∣ N) (hlt : N < pr t) :
    nz N ≤ t - s := by
  unfold nz
  calc ((Finset.range (N + 1)).filter fun i => (N / pr i) % Nat.nth Nat.Prime i ≠ 0).card
      ≤ (Finset.Ico s t).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi ⊢
        refine ⟨?_, ?_⟩
        · by_contra hlt_s
          exact hi.2 (digit_zero_of_lt hdvd (by omega))
        · by_contra hge_t
          exact hi.2 (digit_zero_of_ge hlt (by omega))
    _ = t - s := Nat.card_Ico s t

private theorem nz_le_sub_one {N s t j : ℕ} (hdvd : pr s ∣ N) (hlt : N < pr t)
    (hjs : s ≤ j) (hjt : j < t) (hz : (N / pr j) % Nat.nth Nat.Prime j = 0) :
    nz N ≤ t - s - 1 := by
  unfold nz
  have hjmem : j ∈ Finset.Ico s t := Finset.mem_Ico.mpr ⟨hjs, hjt⟩
  calc ((Finset.range (N + 1)).filter fun i => (N / pr i) % Nat.nth Nat.Prime i ≠ 0).card
      ≤ ((Finset.Ico s t).erase j).card := by
        apply Finset.card_le_card
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ico] at hi ⊢
        refine ⟨?_, ?_, ?_⟩
        · rintro rfl; exact hi.2 hz
        · by_contra hlt_s
          exact hi.2 (digit_zero_of_lt hdvd (by omega))
        · by_contra hge_t
          exact hi.2 (digit_zero_of_ge hlt (by omega))
    _ = (Finset.Ico s t).card - 1 := Finset.card_erase_of_mem hjmem
    _ = t - s - 1 := by rw [Nat.card_Ico]

/-! ### Concrete prime-counting and digit checks -/

private theorem c_0_6 : countPrimesRange 0 6 13 0 = 3 := by decide
private theorem c_6_134 : countPrimesRange 6 134 13 0 = 29 := by decide
private theorem c_134_687 : countPrimesRange 134 687 13 0 = 92 := by decide
private theorem c_687_1201 : countPrimesRange 687 1201 13 0 = 72 := by decide
private theorem c_1201_1584 : countPrimesRange 1201 1584 13 0 = 54 := by decide
private theorem c_1584_1723 : countPrimesRange 1584 1723 13 0 = 18 := by decide
private theorem c_1723_1777 : countPrimesRange 1723 1777 13 0 = 6 := by decide
private theorem c_1777_1783 : countPrimesRange 1777 1783 13 0 = 1 := by decide
private theorem c_1783_2179 : countPrimesRange 1783 2179 13 0 = 51 := by decide
private theorem c_2179_2203 : countPrimesRange 2179 2203 13 0 = 1 := by decide
private theorem c_2203_2237 : countPrimesRange 2203 2237 13 0 = 4 := by decide
private theorem c_2237_2238 : countPrimesRange 2237 2238 13 0 = 1 := by decide
private theorem c_2238_2240 : countPrimesRange 2238 2240 13 0 = 1 := by decide
private theorem c_2240_3863 : countPrimesRange 2240 3863 13 0 = 202 := by decide
private theorem c_3863_3919 : countPrimesRange 3863 3919 13 0 = 7 := by decide
private theorem c_3919_4229 : countPrimesRange 3919 4229 13 0 = 36 := by decide
private theorem c_4229_4357 : countPrimesRange 4229 4357 13 0 = 16 := by decide
private theorem c_4357_4421 : countPrimesRange 4357 4421 13 0 = 6 := by decide
private theorem c_4421_4423 : countPrimesRange 4421 4423 13 0 = 1 := by decide
private theorem c_4423_4424 : countPrimesRange 4423 4424 13 0 = 1 := by decide

private theorem cnt_0 : Nat.count Nat.Prime 0 = 0 := by simp

private theorem cnt_6 : Nat.count Nat.Prime 6 = 3 := by
  have h := count_add_Ico (Nat.zero_le 6)
  rw [← countPrimesRange_eq_card (by omega), c_0_6, cnt_0] at h
  exact h

private theorem cnt_134 : Nat.count Nat.Prime 134 = 32 := by
  have h := count_add_Ico (by omega : 6 ≤ 134)
  rw [← countPrimesRange_eq_card (by omega), c_6_134, cnt_6] at h
  exact h

private theorem cnt_687 : Nat.count Nat.Prime 687 = 124 := by
  have h := count_add_Ico (by omega : 134 ≤ 687)
  rw [← countPrimesRange_eq_card (by omega), c_134_687, cnt_134] at h
  exact h

private theorem cnt_1201 : Nat.count Nat.Prime 1201 = 196 := by
  have h := count_add_Ico (by omega : 687 ≤ 1201)
  rw [← countPrimesRange_eq_card (by omega), c_687_1201, cnt_687] at h
  exact h

private theorem cnt_1584 : Nat.count Nat.Prime 1584 = 250 := by
  have h := count_add_Ico (by omega : 1201 ≤ 1584)
  rw [← countPrimesRange_eq_card (by omega), c_1201_1584, cnt_1201] at h
  exact h

private theorem cnt_1723 : Nat.count Nat.Prime 1723 = 268 := by
  have h := count_add_Ico (by omega : 1584 ≤ 1723)
  rw [← countPrimesRange_eq_card (by omega), c_1584_1723, cnt_1584] at h
  exact h

private theorem cnt_1777 : Nat.count Nat.Prime 1777 = 274 := by
  have h := count_add_Ico (by omega : 1723 ≤ 1777)
  rw [← countPrimesRange_eq_card (by omega), c_1723_1777, cnt_1723] at h
  exact h

private theorem cnt_1783 : Nat.count Nat.Prime 1783 = 275 := by
  have h := count_add_Ico (by omega : 1777 ≤ 1783)
  rw [← countPrimesRange_eq_card (by omega), c_1777_1783, cnt_1777] at h
  exact h

private theorem cnt_2179 : Nat.count Nat.Prime 2179 = 326 := by
  have h := count_add_Ico (by omega : 1783 ≤ 2179)
  rw [← countPrimesRange_eq_card (by omega), c_1783_2179, cnt_1783] at h
  exact h

private theorem cnt_2203 : Nat.count Nat.Prime 2203 = 327 := by
  have h := count_add_Ico (by omega : 2179 ≤ 2203)
  rw [← countPrimesRange_eq_card (by omega), c_2179_2203, cnt_2179] at h
  exact h

private theorem cnt_2237 : Nat.count Nat.Prime 2237 = 331 := by
  have h := count_add_Ico (by omega : 2203 ≤ 2237)
  rw [← countPrimesRange_eq_card (by omega), c_2203_2237, cnt_2203] at h
  exact h

private theorem cnt_2238 : Nat.count Nat.Prime 2238 = 332 := by
  have h := count_add_Ico (by omega : 2237 ≤ 2238)
  rw [← countPrimesRange_eq_card (by omega), c_2237_2238, cnt_2237] at h
  exact h

private theorem cnt_2240 : Nat.count Nat.Prime 2240 = 333 := by
  have h := count_add_Ico (by omega : 2238 ≤ 2240)
  rw [← countPrimesRange_eq_card (by omega), c_2238_2240, cnt_2238] at h
  exact h

private theorem cnt_3863 : Nat.count Nat.Prime 3863 = 535 := by
  have h := count_add_Ico (by omega : 2240 ≤ 3863)
  rw [← countPrimesRange_eq_card (by omega), c_2240_3863, cnt_2240] at h
  exact h

private theorem cnt_3919 : Nat.count Nat.Prime 3919 = 542 := by
  have h := count_add_Ico (by omega : 3863 ≤ 3919)
  rw [← countPrimesRange_eq_card (by omega), c_3863_3919, cnt_3863] at h
  exact h

private theorem cnt_4229 : Nat.count Nat.Prime 4229 = 578 := by
  have h := count_add_Ico (by omega : 3919 ≤ 4229)
  rw [← countPrimesRange_eq_card (by omega), c_3919_4229, cnt_3919] at h
  exact h

private theorem cnt_4357 : Nat.count Nat.Prime 4357 = 594 := by
  have h := count_add_Ico (by omega : 4229 ≤ 4357)
  rw [← countPrimesRange_eq_card (by omega), c_4229_4357, cnt_4229] at h
  exact h

private theorem cnt_4421 : Nat.count Nat.Prime 4421 = 600 := by
  have h := count_add_Ico (by omega : 4357 ≤ 4421)
  rw [← countPrimesRange_eq_card (by omega), c_4357_4421, cnt_4357] at h
  exact h

private theorem cnt_4423 : Nat.count Nat.Prime 4423 = 601 := by
  have h := count_add_Ico (by omega : 4421 ≤ 4423)
  rw [← countPrimesRange_eq_card (by omega), c_4421_4423, cnt_4421] at h
  exact h

private theorem cnt_4424 : Nat.count Nat.Prime 4424 = 602 := by
  have h := count_add_Ico (by omega : 4423 ≤ 4424)
  rw [← countPrimesRange_eq_card (by omega), c_4423_4424, cnt_4423] at h
  exact h

private theorem prime_2237 : Nat.Prime 2237 := (isPrimeFast_iff (by omega)).mp (by decide)
private theorem prime_2239 : Nat.Prime 2239 := (isPrimeFast_iff (by omega)).mp (by decide)
private theorem prime_3863 : Nat.Prime 3863 := (isPrimeFast_iff (by omega)).mp (by decide)
private theorem prime_4229 : Nat.Prime 4229 := (isPrimeFast_iff (by omega)).mp (by decide)

private theorem d_2239_sq :
    (allDigitsNonzero 2240 4424 13 0 (prodPrimesRange 0 2240 13 0)).1 = true := by decide

private theorem d_2237_sq_lt :
    prodPrimesRange 0 2238 13 0 < prodPrimesRange 2238 4421 13 0 := by decide

private theorem d_2237_sq_zero :
    (prodPrimesRange 0 2238 13 0 / prodPrimesRange 2238 3863 13 0) % 3863 = 0 := by decide

private theorem d_2237_2239_lt :
    prodPrimesRange 0 2238 13 0 < prodPrimesRange 2240 4423 13 0 := by decide

private theorem d_2237_2239_zero :
    (prodPrimesRange 0 2238 13 0 / prodPrimesRange 2240 4229 13 0) % 4229 = 0 := by decide

private theorem d_semi_1 : prodPrimesRange 0 1777 13 0 < prodPrimesRange 1723 3863 13 0 := by decide
private theorem d_semi_2 : prodPrimesRange 0 2179 13 0 < prodPrimesRange 1783 3919 13 0 := by decide
private theorem d_semi_3 : prodPrimesRange 0 2237 13 0 < prodPrimesRange 2203 4357 13 0 := by decide

private theorem d_comp_1 : 1583 ^ 250 * 6 < 1201 ^ 133 * 1201 ^ 134 := by decide
private theorem d_comp_2 : 2239 ^ 196 * 2239 ^ 196 ≤ 687 ^ 231 * 687 ^ 232 := by decide
private theorem d_comp_3 : 2239 ^ 248 ≤ 134 ^ 195 * 134 ^ 196 := by decide
private theorem d_comp_4 : 2239 ^ 64 ≤ 6 ^ 149 * 6 ^ 150 := by decide
private theorem d_comp_5 : 2239 ^ 6 ≤ 2 ^ 135 * 2 ^ 135 := by decide

/-! ### Four key bounds on `a` -/

private theorem primorial_2237 : primorial 2237 = pr 332 := by
  rw [primorial_eq_pr_count 2237, show (2237 : ℕ) + 1 = 2238 from rfl, cnt_2238]

private theorem primorial_2239 : primorial 2239 = pr 333 := by
  rw [primorial_eq_pr_count 2239, show (2239 : ℕ) + 1 = 2240 from rfl, cnt_2240]

private theorem a_eq_nz (n : ℕ) : a n = nz (infl n) := rfl

private theorem dvd_primorial {p : ℕ} (hp : p.Prime) : p ∣ primorial p := by
  unfold primorial
  exact Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_self p), hp⟩)

private theorem mem_filter_Ico_iff {u v x : ℕ} {P : ℕ → Prop} [DecidablePred P] :
    x ∈ (Finset.Ico u v).filter P ↔ (u ≤ x ∧ x < v) ∧ P x := by
  rw [Finset.mem_filter, Finset.mem_Ico]

private theorem card_filter_Ico_le_nz {u v N : ℕ}
    (h1 : ∀ p, u ≤ p → p < v → p.Prime → Nat.count Nat.Prime p < N + 1)
    (h2 : ∀ p, u ≤ p → p < v → p.Prime → (N / pr (Nat.count Nat.Prime p)) % p ≠ 0) :
    ((Finset.Ico u v).filter Nat.Prime).card ≤ nz N := by
  unfold nz
  refine Finset.card_le_card_of_injOn (Nat.count Nat.Prime) ?_ ?_
  · intro p hp
    rcases mem_filter_Ico_iff.mp (Finset.mem_coe.mp hp) with ⟨⟨hp_lo, hp_hi⟩, hpp⟩
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, Nat.nth_count hpp]
    exact ⟨h1 p hp_lo hp_hi hpp, h2 p hp_lo hp_hi hpp⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1' : p₁.Prime := (mem_filter_Ico_iff.mp (Finset.mem_coe.mp hp₁)).2
    have h2' : p₂.Prime := (mem_filter_Ico_iff.mp (Finset.mem_coe.mp hp₂)).2
    have := congrArg (Nat.nth Nat.Prime) heq
    rwa [Nat.nth_count h1', Nat.nth_count h2'] at this

private theorem a_2239_sq_ge : 269 ≤ a (2239 ^ 2) := by
  rw [a_eq_nz]
  have h2239_sq : 2239 ^ 2 = 2239 * 2239 := sq 2239
  have hinfl : infl (2239 ^ 2) = pr 333 * pr 333 := by
    rw [h2239_sq, infl_mul (by omega) (by omega), infl_prime prime_2239, primorial_2239]
  have hpr333_ge : 2239 ≤ pr 333 := by
    rw [← primorial_2239]
    exact Nat.le_of_dvd (primorial_pos 2239) (dvd_primorial prime_2239)
  have hScard : ((Finset.Ico 2240 4424).filter Nat.Prime).card = 269 := by
    have h := count_add_Ico (by omega : 2240 ≤ 4424)
    rw [cnt_4424, cnt_2240] at h
    omega
  rw [← hScard]
  apply card_filter_Ico_le_nz
  · intro p _ hp_hi _
    have hcnt_le : Nat.count Nat.Prime p ≤ p := by
      rw [Nat.count_eq_card_filter_range]
      calc ((Finset.range p).filter Nat.Prime).card
          ≤ (Finset.range p).card := Finset.card_filter_le _ _
        _ = p := Finset.card_range p
    have hsq_le : 4424 ≤ infl (2239 ^ 2) := by
      rw [hinfl]
      nlinarith
    omega
  · intro p hp_lo hp_hi hpp
    have hpr_p : pr (Nat.count Nat.Prime p) =
        pr 333 * ∏ q ∈ (Finset.Ico 2240 p).filter Nat.Prime, q := by
      rw [← cnt_2240]
      exact (pr_count_mul_Ico hp_lo).symm
    rw [hinfl, hpr_p, Nat.mul_div_mul_left _ _ (pr_pos 333)]
    have hprod333 : pr 333 = prodPrimesRange 0 2240 13 0 := by
      rw [prodPrimesRange_eq_prod (by omega), Nat.Ico_zero_eq_range,
        ← pr_count_eq_prod, cnt_2240]
    rw [hprod333]
    have hfilt_eq :
        (Finset.Ico 2240 p).filter Nat.Prime =
          (Finset.Ico 0 p).filter (fun n => 2240 ≤ n ∧ n < 4424 ∧ isPrimeFast n = true) := by
      ext q
      rw [mem_filter_Ico_iff, mem_filter_Ico_iff]
      constructor
      · rintro ⟨⟨hq1, hq2⟩, hqp⟩
        exact ⟨⟨Nat.zero_le q, hq2⟩, hq1, by omega, (isPrimeFast_iff (by omega)).mpr hqp⟩
      · rintro ⟨⟨_, hq2⟩, hq1, _, hqf⟩
        exact ⟨⟨hq1, hq2⟩, (isPrimeFast_iff (by omega)).mp hqf⟩
    rw [hfilt_eq]
    apply allDigitsNonzero_fst 2240 4424 13 0 (prodPrimesRange 0 2240 13 0) d_2239_sq p
    rw [mem_filter_Ico_iff]
    exact ⟨⟨Nat.zero_le p, by omega⟩, hp_lo, hp_hi, (isPrimeFast_iff (by omega)).mpr hpp⟩

private theorem mul_div_mul_mod {c x y m : ℕ} (hc : 0 < c) (h : (x / y) % m = 0) :
    (c * x / (c * y)) % m = 0 := by
  rw [Nat.mul_div_mul_left x y hc]
  exact h

private theorem a_2237_sq_le : a (2237 * 2237) ≤ 267 := by
  have hinfl : infl (2237 * 2237) = pr 332 * pr 332 := by
    rw [infl_mul (by omega) (by omega), infl_prime prime_2237, primorial_2237]
  have hdvd : pr 332 ∣ infl (2237 * 2237) := by rw [hinfl]; exact dvd_mul_right _ _
  have hlt : infl (2237 * 2237) < pr 600 := by
    have h1 := d_2237_sq_lt
    rw [prodPrimesRange_eq_prod (by omega), prodPrimesRange_eq_prod (by omega),
      Nat.Ico_zero_eq_range, ← pr_count_eq_prod, cnt_2238] at h1
    have hmul := Nat.mul_lt_mul_of_pos_left h1 (pr_pos 332)
    rw [← cnt_2238, pr_count_mul_Ico (by omega : 2238 ≤ 4421), cnt_4421, cnt_2238] at hmul
    rwa [hinfl]
  have hz : (infl (2237 * 2237) / pr 535) % Nat.nth Nat.Prime 535 = 0 := by
    have hnth : Nat.nth Nat.Prime 535 = 3863 := by
      rw [← cnt_3863]; exact Nat.nth_count prime_3863
    have hpr535 : pr 535 = pr 332 * prodPrimesRange 2238 3863 13 0 := by
      rw [prodPrimesRange_eq_prod (by omega), ← cnt_2238,
        pr_count_mul_Ico (by omega : 2238 ≤ 3863), cnt_3863]
    have hpr332 : pr 332 = prodPrimesRange 0 2238 13 0 := by
      rw [prodPrimesRange_eq_prod (by omega), Nat.Ico_zero_eq_range,
        ← pr_count_eq_prod, cnt_2238]
    rw [hinfl, hnth, hpr535]
    refine mul_div_mul_mod (pr_pos 332) ?_
    rw [hpr332]
    exact d_2237_sq_zero
  have hnz := nz_le_sub_one hdvd hlt (by omega) (by omega) hz
  rw [← a_eq_nz] at hnz
  omega

private theorem a_2237_2239_le : a (2237 * 2239) ≤ 267 := by
  have hinfl : infl (2237 * 2239) = pr 332 * pr 333 := by
    rw [infl_mul (by omega) (by omega), infl_prime prime_2237, infl_prime prime_2239,
      primorial_2237, primorial_2239]
  have hdvd : pr 333 ∣ infl (2237 * 2239) := by rw [hinfl]; exact dvd_mul_left _ _
  have hlt : infl (2237 * 2239) < pr 601 := by
    have h1 := d_2237_2239_lt
    rw [prodPrimesRange_eq_prod (by omega), prodPrimesRange_eq_prod (by omega),
      Nat.Ico_zero_eq_range, ← pr_count_eq_prod, cnt_2238] at h1
    have hmul := Nat.mul_lt_mul_of_pos_left h1 (pr_pos 333)
    rw [← cnt_2240, pr_count_mul_Ico (by omega : 2240 ≤ 4423), cnt_4423, cnt_2240] at hmul
    rw [hinfl, mul_comm (pr 332) (pr 333)]
    exact hmul
  have hz : (infl (2237 * 2239) / pr 578) % Nat.nth Nat.Prime 578 = 0 := by
    have hnth : Nat.nth Nat.Prime 578 = 4229 := by
      rw [← cnt_4229]; exact Nat.nth_count prime_4229
    have hpr578 : pr 578 = pr 333 * prodPrimesRange 2240 4229 13 0 := by
      rw [prodPrimesRange_eq_prod (by omega), ← cnt_2240,
        pr_count_mul_Ico (by omega : 2240 ≤ 4229), cnt_4229]
    have hpr332 : pr 332 = prodPrimesRange 0 2238 13 0 := by
      rw [prodPrimesRange_eq_prod (by omega), Nat.Ico_zero_eq_range,
        ← pr_count_eq_prod, cnt_2238]
    rw [hinfl, Nat.mul_comm (pr 332) (pr 333), hnth, hpr578]
    exact @mul_div_mul_mod (pr 333) (pr 332) (prodPrimesRange 2240 4229 13 0) 4229 (pr_pos 333) (by
      rw [hpr332]; exact d_2237_2239_zero)
  have hnz := nz_le_sub_one hdvd hlt (by omega) (by omega) hz
  rw [← a_eq_nz] at hnz
  omega

private theorem pow_le_prod_range {k c : ℕ} {f : ℕ → ℕ} (h : ∀ j < k, c ≤ f j) :
    c ^ k ≤ ∏ j ∈ Finset.range k, f j := by
  calc c ^ k = ∏ _j ∈ Finset.range k, c := by rw [Finset.prod_const, Finset.card_range]
    _ ≤ ∏ j ∈ Finset.range k, f j :=
      Finset.prod_le_prod' (fun j hj => h j (Finset.mem_range.mp hj))

private theorem prod_range_lt_pow {k c : ℕ} {f : ℕ → ℕ} (hk : 1 ≤ k)
    (h : ∀ j < k, f j < c) : ∏ j ∈ Finset.range k, f j < c ^ k := by
  induction k with
  | zero => omega
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    rcases eq_or_lt_of_le (Nat.zero_le m) with rfl | hm
    · simp only [Finset.prod_range_zero, pow_zero, one_mul]
      exact h 0 (by omega)
    · have h1 := ih (by omega) (fun j hj => h j (by omega))
      have h2 := h m (by omega)
      have hc : 0 < c := Nat.lt_of_le_of_lt (Nat.zero_le _) h2
      by_cases hf : f m = 0
      · rw [hf, mul_zero]; exact pow_pos hc (m + 1)
      · calc (∏ j ∈ Finset.range m, f j) * f m
            < c ^ m * f m := Nat.mul_lt_mul_of_pos_right h1 (by omega)
          _ ≤ c ^ m * c := Nat.mul_le_mul_left _ (le_of_lt h2)

private theorem prod_267_mono {r s : ℕ} (hrs : r ≤ s) :
    ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (r + j) ≤
      ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (s + j) := by
  apply Finset.prod_le_prod'
  intro j _
  exact nth_prime_strictMono.monotone (by omega)

private theorem pr_lt_prod_267_of_le {r s : ℕ} (hr : 1 ≤ r) (hr2 : r ≤ 331) (hrs : r ≤ s) :
    pr r < ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (s + j) := by
  refine lt_of_lt_of_le ?_ (prod_267_mono hrs)
  by_cases h267 : r ≤ 267
  · calc pr r
        = ∏ j ∈ Finset.range r, Nat.nth Nat.Prime j := pr_eq_prod_range r
      _ < (Nat.nth Nat.Prime r) ^ r :=
          prod_range_lt_pow hr (fun j hj => nth_prime_strictMono hj)
      _ ≤ (Nat.nth Nat.Prime r) ^ 267 :=
          Nat.pow_le_pow_right (nth_prime_prime r).pos h267
      _ ≤ ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (r + j) :=
          pow_le_prod_range (fun j _ => nth_prime_strictMono.monotone (by omega))
  · by_cases h274 : r ≤ 274
    · have hlt := d_semi_1
      rw [prodPrimesRange_eq_prod (by omega), prodPrimesRange_eq_prod (by omega),
        Nat.Ico_zero_eq_range, ← pr_count_eq_prod, cnt_1777,
        prod_Ico_eq_prod_nth (by omega : 1723 ≤ 3863), cnt_1723, cnt_3863] at hlt
      calc pr r ≤ pr 274 := pr_mono h274
        _ < ∏ j ∈ Finset.range (535 - 268), Nat.nth Nat.Prime (268 + j) := hlt
        _ ≤ ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (r + j) := prod_267_mono (by omega)
    · by_cases h326 : r ≤ 326
      · have hlt := d_semi_2
        rw [prodPrimesRange_eq_prod (by omega), prodPrimesRange_eq_prod (by omega),
          Nat.Ico_zero_eq_range, ← pr_count_eq_prod, cnt_2179,
          prod_Ico_eq_prod_nth (by omega : 1783 ≤ 3919), cnt_1783, cnt_3919] at hlt
        calc pr r ≤ pr 326 := pr_mono h326
          _ < ∏ j ∈ Finset.range (542 - 275), Nat.nth Nat.Prime (275 + j) := hlt
          _ ≤ ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (r + j) := prod_267_mono (by omega)
      · have hlt := d_semi_3
        rw [prodPrimesRange_eq_prod (by omega), prodPrimesRange_eq_prod (by omega),
          Nat.Ico_zero_eq_range, ← pr_count_eq_prod, cnt_2237,
          prod_Ico_eq_prod_nth (by omega : 2203 ≤ 4357), cnt_2203, cnt_4357] at hlt
        calc pr r ≤ pr 331 := pr_mono hr2
          _ < ∏ j ∈ Finset.range (594 - 327), Nat.nth Nat.Prime (327 + j) := hlt
          _ ≤ ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (r + j) := prod_267_mono (by omega)

private theorem composite_regime {m q A B C : ℕ} (hm0 : m ≠ 0) (hqA : A ≤ q) (hqB : q ≤ B)
    (hmq : m * q < 2239 ^ 2)
    (hmax : ∀ d, d.Prime → d ∣ m → d ≤ q)
    (hcnt : Nat.count Nat.Prime (B + 1) = C)
    (hC : 0 < C)
    (hpow : 2239 ^ (2 * C) ≤ A ^ (267 + C)) :
    infl m < q ^ 267 := by
  have hApos : 0 < A := by
    by_contra h0
    have hA0 : A = 0 := by omega
    rw [hA0, zero_pow (by omega)] at hpow
    have : 0 < 2239 ^ (2 * C) := pow_pos (by omega) _
    omega
  have hqpos : 0 < q := by omega
  have hinfl_le : infl m ≤ m ^ C := by
    apply infl_le_pow hm0
    intro d hd hdm
    have hdq : d ≤ B := le_trans (hmax d hd hdm) hqB
    rw [← hcnt]
    exact primorial_le_pow_count hd.one_le hdq
  have hm_lt : m ^ C < q ^ 267 := by
    have h1 : (m * q) ^ C < (2239 ^ 2) ^ C := Nat.pow_lt_pow_left hmq (by omega)
    have h2 : m ^ C * q ^ C < q ^ 267 * q ^ C := by
      calc m ^ C * q ^ C = (m * q) ^ C := (mul_pow m q C).symm
        _ < (2239 ^ 2) ^ C := h1
        _ = 2239 ^ (2 * C) := by rw [← pow_mul]
        _ ≤ A ^ (267 + C) := hpow
        _ ≤ q ^ (267 + C) := Nat.pow_le_pow_left hqA _
        _ = q ^ 267 * q ^ C := pow_add q 267 C
    exact lt_of_mul_lt_mul_right h2 (Nat.zero_le _)
  exact lt_of_le_of_lt hinfl_le hm_lt

private theorem a_lt_2239_sq {k : ℕ} (hk1 : 1 ≤ k) (hkl : k < 2239 ^ 2) : a k ≤ 267 := by
  by_cases hk_one : k = 1
  · subst hk_one
    have h1 : infl 1 = 1 := infl_one
    have hlt : infl 1 < pr 1 := by
      rw [h1, pr, pr, one_mul]
      exact (nth_prime_prime 0).one_lt
    have hnz := nz_le_sub (by rw [pr]; exact one_dvd _ : pr 0 ∣ infl 1) hlt
    rw [← a_eq_nz] at hnz
    omega
  · have hk2 : 2 ≤ k := by omega
    have hne : (k.primeFactors).Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
    let p := k.primeFactors.max' hne
    have hpmem : p ∈ k.primeFactors := Finset.max'_mem _ hne
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hpmem
    have hp2 : 2 ≤ p := hp.two_le
    have hpk : p ∣ k := Nat.dvd_of_mem_primeFactors hpmem
    have hpmax : ∀ d, d.Prime → d ∣ k → d ≤ p := by
      intro d hd hdk
      exact Finset.le_max' _ d (Nat.mem_primeFactors.mpr ⟨hd, hdk, by omega⟩)
    let m := k / p
    have hkm : k = m * p := (Nat.div_mul_cancel hpk).symm
    have hm0 : m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hkm
      omega
    let s := Nat.count Nat.Prime (p + 1)
    have hs1 : 1 ≤ s := by
      have hcnt3 : Nat.count Nat.Prime 3 = 1 := by decide
      have hmono : Nat.count Nat.Prime 3 ≤ Nat.count Nat.Prime (p + 1) :=
        Nat.count_monotone Nat.Prime (by omega)
      omega
    have hinfl_k : infl k = infl m * pr s := by
      rw [hkm, infl_mul hm0 hp.ne_zero, infl_prime hp, primorial_eq_pr_count]
    have hdvd_s : pr s ∣ infl k := by rw [hinfl_k]; exact dvd_mul_left _ _
    by_cases hm1 : m = 1
    · have hinfl_s : infl k = pr s := by rw [hinfl_k, hm1, infl_one, one_mul]
      have hlt : infl k < pr (s + 1) := by
        rw [hinfl_s, pr]
        exact lt_mul_of_one_lt_right (pr_pos s) (nth_prime_prime s).one_lt
      have hnz := nz_le_sub hdvd_s hlt
      rw [← a_eq_nz] at hnz
      omega
    · have hm2 : 2 ≤ m := by
        have hmpos : 1 ≤ m := Nat.pos_of_ne_zero hm0
        omega
      by_cases hmp : m.Prime
      · have hm_le_p : m ≤ p := hpmax m hmp (by rw [hkm]; exact dvd_mul_right _ _)
        by_cases hm_lt : m < 2237
        · let r := Nat.count Nat.Prime (m + 1)
          have hr1 : 1 ≤ r := by
            have hcnt3 : Nat.count Nat.Prime 3 = 1 := by decide
            have hmono := Nat.count_monotone Nat.Prime (by omega : 3 ≤ m + 1)
            omega
          have hr331 : r ≤ 331 := by
            rw [← cnt_2237]
            exact Nat.count_monotone Nat.Prime (by omega : m + 1 ≤ 2237)
          have hrs : r ≤ s := Nat.count_monotone Nat.Prime (by omega : m + 1 ≤ p + 1)
          have hinfl_m : infl m = pr r := by rw [infl_prime hmp, primorial_eq_pr_count]
          have hlt_prod := pr_lt_prod_267_of_le hr1 hr331 hrs
          have hlt_pr : infl k < pr (s + 267) := by
            rw [hinfl_k, hinfl_m, pr_add, mul_comm (pr r) (pr s)]
            exact Nat.mul_lt_mul_of_pos_left hlt_prod (pr_pos s)
          have hnz := nz_le_sub hdvd_s hlt_pr
          rw [← a_eq_nz] at hnz
          omega
        · have hm_lt_2239 : m < 2239 := by
            by_contra hge
            push Not at hge
            have : 2239 ^ 2 ≤ m * p := by nlinarith
            omega
          have hm_2237 : m = 2237 := by
            have h2238 : ¬ Nat.Prime 2238 := fun h => by
              have := h.eq_one_or_self_of_dvd 2 (by omega); omega
            rcases (by omega : m = 2237 ∨ m = 2238) with hm_eq | hm_eq
            · exact hm_eq
            · rw [hm_eq] at hmp; exact False.elim (h2238 hmp)
          have hp_le_2241 : p ≤ 2241 := by nlinarith
          have hp_cases : p = 2237 ∨ p = 2239 := by
            have h2238 : ¬ Nat.Prime 2238 := fun h => by
              have := h.eq_one_or_self_of_dvd 2 (by omega); omega
            have h2240 : ¬ Nat.Prime 2240 := fun h => by
              have := h.eq_one_or_self_of_dvd 2 (by omega); omega
            have h2241 : ¬ Nat.Prime 2241 := fun h => by
              have := h.eq_one_or_self_of_dvd 3 (by omega); omega
            have hp_ge : 2237 ≤ p := by rw [← hm_2237]; exact hm_le_p
            rcases (by omega : p = 2237 ∨ p = 2238 ∨ p = 2239 ∨ p = 2240 ∨ p = 2241) with
              hp_eq | hp_eq | hp_eq | hp_eq | hp_eq
            · exact Or.inl hp_eq
            · rw [hp_eq] at hp; exact False.elim (h2238 hp)
            · exact Or.inr hp_eq
            · rw [hp_eq] at hp; exact False.elim (h2240 hp)
            · rw [hp_eq] at hp; exact False.elim (h2241 hp)
          rcases hp_cases with hp_eq | hp_eq
          · rw [hkm, hm_2237, hp_eq]; exact a_2237_sq_le
          · rw [hkm, hm_2237, hp_eq]; exact a_2237_2239_le
      · have hne_m : (m.primeFactors).Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
        let q := m.primeFactors.max' hne_m
        have hqmem : q ∈ m.primeFactors := Finset.max'_mem _ hne_m
        have hq : q.Prime := Nat.prime_of_mem_primeFactors hqmem
        have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hqmem
        have hqmax : ∀ d, d.Prime → d ∣ m → d ≤ q := by
          intro d hd hdm
          exact Finset.le_max' _ d (Nat.mem_primeFactors.mpr ⟨hd, hdm, hm0⟩)
        have hqp : q ≤ p := hpmax q hq (dvd_trans hqm (by rw [hkm]; exact dvd_mul_right _ _))
        let r := m / q
        have hmr : m = q * r := (Nat.mul_div_cancel' hqm).symm
        have hr0 : r ≠ 0 := by
          intro h0
          rw [hmr, h0, mul_zero] at hkm
          omega
        have hr1 : r ≠ 1 := by
          intro h1
          rw [hmr, h1, mul_one] at hmp
          exact hmp hq
        have hr2 : 2 ≤ r := by
          have hrpos : 1 ≤ r := Nat.pos_of_ne_zero hr0
          omega
        have hmq_lt : m * q < 2239 ^ 2 := by
          have : m * q ≤ m * p := Nat.mul_le_mul_left m hqp
          omega
        have hq_le_1583 : q ≤ 1583 := by
          have h2q2 : 2 * q ^ 2 ≤ m * q := by nlinarith
          nlinarith
        have hq_pow_le : q ^ 267 ≤ ∏ j ∈ Finset.range 267, Nat.nth Nat.Prime (s + j) :=
          pow_le_prod_range (fun j _ => by
            have hlt_s : p < Nat.nth Nat.Prime s := lt_nth_count_succ p
            have hle_j : Nat.nth Nat.Prime s ≤ Nat.nth Nat.Prime (s + j) :=
              nth_prime_strictMono.monotone (by omega)
            omega)
        have hinfl_m_lt : infl m < q ^ 267 := by
          by_cases h1201 : 1201 ≤ q
          · have hr3 : r ≤ 3 := by
              have : r * 1201 ^ 2 ≤ m * q := by nlinarith
              nlinarith
            have hinfl_r : infl r ≤ 6 := by
              rcases (by omega : r = 2 ∨ r = 3) with hr_eq | hr_eq
              · rw [hr_eq, infl_prime (by decide)]; decide
              · rw [hr_eq, infl_prime (by decide)]; decide
            have hprim_q : primorial q ≤ 1583 ^ 250 := by
              calc primorial q
                  ≤ q ^ Nat.count Nat.Prime (1583 + 1) := primorial_le_pow_count hq.one_le hq_le_1583
                _ = q ^ 250 := by rw [cnt_1584]
                _ ≤ 1583 ^ 250 := Nat.pow_le_pow_left hq_le_1583 _
            calc infl m
                = primorial q * infl r := by
                    rw [hmr, infl_mul hq.ne_zero hr0, infl_prime hq]
              _ ≤ 1583 ^ 250 * 6 := Nat.mul_le_mul hprim_q hinfl_r
              _ < 1201 ^ 133 * 1201 ^ 134 := d_comp_1
              _ = 1201 ^ 267 := by rw [← pow_add]
              _ ≤ q ^ 267 := Nat.pow_le_pow_left h1201 _
          · by_cases h687 : 687 ≤ q
            · exact composite_regime hm0 h687 (by omega) hmq_lt hqmax cnt_1201 (by omega)
                (by rw [show 2 * 196 = 196 + 196 from rfl, pow_add,
                  show 267 + 196 = 231 + 232 from rfl, pow_add]; exact d_comp_2)
            · by_cases h134 : 134 ≤ q
              · exact composite_regime hm0 h134 (by omega) hmq_lt hqmax cnt_687 (by omega)
                  (by rw [show 2 * 124 = 248 from rfl,
                    show 267 + 124 = 195 + 196 from rfl, pow_add]; exact d_comp_3)
              · by_cases h6 : 6 ≤ q
                · exact composite_regime hm0 h6 (by omega) hmq_lt hqmax cnt_134 (by omega)
                    (by rw [show 2 * 32 = 64 from rfl,
                      show 267 + 32 = 149 + 150 from rfl, pow_add]; exact d_comp_4)
                · exact composite_regime hm0 hq.two_le (by omega) hmq_lt hqmax cnt_6 (by omega)
                    (by rw [show 2 * 3 = 6 from rfl,
                      show 267 + 3 = 135 + 135 from rfl, pow_add]; exact d_comp_5)
        have hlt_pr : infl k < pr (s + 267) := by
          rw [hinfl_k, pr_add, mul_comm (infl m) (pr s)]
          exact Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le hinfl_m_lt hq_pow_le) (pr_pos s)
        have hnz := nz_le_sub hdvd_s hlt_pr
        rw [← a_eq_nz] at hnz
        omega

end OMA.S_oeis_a329051.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a329051.main) := by
  intro h
  obtain ⟨n, hn1, han, hmin⟩ := h 268 (by omega)
  have hge := OMA.S_oeis_a329051.Disproof.a_2239_sq_ge
  have hlt : n < 2239 ^ 2 := by
    by_contra hnot
    push Not at hnot
    rcases eq_or_lt_of_le hnot with rfl | hgt
    · omega
    · have := hmin (2239 ^ 2) (by norm_num) hgt
      omega
  have := OMA.S_oeis_a329051.Disproof.a_lt_2239_sq hn1 hlt
  omega
