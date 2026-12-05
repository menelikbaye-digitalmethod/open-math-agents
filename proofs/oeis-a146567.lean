import OMAStatements.S_oeis_a146567

open OMA.S_oeis_a146567 Finset

private theorem cube_step (p e : ℕ) (hp : 2 ≤ p) (he : 3 ≤ e) :
    (e + 2)^3 ≤ p * (e + 1)^3 := by
  have hx : 4 * (e + 2) ≤ 5 * (e + 1) := by omega
  have h1 : 64 * (e + 2)^3 ≤ 125 * (e + 1)^3 := by
    simpa only [mul_pow, show (4 : ℕ)^3 = 64 by decide, show (5 : ℕ)^3 = 125 by decide]
      using Nat.pow_le_pow_left hx 3
  have h2 : 125 * (e + 1)^3 ≤ 64 * (p * (e + 1)^3) := by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  exact Nat.le_of_mul_le_mul_left (h1.trans h2) (by decide)

private theorem cube_bound_from (p u v : ℕ) (hp : 2 ≤ p)
    (base : ∀ e ≤ 3, u * (e + 1)^3 ≤ v * p^e) :
    ∀ e, u * (e + 1)^3 ≤ v * p^e := by
  intro e
  induction e with
  | zero => exact base 0 (by decide)
  | succ e ih =>
    by_cases he : e < 3
    · exact base _ (by omega)
    · calc
        u * (e + 1 + 1)^3 ≤ u * (p * (e + 1)^3) :=
          Nat.mul_le_mul_left _ (cube_step p e hp (by omega))
        _ = p * (u * (e + 1)^3) := by ring
        _ ≤ p * (v * p^e) := Nat.mul_le_mul_left _ ih
        _ = v * p^(e + 1) := by rw [pow_succ]; ring

private def lowerWeight (p : ℕ) : ℕ :=
  if p = 5 then 5 else if p = 7 then 7 else 1

private def upperWeight (p : ℕ) : ℕ :=
  if p = 2 then 8 else if p = 3 then 3 else if p = 5 ∨ p = 7 then 8 else 1

private theorem local_bound (p e : ℕ) (hp : p.Prime) :
    lowerWeight p * (e + 1)^3 ≤ upperWeight p * p^e := by
  by_cases h : 8 ≤ p
  · have b : (e + 1)^3 ≤ 8^e := by
      simpa using cube_bound_from 8 1 1 (by decide)
        (by intro k hk; interval_cases k <;> decide) e
    have h2 : 8^e ≤ p^e := Nat.pow_le_pow_left h _
    simpa [lowerWeight, upperWeight, show p ≠ 2 by omega, show p ≠ 3 by omega,
      show p ≠ 5 by omega, show p ≠ 7 by omega] using b.trans h2
  · interval_cases p
    all_goals first
      | exact False.elim ((by decide : ¬ Nat.Prime _) hp)
      | apply cube_bound_from <;> decide

private def small : Finset ℕ := {2, 3, 5, 7}

private theorem extend_product (n : ℕ) (f : ℕ → ℕ)
    (hf : ∀ p, n.factorization p = 0 → f p = 1) :
    ∏ p ∈ n.primeFactors ∪ small, f p = ∏ p ∈ n.primeFactors, f p := by
  symm
  apply Finset.prod_subset Finset.subset_union_left
  intro p _ hp
  apply hf
  simpa only [← Nat.support_factorization, Finsupp.notMem_support_iff] using hp

private theorem lower_product (n : ℕ) : ∏ p ∈ n.primeFactors ∪ small, lowerWeight p = 35 := by
  suffices h : (∏ p ∈ small, lowerWeight p) = ∏ p ∈ n.primeFactors ∪ small, lowerWeight p by
    rw [← h]
    decide
  apply Finset.prod_subset Finset.subset_union_right
  intro p _ hp
  simp [small] at hp
  simp [lowerWeight, hp.2.2.1, hp.2.2.2]

private theorem upper_product (n : ℕ) : ∏ p ∈ n.primeFactors ∪ small, upperWeight p = 1536 := by
  suffices h : (∏ p ∈ small, upperWeight p) = ∏ p ∈ n.primeFactors ∪ small, upperWeight p by
    rw [← h]
    decide
  apply Finset.prod_subset Finset.subset_union_right
  intro p _ hp
  simp [small] at hp
  simp [upperWeight, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2]

private theorem divisor_cube {n : ℕ} (hn : n ≠ 0) : n.divisors.card^3 ≤ 44*n := by
  have prod_bound : (∏ p ∈ n.primeFactors ∪ small, lowerWeight p * (n.factorization p + 1)^3)
      ≤ ∏ p ∈ n.primeFactors ∪ small, upperWeight p * p^(n.factorization p) := by
    apply Finset.prod_le_prod'
    intro p hp
    apply local_bound
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · simp [small] at h
      rcases h with rfl | rfl | rfl | rfl <;> decide
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, lower_product, upper_product,
    extend_product n (fun p => (n.factorization p + 1)^3) (by intro p hp; simp [hp]),
    extend_product n (fun p => p^(n.factorization p)) (by intro p hp; simp [hp]),
    Finset.prod_pow, ← Nat.card_divisors hn] at prod_bound
  have factors : (∏ p ∈ n.primeFactors, p^(n.factorization p)) = n := by
    simpa [Finsupp.prod] using Nat.prod_factorization_pow_eq_self hn
  rw [factors] at prod_bound
  omega

private theorem term_bound {n : ℕ} (h : IsTerm n) : n ≤ 1936 := by
  let s := n.divisors.card
  obtain ⟨hpos, hd⟩ := h
  change (n+s) ∣ n*s at hd
  have hd2 : (n+s) ∣ s*s := by
    have hm : (n+s) ∣ n*s + s*s := by
      rw [← add_mul]
      exact dvd_mul_right _ _
    exact (Nat.dvd_add_iff_right hd).mpr hm
  have hs : 0 < s := by
    dsimp [s]
    exact Finset.card_pos.mpr ⟨n, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
  have ha : n ≤ s^2 := by
    have h1 := Nat.le_of_dvd (by positivity : 0 < s*s) hd2
    simpa [pow_two] using (Nat.le_add_right n s).trans h1
  have hb : s^3 ≤ 44*n := divisor_cube (by omega)
  have h1 := Nat.pow_le_pow_left ha 3
  have h2 := Nat.pow_le_pow_left hb 2
  rw [← pow_mul, show 2*3=6 by decide] at h1
  rw [← pow_mul, show 3*2=6 by decide, mul_pow, show (44:ℕ)^2=1936 by decide] at h2
  have h3 : n * n^2 ≤ 1936 * n^2 := by simpa [pow_succ'] using h1.trans h2
  exact Nat.le_of_mul_le_mul_right h3 (by positivity)

private def shortDivisors (n : ℕ) : Finset ℕ :=
  (Finset.range (n.sqrt + 1)).filter (fun d => 0 < d ∧ d ∣ n)

private def fastCount (n : ℕ) : ℕ :=
  (shortDivisors n).card + ((shortDivisors n).filter (fun d => n.sqrt < n / d)).card

private theorem short_eq {n : ℕ} (hn : n ≠ 0) :
    shortDivisors n = n.divisors.filter (fun d => d ≤ n.sqrt) := by
  ext d
  simp only [shortDivisors, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
    Nat.mem_divisors]
  constructor
  · rintro ⟨h1, _, h2⟩
    exact ⟨⟨h2,hn⟩,h1⟩
  · rintro ⟨hd, hle⟩
    refine ⟨hle, ?_, hd.1⟩
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at hd)

private theorem complement {n d : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    (n / d) ∣ n ∧ n / (n / d) = d := by
  obtain ⟨k,rfl⟩ := hd
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
  rw [Nat.mul_div_cancel_left k hd0, Nat.mul_div_cancel d hk0]
  exact ⟨dvd_mul_left _ _, rfl⟩

private theorem fast_eq {n : ℕ} (hn : n ≠ 0) :
    fastCount n = n.divisors.card := by
  have card_split := Finset.card_filter_add_card_filter_not
    (s := n.divisors) (fun d => d ≤ n.sqrt)
  rw [← short_eq hn] at card_split
  unfold fastCount
  rw [← card_split]
  congr 1
  refine Finset.card_bij' (fun d _ => n/d) (fun d _ => n/d) ?_ ?_ ?_ ?_
  · intro d h
    have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp (by simpa only [short_eq hn]
      using (Finset.mem_filter.mp h).1)).1).1
    obtain ⟨hcomp, _⟩ := complement hn hd
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hcomp, hn⟩, by
      have := (Finset.mem_filter.mp h).2
      omega⟩
  · intro d h
    have hd := (Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1
    have hlarge := (Finset.mem_filter.mp h).2
    obtain ⟨hcomp, hinv⟩ := complement hn hd
    have hle : n/d ≤ n.sqrt := by
      rcases Nat.le_sqrt_of_eq_mul (Nat.div_mul_cancel hd).symm with he | he
      · exact he
      · contradiction
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [short_eq hn]
      exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hcomp, hn⟩, hle⟩
    · rw [hinv]
      omega
  · intro d h
    have hmem : d ∈ n.divisors.filter (fun d => d ≤ n.sqrt) := by
      simpa only [short_eq hn] using (Finset.mem_filter.mp h).1
    exact (complement hn (Nat.mem_divisors.mp (Finset.mem_filter.mp hmem).1).1).2
  · intro d h
    exact (complement hn (Nat.mem_divisors.mp (Finset.mem_filter.mp h).1).1).2

private def predicate (n : ℕ) : Prop :=
  (0 < n ∧ (n + fastCount n) ∣ n * fastCount n) ↔
  n = 2 ∨ n = 12 ∨ n = 24 ∨ n = 56 ∨ n = 60 ∨ n = 132 ∨ n = 1260

private instance (n : ℕ) : Decidable (predicate n) := by
  unfold predicate
  infer_instance

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band0 : ∀ n : Fin 128, predicate (n.val + 0) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band1 : ∀ n : Fin 128, predicate (n.val + 128) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band2 : ∀ n : Fin 128, predicate (n.val + 256) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band3 : ∀ n : Fin 128, predicate (n.val + 384) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band4 : ∀ n : Fin 128, predicate (n.val + 512) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band5 : ∀ n : Fin 128, predicate (n.val + 640) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band6 : ∀ n : Fin 128, predicate (n.val + 768) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band7 : ∀ n : Fin 128, predicate (n.val + 896) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band8 : ∀ n : Fin 128, predicate (n.val + 1024) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band9 : ∀ n : Fin 128, predicate (n.val + 1152) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band10 : ∀ n : Fin 128, predicate (n.val + 1280) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band11 : ∀ n : Fin 128, predicate (n.val + 1408) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band12 : ∀ n : Fin 128, predicate (n.val + 1536) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band13 : ∀ n : Fin 128, predicate (n.val + 1664) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band14 : ∀ n : Fin 128, predicate (n.val + 1792) := by decide +kernel

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem band15 : ∀ n : Fin 128, predicate (n.val + 1920) := by decide +kernel

private theorem finite_check (n : ℕ) (hn : n ≤ 1936) : predicate n := by
  let r : Fin 128 := ⟨n % 128, by omega⟩
  have h (q : ℕ) (hq : q < 16) : predicate (r.val + 128 * q) := by
    interval_cases q
    · exact band0 r
    · exact band1 r
    · exact band2 r
    · exact band3 r
    · exact band4 r
    · exact band5 r
    · exact band6 r
    · exact band7 r
    · exact band8 r
    · exact band9 r
    · exact band10 r
    · exact band11 r
    · exact band12 r
    · exact band13 r
    · exact band14 r
    · exact band15 r
  have hb := h (n / 128) (by omega)
  have he : r.val + 128 * (n / 128) = n := by dsimp [r]; omega
  simpa only [he] using hb

private theorem classify_bounded_terms (n : ℕ) (hn : n ≤ 1936) :
    IsTerm n ↔ n ∈ ({2, 12, 24, 56, 60, 132, 1260} : Set ℕ) := by
  by_cases hz : n=0
  · subst n
    simp [IsTerm]
  have h := finite_check n hn
  have he : fastCount n = n.divisors.card := fast_eq hz
  simpa [predicate, IsTerm, he] using h

theorem OMA.solution : type_of% @OMA.S_oeis_a146567.main := by
  ext n
  constructor
  · intro h
    exact (classify_bounded_terms n (term_bound h)).mp h
  · intro h
    have hb : n ≤ 1936 := by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
      omega
    exact (classify_bounded_terms n hb).mpr h