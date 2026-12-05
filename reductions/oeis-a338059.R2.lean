import OMAStatements.S_oeis_a338059

-- Reduction oeis-a338059.R2 of A338059: The Enots Wolley sequence A336957 with the missing prime powers interpolated.
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a338059_R2

open OMA.S_oeis_a338059

/-- H1: every prime divides infinitely many terms of A336957 (stated as Theorem 6 in the
Shannon-Sloane analysis of the Enots Wolley sequence; also Lemma 4.1 of arXiv 2609.18054). -/
def H1 : Prop := ∀ p : ℕ, p.Prime → ∀ N : ℕ, ∃ n, N ≤ n ∧ p ∣ W n

/-- H2: every number with at least two distinct prime factors occurs in A336957 (the Enots Wolley
appearance conjecture; claimed as Theorem 1.1 of N. M. Nichols, arXiv 2609.18054). Everything
else in the A338059 permutation statement (well-definedness of the greedy table, injectivity,
insertion of every prime power) is proved below. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → ¬ IsPrimePow m → ∃ n, 1 ≤ n ∧ W n = m

/-! ## Part A: the Enots Wolley table is well defined -/

theorem A_wtab_succ (n : ℕ) : ∃ x, wtab (n + 1) = wtab n ++ [x] := by
  rcases n with _ | _ | n
  · exact ⟨1, rfl⟩
  · exact ⟨2, rfl⟩
  · exact ⟨_, by rw [wtab]⟩

theorem wtab_length (n : ℕ) : (wtab n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨x, hx⟩ := A_wtab_succ n
    rw [hx, List.length_append, ih]
    rfl

theorem A_getD_stable (n i k : ℕ) (h : i < n) :
    (wtab (n + k)).getD i 0 = (wtab n).getD i 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    obtain ⟨x, hx⟩ := A_wtab_succ (n + k)
    rw [← Nat.add_assoc, hx, List.getD_append _ _ _ _ (by rw [wtab_length]; omega), ih]

theorem wtab_getD (n i : ℕ) (h : i < n) : (wtab n).getD i 0 = W (i + 1) := by
  have := A_getD_stable (i + 1) i (n - (i + 1)) (by omega)
  rw [show i + 1 + (n - (i + 1)) = n by omega] at this
  rw [this]
  rfl

theorem W_one : W 1 = 1 := rfl

theorem W_two : W 2 = 2 := rfl

theorem A_W_succ3 (n : ℕ) : W (n + 3) = sInf {m : ℕ | 1 ≤ m ∧ m ∉ wtab (n + 2) ∧
    1 < Nat.gcd m (W (n + 2)) ∧ Nat.gcd m (W (n + 1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n + 2)).primeFactors} := by
  rw [W, wtab, List.getD_append_right _ _ _ _ (by rw [wtab_length]; omega)]
  rw [wtab_length, wtab_getD (n + 2) (n + 1) (by omega), wtab_getD (n + 2) n (by omega)]
  simp

theorem A_mem_S (n : ℕ) (h1 : 1 ≤ W (n + 1)) (h2 : 1 ≤ W (n + 2)) (p : ℕ) (hp : p.Prime)
    (hpd : p ∣ W (n + 2)) (hpn : ¬ p ∣ W (n + 1)) :
    1 ≤ W (n + 3) ∧ W (n + 3) ∉ wtab (n + 2) ∧
    1 < Nat.gcd (W (n + 3)) (W (n + 2)) ∧ Nat.gcd (W (n + 3)) (W (n + 1)) = 1 ∧
    ¬ (W (n + 3)).primeFactors ⊆ (W (n + 2)).primeFactors := by
  rw [A_W_succ3]
  refine Nat.sInf_mem (s := {m : ℕ | 1 ≤ m ∧ m ∉ wtab (n + 2) ∧
    1 < Nat.gcd m (W (n + 2)) ∧ Nat.gcd m (W (n + 1)) = 1 ∧
    ¬ m.primeFactors ⊆ (W (n + 2)).primeFactors}) ?_
  obtain ⟨r, hr, hrp⟩ :=
    Nat.exists_infinite_primes ((wtab (n + 2)).sum + W (n + 2) + W (n + 1) + p + 1)
  have hp2 := hp.two_le
  have hr2 := hrp.two_le
  have hrn1 : ¬ r ∣ W (n + 1) := fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega
  have hrn2 : ¬ r ∣ W (n + 2) := fun hd => by
    have := Nat.le_of_dvd (by omega) hd; omega
  refine ⟨p * r, ?_, ?_, ?_, ?_, ?_⟩
  · have := Nat.mul_pos (by omega : 0 < p) (by omega : 0 < r)
    exact this
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have : r ≤ p * r := Nat.le_mul_of_pos_left r (by omega)
    omega
  · have hd : p ∣ Nat.gcd (p * r) (W (n + 2)) := Nat.dvd_gcd (dvd_mul_right p r) hpd
    have := Nat.le_of_dvd (Nat.gcd_pos_of_pos_right _ (by omega)) hd
    omega
  · have c1 : Nat.Coprime p (W (n + 1)) := (Nat.Prime.coprime_iff_not_dvd hp).2 hpn
    have c2 : Nat.Coprime r (W (n + 1)) := (Nat.Prime.coprime_iff_not_dvd hrp).2 hrn1
    exact Nat.Coprime.mul_left c1 c2
  · intro hsub
    have hmem : r ∈ (p * r).primeFactors :=
      Nat.mem_primeFactors.2 ⟨hrp, dvd_mul_left r p, by positivity⟩
    have := hsub hmem
    rw [Nat.mem_primeFactors] at this
    exact hrn2 this.2.1

theorem A_key (n : ℕ) : 1 ≤ W (n + 1) ∧ 1 ≤ W (n + 2) ∧
    ∃ p, p.Prime ∧ p ∣ W (n + 2) ∧ ¬ p ∣ W (n + 1) := by
  induction n with
  | zero =>
    refine ⟨by rw [W_one], by rw [W_two]; omega, 2, Nat.prime_two, by rw [W_two], ?_⟩
    rw [W_one]; omega
  | succ n ih =>
    obtain ⟨h1, h2, p, hp, hpd, hpn⟩ := ih
    obtain ⟨m1, -, -, -, m5⟩ := A_mem_S n h1 h2 p hp hpd hpn
    refine ⟨h2, m1, ?_⟩
    obtain ⟨q, hq1, hq2⟩ := Finset.not_subset.1 m5
    rw [Nat.mem_primeFactors] at hq1
    refine ⟨q, hq1.1, hq1.2.1, fun hd => hq2 ?_⟩
    exact Nat.mem_primeFactors.2 ⟨hq1.1, hd, by omega⟩

theorem A_spec3 (n : ℕ) :
    1 ≤ W (n + 3) ∧ W (n + 3) ∉ wtab (n + 2) ∧
    1 < Nat.gcd (W (n + 3)) (W (n + 2)) ∧ Nat.gcd (W (n + 3)) (W (n + 1)) = 1 ∧
    ¬ (W (n + 3)).primeFactors ⊆ (W (n + 2)).primeFactors := by
  obtain ⟨h1, h2, p, hp, hpd, hpn⟩ := A_key n
  exact A_mem_S n h1 h2 p hp hpd hpn

theorem W_pos (n : ℕ) (h : 1 ≤ n) : 1 ≤ W n := by
  rcases n with _ | _ | _ | n
  · omega
  · rw [W_one]
  · rw [W_two]; omega
  · exact (A_spec3 n).1

theorem W_spec (n : ℕ) (h : 3 ≤ n) :
    1 < Nat.gcd (W n) (W (n - 1)) ∧ Nat.gcd (W n) (W (n - 2)) = 1 ∧
      ¬ (W n).primeFactors ⊆ (W (n - 1)).primeFactors := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  obtain ⟨-, -, h3, h4, h5⟩ := A_spec3 k
  simp only [show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
  exact ⟨h3, h4, h5⟩

theorem A_W_mem (n i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ n) : W i ∈ wtab n := by
  have := wtab_getD n (i - 1) (by omega)
  rw [show i - 1 + 1 = i by omega] at this
  rw [← this, List.getD_eq_getElem _ _ (by rw [wtab_length]; omega)]
  exact List.getElem_mem _

theorem A_W_ne (i j : ℕ) (h1 : 1 ≤ i) (h2 : i < j) : W i ≠ W j := by
  rcases j with _ | _ | _ | k
  · omega
  · omega
  · obtain rfl : i = 1 := by omega
    rw [W_one, W_two]; omega
  · intro he
    exact (A_spec3 k).2.1 (he ▸ A_W_mem (k + 2) i h1 (by omega))

theorem W_inj (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (h : W n = W m) : n = m := by
  rcases lt_trichotomy n m with hlt | heq | hgt
  · exact absurd h (A_W_ne n m hn hlt)
  · exact heq
  · exact absurd h.symm (A_W_ne m n hm hgt)

/-! ## Part B: the blocks -/

theorem B_blocks_succ (i : ℕ) : blocks (i + 1) = blocks i ++ [W (i + 1)] ++
    (List.range (W (i + 2))).filter fun q =>
      decide (IsPrimePow q ∧ q ∉ blocks i ∧ q ≠ W (i + 1) ∧
        1 < Nat.gcd q (W (i + 1)) ∧ Nat.gcd q (W i) = 1) := rfl

theorem W_not_isPrimePow (n : ℕ) (h : 3 ≤ n) : ¬ IsPrimePow (W n) := by
  intro hpp
  obtain ⟨hg, -, hnov⟩ := W_spec n h
  have hn0 : W n ≠ 0 := by have := W_pos n (by omega); omega
  have hm0 : W (n - 1) ≠ 0 := by have := W_pos (n - 1) (by omega); omega
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show Nat.gcd (W n) (W (n - 1)) ≠ 1 by omega)
  have hp1 : p ∈ (W n).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hpd.trans (Nat.gcd_dvd_left _ _), hn0⟩
  have hp2 : p ∈ (W (n - 1)).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hpd.trans (Nat.gcd_dvd_right _ _), hm0⟩
  obtain ⟨q, hq1, hq2⟩ := Finset.not_subset.1 hnov
  rw [isPrimePow_iff_card_primeFactors_eq_one] at hpp
  obtain ⟨x, hx⟩ := Finset.card_eq_one.1 hpp
  rw [hx, Finset.mem_singleton] at hp1 hq1
  exact hq2 (hq1 ▸ hp1 ▸ hp2)

theorem blocks_length (i : ℕ) : i ≤ (blocks i).length := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [B_blocks_succ]
    simp only [List.length_append, List.length_singleton]
    omega

theorem blocks_prefix (i j : ℕ) (h : i ≤ j) : blocks i <+: blocks j := by
  induction j, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih =>
    rw [B_blocks_succ, List.append_assoc]
    exact ih.trans (List.prefix_append _ _)

theorem B_mem_blocks (i v : ℕ) (h : v ∈ blocks i) :
    (∃ j, 1 ≤ j ∧ j ≤ i ∧ W j = v) ∨ IsPrimePow v := by
  induction i with
  | zero => simp [blocks] at h
  | succ i ih =>
    rw [B_blocks_succ] at h
    simp only [List.mem_append, List.mem_singleton, List.mem_filter, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · rcases ih h with ⟨j, h1, h2, h3⟩ | h
      · exact Or.inl ⟨j, h1, by omega, h3⟩
      · exact Or.inr h
    · exact Or.inl ⟨i + 1, by omega, le_refl _, h.symm⟩
    · exact Or.inr h.2.1

theorem B_blocks_one : blocks 1 = [1] := by
  rw [B_blocks_succ, W_one]
  simp [blocks]

theorem B_W_not_mem (i : ℕ) : W (i + 1) ∉ blocks i := by
  intro hmem
  rcases Nat.lt_or_ge i 2 with hi | hi
  · interval_cases i
    · simp [blocks] at hmem
    · rw [B_blocks_one, W_two] at hmem
      simp at hmem
  · rcases B_mem_blocks i _ hmem with ⟨j, h1, h2, h3⟩ | h
    · have := W_inj j (i + 1) h1 (by omega) h3
      omega
    · exact W_not_isPrimePow (i + 1) (by omega) h

theorem blocks_nodup (i : ℕ) : (blocks i).Nodup := by
  induction i with
  | zero => simp [blocks]
  | succ i ih =>
    rw [B_blocks_succ]
    rw [List.nodup_append]
    refine ⟨?_, (List.nodup_range).filter _, ?_⟩
    · rw [List.nodup_append]
      refine ⟨ih, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hxy; subst hy
      exact B_W_not_mem i hx
    · intro x hx y hy hxy
      subst hxy
      simp only [List.mem_filter, decide_eq_true_eq] at hy
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hy.2.2.1 hx
      · exact hy.2.2.2.1 hx

theorem B_getD_prefix (i j k : ℕ) (h : i ≤ j) (hk : k < (blocks i).length) :
    (blocks j).getD k 0 = (blocks i).getD k 0 := by
  obtain ⟨t, ht⟩ := blocks_prefix i j h
  rw [← ht, List.getD_append _ _ _ _ hk]

theorem B_a_eq (n m : ℕ) (hn : 1 ≤ n) (h : n ≤ m) : a n = (blocks m).getD (n - 1) 0 := by
  rw [a, B_getD_prefix n m (n - 1) h (by have := blocks_length n; omega)]

theorem B_a_inj_le (n m : ℕ) (hn : 1 ≤ n) (h : n ≤ m) (he : a n = a m) : n = m := by
  rw [B_a_eq n m hn h, a] at he
  have hl := blocks_length m
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at he
  have := (List.Nodup.getElem_inj_iff (blocks_nodup m)).1 he
  omega

theorem a_injective : ∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m := by
  intro n m hn hm he
  rcases le_total n m with h | h
  · exact B_a_inj_le n m hn h he
  · exact (B_a_inj_le m n hm h he.symm).symm

theorem exists_a_of_mem (N v : ℕ) (h : v ∈ blocks N) : ∃ n, 1 ≤ n ∧ a n = v := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  refine ⟨k + 1, by omega, ?_⟩
  rcases le_total (k + 1) N with hle | hle
  · rw [B_a_eq (k + 1) N (by omega) hle, Nat.add_sub_cancel, List.getD_eq_getElem _ _ hk]
  · rw [a, Nat.add_sub_cancel, B_getD_prefix N (k + 1) k hle hk, List.getD_eq_getElem _ _ hk]

theorem W_mem_blocks (i : ℕ) (h : 1 ≤ i) : W i ∈ blocks i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [B_blocks_succ]
  simp

theorem mem_blocks_of_insert (i q : ℕ) (hi : 2 ≤ i) (hq : IsPrimePow q)
    (hlt : q < W (i + 1)) (h1 : 1 < Nat.gcd q (W i)) (h2 : Nat.gcd q (W (i - 1)) = 1) :
    q ∈ blocks i := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h2
  rw [B_blocks_succ]
  simp only [List.mem_append, List.mem_singleton, List.mem_filter, List.mem_range,
    decide_eq_true_eq]
  by_cases hb : q ∈ blocks j
  · exact Or.inl (Or.inl hb)
  by_cases hw : q = W (j + 1)
  · exact Or.inl (Or.inr hw)
  exact Or.inr ⟨hlt, hq, hb, hw, h1, h2⟩
theorem eventually_W_gt (B : ℕ) : ∃ N, ∀ j, N ≤ j → B < W j := by
  have hfin : {j : ℕ | 1 ≤ j ∧ W j ≤ B}.Finite := by
    apply Set.Finite.of_finite_image (f := W)
    · apply (Set.finite_Iic B).subset
      rintro _ ⟨j, ⟨_, hj⟩, rfl⟩
      exact hj
    · intro x hx y hy hxy
      exact W_inj x y hx.1 hy.1 hxy
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, fun j hj => ?_⟩
  by_contra hcon
  have : j ∈ {j : ℕ | 1 ≤ j ∧ W j ≤ B} := ⟨by omega, by omega⟩
  have := hM this
  omega

theorem fresh_index (h1 : H1) (p : ℕ) (hp : p.Prime) (N : ℕ) :
    ∃ i, N ≤ i ∧ 2 ≤ i ∧ p ∣ W i ∧ ¬ p ∣ W (i - 1) := by
  obtain ⟨n, hn, hpn⟩ := h1 p hp (N + 3)
  by_cases hq : p ∣ W (n - 1)
  · refine ⟨n - 1, by omega, by omega, hq, ?_⟩
    have e : n - 1 - 1 = n - 2 := by omega
    rw [e]
    intro h
    have hg := (W_spec n (by omega)).2.1
    have : p ∣ Nat.gcd (W n) (W (n - 2)) := Nat.dvd_gcd hpn h
    rw [hg] at this
    exact hp.one_lt.ne' (Nat.dvd_one.1 this)
  · exact ⟨n, by omega, by omega, hpn, hq⟩

theorem a_surjective (h1 : H1) (h2 : H2) : ∀ v : ℕ, 1 ≤ v → ∃ n, 1 ≤ n ∧ a n = v := by
  intro v hv
  rcases Nat.eq_or_lt_of_le hv with h | h
  · subst h
    have := W_mem_blocks 1 le_rfl
    rw [W_one] at this
    exact exists_a_of_mem 1 1 this
  by_cases hpp : IsPrimePow v
  · obtain ⟨p, k, hp, hk, hv'⟩ := (isPrimePow_nat_iff v).1 hpp
    obtain ⟨N, hN⟩ := eventually_W_gt v
    obtain ⟨i, hi, hi2, hpi, hpi'⟩ := fresh_index h1 p hp N
    apply exists_a_of_mem i
    apply mem_blocks_of_insert i v hi2 hpp (hN (i + 1) (by omega))
    · have hd : p ∣ Nat.gcd v (W i) := by
        rw [← hv']
        exact Nat.dvd_gcd (dvd_pow_self p hk.ne') hpi
      have hpos : 0 < Nat.gcd v (W i) := Nat.gcd_pos_of_pos_right _ (W_pos i (by omega))
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos hd)
    · rw [← hv']
      exact Nat.Coprime.pow_left k ((Nat.Prime.coprime_iff_not_dvd hp).2 hpi')
  · obtain ⟨n, hn, hW⟩ := h2 v (by omega) hpp
    have := W_mem_blocks n hn
    rw [hW] at this
    exact exists_a_of_mem n v this

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a338059.main :=
  fun h1 h2 => ⟨a_injective, a_surjective h1 h2⟩

end OMA.R_oeis_a338059_R2
