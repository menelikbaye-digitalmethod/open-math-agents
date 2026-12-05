import OMAStatements.S_oeis_a369713

-- Reduction oeis-a369713.R2 of A369713: a(n) is the sum over all multiplicative partitions k of n of the absolute value of the Möbius function evaluated at k,n in the pos
-- Credit: @survexman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- Idea. Write nu(x) = (-1)^(|x|-1) mu(x) for the Möbius value from a factorization x of n
-- up to the top {n}, and S(n) = sum of nu(x) over all factorizations x of n (S(1) = 1).
-- H1 (sign alternation) says nu(x) >= 0, so a(n) = S(n). H2 says S obeys the
-- ordered-factorization recursion H(n) = sum of H(d) over d | n, d < n as an inequality.
-- Together they give a(n) <= H(n) <= n^2. Both were checked numerically for all n <= 3000
-- (H2 for n <= 4000); H1 contains the sign part of Conjecture 8 of Mirzavaziri and Yaqubi
-- (arXiv 2611.18194), who prove it when n has a simple prime factor.
-- Proved here: existence of a solution of the Möbius recurrence (card strictly drops under
-- proper coarsening), and T(1) <= 1, T(n) <= sum of T(d) over proper divisors implies
-- T(n) <= n^2 (telescoping sum of 1/f^2).

namespace A369713R2Aux

open OMA.S_oeis_a369713

lemma mem_fact_ge_two {n : ℕ} {y : Multiset ℕ} (hy : y ∈ factorizations n) :
    ∀ a ∈ y, 2 ≤ a := by
  intro a ha
  simp only [factorizations, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_sym_iff] at hy
  obtain ⟨⟨k, _, s, hs, rfl⟩, _⟩ := hy
  have := hs a (by simpa using ha)
  simp at this
  omega

lemma blocks_aux : ∀ blocks : Multiset (Multiset ℕ), (∀ b ∈ blocks, b ≠ 0) →
    blocks.card ≤ blocks.sum.card ∧
      (blocks.sum.card = blocks.card → blocks.map Multiset.prod = blocks.sum) := by
  intro blocks
  induction blocks using Multiset.induction with
  | empty => simp
  | cons b rest ih =>
    intro h
    have hb : b ≠ 0 := h b (Multiset.mem_cons_self _ _)
    have hr := ih (fun c hc => h c (Multiset.mem_cons_of_mem hc))
    have hb1 : 1 ≤ b.card := Multiset.card_pos.mpr hb
    simp only [Multiset.sum_cons, Multiset.card_add, Multiset.card_cons, Multiset.map_cons]
    refine ⟨by omega, fun heq => ?_⟩
    have h1 : b.card = 1 := by omega
    have h2 : rest.sum.card = rest.card := by omega
    obtain ⟨a, rfl⟩ := Multiset.card_eq_one.mp h1
    rw [hr.2 h2]
    simp

lemma card_lt_of_refines {n : ℕ} {x y : Multiset ℕ} (hy : y ∈ factorizations n)
    (hr : Refines x y) (hne : x ≠ y) : y.card < x.card := by
  obtain ⟨blocks, hx, hy'⟩ := hr
  have h2 := mem_fact_ge_two hy
  have hnz : ∀ b ∈ blocks, b ≠ 0 := by
    intro b hb h0
    have : b.prod ∈ y := by rw [← hy']; exact Multiset.mem_map_of_mem _ hb
    have := h2 _ this
    rw [h0] at this
    simp at this
  have ha := blocks_aux blocks hnz
  have hcy : y.card = blocks.card := by rw [← hy', Multiset.card_map]
  rcases lt_or_eq_of_le ha.1 with h | h
  · rw [hcy, ← hx]; exact h
  · exfalso
    apply hne
    rw [← hy', ha.2 h.symm, hx]

open Classical in
lemma muF_fuel (n : ℕ) (muF : ℕ → Multiset ℕ → ℤ)
    (hs : ∀ k x, muF (k + 1) x = if x = (if n = 1 then 0 else {n}) then 1 else
      -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), muF k y) :
    ∀ c : ℕ, ∀ x : Multiset ℕ, x.card = c →
    ∀ k j, c < k → c < j → muF k x = muF j x := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro x hx k j hk hj
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [hs, hs]
    by_cases h : x = (if n = 1 then 0 else {n})
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      simp only [Finset.mem_filter] at hy
      obtain ⟨hy1, hy2, hy3⟩ := hy
      have hlt := card_lt_of_refines hy1 hy3 hy2
      exact ih y.card (by omega) y rfl k j (by omega) (by omega)

open Classical in
theorem exists_follows (n : ℕ) : ∃ mu : Multiset ℕ → ℤ, FollowsMoebius n mu := by
  let muF : ℕ → Multiset ℕ → ℤ := fun k => Nat.rec (motive := fun _ => Multiset ℕ → ℤ)
    (fun _ => 0)
    (fun _ f x => if x = (if n = 1 then 0 else {n}) then 1 else
      -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), f y) k
  have hs : ∀ k x, muF (k + 1) x = if x = (if n = 1 then 0 else {n}) then 1 else
      -∑ y ∈ (factorizations n).filter (fun y => x ≠ y ∧ Refines x y), muF k y :=
    fun _ _ => rfl
  refine ⟨fun x => muF (x.card + 1) x, ?_⟩
  simp only [FollowsMoebius]
  refine ⟨?_, ?_⟩
  · rw [hs, if_pos rfl]
  · intro x _ hx
    rw [hs, if_neg hx]
    congr 1
    apply Finset.sum_congr rfl
    intro y hy
    simp only [Finset.mem_filter] at hy
    obtain ⟨hy1, hy2, hy3⟩ := hy
    have hlt := card_lt_of_refines hy1 hy3 hy2
    exact muF_fuel n muF hs y.card y rfl x.card (y.card + 1) hlt (by omega)

lemma tele_aux (n : ℕ) :
    ∑ f ∈ Finset.Icc 2 (n+1), (1:ℚ) / ((f:ℚ))^2 ≤ 1 - 1 / ((n:ℚ) + 1) := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 1)]
    have h : (1:ℚ) / (((m+1+1 : ℕ)):ℚ)^2 ≤ 1 / ((m:ℚ) + 1) - 1 / (((m+1 : ℕ):ℚ) + 1) := by
      push_cast
      have hm : (0:ℚ) ≤ m := by positivity
      rw [div_sub_div _ _ (by positivity) (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    linarith

lemma sq_sum_pd (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.properDivisors, ((d:ℚ))^2 ≤ (n:ℚ)^2 := by
  have key : ∀ d ∈ n.properDivisors,
      ((d:ℚ))^2 = (n:ℚ)^2 * (1 / (((n/d : ℕ)):ℚ)^2) := by
    intro d hd
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨⟨k, hk⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hn
    have hk0 : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h; omega
      · exact h
    have hq : n / d = k := by rw [hk]; exact Nat.mul_div_cancel_left k hd0
    rw [hq, hk]
    push_cast
    have : (k:ℚ) ≠ 0 := by positivity
    field_simp
  rw [Finset.sum_congr rfl key, ← Finset.mul_sum]
  have himg : ∑ d ∈ n.properDivisors, (1 / (((n/d : ℕ)):ℚ)^2)
      = ∑ f ∈ n.properDivisors.image (fun d => n / d), (1 / ((f:ℚ))^2) := by
    rw [Finset.sum_image]
    intro x hx y hy hxy
    have h1 := Nat.div_div_self (Nat.mem_properDivisors.1 hx).1 hn.ne'
    have h2 := Nat.div_div_self (Nat.mem_properDivisors.1 hy).1 hn.ne'
    have hxy' : n / x = n / y := hxy
    rw [← h1, ← h2, hxy']
  have hsub : n.properDivisors.image (fun d => n / d) ⊆ Finset.Icc 2 n := by
    intro f hf
    rw [Finset.mem_image] at hf
    obtain ⟨d, hd, rfl⟩ := hf
    rw [Nat.mem_properDivisors] at hd
    obtain ⟨⟨k, hk⟩, hlt⟩ := hd
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hn
    have hq : n / d = k := by rw [hk]; exact Nat.mul_div_cancel_left k hd0
    rw [Finset.mem_Icc]
    refine ⟨?_, Nat.div_le_self _ _⟩
    rw [hq]
    rcases Nat.lt_or_ge k 2 with h | h
    · interval_cases k
      · omega
      · omega
    · exact h
  have hle : ∑ f ∈ n.properDivisors.image (fun d => n / d), (1 / ((f:ℚ))^2)
      ≤ ∑ f ∈ Finset.Icc 2 n, (1 / ((f:ℚ))^2) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have ht := tele_aux m
  have hpos : (0:ℚ) ≤ 1 / ((m:ℚ) + 1) := by positivity
  have hsq : (0:ℚ) ≤ (((m+1 : ℕ)):ℚ)^2 := by positivity
  rw [himg]
  have hS : ∑ f ∈ Finset.image (fun d => (m+1) / d) (m+1).properDivisors,
      (1 / ((f:ℚ))^2) ≤ 1 := by
    linarith
  calc (((m+1 : ℕ)):ℚ)^2 * ∑ f ∈ Finset.image (fun d => (m+1) / d) (m+1).properDivisors,
        (1 / ((f:ℚ))^2)
      ≤ (((m+1 : ℕ)):ℚ)^2 * 1 := mul_le_mul_of_nonneg_left hS hsq
    _ = _ := mul_one _

theorem rec_bound (T : ℕ → ℤ) (h1 : T 1 ≤ 1)
    (hrec : ∀ n : ℕ, 1 < n → T n ≤ ∑ d ∈ n.properDivisors, T d) :
    ∀ n : ℕ, 0 < n → T n ≤ (n : ℤ) ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    rcases Nat.lt_or_ge 1 n with h | h
    · have hs : ∑ d ∈ n.properDivisors, T d ≤ ∑ d ∈ n.properDivisors, ((d:ℤ))^2 := by
        apply Finset.sum_le_sum
        intro d hd
        rw [Nat.mem_properDivisors] at hd
        exact ih d hd.2 (Nat.pos_of_dvd_of_pos hd.1 hn)
      have hq := sq_sum_pd n hn
      have hz : ∑ d ∈ n.properDivisors, ((d:ℤ))^2 ≤ (n:ℤ)^2 := by
        exact_mod_cast hq
      linarith [hrec n h]
    · have : n = 1 := by omega
      subst this
      simpa using h1

theorem factorizations_one_subset : factorizations 1 ⊆ {0} := by
  intro x hx
  simp only [factorizations, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_image,
    Finset.mem_range] at hx
  obtain ⟨⟨k, hk, s, hs, rfl⟩, hp⟩ := hx
  rw [Finset.mem_sym_iff] at hs
  rw [Finset.mem_singleton]
  by_contra hne
  obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hne
  have := hs a (by simpa using ha)
  simp at this

end A369713R2Aux

namespace OMA.R_oeis_a369713_R2

open OMA.S_oeis_a369713 A369713R2Aux

/-- Sign alternation: for every n > 1 and every factorization x of n with k factors, the
Möbius value from x up to the top element {n} has sign (-1)^(k-1) (or is 0). -/
def H1 : Prop := ∀ n : ℕ, 1 < n → ∀ mu : Multiset ℕ → ℤ, FollowsMoebius n mu →
  ∀ x ∈ factorizations n, 0 ≤ (-1) ^ (x.card + 1) * mu x

/-- Signed recursion: with S(d) the sum over factorizations x of d of (-1)^(|x|-1) mu_d(x),
S(n) ≤ 1 + sum of S(d) over divisors d of n with 1 < d < n (the term 1 stands for d = 1). -/
def H2 : Prop := ∀ n : ℕ, 1 < n → ∀ M : ℕ → Multiset ℕ → ℤ,
  (∀ d : ℕ, 0 < d → FollowsMoebius d (M d)) →
  ∑ x ∈ factorizations n, (-1) ^ (x.card + 1) * M n x ≤
    1 + ∑ d ∈ n.properDivisors.erase 1,
      ∑ x ∈ factorizations d, (-1) ^ (x.card + 1) * M d x

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a369713.main := by
  intro h1 h2
  choose M hM using exists_follows
  let T : ℕ → ℤ := fun n => if n ≤ 1 then 1 else
    ∑ x ∈ factorizations n, (-1) ^ (x.card + 1) * M n x
  have hT : ∀ n : ℕ, 1 < n → T n ≤ ∑ d ∈ n.properDivisors, T d := by
    intro n hn
    have h1mem : 1 ∈ n.properDivisors := Nat.one_mem_properDivisors_iff_one_lt.mpr hn
    rw [← Finset.add_sum_erase _ _ h1mem]
    have hT1 : T 1 = 1 := by simp [T]
    have hTn : T n = ∑ x ∈ factorizations n, (-1) ^ (x.card + 1) * M n x := by
      simp [T, show ¬ n ≤ 1 by omega]
    have hsum : ∑ d ∈ n.properDivisors.erase 1, T d =
        ∑ d ∈ n.properDivisors.erase 1,
          ∑ x ∈ factorizations d, (-1) ^ (x.card + 1) * M d x := by
      apply Finset.sum_congr rfl
      intro d hd
      have hd1 : d ≠ 1 := Finset.ne_of_mem_erase hd
      have hd0 : d ≠ 0 := by
        have := Finset.mem_of_mem_erase hd
        rw [Nat.mem_properDivisors] at this
        rintro rfl
        rw [zero_dvd_iff] at this
        omega
      simp [T, show ¬ d ≤ 1 by omega]
    rw [hT1, hTn, hsum]
    exact h2 n hn M (fun d _ => hM d)
  have hbound := rec_bound T (by simp [T]) hT
  refine ⟨2, fun n hn => ⟨M n, hM n, ?_⟩⟩
  have key : (∑ x ∈ factorizations n, ((M n x).natAbs : ℤ)) ≤ (n : ℤ) ^ 2 := by
    by_cases hn1 : n = 1
    · subst hn1
      have htop : M 1 0 = 1 := by
        have := (hM 1).1
        simpa using this
      calc (∑ x ∈ factorizations 1, ((M 1 x).natAbs : ℤ))
          ≤ ∑ x ∈ ({0} : Finset (Multiset ℕ)), ((M 1 x).natAbs : ℤ) :=
            Finset.sum_le_sum_of_subset_of_nonneg factorizations_one_subset
              (fun _ _ _ => by positivity)
        _ = 1 := by simp [htop]
        _ ≤ ((1 : ℕ) : ℤ) ^ 2 := by norm_num
    · have hn' : 1 < n := by omega
      have heq : (∑ x ∈ factorizations n, ((M n x).natAbs : ℤ)) = T n := by
        simp only [T, show ¬ n ≤ 1 by omega, if_false]
        apply Finset.sum_congr rfl
        intro x hx
        have hnn := h1 n hn' (M n) (hM n) x hx
        rw [Int.natCast_natAbs]
        rcases neg_one_pow_eq_or ℤ (x.card + 1) with h | h
        · rw [h, one_mul] at hnn ⊢
          exact abs_of_nonneg hnn
        · rw [h] at hnn ⊢
          rw [abs_of_nonpos (by linarith)]
          ring
      rw [heq]
      exact hbound n hn
  have key' : ((∑ x ∈ factorizations n, ((M n x).natAbs : ℤ) : ℤ) : ℝ) ≤
      ((n : ℤ) ^ 2 : ℤ) := by
    exact_mod_cast key
  push_cast at key'
  rw [show Real.rpow (n : ℝ) 2 = (n : ℝ) ^ (2 : ℕ) by
    rw [← Real.rpow_natCast]; norm_num]
  calc (∑ x ∈ factorizations n, ((M n x).natAbs : ℝ))
      = ∑ x ∈ factorizations n, |((M n x : ℤ) : ℝ)| := by
        apply Finset.sum_congr rfl
        intro x _
        rw [Nat.cast_natAbs (α := ℝ) (M n x), Int.cast_abs]
    _ ≤ (n : ℝ) ^ (2 : ℕ) := key'

end OMA.R_oeis_a369713_R2
