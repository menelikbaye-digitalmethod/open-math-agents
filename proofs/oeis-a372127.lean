import OMAStatements.S_oeis_a372127
import Mathlib

-- Credit: @tomkahl

namespace OMA.A372127

open OMA.S_oeis_a372127 (Valid IsLexEarliest)

/-! Shared definitions -/

/-- A finite valid prefix, indices `1 .. 2t+2`. Index `0` is unconstrained. -/
def GoodPrefix (c : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ i, 1 ≤ i → i ≤ 2 * t + 2 → 0 < c i) ∧
  (∀ i j, 1 ≤ i → i ≤ 2 * t + 2 → 1 ≤ j → j ≤ 2 * t + 2 → c i = c j → i = j) ∧
  (∀ i, 2 ≤ i → i ≤ 2 * t + 2 → c i ≠ 1) ∧
  (∀ k, 1 ≤ k → k ≤ t → c (2 * k + 2) = Nat.lcm (c (2 * k + 1)) (c (k + 1)))

/-- `b` continues the prefix `c` (indices up to `2t+2`) with the primes `P j`, `j ≥ t+1`. -/
def IsTail (c P b : ℕ → ℕ) (t : ℕ) : Prop :=
  (∀ i, i ≤ 2 * t + 2 → b i = c i) ∧
  (∀ j, t + 1 ≤ j → b (2 * j + 1) = P j) ∧
  (∀ j, t + 1 ≤ j → b (2 * j + 2) = P j * b (j + 1))

/-- `p` sits at the odd index `2J+1`, no earlier term (indices `1 .. 2J`) is a multiple of `p`. -/
def FirstIndex (a : ℕ → ℕ) (p J : ℕ) : Prop :=
  1 ≤ J ∧ a (2 * J + 1) = p ∧ ∀ i, 1 ≤ i → i ≤ 2 * J → ¬ p ∣ a i

/-! Part 1: no term equals 1 after index 1 (L0), and the extension lemma (L1) -/

/-- L0. If `a i = 1` with `i = n+1`, `n ≥ 1`, then `a (2n+2) = lcm (a (2n+1)) 1 = a (2n+1)`,
so `2n+2 = 2n+1` by injectivity. -/
theorem ne_one_of_valid {a : ℕ → ℕ} (ha : Valid a) {i : ℕ} (hi : 2 ≤ i) : a i ≠ 1 := by
  intro h
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  have hn : 1 ≤ n := by omega
  have h1 := ha.2.2 n hn
  rw [h, Nat.lcm_one_right] at h1
  have h2 := ha.2.1 (2 * n + 2) (2 * n + 1) (by omega) (by omega) h1
  omega

/-- Version-proof construction: choose `nx` with `n < nx n` prime, from
`Nat.exists_infinite_primes (n+1)`; put `P j = nx^[j+1] B`; strict monotonicity by
`strictMono_nat_of_lt_succ` (rewrite with `Function.iterate_succ_apply'`). -/
theorem exists_primes_above (B : ℕ) :
    ∃ P : ℕ → ℕ, (∀ j, (P j).Prime) ∧ Function.Injective P ∧ ∀ j, B < P j := by
  have hex : ∀ n : ℕ, ∃ p : ℕ, n + 1 ≤ p ∧ p.Prime := fun n =>
    Nat.exists_infinite_primes (n + 1)
  choose nx hlt hpr using hex
  have hmono : StrictMono (fun j => nx^[j + 1] B) := by
    apply strictMono_nat_of_lt_succ
    intro j
    show nx^[j + 1] B < nx^[j + 1 + 1] B
    rw [Function.iterate_succ_apply' nx (j + 1) B]
    exact hlt _
  refine ⟨fun j => nx^[j + 1] B, ?_, hmono.injective, ?_⟩
  · intro j
    show (nx^[j + 1] B).Prime
    rw [Function.iterate_succ_apply' nx j B]
    exact hpr _
  · intro j
    have h0 : B < nx^[0 + 1] B := by
      rw [Function.iterate_succ_apply' nx 0 B]
      exact hlt _
    exact lt_of_lt_of_le h0 (hmono.monotone (Nat.zero_le j))

/-- The continuation of the prefix `c`, defined by recursion on `i / 2 < i`. -/
def g1_tail (c P : ℕ → ℕ) (t : ℕ) (i : ℕ) : ℕ :=
  if _h : i ≤ 2 * t + 2 then c i
  else if i % 2 = 1 then P (i / 2)
  else P (i / 2 - 1) * g1_tail c P t (i / 2)
termination_by i
decreasing_by omega

theorem g1_tail_eq (c P : ℕ → ℕ) (t i : ℕ) : g1_tail c P t i =
    if _h : i ≤ 2 * t + 2 then c i
    else if i % 2 = 1 then P (i / 2)
    else P (i / 2 - 1) * g1_tail c P t (i / 2) := by
  conv_lhs => rw [g1_tail]

/-- Well-founded recursion `b i = if i ≤ 2t+2 then c i else if i % 2 = 1 then P (i/2) else
P (i/2 - 1) * b (i/2)` (an auxiliary noncomputable def with `termination_by i`, or
`Nat.strongRecOn` with its defining equation). -/
theorem exists_tail (c P : ℕ → ℕ) (t : ℕ) : ∃ b : ℕ → ℕ, IsTail c P b t := by
  refine ⟨g1_tail c P t, ?_, ?_, ?_⟩
  · intro i hi
    rw [g1_tail_eq c P t i, dif_pos hi]
  · intro j hj
    rw [g1_tail_eq c P t (2 * j + 1), dif_neg (by omega), if_pos (by omega)]
    congr 1
    omega
  · intro j hj
    have e1 : (2 * j + 2) / 2 = j + 1 := by omega
    rw [g1_tail_eq c P t (2 * j + 2), dif_neg (by omega), if_neg (by omega), e1]
    rfl

/-- (star): strong induction on `i`. Prefix: `0 < c i ≤ B < P j`. `i = 2l+1`: distinct primes.
`i = 2l+2`: `P j` divides `P l` (no) or `b (l+1)` (induction hypothesis: `l+1 < i`, `l+1 ≤ 2j`). -/
theorem tail_not_dvd {c P b : ℕ → ℕ} {t B : ℕ} (hb : IsTail c P b t)
    (hc : ∀ i, 1 ≤ i → i ≤ 2 * t + 2 → 0 < c i ∧ c i ≤ B)
    (hP : ∀ j, (P j).Prime) (hinj : Function.Injective P) (hB : ∀ j, B < P j) :
    ∀ j i, t + 1 ≤ j → 1 ≤ i → i ≤ 2 * j → ¬ P j ∣ b i := by
  intro j i hj
  obtain ⟨hb1, hb2, hb3⟩ := hb
  have hdist : ∀ l, l < j → ¬ P j ∣ P l := by
    intro l hl hd
    have h1 : P j = P l := (Nat.prime_dvd_prime_iff_eq (hP j) (hP l)).1 hd
    have h2 : j = l := hinj h1
    omega
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro hi1 hi2 hd
    by_cases hi : i ≤ 2 * t + 2
    · rw [hb1 i hi] at hd
      obtain ⟨h1, h2⟩ := hc i hi1 hi
      have h3 := Nat.le_of_dvd h1 hd
      have h4 := hB j
      omega
    · rcases Nat.even_or_odd' i with ⟨k, hk | hk⟩
      · obtain ⟨l, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
        have hil : i = 2 * l + 2 := by omega
        subst hil
        rw [hb3 l (by omega)] at hd
        rcases (Nat.Prime.dvd_mul (hP j)).1 hd with h | h
        · exact hdist l (by omega) h
        · exact ih (l + 1) (by omega) (by omega) (by omega) h
      · subst hk
        rw [hb2 k (by omega)] at hd
        exact hdist k (by omega) hd

/-- The continuation is valid: positivity and `≠ 1` by strong induction; injectivity and the
lcm relation from `tail_not_dvd`. -/
theorem tail_valid {c P b : ℕ → ℕ} {t B : ℕ} (hc : GoodPrefix c t) (hb : IsTail c P b t)
    (hcB : ∀ i, 1 ≤ i → i ≤ 2 * t + 2 → c i ≤ B)
    (hP : ∀ j, (P j).Prime) (hinj : Function.Injective P) (hB : ∀ j, B < P j) :
    Valid b := by
  have hstar := tail_not_dvd hb (fun i h1 h2 => ⟨hc.1 i h1 h2, hcB i h1 h2⟩) hP hinj hB
  obtain ⟨hc1, hc2, hc3, hc4⟩ := hc
  obtain ⟨hb1, hb2, hb3⟩ := hb
  -- every index past the prefix is `2j+1` or `2j+2` with `j ≥ t+1`
  have hsplit : ∀ i, ¬ i ≤ 2 * t + 2 → ∃ j, t + 1 ≤ j ∧ (i = 2 * j + 1 ∨ i = 2 * j + 2) := by
    intro i hi
    refine ⟨(i - 1) / 2, by omega, by omega⟩
  have hpos : ∀ i, 1 ≤ i → 0 < b i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi1
      by_cases hi : i ≤ 2 * t + 2
      · rw [hb1 i hi]
        exact hc1 i hi1 hi
      · obtain ⟨j, hj, h | h⟩ := hsplit i hi
        · rw [h, hb2 j hj]
          exact (hP j).pos
        · rw [h, hb3 j hj]
          exact Nat.mul_pos (hP j).pos (ih (j + 1) (by omega) (by omega))
  have hne1 : ∀ i, 2 ≤ i → b i ≠ 1 := by
    intro i hi2 h1
    by_cases hi : i ≤ 2 * t + 2
    · rw [hb1 i hi] at h1
      exact hc3 i hi2 hi h1
    · obtain ⟨j, hj, h | h⟩ := hsplit i hi
      · rw [h, hb2 j hj] at h1
        exact (hP j).one_lt.ne' h1
      · rw [h, hb3 j hj] at h1
        exact (hP j).one_lt.ne' (Nat.dvd_one.1 (Dvd.intro _ h1))
  have hlt : ∀ i i', 1 ≤ i → i < i' → b i ≠ b i' := by
    intro i i' hi1 hii heq
    by_cases hi : i' ≤ 2 * t + 2
    · rw [hb1 i (by omega), hb1 i' hi] at heq
      have := hc2 i i' hi1 (by omega) (by omega) hi heq
      omega
    · obtain ⟨j, hj, h | h⟩ := hsplit i' hi
      · rw [h, hb2 j hj] at heq
        exact hstar j i hj hi1 (by omega) (by rw [heq])
      · rw [h, hb3 j hj] at heq
        by_cases hij : i ≤ 2 * j
        · exact hstar j i hj hi1 hij (by rw [heq]; exact Nat.dvd_mul_right _ _)
        · have hi' : i = 2 * j + 1 := by omega
          rw [hi', hb2 j hj] at heq
          have h2 : P j * 1 = P j * b (j + 1) := by rw [Nat.mul_one]; exact heq
          have h3 : 1 = b (j + 1) := Nat.eq_of_mul_eq_mul_left (hP j).pos h2
          exact hne1 (j + 1) (by omega) h3.symm
  refine ⟨hpos, ?_, ?_⟩
  · intro m n hm hn heq
    rcases lt_trichotomy m n with h | h | h
    · exact absurd heq (hlt m n hm h)
    · exact h
    · exact absurd heq.symm (hlt n m hn h)
  · intro n hn
    by_cases hnt : n ≤ t
    · rw [hb1 (2 * n + 2) (by omega), hb1 (2 * n + 1) (by omega), hb1 (n + 1) (by omega)]
      exact hc4 n hn hnt
    · rw [hb3 n (by omega), hb2 n (by omega)]
      have hcop : Nat.Coprime (P n) (b (n + 1)) :=
        (Nat.Prime.coprime_iff_not_dvd (hP n)).2
          (hstar n (n + 1) (by omega) (by omega) (by omega))
      exact (Nat.Coprime.lcm_eq_mul hcop).symm

/-- L1. Take `B = ∑ i ∈ Finset.range (2t+3), c i` and combine the lemmas above. -/
theorem prefix_extension {c : ℕ → ℕ} {t : ℕ} (hc : GoodPrefix c t) :
    ∃ b : ℕ → ℕ, Valid b ∧ ∀ i, 1 ≤ i → i ≤ 2 * t + 2 → b i = c i := by
  obtain ⟨P, hP, hinj, hB⟩ := exists_primes_above (∑ i ∈ Finset.range (2 * t + 3), c i)
  obtain ⟨b, hb⟩ := exists_tail c P t
  refine ⟨b, tail_valid hc hb ?_ hP hinj hB, fun i _ hi => hb.1 i hi⟩
  intro i _ hi
  exact Finset.single_le_sum (f := c) (fun k _ => Nat.zero_le (c k))
    (Finset.mem_range.2 (by omega))

/-! Part 2: greedy step (L2), first terms (L3), primes (L4, L5) -/

/-- L2, greedy step. Prefix of length `2n+2` (so `t = n`):
`c i = if i = 2n+1 then u else if i = 2n+2 then lcm u (a (n+1)) else a i`.
`u ≠ 1`, otherwise the lcm is `a (n+1)`, against `hL` at `i = n+1 ≤ 2n`.
The lcm is `≠ 1` since `a (n+1) ≠ 1`. Minimality at `k = 2n+1`. -/
theorem lex_step {a : ℕ → ℕ} (ha : IsLexEarliest a) {n u : ℕ} (hn : 1 ≤ n) (hu : 0 < u)
    (hu' : ∀ i, 1 ≤ i → i ≤ 2 * n → a i ≠ u)
    (hL : ∀ i, 1 ≤ i → i ≤ 2 * n → a i ≠ Nat.lcm u (a (n + 1)))
    (hne : Nat.lcm u (a (n + 1)) ≠ u) : a (2 * n + 1) ≤ u := by
  obtain ⟨hval, hmin⟩ := ha
  obtain ⟨hpos, hinj, hrel⟩ := id hval
  have hu1 : u ≠ 1 := by
    intro h
    apply hL (n + 1) (by omega) (by omega)
    rw [h, Nat.lcm_one_left]
  have hLpos : 0 < Nat.lcm u (a (n + 1)) := Nat.lcm_pos hu (hpos (n + 1) (by omega))
  have hL1 : Nat.lcm u (a (n + 1)) ≠ 1 := by
    intro h
    have h1 : u ∣ Nat.lcm u (a (n + 1)) := Nat.dvd_lcm_left _ _
    rw [h] at h1
    exact hu1 (Nat.dvd_one.mp h1)
  let c : ℕ → ℕ := fun i =>
    if i = 2 * n + 1 then u else if i = 2 * n + 2 then Nat.lcm u (a (n + 1)) else a i
  have c1 : c (2 * n + 1) = u := by simp [c]
  have c2 : c (2 * n + 2) = Nat.lcm u (a (n + 1)) := by simp [c]
  have c3 : ∀ i, i ≤ 2 * n → c i = a i := by
    intro i hi
    have e1 : i ≠ 2 * n + 1 := by omega
    have e2 : i ≠ 2 * n + 2 := by omega
    simp [c, e1, e2]
  have hsplit : ∀ i, i ≤ 2 * n + 2 → i ≤ 2 * n ∨ i = 2 * n + 1 ∨ i = 2 * n + 2 := by
    intro i hi
    omega
  have hc : GoodPrefix c n := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi hi'
      rcases hsplit i hi' with h | h | h
      · rw [c3 i h]
        exact hpos i hi
      · rw [h, c1]
        exact hu
      · rw [h, c2]
        exact hLpos
    · intro i j hi hi' hj hj' hij
      rcases hsplit i hi' with h | h | h <;> rcases hsplit j hj' with k | k | k
      · rw [c3 i h, c3 j k] at hij
        exact hinj i j hi hj hij
      · rw [c3 i h, k, c1] at hij
        exact absurd hij (hu' i hi h)
      · rw [c3 i h, k, c2] at hij
        exact absurd hij (hL i hi h)
      · rw [c3 j k, h, c1] at hij
        exact absurd hij.symm (hu' j hj k)
      · omega
      · rw [h, k, c1, c2] at hij
        exact absurd hij.symm hne
      · rw [c3 j k, h, c2] at hij
        exact absurd hij.symm (hL j hj k)
      · rw [h, k, c1, c2] at hij
        exact absurd hij hne
      · omega
    · intro i hi hi'
      rcases hsplit i hi' with h | h | h
      · rw [c3 i h]
        exact ne_one_of_valid hval hi
      · rw [h, c1]
        exact hu1
      · rw [h, c2]
        exact hL1
    · intro k hk hk'
      rcases Nat.lt_or_ge k n with h | h
      · rw [c3 (2 * k + 2) (by omega), c3 (2 * k + 1) (by omega), c3 (k + 1) (by omega)]
        exact hrel k hk
      · have hkn : k = n := by omega
        rw [hkn, c1, c2, c3 (n + 1) (by omega)]
  obtain ⟨b, hb, hbc⟩ := prefix_extension hc
  have key := hmin b hb (2 * n + 1) (by omega) (by
    intro i hi hi'
    rw [hbc i hi (by omega), c3 i (by omega)])
  rw [hbc (2 * n + 1) (by omega) (by omega), c1] at key
  exact key

/-- The prefix `1, 2` extends to a valid sequence. -/
theorem g2_start : ∃ b : ℕ → ℕ, Valid b ∧ b 1 = 1 ∧ b 2 = 2 := by
  have hc : GoodPrefix (fun i => i) 0 := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i hi _
      exact hi
    · intro i j _ _ _ _ h
      exact h
    · intro i hi _ h
      have h' : i = 1 := h
      omega
    · intro k hk hk'
      omega
  obtain ⟨b, hb, hbc⟩ := prefix_extension hc
  exact ⟨b, hb, hbc 1 (by omega) (by omega), hbc 2 (by omega) (by omega)⟩

/-- `prefix_extension` with `t = 0`, `c i = i`; minimality at `k = 1`. -/
theorem lex_one {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 1 = 1 := by
  obtain ⟨b, hb, hb1, _⟩ := g2_start
  have h := ha.2 b hb 1 (le_refl 1) (by intro i hi hi'; omega)
  have hpos := ha.1.1 1 (le_refl 1)
  omega

/-- The same `b` agrees with `a` at index `1`; minimality at `k = 2` gives `a 2 ≤ 2`,
and `a 2` is neither `0` nor `1`. -/
theorem lex_two {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 2 = 2 := by
  obtain ⟨b, hb, hb1, hb2⟩ := g2_start
  have h := ha.2 b hb 2 (by omega) (by
    intro i hi hi'
    have hi1 : i = 1 := by omega
    rw [hi1, hb1]
    exact lex_one ha)
  have hpos := ha.1.1 2 (by omega)
  have hne : a 2 ≠ 1 := ne_one_of_valid ha.1 (le_refl 2)
  omega

/-- `lex_step` with `n = 1`, `u = 3` (`lcm 3 2 = 6`), then positivity and injectivity. -/
theorem lex_three {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 3 = 3 := by
  have h1 := lex_one ha
  have h2 := lex_two ha
  have hlcm : Nat.lcm 3 (a (1 + 1)) = 6 := by
    have e : a (1 + 1) = 2 := h2
    have e6 : Nat.lcm 3 2 = 6 := by norm_num
    exact (congrArg (Nat.lcm 3) e).trans e6
  have h := lex_step ha (n := 1) (u := 3) (le_refl 1) (by omega)
    (by
      intro i hi hi'
      have hi2 : i = 1 ∨ i = 2 := by omega
      rcases hi2 with e | e
      · rw [e, h1]
        omega
      · rw [e, h2]
        omega)
    (by
      intro i hi hi'
      rw [hlcm]
      have hi2 : i = 1 ∨ i = 2 := by omega
      rcases hi2 with e | e
      · rw [e, h1]
        omega
      · rw [e, h2]
        omega)
    (by rw [hlcm]; omega)
  have h3 : a 3 ≤ 3 := h
  have hpos := ha.1.1 3 (by omega)
  have hne1 : a 3 ≠ 1 := ne_one_of_valid ha.1 (by omega)
  have hne2 : a 3 ≠ 2 := by
    intro e
    have := ha.1.2.1 3 2 (by omega) (by omega) (e.trans h2.symm)
    omega
  omega

/-- The fourth term is `lcm 3 2 = 6`. -/
theorem g2_lex_four {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 4 = 6 := by
  have h : a 4 = Nat.lcm (a 3) (a 2) := ha.1.2.2 1 (le_refl 1)
  have e6 : Nat.lcm 3 2 = 6 := by norm_num
  rw [lex_three ha, lex_two ha] at h
  exact h.trans e6

/-- `a 4 = lcm 3 2 = 6`, then `lex_step` with `n = 2`, `u = 4` (`lcm 4 3 = 12`). -/
theorem lex_five {a : ℕ → ℕ} (ha : IsLexEarliest a) : a 5 = 4 := by
  have h1 := lex_one ha
  have h2 := lex_two ha
  have h3 := lex_three ha
  have h4 := g2_lex_four ha
  have hlcm : Nat.lcm 4 (a (2 + 1)) = 12 := by
    have e : a (2 + 1) = 3 := h3
    have e12 : Nat.lcm 4 3 = 12 := by norm_num
    exact (congrArg (Nat.lcm 4) e).trans e12
  have h := lex_step ha (n := 2) (u := 4) (by omega) (by omega)
    (by
      intro i hi hi'
      have hi2 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi2 with e | e | e | e
      · rw [e, h1]
        omega
      · rw [e, h2]
        omega
      · rw [e, h3]
        omega
      · rw [e, h4]
        omega)
    (by
      intro i hi hi'
      rw [hlcm]
      have hi2 : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases hi2 with e | e | e | e
      · rw [e, h1]
        omega
      · rw [e, h2]
        omega
      · rw [e, h3]
        omega
      · rw [e, h4]
        omega)
    (by rw [hlcm]; omega)
  have h5 : a 5 ≤ 4 := h
  have hpos := ha.1.1 5 (by omega)
  have hne1 : a 5 ≠ 1 := ne_one_of_valid ha.1 (by omega)
  have hne2 : a 5 ≠ 2 := by
    intro e
    have := ha.1.2.1 5 2 (by omega) (by omega) (e.trans h2.symm)
    omega
  have hne3 : a 5 ≠ 3 := by
    intro e
    have := ha.1.2.1 5 3 (by omega) (by omega) (e.trans h3.symm)
    omega
  omega

/-- Injectivity on indices `≥ 1`: `{i | 1 ≤ i ∧ a i ≤ m}` is finite (`Set.Finite.of_injOn` into
`Set.Iic m`), hence bounded above. -/
theorem eventually_gt {a : ℕ → ℕ} (ha : Valid a) (m : ℕ) :
    ∃ N, 1 ≤ N ∧ ∀ i, N ≤ i → m < a i := by
  have hfin : {i : ℕ | 1 ≤ i ∧ a i ≤ m}.Finite := by
    refine Set.Finite.of_injOn (f := a) (t := Set.Iic m) ?_ ?_ (Set.finite_Iic m)
    · intro i hi
      exact hi.2
    · intro i hi j hj hij
      exact ha.2.1 i j hi.1 hj.1 hij
  obtain ⟨M, hM⟩ := hfin.bddAbove
  refine ⟨M + 1, by omega, ?_⟩
  intro i hi
  by_contra hcon
  have hmem : i ∈ {i : ℕ | 1 ≤ i ∧ a i ≤ m} := ⟨by omega, by omega⟩
  have hle : i ≤ M := hM hmem
  omega

/-- L4. `lex_step` with `u = p`: the lcm is a multiple of `p`, hence unused; if it equals `p` then
`a (n+1) ∣ p`, so `a (n+1)` is `1` (L0) or `p` (hypothesis, `n+1 ≤ 2n`). -/
theorem le_prime {a : ℕ → ℕ} (ha : IsLexEarliest a) {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n)
    (h : ∀ i, 1 ≤ i → i ≤ 2 * n → ¬ p ∣ a i) : a (2 * n + 1) ≤ p := by
  refine lex_step ha hn hp.pos ?_ ?_ ?_
  · intro i hi hi' e
    exact h i hi hi' (by rw [e])
  · intro i hi hi' e
    apply h i hi hi'
    rw [e]
    exact Nat.dvd_lcm_left _ _
  · intro e
    have hd : a (n + 1) ∣ Nat.lcm p (a (n + 1)) := Nat.dvd_lcm_right _ _
    rw [e] at hd
    rcases (Nat.dvd_prime hp).mp hd with h1 | h1
    · exact ne_one_of_valid ha.1 (by omega) h1
    · exact h (n + 1) (by omega) (by omega) (by rw [h1])

/-- L5. Some `i ≥ 1` has `p ∣ a i`, otherwise `le_prime` contradicts `eventually_gt` (`m := p`).
Take the least such `i` (`Nat.find`): not `1`, `2`; even `2k+2`, `k ≥ 1`, is impossible by the lcm
relation (the lcm divides the product, then `Nat.Prime.dvd_mul`); odd `2k+1`, `k ≥ 1`, has
`a (2k+1) ≤ p` by L4 and is a positive multiple of `p`. -/
theorem prime_first {a : ℕ → ℕ} (ha : IsLexEarliest a) {p : ℕ} (hp : p.Prime) (h3 : 3 ≤ p) :
    ∃ J, FirstIndex a p J := by
  have hex : ∃ i, 1 ≤ i ∧ p ∣ a i := by
    by_contra hcon
    obtain ⟨N, hN1, hN⟩ := eventually_gt ha.1 p
    have hle := le_prime ha hp hN1 (fun i hi _ hd => hcon ⟨i, hi, hd⟩)
    have hlt := hN (2 * N + 1) (by omega)
    omega
  classical
  obtain ⟨i, ⟨hi1, hid⟩, hmin⟩ :
      ∃ i, (1 ≤ i ∧ p ∣ a i) ∧ ∀ j, 1 ≤ j → j < i → ¬ p ∣ a j :=
    ⟨Nat.find hex, Nat.find_spec hex, fun j hj hlt hd => Nat.find_min hex hlt ⟨hj, hd⟩⟩
  have hne1 : i ≠ 1 := by
    intro e
    rw [e, lex_one ha] at hid
    have := Nat.le_of_dvd (by omega) hid
    omega
  have hne2 : i ≠ 2 := by
    intro e
    rw [e, lex_two ha] at hid
    have := Nat.le_of_dvd (by omega) hid
    omega
  have hcases : ∃ k, 1 ≤ k ∧ (i = 2 * k + 1 ∨ i = 2 * k + 2) := ⟨(i - 1) / 2, by omega, by omega⟩
  obtain ⟨k, hk, hik | hik⟩ := hcases
  · have hlow : ∀ j, 1 ≤ j → j ≤ 2 * k → ¬ p ∣ a j := fun j hj hj' => hmin j hj (by omega)
    have hle := le_prime ha hp hk hlow
    rw [hik] at hid
    have hge := Nat.le_of_dvd (ha.1.1 (2 * k + 1) (by omega)) hid
    exact ⟨k, hk, le_antisymm hle hge, hlow⟩
  · exfalso
    rw [hik, ha.1.2.2 k hk] at hid
    have hdm : p ∣ a (2 * k + 1) * a (k + 1) :=
      dvd_trans hid (Nat.lcm_dvd (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    rcases (Nat.Prime.dvd_mul hp).mp hdm with h | h
    · exact hmin (2 * k + 1) (by omega) (by omega) h
    · exact hmin (k + 1) (by omega) (by omega) h

/-! Part 3: Claim C -/

/-- `Q0 = m + 4 + ∑ j ∈ Finset.range N, a (2j+1)`; if `J < N` then `q = a (2J+1) < Q0`. -/
theorem prime_index_large (a : ℕ → ℕ) (m N : ℕ) :
    ∃ Q0, m < Q0 ∧ 3 ≤ Q0 ∧ ∀ q J, Q0 ≤ q → FirstIndex a q J → N ≤ J := by
  refine ⟨m + 4 + ∑ j ∈ Finset.range N, a (2 * j + 1), by omega, by omega, ?_⟩
  intro q J hq hJ
  by_contra hlt
  have hlt' : J < N := by omega
  have h1 : a (2 * J + 1) ≤ ∑ j ∈ Finset.range N, a (2 * j + 1) :=
    Finset.single_le_sum (f := fun j => a (2 * j + 1)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_range.mpr hlt')
  have h2 : a (2 * J + 1) = q := hJ.2.1
  omega

/-- The term `m*q` is used among the first `4k` terms. `lex_step` with `n = 2k`, `u = m`:
`a (n+1) = q`, `lcm m q = m*q`, `m*q ≠ m`; the conclusion `a (4k+1) ≤ m` contradicts `hN`. -/
theorem mul_used {a : ℕ → ℕ} (ha : IsLexEarliest a) {m N q k : ℕ} (hm : 1 ≤ m)
    (hno : ∀ n, 1 ≤ n → a n ≠ m) (hN : ∀ i, N ≤ i → m < a i)
    (hq : q.Prime) (hmq : m < q) (hk : FirstIndex a q k) (hNk : N ≤ k) :
    ∃ i, 1 ≤ i ∧ i ≤ 4 * k ∧ a i = m * q := by
  by_contra hcon
  have hk1 : 1 ≤ k := hk.1
  have hak : a (2 * k + 1) = q := hk.2.1
  have hcop : Nat.Coprime m q := by
    refine Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr ?_)
    intro hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  have hlcm : Nat.lcm m (a (2 * k + 1)) = m * q := by
    rw [hak]
    exact Nat.Coprime.lcm_eq_mul hcop
  have hle : a (2 * (2 * k) + 1) ≤ m := by
    refine lex_step ha (n := 2 * k) (u := m) (by omega) (by omega) ?_ ?_ ?_
    · intro i hi _
      exact hno i hi
    · intro i hi hi2 hc
      exact hcon ⟨i, hi, by omega, hc.trans hlcm⟩
    · rw [hlcm]
      intro hc
      have h2 : 2 ≤ q := hq.two_le
      have h3 : m * 2 ≤ m * q := Nat.mul_le_mul_left m h2
      omega
  have hgt := hN (2 * (2 * k) + 1) (by omega)
  omega

/-- The index of `m*q` is odd: `i = 2l+1` with `k < l < 2k`. Even `i = 2l+2` is impossible:
`a (l+1) ∣ m*q` is coprime to `q`, so `a (l+1) ≤ m`, so `l+1 < N ≤ k`, yet `2l+2 > 2k+1`. -/
theorem mul_odd_index {a : ℕ → ℕ} (ha : IsLexEarliest a) {m N q k : ℕ} (hm : 2 ≤ m)
    (hno : ∀ n, 1 ≤ n → a n ≠ m) (hN : ∀ i, N ≤ i → m < a i)
    (hq : q.Prime) (hmq : m < q) (hk : FirstIndex a q k) (hNk : N ≤ k) :
    ∃ l, k < l ∧ l < 2 * k ∧ a (2 * l + 1) = m * q := by
  have hk1 : 1 ≤ k := hk.1
  have hak : a (2 * k + 1) = q := hk.2.1
  obtain ⟨i, hi1, hi2, hai⟩ := mul_used ha (by omega : 1 ≤ m) hno hN hq hmq hk hNk
  have hqi : q ∣ a i := by
    rw [hai]
    exact Dvd.intro_left m rfl
  have hgt : 2 * k < i := by
    by_contra hc
    exact hk.2.2 i hi1 (by omega) hqi
  have hne : i ≠ 2 * k + 1 := by
    intro hc
    rw [hc, hak] at hai
    have h3 : 2 * q ≤ m * q := Nat.mul_le_mul_right q hm
    have h4 : 2 ≤ q := hq.two_le
    omega
  rcases Nat.even_or_odd' i with ⟨l, hl | hl⟩
  · exfalso
    obtain ⟨l', rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    have hrel : a (2 * l' + 2) = Nat.lcm (a (2 * l' + 1)) (a (l' + 1)) :=
      ha.1.2.2 l' (by omega)
    have hi' : i = 2 * l' + 2 := by omega
    rw [hi', hrel] at hai
    have hd : a (l' + 1) ∣ m * q := by
      rw [← hai]
      exact Nat.dvd_lcm_right _ _
    have hnq : ¬ q ∣ a (l' + 1) := hk.2.2 (l' + 1) (by omega) (by omega)
    have hcop : Nat.Coprime (a (l' + 1)) q :=
      Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hq).mpr hnq)
    have hdm : a (l' + 1) ∣ m := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
    have hle : a (l' + 1) ≤ m := Nat.le_of_dvd (by omega) hdm
    have hgt2 := hN (l' + 1) (by omega)
    omega
  · refine ⟨l, by omega, by omega, ?_⟩
    rw [← hl]
    exact hai

/-- Claim C. From `mul_odd_index` (with `k = J q`) and `le_prime` (with `n = l`): some
`i' ≤ 2l` has `p ∣ a i'`, hence `2 * J p < i' ≤ 2 * l < 4 * J q`. -/
theorem claim_C {a : ℕ → ℕ} (ha : IsLexEarliest a) {m : ℕ} (hm : 2 ≤ m)
    (hno : ∀ n, 1 ≤ n → a n ≠ m) (J : ℕ → ℕ)
    (hJ : ∀ p, p.Prime → 3 ≤ p → FirstIndex a p (J p)) :
    ∃ Q0, ∀ q, q.Prime → Q0 ≤ q → ∀ p, p.Prime → 3 ≤ p → p < m * q → J p < 2 * J q := by
  obtain ⟨N, _, hN⟩ := eventually_gt ha.1 m
  obtain ⟨Q0, hQm, hQ3, hQ⟩ := prime_index_large a m N
  refine ⟨Q0, ?_⟩
  intro q hq hQq p hp hp3 hpq
  have hFq : FirstIndex a q (J q) := hJ q hq (by omega)
  have hNk : N ≤ J q := hQ q (J q) hQq hFq
  obtain ⟨l, hl1, hl2, hl3⟩ := mul_odd_index ha hm hno hN hq (by omega) hFq hNk
  by_contra hcon
  have hle : a (2 * l + 1) ≤ p := by
    refine le_prime ha hp (by omega) ?_
    intro i hi1 hi2
    exact (hJ p hp hp3).2.2 i hi1 (by omega)
  omega

/-! Part 4: Bertrand iteration and summability -/

/-- `Nat.exists_prime_lt_and_le_two_mul (3*q-1)`. -/
theorem bertrand_three {q : ℕ} (hq : 1 ≤ q) : ∃ r, r.Prime ∧ 3 * q ≤ r ∧ r < 6 * q := by
  obtain ⟨r, hr, h1, h2⟩ := Nat.exists_prime_lt_and_le_two_mul (3 * q - 1) (by omega)
  exact ⟨r, hr, by omega, by omega⟩

/-- Iterate `bertrand_three` from a prime `s 0 ≥ max Q0 3`, with `C = J (s 0)`; state the
recursion on the subtype of primes `≥ max Q0 3`, or choose a step function. -/
theorem prime_chain (J : ℕ → ℕ) (Q0 : ℕ)
    (h : ∀ q, q.Prime → Q0 ≤ q → ∀ p, p.Prime → 3 ≤ p → p < 6 * q → J p < 2 * J q) :
    ∃ (s : ℕ → ℕ) (C : ℕ), ∀ j, (s j).Prime ∧ Q0 ≤ s j ∧ 3 ^ j ≤ s j ∧ J (s j) ≤ 2 ^ j * C := by
  have hstep : ∀ q : ℕ, ∃ r : ℕ, 1 ≤ q → r.Prime ∧ 3 * q ≤ r ∧ r < 6 * q := by
    intro q
    by_cases hq : 1 ≤ q
    · obtain ⟨r, hr⟩ := bertrand_three hq
      exact ⟨r, fun _ => hr⟩
    · exact ⟨0, fun h1 => absurd h1 hq⟩
  choose f hf using hstep
  obtain ⟨s0, hs0, hp0⟩ := Nat.exists_infinite_primes (Q0 + 3)
  have key : ∀ j : ℕ, (f^[j] s0).Prime ∧ Q0 ≤ f^[j] s0 ∧ 3 ≤ f^[j] s0 ∧ 3 ^ j ≤ f^[j] s0 ∧
      J (f^[j] s0) ≤ 2 ^ j * J s0 := by
    intro j
    induction j with
    | zero =>
      refine ⟨hp0, ?_, ?_, ?_, ?_⟩
      · show Q0 ≤ s0
        omega
      · show 3 ≤ s0
        omega
      · show 3 ^ 0 ≤ s0
        simp only [pow_zero]
        omega
      · show J s0 ≤ 2 ^ 0 * J s0
        simp
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      generalize f^[j] s0 = x at ih
      obtain ⟨i1, i2, i3, i4, i5⟩ := ih
      obtain ⟨k1, k2, k3⟩ := hf x (by omega)
      have hJ := h x i1 i2 (f x) k1 (by omega) k3
      refine ⟨k1, by omega, by omega, ?_, ?_⟩
      · rw [pow_succ]
        omega
      · have e : 2 ^ (j + 1) * J s0 = 2 * (2 ^ j * J s0) := by ring
        rw [e]
        omega
  exact ⟨fun j => f^[j] s0, J s0, fun j =>
    ⟨(key j).1, (key j).2.1, (key j).2.2.2.1, (key j).2.2.2.2⟩⟩

/-- Least `j` with `p < 6 * s j` (`Nat.find`; exists as `p < 3^p`). Then
`J p + 1 ≤ 2 * J (s j) ≤ 2^(j+1) * C`. `j = 0`: cube `≤ 8 C^3`. `j = i+1`: `3^i ≤ s i ≤ p`,
cube `≤ 64 C^3 8^i ≤ 64 C^3 9^i ≤ 64 C^3 p^2`. So `K = 64 * C^3`. -/
theorem cube_bound (J : ℕ → ℕ) (Q0 : ℕ)
    (h : ∀ q, q.Prime → Q0 ≤ q → ∀ p, p.Prime → 3 ≤ p → p < 6 * q → J p < 2 * J q) :
    ∃ K : ℕ, ∀ p, p.Prime → 3 ≤ p → (J p + 1) ^ 3 ≤ K * p ^ 2 := by
  classical
  obtain ⟨s, C, hs⟩ := prime_chain J Q0 h
  refine ⟨64 * C ^ 3, fun p hp hp3 => ?_⟩
  have hlt3 : ∀ n : ℕ, n < 3 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [pow_succ]
      omega
  have hex : ∃ j, p < 6 * s j := by
    refine ⟨p, ?_⟩
    have h1 := hlt3 p
    have h2 := (hs p).2.2.1
    omega
  obtain ⟨j, hj, hmin⟩ : ∃ j, p < 6 * s j ∧ ∀ i, i < j → ¬ p < 6 * s i :=
    ⟨Nat.find hex, Nat.find_spec hex, fun i hi => Nat.find_min hex hi⟩
  obtain ⟨a1, a2, a3, a4⟩ := hs j
  have hJ := h (s j) a1 a2 p hp hp3 hj
  have hb : J p + 1 ≤ 2 * (2 ^ j * C) := by omega
  have hc : (J p + 1) ^ 3 ≤ (2 * (2 ^ j * C)) ^ 3 := Nat.pow_le_pow_left hb 3
  rcases j with _ | i
  · have e : (2 * (2 ^ 0 * C)) ^ 3 = 8 * C ^ 3 := by ring
    rw [e] at hc
    have h1 : 8 * C ^ 3 ≤ 64 * C ^ 3 := Nat.mul_le_mul_right _ (by norm_num)
    have h2 : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc (J p + 1) ^ 3 ≤ 64 * C ^ 3 := hc.trans h1
      _ = 64 * C ^ 3 * 1 := (Nat.mul_one _).symm
      _ ≤ 64 * C ^ 3 * p ^ 2 := Nat.mul_le_mul_left _ h2
  · have h1 : 3 ^ i ≤ p := by
      have h2 := hmin i (Nat.lt_succ_self i)
      have h3 := (hs i).2.2.1
      omega
    have e : (2 * (2 ^ (i + 1) * C)) ^ 3 = 64 * C ^ 3 * 8 ^ i := by
      have e1 : (8 : ℕ) ^ i = (2 ^ i) ^ 3 := by
        rw [← pow_mul, Nat.mul_comm i 3, pow_mul]
        norm_num
      rw [e1, pow_succ]
      ring
    rw [e] at hc
    have h4 : (8 : ℕ) ^ i ≤ 9 ^ i := Nat.pow_le_pow_left (by norm_num) i
    have h5 : (9 : ℕ) ^ i = (3 ^ i) ^ 2 := by
      rw [← pow_mul, Nat.mul_comm i 2, pow_mul]
      norm_num
    have h6 : (3 ^ i) ^ 2 ≤ p ^ 2 := Nat.pow_le_pow_left h1 2
    have h7 : (8 : ℕ) ^ i ≤ p ^ 2 := by
      rw [h5] at h4
      exact h4.trans h6
    exact hc.trans (Nat.mul_le_mul_left _ h7)

/-- `1/p ≤ √K * (g p + 1)^(-3/2)`; the right side is summable over primes
(`Real.summable_one_div_nat_rpow` or `Real.summable_nat_rpow`, shifted by one through
`summable_nat_add_iff`, then `Summable.comp_injective`), against
`Nat.Primes.not_summable_one_div`. -/
theorem no_injection (g : Nat.Primes → ℕ) (hg : Function.Injective g) (K : ℕ)
    (h : ∀ p : Nat.Primes, (g p + 1) ^ 3 ≤ K * (p : ℕ) ^ 2) : False := by
  have hsum : Summable (fun n : ℕ => 1 / (n : ℝ) ^ (3 / 2 : ℝ)) :=
    Real.summable_one_div_nat_rpow.2 (by norm_num)
  have hinj : Function.Injective (fun p : Nat.Primes => g p + 1) :=
    fun p q hpq => hg (Nat.succ_injective hpq)
  have hsum2 : Summable (fun p : Nat.Primes =>
      Real.sqrt (K : ℝ) * (1 / ((g p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ))) :=
    (hsum.comp_injective hinj).mul_left (Real.sqrt (K : ℝ))
  refine Nat.Primes.not_summable_one_div (Summable.of_nonneg_of_le ?_ ?_ hsum2)
  · intro p
    positivity
  · intro p
    have hp : (0 : ℝ) < ((p : ℕ) : ℝ) := by
      exact_mod_cast p.2.pos
    have hn : (0 : ℝ) < ((g p + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_pos (g p)
    have hx : (0 : ℝ) < ((g p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
    have hK : (0 : ℝ) ≤ (K : ℝ) := Nat.cast_nonneg K
    have hy : (0 : ℝ) ≤ Real.sqrt (K : ℝ) * ((p : ℕ) : ℝ) :=
      mul_nonneg (Real.sqrt_nonneg _) hp.le
    have hx2 : (((g p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = ((g p + 1 : ℕ) : ℝ) ^ 3 := by
      rw [← Real.rpow_natCast (((g p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ)) 2, ← Real.rpow_mul hn.le,
        ← Real.rpow_natCast ((g p + 1 : ℕ) : ℝ) 3]
      norm_num
    have hy2 : (Real.sqrt (K : ℝ) * ((p : ℕ) : ℝ)) ^ 2 = (K : ℝ) * ((p : ℕ) : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hK]
    have hle : ((g p + 1 : ℕ) : ℝ) ^ 3 ≤ (K : ℝ) * ((p : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast h p
    rw [← hx2, ← hy2] at hle
    have hxy : ((g p + 1 : ℕ) : ℝ) ^ (3 / 2 : ℝ) ≤ Real.sqrt (K : ℝ) * ((p : ℕ) : ℝ) := by
      by_contra hlt
      have hlt' := lt_of_not_ge hlt
      nlinarith [mul_pos (sub_pos.2 hlt') (add_pos_of_pos_of_nonneg hx hy)]
    show 1 / ((p : ℕ) : ℝ) ≤ _
    rw [mul_one_div, div_le_div_iff₀ hp hx, one_mul]
    exact hxy

/-- `g p = if p = 2 then 0 else J p + 1` is injective and
`(J p + 2)^3 ≤ 8 * (J p + 1)^3 ≤ 8 * K * p^2`; apply `no_injection` with `8*K+1`. -/
theorem no_slow (J : ℕ → ℕ) (Q0 : ℕ)
    (hinj : ∀ p q, p.Prime → 3 ≤ p → q.Prime → 3 ≤ q → J p = J q → p = q)
    (h : ∀ q, q.Prime → Q0 ≤ q → ∀ p, p.Prime → 3 ≤ p → p < 6 * q → J p < 2 * J q) :
    False := by
  classical
  obtain ⟨K, hK⟩ := cube_bound J Q0 h
  have h3 : ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → 3 ≤ (p : ℕ) := by
    intro p hp
    have := p.2.two_le
    omega
  obtain ⟨g, hg2, hg3⟩ : ∃ g : Nat.Primes → ℕ, (∀ p : Nat.Primes, (p : ℕ) = 2 → g p = 0) ∧
      ∀ p : Nat.Primes, (p : ℕ) ≠ 2 → g p = J (p : ℕ) + 1 :=
    ⟨fun p => if (p : ℕ) = 2 then 0 else J (p : ℕ) + 1,
      fun p hp => by simp [hp], fun p hp => by simp [hp]⟩
  refine no_injection g ?_ (8 * K + 1) ?_
  · intro p q hpq
    apply Subtype.ext
    by_cases hp : (p : ℕ) = 2
    · by_cases hq : (q : ℕ) = 2
      · exact hp.trans hq.symm
      · rw [hg2 p hp, hg3 q hq] at hpq
        omega
    · by_cases hq : (q : ℕ) = 2
      · rw [hg3 p hp, hg2 q hq] at hpq
        omega
      · rw [hg3 p hp, hg3 q hq] at hpq
        exact hinj p q p.2 (h3 p hp) q.2 (h3 q hq) (by omega)
  · intro p
    by_cases hp : (p : ℕ) = 2
    · rw [hg2 p hp, hp]
      omega
    · rw [hg3 p hp]
      have h1 := hK p p.2 (h3 p hp)
      have h2 : (J (p : ℕ) + 1 + 1) ^ 3 ≤ (2 * (J (p : ℕ) + 1)) ^ 3 :=
        Nat.pow_le_pow_left (by omega) 3
      calc (J (p : ℕ) + 1 + 1) ^ 3 ≤ (2 * (J (p : ℕ) + 1)) ^ 3 := h2
        _ = 8 * (J (p : ℕ) + 1) ^ 3 := by ring
        _ ≤ 8 * (K * (p : ℕ) ^ 2) := Nat.mul_le_mul_left _ h1
        _ = 8 * K * (p : ℕ) ^ 2 := (Nat.mul_assoc _ _ _).symm
        _ ≤ (8 * K + 1) * (p : ℕ) ^ 2 := Nat.mul_le_mul_right _ (Nat.le_succ _)

end OMA.A372127

/-- Every positive integer occurs in the lexicographically earliest valid sequence. -/
theorem OMA.solution : type_of% @OMA.S_oeis_a372127.main := by
  intro a ha m hm
  by_contra hex
  have hno : ∀ n, 1 ≤ n → a n ≠ m := fun n hn h => hex ⟨n, hn, h⟩
  have hfirst : ∀ p : ℕ, ∃ J : ℕ, p.Prime → 3 ≤ p → OMA.A372127.FirstIndex a p J := by
    intro p
    by_cases hp : p.Prime ∧ 3 ≤ p
    · obtain ⟨J, hJ⟩ := OMA.A372127.prime_first ha hp.1 hp.2
      exact ⟨J, fun _ _ => hJ⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose J hJ using hfirst
  have hm6 : 6 ≤ m := by
    have h1 : m ≠ 1 := fun h => hno 1 (by omega) ((OMA.A372127.lex_one ha).trans h.symm)
    have h2 : m ≠ 2 := fun h => hno 2 (by omega) ((OMA.A372127.lex_two ha).trans h.symm)
    have h3 : m ≠ 3 := fun h => hno 3 (by omega) ((OMA.A372127.lex_three ha).trans h.symm)
    have h4 : m ≠ 4 := fun h => hno 5 (by omega) ((OMA.A372127.lex_five ha).trans h.symm)
    have h5 : m ≠ 5 := fun h =>
      hno (2 * J 5 + 1) (by omega) ((hJ 5 (by norm_num) (by omega)).2.1.trans h.symm)
    omega
  obtain ⟨Q0, hQ⟩ := OMA.A372127.claim_C ha (by omega : 2 ≤ m) hno J hJ
  refine OMA.A372127.no_slow J Q0 ?_ ?_
  · intro p q hp hp3 hq hq3 hpq
    have e1 := (hJ p hp hp3).2.1
    have e2 := (hJ q hq hq3).2.1
    rw [hpq] at e1
    exact e1.symm.trans e2
  · intro q hq hQq p hp hp3 hpq
    exact hQ q hq hQq p hp hp3 (lt_of_lt_of_le hpq (Nat.mul_le_mul_right q hm6))
