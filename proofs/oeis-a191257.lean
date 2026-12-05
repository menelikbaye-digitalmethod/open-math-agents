import OMAStatements.S_oeis_a191257
/-!
# A191257 and valuation classes

Jianing Song's description of A191257 by the 2-adic valuation is recorded at
https://oeis.org/A191257. The binary recursion cycles through the three
nonzero symbols as the valuation grows. The greedy rule for A067368 admits
precisely the residue-one class because products of two or three such terms
land in the other classes. Multiplication by two and four then identifies
the increasing enumerations.
-/

namespace OMA.A191257Proof

open OMA.S_oeis_a191257

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def digit (v : ℕ) : ℕ := if v = 0 then 0 else (v - 1) % 3 + 1

private lemma advance_digit (v : ℕ) : advance (digit v) = digit (v + 1) := by
  by_cases h : v = 0
  · subst v
    decide
  have h' : v + 1 ≠ 0 := by omega
  simp only [advance, digit, if_neg h, if_neg h', Nat.add_sub_cancel]
  split <;> omega

private lemma val_two_mul {n : ℕ} (hn : n ≠ 0) : padicValNat 2 (2 * n) = padicValNat 2 n + 1 := by
  rw [padicValNat.mul (by decide : 2 ≠ 0) hn, padicValNat_self, Nat.add_comm]

private lemma symbol_eq_digit (n : ℕ) : symbol n = digit (padicValNat 2 n) := by
  induction n using Nat.binaryRec with
  | zero => decide
  | bit b n ih =>
    cases b
    · by_cases hn : n = 0
      · subst n
        decide
      change symbol (2 * n) = digit (padicValNat 2 (2 * n))
      have hs : symbol (2 * n) = advance (symbol n) := by
        change symbol (Nat.bit false n) = _
        unfold symbol
        rw [Nat.binaryRec_eq false n (Or.inr fun he => (hn he).elim)]
        simp [hn]
      rw [hs, ih, val_two_mul hn, advance_digit]
    · have odd : ¬ 2 ∣ Nat.bit true n := by
        change ¬ 2 ∣ 2 * n + 1
        omega
      rw [padicValNat.eq_zero_of_not_dvd odd]
      unfold symbol
      rw [Nat.binaryRec_eq true n (Or.inl rfl)]
      rfl

private lemma digit_one (v : ℕ) : digit v = 1 ↔ v % 3 = 1 := by
  unfold digit
  split <;> omega

private lemma digit_two (v : ℕ) : digit v = 2 ↔ v % 3 = 2 := by
  unfold digit
  split <;> omega

private lemma digit_zero_or_three (v : ℕ) : digit v = 0 ∨ digit v = 3 ↔ v % 3 = 0 := by
  unfold digit
  split <;> omega

private def admitted (n : ℕ) : Prop := n ≠ 0 ∧ padicValNat 2 n % 3 = 1

private def base (n : ℕ) : Prop := n ≠ 0 ∧ padicValNat 2 n % 3 = 0

private lemma first_positions (n : ℕ) : symbol (2 * n) = 1 ↔ base n := by
  by_cases h : n = 0
  · subst n
    simp [base, symbol, Nat.binaryRec_zero]
  rw [symbol_eq_digit, digit_one, val_two_mul h]
  unfold base
  omega

private lemma next_admissible (n : ℕ) (A : Finset ℕ)
    (hA : ∀ m, m ∈ A ↔ m < n ∧ admitted m) :
    admissible (· ∈ A) n ↔ admitted n := by
  change (n ≠ 0 ∧ 2 ∣ n ∧ _) ↔ admitted n
  constructor
  · rintro ⟨hn, hd, hp⟩
    refine ⟨hn, ?_⟩
    have hv : 1 ≤ padicValNat 2 n := one_le_padicValNat_of_dvd hn hd
    by_contra he
    have hn0 : 0 < n := by omega
    have ha : admitted 2 := ⟨by decide, by rw [padicValNat_self]⟩
    by_cases htwo : padicValNat 2 n % 3 = 2
    · have enough : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn).2 (by omega)
      have hn4 : 4 ≤ n := Nat.le_of_dvd hn0 enough
      have half : admitted (n / 2) := ⟨by omega, by
        rw [padicValNat.div hd]
        omega⟩
      exact hp (Or.inl ⟨2, n / 2, (hA _).2 ⟨by omega, ha⟩,
        (hA _).2 ⟨by omega, half⟩, Nat.mul_div_cancel' hd⟩)
    · have enough : 2 ^ 3 ∣ n := (padicValNat_dvd_iff_le hn).2 (by omega)
      have hn8 : 8 ≤ n := Nat.le_of_dvd hn0 enough
      have hd4 : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn).2 (by omega)
      have quarter : admitted (n / 4) := ⟨by omega, by
        change padicValNat 2 (n / 2 ^ 2) % 3 = 1
        rw [padicValNat.div_pow hd4]
        omega⟩
      have hm := (hA 2).2 ⟨by omega, ha⟩
      exact hp (Or.inr ⟨2, 2, n / 4, hm, hm,
        (hA _).2 ⟨by omega, quarter⟩, Nat.mul_div_cancel' hd4⟩)
  · rintro ⟨hn, hv⟩
    refine ⟨hn, dvd_of_one_le_padicValNat (by omega), ?_⟩
    rintro (⟨a,b,ha,hb,rfl⟩ | ⟨a,b,c,ha,hb,hc,rfl⟩)
    · obtain ⟨ha0, ha1⟩ := ((hA _).mp ha).2
      obtain ⟨hb0, hb1⟩ := ((hA _).mp hb).2
      rw [padicValNat.mul ha0 hb0] at hv
      omega
    · obtain ⟨ha0, ha1⟩ := ((hA _).mp ha).2
      obtain ⟨hb0, hb1⟩ := ((hA _).mp hb).2
      obtain ⟨hc0, hc1⟩ := ((hA _).mp hc).2
      rw [padicValNat.mul (mul_ne_zero ha0 hb0) hc0, padicValNat.mul ha0 hb0] at hv
      omega

private lemma greedy_spec (N n : ℕ) : n ∈ greedyPrefix N ↔ n < N ∧ admitted n := by
  induction N generalizing n with
  | zero => simp [greedyPrefix]
  | succ N ih =>
    rw [greedyPrefix]
    have h := next_admissible N (greedyPrefix N) ih
    · rw [h]
      by_cases hN : admitted N
      · rw [if_pos hN, Finset.mem_insert, ih]
        constructor
        · rintro (rfl | ⟨hl, ha⟩)
          · exact ⟨by omega, hN⟩
          · exact ⟨by omega, ha⟩
        · rintro ⟨hl, ha⟩
          by_cases he : n = N
          · exact Or.inl he
          · exact Or.inr ⟨by omega, ha⟩
      · rw [if_neg hN, ih]
        constructor
        · rintro ⟨hl, ha⟩
          exact ⟨by omega, ha⟩
        · rintro ⟨hl, ha⟩
          have hne : n ≠ N := fun e => hN (e ▸ ha)
          exact ⟨by omega, ha⟩

private lemma base_infinite : (Set.ofPred base).Infinite := by
  let f := fun i : ℕ => 2 ^ (3 * i)
  have fm : StrictMono f := by
    intro a b h
    exact Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
  apply (Set.infinite_range_of_injective fm.injective).mono
  rintro n ⟨i, rfl⟩
  exact ⟨pow_ne_zero _ (by decide), by change padicValNat 2 (2 ^ (3*i)) % 3 = 0; rw [padicValNat.prime_pow]; omega⟩

private lemma nth_multiple {q : ℕ → Prop} {c : ℕ} (hc : 0 < c)
    (hq : ∀ n, q n ↔ ∃ m, base m ∧ n = c * m) (j : ℕ) :
    c * Nat.nth base j = Nat.nth q j := by
  have hm : StrictMono (fun n : ℕ => c * n) := fun _ _ h => Nat.mul_lt_mul_of_pos_left h hc
  have hInf : (Set.ofPred q).Infinite := by
    have hi := base_infinite.image (s := Set.ofPred base) hm.injective.injOn
    apply hi.mono
    rintro n ⟨m, hp, rfl⟩
    exact (hq _).2 ⟨m, hp, rfl⟩
  have he : (fun n => q (c*n)) = base := by
    funext n
    apply propext
    rw [hq]
    constructor
    · rintro ⟨m, hb, he⟩
      exact hm.injective he ▸ hb
    · exact fun hb => ⟨n, hb, rfl⟩
  rw [← he]
  apply Nat.nth_comp_of_strictMono hm
  · intro n hn
    obtain ⟨m, _, rfl⟩ := (hq _).mp hn
    exact ⟨m, rfl⟩
  · intro h
    exact (hInf h).elim

private lemma admits_multiple (n : ℕ) : admitted n ↔ ∃ m, base m ∧ n = 2 * m := by
  constructor
  · rintro ⟨hn, hv⟩
    have hd : 2 ∣ n := dvd_of_one_le_padicValNat (by omega)
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by omega
    rw [val_two_mul hm] at hv
    exact ⟨m, ⟨hm, by omega⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hv⟩, rfl⟩
    exact ⟨by omega, by rw [val_two_mul hm]; omega⟩

private lemma digit_two_multiple (n : ℕ) : symbol n = 2 ↔ ∃ m, base m ∧ n = 4 * m := by
  rw [symbol_eq_digit, digit_two]
  constructor
  · intro hv
    have hn : n ≠ 0 := by intro h; subst n; simp at hv
    have hd : 2 ^ 2 ∣ n := (padicValNat_dvd_iff_le hn).2 (by omega)
    obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := by omega
    rw [padicValNat.mul (by decide : 2 ^ 2 ≠ 0) hm, padicValNat.prime_pow] at hv
    exact ⟨m, ⟨hm, by omega⟩, rfl⟩
  · rintro ⟨m, ⟨hm, hv⟩, rfl⟩
    change padicValNat 2 (2 ^ 2 * m) % 3 = 2
    rw [padicValNat.mul (by decide : 2 ^ 2 ≠ 0) hm, padicValNat.prime_pow]
    omega

theorem exactProof :
    (∀ n : ℕ, symbol (2 * n) = 1 ↔ 0 < n ∧ (symbol n = 0 ∨ symbol n = 3)) ∧
    (∀ j : ℕ, 2 * a191257 j = a067368 j ∧ 4 * a191257 j = a213258 j) := by
  constructor
  · intro n
    rw [first_positions, symbol_eq_digit, digit_zero_or_three]
    unfold base
    omega
  · intro j
    have h1 : (fun n => symbol (2*n) = 1) = base := by
      funext n
      exact propext (first_positions n)
    have h2 : (fun n => n ∈ greedyPrefix (n+1)) = admitted := by
      funext n
      rw [greedy_spec]
      simp
    unfold a191257 a067368 a213258
    rw [h1, h2]
    exact ⟨nth_multiple (by decide) admits_multiple j, nth_multiple (by decide) digit_two_multiple j⟩

end OMA.A191257Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a191257.main := OMA.A191257Proof.exactProof
