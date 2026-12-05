import OMAStatements.S_oeis_a270264

open OMA.S_oeis_a270264

private def ones : ℕ → ℕ
  | 0 => 0
  | n + 1 => 1 + 10 * ones n

private theorem digitSumOnes : ∀ n, digitSum (ones n) = n
  | 0 => rfl
  | n + 1 => by
    simp only [ones, digitSum, Nat.digits_add 10 (by decide) 1 (ones n)
      (by decide) (Or.inl (by decide)), List.sum_cons]
    have h := digitSumOnes n
    unfold digitSum at h
    omega

private theorem existsLargeWithSum (d B : ℕ) (hd : 0 < d) :
    ∃ m > B, digitSum m = d := by
  have hpos : 0 < ones d := by
    cases d with
    | zero => omega
    | succ d => simp [ones]
  refine ⟨10 ^ B * ones d, ?_, ?_⟩
  · calc
      B < 2 ^ B := Nat.lt_two_pow_self
      _ ≤ 10 ^ B := Nat.pow_le_pow_left (by decide) _
      _ ≤ 10 ^ B * ones d := Nat.le_mul_of_pos_right _ hpos
  · unfold digitSum
    rw [Nat.digits_base_pow_mul (b := 10) (by decide) hpos]
    simp only [List.sum_append, List.sum_replicate, nsmul_zero, zero_add]
    exact digitSumOnes d

private theorem primesIncreasing : StrictMono primeAt :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem oddPrimeAt {i : ℕ} (hi : 0 < i) : Odd (primeAt i) := by
  have h2 : primeAt 0 = 2 := Nat.nth_prime_zero_eq_two
  have hi' := primesIncreasing hi
  have hp : (primeAt i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  exact hp.odd_of_ne_two (by omega)

theorem OMA.solution : type_of% @OMA.S_oeis_a270264.main := by
  intro a ⟨ha0, ha1, hgreedy⟩
  have hinj : Function.Injective a := by
    intro i j he
    rcases lt_trichotomy i j with h | rfl | h
    · exact ((hgreedy j).1.2.2 i h he).elim
    · rfl
    · exact ((hgreedy i).1.2.2 j h he.symm).elim
  have digitSumAt {i : ℕ} (hi : 0 < i) : digitSum (a i) = gap (i - 1) := by
    simpa [Nat.ne_of_gt hi] using (hgreedy i).1.2.1
  constructor
  · intro hr d hd hde B
    let M := (Finset.range (B + 2)).sup a
    obtain ⟨m, hm, hsum⟩ := existsLargeWithSum d M hd
    have hmpos : 0 < m := by omega
    have hmr : m ∈ Set.range a := by
      rw [hr]
      exact Or.inr ⟨hmpos, hsum ▸ hde⟩
    obtain ⟨i, rfl⟩ := hmr
    have hi : B + 2 ≤ i := by
      by_contra! hsmall
      have hle : a i ≤ M := Finset.le_sup (f := a) (Finset.mem_range.mpr hsmall)
      omega
    exact ⟨i - 1, by omega, (digitSumAt (by omega)).symm.trans hsum⟩
  · intro hpol
    ext m
    constructor
    · rintro ⟨i, rfl⟩
      by_cases h0 : i = 0
      · subst i
        rw [ha0]
        exact Or.inr (by decide)
      by_cases h1 : i = 1
      · subst i
        simp [ha1]
      have hpos : 0 < i - 1 := by omega
      have hlt := primesIncreasing (Nat.lt_succ_self (i - 1))
      have ho₁ := oddPrimeAt hpos
      have ho₂ := oddPrimeAt (i := i - 1 + 1) (by omega)
      obtain ⟨u, hu⟩ := ho₁
      obtain ⟨v, hv⟩ := ho₂
      have hsum := digitSumAt (by omega : 0 < i)
      exact Or.inr ⟨(hgreedy i).1.1, ⟨v - u, by unfold gap at hsum; omega⟩⟩
    · intro hm
      rcases hm with h | ⟨hpos, he⟩
      · subst m
        exact ⟨1, ha1⟩
      by_contra! hmissing
      have hnonzero : 0 < digitSum m := by
        obtain ⟨d, hd, hdpos⟩ : ∃ d, d ∈ Nat.digits 10 m ∧ 0 < d := by
          have hlast := Nat.getLast_digit_ne_zero 10 (Nat.ne_of_gt hpos)
          exact ⟨_, List.getLast_mem _, Nat.pos_of_ne_zero hlast⟩
        exact hdpos.trans_le (List.le_sum_of_mem hd)
      let s := a ⁻¹' Set.Iic m
      have hs : s.Finite := (Set.finite_Iic m).preimage hinj.injOn
      obtain ⟨B, hB⟩ := hs.bddAbove
      obtain ⟨i, hi, hgap⟩ := hpol (digitSum m) hnonzero he (B + 1)
      have hmem : m ∈ {x | 0 < x ∧
          digitSum x = (if i + 1 = 0 then 2 else gap ((i + 1) - 1)) ∧
          ∀ j < i + 1, a j ≠ x} := by
        refine ⟨hpos, ?_, fun j _ h => hmissing ⟨j, h⟩⟩
        simpa using hgap.symm
      have hle : a (i + 1) ≤ m := (hgreedy (i + 1)).2 hmem
      have hidx := hB (show i + 1 ∈ s from hle)
      omega
