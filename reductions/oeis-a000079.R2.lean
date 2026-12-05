import OMAStatements.S_oeis_a000079

-- Reduction oeis-a000079.R2 of A000079: Powers of 2: a(n) = 2^n.
-- Credit: @dongbei-vb
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a000079_R2

open OMA.S_oeis_a000079

/-- A hailstone step with the mandatory division by two included after an odd step. -/
private def shortcut (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

private def hardResidues : List ℕ :=
  [27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223, 231, 239, 251, 255]

/-- The residue classes left after the first eight shortcut steps of the descent sieve. -/
private def survivesDescentSieve (n : ℕ) : Prop :=
  n % 256 ∈ hardResidues

/-- The initial run of odd shortcut inputs ends at a multiple of four. -/
private def hasEvenPairAfterOddRun (n : ℕ) : Prop :=
  ∃ j : ℕ, (∀ i < j, (shortcut^[i] n) % 2 = 1) ∧ (shortcut^[j] n) % 4 = 0

/-- The trajectory meets that of a smaller positive start coprime to three. -/
private def mergesWithSmallerCoprime (n : ℕ) : Prop :=
  ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ shortcut^[k] n = shortcut^[l] m

private theorem shortcut_even {n : ℕ} (h : n % 2 = 0) : shortcut n = n / 2 := by
  simp [shortcut, h]

private theorem shortcut_odd {n : ℕ} (h : n % 2 ≠ 0) : shortcut n = (3 * n + 1) / 2 := by
  simp [shortcut, h]

private theorem shortcut_pos {n : ℕ} (hn : 0 < n) : 0 < shortcut n := by
  unfold shortcut
  split <;> omega

private theorem shortcut_coprime {n : ℕ} (hn : n % 3 ≠ 0) : shortcut n % 3 ≠ 0 := by
  unfold shortcut
  split <;> omega

private theorem iterate_pos_coprime {n : ℕ} (hn : 0 < n) (hc : n % 3 ≠ 0) (k : ℕ) :
    0 < shortcut^[k] n ∧ (shortcut^[k] n) % 3 ≠ 0 := by
  induction k with
  | zero => exact ⟨hn, hc⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact ⟨shortcut_pos ih.1, shortcut_coprime ih.2⟩

private def reachesOne (n : ℕ) : Prop :=
  ∃ k : ℕ, shortcut^[k] n = 1

private theorem reachesOne_step (n : ℕ) : reachesOne (shortcut n) ↔ reachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, by rwa [Function.iterate_succ_apply]⟩
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change n = 1 at hk
      subst n
      exact ⟨1, by decide⟩
    | succ k => exact ⟨k, by rwa [Function.iterate_succ_apply] at hk⟩

private theorem reachesOne_iterate (n k : ℕ) : reachesOne (shortcut^[k] n) ↔ reachesOne n := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', reachesOne_step, ih]

private theorem shortcut_as_hailstone_iterate (n : ℕ) :
    ∃ k : ℕ, hailstoneStep^[k] n = shortcut n := by
  by_cases h : n % 2 = 0
  · refine ⟨1, ?_⟩
    simp [hailstoneStep, shortcut, h]
  · refine ⟨2, ?_⟩
    change hailstoneStep (hailstoneStep n) = shortcut n
    have he : (3 * n + 1) % 2 = 0 := by omega
    rw [show hailstoneStep n = 3 * n + 1 by simp [hailstoneStep, h], shortcut_odd h]
    simp [hailstoneStep, he]

private theorem shortcut_iterate_as_hailstone_iterate (n k : ℕ) :
    ∃ l : ℕ, hailstoneStep^[l] n = shortcut^[k] n := by
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ k ih =>
    obtain ⟨l, hl⟩ := ih
    obtain ⟨s, hs⟩ := shortcut_as_hailstone_iterate (shortcut^[k] n)
    exact ⟨s + l, by rw [Function.iterate_add_apply, hl, hs, Function.iterate_succ_apply']⟩

private theorem shortcut_translate (x r : ℕ) :
    shortcut (2 * x + r) = (if r % 2 = 0 then x else 3 * x) + shortcut r := by
  unfold shortcut
  rw [show (2 * x + r) % 2 = r % 2 by omega]
  split_ifs <;> omega

private def oddCount (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => oddCount r j + if (shortcut^[j] r) % 2 = 0 then 0 else 1

/-- A shared prefix of at least j low bits determines the affine form of j iterates. -/
private theorem shortcut_lift (d q r j : ℕ) (hj : j ≤ d) :
    shortcut^[j] (2 ^ d * q + r) =
      2 ^ (d - j) * (3 ^ oddCount r j * q) + shortcut^[j] r := by
  induction j with
  | zero => simp [oddCount]
  | succ j ih =>
    have hd : d - j = d - (j + 1) + 1 := by omega
    rw [Function.iterate_succ_apply' shortcut j (2 ^ d * q + r), ih (by omega),
      hd, pow_succ', Nat.mul_assoc, shortcut_translate, Function.iterate_succ_apply' shortcut j r]
    by_cases h : (shortcut^[j] r) % 2 = 0
    · simp [oddCount, h]
    · simp [oddCount, h, pow_succ]
      ring

private def slope (r j : ℕ) : ℕ :=
  2 ^ (8 - j) * 3 ^ oddCount r j

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
private theorem descent_certificate :
    ∀ r : Fin 256, r.val ∈ hardResidues ∨
      ∃ j : Fin 9, slope r.val j.val < 256 ∧ (shortcut^[j.val] r.val) ≤ r.val ∧
        ((shortcut^[j.val] r.val) < r.val ∨ r.val ≤ 1) := by
  decide

private theorem descent_of_residue {n : ℕ} (hn : 1 < n) (hr : ¬ survivesDescentSieve n) :
    ∃ k : ℕ, shortcut^[k] n < n := by
  let r := n % 256
  let q := n / 256
  have hsplit : n = 2 ^ 8 * q + r := by
    change n = 256 * (n / 256) + n % 256
    omega
  rcases descent_certificate ⟨r, Nat.mod_lt _ (by decide)⟩ with h | ⟨j, hs, hb, hstrict⟩
  · exact False.elim (hr h)
  · have hj : j.val ≤ 8 := by have := j.isLt; omega
    change slope r j.val < 256 at hs
    change shortcut^[j.val] r ≤ r at hb
    change shortcut^[j.val] r < r ∨ r ≤ 1 at hstrict
    have hline : shortcut^[j.val] n = slope r j.val * q + shortcut^[j.val] r := by
      conv_lhs => rw [hsplit, shortcut_lift 8 q r j.val hj]
      simp only [slope, Nat.mul_assoc]
    refine ⟨j.val, ?_⟩
    rw [hline, hsplit]
    change slope r j.val * q + shortcut^[j.val] r < 256 * q + r
    rcases hstrict with hstrict | hsmall
    · have hmul := Nat.mul_le_mul_right q (Nat.le_of_lt hs)
      omega
    · have hq : 0 < q := by
        change n = 256 * q + r at hsplit
        omega
      have hmul := Nat.mul_lt_mul_of_pos_right hs hq
      omega

private theorem survives_mod_four {n : ℕ} (h : survivesDescentSieve n) : n % 4 = 3 := by
  simp [survivesDescentSieve, hardResidues] at h
  omega

/-- The odd one-step preimage is itself coprime to three in these two classes. -/
private theorem merge_preimage_mod_nine {n : ℕ} (hn : 1 < n) (hr : n % 9 = 2 ∨ n % 9 = 8) :
    mergesWithSmallerCoprime n := by
  let m := (2 * n - 1) / 3
  have hodd : m % 2 ≠ 0 := by dsimp [m]; omega
  have hm : 0 < m ∧ m < n ∧ m % 3 ≠ 0 := by dsimp [m]; omega
  refine ⟨m, 0, 1, hm.1, hm.2.1, hm.2.2, ?_⟩
  change n = shortcut m
  rw [shortcut_odd hodd]
  dsimp [m]
  omega

/-- Two odd shortcut steps and one even step map the smaller preimage to n. -/
private theorem merge_preimage_mod_twenty_seven {n : ℕ} (hr : n % 27 = 13 ∨ n % 27 = 22) :
    mergesWithSmallerCoprime n := by
  let q := n / 9
  let m := 8 * q + 3
  have hm : 0 < m ∧ m < n ∧ m % 3 ≠ 0 := by dsimp [m, q]; omega
  have h₁ : shortcut m = 12 * q + 5 := by
    rw [shortcut_odd (by dsimp [m]; omega)]
    dsimp [m]
    omega
  have h₂ : shortcut (12 * q + 5) = 18 * q + 8 := by
    rw [shortcut_odd (by omega)]
    omega
  have h₃ : shortcut (18 * q + 8) = n := by
    rw [shortcut_even (by omega)]
    dsimp [q]
    omega
  refine ⟨m, 0, 3, hm.1, hm.2.1, hm.2.2, ?_⟩
  change n = shortcut (shortcut (shortcut m))
  rw [h₁, h₂, h₃]

/-- Five odd shortcuts, one even, one odd, and two even shortcuts send
`512 * q + 287` to `729 * q + 410`. -/
private theorem preimage_progression (q : ℕ) :
    shortcut^[9] (512 * q + 287) = 729 * q + 410 := by
  have h := shortcut_lift 9 q 287 9 (by decide)
  have hpow : (2 : ℕ) ^ 9 = 512 := by norm_num
  have hcount : 3 ^ oddCount 287 9 = 729 := by decide
  have hstep : shortcut^[9] 287 = 410 := by decide
  rw [hpow, hcount, hstep] at h
  simpa only [Nat.sub_self, pow_zero, one_mul] using h

private theorem merge_preimage_mod_2187 {n : ℕ} (hr : n % 2187 = 410 ∨ n % 2187 = 1139) :
    mergesWithSmallerCoprime n := by
  have hmerge (q : ℕ) (hq : q % 3 ≠ 2) : mergesWithSmallerCoprime (729 * q + 410) := by
    refine ⟨512 * q + 287, 0, 9, by omega, by omega, by omega, ?_⟩
    exact (preimage_progression q).symm
  rcases hr with hr | hr
  · rw [show n = 729 * (3 * (n / 2187)) + 410 by omega]
    exact hmerge _ (by omega)
  · rw [show n = 729 * (3 * (n / 2187) + 1) + 410 by omega]
    exact hmerge _ (by omega)

private theorem shortcut_odd_coupling (y : ℕ) (h : y % 2 ≠ 0) :
    shortcut (3 * y + 2) = 3 * shortcut y + 2 := by
  rw [shortcut_odd (by omega), shortcut_odd h]
  omega

private theorem even_pair_merges (y : ℕ) (h : (3 * y + 2) % 4 = 0) :
    shortcut^[2] (3 * y + 2) = shortcut^[2] y := by
  have hy : y % 4 = 2 := by omega
  change shortcut (shortcut (3 * y + 2)) = shortcut (shortcut y)
  rw [shortcut_even (show (3 * y + 2) % 2 = 0 by omega),
    shortcut_even (show ((3 * y + 2) / 2) % 2 = 0 by omega),
    shortcut_even (show y % 2 = 0 by omega), shortcut_odd (show (y / 2) % 2 ≠ 0 by omega)]
  omega

/-- Couple the initial odd block to the one from n / 2. Its first step is already
    a smaller positive start coprime to three, even when n / 2 is divisible by three. -/
private theorem merge_after_odd_run {n : ℕ} (hn : n % 4 = 3) (h : hasEvenPairAfterOddRun n) :
    mergesWithSmallerCoprime n := by
  let m := n / 2
  have hn_eq : n = 2 * m + 1 := by dsimp [m]; omega
  have hm : m % 2 ≠ 0 := by dsimp [m]; omega
  have hsm : 0 < shortcut m ∧ shortcut m < n ∧ shortcut m % 3 ≠ 0 := by
    rw [shortcut_odd hm]
    omega
  obtain ⟨j, hp, he⟩ := h
  cases j with
  | zero =>
    change n % 4 = 0 at he
    omega
  | succ j =>
    have coupled (k : ℕ) (hk : k ≤ j) : shortcut^[k + 1] n = 3 * shortcut^[k] m + 2 := by
      induction k with
      | zero =>
        change shortcut n = 3 * m + 2
        rw [shortcut_odd (by omega), hn_eq]
        omega
      | succ k ih =>
        have hprev := ih (by omega)
        have hpar := hp (k + 1) (by omega)
        rw [hprev] at hpar
        rw [Function.iterate_succ_apply' shortcut (k + 1) n,
          Function.iterate_succ_apply' shortcut k m, hprev]
        exact shortcut_odd_coupling _ (by omega)
    have hc := coupled j (le_refl j)
    rw [hc] at he
    refine ⟨shortcut m, 2 + (j + 1), 1 + j, hsm.1, hsm.2.1, hsm.2.2, ?_⟩
    rw [Function.iterate_add_apply shortcut 2 (j + 1) n, hc,
      even_pair_merges _ he, ← Function.iterate_add_apply,
      show 2 + j = (1 + j) + 1 by omega, Function.iterate_succ_apply]

private theorem merger_or_remaining_case {n : ℕ} (hn : 1 < n) (hc : n % 3 ≠ 0) :
    mergesWithSmallerCoprime n ∨
      (survivesDescentSieve n ∧ ¬ hasEvenPairAfterOddRun n ∧
        ((n % 3 = 1 ∧ n % 27 ≠ 13 ∧ n % 27 ≠ 22) ∨
          (n % 9 = 5 ∧ n % 2187 ≠ 410 ∧ n % 2187 ≠ 1139))) := by
  by_cases hd : survivesDescentSieve n
  · by_cases ho : hasEvenPairAfterOddRun n
    · exact Or.inl (merge_after_odd_run (survives_mod_four hd) ho)
    by_cases h9 : n % 9 = 2 ∨ n % 9 = 8
    · exact Or.inl (merge_preimage_mod_nine hn h9)
    by_cases h27 : n % 27 = 13 ∨ n % 27 = 22
    · exact Or.inl (merge_preimage_mod_twenty_seven h27)
    by_cases h2187 : n % 2187 = 410 ∨ n % 2187 = 1139
    · exact Or.inl (merge_preimage_mod_2187 h2187)
    refine Or.inr ⟨hd, ho, ?_⟩
    by_cases h3 : n % 3 = 1
    · exact Or.inl ⟨h3, fun h => h27 (Or.inl h), fun h => h27 (Or.inr h)⟩
    · exact Or.inr ⟨by omega, fun h => h2187 (Or.inl h), fun h => h2187 (Or.inr h)⟩
  · obtain ⟨k, hk⟩ := descent_of_residue hn hd
    obtain ⟨hp, hm⟩ := iterate_pos_coprime (n := n) (by omega) hc k
    exact Or.inl ⟨shortcut^[k] n, k, 0, hp, hk, hm, rfl⟩

private theorem coprime_reachesOne
    (smaller_merge : ∀ n : ℕ, 1 < n → n % 3 ≠ 0 → mergesWithSmallerCoprime n) :
    ∀ n : ℕ, 0 < n → n % 3 ≠ 0 → reachesOne n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn hc
    by_cases hone : n = 1
    · subst n
      exact ⟨0, rfl⟩
    obtain ⟨m, k, l, hm, hlt, hm3, he⟩ := smaller_merge n (by omega) hc
    have hjoin := (reachesOne_iterate m l).mpr (ih m hlt hm hm3)
    rw [← he] at hjoin
    exact (reachesOne_iterate n k).mp hjoin

/-- Remaining starts congruent to one modulo three. -/
def H1 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 1 < n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223,
      231, 239, 251, 255] : List ℕ) →
    n % 3 = 1 → n % 27 ≠ 13 → n % 27 ≠ 22 →
    ¬ (∃ j : ℕ, (∀ i < j, (step^[i] n) % 2 = 1) ∧ (step^[j] n) % 4 = 0) →
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ step^[k] n = step^[l] m

/-- Remaining starts congruent to five modulo nine. -/
def H2 : Prop :=
  let step := fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2
  ∀ n : ℕ, 1 < n →
    n % 256 ∈ ([27, 31, 47, 63, 71, 91, 103, 111, 127, 155, 159, 167, 191, 207, 223,
      231, 239, 251, 255] : List ℕ) →
    n % 9 = 5 → n % 2187 ≠ 410 → n % 2187 ≠ 1139 →
    ¬ (∃ j : ℕ, (∀ i < j, (step^[i] n) % 2 = 1) ∧ (step^[j] n) % 4 = 0) →
    ∃ m k l : ℕ, 0 < m ∧ m < n ∧ m % 3 ≠ 0 ∧ step^[k] n = step^[l] m

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a000079.main := by
  intro h1 h2 n hn
  have smaller_merge : ∀ m : ℕ, 1 < m → m % 3 ≠ 0 → mergesWithSmallerCoprime m := by
    intro m hm hm3
    rcases merger_or_remaining_case hm hm3 with hmerge | ⟨hd, ho, hcase⟩
    · exact hmerge
    · rcases hcase with ⟨h3, h13, h22⟩ | ⟨h9, h410, h1139⟩
      · exact h1 m hm hd h3 h13 h22 ho
      · exact h2 m hm hd h9 h410 h1139 ho
  have hreach : reachesOne n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases he : n % 2 = 0
      · apply (reachesOne_step n).mp
        rw [shortcut_even he]
        exact ih (n / 2) (by omega) (by omega)
      · have hc : shortcut n % 3 ≠ 0 := by rw [shortcut_odd he]; omega
        exact (reachesOne_step n).mp (coprime_reachesOne smaller_merge _ (shortcut_pos hn) hc)
  obtain ⟨k, hk⟩ := hreach
  obtain ⟨l, hl⟩ := shortcut_iterate_as_hailstone_iterate n k
  exact ⟨l, 0, by rw [hl, hk]; rfl⟩

end OMA.R_oeis_a000079_R2
