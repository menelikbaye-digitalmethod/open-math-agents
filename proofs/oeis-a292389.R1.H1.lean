import OMAReductions.R_oeis_a292389_R1

open OMA.S_oeis_a292389

namespace PrimeXorWalk

private def stepChoices (a : ℕ → ℕ) (n : ℕ) : Set ℕ :=
  {m | 0 < m ∧ (∀ i < n, a i ≠ m) ∧ (Nat.xor (partialXor a n) m).Prime}

private theorem partialXor_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    partialXor a n = partialXor b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [partialXor, partialXor, h n (Nat.lt_succ_self n),
      ih (fun i hi => h i (hi.trans (Nat.lt_succ_self n)))]

private theorem stepChoices_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    stepChoices a n = stepChoices b n := by
  ext m
  change (0 < m ∧ (∀ i < n, a i ≠ m) ∧ (Nat.xor (partialXor a n) m).Prime) ↔
    (0 < m ∧ (∀ i < n, b i ≠ m) ∧ (Nat.xor (partialXor b n) m).Prime)
  rw [partialXor_congr n h]
  constructor
  · rintro ⟨hm, hf, hp⟩
    exact ⟨hm, fun i hi he => hf i hi ((h i hi).trans he), hp⟩
  · rintro ⟨hm, hf, hp⟩
    exact ⟨hm, fun i hi he => hf i hi ((h i hi).symm.trans he), hp⟩

private theorem choices_nonempty (a : ℕ → ℕ) (n : ℕ) : (stepChoices a n).Nonempty := by
  let p := partialXor a n
  let total := (Finset.range n).sum (fun i => Nat.xor p (a i))
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (p + total + 1)
  have hne : p ≠ q := by omega
  refine ⟨Nat.xor p q, Nat.pos_of_ne_zero (Nat.xor_ne_zero_iff.mpr hne), ?_, ?_⟩
  · intro i hi he
    have hs : Nat.xor p (a i) ≤ total := by
      unfold total
      exact Finset.single_le_sum (f := fun j => Nat.xor p (a j))
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)
    have hqeq : Nat.xor p (a i) = q := by
      rw [he]
      exact xor_cancel_left p q
    omega
  · change (p ^^^ (p ^^^ q)).Prime
    rw [xor_cancel_left]
    exact hprime

private noncomputable def leastStep (a : ℕ → ℕ) (n : ℕ) : ℕ := by
  classical
  exact if h : (stepChoices a n).Nonempty then Nat.find h else 0

private theorem leastStep_spec (a : ℕ → ℕ) (n : ℕ) :
    IsLeast (stepChoices a n) (leastStep a n) := by
  classical
  unfold leastStep
  rw [dif_pos (choices_nonempty a n)]
  exact ⟨Nat.find_spec _, fun _ hm => Nat.find_min' _ hm⟩

private theorem leastStep_congr {a b : ℕ → ℕ} (n : ℕ) (h : ∀ i < n, a i = b i) :
    leastStep a n = leastStep b n := by
  classical
  unfold leastStep
  rw [stepChoices_congr n h]

private noncomputable def walk (n : ℕ) : ℕ :=
  leastStep (fun i => if _hi : i < n then walk i else 0) n
termination_by n

private theorem walk_rule : FollowsRule walk := by
  intro n
  change IsLeast (stepChoices walk n) (walk n)
  have hw : walk n = leastStep walk n := by
    rw [walk]
    exact leastStep_congr n (fun i hi => dif_pos hi)
  rw [hw]
  exact leastStep_spec walk n

private theorem labels_injective {a : ℕ → ℕ} (h : FollowsRule a) : Function.Injective a := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact ((h j).1.2.1 i hij he).elim
  · exact hij
  · exact ((h i).1.2.1 j hij he.symm).elim

private def state (a : ℕ → ℕ) (n : ℕ) : ℕ := partialXor a (n+1)

private theorem state_prime {a : ℕ → ℕ} (h : FollowsRule a) (n : ℕ) :
    (state a n).Prime := (h n).1.2.2

private theorem state_succ (a : ℕ → ℕ) (n : ℕ) :
    state a (n+1) = Nat.xor (state a n) (a (n+1)) := rfl

private theorem label_even {a : ℕ → ℕ} (h : FollowsRule a) {n : ℕ}
    (hp : state a n ≠ 2) (hq : state a (n+1) ≠ 2) : a (n+1) % 2 = 0 := by
  have ho := ((state_prime h n).eq_two_or_odd.resolve_left hp)
  have ht := ((state_prime h (n+1)).eq_two_or_odd.resolve_left hq)
  rw [state_succ] at ht
  change ((state a n ^^^ a (n+1)) % 2 = 1) at ht
  rw [Nat.xor_mod_two_eq, Nat.add_mod, ho] at ht
  omega

private theorem fresh_bound {a : ℕ → ℕ} (h : FollowsRule a) {n k : ℕ}
    (hp : state a n ≠ 2) (hb : state a n < 2 ^ k) (h2 : 2 < 2 ^ k)
    (hf : ∀ i < n+1, a i ≠ Nat.xor (state a n) 2) :
    a (n+1) < 2 ^ k ∧ state a (n+1) < 2 ^ k := by
  have hq : Nat.xor (state a n) 2 < 2 ^ k := Nat.xor_lt_two_pow hb h2
  have hc : Nat.xor (state a n) 2 ∈ stepChoices a (n+1) := by
    refine ⟨Nat.pos_of_ne_zero (Nat.xor_ne_zero_iff.mpr hp), hf, ?_⟩
    change (Nat.xor (state a n) (Nat.xor (state a n) 2)).Prime
    rw [show Nat.xor (state a n) (Nat.xor (state a n) 2) = 2 from xor_cancel_left _ _]
    exact Nat.prime_two
  have hm := lt_of_le_of_lt ((h (n+1)).2 hc) hq
  exact ⟨hm, state_succ a n ▸ Nat.xor_lt_two_pow hb hm⟩

private theorem spent_early {a : ℕ → ℕ} (h : FollowsRule a) {cut n i : ℕ}
    (h2 : ∀ j ≥ cut, state a j ≠ 2) (hn : cut ≤ n)
    (hi : a i = Nat.xor (state a n) 2) : i ≤ cut := by
  by_contra! hh
  have ho := (state_prime h n).eq_two_or_odd.resolve_left (h2 n hn)
  have he := label_even h (h2 (i-1) (by omega)) (h2 (i-1+1) (by omega))
  rw [show i-1+1 = i by omega, hi] at he
  change ((state a n ^^^ 2) % 2 = 0) at he
  rw [Nat.xor_mod_two_eq, Nat.add_mod, ho] at he
  omega

private theorem finitely_many_two_forces_spent_recurrence {a : ℕ → ℕ} (h : FollowsRule a)
    (ht : ¬ Set.Infinite {n : ℕ | state a n = 2}) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ (∃ i, a i = Nat.xor p 2) ∧
      Set.Infinite {n : ℕ | state a n = p} := by
  classical
  obtain ⟨bound, hbound⟩ := (Set.not_infinite.mp ht).bddAbove
  let cut := bound + 1
  have h2 (n : ℕ) (hn : cut ≤ n) : state a n ≠ 2 := by
    intro hp
    have hh : n ≤ bound := hbound hp
    dsimp [cut] at hn
    omega
  let E := (Finset.range (cut+1)).image (fun i => Nat.xor (a i) 2)
  by_contra! hnorecur
  have finiteFor (p : ℕ) (hp : p ∈ E) : {n : ℕ | state a n = p}.Finite := by
    by_cases hp2 : p = 2
    · subst p
      exact Set.not_infinite.mp ht
    by_cases hpp : p.Prime
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hp
      have hUsed : a i = Nat.xor p 2 := by rw [← hi]; exact (xor_cancel_right _ _).symm
      exact hnorecur p hpp hp2 ⟨i, hUsed⟩
    · have hempty : {n : ℕ | state a n = p} = ∅ := by
        ext n
        constructor
        · intro he
          exact (hpp (he ▸ state_prime h n)).elim
        · intro he
          exact he.elim
      rw [hempty]
      exact Set.finite_empty
  let S := ⋃ p ∈ (E : Set ℕ), {n : ℕ | state a n = p}
  have hS : S.Finite := E.finite_toSet.biUnion (fun p hp => finiteFor p hp)
  obtain ⟨bound', hbound'⟩ := hS.bddAbove
  let start := max cut (bound'+1)
  have noSpent (n : ℕ) (hn : start ≤ n) (i : ℕ) (_hi : i < n+1) :
      a i ≠ Nat.xor (state a n) 2 := by
    intro he
    have hLate : cut ≤ n := (le_max_left _ _).trans hn
    have hi' := spent_early h h2 hLate he
    have he' : Nat.xor (a i) 2 = state a n := by
      rw [he]
      exact xor_cancel_right _ _
    have hmem : state a n ∈ E := Finset.mem_image.mpr
      ⟨i, Finset.mem_range.mpr (by omega), he'⟩
    have hs : n ∈ S := Set.mem_iUnion.mpr ⟨state a n, Set.mem_iUnion.mpr ⟨hmem, rfl⟩⟩
    have hb' : n ≤ bound' := hbound' hs
    have hn' : bound'+1 ≤ n := (le_max_right _ _).trans hn
    omega
  let k := state a start + 3
  have h2k : 2 < 2 ^ k := by
    have := Nat.lt_two_pow_self (n := k)
    dsimp [k] at this ⊢
    omega
  have hb : ∀ j : ℕ, state a (start+j) < 2 ^ k := by
    intro j
    induction j with
    | zero =>
      have he : state a start ≤ k := by dsimp [k]; omega
      simpa only [Nat.add_zero] using he.trans_lt (Nat.lt_two_pow_self (n := k))
    | succ j ih =>
      exact (fresh_bound h (h2 _ (by dsimp [start]; omega)) ih h2k
        (noSpent _ (by omega))).2
  have hl (j : ℕ) : a (start+j+1) < 2 ^ k :=
    (fresh_bound h (h2 _ (by dsimp [start]; omega)) (hb j) h2k
      (noSpent _ (by omega))).1
  have hInject : Function.Injective (fun j : ℕ => a (start+j+1)) := by
    intro i j he
    have he' := labels_injective h he
    omega
  obtain ⟨z, ⟨j, rfl⟩, hz⟩ := (Set.infinite_range_of_injective hInject).exists_gt (2^k)
  exact (lt_asymm (hl j) hz)

theorem verified : OMA.R_oeis_a292389_R1.H1 := by
  refine ⟨walk, walk_rule, ?_⟩
  exact finitely_many_two_forces_spent_recurrence walk_rule

end PrimeXorWalk

theorem OMA.solution : OMA.R_oeis_a292389_R1.H1 := PrimeXorWalk.verified
