import OMAReductions.R_oeis_a377236_R1

-- Step H1 of reduction oeis-a377236.R1 (reductions/oeis-a377236.R1.lean)
-- Credit: @julianibarz

open OMA.S_oeis_a377236

private theorem evenSequence_valid : Valid (fun i => 2 * i + 2) := by
  have hrem (i : ℕ) : remainder (fun j => 2 * j + 2) i = 2 * i + 2 :=
    Nat.mod_eq_of_lt (show 2 * i + 2 < 2 * (i + 1) + 2 by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j hij
    change 2 * i + 2 = 2 * j + 2 at hij
    omega
  · intro i
    change 0 < 2 * i + 2
    omega
  · intro i j hij
    rw [hrem, hrem] at hij
    omega
  · intro i
    rw [hrem]
    refine ⟨by omega, ?_⟩
    change 1 < Nat.gcd (2 * (i + 2) + 2) (2 * i + 2)
    have hd : 2 ∣ Nat.gcd (2 * (i + 2) + 2) (2 * i + 2) :=
      Nat.dvd_gcd ⟨i + 3, by omega⟩ ⟨i + 1, by omega⟩
    have hp : 0 < Nat.gcd (2 * (i + 2) + 2) (2 * i + 2) :=
      Nat.gcd_pos_of_pos_left _ (by omega)
    exact Nat.le_of_dvd hp hd

-- Choose the least value at index n among valid extensions of the prefix.
private noncomputable def nextValid (a : {f : ℕ → ℕ // Valid f}) (n : ℕ) :
    { b : {f : ℕ → ℕ // Valid f} //
      (∀ j < n, b.val j = a.val j) ∧
        ∀ c : ℕ → ℕ, Valid c → (∀ j < n, c j = a.val j) → b.val n ≤ c n } := by
  classical
  let P (x : ℕ) : Prop :=
    ∃ b : ℕ → ℕ, Valid b ∧ (∀ j < n, b j = a.val j) ∧ b n = x
  have h : ∃ x, P x := ⟨a.val n, a.val, a.property, fun _ _ => rfl, rfl⟩
  let b := Classical.indefiniteDescription _ (Nat.find_spec h)
  refine ⟨⟨b.val, b.property.1⟩, b.property.2.1, ?_⟩
  intro c hc hprefix
  exact b.property.2.2.trans_le (Nat.find_min' h ⟨c, hc, hprefix, rfl⟩)

private theorem existsEarliest (initial : {f : ℕ → ℕ // Valid f}) :
    ∃ a : ℕ → ℕ, Valid a ∧ ∀ b, Valid b → a = b ∨ Earlier a b := by
  classical
  let stage : ℕ → {f : ℕ → ℕ // Valid f} :=
    Nat.rec initial (fun n prev => (nextValid prev n).val)
  let a (i : ℕ) : ℕ := (stage (i + 1)).val i
  have hprefix (n j : ℕ) (hj : j < n) : (stage n).val j = a j := by
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases h : j = n
      · subst j
        rfl
      · have hjn : j < n := by omega
        exact ((nextValid (stage n) n).property.1 j hjn).trans (ih hjn)
  have hrem (n i : ℕ) (hi : i + 1 < n) :
      remainder (stage n).val i = remainder a i := by
    unfold remainder
    rw [hprefix n i (by omega), hprefix n (i + 1) hi]
  refine ⟨a, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro i j hij
    let n := i + j + 1
    apply (stage n).property.1
    rwa [hprefix n i (by omega), hprefix n j (by omega)]
  · intro i
    exact (stage (i + 1)).property.2.1 i
  · intro i j hij
    let n := i + j + 2
    apply (stage n).property.2.2.1
    rwa [hrem n i (by omega), hrem n j (by omega)]
  · intro i
    have hi := (stage (i + 3)).property.2.2.2 i
    rwa [hrem (i + 3) i (by omega), hprefix (i + 3) (i + 2) (by omega)] at hi
  · intro b hb
    by_cases hab : a = b
    · exact Or.inl hab
    right
    have hne : ∃ i, a i ≠ b i := by
      by_contra! h
      exact hab (funext h)
    let n := Nat.find hne
    have heq (j : ℕ) (hj : j < n) : a j = b j := by
      by_contra hj'
      exact (Nat.not_lt_of_ge (Nat.find_min' hne hj')) hj
    refine ⟨n, heq, lt_of_le_of_ne ?_ (Nat.find_spec hne)⟩
    exact (nextValid (stage n) n).property.2 b hb fun j hj =>
      (heq j hj).symm.trans (hprefix n j hj).symm

theorem OMA.solution : OMA.R_oeis_a377236_R1.H1 := by
  exact existsEarliest ⟨fun i => 2 * i + 2, evenSequence_valid⟩
