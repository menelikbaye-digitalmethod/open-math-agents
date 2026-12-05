import FormalConjectures.OEIS.«238568»

-- Credit: @perturbedmuffin

/-!
The prime-counting function takes every integer value between its endpoint
values. Every admissible prime output therefore gives at least one argument.
The remaining estimate controls how many of those arguments are multiples of n.
-/

namespace OMA.R_OeisA238568_conjecture_3_R2

/-- The finite initial range. -/
def H1 : Prop := ∀ n : ℕ, 6 < n → n ≤ 100 →
  ∃ k : ℕ, 0 < k ∧ k < n ∧ Nat.Prime (n ^ 2 + Nat.primeCounting (k * n) - 1)

/-- An ordinary prime in the interval of shifted ranks below pi(n²). -/
def H2 : Prop := ∀ n : ℕ, 100 < n →
  ∃ j : ℕ, 1 ≤ j ∧ j < Nat.primeCounting (n ^ 2) ∧ Nat.Prime (n ^ 2 + j - 1)

/-- Among the arguments producing prime outputs, the multiples of n carry
at least half the count expected from uniform distribution of residues. -/
def H3 : Prop := ∀ n : ℕ, 100 < n →
  let S := (Finset.Ico 1 (n ^ 2)).filter fun m =>
    Nat.primeCounting m < Nat.primeCounting (n ^ 2) ∧
      Nat.Prime (n ^ 2 + Nat.primeCounting m - 1)
  S.card ≤ 2 * n * (S.filter fun m => n ∣ m).card

lemma intermediate_of_unit_steps (f : ℕ → ℕ) (step : ∀ j, f (j + 1) ≤ f j + 1)
    {a b r : ℕ} (hab : a ≤ b) (ha : f a ≤ r) (hb : r ≤ f b) :
    ∃ m : ℕ, a ≤ m ∧ m ≤ b ∧ f m = r := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst a
    exact ⟨0, le_rfl, le_rfl, le_antisymm ha hb⟩
  | succ b ih =>
    by_cases h : a ≤ b
    · by_cases hr : r ≤ f b
      · obtain ⟨m, hm₁, hm₂, hm₃⟩ := ih h hr
        exact ⟨m, hm₁, by omega, hm₃⟩
      · have hstep := step b
        exact ⟨b + 1, hab, le_rfl, by omega⟩
    · have haeq : a = b + 1 := by omega
      exact ⟨b + 1, hab, le_rfl, by rw [haeq] at ha; omega⟩

lemma primeCounting_step (m : ℕ) : Nat.primeCounting (m + 1) ≤ Nat.primeCounting m + 1 := by
  change Nat.count Nat.Prime (m + 1 + 1) ≤ Nat.count Nat.Prime (m + 1) + 1
  rw [Nat.count_succ]
  split <;> omega

theorem main : H1 → H2 → H3 → type_of% @OeisA238568.conjecture_3 := by
  intro initial supply placement n hn
  by_cases hsmall : n ≤ 100
  · exact initial n hn hsmall
  have hlarge : 100 < n := by omega
  let S := (Finset.Ico 1 (n ^ 2)).filter fun m =>
    Nat.primeCounting m < Nat.primeCounting (n ^ 2) ∧
      Nat.Prime (n ^ 2 + Nat.primeCounting m - 1)
  let T := S.filter fun m => n ∣ m
  obtain ⟨j, hjlo, hjhi, hjprime⟩ := supply n hlarge
  have hpow : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
  obtain ⟨m, hmlo, hmhi, hmcount⟩ := intermediate_of_unit_steps Nat.primeCounting
    primeCounting_step hpow (by simpa [Nat.primeCounting_one] using Nat.zero_le j) hjhi.le
  have hmS : m ∈ S := by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨hmlo, ?_⟩, ?_⟩
    · by_contra! h
      obtain rfl : n ^ 2 = m := le_antisymm h hmhi
      omega
    · rw [hmcount]
      exact ⟨hjhi, hjprime⟩
  have hpos : 0 < S.card := Finset.card_pos.mpr ⟨m, hmS⟩
  have hplace : S.card ≤ 2 * n * T.card := placement n hlarge
  have hT : T.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! h
    have hz : T.card = 0 := by omega
    rw [hz, Nat.mul_zero] at hplace
    omega
  obtain ⟨u, hu⟩ := hT
  obtain ⟨huS, k, hku⟩ := Finset.mem_filter.mp hu
  obtain ⟨huIco, _, hprime⟩ := Finset.mem_filter.mp huS
  obtain ⟨hulo, huhi⟩ := Finset.mem_Ico.mp huIco
  have hkpos : 0 < k := by
    by_contra! h
    have hzero : k = 0 := by omega
    rw [hku, hzero, Nat.mul_zero] at hulo
    omega
  have hkhi : k < n := by
    by_contra! h
    have hle := Nat.mul_le_mul_left n h
    rw [← hku, ← pow_two] at hle
    omega
  rw [hku, Nat.mul_comm n k] at hprime
  exact ⟨k, hkpos, hkhi, hprime⟩

end OMA.R_OeisA238568_conjecture_3_R2
