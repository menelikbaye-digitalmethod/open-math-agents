import FormalConjectures.OEIS.«229969»

-- Credit: @perturbedmuffin

/-!
Use x=6 beyond the finite range, with explicit witnesses at the observed
exceptions to that fixed choice. Compare the overlap of Goldbach pairs
and quadratic prime values to the independent baseline of their marginals.
-/

namespace OMA.R_OeisA229969_conjecture_5a_R2

private def representation (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ x + y + z = n ∧
    x ∈ ({2, 6, 10} : Finset ℕ) ∧
    (x * y - 1).Prime ∧ (x * z - 1).Prime ∧ (y * z - 1).Prime

private def exceptions : Finset ℕ := {1006, 1076, 1426, 1436, 1496, 2266, 3316}

private def candidates (n : ℕ) : Finset ℕ := Finset.Ico 1 (n - 6)

private def goldbach (n : ℕ) : Finset ℕ :=
  (candidates n).filter fun y => (6 * y - 1).Prime ∧ (6 * (n - 6 - y) - 1).Prime

private def quadratic (n : ℕ) : Finset ℕ :=
  (candidates n).filter fun y => (y * (n - 6 - y) - 1).Prime

private theorem exception_witness (n : ℕ) (hn : n ∈ exceptions) : representation n := by
  simp only [exceptions, Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨2, 2, 1002, by norm_num⟩
  · exact ⟨2, 2, 1072, by norm_num⟩
  · exact ⟨2, 2, 1422, by norm_num⟩
  · exact ⟨2, 222, 1212, by norm_num⟩
  · exact ⟨2, 12, 1482, by norm_num⟩
  · exact ⟨2, 2, 2262, by norm_num⟩
  · exact ⟨10, 126, 3180, by norm_num⟩

/-- The initial range verified in the first reduction. -/
def H1 : Prop := ∀ n : ℕ, 5 < n → n ≤ 1005 → representation n

/-- Existence of two primes congruent to 5 modulo 6 summing to 6(n−6)−2. -/
def H2 : Prop := ∀ n : ℕ, 1005 < n → n ∉ exceptions → (goldbach n).Nonempty

/-- Prime values of the quadratic y(n−6−y)−1, with no linear prime condition. -/
def H3 : Prop := ∀ n : ℕ, 1005 < n → n ∉ exceptions → (quadratic n).Nonempty

/-- The joint prime count is at least a fixed positive fraction of the
product of the marginal counts divided by the number of candidates. -/
def H4 : Prop := ∃ C : ℕ, ∀ n : ℕ, 1005 < n → n ∉ exceptions →
  (goldbach n).card * (quadratic n).card ≤
    C * (candidates n).card * ((goldbach n) ∩ (quadratic n)).card

theorem main : H1 → H2 → H3 → H4 → type_of% @OeisA229969.conjecture_5a := by
  intro initial linear polynomial overlap n hn
  change representation n
  by_cases hsmall : n ≤ 1005
  · exact initial n hn hsmall
  by_cases hex : n ∈ exceptions
  · exact exception_witness n hex
  have hlarge : 1005 < n := by omega
  obtain ⟨C, hC⟩ := overlap
  have hA := Finset.card_pos.mpr (linear n hlarge hex)
  have hB := Finset.card_pos.mpr (polynomial n hlarge hex)
  have hbound := hC n hlarge hex
  have hhit : ((goldbach n) ∩ (quadratic n)).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hz : ((goldbach n) ∩ (quadratic n)).card = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hz, mul_zero] at hbound
    exact (not_le_of_gt (Nat.mul_pos hA hB)) hbound
  obtain ⟨y, hy⟩ := hhit
  obtain ⟨hyA, hyB⟩ := Finset.mem_inter.mp hy
  obtain ⟨hI, hprimeY, hprimeZ⟩ := Finset.mem_filter.mp hyA
  have hprimeQ := (Finset.mem_filter.mp hyB).2
  obtain ⟨hypos, hylt⟩ := Finset.mem_Ico.mp hI
  exact ⟨6, y, n - 6 - y, by decide, by omega, by omega, by omega,
    by decide, hprimeY, hprimeZ, hprimeQ⟩

end OMA.R_OeisA229969_conjecture_5a_R2
