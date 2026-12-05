import OMAReductions.R_OeisA237413_conjecture_R1

-- Reduction OeisA237413.conjecture.R1.H2.R1 of step OeisA237413.conjecture.R1.H2
-- Credit: @Alewawa

/-!
The two sets of indices give a baseline overlap from their cardinalities.
A one-sided correlation estimate turns this baseline into a valid split.
-/

namespace OMA.R_OeisA237413_conjecture_R1_H2_R1

private noncomputable abbrev primeAt (i : ℕ) : ℕ :=
  Nat.nth Nat.Prime (i - 1)

private abbrev good (i : ℕ) : Prop :=
  (primeAt i ^ 2 - 2).Prime

private noncomputable def simpleIndices (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun i => good i

private noncomputable def nestedIndices (n : ℕ) : Finset ℕ :=
  (Finset.Ico 1 n).filter fun i => good i ∧ good (primeAt i)

private noncomputable def reflectedOverlap (n : ℕ) : Finset ℕ :=
  simpleIndices n ∩ (nestedIndices n).image (fun m => n - m)

/-- The product of the two counts exceeds the length of the index interval. -/
def H1 : Prop :=
  ∀ n : ℕ, 10000 < n →
    n - 1 < (simpleIndices n).card * (nestedIndices n).card

/-- Four times the reflected overlap, plus one, bounds the expected overlap
for a uniformly random matching. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 < n →
    (simpleIndices n).card * (nestedIndices n).card ≤
      (n - 1) * (1 + 4 * (reflectedOverlap n).card)

theorem main : H1 → H2 → OMA.R_OeisA237413_conjecture_R1.H2 := by
  intro h1 h2 n hn
  have hsize := h1 n hn
  have hoverlap := h2 n hn
  have hpos : 0 < (reflectedOverlap n).card := by
    by_contra! hzero
    have hcard : (reflectedOverlap n).card = 0 := Nat.eq_zero_of_le_zero hzero
    rw [hcard, mul_zero, add_zero, mul_one] at hoverlap
    exact (not_lt_of_ge hoverlap) hsize
  obtain ⟨k, hk⟩ := Finset.card_pos.mp hpos
  obtain ⟨hkSimple, hkReflected⟩ := Finset.mem_inter.mp hk
  obtain ⟨hkRange, hkGood⟩ := Finset.mem_filter.mp hkSimple
  obtain ⟨m, hm, hmk⟩ := Finset.mem_image.mp hkReflected
  obtain ⟨hmRange, hmGood, hmNested⟩ := Finset.mem_filter.mp hm
  have hmLe : m ≤ n := (Finset.mem_Ico.mp hmRange).2.le
  have hsub : n - k = m := by omega
  have hprimes : good k ∧ good (n - k) ∧ good (primeAt (n - k)) := by
    rw [hsub]
    exact ⟨hkGood, hmGood, hmNested⟩
  unfold OeisA237413.a
  apply Finset.sum_pos_iff.mpr
  refine ⟨k, hkRange, ?_⟩
  change 0 < (if good k ∧ good (n - k) ∧ good (primeAt (n - k)) then 1 else 0)
  simp only [if_pos hprimes, Nat.zero_lt_one]

end OMA.R_OeisA237413_conjecture_R1_H2_R1
