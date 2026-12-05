import OMAReductions.R_Erdos413_erdos_413_parts_i_R1

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R1 of step Erdos413.erdos_413.parts.i.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1

open scoped BigOperators Nat

private def cutoff (X : ℕ) : ℕ :=
  10 * Nat.log 2 (Nat.log 2 X) + 1

private def modulus (X : ℕ) : ℕ :=
  ((cutoff X)!) ^ 2

private def candidates (X : ℕ) : Finset ℕ :=
  (Finset.Ico X (2 * X)).filter fun t =>
    ∀ d ∈ Finset.Icc 1 (cutoff X), Nat.Prime (modulus X / d * t - 1)

private def tailMoment (X t : ℕ) : ℕ :=
  ∑ d ∈ Finset.Ioc (cutoff X) (Nat.log 2 (modulus X * t)),
    (modulus X * t - d).primeFactors.card.choose (d + 1)

/-- Simultaneous primality of the short cofactors has a witness in each sufficiently large block. -/
def H1 : Prop :=
  ∀ᶠ X in Filter.atTop, (candidates X).Nonempty

/-- On arbitrarily large blocks the sum of the tail moments is at most half the candidate count. -/
def H2 : Prop :=
  ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
    2 * (∑ t ∈ candidates X, tailMoment X t) ≤ (candidates X).card

private theorem short_bound {X t d : ℕ} (ht : t ∈ candidates X)
    (hd : 1 ≤ d) (hcut : d ≤ cutoff X) :
    (modulus X * t - d).primeFactors.card ≤ d := by
  let q := modulus X / d * t - 1
  have hq : q.Prime := (Finset.mem_filter.mp ht).2 d (Finset.mem_Icc.mpr ⟨hd, hcut⟩)
  have hdiv : d ∣ modulus X := by
    rw [modulus, pow_two]
    exact (Nat.dvd_factorial (by omega) hcut).trans (Nat.dvd_mul_right _ _)
  have hfactor : modulus X * t - d = d * q := by
    dsimp [q]
    rw [Nat.mul_sub_left_distrib, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_div_cancel' hdiv]
  have hcard : d.primeFactors.card ≤ (Finset.Icc 2 d).card :=
    Finset.card_le_card fun _ hp =>
      Finset.mem_Icc.mpr ⟨(Nat.prime_of_mem_primeFactors hp).two_le,
        Nat.le_of_mem_primeFactors hp⟩
  rw [hfactor, Nat.primeFactors_mul (by omega) hq.ne_zero]
  calc
    (d.primeFactors ∪ q.primeFactors).card ≤ d.primeFactors.card + q.primeFactors.card :=
      Finset.card_union_le _ _
    _ ≤ d := by
      rw [hq.primeFactors, Finset.card_singleton]
      rw [Nat.card_Icc] at hcard
      omega

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1.H2 := by
  intro hshort htail
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hshort
  intro N
  obtain ⟨X, hX, hsum⟩ := htail (max N X₀)
  have hnonempty := hX₀ X (le_trans (le_max_right N X₀) hX)
  have hzero : ∃ t ∈ candidates X, tailMoment X t = 0 := by
    by_contra! h
    have hcount : (candidates X).card ≤ ∑ t ∈ candidates X, tailMoment X t := by
      calc
        (candidates X).card = ∑ _t ∈ candidates X, (1 : ℕ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun t ht => Nat.pos_of_ne_zero (h t ht)
    have hpos := hnonempty.card_pos
    omega
  obtain ⟨t, ht, hz⟩ := hzero
  have hXt : X ≤ t := (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).1
  have htcenter : t ≤ modulus X * t :=
    Nat.le_mul_of_pos_left _ (by unfold modulus; positivity)
  refine ⟨modulus X * t, (le_max_left N X₀).trans (hX.trans (hXt.trans htcenter)), ?_⟩
  intro d hd hlog
  by_cases hcut : d ≤ cutoff X
  · exact short_bound ht hd hcut
  · by_contra! hmany
    have hmem : d ∈ Finset.Ioc (cutoff X) (Nat.log 2 (modulus X * t)) :=
      Finset.mem_Ioc.mpr ⟨lt_of_not_ge hcut, hlog⟩
    have hterm : (modulus X * t - d).primeFactors.card.choose (d + 1) ≤ tailMoment X t := by
      unfold tailMoment
      exact Finset.single_le_sum
        (f := fun k => (modulus X * t - k).primeFactors.card.choose (k + 1))
        (fun _ _ => Nat.zero_le _) hmem
    have hpos : 0 < (modulus X * t - d).primeFactors.card.choose (d + 1) :=
      Nat.choose_pos (Nat.succ_le_of_lt hmany)
    omega

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1
