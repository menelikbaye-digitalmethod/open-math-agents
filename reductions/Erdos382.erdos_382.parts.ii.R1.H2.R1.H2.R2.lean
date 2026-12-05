import OMAReductions.R_Erdos382_erdos_382_parts_ii_R1_H2_R1

namespace OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R2

private def primesUpTo (X : ℕ) : Finset ℕ :=
  (Finset.range (X + 1)).filter Nat.Prime

private def smoothOffsets (k X r : ℕ) : Finset ℕ :=
  (primesUpTo X).filter fun p =>
    ∀ j ∈ Finset.range k, j % 2 = r → Nat.maxPrimeFac (p ^ 2 + j + 1) ≤ p

/-- One prime suffices for all offsets indexed by even `j` in each finite prefix. -/
def H1 : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, 0 < (smoothOffsets k X 0).card

/-- One prime suffices for all offsets indexed by odd `j` in each finite prefix. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ X : ℕ, 0 < (smoothOffsets k X 1).card

/-- For large cutoffs, the joint count controls the product of the marginal counts,
after normalization by the number of primes sampled and a constant depending on the prefix. -/
def H3 : Prop :=
  ∀ k : ℕ, ∃ C B : ℕ, ∀ X : ℕ, B ≤ X →
    (smoothOffsets k X 0).card * (smoothOffsets k X 1).card ≤
      C * (primesUpTo X).card * (smoothOffsets k X 0 ∩ smoothOffsets k X 1).card

private theorem smoothOffsets_mono {k X Y r : ℕ} (hXY : X ≤ Y) :
    smoothOffsets k X r ⊆ smoothOffsets k Y r := by
  intro p hp
  obtain ⟨hpX, hsmooth⟩ := Finset.mem_filter.mp hp
  obtain ⟨hpRange, hpPrime⟩ := Finset.mem_filter.mp hpX
  exact Finset.mem_filter.mpr
    ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hpRange
      omega), hpPrime⟩, hsmooth⟩

theorem main : H1 → H2 → H3 → OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1.H2 := by
  intro hEven hOdd hJoint k _
  obtain ⟨X₀, h₀⟩ := hEven k
  obtain ⟨X₁, h₁⟩ := hOdd k
  obtain ⟨C, B, hbound⟩ := hJoint k
  let X := max B (max X₀ X₁)
  have hBX : B ≤ X := le_max_left _ _
  have h₀X : X₀ ≤ X := (le_max_left X₀ X₁).trans (le_max_right B _)
  have h₁X : X₁ ≤ X := (le_max_right X₀ X₁).trans (le_max_right B _)
  have hpositive : 0 < (smoothOffsets k X 0).card * (smoothOffsets k X 1).card :=
    Nat.mul_pos
      (h₀.trans_le (Finset.card_le_card (smoothOffsets_mono h₀X)))
      (h₁.trans_le (Finset.card_le_card (smoothOffsets_mono h₁X)))
  have hnonempty : (smoothOffsets k X 0 ∩ smoothOffsets k X 1).Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hzero
    have hz : (smoothOffsets k X 0 ∩ smoothOffsets k X 1).card = 0 :=
      Nat.eq_zero_of_le_zero hzero
    have h := hbound X hBX
    rw [hz, Nat.mul_zero] at h
    exact (Nat.not_lt_of_ge h) hpositive
  obtain ⟨p, hp⟩ := hnonempty
  obtain ⟨hpEven, hpOdd⟩ := Finset.mem_inter.mp hp
  obtain ⟨hpSample, heven⟩ := Finset.mem_filter.mp hpEven
  have hodd := (Finset.mem_filter.mp hpOdd).2
  have hpPrime : p.Prime := (Finset.mem_filter.mp hpSample).2
  let u := p ^ 2
  let v := u + k
  let P := ∏ m ∈ Finset.Icc u v, m
  have hu : 2 ≤ u := hpPrime.two_le.trans (by
    dsimp [u]
    exact Nat.le_self_pow (by decide) _)
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun m hm => by
    have := (Finset.mem_Icc.mp hm).1
    omega
  have hsq : p ^ 2 ∣ P :=
    Finset.dvd_prod_of_mem (fun m => m) (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right u k⟩)
  have hpP : p ∣ P := (dvd_pow_self p two_ne_zero).trans hsq
  have hmax : Nat.maxPrimeFac P = p := by
    apply Nat.maxPrimeFac_eq_of_dvd_of_le _ _ (Nat.pos_of_ne_zero hP) hpPrime hpP
    have hPgt : 1 < P := hpPrime.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hP) hpP)
    have hq := Nat.prime_maxPrimeFac_of_one_lt _ hPgt
    obtain ⟨m, hm, hqm⟩ :=
      (hq.prime.dvd_finsetProd_iff (fun m : ℕ => m)).mp Nat.maxPrimeFac_dvd
    obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hm
    rcases eq_or_lt_of_le hlo with rfl | hmgt
    · have hqp := hq.dvd_of_dvd_pow hqm
      exact Nat.le_of_dvd hpPrime.pos hqp
    · let j := m - u - 1
      have hj : j ∈ Finset.range k := Finset.mem_range.mpr (by dsimp [j, v] at *; omega)
      have hmEq : m = p ^ 2 + j + 1 := by
        change m = u + j + 1
        dsimp [j]
        omega
      have hmMax : Nat.maxPrimeFac m ≤ p := by
        rw [hmEq]
        have hmod : j % 2 = 0 ∨ j % 2 = 1 := by omega
        exact hmod.elim (heven j hj) (hodd j hj)
      exact (Nat.le_maxPrimeFac (by omega) hq hqm).trans hmMax
  refine ⟨u, v, ⟨by omega, by dsimp [v]; omega, by dsimp [v]; omega, ?_⟩, ?_⟩
  · exact hmax ▸ hsq
  · dsimp [v]
    omega

end OMA.R_Erdos382_erdos_382_parts_ii_R1_H2_R1_H2_R2
