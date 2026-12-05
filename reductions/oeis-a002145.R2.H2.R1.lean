import OMAReductions.R_oeis_a002145_R2

namespace OMA.R_oeis_a002145_R2_H2_R1

def H1 : Prop :=
  let exceptional := fun total : ℕ => total % 4 = 2 ∧ ∀ first ∈ Finset.range (total + 1),
    first.Prime → first % 4 = 1 → ¬ (total - first).Prime
  ∀ total : ℕ, 512 < total → exceptional total →
    ((Finset.Icc 66 total).filter exceptional).card ≤ total / (8 * (total.log2 + 1))

def H2 : Prop := ∀ level : ℕ, 512 < 2 ^ level →
  ((Finset.Icc 66 (2 ^ level)).filter (fun total => total % 4 = 2 ∧ ∀ first ∈ Finset.range (total + 1),
    first.Prime → first % 4 = 1 → ¬ (total - first).Prime)).card ≤ 2 ^ level / (8 * (level + 1))

set_option maxRecDepth 24000 in
theorem primePartners (row : Fin 112) : ∃ first : ℕ, first.Prime ∧ first % 4 = 1 ∧
    2 ≤ 66 + 4 * row.val - first ∧ (66 + 4 * row.val - first).Prime := by
  let seed : Fin 9 → ℕ := ![5, 13, 17, 29, 37, 41, 53, 61, 73]
  have seeds : ∀ index : Fin 9, (seed index).Prime ∧ seed index % 4 = 1 := by decide +kernel
  have table : ∀ slot : Fin 112, ∃ index : Fin 9,
      let partner := 66 + 4 * slot.val - seed index
      2 ≤ partner ∧ partner.minFac = partner := by decide +kernel
  obtain ⟨index, cert⟩ := table row
  exact ⟨_, (seeds index).1, (seeds index).2, cert.1, Nat.prime_def_minFac.mpr cert⟩

theorem noSmallException {total : ℕ} (lower : 66 ≤ total) (upper : total ≤ 512) :
    ¬ (total % 4 = 2 ∧ ∀ first ∈ Finset.range (total + 1),
      first.Prime → first % 4 = 1 → ¬ (total - first).Prime) := by
  rintro ⟨residue, missing⟩
  let row : Fin 112 := ⟨(total - 66) / 4, by omega⟩
  have equal : 66 + 4 * row.val = total := by dsimp [row]; omega
  obtain ⟨first, prime, modFour, partnerLower, partnerPrime⟩ := primePartners row
  rw [equal] at partnerLower partnerPrime
  exact missing first (Finset.mem_range.mpr (by omega)) prime modFour partnerPrime

theorem coveredPrefix {bound : ℕ} (upper : bound ≤ 512) :
    ((Finset.Icc 66 bound).filter (fun total => total % 4 = 2 ∧ ∀ first ∈ Finset.range (total + 1),
      first.Prime → first % 4 = 1 → ¬ (total - first).Prime)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro total member
  obtain ⟨interval, missing⟩ := Finset.mem_filter.mp member
  obtain ⟨lower, upto⟩ := Finset.mem_Icc.mp interval
  exact noSmallException lower (upto.trans upper) missing

theorem countUnchanged (exceptional : ℕ → Prop) [DecidablePred exceptional] {bound : ℕ}
    (represented : ¬ exceptional (bound + 1)) :
    ((Finset.Icc 66 (bound + 1)).filter exceptional).card = ((Finset.Icc 66 bound).filter exceptional).card := by
  apply congrArg Finset.card
  ext total
  simp only [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨lower, upper⟩, missing⟩
    have distinct : total ≠ bound + 1 := fun equal => represented (equal ▸ missing)
    exact ⟨⟨lower, by omega⟩, missing⟩
  · rintro ⟨⟨lower, upper⟩, missing⟩
    exact ⟨⟨lower, by omega⟩, missing⟩

theorem logJump {bound : ℕ} (positive : bound ≠ 0) (jump : (bound + 1).log2 ≠ bound.log2) :
    bound + 1 = 2 ^ (bound + 1).log2 := by
  have next : bound + 1 ≠ 0 := by omega
  have mono : bound.log2 ≤ (bound + 1).log2 := (Nat.le_log2 next).2
    ((Nat.log2_self_le positive).trans (Nat.le_succ _))
  have upper := (Nat.log2_lt positive).1 (show bound.log2 < (bound + 1).log2 by omega)
  have lower := Nat.log2_self_le next
  omega

theorem propagate (exceptional : ℕ → Prop) [DecidablePred exceptional]
    (initialCounts : ∀ bound ≤ 512, ((Finset.Icc 66 bound).filter exceptional).card = 0)
    (onExceptions : ∀ total : ℕ, 512 < total → exceptional total →
      ((Finset.Icc 66 total).filter exceptional).card ≤ total / (8 * (total.log2 + 1)))
    (onPowers : ∀ level : ℕ, 512 < 2 ^ level →
      ((Finset.Icc 66 (2 ^ level)).filter exceptional).card ≤ 2 ^ level / (8 * (level + 1))) (bound : ℕ) :
    ((Finset.Icc 66 bound).filter exceptional).card ≤ bound / (8 * (bound.log2 + 1)) := by
  induction bound with
  | zero => rw [initialCounts 0 (by decide)]; exact Nat.zero_le _
  | succ prev ih =>
    by_cases small : prev + 1 ≤ 512
    · rw [initialCounts _ small]; exact Nat.zero_le _
    by_cases missing : exceptional (prev + 1)
    · exact onExceptions _ (by omega) missing
    by_cases same : (prev + 1).log2 = prev.log2
    · rw [countUnchanged exceptional missing, same]
      exact ih.trans (Nat.div_le_div_right (Nat.le_succ prev))
    · have power := logJump (show prev ≠ 0 by omega) same
      have checked := onPowers (prev + 1).log2 (by omega)
      simpa only [← power] using checked

theorem necessary (whole : OMA.R_oeis_a002145_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro total large _
    exact whole total (by omega)
  · intro level large
    have checked := whole (2 ^ level) (by omega)
    simpa only [Nat.log2_two_pow] using checked

theorem main : H1 → H2 → OMA.R_oeis_a002145_R2.H2 := by
  intro onExceptions onPowers bound _
  exact propagate _ (fun _ small => coveredPrefix small) onExceptions onPowers bound

end OMA.R_oeis_a002145_R2_H2_R1
