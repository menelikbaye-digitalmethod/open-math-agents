import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2

-- Credit: @parton69.
-- Lead agent: Codex (gpt-6.2-astra). Auxiliary agent: Codex (gpt-6.2-sol).
-- Parent reduction: @weed1231, #75167.
-- The prime valuation identification also appears in @weed1231's #94820.

/-!
Resolve the upper prime band into two residue tests. In the lower band, remove
the valuation-length block from the carry calculation and keep the possible
carry from the units digit explicitly.
-/

namespace OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2

/-- If the first `e` places contain only the offset `i`, then only the units
place can carry in that block. The cofactor receives at most one unit of slack. -/
def H1 : Prop :=
  ∀ p n i e q j : ℕ, 2 ≤ p → i < p → 0 < e → n = p ^ e * q + i → 1 ≤ j →
    (p ^ j ≤ 2 * (n % p ^ j) ↔
      (j = 1 ∧ p ≤ 2 * i) ∨
        (e < j ∧ p ^ (j - e) ≤ 2 * (q % p ^ (j - e)) + (if p ^ e ≤ 2 * i then 1 else 0)))

/-- Keep the parent small-prime congruences. The upper band uses only
squarefreeness and the first two digits. The lower band uses the stripped cofactor. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ n : ℕ, k < n ∧
    (∀ p : ℕ, p.Prime → p ≤ k + 1 → p ^ (k + 1) ∣ n + 1) ∧
    ∀ p : ℕ, p.Prime → k + 1 < p → ∀ i ≤ k, p ∣ n - i →
      let e := (n - i).factorization p
      let q := (n - i) / p ^ e
      (2 * n < p ^ 3 → ¬ p ^ 2 ∣ n - i ∧ (p ≤ 2 * i ∨ p ≤ 2 * (q % p))) ∧
      (p ^ 3 ≤ 2 * n →
        e ≤ (if p ≤ 2 * i then 1 else 0) +
          ((Finset.Ico (e + 1) (2 * n + 1)).filter fun j =>
            p ^ (j - e) ≤ 2 * (q % p ^ (j - e)) + (if p ^ e ≤ 2 * i then 1 else 0)).card)

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2.H2 := by
  intro carry core k
  obtain ⟨n, hn, hsmall, hlarge⟩ := core k
  refine ⟨n, hn, hsmall, ?_⟩
  intro p hp hpB hpn i hi
  rw [← Nat.factorization_def _ hp]
  let C := (Finset.Ico 1 (2 * n + 1)).filter fun j => p ^ j ≤ 2 * (n % p ^ j)
  change (n - i).factorization p ≤ C.card
  have hm : n - i ≠ 0 := by omega
  by_cases hdiv : p ∣ n - i
  · let e := (n - i).factorization p
    let q := (n - i) / p ^ e
    have he : 0 < e := hp.factorization_pos_of_dvd hm hdiv
    have hpow : p ^ e ∣ n - i := (hp.pow_dvd_iff_le_factorization hm).mpr le_rfl
    have hprod : p ^ e * q = n - i := Nat.mul_div_cancel' hpow
    have hsplit : n = p ^ e * q + i := by omega
    have hcarry := carry p n i e q
    have hshift (j : ℕ) (hj : 1 ≤ j)
        (h : (j = 1 ∧ p ≤ 2 * i) ∨
          (e < j ∧ p ^ (j - e) ≤ 2 * (q % p ^ (j - e)) + (if p ^ e ≤ 2 * i then 1 else 0))) :
        p ^ j ≤ 2 * (n % p ^ j) :=
      (hcarry j hp.two_le (by omega) he hsplit hj).mpr h
    have hrow := hlarge p hp hpB i hi hdiv
    dsimp only at hrow
    change e ≤ C.card
    by_cases hcube : 2 * n < p ^ 3
    · obtain ⟨hsquare, hone | htwo⟩ := hrow.1 hcube
      all_goals
        have heq : e = 1 := by
          have hlt : ¬ 2 ≤ e := fun h => hsquare ((hp.pow_dvd_iff_le_factorization hm).mpr h)
          omega
        rw [heq]
        apply Finset.card_pos.mpr
      · refine ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩⟩
        exact hshift 1 (by omega) (Or.inl ⟨rfl, hone⟩)
      · refine ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega), ?_⟩⟩
        apply hshift 2 (by omega)
        refine Or.inr ⟨by omega, ?_⟩
        change p ≤ 2 * (q % p) at htwo
        rw [heq, show 2 - 1 = 1 by decide, pow_one]
        exact htwo.trans (Nat.le_add_right _ _)
    · classical
      let L : Finset ℕ := if p ≤ 2 * i then {1} else ∅
      let U := (Finset.Ico (e + 1) (2 * n + 1)).filter fun j =>
        p ^ (j - e) ≤ 2 * (q % p ^ (j - e)) + (if p ^ e ≤ 2 * i then 1 else 0)
      have hmem {j : ℕ} (hj : j ∈ L) : j = 1 ∧ p ≤ 2 * i := by
        by_cases hl : p ≤ 2 * i
        · simpa [L, hl] using hj
        · simp [L, hl] at hj
      have hsep : Disjoint L U := Finset.disjoint_left.mpr (by
        intro j hj hu
        have hfirst := (hmem hj).1
        have he' := (Finset.mem_Ico.mp (Finset.mem_filter.mp hu).1).1
        omega)
      have hsub : L ∪ U ⊆ C := by
        intro j hj
        rcases Finset.mem_union.mp hj with hl | hu
        · obtain ⟨rfl, hfirst⟩ := hmem hl
          exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (by omega),
            hshift 1 (by omega) (Or.inl ⟨rfl, hfirst⟩)⟩
        · obtain ⟨hI, hsecond⟩ := Finset.mem_filter.mp hu
          have hI' := Finset.mem_Ico.mp hI
          exact Finset.mem_filter.mpr
            ⟨Finset.mem_Ico.mpr (by omega), hshift j (by omega) (Or.inr ⟨by omega, hsecond⟩)⟩
      have hcard : L.card = (if p ≤ 2 * i then 1 else 0) := by
        by_cases hl : p ≤ 2 * i <;> simp [L, hl]
      calc e ≤ (if p ≤ 2 * i then 1 else 0) + U.card := hrow.2 (by omega)
        _ = (L ∪ U).card := by rw [Finset.card_union_of_disjoint hsep, hcard]
        _ ≤ C.card := Finset.card_le_card hsub
  · have hzero : (n - i).factorization p = 0 := Nat.factorization_eq_zero_of_not_dvd hdiv
    simp [hzero]

end OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R2_H3_R1_H2_R3_H3_R2_H2_R2
