import OMAStatements.S_oeis_a333122

namespace OMA.R_oeis_a333122_R1

open Classical

/-- A dyadic block with many translates supported entirely on prime powers. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ t ≥ B,
    t ^ 5 < ((Finset.Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
      ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), IsPrimePow (30 * k + r)).card

/-- Translates meeting any proper prime power are sparse in these blocks. -/
def H2 : Prop :=
  ∃ T : ℕ, ∀ t ≥ T,
    ((Finset.Icc (t ^ 6) (2 * t ^ 6)).filter fun k =>
      ∃ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ),
        IsPrimePow (30 * k + r) ∧ ¬ Nat.Prime (30 * k + r)).card ≤ t ^ 5

lemma sextuple_mem (k : ℕ)
    (hp : ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), Nat.Prime (30 * k+r)) :
    ∃ j : ℕ, (30 * k+7)+(30 * k+23) = Nat.nth Nat.Prime j + Nat.nth Nat.Prime (j+5) ∧
      (30 * k+7)+(30 * k+23) = Nat.nth Nat.Prime (j+1) + Nat.nth Nat.Prime (j+4) := by
  let p := 30 * k + 7
  let offsets : List ℕ := [0, 4, 6, 10, 12, 16]
  have pattern (i : ℕ) (hi : i ≤ 16) : Nat.Prime (p+i) ↔ i ∈ offsets := by
    constructor
    · intro hprime
      by_contra hout
      have h2 := hprime.eq_one_or_self_of_dvd 2
      have h3 := hprime.eq_one_or_self_of_dvd 3
      simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hout
      dsimp [p] at h2 h3
      interval_cases i <;> omega
    · intro hin
      have hoff : 7+i ∈ ([7, 11, 13, 17, 19, 23] : List ℕ) := by
        simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at hin ⊢
        omega
      simpa only [p, Nat.add_assoc] using hp (7+i) hoff
  let j := Nat.count Nat.Prime p
  have count_at (i : ℕ) (hi : i ≤ 16) :
      Nat.count Nat.Prime (p+i) = j + Nat.count (fun t => t ∈ offsets) i := by
    rw [Nat.count_add]
    congr 1
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply Finset.filter_congr
    intro t ht
    exact pattern t (le_trans (Nat.le_of_lt (Finset.mem_range.mp ht)) hi)
  have nth_at (i : ℕ) (hi : i ≤ 16) (him : i ∈ offsets) :
      Nat.nth Nat.Prime (j + Nat.count (fun t => t ∈ offsets) i) = p+i := by
    rw [← count_at i hi]
    exact Nat.nth_count ((pattern i hi).2 him)
  have first := nth_at 0 (by decide) (by decide)
  have second := nth_at 4 (by decide) (by decide)
  have fifth := nth_at 12 (by decide) (by decide)
  have sixth := nth_at 16 (by decide) (by decide)
  change Nat.nth Nat.Prime j = p at first
  change Nat.nth Nat.Prime (j+1) = p+4 at second
  change Nat.nth Nat.Prime (j+4) = p+12 at fifth
  change Nat.nth Nat.Prime (j+5) = p+16 at sixth
  refine ⟨j, ?_, ?_⟩
  · rw [first, sixth]
  · rw [second, fifth]
    dsimp [p]
    omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a333122.main := by
  intro h₁ h₂
  obtain ⟨T, hT⟩ := h₂
  apply Set.infinite_of_forall_exists_gt
  intro B
  obtain ⟨t, ht, hcount⟩ := h₁ (max T B)
  have hTB : T ≤ t := (le_max_left T B).trans ht
  obtain ⟨k, hgood, hclean⟩ :=
    Finset.exists_mem_notMem_of_card_lt_card ((hT t hTB).trans_lt hcount)
  obtain ⟨hk, hpow⟩ := Finset.mem_filter.mp hgood
  have hp : ∀ r ∈ ([7, 11, 13, 17, 19, 23] : List ℕ), Nat.Prime (30 * k + r) := by
    intro r hr
    by_contra hc
    exact hclean (Finset.mem_filter.mpr ⟨hk, r, hr, hpow r hr, hc⟩)
  refine ⟨(30*k+7) + (30*k+23), sextuple_mem k hp, ?_⟩
  have hBt := (le_max_right T B).trans ht
  have htk : t ≤ k := (Nat.le_self_pow (by decide : 6 ≠ 0) t).trans (Finset.mem_Icc.mp hk).1
  omega

end OMA.R_oeis_a333122_R1
