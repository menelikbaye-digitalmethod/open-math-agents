import OMAReductions.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1

/-! Transfer an interval extremal bound by averaging translated windows. -/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2

open Filter Real

/-- An extremal upper bound for progression-free subsets of an integer interval. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → (k % 7 = 0 ∨ k % 7 = 1 ∨ k % 7 = 2) →
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ M : ℕ in atTop,
      ∀ B : Finset ℕ, B ⊆ Finset.range M →
        (∀ a t : ℕ, 0 < t → ∃ i < k, a + i * t ∉ B) →
        5 * (B.card : ℝ) * log (M : ℝ) ^ (2 + η) < M

/-- Averaging over all translates finds an interval of length N with
at least one fifth of the mass of the cyclic set. -/
def H2 : Prop :=
  ∀ N : ℕ, 0 < N → ∀ A : Finset (ZMod (4 * N + 1)),
    ∃ x : ZMod (4 * N + 1), ∃ B : Finset ℕ, B ⊆ Finset.range N ∧
      A.card ≤ 5 * B.card ∧ ∀ b ∈ B, x + (b : ZMod (4 * N + 1)) ∈ A

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1.H1 := by
  classical
  intro he hw k hk hr
  obtain ⟨η, hη, he⟩ := he k hk hr
  refine ⟨η, hη, ?_⟩
  filter_upwards [he, eventually_gt_atTop 1] with N he hN
  intro A hA
  obtain ⟨x, B, hB, hsize, hx⟩ := hw N (by omega) A
  have hs : (A.card : ℝ) ≤ 5 * B.card := by exact_mod_cast hsize
  have hlog : 0 ≤ log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN.le)
  obtain ⟨a, t, ht, hap⟩ : ∃ a t : ℕ, 0 < t ∧ ∀ i < k, a + i * t ∈ B := by
    by_contra! hf
    exact (he B hB hf).not_ge
      (hA.trans (mul_le_mul_of_nonneg_right hs (Real.rpow_nonneg hlog _)))
  have hsmall := Finset.mem_range.mp (hB (hap 1 (by omega)))
  simp only [one_mul] at hsmall
  have htmod : (t : ZMod (4 * N + 1)) ≠ 0 := by
    intro hz
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have := Nat.le_of_dvd ht hd
    omega
  let D := A.image (fun b => (b, (0 : ZMod (4 * N + 1))))
  let p := (x + (a : ZMod (4 * N + 1)), (t : ZMod (4 * N + 1)))
  have hp : p ∉ D := by
    intro h
    obtain ⟨b, _, hb⟩ := Finset.mem_image.mp h
    exact htmod (congrArg Prod.snd hb).symm
  refine ⟨insert p D, ?_, ?_⟩
  · have hcard : D.card = A.card := Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)
    rw [Finset.card_insert_of_notMem hp, hcard]
    omega
  · intro q hq i hi
    rcases Finset.mem_insert.mp hq with rfl | hq
    · simpa [p, Nat.cast_add, Nat.cast_mul, nsmul_eq_mul, add_assoc] using hx _ (hap i hi)
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hq
      simpa using hb

end OMA.R_Erdos142_erdos_142_variants_lower_R60_H1_R2_H1_R1_H1_R2
