import OMAReductions.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1

-- Proof of ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H2.R1.H1
-- Credit: @Oceanswave

/-!
Proves `ArtinPrimitiveRootsConjecture.artin_primitive_roots.parts.i.R1.H2.R1.H1`: converts the
partial-density bound into Hooley's large-prime power-residue obstruction via `orderOf_eq_iff`.
-/

open OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1 (orderOf_eq_iff)

theorem OMA.solution :
    OMA.R_ArtinPrimitiveRootsConjecture_artin_primitive_roots_parts_i_R1_H2_R1.H1 := by
  intro hmain a hnsq hne_m1 ε hε
  have ha_ne0 : a ≠ 0 := fun h0 => hnsq ⟨0, by rw [h0, mul_zero]⟩
  have ha_ne1 : a ≠ 1 := fun h1 => hnsq ⟨1, by rw [h1, mul_one]⟩
  have ha2 : 2 ≤ a.natAbs := by omega
  obtain ⟨m, hm_lt⟩ := exists_nat_one_div_lt hε
  set k : ℕ := m + 1
  have hk_inv : (1 : ℝ) / (k : ℝ) < ε := by simpa [k] using hm_lt
  obtain ⟨y, B, hB⟩ := hmain a hnsq ha2 k (by omega)
  refine ⟨y, Filter.eventually_atTop.mpr ⟨max B 3, fun b hb => ?_⟩⟩
  have hbB : B ≤ b := le_trans (le_max_left B 3) hb
  have hb3 : 3 ≤ b := le_trans (le_max_right B 3) hb
  let S : Set ℕ := {p : ℕ | p.Prime ∧ (a : ZMod p) ≠ 0 ∧
    (∀ q : ℕ, q.Prime → q ≤ y → q ∣ p - 1 → (a : ZMod p) ^ ((p - 1) / q) ≠ 1) ∧
    orderOf (a : ZMod p) ≠ p - 1}
  let T : Finset ℕ := @Finset.filter ℕ
    (fun p => p.Prime ∧ (a : ZMod p) ≠ 0 ∧
      ∃ q : ℕ, q.Prime ∧ y < q ∧ q ∣ p - 1 ∧ (a : ZMod p) ^ ((p - 1) / q) = 1)
    (fun _ => Classical.propDecidable _) (Finset.range b)
  let P : Finset ℕ := (Finset.range b).filter Nat.Prime
  have hsub : (S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b ⊆ (T : Set ℕ) := by
    intro p hp
    obtain ⟨⟨hpS, _⟩, hpb⟩ := hp
    obtain ⟨hp_prime, ha0, hsmall, hord⟩ := hpS
    dsimp only [T]
    rw [Finset.mem_coe, @Finset.mem_filter _ _ (fun _ => Classical.propDecidable _),
      Finset.mem_range]
    refine ⟨hpb, hp_prime, ha0, ?_⟩
    by_contra hno
    apply hord
    rw [orderOf_eq_iff a hp_prime]
    refine ⟨ha0, fun q hqp hqd hpow => ?_⟩
    by_cases hqy : q ≤ y
    · exact hsmall q hqp hqy hqd hpow
    · exact hno ⟨q, hqp, by omega, hqd, hpow⟩
  have hPeq : ({p : ℕ | p.Prime} ∩ Set.Iio b) = (P : Set ℕ) := by
    ext p
    simp only [P, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Iio,
      Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    exact and_comm
  have hncard_S : ((S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b).ncard ≤ T.card := by
    have hle := Set.ncard_le_ncard hsub T.finite_toSet
    rwa [Set.ncard_coe_finset] at hle
  have hncard_P : ({p : ℕ | p.Prime} ∩ Set.Iio b).ncard = P.card := by
    rw [hPeq, Set.ncard_coe_finset]
  have hP_pos : 0 < P.card := by
    apply Finset.card_pos.mpr
    exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.prime_two⟩⟩
  have hnat_bound : k * ((S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b).ncard ≤ P.card :=
    le_trans (Nat.mul_le_mul_left k hncard_S) (hB b hbB)
  have hreal_bound : (k : ℝ) * (((S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b).ncard : ℝ) ≤ (P.card : ℝ) := by
    exact_mod_cast hnat_bound
  have hP_rpos : (0 : ℝ) < (P.card : ℝ) := by exact_mod_cast hP_pos
  have hk_rpos : (0 : ℝ) < (k : ℝ) := by
    have : 0 < k := by omega
    exact_mod_cast this
  change (((S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b).ncard : ℝ) /
      (({p : ℕ | p.Prime} ∩ Set.Iio b).ncard : ℝ) ≤ ε
  rw [hncard_P]
  have hle_inv : (((S ∩ {p : ℕ | p.Prime}) ∩ Set.Iio b).ncard : ℝ) / (P.card : ℝ) ≤
      (1 : ℝ) / (k : ℝ) := by
    rw [div_le_div_iff₀ hP_rpos hk_rpos]
    linarith
  exact le_trans hle_inv (le_of_lt hk_inv)
