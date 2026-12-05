import OMAReductions.R_Erdos483_erdos_483_R1

namespace OMA.R_Erdos483_erdos_483_R1_H2_R1

/-- An exponential bound for colourings in which every colour has at least
half the average class size. -/
def H1 : Prop :=
  ∃ C : ℕ, 2 ≤ C ∧
    ∀ (k N : ℕ), 1 ≤ k → C ^ k ≤ N →
      ∀ χ : Fin N → Fin k,
        (∀ i : Fin k, N ≤ 2 * k * (Finset.univ.filter (fun x => χ x = i)).card) →
        Erdos483.HasTriple χ

/-- In a triple-free colouring with a colour below half the average class size,
one can drop a colour at a bounded multiplicative cost in interval length. -/
def H2 : Prop :=
  ∃ D : ℕ, 2 ≤ D ∧
    ∀ (k N : ℕ), 1 ≤ k → 1 ≤ N →
      ∀ χ : Fin (D * N) → Fin (k + 1),
        ¬ Erdos483.HasTriple χ →
        (∃ i : Fin (k + 1),
          2 * (k + 1) * (Finset.univ.filter (fun x => χ x = i)).card < D * N) →
        ∃ ψ : Fin N → Fin k, ¬ Erdos483.HasTriple ψ

theorem main : H1 → H2 → OMA.R_Erdos483_erdos_483_R1.H2 := by
  rintro ⟨C, hC, balanced⟩ ⟨D, hD, dropColour⟩
  let B := C ^ 2 * D
  have hC2B : C ^ 2 ≤ B := Nat.le_mul_of_pos_right _ (by omega)
  have hDB : D ≤ B := Nat.le_mul_of_pos_left _ (by positivity)
  have hB : 2 ≤ B := hD.trans hDB
  refine ⟨B, hB, ?_⟩
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hk' : 1 ≤ k
    · intro χ
      by_contra hχ
      have hs : D * B ^ k ≤ B ^ (k + 1) := by
        rw [pow_succ, mul_comm (B ^ k) B]
        exact Nat.mul_le_mul_right _ hDB
      let χ' : Fin (D * B ^ k) → Fin (k + 1) := fun x => χ (Fin.castLE hs x)
      have hχ' : ¬ Erdos483.HasTriple χ' := by
        rintro ⟨a, b, c, hsum, hab, hbc⟩
        exact hχ ⟨Fin.castLE hs a, Fin.castLE hs b, Fin.castLE hs c, hsum, hab, hbc⟩
      have hpos : 1 ≤ B ^ k := Nat.succ_le_iff.mpr (by positivity)
      have hlarge : C ^ (k + 1) ≤ D * B ^ k := by
        calc
          C ^ (k + 1) ≤ C ^ (2 * k) := Nat.pow_le_pow_right (by omega) (by omega)
          _ = (C ^ 2) ^ k := pow_mul C 2 k
          _ ≤ B ^ k := Nat.pow_le_pow_left hC2B k
          _ ≤ D * B ^ k := Nat.le_mul_of_pos_left _ (by omega)
      have hsparse : ∃ i : Fin (k + 1),
          2 * (k + 1) * (Finset.univ.filter (fun x => χ' x = i)).card <
            D * B ^ k := by
        by_contra! h
        exact hχ' (balanced (k + 1) _ (by omega) hlarge χ' h)
      obtain ⟨ψ, hψ⟩ := dropColour k _ hk' hpos χ' hχ' hsparse
      exact hψ (ih hk' ψ)
    · have hk0 : k = 0 := by omega
      subst k
      have hlen : 2 ≤ B ^ (1 : ℕ) := by simpa using hB
      intro χ
      obtain ⟨a, b, c, hsum, hab, hbc⟩ :=
        Erdos483.forces_one_two (χ ∘ Fin.castLE hlen)
      exact ⟨Fin.castLE hlen a, Fin.castLE hlen b, Fin.castLE hlen c, hsum, hab, hbc⟩

end OMA.R_Erdos483_erdos_483_R1_H2_R1
