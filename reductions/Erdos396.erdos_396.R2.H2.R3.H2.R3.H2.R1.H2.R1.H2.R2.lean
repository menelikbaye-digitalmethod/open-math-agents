import OMAReductions.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1

/-!
In the block starting at `M * t`, inspect the last `k + 1` integers.
If one of them is `s = p * q`, the number being doubled is `s + i`,
where the offset `i` is a low units digit in base `p`. The digits of `q`
therefore determine whether the block fails at this prime. The quotient
`s / M` recovers the block index, so a single finite image records all failures.
-/

-- Credit: @bennybuoy
namespace OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2

open Finset

/-- Appending a low units digit to q gives a number whose doubling has no
carry exactly when doubling each digit of q stays below the base. -/
def H1 : Prop :=
  ∀ p q i : ℕ, 2 ≤ p → 2 * i < p →
    ((∀ j : ℕ, 1 ≤ j → 2 * ((p * q + i) % p ^ j) < p ^ j) ↔
      ∀ d ∈ Nat.digits p q, 2 * d < p)

/-- Count the blocks hit by an obstructing integer in their last k+1 places.
Taking the image counts a block only once, even if several offsets fail. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, 2 * k + 2 ≤ B ∧ ∀ M : ℕ, k + 1 < M →
    (∀ p : ℕ, p.Prime → p ∣ M → p ≤ B) →
    ∃ T : ℕ,
      let starts := (range (M * T)).filter fun s =>
        M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧
          ∀ d ∈ Nat.digits p (s / p), 2 * d < p
      (starts.image (fun s => s / M)).card +
        (k + 1) * (T / B + Nat.sqrt (M * T) + 1) < T

private lemma block_coordinates {M t i : ℕ} (hi : i + 1 < M) :
    let s := M * (t + 1) - 1 - i
    0 < s ∧ s / M = t ∧ s % M + i + 1 = M := by
  dsimp only
  have hr : M - (i + 1) < M := by omega
  have he : M * (t + 1) - 1 - i = M - (i + 1) + t * M := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm M t]
    omega
  rw [he, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hr,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  omega

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1.H2 := by
  intro digits sieve k
  obtain ⟨B, hB, hBcount⟩ := sieve k
  refine ⟨B, hB, fun M hM hsmooth => ?_⟩
  obtain ⟨T, hcount⟩ := hBcount M hM hsmooth
  let starts := (range (M * T)).filter fun s =>
    M ≤ s % M + k + 1 ∧ ∃ p ∈ s.primeFactors, B < p ∧
      ∀ d ∈ Nat.digits p (s / p), 2 * d < p
  let hit := starts.image (fun s => s / M)
  change hit.card + _ < T at hcount
  have hMpos : 0 < M := by omega
  have hsub : hit ⊆ range T := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
    have hlt := mem_range.mp (mem_filter.mp hs).1
    apply mem_range.mpr
    exact (Nat.div_lt_iff_lt_mul hMpos).mpr (by simpa [Nat.mul_comm] using hlt)
  refine ⟨T, range T \ hit, sdiff_subset, ?_, ?_⟩
  · have hc := card_sdiff_add_card_eq_card hsub
    rw [card_range] at hc
    omega
  intro t ht p hp hBp i hi hd
  obtain ⟨htT, htgood⟩ := mem_sdiff.mp ht
  let s := M * (t + 1) - 1 - i
  have ⟨hspos, hquot, hrem⟩ := block_coordinates (M := M) (t := t) (i := i) (by omega)
  change 0 < s at hspos
  change s / M = t at hquot
  change s % M + i + 1 = M at hrem
  change p ∣ s at hd
  have hprod : p * (s / p) + i = M * (t + 1) - 1 := by
    rw [Nat.mul_div_cancel' hd]
    dsimp [s] at hspos ⊢
    omega
  by_contra! hfail
  have hlow := (digits p (s / p) i hp.two_le (by omega)).mp (by simpa [hprod] using hfail)
  apply htgood
  apply mem_image.mpr
  refine ⟨s, mem_filter.mpr ⟨?_, ?_⟩, hquot⟩
  · have hidx : s / M < T := hquot.trans_lt (mem_range.mp htT)
    simpa [mem_range, Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hMpos).mp hidx
  · exact ⟨by omega, p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, hBp, hlow⟩

end OMA.R_Erdos396_erdos_396_R2_H2_R3_H2_R3_H2_R1_H2_R1_H2_R2
