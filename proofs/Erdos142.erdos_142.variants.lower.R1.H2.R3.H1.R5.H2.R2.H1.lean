import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2
import Mathlib

/-!
# Densities of progression-free sets decrease with the size (step `H1`)

For `r ≤ m ≤ N` let `F_j` be the number of `j`-element subsets of `[1, N]` without a non-trivial progression of
`k` terms. Then `C(N, r) F_m ≤ C(N, m) F_r`.

Proof. Count the pairs `R ⊆ S` with `S` free of size `m` and `|R| = r`. Every such `S` has `C(m, r)` subsets
`R`, each of them free, and every `R` lies in at most `C(N - r, m - r)` sets of size `m` (`card_supersets_le`:
`S ↦ S \ R` is injective). So `F_m C(m, r) ≤ F_r C(N - r, m - r)`, and
`C(N, m) C(m, r) = C(N, r) C(N - r, m - r)` (`Nat.choose_mul`).

The step is stated with whatever decidability instance the reduction file uses for the predicate, so the
theorem takes that instance as an argument.
-/

namespace E142Lym

open Finset

lemma free_mono {A B : Set ℕ} {k : ℕ∞} (h : A ⊆ B) (hB : B.IsAPOfLengthFree k) :
    A.IsAPOfLengthFree k :=
  fun t ht hap => hB t (ht.trans h) hap

/-- A set `R ⊆ X` lies in at most `C(|X| - |R|, m - |R|)` subsets of `X` of size `m`. -/
lemma card_supersets_le (X R : Finset ℕ) (m : ℕ) (hR : R ⊆ X) :
    ((X.powersetCard m).filter (fun S => R ⊆ S)).card ≤ (X.card - R.card).choose (m - R.card) := by
  have h : ((X.powersetCard m).filter (fun S => R ⊆ S)).card ≤
      ((X \ R).powersetCard (m - R.card)).card := by
    refine card_le_card_of_injOn (fun S => S \ R) ?_ ?_
    · intro S hS
      rw [mem_coe, mem_filter, mem_powersetCard] at hS
      rw [mem_coe, mem_powersetCard]
      obtain ⟨⟨hSX, hSc⟩, hRS⟩ := hS
      refine ⟨sdiff_subset_sdiff hSX (subset_refl R), ?_⟩
      rw [card_sdiff_of_subset hRS, hSc]
    · intro S hS S' hS' heq
      rw [mem_coe, mem_filter] at hS hS'
      have e1 : S \ R ∪ R = S := sdiff_union_of_subset hS.2
      have e2 : S' \ R ∪ R = S' := sdiff_union_of_subset hS'.2
      have heq' : S \ R = S' \ R := heq
      rw [← e1, ← e2, heq']
  rwa [card_powersetCard, card_sdiff_of_subset hR] at h

/-- The free subsets of `[1, N]` of size `j`, with a given decidability instance. -/
def fam (dec : ∀ k : ℕ, DecidablePred fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k)
    (k N j : ℕ) : Finset (Finset ℕ) :=
  @Finset.filter _ (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) (dec k)
    ((Finset.Icc 1 N).powersetCard j)

lemma mem_fam {dec : ∀ k : ℕ, DecidablePred fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k}
    {k N j : ℕ} {S : Finset ℕ} :
    S ∈ fam dec k N j ↔ (S ⊆ Finset.Icc 1 N ∧ S.card = j) ∧ (S : Set ℕ).IsAPOfLengthFree k := by
  unfold fam
  rw [mem_filter, mem_powersetCard]

theorem h1_main (dec : ∀ k : ℕ, DecidablePred fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) :
    ∀ k N r m : ℕ, r ≤ m → m ≤ N →
    N.choose r *
      (@Finset.filter _ (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) (dec k)
        ((Finset.Icc 1 N).powersetCard m)).card ≤
    N.choose m *
      (@Finset.filter _ (fun S : Finset ℕ => (S : Set ℕ).IsAPOfLengthFree k) (dec k)
        ((Finset.Icc 1 N).powersetCard r)).card := by
  intro k N r m hrm hmN
  show N.choose r * (fam dec k N m).card ≤ N.choose m * (fam dec k N r).card
  have hXc : (Finset.Icc 1 N).card = N := by simp
  have h1 : ((fam dec k N m).sigma (fun S => S.powersetCard r)).card =
      (fam dec k N m).card * m.choose r := by
    rw [card_sigma]
    refine sum_const_nat fun S hS => ?_
    rw [card_powersetCard, (mem_fam.mp hS).1.2]
  have h2 : ((fam dec k N r).sigma
      (fun R => ((Finset.Icc 1 N).powersetCard m).filter (fun S => R ⊆ S))).card ≤
      (fam dec k N r).card * (N - r).choose (m - r) := by
    rw [card_sigma]
    calc ∑ R ∈ fam dec k N r, (((Finset.Icc 1 N).powersetCard m).filter (fun S => R ⊆ S)).card
        ≤ ∑ _R ∈ fam dec k N r, (N - r).choose (m - r) := by
          refine sum_le_sum fun R hR => ?_
          obtain ⟨⟨hRX, hRc⟩, -⟩ := mem_fam.mp hR
          have h := card_supersets_le (Finset.Icc 1 N) R m hRX
          rwa [hRc, hXc] at h
      _ = (fam dec k N r).card * (N - r).choose (m - r) := by rw [sum_const, smul_eq_mul]
  have h3 : ((fam dec k N m).sigma (fun S => S.powersetCard r)).card ≤
      ((fam dec k N r).sigma
        (fun R => ((Finset.Icc 1 N).powersetCard m).filter (fun S => R ⊆ S))).card := by
    refine card_le_card_of_injOn
      (fun p : (Σ _ : Finset ℕ, Finset ℕ) => (⟨p.2, p.1⟩ : Σ _ : Finset ℕ, Finset ℕ)) ?_ ?_
    · rintro ⟨S, R⟩ hp
      rw [mem_coe, mem_sigma] at hp
      rw [mem_coe, mem_sigma]
      obtain ⟨hS, hR⟩ := hp
      obtain ⟨⟨hSX, hSc⟩, hSfree⟩ := mem_fam.mp hS
      obtain ⟨hRS, hRc⟩ := mem_powersetCard.mp hR
      refine ⟨mem_fam.mpr ⟨⟨hRS.trans hSX, hRc⟩, free_mono (by exact_mod_cast hRS) hSfree⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hSX, hSc⟩, hRS⟩
    · rintro ⟨S, R⟩ _ ⟨S', R'⟩ _ h
      simp only [Sigma.mk.injEq, heq_eq_eq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  have hdc : (fam dec k N m).card * m.choose r ≤ (fam dec k N r).card * (N - r).choose (m - r) := by
    rw [← h1]
    exact h3.trans h2
  have hch : N.choose m * m.choose r = N.choose r * (N - r).choose (m - r) := Nat.choose_mul hrm
  have hpos : 0 < (N - r).choose (m - r) := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right ?_ hpos
  calc N.choose r * (fam dec k N m).card * (N - r).choose (m - r)
      = N.choose r * (N - r).choose (m - r) * (fam dec k N m).card := by ring
    _ = N.choose m * m.choose r * (fam dec k N m).card := by rw [← hch]
    _ = N.choose m * ((fam dec k N m).card * m.choose r) := by ring
    _ ≤ N.choose m * ((fam dec k N r).card * (N - r).choose (m - r)) := Nat.mul_le_mul_left _ hdc
    _ = N.choose m * (fam dec k N r).card * (N - r).choose (m - r) := by ring

end E142Lym

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R5_H2_R2.H1 :=
  E142Lym.h1_main _
