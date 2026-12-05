import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R2

/-!
# Two-value solutions and equality patterns in the Fox–Kleitman modular problem

For a fixed two-part partition of the indices, the first value determines the
second through a ratio of subset sums. All such forbidden pairs can be separated
with a bounded palette. For larger supports one may color separately for each
partition, since the number of partitions depends only on k.
-/

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1

open Finset

/-- At most 2^k+1 colors suffice for all tuples with one or two distinct values. -/
def H1 : Prop :=
  ∀ (k p : ℕ), 0 < k → p.Prime → ∀ u : Fin k → (ZMod p)ˣ,
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
    ∃ col : (ZMod p)ˣ → Fin (2 ^ k + 1), ∀ x : Fin k → (ZMod p)ˣ,
      (univ.image x).card ≤ 2 → (∀ i j, col (x i) = col (x j)) →
      ∑ i, (u i : ZMod p) * (x i : ZMod p) ≠ 0

/-- For each coordinate partition, separate injective assignments to at least three blocks. -/
def H2 : Prop :=
  ∃ f : ℕ → ℕ, ∀ (k p : ℕ) (hk : 4 ≤ k), p.Prime → 2 * k ^ 2 < p →
    ∀ u : Fin k → (ZMod p)ˣ, u ⟨0, by omega⟩ = 1 →
    (∀ I : Finset (Fin k), I.Nonempty → ∑ i ∈ I, (u i : ZMod p) ≠ 0) →
    (∀ m : (ZMod p)ˣ, k ^ 2 < ∑ i : Fin k, min (((m * u i : (ZMod p)ˣ) : ZMod p).val)
      (p - ((m * u i : (ZMod p)ˣ) : ZMod p).val)) →
    ∀ π : Fin k → Fin k, ∃ col : (ZMod p)ˣ → Fin (f k), ∀ y : Fin k → (ZMod p)ˣ,
      3 ≤ (univ.image π).card → Set.InjOn y (Set.range π) →
      (∀ i j, col (y (π i)) = col (y (π j))) → ∑ i, (u i : ZMod p) * (y (π i) : ZMod p) ≠ 0

/-- A coloring for the original problem also works on any specified coordinate partition. -/
theorem patterns_of_original (original : OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2.H3) :
    H2 := by
  obtain ⟨f, full⟩ := original
  refine ⟨f, ?_⟩
  intro k p hk hp hpk u hu hzero hnorm π
  obtain ⟨col, hcol⟩ := full k p hk hp hpk u hu hzero hnorm
  exact ⟨col, fun y _ _ mono => hcol (fun i => y (π i)) mono⟩

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2.H3 := by
  classical
  rintro small ⟨f, patterns⟩
  let palette (k : ℕ) := Fin (2 ^ k + 1) × ((Fin k → Fin k) → Fin (f k))
  refine ⟨fun k => Fintype.card (palette k), ?_⟩
  intro k p hk hp hpk u hu hzero hnorm
  obtain ⟨c, hc⟩ := small k p (by omega) hp u hzero
  choose family hfamily using patterns k p hk hp hpk u hu hzero hnorm
  let paint (a : (ZMod p)ˣ) : palette k := (c a, fun π => family π a)
  let enc := Fintype.equivFin (palette k)
  refine ⟨fun a => enc (paint a), ?_⟩
  intro x mono
  have pairs (i j : Fin k) : paint (x i) = paint (x j) := enc.injective (mono i j)
  by_cases h : (univ.image x).card ≤ 2
  · exact hc x h (fun i j => congrArg Prod.fst (pairs i j))
  let : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
  let π : Fin k → Fin k := fun i => Function.invFun x (x i)
  have hrep (i : Fin k) : x (π i) = x i := Function.invFun_eq ⟨i, rfl⟩
  have himg : (univ.image π).image x = univ.image x := by
    simp only [image_image, Function.comp_def, hrep]
  have hcard : 3 ≤ (univ.image π).card := by
    have hle := card_image_le (s := univ.image π) (f := x)
    rw [himg] at hle
    omega
  have hinj : Set.InjOn x (Set.range π) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    rw [hrep, hrep] at hij
    exact congrArg (Function.invFun x) hij
  have hmono (i j : Fin k) : family π (x (π i)) = family π (x (π j)) := by
    rw [hrep, hrep]
    exact congrFun (congrArg Prod.snd (pairs i j)) π
  simpa only [hrep] using hfamily π x hcard hinj hmono

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R2_H3_R1
