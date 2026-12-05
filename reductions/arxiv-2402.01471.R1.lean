import OMAStatements.S_arxiv_2402_01471
import Mathlib

/-!
# Reduction of arxiv-2402.01471 (Freiman-Lev conjecture) to small- and large-diameter regimes

Reduces `OMA.S_arxiv_2402_01471.main` by:
1. Proving the unconditional Cauchy-Davenport-type bound
   `2 * A.card - 3 ≤ (restrictedSumset A).card` for every `A : Finset ℕ` with `2 ≤ A.card`
   (by exhibiting `a₀ + aᵢ` for `1 ≤ i` and `aⱼ + a_{k-1}` for `1 ≤ j ≤ k - 2` via `A.orderEmbOfFin`).
2. Proving the `l + 1 = A.card` (full interval `A = Finset.range (l + 1)`) case unconditionally.
3. Splitting the remaining cases (`A.card ≤ l` and `7 < A.card`) into:
   - `H1`: the small-diameter regime `l + 5 ≤ 2 * A.card`.
   - `H2`: the large-diameter regime `2 * A.card ≤ l + 4`.
-/

namespace OMA.R_arxiv_2402_01471_R1

open OMA.S_arxiv_2402_01471

lemma add_mem_restrictedSumset {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    x + y ∈ restrictedSumset A := by
  rw [restrictedSumset, Finset.mem_image]
  exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩, rfl⟩

lemma card_restrictedSumset_ge (A : Finset ℕ) (hA : 2 ≤ A.card) :
    2 * A.card - 3 ≤ (restrictedSumset A).card := by
  let e := A.orderEmbOfFin rfl
  let k := A.card
  have hk : 2 ≤ k := hA
  let i0 : Fin k := ⟨0, by omega⟩
  let ilast : Fin k := ⟨k - 1, by omega⟩
  let S1 : Finset ℕ := (Finset.univ.filter (fun i : Fin k => 0 < i.val)).image (fun i => e i0 + e i)
  let S2 : Finset ℕ := (Finset.univ.filter (fun j : Fin k => 0 < j.val ∧ j.val < k - 1)).image (fun j => e j + e ilast)
  have hS1_sub : S1 ⊆ restrictedSumset A := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨i, hi, rfl⟩ := hs
    rw [Finset.mem_filter] at hi
    have hne : e i0 ≠ e i := fun h => by
      have : i0.val = i.val := congrArg Fin.val (e.injective h)
      dsimp [i0] at this; omega
    exact add_mem_restrictedSumset (A.orderEmbOfFin_mem rfl i0) (A.orderEmbOfFin_mem rfl i) hne
  have hS2_sub : S2 ⊆ restrictedSumset A := by
    intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    rw [Finset.mem_filter] at hj
    have hne : e j ≠ e ilast := fun h => by
      have : j.val = ilast.val := congrArg Fin.val (e.injective h)
      dsimp [ilast] at this; omega
    exact add_mem_restrictedSumset (A.orderEmbOfFin_mem rfl j) (A.orderEmbOfFin_mem rfl ilast) hne
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Finset.mem_image] at hs1 hs2
    obtain ⟨i, hi, rfl⟩ := hs1
    obtain ⟨j, hj, heq⟩ := hs2
    rw [Finset.mem_filter] at hi hj
    have h1 : e i0 < e j := e.strictMono (by dsimp [i0]; exact Fin.mk_lt_mk.mpr hj.2.1)
    have h2 : e i ≤ e ilast := e.monotone (by dsimp [ilast]; exact Fin.mk_le_mk.mpr (by omega))
    omega
  have hS1_card : S1.card = k - 1 := by
    rw [Finset.card_image_of_injective]
    · have : Finset.univ.filter (fun i : Fin k => 0 < i.val) = Finset.univ.erase i0 := by
        ext i; simp [i0, Fin.ext_iff]; omega
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
    · intro a b hab
      exact e.injective (by dsimp at hab; omega)
  have hS2_card : S2.card = k - 2 := by
    rw [Finset.card_image_of_injective]
    · have : Finset.univ.filter (fun j : Fin k => 0 < j.val ∧ j.val < k - 1) =
          (Finset.univ.erase i0).erase ilast := by
        ext j; simp [i0, ilast, Fin.ext_iff]; omega
      rw [this, Finset.card_erase_of_mem, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
      · omega
      · simp [i0, ilast, Fin.ext_iff]; omega
    · intro a b hab
      exact e.injective (by dsimp at hab; omega)
  have hunion : (S1 ∪ S2).card ≤ (restrictedSumset A).card :=
    Finset.card_le_card (Finset.union_subset hS1_sub hS2_sub)
  rw [Finset.card_union_of_disjoint hdisj, hS1_card, hS2_card] at hunion
  omega

/-- Small-diameter regime: `l + 5 ≤ 2 * A.card` with `A.card ≤ l`. -/
def H1 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → l + 5 ≤ 2 * A.card →
    l + A.card - 2 ≤ (restrictedSumset A).card

/-- Large-diameter regime: `2 * A.card ≤ l + 4`. -/
def H2 : Prop :=
  ∀ (A : Finset ℕ) (l : ℕ), 7 < A.card → A.card ≤ l → 0 ∈ A → l ∈ A →
    (∀ a ∈ A, a ≤ l) → A.gcd id = 1 → 2 * A.card ≤ l + 4 →
    3 * A.card - 7 ≤ (restrictedSumset A).card

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2402_01471.main := by
  intro h1 h2 A l hcard h0 hl hle hgcd
  have hsub : A ⊆ Finset.range (l + 1) := fun a ha =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (hle a ha))
  have hcard_le : A.card ≤ l + 1 := by
    simpa [Finset.card_range] using Finset.card_le_card hsub
  by_cases hfull : l + 1 ≤ A.card
  · have hge := card_restrictedSumset_ge A (by omega)
    constructor <;> intro _ <;> omega
  · have hl_ge : A.card ≤ l := by omega
    exact ⟨fun hs => h1 A l hcard hl_ge h0 hl hle hgcd hs,
           fun hs => h2 A l hcard hl_ge h0 hl hle hgcd hs⟩

end OMA.R_arxiv_2402_01471_R1
