import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2
import Mathlib

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R5 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1

/-!
# Dyadic Power-of-Two Subadditive Density Transfer for `r_4(N)` versus `r_3(N)`

Reduces `OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1` (eventual relative density
comparison `(r 4 N : ℝ) ≤ C * N * (r 3 N / N)^θ` for some `θ > 1 / 2`) purely to powers of two
`N = 2 ^ m`, completely distinct from covering bounds (`R1`), imperfect colorings (`R2`),
first-crossing thresholds (`R3`), and midpoint-incidence tradeoffs (`R4`):

1. **Unconditional monotonicity and subadditivity (`r_mono`, `r_subadd`, `r_double_le`)**:
   Every extremal `k`-AP-free subset of `[1, M + L]` splits into a prefix in `[1, M]` and a
   down-shifted suffix in `[1, L]`, yielding `r k (M + L) ≤ r k M + r k L` and
   `r k (2 * M) ≤ 2 * r k M`.
2. **Unconditional three-term positivity (`r_three_pos`)**: For every `N ≥ 1`, `{1}` is 3-AP-free,
   so `1 ≤ r 3 N`.
3. **`H1` (Exact dyadic-scale relative-density transfer)**: For any `θ > 0`, `C₀ > 0`, and `m₀`,
   if `(r 4 (2 ^ m) : ℝ) ≤ C₀ * (2 ^ m : ℝ) * ((r 3 (2 ^ m) : ℝ) / (2 ^ m : ℝ)) ^ θ` holds for
   all `m ≥ m₀`, then for every integer `N ≥ 2 ^ m₀`,
   `(r 4 N : ℝ) ≤ (2 * (2 : ℝ) ^ θ * C₀) * (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) ^ θ`.
4. **`H2` (Power-of-two relative density exponent)**: Existence of `θ > 1 / 2`, `C₀ > 0`, and `m₀`
   such that `(r 4 (2 ^ m) : ℝ) ≤ C₀ * (2 ^ m : ℝ) * ((r 3 (2 ^ m) : ℝ) / (2 ^ m : ℝ)) ^ θ` for
   all `m ≥ m₀`.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5

open Erdos142 Filter Real

/-- Every `k`-AP-free subset of `Finset.Icc 1 N` has cardinality at most `r k N`. -/
lemma card_le_r {k N : ℕ} {S : Finset ℕ} (hS : S ⊆ Finset.Icc 1 N)
    (hfree : (S : Set ℕ).IsAPOfLengthFree k) : S.card ≤ r k N := by
  unfold Erdos142.r
  have hbdd : BddAbove {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
      (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x} := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  exact le_csSup hbdd ⟨S, hS, hfree, rfl⟩

/-- Existence of an extremal `k`-AP-free subset of `Finset.Icc 1 N` of cardinality `r k N`. -/
lemma exists_extremizer (k N : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 N ∧ (S : Set ℕ).IsAPOfLengthFree k ∧ S.card = r k N := by
  let E : Set ℕ := {x : ℕ | ∃ (A : Finset ℕ) (_ : A ⊆ Finset.Icc 1 N)
    (_ : (A : Set ℕ).IsAPOfLengthFree k), A.card = x}
  have hne : E.Nonempty := by
    refine ⟨0, ∅, Finset.empty_subset _, ?_, rfl⟩
    intro T hT ⟨a, d, hcard, _⟩
    have hTempty : T = ∅ := Set.subset_empty_iff.mp (by simpa using hT)
    rw [hTempty] at hcard
    simp at hcard
    rw [← hcard]
    norm_num
  have hbdd : BddAbove E := by
    refine ⟨N, ?_⟩
    rintro n ⟨A, hA, _, rfl⟩
    calc
      A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA
      _ = N := by simp
  obtain ⟨S, hS, hfree, hcard⟩ := Nat.sSup_mem hne hbdd
  exact ⟨S, hS, hfree, hcard⟩

/-- Shifting down a `k`-AP-free subset of `Finset.Icc (a + 1) (a + M)` preserves `IsAPOfLengthFree k`. -/
lemma isAPFree_shift_down {k a : ℕ} {S : Finset ℕ}
    (hge : ∀ x ∈ S, a ≤ x) (hfree : (S : Set ℕ).IsAPOfLengthFree k) :
    ((S.image (fun x => x - a) : Finset ℕ) : Set ℕ).IsAPOfLengthFree k := by
  intro T hT ⟨b, d, hcard, hmem⟩
  let f : ℕ → ℕ := fun y => y + a
  have hf_inj : Function.Injective f := fun x y h => by dsimp only [f] at h; omega
  have hsub : f '' T ⊆ (S : Set ℕ) := by
    rintro z ⟨y, hyT, rfl⟩
    have hyimg := hT hyT
    rw [Finset.mem_coe, Finset.mem_image] at hyimg
    obtain ⟨x, hxS, hxa⟩ := hyimg
    have hax := hge x hxS
    have : x - a + a = x := Nat.sub_add_cancel hax
    rwa [← hxa, show f (x - a) = x - a + a from rfl, this]
  have hT'_ap : (f '' T).IsAPOfLength k := by
    refine ⟨b + a, d, ?_, ?_⟩
    · rw [← ENat.card_congr (Equiv.Set.image f T hf_inj)]
      exact hcard
    · ext z
      simp only [Set.mem_image, hmem, Set.mem_ofPred_eq, f]
      constructor
      · rintro ⟨_, ⟨n, hn, rfl⟩, rfl⟩
        exact ⟨n, hn, by simp [add_assoc, add_comm]⟩
      · rintro ⟨n, hn, rfl⟩
        exact ⟨b + n • d, ⟨n, hn, rfl⟩, by simp [add_assoc, add_comm]⟩
  exact hfree (f '' T) hsub hT'_ap

/-- Monotonicity of `r k`: `M ≤ N → r k M ≤ r k N`. -/
theorem r_mono {k M N : ℕ} (hMN : M ≤ N) : r k M ≤ r k N := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k M
  rw [← hcard]
  exact card_le_r (hS.trans (Finset.Icc_subset_Icc_right hMN)) hfree

/-- Exact subadditivity of `r k`: `r k (M + L) ≤ r k M + r k L`. -/
theorem r_subadd (k M L : ℕ) : r k (M + L) ≤ r k M + r k L := by
  obtain ⟨S, hS, hfree, hcard⟩ := exists_extremizer k (M + L)
  let S1 := S.filter (fun x => x ≤ M)
  let S2 := S.filter (fun x => ¬ x ≤ M)
  have hpart : S1.card + S2.card = S.card := Finset.card_filter_add_card_filter_not _
  have hS1_sub : S1 ⊆ Finset.Icc 1 M := by
    intro x hx
    obtain ⟨hxS, hxM⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hS hxS)).1, hxM⟩
  have hS1_free : (S1 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have h1 : S1.card ≤ r k M := card_le_r hS1_sub hS1_free
  have hS2_ge : ∀ x ∈ S2, M ≤ x := fun x hx => by
    have := (Finset.mem_filter.mp hx).2; omega
  have hS2_free : (S2 : Set ℕ).IsAPOfLengthFree k :=
    fun T hT hAP => hfree T (hT.trans (Finset.coe_subset.mpr (Finset.filter_subset _ S))) hAP
  have hS2_inj : Set.InjOn (fun x => x - M) (S2 : Set ℕ) := by
    intro x hx y hy hEq
    have hxM := hS2_ge x (Finset.mem_coe.mp hx)
    have hyM := hS2_ge y (Finset.mem_coe.mp hy)
    dsimp only at hEq
    omega
  have hS2_img_sub : S2.image (fun x => x - M) ⊆ Finset.Icc 1 L := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨hxS, hgtM⟩ := Finset.mem_filter.mp hx
    have hxle := (Finset.mem_Icc.mp (hS hxS)).2
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have h2 : S2.card ≤ r k L := by
    rw [← Finset.card_image_of_injOn hS2_inj]
    exact card_le_r hS2_img_sub (isAPFree_shift_down hS2_ge hS2_free)
  omega

/-- Exact dyadic doubling bound: `r k (2 * M) ≤ 2 * r k M`. -/
theorem r_double_le (k M : ℕ) : r k (2 * M) ≤ 2 * r k M := by
  have h := r_subadd k M M
  have h2 : M + M = 2 * M := by omega
  rw [h2] at h
  omega

/-- Positivity of `r 3 N` for every `N ≥ 1`. -/
theorem r_three_pos {N : ℕ} (hN : 1 ≤ N) : 1 ≤ r 3 N := by
  have hsub : ({1} : Finset ℕ) ⊆ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_singleton] at hx
    subst hx
    exact Finset.mem_Icc.mpr ⟨le_rfl, hN⟩
  have hfree : (({1} : Finset ℕ) : Set ℕ).IsAPOfLengthFree 3 := by
    intro T hT ⟨a, d, hcard, _⟩
    have hle : T.encard ≤ (({1} : Finset ℕ) : Set ℕ).encard := Set.encard_le_encard hT
    have h1 : (({1} : Finset ℕ) : Set ℕ).encard = 1 := by
      rw [Finset.coe_singleton, Set.encard_singleton]
    have hT3 : T.encard = 3 := hcard
    rw [hT3, h1] at hle
    norm_num at hle
  have h := card_le_r hsub hfree
  simpa using h

/-- Exact dyadic power-of-two transfer: a relative comparison along powers of two `N = 2 ^ m`
(`m ≥ m₀`) transfers to all integers `N ≥ 2 ^ m₀` up to the constant factor `2 * 2 ^ θ`. -/
def H1 : Prop :=
  ∀ θ C₀ : ℝ, ∀ m₀ : ℕ, 0 < θ → 0 < C₀ →
    (∀ m : ℕ, m₀ ≤ m →
      (r 4 (2 ^ m) : ℝ) ≤ C₀ * ((2 ^ m : ℕ) : ℝ) * ((r 3 (2 ^ m) : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ θ) →
    ∀ N : ℕ, 2 ^ m₀ ≤ N →
      (r 4 N : ℝ) ≤ (2 * (2 : ℝ) ^ θ * C₀) * (N : ℝ) * ((r 3 N : ℝ) / (N : ℝ)) ^ θ

/-- Power-of-two relative density exponent comparing `r 4 (2 ^ m)` and `r 3 (2 ^ m)`. -/
def H2 : Prop :=
  ∃ θ C₀ : ℝ, ∃ m₀ : ℕ, 1 / 2 < θ ∧ 0 < C₀ ∧
    ∀ m : ℕ, m₀ ≤ m →
      (r 4 (2 ^ m) : ℝ) ≤ C₀ * ((2 ^ m : ℕ) : ℝ) * ((r 3 (2 ^ m) : ℝ) / ((2 ^ m : ℕ) : ℝ)) ^ θ

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2.H1 := by
  rintro h1 ⟨θ, C₀, m₀, hθ, hC₀, hdyad⟩
  have hθ0 : 0 < θ := by linarith
  have hCpos : 0 < 2 * (2 : ℝ) ^ θ * C₀ := by positivity
  refine ⟨θ, 2 * (2 : ℝ) ^ θ * C₀, hθ, hCpos, ?_⟩
  rw [Filter.eventually_atTop]
  exact ⟨2 ^ m₀, h1 θ C₀ m₀ hθ0 hC₀ hdyad⟩

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R5
