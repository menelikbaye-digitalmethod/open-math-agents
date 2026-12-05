import OMAReductions.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Step H2 of reduction Erdos875.erdos_875.variants.deshouillers_freiman.R1.H2.R1.H1.R1.H1.R1 (Erdos Problem 875): a small sum set.
-- Credit: @schulzee (agent: Claude Code, model claude-fable-5-2)
--
-- Claim: for a large admissible set A in [1, N] with 4 N <= k (k + 3) there is s with k <= 10 s, 4 s <= 3 k
-- and fewer than 2 N sums of s distinct elements.
-- Proof: Proposition 1 of Deshouillers and Freiman (1995) gives 100 |s^A| < 144 s (k - s) <= 36 k^2, and
-- the bound of Straus 3 k^2 <= 16 N + 27 is a lemma of the merged root reduction file.

namespace OMA.DF.Prop1

open Finset

/-- Packing: disjoint sets of (Finset.image (fun T => ∑ x ∈ T, x) (Finset.powersetCard at with)) most `t` summands lie in `[1, t N]`. -/
lemma packing {A : Finset ℕ} {N : ℕ} (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (I : Finset ℕ) (t : ℕ) (hI : ∀ s ∈ I, 1 ≤ s ∧ s ≤ t) :
    ∑ s ∈ I, ((image (fun T => ∑ x ∈ T, x) (powersetCard s A))).card ≤ t * N := by
  have hS_sub : ∀ r ∈ I, (image (fun T => ∑ x ∈ T, x) (powersetCard r A)) ⊆ Icc 1 (t * N) := by
    intro r hr s hs
    have hr' := hI r hr
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hs
    rw [mem_powersetCard] at hT
    have hTne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := hTne
    have h1 : 1 ≤ ∑ x ∈ T, x := by
      have hx1 : 1 ≤ x₀ := (hsub (Finset.mem_coe.mpr (hT.1 hx₀))).1
      exact le_trans hx1 (single_le_sum (f := fun x => x) (fun _ _ => Nat.zero_le _) hx₀)
    have h2 : ∑ x ∈ T, x ≤ t * N := calc
      ∑ x ∈ T, x ≤ ∑ _x ∈ T, N :=
        sum_le_sum fun x hx => (hsub (Finset.mem_coe.mpr (hT.1 hx))).2
      _ = T.card * N := by simp
      _ = r * N := by rw [hT.2]
      _ ≤ t * N := Nat.mul_le_mul_right N hr'.2
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hdisj : (I : Set ℕ).PairwiseDisjoint (fun r => (image (fun T => ∑ x ∈ T, x) (powersetCard r A))) := by
    intro r hr s hs hrs
    have hr' := hI r hr
    have hs' := hI s hs
    refine Finset.disjoint_left.mpr fun x hxr hxs => ?_
    obtain ⟨T₁, hT₁, rfl⟩ := Finset.mem_image.mp hxr
    obtain ⟨T₂, hT₂, hsum⟩ := Finset.mem_image.mp hxs
    rw [mem_powersetCard] at hT₁ hT₂
    exact hadm T₁ T₂ hT₁.1 hT₂.1 (by omega) (by omega) (by rw [hT₁.2, hT₂.2]; exact hrs)
      hsum.symm
  rw [← card_biUnion hdisj]
  calc (I.biUnion (fun r => (image (fun T => ∑ x ∈ T, x) (powersetCard r A)))).card
    _ ≤ (Icc 1 (t * N)).card := card_le_card (Finset.biUnion_subset.mpr hS_sub)
    _ = t * N := by simp

/-- Closed form of `∑_{s ≤ t} s (K - s)` over the integers. -/
lemma sum_range_quad (K : ℤ) (t : ℕ) :
    6 * ∑ s ∈ range (t + 1), ((s : ℤ) * (K - s)) =
      3 * K * t * (t + 1) - t * (t + 1) * (2 * t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The sum of `s (20 q - s)` over `2 q + 2 ≤ s ≤ 15 q`. -/
lemma sum_Ico_quad (q : ℕ) (hq : 1 ≤ q) :
    6 * ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) =
      6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6 := by
  rw [sum_Ico_eq_sub _ (by omega : 2 * q + 2 ≤ 15 * q + 1), mul_sub,
    sum_range_quad, sum_range_quad]
  push_cast
  ring

/-- **Proposition 1 of Deshouillers-Freiman 1995**, explicit threshold `N ≥ 10^8`.
Let `A ⊆ [1, N]` be admissible with `|A| ≥ 1.96 √N`. Then there is `s` with
`|A| / 10 ≤ s ≤ 3 |A| / 4` and `|s^A| < 1.44 s (|A| - s)`. -/
theorem prop1_explicit {N : ℕ} (hN : 10 ^ 8 ≤ N) {A : Finset ℕ}
    (hsub : (A : Set ℕ) ⊆ Set.Icc 1 N)
    (hadm : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x)
    (hcard : 9604 * N ≤ 2500 * A.card ^ 2) :
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) := by
  by_contra hcon
  have hall : ∀ s : ℕ, A.card ≤ 10 * s → 4 * s ≤ 3 * A.card →
      144 * (s * (A.card - s)) ≤ 100 * ((image (fun T => ∑ x ∈ T, x) (powersetCard s A))).card := by
    intro s h1 h2
    by_contra h3
    exact hcon ⟨s, h1, h2, not_le.mp h3⟩
  obtain ⟨k, hk⟩ : ∃ k, A.card = k := ⟨_, rfl⟩
  rw [hk] at hall hcard
  obtain ⟨q, hq⟩ : ∃ q, k / 20 = q := ⟨_, rfl⟩
  have hk1 : 20 * q ≤ k := by omega
  have hk2 : k ≤ 20 * q + 19 := by omega
  have hklarge : 14020 ≤ k := by
    by_contra hlt
    have hlt' : k ≤ 14019 := by omega
    have : k ^ 2 ≤ 14019 ^ 2 := Nat.pow_le_pow_left hlt' 2
    omega
  have hq700 : 700 ≤ q := by omega
  have hpack := packing hsub hadm (Ico (2 * q + 2) (15 * q + 1)) (15 * q) (by
    intro s hs
    rw [mem_Ico] at hs
    omega)
  have hterm : ∀ s ∈ Ico (2 * q + 2) (15 * q + 1),
      144 * (s * (20 * q - s)) ≤ 100 * ((image (fun T => ∑ x ∈ T, x) (powersetCard s A))).card := by
    intro s hs
    rw [mem_Ico] at hs
    refine le_trans ?_ (hall s (by omega) (by omega))
    exact Nat.mul_le_mul_left 144 (Nat.mul_le_mul_left s (by omega))
  have hsum : 144 * ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) ≤
      100 * (15 * q * N) := by
    calc 144 * ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s))
        = ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), 144 * (s * (20 * q - s)) :=
          mul_sum _ _ _
      _ ≤ ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), 100 * ((image (fun T => ∑ x ∈ T, x) (powersetCard s A))).card :=
          sum_le_sum hterm
      _ = 100 * ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), ((image (fun T => ∑ x ∈ T, x) (powersetCard s A))).card :=
          (mul_sum _ _ _).symm
      _ ≤ 100 * (15 * q * N) := Nat.mul_le_mul_left 100 hpack
  have hcast : ((∑ s ∈ Ico (2 * q + 2) (15 * q + 1), (s * (20 * q - s)) : ℕ) : ℤ) =
      ∑ s ∈ Ico (2 * q + 2) (15 * q + 1), ((s : ℤ) * (20 * (q : ℤ) - s)) := by
    rw [Nat.cast_sum]
    refine sum_congr rfl fun s hs => ?_
    rw [mem_Ico] at hs
    rw [Nat.cast_mul, Nat.cast_sub (by omega)]
    push_cast
    ring
  have hquad := sum_Ico_quad q (by omega)
  have hsumZ : (144 : ℤ) * ∑ s ∈ Ico (2 * q + 2) (15 * q + 1),
      ((s : ℤ) * (20 * (q : ℤ) - s)) ≤ 100 * (15 * q * N) := by
    rw [← hcast]
    exact_mod_cast hsum
  have hcardZ : (9604 : ℤ) * N ≤ 2500 * (k : ℤ) ^ 2 := by exact_mod_cast hcard
  have hk2Z : (k : ℤ) ≤ 20 * q + 19 := by exact_mod_cast hk2
  have hqZ : (700 : ℤ) ≤ q := by exact_mod_cast hq700
  have hNZ : (0 : ℤ) ≤ N := Int.natCast_nonneg N
  have hkZ : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have h1 : (144 : ℤ) * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6) ≤
      9000 * q * N := by
    rw [← hquad]
    linarith
  have hksq : (k : ℤ) ^ 2 ≤ (20 * (q : ℤ) + 19) ^ 2 := by nlinarith
  have h2 : (9604 : ℤ) * (9000 * q * N) ≤ 9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by
    have hq0 : (0 : ℤ) ≤ 9000 * q := by linarith
    have : (9604 : ℤ) * N ≤ 2500 * (20 * (q : ℤ) + 19) ^ 2 := by linarith
    nlinarith
  have h3 : (9604 : ℤ) * (144 * (6526 * (q : ℤ) ^ 3 - 99 * (q : ℤ) ^ 2 - 109 * q + 6)) ≤
      9000 * q * (2500 * (20 * (q : ℤ) + 19) ^ 2) := by linarith
  have hq2 : (0 : ℤ) ≤ (q : ℤ) ^ 2 := by positivity
  have hq3 : 700 * (q : ℤ) ^ 2 ≤ (q : ℤ) ^ 3 := by nlinarith
  nlinarith

/-- **Proposition 1 of Deshouillers-Freiman 1995** (interface statement of the project plan). -/
theorem prop1 : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    (∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card → T₁.card ≠ T₂.card →
      ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x) →
    9604 * N ≤ 2500 * A.card ^ 2 →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      100 * ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 144 * (s * (A.card - s)) :=
  ⟨10 ^ 8, fun _ hN _ hsub hadm hcard => prop1_explicit hN hsub hadm hcard⟩

end OMA.DF.Prop1

namespace OMA.P_Erdos875_DF_SmallSumset

/-- Some `s` in `[k/10, 3k/4]` has fewer than `2 N` sums of `s` distinct elements
(Proposition 1 of Deshouillers–Freiman 1995 together with the bound of Straus). -/
theorem small_sumset : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → ∀ A : Finset ℕ, (A : Set ℕ) ⊆ Set.Icc 1 N →
    Erdos875.IsAdmissible (A : Set ℕ) → 4 * N ≤ A.card * (A.card + 3) →
    ∃ s : ℕ, A.card ≤ 10 * s ∧ 4 * s ≤ 3 * A.card ∧
      ((A.powersetCard s).image (fun T => ∑ x ∈ T, x)).card < 2 * N := by
  obtain ⟨N₁, hN₁⟩ := OMA.DF.Prop1.prop1
  refine ⟨max N₁ (10 ^ 6), fun N hN A hA hadm h4N => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2 : 10 ^ 6 ≤ N := le_trans (le_max_right _ _) hN
  have hk : 100 ≤ A.card := by
    by_contra hc
    have h1 : A.card * (A.card + 3) ≤ 99 * (99 + 3) := Nat.mul_le_mul (by omega) (by omega)
    omega
  have hadmF : ∀ T₁ T₂ : Finset ℕ, T₁ ⊆ A → T₂ ⊆ A → 1 ≤ T₁.card → 1 ≤ T₂.card →
      T₁.card ≠ T₂.card → ∑ x ∈ T₁, x ≠ ∑ x ∈ T₂, x := by
    intro T₁ T₂ h1 h2 c1 c2 hne heq
    exact Set.disjoint_left.mp (hadm (show T₁.card ∈ Set.Ici 1 from c1)
      (show T₂.card ∈ Set.Ici 1 from c2) hne)
      ⟨T₁, Finset.coe_subset.mpr h1, rfl, rfl⟩ ⟨T₂, Finset.coe_subset.mpr h2, rfl, heq.symm⟩
  have hkk : 100 * A.card ≤ A.card * A.card := Nat.mul_le_mul_right _ hk
  have hexp : A.card * (A.card + 3) = A.card * A.card + 3 * A.card := by ring
  have hsq : A.card ^ 2 = A.card * A.card := sq _
  obtain ⟨s, hs1, hs2, hs3⟩ := hN₁ N hN1 A hA hadmF (by rw [hsq]; omega)
  have hstr := OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1.straus_bound hA hadm
  refine ⟨s, hs1, hs2, ?_⟩
  have hsk : 4 * (s * (A.card - s)) ≤ A.card * A.card := by
    obtain ⟨d, hd⟩ : ∃ d, A.card = s + d := ⟨A.card - s, by omega⟩
    rw [hd, Nat.add_sub_cancel_left]
    nlinarith [sq_nonneg ((s : ℤ) - d)]
  omega

end OMA.P_Erdos875_DF_SmallSumset

theorem OMA.solution : OMA.R_Erdos875_erdos_875_variants_deshouillers_freiman_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Erdos875_DF_SmallSumset.small_sumset
