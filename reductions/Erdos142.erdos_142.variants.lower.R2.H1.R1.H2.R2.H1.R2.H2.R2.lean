import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2
import Mathlib

/-!
Injective 3-AP count bound, unconditional low-3-AP elimination, and additive doubling split
in the large-sumset localized progression regime of Erdos problem 142.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2

lemma ap3_card_le_sq {N : ℕ} (A : Finset ℕ) :
    ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤
      A.card ^ 2 := by
  let T := (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  let f : ℕ × ℕ → ℕ × ℕ := fun p => (p.1, p.1 + p.2)
  have hmaps : ∀ p ∈ T, f p ∈ A ×ˢ A := by
    intro p hp
    obtain ⟨hp1, hp2, _⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_product.mpr ⟨(Finset.mem_product.mp hp1).1, hp2⟩
  have hinj : Set.InjOn f (T : Set (ℕ × ℕ)) := by
    intro p _ q _ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    exact Prod.ext h1 (by omega)
  calc T.card
      ≤ (A ×ˢ A).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = A.card * A.card := Finset.card_product A A
    _ = A.card ^ 2 := (sq A.card).symm

lemma nonempty_of_lt_ap3_card {N : ℕ} {A : Finset ℕ}
    (hlt : N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card) :
    A.Nonempty := by
  have hpos : 0 < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card := by omega
  obtain ⟨p, hp⟩ := Finset.card_pos.mp hpos
  exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩

lemma low_ap3_witness {N : ℕ} {A : Finset ℕ} (hA : A ⊆ Finset.Icc 1 N)
    (hlt : N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card)
    (hlow : ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card ≤ 10 * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ 11 * N * B.card ^ 3 := by
  let T := (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  refine ⟨A, Finset.Subset.rfl, nonempty_of_lt_ap3_card hlt, 1, fun _ => 0, T, ?_, ?_⟩
  · intro a t ht ha hm he _ _
    have hhi : a + 2 * t ≤ N := (Finset.mem_Icc.mp (hA he)).2
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_Icc.mpr ⟨ht, by omega⟩⟩, hm, he⟩
  · have hAcard : A.card ≤ N := by
      have hc := Finset.card_le_card hA
      simpa using hc
    have hsum : A.card + T.card ≤ 11 * N := by dsimp [T]; omega
    calc A.card ^ 3 * 1 ^ 2 * (A.card + T.card)
        = A.card ^ 3 * (A.card + T.card) := by ring
      _ ≤ A.card ^ 3 * (11 * N) := Nat.mul_le_mul_left _ hsum
      _ = 11 * N * A.card ^ 3 := by ring

/-- Moderate additive doubling regime: |A + A|^2 <= |A|^3 with high 3-AP count > 10 N. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N < A.card ^ 2 →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ A.card ^ 3 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

/-- High additive doubling regime: |A|^3 < |A + A|^2 with high 3-AP count > 10 N. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    10 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N < A.card ^ 2 →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    A.card ^ 3 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (q : ℕ) (c : ℕ → Fin q) (E : Finset (ℕ × ℕ)),
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        c a = c (a + t) → c (a + t) = c (a + 2 * t) → (a, t) ∈ E) ∧
      A.card ^ 3 * q ^ 2 * (B.card + E.card) ≤ K * N * B.card ^ 3

/-- Deduction of the full large-sumset piece extraction bound from the doubling split. -/
theorem main : H1 → H2 →
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H2 := by
  rintro ⟨K1, h1⟩ ⟨K2, h2⟩
  refine ⟨max 11 (max K1 K2), fun N A hN hA hfree hflat hT hsum => ?_⟩
  let T := (A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)
  by_cases hlow : T.card ≤ 10 * N
  · obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ := low_ap3_witness hA hT hlow
    refine ⟨B, hBA, hBne, q, c, E, hcov, hcost.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hT10 : 10 * N < T.card := by omega
    have hAsq : N < A.card ^ 2 := lt_of_lt_of_le hT (ap3_card_le_sq A)
    by_cases hmod : ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ A.card ^ 3
    · obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ :=
        h1 N A hN hA hfree hflat hT10 hAsq hsum hmod
      refine ⟨B, hBA, hBne, q, c, E, hcov, hcost.trans ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((le_max_left _ _).trans (le_max_right _ _)))
    · have hhigh : A.card ^ 3 < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 := by omega
      obtain ⟨B, hBA, hBne, q, c, E, hcov, hcost⟩ :=
        h2 N A hN hA hfree hflat hT10 hAsq hsum hhigh
      refine ⟨B, hBA, hBne, q, c, E, hcov, hcost.trans ?_⟩
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        ((le_max_right _ _).trans (le_max_right _ _)))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R2
