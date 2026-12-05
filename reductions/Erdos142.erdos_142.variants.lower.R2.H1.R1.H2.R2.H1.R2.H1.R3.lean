import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3

open Finset Erdos142

def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    4 * N < A.card ^ 3 →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2 →
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card)
        ≤ K * N * B.card ^ 3

def H2 : Prop :=
  ∀ (N : ℕ) (A : Finset ℕ),
    ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 ≤ N * A.card →
    A.card ^ 7 ≤ N * (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card ^ 2

theorem nonempty_of_ap3_gt {N : ℕ} {A : Finset ℕ} (hN : 0 < N)
    (hcount : N < ((A ×ˢ Finset.Icc 1 N).filter
      (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card) : A.Nonempty := by
  obtain ⟨p, hp⟩ := Finset.card_pos.mp (lt_trans hN hcount)
  exact ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩

theorem singleton_model_of_cube_le {N : ℕ} {A : Finset ℕ}
    (hA : A.Nonempty) (hcube : A.card ^ 3 ≤ 4 * N) :
    ∃ B ⊆ A, B.Nonempty ∧ ∃ (d : ℕ) (φ : ℕ → Fin d → ℤ) (E : Finset (ℕ × ℕ)),
      Set.InjOn φ (B : Set ℕ) ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a + t ∈ B → a + 2 * t ∈ B →
        (¬ ∀ i, φ a i + φ (a + 2 * t) i = 2 * φ (a + t) i) → (a, t) ∈ E) ∧
      A.card ^ 3 * ((B.image (fun x => ∑ i, (φ x i) ^ 2)).card) ^ 2 * (B.card + E.card)
        ≤ 4 * N * B.card ^ 3 := by
  classical
  obtain ⟨x, hx⟩ := hA
  refine ⟨{x}, ?_, ?_, 0, (fun _ => Fin.elim0), ∅, ?_, ?_, ?_⟩
  · intro y hy
    have hyx : y = x := Finset.mem_singleton.mp hy
    simpa only [hyx] using hx
  · exact Finset.singleton_nonempty x
  · intro a ha b hb _
    exact (Finset.mem_singleton.mp ha).trans (Finset.mem_singleton.mp hb).symm
  · intro a t ht ha ham _ _
    have hax : a = x := Finset.mem_singleton.mp ha
    have hamx : a + t = x := Finset.mem_singleton.mp ham
    omega
  · simpa only [Finset.image_singleton, Finset.card_singleton, Finset.card_empty,
      one_pow, Nat.add_zero, Nat.mul_one] using hcube

theorem energy_pos_of_nonempty {A : Finset ℕ} (hA : A.Nonempty) :
    0 < (((A ×ˢ A) ×ˢ (A ×ˢ A)).filter
      (fun q => q.1.1 + q.1.2 = q.2.1 + q.2.2)).card := by
  obtain ⟨x, hx⟩ := hA
  apply Finset.card_pos.mpr
  refine ⟨((x, x), (x, x)), Finset.mem_filter.mpr ⟨?_, rfl⟩⟩
  exact Finset.mem_product.mpr
    ⟨Finset.mem_product.mpr ⟨hx, hx⟩, Finset.mem_product.mpr ⟨hx, hx⟩⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2.H1 := by
  classical
  rintro ⟨K, hextract⟩ henergy
  refine ⟨max K 4, ?_⟩
  intro N A hN hsub hfree hflat hap hsum
  by_cases hcube : A.card ^ 3 ≤ 4 * N
  · obtain ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost⟩ :=
      singleton_model_of_cube_le (nonempty_of_ap3_gt hN hap) hcube
    refine ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_right K 4))
  · obtain ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost⟩ :=
      hextract N A hN hsub hfree hflat hap hsum (lt_of_not_ge hcube)
        (henergy N A hsum)
    refine ⟨B, hBA, hB, d, φ, E, hinj, hbad, hcost.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_left K 4))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R3
