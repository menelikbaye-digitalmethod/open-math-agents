import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1

open Finset

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1

/-- Finite branch with a sufficiently large eligible modulus. -/
def H1 : Prop :=
  ∀ (N m : ℕ) (A : Finset ℕ), A ⊆ Icc 1 N → A.Nonempty → 0 < m →
    ∀ D : Finset (ZMod m), ThreeAPFree (D : Set (ZMod m)) →
      A.card*m^2 ≤ N*D.card^2 → N*A.card ≤ m^2 →
      ∃ B ⊆ A, B.Nonempty ∧
        (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
        A.card^3 ≤ 16*N*B.card^2

/-- Hard branch: all originally eligible moduli are below the square-root scale. -/
def H2 : Prop :=
  ∃ L : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
    N < ((A ×ˢ Icc 1 N).filter (fun p => p.1+p.2∈A ∧ p.1+2*p.2∈A)).card →
    let S := (A ×ˢ A).image (fun p => p.1+p.2)
    S.card^2 ≤ N*A.card → N^3 < A.card^4 →
    (∀ D : Finset (ZMod (2*N+1)), ThreeAPFree (D : Set (ZMod (2*N+1))) →
      N*D.card^2 < A.card*(2*N+1)^2) →
    N*A.card^3 < S.card^2 * (∑ t ∈ Icc 1 N, (A.filter (fun x => x+t ∈ A ∧ x+2*t ∈ A)).card^2) →
    (∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m), ThreeAPFree (D : Set (ZMod m)) →
      A.card*m^2 ≤ N*D.card^2 →
      ∃ P : Finset (Finset ℕ), (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ e ∈ P, ∃ a t : ℕ, 0 < t ∧ m ∣ t ∧ a ∈ A ∧ a+t ∈ A ∧ a+2*t ∈ A ∧
          e = {a,a+t,a+2*t}) ∧ A.card < 6*P.card) →
    (∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m),
      ThreeAPFree (D : Set (ZMod m)) → A.card*m^2 ≤ N*D.card^2 →
      m^2 < N*A.card) →
    ∃ B ⊆ A, B.Nonempty ∧
      (∀ a t : ℕ, 0 < t → a ∈ B → a+t ∈ B → a+2*t ∉ B) ∧
      A.card^3 ≤ L*N*B.card^2

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1.H1 := by
  classical
  intro hlarge hsmall
  obtain ⟨K,hK⟩ := hsmall
  refine ⟨max 16 K,?_⟩
  intro N A hN hA hfree hflat hrich S hsum hdense hamb hmoment hmatch
  have ha : A.Nonempty := by
    obtain ⟨p,hp⟩ := card_pos.mp (hN.trans hrich)
    exact ⟨p.1,(mem_product.mp (mem_filter.mp hp).1).1⟩
  by_cases hbig : ∃ m : ℕ, 0 < m ∧ m≤N ∧ ∃ D : Finset (ZMod m),
      ThreeAPFree (D : Set (ZMod m)) ∧ A.card*m^2≤N*D.card^2 ∧ N*A.card ≤ m^2
  · obtain ⟨m,hm,_,D,hD,hden,hscale⟩ := hbig
    obtain ⟨B,hBA,hBp,hfree',hsize⟩ :=
      hlarge N m A hA ha hm D hD hden hscale
    refine ⟨B,hBA,hBp,hfree', hsize.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_left _ _))
  · have hsmallAll : ∀ m : ℕ, 0 < m → m ≤ N → ∀ D : Finset (ZMod m),
        ThreeAPFree (D : Set (ZMod m)) → A.card*m^2 ≤ N*D.card^2 →
        m^2 < N*A.card := by
      intro m hm hmN D hD hden
      exact lt_of_not_ge (fun hscale => hbig ⟨m,hm,hmN,D,hD,hden,hscale⟩)
    obtain ⟨B,hBA,hBp,hfree',hsize⟩ :=
      hK N A hN hA hfree hflat hrich hsum hdense hamb hmoment hmatch hsmallAll
    refine ⟨B,hBA,hBp,hfree',hsize.trans ?_⟩
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le_max_right _ _))

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H1_R1_H2_R1_H1_R1
