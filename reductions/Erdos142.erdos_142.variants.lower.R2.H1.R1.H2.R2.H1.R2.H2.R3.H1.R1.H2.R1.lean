import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1
import Mathlib

/-! Reflect an auxiliary set `D` across each possible sum. Summed over the resulting
subsets of `A`, the number of three-term progressions is the scalar product of the two
progression counts by common difference. Comparing each fibre with the same minimizer
leaves two estimates involving only sum representations and progression counts. The
first uses `D = A`, the second allows an asymmetric template. -/
namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1

open Finset
open scoped BigOperators Classical

/-- When the third moment of the sum fibres pays for the individual points, only
equal-difference pairs of progressions in `A` itself need to be estimated. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
    A.card^5 ≤ N*E A → A.card^3*R A ≤ K*N*E A

/-- For low third moment in `A` itself, find a separate reflection template with few
common-difference progression pairs relative to its mixed third moment. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ (N : ℕ) (A : Finset ℕ), 0 < N → A ⊆ Finset.Icc 1 N →
    (A : Set ℕ).IsAPOfLengthFree 4 →
    (∀ t M : ℕ, 0 < M → M < N →
      N * (A ∩ Finset.Icc (t + 1) (t + M)).card ^ 3 < M * A.card ^ 3) →
    N < A.card ^ 3 →
    4 * N < ((A ×ˢ Finset.Icc 1 N).filter (fun p => p.1 + p.2 ∈ A ∧ p.1 + 2 * p.2 ∈ A)).card →
    N * A.card < ((A ×ˢ A).image (fun p => p.1 + p.2)).card ^ 2 →
    N ^ 2 ≤ 4 * A.card ^ 3 →
    (rothNumberNat N)^2 < A.card*N →
    (N : ℝ) * Real.exp (-8*Real.sqrt (Real.log N)) < (A.card : ℝ) →
    let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let E (D : Finset ℕ) := ∑ t ∈ Icc 2 (2*N), (F D t).card^3
    let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
    let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
    N*E A < A.card^5 → ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card + R D) ≤ K*N*E D

/-- Sum over the fibres of `(a,b) ↦ a+b+k`. The first coordinate determines the second. -/
theorem sum_reflections (X Y I : Finset ℕ) (k : ℕ)
    (hm : ∀ a ∈ X, ∀ b ∈ Y, a+b+k ∈ I) :
    ∑ t ∈ I, (X.filter (fun a => ∃ b ∈ Y, a+b+k=t)).card = X.card*Y.card := by
  classical
  let f := fun p : ℕ × ℕ => p.1+p.2+k
  have maps : ∀ p ∈ X ×ˢ Y, f p ∈ I := fun p hp =>
    hm p.1 (mem_product.mp hp).1 p.2 (mem_product.mp hp).2
  rw [← card_product, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro t _
  apply card_nbij' (fun a => (a,t-(a+k))) Prod.fst
  · intro a ha
    obtain ⟨ha,b,hb,he⟩ := mem_filter.mp ha
    have eq : t-(a+k) = b := by omega
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,by simpa only [eq] using hb⟩,by simpa [f,eq] using he⟩
  · rintro ⟨a,b⟩ hp
    obtain ⟨h,he⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp h).1,b,(mem_product.mp h).2,he⟩
  · intro a _; rfl
  · rintro ⟨a,b⟩ h
    have he : a+b+k=t := (mem_filter.mp h).2
    exact Prod.ext rfl (by dsimp; omega)

/-- Slice oriented progressions by their positive common difference. -/
theorem ap_slices (U J : Finset ℕ) :
    ((U ×ˢ J).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)).card =
      ∑ d ∈ J, (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card := by
  classical
  let E := (U ×ˢ J).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
  have maps : ∀ p ∈ E, p.2 ∈ J := fun _ h => (mem_product.mp (mem_filter.mp h).1).2
  rw [show ((U ×ˢ J).filter _).card = E.card by rfl, card_eq_sum_card_fiberwise maps]
  apply sum_congr rfl
  intro d hd
  apply card_nbij' Prod.fst (fun a => (a,d))
  · rintro ⟨a,e⟩ hp
    obtain ⟨he,rfl⟩ := mem_filter.mp hp
    obtain ⟨hmem,hprog⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_product.mp hmem).1,hprog⟩
  · intro a ha
    obtain ⟨ha,hprog⟩ := mem_filter.mp ha
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨ha,hd⟩,hprog⟩,rfl⟩
  · rintro ⟨a,e⟩ h
    have h' : e=d := (mem_filter.mp h).2
    simp [h']
  · intro a _; rfl

/-- Two increasing progressions paired by a reflection have the same difference and opposite
orientations. Their starting points `a,b` determine the unique reflection sum `a+b+2*d`. -/
theorem reflected_counts {N : ℕ} (A D : Finset ℕ) (hA : A ⊆ Icc 1 N) (hD : D ⊆ Icc 1 N) :
    let I := Icc 2 (2*N)
    let F (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
    let Q (U : Finset ℕ) (d : ℕ) := U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)
    let P (U : Finset ℕ) := (U ×ˢ Icc 1 N).filter (fun w => w.1+w.2 ∈ U ∧ w.1+2*w.2 ∈ U)
    (∑ t ∈ I, (F t).card) = A.card*D.card ∧
      (∑ t ∈ I, (P (F t)).card) = ∑ d ∈ Icc 1 N, (Q A d).card*(Q D d).card := by
  classical
  intro I F Q P
  constructor
  · simpa [F] using sum_reflections A D I 0 (fun a ha b hb => by
      obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA ha)
      obtain ⟨hb1,hbN⟩ := mem_Icc.mp (hD hb)
      exact mem_Icc.mpr ⟨by omega,by omega⟩)
  have fibre (t d : ℕ) : Q (F t) d = (Q A d).filter (fun a => ∃ b ∈ Q D d, a+b+2*d=t) := by
    ext a
    simp only [Q,F,mem_filter]
    constructor
    · rintro ⟨⟨ha,b₀,h₀,e₀⟩,⟨ham,b₁,h₁,e₁⟩,hae,b,hb,e⟩
      have em : b+d=b₁ := by omega
      have ee : b+2*d=b₀ := by omega
      exact ⟨⟨ha,ham,hae⟩,b,⟨hb,em ▸ h₁,ee ▸ h₀⟩,by omega⟩
    · rintro ⟨⟨ha,ham,hae⟩,b,⟨hb,hbm,hbe⟩,he⟩
      exact ⟨⟨ha,b+2*d,hbe,by omega⟩,⟨ham,b+d,hbm,by omega⟩,hae,b,hb,by omega⟩
  calc (∑ t ∈ I, (P (F t)).card) = ∑ t ∈ I, ∑ d ∈ Icc 1 N, (Q (F t) d).card :=
         sum_congr rfl fun t _ => ap_slices (F t) (Icc 1 N)
       _ = ∑ d ∈ Icc 1 N, ∑ t ∈ I, (Q (F t) d).card := sum_comm
       _ = _ := by
         apply sum_congr rfl
         intro d _
         simp_rw [fibre]
         apply sum_reflections
         intro a ha b hb
         obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA (mem_filter.mp ha).1)
         have hlast := (mem_Icc.mp (hA (mem_filter.mp ha).2.2)).2
         obtain ⟨hb1,hbN⟩ := mem_Icc.mp (hD (mem_filter.mp hb).1)
         exact mem_Icc.mpr ⟨by omega,by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1.H2 := by
  classical
  rintro ⟨K₁,h₁⟩ ⟨K₂,h₂⟩
  let K := K₁+K₂+1
  refine ⟨K,?_⟩
  intro N A hN hA h4 hlocal hsize hAP hsum hscale hroth hdense
  let I := Icc 2 (2*N)
  let F (D : Finset ℕ) (t : ℕ) := A.filter (fun a => ∃ b ∈ D, a+b=t)
  let E (D : Finset ℕ) := ∑ t ∈ I, (F D t).card^3
  let Q (U : Finset ℕ) (d : ℕ) := (U.filter (fun a => a+d ∈ U ∧ a+2*d ∈ U)).card
  let R (D : Finset ℕ) := ∑ d ∈ Icc 1 N, Q A d * Q D d
  intro P S hSA hS hmin _ _
  have hApos := hS.mono hSA
  obtain ⟨D,hD,hDpos,hbudget⟩ : ∃ D ⊆ Icc 1 N, D.Nonempty ∧
      A.card^3*(A.card*D.card + R D) ≤ K*N*E D := by
    by_cases high : A.card^5 ≤ N*E A
    · refine ⟨A,hA,hApos,?_⟩
      have cross : A.card^3*R A ≤ K₁*N*E A :=
        h₁ N A hN hA h4 hlocal hsize hAP hsum hscale hroth hdense high
      calc _ = A.card^5 + A.card^3*R A := by ring
           _ ≤ N*E A + K₁*N*E A := Nat.add_le_add high cross
           _ = (K₁+1)*N*E A := by ring
           _ ≤ _ := by gcongr; dsimp [K]; omega
    · obtain ⟨D,hD,hne,hc⟩ := h₂ N A hN hA h4 hlocal hsize hAP hsum hscale hroth hdense (by exact lt_of_not_ge high)
      refine ⟨D,hD,hne,hc.trans ?_⟩
      apply Nat.mul_le_mul_right
      apply Nat.mul_le_mul_right
      dsimp [K]; omega
  obtain ⟨a,ha⟩ := hApos
  obtain ⟨b,hb⟩ := hDpos
  have hI : a+b ∈ I := by
    obtain ⟨ha1,haN⟩ := mem_Icc.mp (hA ha)
    obtain ⟨hb1,hbN⟩ := mem_Icc.mp (hD hb)
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hn : (F D (a+b)).Nonempty := ⟨a,mem_filter.mpr ⟨ha,b,hb,rfl⟩⟩
  have hE : 0 < E D := (pow_pos hn.card_pos 3).trans_le (single_le_sum (f := fun t => (F D t).card^3) (fun _ _ => Nat.zero_le _) hI)
  have compare (t : ℕ) : (S.card+(P S).card)*(F D t).card^3 ≤
      ((F D t).card+(P (F D t)).card)*S.card^3 := by
    by_cases ht : (F D t).Nonempty
    · exact hmin _ (filter_subset _ _) ht
    · simp [not_nonempty_iff_eq_empty.mp ht]
  obtain ⟨counts,pairs⟩ := reflected_counts A D hA hD
  change (∑ t ∈ I, (F D t).card) = A.card*D.card at counts
  change (∑ t ∈ I, (P (F D t)).card) = R D at pairs
  have hsum' : (S.card+(P S).card)*E D ≤ (A.card*D.card+R D)*S.card^3 := by
    calc _ = ∑ t ∈ I, (S.card+(P S).card)*(F D t).card^3 := by simp [E,mul_sum]
         _ ≤ ∑ t ∈ I, ((F D t).card+(P (F D t)).card)*S.card^3 := sum_le_sum fun t _ => compare t
         _ = _ := by rw [← sum_mul, sum_add_distrib, counts,pairs]
  apply Nat.le_of_mul_le_mul_right (c := E D) _ hE
  calc _ = A.card^3*((S.card+(P S).card)*E D) := by ring
       _ ≤ A.card^3*((A.card*D.card+R D)*S.card^3) := Nat.mul_le_mul_left _ hsum'
       _ = (A.card^3*(A.card*D.card+R D))*S.card^3 := by ring
       _ ≤ (K*N*E D)*S.card^3 := Nat.mul_le_mul_right _ hbudget
       _ = _ := by ring

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R3_H1_R1_H2_R1
