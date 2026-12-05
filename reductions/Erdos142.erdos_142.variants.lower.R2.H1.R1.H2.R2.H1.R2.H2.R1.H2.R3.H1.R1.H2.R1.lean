import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1

-- Reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3.H1.R1.H2.R1 of step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R3.H1.R1.H2
-- Credit: @eltociear

/-!
Count two parallel three-term progressions either by their common difference or
by the distance between their starts. This settles the low pair-count regime by
averaging over shift intersections. In the remaining regime the two questions
are bounds on the sum of finite, single-residue independence numbers.
The scale separating the questions is the same square-density threshold
that defines dense shifts in the parent. All differences counted are positive.
-/

namespace OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1

open Finset

/-- The residue-rank estimate when every eligible step has few triple starts. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12),
  let I := Icc 1 N
  let U := fun d => A.filter fun x => x+d ∈ A
  let T := fun (X : Finset ℕ) (m : ℕ) => (X ×ˢ I).filter fun p =>
    p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
  let S := fun e => A.filter fun x => x+e ∈ A ∧ x+2*e ∈ A
  let D := I.filter fun d => (U d).Nonempty
  let J := I.filter (12 ∣ ·)
  0 < N → A ⊆ I → (A : Set ℕ).IsAPOfLengthFree 4 →
  (∀ t M : ℕ, 0 < M → M < N →
    N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
  10*N < (T A 144).card → (Erdos142.r 3 N)^2 < N*A.card →
  40*N < A.card^2 →
  (∀ d ∈ I, A.card^3 ≤ 4*N*(U d).card^2 → 4*(U d).card < (T (U d) 12).card) →
  4*(T A 12).card < (A.filter fun x => x%12 = r.val).card*A.card →
  10*N < (T A 12).card → N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
  (∀ d ∈ range (N+1), let V := U d; let E := T V 12
    (N:ℝ)*(∑ x ∈ V, (Real.sqrt (max 1 ((E.filter fun p =>
      x=p.1 ∨ x=p.1+p.2 ∨ x=p.1+2*p.2).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
  A.card^3*(A.card.choose 2)^2 < 4*N*(∑ d ∈ I, (U d).card^2)^2 →
  216*N*(∑ d ∈ D, (U d).card^3) <
    A.card^3*9*((∑ d ∈ D, (U d).card) + ∑ e ∈ J, (S e).card.choose 2) →
  (∀ e ∈ J, N*(S e).card^2 < A.card^3) →
  ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
    let rank := fun i => (((A.filter fun x => x%m=i).powerset.filter
      fun B => (T B m).card = 0).sup Finset.card)
    A.card^3*9^k ≤ C*N*(∑ i ∈ range m, rank i)^2

/-- The residue-rank estimate with an explicit popular common difference. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (N : ℕ) (A : Finset ℕ) (r : Fin 12),
  let I := Icc 1 N
  let U := fun d => A.filter fun x => x+d ∈ A
  let T := fun (X : Finset ℕ) (m : ℕ) => (X ×ˢ I).filter fun p =>
    p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
  let S := fun e => A.filter fun x => x+e ∈ A ∧ x+2*e ∈ A
  let D := I.filter fun d => (U d).Nonempty
  let J := I.filter (12 ∣ ·)
  0 < N → A ⊆ I → (A : Set ℕ).IsAPOfLengthFree 4 →
  (∀ t M : ℕ, 0 < M → M < N →
    N*(A ∩ Icc (t+1) (t+M)).card^3 < M*A.card^3) →
  10*N < (T A 144).card → (Erdos142.r 3 N)^2 < N*A.card →
  40*N < A.card^2 →
  (∀ d ∈ I, A.card^3 ≤ 4*N*(U d).card^2 → 4*(U d).card < (T (U d) 12).card) →
  4*(T A 12).card < (A.filter fun x => x%12 = r.val).card*A.card →
  10*N < (T A 12).card → N*A.card < ((A ×ˢ A).image (fun p => p.1+p.2)).card^2 →
  (∀ d ∈ range (N+1), let V := U d; let E := T V 12
    (N:ℝ)*(∑ x ∈ V, (Real.sqrt (max 1 ((E.filter fun p =>
      x=p.1 ∨ x=p.1+p.2 ∨ x=p.1+2*p.2).card) : ℕ))⁻¹)^2 < (A.card:ℝ)^3) →
  A.card^3*(A.card.choose 2)^2 < 4*N*(∑ d ∈ I, (U d).card^2)^2 →
  216*N*(∑ d ∈ D, (U d).card^3) <
    A.card^3*9*((∑ d ∈ D, (U d).card) + ∑ e ∈ J, (S e).card.choose 2) →
  (∃ e ∈ J, A.card^3 ≤ N*(S e).card^2) →
  ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
    let rank := fun i => (((A.filter fun x => x%m=i).powerset.filter
      fun B => (T B m).card = 0).sup Finset.card)
    A.card^3*9^k ≤ C*N*(∑ i ∈ range m, rank i)^2

section Counting

private theorem pair_fiber (S : Finset ℕ) (d : ℕ) (hd : 0 < d) :
    (S.filter fun x => x+d ∈ S).card =
      (((S ×ˢ S).filter fun p => p.1 < p.2).filter fun p => p.2-p.1=d).card := by
  apply card_bij' (fun x _ => (x,x+d)) (fun p _ => p.1)
  · intro x hx
    simp at hx
    simp [hx, hd]
  · rintro ⟨x,y⟩ hp
    simp at hp
    rcases hp with ⟨⟨⟨hx,hy⟩,hlt⟩,heq⟩
    exact mem_filter.mpr ⟨hx, by convert hy using 1; omega⟩
  · intros; rfl
  · rintro ⟨x,y⟩ hp
    simp at hp
    exact Prod.ext rfl (by dsimp; omega)

theorem count_shifts (S : Finset ℕ) (N : ℕ) (hS : S ⊆ Icc 1 N) :
    ∑ d ∈ Icc 1 N, (S.filter fun x => x+d ∈ S).card = S.card.choose 2 := by
  calc
    _ = ∑ d ∈ Icc 1 N, (((S ×ˢ S).filter fun p => p.1 < p.2).filter fun p => p.2-p.1=d).card :=
      sum_congr rfl (fun d hd => pair_fiber S d (mem_Icc.mp hd).1)
    _ = _ := by
      rw [sum_card_fiberwise_eq_card_filter, filter_eq_self.mpr, card_product_filter_lt]
      rintro ⟨x,y⟩ h
      obtain ⟨hxy,hlt⟩ := mem_filter.mp h
      have hy := (mem_Icc.mp (hS (mem_product.mp hxy).2)).2
      exact mem_Icc.mpr ⟨by dsimp at *; omega, by dsimp at *; omega⟩

/-- Count triples first by their positive common difference. -/
private theorem triples_by_step (X : Finset ℕ) (N m : ℕ) :
    ((X ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2).card =
      ∑ e ∈ (Icc 1 N).filter (m ∣ ·), (X.filter fun x => x+e ∈ X ∧ x+2*e ∈ X).card := by
  let E := (Icc 1 N).filter (m ∣ ·)
  let P := (X ×ˢ Icc 1 N).filter fun p => p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
  have hf : ∀ p ∈ P, p.2 ∈ E := by
    intro p hp
    obtain ⟨h₀,_,_,hm⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_product.mp h₀).2, hm⟩
  change P.card = _
  rw [card_eq_sum_card_fiberwise hf]
  apply sum_congr rfl
  intro e he
  obtain ⟨hI,hm⟩ := mem_filter.mp he
  refine card_bij' (fun p _ => p.1) (fun x _ => (x,e)) ?_ ?_ ?_ ?_
  · rintro ⟨x,y⟩ hp
    obtain ⟨h,rfl⟩ := mem_filter.mp hp
    simpa [P, hI, hm, and_assoc] using h
  · intro x hx
    exact mem_filter.mpr ⟨by simpa [P, hI, hm, and_assoc] using hx, rfl⟩
  · intro p hp
    exact Prod.ext rfl (mem_filter.mp hp).2.symm
  · intros; rfl

private theorem parallel_pairs (N : ℕ) (A : Finset ℕ) (hA : A ⊆ Icc 1 N) :
    let I := Icc 1 N
    let U := fun d => A.filter fun x => x+d ∈ A
    let T := fun (X : Finset ℕ) => (X ×ˢ I).filter fun p =>
      p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ 12 ∣ p.2
    let S := fun e => A.filter fun x => x+e ∈ A ∧ x+2*e ∈ A
    (∑ d ∈ I, (T (U d)).card) = ∑ e ∈ I.filter (12 ∣ ·), (S e).card.choose 2 := by
  intro I U T S
  unfold T I
  simp_rw [triples_by_step]
  rw [sum_comm]
  apply sum_congr rfl
  intro e _
  rw [← count_shifts (S e) N ((filter_subset ..).trans hA)]
  apply sum_congr rfl
  intro d _
  congr 1
  ext x
  simp only [U, S, mem_filter, Nat.add_right_comm x e d, Nat.add_right_comm x (2*e) d]
  tauto

/-- Independently attained fibre maxima assemble: a triple with step divisible
by m stays in the residue class of its first point. -/
private theorem assemble (A : Finset ℕ) (N m : ℕ) :
    let T := fun (X : Finset ℕ) => (X ×ˢ Icc 1 N).filter fun p =>
      p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
    let pools := fun i => (A.filter fun x => x%m=i).powerset.filter fun B => (T B).card=0
    ∃ B ⊆ A, (T B).card=0 ∧ B.card = ∑ i ∈ range m, (pools i).sup Finset.card := by
  classical
  intro T pools
  have pool_nonempty (i : ℕ) : (pools i).Nonempty := ⟨∅, by simp [pools,T]⟩
  have pick (i : ℕ) : ∃ F ∈ pools i, (pools i).sup Finset.card = F.card :=
    exists_mem_eq_sup _ (pool_nonempty i) _
  choose F hF hcard using pick
  have member {i x : ℕ} (hx : x ∈ F i) : x ∈ A ∧ x%m=i :=
    mem_filter.mp ((mem_powerset.mp (mem_filter.mp (hF i)).1) hx)
  let B := (range m).biUnion F
  have recover {x : ℕ} (hx : x ∈ B) : x ∈ F (x%m) := by
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    simpa only [(member hi).2] using hi
  refine ⟨B, fun x hx => (member (recover hx)).1, ?_, ?_⟩
  · apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨x,d⟩ hp
    obtain ⟨h, hx₁, hx₂, hd⟩ := mem_filter.mp hp
    obtain ⟨hx,hdI⟩ := mem_product.mp h
    have hmod : d%m=0 := Nat.mod_eq_zero_of_dvd hd
    have h₁ : (x+d)%m=x%m := by simp [Nat.add_mod, hmod]
    have h₂ : (x+2*d)%m=x%m := by simp [Nat.add_mod, Nat.mul_mod, hmod]
    have hbad : (x,d) ∈ T (F (x%m)) := mem_filter.mpr ⟨mem_product.mpr ⟨recover hx,hdI⟩,
      by simpa only [h₁] using recover hx₁, by simpa only [h₂] using recover hx₂, hd⟩
    have hempty := card_eq_zero.mp (mem_filter.mp (hF (x%m))).2
    simp only [hempty, notMem_empty] at hbad
  · change ((range m).biUnion F).card = _
    rw [card_biUnion]
    · exact sum_congr rfl fun i _ => (hcard i).symm
    · intro i _ j _ hij
      exact disjoint_left.mpr fun x hi hj => hij ((member hi).2.symm.trans (member hj).2)

end Counting

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1.H2 := by
  intro dispersed popular
  obtain ⟨C₁,h₁⟩ := dispersed
  obtain ⟨C₂,h₂⟩ := popular
  let L := max 216 (max C₁ C₂)
  refine ⟨L, ?_⟩
  intro N A r hN hA hfree hlocal ht12 ht144 hsum hr3 hr hsize htrip hdeg hmoment hex
  let I := Icc 1 N
  let U := fun d => A.filter fun x => x+d ∈ A
  let T := fun (X : Finset ℕ) (m : ℕ) => (X ×ˢ I).filter fun p =>
    p.1+p.2 ∈ X ∧ p.1+2*p.2 ∈ X ∧ m ∣ p.2
  let S := fun e => A.filter fun x => x+e ∈ A ∧ x+2*e ∈ A
  let D := I.filter fun d => (U d).Nonempty
  let J := I.filter (12 ∣ ·)
  let P := ∑ e ∈ J, (S e).card.choose 2
  have hAc : 0 < A.card := by by_contra! h; simp [show A.card = 0 by omega] at hsize
  have hD : D.Nonempty := by
    obtain ⟨d, hd, h⟩ := hex
    refine ⟨d, mem_filter.mpr ⟨hd, card_pos.mp ?_⟩⟩
    change A.card^3 ≤ 4*N*(U d).card^2 at h
    by_contra! hz
    simp [show (U d).card = 0 by omega, hAc.ne'] at h
  by_cases good : A.card^3*9*((∑ d ∈ D, (U d).card)+P) ≤ 216*N*(∑ d ∈ D, (U d).card^3)
  · have hle : (∑ d ∈ D, (T (U d) 12).card) ≤ P := by
      change _ ≤ ∑ e ∈ J, (S e).card.choose 2
      rw [← parallel_pairs N A hA]
      exact sum_le_sum_of_subset (filter_subset ..)
    have pick : ∃ d ∈ D, A.card^3*9*((U d).card+(T (U d) 12).card) ≤ 216*N*(U d).card^3 := by
      by_contra! fail
      have hlt := sum_lt_sum_of_nonempty hD fail
      simp only [← mul_sum, sum_add_distrib] at hlt
      exact (not_lt_of_ge (le_trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left hle _)) good)) hlt
    obtain ⟨d,hd,hdcost⟩ := pick
    refine ⟨U d, filter_subset .., (mem_filter.mp hd).2, 12, 1, by decide, by decide, ?_⟩
    simpa only [pow_one] using hdcost.trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N (le_max_left 216 (max C₁ C₂))))
  · have rank_result : ∃ m k : ℕ, 0 < m ∧ m ≤ 12^k ∧
        A.card^3*9^k ≤ L*N*(∑ i ∈ range m,
          (((A.filter fun x => x%m=i).powerset.filter fun B => (T B m).card=0).sup Finset.card))^2 := by
      by_cases hp : ∃ e ∈ J, A.card^3 ≤ N*(S e).card^2
      · obtain ⟨m,k,hm,hk,ha⟩ := h₂ N A r hN hA hfree hlocal ht144 hr3 hsize htrip hr ht12 hsum hdeg hmoment
            (lt_of_not_ge good) hp
        exact ⟨m,k,hm,hk,ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N
          ((le_max_right C₁ C₂).trans (le_max_right ..))))⟩
      · push Not at hp
        obtain ⟨m,k,hm,hk,ha⟩ := h₁ N A r hN hA hfree hlocal ht144 hr3 hsize htrip hr ht12 hsum hdeg hmoment
            (lt_of_not_ge good) hp
        exact ⟨m,k,hm,hk,ha.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right N
          ((le_max_left C₁ C₂).trans (le_max_right ..))))⟩
    obtain ⟨m,k,hm,hk,ha⟩ := rank_result
    obtain ⟨B,hBA,hzero,hcard⟩ := assemble A N m
    change A.card^3*9^k ≤ L*N*(∑ i ∈ range m, _)^2 at ha
    rw [← hcard] at ha
    have hpos : 0 < A.card^3*9^k := by positivity
    have hB : 0 < B.card := by
      by_contra! hz
      have hb0 : B.card = 0 := Nat.eq_zero_of_le_zero hz
      rw [hb0, zero_pow (by decide : 2 ≠ 0), Nat.mul_zero] at ha
      exact (Nat.not_lt_of_ge ha) hpos
    refine ⟨B,hBA,card_pos.mp hB,m,k,hm,hk,?_⟩
    rw [hzero, Nat.add_zero, pow_succ B.card 2, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right B.card ha

end OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R3_H1_R1_H2_R1
