import OMAReductions.R_mo_75585_R2
import Mathlib

/-! Counting inclusions between successive levels of a union-closed family. -/

open Finset
open OMA.S_mo_75585 (gen)

private lemma member_generated {F : Finset (Finset ℕ)} {A : Finset ℕ} :
    A ∈ gen F ↔ ∃ G ⊆ F, G.Nonempty ∧ G.sup id = A := by
  simp [gen,and_assoc]

private lemma closed_under_union {F : Finset (Finset ℕ)} {A B : Finset ℕ}
    (ha : A ∈ gen F) (hb : B ∈ gen F) : A ∪ B ∈ gen F := by
  obtain ⟨P,hP,hp,rfl⟩ := member_generated.mp ha
  obtain ⟨Q,hQ,_,rfl⟩ := member_generated.mp hb
  exact member_generated.mpr ⟨P ∪ Q,union_subset hP hQ,hp.mono subset_union_left,Finset.sup_union⟩

private lemma count_successors {F : Finset (Finset ℕ)} (j : ℕ) :
    let U := F.sup id
    let L := (gen F).filter (fun A => A.card = j)
    let K := (gen F).filter (fun A => A.card = j+1)
    L.card * (U.card-j) ≤ U.card.choose (j+1) + j * K.card := by
  classical
  intro U L K
  let T := U.powersetCard (j+1)
  have subsets {A : Finset ℕ} (ha : A ∈ gen F) : A ⊆ U := by
    obtain ⟨G,hG,_,rfl⟩ := member_generated.mp ha
    exact sup_mono hG
  have right (B : Finset ℕ) (hB : B ∈ T) :
      (L.filter (· ⊆ B)).card ≤ 1 + if B ∈ K then j else 0 := by
    have hBcard := (mem_powersetCard.mp hB).2
    by_cases h : B ∈ K
    · rw [if_pos h]
      have hs : L.filter (· ⊆ B) ⊆ B.powersetCard j := by
        intro A ha
        obtain ⟨ha,hAB⟩ := mem_filter.mp ha
        exact mem_powersetCard.mpr ⟨hAB,(mem_filter.mp ha).2⟩
      simpa [card_powersetCard,hBcard,Nat.choose_succ_self_right,Nat.add_comm] using card_le_card hs
    · rw [if_neg h,add_zero]
      apply card_le_one_iff.mpr
      intro A D hA hD
      obtain ⟨hA,hAB⟩ := mem_filter.mp hA
      obtain ⟨hD,hDB⟩ := mem_filter.mp hD
      obtain ⟨ha,hsA⟩ := mem_filter.mp hA
      obtain ⟨hd,hsD⟩ := mem_filter.mp hD
      by_contra ne
      have big : j < (A ∪ D).card := by
        by_contra! bad
        exact ne ((eq_of_subset_of_card_le subset_union_left (bad.trans_eq hsA.symm)).trans
          (eq_of_subset_of_card_le subset_union_right (bad.trans_eq hsD.symm)).symm)
      have eq : A ∪ D = B := eq_of_subset_of_card_le (union_subset hAB hDB) (by omega)
      exact h (mem_filter.mpr ⟨eq ▸ closed_under_union ha hd,hBcard⟩)
  have Ksub : K ⊆ T := by
    intro A ha
    obtain ⟨hA,hc⟩ := mem_filter.mp ha
    exact mem_powersetCard.mpr ⟨subsets hA,hc⟩
  have left (A : Finset ℕ) (ha : A ∈ L) :
      (T.filter (A ⊆ ·)).card = U.card - j := by
    obtain ⟨hA,hc⟩ := mem_filter.mp ha
    rw [card_filter_powersetCard_subset _ _ _ (subsets hA) (by omega),hc]
    simp
  have swap :
      (∑ A ∈ L, (T.filter (A ⊆ ·)).card) = ∑ B ∈ T, (L.filter (· ⊆ B)).card := by
    simp only [card_filter]
    rw [sum_comm]
  have bounds := sum_le_sum right
  have hfilter : T.filter (· ∈ K) = K := by ext B; simp; exact fun h => Ksub h
  calc
    L.card * (U.card - j) = ∑ A ∈ L, (T.filter (A ⊆ ·)).card := (sum_const_nat left).symm
    _ = ∑ B ∈ T, (L.filter (· ⊆ B)).card := swap
    _ ≤ ∑ B ∈ T, (1 + if B ∈ K then j else 0) := bounds
    _ = _ := by
      rw [sum_add_distrib, ← sum_filter, hfilter]
      simp [T,card_powersetCard,Nat.mul_comm]

/-- A full additional point in the support forces a strict gain in the number of unions. -/
private lemma extra_point {F : Finset (Finset ℕ)} {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hs : F.card = n.choose k)
    (hu : ∀ A ∈ F, A.card = k) (hU : (F.sup id).card = n+1) :
    (∑ j ∈ Icc k n, n.choose j) < (gen F).card := by
  let layer := fun j => (gen F).filter (fun A => A.card = j)
  have levels : ∀ j, k ≤ j → j ≤ n → n.choose j ≤ (layer j).card := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro _
      rw [← hs]
      exact card_le_card (fun A hA => mem_filter.mpr
        ⟨member_generated.mpr ⟨{A},by simpa,by simp,by simp⟩,hu A hA⟩)
    | succ j hj ih =>
      intro hn
      have ih' := ih (by omega)
      have inc := count_successors (F := F) j
      change (layer j).card * ((F.sup id).card - j) ≤
        (F.sup id).card.choose (j+1) + j * (layer (j+1)).card at inc
      rw [hU] at inc
      have pascal := Nat.choose_succ_right_eq n j
      have diff : n+1-j = (n-j)+1 := by omega
      have ident : n.choose j * (n+1-j) = (n+1).choose (j+1) + j * n.choose (j+1) := by
        rw [diff,Nat.choose_succ_succ]
        nlinarith only [pascal]
      have step := (Nat.mul_le_mul_right (n+1-j) ih').trans inc
      rw [ident] at step
      exact Nat.le_of_mul_le_mul_left (by omega : j * n.choose (j+1) ≤ j * (layer (j+1)).card) (by omega)
  have nonempty : F.Nonempty := card_pos.mp (hs ▸ Nat.choose_pos hkn)
  let below := (gen F).filter (fun A => A.card ≤ n)
  have ssum : (∑ j ∈ Icc k n, (layer j).card) ≤ below.card := by
    rw [sum_card_fiberwise_eq_card_filter]
    apply card_le_card
    intro A hA
    obtain ⟨hA,hj⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨hA,(mem_Icc.mp hj).2⟩
  have top : F.sup id ∈ gen F := member_generated.mpr ⟨F,Subset.rfl,nonempty,rfl⟩
  have proper : below ⊂ gen F := by
    apply ssubset_iff_subset_ne.mpr
    refine ⟨filter_subset ..,?_⟩
    intro eq
    have hle := (mem_filter.mp (eq ▸ top : F.sup id ∈ below)).2
    omega
  exact ((sum_le_sum (fun j hj => levels j (mem_Icc.mp hj).1 (mem_Icc.mp hj).2)).trans ssum).trans_lt
    (card_lt_card proper)

theorem OMA.solution : OMA.R_mo_75585_R2.H1 := by
  intro n k hk hkn F hs hu hU _ _
  exact extra_point (by omega) (by omega) hs hu hU
