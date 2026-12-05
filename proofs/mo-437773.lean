import OMAStatements.S_mo_437773
import Mathlib

namespace OMA.P_mo_437773

open OMA.S_mo_437773
open scoped Classical

private noncomputable def vec {d : ℕ} (s : ℕ) (A : Finset (Fin d)) : Fin d → ℝ :=
  fun j => if j ∈ A then 1 / Real.sqrt (s : ℝ) else 0

private lemma vec_injective {d s : ℕ} (hs : 0 < s) :
    Function.Injective (vec (d := d) s) := by
  have hne : (1 : ℝ) / Real.sqrt (s : ℝ) ≠ 0 := by positivity
  intro A B hAB
  ext j
  have hj := congrFun hAB j
  simp only [vec] at hj
  by_cases hA : j ∈ A <;> by_cases hB : j ∈ B
  · exact ⟨fun _ => hB, fun _ => hA⟩
  · simp [hA, hB] at hj; exact absurd hj hs.ne'
  · simp [hA, hB] at hj; exact absurd hj.symm (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
  · exact ⟨fun h => absurd h hA, fun h => absurd h hB⟩

private lemma sdiff_card_symm {d : ℕ} {A B : Finset (Fin d)} (h : A.card = B.card) :
    (A \ B).card = (B \ A).card := by
  have h1 := Finset.card_sdiff_add_card_inter A B
  have h2 := Finset.card_sdiff_add_card_inter B A
  rw [Finset.inter_comm] at h2
  omega

private lemma dist_sq_vec {d s : ℕ} (hs : 0 < s) {A B : Finset (Fin d)}
    (hA : A.card = s) (hB : B.card = s) :
    ∑ j : Fin d, (vec s A j - vec s B j) ^ 2 = (2 * ((A \ B).card : ℝ)) / (s : ℝ) := by
  have hsq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
  have hrt_ne : Real.sqrt (s : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)).ne'
  have hterm : ∀ j : Fin d, (vec s A j - vec s B j) ^ 2 =
      (if j ∈ A \ B then 1 / (s : ℝ) else 0) + (if j ∈ B \ A then 1 / (s : ℝ) else 0) := by
    intro j
    by_cases hjA : j ∈ A <;> by_cases hjB : j ∈ B <;>
      simp [vec, hjA, hjB, Finset.mem_sdiff, hsq]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  rw [sdiff_card_symm (hA.trans hB.symm)]
  ring

private lemma shell_card_le {d s : ℕ} (hsd : s ≤ d) {A : Finset (Fin d)} (hA : A.card = s)
    (i : ℕ) :
    (((Finset.univ : Finset (Fin d)).powersetCard s).filter (fun B => (A \ B).card = i)).card ≤
      s.choose i * (d - s).choose i := by
  let S := (Finset.univ : Finset (Fin d)).powersetCard s
  let T := (A.powersetCard i) ×ˢ (Aᶜ.powersetCard i)
  have hcardT : T.card = s.choose i * (d - s).choose i := by
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard,
      hA, Finset.card_compl, Fintype.card_fin, hA]
  rw [← hcardT]
  refine Finset.card_le_card_of_injOn (fun B => (A \ B, B \ A)) ?_ ?_
  · intro B hB
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
      true_and] at hB
    rcases hB with ⟨hBcard, hi⟩
    simp only [T, Finset.mem_coe, Finset.mem_product, Finset.mem_powersetCard]
    refine ⟨⟨Finset.sdiff_subset, hi⟩, ⟨?_, ?_⟩⟩
    · intro x hx
      rw [Finset.mem_compl]
      exact (Finset.mem_sdiff.mp hx).2
    · rw [← sdiff_card_symm (hA.trans hBcard.symm), hi]
  · intro B₁ hB₁ B₂ hB₂ hEq
    have h1 : A \ B₁ = A \ B₂ := congrArg Prod.fst hEq
    have h2 : B₁ \ A = B₂ \ A := congrArg Prod.snd hEq
    ext x
    by_cases hx : x ∈ A
    · constructor <;> intro hmem
      · by_contra hnot
        have : x ∈ A \ B₂ := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
        rw [← h1] at this
        exact (Finset.mem_sdiff.mp this).2 hmem
      · by_contra hnot
        have : x ∈ A \ B₁ := Finset.mem_sdiff.mpr ⟨hx, hnot⟩
        rw [h1] at this
        exact (Finset.mem_sdiff.mp this).2 hmem
    · constructor <;> intro hmem
      · have : x ∈ B₁ \ A := Finset.mem_sdiff.mpr ⟨hmem, hx⟩
        rw [h2] at this
        exact (Finset.mem_sdiff.mp this).1
      · have : x ∈ B₂ \ A := Finset.mem_sdiff.mpr ⟨hmem, hx⟩
        rw [← h2] at this
        exact (Finset.mem_sdiff.mp this).1

private lemma ball_card_le {d s : ℕ} (hsd : s ≤ d) (ε : ℝ) {A : Finset (Fin d)} (hA : A.card = s) :
    (((Finset.univ : Finset (Fin d)).powersetCard s).filter
        (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ))).card ≤
      volume d s ε := by
  let S := (Finset.univ : Finset (Fin d)).powersetCard s
  let I := (Finset.range (s + 1)).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * (s : ℝ))
  have hsub : S.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ)) ⊆
      I.biUnion (fun i => S.filter (fun B => (A \ B).card = i)) := by
    intro B hB
    simp only [Finset.mem_filter] at hB
    rw [Finset.mem_biUnion]
    refine ⟨(A \ B).card, ?_, ?_⟩
    · simp only [I, Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, hB.2⟩
      have hle : (A \ B).card ≤ A.card := Finset.card_le_card Finset.sdiff_subset
      omega
    · simp [hB.1]
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_biUnion_le ?_)
  unfold volume
  exact Finset.sum_le_sum fun i _ => shell_card_le hsd hA i

end OMA.P_mo_437773

open OMA.S_mo_437773 OMA.P_mo_437773
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_437773.main := by
  intro d k ε hε s hsk hsd
  by_cases hs : s = 0
  · subst hs
    refine ⟨{0}, ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_singleton] at hx
      subst hx
      simp
    · simp
    · have hvol : 1 ≤ volume d 0 ε := by
        unfold volume
        have h0 : 0 ∈ (Finset.range 1).filter (fun i : ℕ => 2 * (i : ℝ) ≤ ε ^ 2 * (0 : ℕ)) := by
          simp
        calc 1 = Nat.choose 0 0 * Nat.choose (d - 0) 0 := by simp
          _ ≤ _ := Finset.single_le_sum (f := fun i => Nat.choose 0 i * Nat.choose (d - 0) i)
              (fun i _ => Nat.zero_le _) h0
      simp [hvol]
  · have hs_pos : 0 < s := Nat.pos_of_ne_zero hs
    let S : Finset (Finset (Fin d)) := (Finset.univ : Finset (Fin d)).powersetCard s
    let Good : Finset (Finset (Finset (Fin d))) := S.powerset.filter fun C =>
      (C : Set (Finset (Fin d))).Pairwise fun A B => ¬ (2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ))
    have hGood_ne : Good.Nonempty := ⟨∅, by simp [Good]⟩
    obtain ⟨C, hC_mem, hC_max⟩ := Finset.exists_max_image Good Finset.card hGood_ne
    simp only [Good, Finset.mem_filter, Finset.mem_powerset] at hC_mem
    rcases hC_mem with ⟨hCS, hC_pair⟩
    have hcover : S ⊆ C.biUnion fun A =>
        S.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ)) := by
      intro B hB
      rw [Finset.mem_biUnion]
      by_cases hBC : B ∈ C
      · refine ⟨B, hBC, ?_⟩
        simp only [Finset.mem_filter, hB, true_and, Finset.sdiff_self, Finset.card_empty,
          Nat.cast_zero, mul_zero]
        positivity
      · by_contra hno
        push Not at hno
        have hpair' : ((insert B C : Finset (Finset (Fin d))) : Set (Finset (Fin d))).Pairwise
            fun A₁ A₂ => ¬ (2 * ((A₁ \ A₂).card : ℝ) ≤ ε ^ 2 * (s : ℝ)) := by
          rw [Finset.coe_insert]
          refine hC_pair.insert fun A hAC _ => ⟨?_, ?_⟩
          · have hA_card : A.card = s := (Finset.mem_powersetCard.mp (hCS hAC)).2
            have hB_card : B.card = s := (Finset.mem_powersetCard.mp hB).2
            rw [sdiff_card_symm (hB_card.trans hA_card.symm)]
            intro hle
            exact hno A hAC (Finset.mem_filter.mpr ⟨hB, hle⟩)
          · intro hle
            exact hno A hAC (Finset.mem_filter.mpr ⟨hB, hle⟩)
        have hins_mem : insert B C ∈ Good := by
          simp only [Good, Finset.mem_filter, Finset.mem_powerset]
          exact ⟨Finset.insert_subset hB hCS, hpair'⟩
        have hle := hC_max (insert B C) hins_mem
        rw [Finset.card_insert_of_notMem hBC] at hle
        omega
    refine ⟨C.image (vec s), ?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨A, hAC, rfl⟩ := hx
      have hA_card : A.card = s := (Finset.mem_powersetCard.mp (hCS hAC)).2
      have hne : (1 : ℝ) / Real.sqrt (s : ℝ) ≠ 0 := by positivity
      constructor
      · have hfilt : Finset.univ.filter (fun i : Fin d => vec s A i ≠ 0) = A := by
          ext i
          simp [vec, hs]
        rw [hfilt, hA_card]
        exact hsk
      · have hsq : Real.sqrt (s : ℝ) ^ 2 = (s : ℝ) := Real.sq_sqrt (Nat.cast_nonneg s)
        have hterm : ∀ i : Fin d, vec s A i ^ 2 = if i ∈ A then 1 / (s : ℝ) else 0 := by
          intro i
          by_cases hi : i ∈ A <;> simp [vec, hi, hsq]
        simp_rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul,
          hA_card]
        have hs_ne : (s : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
        rw [mul_one_div_cancel hs_ne]
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_image] at hx hy
      obtain ⟨A, hAC, rfl⟩ := hx
      obtain ⟨B, hBC, rfl⟩ := hy
      have hAB : A ≠ B := fun h => hxy (congrArg (vec s) h)
      have hA_card : A.card = s := (Finset.mem_powersetCard.mp (hCS hAC)).2
      have hB_card : B.card = s := (Finset.mem_powersetCard.mp (hCS hBC)).2
      rw [dist_sq_vec hs_pos hA_card hB_card, lt_div_iff₀ (Nat.cast_pos.mpr hs_pos)]
      exact lt_of_not_ge (hC_pair hAC hBC hAB)
    · rw [Finset.card_image_of_injective C (vec_injective hs_pos)]
      have hScard : S.card = d.choose s := by
        simp [S]
      rw [← hScard]
      calc S.card
          ≤ (C.biUnion fun A => S.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ))).card :=
            Finset.card_le_card hcover
        _ ≤ ∑ A ∈ C, (S.filter (fun B => 2 * ((A \ B).card : ℝ) ≤ ε ^ 2 * (s : ℝ))).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _A ∈ C, volume d s ε :=
            Finset.sum_le_sum fun A hAC => ball_card_le hsd ε (Finset.mem_powersetCard.mp (hCS hAC)).2
        _ = C.card * volume d s ε := by simp
