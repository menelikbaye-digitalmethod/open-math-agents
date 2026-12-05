import OMAStatements.S_oeis_a160469
import Mathlib

namespace OMA.A160469Proof

open OMA.S_oeis_a160469
open scoped BigOperators

/-! ## Part 1: André's recurrence for Euler zigzag numbers -/

/-- Down-up permutations of `Fin n`: positions fall, then rise, then fall, and so on. -/
private def IsDownUp {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, j.val = i.val + 1 →
    if i.val % 2 = 0 then (σ j).val < (σ i).val else (σ i).val < (σ j).val

/-- Alternating permutations of `Fin n`: either up-down or down-up. -/
private def IsAlt {n : ℕ} (σ : Equiv.Perm (Fin n)) : Prop :=
  IsUpDown σ ∨ IsDownUp σ

private lemma eulerZigzag_zero : eulerZigzag 0 = 1 := by
  classical
  unfold eulerZigzag
  have h : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 0) => IsUpDown σ)) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i
    exact Fin.elim0 i
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma eulerZigzag_one : eulerZigzag 1 = 1 := by
  classical
  unfold eulerZigzag
  have h : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 1) => IsUpDown σ)) = Finset.univ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    intro i j hij
    omega
  rw [h, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rfl

private lemma isUpDown_iff_isDownUp_revPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsUpDown σ ↔ IsDownUp (σ.trans Fin.revPerm) := by
  constructor
  · intro h i j hij
    have hi := h i j hij
    simp only [Equiv.trans_apply, Fin.revPerm_apply]
    split_ifs with hpar
    · rw [if_pos hpar] at hi
      exact Fin.rev_lt_rev.mpr hi
    · rw [if_neg hpar] at hi
      exact Fin.rev_lt_rev.mpr hi
  · intro h i j hij
    have hi := h i j hij
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hi
    split_ifs with hpar
    · rw [if_pos hpar] at hi
      exact Fin.rev_lt_rev.mp hi
    · rw [if_neg hpar] at hi
      exact Fin.rev_lt_rev.mp hi

private lemma card_isDownUp (n : ℕ) :
    letI := Classical.decPred (IsDownUp (n := n))
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => IsDownUp σ)).card = eulerZigzag n := by
  classical
  unfold eulerZigzag
  refine Finset.card_bij (fun σ _ => σ.trans Fin.revPerm) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    rw [isUpDown_iff_isDownUp_revPerm]
    convert hσ using 1
    ext x
    simp [Fin.revPerm]
  · intro σ₁ _ σ₂ _ h
    refine Equiv.ext (fun x => ?_)
    have hx := Equiv.congr_fun h x
    simp only [Equiv.trans_apply, Fin.revPerm_apply] at hx
    exact Fin.rev_injective hx
  · intro τ hτ
    refine ⟨τ.trans Fin.revPerm, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
      exact (isUpDown_iff_isDownUp_revPerm τ).mp hτ
    · ext x
      simp [Fin.revPerm]

private lemma card_isAlt {k : ℕ} (hk : 1 ≤ k) :
    letI := Classical.decPred (IsAlt (n := k + 1))
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsAlt σ)).card =
      2 * eulerZigzag (k + 1) := by
  classical
  have hdisj : Disjoint
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsUpDown σ))
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsDownUp σ)) := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    have hlt1 := h1 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    have hlt2 := h2 ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
    simp only [Nat.zero_mod, ↓reduceIte] at hlt1 hlt2
    omega
  have hunion :
      Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsAlt σ) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsUpDown σ) ∪
        Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsDownUp σ) := by
    ext σ
    unfold IsAlt
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hdu := card_isDownUp (k + 1)
  have hud : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsUpDown σ)).card =
      eulerZigzag (k + 1) := by
    unfold eulerZigzag
    congr 1
  rw [hud]
  convert congrArg (eulerZigzag (k + 1) + ·) hdu using 1
  ring

/-- Given a subset `S ⊆ Fin k` of cardinality `j`, a permutation `α` of `Fin j`, and a
permutation `β` of `Fin (k - j)`, assemble the permutation of `Fin (k + 1)` that maps
`0..j-1` into `S` via `α`, maps `j` to `Fin.last k`, and maps `j+1..k` into `Sᶜ` via `β`. -/
private noncomputable def combinePerm {k j : ℕ} (hj : j ≤ k)
    (S : Finset (Fin k)) (hS : S.card = j)
    (α : Equiv.Perm (Fin j)) (β : Equiv.Perm (Fin (k - j))) :
    Equiv.Perm (Fin (k + 1)) := by
  have hSc : Sᶜ.card = k - j := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  let eL : Fin j ↪o Fin k := S.orderEmbOfFin hS
  let eR : Fin (k - j) ↪o Fin k := Sᶜ.orderEmbOfFin hSc
  let f : Fin (k + 1) → Fin (k + 1) := fun i =>
    if h1 : i.val < j then
      (eL (α ⟨i.val, h1⟩)).castSucc
    else if h2 : i.val = j then
      Fin.last k
    else
      (eR (β ⟨i.val - j - 1, by omega⟩)).castSucc
  have hf_inj : Function.Injective f := by
    intro a b hab
    dsimp only [f] at hab
    by_cases ha1 : a.val < j
    · rw [dif_pos ha1] at hab
      by_cases hb1 : b.val < j
      · rw [dif_pos hb1] at hab
        have h1 := eL.injective (Fin.castSucc_injective k hab)
        have h2 : (⟨a.val, ha1⟩ : Fin j) = ⟨b.val, hb1⟩ := α.injective h1
        exact Fin.ext (Fin.mk.inj h2)
      · rw [dif_neg hb1] at hab
        by_cases hb2 : b.val = j
        · rw [dif_pos hb2] at hab
          exact absurd hab (Fin.castSucc_ne_last _)
        · rw [dif_neg hb2] at hab
          have hmemL : eL (α ⟨a.val, ha1⟩) ∈ S := Finset.orderEmbOfFin_mem S hS _
          have hmemR : eR (β ⟨b.val - j - 1, by omega⟩) ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc _
          rw [Fin.castSucc_injective k hab] at hmemL
          exact absurd hmemL (Finset.mem_compl.mp hmemR)
    · rw [dif_neg ha1] at hab
      by_cases ha2 : a.val = j
      · rw [dif_pos ha2] at hab
        by_cases hb1 : b.val < j
        · rw [dif_pos hb1] at hab
          exact absurd hab.symm (Fin.castSucc_ne_last _)
        · rw [dif_neg hb1] at hab
          by_cases hb2 : b.val = j
          · exact Fin.ext (by omega)
          · rw [dif_neg hb2] at hab
            exact absurd hab.symm (Fin.castSucc_ne_last _)
      · rw [dif_neg ha2] at hab
        by_cases hb1 : b.val < j
        · rw [dif_pos hb1] at hab
          have hmemL : eL (α ⟨b.val, hb1⟩) ∈ S := Finset.orderEmbOfFin_mem S hS _
          have hmemR : eR (β ⟨a.val - j - 1, by omega⟩) ∈ Sᶜ := Finset.orderEmbOfFin_mem Sᶜ hSc _
          rw [Fin.castSucc_injective k hab] at hmemR
          exact absurd hmemL (Finset.mem_compl.mp hmemR)
        · rw [dif_neg hb1] at hab
          by_cases hb2 : b.val = j
          · rw [dif_pos hb2] at hab
            exact absurd hab (Fin.castSucc_ne_last _)
          · rw [dif_neg hb2] at hab
            have h1 := eR.injective (Fin.castSucc_injective k hab)
            have h2 : (⟨a.val - j - 1, by omega⟩ : Fin (k - j)) = ⟨b.val - j - 1, by omega⟩ :=
              β.injective h1
            have hval : a.val - j - 1 = b.val - j - 1 := congrArg Fin.val h2
            exact Fin.ext (by omega)
  exact Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)

private lemma combinePerm_apply_lt {k j : ℕ} (hj : j ≤ k)
    (S : Finset (Fin k)) (hS : S.card = j)
    (α : Equiv.Perm (Fin j)) (β : Equiv.Perm (Fin (k - j)))
    (i : Fin (k + 1)) (hi : i.val < j) :
    combinePerm hj S hS α β i = (S.orderEmbOfFin hS (α ⟨i.val, hi⟩)).castSucc := by
  simp [combinePerm, hi]

private lemma combinePerm_apply_eq {k j : ℕ} (hj : j ≤ k)
    (S : Finset (Fin k)) (hS : S.card = j)
    (α : Equiv.Perm (Fin j)) (β : Equiv.Perm (Fin (k - j)))
    (i : Fin (k + 1)) (hi : i.val = j) :
    combinePerm hj S hS α β i = Fin.last k := by
  simp [combinePerm, hi]

private lemma combinePerm_apply_gt {k j : ℕ} (hj : j ≤ k)
    (S : Finset (Fin k)) (hS : S.card = j)
    (α : Equiv.Perm (Fin j)) (β : Equiv.Perm (Fin (k - j)))
    (i : Fin (k + 1)) (hi : j < i.val) :
    combinePerm hj S hS α β i =
      (Sᶜ.orderEmbOfFin (by rw [Finset.card_compl, Fintype.card_fin, hS])
        (β ⟨i.val - j - 1, by omega⟩)).castSucc := by
  have h1 : ¬ i.val < j := by omega
  have h2 : i.val ≠ j := by omega
  simp [combinePerm, h1, h2]

private lemma combinePerm_isAlt_iff {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k)
    (S : Finset (Fin k)) (hS : S.card = j)
    (α : Equiv.Perm (Fin j)) (β : Equiv.Perm (Fin (k - j))) :
    IsAlt (combinePerm hj S hS α β) ↔
      (if j % 2 = 1 then IsUpDown α else IsDownUp α) ∧ IsUpDown β := by
  set σ := combinePerm hj S hS α β
  have hSc : Sᶜ.card = k - j := by rw [Finset.card_compl, Fintype.card_fin, hS]
  have hσ_j : σ ⟨j, by omega⟩ = Fin.last k := combinePerm_apply_eq hj S hS α β ⟨j, by omega⟩ rfl
  have hlt_last : ∀ i : Fin (k + 1), i.val ≠ j → (σ i).val < k := by
    intro i hi
    have hne : σ i ≠ Fin.last k := by
      intro heq
      have := σ.injective (heq.trans hσ_j.symm)
      exact hi (congrArg Fin.val this)
    exact Fin.val_lt_last hne
  constructor
  · intro halt
    have hpar_forced : if j % 2 = 1 then IsUpDown σ else IsDownUp σ := by
      rcases halt with hud | hdu
      · split_ifs with hodd
        · exact hud
        · exfalso
          by_cases hj0 : j = 0
          · have h01 := hud ⟨0, by omega⟩ ⟨1, by omega⟩ rfl
            simp only [Nat.zero_mod, ↓reduceIte] at h01
            have hv0 : (σ ⟨0, by omega⟩).val = k := by
              rw [combinePerm_apply_eq hj S hS α β ⟨0, by omega⟩ hj0.symm]; rfl
            have hv1 : (σ ⟨1, by omega⟩).val < k := hlt_last ⟨1, by omega⟩ (by dsimp only; omega)
            omega
          · have hjm := hud ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp only; omega)
            have hodd1 : ¬ (j - 1) % 2 = 0 := by omega
            dsimp only at hjm
            rw [if_neg hodd1] at hjm
            have hvj : (σ ⟨j, by omega⟩).val = k := by rw [hσ_j]; rfl
            have hvm : (σ ⟨j - 1, by omega⟩).val < k := hlt_last ⟨j - 1, by omega⟩ (by dsimp only; omega)
            omega
      · split_ifs with hodd
        · exfalso
          have hjm := hdu ⟨j - 1, by omega⟩ ⟨j, by omega⟩ (by dsimp only; omega)
          have hev1 : (j - 1) % 2 = 0 := by omega
          dsimp only at hjm
          rw [if_pos hev1] at hjm
          have hvj : (σ ⟨j, by omega⟩).val = k := by rw [hσ_j]; rfl
          have hvm : (σ ⟨j - 1, by omega⟩).val < k := hlt_last ⟨j - 1, by omega⟩ (by dsimp only; omega)
          omega
        · exact hdu
    constructor
    · split_ifs with hodd
      · rw [if_pos hodd] at hpar_forced
        intro a b hab
        have h := hpar_forced ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
        rw [combinePerm_apply_lt hj S hS α β ⟨a.val, by omega⟩ a.isLt,
            combinePerm_apply_lt hj S hS α β ⟨b.val, by omega⟩ b.isLt] at h
        split_ifs at h ⊢
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mp h
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mp h
      · rw [if_neg hodd] at hpar_forced
        intro a b hab
        have h := hpar_forced ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ hab
        rw [combinePerm_apply_lt hj S hS α β ⟨a.val, by omega⟩ a.isLt,
            combinePerm_apply_lt hj S hS α β ⟨b.val, by omega⟩ b.isLt] at h
        split_ifs at h ⊢
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mp h
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mp h
    · intro a b hab
      have ha_gt : j < j + 1 + a.val := by omega
      have hb_gt : j < j + 1 + b.val := by omega
      have ha_sub : j + 1 + a.val - j - 1 = a.val := by omega
      have hb_sub : j + 1 + b.val - j - 1 = b.val := by omega
      by_cases hodd : j % 2 = 1
      · rw [if_pos hodd] at hpar_forced
        have h := hpar_forced ⟨j + 1 + a.val, by omega⟩ ⟨j + 1 + b.val, by omega⟩ (by dsimp only; omega)
        rw [combinePerm_apply_gt hj S hS α β ⟨j + 1 + a.val, by omega⟩ ha_gt,
            combinePerm_apply_gt hj S hS α β ⟨j + 1 + b.val, by omega⟩ hb_gt] at h
        dsimp only at h
        have hpar : (j + 1 + a.val) % 2 = a.val % 2 := by omega
        simp only [hpar] at h
        split_ifs at h ⊢
        · have h' := (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mp h
          simpa [Fin.ext_iff, ha_sub, hb_sub] using h'
        · have h' := (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mp h
          simpa [Fin.ext_iff, ha_sub, hb_sub] using h'
      · rw [if_neg hodd] at hpar_forced
        have h := hpar_forced ⟨j + 1 + a.val, by omega⟩ ⟨j + 1 + b.val, by omega⟩ (by dsimp only; omega)
        rw [combinePerm_apply_gt hj S hS α β ⟨j + 1 + a.val, by omega⟩ ha_gt,
            combinePerm_apply_gt hj S hS α β ⟨j + 1 + b.val, by omega⟩ hb_gt] at h
        dsimp only at h
        split_ifs with ha0
        · have hne : ¬ (j + 1 + a.val) % 2 = 0 := by omega
          rw [if_neg hne] at h
          have h' := (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mp h
          simpa [Fin.ext_iff, ha_sub, hb_sub] using h'
        · have heq : (j + 1 + a.val) % 2 = 0 := by omega
          rw [if_pos heq] at h
          have h' := (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mp h
          simpa [Fin.ext_iff, ha_sub, hb_sub] using h'
  · rintro ⟨hα, hβ⟩
    by_cases hodd : j % 2 = 1
    · rw [if_pos hodd] at hα
      left
      intro a b hab
      by_cases hb : b.val < j
      · have ha : a.val < j := by omega
        rw [combinePerm_apply_lt hj S hS α β a ha, combinePerm_apply_lt hj S hS α β b hb]
        have h := hα ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        split_ifs at h ⊢
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h
      · by_cases hbj : b.val = j
        · have ha0 : a.val % 2 = 0 := by omega
          rw [if_pos ha0, combinePerm_apply_eq hj S hS α β b hbj]
          exact hlt_last a (by omega)
        · by_cases haj : a.val = j
          · have ha1 : ¬ a.val % 2 = 0 := by omega
            rw [if_neg ha1, combinePerm_apply_eq hj S hS α β a haj]
            exact hlt_last b (by omega)
          · have ha_gt : j < a.val := by omega
            have hb_gt : j < b.val := by omega
            rw [combinePerm_apply_gt hj S hS α β a ha_gt, combinePerm_apply_gt hj S hS α β b hb_gt]
            have h := hβ ⟨a.val - j - 1, by omega⟩ ⟨b.val - j - 1, by omega⟩ (by dsimp only; omega)
            dsimp only at h
            have hpar : (a.val - j - 1) % 2 = a.val % 2 := by omega
            simp only [hpar] at h
            split_ifs at h ⊢
            · exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr h
            · exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr h
    · rw [if_neg hodd] at hα
      right
      intro a b hab
      by_cases hb : b.val < j
      · have ha : a.val < j := by omega
        rw [combinePerm_apply_lt hj S hS α β a ha, combinePerm_apply_lt hj S hS α β b hb]
        have h := hα ⟨a.val, ha⟩ ⟨b.val, hb⟩ hab
        split_ifs at h ⊢
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h
        · exact (S.orderEmbOfFin hS).lt_iff_lt.mpr h
      · by_cases hbj : b.val = j
        · have ha1 : ¬ a.val % 2 = 0 := by omega
          rw [if_neg ha1, combinePerm_apply_eq hj S hS α β b hbj]
          exact hlt_last a (by omega)
        · by_cases haj : a.val = j
          · have ha0 : a.val % 2 = 0 := by omega
            rw [if_pos ha0, combinePerm_apply_eq hj S hS α β a haj]
            exact hlt_last b (by omega)
          · have ha_gt : j < a.val := by omega
            have hb_gt : j < b.val := by omega
            rw [combinePerm_apply_gt hj S hS α β a ha_gt, combinePerm_apply_gt hj S hS α β b hb_gt]
            have h := hβ ⟨a.val - j - 1, by omega⟩ ⟨b.val - j - 1, by omega⟩ (by dsimp only; omega)
            dsimp only at h
            split_ifs with ha0
            · have hne : ¬ (a.val - j - 1) % 2 = 0 := by omega
              rw [if_neg hne] at h
              exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr h
            · have heq : (a.val - j - 1) % 2 = 0 := by omega
              rw [if_pos heq] at h
              exact (Sᶜ.orderEmbOfFin hSc).lt_iff_lt.mpr h

private lemma card_isAlt_pos_eq {k j : ℕ} (hk : 1 ≤ k) (hj : j ≤ k) :
    letI := Classical.decPred (IsAlt (n := k + 1))
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) =>
      IsAlt σ ∧ (σ.symm (Fin.last k)).val = j)).card =
      k.choose j * eulerZigzag j * eulerZigzag (k - j) := by
  classical
  let Lset : Finset (Equiv.Perm (Fin j)) :=
    Finset.univ.filter (fun α => if j % 2 = 1 then IsUpDown α else IsDownUp α)
  let Rset : Finset (Equiv.Perm (Fin (k - j))) :=
    Finset.univ.filter (fun β => IsUpDown β)
  let Sset : Finset (Finset (Fin k)) := Finset.powersetCard j Finset.univ
  have hcardS : Sset.card = k.choose j := by
    simp [Sset, Finset.card_powersetCard]
  have hcardL : Lset.card = eulerZigzag j := by
    dsimp only [Lset]
    split_ifs with hodd
    · unfold eulerZigzag; congr 1
    · convert card_isDownUp j
  have hcardR : Rset.card = eulerZigzag (k - j) := by
    dsimp only [Rset]; unfold eulerZigzag; congr 1
  rw [← hcardS, ← hcardL, ← hcardR, ← Finset.card_product, ← Finset.card_product]
  symm
  refine Finset.card_bij
    (fun x hx =>
      have hS : x.1.1.card = j :=
        (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
      combinePerm hj x.1.1 hS x.1.2 x.2)
    ?_ ?_ ?_
  · intro x hx
    have hx1 := (Finset.mem_product.mp hx).1
    have hS : x.1.1.card = j := (Finset.mem_powersetCard.mp (Finset.mem_product.mp hx1).1).2
    have hα := (Finset.mem_filter.mp (Finset.mem_product.mp hx1).2).2
    have hβ := (Finset.mem_filter.mp (Finset.mem_product.mp hx).2).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨(combinePerm_isAlt_iff hk hj x.1.1 hS x.1.2 x.2).mpr ⟨hα, hβ⟩, ?_⟩
    have hlast : combinePerm hj x.1.1 hS x.1.2 x.2 ⟨j, by omega⟩ = Fin.last k :=
      combinePerm_apply_eq hj x.1.1 hS x.1.2 x.2 ⟨j, by omega⟩ rfl
    have hsymm := (combinePerm hj x.1.1 hS x.1.2 x.2).symm_apply_eq.mpr hlast.symm
    exact congrArg Fin.val hsymm
  · intro x hx y hy hxy
    have hSx : x.1.1.card = j :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hx).1).1).2
    have hSy : y.1.1.card = j :=
      (Finset.mem_powersetCard.mp (Finset.mem_product.mp (Finset.mem_product.mp hy).1).1).2
    have hS_eq : x.1.1 = y.1.1 := by
      ext z
      constructor
      · intro hz
        let eLx := x.1.1.orderIsoOfFin hSx
        let idx := eLx.symm ⟨z, hz⟩
        let i : Fin j := x.1.2.symm idx
        have hi := Equiv.congr_fun hxy ⟨i.val, by omega⟩
        rw [combinePerm_apply_lt hj x.1.1 hSx x.1.2 x.2 ⟨i.val, by omega⟩ i.isLt,
            combinePerm_apply_lt hj y.1.1 hSy y.1.2 y.2 ⟨i.val, by omega⟩ i.isLt] at hi
        have hcast := Fin.castSucc_injective k hi
        have hval : x.1.1.orderEmbOfFin hSx (x.1.2 i) = z := by
          change (eLx (x.1.2 (x.1.2.symm idx))).1 = z
          simp [idx]
        rw [hval] at hcast
        rw [hcast]
        exact Finset.orderEmbOfFin_mem y.1.1 hSy _
      · intro hz
        let eLy := y.1.1.orderIsoOfFin hSy
        let idx := eLy.symm ⟨z, hz⟩
        let i : Fin j := y.1.2.symm idx
        have hi := Equiv.congr_fun hxy ⟨i.val, by omega⟩
        rw [combinePerm_apply_lt hj x.1.1 hSx x.1.2 x.2 ⟨i.val, by omega⟩ i.isLt,
            combinePerm_apply_lt hj y.1.1 hSy y.1.2 y.2 ⟨i.val, by omega⟩ i.isLt] at hi
        have hcast := Fin.castSucc_injective k hi
        have hval : y.1.1.orderEmbOfFin hSy (y.1.2 i) = z := by
          change (eLy (y.1.2 (y.1.2.symm idx))).1 = z
          simp [idx]
        rw [hval] at hcast
        rw [← hcast]
        exact Finset.orderEmbOfFin_mem x.1.1 hSx _
    rcases x with ⟨⟨Sx, αx⟩, βx⟩
    rcases y with ⟨⟨Sy, αy⟩, βy⟩
    dsimp only at hS_eq hSx hSy hxy
    subst hS_eq
    have hα_eq : αx = αy := by
      ext i
      have hi := Equiv.congr_fun hxy ⟨i.val, by omega⟩
      rw [combinePerm_apply_lt hj Sx hSx αx βx ⟨i.val, by omega⟩ i.isLt,
          combinePerm_apply_lt hj Sx hSx αy βy ⟨i.val, by omega⟩ i.isLt] at hi
      exact congrArg Fin.val ((Sx.orderEmbOfFin hSx).injective (Fin.castSucc_injective k hi))
    have hβ_eq : βx = βy := by
      ext i
      have hi := Equiv.congr_fun hxy ⟨j + 1 + i.val, by omega⟩
      rw [combinePerm_apply_gt hj Sx hSx αx βx ⟨j + 1 + i.val, by omega⟩ (by dsimp only; omega),
          combinePerm_apply_gt hj Sx hSx αy βy ⟨j + 1 + i.val, by omega⟩ (by dsimp only; omega)] at hi
      have hSc : Sxᶜ.card = k - j := by rw [Finset.card_compl, Fintype.card_fin, hSx]
      have hsub : (⟨j + 1 + i.val - j - 1, by omega⟩ : Fin (k - j)) = i := by
        ext; dsimp only; omega
      have h1 := (Sxᶜ.orderEmbOfFin hSc).injective (Fin.castSucc_injective k hi)
      rw [hsub] at h1
      exact congrArg Fin.val h1
    rw [hα_eq, hβ_eq]
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    rcases hσ with ⟨halt, hpos⟩
    have hσj : σ ⟨j, by omega⟩ = Fin.last k := by
      have h1 : σ.symm (Fin.last k) = ⟨j, by omega⟩ := Fin.ext hpos
      rw [← h1, Equiv.apply_symm_apply]
    have hne_last : ∀ i : Fin (k + 1), i.val ≠ j → σ i ≠ Fin.last k := by
      intro i hi heq
      exact hi (congrArg Fin.val (σ.injective (heq.trans hσj.symm)))
    let gL : Fin j → Fin k := fun i =>
      (σ ⟨i.val, by omega⟩).castPred (hne_last ⟨i.val, by omega⟩ (by dsimp only; omega))
    have hgL_inj : Function.Injective gL := by
      intro a b hab
      have h1 : σ ⟨a.val, by omega⟩ = σ ⟨b.val, by omega⟩ := by
        have := congrArg Fin.castSucc hab
        simpa [gL] using this
      have h2 : (⟨a.val, by omega⟩ : Fin (k + 1)) = ⟨b.val, by omega⟩ := σ.injective h1
      exact Fin.ext (Fin.mk.inj h2)
    let S : Finset (Fin k) := Finset.univ.image gL
    have hS : S.card = j := by
      rw [Finset.card_image_of_injective _ hgL_inj, Finset.card_univ, Fintype.card_fin]
    have hSc : Sᶜ.card = k - j := by rw [Finset.card_compl, Fintype.card_fin, hS]
    let gR : Fin (k - j) → Fin k := fun i =>
      (σ ⟨j + 1 + i.val, by omega⟩).castPred
        (hne_last ⟨j + 1 + i.val, by omega⟩ (by dsimp only; omega))
    have hgR_mem : ∀ i : Fin (k - j), gR i ∈ Sᶜ := by
      intro i
      rw [Finset.mem_compl]
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
      have h1 : σ ⟨a.val, by omega⟩ = σ ⟨j + 1 + i.val, by omega⟩ := by
        have := congrArg Fin.castSucc ha
        simpa [gL, gR] using this
      have h2 : (⟨a.val, by omega⟩ : Fin (k + 1)) = ⟨j + 1 + i.val, by omega⟩ := σ.injective h1
      have h3 : a.val = j + 1 + i.val := congrArg Fin.val h2
      omega
    have hgR_inj : Function.Injective gR := by
      intro a b hab
      have h1 : σ ⟨j + 1 + a.val, by omega⟩ = σ ⟨j + 1 + b.val, by omega⟩ := by
        have := congrArg Fin.castSucc hab
        simpa [gR] using this
      have h2 : (⟨j + 1 + a.val, by omega⟩ : Fin (k + 1)) = ⟨j + 1 + b.val, by omega⟩ :=
        σ.injective h1
      have h3 : j + 1 + a.val = j + 1 + b.val := congrArg Fin.val h2
      exact Fin.ext (by omega)
    let eL := S.orderIsoOfFin hS
    let eR := Sᶜ.orderIsoOfFin hSc
    let α_fun : Fin j → Fin j := fun i =>
      eL.symm ⟨gL i, Finset.mem_image_of_mem gL (Finset.mem_univ i)⟩
    have hα_inj : Function.Injective α_fun := by
      intro a b hab
      have h1 := eL.symm.injective hab
      exact hgL_inj (congrArg Subtype.val h1)
    let α : Equiv.Perm (Fin j) := Equiv.ofBijective α_fun (Finite.injective_iff_bijective.mp hα_inj)
    let β_fun : Fin (k - j) → Fin (k - j) := fun i => eR.symm ⟨gR i, hgR_mem i⟩
    have hβ_inj : Function.Injective β_fun := by
      intro a b hab
      have h1 := eR.symm.injective hab
      exact hgR_inj (congrArg Subtype.val h1)
    let β : Equiv.Perm (Fin (k - j)) :=
      Equiv.ofBijective β_fun (Finite.injective_iff_bijective.mp hβ_inj)
    have hcomb : combinePerm hj S hS α β = σ := by
      ext i
      by_cases h1 : i.val < j
      · rw [combinePerm_apply_lt hj S hS α β i h1]
        have hαv : α ⟨i.val, h1⟩ =
            eL.symm ⟨gL ⟨i.val, h1⟩, Finset.mem_image_of_mem gL (Finset.mem_univ _)⟩ := rfl
        rw [hαv]
        change (Fin.castSucc (eL (eL.symm ⟨gL ⟨i.val, h1⟩, _⟩)).1).val = (σ i).val
        rw [eL.apply_symm_apply]
        simp [gL]
      · by_cases h2 : i.val = j
        · rw [combinePerm_apply_eq hj S hS α β i h2]
          have hi : i = ⟨j, by omega⟩ := Fin.ext h2
          rw [hi, hσj]
        · have h3 : j < i.val := by omega
          rw [combinePerm_apply_gt hj S hS α β i h3]
          have hβv : β ⟨i.val - j - 1, by omega⟩ =
              eR.symm ⟨gR ⟨i.val - j - 1, by omega⟩, hgR_mem _⟩ := rfl
          rw [hβv]
          change (Fin.castSucc (eR (eR.symm ⟨gR ⟨i.val - j - 1, by omega⟩, _⟩)).1).val = (σ i).val
          rw [eR.apply_symm_apply]
          have hidx : (⟨j + 1 + (i.val - j - 1), by omega⟩ : Fin (k + 1)) = i := by
            ext; dsimp only; omega
          simp [gR, hidx]
    have hαβ := (combinePerm_isAlt_iff hk hj S hS α β).mp (hcomb.symm ▸ halt)
    refine ⟨((S, α), β), ?_, ?_⟩
    · simp only [Finset.mem_product, Sset, Lset, Rset, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_filter, Finset.mem_univ]
      exact ⟨⟨hS, hαβ.1⟩, hαβ.2⟩
    · exact hcomb

private lemma andre_recurrence {k : ℕ} (hk : 1 ≤ k) :
    2 * eulerZigzag (k + 1) =
      ∑ j ∈ Finset.range (k + 1), k.choose j * eulerZigzag j * eulerZigzag (k - j) := by
  classical
  rw [← card_isAlt hk]
  have hpart :
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) => IsAlt σ)).card =
        ∑ j ∈ Finset.range (k + 1),
          (Finset.univ.filter (fun σ : Equiv.Perm (Fin (k + 1)) =>
            IsAlt σ ∧ (σ.symm (Fin.last k)).val = j)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_range]
      constructor
      · intro h
        exact ⟨(σ.symm (Fin.last k)).val, (σ.symm (Fin.last k)).isLt, h, rfl⟩
      · rintro ⟨_, _, h, _⟩
        exact h
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro σ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hab (h1.2.symm.trans h2.2)
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro j hj
  exact card_isAlt_pos_eq hk (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

/-! ## Part 2: Formal power series proof of the tangent-Bernoulli formula -/

private noncomputable def E_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => (eulerZigzag k : ℚ) / (k.factorial : ℚ))

private noncomputable def S_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if k % 2 = 0 then PowerSeries.coeff k E_ps else 0)

private noncomputable def T_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if k % 2 = 1 then PowerSeries.coeff k E_ps else 0)

private noncomputable def expPS (c : ℚ) : PowerSeries ℚ :=
  PowerSeries.mk (fun k => c ^ k / (k.factorial : ℚ))

private noncomputable def B_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => bernoulli k / (k.factorial : ℚ))

private lemma coeff_two_mul_ps (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (2 * f) = 2 * PowerSeries.coeff k f := by
  have hC2 : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) :=
    map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2
  rw [← hC2]
  exact PowerSeries.coeff_C_mul k f 2

private lemma coeff_X_mul_ps (f : PowerSeries ℚ) (k : ℕ) :
    PowerSeries.coeff k (PowerSeries.X * f) = if k = 0 then 0 else PowerSeries.coeff (k - 1) f := by
  rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i PowerSeries.X * PowerSeries.coeff j f)]
  cases k with
  | zero =>
    simp [PowerSeries.coeff_X]
  | succ m =>
    rw [Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro b _ hb
      simp [PowerSeries.coeff_X, hb]
    · intro h
      exact absurd (Finset.mem_range.mpr (by omega)) h

private lemma inv_factorial_mul_inv_factorial {k j : ℕ} (hj : j ≤ k) :
    (1 : ℚ) / (j.factorial : ℚ) * (1 / ((k - j).factorial : ℚ)) =
      (k.choose j : ℚ) / (k.factorial : ℚ) := by
  have h1 : (k.choose j * j.factorial * (k - j).factorial : ℚ) = (k.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hf1 : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf2 : ((k - j).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hf3 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hf1, hf2, hf3]
  linarith

private lemma E_ps_ode : 2 * PowerSeries.derivative ℚ E_ps = E_ps ^ 2 + 1 := by
  ext k
  rw [coeff_two_mul_ps, PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one,
      sq, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i E_ps * PowerSeries.coeff j E_ps)]
  cases k with
  | zero =>
    simp [E_ps, eulerZigzag_zero, eulerZigzag_one]
    norm_num
  | succ m =>
    have hfac : ((m + 2).factorial : ℚ) = ((m + 1 : ℕ) + 1 : ℚ) * ((m + 1).factorial : ℚ) := by
      have : (m + 2).factorial = (m + 2) * (m + 1).factorial := Nat.factorial_succ (m + 1)
      push_cast [this]
      ring
    have hm2 : ((m + 1 : ℕ) + 1 : ℚ) ≠ 0 := by positivity
    have hfm1 : ((m + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hLHS : 2 * (PowerSeries.coeff (m + 1 + 1) E_ps * ((m + 1 : ℕ) + 1 : ℚ)) =
        (2 * (eulerZigzag (m + 2) : ℚ)) / ((m + 1).factorial : ℚ) := by
      simp only [E_ps, PowerSeries.coeff_mk]
      rw [hfac]
      field_simp [hm2, hfm1]
    rw [hLHS, if_neg (Nat.succ_ne_zero m), add_zero]
    have handre : (2 * (eulerZigzag (m + 2) : ℚ)) =
        ∑ j ∈ Finset.range (m + 2),
          ((m + 1).choose j : ℚ) * (eulerZigzag j : ℚ) * (eulerZigzag (m + 1 - j) : ℚ) := by
      exact_mod_cast andre_recurrence (k := m + 1) (by omega)
    rw [handre, Finset.sum_div]
    refine Finset.sum_congr rfl ?_
    intro j hj
    have hjle : j ≤ m + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [E_ps, PowerSeries.coeff_mk]
    have hinv := inv_factorial_mul_inv_factorial hjle
    calc
      (((m + 1).choose j : ℚ) * (eulerZigzag j : ℚ) * (eulerZigzag (m + 1 - j) : ℚ)) /
          ((m + 1).factorial : ℚ)
        = (eulerZigzag j : ℚ) * (eulerZigzag (m + 1 - j) : ℚ) *
            (((m + 1).choose j : ℚ) / ((m + 1).factorial : ℚ)) := by ring
      _ = (eulerZigzag j : ℚ) * (eulerZigzag (m + 1 - j) : ℚ) *
            (1 / (j.factorial : ℚ) * (1 / ((m + 1 - j).factorial : ℚ))) := by rw [← hinv]
      _ = (eulerZigzag j : ℚ) / (j.factorial : ℚ) *
            ((eulerZigzag (m + 1 - j) : ℚ) / ((m + 1 - j).factorial : ℚ)) := by ring

private def IsEvenPS (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, k % 2 = 1 → PowerSeries.coeff k f = 0

private def IsOddPS (f : PowerSeries ℚ) : Prop :=
  ∀ k : ℕ, k % 2 = 0 → PowerSeries.coeff k f = 0

private lemma isEvenPS_one : IsEvenPS 1 := by
  intro k hk
  rw [PowerSeries.coeff_one, if_neg (by omega)]

private lemma isEvenPS_add {f g : PowerSeries ℚ} (hf : IsEvenPS f) (hg : IsEvenPS g) :
    IsEvenPS (f + g) := by
  intro k hk
  rw [map_add, hf k hk, hg k hk, add_zero]

private lemma isEvenPS_mul_even {f g : PowerSeries ℚ} (hf : IsEvenPS f) (hg : IsEvenPS g) :
    IsEvenPS (f * g) := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % 2 = 1
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 % 2 = 1 := by omega
    rw [hg p.2 h2, mul_zero]

private lemma isEvenPS_mul_odd {f g : PowerSeries ℚ} (hf : IsOddPS f) (hg : IsOddPS g) :
    IsEvenPS (f * g) := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % 2 = 0
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 % 2 = 0 := by omega
    rw [hg p.2 h2, mul_zero]

private lemma isOddPS_mul_even_odd {f g : PowerSeries ℚ} (hf : IsEvenPS f) (hg : IsOddPS g) :
    IsOddPS (f * g) := by
  intro k hk
  rw [PowerSeries.coeff_mul]
  refine Finset.sum_eq_zero ?_
  intro p hp
  have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  by_cases h1 : p.1 % 2 = 1
  · rw [hf p.1 h1, zero_mul]
  · have h2 : p.2 % 2 = 0 := by omega
    rw [hg p.2 h2, mul_zero]

private lemma isOddPS_deriv_even {f : PowerSeries ℚ} (hf : IsEvenPS f) :
    IsOddPS (PowerSeries.derivative ℚ f) := by
  intro k hk
  rw [PowerSeries.coeff_derivative, hf (k + 1) (by omega), zero_mul]

private lemma isEvenPS_deriv_odd {f : PowerSeries ℚ} (hf : IsOddPS f) :
    IsEvenPS (PowerSeries.derivative ℚ f) := by
  intro k hk
  rw [PowerSeries.coeff_derivative, hf (k + 1) (by omega), zero_mul]

private lemma isEvenPS_two_mul {f : PowerSeries ℚ} (hf : IsEvenPS f) : IsEvenPS (2 * f) := by
  intro k hk
  rw [coeff_two_mul_ps, hf k hk, mul_zero]

private lemma isOddPS_two_mul {f : PowerSeries ℚ} (hf : IsOddPS f) : IsOddPS (2 * f) := by
  intro k hk
  rw [coeff_two_mul_ps, hf k hk, mul_zero]

private lemma even_odd_split_eq {f₁ f₂ g₁ g₂ : PowerSeries ℚ}
    (hf₁ : IsEvenPS f₁) (hf₂ : IsOddPS f₂) (hg₁ : IsEvenPS g₁) (hg₂ : IsOddPS g₂)
    (h : f₁ + f₂ = g₁ + g₂) : f₁ = g₁ ∧ f₂ = g₂ := by
  constructor
  · ext k
    by_cases hk : k % 2 = 0
    · have hc := congrArg (PowerSeries.coeff k) h
      simp only [map_add, hf₂ k hk, hg₂ k hk, add_zero] at hc
      exact hc
    · rw [hf₁ k (by omega), hg₁ k (by omega)]
  · ext k
    by_cases hk : k % 2 = 1
    · have hc := congrArg (PowerSeries.coeff k) h
      simp only [map_add, hf₁ k hk, hg₁ k hk, zero_add] at hc
      exact hc
    · rw [hf₂ k (by omega), hg₂ k (by omega)]

private lemma S_ps_isEven : IsEvenPS S_ps := by
  intro k hk
  simp [S_ps, show k % 2 ≠ 0 by omega]

private lemma T_ps_isOdd : IsOddPS T_ps := by
  intro k hk
  simp [T_ps, show k % 2 ≠ 1 by omega]

private lemma E_ps_eq_S_add_T : E_ps = S_ps + T_ps := by
  ext k
  rw [map_add]
  simp only [S_ps, T_ps, PowerSeries.coeff_mk]
  by_cases h : k % 2 = 0
  · simp [h]
  · have h1 : k % 2 = 1 := by omega
    simp [h1]

private lemma T_ps_ode : PowerSeries.derivative ℚ T_ps = 1 + T_ps ^ 2 := by
  have hE := E_ps_ode
  rw [E_ps_eq_S_add_T] at hE
  have hsplit : 2 * PowerSeries.derivative ℚ T_ps + 2 * PowerSeries.derivative ℚ S_ps =
      (S_ps ^ 2 + T_ps ^ 2 + 1) + 2 * (S_ps * T_ps) := by
    have hder : PowerSeries.derivative ℚ (S_ps + T_ps) =
        PowerSeries.derivative ℚ S_ps + PowerSeries.derivative ℚ T_ps := map_add _ _ _
    rw [hder] at hE
    linear_combination hE
  have hev_lhs : IsEvenPS (2 * PowerSeries.derivative ℚ T_ps) :=
    isEvenPS_two_mul (isEvenPS_deriv_odd T_ps_isOdd)
  have hodd_lhs : IsOddPS (2 * PowerSeries.derivative ℚ S_ps) :=
    isOddPS_two_mul (isOddPS_deriv_even S_ps_isEven)
  have hev_rhs : IsEvenPS (S_ps ^ 2 + T_ps ^ 2 + 1) := by
    rw [sq, sq]
    exact isEvenPS_add (isEvenPS_add (isEvenPS_mul_even S_ps_isEven S_ps_isEven)
      (isEvenPS_mul_odd T_ps_isOdd T_ps_isOdd)) isEvenPS_one
  have hodd_rhs : IsOddPS (2 * (S_ps * T_ps)) :=
    isOddPS_two_mul (isOddPS_mul_even_odd S_ps_isEven T_ps_isOdd)
  obtain ⟨hT2, hS2⟩ := even_odd_split_eq hev_lhs hodd_lhs hev_rhs hodd_rhs hsplit
  have hS_der : PowerSeries.derivative ℚ S_ps = S_ps * T_ps := by
    ext k
    have hc := congrArg (PowerSeries.coeff k) hS2
    rw [coeff_two_mul_ps, coeff_two_mul_ps] at hc
    linarith
  let D : PowerSeries ℚ := S_ps ^ 2 - T_ps ^ 2 - 1
  have hD0 : PowerSeries.coeff 0 D = 0 := by
    dsimp only [D]
    simp only [map_sub, PowerSeries.coeff_one, ↓reduceIte, sq, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    simp [S_ps, T_ps, E_ps, eulerZigzag_zero]
  have hD_der : PowerSeries.derivative ℚ D = T_ps * D := by
    dsimp only [D]
    have h1 : PowerSeries.derivative ℚ (S_ps ^ 2) = 2 * S_ps * PowerSeries.derivative ℚ S_ps := by
      rw [sq, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    have h2 : PowerSeries.derivative ℚ (T_ps ^ 2) = 2 * T_ps * PowerSeries.derivative ℚ T_ps := by
      rw [sq, Derivation.leibniz]
      simp only [smul_eq_mul]
      ring
    have h3 : PowerSeries.derivative ℚ (1 : PowerSeries ℚ) = 0 := Derivation.map_one_eq_zero _
    rw [map_sub, map_sub, h1, h2, h3, hS_der]
    linear_combination -T_ps * hT2
  have hD_zero : ∀ k : ℕ, PowerSeries.coeff k D = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      cases k with
      | zero => exact hD0
      | succ m =>
        have hc := congrArg (PowerSeries.coeff m) hD_der
        rw [PowerSeries.coeff_derivative, PowerSeries.coeff_mul] at hc
        have hsum0 : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
            PowerSeries.coeff p.1 T_ps * PowerSeries.coeff p.2 D = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hp
          have hp2 : p.2 < m + 1 := by
            have := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
            omega
          rw [ih p.2 hp2, mul_zero]
        rw [hsum0] at hc
        have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
        exact (mul_eq_zero.mp hc).resolve_right hm1
  have hD_eq : D = 0 := PowerSeries.ext hD_zero
  have hS_sq : S_ps ^ 2 = T_ps ^ 2 + 1 := by
    dsimp only [D] at hD_eq
    linear_combination hD_eq
  rw [hS_sq] at hT2
  ext k
  have hc := congrArg (PowerSeries.coeff k) hT2
  rw [coeff_two_mul_ps] at hc
  have h2 : PowerSeries.coeff k (T_ps ^ 2 + 1 + T_ps ^ 2 + 1) =
      2 * PowerSeries.coeff k (1 + T_ps ^ 2) := by
    simp only [map_add]
    ring
  rw [h2] at hc
  linarith

private lemma expPS_mul (c d : ℚ) : expPS c * expPS d = expPS (c + d) := by
  ext k
  rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (expPS c) * PowerSeries.coeff j (expPS d))]
  simp only [expPS, PowerSeries.coeff_mk]
  rw [add_pow, Finset.sum_div]
  refine Finset.sum_congr rfl ?_
  intro j hj
  have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hinv := inv_factorial_mul_inv_factorial hjle
  calc
    c ^ j / (j.factorial : ℚ) * (d ^ (k - j) / ((k - j).factorial : ℚ))
      = c ^ j * d ^ (k - j) * (1 / (j.factorial : ℚ) * (1 / ((k - j).factorial : ℚ))) := by ring
    _ = c ^ j * d ^ (k - j) * ((k.choose j : ℚ) / (k.factorial : ℚ)) := by rw [hinv]
    _ = c ^ j * d ^ (k - j) * (k.choose j : ℚ) / (k.factorial : ℚ) := by ring

private lemma expPS_deriv (c : ℚ) : PowerSeries.derivative ℚ (expPS c) = PowerSeries.C c * expPS c := by
  ext k
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul]
  simp only [expPS, PowerSeries.coeff_mk]
  have hfac : ((k + 1).factorial : ℚ) = ((k : ℚ) + 1) * (k.factorial : ℚ) := by
    have : (k + 1).factorial = (k + 1) * k.factorial := Nat.factorial_succ k
    push_cast [this]
    ring
  rw [hfac, pow_succ]
  have hk1 : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hk1, hkf]

private lemma rescale_expPS_one (c : ℚ) : PowerSeries.rescale c (expPS 1) = expPS c := by
  ext k
  rw [PowerSeries.coeff_rescale]
  simp [expPS, div_eq_mul_inv]

private lemma expPS_one_sub_one_mul_B : (expPS 1 - 1) * B_ps = PowerSeries.X := by
  ext n
  rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (expPS 1 - 1) * PowerSeries.coeff j B_ps),
      PowerSeries.coeff_X]
  cases n with
  | zero =>
    simp [expPS, B_ps]
  | succ m =>
    have hcoeff0 : PowerSeries.coeff 0 (expPS 1 - 1) = 0 := by simp [expPS]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, hcoeff0, zero_mul, add_zero]
    have hsum :
        ∑ k ∈ Finset.range (m + 1),
            PowerSeries.coeff (k + 1) (expPS 1 - 1) * PowerSeries.coeff (m + 1 - (k + 1)) B_ps =
        ∑ j ∈ Finset.range (m + 1),
            ((m + 1).choose j : ℚ) * bernoulli j / ((m + 1).factorial : ℚ) := by
      rw [← Finset.sum_range_reflect (fun j => ((m + 1).choose j : ℚ) * bernoulli j / ((m + 1).factorial : ℚ)) (m + 1)]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hklt : k < m + 1 := Finset.mem_range.mp hk
      have hjle : m - k ≤ m + 1 := by omega
      have hsub : m + 1 - (k + 1) = m - k := by omega
      have hsub2 : m + 1 - (m - k) = k + 1 := by omega
      rw [hsub]
      have hc : PowerSeries.coeff (k + 1) (expPS 1 - 1) = 1 / ((k + 1).factorial : ℚ) := by
        rw [map_sub, PowerSeries.coeff_one, if_neg (Nat.succ_ne_zero k), sub_zero]
        simp [expPS]
      rw [hc]
      simp only [B_ps, PowerSeries.coeff_mk]
      have hinv := inv_factorial_mul_inv_factorial hjle
      rw [hsub2] at hinv
      calc
        1 / ((k + 1).factorial : ℚ) * (bernoulli (m - k) / ((m - k).factorial : ℚ))
          = bernoulli (m - k) * (1 / ((m - k).factorial : ℚ) * (1 / ((k + 1).factorial : ℚ))) := by ring
        _ = bernoulli (m - k) * (((m + 1).choose (m - k) : ℚ) / ((m + 1).factorial : ℚ)) := by rw [hinv]
        _ = ((m + 1).choose (m - k) : ℚ) * bernoulli (m - k) / ((m + 1).factorial : ℚ) := by ring
    rw [hsum, ← Finset.sum_div, sum_bernoulli (m + 1)]
    split_ifs with hm
    · rw [hm]
      norm_num
    · simp

private noncomputable def B2_ps : PowerSeries ℚ := PowerSeries.rescale 2 B_ps
private noncomputable def B4_ps : PowerSeries ℚ := PowerSeries.rescale 4 B_ps

private noncomputable def H_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => PowerSeries.coeff (k + 1) (PowerSeries.X - (B2_ps - B4_ps)))

private noncomputable def U_ps : PowerSeries ℚ :=
  PowerSeries.mk (fun k => if k % 2 = 1 then (-1 : ℚ) ^ (k / 2) * PowerSeries.coeff k H_ps else 0)

private lemma C_two_ps : PowerSeries.C (2 : ℚ) = (2 : PowerSeries ℚ) := by
  exact map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2

private lemma C_four_ps : PowerSeries.C (4 : ℚ) = (4 : PowerSeries ℚ) := by
  exact map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4

private lemma expPS_two_add_one_mul_B2_sub_B4 :
    (expPS 2 + 1) * (B2_ps - B4_ps) = 2 * PowerSeries.X := by
  have h2 : (expPS 2 - 1) * B2_ps = 2 * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (2 : ℚ)) expPS_one_sub_one_mul_B
    rw [map_mul, map_sub, map_one, rescale_expPS_one] at h
    have hX : PowerSeries.rescale (2 : ℚ) PowerSeries.X = 2 * PowerSeries.X := by
      ext k
      rw [PowerSeries.coeff_rescale, coeff_two_mul_ps, PowerSeries.coeff_X]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hX] at h
    exact h
  have h4 : (expPS 4 - 1) * B4_ps = 4 * PowerSeries.X := by
    have h := congrArg (PowerSeries.rescale (4 : ℚ)) expPS_one_sub_one_mul_B
    rw [map_mul, map_sub, map_one, rescale_expPS_one] at h
    have hX : PowerSeries.rescale (4 : ℚ) PowerSeries.X = 4 * PowerSeries.X := by
      ext k
      rw [PowerSeries.coeff_rescale, ← C_four_ps, PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
      split_ifs with hk
      · subst hk; simp
      · simp
    rw [hX] at h
    exact h
  have hfact : expPS 4 - 1 = (expPS 2 - 1) * (expPS 2 + 1) := by
    have h22 : expPS 2 * expPS 2 = expPS 4 := by
      rw [expPS_mul]; norm_num
    linear_combination -h22
  have hmul : (expPS 2 - 1) * ((expPS 2 + 1) * (B2_ps - B4_ps)) =
      (expPS 2 - 1) * (2 * PowerSeries.X) := by
    linear_combination (expPS 2 + 1) * h2 - h4 + B4_ps * hfact
  have hne : expPS 2 - 1 ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp [expPS, PowerSeries.coeff_one] at hc
  exact mul_left_cancel₀ hne hmul

private lemma X_mul_H_ps : PowerSeries.X * H_ps = PowerSeries.X - (B2_ps - B4_ps) := by
  ext k
  rw [coeff_X_mul_ps]
  cases k with
  | zero =>
    rw [if_pos rfl, map_sub, map_sub, PowerSeries.coeff_X, if_neg (by norm_num),
        B2_ps, B4_ps, PowerSeries.coeff_rescale, PowerSeries.coeff_rescale]
    simp
  | succ m =>
    simp [H_ps]

private lemma expPS_two_add_one_mul_H_ps : (expPS 2 + 1) * H_ps = expPS 2 - 1 := by
  have hmul : PowerSeries.X * ((expPS 2 + 1) * H_ps) = PowerSeries.X * (expPS 2 - 1) := by
    have h1 := X_mul_H_ps
    have h2 := expPS_two_add_one_mul_B2_sub_B4
    linear_combination (expPS 2 + 1) * h1 - h2
  have hXne : (PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    intro h0
    have hc := congrArg (PowerSeries.coeff 1) h0
    simp [PowerSeries.coeff_X] at hc
  exact mul_left_cancel₀ hXne hmul

private lemma H_ps_ode : PowerSeries.derivative ℚ H_ps = 1 - H_ps ^ 2 := by
  have hrel := expPS_two_add_one_mul_H_ps
  have hder := congrArg (PowerSeries.derivative ℚ) hrel
  rw [Derivation.leibniz, map_add, map_sub, Derivation.map_one_eq_zero, expPS_deriv, C_two_ps,
      add_zero, sub_zero] at hder
  simp only [smul_eq_mul] at hder
  have hmul : (expPS 2 + 1) ^ 2 * PowerSeries.derivative ℚ H_ps =
      (expPS 2 + 1) ^ 2 * (1 - H_ps ^ 2) := by
    linear_combination (expPS 2 + 1) * hder - (2 * expPS 2) * hrel +
      ((expPS 2 + 1) * H_ps + (expPS 2 - 1)) * hrel
  have hne : (expPS 2 + 1) ^ 2 ≠ 0 := by
    intro h0
    have h1 : expPS 2 + 1 = 0 := eq_zero_of_pow_eq_zero h0
    have hc := congrArg (PowerSeries.coeff 0) h1
    simp [expPS] at hc
  exact mul_left_cancel₀ hne hmul

private lemma H_ps_isOdd : IsOddPS H_ps := by
  intro k hk
  simp only [H_ps, PowerSeries.coeff_mk, map_sub, PowerSeries.coeff_X, B2_ps, B4_ps,
    PowerSeries.coeff_rescale, B_ps]
  cases k with
  | zero =>
    simp [bernoulli_one]
    ring
  | succ m =>
    have hne : m + 1 + 1 ≠ 1 := by omega
    have hodd : Odd (m + 1 + 1) := by
      refine ⟨(m + 1) / 2, by omega⟩
    have hgt : 1 < m + 1 + 1 := by omega
    rw [if_neg hne, bernoulli_eq_zero_of_odd hodd hgt]
    simp

private lemma coeff_H_ps_odd {n : ℕ} (hn : 1 ≤ n) :
    PowerSeries.coeff (2 * n - 1) H_ps =
      (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) * bernoulli (2 * n) / ((2 * n).factorial : ℚ) := by
  have hsub : 2 * n - 1 + 1 = 2 * n := by omega
  simp only [H_ps, PowerSeries.coeff_mk, hsub, map_sub, PowerSeries.coeff_X, B2_ps, B4_ps,
    PowerSeries.coeff_rescale, B_ps]
  rw [if_neg (by omega)]
  have h4 : (4 : ℚ) ^ (2 * n) = (2 : ℚ) ^ (2 * n) * (2 : ℚ) ^ (2 * n) := by
    rw [← mul_pow]; norm_num
  rw [h4]
  ring

private lemma U_ps_ode : PowerSeries.derivative ℚ U_ps = 1 + U_ps ^ 2 := by
  ext k
  rw [PowerSeries.coeff_derivative, map_add, PowerSeries.coeff_one, sq, PowerSeries.coeff_mul]
  by_cases hpar : k % 2 = 1
  · simp only [U_ps, PowerSeries.coeff_mk, show (k + 1) % 2 ≠ 1 by omega, ↓reduceIte, zero_mul,
      show k ≠ 0 by omega, zero_add]
    symm
    refine Finset.sum_eq_zero ?_
    intro p hp
    have hsum : p.1 + p.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h1 : p.1 % 2 = 1
    · have h2 : ¬ p.2 % 2 = 1 := by omega
      simp [h2]
    · simp [h1]
  · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have hdiv : (2 * m + 1) / 2 = m := by omega
    have hLHS : PowerSeries.coeff (2 * m + 1) U_ps * ((2 * m : ℕ) + 1 : ℚ) =
        (-1 : ℚ) ^ m * PowerSeries.coeff (2 * m) (PowerSeries.derivative ℚ H_ps) := by
      simp only [U_ps, PowerSeries.coeff_mk, h1, ↓reduceIte, hdiv, PowerSeries.coeff_derivative]
      ring
    rw [hLHS, H_ps_ode, map_sub, PowerSeries.coeff_one, sq, PowerSeries.coeff_mul]
    cases m with
    | zero =>
      simp only [mul_zero, ↓reduceIte, pow_zero, one_mul, Finset.Nat.antidiagonal_zero,
        Finset.sum_singleton, H_ps_isOdd 0 rfl, mul_zero, sub_zero]
      simp [U_ps]
    | succ r =>
      have hne0 : 2 * (r + 1) ≠ 0 := by omega
      rw [if_neg hne0, zero_sub, zero_add, mul_neg, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl ?_
      intro p hp
      have hsum : p.1 + p.2 = 2 * (r + 1) := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
      simp only [U_ps, PowerSeries.coeff_mk]
      by_cases hp1 : p.1 % 2 = 1
      · have hp2 : p.2 % 2 = 1 := by omega
        rw [if_pos hp1, if_pos hp2]
        have hadd : p.1 / 2 + p.2 / 2 = r := by omega
        have hsign : (-1 : ℚ) ^ (p.1 / 2) * (-1 : ℚ) ^ (p.2 / 2) = -((-1 : ℚ) ^ (r + 1)) := by
          rw [← pow_add, hadd, pow_succ]
          ring
        calc
          -((-1 : ℚ) ^ (r + 1) * (PowerSeries.coeff p.1 H_ps * PowerSeries.coeff p.2 H_ps))
            = -((-1 : ℚ) ^ (r + 1)) * (PowerSeries.coeff p.1 H_ps * PowerSeries.coeff p.2 H_ps) := by ring
          _ = (-1 : ℚ) ^ (p.1 / 2) * (-1 : ℚ) ^ (p.2 / 2) *
                (PowerSeries.coeff p.1 H_ps * PowerSeries.coeff p.2 H_ps) := by rw [← hsign]
          _ = (-1 : ℚ) ^ (p.1 / 2) * PowerSeries.coeff p.1 H_ps *
                ((-1 : ℚ) ^ (p.2 / 2) * PowerSeries.coeff p.2 H_ps) := by ring
      · have hev1 : p.1 % 2 = 0 := by omega
        rw [if_neg hp1, H_ps_isOdd p.1 hev1]
        ring

private lemma T_ps_eq_U_ps : T_ps = U_ps := by
  ext k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      simp [T_ps, U_ps]
    | succ m =>
      have hT := congrArg (PowerSeries.coeff m) T_ps_ode
      have hU := congrArg (PowerSeries.coeff m) U_ps_ode
      rw [PowerSeries.coeff_derivative, map_add, sq, PowerSeries.coeff_mul] at hT hU
      have hsum :
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              PowerSeries.coeff p.1 T_ps * PowerSeries.coeff p.2 T_ps =
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m,
              PowerSeries.coeff p.1 U_ps * PowerSeries.coeff p.2 U_ps := by
        refine Finset.sum_congr rfl ?_
        intro p hp
        have hle := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
        rw [ih p.1 (by omega), ih p.2 (by omega)]
      rw [hsum, ← hU] at hT
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      exact mul_right_cancel₀ hm1 hT

private lemma eulerZigzag_odd_eq_bernoulli {n : ℕ} (hn : 1 ≤ n) :
    (eulerZigzag (2 * n - 1) : ℚ) =
      (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n - 1) * ((4 : ℚ) ^ n - 1) *
        bernoulli (2 * n) / (n : ℚ) := by
  have hc := congrArg (PowerSeries.coeff (2 * n - 1)) T_ps_eq_U_ps
  have hodd : (2 * n - 1) % 2 = 1 := by omega
  have hdiv : (2 * n - 1) / 2 = n - 1 := by omega
  simp only [T_ps, U_ps, E_ps, PowerSeries.coeff_mk, hodd, ↓reduceIte, hdiv] at hc
  rw [coeff_H_ps_odd hn] at hc
  have hfac : ((2 * n).factorial : ℚ) = (2 * (n : ℚ)) * ((2 * n - 1).factorial : ℚ) := by
    have hnat : (2 * n).factorial = (2 * n) * (2 * n - 1).factorial := by
      have := Nat.factorial_succ (2 * n - 1)
      have heq : 2 * n - 1 + 1 = 2 * n := by omega
      rwa [heq] at this
    push_cast [hnat]
    ring
  have h2pow : (2 : ℚ) ^ (2 * n) = 2 * (2 : ℚ) ^ (2 * n - 1) := by
    have heq : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
    ring
  have h4pow : (2 : ℚ) ^ (2 * n) = (4 : ℚ) ^ n := by
    rw [pow_mul]; norm_num
  have hfm : ((2 * n - 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfac] at hc
  have hmul := congrArg (· * ((2 * n - 1).factorial : ℚ)) hc
  rw [div_mul_cancel₀ _ hfm] at hmul
  rw [hmul, ← h4pow, h2pow]
  field_simp [hfm, hn0]

/-! ## Part 3: 2-adic structure of `bernoulli (2 * n)` -/

private def OddDen (q : ℚ) : Prop := Odd q.den

private lemma oddDen_int (z : ℤ) : OddDen (z : ℚ) := by
  simp [OddDen]

private lemma oddDen_nat (m : ℕ) : OddDen (m : ℚ) := by
  simp [OddDen]

private lemma odd_of_dvd_odd {a b : ℕ} (h : a ∣ b) (hb : Odd b) : Odd a := by
  rcases h with ⟨c, rfl⟩
  exact (Nat.odd_mul.mp hb).1

private lemma oddDen_add {q₁ q₂ : ℚ} (h1 : OddDen q₁) (h2 : OddDen q₂) : OddDen (q₁ + q₂) :=
  odd_of_dvd_odd (Rat.add_den_dvd q₁ q₂) (h1.mul h2)

private lemma oddDen_neg {q : ℚ} (h : OddDen q) : OddDen (-q) := by
  simpa [OddDen] using h

private lemma oddDen_sub {q₁ q₂ : ℚ} (h1 : OddDen q₁) (h2 : OddDen q₂) : OddDen (q₁ - q₂) := by
  rw [sub_eq_add_neg]
  exact oddDen_add h1 (oddDen_neg h2)

private lemma oddDen_mul {q₁ q₂ : ℚ} (h1 : OddDen q₁) (h2 : OddDen q₂) : OddDen (q₁ * q₂) :=
  odd_of_dvd_odd (Rat.mul_den_dvd q₁ q₂) (h1.mul h2)

private lemma oddDen_div_odd_nat {q : ℚ} {m : ℕ} (hq : OddDen q) (hm : Odd m) :
    OddDen (q / (m : ℚ)) := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hdvd : (q / (m : ℚ)).den ∣ q.den * m := by
    have h1 : q / (m : ℚ) = q * ((1 : ℤ) / (m : ℤ) : ℚ) := by
      simp [div_eq_mul_inv]
    have h2 : ((1 : ℤ) / (m : ℤ) : ℚ).den = m := by
      have := Rat.den_div_eq_of_coprime (a := 1) (b := (m : ℤ)) (by omega) (by simp)
      exact_mod_cast this
    rw [h1]
    have hd := Rat.mul_den_dvd q ((1 : ℤ) / (m : ℤ) : ℚ)
    rwa [h2] at hd
  exact odd_of_dvd_odd hdvd (hq.mul hm)

private lemma oddDen_sum {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, OddDen (f i)) : OddDen (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using oddDen_nat 0
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact oddDen_add (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma sum_range_two_mul {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (2 * n), f k =
      ∑ m ∈ Finset.range n, (f (2 * m) + f (2 * m + 1)) := by
  induction n with
  | zero => simp
  | succ r ih =>
    rw [show 2 * (r + 1) = 2 * r + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ, add_assoc]

private lemma sum_range_two_mul_add_two (n : ℕ) (f : ℕ → ℕ) :
    ∑ k ∈ Finset.range (2 * n + 2), f k =
      ∑ m ∈ Finset.range (n + 1), (f (2 * m) + f (2 * m + 1)) := by
  rw [show 2 * n + 2 = 2 * (n + 1) by omega]
  exact sum_range_two_mul (n + 1) f

private lemma even_sum_choose_even {n : ℕ} (hn : 1 ≤ n) :
    Even (∑ m ∈ Finset.Ico 1 n, (2 * n + 1).choose (2 * m)) := by
  have htot : ∑ k ∈ Finset.range (2 * n + 2), (2 * n + 1).choose k = 2 ^ (2 * n + 1) :=
    Nat.sum_range_choose (2 * n + 1)
  rw [sum_range_two_mul_add_two, Finset.sum_add_distrib] at htot
  have hsym : ∑ m ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * m + 1) =
      ∑ m ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * m) := by
    rw [← Finset.sum_range_reflect (fun m => (2 * n + 1).choose (2 * m)) (n + 1)]
    refine Finset.sum_congr rfl ?_
    intro m hm
    have hmlt : m < n + 1 := Finset.mem_range.mp hm
    have hsub : 2 * (n + 1 - 1 - m) = 2 * n + 1 - (2 * m + 1) := by omega
    rw [hsub, Nat.choose_symm (by omega)]
  rw [hsym] at htot
  have hev_all : ∑ m ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * m) = 2 ^ (2 * n) := by
    have : 2 * ∑ m ∈ Finset.range (n + 1), (2 * n + 1).choose (2 * m) = 2 * 2 ^ (2 * n) := by
      rw [pow_succ'] at htot
      linarith
    omega
  rw [Finset.sum_range_succ] at hev_all
  have hIco : Finset.range n = insert 0 (Finset.Ico 1 n) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  rw [hIco, Finset.sum_insert (by simp)] at hev_all
  simp only [mul_zero, Nat.choose_zero_right] at hev_all
  have hcn : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
    rw [← Nat.choose_symm (by omega)]
    simp [show 2 * n + 1 - 2 * n = 1 by omega]
  rw [hcn] at hev_all
  have hpow : 2 ^ (2 * n) = 2 * 2 ^ (2 * n - 1) := by
    have : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ']
  rw [hpow] at hev_all
  refine ⟨2 ^ (2 * n - 1) - (n + 1), ?_⟩
  omega

private lemma bernoulli_even_sub_half_oddDen : ∀ n : ℕ, 1 ≤ n → OddDen (bernoulli (2 * n) - 1 / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hsb := sum_bernoulli (2 * n + 1)
    rw [if_neg (by omega)] at hsb
    have hsplit :
        ∑ k ∈ Finset.range (2 * n + 1), ((2 * n + 1).choose k : ℚ) * bernoulli k =
          1 + ((2 * n + 1 : ℕ) : ℚ) * (-1 / 2) + ((2 * n + 1 : ℕ) : ℚ) * bernoulli (2 * n) +
            ∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ) * bernoulli (2 * m) := by
      rw [Finset.sum_range_succ]
      have hcn : (2 * n + 1).choose (2 * n) = 2 * n + 1 := by
        rw [← Nat.choose_symm (by omega)]
        simp [show 2 * n + 1 - 2 * n = 1 by omega]
      rw [hcn]
      have h2n : ∑ k ∈ Finset.range (2 * n), ((2 * n + 1).choose k : ℚ) * bernoulli k =
          1 + ((2 * n + 1 : ℕ) : ℚ) * (-1 / 2) +
            ∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ) * bernoulli (2 * m) := by
        rw [sum_range_two_mul n (fun k => ((2 * n + 1).choose k : ℚ) * bernoulli k)]
        have hIco : Finset.range n = insert 0 (Finset.Ico 1 n) := by
          ext x
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hIco, Finset.sum_insert (by simp)]
        simp only [mul_zero, zero_add, Nat.choose_zero_right, Nat.cast_one, bernoulli_zero,
          mul_one, Nat.choose_one_right, bernoulli_one]
        congr 1
        refine Finset.sum_congr rfl ?_
        intro m hm
        have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
        rw [bernoulli_eq_zero_of_odd ⟨m, rfl⟩ (by omega), mul_zero, add_zero]
      rw [h2n]
      ring
    rw [hsplit] at hsb
    obtain ⟨t, ht⟩ := even_sum_choose_even hn
    have htq : (∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ)) / 2 = (t : ℚ) := by
      have hcast : (∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ)) = (t : ℚ) + (t : ℚ) := by
        exact_mod_cast ht
      linarith
    have hmain : ((2 * n + 1 : ℕ) : ℚ) * (bernoulli (2 * n) - 1 / 2) =
        (-1 : ℚ) - (t : ℚ) -
          ∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ) * (bernoulli (2 * m) - 1 / 2) := by
      have hdecomp :
          ∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ) * bernoulli (2 * m) =
            (∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ) * (bernoulli (2 * m) - 1 / 2)) +
              (∑ m ∈ Finset.Ico 1 n, ((2 * n + 1).choose (2 * m) : ℚ)) / 2 := by
        rw [Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro m _
        ring
      rw [hdecomp, htq] at hsb
      linarith
    have hrhs_odd : OddDen (((2 * n + 1 : ℕ) : ℚ) * (bernoulli (2 * n) - 1 / 2)) := by
      rw [hmain]
      refine oddDen_sub (oddDen_sub (oddDen_int (-1)) (oddDen_nat t)) ?_
      refine oddDen_sum _ _ ?_
      intro m hm
      have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
      have hmn : m < n := (Finset.mem_Ico.mp hm).2
      exact oddDen_mul (oddDen_nat _) (ih m hmn hm1)
    have hdiv := oddDen_div_odd_nat hrhs_odd ⟨n, rfl⟩
    have hne : ((2 * n + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rwa [mul_div_cancel_left₀ _ hne] at hdiv

private lemma b_two_adic_structure {n : ℕ} (hn : 1 ≤ n) :
    let b := ((4 : ℚ) ^ n - 1) * bernoulli (2 * n)
    Odd b.num ∧ ∃ d : ℕ, Odd d ∧ b.den = 2 * d := by
  intro b
  set r : ℚ := bernoulli (2 * n) - 1 / 2
  have hr_odd : Odd r.den := bernoulli_even_sub_half_oddDen n hn
  have hr_den_pos : 0 < r.den := r.pos
  have hb_eq : b = (((4 ^ n - 1 : ℕ) : ℤ) * (2 * r.num + (r.den : ℤ)) : ℤ) / ((2 * r.den : ℕ) : ℚ) := by
    have hB : bernoulli (2 * n) = (r.num : ℚ) / (r.den : ℚ) + 1 / 2 := by
      rw [Rat.num_div_den]; dsimp only [r]; ring
    have h4 : ((4 : ℚ) ^ n - 1) = (((4 ^ n - 1 : ℕ) : ℤ) : ℚ) := by
      have hle : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      push_cast [Nat.cast_sub hle]
      norm_num
    dsimp only [b]
    rw [hB, h4]
    have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hr_den_pos.ne'
    push_cast
    field_simp [hrd]
  set N : ℤ := ((4 ^ n - 1 : ℕ) : ℤ) * (2 * r.num + (r.den : ℤ))
  have hN_odd : Odd N := by
    have h1 : Odd ((4 ^ n - 1 : ℕ) : ℤ) := by
      have h4even : Even (4 ^ n) := by
        obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
        rw [pow_succ]
        exact ⟨2 * 4 ^ k, by ring⟩
      have hle : 1 ≤ 4 ^ n := Nat.one_le_pow n 4 (by norm_num)
      obtain ⟨t, ht⟩ := h4even
      exact ⟨(t - 1 : ℕ), by omega⟩
    have h2 : Odd (2 * r.num + (r.den : ℤ)) := by
      obtain ⟨k, hk⟩ := hr_odd
      exact ⟨r.num + k, by omega⟩
    exact h1.mul h2
  have hcross_q : (b.num : ℚ) * ((2 * r.den : ℕ) : ℚ) = (N : ℚ) * (b.den : ℚ) := by
    have h1 : (b.num : ℚ) / (b.den : ℚ) = (N : ℚ) / ((2 * r.den : ℕ) : ℚ) := by
      rw [Rat.num_div_den]; exact hb_eq
    have hd1 : (b.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr b.pos.ne'
    have hd2 : ((2 * r.den : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hd1, hd2] at h1
    linarith
  have hcross : b.num * (2 * (r.den : ℤ)) = N * (b.den : ℤ) := by
    exact_mod_cast hcross_q
  have h2_dvd_den : 2 ∣ b.den := by
    by_contra hndvd
    have hden_odd : Odd (b.den : ℤ) := by
      have : Odd b.den := Nat.not_even_iff_odd.mp (fun ⟨k, hk⟩ => hndvd ⟨k, by omega⟩)
      obtain ⟨k, hk⟩ := this
      exact ⟨k, by omega⟩
    have hrhs_odd : Odd (N * (b.den : ℤ)) := hN_odd.mul hden_odd
    have hlhs_even : Even (b.num * (2 * (r.den : ℤ))) := ⟨b.num * r.den, by ring⟩
    rw [hcross] at hlhs_even
    rcases hlhs_even with ⟨a, ha⟩
    rcases hrhs_odd with ⟨c, hc⟩
    omega
  obtain ⟨d, hd⟩ := h2_dvd_den
  have hnum_odd : Odd b.num := by
    have hcop : Nat.Coprime b.num.natAbs 2 :=
      Nat.Coprime.coprime_dvd_right ⟨d, hd⟩ b.reduced
    have hodd_nat : Odd b.num.natAbs := by
      rw [Nat.odd_iff]
      have hndvd : ¬ 2 ∣ b.num.natAbs := by
        intro h2
        have := Nat.dvd_gcd h2 (dvd_refl 2)
        rw [hcop.gcd_eq_one] at this
        omega
      omega
    exact Int.odd_iff.mpr (by
      have := Nat.odd_iff.mp hodd_nat
      omega)
  have hd_odd : Odd d := by
    have hcross2 : b.num * (r.den : ℤ) = N * (d : ℤ) := by
      rw [hd] at hcross
      push_cast at hcross
      linarith
    have hr_odd_z : Odd (r.den : ℤ) := by
      obtain ⟨k, hk⟩ := hr_odd
      exact ⟨k, by omega⟩
    have hlhs_odd : Odd (b.num * (r.den : ℤ)) := hnum_odd.mul hr_odd_z
    rw [hcross2] at hlhs_odd
    by_contra hne
    have hdeven : Even d := Nat.not_odd_iff_even.mp hne
    obtain ⟨t, ht⟩ := hdeven
    have hNeven : Even (N * (d : ℤ)) := ⟨N * t, by rw [ht]; push_cast; ring⟩
    exact (Int.not_even_iff_odd.mpr hlhs_odd) hNeven
  exact ⟨hnum_odd, d, hd_odd, hd⟩

/-! ## Part 4: Binary digit sum and Legendre's formula -/

private lemma binaryDigitSum_two_mul (k : ℕ) : binaryDigitSum (2 * k) = binaryDigitSum k := by
  cases k with
  | zero => simp [binaryDigitSum]
  | succ m =>
    unfold binaryDigitSum
    rw [Nat.digits_def' (by omega) (by omega)]
    have hmod : (2 * (m + 1)) % 2 = 0 := by omega
    have hdiv : (2 * (m + 1)) / 2 = m + 1 := by omega
    rw [hmod, hdiv]
    simp

private lemma binaryDigitSum_two_mul_add_one (k : ℕ) :
    binaryDigitSum (2 * k + 1) = binaryDigitSum k + 1 := by
  unfold binaryDigitSum
  rw [Nat.digits_def' (by omega) (by omega)]
  have hmod : (2 * k + 1) % 2 = 1 := by omega
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [hmod, hdiv]
  simp [add_comm]

private lemma binaryDigitSum_pos {k : ℕ} (hk : 0 < k) : 0 < binaryDigitSum k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hpar : k % 2 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m := ⟨k / 2, by omega⟩
      rw [binaryDigitSum_two_mul]
      exact ih m (by omega) (by omega)
    · obtain ⟨m, rfl⟩ : ∃ m, k = 2 * m + 1 := ⟨k / 2, by omega⟩
      rw [binaryDigitSum_two_mul_add_one]
      omega

private lemma binaryDigitSum_succ_add_padicValNat :
    ∀ m : ℕ, binaryDigitSum (m + 1) + padicValNat 2 (m + 1) = binaryDigitSum m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hpar : m % 2 = 0
    · obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t := ⟨m / 2, by omega⟩
      rw [binaryDigitSum_two_mul_add_one, binaryDigitSum_two_mul]
      have hndvd : ¬ 2 ∣ 2 * t + 1 := by omega
      rw [padicValNat.eq_zero_of_not_dvd hndvd, add_zero]
    · obtain ⟨t, rfl⟩ : ∃ t, m = 2 * t + 1 := ⟨m / 2, by omega⟩
      have hsucc : 2 * t + 1 + 1 = 2 * (t + 1) := by ring
      rw [hsucc, binaryDigitSum_two_mul, binaryDigitSum_two_mul_add_one]
      have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      rw [padicValNat.mul (by norm_num) (by omega), padicValNat.self (by norm_num)]
      have hih := ih t (by omega)
      omega

private lemma padicValNat_two_factorial_add_binaryDigitSum :
    ∀ k : ℕ, padicValNat 2 k.factorial + binaryDigitSum k = k := by
  intro k
  induction k with
  | zero =>
    simp [binaryDigitSum]
  | succ m ih =>
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [Nat.factorial_succ, padicValNat.mul (by omega) (Nat.factorial_ne_zero m)]
    have hstep := binaryDigitSum_succ_add_padicValNat m
    omega

private lemma padicValNat_two_two_mul_factorial {n : ℕ} (hn : 1 ≤ n) :
    padicValNat 2 (2 * n).factorial =
      (padicValNat 2 n + 1) + (2 * (n - 1) - binaryDigitSum (2 * (n - 1))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hfac : (2 * n).factorial = (2 * n) * (2 * n - 1) * (2 * (n - 1)).factorial := by
    have h1 : 2 * n = (2 * n - 1) + 1 := by omega
    have h2 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    conv_lhs => rw [h1, Nat.factorial_succ]
    rw [← h1]
    conv_lhs => rw [h2, Nat.factorial_succ]
    rw [← h2]
    ring
  have hne1 : 2 * n * (2 * n - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
  rw [hfac, padicValNat.mul hne1 (Nat.factorial_ne_zero _),
      padicValNat.mul (by omega) (by omega),
      padicValNat.mul (by norm_num) (by omega),
      padicValNat.self (by norm_num)]
  have hodd : ¬ 2 ∣ 2 * n - 1 := by omega
  rw [padicValNat.eq_zero_of_not_dvd hodd]
  have hleg := padicValNat_two_factorial_add_binaryDigitSum (2 * (n - 1))
  omega

/-! ## Part 5: Final numerator/denominator assembly and proof of `main` -/

private lemma nat_eq_two_pow_mul_odd {m : ℕ} (hm : m ≠ 0) :
    ∃ m_odd : ℕ, Odd m_odd ∧ m = 2 ^ padicValNat 2 m * m_odd := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : 2 ^ padicValNat 2 m ∣ m := pow_padicValNat_dvd
  obtain ⟨m_odd, hmeq⟩ := hdvd
  refine ⟨m_odd, ?_, hmeq⟩
  by_contra hne
  have hev : Even m_odd := Nat.not_odd_iff_even.mp hne
  obtain ⟨t, ht⟩ := hev
  have hdvd1 : 2 ^ (padicValNat 2 m + 1) ∣ m := by
    refine ⟨t, ?_⟩
    conv_lhs => rw [hmeq]
    rw [ht, pow_succ]
    ring
  have hle : padicValNat 2 m + 1 ≤ padicValNat 2 m :=
    (padicValNat_dvd_iff_le hm).mp hdvd1
  omega

private lemma pow_two_eq_of_odd_mul {a b e f : ℕ} (ha : Odd a) (hb : Odd b)
    (h : a * 2 ^ e = b * 2 ^ f) : e = f := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have ha0 : a ≠ 0 := by rintro rfl; simp at ha
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  have hval := congrArg (padicValNat 2) h
  rw [padicValNat.mul ha0 (pow_ne_zero e (by norm_num)),
      padicValNat.mul hb0 (pow_ne_zero f (by norm_num)),
      padicValNat.prime_pow, padicValNat.prime_pow] at hval
  have ha_ndvd : ¬ 2 ∣ a := by rintro ⟨k, rfl⟩; obtain ⟨t, ht⟩ := ha; omega
  have hb_ndvd : ¬ 2 ∣ b := by rintro ⟨k, rfl⟩; obtain ⟨t, ht⟩ := hb; omega
  rw [padicValNat.eq_zero_of_not_dvd ha_ndvd, padicValNat.eq_zero_of_not_dvd hb_ndvd] at hval
  omega

private lemma two_adic_den_div_nat {b : ℚ} {m : ℕ} (hm : m ≠ 0)
    (hb_num : Odd b.num) (hb_den : ∃ d : ℕ, Odd d ∧ b.den = 2 * d) :
    let q := b / (m : ℚ)
    q.num ≠ 0 ∧ Odd q.num ∧
      ∃ D_odd : ℕ, Odd D_odd ∧ q.den = 2 ^ (padicValNat 2 m + 1) * D_odd ∧
        Nat.Coprime q.num.natAbs D_odd := by
  intro q
  obtain ⟨d, hd_odd, hbd⟩ := hb_den
  obtain ⟨m_odd, hm_odd, hmeq⟩ := nat_eq_two_pow_mul_odd hm
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) =
      (b.num : ℚ) / ((2 ^ (padicValNat 2 m + 1) * (d * m_odd) : ℕ) : ℚ) := by
    rw [Rat.num_div_den]
    dsimp only [q]
    conv_lhs => rw [← Rat.num_div_den b, hbd, hmeq]
    have hpow : (2 : ℚ) ^ (padicValNat 2 m + 1) = 2 * (2 : ℚ) ^ padicValNat 2 m := by
      rw [pow_succ']
    push_cast
    rw [hpow]
    ring
  have hd_pos : 0 < d := by rcases hd_odd with ⟨t, rfl⟩; omega
  have hm_odd_pos : 0 < m_odd := by rcases hm_odd with ⟨t, rfl⟩; omega
  have hcross_q : (q.num : ℚ) * ((2 ^ (padicValNat 2 m + 1) * (d * m_odd) : ℕ) : ℚ) =
      (b.num : ℚ) * (q.den : ℚ) := by
    have hd1 : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.pos.ne'
    have hd2 : ((2 ^ (padicValNat 2 m + 1) * (d * m_odd) : ℕ) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (by positivity)
    field_simp [hd1, hd2] at hq_eq
    linarith
  have hcross : q.num * ((2 ^ (padicValNat 2 m + 1) * (d * m_odd) : ℕ) : ℤ) =
      b.num * (q.den : ℤ) := by
    exact_mod_cast hcross_q
  have hcross_nat : q.num.natAbs * (d * m_odd) * 2 ^ (padicValNat 2 m + 1) =
      b.num.natAbs * q.den := by
    have habs := congrArg Int.natAbs hcross
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at habs
    linarith
  have hb_abs_odd : Odd b.num.natAbs := by
    rw [Nat.odd_iff]
    have := Int.odd_iff.mp hb_num
    omega
  obtain ⟨D_odd, hD_odd, hqden_eq⟩ := nat_eq_two_pow_mul_odd q.pos.ne'
  have hs_pos : 0 < padicValNat 2 q.den := by
    by_contra hs0
    have h0 : padicValNat 2 q.den = 0 := by omega
    rw [h0, pow_zero, one_mul] at hqden_eq
    have hrhs_odd : Odd (b.num.natAbs * q.den) := by
      rw [hqden_eq]
      exact hb_abs_odd.mul hD_odd
    have hlhs_even : Even (q.num.natAbs * (d * m_odd) * 2 ^ (padicValNat 2 m + 1)) := by
      rw [pow_succ']
      exact ⟨q.num.natAbs * (d * m_odd) * 2 ^ padicValNat 2 m, by ring⟩
    rw [hcross_nat] at hlhs_even
    rcases hlhs_even with ⟨a, ha⟩
    rcases hrhs_odd with ⟨c, hc⟩
    omega
  have h2_dvd_qden : 2 ∣ q.den := by
    rw [hqden_eq]
    have h1 : 2 ^ padicValNat 2 q.den = 2 * 2 ^ (padicValNat 2 q.den - 1) := by
      have : padicValNat 2 q.den = (padicValNat 2 q.den - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ']
    rw [h1]
    exact ⟨2 ^ (padicValNat 2 q.den - 1) * D_odd, by ring⟩
  have hq_abs_odd : Odd q.num.natAbs := by
    have hcop : Nat.Coprime q.num.natAbs 2 :=
      Nat.Coprime.coprime_dvd_right h2_dvd_qden q.reduced
    rw [Nat.odd_iff]
    have hndvd : ¬ 2 ∣ q.num.natAbs := by
      intro h2
      have := Nat.dvd_gcd h2 (dvd_refl 2)
      rw [hcop.gcd_eq_one] at this
      omega
    omega
  have hq_num_odd : Odd q.num := by
    rw [Int.odd_iff]
    have := Nat.odd_iff.mp hq_abs_odd
    omega
  have hq_num_ne : q.num ≠ 0 := by
    rintro h0
    rw [h0] at hq_num_odd
    simp at hq_num_odd
  have hs_eq : padicValNat 2 q.den = padicValNat 2 m + 1 := by
    rw [hqden_eq] at hcross_nat
    have heq2 : (q.num.natAbs * (d * m_odd)) * 2 ^ (padicValNat 2 m + 1) =
        (b.num.natAbs * D_odd) * 2 ^ padicValNat 2 q.den := by
      linarith
    exact (pow_two_eq_of_odd_mul (hq_abs_odd.mul (hd_odd.mul hm_odd))
      (hb_abs_odd.mul hD_odd) heq2).symm
  rw [hs_eq] at hqden_eq
  have hcop_D : Nat.Coprime q.num.natAbs D_odd :=
    Nat.Coprime.coprime_dvd_right ⟨2 ^ (padicValNat 2 m + 1), by rw [hqden_eq]; ring⟩ q.reduced
  exact ⟨hq_num_ne, hq_num_odd, D_odd, hD_odd, hqden_eq, hcop_D⟩

private theorem main_proof : ∀ n : ℕ, 1 ≤ n →
    leftColumn n = (tangentNumerator n : ℚ) * bernoulliNumeratorRatio (n - 1) := by
  intro n hn
  set b : ℚ := ((4 : ℚ) ^ n - 1) * bernoulli (2 * n)
  set q₁ : ℚ := b / (n : ℚ)
  set q₂ : ℚ := b / ((2 * n).factorial : ℚ)
  have h4 : (4 : ℚ) ^ n = (2 : ℚ) ^ (2 * n) := by
    rw [pow_mul]; norm_num
  have hb_struct := b_two_adic_structure hn
  have hq1_struct := two_adic_den_div_nat (m := n) (by omega) hb_struct.1 hb_struct.2
  have hq2_struct := two_adic_den_div_nat (m := (2 * n).factorial) (Nat.factorial_ne_zero _)
    hb_struct.1 hb_struct.2
  obtain ⟨_, _, D₁, hD₁_odd, hq1_den, _⟩ := hq1_struct
  obtain ⟨hq2_num_ne, _, D₂, hD₂_odd, hq2_den, hcop_D₂⟩ := hq2_struct
  have hez := eulerZigzag_odd_eq_bernoulli hn
  have hez_q1 : (eulerZigzag (2 * n - 1) : ℚ) = (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n - 1) * q₁ := by
    rw [hez]
    dsimp only [q₁, b]
    ring
  have hD₁_eq_one : D₁ = 1 := by
    have h1 : (eulerZigzag (2 * n - 1) : ℚ) * (q₁.den : ℚ) =
        ((-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n - 1) * q₁.num : ℤ) := by
      have hd : (q₁.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q₁.pos.ne'
      calc
        (eulerZigzag (2 * n - 1) : ℚ) * (q₁.den : ℚ)
          = (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n - 1) * ((q₁.num : ℚ) / (q₁.den : ℚ)) *
              (q₁.den : ℚ) := by rw [hez_q1, Rat.num_div_den]
        _ = ((-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n - 1) * q₁.num : ℤ) := by
            push_cast; field_simp [hd]
    have h2 : ((eulerZigzag (2 * n - 1) : ℤ) * (q₁.den : ℤ)) =
        (-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ (2 * n - 1) * q₁.num := by
      exact_mod_cast h1
    have h3 : eulerZigzag (2 * n - 1) * q₁.den = 2 ^ (2 * n - 1) * q₁.num.natAbs := by
      have habs := congrArg Int.natAbs h2
      have h2abs : (2 : ℤ).natAbs = 2 := rfl
      simp only [Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow,
        one_mul, Int.natAbs_natCast, h2abs] at habs
      exact habs
    have hdvd : q₁.den ∣ 2 ^ (2 * n - 1) * q₁.num.natAbs := ⟨eulerZigzag (2 * n - 1), by linarith⟩
    have hdvd2 : q₁.den ∣ 2 ^ (2 * n - 1) := q₁.reduced.symm.dvd_of_dvd_mul_right hdvd
    have hD1_dvd : D₁ ∣ 2 ^ (2 * n - 1) :=
      dvd_trans ⟨2 ^ (padicValNat 2 n + 1), by rw [hq1_den]; ring⟩ hdvd2
    have hcop : Nat.Coprime D₁ (2 ^ (2 * n - 1)) := by
      refine Nat.Coprime.pow_right _ ?_
      rw [Nat.coprime_comm]
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rintro ⟨t, ht⟩; obtain ⟨r, hr⟩ := hD₁_odd; omega)
    exact Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_left (by simpa using hD1_dvd))
  rw [hD₁_eq_one, mul_one] at hq1_den
  have hleg := padicValNat_two_factorial_add_binaryDigitSum (2 * n)
  have hpos_s : 0 < binaryDigitSum (2 * n) := binaryDigitSum_pos (by omega)
  have hk2_le : padicValNat 2 (2 * n).factorial + 1 ≤ 2 * n := by omega
  set e : ℕ := 2 * n - (padicValNat 2 (2 * n).factorial + 1)
  have he_add : e + (padicValNat 2 (2 * n).factorial + 1) = 2 * n := by omega
  have htan : tangentNumerator n = (-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ e * q₂.num := by
    unfold tangentNumerator
    set N : ℤ := (-1 : ℤ) ^ (n - 1) * (2 : ℤ) ^ e * q₂.num
    have hfrac :
        (((-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) *
          bernoulli (2 * n)) / ((2 * n).factorial : ℚ)) = (N : ℚ) / (D₂ : ℤ) := by
      have hLHS :
          (((-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) *
            bernoulli (2 * n)) / ((2 * n).factorial : ℚ)) =
          (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ (2 * n) * q₂ := by
        dsimp only [q₂, b]
        rw [h4]
        ring
      rw [hLHS]
      conv_lhs => rw [← Rat.num_div_den q₂, hq2_den]
      dsimp only [N]
      have hpow : (2 : ℚ) ^ (2 * n) = (2 : ℚ) ^ e * (2 : ℚ) ^ (padicValNat 2 (2 * n).factorial + 1) := by
        rw [← pow_add, he_add]
      rw [hpow]
      have h2ne : ((2 : ℚ) ^ (padicValNat 2 (2 * n).factorial + 1)) ≠ 0 := by positivity
      have hD2ne : (D₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by rcases hD₂_odd with ⟨t, rfl⟩; omega)
      push_cast
      field_simp [h2ne, hD2ne]
    rw [hfrac]
    have hD2_pos : (0 : ℤ) < (D₂ : ℤ) := by rcases hD₂_odd with ⟨t, rfl⟩; omega
    have hcop_N : N.natAbs.Coprime (D₂ : ℤ).natAbs := by
      have h2abs : (2 : ℤ).natAbs = 2 := rfl
      simp only [Int.natAbs_natCast, N, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
        Int.natAbs_one, one_pow, one_mul, h2abs]
      refine Nat.Coprime.mul_left ?_ hcop_D₂
      refine Nat.Coprime.pow_left e ?_
      exact Nat.prime_two.coprime_iff_not_dvd.mpr (by
        rintro ⟨t, ht⟩; obtain ⟨r, hr⟩ := hD₂_odd; omega)
    exact Rat.num_div_eq_of_coprime hD2_pos hcop_N
  have hn_sub : n - 1 + 1 = n := by omega
  have h2m1 : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
  have hRHS : (tangentNumerator n : ℚ) * bernoulliNumeratorRatio (n - 1) =
      (-1 : ℚ) ^ (n - 1) * (2 : ℚ) ^ e * (q₁.num : ℚ) := by
    unfold bernoulliNumeratorRatio
    dsimp only
    rw [hn_sub]
    change (tangentNumerator n : ℚ) * ((q₁.num : ℚ) / (q₂.num : ℚ)) = _
    rw [htan]
    have hq2ne : (q₂.num : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq2_num_ne
    push_cast
    field_simp [hq2ne]
  rw [hRHS]
  unfold leftColumn
  dsimp only
  conv_lhs => rw [h2m1, hez_q1, ← Rat.num_div_den q₁, hq1_den]
  have hexp_sum :
      e + (padicValNat 2 n + 1) + (2 * (n - 1) - binaryDigitSum (2 * (n - 1))) = 2 * n - 1 := by
    have hk2 := padicValNat_two_two_mul_factorial hn
    omega
  have hpow2 : (2 : ℚ) ^ (2 * n - 1) =
      (2 : ℚ) ^ e * ((2 : ℚ) ^ (padicValNat 2 n + 1) *
        (2 : ℚ) ^ (2 * (n - 1) - binaryDigitSum (2 * (n - 1)))) := by
    rw [← pow_add, ← pow_add, ← add_assoc, hexp_sum]
  rw [hpow2]
  have hp1 : ((2 : ℚ) ^ (padicValNat 2 n + 1)) ≠ 0 := by positivity
  have hp2 : ((2 : ℚ) ^ (2 * (n - 1) - binaryDigitSum (2 * (n - 1)))) ≠ 0 := by positivity
  push_cast
  field_simp [hp1, hp2]

end OMA.A160469Proof

open OMA.A160469Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a160469.main :=
  main_proof
