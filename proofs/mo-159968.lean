import OMAStatements.S_mo_159968
import Mathlib

open OMA.S_mo_159968

noncomputable def OMA.P : Fin 5 → Point :=
  ![((-119/169 : ℝ), (-120/169 : ℝ)), ((1519/1681 : ℝ), (720/1681 : ℝ)), ((-161/289 : ℝ), (240/289 : ℝ)), ((-1519/1681 : ℝ), (720/1681 : ℝ)), ((161/289 : ℝ), (-240/289 : ℝ))]

noncomputable def OMA.R : Fin 5 → Fin 5 → ℝ :=
  ![![(0 : ℝ), (1050/533 : ℝ), (342/221 : ℝ), (616/533 : ℝ), (280/221 : ℝ)],
    ![(1050/533 : ℝ), (0 : ℝ), (1056/697 : ℝ), (3038/1681 : ℝ), (910/697 : ℝ)],
    ![(342/221 : ℝ), (1056/697 : ℝ), (0 : ℝ), (370/697 : ℝ), (2 : ℝ)],
    ![(616/533 : ℝ), (3038/1681 : ℝ), (370/697 : ℝ), (0 : ℝ), (1344/697 : ℝ)],
    ![(280/221 : ℝ), (910/697 : ℝ), (2 : ℝ), (1344/697 : ℝ), (0 : ℝ)]]

def OMA.T : Fin 5 → Family 5 :=
  ![(insert ({2, 3} ∪ {0}) (insert ({4} ∪ {0, 2, 3}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {1}) (insert ({0, 4} ∪ {1, 2, 3}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({1} ∪ {0, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅)) : Family 5),
    (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {0, 4}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)) : Family 5),
    (insert ({2, 3} ∪ {0}) (insert ({1} ∪ {4}) (insert ({0, 2, 3} ∪ {1, 4}) ∅)) : Family 5)]

@[simp] theorem OMA.R_0_0 : OMA.R 0 0 = (0 : ℝ) := rfl
@[simp] theorem OMA.R_0_1 : OMA.R 0 1 = (1050/533 : ℝ) := rfl
@[simp] theorem OMA.R_0_2 : OMA.R 0 2 = (342/221 : ℝ) := rfl
@[simp] theorem OMA.R_0_3 : OMA.R 0 3 = (616/533 : ℝ) := rfl
@[simp] theorem OMA.R_0_4 : OMA.R 0 4 = (280/221 : ℝ) := rfl
@[simp] theorem OMA.R_1_0 : OMA.R 1 0 = (1050/533 : ℝ) := rfl
@[simp] theorem OMA.R_1_1 : OMA.R 1 1 = (0 : ℝ) := rfl
@[simp] theorem OMA.R_1_2 : OMA.R 1 2 = (1056/697 : ℝ) := rfl
@[simp] theorem OMA.R_1_3 : OMA.R 1 3 = (3038/1681 : ℝ) := rfl
@[simp] theorem OMA.R_1_4 : OMA.R 1 4 = (910/697 : ℝ) := rfl
@[simp] theorem OMA.R_2_0 : OMA.R 2 0 = (342/221 : ℝ) := rfl
@[simp] theorem OMA.R_2_1 : OMA.R 2 1 = (1056/697 : ℝ) := rfl
@[simp] theorem OMA.R_2_2 : OMA.R 2 2 = (0 : ℝ) := rfl
@[simp] theorem OMA.R_2_3 : OMA.R 2 3 = (370/697 : ℝ) := rfl
@[simp] theorem OMA.R_2_4 : OMA.R 2 4 = (2 : ℝ) := rfl
@[simp] theorem OMA.R_3_0 : OMA.R 3 0 = (616/533 : ℝ) := rfl
@[simp] theorem OMA.R_3_1 : OMA.R 3 1 = (3038/1681 : ℝ) := rfl
@[simp] theorem OMA.R_3_2 : OMA.R 3 2 = (370/697 : ℝ) := rfl
@[simp] theorem OMA.R_3_3 : OMA.R 3 3 = (0 : ℝ) := rfl
@[simp] theorem OMA.R_3_4 : OMA.R 3 4 = (1344/697 : ℝ) := rfl
@[simp] theorem OMA.R_4_0 : OMA.R 4 0 = (280/221 : ℝ) := rfl
@[simp] theorem OMA.R_4_1 : OMA.R 4 1 = (910/697 : ℝ) := rfl
@[simp] theorem OMA.R_4_2 : OMA.R 4 2 = (2 : ℝ) := rfl
@[simp] theorem OMA.R_4_3 : OMA.R 4 3 = (1344/697 : ℝ) := rfl
@[simp] theorem OMA.R_4_4 : OMA.R 4 4 = (0 : ℝ) := rfl
@[simp] theorem OMA.P_0 : OMA.P 0 = ((-119/169 : ℝ), (-120/169 : ℝ)) := rfl
@[simp] theorem OMA.P_1 : OMA.P 1 = ((1519/1681 : ℝ), (720/1681 : ℝ)) := rfl
@[simp] theorem OMA.P_2 : OMA.P 2 = ((-161/289 : ℝ), (240/289 : ℝ)) := rfl
@[simp] theorem OMA.P_3 : OMA.P 3 = ((-1519/1681 : ℝ), (720/1681 : ℝ)) := rfl
@[simp] theorem OMA.P_4 : OMA.P 4 = ((161/289 : ℝ), (-240/289 : ℝ)) := rfl

theorem OMA.sqrt_of (x r : ℝ) (h : x = r ^ 2) (hr : 0 ≤ r) : Real.sqrt x = r := by
  rw [h, Real.sqrt_sq hr]

theorem OMA.e_val (i j : Fin 5) : euclid (OMA.P i) (OMA.P j) = OMA.R i j := by
  unfold euclid
  fin_cases i <;> fin_cases j <;>
    exact OMA.sqrt_of _ _ (by norm_num [OMA.P, OMA.R]) (by norm_num [OMA.R])

theorem OMA.single_lt (A B C D : Cluster 5) (i j : Fin 5) (hi : i ∈ A) (hj : j ∈ B)
    (h : ∀ k ∈ C, ∀ l ∈ D, OMA.R i j < OMA.R k l) (hC : C.Nonempty) (hD : D.Nonempty) :
    link 0 OMA.P A B < link 0 OMA.P C D := by
  have hAB : (distances OMA.P A B).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj)⟩
  obtain ⟨k, hk⟩ := hC
  obtain ⟨l, hl⟩ := hD
  have hCD : (distances OMA.P C D).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl)⟩
  simp only [link, Matrix.cons_val, dif_pos hAB, dif_pos hCD]
  calc (distances OMA.P A B).min' hAB ≤ euclid (OMA.P i) (OMA.P j) :=
        Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj))
    _ < (distances OMA.P C D).min' hCD := by
        rw [Finset.lt_min'_iff]
        intro y hy
        obtain ⟨⟨k', l'⟩, hkl, rfl⟩ := Finset.mem_image.mp hy
        have hkl' : (k', l') ∈ C ×ˢ D := hkl
        rw [Finset.mem_product] at hkl'
        rw [OMA.e_val, OMA.e_val]
        exact h k' hkl'.1 l' hkl'.2

theorem OMA.complete_lt (A B C D : Cluster 5) (k l : Fin 5) (hk : k ∈ C) (hl : l ∈ D)
    (h : ∀ i ∈ A, ∀ j ∈ B, OMA.R i j < OMA.R k l) (hA : A.Nonempty) (hB : B.Nonempty) :
    link 1 OMA.P A B < link 1 OMA.P C D := by
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  have hAB : (distances OMA.P A B).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hi hj)⟩
  have hCD : (distances OMA.P C D).Nonempty :=
    ⟨_, Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl)⟩
  simp only [link, Matrix.cons_val, dif_pos hAB, dif_pos hCD]
  calc (distances OMA.P A B).max' hAB < euclid (OMA.P k) (OMA.P l) := by
        rw [Finset.max'_lt_iff]
        intro y hy
        obtain ⟨⟨i', j'⟩, hij, rfl⟩ := Finset.mem_image.mp hy
        have hij' : (i', j') ∈ A ×ˢ B := hij
        rw [Finset.mem_product] at hij'
        rw [OMA.e_val, OMA.e_val]
        exact h i' hij'.1 j' hij'.2
    _ ≤ (distances OMA.P C D).max' hCD :=
        Finset.le_max' (distances OMA.P C D) _ (Finset.mem_image_of_mem _ (Finset.mk_mem_product hk hl))

theorem OMA.mean_eq (A B : Cluster 5) :
    meanDist OMA.P A B = (∑ i ∈ A, ∑ j ∈ B, OMA.R i j) / ((A.card : ℝ) * B.card) := by
  simp only [meanDist, OMA.e_val]

theorem OMA.cent_lt (A B C D : Cluster 5)
    (h : ((center OMA.P A).1 - (center OMA.P B).1) ^ 2 + ((center OMA.P A).2 - (center OMA.P B).2) ^ 2 <
      ((center OMA.P C).1 - (center OMA.P D).1) ^ 2 + ((center OMA.P C).2 - (center OMA.P D).2) ^ 2) :
    link 3 OMA.P A B < link 3 OMA.P C D := by
  simp only [link, Matrix.cons_val]
  unfold euclid
  exact Real.sqrt_lt_sqrt (by positivity) h

def OMA.allTrees {n : ℕ} : ℕ → Family n → Finset (Family n)
  | 0, _ => {∅}
  | k + 1, active => if active.card ≤ 1 then {∅} else
      ((active ×ˢ active).filter (fun AB => AB.1 ≠ AB.2)).biUnion
        (fun AB => (OMA.allTrees k (merge active AB.1 AB.2)).image (insert (AB.1 ∪ AB.2)))

theorem OMA.merge_card {n : ℕ} {active : Family n} {A B : Cluster n} (hA : A ∈ active) (hB : B ∈ active)
    (hAB : A ≠ B) : (merge active A B).card + 1 ≤ active.card := by
  unfold merge
  have h1 : (active.erase A).card + 1 = active.card := Finset.card_erase_add_one hA
  have hB' : B ∈ active.erase A := Finset.mem_erase.mpr ⟨fun h => hAB h.symm, hB⟩
  have h2 : ((active.erase A).erase B).card + 1 = (active.erase A).card := Finset.card_erase_add_one hB'
  have h3 := Finset.card_insert_le (A ∪ B) ((active.erase A).erase B)
  omega

theorem OMA.mem_allTrees {n : ℕ} {score : Cluster n → Cluster n → ℝ} {active nodes : Family n}
    (h : Builds score active nodes) : ∀ k, active.card ≤ k + 1 → nodes ∈ OMA.allTrees k active := by
  induction h with
  | stop hc =>
    intro k _
    cases k with
    | zero => simp [OMA.allTrees]
    | succ k => simp [OMA.allTrees, hc]
  | @step active A B nodes hw rest ih =>
    intro k hk
    obtain ⟨hA, hB, hAB, -⟩ := hw
    have hm := OMA.merge_card hA hB hAB
    have h2 : 1 < active.card := Finset.one_lt_card.mpr ⟨A, hA, B, hB, hAB⟩
    cases k with
    | zero => omega
    | succ k =>
      simp only [OMA.allTrees]
      rw [if_neg (by omega)]
      apply Finset.mem_biUnion.mpr
      refine ⟨(A, B), ?_, ?_⟩
      · simp [hA, hB, hAB]
      · exact Finset.mem_image_of_mem _ (ih k (by omega))

theorem OMA.b0 : Builds (link 0 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 0) := by
  show Builds _ _ (insert ({2, 3} ∪ {0}) (insert ({4} ∪ {0, 2, 3}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {2, 3} {0} = {{1}, {4}, {0, 2, 3}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {2, 3} {0}) {4} {0, 2, 3} = {{1}, {0, 2, 3, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e0] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 3 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e1] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact OMA.single_lt _ _ _ _ 4 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 4 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.single_lt _ _ _ _ 4 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact OMA.single_lt _ _ _ _ 4 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e2] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne

theorem OMA.b1 : Builds (link 1 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 1) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {1}) (insert ({0, 4} ∪ {1, 2, 3}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {2, 3} {1} = {{0, 4}, {1, 2, 3}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e0] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact OMA.complete_lt _ _ _ _ 2 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 3 1 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 2 4 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 0 2 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
    · exact OMA.complete_lt _ _ _ _ 0 1 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact OMA.complete_lt _ _ _ _ 1 3 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 1 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
    · exact OMA.complete_lt _ _ _ _ 1 4 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 4 2 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact OMA.complete_lt _ _ _ _ 4 1 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e1] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact OMA.complete_lt _ _ _ _ 2 4 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
    · exact OMA.complete_lt _ _ _ _ 1 0 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 4 2 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact OMA.complete_lt _ _ _ _ 0 1 (by decide) (by decide) (by simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]; norm_num) (by decide) (by decide)
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e2] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne

theorem OMA.b2 : Builds (link 2 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 2) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({1} ∪ {0, 4}) (insert ({2, 3} ∪ {0, 1, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {1} {0, 4} = {{2, 3}, {0, 1, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e0] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e1] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e2] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne

theorem OMA.b3 : Builds (link 3 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 3) := by
  show Builds _ _ (insert ({0} ∪ {4}) (insert ({2, 3} ∪ {0, 4}) (insert ({1} ∪ {0, 2, 3, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {0} {4} = {{2, 3}, {1}, {0, 4}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {0} {4}) {2, 3} {0, 4} = {{1}, {0, 2, 3, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e0] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e1] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact absurd rfl hne
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · apply OMA.cent_lt; simp (disch := decide) only [center, Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e2] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne

theorem OMA.b4 : Builds (link 4 OMA.P) (merge (initial 5) {2} {3}) (OMA.T 4) := by
  show Builds _ _ (insert ({2, 3} ∪ {0}) (insert ({1} ∪ {4}) (insert ({0, 2, 3} ∪ {1, 4}) ∅)))
  have e0 : merge (initial 5) {2} {3} = {{2, 3}, {0}, {1}, {4}} := by decide
  have e1 : merge (merge (initial 5) {2} {3}) {2, 3} {0} = {{1}, {4}, {0, 2, 3}} := by decide
  have e2 : merge (merge (merge (initial 5) {2} {3}) {2, 3} {0}) {1} {4} = {{0, 2, 3}, {1, 4}} := by decide
  refine Builds.step ?_ (Builds.step ?_ (Builds.step ?_ (Builds.stop (by decide))))
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e0] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e1] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl | rfl <;> rcases hD with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · simp only [link, Matrix.cons_val, OMA.mean_eq]; simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton, Finset.card_insert_of_notMem, Finset.card_singleton]; norm_num
    · exact absurd rfl hne
  · unfold Wins
    refine ⟨by decide, by decide, by decide, ?_⟩
    intro C hC D hD hne hsp
    rw [e2] at hC hD
    simp only [Finset.mem_insert, Finset.mem_singleton] at hC hD
    rcases hC with rfl | rfl <;> rcases hD with rfl | rfl
    · exact absurd rfl hne
    · exact absurd (Or.inl ⟨rfl, rfl⟩) hsp
    · exact absurd (Or.inr ⟨rfl, rfl⟩) hsp
    · exact absurd rfl hne


theorem OMA.sep : Separates OMA.P := by
  refine ⟨?_, 2, 3, by decide, ?_, OMA.T, by decide, ?_⟩
  · intro i j h
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at h ⊢) <;>
      first | rfl | (exfalso; norm_num [Prod.ext_iff] at h)
  · intro i j hij hsp
    rw [OMA.e_val, OMA.e_val]
    fin_cases i <;> fin_cases j <;> (try simp only [Fin.reduceFinMk, Fin.zero_eta, Fin.mk_one, Fin.isValue] at hij hsp ⊢) <;>
      first | exact absurd rfl hij | exact absurd (Or.inl ⟨rfl, rfl⟩) hsp | exact absurd (Or.inr ⟨rfl, rfl⟩) hsp | norm_num
  · intro j
    fin_cases j
    · exact OMA.b0
    · exact OMA.b1
    · exact OMA.b2
    · exact OMA.b3
    · exact OMA.b4

theorem OMA.small (n : ℕ) (hn : n < 5) (p : Fin n → Point) : ¬ Separates p := by
  rintro ⟨-, a, b, hab, -, trees, hinj, hb⟩
  have key : ∀ a b : Fin n, a ≠ b → (merge (initial n) {a} {b}).card ≤ 4 ∧
      (OMA.allTrees 3 (merge (initial n) {a} {b})).card ≤ 3 := by
    interval_cases n <;> decide
  obtain ⟨k1, k2⟩ := key a b hab
  have hmem : ∀ j, trees j ∈ OMA.allTrees 3 (merge (initial n) {a} {b}) := fun j =>
    OMA.mem_allTrees (hb j) 3 (by omega)
  have hinj' : Function.Injective trees := fun x y h => hinj (by simp only [h])
  have hc := Finset.card_le_card_of_injOn trees (s := Finset.univ) (fun j _ => hmem j) hinj'.injOn
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  omega

theorem OMA.solution : type_of% @OMA.S_mo_159968.main := by
  constructor
  · show ∃ p : Fin 5 → Point, Separates p
    exact ⟨OMA.P, OMA.sep⟩
  · intro n hn
    obtain ⟨p, hp⟩ := hn
    by_contra h
    exact OMA.small n (by omega) p hp
