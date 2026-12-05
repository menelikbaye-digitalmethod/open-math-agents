import OMAReductions.R_Erdos101_erdos_101_R14_H2_R3

namespace OMA.P_Erdos101_erdos_101_R14_H2_R3_H1

open EuclideanGeometry
open scoped Classical Finset BigOperators

/-- Count colorings `f : S → Fin 4` sending 4 pairwise-distinct elements `a, b, c, d ∈ S` to `0, 1, 2, 3`. -/
private lemma card_colorings_fixed4 (S : Finset ℝ²) (a b c d : ℝ²)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (hab : a ≠ b) (hbc : b ≠ c) (hcd : c ≠ d) (hda : d ≠ a) (hac : a ≠ c) (hbd : b ≠ d) :
    256 * ((Finset.univ : Finset (S → Fin 4)).filter
      (fun f => f ⟨a, ha⟩ = 0 ∧ f ⟨b, hb⟩ = 1 ∧ f ⟨c, hc⟩ = 2 ∧ f ⟨d, hd⟩ = 3)).card =
    (Finset.univ : Finset (S → Fin 4)).card := by
  let P4 : Finset S := {⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩}
  let R : Finset S := Finset.univ \ P4
  have hP4_card : P4.card = 4 := by
    have h1 : (⟨a, ha⟩ : S) ∉ ({⟨b, hb⟩, ⟨c, hc⟩, ⟨d, hd⟩} : Finset S) := by
      simp [Subtype.ext_iff, hab, hac, hda.symm]
    have h2 : (⟨b, hb⟩ : S) ∉ ({⟨c, hc⟩, ⟨d, hd⟩} : Finset S) := by
      simp [Subtype.ext_iff, hbc, hbd]
    have h3 : (⟨c, hc⟩ : S) ∉ ({⟨d, hd⟩} : Finset S) := by
      simp [Subtype.ext_iff, hcd]
    dsimp only [P4]
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
        Finset.card_insert_of_notMem h3, Finset.card_singleton]
  have hR_card : R.card + 4 = S.card := by
    have h1 : R.card = S.card - 4 := by
      dsimp only [R]
      rw [Finset.card_sdiff, Finset.inter_univ, hP4_card, Finset.card_univ, Fintype.card_coe]
    have h4le : 4 ≤ S.card := by
      rw [← hP4_card]; exact (Finset.card_le_univ P4).trans_eq (Fintype.card_coe S)
    omega
  -- Biject good colorings with `R → Fin 4`!
  let Good := (Finset.univ : Finset (S → Fin 4)).filter
    (fun f => f ⟨a, ha⟩ = 0 ∧ f ⟨b, hb⟩ = 1 ∧ f ⟨c, hc⟩ = 2 ∧ f ⟨d, hd⟩ = 3)
  have hGood_card : Good.card = (Finset.univ : Finset (R → Fin 4)).card := by
    refine Finset.card_bij (fun f _ => fun x : R => f x.1) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro f1 hf1 f2 hf2 heq
      have h1 := (Finset.mem_filter.mp hf1).2
      have h2 := (Finset.mem_filter.mp hf2).2
      funext x
      by_cases hx : x ∈ P4
      · simp only [P4, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rw [h1.1, h2.1]
        · rw [h1.2.1, h2.2.1]
        · rw [h1.2.2.1, h2.2.2.1]
        · rw [h1.2.2.2, h2.2.2.2]
      · have hxR : x ∈ R := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩
        exact congrFun heq ⟨x, hxR⟩
    · intro g _
      let f : S → Fin 4 := fun x =>
        if x = ⟨a, ha⟩ then 0 else if x = ⟨b, hb⟩ then 1 else if x = ⟨c, hc⟩ then 2
        else if x = ⟨d, hd⟩ then 3 else if hx : x ∈ R then g ⟨x, hx⟩ else 0
      refine ⟨f, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_, ?_⟩
        · simp [f]
        · simp [f, Subtype.ext_iff, hab.symm]
        · simp [f, Subtype.ext_iff, hac.symm, hbc.symm]
        · simp [f, Subtype.ext_iff, hda, hbd.symm, hcd.symm]
      · funext ⟨x, hxR⟩
        have hxnot : x ∉ P4 := (Finset.mem_sdiff.mp hxR).2
        have hxa : x ≠ ⟨a, ha⟩ := fun h => hxnot (by simp [P4, h])
        have hxb : x ≠ ⟨b, hb⟩ := fun h => hxnot (by simp [P4, h])
        have hxc : x ≠ ⟨c, hc⟩ := fun h => hxnot (by simp [P4, h])
        have hxd : x ≠ ⟨d, hd⟩ := fun h => hxnot (by simp [P4, h])
        simp [f, hxa, hxb, hxc, hxd, hxR]
  rw [hGood_card, Finset.card_univ, Finset.card_univ, Fintype.card_fun, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, Fintype.card_coe]
  calc 256 * 4 ^ R.card = 4 ^ 4 * 4 ^ R.card := by norm_num
    _ = 4 ^ (R.card + 4) := by rw [← pow_add, add_comm]
    _ = 4 ^ S.card := by rw [hR_card]

private lemma prune_4partite (t : ℝ) :
    ∀ k : ℕ, ∀ (A B C D : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A.card + B.card + C.card + D.card = k →
      (∀ q ∈ Q, q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D) →
      ∃ (A' B' C' D' : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
        A' ⊆ A ∧ B' ⊆ B ∧ C' ⊆ C ∧ D' ⊆ D ∧ Q' ⊆ Q ∧
        (Q.card : ℝ) ≤ (Q'.card : ℝ) +
          ((A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) * t ∧
        (∀ q ∈ Q', q.1 ∈ A' ∧ q.2.1 ∈ B' ∧ q.2.2.1 ∈ C' ∧ q.2.2.2 ∈ D') ∧
        (∀ a ∈ A', t ≤ ((Q'.filter (fun q => q.1 = a)).card : ℝ)) ∧
        (∀ b ∈ B', t ≤ ((Q'.filter (fun q => q.2.1 = b)).card : ℝ)) ∧
        (∀ x ∈ C', t ≤ ((Q'.filter (fun q => q.2.2.1 = x)).card : ℝ)) ∧
        (∀ d ∈ D', t ≤ ((Q'.filter (fun q => q.2.2.2 = d)).card : ℝ)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A B C D Q hk hQ
    by_cases hA : ∀ a ∈ A, t ≤ ((Q.filter (fun q => q.1 = a)).card : ℝ)
    · by_cases hB : ∀ b ∈ B, t ≤ ((Q.filter (fun q => q.2.1 = b)).card : ℝ)
      · by_cases hC : ∀ x ∈ C, t ≤ ((Q.filter (fun q => q.2.2.1 = x)).card : ℝ)
        · by_cases hD : ∀ d ∈ D, t ≤ ((Q.filter (fun q => q.2.2.2 = d)).card : ℝ)
          · refine ⟨A, B, C, D, Q, Finset.Subset.refl _, Finset.Subset.refl _, Finset.Subset.refl _,
              Finset.Subset.refl _, Finset.Subset.refl _, ?_, hQ, hA, hB, hC, hD⟩; simp
          · have hex : ∃ d ∈ D, ((Q.filter (fun q => q.2.2.2 = d)).card : ℝ) < t := by
              by_contra hno; exact hD fun d hd => not_lt.mp fun hlt => hno ⟨d, hd, hlt⟩
            obtain ⟨d, hdD, hdeg⟩ := hex
            let D1 := D.erase d
            let Q1 := Q.filter (fun q => q.2.2.2 ≠ d)
            have hD1 : D1.card + 1 = D.card := by
              dsimp only [D1]; rw [Finset.card_erase_of_mem hdD]
              have := Finset.one_le_card.mpr ⟨d, hdD⟩; omega
            have hQ1 : ∀ q ∈ Q1, q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D1 := by
              intro q hq; obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
              have := hQ q hqQ; exact ⟨this.1, this.2.1, this.2.2.1, Finset.mem_erase.mpr ⟨hne, this.2.2.2⟩⟩
            obtain ⟨A', B', C', D', Q', sA, sB, sC, sD, sQ, hpr, hQ', gA, gB, gC, gD⟩ :=
              ih (A.card + B.card + C.card + D1.card) (by omega) A B C D1 Q1 rfl hQ1
            refine ⟨A', B', C', D', Q', sA, sB, sC, sD.trans (Finset.erase_subset _ _),
              sQ.trans (Finset.filter_subset _ _), ?_, hQ', gA, gB, gC, gD⟩
            have hsp : (Q.filter (fun q => q.2.2.2 = d)).card + Q1.card = Q.card :=
              Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => q.2.2.2 = d)
            have hspR : ((Q.filter (fun q => q.2.2.2 = d)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
              exact_mod_cast hsp
            have hle : A'.card + B'.card + C'.card + D'.card ≤ A.card + B.card + C.card + D1.card := by
              have := Finset.card_le_card sA; have := Finset.card_le_card sB
              have := Finset.card_le_card sC; have := Finset.card_le_card sD; omega
            have hdiff : ((A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) =
                ((A.card + B.card + C.card + D1.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) + 1 := by
              exact_mod_cast (show A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) =
                (A.card + B.card + C.card + D1.card - (A'.card + B'.card + C'.card + D'.card)) + 1 by omega)
            rw [hdiff]; linarith
        · have hex : ∃ x ∈ C, ((Q.filter (fun q => q.2.2.1 = x)).card : ℝ) < t := by
            by_contra hno; exact hC fun x hx => not_lt.mp fun hlt => hno ⟨x, hx, hlt⟩
          obtain ⟨x, hxC, hdeg⟩ := hex
          let C1 := C.erase x
          let Q1 := Q.filter (fun q => q.2.2.1 ≠ x)
          have hC1 : C1.card + 1 = C.card := by
            dsimp only [C1]; rw [Finset.card_erase_of_mem hxC]
            have := Finset.one_le_card.mpr ⟨x, hxC⟩; omega
          have hQ1 : ∀ q ∈ Q1, q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C1 ∧ q.2.2.2 ∈ D := by
            intro q hq; obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
            have := hQ q hqQ; exact ⟨this.1, this.2.1, Finset.mem_erase.mpr ⟨hne, this.2.2.1⟩, this.2.2.2⟩
          obtain ⟨A', B', C', D', Q', sA, sB, sC, sD, sQ, hpr, hQ', gA, gB, gC, gD⟩ :=
            ih (A.card + B.card + C1.card + D.card) (by omega) A B C1 D Q1 rfl hQ1
          refine ⟨A', B', C', D', Q', sA, sB, sC.trans (Finset.erase_subset _ _), sD,
            sQ.trans (Finset.filter_subset _ _), ?_, hQ', gA, gB, gC, gD⟩
          have hsp : (Q.filter (fun q => q.2.2.1 = x)).card + Q1.card = Q.card :=
            Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => q.2.2.1 = x)
          have hspR : ((Q.filter (fun q => q.2.2.1 = x)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
            exact_mod_cast hsp
          have hle : A'.card + B'.card + C'.card + D'.card ≤ A.card + B.card + C1.card + D.card := by
            have := Finset.card_le_card sA; have := Finset.card_le_card sB
            have := Finset.card_le_card sC; have := Finset.card_le_card sD; omega
          have hdiff : ((A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) =
              ((A.card + B.card + C1.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) =
              (A.card + B.card + C1.card + D.card - (A'.card + B'.card + C'.card + D'.card)) + 1 by omega)
          rw [hdiff]; linarith
      · have hex : ∃ b ∈ B, ((Q.filter (fun q => q.2.1 = b)).card : ℝ) < t := by
          by_contra hno; exact hB fun b hb => not_lt.mp fun hlt => hno ⟨b, hb, hlt⟩
        obtain ⟨b, hbB, hdeg⟩ := hex
        let B1 := B.erase b
        let Q1 := Q.filter (fun q => q.2.1 ≠ b)
        have hB1 : B1.card + 1 = B.card := by
          dsimp only [B1]; rw [Finset.card_erase_of_mem hbB]
          have := Finset.one_le_card.mpr ⟨b, hbB⟩; omega
        have hQ1 : ∀ q ∈ Q1, q.1 ∈ A ∧ q.2.1 ∈ B1 ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D := by
          intro q hq; obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
          have := hQ q hqQ; exact ⟨this.1, Finset.mem_erase.mpr ⟨hne, this.2.1⟩, this.2.2.1, this.2.2.2⟩
        obtain ⟨A', B', C', D', Q', sA, sB, sC, sD, sQ, hpr, hQ', gA, gB, gC, gD⟩ :=
          ih (A.card + B1.card + C.card + D.card) (by omega) A B1 C D Q1 rfl hQ1
        refine ⟨A', B', C', D', Q', sA, sB.trans (Finset.erase_subset _ _), sC, sD,
          sQ.trans (Finset.filter_subset _ _), ?_, hQ', gA, gB, gC, gD⟩
        have hsp : (Q.filter (fun q => q.2.1 = b)).card + Q1.card = Q.card :=
          Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => q.2.1 = b)
        have hspR : ((Q.filter (fun q => q.2.1 = b)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
          exact_mod_cast hsp
        have hle : A'.card + B'.card + C'.card + D'.card ≤ A.card + B1.card + C.card + D.card := by
          have := Finset.card_le_card sA; have := Finset.card_le_card sB
          have := Finset.card_le_card sC; have := Finset.card_le_card sD; omega
        have hdiff : ((A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) =
            ((A.card + B1.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) =
            (A.card + B1.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card)) + 1 by omega)
        rw [hdiff]; linarith
    · have hex : ∃ a ∈ A, ((Q.filter (fun q => q.1 = a)).card : ℝ) < t := by
        by_contra hno; exact hA fun a ha => not_lt.mp fun hlt => hno ⟨a, ha, hlt⟩
      obtain ⟨a, haA, hdeg⟩ := hex
      let A1 := A.erase a
      let Q1 := Q.filter (fun q => q.1 ≠ a)
      have hA1 : A1.card + 1 = A.card := by
        dsimp only [A1]; rw [Finset.card_erase_of_mem haA]
        have := Finset.one_le_card.mpr ⟨a, haA⟩; omega
      have hQ1 : ∀ q ∈ Q1, q.1 ∈ A1 ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D := by
        intro q hq; obtain ⟨hqQ, hne⟩ := Finset.mem_filter.mp hq
        have := hQ q hqQ; exact ⟨Finset.mem_erase.mpr ⟨hne, this.1⟩, this.2.1, this.2.2.1, this.2.2.2⟩
      obtain ⟨A', B', C', D', Q', sA, sB, sC, sD, sQ, hpr, hQ', gA, gB, gC, gD⟩ :=
        ih (A1.card + B.card + C.card + D.card) (by omega) A1 B C D Q1 rfl hQ1
      refine ⟨A', B', C', D', Q', sA.trans (Finset.erase_subset _ _), sB, sC, sD,
        sQ.trans (Finset.filter_subset _ _), ?_, hQ', gA, gB, gC, gD⟩
      have hsp : (Q.filter (fun q => q.1 = a)).card + Q1.card = Q.card :=
        Finset.card_filter_add_card_filter_not (s := Q) (p := fun q => q.1 = a)
      have hspR : ((Q.filter (fun q => q.1 = a)).card : ℝ) + (Q1.card : ℝ) = (Q.card : ℝ) := by
        exact_mod_cast hsp
      have hle : A'.card + B'.card + C'.card + D'.card ≤ A1.card + B.card + C.card + D.card := by
        have := Finset.card_le_card sA; have := Finset.card_le_card sB
        have := Finset.card_le_card sC; have := Finset.card_le_card sD; omega
      have hdiff : ((A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) =
          ((A1.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) : ℕ) : ℝ) + 1 := by
        exact_mod_cast (show A.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card) =
          (A1.card + B.card + C.card + D.card - (A'.card + B'.card + C'.card + D'.card)) + 1 by omega)
      rw [hdiff]; linarith

private theorem h1_86623 :
    ∀ c : ℝ, 0 < c → ∃ ρ : ℝ, 0 < ρ ∧
    ∀ (S : Finset ℝ²) (Q : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
    (∀ q ∈ Q,
      q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2.1 ∈ S ∧ q.2.2.2 ∈ S ∧
      q.1 ≠ q.2.1 ∧ q.2.1 ≠ q.2.2.1 ∧ q.2.2.1 ≠ q.2.2.2 ∧
      q.2.2.2 ≠ q.1 ∧ q.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2) →
    c * (S.card : ℝ) ^ 4 ≤ Q.card →
    ∃ (A B C D : Finset ℝ²) (Q' : Finset (ℝ² × ℝ² × ℝ² × ℝ²)),
      A ⊆ S ∧ B ⊆ S ∧ C ⊆ S ∧ D ⊆ S ∧ Q' ⊆ Q ∧
      Disjoint A B ∧ Disjoint A C ∧ Disjoint A D ∧
      Disjoint B C ∧ Disjoint B D ∧ Disjoint C D ∧
      ρ * (S.card : ℝ) ^ 4 ≤ Q'.card ∧
      (∀ q ∈ Q', q.1 ∈ A ∧ q.2.1 ∈ B ∧ q.2.2.1 ∈ C ∧ q.2.2.2 ∈ D) ∧
      (∀ a ∈ A, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.1 = a)).card) ∧
      (∀ b ∈ B, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.1 = b)).card) ∧
      (∀ x ∈ C, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.2.1 = x)).card) ∧
      (∀ d ∈ D, ρ * (S.card : ℝ) ^ 3 ≤ (Q'.filter (fun q => q.2.2.2 = d)).card) := by
  intro c hc
  refine ⟨c / 512, by positivity, ?_⟩
  intro S Q hQ hQcard
  -- Step 1: Average over all 4-colorings f : S → Fin 4!
  let colGood : (S → Fin 4) → Finset (ℝ² × ℝ² × ℝ² × ℝ²) := fun f =>
    Q.filter (fun q =>
      (∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧
      (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
      (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧
      (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3))
  let U : Finset (S → Fin 4) := Finset.univ
  have hsum : 256 * ∑ f ∈ U, (colGood f).card = U.card * Q.card := by
    have hswap : ∑ f ∈ U, (colGood f).card =
        ∑ q ∈ Q, (U.filter (fun f =>
          (∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧ (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
          (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧ (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3))).card := by
      have h1 : ∀ f ∈ U, (colGood f).card = ∑ q ∈ Q,
          if ((∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧ (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
              (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧ (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3)) then 1 else 0 :=
        fun f _ => by simp only [colGood, Finset.card_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => by rw [Finset.card_filter]
    rw [hswap, Finset.mul_sum]
    have heach : ∀ q ∈ Q,
        256 * (U.filter (fun f =>
          (∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧ (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
          (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧ (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3))).card = U.card := by
      intro q hq
      obtain ⟨h1, h2, h3, h4, h12, h23, h34, h41, h13, h24⟩ := hQ q hq
      have hfilt_eq : U.filter (fun f =>
          (∃ h : q.1 ∈ S, f ⟨q.1, h⟩ = 0) ∧ (∃ h : q.2.1 ∈ S, f ⟨q.2.1, h⟩ = 1) ∧
          (∃ h : q.2.2.1 ∈ S, f ⟨q.2.2.1, h⟩ = 2) ∧ (∃ h : q.2.2.2 ∈ S, f ⟨q.2.2.2, h⟩ = 3)) =
          U.filter (fun f => f ⟨q.1, h1⟩ = 0 ∧ f ⟨q.2.1, h2⟩ = 1 ∧ f ⟨q.2.2.1, h3⟩ = 2 ∧ f ⟨q.2.2.2, h4⟩ = 3) := by
        ext f; simp only [Finset.mem_filter]
        exact and_congr_right fun _ => by
          constructor
          · rintro ⟨⟨_, e1⟩, ⟨_, e2⟩, ⟨_, e3⟩, ⟨_, e4⟩⟩; exact ⟨e1, e2, e3, e4⟩
          · rintro ⟨e1, e2, e3, e4⟩; exact ⟨⟨h1, e1⟩, ⟨h2, e2⟩, ⟨h3, e3⟩, ⟨h4, e4⟩⟩
      rw [hfilt_eq]
      exact card_colorings_fixed4 S q.1 q.2.1 q.2.2.1 q.2.2.2 h1 h2 h3 h4 h12 h23 h34 h41 h13 h24
    rw [Finset.sum_congr rfl heach, Finset.sum_const, smul_eq_mul, mul_comm]
  have hUne : U.Nonempty := ⟨fun _ => 0, Finset.mem_univ _⟩
  obtain ⟨f0, _, hf0⟩ : ∃ f0 ∈ U, Q.card ≤ 256 * (colGood f0).card := by
    by_contra hall
    have hlt : ∀ f ∈ U, 256 * (colGood f).card < Q.card := fun f hf =>
      lt_of_not_ge fun hge => hall ⟨f, hf, hge⟩
    have hsum_lt : ∑ f ∈ U, 256 * (colGood f).card < ∑ _f ∈ U, Q.card :=
      Finset.sum_lt_sum_of_nonempty hUne hlt
    rw [← Finset.mul_sum, Finset.sum_const, smul_eq_mul, hsum] at hsum_lt
    omega
  let A0 := S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = 0)
  let B0 := S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = 1)
  let C0 := S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = 2)
  let D0 := S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = 3)
  let Q0 := colGood f0
  have hpart_disj : ∀ (i j : Fin 4), i ≠ j →
      Disjoint (S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = i))
        (S.filter (fun p => ∃ h : p ∈ S, f0 ⟨p, h⟩ = j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨_, h1, e1⟩ := Finset.mem_filter.mp hp1
    obtain ⟨_, h2, e2⟩ := Finset.mem_filter.mp hp2
    exact hij (e1.symm.trans e2)
  have hsum4 : A0.card + B0.card + C0.card + D0.card = S.card := by
    have hunion : A0 ∪ B0 ∪ C0 ∪ D0 = S := by
      ext p; simp only [A0, B0, C0, D0, Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      · intro hp
        match hc : f0 ⟨p, hp⟩ with
        | 0 => exact Or.inl (Or.inl (Or.inl ⟨hp, hp, hc⟩))
        | 1 => exact Or.inl (Or.inl (Or.inr ⟨hp, hp, hc⟩))
        | 2 => exact Or.inl (Or.inr ⟨hp, hp, hc⟩)
        | 3 => exact Or.inr ⟨hp, hp, hc⟩
    have dAB := hpart_disj 0 1 (by decide)
    have dAC := hpart_disj 0 2 (by decide)
    have dAD := hpart_disj 0 3 (by decide)
    have dBC := hpart_disj 1 2 (by decide)
    have dBD := hpart_disj 1 3 (by decide)
    have dCD := hpart_disj 2 3 (by decide)
    rw [← hunion, Finset.card_union_of_disjoint, Finset.card_union_of_disjoint,
        Finset.card_union_of_disjoint dAB]
    · exact Finset.disjoint_union_left.mpr ⟨dAC, dBC⟩
    · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨dAD, dBD⟩, dCD⟩
  have hQ0_mem : ∀ q ∈ Q0, q.1 ∈ A0 ∧ q.2.1 ∈ B0 ∧ q.2.2.1 ∈ C0 ∧ q.2.2.2 ∈ D0 := by
    intro q hq
    obtain ⟨hqQ, e1, e2, e3, e4⟩ := Finset.mem_filter.mp hq
    have hqS := hQ q hqQ
    exact ⟨Finset.mem_filter.mpr ⟨hqS.1, e1⟩, Finset.mem_filter.mpr ⟨hqS.2.1, e2⟩,
      Finset.mem_filter.mpr ⟨hqS.2.2.1, e3⟩, Finset.mem_filter.mpr ⟨hqS.2.2.2.1, e4⟩⟩
  -- Step 2: Prune vertices with degree < (c / 512) * |S|^3!
  set t : ℝ := (c / 512) * (S.card : ℝ) ^ 3
  have ht : 0 ≤ t := by positivity
  obtain ⟨A, B, C, D, Q', sA, sB, sC, sD, sQ, hprune, hQ'mem, gA, gB, gC, gD⟩ :=
    prune_4partite t (A0.card + B0.card + C0.card + D0.card) A0 B0 C0 D0 Q0 rfl hQ0_mem
  have hQ0_ge : (c / 256) * (S.card : ℝ) ^ 4 ≤ (Q0.card : ℝ) := by
    have hR : (Q.card : ℝ) ≤ 256 * (Q0.card : ℝ) := by exact_mod_cast hf0
    linarith
  have hdiff_le : ((A0.card + B0.card + C0.card + D0.card - (A.card + B.card + C.card + D.card) : ℕ) : ℝ) ≤
      (S.card : ℝ) := by
    exact_mod_cast (show A0.card + B0.card + C0.card + D0.card - (A.card + B.card + C.card + D.card) ≤ S.card by omega)
  have hmul : ((A0.card + B0.card + C0.card + D0.card - (A.card + B.card + C.card + D.card) : ℕ) : ℝ) * t ≤
      (S.card : ℝ) * t := mul_le_mul_of_nonneg_right hdiff_le ht
  have hSt : (S.card : ℝ) * t = (c / 512) * (S.card : ℝ) ^ 4 := by dsimp [t]; ring
  have hdisj_sub : ∀ {X Y X0 Y0 : Finset ℝ²}, X ⊆ X0 → Y ⊆ Y0 → Disjoint X0 Y0 → Disjoint X Y :=
    fun hX hY hD => Finset.disjoint_left.mpr fun p hpX hpY => Finset.disjoint_left.mp hD (hX hpX) (hY hpY)
  exact ⟨A, B, C, D, Q',
    sA.trans (Finset.filter_subset _ _), sB.trans (Finset.filter_subset _ _),
    sC.trans (Finset.filter_subset _ _), sD.trans (Finset.filter_subset _ _),
    sQ.trans (Finset.filter_subset _ _),
    hdisj_sub sA sB (hpart_disj 0 1 (by decide)),
    hdisj_sub sA sC (hpart_disj 0 2 (by decide)),
    hdisj_sub sA sD (hpart_disj 0 3 (by decide)),
    hdisj_sub sB sC (hpart_disj 1 2 (by decide)),
    hdisj_sub sB sD (hpart_disj 1 3 (by decide)),
    hdisj_sub sC sD (hpart_disj 2 3 (by decide)),
    by linarith, hQ'mem, gA, gB, gC, gD⟩

end OMA.P_Erdos101_erdos_101_R14_H2_R3_H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R14_H2_R3.H1 :=
  OMA.P_Erdos101_erdos_101_R14_H2_R3_H1.h1_86623
