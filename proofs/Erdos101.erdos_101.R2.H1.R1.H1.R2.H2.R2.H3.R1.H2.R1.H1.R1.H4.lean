import OMAReductions.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1

/-! A four-point line carrying three colors contributes five pairs whose colors differ.
Orienting each pair by color counts it at most once across all chosen lines. -/

-- Credit: @BAIPIAOKER

open Finset
open scoped BigOperators

private theorem capUpper {A : Type*} [Fintype A] (c : A → Fin 3) :
    3 * ((Finset.univ : Finset (A × A)).filter (fun p => c p.1 < c p.2)).card ≤
      Fintype.card A ^ 2 := by
  classical
  let fiber (i : Fin 3) := (univ : Finset A).filter fun a => c a = i
  let pairs := (univ : Finset (Fin 3 × Fin 3)).filter fun p => p.1 < p.2
  have hp : pairs = {(0, 1), (0, 2), (1, 2)} := by decide
  have hf (p : Fin 3 × Fin 3) :
      ((univ : Finset (A × A)).filter (fun x => (c x.1, c x.2) = p)).card =
        (fiber p.1).card * (fiber p.2).card := by
    rw [← card_product]
    congr 1
    ext x
    simp [fiber, Prod.ext_iff]
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset (A × A)) pairs
    (fun x => (c x.1, c x.2))
  simp only [hf] at h
  have ht : Fintype.card A = (fiber 0).card + ((fiber 1).card + (fiber 2).card) := by
    have t := sum_card_fiberwise_eq_card_filter (univ : Finset A) (univ : Finset (Fin 3)) c
    simpa [fiber, Fin.sum_univ_succ] using t.symm
  have he : ((univ : Finset (A × A)).filter fun p => c p.1 < c p.2).card =
      (fiber 0).card * (fiber 1).card + ((fiber 0).card * (fiber 2).card +
        (fiber 1).card * (fiber 2).card) := by
    convert h.symm using 1
    · simp [pairs]
    · rw [hp]
      simp
  rw [ht, he]
  zify
  nlinarith [sq_nonneg (((fiber 0).card : ℤ) - (fiber 1).card),
    sq_nonneg (((fiber 1).card : ℤ) - (fiber 2).card),
    sq_nonneg (((fiber 2).card : ℤ) - (fiber 0).card)]

private theorem capLower {A E : Type*} [Fintype A] [Fintype E] (c : A → Fin 3)
    (v : E → Fin 4 → A) (hv : ∀ e, Function.Injective (v e))
    (hc : ∀ e, c (v e 0) = 0 ∧ c (v e 1) = 1 ∧ c (v e 2) = 2)
    (hu : ∀ (e f : E) (i j k l : Fin 4), v e i = v f k → v e j = v f l → i ≠ j → e = f) :
    5 * Fintype.card E ≤ ((Finset.univ : Finset (A × A)).filter (fun p => c p.1 < c p.2)).card := by
  classical
  let pairs (e : E) := (Finset.univ : Finset (Fin 4 × Fin 4)).filter
    (fun p => c (v e p.1) < c (v e p.2))
  have localCount (d : Fin 3) : ((Finset.univ : Finset (Fin 4 × Fin 4)).filter
      (fun p => ![(0 : Fin 3), 1, 2, d] p.1 < ![(0 : Fin 3), 1, 2, d] p.2)).card = 5 := by
    fin_cases d <;> decide
  have cardPairs (e : E) : (pairs e).card = 5 := by
    have h : (fun i => c (v e i)) = ![(0 : Fin 3), 1, 2, c (v e 3)] := by
      funext i
      fin_cases i
      · exact (hc e).1
      · exact (hc e).2.1
      · exact (hc e).2.2
      · rfl
    change ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p =>
      (fun i => c (v e i)) p.1 < (fun i => c (v e i)) p.2)).card = 5
    rw [h]
    exact localCount _
  let blocks : Finset (Σ _ : E, Fin 4 × Fin 4) := Finset.univ.sigma pairs
  let imagePair (q : Σ _ : E, Fin 4 × Fin 4) := (v q.1 q.2.1, v q.1 q.2.2)
  have edge {e : E} {i j : Fin 4} (h : (⟨e, (i, j)⟩ : Σ _ : E, Fin 4 × Fin 4) ∈ blocks) :
      c (v e i) < c (v e j) := (Finset.mem_filter.mp (Finset.mem_sigma.mp h).2).2
  calc
    5 * Fintype.card E = blocks.card := by simp [blocks, Finset.card_sigma, cardPairs, Nat.mul_comm]
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn imagePair
      · rintro ⟨e, i, j⟩ h
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, edge h⟩
      · rintro ⟨e, i, j⟩ he ⟨f, k, l⟩ _ h
        have hik : v e i = v f k := congrArg Prod.fst h
        have hjl : v e j = v f l := congrArg Prod.snd h
        have hne : i ≠ j := fun hij => (edge he).ne (congrArg (fun a => c (v e a)) hij)
        obtain rfl := hu e f i j k l hik hjl hne
        obtain rfl := hv e hik
        obtain rfl := hv e hjl
        rfl

open EuclideanGeometry
open scoped Classical

private theorem capFourInj {A : Type*} (a b c d : A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) :
    Function.Injective ![a,b,c,d] := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2_H2_R2_H3_R1_H2_R1_H1_R1.H4 := by
  classical
  intro S S1 S2 S3 T h12 h13 h23 hinj hgeo
  let L (e : T) := line[ℝ,(e.val.1 : ℝ²),(e.val.2.1 : ℝ²)]
  have hab (e : T) : e.val.1 ≠ e.val.2.1 := by
    intro he
    exact Finset.disjoint_left.mp h12 (hgeo _ e.property).1 (he ▸ (hgeo _ e.property).2.1)
  have hac (e : T) : e.val.1 ≠ e.val.2.2 := by
    intro he
    exact Finset.disjoint_left.mp h13 (hgeo _ e.property).1 (he ▸ (hgeo _ e.property).2.2.1)
  have hbc (e : T) : e.val.2.1 ≠ e.val.2.2 := by
    intro he
    exact Finset.disjoint_left.mp h23 (hgeo _ e.property).2.1 (he ▸ (hgeo _ e.property).2.2.1)
  have fourth (e : T) : ∃ w : S, (w : ℝ²) ∈ L e ∧
      w ≠ e.val.1 ∧ w ≠ e.val.2.1 ∧ w ≠ e.val.2.2 := by
    have nfour : ((L e : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4 := (hgeo _ e.property).2.2.2.1.2
    have small := Set.ncard_insert_le (e.val.1 : ℝ²)
      ({(e.val.2.1 : ℝ²), (e.val.2.2 : ℝ²)} : Set ℝ²)
    rw [Set.ncard_pair (Subtype.coe_ne_coe.mpr (hbc e))] at small
    obtain ⟨p, hp, hne⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard
      (show ({(e.val.1 : ℝ²), (e.val.2.1 : ℝ²), (e.val.2.2 : ℝ²)} : Set ℝ²).ncard <
        ((L e : Set ℝ²) ∩ (S : Set ℝ²)).ncard by omega)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    exact ⟨⟨p, hp.2⟩, hp.1, fun h => hne.1 (congrArg Subtype.val h),
      fun h => hne.2.1 (congrArg Subtype.val h), fun h => hne.2.2 (congrArg Subtype.val h)⟩
  choose w hw using fourth
  let v (e : T) : Fin 4 → S := ![e.val.1,e.val.2.1,e.val.2.2,w e]
  let c (p : S) : Fin 3 := if (p : ℝ²) ∈ S1 then 0 else if (p : ℝ²) ∈ S2 then 1 else 2
  have hv (e : T) : Function.Injective (v e) :=
    capFourInj _ _ _ _ (hab e) (hac e) (hbc e) (hw e).2.1 (hw e).2.2.1 (hw e).2.2.2
  have hc (e : T) : c (v e 0) = 0 ∧ c (v e 1) = 1 ∧ c (v e 2) = 2 := by
    obtain ⟨ha,hb,hz,_⟩ := hgeo _ e.property
    have hba : (e.val.2.1 : ℝ²) ∉ S1 := fun h => Finset.disjoint_left.mp h12 h hb
    have hza : (e.val.2.2 : ℝ²) ∉ S1 := fun h => Finset.disjoint_left.mp h13 h hz
    have hzb : (e.val.2.2 : ℝ²) ∉ S2 := fun h => Finset.disjoint_left.mp h23 h hz
    simp [v,c,ha,hb,hba,hza,hzb]
  have onLine (e : T) (i : Fin 4) : (v e i : ℝ²) ∈ L e := by
    fin_cases i
    · exact left_mem_affineSpan_pair ℝ _ _
    · exact right_mem_affineSpan_pair ℝ _ _
    · exact (hgeo _ e.property).2.2.2.2
    · exact (hw e).1
  have hu (e f : T) (i j k l : Fin 4) (hi : v e i = v f k) (hj : v e j = v f l) (hn : i ≠ j) : e=f := by
    have hdiff : (v e i : ℝ²) ≠ (v e j : ℝ²) := Subtype.coe_ne_coe.mpr fun eq => hn (hv e eq)
    have heq := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.line_eq_of_mem_of_ne
      (Subtype.coe_ne_coe.mpr (hab e)) hdiff (onLine e i) (onLine e j)
    have hfi : (v e i : ℝ²) ∈ L f := hi ▸ onLine f k
    have hfj : (v e j : ℝ²) ∈ L f := hj ▸ onLine f l
    have hfeq := OMA.R_Erdos101_erdos_101_R2_H1_R1_H1_R2.line_eq_of_mem_of_ne
      (Subtype.coe_ne_coe.mpr (hab f)) hdiff hfi hfj
    exact Subtype.ext (hinj e.property f.property (heq.symm.trans hfeq))
  have hlow := capLower c v hv hc hu
  have hhigh := capUpper c
  simp only [Fintype.card_coe] at hlow hhigh
  omega
