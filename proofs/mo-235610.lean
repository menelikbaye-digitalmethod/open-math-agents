import OMAStatements.S_mo_235610
import Mathlib

namespace OMA.S_mo_235610
open Finset
open scoped BigOperators

private def pos {d} (v w : Fin d → Fin 3) := (nz v).filter fun i => w i = v i
private def neg {d} (v w : Fin d → Fin 3) := (nz v \ pos v w).filter fun i => w i ≠ 1
private def out {d} (v w : Fin d → Fin 3) := (univ \ nz v).filter fun i => w i ≠ 1
private def flip (x : Fin 3) : Fin 3 := if x = 0 then 2 else 0

private lemma flip_ne (x : Fin 3) : flip x ≠ 1 := by fin_cases x <;> decide
private lemma flip_diff (x : Fin 3) : flip x ≠ x := by fin_cases x <;> decide
private lemma flip_unique (x y : Fin 3) (hx : x ≠ 1) (hy : y ≠ 1) (h : y ≠ x) :
    flip x = y := by fin_cases x <;> fin_cases y <;> simp_all [flip] <;> decide

private lemma parts {d} (v w : Fin d → Fin 3) :
    (nz w).card = (pos v w).card + (neg v w).card + (out v w).card := by
  have e : nz w = (pos v w ∪ neg v w) ∪ out v w := by
    ext i
    simp only [nz, pos, neg, out, mem_union, mem_filter, mem_sdiff, mem_univ, true_and]
    have H : w i = v i → v i ≠ 1 → w i ≠ 1 := fun e h => e ▸ h
    tauto
  have h : Disjoint (pos v w) (neg v w) := by
    rw [Finset.disjoint_left]
    intro i A B
    exact (mem_sdiff.mp (mem_filter.mp B).1).2 A
  have h' : Disjoint (pos v w ∪ neg v w) (out v w) := by
    rw [Finset.disjoint_left]
    intro i A B
    apply (mem_sdiff.mp (mem_filter.mp B).1).2
    rcases mem_union.mp A with A|A
    · exact (mem_filter.mp A).1
    · exact (mem_sdiff.mp (mem_filter.mp A).1).1
  rw [e,card_union_of_disjoint h',card_union_of_disjoint h]

private lemma dot {d} (v w : Fin d → Fin 3) :
    ∑ i, signed (v i) * signed (w i) = ((pos v w).card : ℤ) - (neg v w).card := by
  have H (i : Fin d) : signed (v i) * signed (w i) =
      (if i ∈ pos v w then (1 : ℤ) else 0) - (if i ∈ neg v w then 1 else 0) := by
    simp only [pos, neg, nz, mem_filter, mem_univ, true_and, mem_sdiff]
    generalize v i = x
    generalize w i = y
    fin_cases x <;> fin_cases y <;> decide
  simp_rw [H, sum_sub_distrib, sum_boole, filter_mem_eq_inter, univ_inter]

private abbrev Pick {d} (U : Finset (Fin d)) (k : ℕ) := ↥(U.powersetCard k)
private abbrev Data {d} (U : Finset (Fin d)) (a b c : ℕ) :=
  Σ A : Pick U a, Σ B : Pick (U \ A.val) b, Σ C : Pick (univ \ U) c, (↥C.val → Fin 2)

private lemma pickSubset {d k} {U : Finset (Fin d)} (A : Pick U k) : A.val ⊆ U :=
  (mem_powersetCard.mp A.property).1
private lemma pickCard {d k} {U : Finset (Fin d)} (A : Pick U k) : A.val.card = k :=
  (mem_powersetCard.mp A.property).2

private noncomputable def assemble {d a b c} {v : Fin d → Fin 3}
    (r : Data (nz v) a b c) (i : Fin d) : Fin 3 :=
  if i ∈ r.1.val then v i else if i ∈ r.2.1.val then flip (v i)
  else if h : i ∈ r.2.2.1.val then (if r.2.2.2 ⟨i,h⟩ = 0 then 0 else 2) else 1

private lemma assemble_spec {d a b c} {v : Fin d → Fin 3} (r : Data (nz v) a b c) :
    pos v (assemble r) = r.1.val ∧ neg v (assemble r) = r.2.1.val ∧
      out v (assemble r) = r.2.2.1.val := by
  have ha := pickSubset r.1
  have hb := pickSubset r.2.1
  have hc := pickSubset r.2.2.1
  have p : pos v (assemble r) = r.1.val := by
    ext i
    simp only [pos, mem_filter]
    by_cases h : i ∈ r.1.val
    · simp [h, assemble, ha h]
    · by_cases k : i ∈ r.2.1.val
      · simp [assemble,h,k,flip_diff]
      · by_cases n : i ∈ r.2.2.1.val
        · exact iff_of_false (fun H => (mem_sdiff.mp (hc n)).2 H.1) h
        · simp only [assemble,h,k,if_false,dif_neg n,iff_false]
          intro H
          exact (by simpa [nz] using H.1 : v i ≠ 1) H.2.symm
  refine ⟨p,?_,?_⟩
  · ext i
    simp only [neg,p,mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hu,ha'⟩,hw⟩
      by_contra hb'
      have hc' : i ∉ r.2.2.1.val := fun h => (mem_sdiff.mp (hc h)).2 hu
      exact hw (by simp [assemble,ha',hb',hc'])
    · intro h
      have H := mem_sdiff.mp (hb h)
      exact ⟨H, by simp [assemble,H.2,h,flip_ne]⟩
  · ext i
    simp only [out,mem_filter,mem_sdiff,mem_univ,true_and]
    have ha' (h : i ∉ nz v) : i ∉ r.1.val := fun q => h (ha q)
    have hb' (h : i ∉ nz v) : i ∉ r.2.1.val := fun q => h (mem_sdiff.mp (hb q)).1
    constructor
    · rintro ⟨hu,hw⟩
      by_contra h
      exact hw (by simp [assemble,ha' hu,hb' hu,h])
    · intro h
      have hu := (mem_sdiff.mp (hc h)).2
      refine ⟨hu,?_⟩
      simp only [assemble,ha' hu,hb' hu,if_false,dif_pos h]
      split <;> decide

private def decode {d a b c} (v w : Fin d → Fin 3)
    (A : (pos v w).card = a) (B : (neg v w).card = b) (C : (out v w).card = c) :
    Data (nz v) a b c :=
  ⟨⟨pos v w, mem_powersetCard.mpr ⟨filter_subset _ _,A⟩⟩,
    ⟨neg v w, mem_powersetCard.mpr ⟨filter_subset _ _,B⟩⟩,
    ⟨out v w, mem_powersetCard.mpr ⟨filter_subset _ _,C⟩⟩,
    fun i => if w i = 0 then 0 else 1⟩

private lemma assemble_decode {d a b c} (v w : Fin d → Fin 3)
    (A : (pos v w).card = a) (B : (neg v w).card = b) (C : (out v w).card = c) :
    assemble (decode v w A B C) = w := by
  funext i
  simp only [assemble,decode]
  by_cases a : i ∈ pos v w
  · simpa [a] using (mem_filter.mp a).2.symm
  · by_cases b : i ∈ neg v w
    · simp only [a,b,if_false,if_true]
      exact flip_unique _ _ (by simpa [nz] using (mem_sdiff.mp (mem_filter.mp b).1).1)
        (mem_filter.mp b).2 (fun H => a (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp b).1).1,H⟩))
    · by_cases c : i ∈ out v w
      · have hw := (mem_filter.mp c).2
        simp only [a,b,if_false]
        change (if h : i ∈ (decode v w A B C).2.2.1.val then
          (if (if w i = 0 then (0 : Fin 2) else 1) = 0 then (0 : Fin 3) else 2) else 1) = w i
        rw [dif_pos (show i ∈ (decode v w A B C).2.2.1.val from c)]
        change (if (if w i = 0 then (0 : Fin 2) else 1) = 0 then (0 : Fin 3) else 2) = w i
        have H : ∀ x : Fin 3, x ≠ 1 → (if (if x = 0 then (0 : Fin 2) else 1) = 0 then (0 : Fin 3) else 2) = x := by decide
        exact H _ hw
      · have H : w i = 1 := by
          by_contra h
          by_cases q : i ∈ nz v
          · exact b (mem_filter.mpr ⟨mem_sdiff.mpr ⟨q,a⟩,h⟩)
          · exact c (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,q⟩,h⟩)
        simp [a,b,c,H]

private lemma assemble_inj {d a b c} {v : Fin d → Fin 3} :
    Function.Injective (assemble : Data (nz v) a b c → _) := by
  rintro ⟨A,B,C,f⟩ ⟨A',B',C',g⟩ h
  obtain ⟨h1,h2,h3⟩ := assemble_spec (v := v) (r := (⟨A,B,C,f⟩ : Data (nz v) a b c))
  obtain ⟨h1',h2',h3'⟩ := assemble_spec (v := v) (r := (⟨A',B',C',g⟩ : Data (nz v) a b c))
  rw [h] at h1 h2 h3
  have eA : A = A' := Subtype.ext (h1.symm.trans h1')
  subst A'
  have eB : B = B' := Subtype.ext (h2.symm.trans h2')
  subst B'
  have eC : C = C' := Subtype.ext (h3.symm.trans h3')
  subst C'
  suffices E : f = g by rw [E]
  funext i
  have hu := (mem_sdiff.mp (pickSubset C i.property)).2
  have ha : i.val ∉ A.val := fun q => hu (pickSubset A q)
  have hb : i.val ∉ B.val := fun q => hu (mem_sdiff.mp (pickSubset B q)).1
  have E := congrFun h i.val
  simp only [assemble,ha,hb,if_false,dif_pos i.property] at E
  change (if f i = 0 then (0 : Fin 3) else 2) = (if g i = 0 then 0 else 2) at E
  have H : Function.Injective (fun x : Fin 2 => if x = 0 then (0 : Fin 3) else 2) := by decide
  exact H E

private lemma data_card {d a b c} (U : Finset (Fin d)) :
    Fintype.card (Data U a b c) =
      U.card.choose a * (U.card-a).choose b * (d-U.card).choose c * 2^c := by
  unfold Data
  rw [Fintype.card_sigma]
  have HC : (univ \ U).card = d-U.card := by simp [card_sdiff_of_subset (subset_univ U)]
  trans ∑ A : Pick U a, (U.card-a).choose b * ((d-U.card).choose c * 2^c)
  · apply sum_congr rfl
    intro A _
    rw [Fintype.card_sigma]
    have HB : (U \ A.val).card = U.card-a := by rw [card_sdiff_of_subset (pickSubset A), pickCard A]
    trans ∑ _ : Pick (U \ A.val) b, ((d-U.card).choose c * 2^c)
    · apply sum_congr rfl
      intro B _
      rw [Fintype.card_sigma]
      simp [Fintype.card_fun, pickCard, card_powersetCard, HC, mul_comm]
    · simp [card_powersetCard, HB, mul_comm]
  · simp [card_powersetCard, mul_assoc, mul_left_comm, mul_comm]

private lemma fiber_card {d s k a b} (v : Fin d → Fin 3) (hs : (nz v).card = s)
    (ha : a ≤ s) (hb : b ≤ s-a) :
    ((univ : Finset (Fin d → Fin 3)).filter (fun w => ((nz w).card = s ∧
      (∑ i, signed (v i) * signed (w i)).natAbs = k) ∧ (pos v w).card = a ∧ (neg v w).card = b)).card =
    if ((a : ℤ)-b).natAbs = k then
      s.choose a * (s-a).choose b * (d-s).choose (s-a-b) * 2^(s-a-b) else 0 := by
  classical
  let c := s-a-b
  by_cases hk : ((a : ℤ)-b).natAbs = k
  · rw [if_pos hk, ← Fintype.card_coe]
    let f : Data (nz v) a b c → ↥((univ : Finset (Fin d → Fin 3)).filter (fun w =>
        ((nz w).card = s ∧ (∑ i, signed (v i) * signed (w i)).natAbs = k) ∧
          (pos v w).card = a ∧ (neg v w).card = b)) := fun r => ⟨assemble r, by
      obtain ⟨H1,H2,H3⟩ := assemble_spec r
      have W : (nz (assemble r)).card = s := by
        rw [parts v (assemble r),H1,H2,H3,pickCard,pickCard,pickCard]
        dsimp [c]
        omega
      simp only [mem_filter,mem_univ,true_and,dot,H1,H2,pickCard,hk,W]⟩
    have fi : Function.Injective f := fun r t h => assemble_inj (congrArg Subtype.val h)
    have fs : Function.Surjective f := by
      intro w
      have P := w.property
      simp only [mem_filter,mem_univ,true_and] at P
      obtain ⟨⟨W,_⟩,A,B⟩ := P
      have C : (out v w.val).card = c := by
        have e := parts v w.val
        dsimp [c]
        omega
      exact ⟨decode v w.val A B C, Subtype.ext (assemble_decode v w.val A B C)⟩
    rw [← Fintype.card_congr (Equiv.ofBijective f ⟨fi,fs⟩),data_card,hs]
  · rw [if_neg hk,card_eq_zero]
    apply eq_empty_iff_forall_notMem.mpr
    intro w hw
    simp only [mem_filter,mem_univ,true_and] at hw
    exact hk (by simpa only [dot,hw.2.1,hw.2.2] using hw.1.2)

end OMA.S_mo_235610

open OMA.S_mo_235610 Finset

theorem OMA.solution : type_of% @OMA.S_mo_235610.main := by
  classical
  intro d s k v hs
  unfold M
  rw [card_eq_sum_card_fiberwise (f := fun w => (pos v w).card) (t := range (s+1))]
  · apply sum_congr rfl
    intro a ha
    have HA : a ≤ s := by simpa [mem_range, Nat.lt_succ_iff] using ha
    rw [card_eq_sum_card_fiberwise (f := fun w => (neg v w).card) (t := range (s-a+1))]
    · apply sum_congr rfl
      intro b hb
      have HB : b ≤ s-a := by simpa [mem_range,Nat.lt_succ_iff] using hb
      rw [filter_filter]
      convert fiber_card v hs HA HB using 2
      ext w
      simp only [mem_filter]
      tauto
    · intro w hw
      have W : ((nz w).card = s ∧ (∑ i, signed (v i) * signed (w i)).natAbs = k) ∧
          (pos v w).card = a := by simpa using hw
      obtain ⟨⟨W,_⟩,A⟩ := W
      simp only [mem_coe,mem_range]
      have H := parts v w
      omega
  · intro w hw
    simp only [coe_filter,coe_univ,Set.mem_setOf_eq,Set.mem_univ,true_and] at hw
    simp only [mem_coe,mem_range]
    have H := parts v w
    omega
