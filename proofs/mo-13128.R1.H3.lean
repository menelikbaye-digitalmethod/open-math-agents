import OMAReductions.R_mo_13128_R1
import Mathlib

namespace Mo13128H3

open OMA.S_mo_13128 Finset

private def natDist (a b : ℕ) : ℕ := (a - b) + (b - a)

private def listProdDist (x : ℕ) (v : List ℕ) (i : ℕ) : ℕ :=
  (List.range v.length).foldl (fun acc j =>
    if j = i then acc else acc * natDist x (v.getD j 0)) 1

private def totalProd (v : List ℕ) : ℕ :=
  (List.range v.length).foldl (fun acc i => acc * listProdDist (v.getD i 0) v i) 1

private def natMass (v : List ℕ) (M r : ℕ) : ℕ :=
  let P := totalProd v
  (List.range v.length).foldl (fun acc i =>
    if v.getD i 0 % M = r then acc + P / listProdDist (v.getD i 0) v i else acc) 0

private def checkValidBool (N : ℕ) (v : List ℕ) : Bool :=
  decide (v.length = N) &&
  decide (v.head? = some 0) &&
  (List.range v.length).all (fun i =>
    (List.range v.length).all (fun j =>
      if i < j then decide (v.getD i 0 < v.getD j 0) else true)) &&
  (List.range v.length).all (fun i => decide (v.getD i 0 % 2 = i % 2))

private def checkBalancedBool (v : List ℕ) (M : ℕ) : Bool :=
  decide (0 < M) &&
  (List.range M).all (fun r =>
    (List.range M).all (fun s => decide (natMass v M r = natMass v M s)))

private def checkBothBool (p : (ℕ × ℕ) × List ℕ) : Bool :=
  checkValidBool p.1.1 p.2 && checkBalancedBool p.2 p.1.2

private lemma foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc * f a) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.prod_cons]
    rw [ih, mul_assoc]

private lemma foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc a => acc + f a) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a l ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih, add_assoc]

private lemma list_range_map_prod (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.prod_append,
      List.prod_singleton, Finset.prod_range_succ, ih]

private lemma list_range_map_sum (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append,
      List.sum_singleton, Finset.sum_range_succ, ih]

private lemma natDist_cast (a b : ℕ) : (natDist a b : ℚ) = |(a : ℚ) - (b : ℚ)| := by
  unfold natDist
  rcases le_total a b with h | h
  · have h1 : a - b = 0 := Nat.sub_eq_zero_of_le h
    have hq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast h
    rw [h1, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hq)]
    ring
  · have h1 : b - a = 0 := Nat.sub_eq_zero_of_le h
    have hq : (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast h
    rw [h1, add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr hq)]

private lemma listProdDist_eq (v : List ℕ) (i : Fin v.length) :
    listProdDist (v.get i) v i.val =
      ∏ j ∈ Finset.univ.erase i, natDist (v.get i) (v.get j) := by
  unfold listProdDist
  have hfold : (List.range v.length).foldl
      (fun acc j => if j = i.val then acc else acc * natDist (v.get i) (v.getD j 0)) 1 =
      (List.range v.length).foldl
        (fun acc j => acc * (if j = i.val then 1 else natDist (v.get i) (v.getD j 0))) 1 := by
    congr 1; funext acc j; split_ifs <;> simp
  rw [hfold, foldl_mul_eq_prod, one_mul, list_range_map_prod]
  rw [← Fin.prod_univ_eq_prod_range (fun j => if j = i.val then 1 else natDist (v.get i) (v.getD j 0))]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [↓reduceIte, one_mul]
  apply Finset.prod_congr rfl
  intro j hj
  have hne : j.val ≠ i.val := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
  simp only [hne, ↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem j.isLt,
    Option.getD_some, List.get_eq_getElem]

private lemma listProdDist_pos (v : List ℕ) (hmono : StrictMono v.get) (i : Fin v.length) :
    0 < listProdDist (v.get i) v i.val := by
  rw [listProdDist_eq]
  apply Finset.prod_pos
  intro j hj
  have hne : j ≠ i := (Finset.mem_erase.mp hj).1
  have hvne : v.get i ≠ v.get j := fun h => hne (hmono.injective h.symm)
  unfold natDist
  omega

private lemma totalProd_eq (v : List ℕ) :
    totalProd v = ∏ i : Fin v.length, listProdDist (v.get i) v i.val := by
  unfold totalProd
  rw [foldl_mul_eq_prod, one_mul, list_range_map_prod]
  rw [← Fin.prod_univ_eq_prod_range (fun i => listProdDist (v.getD i 0) v i)]
  apply Finset.prod_congr rfl
  intro i _
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]

private lemma natMass_cast (v : List ℕ) (hmono : StrictMono v.get) (M r : ℕ) :
    (natMass v M r : ℚ) = (totalProd v : ℚ) * mass v M r := by
  unfold natMass
  have hfold : (List.range v.length).foldl
      (fun acc i => if v.getD i 0 % M = r then acc + totalProd v / listProdDist (v.getD i 0) v i else acc) 0 =
      (List.range v.length).foldl
        (fun acc i => acc + (if v.getD i 0 % M = r then totalProd v / listProdDist (v.getD i 0) v i else 0)) 0 := by
    congr 1; funext acc i; split_ifs <;> simp
  rw [hfold, foldl_add_eq_sum, zero_add, list_range_map_sum]
  rw [← Fin.sum_univ_eq_sum_range (fun i => if v.getD i 0 % M = r then totalProd v / listProdDist (v.getD i 0) v i else 0)]
  unfold mass
  rw [Finset.mul_sum, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hget : v.getD i.val 0 = v.get i := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]
  rw [hget]
  split_ifs
  · have hdvd : listProdDist (v.get i) v i.val ∣ totalProd v := by
      rw [totalProd_eq]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hpos : 0 < listProdDist (v.get i) v i.val := listProdDist_pos v hmono i
    have hcast_d : (listProdDist (v.get i) v i.val : ℚ) =
        ∏ j ∈ Finset.univ.erase i, |(v.get i : ℚ) - (v.get j : ℚ)| := by
      rw [listProdDist_eq, Nat.cast_prod]
      apply Finset.prod_congr rfl
      intro j _
      exact natDist_cast _ _
    have hdiv : ((totalProd v / listProdDist (v.get i) v i.val : ℕ) : ℚ) =
        (totalProd v : ℚ) / (listProdDist (v.get i) v i.val : ℚ) := by
      rw [Nat.cast_div hdvd (by exact_mod_cast hpos.ne')]
    rw [hdiv, hcast_d, div_eq_mul_inv]
    rfl
  · simp

private lemma checkValidBool_iff (N : ℕ) (v : List ℕ) :
    checkValidBool N v = true ↔ Valid N v := by
  unfold checkValidBool Valid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨⟨⟨hlen, hhead⟩, hmono⟩, hpar⟩
    refine ⟨hlen, hhead, ?_, ?_⟩
    · intro i j hij
      have h1 := hmono i.val i.isLt j.val j.isLt
      simp only [Fin.lt_def] at hij
      simp only [hij, ↓reduceIte, decide_eq_true_eq, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, Option.getD_some] at h1
      exact h1
    · intro i
      have h1 := hpar i.val i.isLt
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt] using h1
  · rintro ⟨hlen, hhead, hmono, hpar⟩
    refine ⟨⟨⟨hlen, hhead⟩, ?_⟩, ?_⟩
    · intro i hi j hj
      split_ifs with hij
      · simp only [decide_eq_true_eq, List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj, Option.getD_some]
        exact hmono (show (⟨i, hi⟩ : Fin v.length) < ⟨j, hj⟩ from hij)
      · rfl
    · intro i hi
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi] using hpar ⟨i, hi⟩

private lemma checkBalancedBool_iff (v : List ℕ) (hmono : StrictMono v.get) (M : ℕ) :
    checkBalancedBool v M = true ↔ OMA.S_mo_13128.Balanced v M := by
  unfold checkBalancedBool OMA.S_mo_13128.Balanced
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  have hPpos : (0 : ℚ) < (totalProd v : ℚ) := by
    rw [totalProd_eq, Nat.cast_prod]
    apply Finset.prod_pos
    intro i _
    exact_mod_cast listProdDist_pos v hmono i
  constructor
  · rintro ⟨hM, hbal⟩
    refine ⟨hM, fun r s => ?_⟩
    have hnat : natMass v M r.val = natMass v M s.val := hbal r.val r.isLt s.val s.isLt
    have hq : (natMass v M r.val : ℚ) = (natMass v M s.val : ℚ) := by exact_mod_cast hnat
    rw [natMass_cast v hmono, natMass_cast v hmono] at hq
    exact mul_left_cancel₀ hPpos.ne' hq
  · rintro ⟨hM, hbal⟩
    refine ⟨hM, fun r hr s hs => ?_⟩
    have hq : (natMass v M r : ℚ) = (natMass v M s : ℚ) := by
      rw [natMass_cast v hmono, natMass_cast v hmono, hbal ⟨r, hr⟩ ⟨s, hs⟩]
    exact_mod_cast hq

private lemma checkBothBool_iff (N M : ℕ) (v : List ℕ) :
    checkBothBool ((N, M), v) = true ↔ Valid N v ∧ OMA.S_mo_13128.Balanced v M := by
  unfold checkBothBool
  rw [Bool.and_eq_true, checkValidBool_iff]
  constructor
  · rintro ⟨hv, hb⟩
    exact ⟨hv, (checkBalancedBool_iff v hv.2.2.1 M).mp hb⟩
  · rintro ⟨hv, hb⟩
    exact ⟨hv, (checkBalancedBool_iff v hv.2.2.1 M).mpr hb⟩

/-! ### Primrec and Computable witness via `Partrec.rfind` -/

private lemma range_foldl_eq_natRec {α : Type*} (step : α → ℕ → α) (init : α) (n : ℕ) :
    (List.range n).foldl step init = Nat.rec init (fun k acc => step acc k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]

private lemma range_all_eq_natRec (p : ℕ → Bool) (n : ℕ) :
    (List.range n).all p = Nat.rec true (fun k acc => acc && p k) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.all_append, List.all_cons, List.all_nil, Bool.and_true, ih]

private lemma primrec_range_foldl {α β : Type*} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {init : α → β} {step : α → ℕ × β → β}
    (hn : Primrec n) (hinit : Primrec init) (hstep : Primrec₂ step) :
    Primrec (fun a => (List.range (n a)).foldl (fun acc k => step a (k, acc)) (init a)) := by
  have h := Primrec.nat_rec' hn hinit hstep
  exact h.of_eq (fun a => (range_foldl_eq_natRec (fun acc k => step a (k, acc)) (init a) (n a)).symm)

private lemma primrec_range_all {α : Type*} [Primcodable α]
    {n : α → ℕ} {p : α → ℕ → Bool}
    (hn : Primrec n) (hp : Primrec₂ p) :
    Primrec (fun a => (List.range (n a)).all (fun k => p a k)) := by
  have hstep : Primrec₂ (fun (a : α) (x : ℕ × Bool) => x.2 && p a x.1) :=
    Primrec.and.comp (Primrec.snd.comp Primrec.snd) (hp.comp Primrec.fst (Primrec.fst.comp Primrec.snd))
  have h := Primrec.nat_rec' hn (Primrec.const true) hstep
  exact h.of_eq (fun a => (range_all_eq_natRec (fun k => p a k) (n a)).symm)

private lemma primrec_getD : Primrec₂ (fun (v : List ℕ) (i : ℕ) => v.getD i 0) := by
  have h1 : Primrec₂ (fun (v : List ℕ) (i : ℕ) => v[i]?) := Primrec.list_getElem?
  have h2 : Primrec (fun o : Option ℕ => o.getD 0) :=
    (Primrec.option_casesOn Primrec.id (Primrec.const 0) Primrec₂.right).of_eq (fun o => by cases o <;> rfl)
  exact (h2.comp h1).of_eq (fun ⟨v, i⟩ => List.getD_eq_getElem?_getD.symm)

private lemma primrec_natDist : Primrec₂ natDist :=
  Primrec.nat_add.comp Primrec.nat_sub (Primrec.nat_sub.comp Primrec.snd Primrec.fst)

private lemma primrec_listProdDist :
    Primrec (fun p : (ℕ × List ℕ) × ℕ => listProdDist p.1.1 p.1.2 p.2) := by
  unfold listProdDist
  have hstep : Primrec₂ (fun (p : (ℕ × List ℕ) × ℕ) (x : ℕ × ℕ) =>
      if x.1 = p.2 then x.2 else x.2 * natDist p.1.1 (p.1.2.getD x.1 0)) := by
    have hcond : PrimrecPred (fun y : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => y.2.1 = y.1.2) :=
      Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun y : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) => y.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hmul : Primrec (fun y : ((ℕ × List ℕ) × ℕ) × (ℕ × ℕ) =>
        y.2.2 * natDist y.1.1.1 (y.1.1.2.getD y.2.1 0)) :=
      Primrec.nat_mul.comp hacc
        (primrec_natDist.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (primrec_getD.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd)))
    exact Primrec.ite hcond hacc hmul
  exact primrec_range_foldl (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.const 1) hstep

private lemma primrec_totalProd : Primrec totalProd := by
  unfold totalProd
  have hstep : Primrec₂ (fun (v : List ℕ) (x : ℕ × ℕ) =>
      x.2 * listProdDist (v.getD x.1 0) v x.1) := by
    have hacc : Primrec (fun y : List ℕ × (ℕ × ℕ) => y.2.2) := Primrec.snd.comp Primrec.snd
    have hpd : Primrec (fun y : List ℕ × (ℕ × ℕ) => listProdDist (y.1.getD y.2.1 0) y.1 y.2.1) :=
      primrec_listProdDist.comp
        (((primrec_getD.comp Primrec.fst (Primrec.fst.comp Primrec.snd)).pair Primrec.fst).pair
          (Primrec.fst.comp Primrec.snd))
    exact Primrec.nat_mul.comp hacc hpd
  exact primrec_range_foldl Primrec.list_length (Primrec.const 1) hstep

private lemma primrec_natMass :
    Primrec (fun p : (List ℕ × ℕ) × ℕ => natMass p.1.1 p.1.2 p.2) := by
  unfold natMass
  have hstep : Primrec₂ (fun (p : (List ℕ × ℕ) × ℕ) (x : ℕ × ℕ) =>
      if p.1.1.getD x.1 0 % p.1.2 = p.2 then x.2 + totalProd p.1.1 / listProdDist (p.1.1.getD x.1 0) p.1.1 x.1 else x.2) := by
    have hcond : PrimrecPred (fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        y.1.1.1.getD y.2.1 0 % y.1.1.2 = y.1.2) :=
      Primrec.eq.comp
        (Primrec.nat_mod.comp
          (primrec_getD.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        (Primrec.snd.comp Primrec.fst)
    have hacc : Primrec (fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) => y.2.2) :=
      Primrec.snd.comp Primrec.snd
    have hdiv : Primrec (fun y : ((List ℕ × ℕ) × ℕ) × (ℕ × ℕ) =>
        totalProd y.1.1.1 / listProdDist (y.1.1.1.getD y.2.1 0) y.1.1.1 y.2.1) :=
      Primrec.nat_div.comp
        (primrec_totalProd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
        (primrec_listProdDist.comp
          (((primrec_getD.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
              (Primrec.fst.comp Primrec.snd)).pair
            (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))).pair
            (Primrec.fst.comp Primrec.snd)))
    exact Primrec.ite hcond (Primrec.nat_add.comp hacc hdiv) hacc
  exact primrec_range_foldl (Primrec.list_length.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.const 0) hstep

private lemma primrec_checkValidBool : Primrec (fun p : ℕ × List ℕ => checkValidBool p.1 p.2) := by
  unfold checkValidBool
  have h1 : Primrec (fun p : ℕ × List ℕ => decide (p.2.length = p.1)) :=
    (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd) Primrec.fst).decide
  have h2 : Primrec (fun p : ℕ × List ℕ => decide (p.2.head? = some 0)) :=
    (Primrec.eq.comp (Primrec.list_head?.comp Primrec.snd) (Primrec.const (some 0))).decide
  have h3_inner : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) =>
      (List.range p.2.length).all (fun j =>
        if i < j then decide (p.2.getD i 0 < p.2.getD j 0) else true)) := by
    have hpred : Primrec₂ (fun (q : (ℕ × List ℕ) × ℕ) (j : ℕ) =>
        if q.2 < j then decide (q.1.2.getD q.2 0 < q.1.2.getD j 0) else true) := by
      have hlt : PrimrecPred (fun x : ((ℕ × List ℕ) × ℕ) × ℕ => x.1.2 < x.2) :=
        Primrec.nat_lt.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
      have hdec : Primrec (fun x : ((ℕ × List ℕ) × ℕ) × ℕ =>
          decide (x.1.1.2.getD x.1.2 0 < x.1.1.2.getD x.2 0)) :=
        (Primrec.nat_lt.comp
          (primrec_getD.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) (Primrec.snd.comp Primrec.fst))
          (primrec_getD.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)).decide
      exact Primrec.ite hlt hdec (Primrec.const true)
    exact primrec_range_all (Primrec.list_length.comp (Primrec.snd.comp Primrec.fst)) hpred
  have h3 : Primrec (fun p : ℕ × List ℕ =>
      (List.range p.2.length).all (fun i =>
        (List.range p.2.length).all (fun j =>
          if i < j then decide (p.2.getD i 0 < p.2.getD j 0) else true))) :=
    primrec_range_all (Primrec.list_length.comp Primrec.snd) h3_inner
  have h4 : Primrec (fun p : ℕ × List ℕ =>
      (List.range p.2.length).all (fun i => decide (p.2.getD i 0 % 2 = i % 2))) := by
    have hpred : Primrec₂ (fun (p : ℕ × List ℕ) (i : ℕ) => decide (p.2.getD i 0 % 2 = i % 2)) :=
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (primrec_getD.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 2))
        (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2))).decide
    exact primrec_range_all (Primrec.list_length.comp Primrec.snd) hpred
  exact Primrec.and.comp (Primrec.and.comp (Primrec.and.comp h1 h2) h3) h4

private lemma primrec_checkBalancedBool :
    Primrec (fun p : List ℕ × ℕ => checkBalancedBool p.1 p.2) := by
  unfold checkBalancedBool
  have h1 : Primrec (fun p : List ℕ × ℕ => decide (0 < p.2)) :=
    (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd).decide
  have h2_inner : Primrec₂ (fun (p : List ℕ × ℕ) (r : ℕ) =>
      (List.range p.2).all (fun s => decide (natMass p.1 p.2 r = natMass p.1 p.2 s))) := by
    have hpred : Primrec₂ (fun (q : (List ℕ × ℕ) × ℕ) (s : ℕ) =>
        decide (natMass q.1.1 q.1.2 q.2 = natMass q.1.1 q.1.2 s)) :=
      (Primrec.eq.comp
        (primrec_natMass.comp Primrec.fst)
        (primrec_natMass.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))).decide
    exact primrec_range_all (Primrec.snd.comp Primrec.fst) hpred
  have h2 : Primrec (fun p : List ℕ × ℕ =>
      (List.range p.2).all (fun r =>
        (List.range p.2).all (fun s => decide (natMass p.1 p.2 r = natMass p.1 p.2 s)))) :=
    primrec_range_all Primrec.snd h2_inner
  exact Primrec.and.comp h1 h2

private lemma primrec_checkBothBool : Primrec checkBothBool :=
  Primrec.and.comp
    (primrec_checkValidBool.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
    (primrec_checkBalancedBool.comp (Primrec.snd.pair (Primrec.snd.comp Primrec.fst)))

private def testOptRaw (p : (ℕ × ℕ) × ℕ) : Option (List ℕ) :=
  if p.1.1 = 0 then some []
  else match Encodable.decode (α := List ℕ) p.2 with
    | none => none
    | some v => if checkBothBool (p.1, v) = true then some v else none

private lemma primrec_testOptRaw : Primrec testOptRaw := by
  unfold testOptRaw
  have h0 : PrimrecPred (fun p : (ℕ × ℕ) × ℕ => p.1.1 = 0) :=
    Primrec.eq.comp (Primrec.fst.comp Primrec.fst) (Primrec.const 0)
  have hdec : Primrec (fun p : (ℕ × ℕ) × ℕ => Encodable.decode (α := List ℕ) p.2) :=
    Primrec.decode.comp Primrec.snd
  have hsome : Primrec₂ (fun (p : (ℕ × ℕ) × ℕ) (v : List ℕ) =>
      if checkBothBool (p.1, v) = true then some v else none) := by
    have hpred : PrimrecPred (fun q : ((ℕ × ℕ) × ℕ) × List ℕ => checkBothBool (q.1.1, q.2) = true) :=
      Primrec.eq.comp (primrec_checkBothBool.comp ((Primrec.fst.comp Primrec.fst).pair Primrec.snd))
        (Primrec.const true)
    exact Primrec.ite hpred (Primrec.option_some.comp Primrec.snd) (Primrec.const none)
  have hbranch := Primrec.option_casesOn hdec (Primrec.const (none : Option (List ℕ))) hsome
  exact (Primrec.ite h0 (Primrec.const (some ([] : List ℕ))) hbranch).of_eq (fun p => by
    dsimp [testOptRaw]
    split_ifs
    · rfl
    · cases Encodable.decode (α := List ℕ) p.2 <;> rfl)

theorem computable_witness (f : ℕ → ℕ) (hf : Computable f)
    (hfeas : ∀ N : ℕ, 0 < N → Feasible N (f N)) :
    ∃ spectra : ℕ → List ℕ, Computable spectra ∧
      ∀ N : ℕ, 0 < N → Valid N (spectra N) ∧ OMA.S_mo_13128.Balanced (spectra N) (f N) := by
  let testOpt : ℕ → ℕ → Option (List ℕ) := fun N k => testOptRaw ((N, f N), k)
  have htestOpt_comp : Computable₂ testOpt :=
    primrec_testOptRaw.to_comp.comp
      ((Computable.fst.pair (hf.comp Computable.fst)).pair Computable.snd)
  let search : ℕ →. List ℕ := fun N => Nat.rfindOpt (testOpt N)
  have hsearch_partrec : Partrec search := Partrec.rfindOpt htestOpt_comp
  have hsearch_dom : ∀ N, (search N).Dom := fun N => by
    rw [Nat.rfindOpt_dom]
    by_cases hN : N = 0
    · exact ⟨0, [], by simp [testOpt, testOptRaw, hN]⟩
    · obtain ⟨v, hv, hb⟩ := hfeas N (Nat.pos_of_ne_zero hN)
      refine ⟨Encodable.encode v, v, ?_⟩
      simp only [testOpt, testOptRaw, hN, ↓reduceIte, Encodable.encodek]
      rw [(checkBothBool_iff N (f N) v).mpr ⟨hv, hb⟩]
      simp
  let spectra : ℕ → List ℕ := fun N => (search N).get (hsearch_dom N)
  have hspectra_comp : Computable spectra :=
    hsearch_partrec.of_eq (fun N => by simp [spectra, Part.some_get])
  refine ⟨spectra, hspectra_comp, fun N hN => ?_⟩
  have hmem : spectra N ∈ search N := Part.get_mem (hsearch_dom N)
  obtain ⟨k, hk⟩ := Nat.rfindOpt_spec hmem
  have hne0 : N ≠ 0 := hN.ne'
  simp only [testOpt, testOptRaw, hne0, ↓reduceIte] at hk
  cases hdec : Encodable.decode (α := List ℕ) k with
  | none => rw [hdec] at hk; simp at hk
  | some v =>
    rw [hdec] at hk
    dsimp only at hk
    by_cases hchk : checkBothBool ((N, f N), v) = true
    · rw [if_pos hchk] at hk
      have hv : v = spectra N := Option.mem_some_iff.mp hk
      rw [← hv]
      exact (checkBothBool_iff N (f N) v).mp hchk
    · rw [if_neg hchk] at hk
      simp at hk

end Mo13128H3

theorem OMA.solution : OMA.R_mo_13128_R1.H3 :=
  Mo13128H3.computable_witness
