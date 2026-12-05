import OMAStatements.S_oeis_a249713
import Mathlib

namespace OMA.Ties249713
open OMA.S_oeis_a249713 Finset PowerSeries

private def lower {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i < v)
private def upto {W : ℕ} (y : Fin W → ℕ) (v : ℕ) := univ.filter (fun i => y i ≤ v)
private def cross {W : ℕ} (y : Fin W → ℕ) (k v : ℕ) := (lower y v).card < k ∧ k < (upto y v).card

/-- A tie at the cut means fewer than k entries are strictly below v and more than k are at most v. -/
private theorem q33 {W k v : ℕ} (y : Fin W → ℕ) :
    (∃ S : Finset (Fin W), S.card = k ∧ (∀ i ∈ S, y i ≤ v) ∧ (∃ i ∈ S, y i = v) ∧
      (∀ i ∉ S, v ≤ y i) ∧ (∃ i ∉ S, y i = v)) ↔ cross y k v := by
  have il (i) : i ∈ lower y v ↔ y i < v := by simp [lower]
  have iu (i) : i ∈ upto y v ↔ y i ≤ v := by simp [upto]
  constructor
  · rintro ⟨S,hS,hlo,⟨i,hi,ei⟩,hhi,⟨j,hj,ej⟩⟩
    have hls : lower y v ⊆ S := by
      intro a ha
      by_contra hn
      exact ((il a).mp ha).not_ge (hhi a hn)
    have hsu : S ⊆ upto y v := fun a ha => (iu a).mpr (hlo a ha)
    rw [← hS]
    refine ⟨card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hls,?_⟩),
      card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsu,?_⟩)⟩
    · intro e
      have hh := (il i).mp (e.symm ▸ hi)
      omega
    · intro e
      exact hj (e.symm ▸ (iu j).mpr ej.le)
  · rintro ⟨hl,hu⟩
    have sub : lower y v ⊆ upto y v := fun i hi => (iu i).mpr ((il i).mp hi).le
    obtain ⟨S,hls,hsu,hs⟩ := exists_subsuperset_card_eq sub hl.le hu.le
    have lo : ∃ i ∈ S, i ∉ lower y v := by
      by_contra! h
      have := card_le_card (show S ⊆ lower y v from h)
      omega
    have hi : ∃ j ∈ upto y v, j ∉ S := by
      by_contra! h
      have := card_le_card (show upto y v ⊆ S from h)
      omega
    obtain ⟨i,hi',hni⟩ := lo
    obtain ⟨j,hj,hnj⟩ := hi
    refine ⟨S,hs,fun a ha => (iu a).mp (hsu ha),⟨i,hi',?_⟩,?_,⟨j,hnj,?_⟩⟩
    · exact le_antisymm ((iu i).mp (hsu hi')) (le_of_not_gt (fun h => hni ((il i).mpr h)))
    · intro a ha
      exact le_of_not_gt (fun h => ha (hls ((il a).mpr h)))
    · exact le_antisymm ((iu j).mp hj) (le_of_not_gt (fun h => hnj (hls ((il j).mpr h))))

private def win {W : ℕ} (f : ℕ → ℕ) (i : ℕ) (t : Fin W) := f (i+t.val)
private theorem q15 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (lower y v).card = ∑ t : Fin W, if y t < v then 1 else 0 := by simp [lower]
private theorem q23 {W : ℕ} (y : Fin W → ℕ) (v : ℕ) :
    (upto y v).card = ∑ t : Fin W, if y t ≤ v then 1 else 0 := by simp [upto]

/-- Sliding the window loses at most one of the entries counted at the lower threshold. -/
private theorem q9 (f : ℕ → ℕ) (i d v w : ℕ) (h : v < w) :
    (upto (win (W:=d+1) f i) v).card ≤ (lower (win (W:=d+1) f (i+1)) w).card + 1 ∧
    (upto (win (W:=d+1) f (i+1)) v).card ≤ (lower (win (W:=d+1) f i) w).card + 1 := by
  have shared : (∑ j : Fin d, if f (i+1+j.val) ≤ v then 1 else 0) ≤
      ∑ j : Fin d, if f (i+1+j.val) < w then 1 else 0 := by
    apply sum_le_sum
    intro j _
    split <;> split <;> omega
  have ind (p : Prop) [Decidable p] : (if p then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
  simp only [q23,q15]
  constructor
  · rw [Fin.sum_univ_succ,Fin.sum_univ_castSucc]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add (ind (f i ≤ v)) shared
    exact hh.trans (by omega)
  · rw [Fin.sum_univ_castSucc,Fin.sum_univ_succ]
    simp only [win,Fin.val_succ,Fin.val_castSucc,Fin.val_zero,Nat.add_zero,
      Nat.succ_add,Nat.add_succ] at shared ⊢
    have hh := Nat.add_le_add shared (ind (f (i+(Fin.last d).val).succ ≤ v))
    exact hh.trans (Nat.succ_le_succ (Nat.le_add_left _ _))

private theorem q34 {f : ℕ → ℕ} {i d k v w : ℕ}
    (hv : cross (win (W:=d+1) f i) k v) (hw : cross (win (W:=d+1) f (i+1)) k w) :
    v=w := by
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := (q9 f i d v w h).1; omega
  · exact h
  · have := (q9 f i d w v h).2; omega

private theorem q16 {W : ℕ} {y : Fin W → ℕ} {k v w : ℕ}
    (hv : cross y k v) (hw : cross y k w) : v=w := by
  have cmp (a b : ℕ) (h : a < b) : (upto y a).card ≤ (lower y b).card :=
    card_le_card (by
      intro i hi
      have hy : y i ≤ a := by simpa [upto] using hi
      simpa [lower] using (hy.trans_lt h))
  unfold cross at hv hw
  rcases lt_trichotomy v w with h | h | h
  · have := cmp _ _ h; omega
  · exact h
  · have := cmp _ _ h; omega


private abbrev Word (n : ℕ) := Fin 10 → Fin (n+1)
private abbrev Tag := Fin 3
private def tag (v x : ℕ) : Tag := if x < v then 0 else if x = v then 1 else 2
private def q10 {n : ℕ} (v : Fin (n+1)) (x : Word n) : Fin 10 → Tag :=
  fun i => tag v.val (x i).val

private def q24 (c : Fin 10 → Tag) (i : Fin 7) : Prop :=
  let y (t : Fin 4) := c ⟨i.val+t.val,by omega⟩
  (∑ t, if y t = 0 then 1 else 0 : ℕ) < 2 ∧ 2 < (∑ t, if y t ≠ 2 then 1 else 0 : ℕ)

private def q4 (c : Fin 10 → Tag) := ∀ i, q24 c i
private instance (c : Fin 10 → Tag) : Decidable (q4 c) := by unfold q4 q24; infer_instance

private theorem q17 {n : ℕ} (v : Fin (n+1)) (x : Word n) (i : Fin 7) :
    q24 (q10 v x) i ↔ cross (win (W:=4) (get x) i.val) 2 v.val := by
  have hzero (a : ℕ) : tag v.val a = 0 ↔ a < v.val := by
    unfold tag; split <;> (try split) <;> simp_all
  have htwo (a : ℕ) : tag v.val a ≠ 2 ↔ a ≤ v.val := by
    unfold tag; split <;> simp_all <;> omega
  have bound (t : Fin 4) : i.val+t.val < 10 := by omega
  simp only [q24,q10,cross,q15,q23,win,hzero,htwo,OMA.S_oeis_a249713.get,
    dif_pos (bound _)]

private theorem q32 {n : ℕ} (x : Word n) :
    good x = true ↔ ∀ i : Fin 7, ∃ v : Fin (n+1), cross (win (W:=4) (get x) i.val) 2 v.val := by
  simp only [good,decide_eq_true_eq,mem_powersetCard,subset_univ,true_and]
  constructor
  · intro h i
    obtain ⟨s,hs,v,hv,g⟩ := h i.val i.isLt
    exact ⟨⟨v,hv⟩,(q33 _).mp ⟨s,hs,g⟩⟩
  · intro h i hi
    obtain ⟨v,hv⟩ := h ⟨i,hi⟩
    obtain ⟨s,hs,g⟩ := (q33 _).mpr hv
    exact ⟨s,hs,v.val,v.isLt,g⟩

private theorem q11 {n : ℕ} (x : Word n) :
    good x = true ↔ ∃ v : Fin (n+1), q4 (q10 v x) := by
  rw [q32]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := h 0
    have same : ∀ i : Fin 7, ∀ w : Fin (n+1), cross (win (W:=4) (get x) i.val) 2 w.val → v = w := by
      intro i
      induction i using Fin.induction with
      | zero => intro w hw; exact Fin.ext (q16 hv hw)
      | succ j ih =>
        intro w hw
        obtain ⟨u,hu⟩ := h j.castSucc
        exact (ih u hu).trans (Fin.ext (q34 hu hw))
    refine ⟨v,fun i => (q17 _ _ _).mpr ?_⟩
    obtain ⟨w,hw⟩ := h i
    exact same i w hw ▸ hw
  · rintro ⟨v,h⟩ i
    exact ⟨v,(q17 _ _ _).mp (h i)⟩

private theorem q18 {n : ℕ} {x : Word n} {v w : Fin (n+1)}
    (h : q4 (q10 v x)) (g : q4 (q10 w x)) : v = w :=
  Fin.ext (q16 ((q17 _ _ 0).mp (h 0)) ((q17 _ _ 0).mp (g 0)))


private def q19 (l h : ℕ) (c : Tag) := if c = 0 then l else if c = 1 then 1 else h
private theorem q25 {n : ℕ} (v : Fin (n+1)) (c : Tag) :
    Fintype.card {x : Fin (n+1) // tag v.val x.val = c} = q19 v.val (n-v.val) c := by
  rw [Fintype.card_subtype]
  fin_cases c
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 0) = Iio v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Iio]
      change _ ↔ x.val < v.val
      unfold tag
      split <;> (try split) <;> simp_all
    exact (congrArg Finset.card eqset).trans (Fin.card_Iio _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 1) = {v} := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_singleton,← Fin.val_inj]
      unfold tag
      split <;> (try split) <;> simp_all
      omega
    exact (congrArg Finset.card eqset).trans (card_singleton _)
  · have eqset : univ.filter (fun x : Fin (n+1) => tag v.val x.val = 2) = Ioi v := by
      ext x
      simp only [mem_filter,mem_univ,true_and,mem_Ioi]
      change _ ↔ v.val < x.val
      unfold tag
      split <;> (try split) <;> simp_all <;> omega
    exact (congrArg Finset.card eqset).trans (Fin.card_Ioi _)

private abbrev Paint (n : ℕ) (v : Fin (n+1)) (c : Fin 10 → Tag) :=
  (i : Fin 10) → {x : Fin (n+1) // tag v.val x.val = c i}

private abbrev Shape := {c : Fin 10 → Tag // q4 c}

private def q49 {n : ℕ} (z : Σ v : Fin (n+1), Σ c : Shape, Paint n v c.val) :
    {x : Word n // good x = true} :=
  let x := fun i => (z.2.2 i).val
  have hc : q10 z.1 x = z.2.1.val := funext (fun i => (z.2.2 i).property)
  ⟨x,(q11 x).mpr ⟨z.1,hc ▸ z.2.1.property⟩⟩

private theorem q26 (n : ℕ) : Function.Bijective (@q49 n) := by
  constructor
  · rintro ⟨v,⟨c,hc⟩,x⟩ ⟨w,⟨d,hd⟩,y⟩ hh
    have eqxy : (fun i => (x i).val) = (fun i => (y i).val) := congrArg Subtype.val hh
    have colx : q10 v (fun i => (x i).val) = c := funext fun i => (x i).property
    have coly : q10 w (fun i => (y i).val) = d := funext fun i => (y i).property
    have h1 : q4 (q10 v (fun i => (x i).val)) := by rw [colx]; exact hc
    have h2 : q4 (q10 w (fun i => (x i).val)) := by rw [eqxy,coly]; exact hd
    have hv : v=w := q18 h1 h2
    subst w
    have hcd : c=d := colx.symm.trans ((congrArg (q10 v) eqxy).trans coly)
    subst d
    have : x=y := funext (fun i => Subtype.ext (congrFun eqxy i))
    subst y
    rfl
  · rintro ⟨x,hx⟩
    obtain ⟨v,hv⟩ := (q11 _).mp hx
    exact ⟨⟨v,⟨q10 v x,hv⟩,fun i => ⟨x i,rfl⟩⟩,rfl⟩

private def total (l h : ℕ) : ℕ := ∑ c : Shape, ∏ i, q19 l h (c.val i)

private theorem q27 (n : ℕ) : (a n : ℚ) =
    ∑ j ∈ range (n+1), (total j (n-j) : ℚ) := by
  classical
  have e := Fintype.card_congr (Equiv.ofBijective (fun z => @q49 n z) (q26 n))
  rw [Fintype.card_subtype] at e
  unfold a
  push_cast
  rw [← e,Fintype.card_sigma,Nat.cast_sum,← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_congr
  intro v
  simp only [Fintype.card_sigma,Fintype.card_pi,q25,total]


private def q8 : (m : ℕ) → List (Fin m → Tag)
  | 0 => [Fin.elim0]
  | m+1 => (q8 m).map (Fin.cons 0) ++ (q8 m).map (Fin.cons 1) ++
      (q8 m).map (Fin.cons 2)

private theorem q20 (m : ℕ) (f : (Fin m → Tag) → ℕ) :
    ∑ c, f c = ((q8 m).map f).sum := by
  induction m with
  | zero => simp [q8,Unique.eq_default (Fin.elim0 : Fin 0 → Tag)]
  | succ m ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp f,Fintype.sum_prod_type]
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero,
      q8,List.map_append,List.sum_append,List.map_map]
    rw [← ih,← ih,← ih,add_assoc]
    rfl

private def cnt (c : Fin 10 → Tag) (x : Tag) : ℕ := ∑ i, if c i = x then 1 else 0
private def exps (c : Fin 10 → Tag) : ℕ × ℕ := (cnt c 0,cnt c 2)
private def eval (l h : ℕ) (p : ℕ × ℕ) := l^p.1*h^p.2

private theorem q50 (c : Fin 10 → Tag) (l h : ℕ) :
    ∏ i, q19 l h (c i) = eval l h (exps c) := by
  have w (a : Tag) : q19 l h a = l^(if a=0 then 1 else 0 : ℕ)*h^(if a=2 then 1 else 0 : ℕ) := by
    fin_cases a <;> simp [q19]
  simp only [w,prod_mul_distrib,prod_pow_eq_pow_sum,eval,exps,cnt]

private abbrev Hist := List ((ℕ × ℕ) × ℕ)
private def bump (key : ℕ × ℕ) : Hist → Hist
  | [] => [(key,1)]
  | (p,k)::xs => if key=p then (p,k+1)::xs else (p,k)::bump key xs

/-- Each exponent pair records how many positions take a lower or a higher value. -/
private def tally (xs : List (ℕ × ℕ)) : Hist := xs.foldr bump []
private def q3 (l h : ℕ) (xs : Hist) := (xs.map (fun p => p.2*eval l h p.1)).sum

private theorem q28 (key : ℕ × ℕ) (l h : ℕ) (xs : Hist) :
    q3 l h (bump key xs) = eval l h key + q3 l h xs := by
  induction xs with
  | nil => simp [q3,bump]
  | cons p xs ih =>
    rcases p with ⟨p,k⟩
    by_cases he : key=p
    · subst key
      simp [bump,q3,Nat.add_mul]
      omega
    · simp [bump,he,q3] at ih ⊢
      omega

private theorem q21 (l h : ℕ) (xs : List (ℕ × ℕ)) :
    q3 l h (tally xs) = (xs.map (eval l h)).sum := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    change q3 l h (bump p (tally xs)) = _
    rw [q28,ih,List.map_cons,List.sum_cons]


private def q7 (c : Fin 10 → Tag) : Prop :=
  ((((if c 0 = 0 then 1 else 0 : ℕ) + ((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + (if c 3 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 0 ≠ 2 then 1 else 0 : ℕ) + ((if c 1 ≠ 2 then 1 else 0 : ℕ) + ((if c 2 ≠ 2 then 1 else 0 : ℕ) + (if c 3 ≠ 2 then 1 else 0 : ℕ))))) ∧ ((((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + (if c 4 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 1 ≠ 2 then 1 else 0 : ℕ) + ((if c 2 ≠ 2 then 1 else 0 : ℕ) + ((if c 3 ≠ 2 then 1 else 0 : ℕ) + (if c 4 ≠ 2 then 1 else 0 : ℕ))))) ∧ ((((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + (if c 5 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 2 ≠ 2 then 1 else 0 : ℕ) + ((if c 3 ≠ 2 then 1 else 0 : ℕ) + ((if c 4 ≠ 2 then 1 else 0 : ℕ) + (if c 5 ≠ 2 then 1 else 0 : ℕ))))) ∧ ((((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + (if c 6 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 3 ≠ 2 then 1 else 0 : ℕ) + ((if c 4 ≠ 2 then 1 else 0 : ℕ) + ((if c 5 ≠ 2 then 1 else 0 : ℕ) + (if c 6 ≠ 2 then 1 else 0 : ℕ))))) ∧ ((((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + (if c 7 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 4 ≠ 2 then 1 else 0 : ℕ) + ((if c 5 ≠ 2 then 1 else 0 : ℕ) + ((if c 6 ≠ 2 then 1 else 0 : ℕ) + (if c 7 ≠ 2 then 1 else 0 : ℕ))))) ∧ ((((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + (if c 8 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 5 ≠ 2 then 1 else 0 : ℕ) + ((if c 6 ≠ 2 then 1 else 0 : ℕ) + ((if c 7 ≠ 2 then 1 else 0 : ℕ) + (if c 8 ≠ 2 then 1 else 0 : ℕ))))) ∧ (((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + ((if c 8 = 0 then 1 else 0 : ℕ) + (if c 9 = 0 then 1 else 0 : ℕ)))) < 2 ∧ 2 < ((if c 6 ≠ 2 then 1 else 0 : ℕ) + ((if c 7 ≠ 2 then 1 else 0 : ℕ) + ((if c 8 ≠ 2 then 1 else 0 : ℕ) + (if c 9 ≠ 2 then 1 else 0 : ℕ)))))))))))

private instance (c : Fin 10 → Tag) : Decidable (q7 c) := by unfold q7; infer_instance

private theorem q1 (c : Fin 10 → Tag) : q4 c ↔ q7 c := by
  simp only [q4,q24,q7,Fin.forall_fin_succ,Fin.sum_univ_succ,
    Finset.univ_eq_empty,Finset.sum_empty,add_zero,Fin.forall_fin_zero,and_true]
  rfl

private def q14 (c : Fin 10 → Tag) : ℕ × ℕ :=
  (((if c 0 = 0 then 1 else 0 : ℕ) + ((if c 1 = 0 then 1 else 0 : ℕ) + ((if c 2 = 0 then 1 else 0 : ℕ) + ((if c 3 = 0 then 1 else 0 : ℕ) + ((if c 4 = 0 then 1 else 0 : ℕ) + ((if c 5 = 0 then 1 else 0 : ℕ) + ((if c 6 = 0 then 1 else 0 : ℕ) + ((if c 7 = 0 then 1 else 0 : ℕ) + ((if c 8 = 0 then 1 else 0 : ℕ) + (if c 9 = 0 then 1 else 0 : ℕ)))))))))), ((if c 0 = 2 then 1 else 0 : ℕ) + ((if c 1 = 2 then 1 else 0 : ℕ) + ((if c 2 = 2 then 1 else 0 : ℕ) + ((if c 3 = 2 then 1 else 0 : ℕ) + ((if c 4 = 2 then 1 else 0 : ℕ) + ((if c 5 = 2 then 1 else 0 : ℕ) + ((if c 6 = 2 then 1 else 0 : ℕ) + ((if c 7 = 2 then 1 else 0 : ℕ) + ((if c 8 = 2 then 1 else 0 : ℕ) + (if c 9 = 2 then 1 else 0 : ℕ)))))))))))

private theorem q22 (c : Fin 10 → Tag) : exps c = q14 c := by
  simp only [exps,cnt,q14,Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl
private def q2 {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) :=
  ((q8 m).filter (fun c => decide (q7 (e c)))).map (fun c => q14 (e c))

private def part {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) (l h : ℕ) :=
  ∑ c, if q4 (e c) then eval l h (exps (e c)) else 0

private theorem q35 (l h : ℕ) : total l h = part id l h := by
  unfold part total
  rw [← Finset.sum_subtype (univ.filter q4) (by simp) (fun c : Fin 10 → Tag => ∏ i, q19 l h (c i))]
  simp only [Finset.sum_filter,q50,id_eq]

private theorem q5 {m : ℕ} (e : (Fin (m+1) → Tag) → (Fin 10 → Tag)) (l h : ℕ) :
    part e l h = part (fun c => e (Fin.cons 0 c)) l h +
      (part (fun c => e (Fin.cons 1 c)) l h + part (fun c => e (Fin.cons 2 c)) l h) := by
  unfold part
  rw [← (Fin.consEquiv (fun _ : Fin (m+1) => Tag)).sum_comp,Fintype.sum_prod_type]
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  rfl

private theorem q6 {m : ℕ} (e : (Fin m → Tag) → (Fin 10 → Tag)) (l h : ℕ) :
    part e l h = q3 l h (tally (q2 e)) := by
  rw [part,q20,q21]
  unfold q2
  simp only [← q1,← q22]
  simp only [List.map_map,Function.comp_def]
  generalize q8 m = xs
  induction xs with
  | nil => rfl
  | cons x xs ih => by_cases h : q4 (e x) <;> simp [h,ih]

section

private theorem q73 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 0 c)))) l h = 0 := by
  have forbid (c : Fin 8 → Tag) : ¬ q4 ((fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 0 c)))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : (1 + (1 + ((if c 0 = 0 then 1 else 0 : ℕ) + (if c 1 = 0 then 1 else 0 : ℕ)))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem q51 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : (1 + (0 + (1 + (if c 0 = 0 then 1 else 0 : ℕ)))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem q36 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((1,2),6), ((2,2),27), ((1,1),7), ((2,1),36), ((3,2),8), ((3,1),15), ((1,0),1), ((2,0),6), ((3,0),3)] := by decide +kernel

private theorem q52 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    l + 7*l*h + 6*l*h^2 + 6*l^2 + 36*l^2*h + 27*l^2*h^2 + 3*l^3 + 15*l^3*h + 8*l^3*h^2 := by
  rw [q6,q36]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q37 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 c)))))) =
    [((1,2),4), ((2,2),20), ((1,1),1), ((2,1),6), ((3,2),9), ((3,1),3)] := by decide +kernel

private theorem q53 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 (Fin.cons 2 c))))) l h =
    l*h + 4*l*h^2 + 6*l^2*h + 20*l^2*h^2 + 3*l^3*h + 9*l^3*h^2 := by
  rw [q6,q37]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q74 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 1 c)))) l h =
    l + 8*l*h + 10*l*h^2 + 6*l^2 + 42*l^2*h + 47*l^2*h^2 + 3*l^3 + 18*l^3*h + 17*l^3*h^2 := by
  rw [q5,q51,q52,q53]
  ring

private theorem q54 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : (1 + (0 + (1 + (if c 0 = 0 then 1 else 0 : ℕ)))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem q38 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 1 c)))))) =
    [((1,3),1), ((1,2),5), ((2,2),25), ((2,3),4), ((1,1),1), ((2,1),6), ((3,2),11), ((3,1),3), ((3,3),1)] := by decide +kernel

private theorem q55 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 1 c))))) l h =
    l*h + 5*l*h^2 + l*h^3 + 6*l^2*h + 25*l^2*h^2 + 4*l^2*h^3 + 3*l^3*h + 11*l^3*h^2 + l^3*h^3 := by
  rw [q6,q38]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q56 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 2 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 (Fin.cons 2 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : 2 < (1 + (0 + (0 + (if c 0 ≠ 2 then 1 else 0 : ℕ)))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem q75 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 0 (Fin.cons 2 c)))) l h =
    l*h + 5*l*h^2 + l*h^3 + 6*l^2*h + 25*l^2*h^2 + 4*l^2*h^3 + 3*l^3*h + 11*l^3*h^2 + l^3*h^3 := by
  rw [q5,q54,q55,q56]
  ring

private theorem part0 (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 0 c))) l h =
    l + 9*l*h + 15*l*h^2 + l*h^3 + 6*l^2 + 48*l^2*h + 72*l^2*h^2 + 4*l^2*h^3 + 3*l^3 + 21*l^3*h + 28*l^3*h^2 + l^3*h^3 := by
  rw [q5,q73,q74,q75]
  ring

private theorem q57 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : (0 + (1 + (1 + (if c 0 = 0 then 1 else 0 : ℕ)))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem q39 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 c)))))) =
    [((1,2),6), ((2,2),23), ((1,1),7), ((2,1),30), ((3,2),3), ((3,1),5), ((1,0),1), ((2,0),5), ((3,0),1)] := by decide +kernel

private theorem q58 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 1 c))))) l h =
    l + 7*l*h + 6*l*h^2 + 5*l^2 + 30*l^2*h + 23*l^2*h^2 + l^3 + 5*l^3*h + 3*l^3*h^2 := by
  rw [q6,q39]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q40 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 c)))))) =
    [((1,2),4), ((2,2),16), ((1,1),1), ((2,1),5), ((3,2),3), ((3,1),1)] := by decide +kernel

private theorem q59 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 (Fin.cons 2 c))))) l h =
    l*h + 4*l*h^2 + 5*l^2*h + 16*l^2*h^2 + l^3*h + 3*l^3*h^2 := by
  rw [q6,q40]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q76 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 0 c)))) l h =
    l + 8*l*h + 10*l*h^2 + 5*l^2 + 35*l^2*h + 39*l^2*h^2 + l^3 + 6*l^3*h + 6*l^3*h^2 := by
  rw [q5,q57,q58,q59]
  ring

private theorem q41 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 c)))))) =
    [((1,2),6), ((2,2),18), ((1,1),7), ((2,1),24), ((1,0),1), ((2,0),4)] := by decide +kernel

private theorem q60 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 0 c))))) l h =
    l + 7*l*h + 6*l*h^2 + 4*l^2 + 24*l^2*h + 18*l^2*h^2 := by
  rw [q6,q41]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q42 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((0,2),6), ((1,2),30), ((0,1),7), ((1,1),42), ((2,2),14), ((2,1),30), ((0,0),1), ((1,0),7), ((2,0),6)] := by decide +kernel

private theorem q61 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    1 + 7*h + 6*h^2 + 7*l + 42*l*h + 30*l*h^2 + 6*l^2 + 30*l^2*h + 14*l^2*h^2 := by
  rw [q6,q42]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q43 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 2 c)))))) =
    [((0,2),4), ((1,2),24), ((0,1),1), ((1,1),7), ((2,2),18), ((2,1),6)] := by decide +kernel

private theorem q62 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 (Fin.cons 2 c))))) l h =
    h + 4*h^2 + 7*l*h + 24*l*h^2 + 6*l^2*h + 18*l^2*h^2 := by
  rw [q6,q43]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q77 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 1 c)))) l h =
    1 + 8*h + 10*h^2 + 8*l + 56*l*h + 60*l*h^2 + 10*l^2 + 60*l^2*h + 50*l^2*h^2 := by
  rw [q5,q60,q61,q62]
  ring

private theorem q44 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 0 c)))))) =
    [((1,3),1), ((1,2),5), ((2,2),16), ((2,3),3), ((1,1),1), ((2,1),4)] := by decide +kernel

private theorem q63 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 0 c))))) l h =
    l*h + 5*l*h^2 + l*h^3 + 4*l^2*h + 16*l^2*h^2 + 3*l^2*h^3 := by
  rw [q6,q44]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q45 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 1 c)))))) =
    [((0,3),1), ((0,2),5), ((1,2),30), ((1,3),5), ((0,1),1), ((1,1),7), ((2,2),23), ((2,1),6), ((2,3),3)] := by decide +kernel

private theorem q64 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 1 c))))) l h =
    h + 5*h^2 + h^3 + 7*l*h + 30*l*h^2 + 5*l*h^3 + 6*l^2*h + 23*l^2*h^2 + 3*l^2*h^3 := by
  rw [q6,q45]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q65 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 2 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 (Fin.cons 2 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : 2 < (1 + (0 + (0 + (if c 0 ≠ 2 then 1 else 0 : ℕ)))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem q78 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 1 (Fin.cons 2 c)))) l h =
    h + 5*h^2 + h^3 + 8*l*h + 35*l*h^2 + 6*l*h^3 + 10*l^2*h + 39*l^2*h^2 + 6*l^2*h^3 := by
  rw [q5,q63,q64,q65]
  ring

private theorem part1 (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 1 c))) l h =
    1 + 9*h + 15*h^2 + h^3 + 9*l + 72*l*h + 105*l*h^2 + 6*l*h^3 + 15*l^2 + 105*l^2*h + 128*l^2*h^2 + 6*l^2*h^3 + l^3 + 6*l^3*h + 6*l^3*h^2 := by
  rw [q5,q76,q77,q78]
  ring

private theorem q66 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 0 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 0 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : (0 + (1 + (1 + (if c 0 = 0 then 1 else 0 : ℕ)))) < 2 := fast.1.1

    omega
  simp [part,forbid]

private theorem q46 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 1 c)))))) =
    [((1,3),3), ((2,3),11), ((1,2),6), ((2,2),25), ((3,3),1), ((3,2),4), ((1,1),1), ((2,1),5), ((3,1),1)] := by decide +kernel

private theorem q67 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 1 c))))) l h =
    l*h + 6*l*h^2 + 3*l*h^3 + 5*l^2*h + 25*l^2*h^2 + 11*l^2*h^3 + l^3*h + 4*l^3*h^2 + l^3*h^3 := by
  rw [q6,q46]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q68 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 2 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 (Fin.cons 2 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : 2 < (0 + (1 + (0 + (if c 0 ≠ 2 then 1 else 0 : ℕ)))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem q79 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 0 c)))) l h =
    l*h + 6*l*h^2 + 3*l*h^3 + 5*l^2*h + 25*l^2*h^2 + 11*l^2*h^3 + l^3*h + 4*l^3*h^2 + l^3*h^3 := by
  rw [q5,q66,q67,q68]
  ring

private theorem q47 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 c)))))) =
    [((1,3),3), ((2,3),9), ((1,2),6), ((2,2),20), ((1,1),1), ((2,1),4)] := by decide +kernel

private theorem q69 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 0 c))))) l h =
    l*h + 6*l*h^2 + 3*l*h^3 + 4*l^2*h + 20*l^2*h^2 + 9*l^2*h^3 := by
  rw [q6,q47]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q48 : tally (q2 (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 1 c)))))) =
    [((0,3),3), ((1,3),15), ((0,2),6), ((1,2),36), ((2,3),8), ((2,2),27), ((0,1),1), ((1,1),7), ((2,1),6)] := by decide +kernel

private theorem q70 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 1 c))))) l h =
    h + 6*h^2 + 3*h^3 + 7*l*h + 36*l*h^2 + 15*l*h^3 + 6*l^2*h + 27*l^2*h^2 + 8*l^2*h^3 := by
  rw [q6,q48]
  simp only [q3,eval,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  ring

private theorem q71 (l h : ℕ) : part (fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 2 c))))) l h = 0 := by
  have forbid (c : Fin 7 → Tag) : ¬ q4 ((fun c : Fin 7 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 (Fin.cons 2 c))))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : 2 < (0 + (1 + (0 + (if c 0 ≠ 2 then 1 else 0 : ℕ)))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem q80 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 1 c)))) l h =
    h + 6*h^2 + 3*h^3 + 8*l*h + 42*l*h^2 + 18*l*h^3 + 10*l^2*h + 47*l^2*h^2 + 17*l^2*h^3 := by
  rw [q5,q69,q70,q71]
  ring

private theorem q81 (l h : ℕ) : part (fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 c)))) l h = 0 := by
  have forbid (c : Fin 8 → Tag) : ¬ q4 ((fun c : Fin 8 → Tag => (show Fin 10 → Tag from (Fin.cons 2 (Fin.cons 2 c)))) c) := by
    intro hc
    have fast := (q1 _).mp hc
    have hw : 2 < (0 + (0 + ((if c 0 ≠ 2 then 1 else 0 : ℕ) + (if c 1 ≠ 2 then 1 else 0 : ℕ)))) := fast.1.2
    have b0 : (if c 0 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    have b1 : (if c 1 ≠ 2 then 1 else 0 : ℕ) ≤ 1 := by split <;> decide
    omega
  simp [part,forbid]

private theorem part2 (l h : ℕ) : part (fun c : Fin 9 → Tag => (show Fin 10 → Tag from (Fin.cons 2 c))) l h =
    h + 6*h^2 + 3*h^3 + 9*l*h + 48*l*h^2 + 21*l*h^3 + 15*l^2*h + 72*l^2*h^2 + 28*l^2*h^3 + l^3*h + 4*l^3*h^2 + l^3*h^3 := by
  rw [q5,q79,q80,q81]
  ring

private theorem q72 (l h : ℕ) : part (fun c : Fin 10 → Tag => (show Fin 10 → Tag from c)) l h =
    1 + 10*h + 21*h^2 + 4*h^3 + 10*l + 90*l*h + 168*l*h^2 + 28*l*h^3 + 21*l^2 + 168*l^2*h + 272*l^2*h^2 + 38*l^2*h^3 + 4*l^3 + 28*l^3*h + 38*l^3*h^2 + 2*l^3*h^3 := by
  rw [q5,part0,part1,part2]
  ring

end

private def q12 (l h : ℕ) : ℕ :=
  2*h^3*l^3 + 38*h^3*l^2 + 28*h^3*l + 4*h^3 + 38*h^2*l^3 + 272*h^2*l^2 + 168*h^2*l + 21*h^2 + 28*h*l^3 + 168*h*l^2 + 90*h*l + 10*h + 4*l^3 + 21*l^2 + 10*l + 1

private theorem q29 (l h : ℕ) : total l h = q12 l h := by
  rw [q35]
  exact (q72 l h).trans (by unfold q12; ring)

private def H (n t : ℚ) : ℚ :=
  (t*(n*(n*(-770*n - 5348) - 8666) + t*(n*(n*(-945*n - 7350) - 1365) + t*(n*(n*(2450*n + 20720) + 37100) + t*(n*(n*(105*n - 3360) - 26145) + t*(n*(966 - 252*n) + t*(210*n - 60*t + 210) + 8862) - 22680) + 11830) + 5040) - 2992))/210

private def P (n : ℚ) : ℚ :=
  (n*(n*(n*(n*(n*(n*(3*n + 266) + 2492) + 6300) + 5957) + 784) - 892) + 210)/210

private theorem q30 (n b : ℕ) (hb : b ≤ n+1) :
    ∑ j ∈ range b, (total j (n-j) : ℚ) = H n b := by
  induction b with
  | zero => simp only [range_zero,sum_empty,Nat.cast_zero,H,zero_mul,zero_div]
  | succ b ih =>
    rw [sum_range_succ,ih (by omega),q29]
    unfold q12 H
    push_cast [Nat.cast_sub (show b ≤ n by omega)]
    ring

private theorem value (n : ℕ) : (a n : ℚ) = P n := by
  rw [q27,q30 n (n+1) le_rfl]
  unfold H P
  push_cast
  ring

private theorem q13 (n : ℕ) (hn : 9 ≤ n) :
    (a n : ℚ) = 8 * a (n - 1) - 28 * a (n - 2) + 56 * a (n - 3) - 70 * a (n - 4) + 56 * a (n - 5) - 28 * a (n - 6) + 8 * a (n - 7) - a (n - 8) := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+9 := ⟨n-9,by omega⟩
  simp only [show m+9-1 = m+8 by omega,show m+9-2 = m+7 by omega,show m+9-3 = m+6 by omega,show m+9-4 = m+5 by omega,show m+9-5 = m+4 by omega,show m+9-6 = m+3 by omega,show m+9-7 = m+2 by omega,show m+9-8 = m+1 by omega,value,P]
  push_cast
  ring

private theorem q31 :
    PowerSeries.mk (fun n => if n < 1 then 0 else (a n : ℚ)) * ((1 - X) ^ 8 : PowerSeries ℚ) = X * (72 + 601 * X - 344 * X ^ 2 - 411 * X ^ 3 + 152 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - X ^ 7) := by
  let S := mk (fun n => if n < 1 then 0 else (a n : ℚ))
  change S * _ = _
  have lhs : S*(1-X)^8 = S - (8:ℕ) • (S*X^1) + (28:ℕ) • (S*X^2) - (56:ℕ) • (S*X^3) + (70:ℕ) • (S*X^4) - (56:ℕ) • (S*X^5) + (28:ℕ) • (S*X^6) - (8:ℕ) • (S*X^7) + (S*X^8) := by simp only [nsmul_eq_mul]; ring
  have rhs : (X * (72 + 601 * X - 344 * X ^ 2 - 411 * X ^ 3 + 152 * X ^ 4 - 5 * X ^ 5 + 8 * X ^ 6 - X ^ 7) : PowerSeries ℚ) = (72:ℕ) • X^1 + (601:ℕ) • X^2 - (344:ℕ) • X^3 - (411:ℕ) • X^4 + (152:ℕ) • X^5 - (5:ℕ) • X^6 + (8:ℕ) • X^7 - X^8 := by simp only [nsmul_eq_mul]; ring
  rw [lhs,rhs]
  ext n
  simp only [map_add,map_sub,map_nsmul,coeff_mul_X_pow',coeff_X_pow,S,coeff_mk]
  by_cases h : 9 ≤ n
  · have recn := q13 n h
    simp only [nsmul_eq_mul,if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega),
      if_pos (show 8 ≤ n by omega),
      if_neg (show ¬ n < 1 by omega),
      if_neg (show ¬ n-1 < 1 by omega),
      if_neg (show ¬ n-2 < 1 by omega),
      if_neg (show ¬ n-3 < 1 by omega),
      if_neg (show ¬ n-4 < 1 by omega),
      if_neg (show ¬ n-5 < 1 by omega),
      if_neg (show ¬ n-6 < 1 by omega),
      if_neg (show ¬ n-7 < 1 by omega),
      if_neg (show ¬ n-8 < 1 by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega)]
    norm_num
    linarith
  · interval_cases n <;> norm_num [value,P]

theorem result : type_of% @OMA.S_oeis_a249713.main := ⟨q31,q13⟩

end OMA.Ties249713

theorem OMA.solution : type_of% @OMA.S_oeis_a249713.main := OMA.Ties249713.result
