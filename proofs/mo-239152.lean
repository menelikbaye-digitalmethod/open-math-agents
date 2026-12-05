import OMAStatements.S_mo_239152

/-!
# Encoding digits in permanents of zero-one matrices

The first rows have nested neighborhoods in one set of columns and adjustable
neighborhoods in a second set. Exactly one of those rows must use the second
set. Its position determines a weight, and the neighborhood size gives the
digit multiplied by that weight.

Source: https://mathoverflow.net/questions/239152
-/
open Finset
namespace PermanentDigits

variable {α : Type*} [Fintype α] [DecidableEq α]

private abbrev Assignment (A : ℕ → Finset α) (p : ℕ) :=
  {f : Fin p ↪ α // ∀ i, f i ∈ A i.val}

private def available {A : ℕ → Finset α} {p : ℕ} (f : Assignment A p) :=
  A p \ univ.map f.val

private def grow (A : ℕ → Finset α) (p : ℕ) :
    Assignment A (p+1) ≃ ((f : Assignment A p) × ↥(available f)) where
  toFun g := by
    let f : Assignment A p := ⟨Fin.Embedding.init g.val, fun i => g.property i.castSucc⟩
    refine ⟨f, ⟨g.val (Fin.last p),mem_sdiff.mpr ⟨g.property _,?_⟩⟩⟩
    intro h
    obtain ⟨i,_,hi⟩ := mem_map.mp h
    exact Fin.castSucc_ne_last i (g.val.injective hi)
  invFun z := by
    have h := mem_sdiff.mp z.2.property
    have hnot : z.2.val ∉ Set.range z.1.val := by
      rintro ⟨i,hi⟩
      exact h.2 (mem_map.mpr ⟨i,mem_univ _,hi⟩)
    refine ⟨Fin.Embedding.snoc z.1.val hnot,?_⟩
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa using h.1
    · simpa using z.1.property j
  left_inv g := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.Embedding.coe_snoc]
    · simp [Fin.Embedding.coe_snoc]; rfl
  right_inv z := by
    rcases z with ⟨⟨f,hf⟩,⟨x,hx⟩⟩
    have hz : x ∉ Set.range f := by
      rintro ⟨j,rfl⟩
      exact (mem_sdiff.mp hx).2 (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    apply Sigma.ext
    · exact Subtype.ext (Fin.Embedding.init_snoc f hz)
    · apply (Subtype.heq_iff_coe_eq (fun a => ?_)).mpr
      · exact Fin.Embedding.snoc_last (ha := hz)
      · change a ∈ A p \ univ.map (Fin.Embedding.init (Fin.Embedding.snoc f hz)) ↔ a ∈ A p \ univ.map f
        rw [Fin.Embedding.init_snoc]

omit [Fintype α] in
private lemma available_card {A : ℕ → Finset α} {p : ℕ} (f : Assignment A p) (tag : ℕ → Bool)
    (hin : ∀ i < p, tag i = tag p → A i ⊆ A p)
    (hout : ∀ i < p, tag i ≠ tag p → Disjoint (A i) (A p)) :
    (available f).card = (A p).card - ((range p).filter (fun i => tag i = tag p)).card := by
  classical
  let S := (univ : Finset (Fin p)).filter (fun i => tag i.val = tag p)
  have hused : (A p) ∩ univ.map f.val = S.map f.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨ha,hm⟩ := mem_inter.mp hx
      obtain ⟨i,_,rfl⟩ := mem_map.mp hm
      apply mem_map.mpr
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,rfl⟩
      by_contra h
      exact Finset.disjoint_left.mp (hout i i.isLt h) (f.property i) ha
    · intro hx
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
      exact mem_inter.mpr ⟨hin _ i.isLt (mem_filter.mp hi).2 (f.property i),
        mem_map.mpr ⟨i,mem_univ _,rfl⟩⟩
  have hn : S.map Fin.valEmbedding = (range p).filter (fun i => tag i = tag p) := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hi
      exact mem_filter.mpr ⟨mem_range.mpr j.isLt,(mem_filter.mp hj).2⟩
    · intro hi
      obtain ⟨hi,ht⟩ := mem_filter.mp hi
      exact mem_map.mpr ⟨⟨i,mem_range.mp hi⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  have he := card_sdiff_add_card_inter (A p) (univ.map f.val)
  rw [hused,card_map] at he
  have hc := congrArg Finset.card hn
  rw [card_map] at hc
  unfold available
  omega

/-- Greedy counting for disjoint groups of nested row neighborhoods. -/
private lemma card_assignment (A : ℕ → Finset α) (tag : ℕ → Bool) (n : ℕ)
    (hin : ∀ i j, i < j → j < n → tag i = tag j → A i ⊆ A j)
    (hout : ∀ i j, i < j → j < n → tag i ≠ tag j → Disjoint (A i) (A j)) :
    Fintype.card (Assignment A n) =
      ∏ j ∈ range n, ((A j).card - ((range j).filter fun i => tag i = tag j).card) := by
  classical
  induction n with
  | zero =>
    let _ : Unique (Assignment A 0) :=
      ⟨⟨⟨Function.Embedding.ofIsEmpty, fun i => Fin.elim0 i⟩⟩,
        fun x => Subtype.ext (Function.Embedding.ext (fun i => Fin.elim0 i))⟩
    simp
  | succ n ih =>
    rw [Fintype.card_congr (grow A n), Fintype.card_sigma, prod_range_succ]
    have hg (f : Assignment A n) : Fintype.card ↥(available f) =
        (A n).card - ((range n).filter fun i => tag i = tag n).card := by
      rw [Fintype.card_coe]
      exact available_card f tag (fun i hi => hin i n hi (by omega))
        (fun i hi => hout i n hi (by omega))
    simp only [hg,sum_const,card_univ,Nat.nsmul_eq_mul]
    rw [ih (fun i j hij hj => hin i j hij (by omega)) (fun i j hij hj => hout i j hij (by omega))]

private def window (n lo hi : ℕ) : Finset (Fin n) := univ.filter (fun j => lo ≤ j.val ∧ j.val < hi)

private lemma in_window {n lo hi : ℕ} (j : Fin n) :
    j ∈ window n lo hi ↔ lo ≤ j.val ∧ j.val < hi := by simp [window]

private lemma card_window {n lo hi : ℕ} (hh : hi ≤ n) :
    (window n lo hi).card = hi-lo := by
  have h : (window n lo hi).map Fin.valEmbedding = Ico lo hi := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hj
      exact mem_Ico.mpr ((in_window x).mp hx)
    · intro hj
      obtain ⟨hl,hu⟩ := mem_Ico.mp hj
      exact mem_map.mpr ⟨⟨j,by omega⟩,(in_window _).mpr ⟨hl,hu⟩,rfl⟩
  simpa using congrArg Finset.card h

private def ordinary (d L j : ℕ) := if j < d then d+j else L
private def extra (n d L : ℕ) (b : ℕ → ℕ) (j : ℕ) := if j < d then L+b j else n
private def second (i L j : ℕ) := decide (j = i ∨ L < j)
private def fixed (n d L i : ℕ) (b : ℕ → ℕ) (j : ℕ) : Finset (Fin n) :=
  if second i L j then window n L (extra n d L b j) else window n 0 (ordinary d L j)
private def board (n d L : ℕ) (b : ℕ → ℕ) (j : ℕ) : Finset (Fin n) :=
  if j < d then window n 0 (d+j) ∪ window n L (L+b j)
  else if L < j then window n L n else window n 0 L

private lemma fixed_valid {n d L i : ℕ} (hi : i < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (_hb : ∀ j < d, b j < d) {j : ℕ} (x : Fin n) :
    x ∈ fixed n d L i b j ↔ x ∈ board n d L b j ∧ (L ≤ x.val ↔ j=i ∨ L < j) := by
  have hx := x.isLt
  by_cases hj : j < d <;> by_cases he : j=i <;> by_cases hl : L < j <;>
    simp [fixed,ordinary,extra,second,board,hj,he,hl,hi,in_window] <;> omega

private lemma nested {n d L i : ℕ} (hi : i < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (hb : ∀ j < d, b j < d) {j k : ℕ} (hjk : j < k) :
    (second i L j = second i L k → fixed n d L i b j ⊆ fixed n d L i b k) ∧
    (second i L j ≠ second i L k → Disjoint (fixed n d L i b j) (fixed n d L i b k)) := by
  have hbj : j < d → b j < d := hb j
  have hbk : k < d → b k < d := hb k
  constructor
  · intro ht x hx
    simp only [fixed, ht] at hx ⊢
    split <;> rename_i ht'
    · rw [if_pos ht'] at hx
      rw [in_window] at hx ⊢
      simp only [second,decide_eq_true_eq] at ht'
      have hj' : j=i ∨ L < j := of_decide_eq_true (ht.trans (by simpa [second] using ht'))
      unfold extra at *
      split_ifs at * <;> omega
    · rw [if_neg ht'] at hx
      rw [in_window] at hx ⊢
      unfold ordinary at *
      split_ifs at * <;> omega
  · intro ht
    rw [Finset.disjoint_left]
    intro x hx hy
    rw [fixed_valid hi hL hn hb x] at hx hy
    have h := hx.2.symm.trans hy.2
    exact ht (by simp [second,h])

private lemma prev_right {i L : ℕ} (hi : i < L) (j : ℕ) :
    ((range j).filter (fun a => a = i ∨ L < a)).card =
      (if i < j then 1 else 0) + (j-(L+1)) := by
  classical
  have h : (range j).filter (fun a => a=i ∨ L < a) =
      (if i < j then {i} else ∅) ∪ Ico (L+1) j := by
    ext a
    by_cases hij : i < j <;> simp [hij] <;> omega
  rw [h,card_union_of_disjoint]
  · by_cases hij : i < j <;> simp [hij]
  · by_cases hij : i < j <;> simp [hij]
    omega

private lemma prev_same (i L j : ℕ) (hi : i < L) :
    ((range j).filter (fun a => second i L a = second i L j)).card =
      let r := (if i < j then 1 else 0) + (j-(L+1))
      if j=i ∨ L < j then r else j-r := by
  classical
  by_cases hj : j=i ∨ L < j
  · simpa [second,hj] using prev_right hi j
  · have hf : (range j).filter (fun a => second i L a = second i L j) =
        range j \ (range j).filter (fun a => a=i ∨ L < a) := by
      ext a
      simp [second,hj]
      tauto
    rw [hf, card_sdiff_of_subset (filter_subset _ _),card_range,prev_right hi]
    simp [hj]

private def tailWidth (n L j : ℕ) := if j ≤ L then L+1-j else n-j

private lemma width {n d L i j : ℕ} (hi : i < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (hb : ∀ j < d, b j < d) (hj : j < n) :
    (fixed n d L i b j).card - ((range j).filter (fun a => second i L a = second i L j)).card =
      if j < d then (if j < i then d else if j=i then b i else d+1) else tailWidth n L j := by
  have hb' := hb i hi
  rw [prev_same _ _ _ (by omega)]
  by_cases hd : j < d
  · by_cases he : j=i
    · subst j
      simp [fixed,second,extra,hi,show ¬ L < i by omega,card_window (show L+b i ≤ n by omega)]
      omega
    · have hlj : ¬ L < j := by omega
      simp [fixed,second,ordinary,hd,he,hlj,card_window (show d+j ≤ n by omega)]
      split_ifs <;> omega
  · by_cases hl : L < j
    · have he : j≠i := by omega
      simp [fixed,second,extra,hd,hl,he,card_window (le_refl n),tailWidth,not_le.mpr hl,
        show i < j by omega]
      omega
    · have he : j≠i := by omega
      simp [fixed,second,ordinary,hd,hl,he,card_window (show L≤n by omega),tailWidth,le_of_not_gt hl,
        show i < j by omega]
      omega

private def common (n d L : ℕ) := ∏ r ∈ range (n-d), tailWidth n L (d+r)

private lemma common_pos {n d L : ℕ} (hd : d≤n) : 0 < common n d L := by
  apply Finset.prod_pos
  intro r hr
  have := mem_range.mp hr
  unfold tailWidth
  split <;> omega

private lemma prefix_product {i d : ℕ} (hi : i < d) (b : ℕ → ℕ) :
    (∏ j ∈ range d, (if j < i then d else if j=i then b i else d+1)) =
      d^i * b i * (d+1)^(d-1-i) := by
  classical
  let a (j : ℕ) := if j < i then d else if j=i then b i else d+1
  change (∏ j ∈ range d, a j) = _
  conv_lhs => rw [show d = (i+1)+(d-1-i) by omega, prod_range_add,prod_range_succ]
  have h₁ : (∏ j ∈ range i, a j) = d^i := by
    calc
      _ = ∏ _j ∈ range i, d := prod_congr rfl (fun j hj => by simp [a,mem_range.mp hj])
      _ = _ := by simp
  have h₂ : (∏ j ∈ range (d-1-i), a (i+1+j)) = (d+1)^(d-1-i) := by
    calc
      _ = ∏ _j ∈ range (d-1-i), (d+1) := prod_congr rfl (fun j _ => by
        simp [a, show ¬ i+1+j < i by omega, show i+1+j≠i by omega])
      _ = _ := by simp
  rw [h₁,h₂]
  simp [a]

private lemma count_fixed {n d L i : ℕ} (hi : i < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (hb : ∀ j < d, b j < d) :
    Fintype.card (Assignment (fixed n d L i b) n) =
      (d^i * b i * (d+1)^(d-1-i)) * common n d L := by
  rw [card_assignment _ (second i L) n
    (fun j k hj _ => (nested hi hL hn hb hj).1)
    (fun j k hj _ => (nested hi hL hn hb hj).2)]
  let a (j : ℕ) := if j < d then (if j < i then d else if j=i then b i else d+1) else tailWidth n L j
  calc
    _ = ∏ j ∈ range n, a j := prod_congr rfl (fun j hj => width hi hL hn hb (mem_range.mp hj))
    _ = (∏ j ∈ range d, a j) * ∏ j ∈ range (n-d), a (d+j) := by
      conv_lhs => rw [show n=d+(n-d) by omega, prod_range_add]
    _ = _ := by
      congr 1
      · rw [← prefix_product hi b]
        exact prod_congr rfl (fun j hj => by simp [a,mem_range.mp hj])
      · exact prod_congr rfl (fun j _ => by simp [a])

private lemma unique_row {n d L : ℕ} (hd : 0 < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (f : Assignment (board n d L b) n) :
    ∃! i : Fin d, ∀ j : Fin n, L ≤ (f.val j).val ↔ j.val = i.val ∨ L < j.val := by
  classical
  let S := (univ : Finset (Fin n)).filter (fun j => L ≤ (f.val j).val)
  let T := window n (L+1) n
  have hsurj : Function.Surjective f.val :=
    ((Fintype.bijective_iff_injective_and_card f.val).mpr ⟨f.val.injective,rfl⟩).2
  have him : S.map f.val = window n L n := by
    ext x
    constructor
    · rintro hx
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hx
      exact (in_window _).mpr ⟨(mem_filter.mp hj).2,(f.val j).isLt⟩
    · intro hx
      obtain ⟨j,rfl⟩ := hsurj x
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,((in_window _).mp hx).1⟩,rfl⟩
  have hcS : S.card = d := by
    have hc := congrArg Finset.card him
    rw [card_map,card_window (le_refl n)] at hc
    omega
  have hT (j : Fin n) : j ∈ T ↔ L < j.val := by
    rw [show T=window n (L+1) n from rfl, in_window]
    have := j.isLt; omega
  have hTS : T ⊆ S := by
    intro j hj
    have hl := (hT j).mp hj
    have h := f.property j
    have hdj : ¬ j.val < d := by omega
    simp [board,hdj,hl,in_window] at h
    exact mem_filter.mpr ⟨mem_univ _, h⟩
  have hcT : T.card = n-(L+1) := card_window (le_refl n)
  obtain ⟨a,ha⟩ := card_eq_one.mp (show (S \ T).card = 1 by
    rw [card_sdiff_of_subset hTS,hcS,hcT]; omega)
  have hmem : a ∈ S \ T := ha ▸ mem_singleton_self a
  obtain ⟨haS,haT⟩ := mem_sdiff.mp hmem
  have hhigh := (mem_filter.mp haS).2
  have hlow : ¬ L < a.val := fun h => haT ((hT _).mpr h)
  have had : a.val < d := by
    by_contra h
    have hrow := f.property a
    simp [board,h,hlow,in_window] at hrow
    omega
  refine ⟨⟨a.val,had⟩,?_,?_⟩
  · intro j
    constructor
    · intro hj
      by_cases hjT : j ∈ T
      · exact Or.inr ((hT _).mp hjT)
      · have hjS : j ∈ S := mem_filter.mpr ⟨mem_univ _,hj⟩
        have hh : j ∈ S \ T := mem_sdiff.mpr ⟨hjS,hjT⟩
        rw [ha,mem_singleton] at hh
        exact Or.inl (congrArg Fin.val hh)
    · rintro (h | h)
      · have hja : j=a := Fin.ext h
        simpa [hja] using hhigh
      · exact (mem_filter.mp (hTS ((hT _).mpr h))).2
  · intro i hi
    apply Fin.ext
    exact ((hi a).mp hhigh).resolve_right hlow |>.symm

private lemma split_count {n d L : ℕ} (hd : 0 < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (hb : ∀ j < d, b j < d) :
    Fintype.card (Assignment (board n d L b) n) =
      ∑ i : Fin d, Fintype.card (Assignment (fixed n d L i.val b) n) := by
  classical
  let F (z : (i : Fin d) × Assignment (fixed n d L i.val b) n) :
      Assignment (board n d L b) n :=
    ⟨z.2.val,fun j => ((fixed_valid z.1.isLt hL hn hb _).mp (z.2.property j)).1⟩
  have hF : Function.Bijective F := by
    constructor
    · rintro ⟨i,f⟩ ⟨j,g⟩ he
      have hh : f.val = g.val := congrArg Subtype.val he
      have htag (u : Fin n) := ((fixed_valid i.isLt hL hn hb _).mp (f.property u)).2
      have htag' (u : Fin n) := ((fixed_valid j.isLt hL hn hb _).mp (g.property u)).2
      let u : Fin n := ⟨i.val,by have := i.isLt; omega⟩
      have hgood : L ≤ (g.val u).val := by rw [← hh]; exact (htag u).mpr (Or.inl rfl)
      have hij : i=j := Fin.ext (((htag' u).mp hgood).resolve_right (show ¬ L < u.val by
        change ¬ L < i.val; have := i.isLt; omega))
      subst j
      have := Subtype.ext hh
      subst g
      rfl
    · intro f
      obtain ⟨i,hi,-⟩ := unique_row hd hL hn f
      exact ⟨⟨i,⟨f.val,fun j => (fixed_valid i.isLt hL hn hb _).mpr ⟨f.property j,hi j⟩⟩⟩,rfl⟩
  simpa only [Fintype.card_sigma] using (Fintype.card_congr (Equiv.ofBijective F hF)).symm

private def encoding (d m : ℕ) (b : ℕ → ℕ) :=
  ∑ i ∈ range m, d^i * b i * (d+1)^(m-1-i)

private lemma encoding_succ (d m : ℕ) (b : ℕ → ℕ) :
    encoding d (m+1) b = b 0 * (d+1)^m + d * encoding d m (fun j => b (j+1)) := by
  unfold encoding
  rw [sum_range_succ',Finset.mul_sum,add_comm]
  congr 1
  · simp
  · apply sum_congr rfl
    intro i hi
    rw [show m+1-1-(i+1) = m-1-i by omega, pow_succ]
    ring

private lemma encoding_unique (d m : ℕ) (hd : 0 < d) (a b : ℕ → ℕ)
    (ha : ∀ i < m, a i < d) (hb : ∀ i < m, b i < d)
    (he : encoding d m a = encoding d m b) : ∀ j < m, a j = b j := by
  induction m generalizing a b with
  | zero => omega
  | succ m ih =>
    rw [encoding_succ,encoding_succ] at he
    have hmod (a : ℕ → ℕ) :
        a 0 * (d+1)^m + d * encoding d m (fun j => a (j+1)) ≡ a 0 [MOD d] := by
      have h1 : d+1 ≡ 1 [MOD d] := by simp [Nat.ModEq]
      have hpow := (h1.pow m).mul_left (a 0)
      rw [Nat.add_modulus_mul_modEq_iff]
      simpa using hpow
    have h : a 0 ≡ b 0 [MOD d] := (hmod a).symm.trans (he ▸ hmod b)
    have hab : a 0 = b 0 := by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (ha 0 (by omega)), Nat.mod_eq_of_lt (hb 0 (by omega))] using h
    rw [hab] at he
    have htail := Nat.eq_of_mul_eq_mul_left hd (Nat.add_left_cancel he)
    intro j hj
    cases j with
    | zero => exact hab
    | succ i =>
      exact ih _ _ (fun j h => ha (j+1) (by omega)) (fun j h => hb (j+1) (by omega))
        htail i (by omega)

/-- The permanent counts precisely the injective choices from all listed neighborhoods. -/
private lemma permanent_count (n : ℕ) (A : ℕ → Finset (Fin n)) :
    (Matrix.of (fun x j : Fin n => if x ∈ A j.val then (1:ℕ) else 0)).permanent =
      Fintype.card (Assignment A n) := by
  classical
  let T := (univ : Finset (Equiv.Perm (Fin n))).filter (fun p => ∀ i, p i ∈ A i.val)
  have hprod (p : Equiv.Perm (Fin n)) :
      (∏ j : Fin n, (if p j ∈ A j.val then (1:ℕ) else 0)) = if (∀ i, p i ∈ A i.val) then 1 else 0 := by
    by_cases h : ∀ i, p i ∈ A i.val
    · simp [h]
    · rw [if_neg h]
      obtain ⟨j,hj⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ j) (if_neg hj)
  have hper : (Matrix.of (fun x j : Fin n => if x ∈ A j.val then (1:ℕ) else 0)).permanent =
      T.card := by simp only [Matrix.permanent,Matrix.of_apply,hprod,T,card_filter]
  let e : T ≃ Assignment A n := {
    toFun := fun p => ⟨p.val.toEmbedding,(mem_filter.mp p.property).2⟩
    invFun := fun f => ⟨Equiv.ofBijective f.val
      ((Fintype.bijective_iff_injective_and_card f.val).mpr ⟨f.val.injective,rfl⟩),
      mem_filter.mpr ⟨mem_univ _,f.property⟩⟩
    left_inv := fun p => Subtype.ext (Equiv.ext (fun _ => rfl))
    right_inv := fun f => Subtype.ext (Function.Embedding.ext (fun _ => rfl)) }
  exact hper.trans (by simpa only [Fintype.card_coe] using Fintype.card_congr e)

private lemma permanent_encoding {n d L : ℕ} (hd : 0 < d) (hL : d+d ≤ L) (hn : n=L+d)
    {b : ℕ → ℕ} (hb : ∀ j < d, b j < d) :
    (Matrix.of (fun x j : Fin n => if x ∈ board n d L b j.val then (1:ℕ) else 0)).permanent =
      encoding d d b * common n d L := by
  rw [permanent_count,split_count hd hL hn hb,encoding,Finset.sum_mul]
  rw [← Fin.sum_univ_eq_sum_range]
  exact sum_congr rfl (fun i _ => count_fixed i.isLt hL hn hb)

private lemma large_image {n d L : ℕ} (hd : 0 < d) (hL : d+d ≤ L) (hn : n=L+d) :
    d^d ≤ ((univ : Finset (Fin n → Fin n → Bool)).image
      (fun M => (Matrix.of (fun i j => if M i j then (1 : ℕ) else 0)).permanent)).card := by
  classical
  let digit (a : Fin d → Fin d) (j : ℕ) : ℕ := if hj : j < d then (a ⟨j,hj⟩).val else 0
  let B (a : Fin d → Fin d) (x j : Fin n) := decide (x ∈ board n d L (digit a) j.val)
  let val (M : Fin n → Fin n → Bool) :=
    (Matrix.of (fun i j => if M i j then (1:ℕ) else 0)).permanent
  let S := (univ : Finset (Fin n → Fin n → Bool)).image val
  let embed (a : Fin d → Fin d) : S := ⟨val (B a),mem_image_of_mem _ (mem_univ _)⟩
  have hb (a : Fin d → Fin d) (j : ℕ) (hj : j<d) : digit a j < d := by simp [digit,hj]
  have hv (a : Fin d → Fin d) : val (B a) = encoding d d (digit a) * common n d L := by
    simpa [val,B] using permanent_encoding hd hL hn (hb a)
  have hinj : Function.Injective embed := by
    intro a b h
    have he : val (B a) = val (B b) := congrArg Subtype.val h
    rw [hv,hv] at he
    have he' := Nat.eq_of_mul_eq_mul_right (common_pos (show d≤n by omega)) he
    have same := encoding_unique d d hd _ _ (hb a) (hb b) he'
    funext i
    apply Fin.ext
    simpa [digit,i.isLt] using same i.val i.isLt
  simpa only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] using
    Fintype.card_le_of_injective embed hinj

end PermanentDigits

open PermanentDigits in
theorem OMA.solution : type_of% @OMA.S_mo_239152.main := by
  refine ⟨1/16, by norm_num, ?_⟩
  filter_upwards [Filter.eventually_ge_atTop 64] with n hn
  let d := n/4
  let L := n-d
  have Hd : n/4 = d := rfl
  have HL : n-d = L := rfl
  have hd : 0 < d := by omega
  have hL : d+d ≤ L := by omega
  have hn' : n=L+d := by omega
  have hpow := large_image hd hL hn'
  have hd5 : 5 ≤ d := by omega
  have hsq : n ≤ d^2 := by
    have hsmall : n < 4*d+4 := by omega
    nlinarith [Nat.mul_le_mul_left d hd5]
  have hex : n ≤ 8*d := by omega
  have hx : 0 ≤ (1/16:ℝ)*n := by positivity
  have hdR : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1≤d by omega)
  calc
    (n:ℝ)^((1/16:ℝ)*n) ≤ ((d:ℝ)^(2:ℝ))^((1/16:ℝ)*n) := by
      apply Real.rpow_le_rpow (by positivity) _ hx
      rw [Real.rpow_two]
      exact_mod_cast hsq
    _ = (d:ℝ)^(2*((1/16:ℝ)*n)) := (Real.rpow_mul (by positivity) _ _).symm
    _ ≤ (d:ℝ)^(d:ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hdR
      have hcast : (n:ℝ) ≤ 8*d := by exact_mod_cast hex
      linarith
    _ ≤ _ := by rw [Real.rpow_natCast]; exact_mod_cast hpow
