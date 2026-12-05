import OMAStatements.S_oeis_a357990

open OMA.S_oeis_a357990

namespace A357990

private def good {m : ℕ} (a n : ℕ) (p : Equiv.Perm (Fin m)) : Prop :=
  ∀ i : Fin m, a ≤ i.val → i.val + 1 < m →
    (i < p i ↔ n.testBit (m - (i.val + 2)) = true)

private noncomputable def C (m a n : ℕ) : ℤ :=
  Nat.card {p : Equiv.Perm (Fin m) // good a n p}

private def insert {m : ℕ} (i j : Fin (m + 1)) (q : Equiv.Perm (Fin m)) :
    Equiv.Perm (Fin (m + 1)) :=
  (finSuccEquiv' i).trans (q.optionCongr.trans (finSuccEquiv' j).symm)

private lemma insert_at {m : ℕ} (i j : Fin (m + 1)) (q : Equiv.Perm (Fin m)) :
    insert i j q i = j := by simp [insert]

private lemma insert_above {m : ℕ} (i j : Fin (m + 1)) (q : Equiv.Perm (Fin m))
    (x : Fin m) : insert i j q (i.succAbove x) = j.succAbove (q x) := by
  simp [insert, finSuccEquiv'_succAbove]

private lemma insert_bij {m : ℕ} (i j : Fin (m + 1)) :
    Function.Bijective (fun q : Equiv.Perm (Fin m) =>
      (⟨insert i j q, insert_at i j q⟩ :
        {p : Equiv.Perm (Fin (m + 1)) // p i = j})) := by
  constructor
  · intro p q h
    ext x
    have h' := congrArg (fun z : {p : Equiv.Perm (Fin (m + 1)) // p i = j} =>
      z.val (i.succAbove x)) h
    apply congrArg Fin.val
    exact Fin.succAbove_right_injective (by simpa only [insert_above] using h')
  · rintro ⟨p, hp⟩
    let r : Equiv.Perm (Option (Fin m)) :=
      (finSuccEquiv' i).symm.trans (p.trans (finSuccEquiv' j))
    have hr : r none = none := by simp [r, hp]
    have hq : (Equiv.removeNone r).optionCongr = r := by
      rw [map_equiv_removeNone, hr, Equiv.swap_self]
      exact one_mul r
    refine ⟨Equiv.removeNone r, Subtype.ext ?_⟩
    change insert i j (Equiv.removeNone r) = p
    unfold insert
    rw [hq]
    simp only [r, ← Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.refl_trans]
    rw [Equiv.trans_assoc, Equiv.self_trans_symm, Equiv.trans_refl]

-- The two deleted positions lie before all surviving constrained rows.
-- Reindexing the rows and columns therefore preserves their excedances.
private lemma delete_good {m a n : ℕ} (i j : Fin (m+1))
    (hi : i.val = a) (hj : j ≤ i) (q : Equiv.Perm (Fin m)) :
    good (a+1) n (insert i j q) ↔ good a n q := by
  have aux (x : Fin m) (hx : a ≤ x.val) :
      ∀ y : Fin m, i.succAbove x < j.succAbove y ↔ x < y := by
    intro y
    rw [Fin.succAbove_of_le_castSucc i x (by change i.val ≤ x.val; omega)]
    by_cases hy : j ≤ y.castSucc
    · rw [Fin.succAbove_of_le_castSucc _ _ hy, Fin.succ_lt_succ_iff]
    · rw [Fin.succAbove_of_castSucc_lt _ _ (lt_of_not_ge hy)]
      change ¬ j.val ≤ y.val at hy
      change j.val ≤ i.val at hj
      change x.val + 1 < y.val ↔ x.val < y.val
      omega
  have row (x : Fin m) (hx : a ≤ x.val) :
      (i.succAbove x).val = x.val + 1 := by
    rw [Fin.succAbove_of_le_castSucc i x (by change i.val ≤ x.val; omega)]
    rfl
  constructor
  · intro h x hx hl
    have hh := h (i.succAbove x) (by rw [row x hx]; omega)
      (by rw [row x hx]; omega)
    rwa [insert_above, aux x hx, row x hx, show m+1-(x.val+1+2) = m-(x.val+2) by omega] at hh
  · intro h
    refine Fin.succAboveCases i ?_ ?_
    · intro hh
      omega
    · intro x hx hl
      have hx' : a ≤ x.val := by
        by_contra hn
        rw [Fin.succAbove_of_castSucc_lt i x (by change x.val < i.val; omega)] at hx
        change a+1 ≤ x.val at hx
        omega
      rw [insert_above, aux x hx', row x hx', show m+1-(x.val+1+2) = m-(x.val+2) by omega]
      exact h x hx' (by rw [row x hx'] at hl; omega)


private lemma step_data {m a n : ℕ} (ha : a < m) :
    let i : Fin (m+1) := ⟨a, by omega⟩
    let S := {p : Equiv.Perm (Fin (m+1)) // good (a+1) n p}
    let no := {p : S // p.val i ≤ i}
    (Nat.card no : ℤ) = (a+1 : ℤ) * C m a n := by
  classical
  dsimp only
  let i : Fin (m+1) := ⟨a, by omega⟩
  let S := {p : Equiv.Perm (Fin (m+1)) // good (a+1) n p}
  let no := {p : S // p.val i ≤ i}
  let f (z : Fin (a+1) × {q : Equiv.Perm (Fin m) // good a n q}) : no :=
    let j : Fin (m+1) := ⟨z.1.val, by have := z.1.isLt; omega⟩
    ⟨⟨insert i j z.2.val, (delete_good i j rfl (by
      change z.1.val ≤ a
      omega) _).2 z.2.property⟩, by
        change insert i j z.2.val i ≤ i
        rw [insert_at]
        change z.1.val ≤ a
        omega⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      have hp := congrArg (fun p : no => p.val.val) h
      change insert i _ x.2.val = insert i _ y.2.val at hp
      have he := congrArg (fun p : Equiv.Perm (Fin (m+1)) => p i) hp
      simp only [insert_at] at he
      have hxy : x.1 = y.1 := Fin.ext (congrArg (Fin.val : Fin (m+1) → ℕ) he)
      apply Prod.ext hxy
      apply Subtype.ext
      apply (insert_bij i ⟨x.1.val, by have := x.1.isLt; omega⟩).1
      apply Subtype.ext
      simpa only [hxy] using hp
    · rintro ⟨⟨p, hp⟩, hj⟩
      change p i ≤ i at hj
      obtain ⟨q, hq⟩ := (insert_bij i (p i)).2 ⟨p, rfl⟩
      have hq' : insert i (p i) q = p := congrArg Subtype.val hq
      have hqg := (delete_good i (p i) rfl hj q).1 (hq' ▸ hp)
      refine ⟨(⟨(p i).val, by change (p i).val ≤ a at hj; omega⟩, ⟨q, hqg⟩), ?_⟩
      exact Subtype.ext (Subtype.ext hq')
  change (Nat.card no : ℤ) = _
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_fin]
  push_cast
  rfl

private lemma count_step {m a n : ℕ} (ha : a < m) :
    C (m+1) a n =
      if n.testBit (m-(a+1)) then
        C (m+1) (a+1) n - (a+1 : ℤ) * C m a n
      else (a+1 : ℤ) * C m a n := by
  classical
  let i : Fin (m+1) := ⟨a, by omega⟩
  let S := {p : Equiv.Perm (Fin (m+1)) // good (a+1) n p}
  let no := {p : S // p.val i ≤ i}
  let yes := {p : S // ¬ p.val i ≤ i}
  have hno : (Nat.card no : ℤ) = _ := step_data (n := n) ha
  have hadd : (Nat.card S : ℤ) = (Nat.card no : ℤ) + (Nat.card yes : ℤ) := by
    rw [← Nat.card_congr (Equiv.sumCompl (fun p : S => p.val i ≤ i)), Nat.card_sum]
    push_cast
    rfl
  have good_iff (p : Equiv.Perm (Fin (m+1))) :
      good a n p ↔ good (a+1) n p ∧ (i < p i ↔ n.testBit (m-(a+1)) = true) := by
    constructor
    · intro h
      exact ⟨fun x hx => h x (by omega),
        by simpa only [show m+1-(i.val+2) = m-(a+1) by change m+1-(a+2) = m-(a+1); omega]
          using h i (by rfl) (by change a+1 < m+1; omega)⟩
    · rintro ⟨h, hi⟩ x hx hl
      by_cases he : x.val = a
      · have : x = i := Fin.ext he
        subst x
        simpa only [show m+1-(i.val+2) = m-(a+1) by change m+1-(a+2) = m-(a+1); omega] using hi
      · exact h x (by omega) hl
  have identify (b : Bool) (hb : n.testBit (m-(a+1)) = b) :
      C (m+1) a n = (Nat.card {p : S // if b then ¬ p.val i ≤ i else p.val i ≤ i} : ℤ) := by
    unfold C
    congr 1
    apply Nat.card_congr
    refine Equiv.trans (Equiv.subtypeEquivRight good_iff) ?_
    exact
      { toFun := fun ⟨p, h, hi⟩ => ⟨⟨p,h⟩, by cases b <;> simpa [hb, not_le, not_lt] using hi⟩
        invFun := fun ⟨⟨p,h⟩, hi⟩ => ⟨p,h, by cases b <;> simpa [hb, not_le, not_lt] using hi⟩
        left_inv := by rintro ⟨p,h,hi⟩; rfl
        right_inv := fun _ => rfl }
  cases h : n.testBit (m-(a+1))
  · rw [if_neg (by decide), identify false h]
    exact hno
  · rw [if_pos rfl, identify true h]
    change (Nat.card yes : ℤ) = (Nat.card S : ℤ) - _
    omega


private def F (n : ℕ) : ℕ → ℕ → ℤ
  | 0, _ => 1
  | l+1, a =>
    if n.testBit l then
      (a+2 : ℤ) * F n l (a+1) - (a+1 : ℤ) * F n l a
    else (a+1 : ℤ) * F n l a

-- Divide out the number of permutations in the base case with no constrained rows.
private lemma count_F (n l a : ℕ) :
    C (a+l+1) a n = ((a+1).factorial : ℤ) * F n l a := by
  induction l generalizing a with
  | zero =>
    have e : {p : Equiv.Perm (Fin (a+1)) // good a n p} ≃ Equiv.Perm (Fin (a+1)) :=
      Equiv.subtypeUnivEquiv (fun _ i hi hl => by omega)
    simp [C, F, Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_perm]
  | succ l ih =>
    rw [show a+(l+1)+1 = (a+l+1)+1 by omega, count_step (by omega)]
    rw [show a+l+1-(a+1) = l by omega, show a+l+1+1 = (a+1)+l+1 by omega,
      ih a, ih (a+1)]
    simp only [F, Nat.factorial_succ (a+1), Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    split <;> ring

private lemma F_congr {n t l : ℕ} (h : ∀ j < l, n.testBit j = t.testBit j) (a : ℕ) :
    F n l a = F t l a := by
  induction l generalizing a with
  | zero => rfl
  | succ l ih =>
    simp only [F, h l (by omega), ih (fun j hj => h j (by omega))]

private lemma F_zeros {n l : ℕ} (hn : n < 2^l) (d a : ℕ) :
    F n (l+d) a = (a+1 : ℤ)^d * F n l a := by
  induction d with
  | zero => simp
  | succ d ih =>
    have h : n.testBit (l+d) = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (by omega)))
    change F n ((l+d)+1) a = _
    rw [F, h, if_neg (by decide), ih, pow_succ]
    ring

private def len (n : ℕ) : ℕ := if n = 0 then 0 else n.log2+1

private lemma len_lt_pow (n : ℕ) : n < 2^len n := by
  by_cases h : n = 0
  · simp [len, h]
  · simpa [len, h] using Nat.lt_log2_self (n := n)

-- Removing the leading one leaves a possibly zero-padded word.
private lemma F_table (n : ℕ) (a : ℕ) : F n (len n) a = table n (a+1) := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    by_cases hn : n = 0
    · subst n
      simp [len, F, table]
    have hp : 0 < n := Nat.pos_of_ne_zero hn
    let l := n.log2
    let t := tail n
    have hlo : 2^l ≤ n := Nat.log2_self_le hn
    have hup : n < 2^(l+1) := Nat.lt_log2_self (n := n)
    have hn' : n = 2^l+t := by
      change n = 2^l + (n - 2^l)
      omega
    have ht : t < 2^l := by
      rw [pow_succ] at hup
      omega
    have htn : t < n := Nat.sub_lt hp (Nat.two_pow_pos _)
    have hl : len t ≤ l := by
      by_cases hz : t = 0
      · simp [len, hz]
      · have := (Nat.log2_lt hz).2 ht
        simpa [len, hz] using (show t.log2+1 ≤ l by omega)
    let d := l - len t
    have hld : len t + d = l := by omega
    have hz : leadingZeros n = d := by
      by_cases h : t = 0 <;> simp [leadingZeros, len, d, l, t] at h ⊢
      · simp [h]
      · simp [h]
    have bit : n.testBit l = true :=
      Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hlo hup
    have shift (b : ℕ) : F n l b = (b+1 : ℤ)^d * table t (b+1) := by
      rw [F_congr (t := t) (fun j hj => by rw [hn', Nat.testBit_two_pow_add_gt hj]),
        ← hld, F_zeros (len_lt_pow t), ih t htn]
    rw [show len n = l+1 by simp [len, hn, l]]
    simp only [F, bit, if_true, shift]
    conv_rhs => rw [table.eq_def, dif_pos hp, hz]
    push_cast
    simp only [pow_succ]
    change (↑a + 2 : ℤ) * ((↑a + 1 + 1)^d * table t (a+1+1)) -
      (↑a+1) * ((↑a+1)^d * table t (a+1)) = _
    ring

private lemma count_target (n : ℕ) : C (len n + 1) 0 n = excedanceCount n := by
  have hm : (if n = 0 then 1 else n.log2 + 2) = len n + 1 := by
    unfold len
    split <;> simp_all
  unfold C excedanceCount
  generalize (if n = 0 then 1 else n.log2 + 2) = m at hm ⊢
  subst m
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro p
  constructor
  · intro h i
    by_cases hl : i.val+1 < len n+1
    · simpa only [hl, true_and] using h i (Nat.zero_le _) hl
    · have hn : ¬ i < p i := by
        change ¬ i.val < (p i).val
        have := (p i).isLt
        omega
      simp [hl, hn]
  · intro h i _ hl
    simpa only [hl, true_and] using h i

end A357990

theorem OMA.solution : type_of% @OMA.S_oeis_a357990.main := by
  intro n
  rw [← A357990.count_target, ← A357990.F_table n 0]
  simpa using (A357990.count_F n (A357990.len n) 0).symm
