import OMAStatements.S_oeis_a328960
open Finset Multiset

/-!
Both conditions are determined by three part-multiplicity patterns: four distinct
types, three distinct types with a repeated type, or two repeated types.
The counting side uses bounded count vectors for submultisets. The partition
side uses two crossed splits of the multiset and excludes the smaller patterns
by considering the support of each block.

Source: https://oeis.org/A328960
-/

namespace OMA.A328960

open OMA.S_oeis_a328960

/-- The three multiplicity patterns that admit incomparable multiset partitions. -/
def Good (m : Multiset ℕ) : Prop :=
  4 ≤ m.toFinset.card ∨
    (3 ≤ m.toFinset.card ∧ ∃ a, 2 ≤ m.count a) ∨
    ∃ a b, a ≠ b ∧ 2 ≤ m.count a ∧ 2 ≤ m.count b

theorem repeated_iff (m : Multiset ℕ) :
    (∃ a, 2 ≤ m.count a) ↔ m.toFinset.card < m.card := by
  classical
  have hcount : ∀ a ∈ m.toFinset, 1 ≤ m.count a := by
    intro a ha
    exact count_pos.2 (mem_toFinset.1 ha)
  constructor
  · rintro ⟨a, ha⟩
    have ham : a ∈ m.toFinset := mem_toFinset.2
      (count_pos.1 (by omega))
    have hs : (∑ b ∈ m.toFinset, (1 : ℕ)) < ∑ b ∈ m.toFinset, m.count b :=
      Finset.sum_lt_sum hcount ⟨a, ham, by omega⟩
    simpa [toFinset_sum_count_eq] using hs
  · intro h
    by_contra! hn
    have hs : (∑ b ∈ m.toFinset, m.count b) = ∑ b ∈ m.toFinset, (1 : ℕ) :=
      sum_congr rfl fun a ha => by have := hcount a ha; have := hn a; omega
    rw [toFinset_sum_count_eq] at hs
    simp at hs
    omega

private theorem distinct_submultisets (m : Multiset ℕ) :
    m.powerset.toFinset.card = ∏ i ∈ m.toFinset, (m.count i + 1) := by
  have h : m.powerset.toFinset = Finset.Iic m := by
    ext s
    simp [Multiset.mem_powerset]
  rw [h, card_Iic]

private theorem prod_ge {α : Type*} (s : Finset α) (e : α → ℤ)
    (h : ∀ a ∈ s, 0 ≤ e a) :
    (2 : ℤ)^s.card * (2 + ∑ a ∈ s, e a) ≤ 2 * ∏ a ∈ s, (2 + e a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have he : 0 ≤ e a := h a (by simp)
    have hs : ∀ b ∈ s, 0 ≤ e b := fun b hb => h b (by simp [hb])
    have hsum := sum_nonneg hs
    have hcross := mul_nonneg (pow_nonneg (by norm_num : (0 : ℤ) ≤ 2) s.card)
      (mul_nonneg he hsum)
    rw [card_insert_of_notMem ha, prod_insert ha, sum_insert ha, pow_succ]
    calc
      2 ^ s.card * 2 * (2 + (e a + ∑ b ∈ s, e b)) ≤
          (2 + e a) * (2 ^ s.card * (2 + ∑ b ∈ s, e b)) := by nlinarith
      _ ≤ (2 + e a) * (2 * ∏ b ∈ s, (2 + e b)) :=
        mul_le_mul_of_nonneg_left (ih hs) (by omega)
      _ = _ := by ring

private theorem power_bounds (d : ℕ) (hd : 4 ≤ d) :
    (d : ℤ) * ((d : ℤ) - 1) + 2 < (2 : ℤ)^d ∧ 2 * (d : ℤ) ≤ (2 : ℤ)^d := by
  obtain ⟨j, rfl⟩ : ∃ j, d = j + 4 := ⟨d-4, by omega⟩
  clear hd
  induction j with
  | zero => norm_num
  | succ j ih =>
    have he : j+1+4 = j+4+1 := by omega
    change (((j+1+4 : ℕ) : ℤ) * (((j+1+4 : ℕ) : ℤ)-1)+2 < 2^(j+1+4)) ∧
        (2 * ((j+1+4 : ℕ) : ℤ) ≤ 2^(j+1+4))
    rw [he, pow_succ]
    push_cast at *
    constructor
    · nlinarith [ih.1, sq_nonneg (j : ℤ), (show 0 ≤ (j : ℤ) by positivity)]
    · linarith [ih.2, (show 0 ≤ (j : ℤ) by positivity)]

private theorem count_bound (m : Multiset ℕ) :
    (2 : ℤ)^m.toFinset.card * (2 + ((m.card : ℤ) - m.toFinset.card)) ≤
      2 * (m.powerset.toFinset.card : ℤ) := by
  have hsum : (∑ i ∈ m.toFinset, ((m.count i : ℤ)-1)) =
      (m.card : ℤ) - m.toFinset.card := by
    rw [sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    norm_cast
    rw [toFinset_sum_count_eq]
  have h := prod_ge m.toFinset (fun i => (m.count i : ℤ)-1) (fun a ha => by
    have hc := count_pos.2 (mem_toFinset.1 ha)
    omega)
  rw [hsum] at h
  rw [distinct_submultisets]
  push_cast
  convert h using 3
  ring

theorem many_iff_good {m : Multiset ℕ} (hm : m ≠ 0) : ManySub m ↔ Good m := by
  classical
  have hdpos : 0 < m.toFinset.card := card_pos.2 (by simpa using hm)
  have hcard : m.toFinset.card ≤ m.card := toFinset_card_le m
  by_cases h4 : 4 ≤ m.toFinset.card
  · have hh := count_bound m
    obtain ⟨hp, hp'⟩ := power_bounds _ h4
    have hnonneg : (0 : ℤ) ≤ (m.card : ℤ) - m.toFinset.card := by omega
    have hcross := mul_nonneg (sub_nonneg.2 hp') hnonneg
    have hM : ManySub m := by
      unfold ManySub
      nlinarith
    exact iff_of_true hM (Or.inl h4)
  · by_cases h3 : m.toFinset.card = 3
    · have hGood : Good m ↔ ∃ a, 2 ≤ m.count a := by
        constructor
        · rintro (h | ⟨_, h⟩ | ⟨a,b,_,ha,_⟩)
          · omega
          · exact h
          · exact ⟨a, ha⟩
        · intro h
          exact Or.inr (Or.inl ⟨by omega, h⟩)
      rw [hGood, repeated_iff]
      by_cases hmore : 3 < m.card
      · have hbound := count_bound m
        rw [h3] at hbound
        norm_num at hbound
        exact iff_of_true (by unfold ManySub; rw [h3]; omega) (by omega)
      · have hN : m.card = 3 := by omega
        have hnone : ¬∃ a, 2 ≤ m.count a := by rw [repeated_iff, h3, hN]; decide
        have hs : (∏ i ∈ m.toFinset, (m.count i + 1)) = 2^3 := by
          calc
            _ = ∏ _ ∈ m.toFinset, 2 := prod_congr rfl fun a ha => by
              have hp := count_pos.2 (mem_toFinset.1 ha)
              have hsmall : m.count a < 2 := by by_contra! hn; exact hnone ⟨a, hn⟩
              omega
            _ = _ := by simp [h3]
        unfold ManySub
        rw [distinct_submultisets, hs, h3, hN]
        norm_num
    · by_cases h2 : m.toFinset.card = 2
      · obtain ⟨a,b,hab,hs⟩ := Finset.card_eq_two.1 h2
        have hNa : 1 ≤ m.count a := count_pos.2 (mem_toFinset.1 (by simp [hs]))
        have hNb : 1 ≤ m.count b := count_pos.2 (mem_toFinset.1 (by simp [hs]))
        have hN : m.card = m.count a + m.count b := by
          rw [← toFinset_sum_count_eq m, hs, sum_insert (by simpa using hab),
            Finset.sum_singleton]
        have hpow : m.powerset.toFinset.card = (m.count a + 1) * (m.count b + 1) := by
          rw [distinct_submultisets, hs, prod_insert (by simpa using hab),
            Finset.prod_singleton]
        have hG : Good m ↔ 2 ≤ m.count a ∧ 2 ≤ m.count b := by
          constructor
          · rintro (h | ⟨h,_⟩ | ⟨u,v,huv,hu,hv⟩)
            · omega
            · omega
            · have hum : u ∈ m.toFinset := mem_toFinset.2
                (count_pos.1 (by omega))
              have hvm : v ∈ m.toFinset := mem_toFinset.2
                (count_pos.1 (by omega))
              simp only [hs, Finset.mem_insert, Finset.mem_singleton] at hum hvm
              rcases hum with rfl|rfl <;> rcases hvm with rfl|rfl <;> simp_all
          · intro h
            exact Or.inr (Or.inr ⟨a,b,hab,h.1,h.2⟩)
        rw [hG]
        unfold ManySub
        rw [hpow, hN, h2]
        push_cast
        constructor
        · intro h
          by_cases hA : m.count a = 1
          · rw [hA] at h
            norm_num at h
            omega
          · by_cases hB : m.count b = 1
            · rw [hB] at h
              norm_num at h
              omega
            · exact ⟨by omega, by omega⟩
        · rintro ⟨ha,hb⟩
          have ha' : 0 < (m.count a : ℤ)-1 := by omega
          have hb' : 0 < (m.count b : ℤ)-1 := by omega
          nlinarith [mul_pos ha' hb']
      · have h1 : m.toFinset.card = 1 := by omega
        obtain ⟨a,ha⟩ := Finset.card_eq_one.1 h1
        have hmcard : m.card = m.count a := by
          rw [← Multiset.toFinset_sum_count_eq m, ha, Finset.sum_singleton]
        have hpow : m.powerset.toFinset.card = m.count a + 1 := by
          rw [distinct_submultisets, ha, Finset.prod_singleton]
        have hfalse : ¬ ManySub m := by
          unfold ManySub
          rw [hpow, hmcard, h1]
          omega
        refine iff_of_false hfalse ?_
        rintro (h | ⟨h,_⟩ | ⟨u,v,huv,hu,hv⟩)
        · omega
        · omega
        · have hum : u ∈ m.toFinset := mem_toFinset.2
            (count_pos.1 (by omega))
          have hvm : v ∈ m.toFinset := mem_toFinset.2
            (count_pos.1 (by omega))
          simp only [ha, Finset.mem_singleton] at hum hvm
          exact huv (hum.trans hvm.symm)

end OMA.A328960

namespace OMA.A328960

open OMA.S_oeis_a328960

private theorem opposite_le {A B C D m : Multiset ℕ}
    (hs : A+B = m) (ht : C+D=m) (hl : C ≤ A) : B ≤ D := by
  rw [le_iff_count] at hl ⊢
  intro x
  have h₁ := congrArg (count x) hs
  have h₂ := congrArg (count x) ht
  simp only [count_add] at h₁ h₂
  have h₃ := hl x
  omega

/-- Four count witnesses are enough to certify the two crossed partitions. -/
private theorem two_splits {m A C : Multiset ℕ} (hA : A ≤ m) (hC : C ≤ m)
    (h₁ : ∃ i, C.count i < A.count i)
    (h₂ : ∃ i, m.count i < A.count i + C.count i)
    (h₃ : ∃ i, A.count i + C.count i < m.count i)
    (h₄ : ∃ i, A.count i < C.count i) : HasIncomparablePair m := by
  let B := m - A
  let D := m - C
  have hs : A + B = m := by simpa [B, add_comm] using Multiset.sub_add_cancel hA
  have ht : C + D = m := by simpa [D, add_comm] using Multiset.sub_add_cancel hC
  have hAC : ¬A ≤ C := by
    rintro h
    obtain ⟨i, hi⟩ := h₁
    exact hi.not_ge (count_le_of_le i h)
  have hAD : ¬A ≤ D := by
    intro h
    obtain ⟨i, hi⟩ := h₂
    have hp := count_le_of_le i h
    have ht' := congrArg (count i) ht
    simp only [count_add] at ht'
    omega
  have hBC : ¬B ≤ C := by
    intro h
    obtain ⟨i, hi⟩ := h₃
    have hp := count_le_of_le i h
    have hs' := congrArg (count i) hs
    simp only [count_add] at hs'
    omega
  have hBD : ¬B ≤ D := by
    intro h
    obtain ⟨i, hi⟩ := h₄
    have hp := count_le_of_le i h
    have hs' := congrArg (count i) hs
    have ht' := congrArg (count i) ht
    simp only [count_add] at hs' ht'
    omega
  have hCA : ¬C ≤ A := fun h => hBD (opposite_le hs ht h)
  have hDA : ¬D ≤ A := fun h => hBC (opposite_le hs (by simpa [add_comm] using ht) h)
  have hCB : ¬C ≤ B := fun h => hAD (opposite_le (by simpa [add_comm] using hs) ht h)
  have hDB : ¬D ≤ B := fun h => hAC (opposite_le
    (by simpa [add_comm] using hs) (by simpa [add_comm] using ht) h)
  have hAz : A ≠ 0 := by intro ha; exact hAC (by simp [ha])
  have hBz : B ≠ 0 := by intro hb; exact hBC (by simp [hb])
  have hCz : C ≠ 0 := by intro hc; exact hCA (by simp [hc])
  have hDz : D ≠ 0 := by intro hd; exact hDA (by simp [hd])
  refine ⟨A ::ₘ {B}, C ::ₘ {D}, ⟨?_, by simpa using hs⟩, ⟨?_, by simpa using ht⟩, ?_⟩
  · intro x hx
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  · intro y hy
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hy
    rcases hy with rfl | rfl <;> assumption
  · intro x hx y hy
    simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
      constructor <;> assumption

theorem good_incomparable {m : Multiset ℕ} (h : Good m) : HasIncomparablePair m := by
  classical
  rcases h with h | ⟨h, a, ha⟩ | ⟨a,b,hab,ha,hb⟩
  · obtain ⟨a, ha, b, hb, c, hc, d, hd, hab, hac, had, hbc, hbd, hcd⟩ :=
      three_lt_card.1 h
    let A := m.filter (fun i => i=a ∨ i=b)
    let C := m.filter (fun i => i=a ∨ i=c)
    refine two_splits (A := A) (C := C) (filter_le _ _) (filter_le _ _)
      ⟨b, ?_⟩ ⟨a, ?_⟩ ⟨d, ?_⟩ ⟨c, ?_⟩
    · simpa [A, C, count_filter, hab.symm, hbc] using
        count_pos.2 (mem_toFinset.1 hb)
    · have hp := count_pos.2 (mem_toFinset.1 ha)
      simp [A, C]
      omega
    · simpa [A, C, count_filter, had.symm, hbd.symm, hcd.symm] using
        count_pos.2 (mem_toFinset.1 hd)
    · simpa [A, C, count_filter, hac.symm, hbc.symm] using
        count_pos.2 (mem_toFinset.1 hc)
  · have ham : a ∈ m.toFinset := mem_toFinset.2
        (count_pos.1 (by omega))
    have hcard : 1 < (m.toFinset.erase a).card := by
      have hp := Finset.card_erase_of_mem ham
      omega
    obtain ⟨b,c,hbm,hcm,hbc⟩ := one_lt_card_iff.1 hcard
    simp only [mem_erase, mem_toFinset] at hbm hcm
    obtain ⟨hba,hb⟩ := hbm
    obtain ⟨hca,hc⟩ := hcm
    let A := ({a} : Multiset ℕ) + m.filter (· = b)
    let C := m.filter (· = a)
    have hAm : A ≤ m := by
      rw [le_iff_count]
      intro i
      by_cases hi : i = a
      · subst i
        simpa [A, count_filter, hba.symm] using (show 1 ≤ m.count a by omega)
      · have h0 : ({a} : Multiset ℕ).count i = 0 :=
          count_eq_zero.2 (by simpa using hi)
        change (count i ({a} + m.filter (· = b))) ≤ m.count i
        rw [count_add, h0, zero_add]
        exact count_le_of_le _ (filter_le _ _)
    refine two_splits (A := A) (C := C) hAm (filter_le _ _)
      ⟨b, ?_⟩ ⟨a, ?_⟩ ⟨c, ?_⟩ ⟨a, ?_⟩
    · simpa [A, C, count_filter, hba, hba.symm] using count_pos.2 hb
    · simp [A, C, hba.symm]
    · simpa [A, C, count_filter, hca, hca.symm, hbc.symm] using
        count_pos.2 hc
    · simp [A, C, hba.symm]
      omega
  · let A := m.filter (· = a)
    let C : Multiset ℕ := {a,b}
    have hCm : C ≤ m := by
      rw [le_iff_count]
      intro i
      by_cases hi : i = a
      · subst i
        simpa [C, hab, hab.symm] using (show 1 ≤ m.count a by omega)
      · by_cases hj : i = b
        · subst i
          simpa [C, hab, hab.symm] using (show 1 ≤ m.count b by omega)
        · simp [C, hi, hj]
    refine two_splits (A := A) (C := C) (filter_le _ _) hCm
      ⟨a, ?_⟩ ⟨a, ?_⟩ ⟨b, ?_⟩ ⟨b, ?_⟩
    · simp [A, C, hab]
      omega
    · simp [A, C, hab]
    · simp [A, C, hab, hab.symm]
      omega
    · simp [A, C, hab, hab.symm]

end OMA.A328960

namespace OMA.A328960

open OMA.S_oeis_a328960

private theorem part_le_sum {x : Multiset ℕ} {P : Multiset (Multiset ℕ)} (hx : x ∈ P) :
    x ≤ P.sum := by
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hx
  rw [Multiset.sum_cons]
  exact le_self_add

private theorem two_parts {P : Multiset (Multiset ℕ)} (h : 2 ≤ P.card) :
    ∃ x y R, P = x ::ₘ y ::ₘ R := by
  obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.1 (by omega : 0 < P.card)
  obtain ⟨T, rfl⟩ := exists_cons_of_mem hx
  have hT : 0 < T.card := by
    simp only [Multiset.card_cons] at h
    omega
  obtain ⟨y, hy⟩ := card_pos_iff_exists_mem.1 hT
  obtain ⟨R, rfl⟩ := exists_cons_of_mem hy
  exact ⟨x, y, R, rfl⟩

private theorem large_parts {m : Multiset ℕ} (hm : m ≠ 0)
    {P Q : Multiset (Multiset ℕ)} (hP : IsMultisetPartition m P) (hQ : IsMultisetPartition m Q)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ x ≤ y ∧ ¬ y ≤ x) :
    2 ≤ P.card ∧ ∀ x ∈ P, 2 ≤ x.card := by
  have hp0 : P ≠ 0 := by
    intro hh
    exact hm (by simpa [hh] using hP.2.symm)
  have hq0 : Q ≠ 0 := by
    intro hh
    exact hm (by simpa [hh] using hQ.2.symm)
  constructor
  · by_contra! hh
    have hp := card_pos.2 hp0
    obtain ⟨x, hx⟩ := card_eq_one.1 (by omega : P.card = 1)
    have hx' : x = m := by simpa [hx] using hP.2
    obtain ⟨y, hy⟩ := exists_mem_of_ne_zero hq0
    have hyx : y ≤ x := by simpa [hQ.2, hx'] using part_le_sum hy
    exact (h x (by simp [hx]) y hy).2 hyx
  · intro x hx
    by_contra! hh
    have hxpos := card_pos.2 (hP.1 x hx)
    obtain ⟨a, ha⟩ := card_eq_one.1 (by omega : x.card = 1)
    have hin : a ∈ Q.sum := by
      rw [hQ.2, ← hP.2]
      exact mem_of_le (part_le_sum hx) (by simp [ha])
    obtain ⟨y, hy, hay⟩ := mem_join.1 hin
    exact (h x hx y hy).1 (ha ▸ singleton_le.2 hay)

private theorem card_sum_ge_four {m : Multiset ℕ} {P : Multiset (Multiset ℕ)}
    (hs : P.sum = m) (hc : 2 ≤ P.card) (h : ∀ x ∈ P, 2 ≤ x.card) : 4 ≤ m.card := by
  obtain ⟨x, y, R, rfl⟩ := two_parts hc
  have hx := h x (by simp)
  have hy := h y (by simp)
  have hc := congrArg Multiset.card hs
  simp only [Multiset.sum_cons, Multiset.card_add] at hc
  omega

private theorem find_part_without {m : Multiset ℕ} {P : Multiset (Multiset ℕ)}
    (hs : P.sum = m) (hc : 2 ≤ P.card) {b : ℕ} (hb : m.count b ≤ 1) :
    ∃ x ∈ P, b ∉ x := by
  by_contra! h
  obtain ⟨x, y, R, rfl⟩ := two_parts hc
  have hx := count_pos.2 (h x (by simp))
  have hy := count_pos.2 (h y (by simp))
  have hc := congrArg (count b) hs
  simp only [Multiset.sum_cons, Multiset.count_add] at hc
  omega

private theorem comparable_one_type {x y : Multiset ℕ} {a : ℕ}
    (hx : ∀ i ∈ x, i = a) (hy : ∀ i ∈ y, i = a) : x ≤ y ∨ y ≤ x := by
  rw [le_iff_count, le_iff_count]
  have zx {i : ℕ} (hi : i ≠ a) : x.count i = 0 :=
    count_eq_zero.2 (fun hm => hi (hx i hm))
  have zy {i : ℕ} (hi : i ≠ a) : y.count i = 0 :=
    count_eq_zero.2 (fun hm => hi (hy i hm))
  rcases le_total (x.count a) (y.count a) with h | h
  · left
    intro i
    by_cases hi : i = a
    · simpa [hi] using h
    · simp [zx hi]
  · right
    intro i
    by_cases hi : i = a
    · simpa [hi] using h
    · simp [zy hi]

private theorem impossible_rare {m : Multiset ℕ} {P Q : Multiset (Multiset ℕ)} {a b : ℕ}
    (hs : P.sum = m) (ht : Q.sum = m)
    (hp : 2 ≤ P.card) (hq : 2 ≤ Q.card)
    (h : ∀ x ∈ P, ∀ y ∈ Q, ¬ x ≤ y ∧ ¬ y ≤ x)
    (hab : ∀ i ∈ m, i = a ∨ i = b) (hb : m.count b ≤ 1) : False := by
  obtain ⟨x, hx, hnx⟩ := find_part_without hs hp hb
  obtain ⟨y, hy, hny⟩ := find_part_without ht hq hb
  have hx' : x ≤ m := hs ▸ part_le_sum hx
  have hy' : y ≤ m := ht ▸ part_le_sum hy
  have hX : ∀ i ∈ x, i = a := fun i hi =>
    (hab i (mem_of_le hx' hi)).resolve_right (fun hh => hnx (hh ▸ hi))
  have hY : ∀ i ∈ y, i = a := fun i hi =>
    (hab i (mem_of_le hy' hi)).resolve_right (fun hh => hny (hh ▸ hi))
  exact (comparable_one_type hX hY).elim (h x hx y hy).1 (h x hx y hy).2

theorem incomparable_good {m : Multiset ℕ} (hm : m ≠ 0) (h : HasIncomparablePair m) : Good m := by
  classical
  obtain ⟨P, Q, hP, hQ, hcross⟩ := h
  obtain ⟨hp, hpsize⟩ := large_parts hm hP hQ hcross
  have hq := (large_parts hm hQ hP (fun y hy x hx => (hcross x hx y hy).symm)).1
  have hsize := card_sum_ge_four hP.2 hp hpsize
  have hdpos : 0 < m.toFinset.card := card_pos.2 (by simpa using hm)
  by_contra hGood
  have hd : m.toFinset.card ≤ 2 := by
    by_contra! h'
    have hh : m.toFinset.card = 3 := by
      have hu : ¬ 4 ≤ m.toFinset.card := fun hu => hGood (Or.inl hu)
      omega
    have hrep := (repeated_iff m).2 (by omega)
    exact hGood (Or.inr (Or.inl ⟨by omega, hrep⟩))
  by_cases hd2 : m.toFinset.card = 2
  · obtain ⟨a,b,hab,hsupp⟩ := Finset.card_eq_two.1 hd2
    have htypes : ∀ i ∈ m, i = a ∨ i = b := fun i hi => by
      simpa [hsupp] using mem_toFinset.2 hi
    have hrare : m.count a ≤ 1 ∨ m.count b ≤ 1 := by
      by_contra! hr
      exact hGood (Or.inr (Or.inr ⟨a,b,hab,hr.1,hr.2⟩))
    rcases hrare with ha | hb
    · exact impossible_rare hP.2 hQ.2 hp hq hcross (fun i hi => (htypes i hi).symm) ha
    · exact impossible_rare hP.2 hQ.2 hp hq hcross htypes hb
  · have hd1 : m.toFinset.card = 1 := by omega
    obtain ⟨a, ha⟩ := Finset.card_eq_one.1 hd1
    have htypes : ∀ i ∈ m, i = a := fun i hi => by
      simpa [ha] using mem_toFinset.2 hi
    obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.1 (by omega : 0 < P.card)
    obtain ⟨y, hy⟩ := card_pos_iff_exists_mem.1 (by omega : 0 < Q.card)
    have hx' : x ≤ m := hP.2 ▸ part_le_sum hx
    have hy' : y ≤ m := hQ.2 ▸ part_le_sum hy
    have hc := comparable_one_type
      (fun i hi => htypes i (mem_of_le hx' hi))
      (fun i hi => htypes i (mem_of_le hy' hi))
    exact hc.elim (hcross x hx y hy).1 (hcross x hx y hy).2

end OMA.A328960

theorem OMA.solution : type_of% @OMA.S_oeis_a328960.main := by
  intro m hm _
  exact OMA.A328960.many_iff_good hm |>.trans ⟨OMA.A328960.good_incomparable,
    OMA.A328960.incomparable_good hm⟩
