import OMAStatements.S_arxiv_2310_09695
open Finset Nat

namespace QuadsProof

open OMA.S_arxiv_2310_09695

/-! ### XOR basics -/

theorem xor_xor_self' (x v : ℕ) : x ^^^ v ^^^ v = x := by
  rw [Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]

theorem xor_inj {x y v : ℕ} (h : x ^^^ v = y ^^^ v) : x = y := by
  calc x = x ^^^ v ^^^ v := (xor_xor_self' x v).symm
    _ = y ^^^ v ^^^ v := by rw [h]
    _ = y := xor_xor_self' y v

theorem xor_lt_of_bit {i v x : ℕ} (hvi : v.testBit i = true)
    (hv : ∀ j, i < j → v.testBit j = false) (hx : x.testBit i = true) : x ^^^ v < x := by
  apply lt_of_testBit i
  · rw [testBit_xor, hx, hvi]
    rfl
  · exact hx
  · intro j hj
    rw [testBit_xor, hv j hj]
    simp

/-! ### The compression -/

/-- `x` is moved: its bit `i` is set and its partner `x ^^^ v` is not in `A`. -/
def mv (i v : ℕ) (A : Finset ℕ) (x : ℕ) : Bool := x.testBit i && decide (x ^^^ v ∉ A)

/-- The fibre `{x, x ^^^ v}` of `x` is full. -/
def fl (v : ℕ) (A : Finset ℕ) (x : ℕ) : Bool := decide (x ^^^ v ∈ A)

def phi (i v : ℕ) (A : Finset ℕ) (x : ℕ) : ℕ := if mv i v A x = true then x ^^^ v else x

/-- The compression of `A` along `v` with respect to the bit `i`. -/
def comp (i v : ℕ) (A : Finset ℕ) : Finset ℕ := A.image (phi i v A)

theorem mv_bit {i v : ℕ} {A : Finset ℕ} {x : ℕ} (h : mv i v A x = true) : x.testBit i = true := by
  unfold mv at h
  exact (Bool.and_eq_true _ _ ▸ h).1

theorem mv_not_mem {i v : ℕ} {A : Finset ℕ} {x : ℕ} (h : mv i v A x = true) : x ^^^ v ∉ A := by
  unfold mv at h
  exact of_decide_eq_true (Bool.and_eq_true _ _ ▸ h).2

theorem fl_mem {v : ℕ} {A : Finset ℕ} {x : ℕ} (h : fl v A x = true) : x ^^^ v ∈ A :=
  of_decide_eq_true h

theorem mv_false_of_mem {i v : ℕ} {A : Finset ℕ} {x : ℕ} (h : x ^^^ v ∈ A) :
    mv i v A x = false := by
  unfold mv
  have h2 : decide (x ^^^ v ∉ A) = false := decide_eq_false (not_not.mpr h)
  rw [h2, Bool.and_false]

theorem mv_eq_bit_of_not_mem {i v : ℕ} {A : Finset ℕ} {x : ℕ} (h : x ^^^ v ∉ A) :
    mv i v A x = x.testBit i := by
  unfold mv
  have h2 : decide (x ^^^ v ∉ A) = true := decide_eq_true h
  rw [h2, Bool.and_true]

theorem phi_injOn (i v : ℕ) (A : Finset ℕ) :
    ∀ x ∈ A, ∀ y ∈ A, phi i v A x = phi i v A y → x = y := by
  intro x hx y hy hxy
  unfold phi at hxy
  by_cases h1 : mv i v A x = true <;> by_cases h2 : mv i v A y = true
  · rw [if_pos h1, if_pos h2] at hxy
    exact xor_inj hxy
  · rw [if_pos h1, if_neg h2] at hxy
    exact absurd (hxy ▸ hy) (mv_not_mem h1)
  · rw [if_neg h1, if_pos h2] at hxy
    exact absurd (hxy ▸ hx) (mv_not_mem h2)
  · rw [if_neg h1, if_neg h2] at hxy
    exact hxy

theorem card_comp (i v : ℕ) (A : Finset ℕ) : (comp i v A).card = A.card :=
  card_image_of_injOn (fun x hx y hy h => phi_injOn i v A x hx y hy h)

theorem phi_le {i v : ℕ} (A : Finset ℕ) (hvi : v.testBit i = true)
    (hv : ∀ j, i < j → v.testBit j = false) (x : ℕ) : phi i v A x ≤ x := by
  unfold phi
  split_ifs with h
  · exact le_of_lt (xor_lt_of_bit hvi hv (mv_bit h))
  · exact le_refl x

theorem sum_comp_lt {i v : ℕ} {A : Finset ℕ} (hvi : v.testBit i = true)
    (hv : ∀ j, i < j → v.testBit j = false) {x : ℕ} (hx : x ∈ A) (hmv : mv i v A x = true) :
    ∑ y ∈ comp i v A, y < ∑ y ∈ A, y := by
  unfold comp
  rw [sum_image (phi_injOn i v A)]
  apply sum_lt_sum (fun y _ => phi_le A hvi hv y)
  refine ⟨x, hx, ?_⟩
  unfold phi
  rw [if_pos hmv]
  exact xor_lt_of_bit hvi hv (mv_bit hmv)

theorem phi_mem {i v : ℕ} {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) : phi i v A x ∈ comp i v A :=
  mem_image_of_mem _ hx

theorem xor_mem_comp {i v : ℕ} {A : Finset ℕ} {x : ℕ} (hx : x ∈ A) (hxv : x ^^^ v ∈ A) :
    x ^^^ v ∈ comp i v A := by
  have h1 : mv i v A (x ^^^ v) = false := by
    apply mv_false_of_mem
    rw [xor_xor_self']
    exact hx
  have h2 : phi i v A (x ^^^ v) = x ^^^ v := by
    unfold phi
    rw [h1]
    rfl
  rw [← h2]
  exact phi_mem hxv

/-! ### Zero-sum quadruples and the injection -/

/-- The ordered quadruples of elements of `A` with XOR zero. -/
def Z (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)

/-- The additive energy of `A`. -/
def E (A : Finset ℕ) : ℕ := (Z A).card

theorem mem_Z {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Z A ↔ t.1 ∈ A ∧ t.2.1 ∈ A ∧ t.2.2.1 ∈ A ∧ t.2.2.2 ∈ A ∧
      t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0 := by
  unfold Z
  rw [mem_filter, mem_product, mem_product, mem_product]
  tauto

def g (i v : ℕ) (A : Finset ℕ) (x : ℕ) (e : Bool) : ℕ :=
  if (mv i v A x != e) = true then x ^^^ v else x

def kk (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  (mv i v A t.1 != mv i v A t.2.1) != (mv i v A t.2.2.1 != mv i v A t.2.2.2)

def e1 (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool := kk i v A t && fl v A t.1
def e2 (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  kk i v A t && !fl v A t.1 && fl v A t.2.1
def e3 (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  kk i v A t && !fl v A t.1 && !fl v A t.2.1 && fl v A t.2.2.1
def e4 (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  kk i v A t && !fl v A t.1 && !fl v A t.2.1 && !fl v A t.2.2.1

def Psi (i v : ℕ) (A : Finset ℕ) (t : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (g i v A t.1 (e1 i v A t), g i v A t.2.1 (e2 i v A t), g i v A t.2.2.1 (e3 i v A t),
    g i v A t.2.2.2 (e4 i v A t))

theorem g_eq (i v : ℕ) (A : Finset ℕ) (x : ℕ) (e : Bool) :
    g i v A x e = x ^^^ (if (mv i v A x != e) = true then v else 0) := by
  unfold g
  split_ifs
  · rfl
  · rw [xor_zero]

theorem g_mem {i v : ℕ} {A : Finset ℕ} {x : ℕ} {e : Bool} (hx : x ∈ A)
    (he : e = true → fl v A x = true) : g i v A x e ∈ comp i v A := by
  cases e with
  | false =>
    have h : g i v A x false = phi i v A x := by
      unfold g phi
      cases mv i v A x <;> rfl
    rw [h]
    exact phi_mem hx
  | true =>
    have hf := fl_mem (he rfl)
    have hm : mv i v A x = false := mv_false_of_mem hf
    have h : g i v A x true = x ^^^ v := by
      unfold g
      rw [hm]
      rfl
    rw [h]
    exact xor_mem_comp hx hf

theorem bool_parity : ∀ ma mb mc md fa fb fc : Bool,
    (((ma != (((ma != mb) != (mc != md)) && fa)) !=
      (mb != (((ma != mb) != (mc != md)) && !fa && fb))) !=
     ((mc != (((ma != mb) != (mc != md)) && !fa && !fb && fc)) !=
      (md != (((ma != mb) != (mc != md)) && !fa && !fb && !fc)))) = false := by
  decide

theorem sflip (v : ℕ) : ∀ c1 c2 c3 c4 : Bool, ((c1 != c2) != (c3 != c4)) = false →
    (if c1 = true then v else 0) ^^^ (if c2 = true then v else 0) ^^^
      (if c3 = true then v else 0) ^^^ (if c4 = true then v else 0) = 0 := by
  intro c1 c2 c3 c4
  cases c1 <;> cases c2 <;> cases c3 <;> cases c4 <;> simp

theorem xor4 (a b c d sa sb sc sd : ℕ) :
    (a ^^^ sa) ^^^ (b ^^^ sb) ^^^ (c ^^^ sc) ^^^ (d ^^^ sd)
      = (a ^^^ b ^^^ c ^^^ d) ^^^ (sa ^^^ sb ^^^ sc ^^^ sd) := by
  ac_rfl

theorem bool4 : ∀ p q r s : Bool, ((p != q) != (r != s)) = (((p ^^ q) ^^ r) ^^ s) := by
  decide

/-- If no fibre of a zero-sum quadruple is full, an even number of its elements is moved. -/
theorem parity_lemma {i v : ℕ} {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ}
    (hz : t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)
    (h1 : fl v A t.1 = false) (h2 : fl v A t.2.1 = false) (h3 : fl v A t.2.2.1 = false)
    (h4 : fl v A t.2.2.2 = false) : kk i v A t = false := by
  have n1 : t.1 ^^^ v ∉ A := of_decide_eq_false h1
  have n2 : t.2.1 ^^^ v ∉ A := of_decide_eq_false h2
  have n3 : t.2.2.1 ^^^ v ∉ A := of_decide_eq_false h3
  have n4 : t.2.2.2 ^^^ v ∉ A := of_decide_eq_false h4
  unfold kk
  rw [mv_eq_bit_of_not_mem n1, mv_eq_bit_of_not_mem n2, mv_eq_bit_of_not_mem n3,
    mv_eq_bit_of_not_mem n4, bool4]
  have h := congrArg (fun z => z.testBit i) hz
  simp only [testBit_xor, zero_testBit] at h
  exact h

theorem Psi_maps (i v : ℕ) (A : Finset ℕ) :
    Set.MapsTo (Psi i v A) (Z A : Set (ℕ × ℕ × ℕ × ℕ)) (Z (comp i v A)) := by
  intro t ht
  have ht' := mem_Z.1 (mem_coe.1 ht)
  obtain ⟨ha, hb, hc, hd, hz⟩ := ht'
  rw [mem_coe, mem_Z]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply g_mem ha
    intro he
    unfold e1 at he
    exact (Bool.and_eq_true _ _ ▸ he).2
  · apply g_mem hb
    intro he
    unfold e2 at he
    exact (Bool.and_eq_true _ _ ▸ he).2
  · apply g_mem hc
    intro he
    unfold e3 at he
    exact (Bool.and_eq_true _ _ ▸ he).2
  · apply g_mem hd
    intro he
    unfold e4 at he
    by_contra hf
    have hf4 : fl v A t.2.2.2 = false := by simpa using hf
    have hk := parity_lemma (i := i) hz (by revert he; cases fl v A t.1 <;> simp)
      (by revert he; cases fl v A t.2.1 <;> simp) (by revert he; cases fl v A t.2.2.1 <;> simp) hf4
    rw [hk] at he
    simp at he
  · show g i v A t.1 (e1 i v A t) ^^^ g i v A t.2.1 (e2 i v A t) ^^^ g i v A t.2.2.1 (e3 i v A t)
      ^^^ g i v A t.2.2.2 (e4 i v A t) = 0
    rw [g_eq, g_eq, g_eq, g_eq, xor4, hz, zero_xor]
    apply sflip
    unfold e1 e2 e3 e4 kk
    exact bool_parity _ _ _ _ _ _ _

theorem g_fiber (i v : ℕ) (A : Finset ℕ) (x : ℕ) (e : Bool) :
    g i v A x e = x ∨ g i v A x e = x ^^^ v := by
  unfold g
  split_ifs
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem fiber_of_g_eq {i v : ℕ} {A : Finset ℕ} {x x' : ℕ} {e e' : Bool}
    (h : g i v A x e = g i v A x' e') : x' = x ∨ x' = x ^^^ v := by
  rcases g_fiber i v A x e with h1 | h1 <;> rcases g_fiber i v A x' e' with h2 | h2
  · left
    rw [← h2, ← h, h1]
  · right
    have h3 : x = x' ^^^ v := by rw [← h1, h, h2]
    rw [h3, xor_xor_self']
  · right
    rw [← h2, ← h, h1]
  · left
    have h3 : x ^^^ v = x' ^^^ v := by rw [← h1, h, h2]
    exact (xor_inj h3).symm

theorem status_eq {i v : ℕ} {A : Finset ℕ} {x x' : ℕ} (hx : x ∈ A) (hx' : x' ∈ A)
    (h : x' = x ∨ x' = x ^^^ v) : mv i v A x' = mv i v A x ∧ fl v A x' = fl v A x := by
  rcases h with rfl | rfl
  · exact ⟨rfl, rfl⟩
  · have hback : x ^^^ v ^^^ v ∈ A := by rw [xor_xor_self']; exact hx
    refine ⟨?_, ?_⟩
    · rw [mv_false_of_mem hback, mv_false_of_mem hx']
    · unfold fl
      rw [decide_eq_true hback, decide_eq_true hx']

theorem g_inj {i v : ℕ} {A : Finset ℕ} {x x' : ℕ} {e : Bool}
    (hm : mv i v A x' = mv i v A x) (h : g i v A x e = g i v A x' e) : x = x' := by
  unfold g at h
  rw [hm] at h
  split_ifs at h
  · exact xor_inj h
  · exact h

theorem Psi_injOn (i v : ℕ) (A : Finset ℕ) :
    Set.InjOn (Psi i v A) (Z A : Set (ℕ × ℕ × ℕ × ℕ)) := by
  intro t ht t' ht' h
  obtain ⟨ha, hb, hc, hd, _⟩ := mem_Z.1 (mem_coe.1 ht)
  obtain ⟨ha', hb', hc', hd', _⟩ := mem_Z.1 (mem_coe.1 ht')
  unfold Psi at h
  rw [Prod.mk.injEq, Prod.mk.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  obtain ⟨m1, f1⟩ := status_eq (i := i) ha ha' (fiber_of_g_eq h1)
  obtain ⟨m2, f2⟩ := status_eq (i := i) hb hb' (fiber_of_g_eq h2)
  obtain ⟨m3, f3⟩ := status_eq (i := i) hc hc' (fiber_of_g_eq h3)
  obtain ⟨m4, _⟩ := status_eq (i := i) hd hd' (fiber_of_g_eq h4)
  have hk : kk i v A t' = kk i v A t := by
    unfold kk
    rw [m1, m2, m3, m4]
  have he1 : e1 i v A t' = e1 i v A t := by
    unfold e1
    rw [hk, f1]
  have he2 : e2 i v A t' = e2 i v A t := by
    unfold e2
    rw [hk, f1, f2]
  have he3 : e3 i v A t' = e3 i v A t := by
    unfold e3
    rw [hk, f1, f2, f3]
  have he4 : e4 i v A t' = e4 i v A t := by
    unfold e4
    rw [hk, f1, f2, f3]
  rw [he1] at h1
  rw [he2] at h2
  rw [he3] at h3
  rw [he4] at h4
  have r1 := g_inj m1 h1
  have r2 := g_inj m2 h2
  have r3 := g_inj m3 h3
  have r4 := g_inj m4 h4
  exact Prod.ext r1 (Prod.ext r2 (Prod.ext r3 r4))

theorem E_le_comp (i v : ℕ) (A : Finset ℕ) : E A ≤ E (comp i v A) :=
  card_le_card_of_injOn (Psi i v A) (Psi_maps i v A) (Psi_injOn i v A)

/-! ### Initial segments are extremal for the energy -/

theorem range_of_downclosed (A : Finset ℕ) (h : ∀ x ∈ A, ∀ y, y < x → y ∈ A) :
    A = range A.card := by
  by_cases hne : A.Nonempty
  · have hm : A.max' hne ∈ A := max'_mem A hne
    have hA : A = range (A.max' hne + 1) := by
      ext x
      rw [mem_range]
      constructor
      · intro hx
        have := le_max' A x hx
        omega
      · intro hx
        rcases Nat.lt_succ_iff_lt_or_eq.1 hx with h1 | h1
        · exact h _ hm x h1
        · rw [h1]
          exact hm
    have hc : A.card = A.max' hne + 1 := by
      conv_lhs => rw [hA]
      exact card_range _
    rw [hc]
    exact hA
  · rw [not_nonempty_iff_eq_empty] at hne
    rw [hne]
    rfl

theorem E_le_range : ∀ (s : ℕ) (A : Finset ℕ), ∑ x ∈ A, x = s →
    E A ≤ E (range A.card) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro A hs
    by_cases hd : ∀ x ∈ A, ∀ y, y < x → y ∈ A
    · rw [← range_of_downclosed A hd]
    · push Not at hd
      obtain ⟨x, hx, y, hyx, hy⟩ := hd
      have hne : x ^^^ y ≠ 0 := by
        intro h0
        have h1 : x = y := by
          calc x = x ^^^ y ^^^ y := (xor_xor_self' x y).symm
            _ = y := by rw [h0, zero_xor]
        omega
      obtain ⟨i, hi, hhi⟩ := exists_most_significant_bit hne
      have hxi : x.testBit i = true := by
        by_contra hc
        have hxf : x.testBit i = false := by simpa using hc
        have hyt : y.testBit i = true := by
          have h1 := hi
          rw [testBit_xor, hxf] at h1
          simpa using h1
        have hlt : x < y := lt_of_testBit i hxf hyt (fun j hj => by
          have h1 := hhi j hj
          rw [testBit_xor] at h1
          revert h1
          cases x.testBit j <;> cases y.testBit j <;> simp)
        omega
      have hxy : x ^^^ (x ^^^ y) = y := by
        rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hmv : mv i (x ^^^ y) A x = true := by
        unfold mv
        rw [hxi, hxy, decide_eq_true hy]
        rfl
      have hlt := sum_comp_lt hi hhi hx hmv
      have h1 := E_le_comp i (x ^^^ y) A
      have h2 := ih (∑ z ∈ comp i (x ^^^ y) A, z) (by omega) (comp i (x ^^^ y) A) rfl
      rw [card_comp] at h2
      exact le_trans h1 h2


/-! ### The bridge between the energy and the number of quads -/

theorem eq_of_xor_zero {c d : ℕ} (h : c ^^^ d = 0) : c = d := by
  calc c = c ^^^ d ^^^ d := (xor_xor_self' c d).symm
    _ = d := by rw [h, zero_xor]

theorem card_swap {α : Type*} [DecidableEq α] (S : Finset α) (f : α → α)
    (P Q : α → Prop) [DecidablePred P] [DecidablePred Q]
    (hf : ∀ x ∈ S, f x ∈ S) (hff : ∀ x ∈ S, f (f x) = x)
    (h : ∀ x ∈ S, P x → Q (f x)) (h' : ∀ x ∈ S, Q x → P (f x)) :
    (S.filter P).card = (S.filter Q).card := by
  apply card_nbij' f f
  · intro x hx
    have hx' := mem_filter.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_filter.2 ⟨hf x hx'.1, h x hx'.1 hx'.2⟩)
  · intro x hx
    have hx' := mem_filter.1 (mem_coe.1 hx)
    exact mem_coe.2 (mem_filter.2 ⟨hf x hx'.1, h' x hx'.1 hx'.2⟩)
  · intro x hx
    exact hff x (mem_filter.1 hx).1
  · intro x hx
    exact hff x (mem_filter.1 hx).1

theorem card_tri {α : Type*} (S : Finset α) (u w : α → ℕ) :
    S.card = (S.filter (fun x => u x < w x)).card + (S.filter (fun x => u x = w x)).card
      + (S.filter (fun x => w x < u x)).card := by
  have h1 := card_filter_add_card_filter_not (s := S) (fun x => u x < w x)
  have h2 := card_filter_add_card_filter_not (s := S.filter (fun x => ¬ u x < w x))
    (fun x => u x = w x)
  rw [filter_filter, filter_filter] at h2
  have e1 : S.filter (fun x => ¬ u x < w x ∧ u x = w x) = S.filter (fun x => u x = w x) := by
    apply filter_congr
    intro x _
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨by omega, h⟩
  have e2 : S.filter (fun x => ¬ u x < w x ∧ ¬ u x = w x) = S.filter (fun x => w x < u x) := by
    apply filter_congr
    intro x _
    constructor
    · intro h
      omega
    · intro h
      exact ⟨by omega, by omega⟩
  rw [e1, e2] at h2
  omega

theorem zs12 {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : b ^^^ a ^^^ c ^^^ d = 0 := by
  rw [← h]
  ac_rfl

theorem zs34 {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : a ^^^ b ^^^ d ^^^ c = 0 := by
  rw [← h]
  ac_rfl

theorem zsP {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : c ^^^ d ^^^ a ^^^ b = 0 := by
  rw [← h]
  ac_rfl

theorem zs23 {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : a ^^^ c ^^^ b ^^^ d = 0 := by
  rw [← h]
  ac_rfl

theorem zsR {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : a ^^^ c ^^^ d ^^^ b = 0 := by
  rw [← h]
  ac_rfl

theorem zsR' {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) : a ^^^ d ^^^ b ^^^ c = 0 := by
  rw [← h]
  ac_rfl

/-- In a zero-sum quadruple, two equal entries force the other two to be equal. -/
theorem zs_ab {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) (hab : a = b) : c = d := by
  subst hab
  rw [Nat.xor_self, Nat.zero_xor] at h
  exact eq_of_xor_zero h

theorem zs_cd {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) (hcd : c = d) : a = b :=
  zs_ab (zsP h) hcd

theorem zs_ac {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) (hac : a = c) : b = d :=
  zs_ab (zs23 h) hac

theorem zs_bc {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) (hbc : b = c) : a = d := by
  have h2 : b ^^^ c ^^^ a ^^^ d = 0 := by
    rw [← h]
    ac_rfl
  exact zs_ab h2 hbc

theorem zs_bd {a b c d : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) (hbd : b = d) : a = c := by
  have h2 : b ^^^ d ^^^ a ^^^ c = 0 := by
    rw [← h]
    ac_rfl
  exact zs_ab h2 hbd

/-- The sorted zero-sum quadruples: the quads. -/
def Qs (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) :=
  (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t : ℕ × ℕ × ℕ × ℕ =>
    t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 ∧
      t.1 ^^^ t.2.1 ^^^ t.2.2.1 ^^^ t.2.2.2 = 0)

theorem quads_eq (A : Finset ℕ) : quads A = (Qs A).card := rfl

theorem mem_Qs {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Qs A ↔ t ∈ Z A ∧ t.1 < t.2.1 ∧ t.2.1 < t.2.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  unfold Qs Z
  rw [mem_filter, mem_filter]
  tauto

def Z1 (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (Z A).filter (fun t => t.1 < t.2.1)
def Z2 (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (Z1 A).filter (fun t => t.2.2.1 < t.2.2.2)
def Z3 (A : Finset ℕ) : Finset (ℕ × ℕ × ℕ × ℕ) := (Z2 A).filter (fun t => t.1 < t.2.2.1)

theorem mem_Z1 {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} : t ∈ Z1 A ↔ t ∈ Z A ∧ t.1 < t.2.1 := by
  unfold Z1
  rw [mem_filter]

theorem mem_Z2 {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Z2 A ↔ t ∈ Z A ∧ t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2 := by
  unfold Z2
  rw [mem_filter, mem_Z1]
  tauto

theorem mem_Z3 {A : Finset ℕ} {t : ℕ × ℕ × ℕ × ℕ} :
    t ∈ Z3 A ↔ t ∈ Z A ∧ t.1 < t.2.1 ∧ t.2.2.1 < t.2.2.2 ∧ t.1 < t.2.2.1 := by
  unfold Z3
  rw [mem_filter, mem_Z2]
  tauto

theorem step1 (A : Finset ℕ) : (Z A).card = 2 * (Z1 A).card + A.card * A.card := by
  have ht := card_tri (Z A) (fun t => t.1) (fun t => t.2.1)
  have hs : ((Z A).filter (fun t => t.1 < t.2.1)).card
      = ((Z A).filter (fun t => t.2.1 < t.1)).card := by
    apply card_swap (Z A) (fun t => (t.2.1, t.1, t.2.2.1, t.2.2.2))
    · intro t ht
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 ht
      exact mem_Z.2 ⟨hb, ha, hc, hd, zs12 hz⟩
    · intro t _
      rfl
    · intro t _ h
      exact h
    · intro t _ h
      exact h
  have hd : ((Z A).filter (fun t => t.1 = t.2.1)).card = A.card * A.card := by
    rw [← card_product]
    apply card_nbij' (fun t => (t.1, t.2.2.1)) (fun p => (p.1, p.1, p.2, p.2))
    · intro t ht
      obtain ⟨hz, _⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨ha, _, hc, _, _⟩ := mem_Z.1 hz
      exact mem_coe.2 (mem_product.2 ⟨ha, hc⟩)
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 (mem_coe.1 hp)
      refine mem_coe.2 (mem_filter.2 ⟨mem_Z.2 ⟨h1, h1, h2, h2, ?_⟩, rfl⟩)
      show p.1 ^^^ p.1 ^^^ p.2 ^^^ p.2 = 0
      rw [Nat.xor_self, Nat.zero_xor, Nat.xor_self]
    · rintro ⟨a, b, c, d⟩ ht
      obtain ⟨hz, hab⟩ := mem_filter.1 ht
      obtain ⟨_, _, _, _, hzz⟩ := mem_Z.1 hz
      have hab' : a = b := hab
      have hcd : c = d := zs_ab hzz hab'
      subst hab' hcd
      rfl
    · intro p _
      rfl
  unfold Z1
  omega

theorem step2 (A : Finset ℕ) : (Z1 A).card = 2 * (Z2 A).card := by
  have ht := card_tri (Z1 A) (fun t => t.2.2.1) (fun t => t.2.2.2)
  have hs : ((Z1 A).filter (fun t => t.2.2.1 < t.2.2.2)).card
      = ((Z1 A).filter (fun t => t.2.2.2 < t.2.2.1)).card := by
    apply card_swap (Z1 A) (fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1))
    · intro t ht
      obtain ⟨hZ, hab⟩ := mem_Z1.1 ht
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      exact mem_Z1.2 ⟨mem_Z.2 ⟨ha, hb, hd, hc, zs34 hz⟩, hab⟩
    · intro t _
      rfl
    · intro t _ h
      exact h
    · intro t _ h
      exact h
  have hd : ((Z1 A).filter (fun t => t.2.2.1 = t.2.2.2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hcd
    obtain ⟨hZ, hab⟩ := mem_Z1.1 ht
    obtain ⟨_, _, _, _, hz⟩ := mem_Z.1 hZ
    have := zs_cd hz hcd
    omega
  unfold Z2
  omega

/-- The number of pairs `a < b` in `A`. -/
def W (A : Finset ℕ) : ℕ := ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2)).card

theorem step3 (A : Finset ℕ) : (Z2 A).card = 2 * (Z3 A).card + W A := by
  have ht := card_tri (Z2 A) (fun t => t.1) (fun t => t.2.2.1)
  have hs : ((Z2 A).filter (fun t => t.1 < t.2.2.1)).card
      = ((Z2 A).filter (fun t => t.2.2.1 < t.1)).card := by
    apply card_swap (Z2 A) (fun t => (t.2.2.1, t.2.2.2, t.1, t.2.1))
    · intro t ht
      obtain ⟨hZ, hab, hcd⟩ := mem_Z2.1 ht
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      exact mem_Z2.2 ⟨mem_Z.2 ⟨hc, hd, ha, hb, zsP hz⟩, hcd, hab⟩
    · intro t _
      rfl
    · intro t _ h
      exact h
    · intro t _ h
      exact h
  have hd : ((Z2 A).filter (fun t => t.1 = t.2.2.1)).card = W A := by
    unfold W
    apply card_nbij' (fun t => (t.1, t.2.1)) (fun p => (p.1, p.2, p.1, p.2))
    · intro t ht
      obtain ⟨hZ2, _⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨hZ, hab, _⟩ := mem_Z2.1 hZ2
      obtain ⟨ha, hb, _, _, _⟩ := mem_Z.1 hZ
      exact mem_coe.2 (mem_filter.2 ⟨mem_product.2 ⟨ha, hb⟩, hab⟩)
    · intro p hp
      obtain ⟨hp1, hlt⟩ := mem_filter.1 (mem_coe.1 hp)
      obtain ⟨h1, h2⟩ := mem_product.1 hp1
      refine mem_coe.2 (mem_filter.2 ⟨mem_Z2.2 ⟨mem_Z.2 ⟨h1, h2, h1, h2, ?_⟩,
        hlt, hlt⟩, rfl⟩)
      show p.1 ^^^ p.2 ^^^ p.1 ^^^ p.2 = 0
      have e : p.1 ^^^ p.2 ^^^ p.1 ^^^ p.2 = (p.1 ^^^ p.1) ^^^ (p.2 ^^^ p.2) := by ac_rfl
      rw [e, Nat.xor_self, Nat.xor_self]
      rfl
    · rintro ⟨a, b, c, d⟩ ht
      obtain ⟨hZ2, hac⟩ := mem_filter.1 ht
      obtain ⟨hZ, _, _⟩ := mem_Z2.1 hZ2
      obtain ⟨_, _, _, _, hz⟩ := mem_Z.1 hZ
      have hac' : a = c := hac
      have hbd : b = d := zs_ac hz hac'
      subst hac' hbd
      rfl
    · intro p _
      rfl
  unfold Z3
  omega

theorem step4 (A : Finset ℕ) : (Z3 A).card = 3 * quads A := by
  rw [quads_eq]
  have ht := card_tri (Z3 A) (fun t => t.2.1) (fun t => t.2.2.1)
  -- b < c : already sorted
  have h1 : (Z3 A).filter (fun t => t.2.1 < t.2.2.1) = Qs A := by
    ext t
    rw [mem_filter, mem_Z3, mem_Qs]
    constructor
    · rintro ⟨⟨hZ, hab, hcd, _⟩, hbc⟩
      exact ⟨hZ, hab, hbc, hcd⟩
    · rintro ⟨hZ, hab, hbc, hcd⟩
      exact ⟨⟨hZ, hab, hcd, by omega⟩, hbc⟩
  -- b = c : impossible
  have h2 : ((Z3 A).filter (fun t => t.2.1 = t.2.2.1)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t ht hbc
    obtain ⟨hZ, hab, hcd, hac⟩ := mem_Z3.1 ht
    obtain ⟨_, _, _, _, hz⟩ := mem_Z.1 hZ
    have := zs_bc hz hbc
    omega
  -- c < b : split by b versus d
  have ht2 := card_tri ((Z3 A).filter (fun t => t.2.2.1 < t.2.1)) (fun t => t.2.1)
    (fun t => t.2.2.2)
  rw [filter_filter, filter_filter, filter_filter] at ht2
  have h3 : ((Z3 A).filter (fun t => t.2.2.1 < t.2.1 ∧ t.2.1 < t.2.2.2)).card = (Qs A).card := by
    apply card_nbij' (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
      (fun t => (t.1, t.2.2.1, t.2.1, t.2.2.2))
    · intro t ht
      obtain ⟨hZ3, hcb, hbd⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨hZ, hab, hcd, hac⟩ := mem_Z3.1 hZ3
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      exact mem_coe.2 (mem_Qs.2 ⟨mem_Z.2 ⟨ha, hc, hb, hd, zs23 hz⟩, hac, hcb, hbd⟩)
    · intro t ht
      obtain ⟨hZ, h12, h23, h34⟩ := mem_Qs.1 (mem_coe.1 ht)
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      refine mem_coe.2 (mem_filter.2 ⟨mem_Z3.2 ⟨mem_Z.2 ⟨ha, hc, hb, hd, zs23 hz⟩,
        ?_, ?_, ?_⟩, ?_, ?_⟩)
      · show t.1 < t.2.2.1
        omega
      · show t.2.1 < t.2.2.2
        omega
      · exact h12
      · exact h23
      · exact h34
    · intro t _
      rfl
    · intro t _
      rfl
  have h4 : ((Z3 A).filter (fun t => t.2.2.1 < t.2.1 ∧ t.2.1 = t.2.2.2)).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro t ht ⟨_, hbd⟩
    obtain ⟨hZ, hab, hcd, hac⟩ := mem_Z3.1 ht
    obtain ⟨_, _, _, _, hz⟩ := mem_Z.1 hZ
    have := zs_bd hz hbd
    omega
  have h5 : ((Z3 A).filter (fun t => t.2.2.1 < t.2.1 ∧ t.2.2.2 < t.2.1)).card = (Qs A).card := by
    apply card_nbij' (fun t => (t.1, t.2.2.1, t.2.2.2, t.2.1))
      (fun t => (t.1, t.2.2.2, t.2.1, t.2.2.1))
    · intro t ht
      obtain ⟨hZ3, hcb, hdb⟩ := mem_filter.1 (mem_coe.1 ht)
      obtain ⟨hZ, hab, hcd, hac⟩ := mem_Z3.1 hZ3
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      exact mem_coe.2 (mem_Qs.2 ⟨mem_Z.2 ⟨ha, hc, hd, hb, zsR hz⟩, hac, hcd, hdb⟩)
    · intro t ht
      obtain ⟨hZ, h12, h23, h34⟩ := mem_Qs.1 (mem_coe.1 ht)
      obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 hZ
      refine mem_coe.2 (mem_filter.2 ⟨mem_Z3.2 ⟨mem_Z.2 ⟨ha, hd, hb, hc, zsR' hz⟩,
        ?_, ?_, ?_⟩, ?_, ?_⟩)
      · show t.1 < t.2.2.2
        omega
      · exact h23
      · exact h12
      · show t.2.1 < t.2.2.2
        omega
      · exact h34
    · intro t _
      rfl
    · intro t _
      rfl
  rw [h1] at ht
  omega

theorem step5 (A : Finset ℕ) : A.card * A.card = A.card + 2 * W A := by
  have ht := card_tri (A ×ˢ A) (fun p => p.1) (fun p => p.2)
  have hs : ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 < p.2)).card
      = ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.2 < p.1)).card := by
    apply card_swap (A ×ˢ A) (fun p => (p.2, p.1))
    · intro p hp
      obtain ⟨h1, h2⟩ := mem_product.1 hp
      exact mem_product.2 ⟨h2, h1⟩
    · intro p _
      rfl
    · intro p _ h
      exact h
    · intro p _ h
      exact h
  have hd : ((A ×ˢ A).filter (fun p : ℕ × ℕ => p.1 = p.2)).card = A.card := by
    apply card_nbij' (fun p => p.1) (fun a => (a, a))
    · intro p hp
      obtain ⟨hp1, _⟩ := mem_filter.1 (mem_coe.1 hp)
      exact mem_coe.2 (mem_product.1 hp1).1
    · intro a ha
      exact mem_coe.2 (mem_filter.2
        ⟨mem_product.2 ⟨mem_coe.1 ha, mem_coe.1 ha⟩, rfl⟩)
    · rintro ⟨a, b⟩ hp
      obtain ⟨_, hab⟩ := mem_filter.1 hp
      have hab' : a = b := hab
      subst hab'
      rfl
    · intro a _
      rfl
  rw [card_product] at ht
  unfold W
  omega

/-- The energy counts every quad 24 times, plus the degenerate quadruples. -/
theorem bridge (A : Finset ℕ) : E A + 2 * A.card = 24 * quads A + 3 * (A.card * A.card) := by
  have h1 := step1 A
  have h2 := step2 A
  have h3 := step3 A
  have h4 := step4 A
  have h5 := step5 A
  unfold E
  omega

/-! ### The complement formula for the energy -/

/-- `#{(a, b, c) ∈ A × B × C : a ^^^ b ^^^ c ∈ D}`. -/
def N4 (A B C D : Finset ℕ) : ℕ :=
  ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C, if a ^^^ b ^^^ c ∈ D then 1 else 0

theorem E_eq_N4 (A : Finset ℕ) : E A = N4 A A A A := by
  unfold E Z N4
  rw [card_filter, sum_product]
  apply sum_congr rfl
  intro a _
  rw [sum_product]
  apply sum_congr rfl
  intro b _
  rw [sum_product]
  apply sum_congr rfl
  intro c _
  have h : ∀ d : ℕ, (a ^^^ b ^^^ c ^^^ d = 0) ↔ d = a ^^^ b ^^^ c := by
    intro d
    constructor
    · intro h
      exact (eq_of_xor_zero h).symm
    · intro h
      rw [h, Nat.xor_self]
  simp only [h]
  rw [sum_ite_eq']

theorem cnt_shift {k : ℕ} {D : Finset ℕ} (hD : D ⊆ range (2 ^ k)) {w : ℕ}
    (hw : w < 2 ^ k) :
    (∑ a ∈ range (2 ^ k), if a ^^^ w ∈ D then 1 else 0) = D.card := by
  rw [← card_filter]
  apply card_nbij' (fun a => a ^^^ w) (fun a => a ^^^ w)
  · intro a ha
    exact mem_coe.2 (mem_filter.1 (mem_coe.1 ha)).2
  · intro y hy
    have hy' := mem_coe.1 hy
    refine mem_coe.2 (mem_filter.2 ⟨?_, ?_⟩)
    · exact mem_range.2 (xor_lt_two_pow (mem_range.1 (hD hy')) hw)
    · rw [xor_xor_self']
      exact hy'
  · intro a _
    exact xor_xor_self' a w
  · intro y _
    exact xor_xor_self' y w

theorem N4_V1 {k : ℕ} {B C D : Finset ℕ} (hB : B ⊆ range (2 ^ k))
    (hC : C ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 (range (2 ^ k)) B C D = B.card * C.card * D.card := by
  unfold N4
  rw [sum_comm]
  have h : ∀ b ∈ B, (∑ a ∈ range (2 ^ k), ∑ c ∈ C,
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = C.card * D.card := by
    intro b hb
    rw [sum_comm]
    have h2 : ∀ c ∈ C, (∑ a ∈ range (2 ^ k),
        if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
      intro c hc
      have hw : b ^^^ c < 2 ^ k :=
        xor_lt_two_pow (mem_range.1 (hB hb)) (mem_range.1 (hC hc))
      have h3 := cnt_shift hD hw
      simp only [xor_assoc]
      exact h3
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
  ring

theorem N4_V2 {k : ℕ} {A C D : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hC : C ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 A (range (2 ^ k)) C D = A.card * C.card * D.card := by
  unfold N4
  have h : ∀ a ∈ A, (∑ b ∈ range (2 ^ k), ∑ c ∈ C,
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = C.card * D.card := by
    intro a ha
    rw [sum_comm]
    have h2 : ∀ c ∈ C, (∑ b ∈ range (2 ^ k),
        if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
      intro c hc
      have hw : a ^^^ c < 2 ^ k :=
        xor_lt_two_pow (mem_range.1 (hA ha)) (mem_range.1 (hC hc))
      have h3 := cnt_shift hD hw
      have e : ∀ b : ℕ, a ^^^ b ^^^ c = b ^^^ (a ^^^ c) := fun b => by ac_rfl
      simp only [e]
      exact h3
    rw [sum_congr rfl h2, sum_const, smul_eq_mul]
  rw [sum_congr rfl h, sum_const, smul_eq_mul]
  ring

theorem N4_V3 {k : ℕ} {A B D : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hB : B ⊆ range (2 ^ k)) (hD : D ⊆ range (2 ^ k)) :
    N4 A B (range (2 ^ k)) D = A.card * B.card * D.card := by
  unfold N4
  have h : ∀ a ∈ A, ∀ b ∈ B, (∑ c ∈ range (2 ^ k),
      if a ^^^ b ^^^ c ∈ D then 1 else 0) = D.card := by
    intro a ha b hb
    have hw : a ^^^ b < 2 ^ k :=
      xor_lt_two_pow (mem_range.1 (hA ha)) (mem_range.1 (hB hb))
    have h3 := cnt_shift hD hw
    have e : ∀ c : ℕ, a ^^^ b ^^^ c = c ^^^ (a ^^^ b) := fun c => xor_comm _ _
    simp only [e]
    exact h3
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb => h a ha b hb))]
  simp only [sum_const, smul_eq_mul]
  ring

theorem N4_V4 {k : ℕ} {A B C : Finset ℕ} (hA : A ⊆ range (2 ^ k))
    (hB : B ⊆ range (2 ^ k)) (hC : C ⊆ range (2 ^ k)) :
    N4 A B C (range (2 ^ k)) = A.card * B.card * C.card := by
  unfold N4
  have h : ∀ a ∈ A, ∀ b ∈ B, ∀ c ∈ C,
      (if a ^^^ b ^^^ c ∈ range (2 ^ k) then 1 else 0) = 1 := by
    intro a ha b hb c hc
    rw [if_pos]
    exact mem_range.2 (xor_lt_two_pow (xor_lt_two_pow
      (mem_range.1 (hA ha)) (mem_range.1 (hB hb))) (mem_range.1 (hC hc)))
  rw [sum_congr rfl (fun a ha => sum_congr rfl (fun b hb =>
    sum_congr rfl (fun c hc => h a ha b hb c hc)))]
  simp only [sum_const, smul_eq_mul, mul_one]
  ring

theorem N4_add1 {S V : Finset ℕ} (hS : S ⊆ V) (B C D : Finset ℕ) :
    N4 (V \ S) B C D + N4 S B C D = N4 V B C D := by
  unfold N4
  exact sum_sdiff hS

theorem N4_add2 {S V : Finset ℕ} (hS : S ⊆ V) (A C D : Finset ℕ) :
    N4 A (V \ S) C D + N4 A S C D = N4 A V C D := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  exact sum_sdiff hS

theorem N4_add3 {S V : Finset ℕ} (hS : S ⊆ V) (A B D : Finset ℕ) :
    N4 A B (V \ S) D + N4 A B S D = N4 A B V D := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  exact sum_sdiff hS

theorem ind_add {S V : Finset ℕ} (hS : S ⊆ V) (x : ℕ) :
    (if x ∈ V \ S then (1 : ℕ) else 0) + (if x ∈ S then 1 else 0) = if x ∈ V then 1 else 0 := by
  by_cases h1 : x ∈ S
  · have h2 : x ∈ V := hS h1
    have h3 : x ∉ V \ S := fun h => (mem_sdiff.1 h).2 h1
    rw [if_neg h3, if_pos h1, if_pos h2]
  · by_cases h2 : x ∈ V
    · have h3 : x ∈ V \ S := mem_sdiff.2 ⟨h2, h1⟩
      rw [if_pos h3, if_neg h1, if_pos h2]
    · have h3 : x ∉ V \ S := fun h => h2 (mem_sdiff.1 h).1
      rw [if_neg h3, if_neg h1, if_neg h2]

theorem N4_add4 {S V : Finset ℕ} (hS : S ⊆ V) (A B C : Finset ℕ) :
    N4 A B C (V \ S) + N4 A B C S = N4 A B C V := by
  unfold N4
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro c _
  exact ind_add hS _

/-- The energies of a set and of its complement in `{0, ..., 2^k - 1}`. -/
theorem complement {k : ℕ} {S : Finset ℕ} (hS : S ⊆ range (2 ^ k)) :
    E (range (2 ^ k) \ S)
        + S.card * (range (2 ^ k) \ S).card * (range (2 ^ k) \ S).card
        + S.card * S.card * S.card
      = (range (2 ^ k) \ S).card * (range (2 ^ k) \ S).card
          * (range (2 ^ k) \ S).card
        + S.card * S.card * (range (2 ^ k) \ S).card + E S := by
  have hS' : range (2 ^ k) \ S ⊆ range (2 ^ k) := sdiff_subset
  have a1 := N4_add1 hS (range (2 ^ k) \ S) (range (2 ^ k) \ S)
    (range (2 ^ k) \ S)
  have m1 := N4_V1 hS' hS' hS'
  have a2 := N4_add2 hS S (range (2 ^ k) \ S) (range (2 ^ k) \ S)
  have m2 := N4_V2 hS hS' hS'
  have a3 := N4_add3 hS S S (range (2 ^ k) \ S)
  have m3 := N4_V3 hS hS hS'
  have a4 := N4_add4 hS S S S
  have m4 := N4_V4 hS hS hS
  rw [E_eq_N4, E_eq_N4]
  omega

theorem xor4c {a b c d s : ℕ} (h : a ^^^ b ^^^ c ^^^ d = 0) :
    (a ^^^ s) ^^^ (b ^^^ s) ^^^ (c ^^^ s) ^^^ (d ^^^ s) = 0 := by
  rw [xor4, h, Nat.zero_xor, Nat.xor_self, Nat.zero_xor, Nat.xor_self]

/-- The energy is invariant under XOR-translation. -/
theorem E_image_xor (s : ℕ) (A : Finset ℕ) : E (A.image (fun x => x ^^^ s)) = E A := by
  unfold E
  have back : ∀ x, x ∈ A.image (fun x => x ^^^ s) → x ^^^ s ∈ A := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    rw [xor_xor_self']
    exact hy
  apply card_nbij' (fun t => (t.1 ^^^ s, t.2.1 ^^^ s, t.2.2.1 ^^^ s, t.2.2.2 ^^^ s))
    (fun t => (t.1 ^^^ s, t.2.1 ^^^ s, t.2.2.1 ^^^ s, t.2.2.2 ^^^ s))
  · intro t ht
    obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_Z.2 ⟨back _ ha, back _ hb, back _ hc, back _ hd, xor4c hz⟩)
  · intro t ht
    obtain ⟨ha, hb, hc, hd, hz⟩ := mem_Z.1 (mem_coe.1 ht)
    exact mem_coe.2 (mem_Z.2 ⟨mem_image_of_mem _ ha, mem_image_of_mem _ hb,
      mem_image_of_mem _ hc, mem_image_of_mem _ hd, xor4c hz⟩)
  · rintro ⟨a, b, c, d⟩ _
    simp only [xor_xor_self']
  · rintro ⟨a, b, c, d⟩ _
    simp only [xor_xor_self']

theorem xor_mask {k x : ℕ} (hx : x < 2 ^ k) : x ^^^ (2 ^ k - 1) = 2 ^ k - 1 - x := by
  apply eq_of_testBit_eq
  intro j
  have e : 2 ^ k - 1 - x = 2 ^ k - (x + 1) := by omega
  rw [testBit_xor, testBit_two_pow_sub_one, e, testBit_two_pow_sub_succ hx]
  by_cases hj : j < k
  · simp [hj]
  · have hxj : x.testBit j = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [hj, hxj]

theorem image_Ico {k p : ℕ} (hp : p ≤ 2 ^ k) :
    (Finset.Ico p (2 ^ k)).image (fun x => x ^^^ (2 ^ k - 1)) = range (2 ^ k - p) := by
  ext y
  rw [mem_image, mem_range]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hx' := mem_Ico.1 hx
    rw [xor_mask hx'.2]
    omega
  · intro hy
    refine ⟨2 ^ k - 1 - y, mem_Ico.2 ⟨by omega, by omega⟩, ?_⟩
    rw [xor_mask (by omega)]
    omega

theorem complement_range {k p : ℕ} (hp : p ≤ 2 ^ k) :
    E (range (2 ^ k - p)) + p * (2 ^ k - p) * (2 ^ k - p) + p * p * p
      = (2 ^ k - p) * (2 ^ k - p) * (2 ^ k - p) + p * p * (2 ^ k - p) + E (range p) := by
  have hS : range p ⊆ range (2 ^ k) := range_mono hp
  have hc := complement hS
  have hsd : range (2 ^ k) \ range p = Finset.Ico p (2 ^ k) := by
    ext x
    rw [mem_sdiff, mem_range, mem_range, mem_Ico]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, h1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h2, by omega⟩
  have hcard : (range (2 ^ k) \ range p).card = 2 ^ k - p := by
    rw [hsd, card_Ico]
  have hE : E (range (2 ^ k) \ range p) = E (range (2 ^ k - p)) := by
    rw [hsd, ← image_Ico hp, E_image_xor]
  rw [hE, hcard, card_range] at hc
  exact hc

/-! ### The formula -/

theorem choose2 (n : ℕ) : (2 : ℤ) * (n.choose 2 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ', choose_one_right]
    push_cast
    linear_combination ih

theorem choose3 (n : ℕ) :
    (6 : ℤ) * (n.choose 3 : ℤ) = (n : ℤ) * ((n : ℤ) - 1) * ((n : ℤ) - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [choose_succ_succ']
    push_cast
    linear_combination 3 * choose2 n + ih

theorem quads_diff {k p : ℕ} (hp : p ≤ 2 ^ k) :
    24 * ((quads (range p) : ℤ) - (quads (range (2 ^ k - p)) : ℤ))
      = ((p : ℤ) - ((2 ^ k - p : ℕ) : ℤ)) *
        ((p : ℤ) ^ 2 + ((2 ^ k - p : ℕ) : ℤ) ^ 2 - 3 * (p : ℤ) - 3 * ((2 ^ k - p : ℕ) : ℤ) + 2) := by
  have hc := complement_range hp
  have bp := bridge (range p)
  have bq := bridge (range (2 ^ k - p))
  rw [card_range] at bp bq
  generalize 2 ^ k - p = q at hc bq ⊢
  have hc' : (E (range q) : ℤ) + (p : ℤ) * q * q + (p : ℤ) * p * p
      = (q : ℤ) * q * q + (p : ℤ) * p * q + (E (range p) : ℤ) := by
    exact_mod_cast hc
  have bp' : (E (range p) : ℤ) + 2 * (p : ℤ)
      = 24 * (quads (range p) : ℤ) + 3 * ((p : ℤ) * p) := by
    exact_mod_cast bp
  have bq' : (E (range q) : ℤ) + 2 * (q : ℤ)
      = 24 * (quads (range q) : ℤ) + 3 * ((q : ℤ) * q) := by
    exact_mod_cast bq
  linear_combination bq' - bp' - hc'

theorem quads_range_eq : ∀ k p : ℕ, p ≤ 2 ^ k → (quads (range p) : ℤ) = Fk k p := by
  intro k
  induction k with
  | zero =>
    intro p hp
    have hp1 : p ≤ 1 := by simpa using hp
    interval_cases p
    · have h0 : quads (range 0) = 0 := by decide
      rw [h0]
      rfl
    · have h1 : quads (range 1) = 0 := by decide
      rw [h1]
      rfl
  | succ k ih =>
    intro p hp
    rw [Fk]
    split_ifs with h
    · exact ih p h
    · have hq : 2 ^ (k + 1) - p ≤ 2 ^ k := by
        rw [pow_succ] at hp ⊢
        omega
      rw [← ih (2 ^ (k + 1) - p) hq]
      have hd := quads_diff hp
      have c2p := choose2 p
      have c3p := choose3 p
      have c2q := choose2 (2 ^ (k + 1) - p)
      have c3q := choose3 (2 ^ (k + 1) - p)
      generalize 2 ^ (k + 1) - p = q at hd c2q c3q ⊢
      have h2 : 2 * (3 * (p.choose 3 : ℤ) - (q : ℤ) * (p.choose 2 : ℤ)
          + (p : ℤ) * (q.choose 2 : ℤ) - 3 * (q.choose 3 : ℤ))
          = 2 * (12 * ((quads (range p) : ℤ) - (quads (range q) : ℤ))) := by
        linear_combination c3p - (q : ℤ) * c2p + (p : ℤ) * c2q - c3q - hd
      have hnum : 3 * (p.choose 3 : ℤ) - (q : ℤ) * (p.choose 2 : ℤ)
          + (p : ℤ) * (q.choose 2 : ℤ) - 3 * (q.choose 3 : ℤ)
          = 12 * ((quads (range p) : ℤ) - (quads (range q) : ℤ)) := by
        linarith
      rw [hnum, Int.mul_ediv_cancel_left _ (by norm_num : (12 : ℤ) ≠ 0)]
      ring

end QuadsProof

theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09695.main := by
  intro n ℓ _
  have hF : (OMA.S_arxiv_2310_09695.quads (range ℓ) : ℤ) = OMA.S_arxiv_2310_09695.F ℓ := by
    unfold OMA.S_arxiv_2310_09695.F
    exact QuadsProof.quads_range_eq ℓ ℓ (Nat.lt_two_pow_self).le
  refine ⟨?_, hF⟩
  intro A _ hcard
  rw [← hF]
  have h1 := QuadsProof.E_le_range _ A rfl
  have b1 := QuadsProof.bridge A
  have b2 := QuadsProof.bridge (range A.card)
  rw [card_range] at b2
  rw [hcard] at h1 b1 b2
  have h3 : OMA.S_arxiv_2310_09695.quads A ≤ OMA.S_arxiv_2310_09695.quads (range ℓ) := by
    omega
  exact_mod_cast h3
