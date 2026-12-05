import OMAReductions.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3
import Mathlib

/-
Step Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R3.H1: hypothesis H1 of
reduction Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R3.

Two-shift alteration. For a shift pair θ = (θ₀, θ₁) in ZMod P × ZMod P keep the points x of A whose
image s_c(x)·x + θ_c(x) lies in the arc [0, l), l = P/64. Every x survives P·l shift pairs, so the kept
sets have total size P·|A|·l. A progression (a, a+d, a+2d) survives at most w(a, d) shift pairs: an arc
of length l ≤ P/2 holds y, y+e at most l − r times and y, y+e, y+2e at most l − 2r times, where
r = min(e.val, P − e.val); the colour patterns give P·(l − 2r) or l·(l − r). The hypothesis then
gives a shift pair whose kept set C has |C| ≥ b + #progressions(C), and deleting the first point of
each progression leaves a progression-free B ⊆ A with b ≤ |B|.
-/

namespace Desk4Arc2

open Finset

-- val_add_cases is copied from the proof of
-- Erdos142.erdos_142.variants.lower.R2.H1.R1.H2.R2.H1.R2.H2.R1.H2.R2.H2.R2.H1 (PR 56571, lane desk-5
-- of Cristian Frunze's fleet).
lemma val_add_cases {p : ℕ} [NeZero p] (a b : ZMod p) :
    (a + b).val = a.val + b.val ∨ (a + b).val + p = a.val + b.val := by
  rw [ZMod.val_add]
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  by_cases h : a.val + b.val < p
  · left; exact Nat.mod_eq_of_lt h
  · right
    have : (a.val + b.val) % p = a.val + b.val - p := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- One step along an arc of length l ≤ P/2: no wrap for a short step, a wrap back for a long one. -/
lemma step {P l : ℕ} [NeZero P] (y e : ZMod P) (hl : 2*l ≤ P) (hy : y.val < l)
    (he : (y+e).val < l) :
    (2*e.val ≤ P → y.val + e.val = (y+e).val) ∧
      (P < 2*e.val → (y+e).val + (P - e.val) = y.val) := by
  have h1 := val_add_cases y e
  have hv := ZMod.val_lt e
  constructor <;> intro h <;> omega

lemma card_arc_le {P l : ℕ} [NeZero P] (t : ZMod P) :
    (univ.filter (fun u : ZMod P => (t+u).val < l)).card ≤ l := by
  calc _ ≤ (range l).card := by
        apply card_le_card_of_injOn (fun u => (t+u).val)
        · intro u hu
          simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
          simp only [coe_range, Set.mem_Iio]
          exact hu
        · intro u1 _ u2 _ h
          exact add_left_cancel (ZMod.val_injective P h)
    _ = l := card_range l

lemma le_card_arc {P l : ℕ} [NeZero P] (t : ZMod P) (hl : l ≤ P) :
    l ≤ (univ.filter (fun u : ZMod P => (t+u).val < l)).card := by
  calc l = (range l).card := (card_range l).symm
    _ ≤ _ := by
      apply card_le_card_of_injOn (fun k : ℕ => (k : ZMod P) - t)
      · intro k hk
        have hk' : k < l := by simpa using hk
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        show (t + ((k : ZMod P) - t)).val < l
        rw [add_sub_cancel, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
        exact hk'
      · intro k1 hk1 k2 hk2 h
        have hk1' : k1 < l := by simpa using hk1
        have hk2' : k2 < l := by simpa using hk2
        have h' : (k1 : ZMod P) = k2 := by simpa using h
        have := congrArg ZMod.val h'
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at this

lemma card_arc2_le {P l : ℕ} [NeZero P] (hl : 2*l ≤ P) (t e : ZMod P) :
    (univ.filter (fun u : ZMod P => (t+u).val < l ∧ (t+u+e).val < l)).card ≤
      l - min e.val (P - e.val) := by
  by_cases hv : 2*e.val ≤ P
  · rw [min_eq_left (by omega)]
    calc _ ≤ (range (l - e.val)).card := by
          apply card_le_card_of_injOn (fun u => (t+u).val)
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            have := (step (t+u) e hl hu.1 hu.2).1 hv
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u1 _ u2 _ h
            exact add_left_cancel (ZMod.val_injective P h)
      _ = _ := card_range _
  · rw [min_eq_right (by omega)]
    calc _ ≤ (range (l - (P - e.val))).card := by
          apply card_le_card_of_injOn (fun u => (t+u+e).val)
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            have := (step (t+u) e hl hu.1 hu.2).2 (by omega)
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u1 _ u2 _ h
            exact add_left_cancel (add_right_cancel (ZMod.val_injective P h))
      _ = _ := card_range _

lemma card_arc3_le {P l : ℕ} [NeZero P] (hl : 2*l ≤ P) (t e : ZMod P) :
    (univ.filter (fun u : ZMod P => (t+u).val < l ∧ (t+u+e).val < l ∧ (t+u+e+e).val < l)).card ≤
      l - 2 * min e.val (P - e.val) := by
  by_cases hv : 2*e.val ≤ P
  · rw [min_eq_left (by omega)]
    calc _ ≤ (range (l - 2 * e.val)).card := by
          apply card_le_card_of_injOn (fun u => (t+u).val)
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            have h1 := (step (t+u) e hl hu.1 hu.2.1).1 hv
            have h2 := (step (t+u+e) e hl hu.2.1 hu.2.2).1 hv
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u1 _ u2 _ h
            exact add_left_cancel (ZMod.val_injective P h)
      _ = _ := card_range _
  · rw [min_eq_right (by omega)]
    calc _ ≤ (range (l - 2 * (P - e.val))).card := by
          apply card_le_card_of_injOn (fun u => (t+u+e+e).val)
          · intro u hu
            simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu
            have h1 := (step (t+u) e hl hu.1 hu.2.1).2 (by omega)
            have h2 := (step (t+u+e) e hl hu.2.1 hu.2.2).2 (by omega)
            simp only [coe_range, Set.mem_Iio]
            omega
          · intro u1 _ u2 _ h
            exact add_left_cancel (add_right_cancel (add_right_cancel (ZMod.val_injective P h)))
      _ = _ := card_range _

/-- The shift of colour b. -/
def sel {P : ℕ} (b : Bool) (θ : ZMod P × ZMod P) : ZMod P := cond b θ.2 θ.1

lemma card_sel1 {P : ℕ} [NeZero P] (U : ZMod P → Prop) [DecidablePred U] (b : Bool) :
    (univ.filter (fun θ : ZMod P × ZMod P => U (sel b θ))).card = P * (univ.filter U).card := by
  cases b
  · show (univ.filter (fun θ : ZMod P × ZMod P => U θ.1)).card = _
    rw [← univ_product_univ, filter_product_left, card_product, card_univ, ZMod.card, mul_comm]
  · show (univ.filter (fun θ : ZMod P × ZMod P => U θ.2)).card = _
    rw [← univ_product_univ, filter_product_right, card_product, card_univ, ZMod.card]

lemma card_sel2 {P : ℕ} [NeZero P] (U W : ZMod P → Prop) [DecidablePred U] [DecidablePred W]
    (b b' : Bool) (hb : b ≠ b') :
    (univ.filter (fun θ : ZMod P × ZMod P => U (sel b θ) ∧ W (sel b' θ))).card =
      (univ.filter U).card * (univ.filter W).card := by
  cases b <;> cases b'
  · exact absurd rfl hb
  · show (univ.filter (fun θ : ZMod P × ZMod P => U θ.1 ∧ W θ.2)).card = _
    rw [← univ_product_univ, filter_product, card_product]
  · show (univ.filter (fun θ : ZMod P × ZMod P => U θ.2 ∧ W θ.1)).card = _
    rw [filter_congr (fun θ _ => and_comm), ← univ_product_univ, filter_product, card_product,
      mul_comm]
  · exact absurd rfl hb

/-- The arc kernel r of the target. -/
def rr (P : ℕ) (c : ℕ → Bool) (s₀ s₁ : ZMod P) (x d : ℕ) : ℕ :=
  let v := ((if c x then s₁ else s₀) * (d : ZMod P)).val
  min v (P-v)

/-- The weight w of the target. -/
def ww (P l : ℕ) (c : ℕ → Bool) (s₀ s₁ : ZMod P) (x d : ℕ) : ℕ :=
  let y := x+d; let z := y+d
  if c x = c y then
    if c x = c z then P*(l-2*rr P c s₀ s₁ x d) else l*(l-rr P c s₀ s₁ x d)
  else if c x = c z then l*(l-rr P c s₀ s₁ x (2*d)) else l*(l-rr P c s₀ s₁ y d)

/-- Point x survives the shift pair θ: its colour's image lands in the arc [0, l). -/
def keep (P l : ℕ) (c : ℕ → Bool) (s₀ s₁ : ZMod P) (θ : ZMod P × ZMod P) (x : ℕ) : Prop :=
  ((if c x then s₁ else s₀) * (x : ZMod P) + sel (c x) θ).val < l

instance (P l : ℕ) (c : ℕ → Bool) (s₀ s₁ : ZMod P) (θ : ZMod P × ZMod P) :
    DecidablePred (keep P l c s₀ s₁ θ) := fun x => by unfold keep; infer_instance

lemma bool3 : ∀ a b c : Bool, a ≠ b → a ≠ c → b = c := by decide

lemma triple_count {P l : ℕ} [NeZero P] (hl : 2*l ≤ P) (c : ℕ → Bool) (s₀ s₁ : ZMod P) (x d : ℕ) :
    (univ.filter (fun θ : ZMod P × ZMod P => keep P l c s₀ s₁ θ x ∧ keep P l c s₀ s₁ θ (x+d) ∧
      keep P l c s₀ s₁ θ (x+2*d))).card ≤ ww P l c s₀ s₁ x d := by
  have e2 : x+d+d = x+2*d := by ring
  by_cases h1 : c x = c (x+d)
  · by_cases h2 : c x = c (x+2*d)
    · have hw : ww P l c s₀ s₁ x d = P*(l-2*rr P c s₀ s₁ x d) := by
        simp only [ww, e2]; rw [if_pos h1, if_pos h2]
      rw [hw]
      set S := (if c x then s₁ else s₀) with hS
      have e := card_sel1 (fun u : ZMod P =>
        (S*x+u).val < l ∧ (S*x+u+S*d).val < l ∧ (S*x+u+S*d+S*d).val < l) (c x)
      refine le_trans (card_le_card ?_)
        (e.le.trans (Nat.mul_le_mul_left _ (card_arc3_le hl (S*(x : ZMod P)) (S*(d : ZMod P)))))
      intro θ hθ
      simp only [mem_filter, mem_univ, true_and] at hθ ⊢
      obtain ⟨k1, k2, k3⟩ := hθ
      unfold keep at k1 k2 k3
      rw [← h1] at k2
      rw [← h2] at k3
      refine ⟨k1, ?_, ?_⟩
      · rw [show S*x + sel (c x) θ + S*d = S*((x+d : ℕ) : ZMod P) + sel (c x) θ by
          push_cast; ring]
        exact k2
      · rw [show S*x + sel (c x) θ + S*d + S*d = S*((x+2*d : ℕ) : ZMod P) + sel (c x) θ by
          push_cast; ring]
        exact k3
    · have hw : ww P l c s₀ s₁ x d = l*(l-rr P c s₀ s₁ x d) := by
        simp only [ww, e2]; rw [if_pos h1, if_neg h2]
      rw [hw]
      set S := (if c x then s₁ else s₀) with hS
      set S' := (if c (x+2*d) then s₁ else s₀) with hS'
      have e := card_sel2 (fun u : ZMod P => (S*x+u).val < l ∧ (S*x+u+S*d).val < l)
        (fun u : ZMod P => (S'*((x+2*d : ℕ) : ZMod P)+u).val < l) (c x) (c (x+2*d)) h2
      refine le_trans (card_le_card ?_) (e.le.trans ?_)
      · intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        obtain ⟨k1, k2, k3⟩ := hθ
        unfold keep at k1 k2 k3
        rw [← h1] at k2
        refine ⟨⟨k1, ?_⟩, k3⟩
        rw [show S*x + sel (c x) θ + S*d = S*((x+d : ℕ) : ZMod P) + sel (c x) θ by
          push_cast; ring]
        exact k2
      · rw [mul_comm l]
        exact Nat.mul_le_mul (card_arc2_le hl (S*(x : ZMod P)) (S*(d : ZMod P)))
          (card_arc_le (S'*((x+2*d : ℕ) : ZMod P)))
  · by_cases h2 : c x = c (x+2*d)
    · have hw : ww P l c s₀ s₁ x d = l*(l-rr P c s₀ s₁ x (2*d)) := by
        simp only [ww, e2]; rw [if_neg h1, if_pos h2]
      rw [hw]
      set S := (if c x then s₁ else s₀) with hS
      set S' := (if c (x+d) then s₁ else s₀) with hS'
      have e := card_sel2
        (fun u : ZMod P => (S*x+u).val < l ∧ (S*x+u+S*((2*d : ℕ) : ZMod P)).val < l)
        (fun u : ZMod P => (S'*((x+d : ℕ) : ZMod P)+u).val < l) (c x) (c (x+d)) h1
      refine le_trans (card_le_card ?_) (e.le.trans ?_)
      · intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        obtain ⟨k1, k2, k3⟩ := hθ
        unfold keep at k1 k2 k3
        rw [← h2] at k3
        refine ⟨⟨k1, ?_⟩, k2⟩
        rw [show S*x + sel (c x) θ + S*((2*d : ℕ) : ZMod P) =
            S*((x+2*d : ℕ) : ZMod P) + sel (c x) θ by push_cast; ring]
        exact k3
      · rw [mul_comm l]
        exact Nat.mul_le_mul (card_arc2_le hl (S*(x : ZMod P)) (S*((2*d : ℕ) : ZMod P)))
          (card_arc_le (S'*((x+d : ℕ) : ZMod P)))
    · have hw : ww P l c s₀ s₁ x d = l*(l-rr P c s₀ s₁ (x+d) d) := by
        simp only [ww, e2]; rw [if_neg h1, if_neg h2]
      rw [hw]
      have h3 : c (x+d) = c (x+2*d) := bool3 _ _ _ h1 h2
      set S := (if c (x+d) then s₁ else s₀) with hS
      set S' := (if c x then s₁ else s₀) with hS'
      have e := card_sel2
        (fun u : ZMod P => (S*((x+d : ℕ) : ZMod P)+u).val < l ∧
          (S*((x+d : ℕ) : ZMod P)+u+S*d).val < l)
        (fun u : ZMod P => (S'*x+u).val < l) (c (x+d)) (c x) (Ne.symm h1)
      refine le_trans (card_le_card ?_) (e.le.trans ?_)
      · intro θ hθ
        simp only [mem_filter, mem_univ, true_and] at hθ ⊢
        obtain ⟨k1, k2, k3⟩ := hθ
        unfold keep at k1 k2 k3
        rw [← h3] at k3
        refine ⟨⟨k2, ?_⟩, k1⟩
        rw [show S*((x+d : ℕ) : ZMod P) + sel (c (x+d)) θ + S*d =
            S*((x+2*d : ℕ) : ZMod P) + sel (c (x+d)) θ by push_cast; ring]
        exact k3
      · rw [mul_comm l]
        exact Nat.mul_le_mul (card_arc2_le hl (S*((x+d : ℕ) : ZMod P)) (S*(d : ZMod P)))
          (card_arc_le (S'*(x : ZMod P)))

/-- The 3-term progressions (a, a+d, a+2d) of A with 1 ≤ d ≤ N. -/
def T (N : ℕ) (A : Finset ℕ) : Finset (ℕ × ℕ) :=
  (A ×ˢ Icc 1 N).filter (fun p => p.1+p.2 ∈ A ∧ p.1+2*p.2 ∈ A)

/-- Deleting the first point of each progression of C leaves a progression-free set. -/
lemma delete {N b : ℕ} {C : Finset ℕ} (h : b + (T N C).card ≤ C.card) :
    ∃ B ⊆ C, b ≤ B.card ∧ (T N B).card = 0 := by
  refine ⟨C \ (T N C).image Prod.fst, sdiff_subset, ?_, ?_⟩
  · have h1 := le_card_sdiff ((T N C).image Prod.fst) C
    have h2 := card_image_le (s := T N C) (f := Prod.fst)
    omega
  · rw [card_eq_zero, T, filter_eq_empty_iff]
    rintro ⟨a, d⟩ hp ⟨hb1, hb2⟩
    simp only [mem_product] at hp
    have ha := hp.1
    rw [mem_sdiff] at ha hb1 hb2
    apply ha.2
    rw [mem_image]
    refine ⟨(a, d), ?_, rfl⟩
    simp only [T, mem_filter, mem_product]
    exact ⟨⟨ha.1, hp.2⟩, hb1.1, hb2.1⟩

theorem core (N : ℕ) (A : Finset ℕ) (P : ℕ) [hP : NeZero P] (c : ℕ → Bool) (s₀ s₁ : ZMod P)
    (l b : ℕ) (hl : 2*l ≤ P)
    (h : P^2*b + (∑ p ∈ T N A, ww P l c s₀ s₁ p.1 p.2) ≤ P*A.card*l) :
    ∃ B ⊆ A, b ≤ B.card ∧ (T N B).card = 0 := by
  have hP0 : 0 < P := Nat.pos_of_ne_zero hP.out
  let C : ZMod P × ZMod P → Finset ℕ := fun θ => A.filter (keep P l c s₀ s₁ θ)
  have tot : P*A.card*l ≤ ∑ θ : ZMod P × ZMod P, (C θ).card := by
    have hsw : (∑ θ : ZMod P × ZMod P, (C θ).card) =
        ∑ x ∈ A, (univ.filter (fun θ : ZMod P × ZMod P => keep P l c s₀ s₁ θ x)).card := by
      simp only [C, card_filter]
      rw [sum_comm]
    rw [hsw]
    have each : ∀ x ∈ A, P*l ≤
        (univ.filter (fun θ : ZMod P × ZMod P => keep P l c s₀ s₁ θ x)).card := by
      intro x _
      have e := card_sel1 (fun u => ((if c x then s₁ else s₀) * (x : ZMod P) + u).val < l) (c x)
      have e' : (univ.filter (fun θ : ZMod P × ZMod P => keep P l c s₀ s₁ θ x)) =
          (univ.filter (fun θ : ZMod P × ZMod P =>
            (fun u => ((if c x then s₁ else s₀) * (x : ZMod P) + u).val < l) (sel (c x) θ))) := rfl
      rw [e', e]
      exact Nat.mul_le_mul_left _ (le_card_arc _ (by omega))
    calc P*A.card*l = ∑ x ∈ A, P*l := by rw [sum_const, smul_eq_mul]; ring
      _ ≤ _ := sum_le_sum each
  have trip : (∑ θ : ZMod P × ZMod P, (T N (C θ)).card) ≤ ∑ p ∈ T N A, ww P l c s₀ s₁ p.1 p.2 := by
    calc (∑ θ : ZMod P × ZMod P, (T N (C θ)).card)
        ≤ ∑ θ : ZMod P × ZMod P, ((T N A).filter (fun p => keep P l c s₀ s₁ θ p.1 ∧
            keep P l c s₀ s₁ θ (p.1+p.2) ∧ keep P l c s₀ s₁ θ (p.1+2*p.2))).card := by
          apply sum_le_sum
          intro θ _
          apply card_le_card
          intro p hp
          simp only [T, C, mem_filter, mem_product] at hp ⊢
          exact ⟨⟨⟨hp.1.1.1, hp.1.2⟩, hp.2.1.1, hp.2.2.1⟩, hp.1.1.2, hp.2.1.2, hp.2.2.2⟩
      _ = ∑ p ∈ T N A, (univ.filter (fun θ : ZMod P × ZMod P => keep P l c s₀ s₁ θ p.1 ∧
            keep P l c s₀ s₁ θ (p.1+p.2) ∧ keep P l c s₀ s₁ θ (p.1+2*p.2))).card := by
          simp only [card_filter]
          rw [sum_comm]
      _ ≤ _ := sum_le_sum (fun p _ => triple_count hl c s₀ s₁ p.1 p.2)
  have hex : ∃ θ : ZMod P × ZMod P, b + (T N (C θ)).card ≤ (C θ).card := by
    by_contra hne
    simp only [not_exists, not_le] at hne
    have hsum : (∑ θ : ZMod P × ZMod P, ((C θ).card + 1)) ≤
        ∑ θ : ZMod P × ZMod P, (b + (T N (C θ)).card) := sum_le_sum (fun θ _ => hne θ)
    rw [sum_add_distrib, sum_add_distrib, sum_const, sum_const, card_univ, Fintype.card_prod,
      ZMod.card, smul_eq_mul, smul_eq_mul] at hsum
    have hPP : 0 < P*P := Nat.mul_pos hP0 hP0
    have hsq : P^2 = P*P := sq P
    rw [hsq] at h
    nlinarith
  obtain ⟨θ, hθ⟩ := hex
  obtain ⟨B, hBC, hbB, hB0⟩ := delete hθ
  exact ⟨B, hBC.trans (filter_subset _ _), hbB, hB0⟩

end Desk4Arc2

theorem OMA.solution :
    OMA.R_Erdos142_erdos_142_variants_lower_R2_H1_R1_H2_R2_H1_R2_H2_R1_H2_R2_H2_R3.H1 := by
  intro N A P hp lo hi b s₀ s₁ _ _ _ hcert
  exact Desk4Arc2.core (hP := hp) N A P (fun x => decide (x ∈ Finset.Icc lo hi)) s₀ s₁ (P/64) b
    (by omega) hcert
