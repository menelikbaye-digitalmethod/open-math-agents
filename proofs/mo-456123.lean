import OMAStatements.S_mo_456123
import Mathlib

namespace OMA_Proof_456123

open OMA.S_mo_456123 OMA.S_mo_456123.Gen

/-! ### Part 1: Every homomorphism from `G` to a finite group kills `a` -/

lemma rel_conj_in_G :
    ((PresentedGroup.of (rels := rels) t)⁻¹ * PresentedGroup.of (rels := rels) a *
      PresentedGroup.of (rels := rels) t)⁻¹ *
      PresentedGroup.of (rels := rels) a *
      ((PresentedGroup.of (rels := rels) t)⁻¹ * PresentedGroup.of (rels := rels) a *
        PresentedGroup.of (rels := rels) t) =
      PresentedGroup.of (rels := rels) a ^ 2 := by
  have hr : ((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)⁻¹
      * FreeGroup.of a
      * ((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)
      * ((FreeGroup.of a) ^ 2)⁻¹ ∈ rels := by
    simp [rels]
  have h1 : PresentedGroup.mk (rels := rels)
      (((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)⁻¹
        * FreeGroup.of a
        * ((FreeGroup.of t)⁻¹ * FreeGroup.of a * FreeGroup.of t)
        * ((FreeGroup.of a) ^ 2)⁻¹) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure hr)
  simp only [map_mul, map_inv, map_pow] at h1
  exact mul_inv_eq_one.mp h1

lemma dvd_two_pow_sub_one_eq_one {n : ℕ} (hn_pos : 0 < n) (hdvd : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hn1
  have hn_gt : 1 < n := by omega
  set p := n.minFac
  have hp_prime : p.Prime := Nat.minFac_prime (by omega)
  have hp_dvd_n : p ∣ n := Nat.minFac_dvd n
  have hp_dvd_pow : p ∣ 2 ^ n - 1 := hp_dvd_n.trans hdvd
  have hp_ne2 : p ≠ 2 := by
    intro h2
    rw [h2] at hp_dvd_pow
    have hpow : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have heven : 2 ∣ 2 ^ n := dvd_pow_self 2 (by omega)
    have h1 : 2 ∣ 1 := by
      have := Nat.dvd_sub heven hp_dvd_pow
      rw [Nat.sub_sub_self hpow] at this
      exact this
    omega
  have : Fact p.Prime := ⟨hp_prime⟩
  have h2_ne0 : (2 : ZMod p) ≠ 0 := by
    intro h0
    have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := (Nat.dvd_prime Nat.prime_two).mp h2dvd
    rcases this with h1 | h2
    · exact hp_prime.ne_one h1
    · exact hp_ne2 h2
  have hpow_zmod : (2 : ZMod p) ^ n = 1 := by
    have hsub : ((2 ^ n - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hp_dvd_pow
    have hle : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    rw [Nat.cast_sub hle, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero] at hsub
    exact hsub
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2_ne0
  set d := orderOf (2 : ZMod p)
  have hd_dvd_n : d ∣ n := orderOf_dvd_of_pow_eq_one hpow_zmod
  have hd_dvd_pm1 : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_eq1 : d = 1 := by
    by_contra hd1
    set q := d.minFac
    have hq_prime : q.Prime := Nat.minFac_prime hd1
    have hq_dvd_d : q ∣ d := Nat.minFac_dvd d
    have hq_dvd_n : q ∣ n := hq_dvd_d.trans hd_dvd_n
    have hq_dvd_pm1 : q ∣ p - 1 := hq_dvd_d.trans hd_dvd_pm1
    have hp_le_q : p ≤ q := Nat.minFac_le_of_dvd hq_prime.two_le hq_dvd_n
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hq_le_pm1 : q ≤ p - 1 := Nat.le_of_dvd (by omega) hq_dvd_pm1
    omega
  have h2_eq1 : (2 : ZMod p) = 1 := orderOf_eq_one_iff.mp hd_eq1
  have h1_eq0 : (1 : ZMod p) = 0 := by
    have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr h2_eq1
    norm_num at this
  exact one_ne_zero h1_eq0

lemma finite_hom_kills_a {Q : Type*} [Group Q] [Finite Q] (φ : G →* Q) :
    φ (PresentedGroup.of (rels := rels) a) = 1 := by
  set x := φ (PresentedGroup.of (rels := rels) a)
  set y := φ ((PresentedGroup.of (rels := rels) t)⁻¹ * PresentedGroup.of (rels := rels) a *
    PresentedGroup.of (rels := rels) t)
  have hconj : y⁻¹ * x * y = x ^ 2 := by
    have := congrArg φ rel_conj_in_G
    simpa [x, y] using this
  have hconj_pow : ∀ m : ℕ, y⁻¹ * x ^ m * y = (x ^ 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ihm =>
      calc y⁻¹ * x ^ (m + 1) * y = (y⁻¹ * x ^ m * y) * (y⁻¹ * x * y) := by
            rw [pow_succ]; group
        _ = (x ^ 2) ^ m * x ^ 2 := by rw [ihm, hconj]
        _ = (x ^ 2) ^ (m + 1) := (pow_succ _ _).symm
  have hpow : ∀ k : ℕ, (y ^ k)⁻¹ * x * y ^ k = x ^ (2 ^ k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc (y ^ (k + 1))⁻¹ * x * y ^ (k + 1)
        _ = y⁻¹ * ((y ^ k)⁻¹ * x * y ^ k) * y := by rw [pow_succ, mul_inv_rev]; group
        _ = y⁻¹ * x ^ (2 ^ k) * y := by rw [ih]
        _ = (x ^ 2) ^ (2 ^ k) := hconj_pow (2 ^ k)
        _ = x ^ (2 ^ (k + 1)) := by rw [← pow_mul, ← pow_succ']
  have hord_eq : orderOf y = orderOf x := by
    have hy : y = MulAut.conj (φ (PresentedGroup.of (rels := rels) t))⁻¹ x := by
      simp [x, y]
    rw [hy]
    exact orderOf_injective (MulAut.conj (φ (PresentedGroup.of (rels := rels) t))⁻¹).toMonoidHom
      (MulAut.conj _).injective x
  set n := orderOf x
  have hn_pos : 0 < n := orderOf_pos x
  have hyn : y ^ n = 1 := by
    rw [← hord_eq]; exact pow_orderOf_eq_one y
  have hxn : x ^ (2 ^ n) = x := by
    have h := hpow n
    rw [hyn, inv_one, one_mul, mul_one] at h
    exact h.symm
  have hxn1 : x ^ (2 ^ n - 1) = 1 := by
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by norm_num)
    have hmul : x ^ (2 ^ n - 1) * x = x := by
      rw [← pow_succ, Nat.sub_add_cancel h1, hxn]
    exact mul_right_cancel (hmul.trans (one_mul x).symm)
  have hdvd : n ∣ 2 ^ n - 1 := orderOf_dvd_of_pow_eq_one hxn1
  have hn1 : n = 1 := dvd_two_pow_sub_one_eq_one hn_pos hdvd
  exact orderOf_eq_one_iff.mp hn1

/-! ### Part 2: Van der Waerden amalgamated free product construction -/

section Amalg

open Classical

variable {A B C : Type*} [Group A] [Group B] [Group C]

structure RightTransversal (C A : Type*) [Group C] [Group A] (i : C →* A) where
  coeff : A → C
  rem : A → A
  decomp : ∀ a, i (coeff a) * rem a = a
  rem_mul_left : ∀ c a, rem (i c * a) = rem a
  coeff_mul_left : ∀ c a, coeff (i c * a) = c * coeff a
  rem_one : rem 1 = 1
  coeff_one : coeff 1 = 1
  coeff_rem : ∀ a, coeff (rem a) = 1

noncomputable def mkTransversal {i : C →* A} (hi : Function.Injective i) : RightTransversal C A i := by
  let s : Setoid A :=
    { r := fun a b => ∃ c : C, i c * a = b
      iseqv :=
        { refl := fun a => ⟨1, by simp⟩
          symm := fun ⟨c, hc⟩ => ⟨c⁻¹, by rw [← hc, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
          trans := fun ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₂ * c₁, by rw [map_mul, mul_assoc, h1, h2]⟩ } }
  let q : A → Quotient s := Quotient.mk s
  let rep0 : Quotient s → A := fun x =>
    if x = q 1 then 1 else Quotient.out x
  let rem : A → A := fun a => rep0 (q a)
  have hrem_rel : ∀ a, ∃ c : C, i c * rem a = a := by
    intro a
    dsimp only [rem, rep0]
    split_ifs with h
    · have hrel : s.r a 1 := Quotient.exact h
      obtain ⟨c, hc⟩ := hrel
      refine ⟨c⁻¹, ?_⟩
      rw [mul_one]
      have := congrArg (fun z => i c⁻¹ * z) hc
      simpa [← mul_assoc, ← map_mul] using this.symm
    · exact Quotient.exact (Quotient.out_eq (q a))
  have hrem_mul : ∀ c a, rem (i c * a) = rem a := by
    intro c a
    have hq : q (i c * a) = q a := Quotient.sound ⟨c⁻¹, by rw [← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]⟩
    dsimp only [rem]
    rw [hq]
  have hrem_one : rem 1 = 1 := by simp [rem, rep0]
  let coeff : A → C := fun a => (hrem_rel a).choose
  have hdecomp : ∀ a, i (coeff a) * rem a = a := fun a => (hrem_rel a).choose_spec
  have hcoeff_mul : ∀ c a, coeff (i c * a) = c * coeff a := by
    intro c a
    apply hi
    have h1 := hdecomp (i c * a)
    rw [hrem_mul c a] at h1
    have h2 : i (c * coeff a) * rem a = i c * a := by
      rw [map_mul, mul_assoc, hdecomp a]
    exact mul_right_cancel (h1.trans h2.symm)
  have hcoeff_one : coeff 1 = 1 := by
    apply hi
    have h1 := hdecomp 1
    rw [hrem_one, mul_one] at h1
    simpa using h1
  have hcoeff_rem : ∀ a, coeff (rem a) = 1 := by
    intro a
    have h1 := hcoeff_mul (coeff a) (rem a)
    rw [hdecomp a] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one (coeff a)).symm)
  exact ⟨coeff, rem, hdecomp, hrem_mul, hcoeff_mul, hrem_one, hcoeff_one, hcoeff_rem⟩

lemma RightTransversal.rem_rem {i : C →* A} (T : RightTransversal C A i) (a : A) :
    T.rem (T.rem a) = T.rem a := by
  have := T.rem_mul_left (T.coeff a) (T.rem a)
  rw [T.decomp a] at this
  exact this.symm

lemma RightTransversal.rem_eq_one_iff {i : C →* A} (T : RightTransversal C A i) (a : A) :
    T.rem a = 1 ↔ ∃ c : C, i c = a := by
  constructor
  · intro h
    refine ⟨T.coeff a, ?_⟩
    have := T.decomp a
    rwa [h, mul_one] at this
  · rintro ⟨c, rfl⟩
    have := T.rem_mul_left c 1
    simpa [T.rem_one] using this

abbrev Nt {i : C →* A} (T : RightTransversal C A i) := {t : A // T.rem t = t ∧ t ≠ 1}

def AltList {α β : Type*} : List (Sum α β) → Prop
  | [] => True
  | [_] => True
  | Sum.inl _ :: Sum.inr y :: rest => AltList (Sum.inr y :: rest)
  | Sum.inr _ :: Sum.inl x :: rest => AltList (Sum.inl x :: rest)
  | _ => False

def NoHeadL {α β : Type*} : List (Sum α β) → Prop
  | Sum.inl _ :: _ => False
  | _ => True

def NoHeadR {α β : Type*} : List (Sum α β) → Prop
  | Sum.inr _ :: _ => False
  | _ => True

lemma altList_cons_inl {α β : Type*} (x : α) (l : List (Sum α β))
    (hl : AltList l) (hn : NoHeadL l) : AltList (Sum.inl x :: l) := by
  cases l with
  | nil => trivial
  | cons hd tl =>
    cases hd with
    | inl _ => exact False.elim hn
    | inr y => exact hl

lemma altList_cons_inr {α β : Type*} (y : β) (l : List (Sum α β))
    (hl : AltList l) (hn : NoHeadR l) : AltList (Sum.inr y :: l) := by
  cases l with
  | nil => trivial
  | cons hd tl =>
    cases hd with
    | inl x => exact hl
    | inr _ => exact False.elim hn

lemma altList_tail_inl {α β : Type*} {x : α} {l : List (Sum α β)}
    (h : AltList (Sum.inl x :: l)) : AltList l ∧ NoHeadL l := by
  cases l with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd tl =>
    cases hd with
    | inl _ => exact False.elim h
    | inr y => exact ⟨h, trivial⟩

lemma altList_tail_inr {α β : Type*} {y : β} {l : List (Sum α β)}
    (h : AltList (Sum.inr y :: l)) : AltList l ∧ NoHeadR l := by
  cases l with
  | nil => exact ⟨trivial, trivial⟩
  | cons hd tl =>
    cases hd with
    | inl x => exact ⟨h, trivial⟩
    | inr _ => exact False.elim h

structure Word {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) where
  c : C
  l : List (Sum (Nt TA) (Nt TB))
  alt : AltList l

lemma word_ext {iA : C →* A} {iB : C →* B}
    {TA : RightTransversal C A iA} {TB : RightTransversal C B iB}
    {w₁ w₂ : Word TA TB} (hc : w₁.c = w₂.c) (hl : w₁.l = w₂.l) : w₁ = w₂ := by
  cases w₁; cases w₂; simp_all

noncomputable def actA {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (a : A) : Word TA TB → Word TA TB
  | ⟨c, [], _⟩ =>
    let x := a * iA c
    if h : TA.rem x = 1 then
      ⟨TA.coeff x, [], trivial⟩
    else
      ⟨TA.coeff x, [Sum.inl ⟨TA.rem x, TA.rem_rem x, h⟩], trivial⟩
  | ⟨c, Sum.inl tx :: tl, halt⟩ =>
    let x := a * iA c * tx.1
    let htail := altList_tail_inl halt
    if h : TA.rem x = 1 then
      ⟨TA.coeff x, tl, htail.1⟩
    else
      ⟨TA.coeff x, Sum.inl ⟨TA.rem x, TA.rem_rem x, h⟩ :: tl,
        altList_cons_inl _ tl htail.1 htail.2⟩
  | ⟨c, Sum.inr s :: tl, halt⟩ =>
    let x := a * iA c
    if h : TA.rem x = 1 then
      ⟨TA.coeff x, Sum.inr s :: tl, halt⟩
    else
      ⟨TA.coeff x, Sum.inl ⟨TA.rem x, TA.rem_rem x, h⟩ :: Sum.inr s :: tl, halt⟩

noncomputable def actB {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (b : B) : Word TA TB → Word TA TB
  | ⟨c, [], _⟩ =>
    let x := b * iB c
    if h : TB.rem x = 1 then
      ⟨TB.coeff x, [], trivial⟩
    else
      ⟨TB.coeff x, [Sum.inr ⟨TB.rem x, TB.rem_rem x, h⟩], trivial⟩
  | ⟨c, Sum.inr s :: tl, halt⟩ =>
    let x := b * iB c * s.1
    let htail := altList_tail_inr halt
    if h : TB.rem x = 1 then
      ⟨TB.coeff x, tl, htail.1⟩
    else
      ⟨TB.coeff x, Sum.inr ⟨TB.rem x, TB.rem_rem x, h⟩ :: tl,
        altList_cons_inr _ tl htail.1 htail.2⟩
  | ⟨c, Sum.inl tx :: tl, halt⟩ =>
    let x := b * iB c
    if h : TB.rem x = 1 then
      ⟨TB.coeff x, Sum.inl tx :: tl, halt⟩
    else
      ⟨TB.coeff x, Sum.inr ⟨TB.rem x, TB.rem_rem x, h⟩ :: Sum.inl tx :: tl, halt⟩

lemma actA_noHeadL {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (a : A) (c : C) (l : List (Sum (Nt TA) (Nt TB))) (halt : AltList l) (hnh : NoHeadL l) :
    actA TA TB a ⟨c, l, halt⟩ =
      if h : TA.rem (a * iA c) = 1 then
        ⟨TA.coeff (a * iA c), l, halt⟩
      else
        ⟨TA.coeff (a * iA c), Sum.inl ⟨TA.rem (a * iA c), TA.rem_rem _, h⟩ :: l,
          altList_cons_inl _ l halt hnh⟩ := by
  cases l with
  | nil =>
    split_ifs with h <;> apply word_ext <;> simp [actA, h]
  | cons hd tl =>
    cases hd with
    | inl _ => exact False.elim hnh
    | inr s =>
      split_ifs with h <;> apply word_ext <;> simp [actA, h]

lemma actB_noHeadR {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (b : B) (c : C) (l : List (Sum (Nt TA) (Nt TB))) (halt : AltList l) (hnh : NoHeadR l) :
    actB TA TB b ⟨c, l, halt⟩ =
      if h : TB.rem (b * iB c) = 1 then
        ⟨TB.coeff (b * iB c), l, halt⟩
      else
        ⟨TB.coeff (b * iB c), Sum.inr ⟨TB.rem (b * iB c), TB.rem_rem _, h⟩ :: l,
          altList_cons_inr _ l halt hnh⟩ := by
  cases l with
  | nil =>
    split_ifs with h <;> apply word_ext <;> simp [actB, h]
  | cons hd tl =>
    cases hd with
    | inl t =>
      split_ifs with h <;> apply word_ext <;> simp [actB, h]
    | inr _ => exact False.elim hnh

lemma actA_one {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) (w : Word TA TB) :
    actA TA TB 1 w = w := by
  rcases w with ⟨c, l, halt⟩
  cases l with
  | nil =>
    have hrem : TA.rem (iA c) = 1 := by
      simpa [TA.rem_one] using TA.rem_mul_left c 1
    have hcoeff : TA.coeff (iA c) = c := by
      simpa [TA.coeff_one] using TA.coeff_mul_left c 1
    apply word_ext <;> simp [actA, hrem, hcoeff]
  | cons hd tl =>
    cases hd with
    | inl tx =>
      have hrem : TA.rem (iA c * tx.1) = tx.1 := by
        rw [TA.rem_mul_left, tx.2.1]
      have hcoeff : TA.coeff (iA c * tx.1) = c := by
        rw [TA.coeff_mul_left]
        have h1 : TA.coeff tx.1 = 1 := by
          rw [← tx.2.1]; exact TA.coeff_rem tx.1
        rw [h1, mul_one]
      apply word_ext
      · simp [actA, hrem, tx.2.2, hcoeff]
      · simp [actA, hrem, tx.2.2]
    | inr s =>
      have hrem : TA.rem (iA c) = 1 := by
        simpa [TA.rem_one] using TA.rem_mul_left c 1
      have hcoeff : TA.coeff (iA c) = c := by
        simpa [TA.coeff_one] using TA.coeff_mul_left c 1
      apply word_ext <;> simp [actA, hrem, hcoeff]

lemma actB_one {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) (w : Word TA TB) :
    actB TA TB 1 w = w := by
  rcases w with ⟨c, l, halt⟩
  cases l with
  | nil =>
    have hrem : TB.rem (iB c) = 1 := by
      simpa [TB.rem_one] using TB.rem_mul_left c 1
    have hcoeff : TB.coeff (iB c) = c := by
      simpa [TB.coeff_one] using TB.coeff_mul_left c 1
    apply word_ext <;> simp [actB, hrem, hcoeff]
  | cons hd tl =>
    cases hd with
    | inr s =>
      have hrem : TB.rem (iB c * s.1) = s.1 := by
        rw [TB.rem_mul_left, s.2.1]
      have hcoeff : TB.coeff (iB c * s.1) = c := by
        rw [TB.coeff_mul_left]
        have h1 : TB.coeff s.1 = 1 := by
          rw [← s.2.1]; exact TB.coeff_rem s.1
        rw [h1, mul_one]
      apply word_ext
      · simp [actB, hrem, s.2.2, hcoeff]
      · simp [actB, hrem, s.2.2]
    | inl tx =>
      have hrem : TB.rem (iB c) = 1 := by
        simpa [TB.rem_one] using TB.rem_mul_left c 1
      have hcoeff : TB.coeff (iB c) = c := by
        simpa [TB.coeff_one] using TB.coeff_mul_left c 1
      apply word_ext <;> simp [actB, hrem, hcoeff]

lemma actA_mul {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (a₁ a₂ : A) (w : Word TA TB) :
    actA TA TB (a₁ * a₂) w = actA TA TB a₁ (actA TA TB a₂ w) := by
  rcases w with ⟨c, l, halt⟩
  cases l with
  | nil =>
    have h2 := actA_noHeadL TA TB a₂ c [] trivial trivial
    rw [h2]
    split_ifs with h
    · have h1 := actA_noHeadL TA TB a₁ (TA.coeff (a₂ * iA c)) [] trivial trivial
      rw [h1]
      have hmul : a₁ * iA (TA.coeff (a₂ * iA c)) = (a₁ * a₂) * iA c := by
        have hd := TA.decomp (a₂ * iA c)
        rw [h, mul_one] at hd
        rw [hd, mul_assoc]
      rw [actA_noHeadL TA TB (a₁ * a₂) c [] trivial trivial, hmul]
    · have hmul : a₁ * iA (TA.coeff (a₂ * iA c)) * TA.rem (a₂ * iA c) = (a₁ * a₂) * iA c := by
        rw [mul_assoc, TA.decomp, mul_assoc]
      rw [actA_noHeadL TA TB (a₁ * a₂) c [] trivial trivial]
      apply word_ext <;> simp [actA, hmul]
  | cons hd tl =>
    cases hd with
    | inl t =>
      have htail := altList_tail_inl halt
      have h2 : actA TA TB a₂ ⟨c, Sum.inl t :: tl, halt⟩ =
          if h : TA.rem (a₂ * iA c * t.1) = 1 then
            ⟨TA.coeff (a₂ * iA c * t.1), tl, htail.1⟩
          else
            ⟨TA.coeff (a₂ * iA c * t.1),
              Sum.inl ⟨TA.rem (a₂ * iA c * t.1), TA.rem_rem _, h⟩ :: tl,
              altList_cons_inl _ tl htail.1 htail.2⟩ := by
        split_ifs with h <;> apply word_ext <;> simp [actA, h]
      rw [h2]
      split_ifs with h
      · rw [actA_noHeadL TA TB a₁ _ tl htail.1 htail.2]
        have hmul : a₁ * iA (TA.coeff (a₂ * iA c * t.1)) = (a₁ * a₂) * iA c * t.1 := by
          have hd := TA.decomp (a₂ * iA c * t.1)
          rw [h, mul_one] at hd
          rw [hd]; group
        apply word_ext <;> simp [actA, hmul]
      · have hmul : a₁ * iA (TA.coeff (a₂ * iA c * t.1)) * TA.rem (a₂ * iA c * t.1) =
            (a₁ * a₂) * iA c * t.1 := by
          rw [mul_assoc, TA.decomp]; group
        apply word_ext <;> simp [actA, hmul]
    | inr s =>
      have h2 := actA_noHeadL TA TB a₂ c (Sum.inr s :: tl) halt trivial
      rw [h2]
      split_ifs with h
      · rw [actA_noHeadL TA TB a₁ _ (Sum.inr s :: tl) halt trivial]
        have hmul : a₁ * iA (TA.coeff (a₂ * iA c)) = (a₁ * a₂) * iA c := by
          have hd := TA.decomp (a₂ * iA c)
          rw [h, mul_one] at hd
          rw [hd, mul_assoc]
        rw [actA_noHeadL TA TB (a₁ * a₂) c (Sum.inr s :: tl) halt trivial, hmul]
      · have hmul : a₁ * iA (TA.coeff (a₂ * iA c)) * TA.rem (a₂ * iA c) = (a₁ * a₂) * iA c := by
          rw [mul_assoc, TA.decomp, mul_assoc]
        rw [actA_noHeadL TA TB (a₁ * a₂) c (Sum.inr s :: tl) halt trivial]
        apply word_ext <;> simp [actA, hmul]

lemma actB_mul {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    (b₁ b₂ : B) (w : Word TA TB) :
    actB TA TB (b₁ * b₂) w = actB TA TB b₁ (actB TA TB b₂ w) := by
  rcases w with ⟨c, l, halt⟩
  cases l with
  | nil =>
    have h2 := actB_noHeadR TA TB b₂ c [] trivial trivial
    rw [h2]
    split_ifs with h
    · have h1 := actB_noHeadR TA TB b₁ (TB.coeff (b₂ * iB c)) [] trivial trivial
      rw [h1]
      have hmul : b₁ * iB (TB.coeff (b₂ * iB c)) = (b₁ * b₂) * iB c := by
        have hd := TB.decomp (b₂ * iB c)
        rw [h, mul_one] at hd
        rw [hd, mul_assoc]
      rw [actB_noHeadR TA TB (b₁ * b₂) c [] trivial trivial, hmul]
    · have hmul : b₁ * iB (TB.coeff (b₂ * iB c)) * TB.rem (b₂ * iB c) = (b₁ * b₂) * iB c := by
        rw [mul_assoc, TB.decomp, mul_assoc]
      rw [actB_noHeadR TA TB (b₁ * b₂) c [] trivial trivial]
      apply word_ext <;> simp [actB, hmul]
  | cons hd tl =>
    cases hd with
    | inr s =>
      have htail := altList_tail_inr halt
      have h2 : actB TA TB b₂ ⟨c, Sum.inr s :: tl, halt⟩ =
          if h : TB.rem (b₂ * iB c * s.1) = 1 then
            ⟨TB.coeff (b₂ * iB c * s.1), tl, htail.1⟩
          else
            ⟨TB.coeff (b₂ * iB c * s.1),
              Sum.inr ⟨TB.rem (b₂ * iB c * s.1), TB.rem_rem _, h⟩ :: tl,
              altList_cons_inr _ tl htail.1 htail.2⟩ := by
        split_ifs with h <;> apply word_ext <;> simp [actB, h]
      rw [h2]
      split_ifs with h
      · rw [actB_noHeadR TA TB b₁ _ tl htail.1 htail.2]
        have hmul : b₁ * iB (TB.coeff (b₂ * iB c * s.1)) = (b₁ * b₂) * iB c * s.1 := by
          have hd := TB.decomp (b₂ * iB c * s.1)
          rw [h, mul_one] at hd
          rw [hd]; group
        apply word_ext <;> simp [actB, hmul]
      · have hmul : b₁ * iB (TB.coeff (b₂ * iB c * s.1)) * TB.rem (b₂ * iB c * s.1) =
            (b₁ * b₂) * iB c * s.1 := by
          rw [mul_assoc, TB.decomp]; group
        apply word_ext <;> simp [actB, hmul]
    | inl t =>
      have h2 := actB_noHeadR TA TB b₂ c (Sum.inl t :: tl) halt trivial
      rw [h2]
      split_ifs with h
      · rw [actB_noHeadR TA TB b₁ _ (Sum.inl t :: tl) halt trivial]
        have hmul : b₁ * iB (TB.coeff (b₂ * iB c)) = (b₁ * b₂) * iB c := by
          have hd := TB.decomp (b₂ * iB c)
          rw [h, mul_one] at hd
          rw [hd, mul_assoc]
        rw [actB_noHeadR TA TB (b₁ * b₂) c (Sum.inl t :: tl) halt trivial, hmul]
      · have hmul : b₁ * iB (TB.coeff (b₂ * iB c)) * TB.rem (b₂ * iB c) = (b₁ * b₂) * iB c := by
          rw [mul_assoc, TB.decomp, mul_assoc]
        rw [actB_noHeadR TA TB (b₁ * b₂) c (Sum.inl t :: tl) halt trivial]
        apply word_ext <;> simp [actB, hmul]

noncomputable def homA {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) :
    A →* Equiv.Perm (Word TA TB) where
  toFun a :=
    { toFun := actA TA TB a
      invFun := actA TA TB a⁻¹
      left_inv := fun w => by rw [← actA_mul, inv_mul_cancel, actA_one]
      right_inv := fun w => by rw [← actA_mul, mul_inv_cancel, actA_one] }
  map_one' := Equiv.ext (actA_one TA TB)
  map_mul' a₁ a₂ := Equiv.ext (actA_mul TA TB a₁ a₂)

noncomputable def homB {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) :
    B →* Equiv.Perm (Word TA TB) where
  toFun b :=
    { toFun := actB TA TB b
      invFun := actB TA TB b⁻¹
      left_inv := fun w => by rw [← actB_mul, inv_mul_cancel, actB_one]
      right_inv := fun w => by rw [← actB_mul, mul_inv_cancel, actB_one] }
  map_one' := Equiv.ext (actB_one TA TB)
  map_mul' b₁ b₂ := Equiv.ext (actB_mul TA TB b₁ b₂)

lemma homA_iA_eq_homB_iB {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) (c₀ : C) :
    homA TA TB (iA c₀) = homB TA TB (iB c₀) := by
  ext1 w
  rcases w with ⟨c, l, halt⟩
  have hA : actA TA TB (iA c₀) ⟨c, l, halt⟩ = ⟨c₀ * c, l, halt⟩ := by
    cases l with
    | nil =>
      have hrem : TA.rem (iA c₀ * iA c) = 1 := by
        rw [← map_mul]; simpa [TA.rem_one] using TA.rem_mul_left (c₀ * c) 1
      have hcoeff : TA.coeff (iA c₀ * iA c) = c₀ * c := by
        rw [← map_mul]; simpa [TA.coeff_one] using TA.coeff_mul_left (c₀ * c) 1
      apply word_ext <;> simp [actA, hrem, hcoeff]
    | cons hd tl =>
      cases hd with
      | inl t =>
        have hrem : TA.rem (iA c₀ * iA c * t.1) = t.1 := by
          rw [← map_mul, TA.rem_mul_left, t.2.1]
        have hcoeff : TA.coeff (iA c₀ * iA c * t.1) = c₀ * c := by
          rw [← map_mul, TA.coeff_mul_left]
          have h1 : TA.coeff t.1 = 1 := by rw [← t.2.1]; exact TA.coeff_rem t.1
          rw [h1, mul_one]
        apply word_ext <;> simp [actA, hrem, t.2.2, hcoeff]
      | inr s =>
        have hrem : TA.rem (iA c₀ * iA c) = 1 := by
          rw [← map_mul]; simpa [TA.rem_one] using TA.rem_mul_left (c₀ * c) 1
        have hcoeff : TA.coeff (iA c₀ * iA c) = c₀ * c := by
          rw [← map_mul]; simpa [TA.coeff_one] using TA.coeff_mul_left (c₀ * c) 1
        apply word_ext <;> simp [actA, hrem, hcoeff]
  have hB : actB TA TB (iB c₀) ⟨c, l, halt⟩ = ⟨c₀ * c, l, halt⟩ := by
    cases l with
    | nil =>
      have hrem : TB.rem (iB c₀ * iB c) = 1 := by
        rw [← map_mul]; simpa [TB.rem_one] using TB.rem_mul_left (c₀ * c) 1
      have hcoeff : TB.coeff (iB c₀ * iB c) = c₀ * c := by
        rw [← map_mul]; simpa [TB.coeff_one] using TB.coeff_mul_left (c₀ * c) 1
      apply word_ext <;> simp [actB, hrem, hcoeff]
    | cons hd tl =>
      cases hd with
      | inr s =>
        have hrem : TB.rem (iB c₀ * iB c * s.1) = s.1 := by
          rw [← map_mul, TB.rem_mul_left, s.2.1]
        have hcoeff : TB.coeff (iB c₀ * iB c * s.1) = c₀ * c := by
          rw [← map_mul, TB.coeff_mul_left]
          have h1 : TB.coeff s.1 = 1 := by rw [← s.2.1]; exact TB.coeff_rem s.1
          rw [h1, mul_one]
        apply word_ext <;> simp [actB, hrem, s.2.2, hcoeff]
      | inl t =>
        have hrem : TB.rem (iB c₀ * iB c) = 1 := by
          rw [← map_mul]; simpa [TB.rem_one] using TB.rem_mul_left (c₀ * c) 1
        have hcoeff : TB.coeff (iB c₀ * iB c) = c₀ * c := by
          rw [← map_mul]; simpa [TB.coeff_one] using TB.coeff_mul_left (c₀ * c) 1
        apply word_ext <;> simp [actB, hrem, hcoeff]
  exact hA.trans hB.symm

lemma homA_inj {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB) :
    Function.Injective (homA TA TB) := by
  intro a₁ a₂ h
  have hw : actA TA TB a₁ ⟨1, [], trivial⟩ = actA TA TB a₂ ⟨1, [], trivial⟩ :=
    congrArg (fun f => f ⟨1, [], trivial⟩) h
  have h1_eval : ∀ a : A, actA TA TB a ⟨1, [], trivial⟩ =
      if h : TA.rem a = 1 then ⟨TA.coeff a, [], trivial⟩
      else ⟨TA.coeff a, [Sum.inl ⟨TA.rem a, TA.rem_rem a, h⟩], trivial⟩ := by
    intro a
    rw [actA_noHeadL TA TB a 1 [] trivial trivial, map_one, mul_one]
  rw [h1_eval a₁, h1_eval a₂] at hw
  have hc : TA.coeff a₁ = TA.coeff a₂ := by
    have := congrArg Word.c hw
    split_ifs at this <;> exact this
  have hr : TA.rem a₁ = TA.rem a₂ := by
    by_cases h1 : TA.rem a₁ = 1 <;> by_cases h2 : TA.rem a₂ = 1
    · exact h1.trans h2.symm
    · simp only [h1, h2, ↓reduceDIte] at hw
      have hl := congrArg Word.l hw
      simp at hl
    · simp only [h1, h2, ↓reduceDIte] at hw
      have hl := congrArg Word.l hw
      simp at hl
    · simp only [h1, h2, ↓reduceDIte] at hw
      have hl := congrArg Word.l hw
      simpa using hl
  rw [← TA.decomp a₁, ← TA.decomp a₂, hc, hr]

/-! ### Free subgroup of rank 2 inside `Amalg` -/

def isReduced2 : List (Fin 2 × Bool) → Prop
  | [] => True
  | [_] => True
  | (i, b) :: (j, b') :: tl => (i = j → b = b') ∧ isReduced2 ((j, b') :: tl)

lemma isReduced2_tail {x : Fin 2 × Bool} {tl : List (Fin 2 × Bool)}
    (h : isReduced2 (x :: tl)) : isReduced2 tl := by
  cases tl with
  | nil => trivial
  | cons y tl' => exact h.2

lemma isReduced2_reduce (L : List (Fin 2 × Bool)) : isReduced2 (FreeGroup.reduce L) := by
  induction L with
  | nil => simp [FreeGroup.reduce, isReduced2]
  | cons x tl ih =>
    rw [FreeGroup.reduce.cons]
    cases hR : FreeGroup.reduce tl with
    | nil => trivial
    | cons hd rest =>
      rw [hR] at ih
      dsimp only
      split_ifs with hcancel
      · exact isReduced2_tail ih
      · rcases x with ⟨i, b⟩
        rcases hd with ⟨j, b'⟩
        refine ⟨fun hij => ?_, ih⟩
        cases b <;> cases b' <;> simp_all

def runs : List (Fin 2 × Bool) → List (Fin 2 × ℤ)
  | [] => []
  | (i, b) :: tl =>
    let d : ℤ := if b then 1 else -1
    match runs tl with
    | [] => [(i, d)]
    | (j, k) :: rest => if i = j then (i, d + k) :: rest else (i, d) :: (j, k) :: rest

def AltRuns : List (Fin 2 × ℤ) → Prop
  | [] => True
  | [(_, k)] => k ≠ 0
  | (i, k) :: (j, l) :: rest => k ≠ 0 ∧ i ≠ j ∧ AltRuns ((j, l) :: rest)

lemma runs_cons (i : Fin 2) (b : Bool) (tl : List (Fin 2 × Bool)) :
    runs ((i, b) :: tl) =
      let d : ℤ := if b then 1 else -1
      match runs tl with
      | [] => [(i, d)]
      | (j, k) :: rest => if i = j then (i, d + k) :: rest else (i, d) :: (j, k) :: rest := rfl

lemma runs_spec (L : List (Fin 2 × Bool)) (hred : isReduced2 L) :
    AltRuns (runs L) ∧
    (L ≠ [] → runs L ≠ []) ∧
    (∀ i b tl, L = (i, b) :: tl → ∃ k rest, runs L = (i, k) :: rest ∧ (if b then 0 < k else k < 0)) := by
  induction L with
  | nil => exact ⟨trivial, fun h => absurd rfl h, fun _ _ _ h => by simp at h⟩
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    cases tl with
    | nil =>
      refine ⟨?_, by simp [runs], ?_⟩
      · cases b <;> simp [runs, AltRuns]
      · intro i' b' tl' heq
        simp only [List.cons.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
        cases b <;> exact ⟨_, [], rfl, by norm_num⟩
    | cons hd2 tl' =>
      rcases hd2 with ⟨j, b'⟩
      obtain ⟨hcmp, hred_tl⟩ := hred
      obtain ⟨halt_tl, _, hhd_tl⟩ := ih hred_tl
      obtain ⟨k, rest, hruns_tl, hk_sign⟩ := hhd_tl j b' tl' rfl
      have hruns_eq : runs ((i, b) :: (j, b') :: tl') =
          if i = j then (i, (if b then 1 else -1) + k) :: rest
          else (i, if b then 1 else -1) :: (j, k) :: rest := by
        rw [runs_cons, hruns_tl]
      rw [hruns_eq]
      by_cases hij : i = j
      · subst hij
        have hbb : b = b' := hcmp rfl
        subst hbb
        simp only [↓reduceIte]
        have hk_new : if b then 0 < (if b then (1 : ℤ) else -1) + k else (if b then (1 : ℤ) else -1) + k < 0 := by
          cases b <;> simp at hk_sign ⊢ <;> omega
        have hk_ne : (if b then (1 : ℤ) else -1) + k ≠ 0 := by
          cases b <;> simp at hk_new ⊢ <;> omega
        refine ⟨?_, by simp, ?_⟩
        · cases rest with
          | nil => exact hk_ne
          | cons hd3 rest' =>
            rcases hd3 with ⟨m, l⟩
            rw [hruns_tl] at halt_tl
            exact ⟨hk_ne, halt_tl.2.1, halt_tl.2.2⟩
        · intro i' b'' tl'' heq
          simp only [List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨_, rest, rfl, hk_new⟩
      · simp only [hij, ↓reduceIte]
        have hd_ne : (if b then (1 : ℤ) else -1) ≠ 0 := by cases b <;> decide
        have hd_sign : if b then (0 : ℤ) < (if b then 1 else -1) else (if b then (1 : ℤ) else -1) < 0 := by
          cases b <;> norm_num
        refine ⟨?_, by simp, ?_⟩
        · rw [hruns_tl] at halt_tl
          exact ⟨hd_ne, hij, halt_tl⟩
        · intro i' b'' tl'' heq
          simp only [List.cons.injEq, Prod.mk.injEq] at heq
          rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩
          exact ⟨_, (j, k) :: rest, rfl, hd_sign⟩

def evalRuns {G' : Type*} [Group G'] (f : Fin 2 → G') : List (Fin 2 × ℤ) → G'
  | [] => 1
  | (i, k) :: rest => f i ^ k * evalRuns f rest

lemma evalRuns_eq_lift {G' : Type*} [Group G'] (f : Fin 2 → G') (L : List (Fin 2 × Bool)) :
    evalRuns f (runs L) = FreeGroup.lift f (FreeGroup.mk L) := by
  induction L with
  | nil => simp [runs, evalRuns]
  | cons hd tl ih =>
    rcases hd with ⟨i, b⟩
    have hmk : FreeGroup.mk ((i, b) :: tl) = (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) * FreeGroup.mk tl := by
      cases b <;> rfl
    rw [hmk, map_mul, ← ih]
    have hgen : FreeGroup.lift f (if b then FreeGroup.of i else (FreeGroup.of i)⁻¹) =
        f i ^ (if b then (1 : ℤ) else -1) := by
      cases b <;> simp
    rw [hgen, runs_cons]
    cases hR : runs tl with
    | nil =>
      simp [evalRuns]
    | cons hd2 rest =>
      rcases hd2 with ⟨j, k⟩
      dsimp only
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, evalRuns, zpow_add, mul_assoc]
      · simp only [hij, ↓reduceIte, evalRuns]

lemma freeGroup_amalg_inj {iA : C →* A} {iB : C →* B}
    (TA : RightTransversal C A iA) (TB : RightTransversal C B iB)
    {x : A} {y : B}
    (hx : ∀ k : ℤ, k ≠ 0 → ∀ c : C, iA c ≠ x ^ k)
    (hy : ∀ k : ℤ, k ≠ 0 → ∀ c : C, iB c ≠ y ^ k) :
    Function.Injective (FreeGroup.lift ![homA TA TB x, homB TA TB y]) := by
  let φ := FreeGroup.lift ![homA TA TB x, homB TA TB y]
  rw [injective_iff_map_eq_one]
  intro w hw
  by_contra hw1
  set L := w.toWord
  have hL_ne : L ≠ [] := fun h => hw1 (FreeGroup.toWord_eq_nil_iff.mp h)
  have hL_red : isReduced2 L := by
    have heq : FreeGroup.reduce L = L := by rw [← FreeGroup.toWord_mk, FreeGroup.mk_toWord]
    rw [← heq]
    exact isReduced2_reduce L
  obtain ⟨halt, hne, _⟩ := runs_spec L hL_red
  have hR_ne : runs L ≠ [] := hne hL_ne
  have heval : evalRuns ![homA TA TB x, homB TA TB y] (runs L) = 1 := by
    rw [evalRuns_eq_lift, FreeGroup.mk_toWord]
    exact hw
  have hhead : ∀ R : List (Fin 2 × ℤ), AltRuns R →
      let w0 := (evalRuns ![homA TA TB x, homB TA TB y] R) ⟨1, [], trivial⟩
      match R with
      | [] => w0.l = []
      | (0, _) :: _ => ∃ t tl, w0.l = Sum.inl t :: tl
      | (1, _) :: _ => ∃ s tl, w0.l = Sum.inr s :: tl := by
    intro R
    induction R with
    | nil => intro _; simp [evalRuns]
    | cons hd tl ih =>
      rcases hd with ⟨i, k⟩
      intro haltR
      fin_cases i
      · change ∃ tx tl', ((evalRuns ![homA TA TB x, homB TA TB y] ((0, k) :: tl)) ⟨1, [], trivial⟩).l = Sum.inl tx :: tl'
        have hk : k ≠ 0 := by cases tl <;> [exact haltR; exact haltR.1]
        have halt_tl : AltRuns tl := by cases tl with | nil => trivial | cons _ _ => exact haltR.2.2
        have hih := ih halt_tl
        have hnh : NoHeadL ((evalRuns ![homA TA TB x, homB TA TB y] tl) ⟨1, [], trivial⟩).l := by
          cases tl with
          | nil => rw [hih]; trivial
          | cons hd2 tl2 =>
            rcases hd2 with ⟨j, l⟩
            have hij : (0 : Fin 2) ≠ j := haltR.2.1
            fin_cases j
            · exact absurd rfl hij
            · obtain ⟨s, rest, hs⟩ := hih
              rw [hs]; trivial
        set w1 := (evalRuns ![homA TA TB x, homB TA TB y] tl) ⟨1, [], trivial⟩
        have hstep : (evalRuns ![homA TA TB x, homB TA TB y] ((0, k) :: tl)) ⟨1, [], trivial⟩ =
            actA TA TB (x ^ k) w1 := by
          simp only [evalRuns, Matrix.cons_val_zero, Equiv.Perm.mul_apply, ← map_zpow]
          rfl
        have hrem_ne : TA.rem (x ^ k * iA w1.c) ≠ 1 := by
          intro h1
          obtain ⟨c', hc'⟩ := (TA.rem_eq_one_iff _).mp h1
          apply hx k hk (c' * w1.c⁻¹)
          rw [map_mul, map_inv, hc', mul_assoc, mul_inv_cancel, mul_one]
        rw [hstep]
        have hact := actA_noHeadL TA TB (x ^ k) w1.c w1.l w1.alt hnh
        have heq_w : (⟨w1.c, w1.l, w1.alt⟩ : Word TA TB) = w1 := rfl
        rw [heq_w] at hact
        rw [hact, dif_neg hrem_ne]
        exact ⟨_, _, rfl⟩
      · change ∃ s tl', ((evalRuns ![homA TA TB x, homB TA TB y] ((1, k) :: tl)) ⟨1, [], trivial⟩).l = Sum.inr s :: tl'
        have hk : k ≠ 0 := by cases tl <;> [exact haltR; exact haltR.1]
        have halt_tl : AltRuns tl := by cases tl with | nil => trivial | cons _ _ => exact haltR.2.2
        have hih := ih halt_tl
        have hnh : NoHeadR ((evalRuns ![homA TA TB x, homB TA TB y] tl) ⟨1, [], trivial⟩).l := by
          cases tl with
          | nil => rw [hih]; trivial
          | cons hd2 tl2 =>
            rcases hd2 with ⟨j, l⟩
            have hij : (1 : Fin 2) ≠ j := haltR.2.1
            fin_cases j
            · obtain ⟨tx, rest, ht⟩ := hih
              rw [ht]; trivial
            · exact absurd rfl hij
        set w1 := (evalRuns ![homA TA TB x, homB TA TB y] tl) ⟨1, [], trivial⟩
        have hstep : (evalRuns ![homA TA TB x, homB TA TB y] ((1, k) :: tl)) ⟨1, [], trivial⟩ =
            actB TA TB (y ^ k) w1 := by
          simp only [evalRuns, Matrix.cons_val_one, Matrix.cons_val_zero, Equiv.Perm.mul_apply, ← map_zpow]
          rfl
        have hrem_ne : TB.rem (y ^ k * iB w1.c) ≠ 1 := by
          intro h1
          obtain ⟨c', hc'⟩ := (TB.rem_eq_one_iff _).mp h1
          apply hy k hk (c' * w1.c⁻¹)
          rw [map_mul, map_inv, hc', mul_assoc, mul_inv_cancel, mul_one]
        rw [hstep]
        have hact := actB_noHeadR TA TB (y ^ k) w1.c w1.l w1.alt hnh
        have heq_w : (⟨w1.c, w1.l, w1.alt⟩ : Word TA TB) = w1 := rfl
        rw [heq_w] at hact
        rw [hact, dif_neg hrem_ne]
        exact ⟨_, _, rfl⟩
  have hres := hhead (runs L) halt
  rw [heval] at hres
  cases hR : runs L with
  | nil => exact hR_ne hR
  | cons hd tl =>
    rcases hd with ⟨i, k⟩
    rw [hR] at hres
    fin_cases i
    · obtain ⟨t, rest, ht⟩ := hres
      simp at ht
    · obtain ⟨s, rest, hs⟩ := hres
      simp at hs

end Amalg

/-! ### Part 3: Concrete Baumslag-Solitar group `BS(1, 2)` in `Equiv.Perm ℚ` -/

def aBS : Equiv.Perm ℚ where
  toFun q := q + 1
  invFun q := q - 1
  left_inv q := by ring
  right_inv q := by ring

def bBS : Equiv.Perm ℚ where
  toFun q := q / 2
  invFun q := 2 * q
  left_inv q := by ring
  right_inv q := by ring

lemma bs_rel : bBS⁻¹ * aBS * bBS = aBS ^ 2 := by
  ext q
  simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, sq, aBS, bBS, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk]
  ring

lemma aBS_zpow (k : ℤ) (q : ℚ) : (aBS ^ k) q = q + k := by
  revert q
  induction k using Int.induction_on with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp only [aBS, Equiv.coe_fn_mk, Int.cast_add, Int.cast_one]
    ring
  | pred n ih =>
    intro q
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp only [aBS, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk, Int.cast_sub, Int.cast_one]
    ring

lemma bBS_zpow (k : ℤ) (q : ℚ) : (bBS ^ k) q = q * (2 : ℚ) ^ (-k) := by
  revert q
  induction k using Int.induction_on with
  | zero => intro q; simp
  | succ n ih =>
    intro q
    rw [zpow_add_one, Equiv.Perm.mul_apply, ih]
    simp only [bBS, Equiv.coe_fn_mk]
    rw [neg_add, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_neg_one]
    ring
  | pred n ih =>
    intro q
    rw [zpow_sub_one, Equiv.Perm.mul_apply, ih]
    simp only [bBS, Equiv.Perm.inv_def, Equiv.coe_fn_symm_mk]
    rw [neg_sub, sub_eq_add_neg, add_comm, zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), zpow_one]
    ring

lemma aBS_zpow_inj : Function.Injective (fun k : ℤ => aBS ^ k) := by
  intro k₁ k₂ h
  have h0 := congrArg (fun f => f (0 : ℚ)) h
  simp only [aBS_zpow, zero_add] at h0
  exact_mod_cast h0

lemma bBS_zpow_inj : Function.Injective (fun k : ℤ => bBS ^ k) := by
  intro k₁ k₂ h
  have h1 := congrArg (fun f => f (1 : ℚ)) h
  simp only [bBS_zpow, one_mul] at h1
  have hneg : -k₁ = -k₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (2 : ℚ) ^ (-k₁) < (2 : ℚ) ^ (-k₂) := zpow_lt_zpow_right₀ (by norm_num) hlt
      linarith
    · have : (2 : ℚ) ^ (-k₂) < (2 : ℚ) ^ (-k₁) := zpow_lt_zpow_right₀ (by norm_num) hgt
      linarith
  omega

lemma aBS_disj_bBS (k : ℤ) (hk : k ≠ 0) (m : ℤ) : bBS ^ m ≠ aBS ^ k := by
  intro h
  have h0 := congrArg (fun f => f (0 : ℚ)) h
  simp only [aBS_zpow, bBS_zpow, zero_mul, zero_add] at h0
  exact hk (by exact_mod_cast h0.symm)

lemma bBS_disj_aBS (k : ℤ) (hk : k ≠ 0) (m : ℤ) : aBS ^ m ≠ bBS ^ k := by
  intro h
  have h0 := congrArg (fun f => f (0 : ℚ)) h
  simp only [aBS_zpow, bBS_zpow, zero_mul, zero_add] at h0
  have hm : m = 0 := by exact_mod_cast h0
  subst hm
  have h1 : bBS ^ k = bBS ^ (0 : ℤ) := by simpa using h.symm
  exact hk (bBS_zpow_inj h1)

def zpowHom {G' : Type*} [Group G'] (g : G') : Multiplicative ℤ →* G' where
  toFun z := g ^ (Multiplicative.toAdd z)
  map_one' := by simp
  map_mul' z₁ z₂ := by simp [zpow_add]

/-! ### Part 4: Build Higman's 4-cycle group and show `a ≠ 1` in `G` -/

lemma of_a_ne_one : PresentedGroup.of (rels := rels) a ≠ 1 := by
  let i1 : Multiplicative ℤ →* Equiv.Perm ℚ := zpowHom bBS
  let i2 : Multiplicative ℤ →* Equiv.Perm ℚ := zpowHom aBS
  have hi1 : Function.Injective i1 := fun z₁ z₂ h => bBS_zpow_inj h
  have hi2 : Function.Injective i2 := fun z₁ z₂ h => aBS_zpow_inj h
  let T1 := mkTransversal hi1
  let T2 := mkTransversal hi2
  let k0 : Equiv.Perm (Word T1 T2) := homA T1 T2 aBS
  let k1 : Equiv.Perm (Word T1 T2) := homA T1 T2 bBS
  let k2 : Equiv.Perm (Word T1 T2) := homB T1 T2 bBS
  have hk1_eq : k1 = homB T1 T2 aBS := by
    have h := homA_iA_eq_homB_iB T1 T2 (Multiplicative.ofAdd (1 : ℤ))
    simpa [k1, i1, i2, zpowHom] using h
  have hrel01 : k1⁻¹ * k0 * k1 = k0 ^ 2 := by
    change (homA T1 T2 bBS)⁻¹ * homA T1 T2 aBS * homA T1 T2 bBS = homA T1 T2 aBS ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, bs_rel]
  have hrel12 : k2⁻¹ * k1 * k2 = k1 ^ 2 := by
    rw [hk1_eq]
    change (homB T1 T2 bBS)⁻¹ * homB T1 T2 aBS * homB T1 T2 bBS = homB T1 T2 aBS ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, bs_rel]
  let f1 : FreeGroup (Fin 2) →* Equiv.Perm (Word T1 T2) := FreeGroup.lift ![k0, k2]
  have hf1_inj : Function.Injective f1 := by
    refine freeGroup_amalg_inj T1 T2 ?_ ?_
    · intro k hk c; exact aBS_disj_bBS k hk (Multiplicative.toAdd c)
    · intro k hk c; exact bBS_disj_aBS k hk (Multiplicative.toAdd c)
  let swapF2 : FreeGroup (Fin 2) ≃* FreeGroup (Fin 2) :=
    FreeGroup.freeGroupCongr (Equiv.swap (0 : Fin 2) 1)
  let f2 : FreeGroup (Fin 2) →* Equiv.Perm (Word T1 T2) := f1.comp swapF2.toMonoidHom
  have hf2_inj : Function.Injective f2 := hf1_inj.comp swapF2.injective
  let S1 := mkTransversal hf1_inj
  let S2 := mkTransversal hf2_inj
  let h0 : Equiv.Perm (Word S1 S2) := homA S1 S2 k0
  let h1 : Equiv.Perm (Word S1 S2) := homA S1 S2 k1
  let h2 : Equiv.Perm (Word S1 S2) := homA S1 S2 k2
  let h3 : Equiv.Perm (Word S1 S2) := homB S1 S2 k1
  have hmB_k0 : homB S1 S2 k0 = h2 := by
    have h := homA_iA_eq_homB_iB S1 S2 (FreeGroup.of (1 : Fin 2))
    have h1' : f1 (FreeGroup.of (1 : Fin 2)) = k2 := by simp [f1]
    have h2' : f2 (FreeGroup.of (1 : Fin 2)) = k0 := by
      simp [f2, swapF2, FreeGroup.freeGroupCongr, f1]
    rw [h1', h2'] at h
    exact h.symm
  have hmB_k2 : homB S1 S2 k2 = h0 := by
    have h := homA_iA_eq_homB_iB S1 S2 (FreeGroup.of (0 : Fin 2))
    have h1' : f1 (FreeGroup.of (0 : Fin 2)) = k0 := by simp [f1]
    have h2' : f2 (FreeGroup.of (0 : Fin 2)) = k2 := by
      simp [f2, swapF2, FreeGroup.freeGroupCongr, f1]
    rw [h1', h2'] at h
    exact h.symm
  have hr0 : h1⁻¹ * h0 * h1 = h0 ^ 2 := by
    change (homA S1 S2 k1)⁻¹ * homA S1 S2 k0 * homA S1 S2 k1 = homA S1 S2 k0 ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel01]
  have hr1 : h2⁻¹ * h1 * h2 = h1 ^ 2 := by
    change (homA S1 S2 k2)⁻¹ * homA S1 S2 k1 * homA S1 S2 k2 = homA S1 S2 k1 ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel12]
  have hr2 : h3⁻¹ * h2 * h3 = h2 ^ 2 := by
    rw [← hmB_k0]
    change (homB S1 S2 k1)⁻¹ * homB S1 S2 k0 * homB S1 S2 k1 = homB S1 S2 k0 ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel01]
  have hr3 : h0⁻¹ * h3 * h0 = h3 ^ 2 := by
    rw [← hmB_k2]
    change (homB S1 S2 k2)⁻¹ * homB S1 S2 k1 * homB S1 S2 k2 = homB S1 S2 k1 ^ 2
    rw [← map_inv, ← map_mul, ← map_mul, ← map_pow, hrel12]
  have hh0_ne : h0 ≠ 1 := by
    intro h
    have hk0_eq : k0 = 1 := homA_inj S1 S2 (h.trans (map_one (homA S1 S2)).symm)
    have ha_eq : aBS = 1 := homA_inj T1 T2 (hk0_eq.trans (map_one (homA T1 T2)).symm)
    have h0' := congrArg (fun f => f (0 : ℚ)) ha_eq
    simp [aBS] at h0'
  let hvec : Fin 4 → Equiv.Perm (Word S1 S2) := ![h0, h1, h2, h3]
  have hvec_rel : ∀ idx : Fin 4, (hvec (idx + 1))⁻¹ * hvec idx * hvec (idx + 1) = hvec idx ^ 2 := by
    intro idx
    fin_cases idx
    · exact hr0
    · exact hr1
    · exact hr2
    · exact hr3
  let τ : Equiv.Perm (Equiv.Perm (Word S1 S2) × Fin 4) :=
    { toFun := fun p => (p.1, p.2 + 1)
      invFun := fun p => (p.1, p.2 - 1)
      left_inv := fun ⟨x, idx⟩ => by ext <;> simp
      right_inv := fun ⟨x, idx⟩ => by ext <;> simp }
  let α : Equiv.Perm (Equiv.Perm (Word S1 S2) × Fin 4) :=
    { toFun := fun p => (hvec p.2 * p.1, p.2)
      invFun := fun p => ((hvec p.2)⁻¹ * p.1, p.2)
      left_inv := fun ⟨x, idx⟩ => by ext <;> simp
      right_inv := fun ⟨x, idx⟩ => by ext <;> simp }
  have hτ4 : τ ^ 4 = 1 := by
    apply Equiv.ext
    rintro ⟨x, idx⟩
    apply Prod.ext
    · simp [pow_succ, τ]
    · simp only [pow_succ, pow_zero, one_mul, Equiv.Perm.mul_apply, Equiv.Perm.one_apply, τ,
        Equiv.coe_fn_mk]
      fin_cases idx <;> decide
  have hα_rel : (τ⁻¹ * α * τ)⁻¹ * α * (τ⁻¹ * α * τ) * (α ^ 2)⁻¹ = 1 := by
    apply mul_inv_eq_one.mpr
    apply Equiv.ext
    rintro ⟨x, idx⟩
    apply Prod.ext
    · simp only [Equiv.Perm.mul_apply, Equiv.Perm.inv_def, sq, τ, α, Equiv.coe_fn_mk,
        Equiv.coe_fn_symm_mk, add_sub_cancel_right]
      have := hvec_rel idx
      calc (hvec (idx + 1))⁻¹ * (hvec idx * (hvec (idx + 1) * x))
        _ = ((hvec (idx + 1))⁻¹ * hvec idx * hvec (idx + 1)) * x := by group
        _ = hvec idx ^ 2 * x := by rw [this]
        _ = hvec idx * (hvec idx * x) := by rw [sq, mul_assoc]
    · simp [sq, τ, α]
  let fgen : Gen → Equiv.Perm (Equiv.Perm (Word S1 S2) × Fin 4)
    | t => τ
    | a => α
  have hrels : ∀ r ∈ rels, FreeGroup.lift fgen r = 1 := by
    intro r hr
    simp only [rels, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
    rcases hr with rfl | rfl
    · simpa [fgen] using hτ4
    · simpa [fgen] using hα_rel
  let ψ : G →* Equiv.Perm (Equiv.Perm (Word S1 S2) × Fin 4) := PresentedGroup.toGroup hrels
  intro ha1
  have hψa : ψ (PresentedGroup.of (rels := rels) a) = 1 := by rw [ha1, map_one]
  have hα1 : α = 1 := by
    simpa [ψ, PresentedGroup.toGroup.of, fgen] using hψa
  have h00 := congrArg (fun f => (f (1, 0)).1) hα1
  simp [α, hvec] at h00
  exact hh0_ne h00

theorem w_main : ¬ Group.ResiduallyFinite G := by
  intro hrf
  obtain ⟨N, hN⟩ := Group.exists_finiteIndexNormalSubgroup_notMem
    (PresentedGroup.of (rels := rels) a) of_a_ne_one
  have : Finite (G ⧸ N.toSubgroup) := Subgroup.finite_quotient_of_finiteIndex
  have hkill := finite_hom_kills_a (QuotientGroup.mk' N.toSubgroup)
  exact hN ((QuotientGroup.eq_one_iff _).mp hkill)

end OMA_Proof_456123

theorem OMA.solution : type_of% @OMA.S_mo_456123.main := OMA_Proof_456123.w_main

