import OMAStatements.S_oeis_a321981
import Mathlib

/-!
# Proof of OEIS A321981: e-positivity of the chromatic symmetric function of the n-girder

This file proves `OMA.S_oeis_a321981.main`: for every `n ≥ 1`, the chromatic symmetric
function of the `n`-girder (the square of the path `P_n^2`, also called the triangular ladder)
has nonnegative coefficients in the elementary symmetric basis `{e_λ : λ ⊢ n}`.

## Attribution and Proof Outline

We establish the full Stanley-Stembridge e-positivity theorem for all unit interval graphs
(indifference graphs) and specialize it to the `n`-girder `e_i = i - 2`, following:

- Tatsuyuki Hikita (2024), *A proof of the Stanley-Stembridge conjecture*, arXiv:2410.12758,
  specialized at `q = 1` directly on skyline column-choice words (where no complex residues,
  `q`-deformations, or standard Young tableau side-conditions are required).
- Alex Abreu and Antonio Nigro (2021), *Chromatic symmetric functions from the modular law*,
  J. Combin. Theory Ser. A 180 (2021), 105407 (arXiv:2006.00657), for the modular-law
  uniqueness theorem on Hessenberg functions.
- Mathieu Guay-Paquet (2013), Richard P. Stanley and John R. Stembridge (1993),
  Richard P. Stanley (1995), Samantha Dahlberg (2018, arXiv:1811.04885),
  OEIS A321981 (Gus Wiseman), and the upstream formal statement `statements/oeis-a321981.lean`.

Sections:
1. Conjugate Hessenberg functions `CHess n`, standard Hessenberg functions `Hess n`,
   their order-reversal bijection, parabolic functions, and modular triples.
2. Abreu-Nigro modular-law uniqueness at `q = 1` via well-foundedness of the maximal-step
   relation on the finite type `Hess n`.
3. Chromatic symmetric functions `chromSymE` of indifference graphs: agreement with
   `OMA.S_oeis_a321981.chromSym` on the `n`-girder, parabolic clique-product formula,
   and Type I / Type II modular laws via a color-swapping involution.
4. Maya diagrams on `Finset ℕ`, interlacing positivity of `phi`, and the single-flip
   identity `phi_erase` (Hikita Corollary 4.10 at `q = 1`, proved directly in 4 cases).
5. Hikita's `q = 1` operators `omegaOp`, auxiliary subspaces `KSub` and `MSub`,
   Key Lemmas 1-3, parabolic evaluation, Type I / Type II modular laws, and final assembly.
-/

namespace OMA.P_oeis_a321981

open scoped BigOperators
open MvPolynomial

/-! ## Section 1: Conjugate and Standard Hessenberg Functions -/

/-- A 0-indexed conjugate Hessenberg function `e : Fin n → ℕ` with `e i ≤ i` and `Monotone e`.
Edges of the associated indifference graph are pairs `u < v` with `e v ≤ u`. -/
structure CHess (n : ℕ) where
  val : Fin n → ℕ
  le_self : ∀ i : Fin n, val i ≤ i.val
  mono : Monotone val

lemma CHess.ext {n : ℕ} {e₁ e₂ : CHess n} (h : ∀ i, e₁.val i = e₂.val i) : e₁ = e₂ := by
  cases e₁; cases e₂; congr; funext i; exact h i

/-- A 0-indexed standard Hessenberg function `h : Fin n → ℕ` with `i ≤ h i < n` and `Monotone h`.
Edges of the associated indifference graph are pairs `i < j` with `j ≤ h i`. -/
structure Hess (n : ℕ) where
  val : Fin n → ℕ
  self_le : ∀ i : Fin n, i.val ≤ val i
  lt_n : ∀ i : Fin n, val i < n
  mono : Monotone val

lemma Hess.ext {n : ℕ} {h₁ h₂ : Hess n} (h : ∀ i, h₁.val i = h₂.val i) : h₁ = h₂ := by
  cases h₁; cases h₂; congr; funext i; exact h i

instance instFiniteHess (n : ℕ) : Finite (Hess n) := by
  refine Finite.of_injective
    (fun (h : Hess n) (i : Fin n) => (⟨h.val i, h.lt_n i⟩ : Fin n)) ?_
  intro h₁ h₂ heq
  apply Hess.ext; intro i
  have := congr_fun heq i
  exact congr_arg Fin.val this

/-- Order-reversal bijection from `Hess n` to `CHess n`. -/
def revHC {n : ℕ} (h : Hess n) : CHess n where
  val i := n - 1 - h.val ⟨n - 1 - i.val, by omega⟩
  le_self i := by
    have h1 := h.self_le ⟨n - 1 - i.val, by omega⟩
    have h2 := h.lt_n ⟨n - 1 - i.val, by omega⟩
    dsimp at h1 h2
    omega
  mono i j hij := by
    have hle : (⟨n - 1 - j.val, by omega⟩ : Fin n) ≤ ⟨n - 1 - i.val, by omega⟩ := by
      change n - 1 - j.val ≤ n - 1 - i.val
      omega
    have hm := h.mono hle
    exact Nat.sub_le_sub_left hm (n - 1)

/-- Order-reversal bijection from `CHess n` to `Hess n`. -/
def revCH {n : ℕ} (e : CHess n) : Hess n where
  val i := n - 1 - e.val ⟨n - 1 - i.val, by omega⟩
  self_le i := by
    have h1 := e.le_self ⟨n - 1 - i.val, by omega⟩
    dsimp at h1
    omega
  lt_n i := by
    have hi := i.isLt
    omega
  mono i j hij := by
    have hle : (⟨n - 1 - j.val, by omega⟩ : Fin n) ≤ ⟨n - 1 - i.val, by omega⟩ := by
      change n - 1 - j.val ≤ n - 1 - i.val
      omega
    have hm := e.mono hle
    exact Nat.sub_le_sub_left hm (n - 1)

lemma revHC_revCH {n : ℕ} (e : CHess n) : revHC (revCH e) = e := by
  apply CHess.ext; intro i
  simp only [revHC, revCH]
  have h1 : n - 1 - (n - 1 - i.val) = i.val := by omega
  have hfin : (⟨n - 1 - (n - 1 - i.val), by omega⟩ : Fin n) = i := Fin.ext h1
  rw [hfin]
  have hle := e.le_self i
  omega

/-- Parabolic condition on `CHess n`: idempotence `e (e i) = e i`. -/
def IsParabolicC {n : ℕ} (e : CHess n) : Prop :=
  ∀ i : Fin n, e.val ⟨e.val i, lt_of_le_of_lt (e.le_self i) i.isLt⟩ = e.val i

/-- Parabolic condition on `Hess n`: idempotence `h (h i) = h i`. -/
def IsParabolicH {n : ℕ} (h : Hess n) : Prop :=
  ∀ i : Fin n, h.val ⟨h.val i, h.lt_n i⟩ = h.val i

lemma isParabolicC_revHC {n : ℕ} {h : Hess n} (hp : IsParabolicH h) :
    IsParabolicC (revHC h) := by
  intro i
  simp only [revHC]
  set j : Fin n := ⟨n - 1 - i.val, by omega⟩
  have hlt := h.lt_n j
  have hsub : n - 1 - (n - 1 - h.val j) = h.val j := by omega
  have hfin : (⟨n - 1 - (n - 1 - h.val j), by omega⟩ : Fin n) = ⟨h.val j, hlt⟩ :=
    Fin.ext hsub
  rw [hfin, hp j]

/-- Hikita modular triple of type I on `CHess n`. -/
def IsModI {n : ℕ} (e e' e'' : CHess n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    e.val ⟨i + 1, hi⟩ = e.val ⟨i, by omega⟩ + 1 ∧
    e.val ⟨i + 1, hi⟩ ≤ i ∧
    (∀ l : Fin n, e.val l ≠ i + 1) ∧
    (∀ j : Fin n, e'.val j = if j.val = i + 1 then e.val ⟨i, by omega⟩ else e.val j) ∧
    (∀ j : Fin n, e''.val j = if j.val = i then e.val ⟨i + 1, hi⟩ else e.val j)

/-- Hikita modular triple of type II on `CHess n`. -/
def IsModII {n : ℕ} (e e' e'' : CHess n) : Prop :=
  ∃ (i : ℕ) (hi : i < n),
    1 ≤ e.val ⟨i, hi⟩ ∧
    e.val ⟨i, hi⟩ < i ∧
    (∀ h0 : 0 < i, e.val ⟨i - 1, by omega⟩ < e.val ⟨i, hi⟩) ∧
    (∀ h1 : i + 1 < n, e.val ⟨i, hi⟩ < e.val ⟨i + 1, h1⟩) ∧
    e.val ⟨e.val ⟨i, hi⟩ - 1, by have := e.le_self ⟨i, hi⟩; dsimp at this; omega⟩ =
      e.val ⟨e.val ⟨i, hi⟩, by have := e.le_self ⟨i, hi⟩; dsimp at this; omega⟩ ∧
    (∀ j : Fin n, e'.val j = if j.val = i then e.val ⟨i, hi⟩ - 1 else e.val j) ∧
    (∀ j : Fin n, e''.val j = if j.val = i then e.val ⟨i, hi⟩ + 1 else e.val j)

/-- Abreu-Nigro modular triple type 1 on `Hess n`. -/
def HMod1 {n : ℕ} (h0 h1 h2 : Hess n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    (∀ hpos : 0 < i, h1.val ⟨i - 1, by omega⟩ < h1.val ⟨i, by omega⟩) ∧
    i < h1.val ⟨i, by omega⟩ ∧
    h1.val ⟨i, by omega⟩ < h1.val ⟨i + 1, hi⟩ ∧
    (∃ hlt : h1.val ⟨i, by omega⟩ + 1 < n,
      h1.val ⟨h1.val ⟨i, by omega⟩, h1.lt_n _⟩ = h1.val ⟨h1.val ⟨i, by omega⟩ + 1, hlt⟩) ∧
    (∀ l : Fin n, h0.val l = if l.val = i then h1.val ⟨i, by omega⟩ - 1 else h1.val l) ∧
    (∀ l : Fin n, h2.val l = if l.val = i then h1.val ⟨i, by omega⟩ + 1 else h1.val l)

/-- Abreu-Nigro modular triple type 2 on `Hess n`. -/
def HMod2 {n : ℕ} (h0 h1 h2 : Hess n) : Prop :=
  ∃ (i : ℕ) (hi : i + 1 < n),
    h1.val ⟨i + 1, hi⟩ = h1.val ⟨i, by omega⟩ + 1 ∧
    (∀ l : Fin n, h1.val l ≠ i) ∧
    (∀ l : Fin n, h0.val l = if l.val = i + 1 then h1.val ⟨i, by omega⟩ else h1.val l) ∧
    (∀ l : Fin n, h2.val l = if l.val = i then h1.val ⟨i + 1, hi⟩ else h1.val l)

lemma isModII_of_hMod1 {n : ℕ} {h0 h1 h2 : Hess n} (hm : HMod1 h0 h1 h2) :
    IsModII (revHC h1) (revHC h2) (revHC h0) := by
  rcases hm with ⟨m, hm_lt, hprev, hgt, hnext, ⟨hlt_m1, heq⟩, hh0, hh2⟩
  refine ⟨n - 1 - m, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [revHC]
    have hidx : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    have hlt2 := h1.lt_n ⟨m + 1, hm_lt⟩
    omega
  · simp only [revHC]
    have hidx : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx]
    have hlt2 := h1.lt_n ⟨m + 1, hm_lt⟩
    omega
  · intro _
    simp only [revHC]
    have hidx1 : (⟨n - 1 - (n - 1 - m - 1), by omega⟩ : Fin n) = ⟨m + 1, hm_lt⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2]
    have hlt2 := h1.lt_n ⟨m + 1, hm_lt⟩
    omega
  · intro h1lt
    simp only [revHC]
    have hmpos : 0 < m := by omega
    have hidx1 : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hidx2 : (⟨n - 1 - (n - 1 - m + 1), by omega⟩ : Fin n) = ⟨m - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx1, hidx2]
    have hp := hprev hmpos
    have hlt1 := h1.lt_n ⟨m, by omega⟩
    omega
  · simp only [revHC]
    have hidx : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have hlt2 := h1.lt_n ⟨m + 1, hm_lt⟩
    have hA : (⟨n - 1 - (n - 1 - h1.val ⟨n - 1 - (n - 1 - m), by omega⟩ - 1), by omega⟩ : Fin n) =
        ⟨h1.val ⟨m, by omega⟩ + 1, by omega⟩ := by
      apply Fin.ext; dsimp; rw [hidx]; omega
    have hB : (⟨n - 1 - (n - 1 - h1.val ⟨n - 1 - (n - 1 - m), by omega⟩), by omega⟩ : Fin n) =
        ⟨h1.val ⟨m, by omega⟩, h1.lt_n _⟩ := by
      apply Fin.ext; dsimp; rw [hidx]; omega
    rw [hA, hB, heq]
  · intro j
    simp only [revHC]
    have hidx : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hh2 ⟨n - 1 - j.val, by omega⟩]
    have hlt2 := h1.lt_n ⟨m + 1, hm_lt⟩
    by_cases hj : j.val = n - 1 - m
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val = m := by dsimp; omega
      rw [if_pos hj', if_pos hj]
      omega
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val ≠ m := by dsimp; omega
      rw [if_neg hj', if_neg hj]
  · intro j
    simp only [revHC]
    have hidx : (⟨n - 1 - (n - 1 - m), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hidx, hh0 ⟨n - 1 - j.val, by omega⟩]
    have hlt1 := h1.lt_n ⟨m, by omega⟩
    by_cases hj : j.val = n - 1 - m
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val = m := by dsimp; omega
      rw [if_pos hj', if_pos hj]
      omega
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val ≠ m := by dsimp; omega
      rw [if_neg hj', if_neg hj]

lemma isModI_of_hMod2 {n : ℕ} {h0 h1 h2 : Hess n} (hm : HMod2 h0 h1 h2) :
    IsModI (revHC h1) (revHC h2) (revHC h0) := by
  rcases hm with ⟨m, hm_lt, hstep, hno, hh0, hh2⟩
  refine ⟨n - 2 - m, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [revHC]
    have h1idx : (⟨n - 1 - (n - 2 - m + 1), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    have h2idx : (⟨n - 1 - (n - 2 - m), by omega⟩ : Fin n) = ⟨m + 1, hm_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1idx, h2idx, hstep]
    have hlt := h1.lt_n ⟨m + 1, hm_lt⟩
    omega
  · simp only [revHC]
    have h1idx : (⟨n - 1 - (n - 2 - m + 1), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1idx]
    have hself := h1.self_le ⟨m, by omega⟩
    have hne := hno ⟨m, by omega⟩
    dsimp at hself hne
    omega
  · intro l
    simp only [revHC]
    have hne := hno ⟨n - 1 - l.val, by omega⟩
    have hlt := h1.lt_n ⟨n - 1 - l.val, by omega⟩
    omega
  · intro j
    simp only [revHC]
    have h2idx : (⟨n - 1 - (n - 2 - m), by omega⟩ : Fin n) = ⟨m + 1, hm_lt⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h2idx, hh2 ⟨n - 1 - j.val, by omega⟩]
    by_cases hj : j.val = n - 2 - m + 1
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val = m := by dsimp; omega
      rw [if_pos hj', if_pos hj]
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val ≠ m := by dsimp; omega
      rw [if_neg hj', if_neg hj]
  · intro j
    simp only [revHC]
    have h1idx : (⟨n - 1 - (n - 2 - m + 1), by omega⟩ : Fin n) = ⟨m, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [h1idx, hh0 ⟨n - 1 - j.val, by omega⟩]
    by_cases hj : j.val = n - 2 - m
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val = m + 1 := by dsimp; omega
      rw [if_pos hj', if_pos hj]
    · have hj' : (⟨n - 1 - j.val, by omega⟩ : Fin n).val ≠ m + 1 := by dsimp; omega
      rw [if_neg hj', if_neg hj]

/-! ## Section 2: Abreu-Nigro Modular-Law Uniqueness at q = 1 -/

section AbreuNigro

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Arithmetic progression identity in a `ℚ`-vector space. -/
lemma arith_prog_end {a : ℕ → V} {m : ℕ} (_hm : 1 ≤ m)
    (hstep : ∀ k, 0 < k → k < m → (2 : ℚ) • a k = a (k - 1) + a (k + 1)) :
    a m = (m : ℚ) • a 1 + (1 - (m : ℚ)) • a 0 := by
  have hdiff : ∀ k < m, a (k + 1) - a k = a 1 - a 0 := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk1 : a (k + 1) - a k = a 1 - a 0 := ih (by omega)
      have h2 := hstep (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at h2
      have h2' : a (k + 1) + a (k + 1) = a k + a (k + 2) := by
        simpa [two_smul] using h2
      have hsub : a (k + 2) - a (k + 1) = a (k + 1) - a k := by
        rw [sub_eq_sub_iff_add_eq_add]
        simpa [add_comm] using h2'.symm
      rw [hsub, hk1]
  have hval : ∀ k ≤ m, a k = (k : ℚ) • a 1 + (1 - (k : ℚ)) • a 0 := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk1 := ih (by omega)
      have hd := hdiff k (by omega)
      have hstep' : a (k + 1) = a k + (a 1 - a 0) := eq_add_of_sub_eq' hd
      rw [hstep', hk1]
      push_cast
      rw [add_smul, one_smul, sub_smul, one_smul, sub_smul, add_smul, one_smul]
      abel
  exact hval m le_rfl

/-- Conditions of Abreu-Nigro Proposition 2.4 for a reduction step `(i, j, b)` on `h : Hess n`. -/
def ValidStep {n : ℕ} (h : Hess n) (i j b : ℕ) : Prop :=
  ∃ (hi : i < n) (hj : j < n),
    i < j ∧
    (i = 0 → 0 < h.val ⟨i, hi⟩) ∧
    (∀ hpos : 0 < i, h.val ⟨i - 1, by omega⟩ < h.val ⟨i, hi⟩) ∧
    j - 1 < h.val ⟨i, hi⟩ ∧
    (∀ l : Fin n, i ≤ l.val → l.val < j → h.val l = h.val ⟨i, hi⟩) ∧
    h.val ⟨i, hi⟩ < h.val ⟨j, hj⟩ ∧
    (∀ l : Fin n, ∀ v, i ≤ v → v + 1 < j → h.val l ≠ v) ∧
    1 ≤ b ∧
    b ≤ h.val ⟨j, hj⟩ - h.val ⟨i, hi⟩ ∧
    (∀ t ≤ b, ∀ hlt_t : h.val ⟨i, hi⟩ + t < n,
      h.val ⟨h.val ⟨i, hi⟩ + t, hlt_t⟩ = h.val ⟨h.val ⟨i, hi⟩, h.lt_n _⟩)

/-- The lower child `h₀` of a valid step `(i, j, b)` on `h : Hess n`. -/
def stepH0 {n : ℕ} (h : Hess n) (i j : ℕ) (hv : ∃ b, ValidStep h i j b) : Hess n :=
  { val := fun l => if i ≤ l.val ∧ l.val < j then h.val l - 1 else h.val l
    self_le := by
      rcases hv with ⟨b, hi, hj, hij, h0, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
      intro l
      split_ifs with hl
      · have heq := hconst l hl.1 hl.2
        rw [heq]
        omega
      · exact h.self_le l
    lt_n := by
      intro l
      split_ifs
      · have := h.lt_n l; omega
      · exact h.lt_n l
    mono := by
      rcases hv with ⟨b, hi, hj, hij, h0, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
      intro l₁ l₂ hle
      have hle' : l₁.val ≤ l₂.val := hle
      dsimp only
      split_ifs with h1 h2 h2
      · exact Nat.sub_le_sub_right (h.mono hle) 1
      · exact le_trans (Nat.sub_le _ _) (h.mono hle)
      · have hl1lt : l₁.val < i := by omega
        have hipos : 0 < i := by omega
        have hm1 : h.val l₁ ≤ h.val ⟨i - 1, by omega⟩ := h.mono (by change l₁.val ≤ i - 1; omega)
        have hp := hprev hipos
        have hc := hconst l₂ h2.1 h2.2
        omega
      · exact h.mono hle }

/-- The upper child `h₂` of a valid step `(i, j, b)` on `h : Hess n`. -/
def stepH2 {n : ℕ} (h : Hess n) (i j b : ℕ) (hv : ValidStep h i j b) : Hess n :=
  { val := fun l =>
      if l.val = j - 1 then h.val l + b
      else if i ≤ l.val ∧ l.val < j - 1 then h.val l - 1
      else h.val l
    self_le := by
      rcases hv with ⟨hi, hj, hij, h0, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
      intro l
      split_ifs with h1 h2
      · have := h.self_le l; omega
      · have heq := hconst l h2.1 (by omega)
        rw [heq]; omega
      · exact h.self_le l
    lt_n := by
      rcases hv with ⟨hi, hj, hij, h0, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
      intro l
      split_ifs with h1 h2
      · have heq := hconst l (by omega) (by omega)
        have hltj := h.lt_n ⟨j, hj⟩
        rw [heq]; omega
      · have := h.lt_n l; omega
      · exact h.lt_n l
    mono := by
      rcases hv with ⟨hi, hj, hij, h0, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
      intro l₁ l₂ hle
      have hle' : l₁.val ≤ l₂.val := hle
      dsimp only
      by_cases h1 : l₁.val = j - 1
      · rw [if_pos h1]
        by_cases h2 : l₂.val = j - 1
        · rw [if_pos h2, show l₁ = l₂ from Fin.ext (by omega)]
        · rw [if_neg h2]
          have h2' : ¬ (i ≤ l₂.val ∧ l₂.val < j - 1) := by omega
          rw [if_neg h2']
          have heq1 := hconst l₁ (by omega) (by omega)
          have hm2 : h.val ⟨j, hj⟩ ≤ h.val l₂ := h.mono (by change j ≤ l₂.val; omega)
          rw [heq1]; omega
      · rw [if_neg h1]
        by_cases h2 : i ≤ l₁.val ∧ l₁.val < j - 1
        · rw [if_pos h2]
          by_cases h3 : l₂.val = j - 1
          · rw [if_pos h3]; have := h.mono hle; omega
          · rw [if_neg h3]
            by_cases h4 : i ≤ l₂.val ∧ l₂.val < j - 1
            · rw [if_pos h4]; exact Nat.sub_le_sub_right (h.mono hle) 1
            · rw [if_neg h4]; exact le_trans (Nat.sub_le _ _) (h.mono hle)
        · rw [if_neg h2]
          by_cases h3 : l₂.val = j - 1
          · rw [if_pos h3]; exact le_trans (h.mono hle) (Nat.le_add_right _ _)
          · rw [if_neg h3]
            by_cases h4 : i ≤ l₂.val ∧ l₂.val < j - 1
            · rw [if_pos h4]
              have hl1lt : l₁.val < i := by omega
              have hipos : 0 < i := by omega
              have hm1 : h.val l₁ ≤ h.val ⟨i - 1, by omega⟩ :=
                h.mono (by change l₁.val ≤ i - 1; omega)
              have hp := hprev hipos
              have hc := hconst l₂ h4.1 (by omega)
              omega
            · rw [if_neg h4]; exact h.mono hle }

/-- Abreu-Nigro Proposition 2.4 at `q = 1`: linear relation between `F h`, `F h₀`, and `F h₂`. -/
lemma abreu_nigro_prop_relations {n : ℕ} {F : Hess n → V}
    (hm1 : ∀ h0 h1 h2, HMod1 h0 h1 h2 → (2 : ℚ) • F h1 = F h0 + F h2)
    (hm2 : ∀ h0 h1 h2, HMod2 h0 h1 h2 → (2 : ℚ) • F h1 = F h0 + F h2)
    {h : Hess n} {i j b : ℕ} (hv : ValidStep h i j b) :
    ((b + 1 : ℕ) : ℚ) • F h =
      ((j - i : ℕ) : ℚ) • F (stepH2 h i j b hv) +
      (((b + 1 : ℕ) : ℚ) - ((j - i : ℕ) : ℚ)) • F (stepH0 h i j ⟨b, hv⟩) := by
  rcases hv with ⟨hi, hj, hij, h0pos, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
  have hv_full : ValidStep h i j b :=
    ⟨hi, hj, hij, h0pos, hprev, hgt, hconst, hlt, hno, hb1, hble, hflat⟩
  -- Build intermediate chain g_k (0 ≤ k ≤ j - i) for Prop 2.2 (Type 2 modular law).
  let hmkG : ∀ k ≤ j - i, Hess n := fun k hk =>
    { val := fun l => if i ≤ l.val ∧ l.val < i + k then h.val l - 1 else h.val l
      self_le := by
        intro l
        split_ifs with hl
        · have heq := hconst l hl.1 (by omega)
          rw [heq]; omega
        · exact h.self_le l
      lt_n := by
        intro l
        split_ifs
        · have := h.lt_n l; omega
        · exact h.lt_n l
      mono := by
        intro l₁ l₂ hle
        have hle' : l₁.val ≤ l₂.val := hle
        dsimp only
        split_ifs with h1 h2 h2
        · exact Nat.sub_le_sub_right (h.mono hle) 1
        · exact le_trans (Nat.sub_le _ _) (h.mono hle)
        · have hl1lt : l₁.val < i := by omega
          have hipos : 0 < i := by omega
          have hm1' : h.val l₁ ≤ h.val ⟨i - 1, by omega⟩ :=
            h.mono (by change l₁.val ≤ i - 1; omega)
          have hp := hprev hipos
          have hc := hconst l₂ h2.1 (by omega)
          omega
        · exact h.mono hle }
  let g : ℕ → Hess n := fun k => if hk : k ≤ j - i then hmkG k hk else h
  have hg0 : g 0 = h := by
    apply Hess.ext; intro l
    simp only [g, dif_pos (Nat.zero_le _), hmkG]
    split_ifs with hl
    · omega
    · rfl
  have hglast : g (j - i) = stepH0 h i j ⟨b, hv_full⟩ := by
    apply Hess.ext; intro l
    simp only [g, dif_pos (le_refl _), hmkG, stepH0]
    have hiff : (i ≤ l.val ∧ l.val < i + (j - i)) ↔ (i ≤ l.val ∧ l.val < j) := by omega
    simp [hiff]
  have hprop22 : F h = ((j - i : ℕ) : ℚ) • F (g (j - i - 1)) +
      (1 - ((j - i : ℕ) : ℚ)) • F (stepH0 h i j ⟨b, hv_full⟩) := by
    -- Reverse sequence a_k = F (g (j - i - k)) for 0 ≤ k ≤ j - i.
    let a : ℕ → V := fun k => F (g (j - i - k))
    have ha := arith_prog_end (a := a) (m := j - i) (by omega) (by
      intro k hk1 hk2
      have hmod : HMod2 (g (j - i - k + 1)) (g (j - i - k)) (g (j - i - k - 1)) := by
        set r := j - i - k
        have hr1 : 1 ≤ r := by omega
        have hr2 : r < j - i := by omega
        refine ⟨i + r - 1, by omega, ?_, ?_, ?_, ?_⟩
        · simp only [g, dif_pos (by omega : r ≤ j - i), hmkG]
          have h1 : ¬ (i ≤ (⟨i + r - 1 + 1, by omega⟩ : Fin n).val ∧
              (⟨i + r - 1 + 1, by omega⟩ : Fin n).val < i + r) := by dsimp; omega
          have h2 : i ≤ (⟨i + r - 1, by omega⟩ : Fin n).val ∧
              (⟨i + r - 1, by omega⟩ : Fin n).val < i + r := by dsimp; omega
          rw [if_neg h1, if_pos h2]
          have hc1 := hconst ⟨i + r - 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          have hc2 := hconst ⟨i + r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          rw [hc1, hc2]; omega
        · intro l
          simp only [g, dif_pos (by omega : r ≤ j - i), hmkG]
          split_ifs with hl
          · have hc := hconst l hl.1 (by omega)
            rw [hc]; omega
          · exact hno l (i + r - 1) (by omega) (by omega)
        · intro l
          simp only [g, dif_pos (by omega : r + 1 ≤ j - i), dif_pos (by omega : r ≤ j - i), hmkG]
          by_cases hl : l.val = i + r - 1 + 1
          · have hA : i ≤ l.val ∧ l.val < i + (r + 1) := by omega
            have hB : i ≤ (⟨i + r - 1, by omega⟩ : Fin n).val ∧
                (⟨i + r - 1, by omega⟩ : Fin n).val < i + r := by dsimp; omega
            rw [if_pos hA, if_pos hl, if_pos hB]
            have hc1 := hconst l (by omega) (by omega)
            have hc2 := hconst ⟨i + r - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            rw [hc1, hc2]
          · have hiff : (i ≤ l.val ∧ l.val < i + (r + 1)) ↔ (i ≤ l.val ∧ l.val < i + r) := by omega
            rw [if_neg hl]; simp [hiff]
        · intro l
          simp only [g, dif_pos (by omega : r - 1 ≤ j - i), dif_pos (by omega : r ≤ j - i), hmkG]
          by_cases hl : l.val = i + r - 1
          · have hA : ¬ (i ≤ l.val ∧ l.val < i + (r - 1)) := by omega
            have hB : ¬ (i ≤ (⟨i + r - 1 + 1, by omega⟩ : Fin n).val ∧
                (⟨i + r - 1 + 1, by omega⟩ : Fin n).val < i + r) := by dsimp; omega
            rw [if_neg hA, if_pos hl, if_neg hB]
            have hc1 := hconst l (by omega) (by omega)
            have hc2 := hconst ⟨i + r - 1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
            rw [hc1, hc2]
          · have hiff : (i ≤ l.val ∧ l.val < i + (r - 1)) ↔ (i ≤ l.val ∧ l.val < i + r) := by omega
            rw [if_neg hl]; simp [hiff]
      have hrel := hm2 _ _ _ hmod
      have hidx1 : j - i - (k - 1) = j - i - k + 1 := by omega
      have hidx2 : j - i - (k + 1) = j - i - k - 1 := by omega
      simpa only [a, hidx1, hidx2] using hrel)
    have ha0 : a 0 = F (stepH0 h i j ⟨b, hv_full⟩) := by simp [a, hglast]
    have ha1 : a 1 = F (g (j - i - 1)) := by simp [a]
    have ham : a (j - i) = F h := by simp [a, hg0]
    rw [ham, ha1, ha0] at ha
    exact ha
  -- Build intermediate chain c_t (0 ≤ t ≤ b + 1) for Prop 2.3 (Type 1 modular law).
  let h0 := stepH0 h i j ⟨b, hv_full⟩
  let hmkC : ∀ t ≤ b + 1, Hess n := fun t ht =>
    { val := fun l => if l.val = j - 1 then h.val ⟨i, hi⟩ - 1 + t else h0.val l
      self_le := by
        intro l
        split_ifs with hl
        · omega
        · exact h0.self_le l
      lt_n := by
        intro l
        split_ifs with hl
        · have := h.lt_n ⟨j, hj⟩; omega
        · exact h0.lt_n l
      mono := by
        intro l₁ l₂ hle
        have hle' : l₁.val ≤ l₂.val := hle
        dsimp only
        split_ifs with h1 h2 h2
        · omega
        · have hl2ge : j ≤ l₂.val := by omega
          have h0eq : h0.val l₂ = h.val l₂ := by
            simp only [h0, stepH0]
            split_ifs with hcond
            · omega
            · rfl
          have hm2 : h.val ⟨j, hj⟩ ≤ h.val l₂ := h.mono (by change j ≤ l₂.val; omega)
          rw [h0eq]; omega
        · have h0le : h0.val l₁ ≤ h.val ⟨i, hi⟩ - 1 := by
            simp only [h0, stepH0]
            split_ifs with hcond
            · have hc := hconst l₁ hcond.1 hcond.2
              rw [hc]
            · have hl1lt : l₁.val < i := by omega
              have hipos : 0 < i := by omega
              have hm1' : h.val l₁ ≤ h.val ⟨i - 1, by omega⟩ :=
                h.mono (by change l₁.val ≤ i - 1; omega)
              have hp := hprev hipos
              omega
          omega
        · exact h0.mono hle }
  let c : ℕ → Hess n := fun t => if ht : t ≤ b + 1 then hmkC t ht else h0
  have hc0 : c 0 = h0 := by
    apply Hess.ext; intro l
    simp only [c, dif_pos (Nat.zero_le _), hmkC, h0, stepH0]
    by_cases hl : l.val = j - 1
    · have hcond : i ≤ l.val ∧ l.val < j := by omega
      rw [if_pos hl, if_pos hcond]
      have hc := hconst l hcond.1 hcond.2
      rw [hc]; omega
    · rw [if_neg hl]
  have hc1 : c 1 = g (j - i - 1) := by
    apply Hess.ext; intro l
    simp only [c, dif_pos (by omega : 1 ≤ b + 1), hmkC, h0, stepH0,
      g, dif_pos (by omega : j - i - 1 ≤ j - i), hmkG]
    by_cases hl : l.val = j - 1
    · have hA : ¬ (i ≤ l.val ∧ l.val < i + (j - i - 1)) := by omega
      rw [if_pos hl, if_neg hA]
      have hc := hconst l (by omega) (by omega)
      rw [hc]; omega
    · have hiff : (i ≤ l.val ∧ l.val < j) ↔ (i ≤ l.val ∧ l.val < i + (j - i - 1)) := by omega
      rw [if_neg hl]; simp [hiff]
  have hclast : c (b + 1) = stepH2 h i j b hv_full := by
    apply Hess.ext; intro l
    simp only [c, dif_pos (le_refl _), hmkC, h0, stepH0, stepH2]
    by_cases hl : l.val = j - 1
    · simp only [hl, if_true]
      have hc := hconst l (by omega) (by omega)
      rw [hc]; omega
    · have hiff : (i ≤ l.val ∧ l.val < j) ↔ (i ≤ l.val ∧ l.val < j - 1) := by omega
      simp [hl, hiff]
  have hprop23 : F (stepH2 h i j b hv_full) =
      ((b + 1 : ℕ) : ℚ) • F (g (j - i - 1)) +
      (1 - ((b + 1 : ℕ) : ℚ)) • F h0 := by
    let a : ℕ → V := fun t => F (c t)
    have ha := arith_prog_end (a := a) (m := b + 1) (by omega) (by
      intro t ht1 ht2
      have hmod : HMod1 (c (t - 1)) (c t) (c (t + 1)) := by
        refine ⟨j - 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro hpos
          simp only [c, dif_pos (by omega : t ≤ b + 1), hmkC]
          have hne : j - 1 - 1 ≠ j - 1 := by omega
          simp only [hne, if_false, if_true]
          simp only [h0, stepH0]
          split_ifs with hcond
          · have hc := hconst ⟨j - 1 - 1, by omega⟩ hcond.1 hcond.2
            rw [hc]; omega
          · have hlti : j - 1 - 1 < i := by omega
            have hipos : 0 < i := by omega
            have hm1' : h.val ⟨j - 1 - 1, by omega⟩ ≤ h.val ⟨i - 1, by omega⟩ :=
              h.mono (by change j - 1 - 1 ≤ i - 1; omega)
            have hp := hprev hipos
            omega
        · simp only [c, dif_pos (by omega : t ≤ b + 1), hmkC, if_true]
          omega
        · simp only [c, dif_pos (by omega : t ≤ b + 1), hmkC]
          have hne : j - 1 + 1 ≠ j - 1 := by omega
          simp only [hne, if_false, if_true]
          have h0eq : h0.val ⟨j - 1 + 1, by omega⟩ = h.val ⟨j, hj⟩ := by
            simp only [h0, stepH0]
            have hA : ¬ (i ≤ j - 1 + 1 ∧ j - 1 + 1 < j) := by omega
            simp only [hA, if_false]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h0eq]; omega
        · refine ⟨by simp only [c, dif_pos (by omega : t ≤ b + 1), hmkC, if_true]; have := h.lt_n ⟨j, hj⟩; omega, ?_⟩
          simp only [c, dif_pos (by omega : t ≤ b + 1), hmkC, if_true]
          have hv1 : h.val ⟨i, hi⟩ - 1 + t ≠ j - 1 := by omega
          have hv2 : h.val ⟨i, hi⟩ - 1 + t + 1 ≠ j - 1 := by omega
          simp only [hv1, hv2, if_false]
          have h0A : h0.val ⟨h.val ⟨i, hi⟩ - 1 + t, by
              have := h.lt_n ⟨j, hj⟩; omega⟩ =
              h.val ⟨h.val ⟨i, hi⟩ + (t - 1), by have := h.lt_n ⟨j, hj⟩; omega⟩ := by
            simp only [h0, stepH0]
            have hA : ¬ (i ≤ h.val ⟨i, hi⟩ - 1 + t ∧ h.val ⟨i, hi⟩ - 1 + t < j) := by omega
            simp only [hA, if_false]
            congr 1; apply Fin.ext; dsimp; omega
          have h0B : h0.val ⟨h.val ⟨i, hi⟩ - 1 + t + 1, by
              have := h.lt_n ⟨j, hj⟩; omega⟩ =
              h.val ⟨h.val ⟨i, hi⟩ + t, by have := h.lt_n ⟨j, hj⟩; omega⟩ := by
            simp only [h0, stepH0]
            have hA : ¬ (i ≤ h.val ⟨i, hi⟩ - 1 + t + 1 ∧ h.val ⟨i, hi⟩ - 1 + t + 1 < j) := by
              omega
            simp only [hA, if_false]
            congr 1; apply Fin.ext; dsimp; omega
          rw [h0A, h0B, hflat (t - 1) (by omega) _, hflat t (by omega) _]
        · intro l
          simp only [c, dif_pos (by omega : t - 1 ≤ b + 1), dif_pos (by omega : t ≤ b + 1), hmkC]
          by_cases hl : l.val = j - 1
          · simp only [hl, if_true]; omega
          · simp [hl]
        · intro l
          simp only [c, dif_pos (by omega : t + 1 ≤ b + 1), dif_pos (by omega : t ≤ b + 1), hmkC]
          by_cases hl : l.val = j - 1
          · simp only [hl, if_true]; omega
          · simp [hl]
      exact hm1 _ _ _ hmod)
    simpa only [a, hc0, hc1, hclast] using ha
  -- Eliminate F (g (j - i - 1)) from hprop22 and hprop23!
  have h1 : ((b + 1 : ℕ) : ℚ) • F h =
      (((b + 1 : ℕ) : ℚ) * ((j - i : ℕ) : ℚ)) • F (g (j - i - 1)) +
      (((b + 1 : ℕ) : ℚ) * (1 - ((j - i : ℕ) : ℚ))) • F h0 := by
    rw [hprop22, smul_add, smul_smul, smul_smul]
  have h2 : ((j - i : ℕ) : ℚ) • F (stepH2 h i j b hv_full) =
      (((j - i : ℕ) : ℚ) * ((b + 1 : ℕ) : ℚ)) • F (g (j - i - 1)) +
      (((j - i : ℕ) : ℚ) * (1 - ((b + 1 : ℕ) : ℚ))) • F h0 := by
    rw [hprop23, smul_add, smul_smul, smul_smul]
  rw [h1, h2]
  have hcoeff1 : ((b + 1 : ℕ) : ℚ) * ((j - i : ℕ) : ℚ) =
      ((j - i : ℕ) : ℚ) * ((b + 1 : ℕ) : ℚ) := mul_comm _ _
  have hcoeff2 : ((b + 1 : ℕ) : ℚ) * (1 - ((j - i : ℕ) : ℚ)) =
      ((j - i : ℕ) : ℚ) * (1 - ((b + 1 : ℕ) : ℚ)) +
      (((b + 1 : ℕ) : ℚ) - ((j - i : ℕ) : ℚ)) := by ring
  rw [hcoeff1, hcoeff2, add_smul, add_assoc]

/-- Maximal reduction step relation: `StepTo g h` means `g` is a child (`h₀` or `h₂`)
of `h` via a valid step `(i, j, b)` with `b` maximal. -/
def StepTo {n : ℕ} (g h : Hess n) : Prop :=
  ∃ (i j b : ℕ) (hv : ValidStep h i j b),
    (∀ b', b < b' → ¬ ValidStep h i j b') ∧
    (g = stepH0 h i j ⟨b, hv⟩ ∨ g = stepH2 h i j b hv)

/-- Aligned Hessenberg function (Abreu-Nigro Section 2). -/
def IsAligned {n : ℕ} (h : Hess n) : Prop :=
  ∀ i : Fin n, h.val ⟨h.val i, h.lt_n i⟩ = n - 1 ∨
    ∃ hlt : h.val i + 1 < n, h.val ⟨h.val i, h.lt_n i⟩ < h.val ⟨h.val i + 1, hlt⟩

/-- Every non-parabolic Hessenberg function admits a maximal valid step (Abreu-Nigro Props 2.5 & 2.6). -/
lemma exists_max_validStep {n : ℕ} {h : Hess n} (hnp : ¬ IsParabolicH h) :
    ∃ i j b, ValidStep h i j b ∧ ∀ b', b < b' → ¬ ValidStep h i j b' := by
  have hn : 0 < n := by
    by_contra h0
    apply hnp; intro i; exact absurd i.isLt (by omega)
  by_cases hal : IsAligned h
  · -- Aligned and non-parabolic (Abreu-Nigro Prop 2.6).
    have hex : ∃ x : Fin n, h.val ⟨h.val x, h.lt_n x⟩ ≠ h.val x := by
      by_contra hall
      push Not at hall
      exact hnp hall
    rcases hex with ⟨x, hx⟩
    have hx_lt : h.val x < h.val ⟨h.val x, h.lt_n x⟩ := by
      have hge := h.self_le ⟨h.val x, h.lt_n x⟩
      dsimp at hge
      omega
    -- r = smallest m ≥ x with h m = m (exists since h (n - 1) = n - 1).
    have hrmem : ∃ m : ℕ, ∃ hm : m < n, x.val ≤ m ∧ h.val ⟨m, hm⟩ = m := by
      refine ⟨n - 1, by omega, by omega, ?_⟩
      have h1 := h.self_le ⟨n - 1, by omega⟩
      have h2 := h.lt_n ⟨n - 1, by omega⟩
      dsimp at h1 h2; omega
    let r := Nat.find hrmem
    have hr_spec : ∃ hm : r < n, x.val ≤ r ∧ h.val ⟨r, hm⟩ = r := Nat.find_spec hrmem
    rcases hr_spec with ⟨hr_lt, hxr, hhr⟩
    have hr_min : ∀ m : ℕ, ∀ hm : m < n, x.val ≤ m → m < r → m < h.val ⟨m, hm⟩ := by
      intro m hm hxm hmr
      have hne : h.val ⟨m, hm⟩ ≠ m := fun heq => Nat.find_min hrmem hmr ⟨hm, hxm, heq⟩
      have hge := h.self_le ⟨m, hm⟩
      dsimp at hge; omega
    -- x < r since h x < h (h x) implies h x > x.
    have hx_lt_r : x.val < r := by
      by_contra hge
      have hxeq : x.val = r := by omega
      have : h.val x = x.val := by
        have hxfin : x = ⟨r, hr_lt⟩ := Fin.ext hxeq
        rw [hxfin, hhr]
      have : h.val ⟨h.val x, h.lt_n x⟩ = h.val x := by
        have hfin : (⟨h.val x, h.lt_n x⟩ : Fin n) = x := Fin.ext this
        rw [hfin]
      exact hx this
    -- j = smallest l ≥ x with h l = r (exists since l = r works).
    have hjmem : ∃ l : ℕ, ∃ hl : l < n, x.val ≤ l ∧ h.val ⟨l, hl⟩ = r :=
      ⟨r, hr_lt, hxr, hhr⟩
    let j := Nat.find hjmem
    rcases Nat.find_spec hjmem with ⟨hj_lt, hxj, hhj⟩
    have hj_le_r : j ≤ r := Nat.find_min' hjmem ⟨hr_lt, hxr, hhr⟩
    -- Notice h x < r: if h x = r then h (h x) = h r = r = h x, contradicting hx!
    have hx_val_lt_r : h.val x < r := by
      have hle : h.val x ≤ r := by
        have := h.mono (show x ≤ ⟨r, hr_lt⟩ from hxr)
        rw [hhr] at this; exact this
      by_contra hge
      have heq : h.val x = r := by omega
      have : h.val ⟨h.val x, h.lt_n x⟩ = h.val x := by
        have hfin : (⟨h.val x, h.lt_n x⟩ : Fin n) = ⟨r, hr_lt⟩ := Fin.ext heq
        rw [hfin, hhr, heq]
      exact hx this
    have hx_lt_j : x.val < j := by
      by_contra hge
      have hxeq : x.val = j := by omega
      have : h.val x = r := by
        have hxfin : x = ⟨j, hj_lt⟩ := Fin.ext hxeq
        rw [hxfin, hhj]
      omega
    have hj1_lt_r : h.val ⟨j - 1, by omega⟩ < r := by
      have hle : h.val ⟨j - 1, by omega⟩ ≤ r := by
        have := h.mono (show (⟨j - 1, by omega⟩ : Fin n) ≤ ⟨j, hj_lt⟩ by change j - 1 ≤ j; omega)
        rw [hhj] at this; exact this
      have hne : h.val ⟨j - 1, by omega⟩ ≠ r := fun heq =>
        Nat.find_min hjmem (by omega) ⟨by omega, by omega, heq⟩
      omega
    -- i = smallest l with h l = h (j - 1).
    have himem : ∃ l : ℕ, ∃ hl : l < n, h.val ⟨l, hl⟩ = h.val ⟨j - 1, by omega⟩ :=
      ⟨j - 1, by omega, rfl⟩
    let i := Nat.find himem
    rcases Nat.find_spec himem with ⟨hi_lt, hhi⟩
    have hi_le : i ≤ j - 1 := Nat.find_min' himem ⟨by omega, rfl⟩
    have hij : i < j := by omega
    let b := r - h.val ⟨i, hi_lt⟩
    have hvalid : ValidStep h i j b := by
      refine ⟨hi_lt, hj_lt, hij, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro _
        have h1 := hr_min (j - 1) (by omega) (by omega) (by omega)
        rw [hhi]; omega
      · intro hipos
        have hle := h.mono (show (⟨i - 1, by omega⟩ : Fin n) ≤ ⟨i, hi_lt⟩ by
          change i - 1 ≤ i; omega)
        have hne : h.val ⟨i - 1, by omega⟩ ≠ h.val ⟨i, hi_lt⟩ := by
          intro heq
          exact Nat.find_min himem (m := i - 1) (by omega) ⟨by omega, by rw [← hhi]; exact heq⟩
        omega
      · have h1 := hr_min (j - 1) (by omega) (by omega) (by omega)
        rw [hhi]; exact h1
      · intro l hl1 hl2
        have hlo := h.mono (show (⟨i, hi_lt⟩ : Fin n) ≤ l from hl1)
        have hhi' := h.mono (show l ≤ ⟨j - 1, by omega⟩ by change l.val ≤ j - 1; omega)
        rw [← hhi] at hhi'
        exact le_antisymm hhi' hlo
      · rw [hhi, hhj]; exact hj1_lt_r
      · intro l v hv1 hv2 heq
        have hv_lt : v + 1 < n := by omega
        have hval_v : h.val ⟨v, by omega⟩ = h.val ⟨i, hi_lt⟩ := by
          have hlo := h.mono (show (⟨i, hi_lt⟩ : Fin n) ≤ ⟨v, by omega⟩ from hv1)
          have hhi' := h.mono (show (⟨v, by omega⟩ : Fin n) ≤ ⟨j - 1, by omega⟩ by
            change v ≤ j - 1; omega)
          rw [← hhi] at hhi'
          exact le_antisymm hhi' hlo
        have hval_v1 : h.val ⟨v + 1, hv_lt⟩ = h.val ⟨i, hi_lt⟩ := by
          have hlo := h.mono (show (⟨i, hi_lt⟩ : Fin n) ≤ ⟨v + 1, hv_lt⟩ by
            change i ≤ v + 1; omega)
          have hhi' := h.mono (show (⟨v + 1, hv_lt⟩ : Fin n) ≤ ⟨j - 1, by omega⟩ by
            change v + 1 ≤ j - 1; omega)
          rw [← hhi] at hhi'
          exact le_antisymm hhi' hlo
        have hal_l := hal l
        have hfin1 : (⟨h.val l, h.lt_n l⟩ : Fin n) = ⟨v, by omega⟩ := Fin.ext heq
        rcases hal_l with hmax | ⟨hlt', hstrict⟩
        · rw [hfin1, hval_v, hhi] at hmax
          omega
        · have hfin2 : (⟨h.val l + 1, hlt'⟩ : Fin n) = ⟨v + 1, hv_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2, hval_v, hval_v1] at hstrict
          omega
      · dsimp [b]; rw [hhi]; omega
      · dsimp [b]; rw [hhj]
      · intro t ht hlt_t
        have h1 : j ≤ h.val ⟨i, hi_lt⟩ := by
          have := hr_min (j - 1) (by omega) (by omega) (by omega)
          rw [hhi]; omega
        have h2 : h.val ⟨i, hi_lt⟩ + t ≤ r := by dsimp [b] at ht; rw [hhi] at ht ⊢; omega
        have hlo1 : r ≤ h.val ⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ := by
          have := h.mono (show (⟨j, hj_lt⟩ : Fin n) ≤ ⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ by
            change j ≤ h.val ⟨i, hi_lt⟩ + t; omega)
          rw [hhj] at this; exact this
        have hhi1 : h.val ⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ ≤ r := by
          have := h.mono (show (⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ : Fin n) ≤ ⟨r, hr_lt⟩ from h2)
          rw [hhr] at this; exact this
        have hlo2 : r ≤ h.val ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ := by
          have := h.mono (show (⟨j, hj_lt⟩ : Fin n) ≤ ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ from h1)
          rw [hhj] at this; exact this
        have hhi2 : h.val ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ ≤ r := by
          have := h.mono (show (⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ : Fin n) ≤ ⟨r, hr_lt⟩ by
            change h.val ⟨i, hi_lt⟩ ≤ r; omega)
          rw [hhr] at this; exact this
        omega
    refine ⟨i, j, b, hvalid, ?_⟩
    intro b' hb' hv'
    rcases hv' with ⟨_, _, _, _, _, _, _, _, _, _, hble', _⟩
    dsimp [b] at hb'
    rw [hhj] at hble'
    omega
  · -- Non-aligned case (Abreu-Nigro Prop 2.5).
    have hbad : ∃ idx : ℕ, ∃ hidx : idx < n,
        h.val ⟨h.val ⟨idx, hidx⟩, h.lt_n _⟩ < n - 1 ∧
        ∃ hlt : h.val ⟨idx, hidx⟩ + 1 < n,
          h.val ⟨h.val ⟨idx, hidx⟩ + 1, hlt⟩ = h.val ⟨h.val ⟨idx, hidx⟩, h.lt_n _⟩ := by
      by_contra hall
      push Not at hall
      apply hal
      intro idx
      by_cases hmax : h.val ⟨h.val idx, h.lt_n idx⟩ = n - 1
      · exact Or.inl hmax
      · right
        have hlt1 : h.val ⟨h.val idx, h.lt_n idx⟩ < n - 1 := by
          have := h.lt_n ⟨h.val idx, h.lt_n idx⟩; omega
        have hlt2 : h.val idx + 1 < n := by
          have := h.self_le ⟨h.val idx, h.lt_n idx⟩
          dsimp at this; omega
        refine ⟨hlt2, ?_⟩
        have hne : h.val ⟨h.val idx + 1, hlt2⟩ ≠ h.val ⟨h.val idx, h.lt_n idx⟩ := by
          simpa using hall idx.val idx.isLt hlt1 hlt2
        have hle := h.mono (show (⟨h.val idx, h.lt_n idx⟩ : Fin n) ≤ ⟨h.val idx + 1, hlt2⟩ by
          change h.val idx ≤ h.val idx + 1; omega)
        omega
    let i := Nat.find hbad
    rcases Nat.find_spec hbad with ⟨hi_lt, hhi_lt_top, hhi1_lt, hflat1⟩
    have hi_min : ∀ l : Fin n, l.val < i →
        h.val ⟨h.val l, h.lt_n l⟩ = n - 1 ∨
        ∃ hlt : h.val l + 1 < n, h.val ⟨h.val l, h.lt_n l⟩ < h.val ⟨h.val l + 1, hlt⟩ := by
      intro l hl
      by_cases hmax : h.val ⟨h.val l, h.lt_n l⟩ = n - 1
      · exact Or.inl hmax
      · right
        have hlt1 : h.val ⟨h.val l, h.lt_n l⟩ < n - 1 := by
          have := h.lt_n ⟨h.val l, h.lt_n l⟩; omega
        have hlt2 : h.val l + 1 < n := by
          have := h.self_le ⟨h.val l, h.lt_n l⟩; dsimp at this; omega
        refine ⟨hlt2, ?_⟩
        have hne : h.val ⟨h.val l + 1, hlt2⟩ ≠ h.val ⟨h.val l, h.lt_n l⟩ := fun heq =>
          Nat.find_min hbad hl ⟨l.isLt, hlt1, hlt2, heq⟩
        have hle := h.mono (show (⟨h.val l, h.lt_n l⟩ : Fin n) ≤ ⟨h.val l + 1, hlt2⟩ by
          change h.val l ≤ h.val l + 1; omega)
        omega
    -- j = smallest l > i with h l > h i (exists since l = n - 1 has h (n - 1) = n - 1 > h i).
    have hhi_self : h.val ⟨i, hi_lt⟩ ≤ h.val ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ := by
      have := h.self_le ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩; dsimp at this; exact this
    have hhi_lt_n1 : h.val ⟨i, hi_lt⟩ < n - 1 := lt_of_le_of_lt hhi_self hhi_lt_top
    have hjmem : ∃ l : ℕ, ∃ hl : l < n, i < l ∧ h.val ⟨i, hi_lt⟩ < h.val ⟨l, hl⟩ := by
      refine ⟨n - 1, by omega, ?_, ?_⟩
      · have := h.self_le ⟨i, hi_lt⟩; dsimp at this; omega
      · have h1 := h.self_le ⟨n - 1, by omega⟩
        have h2 := h.lt_n ⟨n - 1, by omega⟩
        dsimp at h1 h2; omega
    let j := Nat.find hjmem
    rcases Nat.find_spec hjmem with ⟨hj_lt, hij, hlt_ij⟩
    have hconst : ∀ l : Fin n, i ≤ l.val → l.val < j → h.val l = h.val ⟨i, hi_lt⟩ := by
      intro l hl1 hl2
      have hge := h.mono (show (⟨i, hi_lt⟩ : Fin n) ≤ l from hl1)
      by_cases hli : l.val = i
      · rw [show l = ⟨i, hi_lt⟩ from Fin.ext hli]
      · have hngt : ¬ h.val ⟨i, hi_lt⟩ < h.val l := fun hgt =>
          Nat.find_min hjmem hl2 ⟨l.isLt, by omega, hgt⟩
        omega
    -- Choose maximal b with 1 ≤ b ≤ h j - h i and h (h i + t) = h (h i) for all t ≤ b.
    have hb_exists : ∃ b : ℕ, 1 ≤ b ∧ b ≤ h.val ⟨j, hj_lt⟩ - h.val ⟨i, hi_lt⟩ ∧
        ∀ t ≤ b, ∀ hlt_t : h.val ⟨i, hi_lt⟩ + t < n,
          h.val ⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ = h.val ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ := by
      refine ⟨1, le_refl 1, Nat.le_sub_of_add_le' (Nat.succ_le_of_lt hlt_ij), ?_⟩
      intro t ht hlt_t
      interval_cases t
      · simp
      · exact hflat1
    -- Pick the largest such b in Finset.Icc 1 (h j - h i).
    let S : Finset ℕ := (Finset.Icc 1 (h.val ⟨j, hj_lt⟩ - h.val ⟨i, hi_lt⟩)).filter (fun b =>
      ∀ t ≤ b, ∀ hlt_t : h.val ⟨i, hi_lt⟩ + t < n,
        h.val ⟨h.val ⟨i, hi_lt⟩ + t, hlt_t⟩ = h.val ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩)
    have hS_ne : S.Nonempty := by
      rcases hb_exists with ⟨b0, hb0_1, hb0_2, hb0_3⟩
      exact ⟨b0, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb0_1, hb0_2⟩, hb0_3⟩⟩
    let b := S.max' hS_ne
    have hb_mem := Finset.mem_filter.mp (Finset.max'_mem S hS_ne)
    have hb_icc := Finset.mem_Icc.mp hb_mem.1
    have hvalid : ValidStep h i j b := by
      refine ⟨hi_lt, hj_lt, hij, ?_, ?_, ?_, hconst, hlt_ij, ?_, hb_icc.1, hb_icc.2, hb_mem.2⟩
      · intro hi0
        -- If i = 0 and h 0 = 0, then h (h 0 + 1) = h 1 = h 0 = 0, contradicting h 1 ≥ 1!
        by_contra h0z
        have heq : h.val ⟨i, hi_lt⟩ = 0 := by omega
        have h1self := h.self_le ⟨1, by omega⟩
        dsimp at h1self
        have hfl := hflat1
        have hfinA : (⟨h.val ⟨i, hi_lt⟩ + 1, hhi1_lt⟩ : Fin n) = ⟨1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hfinB : (⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ : Fin n) = ⟨i, hi_lt⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hfinA, hfinB, heq] at hfl
        omega
      · intro hipos
        -- By minimality of i, h (i - 1) ≠ h i (else i - 1 would satisfy hbad!).
        have hle := h.mono (show (⟨i - 1, by omega⟩ : Fin n) ≤ ⟨i, hi_lt⟩ by
          change i - 1 ≤ i; omega)
        have hne : h.val ⟨i - 1, by omega⟩ ≠ h.val ⟨i, hi_lt⟩ := by
          intro heq
          refine Nat.find_min hbad (by omega : i - 1 < i) ⟨by omega, ?_, ?_, ?_⟩
          · have hfin : (⟨h.val ⟨i - 1, by omega⟩, h.lt_n _⟩ : Fin n) =
                ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ := Fin.ext heq
            rw [hfin]; exact hhi_lt_top
          · rw [heq]; exact hhi1_lt
          · have hfinA : (⟨h.val ⟨i - 1, by omega⟩ + 1, by rw [heq]; exact hhi1_lt⟩ : Fin n) =
                ⟨h.val ⟨i, hi_lt⟩ + 1, hhi1_lt⟩ := Fin.ext (by dsimp; omega)
            have hfinB : (⟨h.val ⟨i - 1, by omega⟩, h.lt_n _⟩ : Fin n) =
                ⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ := Fin.ext heq
            rw [hfinA, hfinB]; exact hflat1
        omega
      · -- j - 1 < h i: if h i = j - 1, then h (h i) = h (j - 1) = h i < h j = h (h i + 1), contradicting hflat1!
        have hge : j - 1 ≤ h.val ⟨i, hi_lt⟩ := by
          have := h.self_le ⟨j - 1, by omega⟩
          have hc := hconst ⟨j - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp at this; omega
        by_contra hnot
        have heq : h.val ⟨i, hi_lt⟩ = j - 1 := by omega
        have hfinA : (⟨h.val ⟨i, hi_lt⟩ + 1, hhi1_lt⟩ : Fin n) = ⟨j, hj_lt⟩ :=
          Fin.ext (by dsimp; omega)
        have hfinB : (⟨h.val ⟨i, hi_lt⟩, h.lt_n _⟩ : Fin n) = ⟨j - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have hc := hconst ⟨j - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hfinA, hfinB, hc] at hflat1
        omega
      · intro l v hv1 hv2 heq
        have hllti : l.val < i := by
          by_contra hge
          have h1 := h.mono (show (⟨i, hi_lt⟩ : Fin n) ≤ l by change i ≤ l.val; omega)
          have hself := h.self_le ⟨j - 1, by omega⟩
          have hc := hconst ⟨j - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
          dsimp at hself
          omega
        have hv_lt : v + 1 < n := by omega
        have hc1 := hconst ⟨v, by omega⟩ hv1 (by dsimp; omega)
        have hc2 := hconst ⟨v + 1, hv_lt⟩ (by dsimp; omega) (by dsimp; omega)
        have hfin1 : (⟨h.val l, h.lt_n l⟩ : Fin n) = ⟨v, by omega⟩ := Fin.ext heq
        rcases hi_min l hllti with hmax | ⟨hlt', hstrict⟩
        · rw [hfin1, hc1] at hmax
          omega
        · have hfin2 : (⟨h.val l + 1, hlt'⟩ : Fin n) = ⟨v + 1, hv_lt⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2, hc1, hc2] at hstrict
          omega
    refine ⟨i, j, b, hvalid, ?_⟩
    intro b' hb' hv'
    rcases hv' with ⟨_, _, _, _, _, _, _, _, _, hb'1, hb'2, hb'3⟩
    have hmem' : b' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hb'1, hb'2⟩, hb'3⟩
    have hle := Finset.le_max' S b' hmem'
    omega

/-- Convert a `TransGen` chain into an indexed forward sequence. -/
lemma transGen_to_seq {α : Type*} {r : α → α → Prop} {x y : α}
    (h : Relation.TransGen r x y) :
    ∃ (N : ℕ) (_ : 0 < N) (f : ℕ → α), f 0 = y ∧ f N = x ∧ ∀ k < N, r (f (k + 1)) (f k) := by
  induction h with
  | @single b hxy =>
    refine ⟨1, by omega, fun k => if k = 0 then b else x, by simp, by simp, ?_⟩
    intro k hk
    have hk0 : k = 0 := by omega
    subst hk0
    exact hxy
  | tail _ hbc ih =>
    rcases ih with ⟨N, hN, f, hf0, hfN, hstep⟩
    refine ⟨N + 1, by omega, fun k => if k = 0 then _ else f (k - 1), rfl, ?_, ?_⟩
    · simp [Nat.ne_of_gt hN, hfN]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_sub_cancel, ite_true, Nat.succ_ne_zero, ite_false, hf0]
        exact hbc
      | succ k =>
        simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
        exact hstep k (by omega)

/-- Acyclicity of the maximal-step relation (Abreu-Nigro Theorem 2.11). -/
lemma stepTo_irrefl_transGen {n : ℕ} (h : Hess n) : ¬ Relation.TransGen StepTo h h := by
  intro hcyc
  rcases transGen_to_seq hcyc with ⟨N, hN, g, hg0, hgN, hstep⟩
  -- Choose witness (i_l, j_l, b_l) for each l < N.
  have hstep' : ∀ l : Fin N, ∃ i j b, ∃ hv : ValidStep (g l.val) i j b,
      (∀ b', b < b' → ¬ ValidStep (g l.val) i j b') ∧
      (g (l.val + 1) = stepH0 (g l.val) i j ⟨b, hv⟩ ∨
       g (l.val + 1) = stepH2 (g l.val) i j b hv) := fun l => hstep l.val l.isLt
  choose ii jj bb hvv hmaxb hchild using hstep'
  -- Height of step l is g_l(i_l) + b_l.
  let ht : Fin N → ℕ := fun l => (g l.val).val ⟨ii l, (hvv l).1⟩ + bb l
  have hNne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  let M : ℕ := Finset.univ.sup' hNne ht
  obtain ⟨lstar, _, hlstar_eq⟩ := Finset.exists_mem_eq_sup' hNne ht
  have hlstar : ht lstar = M := hlstar_eq.symm
  have hM_ge : ∀ l : Fin N, ht l ≤ M := fun l => Finset.le_sup' ht (Finset.mem_univ l)
  -- For any l ≤ N, there is x < n with g_l(x) ≥ M (take x = n - 1).
  have hn : 0 < n := by
    have := (hvv ⟨0, hN⟩).1; omega
  have hM_lt_n : M < n := by
    have hv := hvv lstar
    rcases hv with ⟨hi, hj, _, _, _, _, _, _, _, _, hble, _⟩
    have hltj := (g lstar.val).lt_n ⟨jj lstar, hj⟩
    rw [← hlstar]; dsimp [ht]; omega
  have hex_geM : ∀ k ≤ N, ∃ x : ℕ, ∃ hx : x < n, M ≤ (g k).val ⟨x, hx⟩ := by
    intro k _
    refine ⟨n - 1, by omega, ?_⟩
    have h1 := (g k).self_le ⟨n - 1, by omega⟩
    dsimp at h1; omega
  let aa : (k : ℕ) → k ≤ N → ℕ := fun k hk => Nat.find (hex_geM k hk)
  have haa_spec : ∀ k hk, ∃ hx : aa k hk < n, M ≤ (g k).val ⟨aa k hk, hx⟩ :=
    fun k hk => Nat.find_spec (hex_geM k hk)
  have haa_min : ∀ k hk (x : ℕ) (hx : x < n), x < aa k hk → (g k).val ⟨x, hx⟩ < M := by
    intro k hk x hx hlt
    by_contra hge
    exact Nat.find_min (hex_geM k hk) hlt ⟨hx, by omega⟩
  -- Key property: jj l ≤ aa l, and for all x ≥ aa l, g_{l+1}(x) = g_l(x).
  have hjj_le : ∀ l : Fin N, jj l ≤ aa l.val (le_of_lt l.isLt) := by
    intro l
    by_contra hgt
    have h1 := (haa_spec l.val (le_of_lt l.isLt))
    rcases h1 with ⟨ha_lt, ha_geM⟩
    have hv := hvv l
    rcases hv with ⟨hi, hj, hij, _, _, _, hconst, _, _, hb1, _, _⟩
    have hm := (g l.val).mono (show (⟨aa l.val (le_of_lt l.isLt), ha_lt⟩ : Fin n) ≤
      ⟨jj l - 1, by omega⟩ by change aa l.val (le_of_lt l.isLt) ≤ jj l - 1; omega)
    have hc := hconst ⟨jj l - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    have hleM := hM_ge l
    dsimp [ht] at hleM
    omega
  have hg_ge_aa : ∀ l : Fin N, ∀ x : Fin n, aa l.val (le_of_lt l.isLt) ≤ x.val →
      (g (l.val + 1)).val x = (g l.val).val x := by
    intro l x hx
    have hjle := hjj_le l
    have hij := (hvv l).2.2.1
    rcases hchild l with h0 | h2
    · rw [h0]; simp only [stepH0]
      have hA : ¬ (ii l ≤ x.val ∧ x.val < jj l) := by omega
      simp [hA]
    · rw [h2]; simp only [stepH2]
      have hA : x.val ≠ jj l - 1 := by omega
      have hB : ¬ (ii l ≤ x.val ∧ x.val < jj l - 1) := by omega
      simp [hA, hB]
  -- aa is non-increasing, and aa 0 = aa N, so aa is constant!
  have haa_anti : ∀ l : Fin N, aa (l.val + 1) l.isLt ≤ aa l.val (le_of_lt l.isLt) := by
    intro l
    rcases haa_spec l.val (le_of_lt l.isLt) with ⟨ha_lt, ha_geM⟩
    apply Nat.find_min' (hex_geM (l.val + 1) l.isLt)
    refine ⟨ha_lt, ?_⟩
    rw [hg_ge_aa l ⟨aa l.val (le_of_lt l.isLt), ha_lt⟩ le_rfl]
    exact ha_geM
  have haa_mono_k : ∀ k₁ k₂ (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N), k₁ ≤ k₂ →
      aa k₂ hk₂ ≤ aa k₁ hk₁ := by
    intro k₁ k₂ hk₁ hk₂ hle
    induction k₂ with
    | zero =>
      have hk10 : k₁ = 0 := by omega
      subst hk10; rfl
    | succ k₂ ih =>
      by_cases heq : k₁ = k₂ + 1
      · subst heq; rfl
      · exact le_trans (haa_anti ⟨k₂, hk₂⟩) (ih (by omega) (by omega))
  have haa_0N : aa N le_rfl = aa 0 (Nat.zero_le N) := by
    simp only [aa]
    congr 1; funext x; simp [hg0, hgN]
  let a : ℕ := aa 0 (Nat.zero_le N)
  have haa_eq : ∀ k (hk : k ≤ N), aa k hk = a := by
    intro k hk
    have h1 := haa_mono_k 0 k (Nat.zero_le N) hk (Nat.zero_le k)
    have h2 := haa_mono_k k N hk le_rfl hk
    omega
  have ha_lt : a < n := by
    rcases haa_spec 0 (Nat.zero_le N) with ⟨hlt, _⟩; exact hlt
  have hg_const_ge_a : ∀ k (hk : k ≤ N) (x : Fin n), a ≤ x.val →
      (g k).val x = (g 0).val x := by
    intro k hk x hx
    induction k with
    | zero => rfl
    | succ k ih =>
      have h1 := hg_ge_aa ⟨k, hk⟩ x (by rw [haa_eq k (by omega)]; exact hx)
      rw [h1, ih (by omega)]
  -- For any step of height M: jj l = a and step l MUST be a 0-step!
  have hhtM_jj : ∀ l : Fin N, ht l = M → jj l = a := by
    intro l hht
    have hjle := hjj_le l
    rw [haa_eq l.val (le_of_lt l.isLt)] at hjle
    have hv := hvv l
    rcases hv with ⟨hi, hj, hij, _, _, _, _, _, _, hb1, hble, _⟩
    have hgeM : M ≤ (g l.val).val ⟨jj l, hj⟩ := by
      dsimp [ht] at hht; omega
    have hle_j : a ≤ jj l := by
      rw [← haa_eq l.val (le_of_lt l.isLt)]
      exact Nat.find_min' (hex_geM l.val (le_of_lt l.isLt)) ⟨hj, hgeM⟩
    omega
  have ha_pos : 0 < a := by
    have hj := hhtM_jj lstar hlstar
    have hij := (hvv lstar).2.2.1
    omega
  have hhtM_zero : ∀ l : Fin N, ht l = M →
      g (l.val + 1) = stepH0 (g l.val) (ii l) (jj l) ⟨bb l, hvv l⟩ := by
    intro l hht
    rcases hchild l with h0 | h2
    · exact h0
    · exfalso
      have hj := hhtM_jj l hht
      have hv := hvv l
      rcases hv with ⟨hi, hj', hij, _, _, _, hconst, _, _, _, _, _⟩
      have hval : (g (l.val + 1)).val ⟨a - 1, by omega⟩ = M := by
        rw [h2]; simp only [stepH2]
        have h1 : (⟨a - 1, by omega⟩ : Fin n).val = jj l - 1 := by dsimp; omega
        rw [if_pos h1]
        have hc := hconst ⟨a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
        rw [hc]
        exact hht
      have hle : aa (l.val + 1) l.isLt ≤ a - 1 :=
        Nat.find_min' (hex_geM (l.val + 1) l.isLt) ⟨by omega, by omega⟩
      rw [haa_eq (l.val + 1) l.isLt] at hle
      omega
  -- Define c := max { x < M : g_0(x) < g_0(x + 1) }.
  -- Note a - 1 satisfies a - 1 < M and g_k(a - 1) < M ≤ g_k(a) for all k ≤ N.
  have ha1_lt_M : a - 1 < M := by
    have h1 := (g 0).self_le ⟨a - 1, by omega⟩
    have h2 := haa_min 0 (Nat.zero_le N) (a - 1) (by omega) (by dsimp [a]; omega)
    dsimp at h1; omega
  let Cset : Finset ℕ := (Finset.range M).filter (fun x =>
    if hx : x + 1 < n then (g 0).val ⟨x, by omega⟩ < (g 0).val ⟨x + 1, hx⟩ else False)
  have hCset_ne : Cset.Nonempty := by
    refine ⟨a - 1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha1_lt_M, ?_⟩⟩
    rw [dif_pos (by omega : a - 1 + 1 < n)]
    have h1 := haa_min 0 (Nat.zero_le N) (a - 1) (by omega) (by dsimp [a]; omega)
    have h2 : M ≤ (g 0).val ⟨a - 1 + 1, by omega⟩ := by
      rcases haa_spec 0 (Nat.zero_le N) with ⟨_, hge⟩
      have hfin : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hge
    omega
  let c : ℕ := Cset.max' hCset_ne
  have hc_mem := Finset.mem_filter.mp (Finset.max'_mem Cset hCset_ne)
  have hc_lt_M : c < M := Finset.mem_range.mp hc_mem.1
  have hc_ge_a1 : a - 1 ≤ c := by
    apply Finset.le_max' Cset (a - 1)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha1_lt_M, ?_⟩
    rw [dif_pos (by omega : a - 1 + 1 < n)]
    have h1 := haa_min 0 (Nat.zero_le N) (a - 1) (by omega) (by dsimp [a]; omega)
    have h2 : M ≤ (g 0).val ⟨a - 1 + 1, by omega⟩ := by
      rcases haa_spec 0 (Nat.zero_le N) with ⟨_, hge⟩
      have hfin : (⟨a - 1 + 1, by omega⟩ : Fin n) = ⟨a, ha_lt⟩ := Fin.ext (by dsimp; omega)
      rw [hfin]; exact hge
    omega
  -- For EVERY k ≤ N: g_k(c) < g_k(c + 1), AND g_k is constant on [c + 1, M].
  have hc_jump : ∀ k (hk : k ≤ N),
      (g k).val ⟨c, by omega⟩ < (g k).val ⟨c + 1, by omega⟩ := by
    intro k hk
    by_cases hca : c = a - 1
    · have h1 := haa_min k hk c (by omega) (by rw [haa_eq k hk]; omega)
      have h2 : M ≤ (g k).val ⟨c + 1, by omega⟩ := by
        rcases haa_spec k hk with ⟨_, hge⟩
        have hfin : (⟨c + 1, by omega⟩ : Fin n) = ⟨aa k hk, by rw [haa_eq k hk]; exact ha_lt⟩ :=
          Fin.ext (by dsimp; rw [haa_eq k hk]; omega)
        rw [hfin]; exact hge
      omega
    · have hge : a ≤ c := by omega
      rw [hg_const_ge_a k hk ⟨c, by omega⟩ hge,
          hg_const_ge_a k hk ⟨c + 1, by omega⟩ (by dsimp; omega)]
      have hcond := hc_mem.2
      rw [dif_pos (by omega : c + 1 < n)] at hcond
      exact hcond
  have hc_flat : ∀ k (hk : k ≤ N) (x : ℕ) (hx1 : c + 1 ≤ x) (hx2 : x ≤ M),
      (g k).val ⟨x, by omega⟩ = (g k).val ⟨c + 1, by omega⟩ := by
    intro k hk x hx1 hx2
    have hstep_eq : ∀ y, c + 1 ≤ y → ∀ hy2 : y < M,
        (g k).val ⟨y, lt_trans hy2 hM_lt_n⟩ =
        (g k).val ⟨y + 1, lt_of_le_of_lt (Nat.succ_le_of_lt hy2) hM_lt_n⟩ := by
      intro y hy1 hy2
      have hy_lt : y < n := lt_trans hy2 hM_lt_n
      have hy1_lt : y + 1 < n := by have := hM_lt_n; omega
      have hge : a ≤ y := by omega
      rw [hg_const_ge_a k hk ⟨y, hy_lt⟩ hge,
          hg_const_ge_a k hk ⟨y + 1, hy1_lt⟩ (by dsimp; omega)]
      have hle := (g 0).mono (show (⟨y, hy_lt⟩ : Fin n) ≤ ⟨y + 1, hy1_lt⟩ by
        change y ≤ y + 1; omega)
      by_contra hne
      have hlt : (g 0).val ⟨y, hy_lt⟩ < (g 0).val ⟨y + 1, hy1_lt⟩ := by omega
      have hymem : y ∈ Cset := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr hy2, by rw [dif_pos hy1_lt]; exact hlt⟩
      have hle_c := Finset.le_max' Cset y hymem
      omega
    induction x with
    | zero => omega
    | succ x ih =>
      by_cases hxc : x + 1 = c + 1
      · congr 1; exact Fin.ext hxc
      · rw [← hstep_eq x (by omega) (by omega), ih (by omega) (by omega)]
  -- For EVERY l : Fin N: either g_l(i_l) + b_l ≤ c, or c < g_l(i_l).
  have hsplit : ∀ l : Fin N,
      (g l.val).val ⟨ii l, (hvv l).1⟩ + bb l ≤ c ∨ c < (g l.val).val ⟨ii l, (hvv l).1⟩ := by
    intro l
    by_contra hboth
    push Not at hboth
    rcases hboth with ⟨h1, h2⟩
    have hv := hvv l
    rcases hv with ⟨hi, hj, _, _, _, _, _, _, _, _, _, hflat⟩
    have ht1 : c - (g l.val).val ⟨ii l, hi⟩ ≤ bb l := by omega
    have ht2 : c - (g l.val).val ⟨ii l, hi⟩ + 1 ≤ bb l := by omega
    have hlt_j := (g l.val).lt_n ⟨jj l, hj⟩
    have hf1 := hflat (c - (g l.val).val ⟨ii l, hi⟩) ht1 (by omega)
    have hf2 := hflat (c - (g l.val).val ⟨ii l, hi⟩ + 1) ht2 (by omega)
    have hfin1 : (⟨(g l.val).val ⟨ii l, hi⟩ + (c - (g l.val).val ⟨ii l, hi⟩), by omega⟩ : Fin n) =
        ⟨c, by omega⟩ := Fin.ext (by dsimp; omega)
    have hfin2 : (⟨(g l.val).val ⟨ii l, hi⟩ + (c - (g l.val).val ⟨ii l, hi⟩ + 1), by omega⟩ : Fin n) =
        ⟨c + 1, by omega⟩ := Fin.ext (by dsimp; omega)
    rw [hfin1] at hf1
    rw [hfin2] at hf2
    have hjmp := hc_jump l.val (le_of_lt l.isLt)
    omega
  -- Monotonicity of B_k = {x : g_k(x) ≤ c}: if g_k(x) ≤ c then g_{k+1}(x) ≤ c.
  have hB_mono : ∀ l : Fin N, ∀ x : Fin n, (g l.val).val x ≤ c → (g (l.val + 1)).val x ≤ c := by
    intro l x hx
    rcases hchild l with h0 | h2
    · rw [h0]; simp only [stepH0]
      split_ifs <;> omega
    · rw [h2]; simp only [stepH2]
      split_ifs with h1 h3
      · have hv := hvv l
        rcases hv with ⟨hi, hj, hij, _, _, _, hconst, _, _, _, _, _⟩
        have hc := hconst x (by omega) (by omega)
        rw [hc] at hx ⊢
        rcases hsplit l with hle | hgt
        · exact hle
        · omega
      · omega
      · exact hx
  have hB_step : ∀ k₁ k₂ (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N), k₁ ≤ k₂ →
      ∀ x : Fin n, (g k₁).val x ≤ c → (g k₂).val x ≤ c := by
    intro k₁ k₂ hk₁ hk₂ hle x hx
    induction k₂ with
    | zero =>
      have hk10 : k₁ = 0 := by omega
      subst hk10; exact hx
    | succ k₂ ih =>
      by_cases heq : k₁ = k₂ + 1
      · subst heq; exact hx
      · exact hB_mono ⟨k₂, hk₂⟩ x (ih (by omega) (by omega))
  -- At lstar (height M), g_{lstar}(a - 1) > c, hence g_k(a - 1) > c for ALL k ≤ N!
  have ha1_gt_c_lstar : c < (g lstar.val).val ⟨a - 1, by omega⟩ := by
    have hj := hhtM_jj lstar hlstar
    have hv := hvv lstar
    rcases hv with ⟨hi, hj', hij, _, _, _, hconst, _, _, _, _, _⟩
    have hc := hconst ⟨a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    rw [hc]
    rcases hsplit lstar with hle | hgt
    · dsimp [ht] at hlstar; omega
    · exact hgt
  have ha1_gt_c : ∀ k (hk : k ≤ N), c < (g k).val ⟨a - 1, by omega⟩ := by
    intro k hk
    by_contra hle
    have hleN := hB_step k N hk le_rfl hk ⟨a - 1, by omega⟩ (by omega)
    have hle0 : (g 0).val ⟨a - 1, by omega⟩ ≤ c := by simpa [hg0, hgN] using hleN
    have hlelstar := hB_step 0 lstar.val (Nat.zero_le N) (le_of_lt lstar.isLt)
      (Nat.zero_le _) ⟨a - 1, by omega⟩ hle0
    omega
  -- Now prove g_{l+1}(a - 1) ≤ g_l(a - 1) for ALL l < N, and STRICTLY < at l = lstar!
  have hdec : ∀ l : Fin N, (g (l.val + 1)).val ⟨a - 1, by omega⟩ ≤ (g l.val).val ⟨a - 1, by omega⟩ := by
    intro l
    have hjle := hjj_le l
    rw [haa_eq l.val (le_of_lt l.isLt)] at hjle
    by_cases hja : jj l = a
    · -- Show step l has height M (by maximality of bb l and flatness on [c+1, M])!
      have hv := hvv l
      rcases hv with ⟨hi, hj, hij, h0p, hpr, hgt, hconst, hlt, hno, hb1, hble, hfl⟩
      have hgi_eq : (g l.val).val ⟨ii l, hi⟩ = (g l.val).val ⟨a - 1, by omega⟩ :=
        (hconst ⟨a - 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)).symm
      have hgi_gt_c : c < (g l.val).val ⟨ii l, hi⟩ := by
        rw [hgi_eq]; exact ha1_gt_c l.val (le_of_lt l.isLt)
      have hgi_lt_M : (g l.val).val ⟨ii l, hi⟩ < M := by
        rw [hgi_eq]; exact haa_min l.val (le_of_lt l.isLt) (a - 1) (by omega)
          (by rw [haa_eq l.val (le_of_lt l.isLt)]; omega)
      have hgj_ge_M : M ≤ (g l.val).val ⟨jj l, hj⟩ := by
        rcases haa_spec l.val (le_of_lt l.isLt) with ⟨_, hge⟩
        have hfin : (⟨jj l, hj⟩ : Fin n) =
            ⟨aa l.val (le_of_lt l.isLt), by rw [haa_eq l.val (le_of_lt l.isLt)]; exact ha_lt⟩ :=
          Fin.ext (by dsimp; rw [haa_eq l.val (le_of_lt l.isLt)]; exact hja)
        rw [hfin]; exact hge
      have hht_eq : ht l = M := by
        have hleM := hM_ge l
        by_contra hne
        have hltM : ht l < M := by omega
        let b' := M - (g l.val).val ⟨ii l, hi⟩
        have hb'_gt : bb l < b' := by dsimp [ht] at hltM; omega
        apply hmaxb l b' hb'_gt
        refine ⟨hi, hj, hij, h0p, hpr, hgt, hconst, hlt, hno, by omega, by omega, ?_⟩
        intro t ht' hlt_t
        rw [hc_flat l.val (le_of_lt l.isLt) ((g l.val).val ⟨ii l, hi⟩ + t) (by omega) (by omega),
            hc_flat l.val (le_of_lt l.isLt) ((g l.val).val ⟨ii l, hi⟩) (by omega) (by omega)]
      have h0step := hhtM_zero l hht_eq
      rw [h0step]; simp only [stepH0]
      split_ifs <;> omega
    · -- jj l < a, so a - 1 ≥ jj l, hence g_{l+1}(a - 1) = g_l(a - 1)!
      have hij := (hvv l).2.2.1
      rcases hchild l with h0 | h2
      · rw [h0]; simp only [stepH0]
        have hA : ¬ (ii l ≤ a - 1 ∧ a - 1 < jj l) := by omega
        simp [hA]
      · rw [h2]; simp only [stepH2]
        have hA : a - 1 ≠ jj l - 1 := by omega
        have hB : ¬ (ii l ≤ a - 1 ∧ a - 1 < jj l - 1) := by omega
        simp [hA, hB]
  have hstrict_lstar : (g (lstar.val + 1)).val ⟨a - 1, by omega⟩ <
      (g lstar.val).val ⟨a - 1, by omega⟩ := by
    have h0step := hhtM_zero lstar hlstar
    have hj := hhtM_jj lstar hlstar
    have hv := hvv lstar
    rcases hv with ⟨hi, hj', hij, _, _, hgt, hconst, _, _, _, _, _⟩
    rw [h0step]; simp only [stepH0]
    have hA : ii lstar ≤ (⟨a - 1, by omega⟩ : Fin n).val ∧
        (⟨a - 1, by omega⟩ : Fin n).val < jj lstar := by dsimp; omega
    rw [if_pos hA]
    have hc := hconst ⟨a - 1, by omega⟩ hA.1 hA.2
    rw [hc]; omega
  -- Telescoping gives g_N(a - 1) < g_0(a - 1) = g_N(a - 1), contradiction!
  have hmono_a1 : ∀ k₁ k₂ (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N), k₁ ≤ k₂ →
      (g k₂).val ⟨a - 1, by omega⟩ ≤ (g k₁).val ⟨a - 1, by omega⟩ := by
    intro k₁ k₂ hk₁ hk₂ hle
    induction k₂ with
    | zero =>
      have hk10 : k₁ = 0 := by omega
      subst hk10; rfl
    | succ k₂ ih =>
      by_cases heq : k₁ = k₂ + 1
      · subst heq; rfl
      · exact le_trans (hdec ⟨k₂, hk₂⟩) (ih (by omega) (by omega))
  have h1 := hmono_a1 0 lstar.val (Nat.zero_le N) (le_of_lt lstar.isLt) (Nat.zero_le _)
  have h2 := hmono_a1 (lstar.val + 1) N lstar.isLt le_rfl lstar.isLt
  have h0N : (g N).val ⟨a - 1, by omega⟩ = (g 0).val ⟨a - 1, by omega⟩ := by rw [hg0, hgN]
  omega

/-- Abreu-Nigro uniqueness theorem on `CHess n` at `q = 1`: a function into a `ℚ`-vector space
satisfying Type I and Type II modular laws and vanishing on parabolic functions vanishes identically. -/
theorem abreu_nigro_unique_CHess {n : ℕ} {F : CHess n → V}
    (hmodI : ∀ e e' e'', IsModI e e' e'' → (2 : ℚ) • F e = F e' + F e'')
    (hmodII : ∀ e e' e'', IsModII e e' e'' → (2 : ℚ) • F e = F e' + F e'')
    (hpar : ∀ e, IsParabolicC e → F e = 0) :
    ∀ e : CHess n, F e = 0 := by
  let G : Hess n → V := fun h => F (revHC h)
  have hGm1 : ∀ h0 h1 h2, HMod1 h0 h1 h2 → (2 : ℚ) • G h1 = G h0 + G h2 := by
    intro h0 h1 h2 hm
    have := hmodII _ _ _ (isModII_of_hMod1 hm)
    simpa only [G, add_comm] using this
  have hGm2 : ∀ h0 h1 h2, HMod2 h0 h1 h2 → (2 : ℚ) • G h1 = G h0 + G h2 := by
    intro h0 h1 h2 hm
    have := hmodI _ _ _ (isModI_of_hMod2 hm)
    simpa only [G, add_comm] using this
  have hGpar : ∀ h, IsParabolicH h → G h = 0 := fun h hp => hpar _ (isParabolicC_revHC hp)
  have : Std.Irrefl (Relation.TransGen (@StepTo n)) := ⟨stepTo_irrefl_transGen⟩
  have hwf : WellFounded (Relation.TransGen (@StepTo n)) :=
    Finite.wellFounded_of_trans_of_irrefl _
  have hGzero : ∀ h : Hess n, G h = 0 := by
    intro h
    refine hwf.induction (C := fun h => G h = 0) h ?_
    intro h ih
    by_cases hp : IsParabolicH h
    · exact hGpar h hp
    · rcases exists_max_validStep hp with ⟨i, j, b, hv, hmax⟩
      have hstep0 : StepTo (stepH0 h i j ⟨b, hv⟩) h := ⟨i, j, b, hv, hmax, Or.inl rfl⟩
      have hstep2 : StepTo (stepH2 h i j b hv) h := ⟨i, j, b, hv, hmax, Or.inr rfl⟩
      have hz0 : G (stepH0 h i j ⟨b, hv⟩) = 0 := ih _ (Relation.TransGen.single hstep0)
      have hz2 : G (stepH2 h i j b hv) = 0 := ih _ (Relation.TransGen.single hstep2)
      have hrel := abreu_nigro_prop_relations hGm1 hGm2 hv
      rw [hz0, hz2, smul_zero, smul_zero, add_zero] at hrel
      have hne : (((b + 1 : ℕ) : ℚ)) ≠ 0 := by positivity
      exact (smul_eq_zero.mp hrel).resolve_left hne
  intro e
  have := hGzero (revCH e)
  simpa only [G, revHC_revCH] using this

end AbreuNigro


/-! ## Section 3: Chromatic Symmetric Functions of Indifference Graphs -/

section ChromSymE

/-- Adjacency in the indifference graph associated to `e : CHess n`. -/
def adjE {n : ℕ} (e : CHess n) (u v : Fin n) : Prop :=
  (u.val < v.val ∧ e.val v ≤ u.val) ∨ (v.val < u.val ∧ e.val u ≤ v.val)

/-- The `n`-girder conjugate Hessenberg function `e(i) = i - 2`. -/
def girderCHess (n : ℕ) : CHess n where
  val i := i.val - 2
  le_self _ := Nat.sub_le _ _
  mono _ _ hij := Nat.sub_le_sub_right hij 2

lemma adjE_girder_iff {n : ℕ} (a b : Fin n) :
    adjE (girderCHess n) a b ↔ OMA.S_oeis_a321981.girderAdj n a b := by
  simp only [adjE, girderCHess, OMA.S_oeis_a321981.girderAdj, ne_eq, Fin.ext_iff]
  omega

open scoped Classical in
/-- Chromatic symmetric function of the indifference graph associated to `e : CHess n`. -/
noncomputable def chromSymE {n : ℕ} (e : CHess n) : MvPolynomial (Fin n) ℚ :=
  ∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter
      (fun f => ∀ u v, adjE e u v → f u ≠ f v),
    ∏ v : Fin n, MvPolynomial.X (f v)

lemma chromSymE_girder (n : ℕ) :
    chromSymE (girderCHess n) = OMA.S_oeis_a321981.chromSym n := by
  classical
  simp only [chromSymE, OMA.S_oeis_a321981.chromSym]
  congr 1
  ext f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h u v huv; exact h u v ((adjE_girder_iff u v).mpr huv)
  · intro h u v huv; exact h u v ((adjE_girder_iff u v).mp huv)

open scoped Classical in
/-- Abstract modular law for chromatic symmetric functions via vertex-swap involution:
given distinct vertices `v, w, u` with `v ~ w` in `adj''`, identical neighborhoods of `v` and `w`
in `adj''` outside `{v, w}`, `adj = adj'' ∪ {{w, u}}`, and `adj' = adj'' ∪ {{v, u}, {w, u}}`,
we have `2 • X(adj) = X(adj') + X(adj'')`. -/
lemma chromSym_modular_abstract {n : ℕ}
    (adj adj' adj'' : Fin n → Fin n → Prop)
    (v w u : Fin n) (hvw : v ≠ w) (hvu : v ≠ u) (hwu : w ≠ u)
    (hsym'' : ∀ a b, adj'' a b ↔ adj'' b a)
    (hvw_edge : adj'' v w)
    (hnbhd : ∀ x, x ≠ v → x ≠ w → (adj'' x v ↔ adj'' x w))
    (hadj : ∀ a b, adj a b ↔ adj'' a b ∨ (a = w ∧ b = u) ∨ (a = u ∧ b = w))
    (hadj' : ∀ a b, adj' a b ↔ adj'' a b ∨ (a = v ∧ b = u) ∨ (a = u ∧ b = v) ∨
      (a = w ∧ b = u) ∨ (a = u ∧ b = w)) :
    (2 : ℚ) • (∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter
        (fun f => ∀ a b, adj a b → f a ≠ f b),
        ∏ x : Fin n, (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℚ)) =
      (∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter
        (fun f => ∀ a b, adj' a b → f a ≠ f b),
        ∏ x : Fin n, (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℚ)) +
      (∑ f ∈ (Finset.univ : Finset (Fin n → Fin n)).filter
        (fun f => ∀ a b, adj'' a b → f a ≠ f b),
        ∏ x : Fin n, (MvPolynomial.X (f x) : MvPolynomial (Fin n) ℚ)) := by
  classical
  let P'' : (Fin n → Fin n) → Prop := fun f => ∀ a b, adj'' a b → f a ≠ f b
  let S : Finset (Fin n → Fin n) := Finset.univ.filter P''
  let S0 : Finset (Fin n → Fin n) := S.filter (fun f => f u ≠ f v ∧ f u ≠ f w)
  let S1 : Finset (Fin n → Fin n) := S.filter (fun f => f u = f v)
  let S2 : Finset (Fin n → Fin n) := S.filter (fun f => f u = f w)
  let val : (Fin n → Fin n) → MvPolynomial (Fin n) ℚ := fun f => ∏ x : Fin n, MvPolynomial.X (f x)
  have hdisj12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro f hf1 hf2
    have hP := (Finset.mem_filter.mp (Finset.mem_filter.mp hf1).1).2
    have he1 := (Finset.mem_filter.mp hf1).2
    have he2 := (Finset.mem_filter.mp hf2).2
    exact hP v w hvw_edge (he1.symm.trans he2)
  have hdisj01 : Disjoint S0 S1 := by
    rw [Finset.disjoint_left]
    intro f hf0 hf1
    exact (Finset.mem_filter.mp hf0).2.1 (Finset.mem_filter.mp hf1).2
  have hdisj02 : Disjoint S0 S2 := by
    rw [Finset.disjoint_left]
    intro f hf0 hf2
    exact (Finset.mem_filter.mp hf0).2.2 (Finset.mem_filter.mp hf2).2
  have hX'' : Finset.univ.filter (fun f => ∀ a b, adj'' a b → f a ≠ f b) = S := rfl
  have hX' : Finset.univ.filter (fun f => ∀ a b, adj' a b → f a ≠ f b) = S0 := by
    ext f
    simp only [S0, S, P'', Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      refine ⟨fun a b hab => h a b ((hadj' a b).mpr (Or.inl hab)), ?_, ?_⟩
      · exact h u v ((hadj' u v).mpr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
      · exact h u w ((hadj' u w).mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))))
    · rintro ⟨h, huv, huw⟩ a b hab
      rcases (hadj' a b).mp hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h a b h1
      · exact huv.symm
      · exact huv
      · exact huw.symm
      · exact huw
  have hX : Finset.univ.filter (fun f => ∀ a b, adj a b → f a ≠ f b) = S0 ∪ S1 := by
    ext f
    simp only [S0, S1, S, P'', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      have hP : ∀ a b, adj'' a b → f a ≠ f b :=
        fun a b hab => h a b ((hadj a b).mpr (Or.inl hab))
      have huw : f u ≠ f w := h u w ((hadj u w).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
      by_cases huv : f u = f v
      · exact Or.inr ⟨hP, huv⟩
      · exact Or.inl ⟨hP, huv, huw⟩
    · rintro (⟨hP, _, huw⟩ | ⟨hP, huv⟩) a b hab
      · rcases (hadj a b).mp hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hP a b h1
        · exact huw.symm
        · exact huw
      · have huw : f u ≠ f w := by
          intro heq
          exact hP v w hvw_edge (huv.symm.trans heq)
        rcases (hadj a b).mp hab with h1 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hP a b h1
        · exact huw.symm
        · exact huw
  have hS_eq : S = (S0 ∪ S1) ∪ S2 := by
    ext f
    simp only [S0, S1, S2, S, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hP
      by_cases huv : f u = f v
      · exact Or.inl (Or.inr ⟨hP, huv⟩)
      · by_cases huw : f u = f w
        · exact Or.inr ⟨hP, huw⟩
        · exact Or.inl (Or.inl ⟨hP, huv, huw⟩)
    · rintro ((⟨hP, _⟩ | ⟨hP, _⟩) | ⟨hP, _⟩) <;> exact hP
  -- Involution swapping colors of v and w maps S1 bijectively to S2 and preserves val.
  let sw : Equiv.Perm (Fin n) := Equiv.swap v w
  have hsw_pres : ∀ f ∈ S, f ∘ sw ∈ S := by
    intro f hf
    have hP := (Finset.mem_filter.mp hf).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro a b hab
    change f (sw a) ≠ f (sw b)
    apply hP
    by_cases hav : a = v
    · subst a
      by_cases hbw : b = w
      · subst b; simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_right]
        exact (hsym'' v w).mp hvw_edge
      · by_cases hbv : b = v
        · subst b; exact absurd rfl (hP v v hab)
        · simp only [sw, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hbv hbw]
          exact (hsym'' b w).mp ((hnbhd b hbv hbw).mp ((hsym'' b v).mpr hab))
    · by_cases haw : a = w
      · subst a
        by_cases hbv : b = v
        · subst b; simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_left]
          exact hvw_edge
        · by_cases hbw : b = w
          · subst b; exact absurd rfl (hP w w hab)
          · simp only [sw, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbv hbw]
            exact (hsym'' b v).mp ((hnbhd b hbv hbw).mpr ((hsym'' b w).mpr hab))
      · by_cases hbv : b = v
        · subst b
          simp only [sw, Equiv.swap_apply_of_ne_of_ne hav haw, Equiv.swap_apply_left]
          exact (hnbhd a hav haw).mp hab
        · by_cases hbw : b = w
          · subst b
            simp only [sw, Equiv.swap_apply_of_ne_of_ne hav haw, Equiv.swap_apply_right]
            exact (hnbhd a hav haw).mpr hab
          · simp only [sw, Equiv.swap_apply_of_ne_of_ne hav haw,
              Equiv.swap_apply_of_ne_of_ne hbv hbw]
            exact hab
  have hsum12 : ∑ f ∈ S1, val f = ∑ f ∈ S2, val f := by
    refine Finset.sum_bij (fun f _ => f ∘ sw) ?_ ?_ ?_ ?_
    · intro f hf
      have hfS := (Finset.mem_filter.mp hf).1
      have hfu := (Finset.mem_filter.mp hf).2
      refine Finset.mem_filter.mpr ⟨hsw_pres f hfS, ?_⟩
      change f (sw u) = f (sw w)
      simp only [sw, Equiv.swap_apply_of_ne_of_ne hvu.symm hwu.symm, Equiv.swap_apply_right]
      exact hfu
    · intro f₁ _ f₂ _ heq
      funext x
      have := congr_fun heq (sw x)
      simpa [Function.comp, sw] using this
    · intro f hf
      have hfS := (Finset.mem_filter.mp hf).1
      have hfu := (Finset.mem_filter.mp hf).2
      refine ⟨f ∘ sw, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨hsw_pres f hfS, ?_⟩
        change f (sw u) = f (sw v)
        simp only [sw, Equiv.swap_apply_of_ne_of_ne hvu.symm hwu.symm, Equiv.swap_apply_left]
        exact hfu
      · ext x; simp [Function.comp, sw]
    · intro f _
      dsimp only [val]
      exact (Equiv.prod_comp sw (fun x => MvPolynomial.X (f x))).symm
  have hdisj01_2 : Disjoint (S0 ∪ S1) S2 := Finset.disjoint_union_left.mpr ⟨hdisj02, hdisj12⟩
  change (2 : ℚ) • (∑ f ∈ _, val f) = (∑ f ∈ _, val f) + (∑ f ∈ _, val f)
  rw [hX, hX', hX'', hS_eq, Finset.sum_union hdisj01_2, Finset.sum_union hdisj01, hsum12]
  rw [show (2 : ℚ) • (∑ f ∈ S0, val f + ∑ f ∈ S2, val f) =
      (∑ f ∈ S0, val f + ∑ f ∈ S2, val f) + (∑ f ∈ S0, val f + ∑ f ∈ S2, val f) by
    rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]]
  abel

lemma chromSymE_modI {n : ℕ} {e e' e'' : CHess n} (hm : IsModI e e' e'') :
    (2 : ℚ) • chromSymE e = chromSymE e' + chromSymE e'' := by
  rcases hm with ⟨i, hi, hstep, hle_i, hno, he', he''⟩
  let u : Fin n := ⟨e.val ⟨i, by omega⟩, by have := e.le_self ⟨i, by omega⟩; omega⟩
  let v : Fin n := ⟨i + 1, hi⟩
  let w : Fin n := ⟨i, by omega⟩
  have huv_lt : u.val < w.val := by dsimp [u, w]; omega
  have hvw : v ≠ w := by intro h; have := congr_arg Fin.val h; dsimp [v, w] at this; omega
  have hvu : v ≠ u := by intro h; have := congr_arg Fin.val h; dsimp [v, u] at this; omega
  have hwu : w ≠ u := by intro h; have := congr_arg Fin.val h; dsimp [w, u] at this; omega
  refine chromSym_modular_abstract (adjE e) (adjE e') (adjE e'') v w u hvw hvu hwu ?_ ?_ ?_ ?_ ?_
  · intro a b; simp only [adjE]; tauto
  · right
    refine ⟨by dsimp [v, w]; omega, ?_⟩
    rw [he'' v]
    have hvne : v.val ≠ i := by dsimp [v]; omega
    simp only [hvne, if_false]
    exact hle_i
  · intro x hxv hxw
    have hxv' : x.val ≠ i + 1 := fun h => hxv (Fin.ext h)
    have hxw' : x.val ≠ i := fun h => hxw (Fin.ext h)
    simp only [adjE, he'']
    have hvne : v.val ≠ i := by dsimp [v]; omega
    have hw_eq : w.val = i := rfl
    simp only [hvne, hw_eq, if_false, if_true, hxw']
    have hno_x := hno x
    dsimp [v, w]
    omega
  · intro a b
    simp only [adjE, he'']
    by_cases ha : a = w
    · subst ha
      by_cases hb : b = u
      · subst hb
        simp only [w, u, if_true, show (e.val ⟨i, by omega⟩) ≠ i by omega, if_false]
        have : e.val ⟨i, by omega⟩ < i := by omega
        constructor
        · intro _; exact Or.inr (Or.inl ⟨trivial, trivial⟩)
        · intro _; exact Or.inr ⟨this, le_refl _⟩
      · have hbu : b.val ≠ e.val ⟨i, by omega⟩ := fun h => hb (Fin.ext h)
        have hbw : b.val ≠ i → b.val ≠ w.val := id
        simp only [Fin.ext_iff]
        dsimp [w, u] at hb hbu ⊢
        split_ifs <;> omega
    · by_cases hb : b = w
      · subst hb
        by_cases ha' : a = u
        · subst ha'
          simp only [w, u, if_true, show (e.val ⟨i, by omega⟩) ≠ i by omega, if_false]
          have : e.val ⟨i, by omega⟩ < i := by omega
          constructor
          · intro _; exact Or.inr (Or.inr ⟨trivial, trivial⟩)
          · intro _; exact Or.inl ⟨this, le_refl _⟩
        · have hau : a.val ≠ e.val ⟨i, by omega⟩ := fun h => ha' (Fin.ext h)
          simp only [Fin.ext_iff]
          dsimp [w, u] at ha' hau ⊢
          split_ifs <;> omega
      · have haw : a.val ≠ i := fun h => ha (Fin.ext h)
        have hbw : b.val ≠ i := fun h => hb (Fin.ext h)
        simp [haw, hbw, ha, hb]
  · intro a b
    simp only [adjE, he', he'']
    have ha_iff : a = v ↔ a.val = i + 1 := Fin.ext_iff
    have hb_iff : b = v ↔ b.val = i + 1 := Fin.ext_iff
    have haw_iff : a = w ↔ a.val = i := Fin.ext_iff
    have hbw_iff : b = w ↔ b.val = i := Fin.ext_iff
    have hau_iff : a = u ↔ a.val = e.val ⟨i, by omega⟩ := Fin.ext_iff
    have hbu_iff : b = u ↔ b.val = e.val ⟨i, by omega⟩ := Fin.ext_iff
    rw [ha_iff, hb_iff, haw_iff, hbw_iff, hau_iff, hbu_iff]
    have ha_i : a.val = i → e.val a = e.val ⟨i, by omega⟩ := fun h => by
      rw [show a = ⟨i, by omega⟩ from Fin.ext h]
    have hb_i : b.val = i → e.val b = e.val ⟨i, by omega⟩ := fun h => by
      rw [show b = ⟨i, by omega⟩ from Fin.ext h]
    have ha_i1 : a.val = i + 1 → e.val a = e.val ⟨i + 1, hi⟩ := fun h => by
      rw [show a = ⟨i + 1, hi⟩ from Fin.ext h]
    have hb_i1 : b.val = i + 1 → e.val b = e.val ⟨i + 1, hi⟩ := fun h => by
      rw [show b = ⟨i + 1, hi⟩ from Fin.ext h]
    split_ifs <;> (try specialize ha_i ‹_›) <;> (try specialize hb_i ‹_›) <;>
      (try specialize ha_i1 ‹_›) <;> (try specialize hb_i1 ‹_›) <;> omega

lemma chromSymE_modII {n : ℕ} {e e' e'' : CHess n} (hm : IsModII e e' e'') :
    (2 : ℚ) • chromSymE e = chromSymE e' + chromSymE e'' := by
  rcases hm with ⟨i, hi, he_pos, he_lt, hprev, hnext, hflat, he', he''⟩
  let v : Fin n := ⟨e.val ⟨i, hi⟩ - 1, by omega⟩
  let w : Fin n := ⟨e.val ⟨i, hi⟩, by omega⟩
  let u : Fin n := ⟨i, hi⟩
  have hvw : v ≠ w := by intro h; have := congr_arg Fin.val h; dsimp [v, w] at this; omega
  have hvu : v ≠ u := by intro h; have := congr_arg Fin.val h; dsimp [v, u] at this; omega
  have hwu : w ≠ u := by intro h; have := congr_arg Fin.val h; dsimp [w, u] at this; omega
  -- Note: for any x ≠ u, e.val x ≠ e.val u (by monotonicity and hprev/hnext).
  have hno_u : ∀ x : Fin n, x.val ≠ i → e.val x ≠ e.val ⟨i, hi⟩ := by
    intro x hxi
    by_cases hlt : x.val < i
    · have hipos : 0 < i := by omega
      have h1 := e.mono (show x ≤ ⟨i - 1, by omega⟩ by change x.val ≤ i - 1; omega)
      have h2 := hprev hipos
      omega
    · have hgt : i + 1 < n := by omega
      have h1 := e.mono (show (⟨i + 1, hgt⟩ : Fin n) ≤ x by change i + 1 ≤ x.val; omega)
      have h2 := hnext hgt
      omega
  refine chromSym_modular_abstract (adjE e) (adjE e') (adjE e'') v w u hvw hvu hwu ?_ ?_ ?_ ?_ ?_
  · intro a b; simp only [adjE]; tauto
  · left
    refine ⟨by dsimp [v, w]; omega, ?_⟩
    rw [he'' w]
    have hwne : w.val ≠ i := by dsimp [w]; omega
    simp only [hwne, if_false]
    have hle := e.le_self v
    dsimp [v, w] at hle hflat ⊢
    omega
  · intro x hxv hxw
    have hxv' : x.val ≠ e.val ⟨i, hi⟩ - 1 := fun h => hxv (Fin.ext h)
    have hxw' : x.val ≠ e.val ⟨i, hi⟩ := fun h => hxw (Fin.ext h)
    simp only [adjE, he'']
    have hvne : v.val ≠ i := by dsimp [v]; omega
    have hwne : w.val ≠ i := by dsimp [w]; omega
    simp only [hvne, hwne, if_false]
    by_cases hxu : x.val = i
    · simp only [hxu, if_true]
      dsimp [v, w]; omega
    · simp only [hxu, if_false]
      have hne := hno_u x hxu
      dsimp [v, w] at hflat ⊢
      omega
  · intro a b
    simp only [adjE, he'']
    have hau_iff : a = u ↔ a.val = i := Fin.ext_iff
    have hbu_iff : b = u ↔ b.val = i := Fin.ext_iff
    have haw_iff : a = w ↔ a.val = e.val ⟨i, hi⟩ := Fin.ext_iff
    have hbw_iff : b = w ↔ b.val = e.val ⟨i, hi⟩ := Fin.ext_iff
    rw [hau_iff, hbu_iff, haw_iff, hbw_iff]
    have ha_i : a.val = i → e.val a = e.val ⟨i, hi⟩ := fun h => by
      rw [show a = ⟨i, hi⟩ from Fin.ext h]
    have hb_i : b.val = i → e.val b = e.val ⟨i, hi⟩ := fun h => by
      rw [show b = ⟨i, hi⟩ from Fin.ext h]
    split_ifs <;> (try specialize ha_i ‹_›) <;> (try specialize hb_i ‹_›) <;> omega
  · intro a b
    simp only [adjE, he', he'']
    have hau_iff : a = u ↔ a.val = i := Fin.ext_iff
    have hbu_iff : b = u ↔ b.val = i := Fin.ext_iff
    have hav_iff : a = v ↔ a.val = e.val ⟨i, hi⟩ - 1 := Fin.ext_iff
    have hbv_iff : b = v ↔ b.val = e.val ⟨i, hi⟩ - 1 := Fin.ext_iff
    have haw_iff : a = w ↔ a.val = e.val ⟨i, hi⟩ := Fin.ext_iff
    have hbw_iff : b = w ↔ b.val = e.val ⟨i, hi⟩ := Fin.ext_iff
    rw [hau_iff, hbu_iff, hav_iff, hbv_iff, haw_iff, hbw_iff]
    have ha_i : a.val = i → e.val a = e.val ⟨i, hi⟩ := fun h => by
      rw [show a = ⟨i, hi⟩ from Fin.ext h]
    have hb_i : b.val = i → e.val b = e.val ⟨i, hi⟩ := fun h => by
      rw [show b = ⟨i, hi⟩ from Fin.ext h]
    split_ifs <;> (try specialize ha_i ‹_›) <;> (try specialize hb_i ‹_›) <;> omega

/-- Complete graph sum on a finite vertex set `B`: `∑_{g : B ↪ Fin n} ∏_{v ∈ B} X (g v) = |B|! * e_{|B|}`. -/
lemma sum_inj_eq_factorial_mul_esymm {n : ℕ} (B : Finset (Fin n)) :
    ∑ g ∈ (Finset.univ : Finset (B → Fin n)).filter Function.Injective,
      (∏ v : B, (MvPolynomial.X (g v) : MvPolynomial (Fin n) ℚ)) =
    MvPolynomial.C ((B.card.factorial : ℕ) : ℚ) * MvPolynomial.esymm (Fin n) ℚ B.card := by
  classical
  rw [MvPolynomial.esymm_eq_sum_subtype]
  rw [Finset.mul_sum]
  -- Group injective maps g : B → Fin n by their image s : {s : Finset (Fin n) // s.card = B.card}.
  let imgOf : (B → Fin n) → Finset (Fin n) := fun g => Finset.univ.image g
  have himg_card : ∀ g, Function.Injective g → (imgOf g).card = B.card := by
    intro g hg
    dsimp [imgOf]
    rw [Finset.card_image_of_injective _ hg]
    simp
  let S_inj := (Finset.univ : Finset (B → Fin n)).filter Function.Injective
  have hpart : ∑ g ∈ S_inj, (∏ v : B, (MvPolynomial.X (g v) : MvPolynomial (Fin n) ℚ)) =
      ∑ s : {s : Finset (Fin n) // s.card = B.card},
        ∑ g ∈ S_inj.filter (fun g => imgOf g = s.1),
          ∏ v : B, (MvPolynomial.X (g v) : MvPolynomial (Fin n) ℚ) := by
    symm
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro g hg
    have hcard := himg_card g (Finset.mem_filter.mp hg).2
    rw [Finset.sum_eq_single (⟨imgOf g, hcard⟩ : {s : Finset (Fin n) // s.card = B.card})]
    · simp
    · intro s _ hne
      have hne1 : imgOf g ≠ s.1 := fun h => hne (Subtype.ext h.symm)
      simp [hne1]
    · intro hnot; exact absurd (Finset.mem_univ _) hnot
  rw [hpart]
  refine Finset.sum_congr rfl ?_
  intro s _
  have hprod : ∀ g ∈ S_inj.filter (fun g => imgOf g = s.1),
      (∏ v : B, (MvPolynomial.X (g v) : MvPolynomial (Fin n) ℚ)) =
      ∏ i ∈ s.1, MvPolynomial.X i := by
    intro g hg
    have hg1 := Finset.mem_filter.mp hg
    have hinj := (Finset.mem_filter.mp hg1.1).2
    have himg := hg1.2
    rw [← himg]
    dsimp [imgOf]
    rw [Finset.prod_image (fun x _ y _ h => hinj h)]
  rw [Finset.sum_congr rfl hprod, Finset.sum_const]
  -- Count the fiber: bijections B ≃ s.1, of cardinality B.card.factorial.
  have hcard_fiber : (S_inj.filter (fun g => imgOf g = s.1)).card = B.card.factorial := by
    let e_fiber : {g : B → Fin n // g ∈ S_inj.filter (fun g => imgOf g = s.1)} ≃ (B ≃ s.1) :=
      { toFun := fun ⟨g, hg⟩ =>
          let hg1 := Finset.mem_filter.mp hg
          let hinj := (Finset.mem_filter.mp hg1.1).2
          let himg := hg1.2
          Equiv.ofBijective
            (fun v => ⟨g v, by rw [← himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ v)⟩)
            ⟨fun x y h => hinj (congr_arg Subtype.val h),
             fun ⟨y, hy⟩ => by
               rw [← himg] at hy
               rcases Finset.mem_image.mp hy with ⟨v, _, hv⟩
               exact ⟨v, Subtype.ext hv⟩⟩
        invFun := fun e =>
          ⟨fun v => (e v).1, by
            refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
            · intro x y h
              exact e.injective (Subtype.ext h)
            · ext y
              simp only [imgOf, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨v, rfl⟩; exact (e v).2
              · intro hy; exact ⟨e.symm ⟨y, hy⟩, by simp⟩⟩
        left_inv := fun ⟨g, hg⟩ => by ext v; rfl
        right_inv := fun e => by ext v; rfl }
    have h1 := Fintype.card_congr e_fiber
    rw [Fintype.card_coe] at h1
    rw [h1]
    have hcard_eq : Fintype.card B = Fintype.card s.1 := by
      rw [Fintype.card_coe, Fintype.card_coe, s.2]
    let eq_Bs : B ≃ s.1 := Fintype.equivOfCardEq hcard_eq
    have h2 : Fintype.card (B ≃ s.1) = Fintype.card (Equiv.Perm B) :=
      Fintype.card_congr (Equiv.equivCongr (Equiv.refl B) eq_Bs.symm)
    rw [h2, Fintype.card_perm, Fintype.card_coe]
  rw [hcard_fiber, nsmul_eq_mul, map_natCast]

/-- Fiber partition of a parabolic `e : CHess n`: the multiset of fiber sizes `{|e⁻¹(r)| : r ∈ im(e)}`. -/
noncomputable def parabolicPart {n : ℕ} (e : CHess n) : Nat.Partition n := by
  classical
  let imgs : Finset ℕ := Finset.univ.image e.val
  let parts : Multiset ℕ := imgs.val.map (fun r => (Finset.univ.filter (fun v : Fin n => e.val v = r)).card)
  refine ⟨parts, ?_, ?_⟩
  · intro k hk
    rcases Multiset.mem_map.mp hk with ⟨r, hr, rfl⟩
    rcases Finset.mem_image.mp (show r ∈ imgs from hr) with ⟨v, _, rfl⟩
    exact Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
  · dsimp [parts]
    change ∑ r ∈ imgs, (Finset.univ.filter (fun v : Fin n => e.val v = r)).card = n
    rw [← Finset.card_biUnion]
    · have hunion : imgs.biUnion (fun r => Finset.univ.filter (fun v : Fin n => e.val v = r)) =
          Finset.univ := by
        ext v
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨e.val v, Finset.mem_image_of_mem e.val (Finset.mem_univ v), rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)

/-- Parabolic clique-product formula for `chromSymE`. -/
lemma chromSymE_parabolic {n : ℕ} {e : CHess n} (hp : IsParabolicC e) :
    chromSymE e =
      MvPolynomial.C ((((parabolicPart e).parts.map Nat.factorial).prod : ℕ) : ℚ) *
      ((parabolicPart e).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod := by
  classical
  -- For parabolic e, adjE e u v ↔ u ≠ v ∧ e.val u = e.val v!
  have hadj_par : ∀ u v : Fin n, adjE e u v ↔ u ≠ v ∧ e.val u = e.val v := by
    intro u v
    constructor
    · rintro (⟨hlt, hle⟩ | ⟨hlt, hle⟩)
      · refine ⟨Fin.ne_of_lt hlt, ?_⟩
        have h1 := e.mono (show (⟨e.val v, lt_of_le_of_lt (e.le_self v) v.isLt⟩ : Fin n) ≤ u from hle)
        have h2 := e.mono (le_of_lt hlt)
        rw [hp v] at h1
        exact le_antisymm h2 h1
      · refine ⟨Fin.ne_of_gt hlt, ?_⟩
        have h1 := e.mono (show (⟨e.val u, lt_of_le_of_lt (e.le_self u) u.isLt⟩ : Fin n) ≤ v from hle)
        have h2 := e.mono (le_of_lt hlt)
        rw [hp u] at h1
        exact (le_antisymm h2 h1).symm
    · rintro ⟨hne, heq⟩
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · exact Or.inl ⟨hlt, by rw [← heq]; exact e.le_self u⟩
      · exact Or.inr ⟨hlt, by rw [heq]; exact e.le_self v⟩
  let imgs : Finset ℕ := Finset.univ.image e.val
  let B : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun v : Fin n => e.val v = r)
  have hRHS : MvPolynomial.C ((((parabolicPart e).parts.map Nat.factorial).prod : ℕ) : ℚ) *
      ((parabolicPart e).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod =
      ∏ r ∈ imgs, (MvPolynomial.C (((B r).card.factorial : ℕ) : ℚ) *
        MvPolynomial.esymm (Fin n) ℚ (B r).card) := by
    simp only [parabolicPart, imgs, B, Multiset.map_map, Function.comp_def]
    rw [Finset.prod_mul_distrib]
    congr 1
    change MvPolynomial.C ((∏ r ∈ Finset.univ.image e.val, (Finset.univ.filter (fun v => e.val v = r)).card.factorial : ℕ) : ℚ) = _
    rw [Nat.cast_prod, map_prod]
  rw [hRHS]
  have hprod_eq : ∏ r ∈ imgs, (MvPolynomial.C (((B r).card.factorial : ℕ) : ℚ) *
      MvPolynomial.esymm (Fin n) ℚ (B r).card) =
      ∏ r ∈ imgs, ∑ g ∈ (Finset.univ : Finset (B r → Fin n)).filter Function.Injective,
        (∏ v : B r, (MvPolynomial.X (g v) : MvPolynomial (Fin n) ℚ)) := by
    refine Finset.prod_congr rfl ?_
    intro r _
    exact (sum_inj_eq_factorial_mul_esymm (B r)).symm
  rw [hprod_eq, Finset.prod_sum]
  -- Bijection between proper colorings f : Fin n → Fin n and tuples g ∈ imgs.pi (fun r => Inj (B r)).
  let P_set := (Finset.univ : Finset (Fin n → Fin n)).filter (fun f => ∀ u v, adjE e u v → f u ≠ f v)
  let Q_set := imgs.pi (fun r => (Finset.univ : Finset (B r → Fin n)).filter Function.Injective)
  change ∑ f ∈ P_set, ∏ v : Fin n, (MvPolynomial.X (f v) : MvPolynomial (Fin n) ℚ) =
      ∑ g ∈ Q_set, ∏ r ∈ imgs.attach, ∏ v : B r.1, MvPolynomial.X (g r.1 r.2 v)
  refine Finset.sum_bij
    (fun (f : Fin n → Fin n) _ (r : ℕ) _ (v : B r) => f v.1) ?_ ?_ ?_ ?_
  · intro f hf
    have hP := (Finset.mem_filter.mp hf).2
    refine Finset.mem_pi.mpr ?_
    intro r _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro v₁ v₂ heq
    by_contra hne
    have hne' : v₁.1 ≠ v₂.1 := fun h => hne (Subtype.ext h)
    have he1 := (Finset.mem_filter.mp v₁.2).2
    have he2 := (Finset.mem_filter.mp v₂.2).2
    exact hP v₁.1 v₂.1 ((hadj_par v₁.1 v₂.1).mpr ⟨hne', he1.trans he2.symm⟩) heq
  · intro f₁ _ f₂ _ heq
    funext v
    have hv_img : e.val v ∈ imgs := Finset.mem_image_of_mem e.val (Finset.mem_univ v)
    have hv_B : v ∈ B (e.val v) := Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩
    have h1 := congr_fun (congr_fun (congr_fun heq (e.val v)) hv_img) ⟨v, hv_B⟩
    exact h1
  · intro g hg
    have hg_pi := Finset.mem_pi.mp hg
    have hcast : ∀ {r₁ r₂ : ℕ} (h : r₁ = r₂) (hr₁ : r₁ ∈ imgs) (hr₂ : r₂ ∈ imgs)
        (x₁ : B r₁) (x₂ : B r₂), x₁.1 = x₂.1 → g r₁ hr₁ x₁ = g r₂ hr₂ x₂ := by
      rintro r₁ _ rfl hr₁ hr₂ x₁ x₂ hx
      congr 1; exact Subtype.ext hx
    let f : Fin n → Fin n := fun v =>
      g (e.val v) (Finset.mem_image_of_mem e.val (Finset.mem_univ v))
        ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩
    refine ⟨f, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u v huv
      rcases (hadj_par u v).mp huv with ⟨hne, heq⟩
      have hu_img : e.val u ∈ imgs := Finset.mem_image_of_mem e.val (Finset.mem_univ u)
      have hinj := (Finset.mem_filter.mp (hg_pi (e.val u) hu_img)).2
      intro hcol
      dsimp [f] at hcol
      have hsame : g (e.val v) (Finset.mem_image_of_mem e.val (Finset.mem_univ v))
          ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, rfl⟩⟩ =
          g (e.val u) hu_img ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, heq.symm⟩⟩ :=
        hcast heq.symm _ _ _ _ rfl
      rw [hsame] at hcol
      exact hne (congr_arg Subtype.val (hinj hcol))
    · funext r hr v
      have hv_eq : e.val v.1 = r := (Finset.mem_filter.mp v.2).2
      dsimp [f]
      exact hcast hv_eq _ _ _ _ rfl
  · intro f _
    have hdisj : Set.PairwiseDisjoint (imgs : Set ℕ) B := by
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      exact hne ((Finset.mem_filter.mp hv1).2.symm.trans (Finset.mem_filter.mp hv2).2)
    have hunion : imgs.biUnion B = Finset.univ := by
      ext v
      simp only [Finset.mem_biUnion, B, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨e.val v, Finset.mem_image_of_mem e.val (Finset.mem_univ v), rfl⟩
    calc
      ∏ v : Fin n, (MvPolynomial.X (f v) : MvPolynomial (Fin n) ℚ)
          = ∏ v ∈ imgs.biUnion B, MvPolynomial.X (f v) := by rw [hunion]
      _ = ∏ r ∈ imgs, ∏ v ∈ B r, MvPolynomial.X (f v) := Finset.prod_biUnion hdisj
      _ = ∏ r ∈ imgs.attach, ∏ v ∈ B r.1, MvPolynomial.X (f v) := (Finset.prod_attach _ _).symm
      _ = ∏ r ∈ imgs.attach, ∏ v : B r.1, MvPolynomial.X (f v.1) := by
          refine Finset.prod_congr rfl ?_
          intro r _
          exact (Finset.prod_coe_sort (B r.1) (fun v => MvPolynomial.X (f v))).symm

end ChromSymE

/-! ## Section 4: Maya Diagrams on `Finset ℕ`, `phi_nonneg`, and `phi_erase` -/

section Maya

/-- Leftmost white boxes `W(S)`: `c ∉ S` and (`c = 0` or `c - 1 ∈ S`). -/
def mayaW (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + 2)).filter (fun c => c ∉ S ∧ (c = 0 ∨ c - 1 ∈ S))

/-- Leftmost red boxes `R(S)`: `c ∈ S`, `0 < c`, and `c - 1 ∉ S`. -/
def mayaR (S : Finset ℕ) : Finset ℕ :=
  (Finset.range (S.sup id + 2)).filter (fun c => c ∈ S ∧ 0 < c ∧ c - 1 ∉ S)

lemma mem_mayaW {S : Finset ℕ} {c : ℕ} :
    c ∈ mayaW S ↔ c ∉ S ∧ (c = 0 ∨ c - 1 ∈ S) := by
  simp only [mayaW, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨_, h0 | hm1⟩
  · omega
  · have hle : c - 1 ≤ S.sup id := Finset.le_sup (f := id) hm1
    omega

lemma mem_mayaR {S : Finset ℕ} {c : ℕ} :
    c ∈ mayaR S ↔ c ∈ S ∧ 0 < c ∧ c - 1 ∉ S := by
  simp only [mayaR, Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨hc, _, _⟩
  have hle : c ≤ S.sup id := Finset.le_sup (f := id) hc
  omega

/-- Transition probability `φ_c(δ)` at `q = 1`. -/
noncomputable def phi (S : Finset ℕ) (c : ℕ) : ℚ :=
  if c ∈ mayaW S then
    (∏ b ∈ mayaR S, ((c : ℚ) - (b : ℚ))) /
    (∏ a ∈ (mayaW S).erase c, ((c : ℚ) - (a : ℚ)))
  else 0

lemma phi_eq_zero_of_mem {S : Finset ℕ} {c : ℕ} (hc : c ∈ S) : phi S c = 0 := by
  simp only [phi, mem_mayaW]
  split_ifs with h
  · exact absurd hc h.1
  · rfl

/-- Telescoping count: for `c ∈ mayaW S`, `mayaR S` and `(mayaW S).erase c` have the SAME
number of elements strictly greater than `c`. -/
lemma card_gt_mayaR_eq_mayaW {S : Finset ℕ} {c : ℕ} (hc : c ∈ mayaW S) :
    ((mayaR S).filter (fun b => c < b)).card =
    (((mayaW S).erase c).filter (fun a => c < a)).card := by
  have hc_not : c ∉ S := (mem_mayaW.mp hc).1
  let M : ℕ := max (S.sup id + 2) (c + 1)
  have hM_not : M ∉ S := by
    intro hmem
    have hle : M ≤ S.sup id := Finset.le_sup (f := id) hmem
    omega
  -- Indicator f(k) = if k ∈ S then (1 : ℤ) else 0.
  let f : ℕ → ℤ := fun k => if k ∈ S then 1 else 0
  have hstep : ∀ i, c < i → i ≤ M →
      f (i - 1) - f i =
        (if i ∈ mayaW S then (1 : ℤ) else 0) - (if i ∈ mayaR S then (1 : ℤ) else 0) := by
    intro i hi1 hi2
    have hipos : 0 < i := by omega
    have hi0 : i ≠ 0 := by omega
    simp only [f, mem_mayaW, mem_mayaR, hi0, false_or, hipos, true_and]
    by_cases h1 : i - 1 ∈ S <;> by_cases h2 : i ∈ S <;> simp [h1, h2]
  -- Telescope ∑_{i ∈ Ioc c M} (f (i - 1) - f i) = f c - f M = 0!
  have htele : ∑ i ∈ Finset.Ioc c M, (f (i - 1) - f i) = f c - f M := by
    have hgen : ∀ k, c ≤ k → ∑ i ∈ Finset.Ioc c k, (f (i - 1) - f i) = f c - f k := by
      intro k hk
      induction k with
      | zero =>
        have hc0 : c = 0 := by omega
        subst hc0; simp
      | succ k ih =>
        by_cases hck : c = k + 1
        · subst hck; simp
        · have hck' : c ≤ k := by omega
          have hIoc : Finset.Ioc c (k + 1) = insert (k + 1) (Finset.Ioc c k) := by
            ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
          have hnot : k + 1 ∉ Finset.Ioc c k := by simp
          rw [hIoc, Finset.sum_insert hnot, ih hck']
          simp only [Nat.add_sub_cancel]
          ring
    exact hgen M (by omega)
  have hzero : f c - f M = 0 := by simp [f, hc_not, hM_not]
  have hsum_eq : ∑ i ∈ Finset.Ioc c M,
      ((if i ∈ mayaW S then (1 : ℤ) else 0) - (if i ∈ mayaR S then (1 : ℤ) else 0)) = 0 := by
    calc
      ∑ i ∈ Finset.Ioc c M,
          ((if i ∈ mayaW S then (1 : ℤ) else 0) - (if i ∈ mayaR S then (1 : ℤ) else 0))
          = ∑ i ∈ Finset.Ioc c M, (f (i - 1) - f i) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rcases Finset.mem_Ioc.mp hi with ⟨h1, h2⟩
            exact (hstep i h1 h2).symm
      _ = f c - f M := htele
      _ = 0 := hzero
  rw [Finset.sum_sub_distrib, sub_eq_zero] at hsum_eq
  have hW_sub : ((mayaW S).erase c).filter (fun a => c < a) = (Finset.Ioc c M).filter (fun i => i ∈ mayaW S) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨hne, hW⟩, hgt⟩
      have hle : i < S.sup id + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hW).1
      exact ⟨⟨hgt, by omega⟩, hW⟩
    · rintro ⟨⟨hgt, _⟩, hW⟩
      exact ⟨⟨by omega, hW⟩, hgt⟩
  have hR_sub : (mayaR S).filter (fun b => c < b) = (Finset.Ioc c M).filter (fun i => i ∈ mayaR S) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_Ioc]
    constructor
    · rintro ⟨hR, hgt⟩
      have hle : i < S.sup id + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hR).1
      exact ⟨⟨hgt, by omega⟩, hR⟩
    · rintro ⟨⟨hgt, _⟩, hR⟩
      exact ⟨hR, hgt⟩
  rw [Finset.sum_boole, Finset.sum_boole] at hsum_eq
  rw [hW_sub, hR_sub]
  exact_mod_cast hsum_eq.symm

/-- Nonnegativity of `phi S c` for every `S : Finset ℕ` and `c : ℕ`. -/
lemma phi_nonneg (S : Finset ℕ) (c : ℕ) : 0 ≤ phi S c := by
  simp only [phi]
  split_ifs with hc
  · -- Express ∏_{x ∈ T} (c - x) as (-1)^{|{x ∈ T : c < x}|} * ∏_{x ∈ T} |(c : ℚ) - x|.
    have hprod_sign : ∀ (T : Finset ℕ), (∀ x ∈ T, x ≠ c) →
        ∏ x ∈ T, ((c : ℚ) - (x : ℚ)) =
          (-1 : ℚ) ^ ((T.filter (fun x => c < x)).card) *
          ∏ x ∈ T, |(c : ℚ) - (x : ℚ)| := by
      intro T hT
      have hsplit : T = T.filter (fun x => c < x) ∪ T.filter (fun x => ¬ c < x) :=
        (Finset.filter_union_filter_not_eq (fun x => c < x) T).symm
      have hdisj : Disjoint (T.filter (fun x => c < x)) (T.filter (fun x => ¬ c < x)) :=
        Finset.disjoint_filter_filter_not T T (fun x => c < x)
      have hprod_split1 : ∏ x ∈ T, ((c : ℚ) - (x : ℚ)) =
          (∏ x ∈ T.filter (fun x => c < x), ((c : ℚ) - (x : ℚ))) *
          (∏ x ∈ T.filter (fun x => ¬ c < x), ((c : ℚ) - (x : ℚ))) := by
        conv_lhs => rw [hsplit]
        exact Finset.prod_union hdisj
      have hprod_split2 : ∏ x ∈ T, |(c : ℚ) - (x : ℚ)| =
          (∏ x ∈ T.filter (fun x => c < x), |(c : ℚ) - (x : ℚ)|) *
          (∏ x ∈ T.filter (fun x => ¬ c < x), |(c : ℚ) - (x : ℚ)|) := by
        conv_lhs => rw [hsplit]
        exact Finset.prod_union hdisj
      have h1 : ∏ x ∈ T.filter (fun x => c < x), ((c : ℚ) - (x : ℚ)) =
          (-1 : ℚ) ^ ((T.filter (fun x => c < x)).card) *
          ∏ x ∈ T.filter (fun x => c < x), |(c : ℚ) - (x : ℚ)| := by
        rw [← Finset.prod_const (-1 : ℚ), ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl ?_
        intro x hx
        have hlt : c < x := (Finset.mem_filter.mp hx).2
        have hneg : (c : ℚ) - (x : ℚ) < 0 := by
          have : (c : ℚ) < (x : ℚ) := Nat.cast_lt.mpr hlt
          linarith
        rw [abs_of_neg hneg]; ring
      have h2 : ∏ x ∈ T.filter (fun x => ¬ c < x), ((c : ℚ) - (x : ℚ)) =
          ∏ x ∈ T.filter (fun x => ¬ c < x), |(c : ℚ) - (x : ℚ)| := by
        refine Finset.prod_congr rfl ?_
        intro x hx
        have hle : x ≤ c := not_lt.mp (Finset.mem_filter.mp hx).2
        have hnn : 0 ≤ (c : ℚ) - (x : ℚ) := by
          have : (x : ℚ) ≤ (c : ℚ) := Nat.cast_le.mpr hle
          linarith
        rw [abs_of_nonneg hnn]
      rw [hprod_split1, hprod_split2, h1, h2, mul_assoc]
    have hR_ne : ∀ b ∈ mayaR S, b ≠ c := by
      intro b hb heq
      subst heq
      exact (mem_mayaW.mp hc).1 (mem_mayaR.mp hb).1
    have hW_ne : ∀ a ∈ (mayaW S).erase c, a ≠ c := fun a ha => (Finset.mem_erase.mp ha).1
    rw [hprod_sign (mayaR S) hR_ne, hprod_sign ((mayaW S).erase c) hW_ne,
        card_gt_mayaR_eq_mayaW hc]
    have hsign_ne : (-1 : ℚ) ^ (((mayaW S).erase c).filter (fun a => c < a)).card ≠ 0 :=
      pow_ne_zero _ (by norm_num)
    rw [mul_div_mul_left _ _ hsign_ne]
    exact div_nonneg (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      (Finset.prod_nonneg fun _ _ => abs_nonneg _)
  · exact le_refl 0

/-- Hikita Corollary 4.10 at `q = 1`: removing `d ∈ S` multiplies `phi S c` by `(c - d - 1) / (c - d)`
for every `c ≠ d`. Proved directly by the 4-case analysis on `(d = 0 ∨ d - 1 ∈ S)` and `d + 1 ∈ S`. -/
lemma phi_erase {S : Finset ℕ} {d c : ℕ} (hd : d ∈ S) (hcd : c ≠ d) :
    phi (S.erase d) c = (((c : ℚ) - (d : ℚ) - 1) / ((c : ℚ) - (d : ℚ))) * phi S c := by
  have hcd_q : ((c : ℚ) - (d : ℚ)) ≠ 0 := by
    intro h; apply hcd; exact Nat.cast_injective (sub_eq_zero.mp h)
  -- Helper for evaluating prod over S.erase vs S.
  have hden_ne : ∀ (T : Finset ℕ), ∏ a ∈ T.erase c, ((c : ℚ) - (a : ℚ)) ≠ 0 := by
    intro T
    rw [Finset.prod_ne_zero_iff]
    intro a ha
    have hne : a ≠ c := (Finset.mem_erase.mp ha).1
    intro h0; exact hne (Nat.cast_injective (sub_eq_zero.mp h0)).symm
  -- Determine W(S.erase d) and R(S.erase d) in the 4 cases on (prev, next).
  by_cases hprev : d = 0 ∨ d - 1 ∈ S <;> by_cases hnext : d + 1 ∈ S
  · -- Case 4: prev = true, next = true.
    -- W(S.erase d) = insert d (W S) (with d ∉ W S), R(S.erase d) = insert (d + 1) (R S) (with d + 1 ∉ R S).
    have hd_notW : d ∉ mayaW S := fun h => (mem_mayaW.mp h).1 hd
    have hd1_notR : d + 1 ∉ mayaR S := fun h => (mem_mayaR.mp h).2.2 (by simpa using hd)
    have hW_eq : mayaW (S.erase d) = insert d (mayaW S) := by
      ext x
      simp only [mem_mayaW, Finset.mem_insert, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [true_or, iff_true, ne_eq, not_true_eq_false, false_and, not_false_eq_true,
          true_and]
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · rcases hprev with h0 | hdm1
          · exact absurd h0 hd0
          · exact Or.inr ⟨by omega, hdm1⟩
      · by_cases hxd1 : x = d + 1
        · subst x; simp [hnext]
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxm1]
    have hR_eq : mayaR (S.erase d) = insert (d + 1) (mayaR S) := by
      ext x
      simp only [mem_mayaR, Finset.mem_insert, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        rintro (h1 | ⟨_, h2, h3⟩)
        · omega
        · rcases hprev with rfl | h4
          · omega
          · exact absurd h4 h3
      · by_cases hxd1 : x = d + 1
        · subst x
          refine ⟨fun _ => Or.inl rfl, fun _ => ⟨⟨by omega, hnext⟩, Nat.succ_pos d, ?_⟩⟩
          simp
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxd1, hxm1]
    have hiff : c ∈ mayaW (S.erase d) ↔ c ∈ mayaW S := by
      rw [hW_eq]; simp [hcd]
    simp only [phi, hiff]
    split_ifs with hcW
    · rw [hW_eq, hR_eq]
      have hW_er : (insert d (mayaW S)).erase c = insert d ((mayaW S).erase c) :=
        Finset.erase_insert_of_ne hcd.symm
      rw [hW_er, Finset.prod_insert hd1_notR,
          Finset.prod_insert (fun h => hd_notW (Finset.mem_erase.mp h).2)]
      push_cast
      have hd1 := hden_ne (mayaW S)
      field_simp [hcd_q, hd1]
      ring
    · ring
  · -- Case 2: prev = true, next = false.
    -- W(S.erase d) = insert d ((W S).erase (d + 1)), R(S.erase d) = R S.
    have hd_notW : d ∉ mayaW S := fun h => (mem_mayaW.mp h).1 hd
    have hd1_inW : d + 1 ∈ mayaW S := mem_mayaW.mpr ⟨hnext, Or.inr (by simpa using hd)⟩
    have hW_eq : mayaW (S.erase d) = insert d ((mayaW S).erase (d + 1)) := by
      ext x
      simp only [mem_mayaW, Finset.mem_insert, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [true_or, iff_true, ne_eq, not_true_eq_false, false_and, not_false_eq_true,
          true_and]
        by_cases hd0 : d = 0
        · exact Or.inl hd0
        · rcases hprev with h0 | hdm1
          · exact absurd h0 hd0
          · exact Or.inr ⟨by omega, hdm1⟩
      · by_cases hxd1 : x = d + 1
        · subst x; simp
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxd1, hxm1]
    have hR_eq : mayaR (S.erase d) = mayaR S := by
      ext x
      simp only [mem_mayaR, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        rintro ⟨_, h2, h3⟩
        rcases hprev with rfl | h4
        · omega
        · exact absurd h4 h3
      · by_cases hxd1 : x = d + 1
        · subst x; simp [hnext]
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxm1]
    by_cases hcd1 : c = d + 1
    · subst hcd1
      have hnotW : d + 1 ∉ mayaW (S.erase d) := by
        rw [hW_eq]; simp
      simp only [phi, hnotW, if_false]
      push_cast; ring
    · have hiff : c ∈ mayaW (S.erase d) ↔ c ∈ mayaW S := by
        rw [hW_eq]; simp [hcd, hcd1]
      simp only [phi, hiff]
      split_ifs with hcW
      · rw [hW_eq, hR_eq]
        have hW_er : (insert d ((mayaW S).erase (d + 1))).erase c =
            insert d (((mayaW S).erase c).erase (d + 1)) := by
          rw [Finset.erase_insert_of_ne hcd.symm, Finset.erase_right_comm]
        have hd1_mem : d + 1 ∈ (mayaW S).erase c := Finset.mem_erase.mpr ⟨Ne.symm hcd1, hd1_inW⟩
        have hprod_er := Finset.mul_prod_erase ((mayaW S).erase c) (fun a => (c : ℚ) - (a : ℚ)) hd1_mem
        have hnotd : d ∉ ((mayaW S).erase c).erase (d + 1) :=
          fun h => hd_notW (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
        rw [hW_er, Finset.prod_insert hnotd]
        have hcd1_q : ((c : ℚ) - ((d + 1 : ℕ) : ℚ)) ≠ 0 := by
          intro h; apply hcd1; exact Nat.cast_injective (sub_eq_zero.mp h)
        have hden2 : ∏ a ∈ ((mayaW S).erase c).erase (d + 1), ((c : ℚ) - (a : ℚ)) ≠ 0 := by
          intro h; apply hden_ne (mayaW S); rw [← hprod_er, h, mul_zero]
        rw [← hprod_er]
        push_cast at hcd1_q ⊢
        field_simp [hcd_q, hcd1_q, hden2]
        ring
      · ring
  · -- Case 3: prev = false, next = true.
    -- W(S.erase d) = W S, R(S.erase d) = insert (d + 1) ((R S).erase d).
    have hd_pos : 0 < d := by push Not at hprev; omega
    have hdm1_not : d - 1 ∉ S := by push Not at hprev; exact hprev.2
    have hd_inR : d ∈ mayaR S := mem_mayaR.mpr ⟨hd, hd_pos, hdm1_not⟩
    have hd1_notR : d + 1 ∉ mayaR S := fun h => (mem_mayaR.mp h).2.2 (by simpa using hd)
    have hW_eq : mayaW (S.erase d) = mayaW S := by
      ext x
      simp only [mem_mayaW, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [ne_eq, not_true_eq_false, false_and, not_false_eq_true, true_and, hd, iff_false]
        rintro (h0 | ⟨_, hm⟩)
        · exact hprev (Or.inl h0)
        · exact hprev (Or.inr hm)
      · by_cases hxd1 : x = d + 1
        · subst x; simp [hnext]
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxm1]
    have hR_eq : mayaR (S.erase d) = insert (d + 1) ((mayaR S).erase d) := by
      ext x
      simp only [mem_mayaR, Finset.mem_insert, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        simp only [ne_eq, not_true_eq_false, false_and, false_iff]
        rintro (h1 | ⟨h2, _⟩)
        omega
      · by_cases hxd1 : x = d + 1
        · subst x
          refine ⟨fun _ => Or.inl rfl, fun _ => ⟨⟨by omega, hnext⟩, Nat.succ_pos d, ?_⟩⟩
          simp
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxd1, hxm1]
    simp only [phi, hW_eq, hR_eq]
    split_ifs with hcW
    · have hnotd1 : d + 1 ∉ (mayaR S).erase d := fun h => hd1_notR (Finset.mem_erase.mp h).2
      rw [Finset.prod_insert hnotd1]
      have hprod_R := Finset.mul_prod_erase (mayaR S) (fun b => (c : ℚ) - (b : ℚ)) hd_inR
      rw [← hprod_R]
      push_cast
      have hden1 := hden_ne (mayaW S)
      field_simp [hcd_q, hden1]
      ring
    · ring
  · -- Case 1: prev = false, next = false.
    -- W(S.erase d) = (W S).erase (d + 1), R(S.erase d) = (R S).erase d.
    have hd_pos : 0 < d := by push Not at hprev; omega
    have hdm1_not : d - 1 ∉ S := by push Not at hprev; exact hprev.2
    have hd_inR : d ∈ mayaR S := mem_mayaR.mpr ⟨hd, hd_pos, hdm1_not⟩
    have hd1_inW : d + 1 ∈ mayaW S := mem_mayaW.mpr ⟨hnext, Or.inr (by simpa using hd)⟩
    have hW_eq : mayaW (S.erase d) = (mayaW S).erase (d + 1) := by
      ext x
      simp only [mem_mayaW, Finset.mem_erase]
      by_cases hxd : x = d
      · subst x
        have hnd1 : d ≠ d + 1 := by omega
        simp only [hnd1, true_and, ne_eq, not_true_eq_false, false_and, not_false_eq_true, hd,
          iff_false]
        rintro (h0 | ⟨_, hm⟩)
        · exact hprev (Or.inl h0)
        · exact hprev (Or.inr hm)
      · by_cases hxd1 : x = d + 1
        · subst x; simp
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxd1, hxm1]
    have hR_eq : mayaR (S.erase d) = (mayaR S).erase d := by
      ext x
      simp only [mem_mayaR, Finset.mem_erase]
      by_cases hxd : x = d
      · subst hxd; simp
      · by_cases hxd1 : x = d + 1
        · subst hxd1; simp [hnext]
        · have hxm1 : x - 1 ≠ d := by omega
          simp [hxd, hxm1]
    by_cases hcd1 : c = d + 1
    · subst hcd1
      have hnotW : d + 1 ∉ mayaW (S.erase d) := by rw [hW_eq]; simp
      simp only [phi, hnotW, if_false]
      push_cast; ring
    · have hiff : c ∈ mayaW (S.erase d) ↔ c ∈ mayaW S := by
        rw [hW_eq]; simp [hcd1]
      simp only [phi, hiff]
      split_ifs with hcW
      · rw [hW_eq, hR_eq]
        have hd1_mem : d + 1 ∈ (mayaW S).erase c := Finset.mem_erase.mpr ⟨Ne.symm hcd1, hd1_inW⟩
        have hprod_W := Finset.mul_prod_erase ((mayaW S).erase c) (fun a => (c : ℚ) - (a : ℚ)) hd1_mem
        have hprod_R := Finset.mul_prod_erase (mayaR S) (fun b => (c : ℚ) - (b : ℚ)) hd_inR
        rw [Finset.erase_right_comm]
        have hcd1_q : ((c : ℚ) - ((d + 1 : ℕ) : ℚ)) ≠ 0 := by
          intro h; apply hcd1; exact Nat.cast_injective (sub_eq_zero.mp h)
        have hden2 : ∏ a ∈ ((mayaW S).erase c).erase (d + 1), ((c : ℚ) - (a : ℚ)) ≠ 0 := by
          intro h; apply hden_ne (mayaW S); rw [← hprod_W, h, mul_zero]
        rw [← hprod_W, ← hprod_R]
        push_cast at hcd1_q ⊢
        field_simp [hcd_q, hcd1_q, hden2]
        ring
      · ring

/-- Corollary: inserting `d ∉ S` relates `phi S c` to `phi (insert d S) c`. -/
lemma phi_eq_of_insert {S : Finset ℕ} {d c : ℕ} (hd : d ∉ S) (hcd : c ≠ d) :
    phi S c = (((c : ℚ) - (d : ℚ) - 1) / ((c : ℚ) - (d : ℚ))) * phi (insert d S) c := by
  have h := phi_erase (S := insert d S) (d := d) (c := c) (Finset.mem_insert_self d S) hcd
  simpa [Finset.erase_insert hd] using h

/-- For `S = Finset.range m`, `mayaW S = {m}`, `mayaR S = ∅`, and `phi S m = 1`. -/
lemma mayaW_range (m : ℕ) : mayaW (Finset.range m) = {m} := by
  ext c
  simp only [mem_mayaW, Finset.mem_singleton, Finset.mem_range]
  omega

lemma mayaR_range (m : ℕ) : mayaR (Finset.range m) = ∅ := by
  ext c
  simp only [mem_mayaR, Finset.notMem_empty, iff_false, Finset.mem_range]
  omega

lemma phi_range (m : ℕ) : phi (Finset.range m) m = 1 := by
  simp [phi, mayaW_range, mayaR_range]

end Maya


/-! ## Section 5: Hikita's `q = 1` Skyline Operators, Key Lemmas 1-3, and Main Theorem -/

section Hikita

/-- A skyline column-choice word of length `n`: `w t` is the 0-indexed column of box `t`. -/
abbrev Word (n : ℕ) := Fin n → ℕ

/-- The `ℚ`-vector space formally spanned by skyline words of length `n`. -/
abbrev Vec (n : ℕ) := Word n →₀ ℚ

/-- Append box `n` in column `c`. -/
def snocWord {n : ℕ} (w : Word n) (c : ℕ) : Word (n + 1) :=
  Fin.snoc w c

/-- Active columns of `w` with threshold `r`: columns occupied by boxes at indices `t ≥ r`. -/
def activeSet {n : ℕ} (r : ℕ) (w : Word n) : Finset ℕ :=
  (Finset.univ.filter (fun t : Fin n => r ≤ t.val)).image w

/-- Action of Hikita's operator `Ω_r` on a basis word `w : Word n` at `q = 1`. -/
noncomputable def omegaWord {n : ℕ} (r : ℕ) (w : Word n) : Vec (n + 1) :=
  ∑ c ∈ mayaW (activeSet r w), phi (activeSet r w) c • Finsupp.single (snocWord w c) 1

/-- Linear operator `Ω_r : Vec n →ₗ[ℚ] Vec (n + 1)` at `q = 1`. -/
noncomputable def omegaOp {n : ℕ} (r : ℕ) : Vec n →ₗ[ℚ] Vec (n + 1) :=
  Finsupp.linearCombination ℚ (omegaWord r)

lemma omegaOp_single {n : ℕ} (r : ℕ) (w : Word n) (a : ℚ) :
    omegaOp r (Finsupp.single w a) = a • omegaWord r w :=
  Finsupp.linearCombination_single ℚ a w

lemma omegaOp_single_one {n : ℕ} (r : ℕ) (w : Word n) :
    omegaOp r (Finsupp.single w 1) = omegaWord r w := by
  rw [omegaOp_single, one_smul]

/-- Swap the columns of boxes `m` and `m + 1`. -/
def swapWord {n : ℕ} (m : ℕ) (hm : m + 1 < n) (w : Word n) : Word n :=
  w ∘ Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩

lemma swapWord_invol {n : ℕ} (m : ℕ) (hm : m + 1 < n) (w : Word n) :
    swapWord m hm (swapWord m hm w) = w := by
  ext t
  simp [swapWord]

lemma snocWord_swapWord {n : ℕ} (m : ℕ) (hm : m + 1 < n) (w : Word n) (c : ℕ) :
    snocWord (swapWord m hm w) c = swapWord m (by omega) (snocWord w c) := by
  ext t
  refine Fin.lastCases ?_ ?_ t
  · simp only [snocWord, swapWord, Function.comp_apply]
    have hne1 : Fin.last n ≠ ⟨m, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    have hne2 : Fin.last n ≠ ⟨m + 1, by omega⟩ := by
      intro h; have := congr_arg Fin.val h; simp at this; omega
    rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_last, Fin.snoc_last]
  · intro i
    simp only [snocWord, swapWord, Function.comp_apply, Fin.snoc_castSucc]
    by_cases h1 : i = ⟨m, by omega⟩
    · subst h1
      have h1' : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
      have h2' : (⟨m + 1, hm⟩ : Fin n).castSucc = ⟨m + 1, by omega⟩ := Fin.ext rfl
      rw [h1', Equiv.swap_apply_left, Equiv.swap_apply_left, ← h2', Fin.snoc_castSucc]
    · by_cases h2 : i = ⟨m + 1, hm⟩
      · subst h2
        have h1' : (⟨m, by omega⟩ : Fin n).castSucc = ⟨m, by omega⟩ := Fin.ext rfl
        have h2' : (⟨m + 1, hm⟩ : Fin n).castSucc = ⟨m + 1, by omega⟩ := Fin.ext rfl
        rw [h2', Equiv.swap_apply_right, Equiv.swap_apply_right, ← h1', Fin.snoc_castSucc]
      · have h1' : i.castSucc ≠ ⟨m, by omega⟩ := fun h => h1 (Fin.ext (by simpa using congr_arg Fin.val h))
        have h2' : i.castSucc ≠ ⟨m + 1, by omega⟩ := fun h => h2 (Fin.ext (by simpa using congr_arg Fin.val h))
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2',
            Fin.snoc_castSucc]

lemma snocWord_snocWord_swap {n : ℕ} (w : Word n) (c d : ℕ) :
    swapWord n (by omega) (snocWord (snocWord w c) d) = snocWord (snocWord w d) c := by
  ext t
  refine Fin.lastCases ?_ ?_ t
  · simp only [snocWord, swapWord, Function.comp_apply]
    have hlast : Fin.last (n + 1) = ⟨n + 1, by omega⟩ := Fin.ext rfl
    have hcast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
    conv_lhs => rw [hlast, Equiv.swap_apply_right, hcast, Fin.snoc_castSucc, Fin.snoc_last]
    rw [Fin.snoc_last]
  · intro i
    refine Fin.lastCases ?_ ?_ i
    · simp only [snocWord, swapWord, Function.comp_apply]
      have hcast : (Fin.last n).castSucc = (⟨n, by omega⟩ : Fin (n + 2)) := Fin.ext rfl
      have hlast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
      rw [hcast, Equiv.swap_apply_left, hlast, Fin.snoc_last, ← hcast, Fin.snoc_castSucc,
          Fin.snoc_last]
    · intro j
      simp only [snocWord, swapWord, Function.comp_apply]
      have hne1 : j.castSucc.castSucc ≠ ⟨n, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      have hne2 : j.castSucc.castSucc ≠ ⟨n + 1, by omega⟩ := by
        intro h; have := congr_arg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, Fin.snoc_castSucc, Fin.snoc_castSucc,
          Fin.snoc_castSucc, Fin.snoc_castSucc]

/-- Box `k` is the topmost box in its column `w k`. -/
def isTop {n : ℕ} (w : Word n) (k : Fin n) : Prop :=
  ∀ t : Fin n, k.val < t.val → w t ≠ w k

/-- Auxiliary vector `μ_m(w)` at `q = 1` (Hikita Definition 4.6). -/
noncomputable def muWord {n : ℕ} (m : ℕ) (hm : m + 1 < n) (w : Word n) : Vec n := by
  classical
  exact if isTop w ⟨m, by omega⟩ ∧ isTop w ⟨m + 1, hm⟩ then
    let a : ℚ := (w ⟨m, by omega⟩ : ℚ)
    let b : ℚ := (w ⟨m + 1, hm⟩ : ℚ)
    ((a - b - 1) / (a - b)) • Finsupp.single w 1 +
    ((b - a - 1) / (b - a)) • Finsupp.single (swapWord m hm w) 1
  else 0

/-- Auxiliary subspace `K_{m, n}` spanned by `w - τ_m(w)`. -/
noncomputable def KSub (n m : ℕ) (hm : m + 1 < n) : Submodule ℚ (Vec n) :=
  Submodule.span ℚ (Set.range fun w : Word n =>
    Finsupp.single w 1 - Finsupp.single (swapWord m hm w) 1)

/-- Auxiliary subspace `M_{m, n}` spanned by `μ_m(w)`. -/
noncomputable def MSub (n m : ℕ) (hm : m + 1 < n) : Submodule ℚ (Vec n) :=
  Submodule.span ℚ (Set.range fun w : Word n => muWord m hm w)

lemma activeSet_snoc {n : ℕ} (r : ℕ) (hr : r ≤ n) (w : Word n) (c : ℕ) :
    activeSet r (snocWord w c) = insert c (activeSet r w) := by
  ext x
  simp only [activeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨t, ht, rfl⟩
    revert ht
    refine Fin.lastCases ?_ ?_ t
    · intro _; left; simp [snocWord]
    · intro i ht
      right
      refine ⟨i, ht, ?_⟩
      simp [snocWord]
  · rintro (rfl | ⟨i, hi, rfl⟩)
    · exact ⟨Fin.last n, by simpa using hr, by simp [snocWord]⟩
    · exact ⟨i.castSucc, hi, by simp [snocWord]⟩

lemma activeSet_swap_of_ne {n : ℕ} (r m : ℕ) (hm : m + 1 < n) (hne : r ≠ m + 1) (w : Word n) :
    activeSet r (swapWord m hm w) = activeSet r w := by
  ext x
  simp only [activeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, swapWord,
    Function.comp_apply]
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩
  have hge_iff : ∀ t : Fin n, r ≤ (sw t).val ↔ r ≤ t.val := by
    intro t
    by_cases h1 : t = ⟨m, by omega⟩
    · subst h1; simp only [sw, Equiv.swap_apply_left]; omega
    · by_cases h2 : t = ⟨m + 1, hm⟩
      · subst h2; simp only [sw, Equiv.swap_apply_right]; omega
      · simp only [sw, Equiv.swap_apply_of_ne_of_ne h1 h2]
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨sw t, (hge_iff t).mpr ht, rfl⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨sw t, (hge_iff t).mpr ht, by simp [sw]⟩

/-- Hikita Lemma 3.8 (1): for `r ≠ m + 1`, `Ω_r (KSub n m) ⊆ KSub (n + 1) m`. -/
lemma omegaOp_mem_KSub {n r m : ℕ} (hm : m + 1 < n) (hne : r ≠ m + 1) {v : Vec n}
    (hv : v ∈ KSub n m hm) : omegaOp r v ∈ KSub (n + 1) m (by omega) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    rw [map_sub, omegaOp_single_one, omegaOp_single_one]
    simp only [omegaWord, activeSet_swap_of_ne r m hm hne w]
    rw [← Finset.sum_sub_distrib]
    refine Submodule.sum_mem _ ?_
    intro c _
    rw [← smul_sub, snocWord_swapWord m hm w c]
    refine Submodule.smul_mem _ _ ?_
    exact Submodule.subset_span ⟨snocWord w c, rfl⟩
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Hikita Lemma 3.8 (2): for `r ≤ m`, `Ω_r (MSub n m) ⊆ MSub (n + 1) m`. -/
lemma omegaOp_mem_MSub {n r m : ℕ} (hm : m + 1 < n) (hle : r ≤ m) {v : Vec n}
    (hv : v ∈ MSub n m hm) : omegaOp r v ∈ MSub (n + 1) m (by omega) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    simp only [muWord]
    split_ifs with htop
    · rcases htop with ⟨htop1, htop2⟩
      have hne_r : r ≠ m + 1 := by omega
      rw [map_add, map_smul, map_smul, omegaOp_single_one, omegaOp_single_one]
      simp only [omegaWord, activeSet_swap_of_ne r m hm hne_r w]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Submodule.sum_mem _ ?_
      intro c hc
      have hca : c ≠ w ⟨m, by omega⟩ := by
        intro heq; subst heq
        apply (mem_mayaW.mp hc).1
        exact Finset.mem_image.mpr ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, rfl⟩
      have hcb : c ≠ w ⟨m + 1, hm⟩ := by
        intro heq; subst heq
        apply (mem_mayaW.mp hc).1
        exact Finset.mem_image.mpr ⟨⟨m + 1, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, rfl⟩
      have htop1' : isTop (snocWord w c) ⟨m, by omega⟩ := by
        intro t ht
        revert ht
        refine Fin.lastCases ?_ ?_ t
        · intro _
          simp only [snocWord, Fin.snoc_last]
          have hcast : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]; exact hca
        · intro i ht
          simp only [snocWord]
          have hcast : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact htop1 i ht
      have htop2' : isTop (snocWord w c) ⟨m + 1, by omega⟩ := by
        intro t ht
        revert ht
        refine Fin.lastCases ?_ ?_ t
        · intro _
          simp only [snocWord, Fin.snoc_last]
          have hcast : (⟨m + 1, by omega⟩ : Fin (n + 1)) = (⟨m + 1, hm⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc]; exact hcb
        · intro i ht
          simp only [snocWord]
          have hcast : (⟨m + 1, by omega⟩ : Fin (n + 1)) = (⟨m + 1, hm⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, Fin.snoc_castSucc, Fin.snoc_castSucc]
          exact htop2 i ht
      have hmu_eq : phi (activeSet r w) c • muWord m (by omega) (snocWord w c) =
          (((w ⟨m, by omega⟩ : ℚ) - (w ⟨m + 1, hm⟩ : ℚ) - 1) /
            ((w ⟨m, by omega⟩ : ℚ) - (w ⟨m + 1, hm⟩ : ℚ))) •
            (phi (activeSet r w) c • Finsupp.single (snocWord w c) 1) +
          (((w ⟨m + 1, hm⟩ : ℚ) - (w ⟨m, by omega⟩ : ℚ) - 1) /
            ((w ⟨m + 1, hm⟩ : ℚ) - (w ⟨m, by omega⟩ : ℚ))) •
            (phi (activeSet r w) c • Finsupp.single (snocWord (swapWord m hm w) c) 1) := by
        simp only [muWord, htop1', htop2', and_self, if_true]
        have hw1 : snocWord w c ⟨m, by omega⟩ = w ⟨m, by omega⟩ := by
          have hcast : (⟨m, by omega⟩ : Fin (n + 1)) = (⟨m, by omega⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, snocWord, Fin.snoc_castSucc]
        have hw2 : snocWord w c ⟨m + 1, by omega⟩ = w ⟨m + 1, hm⟩ := by
          have hcast : (⟨m + 1, by omega⟩ : Fin (n + 1)) = (⟨m + 1, hm⟩ : Fin n).castSucc := Fin.ext rfl
          rw [hcast, snocWord, Fin.snoc_castSucc]
        rw [hw1, hw2, snocWord_swapWord m hm w c, smul_add, smul_smul, smul_smul, smul_smul,
            smul_smul, mul_comm (phi (activeSet r w) c), mul_comm (phi (activeSet r w) c)]
      rw [← hmu_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨snocWord w c, rfl⟩)
    · rw [map_zero]; exact Submodule.zero_mem _
  · rw [map_zero]; exact Submodule.zero_mem _
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_smul]; exact Submodule.smul_mem _ a hx

/-- Helper: express `omegaWord r w` as a sum over any finite superset `U ⊇ mayaW (activeSet r w)`. -/
lemma omegaWord_eq_sum_superset {n : ℕ} (r : ℕ) (w : Word n) (U : Finset ℕ)
    (hU : mayaW (activeSet r w) ⊆ U) :
    omegaWord r w = ∑ c ∈ U, phi (activeSet r w) c • Finsupp.single (snocWord w c) 1 := by
  simp only [omegaWord]
  refine Finset.sum_subset hU ?_
  intro c _ hcnot
  simp [phi, hcnot]

/-- Hikita Lemma 3.9 (Key Lemma 1) at `q = 1`: for `r ≤ n`, `Ω_r (Ω_r v) ∈ MSub (n + 2) n`. -/
lemma key1 {n r : ℕ} (hr : r ≤ n) (v : Vec n) :
    omegaOp r (omegaOp r v) ∈ MSub (n + 2) n (by omega) := by
  classical
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro v₁ v₂ h1 h2; rw [map_add, map_add]; exact Submodule.add_mem _ h1 h2
  · intro w a
    rw [omegaOp_single, map_smul]
    refine Submodule.smul_mem _ a ?_
    set S := activeSet r w
    -- Expand Ω_r (Ω_r (single w 1)) on a finite superset U containing all needed columns.
    let U : Finset ℕ := (Finset.range (S.sup id + 3)).filter (fun c => c ∉ S)
    have hW_sub : mayaW S ⊆ U := by
      intro c hc
      have h1 := Finset.mem_filter.mp hc
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by
        have := Finset.mem_range.mp h1.1; omega), h1.2.1⟩
    have hW_ins_sub : ∀ c ∈ mayaW S, mayaW (insert c S) ⊆ U := by
      intro c hc d hd
      have hdW := mem_mayaW.mp hd
      have hd_not : d ∉ S := fun h => hdW.1 (Finset.mem_insert_of_mem h)
      have hc_lt : c < S.sup id + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hc).1
      have hd_lt : d < S.sup id + 3 := by
        rcases hdW.2 with rfl | hdm1
        · omega
        · rcases Finset.mem_insert.mp hdm1 with heq | hmem
          · omega
          · have hle := Finset.le_sup (f := id) hmem; dsimp at hle; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hd_lt, hd_not⟩
    rw [omegaWord_eq_sum_superset r w U hW_sub, map_sum]
    have hstep : ∑ c ∈ U, omegaOp r (phi S c • Finsupp.single (snocWord w c) 1) =
        ∑ c ∈ U, ∑ d ∈ U,
          (if c = d then 0 else phi S c * phi (insert c S) d) •
            Finsupp.single (snocWord (snocWord w c) d) 1 := by
      refine Finset.sum_congr rfl ?_
      intro c _
      by_cases hcW : c ∈ mayaW S
      · rw [map_smul, omegaOp_single_one,
            omegaWord_eq_sum_superset r (snocWord w c) U (by
              rw [activeSet_snoc r hr w c]; exact hW_ins_sub c hcW),
            activeSet_snoc r hr w c, Finset.smul_sum]
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [smul_smul]
        by_cases hcd : c = d
        · subst hcd
          rw [if_pos rfl, phi_eq_zero_of_mem (Finset.mem_insert_self c (activeSet r w)), mul_zero]
        · rw [if_neg hcd]
      · have hphi0 : phi S c = 0 := by simp [phi, hcW]
        rw [hphi0, zero_smul, map_zero]
        symm
        refine Finset.sum_eq_zero ?_
        intro d _
        by_cases hcd : c = d <;> simp [hcd]
    rw [hstep]
    -- Rewrite using phi_eq_of_insert and pair (c, d) with (d, c) for c < d!
    let term : ℕ → ℕ → Vec (n + 2) := fun c d =>
      (if c = d then 0 else phi S c * phi (insert c S) d) •
        Finsupp.single (snocWord (snocWord w c) d) 1
    -- Split U × U into diagonal (0), upper (c < d), and lower (d < c).
    have hpair : ∑ c ∈ U, ∑ d ∈ U, term c d =
        ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2), (term p.1 p.2 + term p.2 p.1) := by
      rw [← Finset.sum_product']
      let P1 := (U ×ˢ U).filter (fun p => p.1 < p.2)
      let P2 := (U ×ˢ U).filter (fun p => p.2 < p.1)
      let P0 := (U ×ˢ U).filter (fun p => p.1 = p.2)
      have hunion : U ×ˢ U = (P1 ∪ P2) ∪ P0 := by
        ext ⟨c, d⟩
        simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
        constructor
        · intro h; rcases lt_trichotomy c d with h1 | h2 | h3
          · exact Or.inl (Or.inl ⟨h, h1⟩)
          · exact Or.inr ⟨h, h2⟩
          · exact Or.inl (Or.inr ⟨h, h3⟩)
        · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
      have hdisj12 : Disjoint P1 P2 := by
        rw [Finset.disjoint_left]; intro p h1 h2
        have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      have hdisj12_0 : Disjoint (P1 ∪ P2) P0 := by
        rw [Finset.disjoint_left]; intro p h12 h0
        have := (Finset.mem_filter.mp h0).2
        rcases Finset.mem_union.mp h12 with h1 | h2
        · have := (Finset.mem_filter.mp h1).2; omega
        · have := (Finset.mem_filter.mp h2).2; omega
      conv_lhs => rw [hunion, Finset.sum_union hdisj12_0, Finset.sum_union hdisj12]
      have hP0_zero : ∑ p ∈ P0, term p.1 p.2 = 0 := by
        refine Finset.sum_eq_zero ?_
        intro p hp
        have hEq := (Finset.mem_filter.mp hp).2
        simp [term, hEq]
      have hP2_eq : ∑ p ∈ P2, term p.1 p.2 = ∑ p ∈ P1, term p.2 p.1 := by
        refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
        · intro p₁ _ p₂ _ h; ext <;> [exact congr_arg Prod.snd h; exact congr_arg Prod.fst h]
        · intro p hp
          rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
          rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
          exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
        · intro _ _; rfl
      rw [hP0_zero, add_zero, hP2_eq, ← Finset.sum_add_distrib]
    rw [hpair]
    refine Submodule.sum_mem _ ?_
    intro p hp
    rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
    rcases Finset.mem_product.mp hmem with ⟨hcU, hdU⟩
    have hc_not : p.1 ∉ S := (Finset.mem_filter.mp hcU).2
    have hd_not : p.2 ∉ S := (Finset.mem_filter.mp hdU).2
    have hne : p.1 ≠ p.2 := ne_of_lt hlt
    have htop1 : isTop (snocWord (snocWord w p.1) p.2) ⟨n, by omega⟩ := by
      intro t ht
      have ht_eq : t = Fin.last (n + 1) := Fin.ext (by dsimp at ht ⊢; omega)
      subst ht_eq
      have hcast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
      rw [hcast, snocWord, snocWord, Fin.snoc_last, Fin.snoc_castSucc, Fin.snoc_last]
      exact hne.symm
    have htop2 : isTop (snocWord (snocWord w p.1) p.2) ⟨n + 1, by omega⟩ := by
      intro t ht; dsimp at ht; exfalso; omega
    have hmu : (phi (insert p.2 S) p.1 * phi (insert p.1 S) p.2) •
        muWord n (by omega) (snocWord (snocWord w p.1) p.2) =
        term p.1 p.2 + term p.2 p.1 := by
      simp only [muWord, htop1, htop2, and_self, if_true, term, hne, hne.symm, if_false]
      have hw1 : snocWord (snocWord w p.1) p.2 ⟨n, by omega⟩ = p.1 := by
        have hcast : (⟨n, by omega⟩ : Fin (n + 2)) = (Fin.last n).castSucc := Fin.ext rfl
        rw [hcast, snocWord, snocWord, Fin.snoc_castSucc, Fin.snoc_last]
      have hw2 : snocWord (snocWord w p.1) p.2 ⟨n + 1, by omega⟩ = p.2 := by
        have hlast : (⟨n + 1, by omega⟩ : Fin (n + 2)) = Fin.last (n + 1) := Fin.ext rfl
        rw [hlast, snocWord, Fin.snoc_last]
      rw [hw1, hw2, snocWord_snocWord_swap w p.1 p.2, smul_add, smul_smul, smul_smul]
      rw [phi_eq_of_insert hd_not hne, phi_eq_of_insert hc_not hne.symm]
      congr 1 <;> congr 1 <;> ring
    rw [← hmu]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨snocWord (snocWord w p.1) p.2, rfl⟩)

/-- Hikita Lemma 3.10 (Key Lemma 2) at `q = 1`: for `m + 1 < n` and `v ∈ MSub n m`,
`(2 • Ω_{m+1} - Ω_m - Ω_{m+2}) v ∈ KSub (n + 1) m`. -/
lemma key2 {n m : ℕ} (hm : m + 1 < n) {v : Vec n} (hv : v ∈ MSub n m hm) :
    (2 : ℚ) • omegaOp (m + 1) v - omegaOp m v - omegaOp (m + 2) v ∈
      KSub (n + 1) m (by omega) := by
  classical
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    simp only [muWord]
    split_ifs with htop
    · rcases htop with ⟨htop1, htop2⟩
      set a := w ⟨m, by omega⟩
      set b := w ⟨m + 1, hm⟩
      have hab : a ≠ b := (htop1 ⟨m + 1, hm⟩ (by dsimp; omega)).symm
      have hab_q : (a : ℚ) - (b : ℚ) ≠ 0 := by
        intro h; exact hab (Nat.cast_injective (sub_eq_zero.mp h))
      have hba_q : (b : ℚ) - (a : ℚ) ≠ 0 := by
        intro h; exact hab.symm (Nat.cast_injective (sub_eq_zero.mp h))
      set S := activeSet (m + 1) w
      -- Relations among the four active sets (Hikita Section 4.3).
      have ha_notS : a ∉ S := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨t, ht, hwt⟩
        have ht' : m + 1 ≤ t.val := (Finset.mem_filter.mp ht).2
        exact htop1 t (by dsimp; omega) hwt
      have hb_inS : b ∈ S :=
        Finset.mem_image.mpr ⟨⟨m + 1, hm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
      have hSm : activeSet m w = insert a S := by
        ext x
        simp only [activeSet, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert]
        constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases htm : t.val = m
          · left; rw [show t = ⟨m, by omega⟩ from Fin.ext htm]
          · right; exact ⟨t, by omega, rfl⟩
        · rintro (rfl | ⟨t, ht, rfl⟩)
          · exact ⟨⟨m, by omega⟩, le_rfl, rfl⟩
          · exact ⟨t, by omega, rfl⟩
      have hSm2 : activeSet (m + 2) w = S.erase b := by
        ext x
        simp only [activeSet, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          refine ⟨htop2 t (by dsimp; omega), ⟨t, by omega, rfl⟩⟩
        · rintro ⟨hne, t, ht, rfl⟩
          refine ⟨t, ?_, rfl⟩
          by_contra hlt
          have hteq : t = ⟨m + 1, hm⟩ := Fin.ext (by dsimp; omega)
          subst hteq; exact hne rfl
      have hSm_sw : activeSet m (swapWord m hm w) = insert a S := by
        rw [activeSet_swap_of_ne m m hm (by omega), hSm]
      have hSm2_sw : activeSet (m + 2) (swapWord m hm w) = S.erase b := by
        rw [activeSet_swap_of_ne (m + 2) m hm (by omega), hSm2]
      have hS_sw : activeSet (m + 1) (swapWord m hm w) = insert a (S.erase b) := by
        ext x
        simp only [activeSet, S, swapWord, Function.comp_apply, Finset.mem_image, Finset.mem_filter,
          Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          by_cases ht1 : t = ⟨m + 1, hm⟩
          · subst ht1; left; simp [a]
          · right
            have ht0 : t ≠ ⟨m, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1]
            have htgt : m + 1 < t.val := by
              have : t.val ≠ m + 1 := fun h => ht1 (Fin.ext h); omega
            exact ⟨htop2 t htgt, ⟨t, ht, rfl⟩⟩
        · rintro (rfl | ⟨hne, t, ht, rfl⟩)
          · exact ⟨⟨m + 1, hm⟩, le_rfl, by simp [a]⟩
          · have ht1 : t ≠ ⟨m + 1, hm⟩ := fun h => by subst h; exact hne rfl
            have ht0 : t ≠ ⟨m, by omega⟩ := fun h => by have := congr_arg Fin.val h; dsimp at this; omega
            exact ⟨t, ht, by rw [Equiv.swap_apply_of_ne_of_ne ht0 ht1]⟩
      -- Common finite superset U for all four Maya diagrams.
      let U : Finset ℕ := Finset.range (max (S.sup id) (max a b) + 4)
      have hU_sub : ∀ T : Finset ℕ, T ⊆ insert a S → mayaW T ⊆ U := by
        intro T hT c hc
        have h1 := Finset.mem_filter.mp hc
        have hlt := Finset.mem_range.mp h1.1
        have hsup : T.sup id ≤ max (S.sup id) (max a b) := by
          refine Finset.sup_le ?_
          intro x hx
          rcases Finset.mem_insert.mp (hT hx) with rfl | hxS
          · exact le_trans (le_max_left a b) (le_max_right _ _)
          · exact le_trans (Finset.le_sup (f := id) hxS) (le_max_left _ _)
        exact Finset.mem_range.mpr (by omega)
      have hsub1 : mayaW S ⊆ U := hU_sub S (Finset.subset_insert a S)
      have hsub2 : mayaW (insert a S) ⊆ U := hU_sub (insert a S) le_rfl
      have hsub3 : mayaW (S.erase b) ⊆ U :=
        hU_sub (S.erase b) (Finset.Subset.trans (Finset.erase_subset b S) (Finset.subset_insert a S))
      have hsub4 : mayaW (insert a (S.erase b)) ⊆ U :=
        hU_sub (insert a (S.erase b)) (Finset.insert_subset_insert a (Finset.erase_subset b S))
      -- Expand LHS over c ∈ U.
      let ca : ℚ := ((a : ℚ) - (b : ℚ) - 1) / ((a : ℚ) - (b : ℚ))
      let cb : ℚ := ((b : ℚ) - (a : ℚ) - 1) / ((b : ℚ) - (a : ℚ))
      let coeff1 : ℕ → ℚ := fun c =>
        ca * (2 * phi S c - phi (insert a S) c - phi (S.erase b) c)
      let coeff2 : ℕ → ℚ := fun c =>
        cb * (2 * phi (insert a (S.erase b)) c - phi (insert a S) c - phi (S.erase b) c)
      -- Main rational identity: coeff1 c + coeff2 c = 0 for every c ∈ ℕ!
      have hcancel : ∀ c : ℕ, coeff1 c + coeff2 c = 0 := by
        intro c
        simp only [coeff1, coeff2, ca, cb]
        by_cases hca : c = a
        · subst hca
          have h1 : phi (insert a S) a = 0 := phi_eq_zero_of_mem (Finset.mem_insert_self a S)
          have h2 : phi (insert a (S.erase b)) a = 0 :=
            phi_eq_zero_of_mem (Finset.mem_insert_self a (S.erase b))
          have h3 : phi (S.erase b) a = (((a : ℚ) - (b : ℚ) - 1) / ((a : ℚ) - (b : ℚ))) * phi S a :=
            phi_erase hb_inS hab
          rw [h1, h2, h3]
          field_simp [hab_q, hba_q]
          ring
        · by_cases hcb : c = b
          · subst hcb
            have h1 : phi S b = 0 := phi_eq_zero_of_mem hb_inS
            have h2 : phi (insert a S) b = 0 :=
              phi_eq_zero_of_mem (Finset.mem_insert_of_mem hb_inS)
            have h3 : phi (S.erase b) b =
                (((b : ℚ) - (a : ℚ) - 1) / ((b : ℚ) - (a : ℚ))) * phi (insert a (S.erase b)) b :=
              phi_eq_of_insert (fun h => ha_notS (Finset.mem_erase.mp h).2) hab.symm
            rw [h1, h2, h3]
            field_simp [hab_q, hba_q]
            ring
          · -- c ≠ a and c ≠ b: express all 4 values in terms of phi (insert a S) c!
            have hca_q : (c : ℚ) - (a : ℚ) ≠ 0 := by
              intro h; exact hca (Nat.cast_injective (sub_eq_zero.mp h))
            have hcb_q : (c : ℚ) - (b : ℚ) ≠ 0 := by
              intro h; exact hcb (Nat.cast_injective (sub_eq_zero.mp h))
            have h1 : phi S c = (((c : ℚ) - (a : ℚ) - 1) / ((c : ℚ) - (a : ℚ))) * phi (insert a S) c :=
              phi_eq_of_insert ha_notS hca
            have h2 : phi (insert a (S.erase b)) c =
                (((c : ℚ) - (b : ℚ) - 1) / ((c : ℚ) - (b : ℚ))) * phi (insert a S) c := by
              have hEq : insert a (S.erase b) = (insert a S).erase b :=
                (Finset.erase_insert_of_ne hab).symm
              rw [hEq]
              exact phi_erase (Finset.mem_insert_of_mem hb_inS) hcb
            have h3 : phi (S.erase b) c =
                (((c : ℚ) - (b : ℚ) - 1) / ((c : ℚ) - (b : ℚ))) * phi S c :=
              phi_erase hb_inS hcb
            rw [h3, h2, h1]
            field_simp [hab_q, hba_q, hca_q, hcb_q]
            ring
      -- Assemble the sum over c ∈ U as ∑ c ∈ U, coeff1 c • (snoc w c - snoc (swap w) c) ∈ KSub!
      have hLHS : (2 : ℚ) • omegaOp (m + 1)
            (ca • Finsupp.single w 1 + cb • Finsupp.single (swapWord m hm w) 1) -
          omegaOp m (ca • Finsupp.single w 1 + cb • Finsupp.single (swapWord m hm w) 1) -
          omegaOp (m + 2) (ca • Finsupp.single w 1 + cb • Finsupp.single (swapWord m hm w) 1) =
          ∑ c ∈ U, coeff1 c •
            (Finsupp.single (snocWord w c) 1 -
             Finsupp.single (swapWord m (by omega) (snocWord w c)) 1) := by
        simp only [map_add, map_smul, omegaOp_single_one]
        rw [omegaWord_eq_sum_superset (m + 1) w U hsub1,
            omegaWord_eq_sum_superset (m + 1) (swapWord m hm w) U (by rw [hS_sw]; exact hsub4),
            omegaWord_eq_sum_superset m w U (by rw [hSm]; exact hsub2),
            omegaWord_eq_sum_superset m (swapWord m hm w) U (by rw [hSm_sw]; exact hsub2),
            omegaWord_eq_sum_superset (m + 2) w U (by rw [hSm2]; exact hsub3),
            omegaWord_eq_sum_superset (m + 2) (swapWord m hm w) U (by rw [hSm2_sw]; exact hsub3)]
        rw [hSm, hSm_sw, hSm2, hSm2_sw, hS_sw]
        simp only [smul_add, Finset.smul_sum, smul_smul, ← Finset.sum_add_distrib,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [← snocWord_swapWord m hm w c]
        have hc2 : coeff2 c = -coeff1 c := eq_neg_of_add_eq_zero_right (hcancel c)
        have hrew : (2 * (ca * phi S c)) • Finsupp.single (snocWord w c) (1 : ℚ) +
              (2 * (cb * phi (insert a (S.erase b)) c)) • Finsupp.single (snocWord (swapWord m hm w) c) (1 : ℚ) -
              ((ca * phi (insert a S) c) • Finsupp.single (snocWord w c) (1 : ℚ) +
               (cb * phi (insert a S) c) • Finsupp.single (snocWord (swapWord m hm w) c) (1 : ℚ)) -
              ((ca * phi (S.erase b) c) • Finsupp.single (snocWord w c) (1 : ℚ) +
               (cb * phi (S.erase b) c) • Finsupp.single (snocWord (swapWord m hm w) c) (1 : ℚ)) =
            coeff1 c • Finsupp.single (snocWord w c) (1 : ℚ) +
            coeff2 c • Finsupp.single (snocWord (swapWord m hm w) c) (1 : ℚ) := by
          have h1 : coeff1 c = 2 * (ca * phi S c) - ca * phi (insert a S) c - ca * phi (S.erase b) c := by
            dsimp [coeff1]; ring
          have h2 : coeff2 c = 2 * (cb * phi (insert a (S.erase b)) c) -
              cb * phi (insert a S) c - cb * phi (S.erase b) c := by
            dsimp [coeff2]; ring
          rw [h1, h2, sub_smul, sub_smul, sub_smul, sub_smul]
          abel
        rw [hrew, hc2, neg_smul, smul_sub, sub_eq_add_neg]
      rw [hLHS]
      refine Submodule.sum_mem _ ?_
      intro c _
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨snocWord w c, rfl⟩)
    · simp
  · simp
  · intro x y _ _ hx hy
    have hEq : (2 : ℚ) • omegaOp (m + 1) (x + y) - omegaOp m (x + y) - omegaOp (m + 2) (x + y) =
        ((2 : ℚ) • omegaOp (m + 1) x - omegaOp m x - omegaOp (m + 2) x) +
        ((2 : ℚ) • omegaOp (m + 1) y - omegaOp m y - omegaOp (m + 2) y) := by
      simp only [map_add, smul_add]; abel
    rw [hEq]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    have hEq : (2 : ℚ) • omegaOp (m + 1) (a • x) - omegaOp m (a • x) - omegaOp (m + 2) (a • x) =
        a • ((2 : ℚ) • omegaOp (m + 1) x - omegaOp m x - omegaOp (m + 2) x) := by
      simp only [map_smul, smul_sub, smul_comm (2 : ℚ) a]
    rw [hEq]; exact Submodule.smul_mem _ a hx

/-- Hikita Lemma 3.11 (Key Lemma 3) at `q = 1`: for `r < n`,
`(2 • Ω_{r+1} Ω_r - Ω_r Ω_r - Ω_{r+1} Ω_{r+1}) v ∈ KSub (n + 2) n`. -/
lemma key3 {n r : ℕ} (hr : r < n) (v : Vec n) :
    (2 : ℚ) • omegaOp (r + 1) (omegaOp r v) -
      omegaOp r (omegaOp r v) -
      omegaOp (r + 1) (omegaOp (r + 1) v) ∈ KSub (n + 2) n (by omega) := by
  classical
  refine Finsupp.induction_linear v ?_ ?_ ?_
  · simp
  · intro v₁ v₂ h1 h2
    have hEq : (2 : ℚ) • omegaOp (r + 1) (omegaOp r (v₁ + v₂)) -
          omegaOp r (omegaOp r (v₁ + v₂)) -
          omegaOp (r + 1) (omegaOp (r + 1) (v₁ + v₂)) =
        ((2 : ℚ) • omegaOp (r + 1) (omegaOp r v₁) - omegaOp r (omegaOp r v₁) -
          omegaOp (r + 1) (omegaOp (r + 1) v₁)) +
        ((2 : ℚ) • omegaOp (r + 1) (omegaOp r v₂) - omegaOp r (omegaOp r v₂) -
          omegaOp (r + 1) (omegaOp (r + 1) v₂)) := by
      simp only [map_add, smul_add]; abel
    rw [hEq]; exact Submodule.add_mem _ h1 h2
  · intro w a
    have hsmul : (2 : ℚ) • omegaOp (r + 1) (omegaOp r (Finsupp.single w a)) -
          omegaOp r (omegaOp r (Finsupp.single w a)) -
          omegaOp (r + 1) (omegaOp (r + 1) (Finsupp.single w a)) =
        a • ((2 : ℚ) • omegaOp (r + 1) (omegaOp r (Finsupp.single w 1)) -
          omegaOp r (omegaOp r (Finsupp.single w 1)) -
          omegaOp (r + 1) (omegaOp (r + 1) (Finsupp.single w 1))) := by
      simp only [omegaOp_single, map_smul, smul_sub, one_smul, smul_comm (2 : ℚ) a]
    rw [hsmul]
    refine Submodule.smul_mem _ a ?_
    set S := activeSet r w
    by_cases htop : isTop w ⟨r, hr⟩
    · -- Box r is at the top of column b = w r.
      set b := w ⟨r, hr⟩
      have hb_inS : b ∈ S :=
        Finset.mem_image.mpr ⟨⟨r, hr⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩, rfl⟩
      have hSr1 : activeSet (r + 1) w = S.erase b := by
        ext x
        simp only [activeSet, S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_erase]
        constructor
        · rintro ⟨t, ht, rfl⟩
          exact ⟨htop t (by dsimp; omega), ⟨t, by omega, rfl⟩⟩
        · rintro ⟨hne, t, ht, rfl⟩
          refine ⟨t, ?_, rfl⟩
          by_contra hlt
          have hteq : t = ⟨r, hr⟩ := Fin.ext (by dsimp; omega)
          subst hteq; exact hne rfl
      -- Common finite superset U containing all needed columns.
      let U : Finset ℕ := Finset.range (S.sup id + 5)
      have hW_sub : ∀ T : Finset ℕ, (∀ x ∈ T, x < S.sup id + 3) → mayaW T ⊆ U := by
        intro T hT c hc
        have h1 := Finset.mem_filter.mp hc
        have hlt := Finset.mem_range.mp h1.1
        have hsup : T.sup id ≤ S.sup id + 2 := Finset.sup_le (fun x hx => by
          have := hT x hx; dsimp; omega)
        exact Finset.mem_range.mpr (by omega)
      have hS_bd : ∀ x ∈ S, x < S.sup id + 3 := fun x hx => by
        have := Finset.le_sup (f := id) hx; dsimp at this; omega
      have hSer_bd : ∀ x ∈ S.erase b, x < S.sup id + 3 :=
        fun x hx => hS_bd x (Finset.mem_erase.mp hx).2
      -- Helper to expand Ω_{r2} (Ω_{r1} (single w 1)) as ∑_{c ∈ U} ∑_{d ∈ U} coeff c d • single (snoc (snoc w c) d) 1.
      have hexpand : ∀ (r₁ r₂ : ℕ), r₁ ≤ n → r₂ ≤ n →
          (activeSet r₁ w = S ∨ activeSet r₁ w = S.erase b) →
          (activeSet r₂ w = S ∨ activeSet r₂ w = S.erase b) →
          omegaOp r₂ (omegaOp r₁ (Finsupp.single w 1)) =
            ∑ c ∈ U, ∑ d ∈ U,
              (phi (activeSet r₁ w) c * phi (insert c (activeSet r₂ w)) d) •
                Finsupp.single (snocWord (snocWord w c) d) 1 := by
        intro r₁ r₂ hr1 hr2 hA1 hA2
        have hsub1 : mayaW (activeSet r₁ w) ⊆ U := by
          rcases hA1 with h | h <;> rw [h]
          · exact hW_sub S hS_bd
          · exact hW_sub (S.erase b) hSer_bd
        rw [omegaOp_single_one, omegaWord_eq_sum_superset r₁ w U hsub1, map_sum]
        refine Finset.sum_congr rfl ?_
        intro c hc
        rw [map_smul, omegaOp_single_one]
        by_cases hcW : c ∈ mayaW (activeSet r₁ w)
        · have hc_lt : c < S.sup id + 2 := by
            have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hcW).1
            have hsup : (activeSet r₁ w).sup id ≤ S.sup id := by
              rcases hA1 with h | h
              · rw [h]
              · rw [h]; exact Finset.sup_mono (Finset.erase_subset b S)
            omega
          have hsub2 : mayaW (insert c (activeSet r₂ w)) ⊆ U := by
            refine hW_sub _ ?_
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hx2
            · omega
            · rcases hA2 with h | h <;> rw [h] at hx2
              · exact hS_bd x hx2
              · exact hSer_bd x hx2
          rw [omegaWord_eq_sum_superset r₂ (snocWord w c) U (by
                rw [activeSet_snoc r₂ hr2 w c]; exact hsub2),
              activeSet_snoc r₂ hr2 w c, Finset.smul_sum]
          refine Finset.sum_congr rfl ?_
          intro d _
          rw [smul_smul]
        · have hphi0 : phi (activeSet r₁ w) c = 0 := by simp [phi, hcW]
          simp [hphi0]
      -- Expand all three terms!
      rw [hexpand r (r + 1) (by omega) (by omega) (Or.inl rfl) (Or.inr hSr1),
          hexpand r r (by omega) (by omega) (Or.inl rfl) (Or.inl rfl),
          hexpand (r + 1) (r + 1) (by omega) (by omega) (Or.inr hSr1) (Or.inr hSr1)]
      rw [hSr1]
      -- Combine into ∑_{c ∈ U} ∑_{d ∈ U} coeff c d • single (snoc (snoc w c) d) 1.
      let coeff : ℕ → ℕ → ℚ := fun c d =>
        2 * (phi S c * phi (insert c (S.erase b)) d) -
        phi S c * phi (insert c S) d -
        phi (S.erase b) c * phi (insert c (S.erase b)) d
      have hcomb : (2 : ℚ) • (∑ c ∈ U, ∑ d ∈ U,
              (phi S c * phi (insert c (S.erase b)) d) •
                Finsupp.single (snocWord (snocWord w c) d) (1 : ℚ)) -
            (∑ c ∈ U, ∑ d ∈ U,
              (phi S c * phi (insert c S) d) •
                Finsupp.single (snocWord (snocWord w c) d) (1 : ℚ)) -
            (∑ c ∈ U, ∑ d ∈ U,
              (phi (S.erase b) c * phi (insert c (S.erase b)) d) •
                Finsupp.single (snocWord (snocWord w c) d) (1 : ℚ)) =
          ∑ c ∈ U, ∑ d ∈ U, coeff c d • Finsupp.single (snocWord (snocWord w c) d) (1 : ℚ) := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro d _
        rw [smul_smul]
        dsimp only [coeff]
        rw [sub_smul, sub_smul]
      rw [hcomb]
      -- Key claim: coeff c d + coeff d c = 0 for EVERY c, d ∈ ℕ (and coeff c c = 0)!
      have hdiag : ∀ c : ℕ, coeff c c = 0 := by
        intro c
        simp only [coeff, phi_eq_zero_of_mem (Finset.mem_insert_self c _), mul_zero, sub_self]
      have hantisym : ∀ c d : ℕ, c ≠ d → coeff c d + coeff d c = 0 := by
        intro c d hcd
        simp only [coeff]
        by_cases hcS : c ∈ S
        · by_cases hcb : c = b
          · subst hcb
            -- c = b, d ≠ b.
            have hd_ne_b : d ≠ b := hcd.symm
            by_cases hdS : d ∈ S
            · have h1 : phi S b = 0 := phi_eq_zero_of_mem hb_inS
              have h2 : phi S d = 0 := phi_eq_zero_of_mem hdS
              have h3 : phi (S.erase b) d = 0 :=
                phi_eq_zero_of_mem (Finset.mem_erase.mpr ⟨hd_ne_b, hdS⟩)
              have h4 : phi (insert b (S.erase b)) d = 0 :=
                phi_eq_zero_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hd_ne_b, hdS⟩))
              rw [h1, h2, h3, h4]; ring
            · -- c = b, d ∉ S (the Hikita b ↔ d case!).
              have h1 : phi S b = 0 := phi_eq_zero_of_mem hb_inS
              have h2 : phi (insert d S) b = 0 :=
                phi_eq_zero_of_mem (Finset.mem_insert_of_mem hb_inS)
              have h3 : insert b (S.erase b) = S := Finset.insert_erase hb_inS
              rw [h1, h2, h3]
              have hdb_q : (d : ℚ) - (b : ℚ) ≠ 0 := by
                intro h; exact hd_ne_b (Nat.cast_injective (sub_eq_zero.mp h))
              have hbd_q : (b : ℚ) - (d : ℚ) ≠ 0 := by
                intro h; exact hd_ne_b.symm (Nat.cast_injective (sub_eq_zero.mp h))
              have h4 : phi (S.erase b) d =
                  (((d : ℚ) - (b : ℚ) - 1) / ((d : ℚ) - (b : ℚ))) * phi S d :=
                phi_erase hb_inS hd_ne_b
              have h5 : phi (S.erase b) b =
                  (((b : ℚ) - (d : ℚ) - 1) / ((b : ℚ) - (d : ℚ))) * phi (insert d (S.erase b)) b :=
                phi_eq_of_insert (fun h => hdS (Finset.mem_erase.mp h).2) hcd
              rw [h4, h5]
              field_simp [hdb_q, hbd_q]
              ring
          · -- c ∈ S, c ≠ b: all terms vanish!
            have hc_er : c ∈ S.erase b := Finset.mem_erase.mpr ⟨hcb, hcS⟩
            have h1 : phi S c = 0 := phi_eq_zero_of_mem hcS
            have h2 : phi (S.erase b) c = 0 := phi_eq_zero_of_mem hc_er
            have h3 : phi (insert d S) c = 0 := phi_eq_zero_of_mem (Finset.mem_insert_of_mem hcS)
            have h4 : phi (insert d (S.erase b)) c = 0 :=
              phi_eq_zero_of_mem (Finset.mem_insert_of_mem hc_er)
            rw [h1, h2, h3, h4]; ring
        · by_cases hdS : d ∈ S
          · by_cases hdb : d = b
            · subst hdb
              -- d = b, c ∉ S (symmetric to c = b, d ∉ S!).
              have h1 : phi S b = 0 := phi_eq_zero_of_mem hb_inS
              have h2 : phi (insert c S) b = 0 :=
                phi_eq_zero_of_mem (Finset.mem_insert_of_mem hb_inS)
              have h3 : insert b (S.erase b) = S := Finset.insert_erase hb_inS
              rw [h1, h2, h3]
              have hcb_q : (c : ℚ) - (b : ℚ) ≠ 0 := by
                intro h; exact hcd (Nat.cast_injective (sub_eq_zero.mp h))
              have hbc_q : (b : ℚ) - (c : ℚ) ≠ 0 := by
                intro h; exact hcd.symm (Nat.cast_injective (sub_eq_zero.mp h))
              have h4 : phi (S.erase b) c =
                  (((c : ℚ) - (b : ℚ) - 1) / ((c : ℚ) - (b : ℚ))) * phi S c :=
                phi_erase hb_inS hcd
              have h5 : phi (S.erase b) b =
                  (((b : ℚ) - (c : ℚ) - 1) / ((b : ℚ) - (c : ℚ))) * phi (insert c (S.erase b)) b :=
                phi_eq_of_insert (fun h => hcS (Finset.mem_erase.mp h).2) hcd.symm
              rw [h4, h5]
              field_simp [hcb_q, hbc_q]
              ring
            · -- d ∈ S, d ≠ b: all terms vanish!
              have hd_er : d ∈ S.erase b := Finset.mem_erase.mpr ⟨hdb, hdS⟩
              have h1 : phi S d = 0 := phi_eq_zero_of_mem hdS
              have h2 : phi (S.erase b) d = 0 := phi_eq_zero_of_mem hd_er
              have h3 : phi (insert c S) d = 0 := phi_eq_zero_of_mem (Finset.mem_insert_of_mem hdS)
              have h4 : phi (insert c (S.erase b)) d = 0 :=
                phi_eq_zero_of_mem (Finset.mem_insert_of_mem hd_er)
              rw [h1, h2, h3, h4]; ring
          · -- Generic case: c ∉ S, d ∉ S, c ≠ d (hence c ≠ b and d ≠ b)!
            have hcb : c ≠ b := fun h => hcS (h ▸ hb_inS)
            have hdb : d ≠ b := fun h => hdS (h ▸ hb_inS)
            have hcb_q : (c : ℚ) - (b : ℚ) ≠ 0 := by
              intro h; exact hcb (Nat.cast_injective (sub_eq_zero.mp h))
            have hdb_q : (d : ℚ) - (b : ℚ) ≠ 0 := by
              intro h; exact hdb (Nat.cast_injective (sub_eq_zero.mp h))
            have hcd_q : (c : ℚ) - (d : ℚ) ≠ 0 := by
              intro h; exact hcd (Nat.cast_injective (sub_eq_zero.mp h))
            have hdc_q : (d : ℚ) - (c : ℚ) ≠ 0 := by
              intro h; exact hcd.symm (Nat.cast_injective (sub_eq_zero.mp h))
            have h1 : phi (insert c (S.erase b)) d =
                (((d : ℚ) - (b : ℚ) - 1) / ((d : ℚ) - (b : ℚ))) * phi (insert c S) d := by
              rw [← Finset.erase_insert_of_ne hcb]
              exact phi_erase (Finset.mem_insert_of_mem hb_inS) hdb
            have h2 : phi (insert d (S.erase b)) c =
                (((c : ℚ) - (b : ℚ) - 1) / ((c : ℚ) - (b : ℚ))) * phi (insert d S) c := by
              rw [← Finset.erase_insert_of_ne hdb]
              exact phi_erase (Finset.mem_insert_of_mem hb_inS) hcb
            have h3 : phi (S.erase b) c =
                (((c : ℚ) - (b : ℚ) - 1) / ((c : ℚ) - (b : ℚ))) * phi S c :=
              phi_erase hb_inS hcb
            have h4 : phi (S.erase b) d =
                (((d : ℚ) - (b : ℚ) - 1) / ((d : ℚ) - (b : ℚ))) * phi S d :=
              phi_erase hb_inS hdb
            have h5 : phi S c =
                (((c : ℚ) - (d : ℚ) - 1) / ((c : ℚ) - (d : ℚ))) * phi (insert d S) c :=
              phi_eq_of_insert hdS hcd
            have h6 : phi S d =
                (((d : ℚ) - (c : ℚ) - 1) / ((d : ℚ) - (c : ℚ))) * phi (insert c S) d :=
              phi_eq_of_insert hcS hcd.symm
            rw [h1, h2, h3, h4, h5, h6]
            field_simp [hcb_q, hdb_q, hcd_q, hdc_q]
            ring
      -- Pair (c, d) with (d, c) for c < d, obtaining a sum of elements of KSub (n + 2) n!
      let term : ℕ → ℕ → Vec (n + 2) := fun c d =>
        coeff c d • Finsupp.single (snocWord (snocWord w c) d) 1
      have hpair : ∑ c ∈ U, ∑ d ∈ U, term c d =
          ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2), (term p.1 p.2 + term p.2 p.1) := by
        rw [← Finset.sum_product']
        let P1 := (U ×ˢ U).filter (fun p => p.1 < p.2)
        let P2 := (U ×ˢ U).filter (fun p => p.2 < p.1)
        let P0 := (U ×ˢ U).filter (fun p => p.1 = p.2)
        have hunion : U ×ˢ U = (P1 ∪ P2) ∪ P0 := by
          ext ⟨c, d⟩
          simp only [P1, P2, P0, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
          constructor
          · intro h; rcases lt_trichotomy c d with h1 | h2 | h3
            · exact Or.inl (Or.inl ⟨h, h1⟩)
            · exact Or.inr ⟨h, h2⟩
            · exact Or.inl (Or.inr ⟨h, h3⟩)
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
        have hdisj12 : Disjoint P1 P2 := by
          rw [Finset.disjoint_left]; intro p h1 h2
          have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
        have hdisj12_0 : Disjoint (P1 ∪ P2) P0 := by
          rw [Finset.disjoint_left]; intro p h12 h0
          have := (Finset.mem_filter.mp h0).2
          rcases Finset.mem_union.mp h12 with h1 | h2
          · have := (Finset.mem_filter.mp h1).2; omega
          · have := (Finset.mem_filter.mp h2).2; omega
        conv_lhs => rw [hunion, Finset.sum_union hdisj12_0, Finset.sum_union hdisj12]
        have hP0_zero : ∑ p ∈ P0, term p.1 p.2 = 0 := by
          refine Finset.sum_eq_zero ?_
          intro p hp
          have hEq := (Finset.mem_filter.mp hp).2
          simp [term, hEq, hdiag]
        have hP2_eq : ∑ p ∈ P2, term p.1 p.2 = ∑ p ∈ P1, term p.2 p.1 := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
            rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩
          · intro p₁ _ p₂ _ h; ext <;> [exact congr_arg Prod.snd h; exact congr_arg Prod.fst h]
          · intro p hp
            rcases Finset.mem_filter.mp hp with ⟨hmem, hlt⟩
            rcases Finset.mem_product.mp hmem with ⟨h1, h2⟩
            exact ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h2, h1⟩, hlt⟩, rfl⟩
          · intro _ _; rfl
        rw [hP0_zero, add_zero, hP2_eq, ← Finset.sum_add_distrib]
      change ∑ c ∈ U, ∑ d ∈ U, term c d ∈ KSub (n + 2) n (by omega)
      rw [hpair]
      refine Submodule.sum_mem _ ?_
      intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hneg : coeff p.2 p.1 = -coeff p.1 p.2 :=
        eq_neg_of_add_eq_zero_right (hantisym p.1 p.2 (ne_of_lt hlt))
      have hEq : term p.1 p.2 + term p.2 p.1 =
          coeff p.1 p.2 • (Finsupp.single (snocWord (snocWord w p.1) p.2) 1 -
            Finsupp.single (swapWord n (by omega) (snocWord (snocWord w p.1) p.2)) 1) := by
        dsimp [term]
        rw [hneg, snocWord_snocWord_swap w p.1 p.2, neg_smul, smul_sub, sub_eq_add_neg]
      rw [hEq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨snocWord (snocWord w p.1) p.2, rfl⟩)
    · -- Box r is NOT top: activeSet (r + 1) w = activeSet r w, so all 3 terms are identical!
      have hex : ∃ t : Fin n, r < t.val ∧ w t = w ⟨r, hr⟩ := by
        unfold isTop at htop; push Not at htop; exact htop
      rcases hex with ⟨t₀, ht0_gt, ht0_eq⟩
      have hSr1 : activeSet (r + 1) w = activeSet r w := by
        ext x
        simp only [activeSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
        · rintro ⟨t, ht, rfl⟩
          by_cases htr : t.val = r
          · refine ⟨t₀, by omega, ?_⟩
            rw [ht0_eq, show t = ⟨r, hr⟩ from Fin.ext htr]
          · exact ⟨t, by omega, rfl⟩
      have hsnoc_eq : ∀ c : ℕ, activeSet (r + 1) (snocWord w c) = activeSet r (snocWord w c) := by
        intro c
        rw [activeSet_snoc (r + 1) (by omega), activeSet_snoc r (by omega), hSr1]
      have h1 : omegaWord (r + 1) w = omegaWord r w := by
        simp only [omegaWord, hSr1]
      have h2 : ∀ c : ℕ, omegaWord (r + 1) (snocWord w c) = omegaWord r (snocWord w c) := by
        intro c; simp only [omegaWord, hsnoc_eq c]
      have hstep1 : omegaOp (r + 1) (omegaOp r (Finsupp.single w 1)) =
          omegaOp r (omegaOp r (Finsupp.single w 1)) := by
        simp only [omegaOp_single_one, omegaWord, map_sum, map_smul]
        refine Finset.sum_congr rfl ?_
        intro c _
        rw [hsnoc_eq c]
      have hstep2 : omegaOp (r + 1) (omegaOp (r + 1) (Finsupp.single w 1)) =
          omegaOp r (omegaOp r (Finsupp.single w 1)) := by
        rw [omegaOp_single_one, h1, ← omegaOp_single_one r w, hstep1]
      rw [hstep1, hstep2]
      have hzero : (2 : ℚ) • omegaOp r (omegaOp r (Finsupp.single w 1)) -
          omegaOp r (omegaOp r (Finsupp.single w 1)) -
          omegaOp r (omegaOp r (Finsupp.single w 1)) = 0 := by
        rw [show (2 : ℚ) = 1 + 1 by norm_num, add_smul, one_smul]; abel
      rw [hzero]
      exact Submodule.zero_mem _

/-- Prefix composition `Ω_{e(k-1)} ⋯ Ω_{e(0)}(∅) ∈ Vec k`. -/
noncomputable def hikitaPrefix {n : ℕ} (e : CHess n) : (k : ℕ) → k ≤ n → Vec k
  | 0, _ => Finsupp.single Fin.elim0 1
  | k + 1, hk => omegaOp (e.val ⟨k, hk⟩) (hikitaPrefix e k (Nat.le_of_succ_le hk))

/-- Full Hikita distribution vector `Ω_{e(n-1)} ⋯ Ω_{e(0)}(∅) ∈ Vec n`. -/
noncomputable def hikitaVec {n : ℕ} (e : CHess n) : Vec n :=
  hikitaPrefix e n le_rfl

/-- Suffix operator applying `Ω_{e(k)}`, ..., `Ω_{e(n-1)}` to `Vec k`. -/
noncomputable def applySuffix {n : ℕ} (e : CHess n) : (k : ℕ) → k ≤ n → Vec k →ₗ[ℚ] Vec n
  | k, hk =>
    if h : k = n then
      h ▸ LinearMap.id
    else
      (applySuffix e (k + 1) (by omega)).comp (omegaOp (e.val ⟨k, by omega⟩))
termination_by k _ => n - k

lemma applySuffix_self {n : ℕ} (e : CHess n) : applySuffix e n le_rfl = LinearMap.id := by
  unfold applySuffix; simp

lemma applySuffix_step {n : ℕ} (e : CHess n) (k : ℕ) (hk : k < n) (v : Vec k) :
    applySuffix e k (le_of_lt hk) v =
      applySuffix e (k + 1) hk (omegaOp (e.val ⟨k, hk⟩) v) := by
  conv_lhs => unfold applySuffix
  rw [dif_neg (ne_of_lt hk)]
  rfl

lemma applySuffix_hikitaPrefix {n : ℕ} (e : CHess n) (k : ℕ) (hk : k ≤ n) :
    applySuffix e k hk (hikitaPrefix e k hk) = hikitaVec e := by
  induction hn : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    rw [applySuffix_self]; rfl
  | succ d ih =>
    have hlt : k < n := by omega
    rw [applySuffix_step e k hlt]
    exact ih (k + 1) hlt (by omega)

lemma applySuffix_congr {n : ℕ} (e₁ e₂ : CHess n) (k : ℕ) (hk : k ≤ n)
    (heq : ∀ j : Fin n, k ≤ j.val → e₁.val j = e₂.val j) (v : Vec k) :
    applySuffix e₁ k hk v = applySuffix e₂ k hk v := by
  induction hn : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    simp [applySuffix_self]
  | succ d ih =>
    have hlt : k < n := by omega
    rw [applySuffix_step e₁ k hlt, applySuffix_step e₂ k hlt,
        heq ⟨k, hlt⟩ le_rfl]
    exact ih (k + 1) hlt (fun j hj => heq j (by omega)) _ (by omega)

lemma hikitaPrefix_congr {n : ℕ} (e₁ e₂ : CHess n) (k : ℕ) (hk : k ≤ n)
    (heq : ∀ j : Fin n, j.val < k → e₁.val j = e₂.val j) :
    hikitaPrefix e₁ k hk = hikitaPrefix e₂ k hk := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [hikitaPrefix]
    rw [heq ⟨k, hk⟩ (Nat.lt_succ_self k), ih (Nat.le_of_succ_le hk) (fun j hj => heq j (by omega))]

lemma applySuffix_mem_KSub {n m : ℕ} (e : CHess n) (k : ℕ) (hk : k ≤ n) (hm : m + 1 < k)
    (hne : ∀ j : Fin n, k ≤ j.val → e.val j ≠ m + 1) {v : Vec k} (hv : v ∈ KSub k m hm) :
    applySuffix e k hk v ∈ KSub n m (by omega) := by
  induction hn : n - k generalizing k with
  | zero =>
    have hkn : k = n := by omega
    subst hkn
    simpa [applySuffix_self] using hv
  | succ d ih =>
    have hlt : k < n := by omega
    rw [applySuffix_step e k hlt]
    exact ih (k + 1) hlt (by omega) (fun j hj => hne j (by omega))
      (omegaOp_mem_KSub hm (hne ⟨k, hlt⟩ le_rfl) hv) (by omega)

lemma hikitaPrefix_mem_MSub_prop {n m : ℕ} (e : CHess n) (k₁ k₂ : ℕ)
    (hk1 : m + 1 < k₁) (hk1n : k₁ ≤ n) (hk12 : k₁ ≤ k₂) (hk2 : k₂ ≤ n)
    (hstart : hikitaPrefix e k₁ hk1n ∈ MSub k₁ m hk1)
    (hle : ∀ j : Fin n, k₁ ≤ j.val → j.val < k₂ → e.val j ≤ m) :
    hikitaPrefix e k₂ hk2 ∈ MSub k₂ m (by omega) := by
  induction k₂ with
  | zero => omega
  | succ k₂ ih =>
    by_cases heq : k₁ = k₂ + 1
    · subst heq; exact hstart
    · simp only [hikitaPrefix]
      exact omegaOp_mem_MSub (by omega) (hle ⟨k₂, hk2⟩ (by dsimp; omega) (Nat.lt_succ_self k₂))
        (ih (by omega) (Nat.le_of_succ_le hk2) (fun j hj1 hj2 => hle j hj1 (by omega)))

/-- Nonnegativity of every coordinate of `hikitaVec e`. -/
lemma hikitaPrefix_nonneg {n : ℕ} (e : CHess n) (k : ℕ) (hk : k ≤ n) (w : Word k) :
    0 ≤ hikitaPrefix e k hk w := by
  induction k with
  | zero =>
    simp only [hikitaPrefix, Finsupp.single_apply]
    split_ifs <;> norm_num
  | succ k ih =>
    simp only [hikitaPrefix, omegaOp]
    have hlin : ∀ (v : Vec k), (∀ u, 0 ≤ v u) →
        0 ≤ (Finsupp.linearCombination ℚ (omegaWord (e.val ⟨k, hk⟩)) v) w := by
      intro v hv
      rw [Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg ?_
      intro u _
      rw [Finsupp.smul_apply, smul_eq_mul]
      refine mul_nonneg (hv u) ?_
      simp only [omegaWord, Finsupp.finsetSum_apply]
      refine Finset.sum_nonneg ?_
      intro c _
      rw [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply]
      split_ifs
      · exact mul_nonneg (phi_nonneg _ _) (by norm_num)
      · simp
    exact hlin _ (ih (Nat.le_of_succ_le hk))

lemma hikitaVec_nonneg {n : ℕ} (e : CHess n) (w : Word n) : 0 ≤ hikitaVec e w :=
  hikitaPrefix_nonneg e n le_rfl w

/-- Hikita Proposition 3.5 at `q = 1`: on parabolic `e`, `hikitaVec e` is the single word
`w_e(i) = i - e(i)` with coefficient `1`. -/
lemma hikitaPrefix_parabolic {n : ℕ} {e : CHess n} (hp : IsParabolicC e) (k : ℕ) (hk : k ≤ n) :
    hikitaPrefix e k hk =
      Finsupp.single (fun i : Fin k => i.val - e.val ⟨i.val, lt_of_lt_of_le i.isLt hk⟩) 1 := by
  induction k with
  | zero =>
    simp only [hikitaPrefix]
    congr 1; ext i; exact Fin.elim0 i
  | succ k ih =>
    simp only [hikitaPrefix]
    rw [ih (Nat.le_of_succ_le hk), omegaOp_single_one]
    set w : Word k := fun i => i.val - e.val ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_of_succ_le hk)⟩
    set r := e.val ⟨k, hk⟩
    have hr_le : r ≤ k := e.le_self ⟨k, hk⟩
    have hact : activeSet r w = Finset.range (k - r) := by
      ext c
      simp only [activeSet, w, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_range]
      constructor
      · rintro ⟨t, ht, rfl⟩
        have he1 := e.mono (show (⟨r, by omega⟩ : Fin n) ≤ ⟨t.val, by omega⟩ from ht)
        have he2 := e.mono (show (⟨t.val, by omega⟩ : Fin n) ≤ ⟨k, hk⟩ by
          change t.val ≤ k; omega)
        have her : e.val ⟨r, by omega⟩ = r := hp ⟨k, hk⟩
        rw [her] at he1
        have het : e.val ⟨t.val, by omega⟩ = r := le_antisymm he2 he1
        rw [het]; omega
      · intro hc
        refine ⟨⟨r + c, by omega⟩, by dsimp; omega, ?_⟩
        have he1 := e.mono (show (⟨r, by omega⟩ : Fin n) ≤ ⟨r + c, by omega⟩ by
          change r ≤ r + c; omega)
        have he2 := e.mono (show (⟨r + c, by omega⟩ : Fin n) ≤ ⟨k, hk⟩ by
          change r + c ≤ k; omega)
        have her : e.val ⟨r, by omega⟩ = r := hp ⟨k, hk⟩
        rw [her] at he1
        have het : e.val ⟨r + c, by omega⟩ = r := le_antisymm he2 he1
        dsimp; rw [het]; omega
    simp only [omegaWord, hact, mayaW_range, Finset.sum_singleton, phi_range, one_smul]
    congr 1
    ext i
    refine Fin.lastCases ?_ ?_ i
    · simp [snocWord, r]
    · intro j
      simp [snocWord, w]

lemma hikitaVec_parabolic {n : ℕ} {e : CHess n} (hp : IsParabolicC e) :
    hikitaVec e = Finsupp.single (fun i : Fin n => i.val - e.val i) 1 :=
  hikitaPrefix_parabolic hp n le_rfl

/-- Hikita Proposition 3.12 (Type I modular law at operator level):
`2 • hikitaVec e - hikitaVec e' - hikitaVec e'' ∈ KSub n i`. -/
lemma hikitaVec_modI {n : ℕ} {e e' e'' : CHess n} (hm : IsModI e e' e'') :
    ∃ (i : ℕ) (hi : i + 1 < n),
      (2 : ℚ) • hikitaVec e - hikitaVec e' - hikitaVec e'' ∈ KSub n i hi := by
  rcases hm with ⟨i, hi, hstep, hle_i, hno, he', he''⟩
  refine ⟨i, hi, ?_⟩
  have hpre' : hikitaPrefix e' i (by omega) = hikitaPrefix e i (by omega) :=
    hikitaPrefix_congr e' e i (by omega) (fun j hj => by rw [he' j]; simp [show j.val ≠ i + 1 by omega])
  have hpre'' : hikitaPrefix e'' i (by omega) = hikitaPrefix e i (by omega) :=
    hikitaPrefix_congr e'' e i (by omega) (fun j hj => by rw [he'' j]; simp [show j.val ≠ i by omega])
  have hsuf' : ∀ v, applySuffix e' (i + 2) hi v = applySuffix e (i + 2) hi v :=
    applySuffix_congr e' e (i + 2) hi (fun j hj => by rw [he' j]; simp [show j.val ≠ i + 1 by omega])
  have hsuf'' : ∀ v, applySuffix e'' (i + 2) hi v = applySuffix e (i + 2) hi v :=
    applySuffix_congr e'' e (i + 2) hi (fun j hj => by rw [he'' j]; simp [show j.val ≠ i by omega])
  rw [← applySuffix_hikitaPrefix e (i + 2) hi,
      ← applySuffix_hikitaPrefix e' (i + 2) hi,
      ← applySuffix_hikitaPrefix e'' (i + 2) hi,
      hsuf', hsuf'', ← map_smul, ← map_sub, ← map_sub]
  refine applySuffix_mem_KSub e (i + 2) hi (by omega) (fun j _ => hno j) ?_
  simp only [hikitaPrefix, hpre', hpre'']
  have he'1 : e'.val ⟨i, by omega⟩ = e.val ⟨i, by omega⟩ := by rw [he']; simp
  have he'2 : e'.val ⟨i + 1, hi⟩ = e.val ⟨i, by omega⟩ := by rw [he']; simp
  have he''1 : e''.val ⟨i, by omega⟩ = e.val ⟨i, by omega⟩ + 1 := by rw [he'']; simp [hstep]
  have he''2 : e''.val ⟨i + 1, hi⟩ = e.val ⟨i, by omega⟩ + 1 := by rw [he'']; simp [hstep]
  rw [hstep, he'1, he'2, he''1, he''2]
  exact key3 (by omega) (hikitaPrefix e i (by omega))

/-- Hikita Proposition 3.13 (Type II modular law at operator level):
`2 • hikitaVec e - hikitaVec e' - hikitaVec e'' ∈ KSub n (e i - 1)`. -/
lemma hikitaVec_modII {n : ℕ} {e e' e'' : CHess n} (hm : IsModII e e' e'') :
    ∃ (m : ℕ) (hm_lt : m + 1 < n),
      (2 : ℚ) • hikitaVec e - hikitaVec e' - hikitaVec e'' ∈ KSub n m hm_lt := by
  rcases hm with ⟨i, hi, he_pos, he_lt, hprev, hnext, hflat, he', he''⟩
  set m := e.val ⟨i, hi⟩ - 1
  have hm_lt : m + 1 < n := by omega
  have hm1_eq : m + 1 = e.val ⟨i, hi⟩ := by omega
  refine ⟨m, hm_lt, ?_⟩
  have hpre' : hikitaPrefix e' i (le_of_lt hi) = hikitaPrefix e i (le_of_lt hi) :=
    hikitaPrefix_congr e' e i (le_of_lt hi) (fun j hj => by rw [he' j]; simp [ne_of_lt hj])
  have hpre'' : hikitaPrefix e'' i (le_of_lt hi) = hikitaPrefix e i (le_of_lt hi) :=
    hikitaPrefix_congr e'' e i (le_of_lt hi) (fun j hj => by rw [he'' j]; simp [ne_of_lt hj])
  have hsuf' : ∀ v, applySuffix e' (i + 1) hi v = applySuffix e (i + 1) hi v :=
    applySuffix_congr e' e (i + 1) hi (fun j hj => by rw [he' j]; simp [show j.val ≠ i by omega])
  have hsuf'' : ∀ v, applySuffix e'' (i + 1) hi v = applySuffix e (i + 1) hi v :=
    applySuffix_congr e'' e (i + 1) hi (fun j hj => by rw [he'' j]; simp [show j.val ≠ i by omega])
  rw [← applySuffix_hikitaPrefix e (i + 1) hi,
      ← applySuffix_hikitaPrefix e' (i + 1) hi,
      ← applySuffix_hikitaPrefix e'' (i + 1) hi,
      hsuf', hsuf'', ← map_smul, ← map_sub, ← map_sub]
  refine applySuffix_mem_KSub e (i + 1) hi (by omega) ?_ ?_
  · intro j hj
    have h1 : i + 1 < n := by omega
    have h2 := e.mono (show (⟨i + 1, h1⟩ : Fin n) ≤ j from hj)
    have h3 := hnext h1
    omega
  · -- Show hikitaPrefix e i ∈ MSub i m, then apply Key Lemma 2!
    have hM_start : hikitaPrefix e (m + 2) (by omega) ∈ MSub (m + 2) m (by omega) := by
      simp only [hikitaPrefix]
      have heq_m : e.val ⟨m + 1, by omega⟩ = e.val ⟨m, by omega⟩ := by
        have hA : (⟨m + 1, by omega⟩ : Fin n) = ⟨e.val ⟨i, hi⟩, by omega⟩ := Fin.ext hm1_eq
        have hB : (⟨m, by omega⟩ : Fin n) = ⟨e.val ⟨i, hi⟩ - 1, by omega⟩ := Fin.ext rfl
        rw [hA, hB, hflat]
      rw [heq_m]
      exact key1 (e.le_self ⟨m, by omega⟩) (hikitaPrefix e m (by omega))
    have hM_i : hikitaPrefix e i (le_of_lt hi) ∈ MSub i m (by omega) := by
      refine hikitaPrefix_mem_MSub_prop e (m + 2) i (by omega) (by omega) (by omega) (le_of_lt hi) hM_start ?_
      intro j _ hjlt
      have hipos : 0 < i := by omega
      have h1 := e.mono (show j ≤ ⟨i - 1, by omega⟩ by change j.val ≤ i - 1; omega)
      have h2 := hprev hipos
      omega
    simp only [hikitaPrefix, hpre', hpre'']
    have he_i : e.val ⟨i, hi⟩ = m + 1 := hm1_eq.symm
    have he'_i : e'.val ⟨i, hi⟩ = m := by rw [he']; simp [m]
    have he''_i : e''.val ⟨i, hi⟩ = m + 2 := by rw [he'']; simp [m]; omega
    rw [he_i, he'_i, he''_i]
    exact key2 (by omega) hM_i

/-- Column height of column `c` in skyline word `w : Word n`. -/
def colHeight {n : ℕ} (w : Word n) (c : ℕ) : ℕ :=
  (Finset.univ.filter (fun t : Fin n => w t = c)).card

/-- Row-length partition `λ(w) ⊢ n` (conjugate of column heights of `w`). -/
noncomputable def rowPart {n : ℕ} (w : Word n) : Nat.Partition n := by
  classical
  let imgs := Finset.univ.image w
  let rowLen : ℕ → ℕ := fun j => (imgs.filter (fun c => j ≤ colHeight w c)).card
  let parts : Multiset ℕ := ((Finset.Icc 1 n).val.map rowLen).filter (0 < ·)
  refine ⟨parts, ?_, ?_⟩
  · intro k hk; exact (Multiset.mem_filter.mp hk).2
  · have hsum_filt : parts.sum = ((Finset.Icc 1 n).val.map rowLen).sum := by
      dsimp [parts]
      have hsplit := Multiset.filter_add_not (fun k : ℕ => 0 < k) ((Finset.Icc 1 n).val.map rowLen)
      have hzero : (((Finset.Icc 1 n).val.map rowLen).filter (fun k => ¬ 0 < k)).sum = 0 := by
        rw [Multiset.sum_eq_zero_iff]
        intro x hx
        have := (Multiset.mem_filter.mp hx).2; omega
      have h := congr_arg Multiset.sum hsplit
      rw [Multiset.sum_add, hzero, add_zero] at h
      exact h
    rw [hsum_filt]
    change ∑ j ∈ Finset.Icc 1 n, (imgs.filter (fun c => j ≤ colHeight w c)).card = n
    simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    have hinner : ∀ c ∈ imgs, ∑ j ∈ Finset.Icc 1 n, (if j ≤ colHeight w c then 1 else 0) =
        colHeight w c := by
      intro c _
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hle : colHeight w c ≤ n := by
        simpa [colHeight] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin n => w t = c))
      have hfilt : (Finset.Icc 1 n).filter (fun j => j ≤ colHeight w c) =
          Finset.Icc 1 (colHeight w c) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [hfilt, Nat.card_Icc]; omega
    rw [Finset.sum_congr rfl hinner]
    change ∑ c ∈ imgs, (Finset.univ.filter (fun t : Fin n => w t = c)).card = n
    rw [← Finset.card_biUnion]
    · have hunion : imgs.biUnion (fun c => Finset.univ.filter (fun t : Fin n => w t = c)) =
          Finset.univ := by
        ext t
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact ⟨w t, Finset.mem_image_of_mem w (Finset.mem_univ t), rfl⟩
      rw [hunion, Finset.card_univ, Fintype.card_fin]
    · intro c₁ _ c₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      exact hne ((Finset.mem_filter.mp ht1).2.symm.trans (Finset.mem_filter.mp ht2).2)

lemma rowPart_swapWord {n m : ℕ} (hm : m + 1 < n) (w : Word n) :
    rowPart (swapWord m hm w) = rowPart w := by
  classical
  let sw : Equiv.Perm (Fin n) := Equiv.swap ⟨m, by omega⟩ ⟨m + 1, hm⟩
  have hcol : ∀ c, colHeight (swapWord m hm w) c = colHeight w c := by
    intro c
    simp only [colHeight, swapWord, Function.comp_apply]
    refine Finset.card_bij (fun t _ => sw t) ?_ ?_ ?_
    · intro t ht; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ht).2⟩
    · intro t₁ _ t₂ _ h; exact sw.injective h
    · intro t ht
      exact ⟨sw t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [sw] using (Finset.mem_filter.mp ht).2⟩,
        by simp [sw]⟩
  have himg : Finset.univ.image (swapWord m hm w) = Finset.univ.image w := by
    ext c
    simp only [Finset.mem_image, Finset.mem_univ, true_and, swapWord, Function.comp_apply]
    exact ⟨fun ⟨t, ht⟩ => ⟨sw t, ht⟩, fun ⟨t, ht⟩ => ⟨sw t, by simpa [sw] using ht⟩⟩
  ext
  simp only [rowPart, hcol, himg]

/-- Two multisets of positive natural numbers with the same tail counts `#{x > c}` are equal. -/
lemma multiset_eq_of_filter_gt {A B : Multiset ℕ}
    (hA : ∀ x ∈ A, 0 < x) (hB : ∀ x ∈ B, 0 < x)
    (hgt : ∀ c : ℕ, (A.filter (fun x => c < x)).card = (B.filter (fun x => c < x)).card) :
    A = B := by
  ext k
  cases k with
  | zero =>
    rw [Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (hA 0 h)),
        Multiset.count_eq_zero.mpr (fun h => Nat.lt_irrefl 0 (hB 0 h))]
  | succ k =>
    have hsplit : ∀ M : Multiset ℕ,
        (M.filter (LT.lt k)).card = M.count (k + 1) + (M.filter (LT.lt (k + 1))).card := by
      intro M
      induction M using Multiset.induction_on with
      | empty => simp
      | cons a M ih =>
        by_cases ha : a = k + 1
        · subst ha
          rw [Multiset.filter_cons_of_pos M (Nat.lt_succ_self k),
              Multiset.filter_cons_of_neg M (Nat.lt_irrefl (k + 1)),
              Multiset.card_cons, Multiset.count_cons_self, ih]
          omega
        · by_cases hgt' : k + 1 < a
          · have hgt'' : k < a := by omega
            rw [Multiset.filter_cons_of_pos M hgt'', Multiset.filter_cons_of_pos M hgt',
                Multiset.card_cons, Multiset.card_cons, Multiset.count_cons_of_ne (Ne.symm ha), ih]
            omega
          · have hng1 : ¬ (k < a) := by omega
            rw [Multiset.filter_cons_of_neg M hng1, Multiset.filter_cons_of_neg M hgt',
                Multiset.count_cons_of_ne (Ne.symm ha)]
            exact ih
    have h1 := hsplit A
    have h2 := hsplit B
    have h3 := hgt k
    have h4 := hgt (k + 1)
    change (A.filter (LT.lt k)).card = (B.filter (LT.lt k)).card at h3
    change (A.filter (LT.lt (k + 1))).card = (B.filter (LT.lt (k + 1))).card at h4
    omega

/-- For parabolic `e`, the row-length partition of the deterministic word `w_e(i) = i - e(i)`
equals `parabolicPart e`. -/
lemma rowPart_parabolic {n : ℕ} {e : CHess n} (hp : IsParabolicC e) :
    rowPart (fun i : Fin n => i.val - e.val i) = parabolicPart e := by
  classical
  set w : Word n := fun i => i.val - e.val i
  let imgs := Finset.univ.image e.val
  let B : ℕ → Finset (Fin n) := fun r => Finset.univ.filter (fun v : Fin n => e.val v = r)
  -- Each fiber B r is the contiguous interval [r, r + |B r| - 1], so w maps B r bijectively to range |B r|.
  have hfiber_interval : ∀ r ∈ imgs, ∀ v : Fin n, v ∈ B r ↔ r ≤ v.val ∧ v.val < r + (B r).card := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨u₀, _, rfl⟩
    have hr_lt : e.val u₀ < n := lt_of_le_of_lt (e.le_self u₀) u₀.isLt
    -- B r is convex and has minimum r: every element v of B r has v ≥ r, and if r ≤ x ≤ y with y ∈ B r then x ∈ B r.
    have hge : ∀ v ∈ B (e.val u₀), e.val u₀ ≤ v.val := fun v hv => by
      have heq := (Finset.mem_filter.mp hv).2
      rw [← heq]; exact e.le_self v
    have hconv : ∀ x y : Fin n, e.val u₀ ≤ x.val → x.val ≤ y.val → y ∈ B (e.val u₀) →
        x ∈ B (e.val u₀) := by
      intro x y h1 h2 hy
      have hey := (Finset.mem_filter.mp hy).2
      have hlo := e.mono (show (⟨e.val u₀, hr_lt⟩ : Fin n) ≤ x from h1)
      have hhi := e.mono (show x ≤ y from h2)
      rw [hp u₀] at hlo
      rw [hey] at hhi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_antisymm hhi hlo⟩
    -- Therefore B r = Finset.univ.filter (fun v => r ≤ v.val ∧ v.val < r + |B r|)!
    have hmax : ∀ v ∈ B (e.val u₀), v.val < e.val u₀ + (B (e.val u₀)).card := by
      intro v hv
      have hsub : (Finset.Icc (e.val u₀) v.val).attach.image
          (fun k => (⟨k.1, by have := (Finset.mem_Icc.mp k.2).2; omega⟩ : Fin n)) ⊆ B (e.val u₀) := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
        rcases Finset.mem_Icc.mp k.2 with ⟨hk1, hk2⟩
        exact hconv ⟨k.1, by omega⟩ v hk1 hk2 hv
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
          Finset.card_attach, Nat.card_Icc] at hcard
      have := hge v hv
      omega
    have hEq : B (e.val u₀) = Finset.univ.filter (fun v : Fin n =>
        e.val u₀ ≤ v.val ∧ v.val < e.val u₀ + (B (e.val u₀)).card) := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge v hv, hmax v hv⟩
      · have hle_n : e.val u₀ + (B (e.val u₀)).card ≤ n := by
          have hsub : B (e.val u₀) ⊆ Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val) :=
            fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, hge v hv⟩
          have hc1 := Finset.card_le_card hsub
          have hc2 : (Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val)).card = n - e.val u₀ := by
            have heq_f : Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val) =
                (Finset.Ico (e.val u₀) n).attach.image (fun k => ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) := by
              ext v
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
                Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
              exact ⟨fun h => ⟨v.val, ⟨h, v.isLt⟩, rfl⟩, fun ⟨k, hk, hkv⟩ => by rw [← hkv]; exact hk.1⟩
            rw [heq_f, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
                Finset.card_attach, Nat.card_Ico]
          omega
        have hc3 : (Finset.univ.filter (fun v : Fin n =>
            e.val u₀ ≤ v.val ∧ v.val < e.val u₀ + (B (e.val u₀)).card)).card = (B (e.val u₀)).card := by
          have heq_f : Finset.univ.filter (fun v : Fin n =>
              e.val u₀ ≤ v.val ∧ v.val < e.val u₀ + (B (e.val u₀)).card) =
              (Finset.Ico (e.val u₀) (e.val u₀ + (B (e.val u₀)).card)).attach.image
                (fun k => ⟨k.1, by have := (Finset.mem_Ico.mp k.2).2; omega⟩) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            exact ⟨fun h => ⟨v.val, h, rfl⟩, fun ⟨k, hk, hkv⟩ => by rw [← hkv]; exact hk⟩
          rw [heq_f, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]
          omega
        omega
    intro v
    conv_lhs => rw [hEq]
    simp
  -- Compute colHeight w c = #{r ∈ imgs : c < |B r|}!
  have hcolHeight : ∀ c : ℕ, colHeight w c = (imgs.filter (fun r => c < (B r).card)).card := by
    intro c
    simp only [colHeight]
    refine Finset.card_bij (fun t _ => e.val t) ?_ ?_ ?_
    · intro t ht
      have hwt : t.val - e.val t = c := (Finset.mem_filter.mp ht).2
      have hmem : e.val t ∈ imgs := Finset.mem_image_of_mem e.val (Finset.mem_univ t)
      have htB : t ∈ B (e.val t) := Finset.mem_filter.mpr ⟨Finset.mem_univ t, rfl⟩
      have hint := (hfiber_interval (e.val t) hmem t).mp htB
      exact Finset.mem_filter.mpr ⟨hmem, by omega⟩
    · intro t₁ ht1 t₂ ht2 heq
      have hw1 : t₁.val - e.val t₁ = c := (Finset.mem_filter.mp ht1).2
      have hw2 : t₂.val - e.val t₂ = c := (Finset.mem_filter.mp ht2).2
      have hle1 := e.le_self t₁
      have hle2 := e.le_self t₂
      exact Fin.ext (by omega)
    · intro r hr
      rcases Finset.mem_filter.mp hr with ⟨hr_img, hc_lt⟩
      have hrc_lt : r + c < n := by
        rcases Finset.mem_image.mp hr_img with ⟨u₀, _, rfl⟩
        have hlt_u : e.val u₀ < n := lt_of_le_of_lt (e.le_self u₀) u₀.isLt
        -- Find any element or use B r ⊆ [r, n - 1].
        have hsub : B (e.val u₀) ⊆ Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val) :=
          fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((hfiber_interval _ hr_img v).mp hv).1⟩
        have hc1 := Finset.card_le_card hsub
        have hc2 : (Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val)).card = n - e.val u₀ := by
          have heq_f : Finset.univ.filter (fun v : Fin n => e.val u₀ ≤ v.val) =
              (Finset.Ico (e.val u₀) n).attach.image (fun k => ⟨k.1, (Finset.mem_Ico.mp k.2).2⟩) := by
            ext v
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
              Finset.mem_attach, Subtype.exists, Finset.mem_Ico]
            exact ⟨fun h => ⟨v.val, ⟨h, v.isLt⟩, rfl⟩, fun ⟨k, hk, hkv⟩ => by rw [← hkv]; exact hk.1⟩
          rw [heq_f, Finset.card_image_of_injective _ (fun a b h => Subtype.ext (congr_arg Fin.val h)),
              Finset.card_attach, Nat.card_Ico]
        omega
      let t : Fin n := ⟨r + c, hrc_lt⟩
      have htB : t ∈ B r := (hfiber_interval r hr_img t).mpr ⟨by dsimp [t]; omega, by dsimp [t]; omega⟩
      have het : e.val t = r := (Finset.mem_filter.mp htB).2
      refine ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ?_⟩, het⟩
      dsimp [w, t]; rw [het]; omega
  -- colHeight w is antitone!
  have hanti : Antitone (colHeight w) := by
    intro c₁ c₂ hle
    rw [hcolHeight c₁, hcolHeight c₂]
    exact Finset.card_le_card (fun r hr => by
      rcases Finset.mem_filter.mp hr with ⟨h1, h2⟩
      exact Finset.mem_filter.mpr ⟨h1, by omega⟩)
  -- Compare multisets via multiset_eq_of_filter_gt!
  apply Nat.Partition.ext
  refine multiset_eq_of_filter_gt (fun _ hx => (rowPart w).parts_pos hx)
    (fun _ hx => (parabolicPart e).parts_pos hx) ?_
  intro c
  -- RHS: ((parabolicPart e).parts.filter (c < ·)).card = colHeight w c.
  have hRHS : ((parabolicPart e).parts.filter (c < ·)).card = colHeight w c := by
    rw [hcolHeight c]
    simp only [parabolicPart, B, imgs]
    rw [Multiset.filter_map, Multiset.card_map]
    rfl
  -- LHS: ((rowPart w).parts.filter (fun x => c < x)).card = colHeight w c.
  have hLHS : ((rowPart w).parts.filter (fun x => c < x)).card = colHeight w c := by
    simp only [rowPart]
    rw [Multiset.filter_filter]
    have hfilt_eq : (((Finset.Icc 1 n).val.map
          (fun j => ((Finset.univ.image w).filter (fun d => j ≤ colHeight w d)).card)).filter
          (fun x => c < x ∧ 0 < x)) =
        (((Finset.Icc 1 n).val.map
          (fun j => ((Finset.univ.image w).filter (fun d => j ≤ colHeight w d)).card)).filter
          (fun x => c < x)) := by
      refine Multiset.filter_congr ?_
      intro x _
      exact ⟨fun h => h.1, fun h => ⟨h, by omega⟩⟩
    rw [hfilt_eq, Multiset.filter_map, Multiset.card_map]
    change ((Finset.Icc 1 n).filter (fun j =>
      c < ((Finset.univ.image w).filter (fun d => j ≤ colHeight w d)).card)).card = colHeight w c
    -- For j ∈ Icc 1 n, c < #{d ∈ im(w) : j ≤ colHeight w d} ↔ j ≤ colHeight w c!
    have hiff : ∀ j ∈ Finset.Icc 1 n,
        (c < ((Finset.univ.image w).filter (fun d => j ≤ colHeight w d)).card) ↔
        j ≤ colHeight w c := by
      intro j hj
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      constructor
      · intro hlt
        by_contra hnot
        have hsub : (Finset.univ.image w).filter (fun d => j ≤ colHeight w d) ⊆ Finset.range c := by
          intro d hd
          have hjd := (Finset.mem_filter.mp hd).2
          refine Finset.mem_range.mpr ?_
          by_contra hge
          have := hanti (show c ≤ d by omega)
          omega
        have hc_le := Finset.card_le_card hsub
        rw [Finset.card_range] at hc_le
        omega
      · intro hle
        have hsub : Finset.range (c + 1) ⊆
            (Finset.univ.image w).filter (fun d => j ≤ colHeight w d) := by
          intro d hd
          have hdc : d ≤ c := by have := Finset.mem_range.mp hd; omega
          have hjd : j ≤ colHeight w d := le_trans hle (hanti hdc)
          have hpos : 0 < colHeight w d := by omega
          rcases Finset.card_pos.mp hpos with ⟨t, ht⟩
          have hmem_img : d ∈ Finset.univ.image w :=
            Finset.mem_image.mpr ⟨t, Finset.mem_univ t, (Finset.mem_filter.mp ht).2⟩
          exact Finset.mem_filter.mpr ⟨hmem_img, hjd⟩
        have hc_le := Finset.card_le_card hsub
        rw [Finset.card_range] at hc_le
        omega
    have hfilt : (Finset.Icc 1 n).filter (fun j =>
          c < ((Finset.univ.image w).filter (fun d => j ≤ colHeight w d)).card) =
        Finset.Icc 1 (colHeight w c) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_Icc]
      have hle_n : colHeight w c ≤ n := by
        simpa [colHeight] using Finset.card_le_univ (Finset.univ.filter (fun t : Fin n => w t = c))
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, (hiff j (Finset.mem_Icc.mpr ⟨h1, h2⟩)).mp h3⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, le_trans h2 hle_n⟩, (hiff j (Finset.mem_Icc.mpr ⟨h1, le_trans h2 hle_n⟩)).mpr h2⟩
    rw [hfilt, Nat.card_Icc]; omega
  rw [hLHS, hRHS]

/-- Linear map evaluating a `Vec n` into the `e`-basis symmetric polynomial `∑ w, coeff(w) * λ(w)! * e_{λ(w)}`. -/
noncomputable def evalPoly (n : ℕ) : Vec n →ₗ[ℚ] MvPolynomial (Fin n) ℚ :=
  Finsupp.linearCombination ℚ (fun w : Word n =>
    MvPolynomial.C ((((rowPart w).parts.map Nat.factorial).prod : ℕ) : ℚ) *
    ((rowPart w).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod)

lemma evalPoly_eq_zero_of_mem_KSub {n m : ℕ} (hm : m + 1 < n) {v : Vec n} (hv : v ∈ KSub n m hm) :
    evalPoly n v = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨w, rfl⟩
    simp only [evalPoly, map_sub, Finsupp.linearCombination_single, one_smul, rowPart_swapWord,
      sub_self]
  · exact map_zero _
  · intro x y _ _ hx hy; rw [map_add, hx, hy, add_zero]
  · intro a x _ hx; rw [map_smul, hx, smul_zero]

/-- Hikita's symmetric function `F_hikita e := evalPoly n (hikitaVec e)`. -/
noncomputable def hikitaPoly {n : ℕ} (e : CHess n) : MvPolynomial (Fin n) ℚ :=
  evalPoly n (hikitaVec e)

lemma hikitaPoly_parabolic {n : ℕ} {e : CHess n} (hp : IsParabolicC e) :
    hikitaPoly e = chromSymE e := by
  rw [hikitaPoly, hikitaVec_parabolic hp, evalPoly, Finsupp.linearCombination_single, one_smul,
      rowPart_parabolic hp, chromSymE_parabolic hp]

lemma hikitaPoly_modI {n : ℕ} {e e' e'' : CHess n} (hm : IsModI e e' e'') :
    (2 : ℚ) • hikitaPoly e = hikitaPoly e' + hikitaPoly e'' := by
  rcases hikitaVec_modI hm with ⟨i, hi, hmem⟩
  have h0 := evalPoly_eq_zero_of_mem_KSub hi hmem
  simp only [map_sub, map_smul] at h0
  change (2 : ℚ) • hikitaPoly e - hikitaPoly e' - hikitaPoly e'' = 0 at h0
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h0
  simpa [add_comm] using h0

lemma hikitaPoly_modII {n : ℕ} {e e' e'' : CHess n} (hm : IsModII e e' e'') :
    (2 : ℚ) • hikitaPoly e = hikitaPoly e' + hikitaPoly e'' := by
  rcases hikitaVec_modII hm with ⟨m, hm_lt, hmem⟩
  have h0 := evalPoly_eq_zero_of_mem_KSub hm_lt hmem
  simp only [map_sub, map_smul] at h0
  change (2 : ℚ) • hikitaPoly e - hikitaPoly e' - hikitaPoly e'' = 0 at h0
  rw [sub_eq_zero, sub_eq_iff_eq_add] at h0
  simpa [add_comm] using h0

/-- Stanley-Stembridge theorem for all unit interval graphs: `chromSymE e = hikitaPoly e`. -/
theorem chromSymE_eq_hikitaPoly {n : ℕ} (e : CHess n) :
    chromSymE e = hikitaPoly e := by
  have hdiff : chromSymE e - hikitaPoly e = 0 := by
    refine abreu_nigro_unique_CHess (F := fun e => chromSymE e - hikitaPoly e) ?_ ?_ ?_ e
    · intro e₀ e' e'' hm
      have h1 := chromSymE_modI hm
      have h2 := hikitaPoly_modI hm
      rw [smul_sub, h1, h2]; abel
    · intro e₀ e' e'' hm
      have h1 := chromSymE_modII hm
      have h2 := hikitaPoly_modII hm
      rw [smul_sub, h1, h2]; abel
    · intro e₀ hp
      rw [hikitaPoly_parabolic hp, sub_self]
  exact sub_eq_zero.mp hdiff

/-- Main theorem: `e`-positivity of the chromatic symmetric function of every `n`-girder. -/
theorem main_proof : ∀ n : ℕ, 1 ≤ n → ∃ c : Nat.Partition n → ℚ, (∀ p, 0 ≤ c p) ∧
    OMA.S_oeis_a321981.chromSym n = ∑ p : Nat.Partition n, MvPolynomial.C (c p) *
      (p.parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod := by
  classical
  intro n _
  let v := hikitaVec (girderCHess n)
  let c : Nat.Partition n → ℚ := fun p =>
    (∑ w ∈ v.support.filter (fun w => rowPart w = p), v w) *
    (((p.parts.map Nat.factorial).prod : ℕ) : ℚ)
  refine ⟨c, ?_, ?_⟩
  · intro p
    refine mul_nonneg (Finset.sum_nonneg ?_) (Nat.cast_nonneg _)
    intro w _
    exact hikitaVec_nonneg (girderCHess n) w
  · rw [← chromSymE_girder n, chromSymE_eq_hikitaPoly (girderCHess n), hikitaPoly, evalPoly,
        Finsupp.linearCombination_apply, Finsupp.sum]
    change ∑ w ∈ v.support,
        v w • (MvPolynomial.C ((((rowPart w).parts.map Nat.factorial).prod : ℕ) : ℚ) *
          ((rowPart w).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod) =
      ∑ p : Nat.Partition n, MvPolynomial.C (c p) *
        (p.parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod
    -- Group the sum over w ∈ v.support by p = rowPart w.
    have hgroup : ∑ w ∈ v.support,
          v w • (MvPolynomial.C ((((rowPart w).parts.map Nat.factorial).prod : ℕ) : ℚ) *
            ((rowPart w).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod) =
        ∑ p : Nat.Partition n,
          ∑ w ∈ v.support.filter (fun w => rowPart w = p),
            v w • (MvPolynomial.C ((((rowPart w).parts.map Nat.factorial).prod : ℕ) : ℚ) *
              ((rowPart w).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod) := by
      symm
      simp only [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [Finset.sum_eq_single (rowPart w)]
      · simp
      · intro p _ hne
        simp [Ne.symm hne]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    rw [hgroup]
    refine Finset.sum_congr rfl ?_
    intro p _
    have hinner : ∑ w ∈ v.support.filter (fun w => rowPart w = p),
          v w • (MvPolynomial.C ((((rowPart w).parts.map Nat.factorial).prod : ℕ) : ℚ) *
            ((rowPart w).parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod) =
        ∑ w ∈ v.support.filter (fun w => rowPart w = p),
          MvPolynomial.C (v w * (((p.parts.map Nat.factorial).prod : ℕ) : ℚ)) *
            (p.parts.map (fun i => MvPolynomial.esymm (Fin n) ℚ i)).prod := by
      refine Finset.sum_congr rfl ?_
      intro w hw
      have hp_eq : rowPart w = p := (Finset.mem_filter.mp hw).2
      rw [hp_eq, MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← map_mul]
    rw [hinner, ← Finset.sum_mul, ← map_sum, ← Finset.sum_mul]

end Hikita

end OMA.P_oeis_a321981

theorem OMA.solution : type_of% @OMA.S_oeis_a321981.main :=
  OMA.P_oeis_a321981.main_proof
