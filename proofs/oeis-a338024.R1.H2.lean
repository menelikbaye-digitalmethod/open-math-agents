import OMAReductions.R_oeis_a338024_R1
import Mathlib

/-!
# Explicit upper-bound walk construction for OEIS A338024 (R1.H2)

We construct, for every `n ≥ 7`, explicit legal walks from `fun _ => 0` to the alternating gate
`alt0 n` (pegs `2, 3, 2, 3, ...` from largest disk down) and its reflection `alt4 n = 1 - alt0 n`
(pegs `3, 2, 3, 2, ...`), of lengths `a0Seq n` and `a4Seq n` satisfying
`a0Seq n + 1 + a4Seq n = f (n + 1)`.

The construction is built from a small coupled family of recursive transitions parameterized by the
core shift sequence `tSeq`: `tSeq 0 = 1, 2, 3, 6, 9`, `tSeq (k + 5) = tSeq (k + 3) + 2*tSeq (k + 2) + 2*tSeq (k + 1)`:
- `T0_AB`, `T0_BA`, `T4_AB`, `T4_BA` (`-1 mod 4` shifts on alternating / top-swapped configs, length `tSeq k - 1`)
- `TB4_23`, `TB4_32`, `TB0_23`, `TB0_32` (`-1 mod 4` shifts with `B`-tails, length `tSeq k - 1`)
- `P0_AB`, `P0_BA`, `P4_AB` (`+1 mod 4` shifts, length `3 * tSeq (k - 2) - 1`)
- `H` (half-turn `alt0 k + 2 → alt0 k`, length `3 * tSeq (k - 2) + 3 * tSeq (k - 3) + 4 * tSeq (k - 5) - 1`)
- `M` and `mid` (coupled inner transitions for advancing the top two disks `(0, 1) → (2, 3)`)
- `Step0` (`(0, 1) :: alt0 k → (2, 3) :: alt0 k`)
- `W0` (`0^n → alt0 n`) and `W4` (`0^n → alt4 n`).
-/

namespace A338024H2

open OMA.S_oeis_a338024

abbrev Config (n : ℕ) := Fin n → Fin 4

/-! ### Sequences and exact recurrence arithmetic -/

def tSeq : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 3
  | 3 => 6
  | 4 => 9
  | k + 5 => tSeq (k + 3) + 2 * tSeq (k + 2) + 2 * tSeq (k + 1)

lemma tSeq_pos : ∀ k, 1 ≤ tSeq k
  | 0 => by decide
  | 1 => by decide
  | 2 => by decide
  | 3 => by decide
  | 4 => by decide
  | k + 5 => by
    unfold tSeq
    have := tSeq_pos (k + 3)
    omega

def lenT23 (k : ℕ) : ℕ := if k = 1 then 0 else tSeq k - 1
def lenT32 (k : ℕ) : ℕ := if k = 1 then 2 else tSeq k - 1

lemma lenT23_ge2 {k : ℕ} (hk : 2 ≤ k) : lenT23 k = tSeq k - 1 := by
  simp [lenT23, show k ≠ 1 by omega]

lemma lenT32_ge2 {k : ℕ} (hk : 2 ≤ k) : lenT32 k = tSeq k - 1 := by
  simp [lenT32, show k ≠ 1 by omega]

lemma lenT_pair_sum (k : ℕ) : lenT23 k + 1 + (lenT32 k + 1) = 2 * tSeq k := by
  by_cases h1 : k = 1
  · subst h1; decide
  · have hp := tSeq_pos k
    simp [lenT23, lenT32, h1]
    omega

lemma lenT_pair_sum' (k : ℕ) : lenT32 k + 1 + (lenT23 k + 1) = 2 * tSeq k := by
  have := lenT_pair_sum k; omega

def step0Len (m : ℕ) : ℕ :=
  tSeq (m + 6) + 3 * tSeq (m + 5) + 6 * tSeq (m + 4) + 2 * tSeq (m + 3) - 1

def hLen (m : ℕ) : ℕ :=
  3 * tSeq (m + 3) + 3 * tSeq (m + 2) + 4 * tSeq m - 1

def mLen (m : ℕ) : ℕ :=
  tSeq (m + 4) + tSeq (m + 3) + tSeq (m + 2) + 2 * tSeq (m + 1)

def midLen (r : ℕ) : ℕ :=
  tSeq (r + 5) + tSeq (r + 3) + 2 * tSeq (r + 1) + 2 * tSeq r

def a0Seq : ℕ → ℕ
  | 0 => 0
  | 1 => 2
  | 2 => 5
  | 3 => 11
  | 4 => 22
  | 5 => 40
  | 6 => 71
  | 7 => 125
  | n + 8 => a0Seq (n + 6) + 1 + step0Len n

def a4Seq (n : ℕ) : ℕ :=
  a0Seq (n - 1) + 9 * tSeq (n - 3) + 3 * tSeq (n - 4) + 4 * tSeq (n - 6)

lemma a0Seq_step (m : ℕ) :
    a0Seq (m + 8) =
      a0Seq (m + 6) + tSeq (m + 6) + 3 * tSeq (m + 5) + 6 * tSeq (m + 4) + 2 * tSeq (m + 3) := by
  simp only [a0Seq, step0Len]
  have hp := tSeq_pos (m + 6)
  omega

lemma tSeq_rec (k : ℕ) :
    tSeq (k + 5) = tSeq (k + 3) + 2 * tSeq (k + 2) + 2 * tSeq (k + 1) := rfl

lemma tSeq_rec4 : ∀ k, tSeq (k + 4) = tSeq (k + 2) + 2 * tSeq (k + 1) + 2 * tSeq k
  | 0 => by decide
  | k + 1 => tSeq_rec k

lemma tSeq_rec5 (k : ℕ) :
    (tSeq (k + 6) : ℤ) =
      tSeq (k + 5) + tSeq (k + 4) + tSeq (k + 3) - 2 * tSeq (k + 1) := by
  have h1 := tSeq_rec (k + 1)
  have h2 := tSeq_rec k
  norm_num [Nat.add_assoc] at h1
  omega

lemma a0_plus_a4_rec (n : ℕ) (hn : 12 ≤ n) :
    ((a0Seq n + 1 + a4Seq n : ℕ) : ℤ) =
      ((a0Seq (n - 1) + 1 + a4Seq (n - 1) : ℕ) : ℤ) +
      ((a0Seq (n - 2) + 1 + a4Seq (n - 2) : ℕ) : ℤ) +
      ((a0Seq (n - 3) + 1 + a4Seq (n - 3) : ℕ) : ℤ) -
      2 * ((a0Seq (n - 5) + 1 + a4Seq (n - 5) : ℕ) : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 12 := ⟨n - 12, by omega⟩
  have hdiff : ∀ j,
      ((a0Seq (j + 8) + 1 + a4Seq (j + 8) : ℕ) : ℤ) -
      ((a0Seq (j + 7) + 1 + a4Seq (j + 7) : ℕ) : ℤ) =
      (tSeq (j + 6) : ℤ) + 12 * tSeq (j + 5) - tSeq (j + 3) +
      4 * tSeq (j + 2) - 4 * tSeq (j + 1) := by
    intro j
    have ha := a0Seq_step j
    simp only [a4Seq, show j + 8 - 1 = j + 7 by omega, show j + 8 - 3 = j + 5 by omega,
      show j + 8 - 4 = j + 4 by omega, show j + 8 - 6 = j + 2 by omega,
      show j + 7 - 1 = j + 6 by omega, show j + 7 - 3 = j + 4 by omega,
      show j + 7 - 4 = j + 3 by omega, show j + 7 - 6 = j + 1 by omega]
    omega
  have d0 := hdiff (m + 4)
  have d2 := hdiff (m + 2)
  have d3 := hdiff (m + 1)
  have d4 := hdiff m
  have ht6 := tSeq_rec (m + 5)
  have ht5 := tSeq_rec (m + 4)
  have ht4 := tSeq_rec (m + 3)
  have ht3 := tSeq_rec (m + 2)
  have ht2 := tSeq_rec (m + 1)
  have ht1 := tSeq_rec m
  norm_num [Nat.add_assoc] at d0 d2 d3 d4 ht6 ht5 ht4 ht3 ht2 ht1
  simp only [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega,
    show m + 12 - 3 = m + 9 by omega, show m + 12 - 5 = m + 7 by omega]
  omega

lemma a0_plus_a4_eq_f (f : ℕ → ℤ)
    (hbase : ∀ n < 12,
      f n = ([0, 1, 6, 15, 28, 57, 98, 179, 304, 521, 894, 1519] : List ℤ).getD n 0)
    (hrec : ∀ n > 11, f n = f (n - 1) + f (n - 2) + f (n - 3) - 2 * f (n - 5)) :
    ∀ n ≥ 7, ((a0Seq n + 1 + a4Seq n : ℕ) : ℤ) = f (n + 1) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases h12 : n < 12
    · interval_cases n
      · rw [hbase 8 (by omega)]; decide
      · rw [hbase 9 (by omega)]; decide
      · rw [hbase 10 (by omega)]; decide
      · rw [hbase 11 (by omega)]; decide
      · have hf12 := hrec 12 (by omega)
        have hf11 := hbase 11 (by omega)
        have hf10 := hbase 10 (by omega)
        have hf9 := hbase 9 (by omega)
        have hf7 := hbase 7 (by omega)
        have hval : ((a0Seq 11 + 1 + a4Seq 11 : ℕ) : ℤ) = 2576 := by decide
        norm_num [List.getD] at hf11 hf10 hf9 hf7 hf12
        rw [hval]
        change (2576 : ℤ) = f 12
        omega
    · have hn12 : 12 ≤ n := by omega
      have hLHS := a0_plus_a4_rec n hn12
      have hRHS := hrec (n + 1) (by omega)
      have i1 := ih (n - 1) (by omega) (by omega)
      have i2 := ih (n - 2) (by omega) (by omega)
      have i3 := ih (n - 3) (by omega) (by omega)
      have i5 := ih (n - 5) (by omega) (by omega)
      simp only [show n - 1 + 1 = n by omega, show n - 2 + 1 = n - 1 by omega,
        show n - 3 + 1 = n - 2 by omega, show n - 5 + 1 = n - 4 by omega,
        show n + 1 - 1 = n by omega, show n + 1 - 2 = n - 1 by omega,
        show n + 1 - 3 = n - 2 by omega, show n + 1 - 5 = n - 4 by omega] at i1 i2 i3 i5 hRHS
      omega

/-! ### Configurations, `consBig`, shifts, and reflections -/

def consBig {n : ℕ} (p : Fin 4) (s : Config n) : Config (n + 1) :=
  Fin.lastCases p s

def shiftCfg {n : ℕ} (δ : Fin 4) (s : Config n) : Config n :=
  fun i => s i + δ

def reflCfg {n : ℕ} (s : Config n) : Config n :=
  fun i => 1 - s i

@[simp] lemma consBig_last {n : ℕ} (p : Fin 4) (s : Config n) :
    consBig p s (Fin.last n) = p := Fin.lastCases_last

@[simp] lemma consBig_castSucc {n : ℕ} (p : Fin 4) (s : Config n) (i : Fin n) :
    consBig p s i.castSucc = s i := Fin.lastCases_castSucc i

lemma consBig_update_last {n : ℕ} (p q : Fin 4) (s : Config n) :
    Function.update (consBig p s) (Fin.last n) q = consBig q s := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [consBig]
  · simp [consBig]

lemma consBig_update_castSucc {n : ℕ} (p q : Fin 4) (s : Config n) (d : Fin n) :
    Function.update (consBig p s) d.castSucc q = consBig p (Function.update s d q) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [consBig, Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d))]
  · by_cases hj : j = d
    · subst hj; simp [consBig]
    · have hne : j.castSucc ≠ d.castSucc := fun h => hj (Fin.castSucc_injective _ h)
      simp [consBig, Function.update_of_ne hj, Function.update_of_ne hne]

lemma shiftCfg_consBig {n : ℕ} (δ p : Fin 4) (s : Config n) :
    shiftCfg δ (consBig p s) = consBig (p + δ) (shiftCfg δ s) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [shiftCfg, consBig]

lemma shiftCfg_zero {n : ℕ} (s : Config n) : shiftCfg 0 s = s := by
  funext i; simp [shiftCfg]

lemma shiftCfg_shiftCfg {n : ℕ} (δ₁ δ₂ : Fin 4) (s : Config n) :
    shiftCfg δ₁ (shiftCfg δ₂ s) = shiftCfg (δ₂ + δ₁) s := by
  funext i; simp [shiftCfg, add_assoc]

lemma reflCfg_consBig {n : ℕ} (p : Fin 4) (s : Config n) :
    reflCfg (consBig p s) = consBig (1 - p) (reflCfg s) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp [reflCfg, consBig]

lemma reflCfg_shiftCfg {n : ℕ} (δ : Fin 4) (s : Config n) :
    reflCfg (shiftCfg δ s) = shiftCfg (-δ) (reflCfg s) := by
  funext i; simp only [reflCfg, shiftCfg]; abel

/-! ### Standard alternating configurations `alt0`, `alt4`, `B0`, `B4` -/

def alt0 : (n : ℕ) → Config n
  | 0 => Fin.elim0
  | 1 => consBig 2 Fin.elim0
  | n + 2 => consBig 2 (consBig 3 (alt0 n))

def alt4 : (n : ℕ) → Config n
  | 0 => Fin.elim0
  | 1 => consBig 3 Fin.elim0
  | n + 2 => consBig 3 (consBig 2 (alt4 n))

def B0 : (n : ℕ) → Config n
  | 0 => Fin.elim0
  | 1 => consBig 3 Fin.elim0
  | n + 2 => consBig 3 (consBig 2 (alt0 n))

def B4 : (n : ℕ) → Config n
  | 0 => Fin.elim0
  | 1 => consBig 2 Fin.elim0
  | n + 2 => consBig 2 (consBig 3 (alt4 n))

lemma alt0_succ : ∀ n, alt0 (n + 1) = consBig 2 (alt4 n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show consBig 2 (consBig 3 (alt0 (n + 1))) = consBig 2 (consBig 3 (consBig 2 (alt4 n)))
    rw [alt0_succ n]

lemma alt4_succ : ∀ n, alt4 (n + 1) = consBig 3 (alt0 n)
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by
    show consBig 3 (consBig 2 (alt4 (n + 1))) = consBig 3 (consBig 2 (consBig 3 (alt0 n)))
    rw [alt4_succ n]

lemma alt0_in23 : ∀ (n : ℕ) (i : Fin n), alt0 n i = 2 ∨ alt0 n i = 3
  | 0, i => Fin.elim0 i
  | 1, i => by
    refine Fin.lastCases (by left; decide) (fun j => Fin.elim0 j) i
  | n + 2, i => by
    refine Fin.lastCases (by left; simp [alt0]) (fun j => ?_) i
    refine Fin.lastCases (by right; simp [alt0]) (fun r => ?_) j
    simpa [alt0] using alt0_in23 n r

lemma alt4_in23 (n : ℕ) (i : Fin n) : alt4 n i = 2 ∨ alt4 n i = 3 := by
  have h := alt0_in23 (n + 1) i.castSucc
  rw [alt0_succ] at h
  simpa using h

lemma B0_in23 : ∀ (n : ℕ) (i : Fin n), B0 n i = 2 ∨ B0 n i = 3
  | 0, i => Fin.elim0 i
  | 1, i => by
    refine Fin.lastCases (by right; decide) (fun j => Fin.elim0 j) i
  | n + 2, i => by
    refine Fin.lastCases (by right; simp [B0]) (fun j => ?_) i
    refine Fin.lastCases (by left; simp [B0]) (fun r => ?_) j
    simpa [B0] using alt0_in23 n r

lemma B4_in23 : ∀ (n : ℕ) (i : Fin n), B4 n i = 2 ∨ B4 n i = 3
  | 0, i => Fin.elim0 i
  | 1, i => by
    refine Fin.lastCases (by left; decide) (fun j => Fin.elim0 j) i
  | n + 2, i => by
    refine Fin.lastCases (by left; simp [B4]) (fun j => ?_) i
    refine Fin.lastCases (by right; simp [B4]) (fun r => ?_) j
    simpa [B4] using alt4_in23 n r

lemma reflCfg_alt0 : ∀ n, reflCfg (alt0 n) = alt4 n
  | 0 => by funext i; exact Fin.elim0 i
  | 1 => by
    funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
    simp [reflCfg, alt0, alt4]; decide
  | n + 2 => by
    simp only [alt0, alt4, reflCfg_consBig, reflCfg_alt0 n]
    rfl

lemma reflCfg_alt4 (n : ℕ) : reflCfg (alt4 n) = alt0 n := by
  rw [← reflCfg_alt0]
  funext i; simp [reflCfg]

lemma reflCfg_B4 : ∀ n, reflCfg (B4 n) = B0 n
  | 0 => by funext i; exact Fin.elim0 i
  | 1 => by
    funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i
    simp [reflCfg, B4, B0]; decide
  | n + 2 => by
    simp only [B4, B0, reflCfg_consBig, reflCfg_alt4 n]
    rfl

lemma shiftCfg_in {n : ℕ} {s : Config n} (hs : ∀ i, s i = 2 ∨ s i = 3) (δ : Fin 4) (i : Fin n) :
    shiftCfg δ s i = 2 + δ ∨ shiftCfg δ s i = 3 + δ := by
  rcases hs i with h | h <;> simp [shiftCfg, h]

lemma in23_consBig {n : ℕ} {q : Fin 4} {s : Config n}
    (hq : q = 2 ∨ q = 3) (hs : ∀ i, s i = 2 ∨ s i = 3) :
    ∀ i, consBig q s i = 2 ∨ consBig q s i = 3 := by
  intro i; refine Fin.lastCases (by simpa using hq) (fun j => by simpa using hs j) i

lemma clear_of_in {n : ℕ} {s : Config n} {a b p : Fin 4}
    (hs : ∀ i, s i = a ∨ s i = b) (ha : a ≠ p ∧ a ≠ p + 1) (hb : b ≠ p ∧ b ≠ p + 1) :
    ∀ i, s i ≠ p ∧ s i ≠ p + 1 := by
  intro i; rcases hs i with h | h <;> rw [h] <;> assumption

lemma clear_consBig {n : ℕ} {q p : Fin 4} {s : Config n}
    (hq : q ≠ p ∧ q ≠ p + 1) (hs : ∀ i, s i ≠ p ∧ s i ≠ p + 1) :
    ∀ i, consBig q s i ≠ p ∧ consBig q s i ≠ p + 1 := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa using hq
  · simpa using hs j

/-! ### Predicate-tracked walks `AWalk` and combinators -/

def consP {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) : Fin (n + 1) → Fin 4 → Prop :=
  Fin.lastCases p0 P

abbrev P_any {n : ℕ} : Fin n → Fin 4 → Prop := fun _ _ => True
def P_none : Fin 4 → Prop := fun _ => False
def P_none_all {n : ℕ} : Fin n → Fin 4 → Prop := fun _ _ => False

@[simp] lemma consP_last {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop) (q : Fin 4) :
    consP p0 P (Fin.last n) q = p0 q := by simp [consP]

@[simp] lemma consP_castSucc {n : ℕ} (p0 : Fin 4 → Prop) (P : Fin n → Fin 4 → Prop)
    (i : Fin n) (q : Fin 4) :
    consP p0 P i.castSucc q = P i q := by simp [consP]

inductive AWalk {n : ℕ} (P : Fin n → Fin 4 → Prop) : ℕ → Config n → Config n → Prop
  | nil {s : Config n} : AWalk P 0 s s
  | cons {k : ℕ} {s t : Config n} (d : Fin n) (hleg : Legal s d) (hP : P d (s d))
      (hrest : AWalk P k (Function.update s d (s d + 1)) t) : AWalk P (k + 1) s t

lemma AWalk.mono {n k : ℕ} {P Q : Fin n → Fin 4 → Prop} {s t : Config n}
    (hPQ : ∀ d p, P d p → Q d p) (h : AWalk P k s t) : AWalk Q k s t := by
  induction h with
  | nil => exact .nil
  | cons d hleg hP _ ih => exact .cons d hleg (hPQ d _ hP) ih

lemma AWalk.castLen {n k k' : ℕ} {P : Fin n → Fin 4 → Prop} {s t : Config n}
    (heq : k = k') (h : AWalk P k s t) : AWalk P k' s t := heq ▸ h

lemma AWalk.trans {n a b : ℕ} {P : Fin n → Fin 4 → Prop} {s u t : Config n}
    (h1 : AWalk P a s u) (h2 : AWalk P b u t) : AWalk P (a + b) s t := by
  induction h1 with
  | nil => simpa using h2
  | cons d hleg hP _ ih =>
    rw [Nat.succ_add]
    exact .cons d hleg hP (ih h2)

lemma AWalk.appendOne {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s u : Config n}
    (h : AWalk P k s u) (d : Fin n) (hleg : Legal u d) (hP : P d (u d)) :
    AWalk P (k + 1) s (Function.update u d (u d + 1)) :=
  h.trans (.cons d hleg hP .nil)

lemma AWalk.step0 {n : ℕ} (p : Fin 4) (s : Config n) (hclear : ∀ i, s i ≠ p ∧ s i ≠ p + 1) :
    AWalk (consP (fun q => q = p) P_none_all) 1 (consBig p s) (consBig (p + 1) s) := by
  have hleg : Legal (consBig p s) (Fin.last n) := by
    intro j hj
    refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun i _ => ?_) j hj
    simpa using hclear i
  have h1 : AWalk (consP (fun q => q = p) P_none_all) 1 (consBig p s)
      (Function.update (consBig p s) (Fin.last n) (consBig p s (Fin.last n) + 1)) :=
    .cons (Fin.last n) hleg (by simp) .nil
  simpa [consBig_update_last] using h1

lemma AWalk.shift {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : Config n} (δ : Fin 4)
    (h : AWalk P k s t) :
    AWalk (fun d p => P d (p - δ)) k (shiftCfg δ s) (shiftCfg δ t) := by
  induction h with
  | nil => exact .nil
  | @cons k s' t' d hleg hP _ ih =>
    have hleg' : Legal (shiftCfg δ s') d := by
      intro j hj
      have hl := hleg j hj
      simp only [shiftCfg]
      constructor
      · intro heq; exact hl.1 (add_right_cancel heq)
      · intro heq; exact hl.2 (add_right_cancel (b := δ) (by rw [heq]; abel))
    have hP' : P d (shiftCfg δ s' d - δ) := by simpa [shiftCfg] using hP
    have hupd : Function.update (shiftCfg δ s') d (shiftCfg δ s' d + 1) =
        shiftCfg δ (Function.update s' d (s' d + 1)) := by
      funext i
      by_cases hi : i = d
      · subst hi; simp [shiftCfg]; abel
      · simp [shiftCfg, Function.update_of_ne hi]
    exact .cons d hleg' hP' (hupd ▸ ih)

lemma AWalk.revReflect {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : Config n}
    (h : AWalk P k s t) :
    AWalk (fun d p => P d (-p)) k (reflCfg t) (reflCfg s) := by
  induction h with
  | nil => exact .nil
  | @cons k s' t' d hleg hP _ ih =>
    have hleg' : Legal (reflCfg (Function.update s' d (s' d + 1))) d := by
      intro j hj
      have hne := ne_of_lt hj
      have hl := hleg j hj
      simp only [reflCfg, Function.update_of_ne hne, Function.update_self]
      constructor
      · intro heq
        exact hl.2 (by apply_fun (fun z : Fin 4 => 1 - z) at heq; simpa [add_comm] using heq)
      · intro heq
        exact hl.1 (by apply_fun (fun z : Fin 4 => 1 - z) at heq; convert heq using 1 <;> abel)
    have hP' : P d (-reflCfg (Function.update s' d (s' d + 1)) d) := by
      simp only [reflCfg, Function.update_self]
      have : -(1 - (s' d + 1)) = s' d := by abel
      rwa [this]
    have hupd : Function.update (reflCfg (Function.update s' d (s' d + 1))) d
        (reflCfg (Function.update s' d (s' d + 1)) d + 1) = reflCfg s' := by
      funext i
      by_cases hi : i = d
      · subst hi; simp only [reflCfg, Function.update_self]; abel
      · simp [reflCfg, Function.update_of_ne hi]
    exact hupd ▸ ih.appendOne d hleg' hP'

lemma AWalk.addTop {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : Config n} (p0 : Fin 4)
    (h : AWalk P k s t) :
    AWalk (consP P_none P) k (consBig p0 s) (consBig p0 t) := by
  induction h with
  | nil => exact .nil
  | @cons k s' t' d hleg hP _ ih =>
    have hleg' : Legal (consBig p0 s') d.castSucc := by
      intro j hj
      refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last d)) hlt).elim)
        (fun i hi => by simpa using hleg i hi) j hj
    exact .cons d.castSucc hleg' (by simpa using hP) (by simpa [consBig_update_castSucc] using ih)

lemma AWalk.insertAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop}
    {a b : Fin 4} {s t : Config n} (p1 : Fin 4)
    (havoid : ∀ p, q0 p → p1 ≠ p ∧ p1 ≠ p + 1)
    (h : AWalk (consP q0 P) k (consBig a s) (consBig b t)) :
    AWalk (consP q0 (consP P_none P)) k
      (consBig a (consBig p1 s)) (consBig b (consBig p1 t)) := by
  suffices ∀ {u v : Config (n + 1)}, AWalk (consP q0 P) k u v →
      AWalk (consP q0 (consP P_none P)) k
        (consBig (u (Fin.last n)) (consBig p1 (fun i => u i.castSucc)))
        (consBig (v (Fin.last n)) (consBig p1 (fun i => v i.castSucc))) by
    simpa [consBig] using this h
  clear a b s t h
  intro u v hw
  induction hw with
  | nil => exact .nil
  | @cons k u v d hleg hP hrest ih =>
    refine Fin.lastCases ?_ (fun d' => ?_) d hleg hP hrest ih
    · intro hleg hP _ ih
      have hleg' : Legal (consBig (u (Fin.last n)) (consBig p1 (fun i => u i.castSucc)))
          (Fin.last (n + 1)) := by
        intro j hj
        refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun j' _ => ?_) j hj
        refine Fin.lastCases ?_ (fun i => ?_) j'
        · simpa using havoid (u (Fin.last n)) (by simpa using hP)
        · simpa using hleg i.castSucc (Fin.castSucc_lt_last i)
      have hupd : Function.update (consBig (u (Fin.last n)) (consBig p1 (fun i => u i.castSucc)))
          (Fin.last (n + 1)) (u (Fin.last n) + 1) =
          consBig (Function.update u (Fin.last n) (u (Fin.last n) + 1) (Fin.last n))
            (consBig p1 (fun i => Function.update u (Fin.last n) (u (Fin.last n) + 1) i.castSucc)) := by
        rw [consBig_update_last]
        congr 1
        · simp
        · congr 1; funext i; simp
      exact .cons (Fin.last (n + 1)) hleg' (by simpa using hP) (by simpa [hupd] using ih)
    · intro hleg hP _ ih
      have hleg' : Legal (consBig (u (Fin.last n)) (consBig p1 (fun i => u i.castSucc)))
          d'.castSucc.castSucc := by
        intro j hj
        refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
          (fun j' hj' => ?_) j hj
        refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last d')) hlt).elim)
          (fun i hi => by simpa using hleg i.castSucc hi) j' hj'
      have hupd : Function.update (consBig (u (Fin.last n)) (consBig p1 (fun i => u i.castSucc)))
          d'.castSucc.castSucc (u d'.castSucc + 1) =
          consBig (Function.update u d'.castSucc (u d'.castSucc + 1) (Fin.last n))
            (consBig p1 (fun i => Function.update u d'.castSucc (u d'.castSucc + 1) i.castSucc)) := by
        rw [consBig_update_castSucc, consBig_update_castSucc]
        congr 1
        · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d'))]
        · congr 1; funext i
          by_cases hi : i = d'
          · subst hi; simp
          · have hne : i.castSucc ≠ d'.castSucc := fun h => hi (Fin.castSucc_injective _ h)
            simp [Function.update_of_ne hi, Function.update_of_ne hne]
      exact .cons d'.castSucc.castSucc hleg' (by simpa using hP) (by simpa [hupd] using ih)

lemma AWalk.insertAt2 {n k : ℕ} {q0 q1 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop}
    {a0 a1 b0 b1 : Fin 4} {s t : Config n} (p2 : Fin 4)
    (havoid0 : ∀ p, q0 p → p2 ≠ p ∧ p2 ≠ p + 1)
    (havoid1 : ∀ p, q1 p → p2 ≠ p ∧ p2 ≠ p + 1)
    (h : AWalk (consP q0 (consP q1 P)) k (consBig a0 (consBig a1 s)) (consBig b0 (consBig b1 t))) :
    AWalk (consP q0 (consP q1 (consP P_none P))) k
      (consBig a0 (consBig a1 (consBig p2 s))) (consBig b0 (consBig b1 (consBig p2 t))) := by
  suffices ∀ {u v : Config (n + 2)}, AWalk (consP q0 (consP q1 P)) k u v →
      AWalk (consP q0 (consP q1 (consP P_none P))) k
        (consBig (u (Fin.last (n + 1))) (consBig (u (Fin.last n).castSucc) (consBig p2 (fun i => u i.castSucc.castSucc))))
        (consBig (v (Fin.last (n + 1))) (consBig (v (Fin.last n).castSucc) (consBig p2 (fun i => v i.castSucc.castSucc)))) by
    simpa [consBig] using this h
  clear a0 a1 b0 b1 s t h
  intro u v hw
  induction hw with
  | nil => exact .nil
  | @cons k u v d hleg hP hrest ih =>
    let cfg := consBig (u (Fin.last (n + 1))) (consBig (u (Fin.last n).castSucc) (consBig p2 (fun i => u i.castSucc.castSucc)))
    refine Fin.lastCases ?_ (fun d1 => ?_) d hleg hP hrest ih
    · intro hleg hP _ ih
      have hleg' : Legal cfg (Fin.last (n + 2)) := by
        intro j hj
        refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun j1 _ => ?_) j hj
        refine Fin.lastCases (by simpa [cfg] using hleg (Fin.last n).castSucc (Fin.castSucc_lt_last _)) (fun j2 => ?_) j1
        refine Fin.lastCases (by simpa [cfg] using havoid0 _ (by simpa using hP)) (fun i => ?_) j2
        simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_last i.castSucc)
      have hupd : Function.update cfg (Fin.last (n + 2)) (u (Fin.last (n + 1)) + 1) =
          consBig (Function.update u (Fin.last (n + 1)) (u (Fin.last (n + 1)) + 1) (Fin.last (n + 1)))
            (consBig (Function.update u (Fin.last (n + 1)) (u (Fin.last (n + 1)) + 1) (Fin.last n).castSucc)
              (consBig p2 (fun i => Function.update u (Fin.last (n + 1)) (u (Fin.last (n + 1)) + 1) i.castSucc.castSucc))) := by
        dsimp only [cfg]; rw [consBig_update_last]
        congr 1
        · simp
        · congr 1
          · simp
          · congr 1; funext i; simp
      exact .cons (Fin.last (n + 2)) hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih)
    · refine Fin.lastCases ?_ (fun d2 => ?_) d1
      · intro hleg hP _ ih
        have hleg' : Legal cfg (Fin.last (n + 1)).castSucc := by
          intro j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun j1 hj1 => ?_) j hj
          refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun j2 _ => ?_) j1 hj1
          refine Fin.lastCases (by simpa [cfg] using havoid1 _ (by simpa using hP)) (fun i => ?_) j2
          simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i))
        have hupd : Function.update cfg (Fin.last (n + 1)).castSucc (u (Fin.last n).castSucc + 1) =
            consBig (Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) (Fin.last (n + 1)))
              (consBig (Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) (Fin.last n).castSucc)
                (consBig p2 (fun i => Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) i.castSucc.castSucc))) := by
          dsimp only [cfg]; rw [consBig_update_castSucc, consBig_update_last]
          congr 1
          · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last _))]
          · congr 1
            · simp
            · congr 1; funext i; simp
        exact .cons (Fin.last (n + 1)).castSucc hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih)
      · intro hleg hP _ ih
        have hleg' : Legal cfg d2.castSucc.castSucc.castSucc := by
          intro j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun j1 hj1 => ?_) j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun j2 hj2 => ?_) j1 hj1
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun i hi => by simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hi))) j2 hj2
        have hupd : Function.update cfg d2.castSucc.castSucc.castSucc (u d2.castSucc.castSucc + 1) =
            consBig (Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last (n + 1)))
              (consBig (Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last n).castSucc)
                (consBig p2 (fun i => Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) i.castSucc.castSucc))) := by
          dsimp only [cfg]; rw [consBig_update_castSucc, consBig_update_castSucc, consBig_update_castSucc]
          congr 1
          · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d2.castSucc))]
          · congr 1
            · have hne : (Fin.last n).castSucc ≠ d2.castSucc.castSucc :=
                fun h => (Fin.ne_of_gt (Fin.castSucc_lt_last d2)) (Fin.castSucc_injective _ h)
              simp [Function.update_of_ne hne]
            · congr 1; funext i
              by_cases hi : i = d2
              · subst hi; simp
              · have hne : i.castSucc.castSucc ≠ d2.castSucc.castSucc :=
                  fun h => hi (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
                simp [Function.update_of_ne hi, Function.update_of_ne hne]
        exact .cons d2.castSucc.castSucc.castSucc hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih)

lemma AWalk.dropAt1 {n k : ℕ} {q0 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop}
    {a0 a1 b0 b1 : Fin 4} {s t : Config n}
    (h : AWalk (consP q0 (consP P_none P)) k (consBig a0 (consBig a1 s)) (consBig b0 (consBig b1 t))) :
    AWalk (consP q0 P) k (consBig a0 s) (consBig b0 t) := by
  suffices ∀ {u v : Config (n + 2)}, AWalk (consP q0 (consP P_none P)) k u v →
      AWalk (consP q0 P) k
        (consBig (u (Fin.last (n + 1))) (fun i => u i.castSucc.castSucc))
        (consBig (v (Fin.last (n + 1))) (fun i => v i.castSucc.castSucc)) by
    simpa [consBig] using this h
  clear a0 a1 b0 b1 s t h
  intro u v hw
  induction hw with
  | nil => exact .nil
  | @cons k u v d hleg hP hrest ih =>
    let cfg := consBig (u (Fin.last (n + 1))) (fun i => u i.castSucc.castSucc)
    refine Fin.lastCases ?_ (fun d1 => ?_) d hleg hP hrest ih
    · intro hleg hP _ ih
      have hleg' : Legal cfg (Fin.last n) := by
        intro j hj
        refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun i _ => ?_) j hj
        simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_last i.castSucc)
      have hupd : Function.update cfg (Fin.last n) (u (Fin.last (n + 1)) + 1) =
          consBig (Function.update u (Fin.last (n + 1)) (u (Fin.last (n + 1)) + 1) (Fin.last (n + 1)))
            (fun i => Function.update u (Fin.last (n + 1)) (u (Fin.last (n + 1)) + 1) i.castSucc.castSucc) := by
        dsimp only [cfg]; rw [consBig_update_last]; congr 1
        · simp
        · funext i; simp
      exact .cons (Fin.last n) hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih)
    · refine Fin.lastCases ?_ (fun d2 => ?_) d1
      · intro _ hP _ _; simp [P_none] at hP
      · intro hleg hP _ ih
        have hleg' : Legal cfg d2.castSucc := by
          intro j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun i hi => by simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hi))) j hj
        have hupd : Function.update cfg d2.castSucc (u d2.castSucc.castSucc + 1) =
            consBig (Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last (n + 1)))
              (fun i => Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) i.castSucc.castSucc) := by
          dsimp only [cfg]; rw [consBig_update_castSucc]; congr 1
          · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d2.castSucc))]
          · funext i
            by_cases hi : i = d2
            · subst hi; simp
            · have hne : i.castSucc.castSucc ≠ d2.castSucc.castSucc :=
                fun h => hi (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
              simp [Function.update_of_ne hi, Function.update_of_ne hne]
        exact .cons d2.castSucc hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih)

lemma AWalk.swapTop01 {n k : ℕ} {q1 : Fin 4 → Prop} {P : Fin n → Fin 4 → Prop}
    {p0 a b p0' : Fin 4} {s t : Config n}
    (havoid : ∀ p, q1 p → p0 ≠ p ∧ p0 ≠ p + 1)
    (h : AWalk (consP P_none (consP q1 P)) k (consBig p0 (consBig a s)) (consBig p0' (consBig b t))) :
    AWalk (consP q1 (consP P_none P)) k (consBig a (consBig p0 s)) (consBig b (consBig p0' t)) := by
  suffices ∀ {u v : Config (n + 2)}, AWalk (consP P_none (consP q1 P)) k u v →
      u (Fin.last (n + 1)) = p0 →
      AWalk (consP q1 (consP P_none P)) k
        (consBig (u (Fin.last n).castSucc) (consBig (u (Fin.last (n + 1))) (fun i => u i.castSucc.castSucc)))
        (consBig (v (Fin.last n).castSucc) (consBig (v (Fin.last (n + 1))) (fun i => v i.castSucc.castSucc))) by
    simpa [consBig] using this h (by simp)
  clear a b p0' s t h
  intro u v hw
  induction hw with
  | nil => intro _; exact .nil
  | @cons k u v d hleg hP hrest ih =>
    intro hu0
    let cfg := consBig (u (Fin.last n).castSucc) (consBig (u (Fin.last (n + 1))) (fun i => u i.castSucc.castSucc))
    refine Fin.lastCases ?_ (fun d1 => ?_) d hleg hP hrest ih
    · intro _ hP _ _; simp [P_none] at hP
    · refine Fin.lastCases ?_ (fun d2 => ?_) d1
      · intro hleg hP _ ih
        have hleg' : Legal cfg (Fin.last (n + 1)) := by
          intro j hj
          refine Fin.lastCases (fun hlt => (lt_irrefl _ hlt).elim) (fun j1 _ => ?_) j hj
          refine Fin.lastCases ?_ (fun i => ?_) j1
          · simpa [cfg, hu0] using havoid _ (by simpa using hP)
          · simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_last i))
        have hu0' : Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) (Fin.last (n + 1)) = p0 := by
          simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last _)), hu0]
        have hupd : Function.update cfg (Fin.last (n + 1)) (u (Fin.last n).castSucc + 1) =
            consBig (Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) (Fin.last n).castSucc)
              (consBig (Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) (Fin.last (n + 1)))
                (fun i => Function.update u (Fin.last n).castSucc (u (Fin.last n).castSucc + 1) i.castSucc.castSucc)) := by
          dsimp only [cfg]; rw [consBig_update_last]; congr 1
          · simp
          · congr 1
            · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last _))]
            · funext i; simp
        exact .cons (Fin.last (n + 1)) hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih hu0')
      · intro hleg hP _ ih
        have hleg' : Legal cfg d2.castSucc.castSucc := by
          intro j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun j1 hj1 => ?_) j hj
          refine Fin.lastCases (fun hlt => (not_lt_of_ge (le_of_lt (Fin.castSucc_lt_last _)) hlt).elim)
            (fun i hi => by simpa [cfg] using hleg i.castSucc.castSucc (Fin.castSucc_lt_castSucc_iff.mpr (Fin.castSucc_lt_castSucc_iff.mpr hi))) j1 hj1
        have hu0' : Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last (n + 1)) = p0 := by
          simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d2.castSucc)), hu0]
        have hupd : Function.update cfg d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) =
            consBig (Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last n).castSucc)
              (consBig (Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) (Fin.last (n + 1)))
                (fun i => Function.update u d2.castSucc.castSucc (u d2.castSucc.castSucc + 1) i.castSucc.castSucc)) := by
          dsimp only [cfg]; rw [consBig_update_castSucc, consBig_update_castSucc]; congr 1
          · have hne : (Fin.last n).castSucc ≠ d2.castSucc.castSucc :=
              fun h => (Fin.ne_of_gt (Fin.castSucc_lt_last d2)) (Fin.castSucc_injective _ h)
            simp [Function.update_of_ne hne]
          · congr 1
            · simp [Function.update_of_ne (Fin.ne_of_gt (Fin.castSucc_lt_last d2.castSucc))]
            · funext i
              by_cases hi : i = d2
              · subst hi; simp
              · have hne : i.castSucc.castSucc ≠ d2.castSucc.castSucc :=
                  fun h => hi (Fin.castSucc_injective _ (Fin.castSucc_injective _ h))
                simp [Function.update_of_ne hi, Function.update_of_ne hne]
        exact .cons d2.castSucc.castSucc hleg' (by simpa [cfg] using hP) (by simpa [cfg, hupd] using ih hu0')

/-- Swap two adjacent disks `j.castSucc` and `j.succ` when `j.castSucc` never moves (moves `j.succ` down). -/
def swapAdjCfg {n : ℕ} (j : Fin n) (s : Config (n + 1)) : Config (n + 1) :=
  fun i => s (Equiv.swap j.castSucc j.succ i)

lemma swapAdj_lt_of_ne {n : ℕ} (j : Fin n) {x y : Fin (n + 1)}
    (hxy : ¬ (x = j.castSucc ∧ y = j.succ))
    (hyx : ¬ (x = j.succ ∧ y = j.castSucc)) :
    Equiv.swap j.castSucc j.succ x < Equiv.swap j.castSucc j.succ y ↔ x < y := by
  simp only [Equiv.swap_apply_def]
  split_ifs <;> simp only [Fin.ext_iff, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega

lemma AWalk.swapAdj_leftFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : Config (n + 1)}
    (j : Fin n) (hfix : ∀ q, ¬ P j.castSucc q)
    (h : AWalk P k s t) :
    AWalk (fun d q => P (Equiv.swap j.castSucc j.succ d) q) k (swapAdjCfg j s) (swapAdjCfg j t) := by
  induction h with
  | nil => exact .nil
  | @cons k s' t' d hleg hP _ ih =>
    let e := Equiv.swap j.castSucc j.succ
    have hd_ne : d ≠ j.castSucc := fun heq => hfix (s' d) (heq ▸ hP)
    have hleg' : Legal (swapAdjCfg j s') (e d) := by
      intro x hx
      have hne_pair : ¬ (x = j.castSucc ∧ e d = j.succ) := by
        rintro ⟨_, h2⟩
        have : d = j.castSucc := by simpa [e] using congrArg e h2
        exact hd_ne this
      have hlt : e x < d := by
        by_cases hpair : x = j.succ ∧ e d = j.castSucc
        · rcases hpair with ⟨rfl, h2⟩
          rw [h2] at hx
          exact (not_lt_of_ge (le_of_lt Fin.castSucc_lt_succ) hx).elim
        · have := (swapAdj_lt_of_ne j hne_pair hpair).mpr hx
          simpa [e] using this
      simpa [swapAdjCfg, e] using hleg (e x) hlt
    have hP' : P (e (e d)) (swapAdjCfg j s' (e d)) := by simpa [swapAdjCfg, e] using hP
    have hupd : Function.update (swapAdjCfg j s') (e d) (swapAdjCfg j s' (e d) + 1) =
        swapAdjCfg j (Function.update s' d (s' d + 1)) := by
      funext i
      by_cases hi : i = e d
      · subst hi; simp [swapAdjCfg, e]
      · have hei : e i ≠ d := fun h => hi (by simpa [e] using congrArg e h)
        simp [swapAdjCfg, e, Function.update_of_ne hi, Function.update_of_ne hei]
    exact .cons (e d) hleg' hP' (hupd ▸ ih)

lemma AWalk.swapAdj_rightFixed {n k : ℕ} {P : Fin (n + 1) → Fin 4 → Prop} {s t : Config (n + 1)}
    (j : Fin n) (hfix : ∀ q, ¬ P j.succ q)
    (havoid : ∀ q, P j.castSucc q → s j.succ ≠ q ∧ s j.succ ≠ q + 1)
    (h : AWalk P k s t) :
    AWalk (fun d q => P (Equiv.swap j.castSucc j.succ d) q) k (swapAdjCfg j s) (swapAdjCfg j t) := by
  induction h with
  | nil => exact .nil
  | @cons k s' t' d hleg hP _ ih =>
    let e := Equiv.swap j.castSucc j.succ
    have hd_ne : d ≠ j.succ := fun heq => hfix (s' d) (heq ▸ hP)
    have hleg' : Legal (swapAdjCfg j s') (e d) := by
      intro x hx
      by_cases hpair : x = j.castSucc ∧ e d = j.succ
      · rcases hpair with ⟨rfl, hd2⟩
        have hd1 : d = j.castSucc := by simpa [e] using congrArg e hd2
        subst hd1
        simpa [swapAdjCfg, e] using havoid (s' j.castSucc) hP
      · have hne2 : ¬ (x = j.succ ∧ e d = j.castSucc) := by
          rintro ⟨rfl, h2⟩; rw [h2] at hx; exact not_lt_of_ge (le_of_lt Fin.castSucc_lt_succ) hx
        have hlt : e x < d := by
          have := (swapAdj_lt_of_ne j hpair hne2).mpr hx
          simpa [e] using this
        simpa [swapAdjCfg, e] using hleg (e x) hlt
    have hP' : P (e (e d)) (swapAdjCfg j s' (e d)) := by simpa [swapAdjCfg, e] using hP
    have hs_eq : Function.update s' d (s' d + 1) j.succ = s' j.succ :=
      Function.update_of_ne hd_ne.symm _ _
    have hupd : Function.update (swapAdjCfg j s') (e d) (swapAdjCfg j s' (e d) + 1) =
        swapAdjCfg j (Function.update s' d (s' d + 1)) := by
      funext i
      by_cases hi : i = e d
      · subst hi; simp [swapAdjCfg, e]
      · have hei : e i ≠ d := fun h => hi (by simpa [e] using congrArg e h)
        simp [swapAdjCfg, e, Function.update_of_ne hi, Function.update_of_ne hei]
    exact .cons (e d) hleg' hP' (hupd ▸ ih (by simpa [hs_eq] using havoid))

lemma swapAdjCfg_top23 {n : ℕ} (a0 a1 a2 a3 : Fin 4) (s : Config n) :
    swapAdjCfg ⟨n, by omega⟩ (consBig a0 (consBig a1 (consBig a2 (consBig a3 s)))) =
    consBig a0 (consBig a1 (consBig a3 (consBig a2 s))) := by
  set j : Fin (n + 3) := ⟨n, by omega⟩
  funext i
  refine Fin.lastCases ?_ (fun i1 => ?_) i
  · have h1 : Fin.last (n + 3) ≠ j.castSucc := by intro h; simp [Fin.ext_iff, j] at h
    have h2 : Fin.last (n + 3) ≠ j.succ := by intro h; simp [Fin.ext_iff, j] at h
    simp only [swapAdjCfg, Equiv.swap_apply_of_ne_of_ne h1 h2, consBig_last]
  · refine Fin.lastCases ?_ (fun i2 => ?_) i1
    · have h1 : (Fin.last (n + 2)).castSucc ≠ j.castSucc := by intro h; simp [Fin.ext_iff, j] at h
      have h2 : (Fin.last (n + 2)).castSucc ≠ j.succ := by intro h; simp [Fin.ext_iff, j] at h
      simp only [swapAdjCfg, Equiv.swap_apply_of_ne_of_ne h1 h2, consBig_castSucc, consBig_last]
    · refine Fin.lastCases ?_ (fun i3 => ?_) i2
      · have heq : (Fin.last (n + 1)).castSucc.castSucc = j.succ := by simp [Fin.ext_iff, j]
        have hjc : j.castSucc = (Fin.last n).castSucc.castSucc.castSucc := by simp [Fin.ext_iff, j]
        simp only [swapAdjCfg, consBig_castSucc, consBig_last]
        rw [heq, Equiv.swap_apply_right, hjc]
        simp only [consBig_castSucc, consBig_last]
      · refine Fin.lastCases ?_ (fun r => ?_) i3
        · have heq : (Fin.last n).castSucc.castSucc.castSucc = j.castSucc := by simp [Fin.ext_iff, j]
          have hjs : j.succ = (Fin.last (n + 1)).castSucc.castSucc := by simp [Fin.ext_iff, j]
          simp only [swapAdjCfg, consBig_castSucc, consBig_last]
          rw [heq, Equiv.swap_apply_left, hjs]
          simp only [consBig_castSucc, consBig_last]
        · have h1 : r.castSucc.castSucc.castSucc.castSucc ≠ j.castSucc := by
            intro h; have := r.2; simp [Fin.ext_iff, j] at h; omega
          have h2 : r.castSucc.castSucc.castSucc.castSucc ≠ j.succ := by
            intro h; have := r.2; simp [Fin.ext_iff, j] at h; omega
          simp only [swapAdjCfg, Equiv.swap_apply_of_ne_of_ne h1 h2, consBig_castSucc]

/-! ### Converting `AWalk` to the `walk` predicate of `H2` -/

lemma AWalk.toWalk {n k : ℕ} {P : Fin n → Fin 4 → Prop} {s t : Config n}
    (h : AWalk P k s t) :
    ∃ f : Fin (k + 1) → Config n, f 0 = s ∧ f (Fin.last k) = t ∧
      ∀ i : Fin k, Step (f i.castSucc) (f i.succ) := by
  induction h with
  | nil => exact ⟨fun _ => _, rfl, rfl, Fin.elim0⟩
  | @cons k s' t' d hleg _ _ ih =>
    obtain ⟨f, f0, fl, fs⟩ := ih
    refine ⟨Fin.cons s' f, by simp, by simpa [← Fin.succ_last] using fl, ?_⟩
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [f0] using ⟨d, hleg, rfl⟩
    · simpa [← Fin.succ_castSucc] using fs j

/-! ### Computable base-case checker (kernel `decide`, zero extra axioms) -/

def legalList (s : List (Fin 4)) (d : ℕ) : Bool :=
  match s[d]? with
  | none => false
  | some p => (s.take d).all fun q => q != p && q != p + 1

def runMovesList {n : ℕ} (Pb : Fin n → Fin 4 → Bool) :
    List (Fin n) → List (Fin 4) → Option (List (Fin 4))
  | [], s => some s
  | d :: ds, s =>
    match s[d.1]? with
    | none => none
    | some p =>
      if legalList s d.1 && Pb d p then
        runMovesList Pb ds (s.set d.1 (p + 1))
      else none

def listToCfg {n : ℕ} (l : List (Fin 4)) (hl : l.length = n) : Config n :=
  fun i => l[i.1]'(by omega)

lemma listToCfg_nil : listToCfg [] (rfl : ([] : List (Fin 4)).length = 0) = Fin.elim0 := by
  funext i; exact Fin.elim0 i

lemma consBig_listToCfg {n : ℕ} (p : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
    consBig p (listToCfg l hl) = listToCfg (l ++ [p]) (by simp [hl]) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [listToCfg, hl]
  · have hj : j.1 < l.length := by omega
    simp [listToCfg, List.getElem_append_left hj]

lemma shiftCfg_listToCfg {n : ℕ} (δ : Fin 4) (l : List (Fin 4)) (hl : l.length = n) :
    shiftCfg δ (listToCfg l hl) = listToCfg (l.map (· + δ)) (by simp [hl]) := by
  funext i; simp [shiftCfg, listToCfg]

lemma zero_eq_listToCfg (n : ℕ) :
    (fun _ : Fin n => (0 : Fin 4)) = listToCfg (List.replicate n 0) List.length_replicate := by
  funext i; simp [listToCfg]

lemma legal_of_legalList {n : ℕ} {s : List (Fin 4)} (hs : s.length = n) (d : Fin n)
    (hok : legalList s d.1 = true) :
    Legal (listToCfg s hs) d := by
  intro j hj
  have hd : d.1 < s.length := by omega
  have hj' : j.1 < s.length := by omega
  simp only [legalList, List.getElem?_eq_getElem hd, List.all_eq_true,
    Bool.and_eq_true, bne_iff_ne] at hok
  have hmem : s[j.1]'hj' ∈ s.take d.1 := by
    rw [List.mem_iff_getElem]
    refine ⟨j.1, ?_, ?_⟩
    · simp only [List.length_take]; omega
    · simp
  exact hok _ hmem

lemma awalk_of_runMovesList {n : ℕ} {P : Fin n → Fin 4 → Prop} {Pb : Fin n → Fin 4 → Bool}
    (hPb : ∀ d p, Pb d p = true → P d p)
    (mvs : List (Fin n)) (s t : List (Fin 4)) (hs : s.length = n) (ht : t.length = n)
    (hok : runMovesList Pb mvs s = some t) :
    AWalk P mvs.length (listToCfg s hs) (listToCfg t ht) := by
  induction mvs generalizing s with
  | nil =>
    simp only [runMovesList, Option.some.injEq] at hok
    subst hok
    exact .nil
  | cons d ds ih =>
    have hd : d.1 < s.length := by omega
    simp only [runMovesList, List.getElem?_eq_getElem hd] at hok
    split_ifs at hok with hcond
    · rw [Bool.and_eq_true] at hcond
      have hleg := legal_of_legalList hs d hcond.1
      have hP := hPb d _ hcond.2
      have hlen : (s.set d.1 (s[d.1]'hd + 1)).length = n := by simp [hs]
      have hrest := ih (s.set d.1 (s[d.1]'hd + 1)) hlen hok
      have hupd : Function.update (listToCfg s hs) d (listToCfg s hs d + 1) =
          listToCfg (s.set d.1 (s[d.1]'hd + 1)) hlen := by
        funext i
        by_cases hi : i = d
        · subst hi; simp [listToCfg, List.getElem_set_self]
        · have hne : d.1 ≠ i.1 := fun h => hi (Fin.ext h.symm)
          simp [listToCfg, Function.update_of_ne hi, List.getElem_set_ne hne]
      exact .cons d hleg hP (hupd ▸ hrest)

/-! ### Standard predicates on top disks -/

def P_T23 {n : ℕ} : Fin (n + 2) → Fin 4 → Prop :=
  consP P_none (consP (fun p => p = 3 ∨ p = 0) P_any)

def P_T32 {n : ℕ} : Fin (n + 2) → Fin 4 → Prop :=
  consP (fun p => p = 3 ∨ p = 0) (consP P_none P_any)

def P_Mpre {n : ℕ} : Fin (n + 4) → Fin 4 → Prop :=
  consP P_none (consP P_none (consP P_none (consP (fun p => p = 2) P_any)))

def P_Mpost {n : ℕ} : Fin (n + 4) → Fin 4 → Prop :=
  consP (fun p => p = 1) (consP (fun p => p = 0) (consP (fun p => p = 0 ∨ p = 1) (consP P_none P_any)))

def P_M {n : ℕ} : Fin (n + 4) → Fin 4 → Prop :=
  consP (fun p => p = 1) P_any

def P_mid {n : ℕ} : Fin (n + 2) → Fin 4 → Prop :=
  consP (fun p => p = 1) (consP (fun p => p = 0) P_any)

def Pb_T23 {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) : Bool :=
  if d.1 = n + 1 then false else if d.1 = n then (p == 3 || p == 0) else true

lemma Pb_T23_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : Pb_T23 d p = true) :
    P_T23 d p := by
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · simp [Pb_T23]
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · intro h; simp [Pb_T23, P_T23] at h ⊢; exact h
    · intro _; simp [P_T23, P_any]

def Pb_Mpre {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) : Bool :=
  if d.1 ≥ n + 1 then false else if d.1 = n then (p == 2) else true

lemma Pb_Mpre_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : Pb_Mpre d p = true) :
    P_Mpre d p := by
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · simp [Pb_Mpre]
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · simp [Pb_Mpre]
    · refine Fin.lastCases ?_ (fun d3 => ?_) d2
      · simp [Pb_Mpre]
      · refine Fin.lastCases ?_ (fun d4 => ?_) d3
        · intro h; simp [Pb_Mpre, P_Mpre] at h ⊢; exact h
        · intro _; simp [P_Mpre, P_any]

def Pb_Mpost {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) : Bool :=
  if d.1 = n + 3 then (p == 1)
  else if d.1 = n + 2 then (p == 0)
  else if d.1 = n + 1 then (p == 0 || p == 1)
  else if d.1 = n then false
  else true

lemma Pb_Mpost_sound {n : ℕ} (d : Fin (n + 4)) (p : Fin 4) (h : Pb_Mpost d p = true) :
    P_Mpost d p := by
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · intro h; simp [Pb_Mpost, P_Mpost] at h ⊢; exact h
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · intro h; simp [Pb_Mpost, P_Mpost] at h ⊢; exact h
    · refine Fin.lastCases ?_ (fun d3 => ?_) d2
      · intro h; simp [Pb_Mpost, P_Mpost] at h ⊢; exact h
      · refine Fin.lastCases ?_ (fun d4 => ?_) d3
        · simp [Pb_Mpost]
        · intro _; simp [P_Mpost, P_any]

def Pb_mid {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) : Bool :=
  if d.1 = n + 1 then (p == 1) else if d.1 = n then (p == 0) else true

lemma Pb_mid_sound {n : ℕ} (d : Fin (n + 2)) (p : Fin 4) (h : Pb_mid d p = true) :
    P_mid d p := by
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · intro h; simp [Pb_mid, P_mid] at h ⊢; exact h
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · intro h; simp [Pb_mid, P_mid] at h ⊢; exact h
    · intro _; simp [P_mid, P_any]

def Pb_any {n : ℕ} (_ : Fin n) (_ : Fin 4) : Bool := true

/-! ### Base-case move lists -/

def mvs_T0_AB_2 : List (Fin 2) := [0, 0]
def mvs_T0_AB_3 : List (Fin 3) := [1, 0, 1, 0, 0]
def mvs_T0_AB_4 : List (Fin 4) := [0, 0, 2, 1, 0, 2, 1, 1]
def mvs_T4_BA_2 : List (Fin 2) := [0, 0]
def mvs_T4_BA_3 : List (Fin 3) := [0, 0, 0, 1, 1]
def mvs_T4_BA_4 : List (Fin 4) := [1, 1, 2, 0, 1, 2, 0, 0]
def mvs_M_pre_6 : List (Fin 7) := [0, 0, 2, 1, 0, 0, 3]
def mvs_M_post_6 : List (Fin 7) := [2, 0, 2, 0, 0, 6, 1, 1, 4, 0, 1, 4, 0, 0, 5]
def mvs_M_pre_7 : List (Fin 8) := [1, 1, 3, 0, 0, 2, 1, 1, 4]
def mvs_M_post_7 : List (Fin 8) :=
  [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 7, 2, 2, 5, 0, 0, 1, 2, 0, 0, 5, 1, 0, 1, 0, 0, 6]
def mvs_M_pre_8 : List (Fin 9) :=
  [0, 0, 0, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 3, 2, 0, 2, 0, 0, 5]
def mvs_M_post_8 : List (Fin 9) :=
  [1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 0, 0, 8, 1, 1, 3, 0, 1, 3, 0, 0, 6, 1, 1, 2, 0, 0, 3,
   1, 1, 6, 0, 0, 2, 1, 0, 2, 1, 1, 7]
def mvs_mid_9 : List (Fin 7) :=
  [0, 0, 3, 1, 0, 3, 1, 0, 1, 0, 0, 6, 2, 2, 4, 0, 0, 1, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5]
def mvs_W0_6 : List (Fin 6) :=
  [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 2, 2, 3, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 0, 0,
   3, 2, 0, 2, 0, 0, 4, 1, 0, 1, 0, 0, 5, 2, 0, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 0, 2, 1, 1, 5, 0,
   0, 3, 1, 0, 3, 1, 1]
def mvs_W0_7 : List (Fin 7) :=
  [0, 0, 0, 1, 1, 2, 0, 1, 2, 0, 0, 3, 0, 0, 0, 1, 2, 0, 0, 3, 1, 1, 4, 0, 0, 2, 1, 1, 3, 0, 0, 4,
   1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 0, 1, 0, 0, 3, 2, 0, 0, 1, 3, 0, 0, 2, 1, 0, 1, 0, 0, 4, 3, 0, 3,
   0, 0, 5, 1, 1, 2, 0, 1, 2, 0, 0, 6, 1, 1, 3, 0, 1, 3, 0, 0, 4, 1, 1, 2, 0, 1, 2, 0, 0, 5, 1, 1,
   3, 0, 0, 2, 1, 0, 0, 3, 2, 0, 2, 0, 0, 6, 1, 1, 4, 0, 0, 2, 1, 0, 0, 4, 2, 0, 2, 0, 0]

/-! ### Helper for matching concrete finite configs with `List (Fin 4)` -/

lemma listToCfg_eq_of_eq {n : ℕ} {l₁ l₂ : List (Fin 4)} {h₁ : l₁.length = n} {h₂ : l₂.length = n}
    (heq : l₁ = l₂) : listToCfg l₁ h₁ = listToCfg l₂ h₂ := by
  subst heq; rfl

/-! ### 1. Core `-1 mod 4` transitions `T0_AB`, `T0_BA`, `T4_AB`, `T4_BA` -/

def T0_AB_Spec : ℕ → Prop
  | 0 => AWalk P_any (lenT23 0) (alt0 0) (shiftCfg 3 (B0 0))
  | 1 => AWalk P_any (lenT23 1) (alt0 1) (shiftCfg 3 (B0 1))
  | k + 2 => AWalk P_T23 (lenT23 (k + 2)) (alt0 (k + 2)) (shiftCfg 3 (B0 (k + 2)))

def T4_BA_Spec : ℕ → Prop
  | 0 => AWalk P_any (lenT23 0) (B4 0) (shiftCfg 3 (alt4 0))
  | 1 => AWalk P_any (lenT23 1) (B4 1) (shiftCfg 3 (alt4 1))
  | k + 2 => AWalk P_T23 (lenT23 (k + 2)) (B4 (k + 2)) (shiftCfg 3 (alt4 (k + 2)))

lemma T0_BA_of_AB {k : ℕ} (h : T0_AB_Spec (k + 2)) :
    AWalk P_T32 (lenT32 (k + 2)) (B0 (k + 2)) (shiftCfg 3 (alt0 (k + 2))) := by
  have h1 : AWalk P_T23 (lenT23 (k + 2))
      (consBig 2 (consBig 3 (alt0 k))) (consBig 2 (consBig 1 (shiftCfg 3 (alt0 k)))) := by
    simpa [T0_AB_Spec, alt0, B0, shiftCfg_consBig] using h
  have hsw := AWalk.swapTop01 (p0 := 2) (by intro p hp; rcases hp with rfl | rfl <;> decide) h1
  have hlen : lenT23 (k + 2) = lenT32 (k + 2) := by
    rw [lenT23_ge2 (by omega), lenT32_ge2 (by omega)]
  have hend : consBig 1 (consBig 2 (shiftCfg 3 (alt0 k))) = shiftCfg 3 (alt0 (k + 2)) := by
    simp [alt0, shiftCfg_consBig]
  exact hlen ▸ hend ▸ hsw

lemma T4_AB_of_BA {k : ℕ} (h : T4_BA_Spec (k + 2)) :
    AWalk P_T32 (lenT32 (k + 2)) (alt4 (k + 2)) (shiftCfg 3 (B4 (k + 2))) := by
  have h1 : AWalk P_T23 (lenT23 (k + 2))
      (consBig 2 (consBig 3 (alt4 k))) (consBig 2 (consBig 1 (shiftCfg 3 (alt4 k)))) := by
    simpa [T4_BA_Spec, B4, alt4, shiftCfg_consBig] using h
  have hsw := AWalk.swapTop01 (p0 := 2) (by intro p hp; rcases hp with rfl | rfl <;> decide) h1
  have hlen : lenT23 (k + 2) = lenT32 (k + 2) := by
    rw [lenT23_ge2 (by omega), lenT32_ge2 (by omega)]
  have hend : consBig 1 (consBig 2 (shiftCfg 3 (alt4 k))) = shiftCfg 3 (B4 (k + 2)) := by
    simp [B4, shiftCfg_consBig]
  exact hlen ▸ hend ▸ hsw

lemma T0_AB_any {k : ℕ} (h : T0_AB_Spec k) :
    AWalk P_any (lenT23 k) (alt0 k) (shiftCfg 3 (B0 k)) := by
  cases k with
  | zero => exact h
  | succ k =>
    cases k with
    | zero => exact h
    | succ k => exact h.mono (fun _ _ _ => trivial)

lemma T4_BA_any {k : ℕ} (h : T4_BA_Spec k) :
    AWalk P_any (lenT23 k) (B4 k) (shiftCfg 3 (alt4 k)) := by
  cases k with
  | zero => exact h
  | succ k =>
    cases k with
    | zero => exact h
    | succ k => exact h.mono (fun _ _ _ => trivial)

lemma T0_BA_any : ∀ {k : ℕ}, T0_AB_Spec k →
    AWalk P_any (lenT32 k) (B0 k) (shiftCfg 3 (alt0 k))
  | 0, _ => by
    have : B0 0 = shiftCfg 3 (alt0 0) := by funext i; exact Fin.elim0 i
    simpa [lenT32, tSeq, this] using (AWalk.nil (P := P_any))
  | 1, _ => by
    have h1 := AWalk.step0 (n := 0) 3 Fin.elim0 (fun i => Fin.elim0 i)
    have h2 := AWalk.step0 (n := 0) 0 Fin.elim0 (fun i => Fin.elim0 i)
    have h12 := (h1.mono (fun _ _ _ => trivial)).trans (h2.mono (fun _ _ _ => trivial))
    have hend : consBig (1 : Fin 4) Fin.elim0 = shiftCfg 3 (alt0 1) := by
      funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i; decide
    simpa [B0, lenT32, hend] using h12
  | k + 2, h => (T0_BA_of_AB h).mono (fun _ _ _ => trivial)

lemma T4_AB_any : ∀ {k : ℕ}, T4_BA_Spec k →
    AWalk P_any (lenT32 k) (alt4 k) (shiftCfg 3 (B4 k))
  | 0, _ => by
    have : alt4 0 = shiftCfg 3 (B4 0) := by funext i; exact Fin.elim0 i
    simpa [lenT32, tSeq, this] using (AWalk.nil (P := P_any))
  | 1, _ => by
    have h1 := AWalk.step0 (n := 0) 3 Fin.elim0 (fun i => Fin.elim0 i)
    have h2 := AWalk.step0 (n := 0) 0 Fin.elim0 (fun i => Fin.elim0 i)
    have h12 := (h1.mono (fun _ _ _ => trivial)).trans (h2.mono (fun _ _ _ => trivial))
    have hend : consBig (1 : Fin 4) Fin.elim0 = shiftCfg 3 (B4 1) := by
      funext i; refine Fin.lastCases ?_ (fun j => Fin.elim0 j) i; decide
    simpa [alt4, lenT32, hend] using h12
  | k + 2, h => (T4_AB_of_BA h).mono (fun _ _ _ => trivial)

/-! Helpers for weakening `addTop` chains into `P_T23` -/

lemma P_addTop2_to_T23 {n : ℕ} {P : Fin n → Fin 4 → Prop} :
    ∀ d p, consP P_none (consP P_none P) d p → P_T23 d p := by
  intro d p h
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · simp [P_none]
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · simp [P_none]
    · intro _; simp [P_T23, P_any]

lemma P_step1_to_T23 {n : ℕ} {p0 : Fin 4} (hp0 : p0 = 3 ∨ p0 = 0) :
    ∀ d p, consP P_none (consP (fun q => q = p0) (P_none_all (n := n))) d p → P_T23 d p := by
  intro d p h
  refine Fin.lastCases ?_ (fun d1 => ?_) d h
  · simp [P_none]
  · refine Fin.lastCases ?_ (fun d2 => ?_) d1
    · intro hq; simp [P_T23] at hq ⊢; subst hq; exact hp0
    · simp [P_none_all]

lemma build_T : ∀ k, T0_AB_Spec k ∧ T4_BA_Spec k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 =>
      constructor
      · have : alt0 0 = shiftCfg 3 (B0 0) := by funext i; exact Fin.elim0 i
        simpa [T0_AB_Spec, lenT23, tSeq, this] using (AWalk.nil (P := P_any))
      · have : B4 0 = shiftCfg 3 (alt4 0) := by funext i; exact Fin.elim0 i
        simpa [T4_BA_Spec, lenT23, tSeq, this] using (AWalk.nil (P := P_any))
    | 1 =>
      constructor
      · have : alt0 1 = shiftCfg 3 (B0 1) := by
          funext i; refine Fin.lastCases (by decide) (fun j => Fin.elim0 j) i
        simpa [T0_AB_Spec, lenT23, this] using (AWalk.nil (P := P_any))
      · have : B4 1 = shiftCfg 3 (alt4 1) := by
          funext i; refine Fin.lastCases (by decide) (fun j => Fin.elim0 j) i
        simpa [T4_BA_Spec, lenT23, this] using (AWalk.nil (P := P_any))
    | 2 =>
      constructor
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T0_AB_2 [3, 2] [1, 2] rfl rfl (by decide)
        have h1 : alt0 2 = listToCfg [3, 2] rfl := by
          simp only [alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (B0 2) = listToCfg [1, 2] rfl := by
          simp only [B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T0_AB_Spec]; rw [h1, h2]; exact hw
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T4_BA_2 [3, 2] [1, 2] rfl rfl (by decide)
        have h1 : B4 2 = listToCfg [3, 2] rfl := by
          simp only [B4, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (alt4 2) = listToCfg [1, 2] rfl := by
          simp only [alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T4_BA_Spec]; rw [h1, h2]; exact hw
    | 3 =>
      constructor
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T0_AB_3 [2, 3, 2] [1, 1, 2] rfl rfl (by decide)
        have h1 : alt0 3 = listToCfg [2, 3, 2] rfl := by
          simp only [alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (B0 3) = listToCfg [1, 1, 2] rfl := by
          simp only [B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T0_AB_Spec]; rw [h1, h2]; exact hw
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T4_BA_3 [3, 3, 2] [2, 1, 2] rfl rfl (by decide)
        have h1 : B4 3 = listToCfg [3, 3, 2] rfl := by
          simp only [B4, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (alt4 3) = listToCfg [2, 1, 2] rfl := by
          simp only [alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T4_BA_Spec]; rw [h1, h2]; exact hw
    | 4 =>
      constructor
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T0_AB_4 [3, 2, 3, 2] [2, 1, 1, 2] rfl rfl (by decide)
        have h1 : alt0 4 = listToCfg [3, 2, 3, 2] rfl := by
          simp only [alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (B0 4) = listToCfg [2, 1, 1, 2] rfl := by
          simp only [B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T0_AB_Spec]; rw [h1, h2]; exact hw
      · have hw := awalk_of_runMovesList Pb_T23_sound mvs_T4_BA_4 [2, 3, 3, 2] [1, 2, 1, 2] rfl rfl (by decide)
        have h1 : B4 4 = listToCfg [2, 3, 3, 2] rfl := by
          simp only [B4, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        have h2 : shiftCfg 3 (alt4 4) = listToCfg [1, 2, 1, 2] rfl := by
          simp only [alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
        dsimp only [T4_BA_Spec]; rw [h1, h2]; exact hw
    | m + 5 =>
      have h0_1 := T0_AB_any (ih (m + 1) (by omega)).1
      have h0b_1 := T0_BA_any (ih (m + 1) (by omega)).1
      have h4_1 := T4_AB_any (ih (m + 1) (by omega)).2
      have h4b_1 := T4_BA_any (ih (m + 1) (by omega)).2
      have h0_2 := T0_AB_any (ih (m + 2) (by omega)).1
      have h0b_2 := T0_BA_any (ih (m + 2) (by omega)).1
      have h4_2 := T4_AB_any (ih (m + 2) (by omega)).2
      have h4b_2 := T4_BA_any (ih (m + 2) (by omega)).2
      have h0b_3 := T0_BA_any (ih (m + 3) (by omega)).1
      have h4_3 := T4_AB_any (ih (m + 3) (by omega)).2
      constructor
      · -- T0_AB (m + 5): 2 3 2 | alt4 (m + 2) → 2 1 | shift 3 (alt0 (m + 3))
        have s1 : AWalk P_T23 (lenT32 (m + 2))
            (consBig 2 (consBig 3 (consBig 2 (alt4 (m + 2)))))
            (consBig 2 (consBig 3 (consBig 2 (shiftCfg 3 (B4 (m + 2)))))) :=
          ((h4_2.addTop 2).addTop 3).addTop 2 |>.mono P_addTop2_to_T23
        have s2 : AWalk P_T23 1
            (consBig 2 (consBig 3 (consBig 2 (shiftCfg 3 (B4 (m + 2))))))
            (consBig 2 (consBig 0 (consBig 2 (shiftCfg 3 (B4 (m + 2)))))) :=
          ((AWalk.step0 3 _ (clear_consBig (by decide)
              (clear_of_in (shiftCfg_in (B4_in23 _) 3) (by decide) (by decide)))).addTop 2).mono
            (P_step1_to_T23 (Or.inl rfl))
        have s3 : AWalk P_T23 (lenT23 (m + 2))
            (consBig 2 (consBig 0 (consBig 2 (shiftCfg 3 (B4 (m + 2))))))
            (consBig 2 (consBig 0 (consBig 2 (shiftCfg 2 (alt4 (m + 2)))))) := by
          have w := ((h4b_2.shift 3).addTop 2).addTop 0 |>.addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg] using w
        have s4 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 2 (shiftCfg 2 (alt4 (m + 2))))))
            (consBig 2 (consBig 0 (consBig 3 (shiftCfg 2 (alt4 (m + 2)))))) :=
          (((AWalk.step0 2 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 2) (by decide) (by decide))).addTop 0).addTop 2).mono
            P_addTop2_to_T23
        have eq45 : shiftCfg 2 (alt4 (m + 2)) = consBig 1 (shiftCfg 2 (alt0 (m + 1))) := by
          rw [alt4_succ, shiftCfg_consBig]; rfl
        have s5 : AWalk P_T23 (lenT23 (m + 1))
            (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 2 (alt0 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 1 (B0 (m + 1))))))) := by
          have w := ((((h0_1.shift 2).addTop 1).addTop 3).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg] using w
        have s6 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 1 (B0 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 3 (consBig 2 (shiftCfg 1 (B0 (m + 1))))))) :=
          ((((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (B0_in23 _) 1) (by decide) (by decide))).addTop 3).addTop 0).addTop 2).mono
            P_addTop2_to_T23
        have s7 : AWalk P_T23 (lenT32 (m + 1))
            (consBig 2 (consBig 0 (consBig 3 (consBig 2 (shiftCfg 1 (B0 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 3 (consBig 2 (alt0 (m + 1)))))) := by
          have w := ((((h0b_1.shift 1).addTop 2).addTop 3).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
        have s8 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 3 (consBig 2 (alt0 (m + 1))))))
            (consBig 2 (consBig 1 (consBig 3 (consBig 2 (alt0 (m + 1)))))) :=
          ((AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide)
              (clear_of_in (alt0_in23 _) (by decide) (by decide))))).addTop 2).mono
            (P_step1_to_T23 (Or.inr rfl))
        have s9 : AWalk P_T23 (lenT32 (m + 3))
            (consBig 2 (consBig 1 (B0 (m + 3))))
            (consBig 2 (consBig 1 (shiftCfg 3 (alt0 (m + 3))))) :=
          ((h0b_3.addTop 1).addTop 2).mono P_addTop2_to_T23
        have hall := (((((((s1.trans s2).trans s3).trans s4).trans (eq45 ▸ s5)).trans s6).trans s7).trans s8).trans s9
        have hlen :
            lenT32 (m + 2) + 1 + lenT23 (m + 2) + 1 + lenT23 (m + 1) + 1 + lenT32 (m + 1) + 1 + lenT32 (m + 3) =
            lenT23 (m + 5) := by
          have p1 := lenT_pair_sum (m + 1)
          have p2 := lenT_pair_sum' (m + 2)
          rw [lenT32_ge2 (k := m + 3) (by omega), lenT23_ge2 (k := m + 5) (by omega)]
          have hp := tSeq_pos (m + 3)
          have hrec := tSeq_rec m
          omega
        have hstart : consBig 2 (consBig 3 (consBig 2 (alt4 (m + 2)))) = alt0 (m + 5) := by
          show consBig 2 (consBig 3 (consBig 2 (alt4 (m + 2)))) = consBig 2 (consBig 3 (alt0 (m + 3)))
          rw [alt0_succ]
        have hend : consBig 2 (consBig 1 (shiftCfg 3 (alt0 (m + 3)))) = shiftCfg 3 (B0 (m + 5)) := by
          simp [B0, shiftCfg_consBig]
        dsimp only [T0_AB_Spec]
        exact hstart ▸ hend ▸ hall.castLen hlen
      · -- T4_BA (m + 5): 2 3 | alt4 (m + 3) → 2 1 | shift 3 (alt4 (m + 3))
        have s1 : AWalk P_T23 (lenT32 (m + 3))
            (consBig 2 (consBig 3 (alt4 (m + 3))))
            (consBig 2 (consBig 3 (shiftCfg 3 (B4 (m + 3))))) :=
          ((h4_3.addTop 3).addTop 2).mono P_addTop2_to_T23
        have s2 : AWalk P_T23 1
            (consBig 2 (consBig 3 (shiftCfg 3 (B4 (m + 3)))))
            (consBig 2 (consBig 0 (shiftCfg 3 (B4 (m + 3))))) :=
          ((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (B4_in23 _) 3) (by decide) (by decide))).addTop 2).mono
            (P_step1_to_T23 (Or.inl rfl))
        have eq23 : shiftCfg 3 (B4 (m + 3)) = consBig 1 (consBig 2 (shiftCfg 3 (alt4 (m + 1)))) := by
          simp [B4, shiftCfg_consBig]
        have s3 : AWalk P_T23 (lenT32 (m + 1))
            (consBig 2 (consBig 0 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 1 (consBig 2 (shiftCfg 2 (B4 (m + 1))))))) := by
          have w := ((((h4_1.shift 3).addTop 2).addTop 1).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg] using w
        have s4 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 1 (consBig 2 (shiftCfg 2 (B4 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 1 (consBig 3 (shiftCfg 2 (B4 (m + 1))))))) :=
          ((((AWalk.step0 2 _ (clear_of_in (shiftCfg_in (B4_in23 _) 2) (by decide) (by decide))).addTop 1).addTop 0).addTop 2).mono
            P_addTop2_to_T23
        have s5 : AWalk P_T23 (lenT23 (m + 1))
            (consBig 2 (consBig 0 (consBig 1 (consBig 3 (shiftCfg 2 (B4 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 1 (consBig 3 (shiftCfg 1 (alt4 (m + 1))))))) := by
          have w := ((((h4b_1.shift 2).addTop 3).addTop 1).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg] using w
        have s6 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 1 (consBig 3 (shiftCfg 1 (alt4 (m + 1)))))))
            (consBig 2 (consBig 0 (consBig 2 (consBig 3 (shiftCfg 1 (alt4 (m + 1))))))) :=
          (((AWalk.step0 1 _ (clear_consBig (by decide)
              (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide)))).addTop 0).addTop 2).mono
            P_addTop2_to_T23
        have eq67 : consBig 3 (shiftCfg 1 (alt4 (m + 1))) = shiftCfg 1 (alt0 (m + 2)) := by
          rw [alt0_succ, shiftCfg_consBig]; rfl
        have s7 : AWalk P_T23 (lenT23 (m + 2))
            (consBig 2 (consBig 0 (consBig 2 (shiftCfg 1 (alt0 (m + 2))))))
            (consBig 2 (consBig 0 (consBig 2 (B0 (m + 2))))) := by
          have w := (((h0_2.shift 1).addTop 2).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
          simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
        have s8 : AWalk P_T23 1
            (consBig 2 (consBig 0 (consBig 2 (B0 (m + 2)))))
            (consBig 2 (consBig 1 (consBig 2 (B0 (m + 2))))) :=
          ((AWalk.step0 0 _ (clear_consBig (by decide)
              (clear_of_in (B0_in23 _) (by decide) (by decide)))).addTop 2).mono
            (P_step1_to_T23 (Or.inr rfl))
        have s9 : AWalk P_T23 (lenT32 (m + 2))
            (consBig 2 (consBig 1 (consBig 2 (B0 (m + 2)))))
            (consBig 2 (consBig 1 (consBig 2 (shiftCfg 3 (alt0 (m + 2)))))) :=
          (((h0b_2.addTop 2).addTop 1).addTop 2).mono P_addTop2_to_T23
        have hall := (((((((s1.trans s2).trans (eq23 ▸ s3)).trans s4).trans s5).trans s6).trans (eq67 ▸ s7)).trans s8).trans s9
        have hlen :
            lenT32 (m + 3) + 1 + lenT32 (m + 1) + 1 + lenT23 (m + 1) + 1 + lenT23 (m + 2) + 1 + lenT32 (m + 2) =
            lenT23 (m + 5) := by
          have p1 := lenT_pair_sum' (m + 1)
          have p2 := lenT_pair_sum (m + 2)
          rw [lenT32_ge2 (k := m + 3) (by omega), lenT23_ge2 (k := m + 5) (by omega)]
          have hp := tSeq_pos (m + 3)
          have hrec := tSeq_rec m
          omega
        have hstart : consBig 2 (consBig 3 (alt4 (m + 3))) = B4 (m + 5) := rfl
        have hend : consBig 2 (consBig 1 (consBig 2 (shiftCfg 3 (alt0 (m + 2))))) =
            shiftCfg 3 (alt4 (m + 5)) := by
          rw [alt4, alt4_succ, shiftCfg_consBig, shiftCfg_consBig, shiftCfg_consBig]; rfl
        dsimp only [T4_BA_Spec]
        exact hstart ▸ hend ▸ hall.castLen hlen

/-! Export clean wrappers for `T0_AB`, `T0_BA`, `T4_AB`, `T4_BA`, and `T_del4` -/

lemma walk_T0_AB (k : ℕ) : AWalk P_any (lenT23 k) (alt0 k) (shiftCfg 3 (B0 k)) :=
  T0_AB_any (build_T k).1

lemma walk_T0_BA (k : ℕ) : AWalk P_any (lenT32 k) (B0 k) (shiftCfg 3 (alt0 k)) :=
  T0_BA_any (build_T k).1

lemma walk_T4_BA (k : ℕ) : AWalk P_any (lenT23 k) (B4 k) (shiftCfg 3 (alt4 k)) :=
  T4_BA_any (build_T k).2

lemma walk_T4_AB (k : ℕ) : AWalk P_any (lenT32 k) (alt4 k) (shiftCfg 3 (B4 k)) :=
  T4_AB_any (build_T k).2

lemma walk_T0_AB_P (k : ℕ) :
    AWalk P_T23 (tSeq (k + 2) - 1) (alt0 (k + 2)) (shiftCfg 3 (B0 (k + 2))) := by
  simpa [T0_AB_Spec, lenT23_ge2 (show 2 ≤ k + 2 by omega)] using (build_T (k + 2)).1

lemma walk_T0_BA_P (k : ℕ) :
    AWalk P_T32 (tSeq (k + 2) - 1) (B0 (k + 2)) (shiftCfg 3 (alt0 (k + 2))) := by
  simpa [lenT32_ge2 (show 2 ≤ k + 2 by omega)] using T0_BA_of_AB (build_T (k + 2)).1

lemma walk_T4_AB_P (k : ℕ) :
    AWalk P_T32 (tSeq (k + 2) - 1) (alt4 (k + 2)) (shiftCfg 3 (B4 (k + 2))) := by
  simpa [lenT32_ge2 (show 2 ≤ k + 2 by omega)] using T4_AB_of_BA (build_T (k + 2)).2

lemma walk_T_del4 (k : ℕ) :
    AWalk P_any (tSeq (k + 2) - 1) (consBig 3 (alt4 k)) (shiftCfg 3 (consBig 2 (alt4 k))) := by
  have h1 : AWalk P_T32 (tSeq (k + 2) - 1)
      (consBig 3 (consBig 2 (alt4 k))) (consBig 1 (consBig 2 (shiftCfg 3 (alt4 k)))) := by
    simpa [alt4, B4, shiftCfg_consBig] using walk_T4_AB_P k
  have hd := AWalk.dropAt1 h1
  have hend : consBig 1 (shiftCfg 3 (alt4 k)) = shiftCfg 3 (consBig 2 (alt4 k)) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hd.mono (fun _ _ _ => trivial)

/-! ### 2. `B`-tail shifts `TB4_23`, `TB4_32`, `TB0_23`, `TB0_32`, `T_del_B0` -/

lemma walk_TB4_23 (m : ℕ) :
    AWalk P_T23 (tSeq (m + 4) - 1)
      (consBig 2 (consBig 3 (B4 (m + 2))))
      (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 2))))) := by
  cases m with
  | zero =>
    have h4 := walk_T0_AB_P 2
    have hstart : alt0 4 = consBig 2 (consBig 3 (B4 2)) := by
      simp only [alt0, B4, alt4]
    have hend : shiftCfg 3 (B0 4) = shiftCfg 3 (consBig 3 (consBig 2 (B4 2))) := by
      simp only [B0, alt0, B4, alt4]
    rwa [hstart, hend] at h4
  | succ r =>
    -- n = r + 5: consBig 2 (consBig 3 (B4 (r + 3))) → consBig 2 (consBig 1 (shiftCfg 3 (B4 (r + 3))))
    have s1 : AWalk P_T23 (lenT23 (r + 3))
        (consBig 2 (consBig 3 (B4 (r + 3))))
        (consBig 2 (consBig 3 (shiftCfg 3 (alt4 (r + 3))))) :=
      (((walk_T4_BA (r + 3)).addTop 3).addTop 2).mono P_addTop2_to_T23
    have s2 : AWalk P_T23 1
        (consBig 2 (consBig 3 (shiftCfg 3 (alt4 (r + 3)))))
        (consBig 2 (consBig 0 (shiftCfg 3 (alt4 (r + 3))))) :=
      ((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 3) (by decide) (by decide))).addTop 2).mono
        (P_step1_to_T23 (Or.inl rfl))
    have eq23 : shiftCfg 3 (alt4 (r + 3)) = consBig 2 (consBig 1 (shiftCfg 3 (alt4 (r + 1)))) := by
      simp [alt4, shiftCfg_consBig]
    have s3 : AWalk P_T23 (lenT32 (r + 1))
        (consBig 2 (consBig 0 (consBig 2 (consBig 1 (shiftCfg 3 (alt4 (r + 1)))))))
        (consBig 2 (consBig 0 (consBig 2 (consBig 1 (shiftCfg 2 (B4 (r + 1))))))) := by
      have w := (((((walk_T4_AB (r + 1)).shift 3).addTop 1).addTop 2).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
      simpa [shiftCfg_shiftCfg] using w
    have s4 : AWalk P_T23 1
        (consBig 2 (consBig 0 (consBig 2 (consBig 1 (shiftCfg 2 (B4 (r + 1)))))))
        (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 2 (B4 (r + 1))))))) :=
      (((AWalk.step0 2 _ (clear_consBig (by decide)
          (clear_of_in (shiftCfg_in (B4_in23 _) 2) (by decide) (by decide)))).addTop 0).addTop 2).mono
        P_addTop2_to_T23
    have s5 : AWalk P_T23 (lenT23 (r + 1))
        (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 2 (B4 (r + 1)))))))
        (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 1 (alt4 (r + 1))))))) := by
      have w := (((((walk_T4_BA (r + 1)).shift 2).addTop 1).addTop 3).addTop 0).addTop 2 |>.mono P_addTop2_to_T23
      simpa [shiftCfg_shiftCfg] using w
    have s6 : AWalk P_T23 1
        (consBig 2 (consBig 0 (consBig 3 (consBig 1 (shiftCfg 1 (alt4 (r + 1)))))))
        (consBig 2 (consBig 0 (consBig 3 (consBig 2 (shiftCfg 1 (alt4 (r + 1))))))) :=
      ((((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide))).addTop 3).addTop 0).addTop 2).mono
        P_addTop2_to_T23
    -- Step 7: T0_AB (r + 2) [rel 1] on (consBig 3 (shiftCfg 1 (alt4 (r + 1)))) with frozen 2 inserted at pos 1!
    have s7 : AWalk P_T23 (tSeq (r + 2) - 1)
        (consBig 2 (consBig 0 (consBig 3 (consBig 2 (shiftCfg 1 (alt4 (r + 1)))))))
        (consBig 2 (consBig 0 (consBig 3 (consBig 2 (consBig 2 (alt0 r)))))) := by
      have w0 : AWalk (consP P_none P_any) (tSeq (r + 2) - 1)
          (consBig 3 (shiftCfg 1 (alt4 (r + 1))))
          (consBig 3 (consBig 2 (alt0 r))) := by
        have h := (walk_T0_AB_P r).shift 1
        have hstart : shiftCfg 1 (alt0 (r + 2)) = consBig 3 (shiftCfg 1 (alt4 (r + 1))) := by
          rw [alt0_succ, shiftCfg_consBig]; rfl
        have hend : shiftCfg 1 (shiftCfg 3 (B0 (r + 2))) = consBig 3 (consBig 2 (alt0 r)) := by
          simp [shiftCfg_shiftCfg, shiftCfg_zero, B0]
        rw [hstart, hend] at h
        exact h.mono (fun d p hp => by
          refine Fin.lastCases ?_ (fun _ _ => by simp [P_any]) d hp
          simp [P_T23, P_none])
      have w1 := AWalk.insertAt1 (p1 := 2) (by intro p hp; exact hp.elim) w0
      exact ((w1.addTop 0).addTop 2).mono P_addTop2_to_T23
    have s8 : AWalk P_T23 1
        (consBig 2 (consBig 0 (consBig 3 (consBig 2 (consBig 2 (alt0 r))))))
        (consBig 2 (consBig 1 (consBig 3 (consBig 2 (consBig 2 (alt0 r)))))) :=
      ((AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
          (clear_of_in (alt0_in23 _) (by decide) (by decide)))))).addTop 2).mono
        (P_step1_to_T23 (Or.inr rfl))
    -- Step 9: T0_BA (r + 2) [rel 0] on (consBig 3 (consBig 2 (alt0 r))) with frozen 2 inserted at pos 1!
    have s9 : AWalk P_T23 (tSeq (r + 2) - 1)
        (consBig 2 (consBig 1 (consBig 3 (consBig 2 (consBig 2 (alt0 r))))))
        (consBig 2 (consBig 1 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 (r + 1))))))) := by
      have w0 : AWalk (consP (fun p => p = 3 ∨ p = 0) P_any) (tSeq (r + 2) - 1)
          (consBig 3 (consBig 2 (alt0 r)))
          (consBig 1 (shiftCfg 3 (alt4 (r + 1)))) := by
        have h := walk_T0_BA_P r
        have hend : shiftCfg 3 (alt0 (r + 2)) = consBig 1 (shiftCfg 3 (alt4 (r + 1))) := by
          rw [alt0_succ, shiftCfg_consBig]; rfl
        rw [B0, hend] at h
        exact h.mono (fun d p hp => by
          refine Fin.lastCases ?_ (fun _ _ => by simp [P_any]) d hp
          simp [P_T32])
      have w1 := AWalk.insertAt1 (p1 := 2)
        (by intro p hp; rcases hp with rfl | rfl <;> decide) w0
      exact ((w1.addTop 1).addTop 2).mono P_addTop2_to_T23
    have hall := (((((((s1.trans s2).trans (eq23 ▸ s3)).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9
    have hlen :
        lenT23 (r + 3) + 1 + lenT32 (r + 1) + 1 + lenT23 (r + 1) + 1 + (tSeq (r + 2) - 1) + 1 + (tSeq (r + 2) - 1) =
        tSeq (r + 5) - 1 := by
      have p1 := lenT_pair_sum' (r + 1)
      rw [lenT23_ge2 (k := r + 3) (by omega)]
      have hp2 := tSeq_pos (r + 2)
      have hp3 := tSeq_pos (r + 3)
      have hrec := tSeq_rec r
      omega
    have hend : consBig 2 (consBig 1 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 (r + 1)))))) =
        shiftCfg 3 (consBig 3 (consBig 2 (B4 (r + 3)))) := by
      simp [B4, shiftCfg_consBig]
    exact hend ▸ hall.castLen hlen

lemma walk_TB4_32 (m : ℕ) :
    AWalk P_T32 (tSeq (m + 4) - 1)
      (consBig 3 (consBig 2 (B4 (m + 2))))
      (shiftCfg 3 (consBig 2 (consBig 3 (B4 (m + 2))))) := by
  have h := walk_TB4_23 m
  have h1 : AWalk P_T23 (tSeq (m + 4) - 1)
      (consBig 2 (consBig 3 (B4 (m + 2))))
      (consBig 2 (consBig 1 (shiftCfg 3 (B4 (m + 2))))) := by
    simpa [shiftCfg_consBig] using h
  have hsw := AWalk.swapTop01 (p0 := 2) (by intro p hp; rcases hp with rfl | rfl <;> decide) h1
  have hend : consBig 1 (consBig 2 (shiftCfg 3 (B4 (m + 2)))) =
      shiftCfg 3 (consBig 2 (consBig 3 (B4 (m + 2)))) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hsw

lemma walk_TB0_23 (m : ℕ) :
    AWalk P_T23 (tSeq (m + 4) - 1)
      (consBig 2 (consBig 3 (B0 (m + 2))))
      (shiftCfg 3 (consBig 3 (consBig 2 (B0 (m + 2))))) := by
  have h := ((walk_TB4_23 m).revReflect).shift 3
  have hstart : shiftCfg 3 (reflCfg (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 2)))))) =
      consBig 2 (consBig 3 (B0 (m + 2))) := by
    simp [reflCfg_shiftCfg, shiftCfg_shiftCfg, reflCfg_consBig, reflCfg_B4,
        shiftCfg_consBig, shiftCfg_zero]
  have hend : shiftCfg 3 (reflCfg (consBig 2 (consBig 3 (B4 (m + 2))))) =
      shiftCfg 3 (consBig 3 (consBig 2 (B0 (m + 2)))) := by
    rw [reflCfg_consBig, reflCfg_consBig, reflCfg_B4]; rfl
  rw [hstart, hend] at h
  exact h.mono (fun d p hp => by
    refine Fin.lastCases ?_ (fun d1 => ?_) d hp
    · simp [P_T23, P_none]
    · refine Fin.lastCases ?_ (fun d2 => ?_) d1
      · intro hp; simp only [P_T23, consP_castSucc, consP_last] at hp ⊢
        rcases hp with h1 | h1
        · right; apply_fun (fun z : Fin 4 => 3 - z) at h1
          have : 3 - -(p - 3) = p := by abel
          rw [this] at h1; simpa using h1
        · left; apply_fun (fun z : Fin 4 => 3 - z) at h1
          have : 3 - -(p - 3) = p := by abel
          rw [this] at h1; simpa using h1
      · intro _; simp [P_T23, P_any])

lemma walk_TB0_32 (m : ℕ) :
    AWalk P_T32 (tSeq (m + 4) - 1)
      (consBig 3 (consBig 2 (B0 (m + 2))))
      (shiftCfg 3 (consBig 2 (consBig 3 (B0 (m + 2))))) := by
  have h1 : AWalk P_T23 (tSeq (m + 4) - 1)
      (consBig 2 (consBig 3 (B0 (m + 2))))
      (consBig 2 (consBig 1 (shiftCfg 3 (B0 (m + 2))))) := by
    simpa [shiftCfg_consBig] using walk_TB0_23 m
  have hsw := AWalk.swapTop01 (p0 := 2) (by intro p hp; rcases hp with rfl | rfl <;> decide) h1
  have hend : consBig 1 (consBig 2 (shiftCfg 3 (B0 (m + 2)))) =
      shiftCfg 3 (consBig 2 (consBig 3 (B0 (m + 2)))) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hsw

lemma walk_T_del_B0 (m : ℕ) :
    AWalk P_any (tSeq (m + 4) - 1)
      (consBig 3 (B0 (m + 2))) (shiftCfg 3 (consBig 2 (B0 (m + 2)))) := by
  have h1 : AWalk P_T32 (tSeq (m + 4) - 1)
      (consBig 3 (consBig 2 (B0 (m + 2))))
      (consBig 1 (consBig 2 (shiftCfg 3 (B0 (m + 2))))) := by
    simpa [shiftCfg_consBig] using walk_TB0_32 m
  have hd := AWalk.dropAt1 h1
  have hend : consBig 1 (shiftCfg 3 (B0 (m + 2))) = shiftCfg 3 (consBig 2 (B0 (m + 2))) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hd.mono (fun _ _ _ => trivial)

/-! ### 3. `+1 mod 4` shifts `P0_AB`, `P0_BA`, `P4_AB` -/

lemma walk_P0_AB (m : ℕ) :
    AWalk P_any (3 * tSeq (m + 2) - 1)
      (alt0 (m + 4)) (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 2))))) := by
  have s1 : AWalk P_any (lenT23 (m + 2))
      (consBig 2 (consBig 3 (alt0 (m + 2))))
      (consBig 2 (consBig 3 (shiftCfg 3 (B0 (m + 2))))) :=
    (((walk_T0_AB (m + 2)).addTop 3).addTop 2).mono (fun _ _ _ => trivial)
  have s2 : AWalk P_any 1
      (consBig 2 (consBig 3 (shiftCfg 3 (B0 (m + 2)))))
      (consBig 2 (consBig 0 (shiftCfg 3 (B0 (m + 2))))) :=
    ((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (B0_in23 _) 3) (by decide) (by decide))).addTop 2).mono
      (fun _ _ _ => trivial)
  have s3 : AWalk P_any (lenT32 (m + 2))
      (consBig 2 (consBig 0 (shiftCfg 3 (B0 (m + 2)))))
      (consBig 2 (consBig 0 (shiftCfg 2 (alt0 (m + 2))))) := by
    have w := ((((walk_T0_BA (m + 2)).shift 3).addTop 0).addTop 2).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s4 : AWalk P_any 1
      (consBig 2 (consBig 0 (shiftCfg 2 (alt0 (m + 2)))))
      (consBig 3 (consBig 0 (shiftCfg 2 (alt0 (m + 2))))) :=
    (AWalk.step0 2 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (alt0_in23 _) 2) (by decide) (by decide)))).mono (fun _ _ _ => trivial)
  have s5 : AWalk P_any (lenT23 (m + 2))
      (consBig 3 (consBig 0 (shiftCfg 2 (alt0 (m + 2)))))
      (consBig 3 (consBig 0 (shiftCfg 1 (B0 (m + 2))))) := by
    have w := ((((walk_T0_AB (m + 2)).shift 2).addTop 0).addTop 3).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have hall := (((s1.trans s2).trans s3).trans s4).trans s5
  have hlen : lenT23 (m + 2) + 1 + lenT32 (m + 2) + 1 + lenT23 (m + 2) = 3 * tSeq (m + 2) - 1 := by
    rw [lenT23_ge2 (by omega), lenT32_ge2 (by omega)]
    have hp := tSeq_pos (m + 2); omega
  have hend : consBig 3 (consBig 0 (shiftCfg 1 (B0 (m + 2)))) =
      shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 2)))) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hall.castLen hlen

lemma walk_P0_BA (m : ℕ) :
    AWalk P_any (3 * tSeq (m + 2) - 1)
      (consBig 2 (consBig 3 (B0 (m + 2)))) (shiftCfg 1 (alt0 (m + 4))) := by
  have s1 : AWalk P_any (lenT32 (m + 2))
      (consBig 2 (consBig 3 (B0 (m + 2))))
      (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (m + 2))))) :=
    (((walk_T0_BA (m + 2)).addTop 3).addTop 2).mono (fun _ _ _ => trivial)
  have s2 : AWalk P_any 1
      (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (m + 2)))))
      (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (m + 2))))) :=
    ((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 3) (by decide) (by decide))).addTop 2).mono
      (fun _ _ _ => trivial)
  have s3 : AWalk P_any (lenT23 (m + 2))
      (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (m + 2)))))
      (consBig 2 (consBig 0 (shiftCfg 2 (B0 (m + 2))))) := by
    have w := ((((walk_T0_AB (m + 2)).shift 3).addTop 0).addTop 2).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s4 : AWalk P_any 1
      (consBig 2 (consBig 0 (shiftCfg 2 (B0 (m + 2)))))
      (consBig 3 (consBig 0 (shiftCfg 2 (B0 (m + 2))))) :=
    (AWalk.step0 2 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B0_in23 _) 2) (by decide) (by decide)))).mono (fun _ _ _ => trivial)
  have s5 : AWalk P_any (lenT32 (m + 2))
      (consBig 3 (consBig 0 (shiftCfg 2 (B0 (m + 2)))))
      (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2))))) := by
    have w := ((((walk_T0_BA (m + 2)).shift 2).addTop 0).addTop 3).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have hall := (((s1.trans s2).trans s3).trans s4).trans s5
  have hlen : lenT32 (m + 2) + 1 + lenT23 (m + 2) + 1 + lenT32 (m + 2) = 3 * tSeq (m + 2) - 1 := by
    rw [lenT23_ge2 (by omega), lenT32_ge2 (by omega)]
    have hp := tSeq_pos (m + 2); omega
  have hend : consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2)))) = shiftCfg 1 (alt0 (m + 4)) := by
    simp [alt0, shiftCfg_consBig]
  exact hend ▸ hall.castLen hlen

lemma walk_P4_AB (m : ℕ) :
    AWalk P_any (3 * tSeq (m + 2) - 1)
      (alt4 (m + 4)) (shiftCfg 1 (consBig 3 (consBig 2 (B4 (m + 2))))) := by
  have s1 : AWalk P_any (lenT32 (m + 2))
      (consBig 3 (consBig 2 (alt4 (m + 2))))
      (consBig 3 (consBig 2 (shiftCfg 3 (B4 (m + 2))))) :=
    (((walk_T4_AB (m + 2)).addTop 2).addTop 3).mono (fun _ _ _ => trivial)
  have s2 : AWalk P_any 1
      (consBig 3 (consBig 2 (shiftCfg 3 (B4 (m + 2)))))
      (consBig 0 (consBig 2 (shiftCfg 3 (B4 (m + 2))))) :=
    (AWalk.step0 3 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B4_in23 _) 3) (by decide) (by decide)))).mono (fun _ _ _ => trivial)
  have s3 : AWalk P_any (lenT23 (m + 2))
      (consBig 0 (consBig 2 (shiftCfg 3 (B4 (m + 2)))))
      (consBig 0 (consBig 2 (shiftCfg 2 (alt4 (m + 2))))) := by
    have w := ((((walk_T4_BA (m + 2)).shift 3).addTop 2).addTop 0).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s4 : AWalk P_any 1
      (consBig 0 (consBig 2 (shiftCfg 2 (alt4 (m + 2)))))
      (consBig 0 (consBig 3 (shiftCfg 2 (alt4 (m + 2))))) :=
    ((AWalk.step0 2 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 2) (by decide) (by decide))).addTop 0).mono
      (fun _ _ _ => trivial)
  have s5 : AWalk P_any (lenT32 (m + 2))
      (consBig 0 (consBig 3 (shiftCfg 2 (alt4 (m + 2)))))
      (consBig 0 (consBig 3 (shiftCfg 1 (B4 (m + 2))))) := by
    have w := ((((walk_T4_AB (m + 2)).shift 2).addTop 3).addTop 0).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have hall := (((s1.trans s2).trans s3).trans s4).trans s5
  have hlen : lenT32 (m + 2) + 1 + lenT23 (m + 2) + 1 + lenT32 (m + 2) = 3 * tSeq (m + 2) - 1 := by
    rw [lenT23_ge2 (by omega), lenT32_ge2 (by omega)]
    have hp := tSeq_pos (m + 2); omega
  have hend : consBig 0 (consBig 3 (shiftCfg 1 (B4 (m + 2)))) =
      shiftCfg 1 (consBig 3 (consBig 2 (B4 (m + 2)))) := by
    simp [shiftCfg_consBig]
  exact hend ▸ hall.castLen hlen

/-! Helper: `T4_AB (m + 2)` shifted by 1 with a frozen disk at peg `3` inserted at position 2 -/
lemma walk_T4_AB_shift1_ins3 (m : ℕ) :
    AWalk P_any (tSeq (m + 2) - 1)
      (consBig 0 (consBig 3 (consBig 3 (shiftCfg 1 (alt4 m)))))
      (consBig 2 (consBig 3 (consBig 3 (alt4 m)))) := by
  have h0 : AWalk (consP (fun p => p = 0 ∨ p = 1) (consP P_none P_any)) (tSeq (m + 2) - 1)
      (consBig 0 (consBig 3 (shiftCfg 1 (alt4 m))))
      (consBig 2 (consBig 3 (alt4 m))) := by
    have h := (walk_T4_AB_P m).shift 1
    have hstart : shiftCfg 1 (alt4 (m + 2)) = consBig 0 (consBig 3 (shiftCfg 1 (alt4 m))) := by
      simp [alt4, shiftCfg_consBig]
    have hend : shiftCfg 1 (shiftCfg 3 (B4 (m + 2))) = consBig 2 (consBig 3 (alt4 m)) := by
      simp [shiftCfg_shiftCfg, shiftCfg_zero, B4]
    rw [hstart, hend] at h
    exact h.mono (fun d p hp => by
      refine Fin.lastCases ?_ (fun d1 => ?_) d hp
      · intro hp; simp only [P_T32, consP_last] at hp ⊢
        rcases hp with h1 | h1
        · left; apply_fun (fun z : Fin 4 => z + 1) at h1; simpa using h1
        · right; apply_fun (fun z : Fin 4 => z + 1) at h1; simpa using h1
      · refine Fin.lastCases ?_ (fun _ _ => by simp [P_any]) d1
        simp [P_T32, P_none])
  have h1 := AWalk.insertAt2 (p2 := 3)
    (by intro p hp; rcases hp with rfl | rfl <;> decide)
    (by intro p hp; exact hp.elim) h0
  exact h1.mono (fun _ _ _ => trivial)

/-! ### 4. Half-turn `H` (`shiftCfg 2 (alt0 (m + 5)) → alt0 (m + 5)`) -/

lemma walk_H (m : ℕ) :
    AWalk P_any (hLen m) (shiftCfg 2 (alt0 (m + 5))) (alt0 (m + 5)) := by
  have hstart : shiftCfg 2 (alt0 (m + 5)) = consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 3)))) := by
    simp [alt0, shiftCfg_consBig]
  -- Step 1: T0_AB (m + 3) [rel 2] + d1: 1 → 2
  have s1 : AWalk P_any (lenT23 (m + 3))
      (consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 3)))))
      (consBig 0 (consBig 1 (shiftCfg 1 (B0 (m + 3))))) := by
    have w := ((((walk_T0_AB (m + 3)).shift 2).addTop 1).addTop 0).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s2 : AWalk P_any 1
      (consBig 0 (consBig 1 (shiftCfg 1 (B0 (m + 3)))))
      (consBig 0 (consBig 2 (shiftCfg 1 (B0 (m + 3))))) :=
    ((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (B0_in23 _) 1) (by decide) (by decide))).addTop 0).mono
      (fun _ _ _ => trivial)
  have eq23 : shiftCfg 1 (B0 (m + 3)) =
      consBig 0 (consBig 3 (consBig 3 (shiftCfg 1 (alt4 m)))) := by
    rw [B0, alt0_succ, shiftCfg_consBig, shiftCfg_consBig, shiftCfg_consBig]; rfl
  -- Step 2: T4_AB (m + 2) [rel 1] with frozen d4 = 3 + d0: 0 → 1
  have s3 : AWalk P_any (tSeq (m + 2) - 1)
      (consBig 0 (consBig 2 (consBig 0 (consBig 3 (consBig 3 (shiftCfg 1 (alt4 m)))))))
      (consBig 0 (consBig 2 (consBig 2 (consBig 3 (consBig 3 (alt4 m)))))) :=
    (((walk_T4_AB_shift1_ins3 m).addTop 2).addTop 0).mono (fun _ _ _ => trivial)
  have s4 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 2 (consBig 3 (consBig 3 (alt4 m))))))
      (consBig 1 (consBig 2 (consBig 2 (consBig 3 (consBig 3 (alt4 m)))))) :=
    (AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_consBig (by decide) (clear_of_in (alt4_in23 _) (by decide) (by decide))))))).mono
      (fun _ _ _ => trivial)
  -- Step 3: T_del4 (m + 2) on bottom m+1 disks + d3: 3 → 0
  have s5 : AWalk P_any (tSeq (m + 2) - 1)
      (consBig 1 (consBig 2 (consBig 2 (consBig 3 (consBig 3 (alt4 m))))))
      (consBig 1 (consBig 2 (consBig 2 (consBig 3 (consBig 1 (shiftCfg 3 (alt4 m))))))) := by
    have w := (((((walk_T_del4 m).addTop 3).addTop 2).addTop 2).addTop 1).mono (fun _ _ _ => trivial)
    have : shiftCfg 3 (consBig 2 (alt4 m)) = consBig 1 (shiftCfg 3 (alt4 m)) := by
      simp [shiftCfg_consBig]
    rwa [this] at w
  have s6 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 2 (consBig 3 (consBig 1 (shiftCfg 3 (alt4 m)))))))
      (consBig 1 (consBig 2 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 3 (alt4 m))))))) :=
    ((((AWalk.step0 3 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (alt4_in23 _) 3) (by decide) (by decide)))).addTop 2).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
  -- Steps 4, 5, 6, 7: four T4 transitions on bottom m disks
  have s7 : AWalk P_any (lenT32 m)
      (consBig 1 (consBig 2 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 3 (alt4 m)))))))
      (consBig 1 (consBig 2 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 2 (B4 m))))))) := by
    have w := (((((((walk_T4_AB m).shift 3).addTop 1).addTop 0).addTop 2).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s8 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 2 (B4 m)))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 2 (B4 m))))))) :=
    (((AWalk.step0 2 _ (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B4_in23 _) 2) (by decide) (by decide))))).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
  have s9 : AWalk P_any (lenT23 m)
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 2 (B4 m)))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 1 (alt4 m))))))) := by
    have w := (((((((walk_T4_BA m).shift 2).addTop 1).addTop 0).addTop 3).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s10 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 1 (alt4 m)))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (shiftCfg 1 (alt4 m))))))) :=
    (((((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide))).addTop 0).addTop 3).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
  have s11 : AWalk P_any (lenT32 m)
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (shiftCfg 1 (alt4 m)))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (B4 m)))))) := by
    have w := (((((((walk_T4_AB m).shift 1).addTop 2).addTop 0).addTop 3).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
  have s12 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (B4 m))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (B4 m)))))) :=
    ((((AWalk.step0 0 _ (clear_consBig (by decide)
      (clear_of_in (B4_in23 _) (by decide) (by decide)))).addTop 3).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
  have s13 : AWalk P_any (lenT23 m)
      (consBig 1 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (B4 m))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 m))))))) :=
    ((((((walk_T4_BA m).addTop 2).addTop 1).addTop 3).addTop 2).addTop 1).mono (fun _ _ _ => trivial)
  have s14 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 m)))))))
      (consBig 1 (consBig 2 (consBig 0 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 m))))))) :=
    (((AWalk.step0 3 _ (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (alt4_in23 _) 3) (by decide) (by decide))))).addTop 2).addTop 1).mono
      (fun _ _ _ => trivial)
  -- Step 8: T_del4 (m + 2) [rel 3] on bottom m+1 disks + d1: 2 → 3
  have s15 : AWalk P_any (tSeq (m + 2) - 1)
      (consBig 1 (consBig 2 (consBig 0 (consBig 1 (consBig 2 (shiftCfg 3 (alt4 m)))))))
      (consBig 1 (consBig 2 (shiftCfg 2 (alt0 (m + 3))))) := by
    have w := (((((walk_T_del4 m).shift 3).addTop 1).addTop 0).addTop 2).addTop 1 |>.mono (fun _ _ _ => trivial)
    have hs : shiftCfg 3 (consBig 3 (alt4 m)) = consBig 2 (shiftCfg 3 (alt4 m)) := by
      simp [shiftCfg_consBig]
    have he : consBig 0 (consBig 1 (shiftCfg 3 (shiftCfg 3 (consBig 2 (alt4 m))))) =
        shiftCfg 2 (alt0 (m + 3)) := by
      simp [alt0, alt0_succ, shiftCfg_shiftCfg, shiftCfg_consBig]
    rw [hs] at w
    simpa [he] using w
  have s16 : AWalk P_any 1
      (consBig 1 (consBig 2 (shiftCfg 2 (alt0 (m + 3)))))
      (consBig 1 (consBig 3 (shiftCfg 2 (alt0 (m + 3))))) :=
    ((AWalk.step0 2 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 2) (by decide) (by decide))).addTop 1).mono
      (fun _ _ _ => trivial)
  -- Steps 9, 10: T0_AB (m + 3) [rel 2] + d0: 1 → 2 + T0_BA (m + 3) [rel 1]
  have s17 : AWalk P_any (lenT23 (m + 3))
      (consBig 1 (consBig 3 (shiftCfg 2 (alt0 (m + 3)))))
      (consBig 1 (consBig 3 (shiftCfg 1 (B0 (m + 3))))) := by
    have w := ((((walk_T0_AB (m + 3)).shift 2).addTop 3).addTop 1).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s18 : AWalk P_any 1
      (consBig 1 (consBig 3 (shiftCfg 1 (B0 (m + 3)))))
      (consBig 2 (consBig 3 (shiftCfg 1 (B0 (m + 3))))) :=
    (AWalk.step0 1 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B0_in23 _) 1) (by decide) (by decide)))).mono (fun _ _ _ => trivial)
  have s19 : AWalk P_any (lenT32 (m + 3))
      (consBig 2 (consBig 3 (shiftCfg 1 (B0 (m + 3)))))
      (alt0 (m + 5)) := by
    have w := ((((walk_T0_BA (m + 3)).shift 1).addTop 3).addTop 2).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg, shiftCfg_zero, alt0] using w
  have hall :=
    (((((((((((((((((s1.trans s2).trans (eq23 ▸ s3)).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11).trans s12).trans s13).trans s14).trans s15).trans s16).trans s17).trans s18).trans s19
  have hlen :
      lenT23 (m + 3) + 1 + (tSeq (m + 2) - 1) + 1 + (tSeq (m + 2) - 1) + 1 +
      lenT32 m + 1 + lenT23 m + 1 + lenT32 m + 1 + lenT23 m + 1 +
      (tSeq (m + 2) - 1) + 1 + lenT23 (m + 3) + 1 + lenT32 (m + 3) = hLen m := by
    have pm := lenT_pair_sum' m
    rw [lenT23_ge2 (k := m + 3) (by omega), lenT32_ge2 (k := m + 3) (by omega), hLen]
    have hp2 := tSeq_pos (m + 2)
    have hp3 := tSeq_pos (m + 3)
    omega
  exact hstart ▸ hall.castLen hlen

/-! ### 5. Coupled transitions `M` and `mid` -/

def M_start (m : ℕ) : Config (m + 7) :=
  consBig 1 (consBig 0 (consBig 0 (consBig 2 (shiftCfg 1 (alt4 (m + 3))))))

def M_goal (m : ℕ) : Config (m + 7) :=
  consBig 2 (consBig 1 (consBig 2 (consBig 3 (consBig 3 (B0 (m + 2))))))

def mid_start (r : ℕ) : Config (r + 7) :=
  consBig 1 (consBig 0 (consBig 0 (shiftCfg 2 (consBig 3 (consBig 2 (B4 (r + 2)))))))

def mid_goal (r : ℕ) : Config (r + 7) :=
  consBig 2 (consBig 1 (consBig 2 (consBig 3 (B0 (r + 3)))))

def M_Spec (m : ℕ) : Prop :=
  ∃ (u : Config (m + 7)) (l1 l2 : ℕ), l1 + l2 = mLen m ∧
    AWalk P_Mpre l1 (M_start m) u ∧ AWalk P_Mpost l2 u (M_goal m)

def mid_Spec (r : ℕ) : Prop :=
  AWalk P_mid (midLen r) (mid_start r) (mid_goal r)

lemma M_walk_of_Spec {m : ℕ} (h : M_Spec m) :
    AWalk P_M (mLen m) (M_start m) (M_goal m) := by
  obtain ⟨u, l1, l2, hlen, h1, h2⟩ := h
  have w1 : AWalk P_M l1 (M_start m) u := h1.mono (fun d p hp => by
    refine Fin.lastCases ?_ (fun _ _ => by simp [P_M, P_any]) d hp; simp [P_Mpre, P_none])
  have w2 : AWalk P_M l2 u (M_goal m) := h2.mono (fun d p hp => by
    refine Fin.lastCases ?_ (fun _ _ => by simp [P_M, P_any]) d hp; simp [P_Mpost, P_M])
  exact (w1.trans w2).castLen hlen

lemma M_swap23_of_Spec {m : ℕ} (h : M_Spec m) :
    AWalk (consP (fun p => p = 1) (consP (fun p => p = 0) P_any)) (mLen m)
      (consBig 1 (consBig 0 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (m + 3)))))))
      (consBig 2 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (B0 (m + 2))))))) := by
  obtain ⟨u, l1, l2, hlen, h1, h2⟩ := h
  set j : Fin (m + 6) := ⟨m + 3, by omega⟩
  have h1_fix : ∀ q, ¬ P_Mpre j.succ q := by
    intro q
    have hj : j.succ = (Fin.last (m + 4)).castSucc.castSucc := by simp [Fin.ext_iff, j]
    rw [hj]; simp [P_Mpre, P_none]
  have h1_av : ∀ q, P_Mpre j.castSucc q → M_start m j.succ ≠ q ∧ M_start m j.succ ≠ q + 1 := by
    intro q hq
    have hjc : j.castSucc = (Fin.last (m + 3)).castSucc.castSucc.castSucc := by simp [Fin.ext_iff, j]
    have hjs : j.succ = (Fin.last (m + 4)).castSucc.castSucc := by simp [Fin.ext_iff, j]
    rw [hjc] at hq
    have hq2 : q = 2 := by simpa [P_Mpre] using hq
    subst hq2
    rw [hjs]; simp [M_start]
  have h2_fix : ∀ q, ¬ P_Mpost j.castSucc q := by
    intro q
    have hjc : j.castSucc = (Fin.last (m + 3)).castSucc.castSucc.castSucc := by simp [Fin.ext_iff, j]
    rw [hjc]; simp [P_Mpost, P_none]
  have sw1 := AWalk.swapAdj_rightFixed j h1_fix h1_av h1
  have sw2 := AWalk.swapAdj_leftFixed j h2_fix h2
  have w1 : AWalk (consP (fun p => p = 1) (consP (fun p => p = 0) P_any)) l1
      (swapAdjCfg j (M_start m)) (swapAdjCfg j u) :=
    sw1.mono (fun d p hp => by
      refine Fin.lastCases ?_ (fun d1 => ?_) d hp
      · have hn1 : Fin.last (m + 6) ≠ j.castSucc := by intro e; simp [Fin.ext_iff, j] at e
        have hn2 : Fin.last (m + 6) ≠ j.succ := by intro e; simp [Fin.ext_iff, j] at e
        simp [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P_Mpre, P_none]
      · refine Fin.lastCases ?_ (fun _ _ => by simp [P_any]) d1
        have hn1 : (Fin.last (m + 5)).castSucc ≠ j.castSucc := by intro e; simp [Fin.ext_iff, j] at e
        have hn2 : (Fin.last (m + 5)).castSucc ≠ j.succ := by intro e; simp [Fin.ext_iff, j] at e
        simp [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P_Mpre, P_none])
  have w2 : AWalk (consP (fun p => p = 1) (consP (fun p => p = 0) P_any)) l2
      (swapAdjCfg j u) (swapAdjCfg j (M_goal m)) :=
    sw2.mono (fun d p hp => by
      refine Fin.lastCases ?_ (fun d1 => ?_) d hp
      · have hn1 : Fin.last (m + 6) ≠ j.castSucc := by intro e; simp [Fin.ext_iff, j] at e
        have hn2 : Fin.last (m + 6) ≠ j.succ := by intro e; simp [Fin.ext_iff, j] at e
        simp [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P_Mpost]
      · refine Fin.lastCases ?_ (fun _ _ => by simp [P_any]) d1
        have hn1 : (Fin.last (m + 5)).castSucc ≠ j.castSucc := by intro e; simp [Fin.ext_iff, j] at e
        have hn2 : (Fin.last (m + 5)).castSucc ≠ j.succ := by intro e; simp [Fin.ext_iff, j] at e
        simp [Equiv.swap_apply_of_ne_of_ne hn1 hn2, P_Mpost])
  have hst : swapAdjCfg j (M_start m) =
      consBig 1 (consBig 0 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (m + 3)))))) :=
    swapAdjCfg_top23 1 0 0 2 (shiftCfg 1 (alt4 (m + 3)))
  have hgl : swapAdjCfg j (M_goal m) =
      consBig 2 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (B0 (m + 2)))))) :=
    swapAdjCfg_top23 2 1 2 3 (consBig 3 (B0 (m + 2)))
  have hall := (w1.trans w2).castLen hlen
  rwa [hst, hgl] at hall

/-! Helper predicates for `M_pre`, `M_post`, `mid` -/

lemma P_addTop4_to_Mpre {n : ℕ} {P : Fin n → Fin 4 → Prop} :
    ∀ d p, consP P_none (consP P_none (consP P_none (consP P_none P))) d p → P_Mpre d p := by
  intro d p h
  refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d h
  refine Fin.lastCases (by simp [P_none]) (fun d2 => ?_) d1
  refine Fin.lastCases (by simp [P_none]) (fun d3 => ?_) d2
  refine Fin.lastCases (by simp [P_none]) (fun _ _ => by simp [P_Mpre, P_any]) d3

lemma P_addTop4_to_Mpost {n : ℕ} {P : Fin n → Fin 4 → Prop} :
    ∀ d p, consP P_none (consP P_none (consP P_none (consP P_none P))) d p → P_Mpost d p := by
  intro d p h
  refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d h
  refine Fin.lastCases (by simp [P_none]) (fun d2 => ?_) d1
  refine Fin.lastCases (by simp [P_none]) (fun d3 => ?_) d2
  refine Fin.lastCases (by simp [P_none]) (fun _ _ => by simp [P_Mpost, P_any]) d3

lemma P_addTop2_to_mid {n : ℕ} {P : Fin n → Fin 4 → Prop} :
    ∀ d p, consP P_none (consP P_none P) d p → P_mid d p := by
  intro d p h
  refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d h
  refine Fin.lastCases (by simp [P_none]) (fun _ _ => by simp [P_mid, P_any]) d1

lemma M_rec_len_eq (r : ℕ) :
    (lenT32 (r + 4) + 1 + lenT23 (r + 4) + 1 + lenT32 (r + 4) + 1) +
      (lenT23 (r + 4) + 1 + (3 * tSeq (r + 2) - 1) + 1 + midLen r +
        lenT32 (r + 3) + 1 + lenT23 (r + 3) + 1 + lenT32 (r + 3) + 1 +
        lenT23 (r + 5) + 1) =
    mLen (r + 3) := by
  rw [lenT32_ge2 (k := r + 4) (by omega), lenT23_ge2 (k := r + 4) (by omega),
      lenT32_ge2 (k := r + 3) (by omega), lenT23_ge2 (k := r + 3) (by omega),
      lenT23_ge2 (k := r + 5) (by omega)]
  simp only [midLen, mLen, show r + 3 + 4 = r + 7 by omega, show r + 3 + 3 = r + 6 by omega,
    show r + 3 + 2 = r + 5 by omega, show r + 3 + 1 = r + 4 by omega]
  have r1 : tSeq (r + 7) = tSeq (r + 5) + 2 * tSeq (r + 4) + 2 * tSeq (r + 3) := by
    simpa only [show r + 2 + 5 = r + 7 by omega, show r + 2 + 3 = r + 5 by omega,
      show r + 2 + 2 = r + 4 by omega, show r + 2 + 1 = r + 3 by omega] using tSeq_rec (r + 2)
  have r2 : tSeq (r + 6) = tSeq (r + 4) + 2 * tSeq (r + 3) + 2 * tSeq (r + 2) := by
    simpa only [show r + 1 + 5 = r + 6 by omega, show r + 1 + 3 = r + 4 by omega,
      show r + 1 + 2 = r + 3 by omega, show r + 1 + 1 = r + 2 by omega] using tSeq_rec (r + 1)
  have r4 := tSeq_rec4 r
  have hp2 := tSeq_pos (r + 2)
  have hp3 := tSeq_pos (r + 3)
  have hp4 := tSeq_pos (r + 4)
  have hp5 := tSeq_pos (r + 5)
  generalize tSeq (r + 7) = t7, tSeq (r + 6) = t6, tSeq (r + 5) = t5,
    tSeq (r + 4) = t4, tSeq (r + 3) = t3, tSeq (r + 2) = t2,
    tSeq (r + 1) = t1, tSeq r = t0 at r1 r2 r4 hp2 hp3 hp4 hp5 ⊢
  omega

lemma build_M_and_mid : ∀ m, M_Spec m ∧ (3 ≤ m → mid_Spec (m - 3)) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 =>
      refine ⟨?_, by omega⟩
      have hpre := awalk_of_runMovesList Pb_Mpre_sound mvs_M_pre_6
        [0, 3, 0, 2, 0, 0, 1] [0, 0, 1, 3, 0, 0, 1] rfl rfl (by decide)
      have hpost := awalk_of_runMovesList Pb_Mpost_sound mvs_M_post_6
        [0, 0, 1, 3, 0, 0, 1] [2, 3, 3, 3, 2, 1, 2] rfl rfl (by decide)
      have h1 : M_start 0 = listToCfg [0, 3, 0, 2, 0, 0, 1] rfl := by
        simp only [M_start, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      have h2 : M_goal 0 = listToCfg [2, 3, 3, 3, 2, 1, 2] rfl := by
        simp only [M_goal, B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      exact ⟨_, 7, 15, by decide, h1 ▸ hpre, h2 ▸ hpost⟩
    | 1 =>
      refine ⟨?_, by omega⟩
      have hpre := awalk_of_runMovesList Pb_Mpre_sound mvs_M_pre_7
        [3, 0, 3, 0, 2, 0, 0, 1] [1, 0, 0, 1, 3, 0, 0, 1] rfl rfl (by decide)
      have hpost := awalk_of_runMovesList Pb_Mpost_sound mvs_M_post_7
        [1, 0, 0, 1, 3, 0, 0, 1] [2, 2, 3, 3, 3, 2, 1, 2] rfl rfl (by decide)
      have h1 : M_start 1 = listToCfg [3, 0, 3, 0, 2, 0, 0, 1] rfl := by
        simp only [M_start, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      have h2 : M_goal 1 = listToCfg [2, 2, 3, 3, 3, 2, 1, 2] rfl := by
        simp only [M_goal, B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      exact ⟨_, 9, 28, by decide, h1 ▸ hpre, h2 ▸ hpost⟩
    | 2 =>
      refine ⟨?_, by omega⟩
      have hpre := awalk_of_runMovesList Pb_Mpre_sound mvs_M_pre_8
        [0, 3, 0, 3, 0, 2, 0, 0, 1] [0, 1, 0, 0, 1, 3, 0, 0, 1] rfl rfl (by decide)
      have hpost := awalk_of_runMovesList Pb_Mpost_sound mvs_M_post_8
        [0, 1, 0, 0, 1, 3, 0, 0, 1] [3, 2, 2, 3, 3, 3, 2, 1, 2] rfl rfl (by decide)
      have h1 : M_start 2 = listToCfg [0, 3, 0, 3, 0, 2, 0, 0, 1] rfl := by
        simp only [M_start, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      have h2 : M_goal 2 = listToCfg [3, 2, 2, 3, 3, 3, 2, 1, 2] rfl := by
        simp only [M_goal, B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      exact ⟨_, 21, 43, by decide, h1 ▸ hpre, h2 ▸ hpost⟩
    | r + 3 =>
      -- First prove mid_Spec r!
      have hmid : mid_Spec r := by
        cases r with
        | zero =>
          have hw := awalk_of_runMovesList Pb_mid_sound mvs_mid_9
            [1, 0, 0, 1, 0, 0, 1] [2, 2, 3, 3, 2, 1, 2] rfl rfl (by decide)
          have h1 : mid_start 0 = listToCfg [1, 0, 0, 1, 0, 0, 1] rfl := by
            simp only [mid_start, B4, alt4]; rw [← listToCfg_nil]; simp only [consBig_listToCfg, shiftCfg_listToCfg]; exact listToCfg_eq_of_eq (by decide)
          have h2 : mid_goal 0 = listToCfg [2, 2, 3, 3, 2, 1, 2] rfl := by
            simp only [mid_goal, B0, alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
          dsimp only [mid_Spec]; rw [h1, h2]; exact hw
        | succ q =>
          -- mid (q + 1) on q + 8 disks, calling M q (via ih q)!
          have hMq := (ih q (by omega)).1
          have hst : mid_start (q + 1) =
              consBig 1 (consBig 0 (consBig 0 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (q + 3))))))) := by
            simp [mid_start, shiftCfg_consBig]
          have s1 : AWalk P_mid (lenT23 (q + 3))
              (consBig 1 (consBig 0 (consBig 0 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (q + 3))))))))
              (consBig 1 (consBig 0 (consBig 0 (consBig 1 (consBig 0 (shiftCfg 1 (alt4 (q + 3)))))))) := by
            have w := ((((((walk_T4_BA (q + 3)).shift 2).addTop 0).addTop 1).addTop 0).addTop 0).addTop 1 |>.mono P_addTop2_to_mid
            simpa [shiftCfg_shiftCfg] using w
          have s2 : AWalk P_mid 1
              (consBig 1 (consBig 0 (consBig 0 (consBig 1 (consBig 0 (shiftCfg 1 (alt4 (q + 3))))))))
              (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (q + 3)))))))) :=
            ((((AWalk.step0 1 _ (clear_consBig (by decide)
              (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide)))).addTop 0).addTop 0).addTop 1).mono
              P_addTop2_to_mid
          -- Step 3: M_swap23 q with frozen 0 inserted at pos 1!
          have s3 : AWalk P_mid (mLen q)
              (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (q + 3))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (B0 (q + 2)))))))) := by
            have w0 := M_swap23_of_Spec hMq
            have w1 := AWalk.insertAt1 (p1 := 0) (by intro p hp; subst hp; decide) w0
            exact w1.mono (fun d p hp => by
              refine Fin.lastCases ?_ (fun d1 => ?_) d hp
              · simp [P_mid]
              · refine Fin.lastCases (by simp [P_none]) (fun _ _ => by simp [P_mid, P_any]) d1)
          have s4 : AWalk P_mid (lenT32 (q + 2))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (B0 (q + 2))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (q + 2))))))))) :=
            (((((((walk_T0_BA (q + 2)).addTop 3).addTop 2).addTop 3).addTop 1).addTop 0).addTop 2).mono
              P_addTop2_to_mid
          have s5 : AWalk P_mid 1
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (q + 2)))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (q + 2))))))))) :=
            ((((((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 3) (by decide) (by decide))).addTop 2).addTop 3).addTop 1).addTop 0).addTop 2).mono
              P_addTop2_to_mid
          have s6 : AWalk P_mid (lenT23 (q + 2))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (q + 2)))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (q + 2))))))))) := by
            have w := ((((((((walk_T0_AB (q + 2)).shift 3).addTop 0).addTop 2).addTop 3).addTop 1).addTop 0).addTop 2).mono
              P_addTop2_to_mid
            simpa [shiftCfg_shiftCfg] using w
          have s7 : AWalk P_mid 1
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (q + 2)))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (q + 2))))))))) :=
            (((((AWalk.step0 2 _ (clear_consBig (by decide)
              (clear_of_in (shiftCfg_in (B0_in23 _) 2) (by decide) (by decide)))).addTop 3).addTop 1).addTop 0).addTop 2).mono
              P_addTop2_to_mid
          have s8 : AWalk P_mid (lenT32 (q + 2))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (q + 2)))))))))
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (q + 2))))))))) := by
            have w := ((((((((walk_T0_BA (q + 2)).shift 2).addTop 0).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
              P_addTop2_to_mid
            simpa [shiftCfg_shiftCfg] using w
          have s9 : AWalk P_mid 1
              (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (q + 2)))))))))
              (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (q + 2))))))))) :=
            (((AWalk.step0 1 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
              (clear_of_in (shiftCfg_in (alt0_in23 _) 1) (by decide) (by decide)))))).addTop 0).addTop 2).mono
              P_addTop2_to_mid
          have eq910 : consBig 3 (consBig 0 (shiftCfg 1 (alt0 (q + 2)))) = shiftCfg 1 (alt0 (q + 4)) := by
            simp [alt0, shiftCfg_consBig]
          have s10 : AWalk P_mid (lenT23 (q + 4))
              (consBig 2 (consBig 0 (consBig 2 (consBig 3 (shiftCfg 1 (alt0 (q + 4)))))))
              (consBig 2 (consBig 0 (consBig 2 (consBig 3 (B0 (q + 4)))))) := by
            have w := ((((((walk_T0_AB (q + 4)).shift 1).addTop 3).addTop 2).addTop 0).addTop 2).mono
              P_addTop2_to_mid
            simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
          have s11 : AWalk P_mid 1
              (consBig 2 (consBig 0 (consBig 2 (consBig 3 (B0 (q + 4))))))
              (consBig 2 (consBig 1 (consBig 2 (consBig 3 (B0 (q + 4)))))) :=
            ((AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide)
              (clear_of_in (B0_in23 _) (by decide) (by decide))))).addTop 2).mono (fun d p hp => by
                refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d hp
                refine Fin.lastCases (by intro hq; simp [P_mid] at hq ⊢; exact hq) (fun _ => by simp [P_none_all]) d1)
          have hall := (((((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans (eq910 ▸ s10)).trans s11
          have hlen :
              lenT23 (q + 3) + 1 + mLen q + lenT32 (q + 2) + 1 + lenT23 (q + 2) + 1 + lenT32 (q + 2) + 1 +
              lenT23 (q + 4) + 1 = midLen (q + 1) := by
            rw [lenT23_ge2 (k := q + 3) (by omega), lenT32_ge2 (k := q + 2) (by omega),
                lenT23_ge2 (k := q + 2) (by omega), lenT23_ge2 (k := q + 4) (by omega)]
            simp only [mLen, midLen]
            have hrec := tSeq_rec (q + 1)
            have hp2 := tSeq_pos (q + 2)
            have hp3 := tSeq_pos (q + 3)
            have hp4 := tSeq_pos (q + 4)
            norm_num [Nat.add_assoc] at hrec ⊢
            omega
          dsimp only [mid_Spec]
          exact hst ▸ hall.castLen hlen
      -- Now prove M_Spec (r + 3) using hmid!
      refine ⟨?_, fun _ => by simpa using hmid⟩
      have hMst : M_start (r + 3) =
          consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (consBig 3 (shiftCfg 1 (alt4 (r + 4)))))))) := by
        simp [M_start, alt4, shiftCfg_consBig]
      -- M_pre (r + 3): Steps 1, 2, 3, length = 3 * tSeq (r + 4)
      have p1 : AWalk P_Mpre (lenT32 (r + 4))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (consBig 3 (shiftCfg 1 (alt4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (consBig 3 (B4 (r + 4)))))))) := by
        have w := ((((((((walk_T4_AB (r + 4)).shift 1).addTop 3).addTop 0).addTop 2).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpre
        simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
      have p2 : AWalk P_Mpre 1
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 0 (consBig 3 (B4 (r + 4))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 3 (B4 (r + 4)))))))) :=
        (((((AWalk.step0 0 _ (clear_consBig (by decide)
          (clear_of_in (B4_in23 _) (by decide) (by decide)))).addTop 2).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpre
      have p3 : AWalk P_Mpre (lenT23 (r + 4))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 3 (B4 (r + 4))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 3 (shiftCfg 3 (alt4 (r + 4))))))))) :=
        (((((((walk_T4_BA (r + 4)).addTop 3).addTop 1).addTop 2).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpre
      have p4 : AWalk P_Mpre 1
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 3 (shiftCfg 3 (alt4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 0 (shiftCfg 3 (alt4 (r + 4))))))))) :=
        ((((((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 3) (by decide) (by decide))).addTop 1).addTop 2).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpre
      have p5 : AWalk P_Mpre (lenT32 (r + 4))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 0 (shiftCfg 3 (alt4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (r + 4))))))))) := by
        have w := ((((((((walk_T4_AB (r + 4)).shift 3).addTop 0).addTop 1).addTop 2).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpre
        simpa [shiftCfg_shiftCfg] using w
      have p6 : AWalk P_Mpre 1
          (consBig 1 (consBig 0 (consBig 0 (consBig 2 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (r + 4))))))))) :=
        ((((AWalk.step0 2 _ (clear_consBig (by decide) (clear_consBig (by decide)
          (clear_of_in (shiftCfg_in (B4_in23 _) 2) (by decide) (by decide))))).addTop 0).addTop 0).addTop 1).mono
          (fun d p hp => by
            refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d hp
            refine Fin.lastCases (by simp [P_none]) (fun d2 => ?_) d1
            refine Fin.lastCases (by simp [P_none]) (fun d3 => ?_) d2
            refine Fin.lastCases (by intro hq; simp [P_Mpre] at hq ⊢; exact hq) (fun _ => by simp [P_none_all]) d3)
      have hpre := (((((p1.trans p2).trans p3).trans p4).trans p5).trans p6)
      -- M_post (r + 3): Steps 4..10
      have q1 : AWalk P_Mpost (lenT23 (r + 4))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 1 (consBig 0 (shiftCfg 1 (alt4 (r + 4))))))))) := by
        have w := ((((((((walk_T4_BA (r + 4)).shift 2).addTop 0).addTop 1).addTop 3).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpost
        simpa [shiftCfg_shiftCfg] using w
      have q2 : AWalk P_Mpost 1
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 1 (consBig 0 (shiftCfg 1 (alt4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (r + 4))))))))) :=
        (((((AWalk.step0 1 _ (clear_consBig (by decide)
          (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide)))).addTop 3).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpost
      have q3 : AWalk P_Mpost (3 * tSeq (r + 2) - 1)
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 1 (alt4 (r + 4)))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (consBig 3 (consBig 2 (B4 (r + 2))))))))))) := by
        have w := ((((((((walk_P4_AB r).shift 1).addTop 0).addTop 2).addTop 3).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpost
        simpa [shiftCfg_shiftCfg] using w
      have q4 : AWalk P_Mpost 1
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (consBig 3 (consBig 2 (B4 (r + 2)))))))))))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (consBig 3 (consBig 2 (B4 (r + 2))))))))))) :=
        (((((AWalk.step0 2 _ (clear_consBig (by decide)
          (clear_of_in (shiftCfg_in (in23_consBig (Or.inr rfl) (in23_consBig (Or.inl rfl) (B4_in23 _))) 2)
            (by decide) (by decide)))).addTop 3).addTop 0).addTop 0).addTop 1).mono
          P_addTop4_to_Mpost
      -- Step 6: embed mid r with frozen d4=3 (at pos 2), frozen d3=3 (at pos 2), frozen d1=0 (at pos 1)!
      have q5 : AWalk P_Mpost (midLen r)
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (consBig 3 (consBig 2 (B4 (r + 2)))))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 3 (B0 (r + 3))))))))) := by
        have w1 := AWalk.insertAt2 (p2 := 3) (by intro p hp; subst hp; decide) (by intro p hp; subst hp; decide) hmid
        have w2 := AWalk.insertAt2 (p2 := 3) (by intro p hp; subst hp; decide) (by intro p hp; subst hp; decide) w1
        have w3 := AWalk.insertAt1 (p1 := 0) (by intro p hp; subst hp; decide) w2
        exact w3.mono (fun d p hp => by
          refine Fin.lastCases (by simp [P_Mpost]) (fun d1 => ?_) d hp
          refine Fin.lastCases (by simp [P_none]) (fun d2 => ?_) d1
          refine Fin.lastCases (by intro h; simp [P_Mpost] at h ⊢; exact Or.inl h) (fun d3 => ?_) d2
          refine Fin.lastCases (by simp [P_none]) (fun _ _ => by simp [P_Mpost, P_any]) d3)
      have q6 : AWalk P_Mpost (lenT32 (r + 3))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 3 (B0 (r + 3)))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (r + 3)))))))))) :=
        ((((((((walk_T0_BA (r + 3)).addTop 3).addTop 2).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
      have q7 : AWalk P_Mpost 1
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (r + 3)))))))))) :=
        (((((((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 3) (by decide) (by decide))).addTop 2).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
      have q8 : AWalk P_Mpost (lenT23 (r + 3))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (r + 3)))))))))) := by
        have w := (((((((((walk_T0_AB (r + 3)).shift 3).addTop 0).addTop 2).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
        simpa [shiftCfg_shiftCfg] using w
      have q9 : AWalk P_Mpost 1
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (r + 3)))))))))) :=
        ((((((AWalk.step0 2 _ (clear_consBig (by decide)
          (clear_of_in (shiftCfg_in (B0_in23 _) 2) (by decide) (by decide)))).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
      have q10 : AWalk P_Mpost (lenT32 (r + 3))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (r + 3)))))))))) := by
        have w := (((((((((walk_T0_BA (r + 3)).shift 2).addTop 0).addTop 3).addTop 3).addTop 3).addTop 1).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
        simpa [shiftCfg_shiftCfg] using w
      have q11 : AWalk P_Mpost 1
          (consBig 2 (consBig 0 (consBig 1 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (r + 3)))))))))) :=
        (((AWalk.step0 1 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
          (clear_consBig (by decide) (clear_of_in (shiftCfg_in (alt0_in23 _) 1) (by decide) (by decide))))))).addTop 0).addTop 2).mono
          (fun d p hp => by
            refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d hp
            refine Fin.lastCases (by simp [P_none]) (fun d2 => ?_) d1
            refine Fin.lastCases (by intro h; simp [P_Mpost] at h ⊢; exact Or.inr h) (fun _ => by simp [P_none_all]) d2)
      have eq1112 : consBig 3 (consBig 0 (shiftCfg 1 (alt0 (r + 3)))) = shiftCfg 1 (alt0 (r + 5)) := by
        simp [alt0, shiftCfg_consBig]
      have q12 : AWalk P_Mpost (lenT23 (r + 5))
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (shiftCfg 1 (alt0 (r + 5))))))))
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (B0 (r + 5))))))) := by
        have w := (((((((walk_T0_AB (r + 5)).shift 1).addTop 3).addTop 3).addTop 2).addTop 0).addTop 2).mono
          P_addTop4_to_Mpost
        simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
      have q13 : AWalk P_Mpost 1
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (B0 (r + 5)))))))
          (M_goal (r + 3)) :=
        ((AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
          (clear_of_in (B0_in23 _) (by decide) (by decide)))))).addTop 2).mono
          (fun d p hp => by
            refine Fin.lastCases (by simp [P_none]) (fun d1 => ?_) d hp
            refine Fin.lastCases (by intro h; simp [P_Mpost] at h ⊢; exact h) (fun _ => by simp [P_none_all]) d1)
      have q12' : AWalk P_Mpost (lenT23 (r + 5))
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (r + 3))))))))))
          (consBig 2 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (B0 (r + 5))))))) := by
        rw [eq1112]; exact q12
      have hpre' : AWalk P_Mpre
          (lenT32 (r + 4) + 1 + lenT23 (r + 4) + 1 + lenT32 (r + 4) + 1)
          (M_start (r + 3))
          (consBig 1 (consBig 0 (consBig 0 (consBig 3 (consBig 1 (consBig 0 (shiftCfg 2 (B4 (r + 4))))))))) := by
        rw [hMst]; exact hpre
      have hpost := (((((((((((q1.trans q2).trans q3).trans q4).trans q5).trans q6).trans q7).trans q8).trans q9).trans q10).trans q11).trans q12').trans q13
      exact ⟨_, _, _, M_rec_len_eq r, hpre', hpost⟩

lemma walk_M (m : ℕ) : AWalk P_M (mLen m) (M_start m) (M_goal m) :=
  M_walk_of_Spec (build_M_and_mid m).1

/-! ### 6. `Step0`: `(0, 1) :: alt0 (m + 6) → (2, 3) :: alt0 (m + 6)` -/

lemma walk_Step0_part1 (m : ℕ) :
    AWalk P_any
      ((3 * tSeq (m + 4) - 1) + 1 + (tSeq (m + 3) - 1) + 1 + (tSeq (m + 3) - 1) + 1 +
       lenT23 (m + 2) + 1 + lenT32 (m + 2) + 1 + lenT32 (m + 3) + 1)
      (consBig 0 (consBig 1 (alt0 (m + 6))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3))))))) := by
  -- Step 1: P0_AB (m + 2) on bottom m+6 disks + d1: 1 → 2
  have s1 : AWalk P_any (3 * tSeq (m + 4) - 1)
      (consBig 0 (consBig 1 (alt0 (m + 6))))
      (consBig 0 (consBig 1 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4))))))) :=
    (((walk_P0_AB (m + 2)).addTop 1).addTop 0).mono (fun _ _ _ => trivial)
  have s2 : AWalk P_any 1
      (consBig 0 (consBig 1 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4)))))))
      (consBig 0 (consBig 2 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4))))))) :=
    ((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (in23_consBig (Or.inl rfl) (in23_consBig (Or.inr rfl) (B0_in23 _))) 1)
      (by decide) (by decide))).addTop 0).mono (fun _ _ _ => trivial)
  have eq23 : shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4)))) =
      consBig 3 (consBig 0 (consBig 0 (consBig 3 (consBig 3 (shiftCfg 1 (alt4 (m + 1))))))) := by
    simp [B0, alt0_succ, shiftCfg_consBig]
  -- Step 2: T4_AB (m + 3) [rel 1] with frozen d6 = 3 + d3: 0 → 1
  have s3 : AWalk P_any (tSeq (m + 3) - 1)
      (consBig 0 (consBig 2 (consBig 3 (consBig 0 (consBig 0 (consBig 3 (consBig 3 (shiftCfg 1 (alt4 (m + 1))))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (alt4 (m + 1))))))))) :=
    (((((walk_T4_AB_shift1_ins3 (m + 1)).addTop 0).addTop 3).addTop 2).addTop 0).mono (fun _ _ _ => trivial)
  have s3' : AWalk P_any (tSeq (m + 3) - 1)
      (consBig 0 (consBig 2 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4)))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (alt4 (m + 1))))))))) := by
    rw [eq23]; exact s3
  have s4 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 3 (consBig 0 (consBig 2 (consBig 3 (consBig 3 (alt4 (m + 1)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 3 (alt4 (m + 1))))))))) :=
    ((((AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_of_in (alt4_in23 _) (by decide) (by decide)))))).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
  -- Step 3: T_del4 (m + 3) on bottom m+2 disks + d5: 3 → 0
  have s5 : AWalk P_any (tSeq (m + 3) - 1)
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 3 (alt4 (m + 1)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (m + 2))))))))) := by
    have w := (((((((walk_T_del4 (m + 1)).addTop 3).addTop 2).addTop 1).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
    rw [← alt0_succ] at w
    exact w
  have s6 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (shiftCfg 3 (alt0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (m + 2))))))))) :=
    ((((((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 3) (by decide) (by decide))).addTop 2).addTop 1).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
  -- Steps 4, 5: T0_AB (m + 2) [rel 3] + d4: 2 → 3 + T0_BA (m + 2) [rel 2] + d3: 1 → 2
  have s7 : AWalk P_any (lenT23 (m + 2))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (shiftCfg 3 (alt0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (m + 2))))))))) := by
    have w := ((((((((walk_T0_AB (m + 2)).shift 3).addTop 0).addTop 2).addTop 1).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s8 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (shiftCfg 2 (B0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (m + 2))))))))) :=
    (((((AWalk.step0 2 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B0_in23 _) 2) (by decide) (by decide)))).addTop 1).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
  have s9 : AWalk P_any (lenT32 (m + 2))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (shiftCfg 2 (B0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2))))))))) := by
    have w := ((((((((walk_T0_BA (m + 2)).shift 2).addTop 0).addTop 3).addTop 1).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s10 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2))))))))) :=
    ((((AWalk.step0 1 _ (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (alt0_in23 _) 1) (by decide) (by decide))))).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
  -- Step 6: T4_AB (m + 3) [rel 1] on bottom m+3 disks + d0: 0 → 1
  have eq1011 : consBig 0 (shiftCfg 1 (alt0 (m + 2))) = shiftCfg 1 (alt4 (m + 3)) := by
    simp [alt4_succ, shiftCfg_consBig]
  have s11 : AWalk P_any (lenT32 (m + 3))
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 1 (alt4 (m + 3))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3))))))) := by
    have w := (((((((walk_T4_AB (m + 3)).shift 1).addTop 3).addTop 2).addTop 3).addTop 2).addTop 0).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg, shiftCfg_zero] using w
  have s11' : AWalk P_any (lenT32 (m + 3))
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (consBig 0 (shiftCfg 1 (alt0 (m + 2)))))))))
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3))))))) := by
    rw [eq1011]; exact s11
  have s12 : AWalk P_any 1
      (consBig 0 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3)))))))
      (consBig 1 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3))))))) :=
    (AWalk.step0 0 _ (clear_consBig (by decide) (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_consBig (by decide) (clear_of_in (B4_in23 _) (by decide) (by decide))))))).mono
      (fun _ _ _ => trivial)
  exact ((((((((((s1.trans s2).trans s3').trans s4).trans s5).trans s6).trans s7).trans s8).trans s9).trans s10).trans s11').trans s12

lemma walk_Step0_part2 (m : ℕ) :
    AWalk P_any
      ((tSeq (m + 5) - 1) + 1 + (tSeq (m + 5) - 1) + 1 + lenT23 (m + 3) + 1 + mLen m +
       (tSeq (m + 4) - 1) + 1 + lenT32 (m + 2) + 1 + lenT23 (m + 4) + 1 + lenT32 (m + 4))
      (consBig 1 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3)))))))
      (consBig 2 (consBig 3 (alt0 (m + 6)))) := by
  -- Steps 7, 8: TB4_23 (m + 1) + d2: 3 → 0 + TB4_32 (m + 1) [rel 3] + d1: 2 → 3
  have s13 : AWalk P_any (tSeq (m + 5) - 1)
      (consBig 1 (consBig 2 (consBig 3 (consBig 2 (consBig 3 (B4 (m + 3)))))))
      (consBig 1 (consBig 2 (consBig 3 (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 3)))))))) :=
    ((((walk_TB4_23 (m + 1)).addTop 3).addTop 2).addTop 1).mono (fun _ _ _ => trivial)
  have s14 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 3 (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 3))))))))
      (consBig 1 (consBig 2 (consBig 0 (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 3)))))))) :=
    (((AWalk.step0 3 _ (clear_of_in (shiftCfg_in (in23_consBig (Or.inr rfl) (in23_consBig (Or.inl rfl) (B4_in23 _))) 3)
      (by decide) (by decide))).addTop 2).addTop 1).mono (fun _ _ _ => trivial)
  have s15 : AWalk P_any (tSeq (m + 5) - 1)
      (consBig 1 (consBig 2 (consBig 0 (shiftCfg 3 (consBig 3 (consBig 2 (B4 (m + 3))))))))
      (consBig 1 (consBig 2 (consBig 0 (shiftCfg 2 (consBig 2 (consBig 3 (B4 (m + 3)))))))) := by
    have w := (((((walk_TB4_32 (m + 1)).shift 3).addTop 0).addTop 2).addTop 1).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s16 : AWalk P_any 1
      (consBig 1 (consBig 2 (consBig 0 (shiftCfg 2 (consBig 2 (consBig 3 (B4 (m + 3))))))))
      (consBig 1 (consBig 3 (consBig 0 (shiftCfg 2 (consBig 2 (consBig 3 (B4 (m + 3)))))))) :=
    ((AWalk.step0 2 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (in23_consBig (Or.inl rfl) (in23_consBig (Or.inr rfl) (B4_in23 _))) 2)
        (by decide) (by decide)))).addTop 1).mono (fun _ _ _ => trivial)
  -- Step 9: T4_BA (m + 3) [rel 2] + d4: 1 → 2
  have eq1617 : shiftCfg 2 (consBig 2 (consBig 3 (B4 (m + 3)))) =
      consBig 0 (consBig 1 (shiftCfg 2 (B4 (m + 3)))) := by
    simp [shiftCfg_consBig]
  have s17 : AWalk P_any (lenT23 (m + 3))
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 1 (shiftCfg 2 (B4 (m + 3))))))))
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 1 (shiftCfg 1 (alt4 (m + 3)))))))) := by
    have w := (((((((walk_T4_BA (m + 3)).shift 2).addTop 1).addTop 0).addTop 0).addTop 3).addTop 1).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s17' : AWalk P_any (lenT23 (m + 3))
      (consBig 1 (consBig 3 (consBig 0 (shiftCfg 2 (consBig 2 (consBig 3 (B4 (m + 3))))))))
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 1 (shiftCfg 1 (alt4 (m + 3)))))))) := by
    rw [eq1617]; exact s17
  have s18 : AWalk P_any 1
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 1 (shiftCfg 1 (alt4 (m + 3))))))))
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 2 (shiftCfg 1 (alt4 (m + 3)))))))) :=
    (((((AWalk.step0 1 _ (clear_of_in (shiftCfg_in (alt4_in23 _) 1) (by decide) (by decide))).addTop 0).addTop 0).addTop 3).addTop 1).mono
      (fun _ _ _ => trivial)
  -- Step 10: M m with frozen d1 = 3 inserted at pos 1!
  have s19 : AWalk P_any (mLen m)
      (consBig 1 (consBig 3 (consBig 0 (consBig 0 (consBig 2 (shiftCfg 1 (alt4 (m + 3))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 3 (B0 (m + 2)))))))) :=
    (AWalk.insertAt1 (p1 := 3) (by intro p hp; subst hp; decide) (walk_M m)).mono (fun _ _ _ => trivial)
  -- Step 11: T_del_B0 m on bottom m+3 disks + d4: 3 → 0
  have s20 : AWalk P_any (tSeq (m + 4) - 1)
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 3 (B0 (m + 2))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 1 (shiftCfg 3 (B0 (m + 2))))))))) := by
    have w := ((((((walk_T_del_B0 m).addTop 3).addTop 2).addTop 1).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
    have : shiftCfg 3 (consBig 2 (B0 (m + 2))) = consBig 1 (shiftCfg 3 (B0 (m + 2))) := by
      simp [shiftCfg_consBig]
    rwa [this] at w
  have s21 : AWalk P_any 1
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 3 (consBig 1 (shiftCfg 3 (B0 (m + 2)))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 3 (B0 (m + 2))))))))) :=
    (((((AWalk.step0 3 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B0_in23 _) 3) (by decide) (by decide)))).addTop 2).addTop 1).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
  -- Step 12: T0_BA (m + 2) [rel 3] + d3: 2 → 3
  have s22 : AWalk P_any (lenT32 (m + 2))
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 3 (B0 (m + 2)))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 2))))))))) := by
    have w := ((((((((walk_T0_BA (m + 2)).shift 3).addTop 1).addTop 0).addTop 2).addTop 1).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s23 : AWalk P_any 1
      (consBig 2 (consBig 3 (consBig 1 (consBig 2 (consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 2)))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 2))))))))) :=
    ((((AWalk.step0 2 _ (clear_consBig (by decide) (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (alt0_in23 _) 2) (by decide) (by decide))))).addTop 1).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
  -- Steps 13, 14: T0_AB (m + 4) [rel 2] + d2: 1 → 2 + T0_BA (m + 4) [rel 1]
  have eq2324 : consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 2)))) = shiftCfg 2 (alt0 (m + 4)) := by
    simp [alt0, shiftCfg_consBig]
  have s24 : AWalk P_any (lenT23 (m + 4))
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (shiftCfg 2 (alt0 (m + 4)))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (shiftCfg 1 (B0 (m + 4))))))) := by
    have w := ((((((walk_T0_AB (m + 4)).shift 2).addTop 3).addTop 1).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s24' : AWalk P_any (lenT23 (m + 4))
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (consBig 0 (consBig 1 (shiftCfg 2 (alt0 (m + 2)))))))))
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (shiftCfg 1 (B0 (m + 4))))))) := by
    rw [eq2324]; exact s24
  have s25 : AWalk P_any 1
      (consBig 2 (consBig 3 (consBig 1 (consBig 3 (shiftCfg 1 (B0 (m + 4)))))))
      (consBig 2 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 1 (B0 (m + 4))))))) :=
    (((AWalk.step0 1 _ (clear_consBig (by decide)
      (clear_of_in (shiftCfg_in (B0_in23 _) 1) (by decide) (by decide)))).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
  have s26 : AWalk P_any (lenT32 (m + 4))
      (consBig 2 (consBig 3 (consBig 2 (consBig 3 (shiftCfg 1 (B0 (m + 4)))))))
      (consBig 2 (consBig 3 (alt0 (m + 6)))) := by
    have w := ((((((walk_T0_BA (m + 4)).shift 1).addTop 3).addTop 2).addTop 3).addTop 2).mono
      (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg, shiftCfg_zero, alt0] using w
  exact ((((((((((((s13.trans s14).trans s15).trans s16).trans s17').trans s18).trans s19).trans s20).trans s21).trans s22).trans s23).trans s24').trans s25).trans s26

lemma step0_len_eq (m : ℕ) :
    ((3 * tSeq (m + 4) - 1) + 1 + (tSeq (m + 3) - 1) + 1 + (tSeq (m + 3) - 1) + 1 +
      lenT23 (m + 2) + 1 + lenT32 (m + 2) + 1 + lenT32 (m + 3) + 1) +
    ((tSeq (m + 5) - 1) + 1 + (tSeq (m + 5) - 1) + 1 + lenT23 (m + 3) + 1 + mLen m +
      (tSeq (m + 4) - 1) + 1 + lenT32 (m + 2) + 1 + lenT23 (m + 4) + 1 + lenT32 (m + 4)) =
    step0Len m := by
  rw [lenT23_ge2 (k := m + 2) (by omega), lenT32_ge2 (k := m + 2) (by omega),
      lenT32_ge2 (k := m + 3) (by omega), lenT23_ge2 (k := m + 3) (by omega),
      lenT23_ge2 (k := m + 4) (by omega), lenT32_ge2 (k := m + 4) (by omega)]
  simp only [mLen, step0Len]
  have r1 : tSeq (m + 6) = tSeq (m + 4) + 2 * tSeq (m + 3) + 2 * tSeq (m + 2) := by
    simpa only [show m + 1 + 5 = m + 6 by omega, show m + 1 + 3 = m + 4 by omega,
      show m + 1 + 2 = m + 3 by omega, show m + 1 + 1 = m + 2 by omega] using tSeq_rec (m + 1)
  have r0 := tSeq_rec m
  have hp2 := tSeq_pos (m + 2)
  have hp3 := tSeq_pos (m + 3)
  have hp4 := tSeq_pos (m + 4)
  have hp5 := tSeq_pos (m + 5)
  generalize tSeq (m + 6) = t6, tSeq (m + 5) = t5, tSeq (m + 4) = t4,
    tSeq (m + 3) = t3, tSeq (m + 2) = t2, tSeq (m + 1) = t1 at r1 r0 hp2 hp3 hp4 hp5 ⊢
  omega

lemma walk_Step0 (m : ℕ) :
    AWalk P_any (step0Len m)
      (consBig 0 (consBig 1 (alt0 (m + 6))))
      (consBig 2 (consBig 3 (alt0 (m + 6)))) :=
  ((walk_Step0_part1 m).trans (walk_Step0_part2 m)).castLen (step0_len_eq m)

/-! ### 7. Top-level walks `W0` (`0^n → alt0 n`) and `W4` (`0^n → alt4 n`) -/

lemma consBig_zero {n : ℕ} : consBig (0 : Fin 4) (fun _ : Fin n => 0) = (fun _ : Fin (n + 1) => 0) := by
  funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp

lemma walk_W0 : ∀ n ≥ 6, AWalk P_any (a0Seq n) (fun _ => 0) (alt0 n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    match n with
    | 6 =>
      have hw := awalk_of_runMovesList (P := P_any) (Pb := Pb_any) (fun _ _ _ => trivial)
        mvs_W0_6 [0, 0, 0, 0, 0, 0] [3, 2, 3, 2, 3, 2] rfl rfl (by decide)
      have h1 : (fun _ : Fin 6 => (0 : Fin 4)) = listToCfg [0, 0, 0, 0, 0, 0] rfl := by
        rw [zero_eq_listToCfg 6]; exact listToCfg_eq_of_eq (by decide)
      have h2 : alt0 6 = listToCfg [3, 2, 3, 2, 3, 2] rfl := by
        simp only [alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      rw [h1, h2]; exact hw
    | 7 =>
      have hw := awalk_of_runMovesList (P := P_any) (Pb := Pb_any) (fun _ _ _ => trivial)
        mvs_W0_7 [0, 0, 0, 0, 0, 0, 0] [2, 3, 2, 3, 2, 3, 2] rfl rfl (by decide)
      have h1 : (fun _ : Fin 7 => (0 : Fin 4)) = listToCfg [0, 0, 0, 0, 0, 0, 0] rfl := by
        rw [zero_eq_listToCfg 7]; exact listToCfg_eq_of_eq (by decide)
      have h2 : alt0 7 = listToCfg [2, 3, 2, 3, 2, 3, 2] rfl := by
        simp only [alt0]; rw [← listToCfg_nil]; simp only [consBig_listToCfg]; exact listToCfg_eq_of_eq (by decide)
      rw [h1, h2]; exact hw
    | m + 8 =>
      have hprev := ih (m + 6) (by omega) (by omega)
      have s1 : AWalk P_any (a0Seq (m + 6))
          (fun _ : Fin (m + 8) => 0) (consBig 0 (consBig 0 (alt0 (m + 6)))) := by
        have w := ((hprev.addTop 0).addTop 0).mono (fun _ _ _ => trivial)
        simpa [consBig_zero] using w
      have s2 : AWalk P_any 1
          (consBig 0 (consBig 0 (alt0 (m + 6)))) (consBig 0 (consBig 1 (alt0 (m + 6)))) :=
        ((AWalk.step0 0 _ (clear_of_in (alt0_in23 _) (by decide) (by decide))).addTop 0).mono
          (fun _ _ _ => trivial)
      have s3 := walk_Step0 m
      exact (s1.trans s2).trans s3

lemma walk_W4 (n : ℕ) (hn : 7 ≤ n) : AWalk P_any (a4Seq n) (fun _ => 0) (alt4 n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 7 := ⟨n - 7, by omega⟩
  have hprev := walk_W0 (m + 6) (by omega)
  have s1 : AWalk P_any (a0Seq (m + 6))
      (fun _ : Fin (m + 7) => 0) (consBig 0 (alt0 (m + 6))) := by
    have w := (hprev.addTop 0).mono (fun _ _ _ => trivial)
    simpa [consBig_zero] using w
  have s2 : AWalk P_any 1
      (consBig 0 (alt0 (m + 6))) (consBig 1 (alt0 (m + 6))) :=
    (AWalk.step0 0 _ (clear_of_in (alt0_in23 _) (by decide) (by decide))).mono (fun _ _ _ => trivial)
  have s3 : AWalk P_any (3 * tSeq (m + 4) - 1)
      (consBig 1 (alt0 (m + 6)))
      (consBig 1 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4)))))) :=
    ((walk_P0_AB (m + 2)).addTop 1).mono (fun _ _ _ => trivial)
  have s4 : AWalk P_any 1
      (consBig 1 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4))))))
      (consBig 2 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4)))))) :=
    (AWalk.step0 1 _ (clear_of_in (shiftCfg_in (in23_consBig (Or.inl rfl) (in23_consBig (Or.inr rfl) (B0_in23 _))) 1)
      (by decide) (by decide))).mono (fun _ _ _ => trivial)
  have s5 : AWalk P_any (3 * tSeq (m + 4) - 1)
      (consBig 2 (shiftCfg 1 (consBig 2 (consBig 3 (B0 (m + 4))))))
      (consBig 2 (shiftCfg 2 (alt0 (m + 6)))) := by
    have w := (((walk_P0_BA (m + 2)).shift 1).addTop 2).mono (fun _ _ _ => trivial)
    simpa [shiftCfg_shiftCfg] using w
  have s6 : AWalk P_any 1
      (consBig 2 (shiftCfg 2 (alt0 (m + 6))))
      (consBig 3 (shiftCfg 2 (alt0 (m + 6)))) :=
    (AWalk.step0 2 _ (clear_of_in (shiftCfg_in (alt0_in23 _) 2) (by decide) (by decide))).mono
      (fun _ _ _ => trivial)
  have s7 : AWalk P_any (hLen (m + 1))
      (consBig 3 (shiftCfg 2 (alt0 (m + 6))))
      (alt4 (m + 7)) := by
    have w := ((walk_H (m + 1)).addTop 3).mono (fun _ _ _ => trivial)
    rwa [← alt4_succ] at w
  have hall := (((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7
  have hlen :
      a0Seq (m + 6) + 1 + (3 * tSeq (m + 4) - 1) + 1 + (3 * tSeq (m + 4) - 1) + 1 + hLen (m + 1) =
      a4Seq (m + 7) := by
    simp only [hLen, a4Seq, show m + 7 - 1 = m + 6 by omega, show m + 7 - 3 = m + 4 by omega,
      show m + 7 - 4 = m + 3 by omega, show m + 7 - 6 = m + 1 by omega]
    have hp := tSeq_pos (m + 4)
    norm_num [Nat.add_assoc]
    omega
  exact hall.castLen hlen

/-! ### Final assembly of `OMA.R_oeis_a338024_R1.H2` -/

theorem proof_H2 : OMA.R_oeis_a338024_R1.H2 := by
  intro f hbase hrec n hn
  refine ⟨alt0 n, a0Seq n, a4Seq n, ?_, ?_, ?_, ?_⟩
  · intro i
    rcases alt0_in23 n i with h | h <;> rw [h] <;> decide
  · exact (walk_W0 n (by omega)).toWalk
  · have hr := (walk_W4 n hn).toWalk
    rwa [← reflCfg_alt0 n] at hr
  · exact a0_plus_a4_eq_f f hbase hrec n hn

end A338024H2

theorem OMA.solution : OMA.R_oeis_a338024_R1.H2 := A338024H2.proof_H2
