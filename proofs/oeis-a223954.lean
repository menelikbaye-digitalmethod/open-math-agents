import OMAStatements.S_oeis_a223954
import Mathlib

/-!
Proof of the empirical formula and Barker's conjectures for OEIS A223954
(Number of 7 X n 0..1 arrays with diagonals and antidiagonals unimodal and rows nondecreasing.).

Outline.
1. Generic part (namespace UG, proved for any number of rows): the array is read column by column.
   A line (row, diagonal or antidiagonal) is unimodal iff it has no valley; appending a column
   keeps every line valley-free iff no line that has already strictly descended rises again at the
   new cell (`UC_snoc`), and the descent flags update locally (`DS_snoc`). The state after a column
   is coded as a natural number (the column in base m plus one flag bit per line ending there), and
   the computable transition `okc`/`dc` is shown to match the semantics (`okc_stS`, `dc_stS`). This
   gives a(n + 1) as a sum of continuation counts `Wc n` over the admissible first columns
   (`count_eq`).
2. Certificate (checked by the kernel, `decide +kernel`): the list of the 1360 reachable states,
   their successor lists, a lumping of the states into 112 blocks with equal continuation counts,
   and the block tables up to length 16. From them, the pointwise identity
   Sum_i (-1)^i C(8, i) Wc (n + 8 - i) s = 0 for n >= 6 and every reachable s, hence the
   binomial recurrence for a(n), n >= 15.
3. The recurrence, the polynomial and the generating function follow from the recurrence and
   the computed values a(1), ..., a(17).
-/

namespace UG

open Finset

/-- Cells (i1, j1) and (i2, j2) (row, column) lie on a common line of type t:
0 a row, 1 a diagonal (i - j constant), 2 an antidiagonal (i + j constant). -/
def al (t i1 j1 i2 j2 : ℕ) : Prop :=
  (t = 0 ∧ i1 = i2) ∨ (t = 1 ∧ i1 + j2 = i2 + j1) ∨ (t = 2 ∧ i1 + j1 = i2 + j2)

instance (t i1 j1 i2 j2 : ℕ) : Decidable (al t i1 j1 i2 j2) := by unfold al; infer_instance

/-- The cell (i, j + 1) continues the line of type t through (p, j). -/
def PR (t i p : ℕ) : Prop := (t = 0 ∧ p = i) ∨ (t = 1 ∧ p + 1 = i) ∨ (t = 2 ∧ p = i + 1)

section Sem

variable {R m : ℕ}

/-- No valley along the lines of type t (arrays given by their columns). -/
def UC (t : ℕ) {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ j1 j2 j3 : Fin N, ∀ i1 i2 i3 : Fin R, j1 < j2 → j2 < j3 →
    al t i1 j1 i3 j3 → al t i2 j2 i3 j3 → ¬ (y j2 i2 < y j1 i1 ∧ y j2 i2 < y j3 i3)

/-- Rows nondecreasing. -/
def RN {N : ℕ} (y : Fin N → Fin R → Fin m) : Prop :=
  ∀ j1 j2 : Fin N, j1 ≤ j2 → ∀ i, y j1 i ≤ y j2 i

/-- The line of type t through the cell (p, N) of the last column has a strict descent. -/
def DS (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Prop :=
  ∃ j1 j2 : Fin (N + 1), ∃ i1 i2 : Fin R, j1 < j2 ∧ al t i1 j1 p N ∧ al t i2 j2 p N ∧
    y j2 i2 < y j1 i1

instance (t : ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (p : ℕ) : Decidable (DS t y p) := by
  unfold DS; infer_instance

lemma al_last {t p N : ℕ} {i2 : ℕ} (ht : t < 3) (h : al t i2 N p N) : i2 = p := by
  unfold al at h; omega

lemma al_pred {t i1 j1 i N : ℕ} (ht : t < 3) (hj : j1 ≤ N) (h : al t i1 j1 i (N + 1)) :
    ∃ p, PR t i p ∧ al t i1 j1 p N := by
  unfold al at h; unfold PR al
  rcases h with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
  · exact ⟨i, by omega, by omega⟩
  · exact ⟨i - 1, by omega, by omega⟩
  · exact ⟨i + 1, by omega, by omega⟩

lemma al_pred_bound {t i1 j1 i N p R : ℕ} (hi1 : i1 < R) (hi : i < R) (hj : j1 ≤ N)
    (hp : PR t i p) (h : al t i1 j1 p N) : p < R := by
  unfold PR at hp; unfold al at h; omega

lemma al_succ {t i1 j1 i N p : ℕ} (hp : PR t i p) (h : al t i1 j1 p N) : al t i1 j1 i (N + 1) := by
  unfold PR at hp; unfold al at h ⊢; omega

lemma al_self_succ {t i N p : ℕ} (hp : PR t i p) : al t p N i (N + 1) := by
  unfold PR at hp; unfold al; omega

lemma al_refl (t i N : ℕ) (ht : t < 3) : al t i N i N := by unfold al; omega

theorem UC_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔
      UC t y ∧ ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · intro j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
      have := h j1.castSucc j2.castSucc j3.castSucc i1 i2 i3 (by simpa using h12)
        (by simpa using h23) (by simpa using a1) (by simpa using a2)
      simpa using this
    · rintro i p hp ⟨⟨j1, j2, i1, i2, h12, a1, a2, hv⟩, hc⟩
      by_cases hj2 : (j2 : ℕ) = N
      · have hi2 : (i2 : ℕ) = p := al_last ht (hj2 ▸ a2)
        have e2 : j2 = Fin.last N := Fin.ext hj2
        have e3 : i2 = p := Fin.ext hi2
        subst e2 e3
        apply h j1.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i1 i2 i
          (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
          (by simpa using al_self_succ (N := N) hp)
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact ⟨hv, hc⟩
      · have hj2' : (j2 : ℕ) < N := by have := j2.isLt; omega
        by_cases hlt : y (Fin.last N) p < y j2 i2
        · apply h j2.castSucc (Fin.last N).castSucc (Fin.last (N + 1)) i2 p i
            (by rw [Fin.lt_iff_val_lt_val]; simp only [Fin.coe_castSucc, Fin.val_last]; omega) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a2)
            (by simpa using al_self_succ (N := N) hp)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hlt, hc⟩
        · push_neg at hlt
          apply h j1.castSucc j2.castSucc (Fin.last (N + 1)) i1 i2 i
            (Fin.castSucc_lt_castSucc_iff.2 h12) (Fin.castSucc_lt_last _) (by simpa using al_succ hp a1)
            (by simpa using al_succ hp a2)
          simp only [Fin.snoc_castSucc, Fin.snoc_last]
          exact ⟨hv, lt_of_le_of_lt hlt hc⟩
  · rintro ⟨h, hn⟩ j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    by_cases hj3 : (j3 : ℕ) = N + 1
    · have e3 : j3 = Fin.last (N + 1) := Fin.ext hj3
      subst e3
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < N + 1 := h23
      have hj1 : (j1 : ℕ) ≤ N := by omega
      have hj2 : (j2 : ℕ) ≤ N := by omega
      obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 (by simpa using a1)
      obtain ⟨p', hp', ap2⟩ := al_pred ht hj2 (by simpa using a2)
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      have hpR : p' < R := al_pred_bound i1.isLt i3.isLt hj1 hp ap1
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2]
      simp only [Fin.snoc_castSucc, Fin.snoc_last]
      rintro ⟨v1, v2⟩
      have hds : DS t y p' := ⟨j1', j2', i1, i2, show (j1 : ℕ) < j2 from k12,
        ap1, ap2, v1⟩
      have hnot := hn i3 ⟨p', hpR⟩ hp
      have hle : c i3 ≤ y (Fin.last N) ⟨p', hpR⟩ := by
        by_contra hh; push_neg at hh; exact hnot ⟨hds, hh⟩
      by_cases hj2N : (j2 : ℕ) = N
      · have : j2' = Fin.last N := Fin.ext hj2N
        have hi2 : (i2 : ℕ) = p' := al_last ht (by simpa [j2', hj2N] using ap2)
        have : i2 = ⟨p', hpR⟩ := Fin.ext hi2
        subst this
        rw [show j2' = Fin.last N from Fin.ext hj2N] at v2
        exact absurd (lt_of_lt_of_le v2 hle) (lt_irrefl _)
      · apply h j1' j2' (Fin.last N) i1 i2 ⟨p', hpR⟩ (show (j1 : ℕ) < j2 from k12)
          (show (j2 : ℕ) < N by omega) ap1 ap2
        exact ⟨v1, lt_of_lt_of_le v2 hle⟩
    · have hj3' : (j3 : ℕ) < N + 1 := by have := j3.isLt; omega
      have k12 : (j1 : ℕ) < j2 := h12
      have k23 : (j2 : ℕ) < j3 := h23
      let j1' : Fin (N + 1) := ⟨j1, by omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by omega⟩
      let j3' : Fin (N + 1) := ⟨j3, hj3'⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      have ej3 : j3 = j3'.castSucc := Fin.ext rfl
      rw [ej1, ej2, ej3]
      simp only [Fin.snoc_castSucc]
      exact h j1' j2' j3' i1 i2 i3 h12 h23 a1 a2

theorem DS_snoc (t : ℕ) (ht : t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m)
    (i : Fin R) :
    DS t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) i ↔
      ∃ p : Fin R, PR t i p ∧ (DS t y p ∨ c i < y (Fin.last N) p) := by
  constructor
  · rintro ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩
    have k12 : (j1 : ℕ) < j2 := h12
    have hj1 : (j1 : ℕ) ≤ N := by have := j2.isLt; omega
    obtain ⟨p, hp, ap1⟩ := al_pred ht hj1 a1
    have hpR : p < R := al_pred_bound i1.isLt i.isLt hj1 hp ap1
    refine ⟨⟨p, hpR⟩, hp, ?_⟩
    let j1' : Fin (N + 1) := ⟨j1, by omega⟩
    have ej1 : j1 = j1'.castSucc := Fin.ext rfl
    by_cases hj2 : (j2 : ℕ) = N + 1
    · have e2 : j2 = Fin.last (N + 1) := Fin.ext hj2
      have hi2 : (i2 : ℕ) = i := al_last ht (by simpa [hj2] using a2)
      have e2' : i2 = i := Fin.ext hi2
      subst e2 e2'
      rw [ej1] at hv
      simp only [Fin.snoc_castSucc, Fin.snoc_last] at hv
      by_cases hj1N : (j1 : ℕ) = N
      · right
        have hi1 : (i1 : ℕ) = p := al_last ht (by simpa [hj1N] using ap1)
        have : i1 = ⟨p, hpR⟩ := Fin.ext hi1
        subst this
        rwa [show j1' = Fin.last N from Fin.ext hj1N] at hv
      · by_cases hlt : c i2 < y (Fin.last N) ⟨p, hpR⟩
        · exact Or.inr hlt
        · left
          push_neg at hlt
          exact ⟨j1', Fin.last N, i1, ⟨p, hpR⟩, show (j1 : ℕ) < N by omega, ap1,
            al_refl t p N ht, lt_of_le_of_lt hlt hv⟩
    · left
      have hj2' : (j2 : ℕ) < N + 1 := by have := j2.isLt; omega
      let j2' : Fin (N + 1) := ⟨j2, hj2'⟩
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2] at hv
      simp only [Fin.snoc_castSucc] at hv
      obtain ⟨p', hp', ap2⟩ := al_pred ht (by omega : (j2 : ℕ) ≤ N) a2
      have hpp : p' = p := by unfold PR at hp hp'; omega
      subst hpp
      exact ⟨j1', j2', i1, i2, h12, ap1, ap2, hv⟩
  · rintro ⟨p, hp, hd | hc⟩
    · obtain ⟨j1, j2, i1, i2, h12, a1, a2, hv⟩ := hd
      refine ⟨j1.castSucc, j2.castSucc, i1, i2, by simpa using h12, by simpa using al_succ hp a1,
        by simpa using al_succ hp a2, ?_⟩
      simpa using hv
    · refine ⟨(Fin.last N).castSucc, Fin.last (N + 1), p, i, Fin.castSucc_lt_last _,
        by simpa using al_self_succ (N := N) hp, by simpa using al_refl t i (N + 1) ht, ?_⟩
      simpa using hc

theorem RN_snoc {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    RN (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔ RN y ∧ ∀ i, y (Fin.last N) i ≤ c i := by
  constructor
  · intro h
    refine ⟨fun j1 j2 hj i => ?_, fun i => ?_⟩
    · have := h j1.castSucc j2.castSucc (by simpa using hj) i
      simpa using this
    · have := h (Fin.last N).castSucc (Fin.last (N + 1)) (Fin.castSucc_lt_last _).le i
      simpa using this
  · rintro ⟨h, hl⟩ j1 j2 hj i
    by_cases hj2 : (j2 : ℕ) = N + 1
    · have e2 : j2 = Fin.last (N + 1) := Fin.ext hj2
      subst e2
      by_cases hj1 : (j1 : ℕ) = N + 1
      · have e1 : j1 = Fin.last (N + 1) := Fin.ext hj1
        subst e1; exact le_refl _
      · let j1' : Fin (N + 1) := ⟨j1, by have := j1.isLt; omega⟩
        have ej1 : j1 = j1'.castSucc := Fin.ext rfl
        rw [ej1]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        exact le_trans (h j1' (Fin.last N) (Fin.le_last _) i) (hl i)
    · have k12 : (j1 : ℕ) ≤ j2 := hj
      let j1' : Fin (N + 1) := ⟨j1, by have := j2.isLt; omega⟩
      let j2' : Fin (N + 1) := ⟨j2, by have := j2.isLt; omega⟩
      have ej1 : j1 = j1'.castSucc := Fin.ext rfl
      have ej2 : j2 = j2'.castSucc := Fin.ext rfl
      rw [ej1, ej2]
      simp only [Fin.snoc_castSucc]
      exact h j1' j2' hj i

end Sem

end UG

namespace UG

open Finset

section Gen

variable {R m : ℕ}

/-- The generic array condition: every column satisfies CO, rows are nondecreasing when rn,
and no line of a type in U has a valley. -/
def P (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin N → Fin R → Fin m) : Prop :=
  (∀ j, CO (y j)) ∧ (rn = true → RN y) ∧ ∀ t ∈ U, UC t y

/-- The condition on a new last column c. -/
def OK (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) {N : ℕ}
    (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) : Prop :=
  CO c ∧ (rn = true → ∀ i, y (Fin.last N) i ≤ c i) ∧
    ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i)

theorem P_snoc (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    P CO rn U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) ↔ P CO rn U y ∧ OK CO rn U y c := by
  unfold P OK
  rw [Fin.forall_fin_succ']
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  have hr : (rn = true → RN (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (rn = true → RN y) ∧ (rn = true → ∀ i, y (Fin.last N) i ≤ c i) := by
    rw [RN_snoc]
    constructor
    · intro h; exact ⟨fun h1 => (h h1).1, fun h1 => (h h1).2⟩
    · intro h h1; exact ⟨h.1 h1, h.2 h1⟩
  have hu : (∀ t ∈ U, UC t (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)) ↔
      (∀ t ∈ U, UC t y) ∧
        ∀ t ∈ U, ∀ i p : Fin R, PR t i p → ¬ (DS t y p ∧ y (Fin.last N) p < c i) := by
    constructor
    · intro h
      exact ⟨fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).1,
        fun t ht => ((UC_snoc t (hU t ht) y c).1 (h t ht)).2⟩
    · intro h t ht
      exact (UC_snoc t (hU t ht) y c).2 ⟨h.1 t ht, h.2 t ht⟩
  rw [hr, hu]
  tauto

theorem P_one (CO : (Fin R → Fin m) → Prop) (rn : Bool) (U : List ℕ)
    (y : Fin 1 → Fin R → Fin m) : P CO rn U y ↔ CO (y 0) := by
  unfold P
  constructor
  · rintro ⟨h, -, -⟩; exact h 0
  · intro h
    refine ⟨fun j => by rw [Fin.fin_one_eq_zero j]; exact h, fun _ => ?_, fun t _ => ?_⟩
    · intro j1 j2 _ i
      rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2]
    · intro j1 j2 _ _ _ _ h12
      rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
      exact absurd h12 (lt_irrefl _)

lemma DS_one (t : ℕ) (y : Fin 1 → Fin R → Fin m) (p : ℕ) : ¬ DS t y p := by
  rintro ⟨j1, j2, -, -, h12, -⟩
  rw [Fin.fin_one_eq_zero j1, Fin.fin_one_eq_zero j2] at h12
  exact lt_irrefl _ h12

/-! Codes. -/

def dg (m c i : ℕ) : ℕ := c / m ^ i % m

def ccode (v : Fin R → Fin m) : ℕ := (finFunctionFinEquiv v : ℕ)

lemma ccode_lt (v : Fin R → Fin m) : ccode v < m ^ R := (finFunctionFinEquiv v).isLt

lemma dg_ccode (v : Fin R → Fin m) (i : Fin R) : dg m (ccode v) i = v i := by
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv v) i
  rw [Equiv.symm_apply_apply] at this
  rw [this]; rfl

lemma ccode_inj {v w : Fin R → Fin m} (h : ccode v = ccode w) : v = w := by
  have : finFunctionFinEquiv v = finFunctionFinEquiv w := Fin.ext h
  exact finFunctionFinEquiv.injective this

/-- The flags of y: bit t * R + p says that the line of type t ∈ U through (p, last) descends. -/
def gS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : Fin (3 * R) → Fin 2 :=
  fun q => if (q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R) then 1 else 0

/-- The code of the state after y: last column and flags. -/
def stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) : ℕ :=
  ccode (y (Fin.last N)) + m ^ R * (finFunctionFinEquiv (gS U y) : ℕ)

def fb (R m s q : ℕ) : Bool := s / m ^ R / 2 ^ q % 2 == 1

def vb (R t i : ℕ) : Bool := t == 0 || (t == 1 && decide (0 < i)) || (t == 2 && decide (i + 1 < R))

def pv (t i : ℕ) : ℕ := if t = 0 then i else if t = 1 then i - 1 else i + 1

def allB (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => allB f n && f n

def bsum (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => bsum f n + if f n then 2 ^ n else 0

def okc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (s c : ℕ) : Bool :=
  COc c && (!rn || allB (fun i => decide (dg m (s % m ^ R) i ≤ dg m c i)) R) &&
    U.all (fun t => allB (fun i => !(vb R t i) ||
      !(fb R m s (t * R + pv t i) && decide (dg m (s % m ^ R) (pv t i) < dg m c i))) R)

def nfl (R m : ℕ) (U : List ℕ) (s c q : ℕ) : Bool :=
  U.contains (q / R) && vb R (q / R) (q % R) &&
    (fb R m s ((q / R) * R + pv (q / R) (q % R)) ||
      decide (dg m c (q % R) < dg m (s % m ^ R) (pv (q / R) (q % R))))

def dc (R m : ℕ) (U : List ℕ) (s c : ℕ) : ℕ := c + m ^ R * bsum (nfl R m U s c) (3 * R)

lemma allB_iff (f : ℕ → Bool) (n : ℕ) : allB f n = true ↔ ∀ i < n, f i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    simp only [allB, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
      · exact h1 i h
      · rw [h]; exact h2
    · intro h; exact ⟨fun i hi => h i (by omega), h n (by omega)⟩

lemma bsum_eq (f : ℕ → Bool) (n : ℕ) : bsum f n = ∑ i ∈ range n, if f i then 2 ^ i else 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [bsum, ih, Finset.sum_range_succ]

lemma vb_pv (R t i : ℕ) (ht : t < 3) (hi : i < R) (p : ℕ) :
    (PR t i p ∧ p < R) ↔ (vb R t i = true ∧ p = pv t i) := by
  unfold PR vb pv
  rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2) with h | h | h <;> subst h <;> simp <;> omega

lemma stS_mod (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) :
    stS U y % m ^ R = ccode (y (Fin.last N)) := by
  unfold stS
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ccode_lt _)]

lemma fb_stS (U : List ℕ) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (q : Fin (3 * R)) :
    fb R m (stS U y) q = decide ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) y ((q : ℕ) % R)) := by
  have hm : 0 < m ^ R := by
    have := ccode_lt (y (Fin.last N)); omega
  unfold fb stS
  rw [Nat.add_mul_div_left _ _ hm, Nat.div_eq_of_lt (ccode_lt _), zero_add]
  have := finFunctionFinEquiv_symm_apply_val (finFunctionFinEquiv (gS U y)) q
  rw [Equiv.symm_apply_apply] at this
  rw [← this]
  unfold gS
  split_ifs with h <;> simp [h]

theorem okc_stS (CO : (Fin R → Fin m) → Prop) (COc : ℕ → Bool)
    (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)
    {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m) (c : Fin R → Fin m) :
    okc R m COc rn U (stS U y) (ccode c) = true ↔ OK CO rn U y c := by
  unfold okc OK
  simp only [Bool.and_eq_true, hCO, stS_mod]
  rw [and_assoc]
  apply and_congr (Iff.rfl)
  apply and_congr
  · cases rn
    · simp
    · simp only [Bool.not_true, Bool.false_or, allB_iff, decide_eq_true_eq, forall_const]
      constructor
      · intro h i
        have := h i i.isLt
        rw [dg_ccode, dg_ccode] at this
        exact this
      · intro h i hi
        have := h ⟨i, hi⟩
        rw [show i = ((⟨i, hi⟩ : Fin R) : ℕ) from rfl, dg_ccode, dg_ccode]
        exact this
  · simp only [List.all_eq_true, allB_iff]
    apply forall_congr'; intro t
    apply forall_congr'; intro htU
    have ht := hU t htU
    constructor
    · intro h i p hp ⟨hd, hc⟩
      have hpR : (p : ℕ) < R := p.isLt
      obtain ⟨hvb, hpe⟩ := (vb_pv R t i ht i.isLt p).1 ⟨hp, hpR⟩
      have := h i i.isLt
      rw [hvb, ← hpe] at this
      have hq : t * R + p < 3 * R := by
        have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨t * R + p, hq⟩
      simp only at hfb
      have e1 : (t * R + p) / R = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpR, zero_add]
      have e2 : (t * R + p) % R = p := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rw [hfb] at this
      have hdg1 : dg m (ccode (y (Fin.last N))) p = y (Fin.last N) p := dg_ccode _ p
      have hdg2 : dg m (ccode c) i = c i := dg_ccode _ i
      rw [hdg1, hdg2] at this
      simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
        decide_eq_false_iff_not] at this
      rcases this with h1 | h1
      · exact h1 ⟨htU, hd⟩
      · exact h1 hc
    · intro h i hi
      cases hv : vb R t i
      · simp
      · simp only [Bool.not_true, Bool.false_or, Bool.not_eq_true', Bool.and_eq_false_iff,
          decide_eq_false_iff_not]
        have hpe : pv t i < R ∧ PR t i (pv t i) := by
          have := (vb_pv R t i ht hi (pv t i)).2 ⟨hv, rfl⟩
          exact ⟨this.2, this.1⟩
        have hq : t * R + pv t i < 3 * R := by
          have : t * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
          omega
        have hfb := fb_stS U y ⟨t * R + pv t i, hq⟩
        simp only at hfb
        have e1 : (t * R + pv t i) / R = t := by
          rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hpe.1, zero_add]
        have e2 : (t * R + pv t i) % R = pv t i := by
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpe.1]
        rw [e1, e2] at hfb
        rw [hfb]
        have hdg1 : dg m (ccode (y (Fin.last N))) (pv t i) = y (Fin.last N) ⟨pv t i, hpe.1⟩ :=
          dg_ccode _ ⟨pv t i, hpe.1⟩
        have hdg2 : dg m (ccode c) i = c ⟨i, hi⟩ := dg_ccode _ ⟨i, hi⟩
        rw [hdg1, hdg2]
        have := h ⟨i, hi⟩ ⟨pv t i, hpe.1⟩ hpe.2
        by_cases hd : t ∈ U ∧ DS t y (pv t i)
        · right
          intro hc
          exact this ⟨hd.2, hc⟩
        · left
          simpa using hd

theorem dc_stS (U : List ℕ) (hU : ∀ t ∈ U, t < 3) {N : ℕ} (y : Fin (N + 1) → Fin R → Fin m)
    (c : Fin R → Fin m) :
    dc R m U (stS U y) (ccode c) = stS U (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m) := by
  unfold dc
  conv_rhs => unfold stS
  simp only [Fin.snoc_last]
  congr 2
  rw [bsum_eq, finFunctionFinEquiv_apply, ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro q _
  have hR : 0 < R := by have := q.isLt; omega
  have hqR : (q : ℕ) % R < R := Nat.mod_lt _ hR
  have ht3 : (q : ℕ) / R < 3 := by
    have := q.isLt
    exact Nat.div_lt_of_lt_mul (by linarith)
  have key : nfl R m U (stS U y) (ccode c) q = true ↔
      ((q : ℕ) / R ∈ U ∧ DS ((q : ℕ) / R) (Fin.snoc y c : Fin (N + 2) → Fin R → Fin m)
        ((q : ℕ) % R)) := by
    have hds := DS_snoc ((q : ℕ) / R) ht3 y c ⟨(q : ℕ) % R, hqR⟩
    simp only at hds
    rw [hds]
    unfold nfl
    simp only [Bool.and_eq_true, Bool.or_eq_true, List.contains_iff_mem, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hU', hv⟩, hor⟩
      have hp := (vb_pv R _ _ ht3 hqR (pv ((q : ℕ) / R) ((q : ℕ) % R))).2 ⟨hv, rfl⟩
      refine ⟨hU', ⟨_, hp.2⟩, hp.1, ?_⟩
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hp.2, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hp.2]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · rw [hfb] at h1
        simp only [decide_eq_true_eq] at h1
        exact Or.inl h1.2
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hp.2⟩] at h1
        exact h1
    · rintro ⟨hU', ⟨p, hpR⟩, hp, hor⟩
      have hv := (vb_pv R _ _ ht3 hqR p).1 ⟨hp, hpR⟩
      refine ⟨⟨hU', hv.1⟩, ?_⟩
      have hpe : p = pv ((q : ℕ) / R) ((q : ℕ) % R) := hv.2
      subst hpe
      have hq : (q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R) < 3 * R := by
        have : (q : ℕ) / R * R ≤ 2 * R := Nat.mul_le_mul_right _ (by omega)
        omega
      have hfb := fb_stS U y ⟨_, hq⟩
      simp only at hfb
      have e1 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) / R = (q : ℕ) / R := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR, Nat.div_eq_of_lt hpR, zero_add]
      have e2 : ((q : ℕ) / R * R + pv ((q : ℕ) / R) ((q : ℕ) % R)) % R =
          pv ((q : ℕ) / R) ((q : ℕ) % R) := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hpR]
      rw [e1, e2] at hfb
      rcases hor with h1 | h1
      · left
        rw [hfb]
        simp only [decide_eq_true_eq]
        exact ⟨hU', h1⟩
      · right
        rw [stS_mod, dg_ccode c ⟨_, hqR⟩, dg_ccode _ ⟨_, hpR⟩]
        exact h1
  unfold gS
  by_cases h : nfl R m U (stS U y) (ccode c) q = true
  · rw [if_pos h, if_pos (key.1 h)]; simp
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]; simp

end Gen

end UG

namespace UG

open Finset

section Count

variable {R m : ℕ} (CO : (Fin R → Fin m) → Prop) [DecidablePred CO] (COc : ℕ → Bool)
  (hCO : ∀ v, COc (ccode v) = true ↔ CO v) (rn : Bool) (U : List ℕ) (hU : ∀ t ∈ U, t < 3)

instance instDecP {N : ℕ} (y : Fin N → Fin R → Fin m) : Decidable (P CO rn U y) := by
  unfold P UC RN; infer_instance

/-- Arrays of width N + 1 satisfying P, weighted by g of their final state. -/
def Cnt (N : ℕ) (g : ℕ → ℕ) : ℕ :=
  ∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then g (stS U y) else 0

lemma sum_range_list (f : ℕ → ℕ) (B : ℕ) : ∑ i ∈ range B, f i = ((List.range B).map f).sum := by
  induction B with
  | zero => rfl
  | succ n ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append, ih]; simp

lemma sum_col (f : ℕ → ℕ) :
    ∑ c : Fin R → Fin m, f (ccode c) = ((List.range (m ^ R)).map f).sum := by
  rw [← sum_range_list, ← Fin.sum_univ_eq_sum_range]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun c => rfl)

include hCO hU in
theorem Cnt_succ (N : ℕ) (g : ℕ → ℕ) :
    Cnt CO rn U (N + 1) g = Cnt CO rn U N (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then g (dc R m U s c) else 0)).sum) := by
  unfold Cnt
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ => Fin R → Fin m))
    (fun p => if P CO rn U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m) then
      g (stS U (Fin.snoc p.2 p.1 : Fin (N + 2) → Fin R → Fin m)) else 0) _ (fun p => rfl)]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  by_cases hy : P CO rn U y
  · rw [if_pos hy]
    beta_reduce
    rw [← sum_col]
    apply Finset.sum_congr rfl
    intro c _
    rw [dc_stS U hU y c]
    by_cases hc : OK CO rn U y c
    · rw [if_pos ((P_snoc CO rn U hU y c).2 ⟨hy, hc⟩),
        if_pos ((okc_stS CO COc hCO rn U hU y c).2 hc)]
    · rw [if_neg (fun h => hc ((P_snoc CO rn U hU y c).1 h).2),
        if_neg (fun h => hc ((okc_stS CO COc hCO rn U hU y c).1 h))]
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro c _
    rw [if_neg (fun h => hy ((P_snoc CO rn U hU y c).1 h).1)]

/-- Continuation counts on codes. -/
def Wc (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | j + 1, s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum

include hCO hU in
theorem Cnt_W (N j : ℕ) :
    Cnt CO rn U N (Wc R m COc rn U j) = Cnt CO rn U 0 (Wc R m COc rn U (N + j)) := by
  induction N generalizing j with
  | zero => simp
  | succ N ih =>
    rw [Cnt_succ CO COc hCO rn U hU]
    have : (fun s => ((List.range (m ^ R)).map (fun c =>
      if okc R m COc rn U s c = true then Wc R m COc rn U j (dc R m U s c) else 0)).sum) =
        Wc R m COc rn U (j + 1) := rfl
    rw [this, ih, show N + (j + 1) = N + 1 + j by omega]

include hCO in
theorem Cnt_zero (g : ℕ → ℕ) :
    Cnt CO rn U 0 g = ((List.range (m ^ R)).map (fun k => if COc k = true then g k else 0)).sum := by
  unfold Cnt
  rw [← sum_col]
  refine Fintype.sum_equiv (Equiv.funUnique (Fin 1) (Fin R → Fin m)) _ _ (fun y => ?_)
  have hy : y = fun _ => y 0 := by funext j; rw [Fin.fin_one_eq_zero j]
  have hst : stS U y = ccode (y 0) := by
    unfold stS
    have : gS U y = fun _ => 0 := by
      funext q; unfold gS; rw [if_neg (fun h => DS_one _ y _ h.2)]
    rw [this, finFunctionFinEquiv_apply]
    simp
  simp only [Equiv.funUnique_apply, Function.eval]
  rw [show (default : Fin 1) = 0 from rfl, hst]
  by_cases h : CO (y 0)
  · rw [if_pos ((P_one CO rn U y).2 h), if_pos ((hCO _).2 h)]
  · rw [if_neg (fun h' => h ((P_one CO rn U y).1 h')), if_neg (fun h' => h ((hCO _).1 h'))]

include hCO hU in
theorem count_eq (N : ℕ) :
    (univ.filter (fun y : Fin (N + 1) → Fin R → Fin m => P CO rn U y)).card =
      ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum := by
  rw [Finset.card_filter]
  have : (∑ y : Fin (N + 1) → Fin R → Fin m, if P CO rn U y then 1 else 0) =
      Cnt CO rn U N (Wc R m COc rn U 0) := rfl
  rw [this, Cnt_W CO COc hCO rn U hU, Cnt_zero CO COc hCO, Nat.add_zero]

end Count

/-! The certificate. -/

def gL (L : List ℕ) (i : ℕ) : ℕ := L.getD i 0

lemma flt_sum (L : List ℕ) (p : ℕ → Bool) (g : ℕ → ℕ) (f : ℕ → ℕ) :
    (L.map (fun c => if p c = true then f (g c) else 0)).sum =
      ((L.filterMap (fun c => if p c = true then some (g c) else none)).map f).sum := by
  induction L with
  | nil => rfl
  | cons a L ih => by_cases h : p a = true <;> simp [List.filterMap_cons, h, ih]

def Lin (cs : List (ℕ × ℕ)) (F : ℕ → ℕ) (n : ℕ) : ℕ := (cs.map (fun p => p.1 * F (n + p.2))).sum

lemma Lin_sum (cs : List (ℕ × ℕ)) (L : List ℕ) (G : ℕ → ℕ → ℕ) (n : ℕ) :
    Lin cs (fun j => (L.map (fun t => G t j)).sum) n = (L.map (fun t => Lin cs (G t) n)).sum := by
  induction cs with
  | nil => simp [Lin]
  | cons p cs ih =>
    unfold Lin at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, ← List.sum_map_mul_left]
    simp only [List.map_cons, List.sum_cons]
    rw [← List.sum_map_add]

section Cert

variable (R m : ℕ) (COc : ℕ → Bool) (rn : Bool) (U : List ℕ) (RL : List ℕ) (SI : List (List ℕ))
  (BL : List ℕ) (BS : List (List ℕ)) (VT : List (List ℕ)) (NS NB : ℕ)

def c1 (idx : ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun c =>
    if okc R m COc rn U (gL RL idx) c = true then some (dc R m U (gL RL idx) c) else none)) ==
      (SI.getD idx []).map (gL RL) && (SI.getD idx []).all (fun t => decide (t < NS))

def chk1 : Bool := (List.range NS).all (c1 R m COc rn U RL SI NS)

lemma all_split (f : ℕ → Bool) (a k n : ℕ) (h1 : (List.range' a k).all f = true)
    (h2 : (List.range' (a + k) n).all f = true) : (List.range' a (k + n)).all f = true := by
  rw [List.all_eq_true] at h1 h2 ⊢
  intro x hx
  rw [List.mem_range'_1] at hx
  by_cases hxa : x < a + k
  · exact h1 x (List.mem_range'_1.2 ⟨hx.1, hxa⟩)
  · exact h2 x (List.mem_range'_1.2 ⟨by omega, by omega⟩)

lemma chk1_of (h : (List.range' 0 NS).all (c1 R m COc rn U RL SI NS) = true) :
    chk1 R m COc rn U RL SI NS = true := by
  unfold chk1; rw [List.range_eq_range']; exact h

def c2 : ℕ → Bool := fun idx =>
  decide (gL BL idx < NB) && ((SI.getD idx []).map (gL BL)).isPerm (BS.getD (gL BL idx) [])

def chk2 : Bool := (List.range NS).all (c2 SI BL BS NB)

lemma chk2_of (h : (List.range' 0 NS).all (c2 SI BL BS NB) = true) : chk2 SI BL BS NS NB = true := by
  unfold chk2; rw [List.range_eq_range']; exact h

def chkV (J : ℕ) : Bool :=
  (List.range NB).all (fun b => gL (VT.getD 0 []) b == 1) &&
    (List.range J).all (fun j => (List.range NB).all (fun b =>
      gL (VT.getD (j + 1) []) b == ((BS.getD b []).map (gL (VT.getD j []))).sum))

lemma W_succ (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) (j : ℕ) :
    Wc R m COc rn U (j + 1) (gL RL idx) =
      ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, beq_iff_eq] at h
  rw [Wc, flt_sum, h.1, List.map_map]
  rfl

lemma W_SI_lt (h1 : chk1 R m COc rn U RL SI NS = true) (idx : ℕ) (hi : idx < NS) :
    ∀ t ∈ SI.getD idx [], t < NS := by
  unfold chk1 at h1
  rw [List.all_eq_true] at h1
  have h := h1 idx (List.mem_range.2 hi)
  unfold c1 at h
  rw [Bool.and_eq_true, List.all_eq_true] at h
  intro t ht
  simpa using h.2 t ht

theorem W_eq_V (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) :
    ∀ j ≤ J, ∀ idx < NS, Wc R m COc rn U j (gL RL idx) = gL (VT.getD j []) (gL BL idx) := by
  unfold chk2 c2 at h2
  unfold chkV at hV
  rw [List.all_eq_true] at h2
  rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hV
  intro j
  induction j with
  | zero =>
    intro _ idx hi
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := hV.1 _ (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]; rfl
  | succ j ih =>
    intro hj idx hi
    rw [W_succ R m COc rn U RL SI NS h1 idx hi]
    have hb := h2 idx (List.mem_range.2 hi)
    rw [Bool.and_eq_true, decide_eq_true_eq, List.isPerm_iff] at hb
    have e : ((SI.getD idx []).map (fun t => Wc R m COc rn U j (gL RL t))).sum =
        (((SI.getD idx []).map (gL BL)).map (gL (VT.getD j []))).sum := by
      rw [List.map_map]
      congr 1
      apply List.map_congr_left
      intro t ht
      exact ih (by omega) t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)
    rw [e, (hb.2.map _).sum_eq]
    have := List.all_eq_true.1 (hV.2 j (List.mem_range.2 (by omega))) (gL BL idx)
      (List.mem_range.2 hb.1)
    rw [beq_iff_eq] at this
    rw [this]

def chkI (LC RC : List (ℕ × ℕ)) (e : ℕ) : Bool :=
  (List.range NB).all (fun b =>
    Lin LC (fun j => gL (VT.getD j []) b) e == Lin RC (fun j => gL (VT.getD j []) b) e)

theorem W_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) :
    ∀ n, ∀ idx < NS, Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) =
      Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + n) := by
  intro n
  induction n with
  | zero =>
    intro idx hi
    have hWV := W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV
    have hb : gL BL idx < NB := by
      unfold chk2 c2 at h2; rw [List.all_eq_true] at h2
      have := h2 idx (List.mem_range.2 hi)
      rw [Bool.and_eq_true, decide_eq_true_eq] at this
      exact this.1
    unfold chkI at hI
    rw [List.all_eq_true] at hI
    have := hI _ (List.mem_range.2 hb)
    rw [beq_iff_eq] at this
    have eL : Lin LC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin LC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_left _ hp)) idx hi]
    have eR : Lin RC (fun j => Wc R m COc rn U j (gL RL idx)) (e + 0) =
        Lin RC (fun j => gL (VT.getD j []) (gL BL idx)) e := by
      unfold Lin; congr 1; apply List.map_congr_left; intro p hp
      dsimp only
      rw [Nat.add_zero, hWV _ (hJ p (List.mem_append_right _ hp)) idx hi]
    rw [eL, eR, this]
  | succ n ih =>
    intro idx hi
    have key : ∀ cs : List (ℕ × ℕ), Lin cs (fun j => Wc R m COc rn U j (gL RL idx)) (e + (n + 1)) =
        ((SI.getD idx []).map (fun t => Lin cs (fun j => Wc R m COc rn U j (gL RL t)) (e + n))).sum := by
      intro cs
      rw [← Lin_sum]
      unfold Lin
      congr 1
      apply List.map_congr_left
      intro p _
      dsimp only
      rw [show e + (n + 1) + p.2 = (e + n + p.2) + 1 by omega,
        W_succ R m COc rn U RL SI NS h1 idx hi]
    rw [key, key]
    congr 1
    apply List.map_congr_left
    intro t ht
    exact ih t (W_SI_lt R m COc rn U RL SI NS h1 idx hi t ht)

/-- The total counts. -/
def Ac (N : ℕ) : ℕ :=
  ((List.range (m ^ R)).map (fun k => if COc k = true then Wc R m COc rn U N k else 0)).sum

def chk3 (IL : List ℕ) : Bool :=
  ((List.range (m ^ R)).filterMap (fun k => if COc k = true then some k else none)) ==
    IL.map (gL RL) && IL.all (fun t => decide (t < NS))

lemma Ac_IL (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ) :
    Ac R m COc rn U N = (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
  unfold chk3 at h3
  rw [Bool.and_eq_true, beq_iff_eq] at h3
  unfold Ac
  have e := flt_sum (List.range (m ^ R)) COc (fun k => k) (Wc R m COc rn U N)
  rw [e, h3.1, List.map_map]
  rfl

theorem A_ident (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (LC RC : List (ℕ × ℕ)) (e : ℕ)
    (hI : chkI VT NB LC RC e = true) (hJ : ∀ p ∈ LC ++ RC, e + p.2 ≤ J) (IL : List ℕ)
    (h3 : chk3 R m COc RL NS IL = true) (n : ℕ) :
    Lin LC (Ac R m COc rn U) (e + n) = Lin RC (Ac R m COc rn U) (e + n) := by
  have hA : Ac R m COc rn U = fun N => (IL.map (fun t => Wc R m COc rn U N (gL RL t))).sum := by
    funext N; exact Ac_IL R m COc rn U RL NS IL h3 N
  rw [hA, Lin_sum, Lin_sum]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_ident R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV LC RC e hI hJ n t this

theorem A_val (J : ℕ) (h1 : chk1 R m COc rn U RL SI NS = true) (h2 : chk2 SI BL BS NS NB = true)
    (hV : chkV BS VT NB J = true) (IL : List ℕ) (h3 : chk3 R m COc RL NS IL = true) (N : ℕ)
    (hN : N ≤ J) :
    Ac R m COc rn U N = (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum := by
  rw [Ac_IL R m COc rn U RL NS IL h3]
  congr 1
  apply List.map_congr_left
  intro t ht
  have : t < NS := by
    unfold chk3 at h3; rw [Bool.and_eq_true, List.all_eq_true] at h3
    simpa using h3.2 t ht
  exact W_eq_V R m COc rn U RL SI BL BS VT NS NB J h1 h2 hV N hN t this

end Cert

end UG

namespace PA223954

open OMA.S_oeis_a223954 UG PowerSeries

def CO (_v : Fin 7 → Fin 2) : Prop := True

instance : DecidablePred CO := fun _ => instDecidableTrue

def COc (_c : ℕ) : Bool := true

theorem hCO (v : Fin 7 → Fin 2) : COc (ccode v) = true ↔ CO v := by simp [COc, CO]

theorem hU : ∀ t ∈ ([1, 2] : List ℕ), t < 3 := by decide

theorem uc_anti {n : ℕ} (x : Fin 7 → Fin n → Fin 2) : AntidiagUnimodal x ↔ UC 2 (fun j i => x i j) := by
  constructor
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    exact h i1 i2 i3 j1 j2 j3 h12 h23 (by unfold al at a1 a2; omega) (by unfold al at a1 a2; omega)
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 e1 e2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al; omega) (by unfold al; omega)

theorem uc_diag {n : ℕ} (x : Fin 7 → Fin n → Fin 2) : DiagUnimodal x ↔ UC 1 (fun j i => x i j) := by
  constructor
  · intro h j1 j2 j3 i1 i2 i3 h12 h23 a1 a2
    exact h i1 i2 i3 j1 j2 j3 h12 h23 (by unfold al at a1 a2; omega) (by unfold al at a1 a2; omega)
  · intro h i1 i2 i3 j1 j2 j3 h12 h23 e1 e2
    exact h j1 j2 j3 i1 i2 i3 h12 h23 (by unfold al; omega) (by unfold al; omega)

theorem rn_iff {n : ℕ} (x : Fin 7 → Fin n → Fin 2) : (∀ i, Monotone (x i)) ↔ RN (fun j i => x i j) := by
  constructor
  · intro h j1 j2 hj i; exact h i hj
  · intro h i j1 j2 hj; exact h j1 j2 hj i

theorem good_iff {n : ℕ} (x : Fin 7 → Fin n → Fin 2) : Good x ↔ P CO true [1, 2] (fun j i => x i j) := by
  unfold Good P
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, CO,
    forall_const, true_and, implies_true, eq_self_iff_true, true_implies, uc_diag, uc_anti, rn_iff]
  tauto

theorem a_eq (N : ℕ) : a (N + 1) = Ac 7 2 COc true [1, 2] N := by
  rw [a, Ac, ← count_eq CO COc hCO true [1, 2] hU N]
  apply Finset.card_equiv (Equiv.piComm _)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact good_iff x

set_option maxRecDepth 100000 in
def RL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 32769, 32773, 32777,
    32781, 32785, 32789, 32793, 32797, 32801, 32805, 32809, 32813, 32817, 32821, 32825, 32829,
    32833, 32837, 32841, 32845, 32849, 32853, 32857, 32861, 32865, 32869, 32873, 32877, 32881,
    32885, 32889, 32893, 2162690, 65539, 2097158, 2162698, 65547, 2097166, 2162706, 65555, 2097174,
    2162714, 65563, 2097182, 2162722, 65571, 2097190, 2162730, 65579, 2097198, 2162738, 65587,
    2097206, 2162746, 65595, 2097214, 2162754, 65603, 2097222, 2162762, 65611, 2097230, 2162770,
    65619, 2097238, 2162778, 65627, 2097246, 2162786, 65635, 2097254, 2162794, 65643, 2097262,
    2162802, 65651, 2097270, 2162810, 65659, 2097278, 4325380, 4325381, 131078, 131079, 4194316,
    4194317, 4325396, 4325397, 131094, 131095, 4194332, 4194333, 4325412, 4325413, 131110, 131111,
    4194348, 4194349, 4325428, 4325429, 131126, 131127, 4194364, 4194365, 4325444, 4325445, 131142,
    131143, 4194380, 4194381, 4325460, 4325461, 131158, 131159, 4194396, 4194397, 4325476, 4325477,
    131174, 131175, 4194412, 4194413, 4325492, 4325493, 131190, 131191, 4194428, 4194429, 4358149,
    4227085, 4358165, 4227101, 4358181, 4227117, 4358197, 4227133, 4358213, 4227149, 4358229,
    4227165, 4358245, 4227181, 4358261, 4227197, 2228230, 2228246, 2228262, 2228278, 2228294,
    2228310, 2228326, 2228342, 8650760, 8650761, 8650762, 8650763, 262156, 262157, 262158, 262159,
    8388632, 8388633, 8388634, 8388635, 8650792, 8650793, 8650794, 8650795, 262188, 262189, 262190,
    262191, 8388664, 8388665, 8388666, 8388667, 8650824, 8650825, 8650826, 8650827, 262220, 262221,
    262222, 262223, 8388696, 8388697, 8388698, 8388699, 8650856, 8650857, 8650858, 8650859, 262252,
    262253, 262254, 262255, 8388728, 8388729, 8388730, 8388731, 8683529, 294925, 8421401, 8683561,
    294957, 8421433, 8683593, 294989, 8421465, 8683625, 295021, 8421497, 10813450, 8716299,
    2359310, 10551322, 8454171, 10813482, 8716331, 2359342, 10551354, 8454203, 10813514, 8716363,
    2359374, 10551386, 8454235, 10813546, 8716395, 2359406, 10551418, 8454267, 4456460, 4456461,
    4456492, 4456493, 4456524, 4456525, 4456556, 4456557, 4489229, 4489261, 4489293, 4489325,
    17301520, 17301521, 17301522, 17301523, 17301524, 17301525, 17301526, 17301527, 524312, 524313,
    524314, 524315, 524316, 524317, 524318, 524319, 16777264, 16777265, 16777266, 16777267,
    16777268, 16777269, 16777270, 16777271, 17301584, 17301585, 17301586, 17301587, 17301588,
    17301589, 17301590, 17301591, 524376, 524377, 524378, 524379, 524380, 524381, 524382, 524383,
    16777328, 16777329, 16777330, 16777331, 16777332, 16777333, 16777334, 16777335, 17334289,
    17334293, 557081, 557085, 16810033, 16810037, 17334353, 17334357, 557145, 557149, 16810097,
    16810101, 19464210, 17367059, 19398678, 2687002, 589851, 2621470, 18939954, 16842803, 18874422,
    19464274, 17367123, 19398742, 2687066, 589915, 2621534, 18940018, 16842867, 18874486, 21626900,
    21626901, 17432598, 17432599, 4718620, 4718621, 21102644, 21102645, 16908342, 16908343,
    21626964, 21626965, 17432662, 17432663, 4718684, 4718685, 21102708, 21102709, 16908406,
    16908407, 21659669, 4751389, 21135413, 21659733, 4751453, 21135477, 19529750, 19005494,
    19529814, 19005558, 8912920, 8912921, 8912922, 8912923, 8912984, 8912985, 8912986, 8912987,
    8945689, 8945753, 11075610, 8978459, 11075674, 8978523, 34603040, 34603041, 34603042, 34603043,
    34603044, 34603045, 34603046, 34603047, 34603048, 34603049, 34603050, 34603051, 34603052,
    34603053, 34603054, 34603055, 1048624, 1048625, 1048626, 1048627, 1048628, 1048629, 1048630,
    1048631, 1048632, 1048633, 1048634, 1048635, 1048636, 1048637, 1048638, 1048639, 33554528,
    33554529, 33554530, 33554531, 33554532, 33554533, 33554534, 33554535, 33554536, 33554537,
    33554538, 33554539, 33554540, 33554541, 33554542, 33554543, 34635809, 34635813, 34635817,
    34635821, 1081393, 1081397, 1081401, 1081405, 33587297, 33587301, 33587305, 33587309, 36765730,
    34668579, 36700198, 36765738, 34668587, 36700206, 3211314, 1114163, 3145782, 3211322, 1114171,
    3145790, 35717218, 33620067, 35651686, 35717226, 33620075, 35651694, 38928420, 38928421,
    34734118, 34734119, 38797356, 38797357, 5374004, 5374005, 1179702, 1179703, 5242940, 5242941,
    37879908, 37879909, 33685606, 33685607, 37748844, 37748845, 38961189, 38830125, 5406773,
    5275709, 37912677, 37781613, 36831270, 3276854, 35782758, 43253800, 43253801, 43253802,
    43253803, 34865196, 34865197, 34865198, 34865199, 9437240, 9437241, 9437242, 9437243, 42205288,
    42205289, 42205290, 42205291, 33816684, 33816685, 33816686, 33816687, 43286569, 34897965,
    9470009, 42238057, 33849453, 45416490, 43319339, 36962350, 11599930, 9502779, 44367978,
    42270827, 35913838, 39059500, 39059501, 38010988, 38010989, 39092269, 38043757, 17825840,
    17825841, 17825842, 17825843, 17825844, 17825845, 17825846, 17825847, 17858609, 17858613,
    19988530, 17891379, 19922998, 22151220, 22151221, 17956918, 17956919, 22183989, 20054070,
    67108928, 67108929, 67108930, 67108931, 67108932, 67108933, 67108934, 67108935, 67108936,
    67108937, 67108938, 67108939, 67108940, 67108941, 67108942, 67108943, 67108944, 67108945,
    67108946, 67108947, 67108948, 67108949, 67108950, 67108951, 67108952, 67108953, 67108954,
    67108955, 67108956, 67108957, 67108958, 67108959, 67141697, 67141701, 67141705, 67141709,
    67141713, 67141717, 67141721, 67141725, 69271618, 67174467, 69206086, 69271626, 67174475,
    69206094, 69271634, 67174483, 69206102, 69271642, 67174491, 69206110, 71434308, 71434309,
    67240006, 67240007, 71303244, 71303245, 71434324, 71434325, 67240022, 67240023, 71303260,
    71303261, 71467077, 71336013, 71467093, 71336029, 69337158, 69337174, 75759688, 75759689,
    75759690, 75759691, 67371084, 67371085, 67371086, 67371087, 75497560, 75497561, 75497562,
    75497563, 75792457, 67403853, 75530329, 77922378, 75825227, 69468238, 77660250, 75563099,
    71565388, 71565389, 71598157, 84410448, 84410449, 84410450, 84410451, 84410452, 84410453,
    84410454, 84410455, 67633240, 67633241, 67633242, 67633243, 67633244, 67633245, 67633246,
    67633247, 84443217, 84443221, 67666009, 67666013, 86573138, 84475987, 86507606, 69795930,
    67698779, 69730398, 88735828, 88735829, 84541526, 84541527, 71827548, 71827549, 88768597,
    71860317, 86638678, 76021848, 76021849, 76021850, 76021851, 76054617, 78184538, 76087387,
    98305, 98313, 98321, 98329, 98337, 98345, 98353, 98361, 98369, 98377, 98385, 98393, 98401,
    98409, 98417, 98425, 8749065, 8486937, 8749097, 8486969, 8749129, 8487001, 8749161, 8487033,
    17399825, 622617, 16875569, 17399889, 622681, 16875633, 9011225, 9011289, 34701345, 34701353,
    1146929, 1146937, 33652833, 33652841, 43352105, 9535545, 42303593, 17924145, 67207233,
    67207241, 67207249, 67207257, 75857993, 75595865, 84508753, 67731545, 76120153, 2293762,
    196611, 2293778, 196627, 2293794, 196643, 2293810, 196659, 2293826, 196675, 2293842, 196691,
    2293858, 196707, 2293874, 196723, 19595282, 17498131, 19071026, 16973875, 19595346, 17498195,
    19071090, 16973939, 36896802, 34799651, 3342386, 1245235, 35848290, 33751139, 20119602,
    18022451, 69402690, 67305539, 69402706, 67305555, 86704210, 84607059, 6684676, 2490374,
    6553612, 6684708, 2490406, 6553644, 6684740, 2490438, 6553676, 6684772, 2490470, 6553708,
    393223, 393255, 393287, 393319, 6291484, 6291516, 6291548, 6291580, 6815772, 6815836, 41287716,
    37093414, 41156652, 40239204, 36044902, 40108140, 34996263, 33947751, 7340092, 73793604,
    69599302, 73662540, 67502151, 73400412, 73924700, 13369352, 13369353, 4980748, 4980749,
    13107224, 13107225, 13369416, 13369417, 4980812, 4980813, 13107288, 13107289, 13402121,
    5013517, 13139993, 13402185, 5013581, 13140057, 786446, 786447, 786510, 786511, 2883598,
    2883662, 12582968, 12582969, 12583032, 12583033, 12615737, 12615801, 13631544, 13631545,
    13664313, 80478280, 80478281, 72089676, 72089677, 80216152, 80216153, 80511049, 72122445,
    80248921, 67895374, 67895375, 69992526, 13467657, 13205529, 13467721, 13205593, 12681273,
    12681337, 13729849, 80576585, 80314457, 7077900, 7077964, 74186828, 26738704, 26738705,
    26738706, 26738707, 9961496, 9961497, 9961498, 9961499, 26214448, 26214449, 26214450, 26214451,
    26771473, 9994265, 26247217, 28901394, 26804243, 12124186, 10027035, 28377138, 26279987,
    1572892, 1572893, 1572894, 1572895, 1605661, 3670046, 5767196, 5767197, 5799965, 25165936,
    25165937, 25165938, 25165939, 25198705, 27328626, 25231475, 26837009, 10059801, 26312753,
    25264241, 29032466, 26935315, 28508210, 26411059, 27459698, 25362547, 7864348, 14155800,
    14155801, 14188569, 14254105, 51380256, 51380257, 51380258, 51380259, 51380260, 51380261,
    51380262, 51380263, 50331744, 50331745, 50331746, 50331747, 50331748, 50331749, 50331750,
    50331751, 51413025, 51413029, 50364513, 50364517, 53542946, 51445795, 53477414, 52494434,
    50397283, 52428902, 55705636, 55705637, 51511334, 51511335, 54657124, 54657125, 50462822,
    50462823, 55738405, 54689893, 53608486, 52559974, 51478561, 50430049, 53674018, 51576867,
    52625506, 50528355, 58064932, 53870630, 57016420, 52822118, 51773479, 50724967, 100663360,
    100663361, 100663362, 100663363, 100663364, 100663365, 100663366, 100663367, 100663368,
    100663369, 100663370, 100663371, 100663372, 100663373, 100663374, 100663375, 100696129,
    100696133, 100696137, 100696141, 102826050, 100728899, 102760518, 102826058, 100728907,
    102760526, 104988740, 104988741, 100794438, 100794439, 104857676, 104857677, 105021509,
    104890445, 102891590, 109314120, 109314121, 109314122, 109314123, 100925516, 100925517,
    100925518, 100925519, 109346889, 100958285, 111476810, 109379659, 103022670, 105119820,
    105119821, 105152589, 100761665, 100761673, 109412425, 102957122, 100859971, 107348036,
    103153734, 107216972, 101056583, 114032712, 114032713, 105644108, 105644109, 114065481,
    105676877, 101449806, 101449807, 103546958, 114131017, 107741260, 229377, 229393, 229409,
    229425, 229441, 229457, 229473, 229489, 17530897, 17006641, 17530961, 17006705, 34832417,
    1278001, 33783905, 18055217, 67338305, 67338321, 84639825, 26968081, 26443825, 25395313,
    51609633, 50561121, 100892737, 2555906, 458755, 2555938, 458787, 2555970, 458819, 2556002,
    458851, 37158946, 35061795, 36110434, 34013283, 69664834, 67567683, 53936162, 51839011,
    52887650, 50790499, 103219266, 101122115, 7208964, 3014662, 7209028, 3014726, 917511, 917575,
    74317892, 70123590, 68026439, 107872324, 103678022, 101580871, 16515080, 8126476, 16252952,
    3932174, 15728696, 1835023, 14680184, 30933008, 30933009, 30408752, 30408753, 30965777,
    30441521, 29360240, 29360241, 29393009, 31031313, 30507057, 29458545, 31162385, 30638129,
    29589617, 59768864, 59768865, 59768866, 59768867, 58720352, 58720353, 58720354, 58720355,
    59801633, 58753121, 61931554, 59834403, 60883042, 58785891, 59867169, 58818657, 62062626,
    59965475, 61014114, 58916963, 59998241, 58949729, 62324770, 60227619, 61276258, 59179107,
    117440576, 117440577, 117440578, 117440579, 117440580, 117440581, 117440582, 117440583,
    117473345, 117473349, 119603266, 117506115, 119537734, 121765956, 121765957, 117571654,
    117571655, 121798725, 119668806, 117538881, 119734338, 117637187, 124125252, 119930950,
    117833799, 117669953, 119996482, 117899331, 124649540, 120455238, 118358087, 491521, 491553,
    491585, 491617, 35094561, 34046049, 67600449, 51871777, 50823265, 101154881, 60260385,
    59211873, 117932097, 3080194, 983043, 3080258, 983107, 70189122, 68091971, 103743554,
    101646403, 120520770, 118423619, 8257540, 4063238, 1966087, 33030160, 32505904, 31457392,
    63963168, 63963169, 62914656, 62914657, 63995937, 62947425, 64061473, 63012961, 64192545,
    63144033, 64454689, 63406177, 125829184, 125829185, 125829186, 125829187, 125861953, 127991874,
    125894723, 125927489, 128122946, 126025795, 126058561, 128385090, 126287939, 126320705,
    128909378, 126812227, 1015809, 1015873, 68124737, 101679169, 118456385, 126844993, 4128770,
    2031619, 66060320, 65011808, 130023488, 130023489, 130056257, 130121793, 130252865, 130515009,
    131039297, 2064385, 132120640]

set_option maxRecDepth 100000 in
def SI : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19,
    20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43,
    44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67,
    68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91,
    92, 93, 94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111,
    112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], [128, 3, 129,
    7, 130, 11, 131, 15, 132, 19, 133, 23, 134, 27, 135, 31, 136, 35, 137, 39, 138, 43, 139, 47,
    140, 51, 141, 55, 142, 59, 143, 63, 144, 67, 145, 71, 146, 75, 147, 79, 148, 83, 149, 87, 150,
    91, 151, 95, 152, 99, 153, 103, 154, 107, 155, 111, 156, 115, 157, 119, 158, 123, 159, 127],
    [160, 161, 162, 7, 163, 164, 165, 15, 166, 167, 168, 23, 169, 170, 171, 31, 172, 173, 174, 39,
    175, 176, 177, 47, 178, 179, 180, 55, 181, 182, 183, 63, 184, 185, 186, 71, 187, 188, 189, 79,
    190, 191, 192, 87, 193, 194, 195, 95, 196, 197, 198, 103, 199, 200, 201, 111, 202, 203, 204,
    119, 205, 206, 207, 127], [161, 7, 164, 15, 167, 23, 170, 31, 173, 39, 176, 47, 179, 55, 182,
    63, 185, 71, 188, 79, 191, 87, 194, 95, 197, 103, 200, 111, 203, 119, 206, 127], [208, 209,
    210, 211, 212, 213, 14, 15, 214, 215, 216, 217, 218, 219, 30, 31, 220, 221, 222, 223, 224, 225,
    46, 47, 226, 227, 228, 229, 230, 231, 62, 63, 232, 233, 234, 235, 236, 237, 78, 79, 238, 239,
    240, 241, 242, 243, 94, 95, 244, 245, 246, 247, 248, 249, 110, 111, 250, 251, 252, 253, 254,
    255, 126, 127], [256, 211, 257, 15, 258, 217, 259, 31, 260, 223, 261, 47, 262, 229, 263, 63,
    264, 235, 265, 79, 266, 241, 267, 95, 268, 247, 269, 111, 270, 253, 271, 127], [272, 211, 165,
    15, 273, 217, 171, 31, 274, 223, 177, 47, 275, 229, 183, 63, 276, 235, 189, 79, 277, 241, 195,
    95, 278, 247, 201, 111, 279, 253, 207, 127], [211, 15, 217, 31, 223, 47, 229, 63, 235, 79, 241,
    95, 247, 111, 253, 127], [280, 281, 282, 283, 284, 285, 286, 287, 288, 289, 290, 291, 28, 29,
    30, 31, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 60, 61, 62, 63, 304, 305,
    306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 92, 93, 94, 95, 316, 317, 318, 319, 320, 321,
    322, 323, 324, 325, 326, 327, 124, 125, 126, 127], [328, 283, 329, 287, 330, 291, 135, 31, 331,
    295, 332, 299, 333, 303, 143, 63, 334, 307, 335, 311, 336, 315, 151, 95, 337, 319, 338, 323,
    339, 327, 159, 127], [340, 341, 342, 287, 343, 344, 171, 31, 345, 346, 347, 299, 348, 349, 183,
    63, 350, 351, 352, 311, 353, 354, 195, 95, 355, 356, 357, 323, 358, 359, 207, 127], [341, 287,
    344, 31, 346, 299, 349, 63, 351, 311, 354, 95, 356, 323, 359, 127], [360, 361, 286, 287, 218,
    219, 30, 31, 362, 363, 298, 299, 230, 231, 62, 63, 364, 365, 310, 311, 242, 243, 94, 95, 366,
    367, 322, 323, 254, 255, 126, 127], [368, 287, 259, 31, 369, 299, 263, 63, 370, 311, 267, 95,
    371, 323, 271, 127], [342, 287, 171, 31, 347, 299, 183, 63, 352, 311, 195, 95, 357, 323, 207,
    127], [287, 31, 299, 63, 311, 95, 323, 127], [372, 373, 374, 375, 376, 377, 378, 379, 380, 381,
    382, 383, 384, 385, 386, 387, 388, 389, 390, 391, 392, 393, 394, 395, 56, 57, 58, 59, 60, 61,
    62, 63, 396, 397, 398, 399, 400, 401, 402, 403, 404, 405, 406, 407, 408, 409, 410, 411, 412,
    413, 414, 415, 416, 417, 418, 419, 120, 121, 122, 123, 124, 125, 126, 127], [420, 375, 421,
    379, 422, 383, 423, 387, 424, 391, 425, 395, 142, 59, 143, 63, 426, 399, 427, 403, 428, 407,
    429, 411, 430, 415, 431, 419, 158, 123, 159, 127], [432, 433, 434, 379, 435, 436, 437, 387,
    438, 439, 440, 395, 181, 182, 183, 63, 441, 442, 443, 403, 444, 445, 446, 411, 447, 448, 449,
    419, 205, 206, 207, 127], [433, 379, 436, 387, 439, 395, 182, 63, 442, 403, 445, 411, 448, 419,
    206, 127], [450, 451, 452, 453, 454, 455, 386, 387, 456, 457, 458, 459, 230, 231, 62, 63, 460,
    461, 462, 463, 464, 465, 410, 411, 466, 467, 468, 469, 254, 255, 126, 127], [470, 453, 471,
    387, 472, 459, 263, 63, 473, 463, 474, 411, 475, 469, 271, 127], [476, 453, 437, 387, 477, 459,
    183, 63, 478, 463, 446, 411, 479, 469, 207, 127], [453, 387, 459, 63, 463, 411, 469, 127],
    [480, 481, 482, 483, 384, 385, 386, 387, 300, 301, 302, 303, 60, 61, 62, 63, 484, 485, 486,
    487, 408, 409, 410, 411, 324, 325, 326, 327, 124, 125, 126, 127], [488, 483, 423, 387, 333,
    303, 143, 63, 489, 487, 429, 411, 339, 327, 159, 127], [490, 491, 437, 387, 348, 349, 183, 63,
    492, 493, 446, 411, 358, 359, 207, 127], [491, 387, 349, 63, 493, 411, 359, 127], [454, 455,
    386, 387, 230, 231, 62, 63, 464, 465, 410, 411, 254, 255, 126, 127], [471, 387, 263, 63, 474,
    411, 271, 127], [437, 387, 183, 63, 446, 411, 207, 127], [387, 63, 411, 127], [494, 495, 496,
    497, 498, 499, 500, 501, 502, 503, 504, 505, 506, 507, 508, 509, 510, 511, 512, 513, 514, 515,
    516, 517, 518, 519, 520, 521, 522, 523, 524, 525, 526, 527, 528, 529, 530, 531, 532, 533, 534,
    535, 536, 537, 538, 539, 540, 541, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123,
    124, 125, 126, 127], [542, 497, 543, 501, 544, 505, 545, 509, 546, 513, 547, 517, 548, 521,
    549, 525, 550, 529, 551, 533, 552, 537, 553, 541, 156, 115, 157, 119, 158, 123, 159, 127],
    [554, 555, 556, 501, 557, 558, 559, 509, 560, 561, 562, 517, 563, 564, 565, 525, 566, 567, 568,
    533, 569, 570, 571, 541, 202, 203, 204, 119, 205, 206, 207, 127], [555, 501, 558, 509, 561,
    517, 564, 525, 567, 533, 570, 541, 203, 119, 206, 127], [572, 573, 574, 575, 576, 577, 508,
    509, 578, 579, 580, 581, 582, 583, 524, 525, 584, 585, 586, 587, 588, 589, 540, 541, 250, 251,
    252, 253, 254, 255, 126, 127], [590, 575, 591, 509, 592, 581, 593, 525, 594, 587, 595, 541,
    270, 253, 271, 127], [596, 575, 559, 509, 597, 581, 565, 525, 598, 587, 571, 541, 279, 253,
    207, 127], [575, 509, 581, 525, 587, 541, 253, 127], [599, 600, 601, 602, 603, 604, 605, 606,
    607, 608, 609, 610, 522, 523, 524, 525, 611, 612, 613, 614, 615, 616, 617, 618, 324, 325, 326,
    327, 124, 125, 126, 127], [619, 602, 620, 606, 621, 610, 549, 525, 622, 614, 623, 618, 339,
    327, 159, 127], [624, 625, 626, 606, 627, 628, 565, 525, 629, 630, 631, 618, 358, 359, 207,
    127], [625, 606, 628, 525, 630, 618, 359, 127], [632, 633, 605, 606, 582, 583, 524, 525, 634,
    635, 617, 618, 254, 255, 126, 127], [636, 606, 593, 525, 637, 618, 271, 127], [626, 606, 565,
    525, 631, 618, 207, 127], [606, 525, 618, 127], [638, 639, 640, 641, 642, 643, 644, 645, 518,
    519, 520, 521, 522, 523, 524, 525, 412, 413, 414, 415, 416, 417, 418, 419, 120, 121, 122, 123,
    124, 125, 126, 127], [646, 641, 647, 645, 548, 521, 549, 525, 430, 415, 431, 419, 158, 123,
    159, 127], [648, 649, 650, 645, 563, 564, 565, 525, 447, 448, 449, 419, 205, 206, 207, 127],
    [649, 645, 564, 525, 448, 419, 206, 127], [651, 652, 653, 654, 582, 583, 524, 525, 466, 467,
    468, 469, 254, 255, 126, 127], [655, 654, 593, 525, 475, 469, 271, 127], [656, 654, 565, 525,
    479, 469, 207, 127], [654, 525, 469, 127], [607, 608, 609, 610, 522, 523, 524, 525, 324, 325,
    326, 327, 124, 125, 126, 127], [621, 610, 549, 525, 339, 327, 159, 127], [627, 628, 565, 525,
    358, 359, 207, 127], [628, 525, 359, 127], [582, 583, 524, 525, 254, 255, 126, 127], [593, 525,
    271, 127], [565, 525, 207, 127], [525, 127], [657, 658, 659, 660, 661, 662, 663, 664, 665, 666,
    667, 668, 669, 670, 671, 672, 673, 674, 675, 676, 677, 678, 679, 680, 681, 682, 683, 684, 685,
    686, 687, 688, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112,
    113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], [689, 660, 690,
    664, 691, 668, 692, 672, 693, 676, 694, 680, 695, 684, 696, 688, 152, 99, 153, 103, 154, 107,
    155, 111, 156, 115, 157, 119, 158, 123, 159, 127], [697, 698, 699, 664, 700, 701, 702, 672,
    703, 704, 705, 680, 706, 707, 708, 688, 196, 197, 198, 103, 199, 200, 201, 111, 202, 203, 204,
    119, 205, 206, 207, 127], [698, 664, 701, 672, 704, 680, 707, 688, 197, 103, 200, 111, 203,
    119, 206, 127], [709, 710, 711, 712, 713, 714, 671, 672, 715, 716, 717, 718, 719, 720, 687,
    688, 244, 245, 246, 247, 248, 249, 110, 111, 250, 251, 252, 253, 254, 255, 126, 127], [721,
    712, 722, 672, 723, 718, 724, 688, 268, 247, 269, 111, 270, 253, 271, 127], [725, 712, 702,
    672, 726, 718, 708, 688, 278, 247, 201, 111, 279, 253, 207, 127], [712, 672, 718, 688, 247,
    111, 253, 127], [727, 728, 729, 730, 731, 732, 733, 734, 735, 736, 737, 738, 685, 686, 687,
    688, 316, 317, 318, 319, 320, 321, 322, 323, 324, 325, 326, 327, 124, 125, 126, 127], [739,
    730, 740, 734, 741, 738, 696, 688, 337, 319, 338, 323, 339, 327, 159, 127], [742, 743, 744,
    734, 745, 746, 708, 688, 355, 356, 357, 323, 358, 359, 207, 127], [743, 734, 746, 688, 356,
    323, 359, 127], [747, 748, 733, 734, 719, 720, 687, 688, 366, 367, 322, 323, 254, 255, 126,
    127], [749, 734, 724, 688, 371, 323, 271, 127], [744, 734, 708, 688, 357, 323, 207, 127], [734,
    688, 323, 127], [750, 751, 752, 753, 754, 755, 756, 757, 758, 759, 760, 761, 762, 763, 764,
    765, 412, 413, 414, 415, 416, 417, 418, 419, 120, 121, 122, 123, 124, 125, 126, 127], [766,
    753, 767, 757, 768, 761, 769, 765, 430, 415, 431, 419, 158, 123, 159, 127], [770, 771, 772,
    757, 773, 774, 775, 765, 447, 448, 449, 419, 205, 206, 207, 127], [771, 757, 774, 765, 448,
    419, 206, 127], [776, 777, 778, 779, 780, 781, 764, 765, 466, 467, 468, 469, 254, 255, 126,
    127], [782, 779, 783, 765, 475, 469, 271, 127], [784, 779, 775, 765, 479, 469, 207, 127], [779,
    765, 469, 127], [785, 786, 787, 788, 762, 763, 764, 765, 324, 325, 326, 327, 124, 125, 126,
    127], [789, 788, 769, 765, 339, 327, 159, 127], [790, 791, 775, 765, 358, 359, 207, 127], [791,
    765, 359, 127], [780, 781, 764, 765, 254, 255, 126, 127], [783, 765, 271, 127], [775, 765, 207,
    127], [765, 127], [526, 527, 528, 529, 530, 531, 532, 533, 534, 535, 536, 537, 538, 539, 540,
    541, 112, 113, 114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127], [550,
    529, 551, 533, 552, 537, 553, 541, 156, 115, 157, 119, 158, 123, 159, 127], [566, 567, 568,
    533, 569, 570, 571, 541, 202, 203, 204, 119, 205, 206, 207, 127], [567, 533, 570, 541, 203,
    119, 206, 127], [584, 585, 586, 587, 588, 589, 540, 541, 250, 251, 252, 253, 254, 255, 126,
    127], [594, 587, 595, 541, 270, 253, 271, 127], [598, 587, 571, 541, 279, 253, 207, 127], [587,
    541, 253, 127], [611, 612, 613, 614, 615, 616, 617, 618, 324, 325, 326, 327, 124, 125, 126,
    127], [622, 614, 623, 618, 339, 327, 159, 127], [629, 630, 631, 618, 358, 359, 207, 127], [630,
    618, 359, 127], [634, 635, 617, 618, 254, 255, 126, 127], [637, 618, 271, 127], [631, 618, 207,
    127], [618, 127], [412, 413, 414, 415, 416, 417, 418, 419, 120, 121, 122, 123, 124, 125, 126,
    127], [430, 415, 431, 419, 158, 123, 159, 127], [447, 448, 449, 419, 205, 206, 207, 127], [448,
    419, 206, 127], [466, 467, 468, 469, 254, 255, 126, 127], [475, 469, 271, 127], [479, 469, 207,
    127], [469, 127], [324, 325, 326, 327, 124, 125, 126, 127], [339, 327, 159, 127], [358, 359,
    207, 127], [359, 127], [254, 255, 126, 127], [271, 127], [207, 127], [127], [792, 161, 793,
    164, 794, 167, 795, 170, 796, 173, 797, 176, 798, 179, 799, 182, 800, 185, 801, 188, 802, 191,
    803, 194, 804, 197, 805, 200, 806, 203, 807, 206], [], [808, 341, 809, 344, 810, 346, 811, 349,
    812, 351, 813, 354, 814, 356, 815, 359], [], [816, 433, 817, 436, 818, 439, 799, 182, 819, 442,
    820, 445, 821, 448, 807, 206], [], [822, 491, 811, 349, 823, 493, 815, 359], [], [824, 555,
    825, 558, 826, 561, 827, 564, 828, 567, 829, 570, 806, 203, 807, 206], [], [830, 625, 831, 628,
    832, 630, 815, 359], [], [833, 649, 827, 564, 821, 448, 807, 206], [], [831, 628, 815, 359],
    [], [834, 698, 835, 701, 836, 704, 837, 707, 804, 197, 805, 200, 806, 203, 807, 206], [], [838,
    743, 839, 746, 814, 356, 815, 359], [], [840, 771, 841, 774, 821, 448, 807, 206], [], [842,
    791, 815, 359], [], [828, 567, 829, 570, 806, 203, 807, 206], [], [832, 630, 815, 359], [],
    [821, 448, 807, 206], [], [815, 359], [], [843, 844, 272, 211, 845, 846, 273, 217, 847, 848,
    274, 223, 849, 850, 275, 229, 851, 852, 276, 235, 853, 854, 277, 241, 855, 856, 278, 247, 857,
    858, 279, 253], [844, 211, 846, 217, 848, 223, 850, 229, 852, 235, 854, 241, 856, 247, 858,
    253], [272, 211, 165, 15, 273, 217, 171, 31, 274, 223, 177, 47, 275, 229, 183, 63, 276, 235,
    189, 79, 277, 241, 195, 95, 278, 247, 201, 111, 279, 253, 207, 127], [], [], [342, 287, 171,
    31, 347, 299, 183, 63, 352, 311, 195, 95, 357, 323, 207, 127], [859, 860, 476, 453, 861, 862,
    477, 459, 863, 864, 478, 463, 865, 866, 479, 469], [860, 453, 862, 459, 864, 463, 866, 469],
    [476, 453, 437, 387, 477, 459, 183, 63, 478, 463, 446, 411, 479, 469, 207, 127], [], [], [437,
    387, 183, 63, 446, 411, 207, 127], [867, 868, 596, 575, 869, 870, 597, 581, 871, 872, 598, 587,
    857, 858, 279, 253], [868, 575, 870, 581, 872, 587, 858, 253], [596, 575, 559, 509, 597, 581,
    565, 525, 598, 587, 571, 541, 279, 253, 207, 127], [], [], [626, 606, 565, 525, 631, 618, 207,
    127], [873, 874, 656, 654, 865, 866, 479, 469], [874, 654, 866, 469], [656, 654, 565, 525, 479,
    469, 207, 127], [], [], [565, 525, 207, 127], [875, 876, 725, 712, 877, 878, 726, 718, 855,
    856, 278, 247, 857, 858, 279, 253], [876, 712, 878, 718, 856, 247, 858, 253], [725, 712, 702,
    672, 726, 718, 708, 688, 278, 247, 201, 111, 279, 253, 207, 127], [], [], [744, 734, 708, 688,
    357, 323, 207, 127], [879, 880, 784, 779, 865, 866, 479, 469], [880, 779, 866, 469], [784, 779,
    775, 765, 479, 469, 207, 127], [], [], [775, 765, 207, 127], [871, 872, 598, 587, 857, 858,
    279, 253], [872, 587, 858, 253], [598, 587, 571, 541, 279, 253, 207, 127], [], [], [631, 618,
    207, 127], [865, 866, 479, 469], [866, 469], [479, 469, 207, 127], [], [], [207, 127], [881,
    882, 883, 342, 884, 885, 886, 347, 887, 888, 889, 352, 890, 891, 892, 357], [], [882, 893, 342,
    287, 885, 894, 347, 299, 888, 895, 352, 311, 891, 896, 357, 323], [893, 287, 894, 299, 895,
    311, 896, 323], [883, 342, 897, 171, 886, 347, 898, 183, 889, 352, 899, 195, 892, 357, 900,
    207], [], [], [], [], [], [901, 437, 898, 183, 902, 446, 900, 207], [], [903, 904, 905, 626,
    906, 907, 908, 631], [], [904, 909, 626, 606, 907, 910, 631, 618], [909, 606, 910, 618], [905,
    626, 911, 565, 908, 631, 900, 207], [], [], [], [], [], [911, 565, 900, 207], [], [912, 913,
    914, 744, 890, 891, 892, 357], [], [913, 915, 744, 734, 891, 896, 357, 323], [915, 734, 896,
    323], [914, 744, 916, 708, 892, 357, 900, 207], [], [], [], [], [], [917, 775, 900, 207], [],
    [906, 907, 908, 631], [], [907, 910, 631, 618], [910, 618], [908, 631, 900, 207], [], [], [],
    [], [], [900, 207], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [882,
    893, 342, 287, 885, 894, 347, 299, 888, 895, 352, 311, 891, 896, 357, 323], [], [904, 909, 626,
    606, 907, 910, 631, 618], [], [913, 915, 744, 734, 891, 896, 357, 323], [], [907, 910, 631,
    618], [], [918, 919, 920, 921, 922, 923, 454, 455, 924, 925, 926, 927, 928, 929, 464, 465],
    [930, 931, 932, 471, 933, 934, 935, 474], [], [], [920, 921, 936, 937, 454, 455, 386, 387, 926,
    927, 938, 939, 464, 465, 410, 411], [931, 937, 471, 387, 934, 939, 474, 411], [940, 937, 437,
    387, 941, 939, 446, 411], [937, 387, 939, 411], [922, 923, 454, 455, 942, 943, 230, 231, 928,
    929, 464, 465, 944, 945, 254, 255], [932, 471, 946, 263, 935, 474, 947, 271], [], [], [], [],
    [], [], [], [], [], [], [948, 949, 582, 583, 944, 945, 254, 255], [950, 593, 947, 271], [], [],
    [951, 952, 953, 954, 955, 956, 780, 781], [957, 958, 959, 783], [], [], [953, 954, 960, 961,
    780, 781, 764, 765], [958, 961, 783, 765], [962, 961, 775, 765], [961, 765], [955, 956, 780,
    781, 944, 945, 254, 255], [959, 783, 947, 271], [], [], [], [], [], [], [], [], [], [], [944,
    945, 254, 255], [947, 271], [], [], [963, 964, 965, 966], [], [964, 967, 966, 968], [], [],
    [969, 968], [970, 971], [], [971, 968], [], [], [968], [], [], [940, 937, 437, 387, 941, 939,
    446, 411], [], [], [], [], [], [], [], [], [], [962, 961, 775, 765], [], [], [], [], [], [],
    [], [972, 940, 901, 437, 973, 941, 902, 446], [], [], [], [974, 962, 917, 775], [], [], [], [],
    [], [], [], [975, 976, 977, 978, 979, 980, 981, 982, 983, 984, 985, 986, 607, 608, 609, 610],
    [987, 978, 988, 982, 989, 986, 621, 610], [990, 991, 992, 993, 994, 995, 627, 628], [991, 993,
    995, 628], [], [], [], [], [979, 980, 981, 982, 996, 997, 998, 999, 607, 608, 609, 610, 522,
    523, 524, 525], [988, 982, 1000, 999, 621, 610, 549, 525], [992, 993, 1001, 999, 627, 628, 565,
    525], [993, 999, 628, 525], [1002, 1003, 998, 999, 582, 583, 524, 525], [1004, 999, 593, 525],
    [1001, 999, 565, 525], [999, 525], [983, 984, 985, 986, 607, 608, 609, 610, 1005, 1006, 1007,
    1008, 324, 325, 326, 327], [989, 986, 621, 610, 1009, 1008, 339, 327], [994, 995, 627, 628,
    1010, 1011, 358, 359], [995, 628, 1011, 359], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [1005, 1006, 1007, 1008, 324, 325, 326, 327], [1009, 1008, 339,
    327], [1010, 1011, 358, 359], [1011, 359], [], [], [], [], [1012, 991, 1013, 993, 1014, 995,
    831, 628], [], [1013, 993, 831, 628], [], [1014, 995, 831, 628, 1015, 1011, 815, 359], [], [],
    [], [], [], [1015, 1011, 815, 359], [], [1016, 1017, 1018, 1019], [1017, 1019], [], [], [],
    [1001, 999, 565, 525], [1018, 1019, 1020, 1021], [1019, 1021], [], [], [], [], [], [], [],
    [1020, 1021], [1021], [], [], [], [], [], [1022, 1001, 911, 565], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1023, 1024, 1002,
    1003, 948, 949, 582, 583], [1025, 1004, 950, 593], [], [], [], [], [], [], [1026, 969], [], [],
    [], [], [], [1027, 1028, 1029, 1030, 1031, 1032, 1033, 1034, 638, 639, 640, 641, 642, 643, 644,
    645, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 412, 413, 414, 415, 416, 417, 418, 419],
    [1043, 1030, 1044, 1034, 646, 641, 647, 645, 1045, 1038, 1046, 1042, 430, 415, 431, 419],
    [1047, 1048, 1049, 1034, 648, 649, 650, 645, 1050, 1051, 1052, 1042, 447, 448, 449, 419],
    [1048, 1034, 649, 645, 1051, 1042, 448, 419], [1053, 1054, 1055, 1056, 651, 652, 653, 654,
    1057, 1058, 1059, 1060, 466, 467, 468, 469], [1061, 1056, 655, 654, 1062, 1060, 475, 469],
    [1063, 1056, 656, 654, 1064, 1060, 479, 469], [1056, 654, 1060, 469], [], [], [], [], [], [],
    [], [], [638, 639, 640, 641, 642, 643, 644, 645, 518, 519, 520, 521, 522, 523, 524, 525, 412,
    413, 414, 415, 416, 417, 418, 419, 120, 121, 122, 123, 124, 125, 126, 127], [646, 641, 647,
    645, 548, 521, 549, 525, 430, 415, 431, 419, 158, 123, 159, 127], [648, 649, 650, 645, 563,
    564, 565, 525, 447, 448, 449, 419, 205, 206, 207, 127], [649, 645, 564, 525, 448, 419, 206,
    127], [651, 652, 653, 654, 582, 583, 524, 525, 466, 467, 468, 469, 254, 255, 126, 127], [655,
    654, 593, 525, 475, 469, 271, 127], [656, 654, 565, 525, 479, 469, 207, 127], [654, 525, 469,
    127], [607, 608, 609, 610, 522, 523, 524, 525, 324, 325, 326, 327, 124, 125, 126, 127], [621,
    610, 549, 525, 339, 327, 159, 127], [627, 628, 565, 525, 358, 359, 207, 127], [628, 525, 359,
    127], [582, 583, 524, 525, 254, 255, 126, 127], [593, 525, 271, 127], [565, 525, 207, 127],
    [525, 127], [1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042, 412, 413, 414, 415, 416, 417, 418,
    419], [1045, 1038, 1046, 1042, 430, 415, 431, 419], [1050, 1051, 1052, 1042, 447, 448, 449,
    419], [1051, 1042, 448, 419], [1057, 1058, 1059, 1060, 466, 467, 468, 469], [1062, 1060, 475,
    469], [1064, 1060, 479, 469], [1060, 469], [], [], [], [], [], [], [], [], [1065, 1048, 833,
    649, 1066, 1051, 821, 448], [], [], [], [833, 649, 827, 564, 821, 448, 807, 206], [], [831,
    628, 815, 359], [], [1066, 1051, 821, 448], [], [], [], [1067, 1068, 1063, 1056, 873, 874, 656,
    654, 1069, 1070, 1064, 1060, 865, 866, 479, 469], [1068, 1056, 874, 654, 1070, 1060, 866, 469],
    [1063, 1056, 656, 654, 1064, 1060, 479, 469], [], [], [], [873, 874, 656, 654, 865, 866, 479,
    469], [874, 654, 866, 469], [656, 654, 565, 525, 479, 469, 207, 127], [], [], [565, 525, 207,
    127], [1069, 1070, 1064, 1060, 865, 866, 479, 469], [1070, 1060, 866, 469], [1064, 1060, 479,
    469], [], [], [], [1071, 1072, 1073, 1074], [], [1072, 1075, 1074, 1076], [1075, 1076], [], [],
    [], [], [], [], [911, 565, 900, 207], [], [1073, 1074], [], [1074, 1076], [1076], [], [], [],
    [], [], [], [], [], [1072, 1075, 1074, 1076], [], [1074, 1076], [], [], [], [], [], [], [], [],
    [948, 949, 582, 583, 944, 945, 254, 255], [950, 593, 947, 271], [], [], [], [], [], [], [], [],
    [], [], [], [], [969, 968], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [983, 984, 985, 986, 607, 608, 609, 610, 1005, 1006, 1007, 1008, 324, 325, 326, 327], [989,
    986, 621, 610, 1009, 1008, 339, 327], [994, 995, 627, 628, 1010, 1011, 358, 359], [995, 628,
    1011, 359], [], [], [], [], [1014, 995, 831, 628, 1015, 1011, 815, 359], [], [1018, 1019, 1020,
    1021], [1019, 1021], [], [], [], [], [], [], [], [1077, 1078, 1079, 1080, 1081, 1082, 1083,
    1084, 1085, 1086, 1087, 1088, 1089, 1090, 1091, 1092, 526, 527, 528, 529, 530, 531, 532, 533,
    534, 535, 536, 537, 538, 539, 540, 541], [1093, 1080, 1094, 1084, 1095, 1088, 1096, 1092, 550,
    529, 551, 533, 552, 537, 553, 541], [1097, 1098, 1099, 1084, 1100, 1101, 1102, 1092, 566, 567,
    568, 533, 569, 570, 571, 541], [1098, 1084, 1101, 1092, 567, 533, 570, 541], [1103, 1104, 1105,
    1106, 1107, 1108, 1091, 1092, 584, 585, 586, 587, 588, 589, 540, 541], [1109, 1106, 1110, 1092,
    594, 587, 595, 541], [1111, 1106, 1102, 1092, 598, 587, 571, 541], [1106, 1092, 587, 541],
    [1112, 1113, 1114, 1115, 1116, 1117, 1118, 1119, 611, 612, 613, 614, 615, 616, 617, 618],
    [1120, 1115, 1121, 1119, 622, 614, 623, 618], [1122, 1123, 1124, 1119, 629, 630, 631, 618],
    [1123, 1119, 630, 618], [1125, 1126, 1118, 1119, 634, 635, 617, 618], [1127, 1119, 637, 618],
    [1124, 1119, 631, 618], [1119, 618], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [1128, 1098, 1129, 1101, 828, 567, 829, 570], [], [1130, 1123, 832, 630], [], [], [],
    [], [], [1131, 1132, 1111, 1106, 871, 872, 598, 587], [1132, 1106, 872, 587], [1111, 1106,
    1102, 1092, 598, 587, 571, 541], [], [], [1124, 1119, 631, 618], [], [], [], [], [], [], [1133,
    1134, 1135, 1124, 906, 907, 908, 631], [], [1134, 1136, 1124, 1119, 907, 910, 631, 618], [1136,
    1119, 910, 618], [1135, 1124, 908, 631], [], [], [], [], [], [], [], [], [], [], [], [1134,
    1136, 1124, 1119, 907, 910, 631, 618], [], [1137, 1138, 1139, 1140], [1141, 1142], [], [],
    [1139, 1140, 1143, 1144], [1142, 1144], [1145, 1144], [1144], [], [], [], [], [1146], [], [],
    [], [], [1145, 1144], [], [], [1147, 1145], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [1148, 844, 1149, 846, 1150, 848, 1151, 850, 1152, 852, 1153, 854,
    1154, 856, 1155, 858], [], [1156, 860, 1157, 862, 1158, 864, 1159, 866], [], [1160, 868, 1161,
    870, 1162, 872, 1155, 858], [], [1163, 874, 1159, 866], [], [1164, 876, 1165, 878, 1154, 856,
    1155, 858], [], [1166, 880, 1159, 866], [], [1162, 872, 1155, 858], [], [1159, 866], [], [],
    [], [], [], [], [], [], [], [1167, 1017, 1168, 1019], [], [1168, 1019, 1169, 1021], [], [],
    [1169, 1021], [], [], [1170, 1068, 1163, 874, 1171, 1070, 1159, 866], [], [1163, 874, 1159,
    866], [], [1171, 1070, 1159, 866], [], [], [], [], [1168, 1019, 1169, 1021], [1172, 1132, 1162,
    872], [], [], [], [], [], [], [], [], [1173, 1174, 882, 893, 1175, 1176, 885, 894, 1177, 1178,
    888, 895, 1179, 1180, 891, 896], [1174, 893, 1176, 894, 1178, 895, 1180, 896], [], [], [1181,
    1182, 904, 909, 1183, 1184, 907, 910], [1182, 909, 1184, 910], [], [], [1185, 1186, 913, 915,
    1179, 1180, 891, 896], [1186, 915, 1180, 896], [], [], [1183, 1184, 907, 910], [1184, 910], [],
    [], [], [], [], [], [], [], [], [], [1187, 1188, 1072, 1075, 1189, 1190, 1074, 1076], [1188,
    1075, 1190, 1076], [], [], [1189, 1190, 1074, 1076], [1190, 1076], [], [], [1191, 1192, 1134,
    1136, 1183, 1184, 907, 910], [1192, 1136, 1184, 910], [], [], [], [], [1193, 1194, 972, 940,
    1195, 1196, 973, 941], [1194, 1197, 940, 937, 1196, 1198, 941, 939], [972, 940, 901, 437, 973,
    941, 902, 446], [], [], [], [1199, 1200, 974, 962], [1200, 1201, 962, 961], [974, 962, 917,
    775], [], [], [], [1197, 937, 1198, 939], [], [1201, 961], [], [901, 437, 898, 183, 902, 446,
    900, 207], [911, 565, 900, 207], [917, 775, 900, 207], [900, 207], [1022, 1001, 911, 565], [],
    [], [], [], [], [], [], [], [], [911, 565, 900, 207], [1202, 1203, 1147, 1145], [1203, 1204,
    1145, 1144], [1147, 1145], [1204, 1144], [], [], [1205, 1206, 1207, 1022], [], [1206, 1208,
    1022, 1001], [], [1207, 1022, 1209, 911], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [1208, 1210, 1001, 999], [1210, 999], [], [], [1208, 1210, 1001, 999], [], [1209, 911, 1211,
    900], [], [1211, 900], [], [], [], [1209, 911, 1211, 900], [], [], [], [], [], [], [], [], [],
    [], [], [], [], [], [], [], [], [], [], [], [], [], [], [1206, 1208, 1022, 1001], [], [],
    [1212, 1213, 1023, 1024, 1214, 1215, 948, 949], [1216, 1025, 1217, 950], [], [], [1023, 1024,
    1002, 1003, 948, 949, 582, 583], [1025, 1004, 950, 593], [], [], [1214, 1215, 948, 949, 1218,
    1219, 944, 945], [1217, 950, 1220, 947], [], [], [1221, 1026, 1222, 969], [1026, 969], [1222,
    969, 1223, 968], [], [], [], [], [], [], [1002, 1003, 998, 999, 582, 583, 524, 525], [1004,
    999, 593, 525], [1001, 999, 565, 525], [999, 525], [], [1001, 999, 565, 525], [1022, 1001, 911,
    565], [], [], [1218, 1219, 944, 945], [1220, 947], [], [], [1223, 968], [], [], [1224, 1225],
    [], [1225, 1226], [1226], [], [], [], [], [], [], [1022, 1001, 911, 565], [1207, 1022, 1209,
    911], [], [], [], [1227, 1228, 1229, 1230, 983, 984, 985, 986, 1231, 1232, 1233, 1234, 1005,
    1006, 1007, 1008], [1235, 1230, 989, 986, 1236, 1234, 1009, 1008], [1237, 1238, 994, 995, 1239,
    1240, 1010, 1011], [1238, 995, 1240, 1011], [], [], [], [], [1231, 1232, 1233, 1234, 1005,
    1006, 1007, 1008], [1236, 1234, 1009, 1008], [1239, 1240, 1010, 1011], [1240, 1011], [], [],
    [], [], [1241, 1238, 1014, 995, 1242, 1240, 1015, 1011], [], [1242, 1240, 1015, 1011], [],
    [1243, 1244, 1018, 1019, 1245, 1246, 1020, 1021], [1244, 1019, 1246, 1021], [], [1245, 1246,
    1020, 1021], [1246, 1021], [], [], [], [], [], [], [], [], [], [], [], [], [], [1247, 1244,
    1168, 1019, 1248, 1246, 1169, 1021], [1248, 1246, 1169, 1021], [1249, 1250, 1251, 1252], [1250,
    1252], [1251, 1252], [1252], [], [], [], [], [], [], [1253, 1254, 1255, 1256, 1257, 1258, 1259,
    1260, 1035, 1036, 1037, 1038, 1039, 1040, 1041, 1042], [1261, 1256, 1262, 1260, 1045, 1038,
    1046, 1042], [1263, 1264, 1265, 1260, 1050, 1051, 1052, 1042], [1264, 1260, 1051, 1042], [1266,
    1267, 1268, 1269, 1057, 1058, 1059, 1060], [1270, 1269, 1062, 1060], [1271, 1269, 1064, 1060],
    [1269, 1060], [], [], [], [], [], [], [], [], [1272, 1264, 1066, 1051], [], [], [], [1273,
    1274, 1271, 1269, 1069, 1070, 1064, 1060], [1274, 1269, 1070, 1060], [1271, 1269, 1064, 1060],
    [], [], [], [1275, 1276, 1073, 1074], [], [1276, 1277, 1074, 1076], [1277, 1076], [], [], [],
    [], [1276, 1277, 1074, 1076], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [],
    [1278, 1274, 1171, 1070], [], [], [1279, 1280, 1276, 1277, 1189, 1190, 1074, 1076], [1280,
    1277, 1190, 1076], [1281, 1282], [1282, 1283], [], [1283], [], [], [], [], [], [], [], [], [],
    [], [], [1284, 1174, 1285, 1176, 1286, 1178, 1287, 1180], [], [1288, 1182, 1289, 1184], [],
    [1290, 1186, 1287, 1180], [], [1289, 1184], [], [], [], [], [], [1291, 1188, 1292, 1190], [],
    [1292, 1190], [], [1293, 1192, 1289, 1184], [], [], [], [], [], [1294, 1250, 1295, 1252],
    [1295, 1252], [1296, 1280, 1292, 1190], [1297, 1298, 1194, 1197, 1299, 1300, 1196, 1198],
    [1298, 1197, 1300, 1198], [], [], [1301, 1302, 1200, 1201], [1302, 1201], [], [], [], [], [],
    [], [1303, 1304, 1203, 1204], [1304, 1204], [], [], [], [], [1305, 1306, 1282, 1283], [1306,
    1283], [1307, 1308, 1206, 1208], [1308, 1309, 1208, 1210], [], [], [1309, 1210], [], [], [],
    [], [], [], [], [1205, 1206, 1207, 1022], [1206, 1208, 1022, 1001], [1207, 1022, 1209, 911],
    [1208, 1210, 1001, 999], [1209, 911, 1211, 900], [1210, 999], [1211, 900], [1310, 1207, 1311,
    1209], [], [1311, 1209, 1312, 1211], [], [], [], [1312, 1211], [], [], [], [], [], [], [], [],
    [1313, 1314, 1214, 1215, 1315, 1316, 1218, 1219], [1317, 1217, 1318, 1220], [], [], [1315,
    1316, 1218, 1219], [1318, 1220], [], [], [1319, 1222, 1320, 1223], [1320, 1223], [], [], [],
    [], [1321, 1225, 1322, 1226], [1322, 1226], [], [], [], [], [1323, 1324], [1324], [], [], [],
    [], [1325, 1326, 1327, 1328, 1231, 1232, 1233, 1234], [1329, 1328, 1236, 1234], [1330, 1331,
    1239, 1240], [1331, 1240], [], [], [], [], [1332, 1331, 1242, 1240], [], [1333, 1334, 1245,
    1246], [1334, 1246], [], [], [], [], [], [], [], [1335, 1334, 1248, 1246], [1336, 1337, 1251,
    1252], [1337, 1252], [], [], [], [1338, 1337, 1295, 1252], [1339, 1340], [1340], [], [], [],
    [1341, 1298, 1342, 1300], [], [1343, 1302], [], [], [], [1344, 1304], [], [], [1345, 1306], [],
    [], [1346, 1340], [1347, 1348, 1308, 1309], [1348, 1309], [], [], [], [], [], [], [], [],
    [1307, 1308, 1206, 1208], [1308, 1309, 1208, 1210], [1309, 1210], [1310, 1207, 1311, 1209],
    [1311, 1209, 1312, 1211], [1312, 1211], [1349, 1311, 1350, 1312], [], [1350, 1312], [], [], [],
    [], [], [], [], [], [], [1351, 1352, 1315, 1316], [1353, 1318], [], [], [1354, 1320], [], [],
    [1355, 1322], [], [], [1356, 1324], [], [], [1357], [], [], [1358, 1348], [], [], [], [], [],
    [1347, 1348, 1308, 1309], [1348, 1309], [1349, 1311, 1350, 1312], [1350, 1312], [1359, 1350],
    [], [], [], [], [], [], [1358, 1348], [1359, 1350]]

set_option maxRecDepth 100000 in
def BL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 13, 14, 4, 15, 16, 17, 18, 19,
    20, 21, 12, 17, 20, 21, 22, 21, 23, 24, 2, 25, 26, 27, 16, 28, 29, 30, 10, 28, 31, 32, 20, 32,
    33, 34, 6, 27, 29, 30, 20, 32, 33, 34, 13, 30, 33, 34, 23, 34, 35, 36, 1, 37, 25, 38, 15, 39,
    27, 40, 9, 41, 28, 42, 17, 42, 30, 43, 5, 39, 28, 42, 19, 44, 32, 45, 11, 42, 32, 45, 21, 45,
    34, 46, 3, 38, 27, 40, 17, 42, 30, 43, 11, 42, 32, 45, 21, 45, 34, 46, 7, 40, 30, 43, 21, 45,
    34, 46, 14, 43, 34, 46, 24, 46, 36, 47, 48, 49, 50, 49, 51, 49, 52, 49, 53, 49, 52, 49, 54, 49,
    55, 49, 56, 49, 52, 49, 57, 49, 55, 49, 58, 49, 55, 49, 59, 49, 60, 49, 61, 62, 6, 49, 49, 13,
    50, 52, 20, 49, 49, 23, 63, 54, 29, 49, 49, 33, 52, 55, 33, 49, 49, 35, 53, 58, 27, 49, 49, 30,
    52, 55, 32, 49, 49, 34, 54, 59, 30, 49, 49, 34, 55, 60, 34, 49, 49, 36, 64, 49, 65, 66, 67, 49,
    49, 49, 49, 49, 68, 49, 52, 49, 52, 55, 69, 49, 49, 49, 49, 49, 70, 49, 71, 49, 54, 59, 72, 49,
    49, 49, 49, 49, 73, 49, 55, 49, 55, 60, 73, 49, 49, 49, 49, 49, 74, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 65, 49, 52, 49, 54, 49, 55, 49, 75, 52, 49, 49, 76, 77,
    78, 79, 76, 52, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 78, 55, 49, 49, 52, 55, 49, 49, 52, 55,
    55, 60, 77, 55, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 79, 60, 49, 49, 55, 49, 55, 49, 49, 60,
    60, 49, 60, 49, 49, 80, 49, 49, 78, 49, 49, 49, 49, 49, 49, 49, 49, 49, 55, 49, 49, 49, 49, 49,
    49, 49, 81, 49, 49, 49, 55, 49, 49, 49, 49, 49, 49, 49, 64, 71, 52, 55, 49, 49, 49, 49, 67, 72,
    69, 73, 68, 73, 70, 74, 65, 54, 52, 55, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 49, 66, 59, 55, 60, 49, 49, 49, 49, 82, 49, 55, 49, 57, 49, 49, 49, 49, 49,
    83, 49, 55, 60, 49, 49, 49, 70, 55, 60, 49, 49, 49, 49, 49, 49, 49, 60, 80, 49, 49, 49, 49, 49,
    84, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 81, 55, 49, 49, 49, 49, 49, 49, 60, 49, 49, 49, 49, 49, 61, 53, 63, 54, 50, 52, 52, 55,
    49, 49, 49, 49, 49, 49, 49, 49, 6, 27, 29, 30, 20, 32, 33, 34, 13, 30, 33, 34, 23, 34, 35, 36,
    62, 58, 54, 59, 52, 55, 55, 60, 49, 49, 49, 49, 49, 49, 49, 49, 85, 49, 49, 49, 54, 49, 55, 49,
    86, 49, 49, 49, 87, 57, 52, 49, 49, 49, 52, 55, 33, 49, 49, 35, 57, 83, 55, 49, 49, 49, 55, 49,
    55, 60, 49, 49, 49, 49, 49, 49, 70, 49, 60, 49, 60, 80, 49, 49, 49, 49, 49, 49, 49, 49, 55, 49,
    60, 49, 49, 49, 49, 49, 49, 49, 49, 78, 55, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 60,
    49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 65, 54, 52, 55, 49, 49, 49, 49,
    57, 49, 55, 60, 49, 49, 49, 49, 49, 49, 49, 48, 56, 53, 58, 51, 57, 54, 59, 50, 52, 52, 55, 52,
    55, 55, 60, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 88, 49, 55, 49, 49,
    49, 49, 49, 85, 86, 54, 49, 49, 55, 49, 49, 49, 49, 49, 49, 82, 49, 57, 83, 55, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 49, 49, 57, 49, 55, 60, 49, 49, 55, 60, 60, 80, 49, 49, 49, 49, 80, 49, 49,
    49, 49, 60, 49, 49, 60, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 89, 49, 52, 49, 71, 49, 55, 49, 90, 49, 55, 49, 91, 49, 60, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 55, 49, 55, 49, 49, 60, 49, 49, 54, 49, 55, 49, 59, 49, 49, 49, 49, 55, 92, 49, 49, 49,
    49, 49, 49, 49, 49, 93, 94, 49, 49, 52, 55, 49, 49, 71, 91, 49, 49, 55, 60, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 52, 55, 49, 49, 55, 60, 49, 49, 54, 59, 49, 49, 49, 49, 95, 96, 81, 49, 49,
    49, 55, 55, 55, 49, 49, 49, 97, 49, 60, 49, 68, 70, 73, 74, 84, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 70, 55, 55, 60, 60, 49, 49, 98, 49, 99, 49, 99, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 100, 101, 49, 49, 100, 49, 100, 49, 101, 49, 49, 49, 100, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 99, 49, 49, 95, 55, 49, 49, 81,
    55, 49, 49, 96, 55, 49, 49, 55, 60, 55, 49, 49, 49, 49, 49, 49, 68, 73, 70, 74, 49, 70, 84, 49,
    49, 97, 60, 49, 49, 60, 49, 49, 60, 49, 60, 80, 49, 49, 49, 49, 49, 49, 84, 99, 49, 49, 49, 93,
    71, 52, 55, 49, 49, 49, 49, 94, 91, 55, 60, 49, 49, 49, 49, 54, 49, 59, 49, 52, 55, 49, 55, 60,
    49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 57, 83, 55, 60, 60, 80, 49, 49, 49, 49, 49,
    49, 89, 90, 71, 91, 52, 55, 55, 60, 49, 49, 49, 49, 49, 49, 49, 49, 92, 49, 49, 49, 54, 59, 55,
    49, 49, 49, 55, 49, 55, 60, 49, 49, 49, 49, 55, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49, 49, 86, 49, 49, 57, 83, 60, 60, 49, 80, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    102, 49, 55, 49, 91, 49, 60, 49, 49, 49, 49, 49, 55, 49, 60, 49, 91, 49, 49, 49, 49, 49, 55,
    60, 59, 103, 104, 49, 49, 55, 60, 49, 49, 49, 49, 49, 49, 55, 60, 49, 49, 49, 49, 55, 60, 105,
    106, 49, 49, 107, 49, 49, 49, 49, 49, 49, 49, 98, 99, 99, 100, 100, 101, 101, 105, 49, 106, 49,
    49, 49, 107, 49, 49, 49, 49, 49, 49, 49, 49, 103, 55, 49, 49, 104, 60, 49, 49, 55, 60, 49, 49,
    49, 49, 55, 60, 49, 49, 49, 49, 60, 80, 49, 49, 49, 49, 102, 91, 55, 60, 49, 49, 49, 49, 91,
    49, 55, 60, 49, 49, 49, 49, 49, 49, 49, 59, 55, 60, 49, 49, 49, 83, 60, 80, 49, 49, 49, 108,
    49, 60, 49, 49, 49, 60, 49, 49, 60, 49, 49, 60, 109, 110, 49, 49, 49, 49, 49, 49, 49, 49, 105,
    106, 107, 105, 106, 107, 109, 49, 110, 49, 49, 49, 49, 49, 49, 49, 49, 49, 108, 60, 49, 49, 60,
    49, 49, 60, 49, 49, 60, 49, 49, 80, 49, 49, 111, 49, 49, 49, 49, 49, 109, 110, 109, 110, 111,
    49, 49, 49, 49, 49, 49, 111, 111]

set_option maxRecDepth 100000 in
def BS : List (List ℕ) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 11, 13, 14, 4, 15, 16, 17,
    18, 19, 20, 21, 12, 17, 20, 21, 22, 21, 23, 24, 2, 25, 26, 27, 16, 28, 29, 30, 10, 28, 31, 32,
    20, 32, 33, 34, 6, 27, 29, 30, 20, 32, 33, 34, 13, 30, 33, 34, 23, 34, 35, 36, 1, 37, 25, 38,
    15, 39, 27, 40, 9, 41, 28, 42, 17, 42, 30, 43, 5, 39, 28, 42, 19, 44, 32, 45, 11, 42, 32, 45,
    21, 45, 34, 46, 3, 38, 27, 40, 17, 42, 30, 43, 11, 42, 32, 45, 21, 45, 34, 46, 7, 40, 30, 43,
    21, 45, 34, 46, 14, 43, 34, 46, 24, 46, 36, 47], [48, 3, 49, 7, 50, 11, 49, 14, 51, 17, 49, 21,
    52, 21, 49, 24, 53, 27, 49, 30, 52, 32, 49, 34, 54, 30, 49, 34, 55, 34, 49, 36, 56, 38, 49, 40,
    52, 42, 49, 43, 57, 42, 49, 45, 55, 45, 49, 46, 58, 40, 49, 43, 55, 45, 49, 46, 59, 43, 49, 46,
    60, 46, 49, 47], [61, 62, 6, 7, 49, 49, 13, 14, 50, 52, 20, 21, 49, 49, 23, 24, 63, 54, 29, 30,
    49, 49, 33, 34, 52, 55, 33, 34, 49, 49, 35, 36, 53, 58, 27, 40, 49, 49, 30, 43, 52, 55, 32, 45,
    49, 49, 34, 46, 54, 59, 30, 43, 49, 49, 34, 46, 55, 60, 34, 46, 49, 49, 36, 47], [62, 7, 49,
    14, 52, 21, 49, 24, 54, 30, 49, 34, 55, 34, 49, 36, 58, 40, 49, 43, 55, 45, 49, 46, 59, 43, 49,
    46, 60, 46, 49, 47], [64, 49, 65, 66, 67, 49, 13, 14, 49, 49, 49, 49, 68, 49, 23, 24, 52, 49,
    52, 55, 69, 49, 33, 34, 49, 49, 49, 49, 70, 49, 35, 36, 71, 49, 54, 59, 72, 49, 30, 43, 49, 49,
    49, 49, 73, 49, 34, 46, 55, 49, 55, 60, 73, 49, 34, 46, 49, 49, 49, 49, 74, 49, 36, 47], [49,
    66, 49, 14, 49, 49, 49, 24, 49, 55, 49, 34, 49, 49, 49, 36, 49, 59, 49, 43, 49, 49, 49, 46, 49,
    60, 49, 46, 49, 49, 49, 47], [65, 66, 13, 14, 49, 49, 23, 24, 52, 55, 33, 34, 49, 49, 35, 36,
    54, 59, 30, 43, 49, 49, 34, 46, 55, 60, 34, 46, 49, 49, 36, 47], [66, 14, 49, 24, 55, 34, 49,
    36, 59, 43, 49, 46, 60, 46, 49, 47], [75, 52, 49, 49, 76, 77, 78, 79, 76, 52, 49, 49, 22, 21,
    23, 24, 49, 49, 49, 49, 49, 49, 49, 49, 78, 55, 49, 49, 23, 34, 35, 36, 52, 55, 49, 49, 52, 55,
    55, 60, 77, 55, 49, 49, 21, 45, 34, 46, 49, 49, 49, 49, 49, 49, 49, 49, 79, 60, 49, 49, 24, 46,
    36, 47], [55, 49, 49, 79, 55, 49, 49, 24, 49, 49, 49, 49, 60, 49, 49, 36, 60, 49, 49, 60, 60,
    49, 49, 46, 49, 49, 49, 49, 80, 49, 49, 47], [49, 49, 78, 79, 49, 49, 23, 24, 49, 49, 49, 49,
    49, 49, 35, 36, 49, 49, 55, 60, 49, 49, 34, 46, 49, 49, 49, 49, 49, 49, 36, 47], [49, 79, 49,
    24, 49, 49, 49, 36, 49, 60, 49, 46, 49, 49, 49, 47], [81, 49, 78, 79, 68, 49, 23, 24, 49, 49,
    49, 49, 70, 49, 35, 36, 55, 49, 55, 60, 73, 49, 34, 46, 49, 49, 49, 49, 74, 49, 36, 47], [78,
    79, 23, 24, 49, 49, 35, 36, 55, 60, 34, 46, 49, 49, 36, 47], [79, 24, 49, 36, 60, 46, 49, 47],
    [82, 55, 49, 49, 55, 73, 49, 74, 57, 55, 49, 49, 55, 34, 49, 36, 49, 49, 49, 49, 49, 49, 49,
    49, 83, 60, 49, 49, 60, 46, 49, 47], [55, 60, 49, 49, 49, 49, 70, 74, 55, 60, 49, 49, 49, 49,
    35, 36, 49, 49, 49, 49, 49, 49, 49, 49, 60, 80, 49, 49, 49, 49, 36, 47], [60, 49, 49, 74, 60,
    49, 49, 36, 49, 49, 49, 49, 80, 49, 49, 47], [49, 49, 49, 49, 84, 49, 70, 74, 49, 49, 49, 49,
    70, 49, 35, 36, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 74, 49, 36, 47], [49, 49, 49,
    74, 49, 49, 49, 36, 49, 49, 49, 49, 49, 49, 49, 47], [49, 49, 70, 74, 49, 49, 35, 36, 49, 49,
    49, 49, 49, 49, 36, 47], [49, 74, 49, 36, 49, 49, 49, 47], [84, 49, 70, 74, 70, 49, 35, 36, 49,
    49, 49, 49, 74, 49, 36, 47], [70, 74, 35, 36, 49, 49, 36, 47], [74, 36, 49, 47], [85, 54, 49,
    55, 49, 49, 49, 49, 54, 30, 49, 34, 55, 34, 49, 36, 86, 59, 49, 60, 49, 49, 49, 49, 59, 43, 49,
    46, 60, 46, 49, 47], [87, 57, 52, 55, 49, 49, 49, 49, 52, 55, 33, 34, 49, 49, 35, 36, 57, 83,
    55, 60, 49, 49, 49, 49, 55, 60, 34, 46, 49, 49, 36, 47], [57, 55, 49, 49, 55, 34, 49, 36, 83,
    60, 49, 49, 60, 46, 49, 47], [49, 60, 49, 49, 49, 49, 49, 36, 49, 80, 49, 49, 49, 49, 49, 47],
    [55, 60, 49, 49, 49, 49, 35, 36, 60, 80, 49, 49, 49, 49, 36, 47], [60, 49, 49, 36, 80, 49, 49,
    47], [49, 49, 49, 49, 49, 49, 35, 36, 49, 49, 49, 49, 49, 49, 36, 47], [49, 49, 49, 36, 49, 49,
    49, 47], [49, 49, 35, 36, 49, 49, 36, 47], [49, 36, 49, 47], [35, 36, 36, 47], [36, 47], [88,
    58, 49, 59, 55, 55, 49, 60, 49, 49, 49, 49, 49, 49, 49, 49, 58, 40, 49, 43, 55, 45, 49, 46, 59,
    43, 49, 46, 60, 46, 49, 47], [86, 59, 49, 60, 49, 49, 49, 49, 59, 43, 49, 46, 60, 46, 49, 47],
    [49, 83, 49, 60, 49, 49, 49, 49, 49, 60, 49, 46, 49, 49, 49, 47], [83, 60, 49, 49, 60, 46, 49,
    47], [80, 49, 49, 80, 49, 49, 49, 49, 49, 49, 49, 49, 80, 49, 49, 47], [49, 80, 49, 49, 49, 49,
    49, 47], [80, 49, 49, 47], [49, 49, 49, 49, 49, 49, 49, 47], [49, 49, 49, 47], [49, 47], [47],
    [89, 62, 49, 49, 52, 52, 49, 49, 71, 54, 49, 49, 55, 55, 49, 49, 90, 58, 49, 49, 55, 55, 49,
    49, 91, 59, 49, 49, 60, 60, 49, 49], [], [49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49, 49,
    49, 49, 49], [55, 60, 49, 49, 55, 60, 49, 49, 49, 49, 49, 49, 60, 80, 49, 49], [49, 49, 49, 49,
    49, 49, 49, 49], [54, 57, 49, 49, 55, 55, 49, 49, 59, 83, 49, 49, 60, 60, 49, 49], [55, 60, 49,
    49, 60, 80, 49, 49], [49, 49, 49, 49], [92, 86, 49, 49, 49, 49, 49, 49, 91, 59, 49, 49, 60, 60,
    49, 49], [49, 49, 49, 49, 60, 80, 49, 49], [59, 83, 49, 49, 60, 60, 49, 49], [60, 80, 49, 49],
    [49, 49], [93, 94, 65, 66, 49, 49, 49, 49, 52, 55, 52, 55, 49, 49, 49, 49, 71, 91, 54, 59, 49,
    49, 49, 49, 55, 60, 55, 60, 49, 49, 49, 49], [94, 66, 49, 49, 55, 55, 49, 49, 91, 59, 49, 49,
    60, 60, 49, 49], [52, 55, 55, 60, 49, 49, 49, 49, 55, 60, 60, 80, 49, 49, 49, 49], [95, 96, 81,
    78, 49, 49, 49, 49, 55, 55, 55, 55, 49, 49, 49, 49], [96, 97, 78, 79, 49, 49, 49, 49, 55, 60,
    55, 60, 49, 49, 49, 49], [97, 79, 49, 49, 60, 60, 49, 49], [81, 78, 68, 23, 49, 49, 70, 35, 55,
    55, 73, 34, 49, 49, 74, 36], [84, 70, 70, 35, 49, 49, 74, 36], [49, 49, 70, 35, 49, 49, 74,
    36], [70, 35, 74, 36], [55, 55, 60, 60, 49, 49, 49, 49], [60, 60, 49, 49, 49, 49, 74, 36], [49,
    49, 74, 36], [74, 36], [98, 49, 99, 49, 99, 49, 84, 49, 49, 49, 49, 49, 49, 49, 49, 49], [99,
    49, 100, 101, 84, 49, 70, 74, 49, 49, 49, 49, 49, 49, 49, 49], [49, 101, 49, 74, 49, 49, 49,
    49], [100, 101, 70, 74, 49, 49, 49, 49], [101, 74, 49, 49], [49], [99, 100, 84, 70, 49, 49, 49,
    49], [60, 49, 49, 49, 60, 49, 49, 49], [80, 49, 49, 49], [84, 70, 70, 35], [57, 55, 55, 60, 83,
    60, 60, 80], [83, 60, 60, 80], [55, 60, 49, 49, 49, 49, 49, 49, 60, 80, 49, 49, 49, 49, 49,
    49], [86, 59, 49, 49, 59, 83, 49, 49], [102, 94, 49, 49, 55, 55, 49, 49, 91, 91, 49, 49, 60,
    60, 49, 49], [91, 59, 49, 49, 60, 60, 49, 49], [60, 60, 49, 49], [59, 83, 60, 60], [103, 104,
    96, 97, 49, 49, 49, 49, 55, 60, 55, 60, 49, 49, 49, 49], [104, 97, 49, 49, 60, 60, 49, 49],
    [105, 106, 99, 100, 49, 49, 49, 49], [106, 107, 100, 101, 49, 49, 49, 49], [107, 101, 49, 49],
    [98, 99, 99, 84], [99, 100, 84, 70], [100, 101, 70, 74], [101, 74], [108, 104, 49, 49, 60, 60,
    49, 49], [109, 110, 106, 107, 49, 49, 49, 49], [110, 107, 49, 49], [105, 106, 99, 100], [106,
    107, 100, 101], [107, 101], [111, 110, 49, 49], [109, 110, 106, 107], [110, 107], [111, 110]]

set_option maxRecDepth 100000 in
def VT : List (List ℕ) := [[1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1,
    1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [128, 64, 64, 32, 64,
    32, 32, 16, 64, 32, 32, 16, 32, 16, 8, 32, 32, 16, 32, 16, 16, 8, 16, 8, 4, 32, 32, 16, 16, 16,
    8, 16, 8, 8, 4, 4, 2, 32, 16, 16, 8, 16, 8, 4, 8, 4, 2, 1, 32, 0, 16, 16, 8, 16, 8, 4, 16, 8,
    8, 4, 2, 32, 16, 16, 16, 16, 8, 16, 8, 8, 4, 8, 8, 4, 2, 16, 16, 8, 8, 4, 1, 8, 8, 4, 4, 8, 4,
    16, 8, 16, 8, 4, 4, 16, 8, 8, 8, 4, 4, 4, 4, 2, 8, 8, 4, 4, 4, 2, 4, 4, 2, 2], [2187, 405, 405,
    135, 225, 45, 135, 45, 225, 30, 45, 15, 75, 45, 15, 55, 30, 10, 25, 5, 15, 5, 25, 15, 5, 75,
    99, 33, 6, 18, 6, 9, 3, 9, 3, 9, 3, 75, 25, 11, 11, 4, 2, 2, 1, 1, 1, 1, 108, 0, 0, 15, 0, 36,
    9, 0, 20, 3, 12, 3, 0, 108, 36, 27, 48, 36, 12, 60, 20, 12, 12, 12, 8, 4, 4, 16, 20, 4, 12, 4,
    0, 16, 4, 1, 16, 27, 9, 9, 16, 36, 12, 4, 12, 36, 12, 16, 12, 4, 16, 16, 12, 4, 12, 12, 4, 16,
    12, 4, 4, 12, 4, 4], [6869, 566, 660, 165, 368, 46, 184, 46, 196, 14, 56, 14, 112, 56, 14, 24,
    32, 8, 64, 8, 32, 8, 64, 32, 8, 80, 48, 12, 4, 16, 4, 16, 4, 16, 4, 16, 4, 66, 20, 3, 3, 1, 1,
    1, 1, 1, 1, 1, 124, 0, 0, 0, 0, 16, 0, 0, 28, 0, 4, 0, 0, 124, 31, 0, 56, 32, 8, 98, 56, 28,
    28, 0, 7, 7, 7, 64, 64, 8, 32, 8, 0, 56, 0, 0, 49, 4, 1, 0, 16, 32, 7, 0, 4, 32, 8, 56, 32, 8,
    64, 56, 32, 8, 8, 32, 8, 56, 32, 8, 8, 32, 8, 8], [12856, 522, 685, 137, 504, 42, 210, 42, 484,
    22, 110, 22, 264, 110, 22, 24, 60, 12, 144, 12, 60, 12, 144, 60, 12, 25, 50, 10, 5, 25, 5, 25,
    5, 25, 5, 25, 5, 34, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 74, 0, 0, 0, 0, 0, 0, 0, 5, 0, 0, 0, 0, 80,
    16, 0, 176, 80, 16, 242, 132, 55, 55, 0, 11, 11, 11, 225, 180, 15, 75, 15, 0, 165, 0, 0, 121,
    0, 0, 0, 1, 16, 0, 0, 0, 80, 16, 176, 80, 16, 225, 165, 75, 15, 16, 80, 16, 176, 80, 16, 16,
    80, 16, 16], [20275, 417, 798, 133, 1088, 64, 384, 64, 1156, 34, 204, 34, 578, 204, 34, 34,
    102, 17, 289, 17, 102, 17, 289, 102, 17, 24, 72, 12, 6, 36, 6, 36, 6, 36, 6, 36, 6, 10, 4, 2,
    2, 1, 1, 1, 1, 1, 1, 1, 32, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 32, 0, 496, 186, 31, 544,
    272, 96, 96, 0, 16, 16, 16, 676, 442, 26, 156, 26, 0, 416, 0, 0, 256, 0, 0, 0, 0, 32, 0, 0, 0,
    192, 32, 496, 186, 31, 676, 416, 156, 26, 32, 192, 32, 496, 186, 31, 32, 192, 32, 32], [31899,
    440, 1379, 197, 2254, 98, 686, 98, 2601, 51, 357, 51, 1173, 357, 51, 46, 161, 23, 529, 23, 161,
    23, 529, 161, 23, 28, 98, 14, 7, 49, 7, 49, 7, 49, 7, 49, 7, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1,
    64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 441, 63, 0, 1254, 399, 57, 1122, 506, 154, 154, 0, 22,
    22, 22, 1764, 966, 42, 294, 42, 0, 924, 0, 0, 484, 0, 0, 0, 0, 64, 0, 0, 0, 441, 63, 1254, 399,
    57, 1764, 924, 294, 42, 64, 441, 63, 1254, 399, 57, 64, 441, 63, 64], [52532, 637, 2360, 295,
    4470, 149, 1192, 149, 5476, 74, 592, 74, 2220, 592, 74, 60, 240, 30, 900, 30, 240, 30, 900,
    240, 30, 32, 128, 16, 8, 64, 8, 64, 8, 64, 8, 64, 8, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 127, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 960, 120, 0, 2871, 792, 99, 2146, 870, 232, 232, 0, 29, 29,
    29, 4096, 1920, 64, 512, 64, 0, 1856, 0, 0, 841, 0, 0, 0, 0, 127, 0, 0, 0, 960, 120, 2871, 792,
    99, 4096, 1856, 512, 64, 127, 960, 120, 2871, 792, 99, 127, 960, 120, 127], [89135, 932, 3996,
    444, 8474, 223, 2007, 223, 10816, 104, 936, 104, 3952, 936, 104, 76, 342, 38, 1444, 38, 342,
    38, 1444, 342, 38, 36, 162, 18, 9, 81, 9, 81, 9, 81, 9, 81, 9, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1,
    247, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1971, 219, 0, 6031, 1467, 163, 3848, 1406, 333, 333,
    0, 37, 37, 37, 8649, 3534, 93, 837, 93, 0, 3441, 0, 0, 1369, 0, 0, 0, 0, 247, 0, 0, 0, 1971,
    219, 6031, 1467, 163, 8649, 3441, 837, 93, 247, 1971, 219, 6031, 1467, 163, 247, 1971, 219,
    247], [152495, 1376, 6670, 667, 15369, 327, 3270, 327, 20164, 142, 1420, 142, 6674, 1420, 142,
    94, 470, 47, 2209, 47, 470, 47, 2209, 470, 47, 40, 200, 20, 10, 100, 10, 100, 10, 100, 10, 100,
    10, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 466, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3820, 382, 0,
    11776, 2560, 256, 6532, 2162, 460, 460, 0, 46, 46, 46, 16900, 6110, 130, 1300, 130, 0, 5980, 0,
    0, 2116, 0, 0, 0, 0, 466, 0, 0, 0, 3820, 382, 11776, 2560, 256, 16900, 5980, 1300, 130, 466,
    3820, 382, 11776, 2560, 256, 466, 3820, 382, 466], [259230, 2043, 10934, 994, 26733, 469, 5159,
    469, 35721, 189, 2079, 189, 10773, 2079, 189, 114, 627, 57, 3249, 57, 627, 57, 3249, 627, 57,
    44, 242, 22, 11, 121, 11, 121, 11, 121, 11, 121, 11, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 848, 0,
    0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7018, 638, 0, 21616, 4246, 386, 10584, 3192, 616, 616, 0, 56,
    56, 56, 30976, 10032, 176, 1936, 176, 0, 9856, 0, 0, 3136, 0, 0, 0, 0, 848, 0, 0, 0, 7018, 638,
    21616, 4246, 386, 30976, 9856, 1936, 176, 848, 7018, 638, 21616, 4246, 386, 848, 7018, 638,
    848], [434069, 3037, 17556, 1463, 44744, 658, 7896, 658, 60516, 246, 2952, 246, 16728, 2952,
    246, 136, 816, 68, 4624, 68, 816, 68, 4624, 816, 68, 48, 288, 24, 12, 144, 12, 144, 12, 144,
    12, 144, 12, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1486, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12288,
    1024, 0, 37654, 6744, 562, 16482, 4556, 804, 804, 0, 67, 67, 67, 53824, 15776, 232, 2784, 232,
    0, 15544, 0, 0, 4489, 0, 0, 0, 0, 1486, 0, 0, 0, 12288, 1024, 37654, 6744, 562, 53824, 15544,
    2784, 232, 1486, 12288, 1024, 37654, 6744, 562, 1486, 12288, 1024, 1486], [712692, 4500, 27573,
    2121, 72320, 904, 11752, 904, 98596, 314, 4082, 314, 25120, 4082, 314, 160, 1040, 80, 6400, 80,
    1040, 80, 6400, 1040, 80, 52, 338, 26, 13, 169, 13, 169, 13, 169, 13, 169, 13, 9, 4, 2, 2, 1,
    1, 1, 1, 1, 1, 1, 2510, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 20618, 1586, 0, 62726, 10322, 794,
    24806, 6320, 1027, 1027, 0, 79, 79, 79, 89401, 23920, 299, 3887, 299, 0, 23621, 0, 0, 6241, 0,
    0, 0, 0, 2510, 0, 0, 0, 20618, 1586, 62726, 10322, 794, 89401, 23621, 3887, 299, 2510, 20618,
    1586, 62726, 10322, 794, 2510, 20618, 1586, 2510], [1145194, 6621, 42350, 3025, 113274, 1218,
    17052, 1218, 155236, 394, 5516, 394, 36642, 5516, 394, 186, 1302, 93, 8649, 93, 1302, 93, 8649,
    1302, 93, 56, 392, 28, 14, 196, 14, 196, 14, 196, 14, 196, 14, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1,
    4096, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 33320, 2380, 0, 100556, 15302, 1093, 36248, 8556,
    1288, 1288, 0, 92, 92, 92, 142884, 35154, 378, 5292, 378, 0, 34776, 0, 0, 8464, 0, 0, 0, 0,
    4096, 0, 0, 0, 33320, 2380, 100556, 15302, 1093, 142884, 34776, 5292, 378, 4096, 33320, 2380,
    100556, 15302, 1093, 4096, 33320, 2380, 4096], [1800237, 9646, 63645, 4243, 172484, 1612,
    24180, 1612, 237169, 487, 7305, 487, 52109, 7305, 487, 214, 1605, 107, 11449, 107, 1605, 107,
    11449, 1605, 107, 60, 450, 30, 15, 225, 15, 225, 15, 225, 15, 225, 15, 9, 4, 2, 2, 1, 1, 1, 1,
    1, 1, 1, 6476, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 52095, 3473, 0, 155926, 22065, 1471, 51622,
    11342, 1590, 1590, 0, 106, 106, 106, 220900, 50290, 470, 7050, 470, 0, 49820, 0, 0, 11236, 0,
    0, 0, 0, 6476, 0, 0, 0, 52095, 3473, 155926, 22065, 1471, 220900, 49820, 7050, 470, 6476,
    52095, 3473, 155926, 22065, 1471, 6476, 52095, 3473, 6476], [2769954, 13889, 93680, 5855,
    256078, 2099, 33584, 2099, 352836, 594, 9504, 594, 72468, 9504, 594, 244, 1952, 122, 14884,
    122, 1952, 122, 14884, 1952, 122, 64, 512, 32, 16, 256, 16, 256, 16, 256, 16, 256, 16, 9, 4, 2,
    2, 1, 1, 1, 1, 1, 1, 1, 9949, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 79104, 4944, 0, 234861,
    31056, 1941, 71874, 14762, 1936, 1936, 0, 121, 121, 121, 331776, 70272, 576, 9216, 576, 0,
    69696, 0, 0, 14641, 0, 0, 0, 0, 9949, 0, 0, 0, 79104, 4944, 234861, 31056, 1941, 331776, 69696,
    9216, 576, 9949, 79104, 4944, 234861, 31056, 1941, 9949, 79104, 4944, 9949], [4175669, 19744,
    135218, 7954, 371634, 2693, 45781, 2693, 512656, 716, 12172, 716, 98808, 12172, 716, 276, 2346,
    138, 19044, 138, 2346, 138, 19044, 2346, 138, 68, 578, 34, 17, 289, 17, 289, 17, 289, 17, 289,
    17, 9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 14893, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 117045, 6885,
    0, 344829, 42789, 2517, 98092, 18906, 2329, 2329, 0, 137, 137, 137, 485809, 96186, 697, 11849,
    697, 0, 95489, 0, 0, 18769, 0, 0, 0, 0, 14893, 0, 0, 0, 117045, 6885, 344829, 42789, 2517,
    485809, 95489, 11849, 697, 14893, 117045, 6885, 344829, 42789, 2517, 14893, 117045, 6885,
    14893]]

set_option maxRecDepth 100000 in
def IL : List ℕ := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21,
    22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45,
    46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69,
    70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93,
    94, 95, 96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113,
    114, 115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127]

set_option maxRecDepth 100000 in
def AV : List ℕ := [0, 128, 2187, 6869, 12856, 20275, 31899, 52532, 89135, 152495, 259230, 434069,
    712692, 1145194, 1800237, 2769954, 4175669, 6174497]

set_option maxRecDepth 100000 in
def LC : List (ℕ × ℕ) := [(1, 8), (28, 6), (70, 4), (28, 2), (1, 0)]

set_option maxRecDepth 100000 in
def RC : List (ℕ × ℕ) := [(8, 7), (56, 5), (56, 3), (8, 1)]

set_option maxRecDepth 100000 in
private def h1All : ℕ → Bool := (c1 7 2 COc true [1, 2] RL SI 1360)

set_option maxRecDepth 100000 in
theorem h1_0 : (List.range' 0 272).all h1All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1_1 : (List.range' 272 272).all h1All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1_2 : (List.range' 544 272).all h1All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1_3 : (List.range' 816 272).all h1All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h1_4 : (List.range' 1088 272).all h1All = true := by
  decide +kernel

theorem h1 : chk1 7 2 COc true [1, 2] RL SI 1360 = true :=
  chk1_of 7 2 COc true [1, 2] RL SI 1360 (all_split h1All 0 1088 272 (all_split h1All 0 816 272 (all_split h1All 0 544 272 (all_split h1All 0 272 272 h1_0 h1_1) h1_2) h1_3) h1_4)

set_option maxRecDepth 100000 in
private def h2All : ℕ → Bool := (c2 SI BL BS 112)

set_option maxRecDepth 100000 in
theorem h2_0 : (List.range' 0 272).all h2All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h2_1 : (List.range' 272 272).all h2All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h2_2 : (List.range' 544 272).all h2All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h2_3 : (List.range' 816 272).all h2All = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem h2_4 : (List.range' 1088 272).all h2All = true := by
  decide +kernel

theorem h2 : chk2 SI BL BS 1360 112 = true :=
  chk2_of SI BL BS 1360 112 (all_split h2All 0 1088 272 (all_split h2All 0 816 272 (all_split h2All 0 544 272 (all_split h2All 0 272 272 h2_0 h2_1) h2_2) h2_3) h2_4)

set_option maxRecDepth 100000 in
theorem hV : chkV BS VT 112 16 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem hI : chkI VT 112 LC RC 6 = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem h3 : chk3 7 2 COc RL 1360 IL = true := by decide +kernel

theorem hJ : ∀ p ∈ LC ++ RC, 6 + p.2 ≤ 16 := by decide

set_option maxRecDepth 100000 in
theorem hAV : ∀ N ≤ 16, (IL.map (fun t => gL (VT.getD N []) (gL BL t))).sum = gL AV (N + 1) := by
  decide +kernel

theorem hid (M : ℕ) : Lin LC (Ac 7 2 COc true [1, 2]) (6 + M) = Lin RC (Ac 7 2 COc true [1, 2]) (6 + M) :=
  A_ident 7 2 COc true [1, 2] RL SI BL BS VT 1360 112 16 h1 h2 hV LC RC 6 hI hJ IL h3 M

theorem hval (N : ℕ) (hN : N ≤ 16) : a (N + 1) = gL AV (N + 1) := by
  rw [a_eq, A_val 7 2 COc true [1, 2] RL SI BL BS VT 1360 112 16 h1 h2 hV IL h3 N hN, hAV N hN]

/-! The rest is about any sequence with these properties (kept abstract for the kernel). -/

theorem recN (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) (M : ℕ) : 1 * f (M + 15) + 28 * f (M + 15 - 2) + 70 * f (M + 15 - 4) + 28 * f (M + 15 - 6) + 1 * f (M + 15 - 8) = 8 * f (M + 15 - 1) + 56 * f (M + 15 - 3) + 56 * f (M + 15 - 5) + 8 * f (M + 15 - 7) := by
  have h := hid M
  simp only [LC, RC, Lin, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h
  rw [show M + 15 - 1 = 6 + M + 7 + 1 by omega, ha (6 + M + 7), show M + 15 - 2 = 6 + M + 6 + 1 by omega, ha (6 + M + 6), show M + 15 - 3 = 6 + M + 5 + 1 by omega, ha (6 + M + 5), show M + 15 - 4 = 6 + M + 4 + 1 by omega, ha (6 + M + 4), show M + 15 - 5 = 6 + M + 3 + 1 by omega, ha (6 + M + 3), show M + 15 - 6 = 6 + M + 2 + 1 by omega, ha (6 + M + 2), show M + 15 - 7 = 6 + M + 1 + 1 by omega, ha (6 + M + 1), show M + 15 - 8 = 6 + M + 1 by omega, ha (6 + M), show M + 15 = 6 + M + 8 + 1 by omega, ha (6 + M + 8)]
  omega

theorem recZ (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) (n : ℕ) (hn : 13 < n) : (f n : ℤ) = 8 * f (n - 1) - 28 * f (n - 2) + 56 * f (n - 3) - 70 * f (n - 4) + 56 * f (n - 5) - 28 * f (n - 6) + 8 * f (n - 7) - f (n - 8) := by
  have v1 : f 1 = 128 := hval 0 (by norm_num)
  have v2 : f 2 = 2187 := hval 1 (by norm_num)
  have v3 : f 3 = 6869 := hval 2 (by norm_num)
  have v4 : f 4 = 12856 := hval 3 (by norm_num)
  have v5 : f 5 = 20275 := hval 4 (by norm_num)
  have v6 : f 6 = 31899 := hval 5 (by norm_num)
  have v7 : f 7 = 52532 := hval 6 (by norm_num)
  have v8 : f 8 = 89135 := hval 7 (by norm_num)
  have v9 : f 9 = 152495 := hval 8 (by norm_num)
  have v10 : f 10 = 259230 := hval 9 (by norm_num)
  have v11 : f 11 = 434069 := hval 10 (by norm_num)
  have v12 : f 12 = 712692 := hval 11 (by norm_num)
  have v13 : f 13 = 1145194 := hval 12 (by norm_num)
  have v14 : f 14 = 1800237 := hval 13 (by norm_num)
  have v15 : f 15 = 2769954 := hval 14 (by norm_num)
  have v16 : f 16 = 4175669 := hval 15 (by norm_num)
  have v17 : f 17 = 6174497 := hval 16 (by norm_num)
  by_cases hb : 15 ≤ n
  · obtain ⟨M, rfl⟩ : ∃ M, n = M + 15 := ⟨n - 15, by omega⟩
    have := recN f A ha hid hval M
    omega
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]

theorem recQ (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) (n : ℕ) (hn : 13 < n) : (f n : ℚ) = 8 * (f (n - 1) : ℚ) - 28 * (f (n - 2) : ℚ) + 56 * (f (n - 3) : ℚ) - 70 * (f (n - 4) : ℚ) + 56 * (f (n - 5) : ℚ) - 28 * (f (n - 6) : ℚ) + 8 * (f (n - 7) : ℚ) - (f (n - 8) : ℚ) := by
  have := recZ f A ha hid hval n hn
  exact_mod_cast this

theorem poly (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) (n : ℕ) (hn : 5 < n) : (f n : ℚ) = (4/315) * (n : ℚ) ^ 7 - (1/45) * (n : ℚ) ^ 6 + (34/45) * (n : ℚ) ^ 5 + (221/72) * (n : ℚ) ^ 4 + (4507/180) * (n : ℚ) ^ 3 + (42283/360) * (n : ℚ) ^ 2 + (53997/140) * (n : ℚ) + 7577 := by
  have v1 : f 1 = 128 := hval 0 (by norm_num)
  have v2 : f 2 = 2187 := hval 1 (by norm_num)
  have v3 : f 3 = 6869 := hval 2 (by norm_num)
  have v4 : f 4 = 12856 := hval 3 (by norm_num)
  have v5 : f 5 = 20275 := hval 4 (by norm_num)
  have v6 : f 6 = 31899 := hval 5 (by norm_num)
  have v7 : f 7 = 52532 := hval 6 (by norm_num)
  have v8 : f 8 = 89135 := hval 7 (by norm_num)
  have v9 : f 9 = 152495 := hval 8 (by norm_num)
  have v10 : f 10 = 259230 := hval 9 (by norm_num)
  have v11 : f 11 = 434069 := hval 10 (by norm_num)
  have v12 : f 12 = 712692 := hval 11 (by norm_num)
  have v13 : f 13 = 1145194 := hval 12 (by norm_num)
  have v14 : f 14 = 1800237 := hval 13 (by norm_num)
  have v15 : f 15 = 2769954 := hval 14 (by norm_num)
  have v16 : f 16 = 4175669 := hval 15 (by norm_num)
  have v17 : f 17 = 6174497 := hval 16 (by norm_num)
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  by_cases hs : n ≤ 13
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 8 := ⟨n - 8, by omega⟩
    rw [recQ f A ha hid hval (k + 8) (by omega), ih (k + 8 - 1) (by omega) (by omega), ih (k + 8 - 2) (by omega) (by omega), ih (k + 8 - 3) (by omega) (by omega), ih (k + 8 - 4) (by omega) (by omega), ih (k + 8 - 5) (by omega) (by omega), ih (k + 8 - 6) (by omega) (by omega), ih (k + 8 - 7) (by omega) (by omega), ih (k + 8 - 8) (by omega) (by omega)]
    simp only [show k + 8 - 1 = k + 7 by omega, show k + 8 - 2 = k + 6 by omega, show k + 8 - 3 = k + 5 by omega, show k + 8 - 4 = k + 4 by omega, show k + 8 - 5 = k + 3 by omega, show k + 8 - 6 = k + 2 by omega, show k + 8 - 7 = k + 1 by omega, show k + 8 - 8 = k + 0 by omega]
    push_cast
    ring

theorem gf (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) * (1 - X) ^ 8 =
    X * (128 + 1163 * X - 7043 * X ^ 2 + 11972 * X ^ 3 - 3753 * X ^ 4 - 9075 * X ^ 5 + 7046 * X ^ 6 + 2119 * X ^ 7 - 1755 * X ^ 8 - 2009 * X ^ 9 + 1146 * X ^ 10 + 346 * X ^ 11 - 221 * X ^ 12) := by
  have v1 : f 1 = 128 := hval 0 (by norm_num)
  have v2 : f 2 = 2187 := hval 1 (by norm_num)
  have v3 : f 3 = 6869 := hval 2 (by norm_num)
  have v4 : f 4 = 12856 := hval 3 (by norm_num)
  have v5 : f 5 = 20275 := hval 4 (by norm_num)
  have v6 : f 6 = 31899 := hval 5 (by norm_num)
  have v7 : f 7 = 52532 := hval 6 (by norm_num)
  have v8 : f 8 = 89135 := hval 7 (by norm_num)
  have v9 : f 9 = 152495 := hval 8 (by norm_num)
  have v10 : f 10 = 259230 := hval 9 (by norm_num)
  have v11 : f 11 = 434069 := hval 10 (by norm_num)
  have v12 : f 12 = 712692 := hval 11 (by norm_num)
  have v13 : f 13 = 1145194 := hval 12 (by norm_num)
  have v14 : f 14 = 1800237 := hval 13 (by norm_num)
  have v15 : f 15 = 2769954 := hval 14 (by norm_num)
  have v16 : f 16 = 4175669 := hval 15 (by norm_num)
  have v17 : f 17 = 6174497 := hval 16 (by norm_num)
  set F : PowerSeries ℚ := PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) with hF
  have hmul : F * (1 - X) ^ 8 = F - C (8 : ℚ) * (X ^ 1 * F) + C (28 : ℚ) * (X ^ 2 * F) - C (56 : ℚ) * (X ^ 3 * F) + C (70 : ℚ) * (X ^ 4 * F) - C (56 : ℚ) * (X ^ 5 * F) + C (28 : ℚ) * (X ^ 6 * F) - C (8 : ℚ) * (X ^ 7 * F) + X ^ 8 * F := by
    (try simp only [map_ofNat]); ring
  have hnum : (X * (128 + 1163 * X - 7043 * X ^ 2 + 11972 * X ^ 3 - 3753 * X ^ 4 - 9075 * X ^ 5 + 7046 * X ^ 6 + 2119 * X ^ 7 - 1755 * X ^ 8 - 2009 * X ^ 9 + 1146 * X ^ 10 + 346 * X ^ 11 - 221 * X ^ 12) : PowerSeries ℚ) = C (128 : ℚ) * X ^ 1 + C (1163 : ℚ) * X ^ 2 - C (7043 : ℚ) * X ^ 3 + C (11972 : ℚ) * X ^ 4 - C (3753 : ℚ) * X ^ 5 - C (9075 : ℚ) * X ^ 6 + C (7046 : ℚ) * X ^ 7 + C (2119 : ℚ) * X ^ 8 - C (1755 : ℚ) * X ^ 9 - C (2009 : ℚ) * X ^ 10 + C (1146 : ℚ) * X ^ 11 + C (346 : ℚ) * X ^ 12 - C (221 : ℚ) * X ^ 13 := by
    (try simp only [map_ofNat]); ring
  rw [hmul, hnum]
  ext n
  simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow_mul', coeff_X_pow, hF, coeff_mk]
  by_cases hn : 14 ≤ n
  · simp only [if_pos (show 1 ≤ n by omega),
      if_pos (show 2 ≤ n by omega),
      if_pos (show 3 ≤ n by omega),
      if_pos (show 4 ≤ n by omega),
      if_pos (show 5 ≤ n by omega),
      if_pos (show 6 ≤ n by omega),
      if_pos (show 7 ≤ n by omega),
      if_pos (show 8 ≤ n by omega),
      if_neg (show n ≠ 1 by omega),
      if_neg (show n ≠ 2 by omega),
      if_neg (show n ≠ 3 by omega),
      if_neg (show n ≠ 4 by omega),
      if_neg (show n ≠ 5 by omega),
      if_neg (show n ≠ 6 by omega),
      if_neg (show n ≠ 7 by omega),
      if_neg (show n ≠ 8 by omega),
      if_neg (show n ≠ 9 by omega),
      if_neg (show n ≠ 10 by omega),
      if_neg (show n ≠ 11 by omega),
      if_neg (show n ≠ 12 by omega),
      if_neg (show n ≠ 13 by omega),
      if_neg (show n ≠ 0 by omega),
      if_neg (show n - 1 ≠ 0 by omega),
      if_neg (show n - 2 ≠ 0 by omega),
      if_neg (show n - 3 ≠ 0 by omega),
      if_neg (show n - 4 ≠ 0 by omega),
      if_neg (show n - 5 ≠ 0 by omega),
      if_neg (show n - 6 ≠ 0 by omega),
      if_neg (show n - 7 ≠ 0 by omega),
      if_neg (show n - 8 ≠ 0 by omega),
      mul_zero, sub_zero, add_zero, mul_one, neg_zero]
    rw [recQ f A ha hid hval n (by omega)]
    ring
  · interval_cases n <;> norm_num [v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, v12, v13, v14, v15, v16, v17]

theorem final (f A : ℕ → ℕ) (ha : ∀ N, f (N + 1) = A N) (hid : ∀ M, Lin LC A (6 + M) = Lin RC A (6 + M)) (hval : ∀ N ≤ 16, f (N + 1) = gL AV (N + 1)) :
    (∀ n : ℕ, 5 < n → (f n : ℚ) = (4/315) * (n : ℚ) ^ 7 - (1/45) * (n : ℚ) ^ 6 + (34/45) * (n : ℚ) ^ 5 + (221/72) * (n : ℚ) ^ 4 + (4507/180) * (n : ℚ) ^ 3 + (42283/360) * (n : ℚ) ^ 2 + (53997/140) * (n : ℚ) + 7577) ∧
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (f n : ℚ)) * (1 - X) ^ 8 =
      X * (128 + 1163 * X - 7043 * X ^ 2 + 11972 * X ^ 3 - 3753 * X ^ 4 - 9075 * X ^ 5 + 7046 * X ^ 6 + 2119 * X ^ 7 - 1755 * X ^ 8 - 2009 * X ^ 9 + 1146 * X ^ 10 + 346 * X ^ 11 - 221 * X ^ 12) ∧
    ∀ n : ℕ, 13 < n → (f n : ℤ) = 8 * f (n - 1) - 28 * f (n - 2) + 56 * f (n - 3) - 70 * f (n - 4) + 56 * f (n - 5) - 28 * f (n - 6) + 8 * f (n - 7) - f (n - 8) :=
  ⟨fun n hn => poly f A ha hid hval n hn, gf f A ha hid hval, fun n hn => recZ f A ha hid hval n hn⟩

end PA223954

theorem OMA.solution : type_of% @OMA.S_oeis_a223954.main := by
  obtain ⟨hp, hg, hr⟩ := PA223954.final _ _ PA223954.a_eq PA223954.hid PA223954.hval
  refine ⟨fun n hn => by rw [hp n hn]; ring, ?_, fun n hn => hr n hn⟩
  have hs : PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else (OMA.S_oeis_a223954.a n : ℚ)) =
      PowerSeries.X * PowerSeries.mk (fun n => (OMA.S_oeis_a223954.a (n + 1) : ℚ)) := by
    ext n
    cases n with
    | zero => simp
    | succ k => simp [PowerSeries.coeff_succ_X_mul]
  rw [hs, mul_assoc] at hg
  exact mul_left_cancel₀ PowerSeries.X_ne_zero hg
