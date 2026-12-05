import OMAReductions.R_oeis_a250882_R1

/-!
Step H1 of reduction oeis-a250882.R1: Barker's generating function for OEIS A250882
(https://oeis.org/A250882, OEIS Foundation, CC BY-SA 4.0),
A(x) (1 - x)^4 = 2x (18565 - 8726 x + 8193 x^2 - 2048 x^3).

Proof (transfer matrix, standard; see e.g. Stanley, Enumerative Combinatorics I, Section 4.7).
1. Column transfer: an array is a walk of columns under `R`; `R` is reflexive and a proper step
   strictly increases the last row, so the transfer operator is `1 + N` with `N ^ 4 = 0`. This
   gives the recurrence a(m+4) = 4 a(m+3) - 6 a(m+2) + 4 a(m+1) - a(m) for every m.
2. Row transfer: a(0), a(1), a(2), a(3) = 4096, 37130, 131068, 317878 are evaluated row by row
   (states are rows, encoded in base 4), each step checked in the kernel against a table.
3. The identity follows by comparing coefficients.
-/

namespace OMA.OeisA250882R1H1

open OMA.S_oeis_a250882

abbrev Col := Fin 6 → Fin 4

/-- Two consecutive columns are compatible. -/
def R (c c' : Col) : Prop :=
  ∀ i : Fin 5, blk (c i.castSucc) (c' i.castSucc) (c i.succ) (c' i.succ)

instance : DecidableRel R := fun c c' => by unfold R; infer_instance

/-- Number of good arrays with `n + 1` columns whose last column is `c`. -/
def w (n : ℕ) (c : Col) : ℕ :=
  ((Finset.univ : Finset (Fin 6 → Fin (n + 1) → Fin 4)).filter
    (fun x => good x ∧ (fun i => x i (Fin.last n)) = c)).card

/-- Append a column. -/
def ext {n : ℕ} (y : Fin 6 → Fin (n + 1) → Fin 4) (c : Col) : Fin 6 → Fin (n + 2) → Fin 4 :=
  fun r j => if h : (j : ℕ) < n + 1 then y r ⟨j, h⟩ else c r

lemma ext_castSucc {n : ℕ} (y : Fin 6 → Fin (n + 1) → Fin 4) (c : Col) (r : Fin 6)
    (j : Fin (n + 1)) : ext y c r j.castSucc = y r j := by
  unfold ext
  have h : ((j.castSucc : Fin (n + 2)) : ℕ) < n + 1 := j.isLt
  rw [dif_pos h]
  rfl

lemma ext_last {n : ℕ} (y : Fin 6 → Fin (n + 1) → Fin 4) (c : Col) (r : Fin 6) :
    ext y c r (Fin.last (n + 1)) = c r := by
  unfold ext
  have h : ¬ (((Fin.last (n + 1) : Fin (n + 2)) : ℕ) < n + 1) := by simp
  rw [dif_neg h]

lemma ext_self {n : ℕ} (x : Fin 6 → Fin (n + 2) → Fin 4) (c : Col)
    (hl : (fun i => x i (Fin.last (n + 1))) = c) :
    ext (fun r j => x r j.castSucc) c = x := by
  funext r j
  unfold ext
  by_cases h : (j : ℕ) < n + 1
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    have hj : j = Fin.last (n + 1) := by
      apply Fin.ext
      have := j.isLt
      simp only [Fin.val_last]
      omega
    rw [hj]
    exact (congrFun hl r).symm

lemma good_succ {n : ℕ} (x : Fin 6 → Fin (n + 2) → Fin 4) :
    good x ↔ good (fun r j => x r j.castSucc) ∧
      R (fun r => x r (Fin.last n).castSucc) (fun r => x r (Fin.last (n + 1))) := by
  unfold good R
  constructor
  · intro h
    refine ⟨fun i j => ?_, fun i => ?_⟩
    · have h' := h i j.castSucc
      rw [Fin.succ_castSucc] at h'
      exact h'
    · have h' := h i (Fin.last n)
      rw [Fin.succ_last] at h'
      exact h'
  · rintro ⟨h1, h2⟩ i j
    induction j using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      exact h2 i
    | cast j =>
      rw [Fin.succ_castSucc]
      exact h1 i j

lemma a_eq (n : ℕ) : a n = ∑ c : Col, w n c := by
  unfold a w
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin 6 → Fin (n + 1) → Fin 4 => (fun r => y r (Fin.last n)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

lemma step (n : ℕ) (c' : Col) :
    w (n + 1) c' = ∑ c : Col, if R c c' then w n c else 0 := by
  have h1 : w (n + 1) c' = ((Finset.univ : Finset (Fin 6 → Fin (n + 1) → Fin 4)).filter
      (fun y => good y ∧ R (fun r => y r (Fin.last n)) c')).card := by
    unfold w
    refine Finset.card_bij' (fun x _ => fun r j => x r j.castSucc)
      (fun y _ => ext y c') ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hg, hl⟩ := hx
      rw [good_succ] at hg
      refine ⟨hg.1, ?_⟩
      have h2 := hg.2
      rw [hl] at h2
      exact h2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      have e1 : (fun r j => ext y c' r (Fin.castSucc j)) = y := by
        funext r j
        exact ext_castSucc y c' r j
      have e2 : (fun r => ext y c' r (Fin.last n).castSucc) = fun r => y r (Fin.last n) := by
        funext r
        exact ext_castSucc y c' r (Fin.last n)
      have e3 : (fun r => ext y c' r (Fin.last (n + 1))) = c' := by
        funext r
        exact ext_last y c' r
      refine ⟨(good_succ _).mpr ⟨?_, ?_⟩, e3⟩
      · rw [e1]
        exact hy.1
      · rw [e2, e3]
        exact hy.2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact ext_self x c' hx.2
    · intro y hy
      funext r j
      exact ext_castSucc y c' r j
  rw [h1, Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin 6 → Fin (n + 1) → Fin 4 => (fun r => y r (Fin.last n)))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hR
  · unfold w
    congr 1
    apply Finset.filter_congr
    intro y _
    constructor
    · rintro ⟨⟨hg, _⟩, hl⟩
      exact ⟨hg, hl⟩
    · rintro ⟨hg, hl⟩
      refine ⟨⟨hg, ?_⟩, hl⟩
      rw [hl]
      exact hR
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨⟨_, hr⟩, hl⟩
    rw [hl] at hr
    exact hR hr

lemma R_refl (c : Col) : R c c := by
  intro i
  unfold blk
  constructor <;> omega

/-- A proper step strictly increases the last row. -/
lemma R_lt {c c' : Col} (h : R c c') (hne : c ≠ c') : (c 5 : ℕ) < (c' 5 : ℕ) := by
  have h0 : blk (c 0) (c' 0) (c 1) (c' 1) := h 0
  have h1 : blk (c 1) (c' 1) (c 2) (c' 2) := h 1
  have h2 : blk (c 2) (c' 2) (c 3) (c' 3) := h 2
  have h3 : blk (c 3) (c' 3) (c 4) (c' 4) := h 3
  have h4 : blk (c 4) (c' 4) (c 5) (c' 5) := h 4
  unfold blk at h0 h1 h2 h3 h4
  by_contra hlt
  have e5 : (c 5 : ℕ) = (c' 5 : ℕ) := by omega
  have e4 : (c 4 : ℕ) = (c' 4 : ℕ) := by omega
  have e3 : (c 3 : ℕ) = (c' 3 : ℕ) := by omega
  have e2 : (c 2 : ℕ) = (c' 2 : ℕ) := by omega
  have e1 : (c 1 : ℕ) = (c' 1 : ℕ) := by omega
  have e0 : (c 0 : ℕ) = (c' 0 : ℕ) := by omega
  apply hne
  funext i
  fin_cases i
  exacts [Fin.ext e0, Fin.ext e1, Fin.ext e2, Fin.ext e3, Fin.ext e4, Fin.ext e5]

/-- The strict part of the transfer operator. -/
def N (u : Col → ℤ) : Col → ℤ :=
  fun c' => ∑ c : Col, if R c c' ∧ c ≠ c' then u c else 0

lemma N_add (u v : Col → ℤ) : N (u + v) = N u + N v := by
  funext c'
  simp only [N, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

lemma N_rank (k : ℕ) (u : Col → ℤ) (c : Col) (h : (c 5 : ℕ) < k) : (N^[k]) u c = 0 := by
  induction k generalizing c with
  | zero => omega
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    unfold N
    refine Finset.sum_eq_zero fun d _ => ?_
    split_ifs with hd
    · exact ih d (by have := R_lt hd.1 hd.2; omega)
    · rfl

/-- The column-refined counts as integer functions. -/
def W (n : ℕ) : Col → ℤ := fun c => (w n c : ℤ)

lemma W_succ (n : ℕ) : W (n + 1) = W n + N (W n) := by
  funext c'
  simp only [W, N, Pi.add_apply]
  rw [step]
  push_cast
  have key : ∀ c : Col, (if R c c' then (w n c : ℤ) else 0) =
      (if c = c' then (w n c : ℤ) else 0) + (if R c c' ∧ c ≠ c' then (w n c : ℤ) else 0) := by
    intro c
    by_cases hc : c = c'
    · subst hc
      simp [R_refl]
    · simp [hc]
  rw [Finset.sum_congr rfl fun c _ => key c, Finset.sum_add_distrib]
  simp

lemma rec4 (m : ℕ) (c : Col) :
    W (m + 4) c = 4 * W (m + 3) c - 6 * W (m + 2) c + 4 * W (m + 1) c - W m c := by
  have h4 : (N^[4]) (W m) c = 0 := N_rank 4 (W m) c (by have := (c 5).isLt; omega)
  have e1 : W (m + 1) = W m + N (W m) := W_succ m
  have e2 : W (m + 2) = W m + N (W m) + (N (W m) + N (N (W m))) := by
    rw [W_succ, e1, N_add]
  have e3 : W (m + 3) = W m + N (W m) + (N (W m) + N (N (W m))) +
      (N (W m) + N (N (W m)) + (N (N (W m)) + N (N (N (W m))))) := by
    rw [W_succ, e2, N_add, N_add, N_add]
  have e4 : W (m + 4) = W m + N (W m) + (N (W m) + N (N (W m))) +
      (N (W m) + N (N (W m)) + (N (N (W m)) + N (N (N (W m))))) +
      (N (W m) + N (N (W m)) + (N (N (W m)) + N (N (N (W m)))) +
        (N (N (W m)) + N (N (N (W m))) + (N (N (N (W m))) + N (N (N (N (W m))))))) := by
    rw [W_succ, e3, N_add, N_add, N_add, N_add, N_add, N_add, N_add]
  have h4' : N (N (N (N (W m)))) c = 0 := h4
  rw [e4, e3, e2, e1]
  simp only [Pi.add_apply]
  linarith

lemma a_cast (n : ℕ) : (a n : ℤ) = ∑ c : Col, W n c := by
  rw [a_eq]
  push_cast
  rfl


/-- The recurrence in shifted form. -/
lemma recA (m : ℕ) :
    (a (m + 4) : ℤ) = 4 * a (m + 3) - 6 * a (m + 2) + 4 * a (m + 1) - a m := by
  simp only [a_cast]
  rw [Finset.sum_congr rfl fun c _ => rec4 m c]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

section Chain

variable {α : Type} [Fintype α] [DecidableEq α] (T : α → α → Prop) [DecidableRel T]

/-- Number of `T`-chains of length `m + 1` ending at `s`. -/
def cc (m : ℕ) (s : α) : ℕ :=
  ((Finset.univ : Finset (Fin (m + 1) → α)).filter
    (fun x => (∀ i : Fin m, T (x i.castSucc) (x i.succ)) ∧ x (Fin.last m) = s)).card

def snocA {m : ℕ} (y : Fin (m + 1) → α) (s : α) : Fin (m + 2) → α :=
  fun i => if h : (i : ℕ) < m + 1 then y ⟨i, h⟩ else s

lemma snocA_castSucc {m : ℕ} (y : Fin (m + 1) → α) (s : α) (i : Fin (m + 1)) :
    snocA y s i.castSucc = y i := by
  unfold snocA
  have h : ((i.castSucc : Fin (m + 2)) : ℕ) < m + 1 := i.isLt
  rw [dif_pos h]
  rfl

lemma snocA_last {m : ℕ} (y : Fin (m + 1) → α) (s : α) :
    snocA y s (Fin.last (m + 1)) = s := by
  unfold snocA
  have h : ¬ (((Fin.last (m + 1) : Fin (m + 2)) : ℕ) < m + 1) := by simp
  rw [dif_neg h]

lemma snocA_self {m : ℕ} (x : Fin (m + 2) → α) (s : α) (hl : x (Fin.last (m + 1)) = s) :
    snocA (fun i => x i.castSucc) s = x := by
  funext i
  unfold snocA
  by_cases h : (i : ℕ) < m + 1
  · rw [dif_pos h]
    rfl
  · rw [dif_neg h]
    have hi : i = Fin.last (m + 1) := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    rw [hi]
    exact hl.symm

lemma chain_split {m : ℕ} (x : Fin (m + 2) → α) :
    (∀ i : Fin (m + 1), T (x i.castSucc) (x i.succ)) ↔
      (∀ i : Fin m, T (x i.castSucc.castSucc) (x i.succ.castSucc)) ∧
        T (x (Fin.last m).castSucc) (x (Fin.last (m + 1))) := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have h' := h i.castSucc
      rw [Fin.succ_castSucc] at h'
      exact h'
    · have h' := h (Fin.last m)
      rw [Fin.succ_last] at h'
      exact h'
  · rintro ⟨h1, h2⟩ i
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last]
      exact h2
    | cast i =>
      rw [Fin.succ_castSucc]
      exact h1 i

lemma cc_zero (s : α) : cc T 0 s = 1 := by
  unfold cc
  rw [Finset.card_eq_one]
  refine ⟨fun _ => s, ?_⟩
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hl⟩
    funext i
    have hi : i = Fin.last 0 := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    rw [hi]
    exact hl
  · rintro rfl
    exact ⟨fun i => i.elim0, rfl⟩

lemma cc_total (m : ℕ) :
    ((Finset.univ : Finset (Fin (m + 1) → α)).filter
      (fun x => ∀ i : Fin m, T (x i.castSucc) (x i.succ))).card = ∑ s : α, cc T m s := by
  unfold cc
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin (m + 1) → α => y (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]

lemma cc_succ (m : ℕ) (s' : α) :
    cc T (m + 1) s' = ∑ s : α, if T s s' then cc T m s else 0 := by
  have h1 : cc T (m + 1) s' = ((Finset.univ : Finset (Fin (m + 1) → α)).filter
      (fun y => (∀ i : Fin m, T (y i.castSucc) (y i.succ)) ∧ T (y (Fin.last m)) s')).card := by
    unfold cc
    refine Finset.card_bij' (fun x _ => fun i => x i.castSucc)
      (fun y _ => snocA y s') ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      obtain ⟨hg, hl⟩ := hx
      rw [chain_split] at hg
      refine ⟨hg.1, ?_⟩
      have h2 := hg.2
      rw [hl] at h2
      exact h2
    · intro y hy
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      refine ⟨(chain_split T _).mpr ⟨?_, ?_⟩, snocA_last y s'⟩
      · intro i
        rw [snocA_castSucc, snocA_castSucc]
        exact hy.1 i
      · rw [snocA_castSucc, snocA_last]
        exact hy.2
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
      exact snocA_self x s' hx.2
    · intro y hy
      funext i
      exact snocA_castSucc y s' i
  rw [h1, Finset.card_eq_sum_card_fiberwise
    (f := fun y : Fin (m + 1) → α => y (Fin.last m))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.filter_filter]
  split_ifs with hR
  · unfold cc
    congr 1
    apply Finset.filter_congr
    intro y _
    constructor
    · rintro ⟨⟨hg, _⟩, hl⟩
      exact ⟨hg, hl⟩
    · rintro ⟨hg, hl⟩
      refine ⟨⟨hg, ?_⟩, hl⟩
      rw [hl]
      exact hR
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro y _ ⟨⟨_, hr⟩, hl⟩
    rw [hl] at hr
    exact hR hr

end Chain

abbrev Row (n : ℕ) := Fin (n + 1) → Fin 4

/-- Two consecutive rows are compatible. -/
def TR (n : ℕ) (p q : Row n) : Prop :=
  ∀ j : Fin n, blk (p j.castSucc) (p j.succ) (q j.castSucc) (q j.succ)

instance (n : ℕ) : DecidableRel (TR n) := fun p q => by unfold TR; infer_instance

lemma a_rows (n : ℕ) : a n = ∑ s : Row n, cc (TR n) 5 s := by
  rw [← cc_total]
  unfold a
  exact congrArg Finset.card (Finset.filter_congr (fun x _ => Iff.rfl))

/-- Row-by-row evaluation of `a n` against a table certificate. -/
lemma eval_chain (n : ℕ) (tb : ℕ → List ℕ)
    (h0 : ∀ k : Fin (4 ^ (n + 1)), (tb 0).getD (k : ℕ) 0 = 1)
    (hs : ∀ m < 5, ∀ k' : Fin (4 ^ (n + 1)), (∑ k : Fin (4 ^ (n + 1)),
        if TR n (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
          then (tb m).getD (k : ℕ) 0 else 0) = (tb (m + 1)).getD (k' : ℕ) 0) :
    a n = ∑ k : Fin (4 ^ (n + 1)), (tb 5).getD (k : ℕ) 0 := by
  have key : ∀ m ≤ 5, ∀ s : Row n,
      cc (TR n) m s = (tb m).getD ((finFunctionFinEquiv s : Fin (4 ^ (n + 1))) : ℕ) 0 := by
    intro m
    induction m with
    | zero =>
      intro _ s
      rw [cc_zero]
      exact (h0 _).symm
    | succ m ih =>
      intro hm s'
      rw [cc_succ]
      have h := hs m (by omega) (finFunctionFinEquiv s')
      rw [Equiv.symm_apply_apply] at h
      rw [← h]
      refine Fintype.sum_equiv finFunctionFinEquiv _ _ (fun s => ?_)
      rw [Equiv.symm_apply_apply, ih (by omega) s]
  rw [a_rows]
  exact Fintype.sum_equiv finFunctionFinEquiv _ _ (fun s => key 5 le_rfl s)

def tb0 : ℕ → List ℕ
  | 0 => [1, 1, 1, 1]
  | 1 => [4, 4, 4, 4]
  | 2 => [16, 16, 16, 16]
  | 3 => [64, 64, 64, 64]
  | 4 => [256, 256, 256, 256]
  | 5 => [1024, 1024, 1024, 1024]
  | _ => []

def tb1 : ℕ → List ℕ
  | 0 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => [4, 0, 0, 0, 10, 4, 0, 0, 14, 10, 4, 0, 16, 14, 10, 4]
  | 2 => [16, 0, 0, 0, 46, 16, 0, 0, 74, 46, 16, 0, 90, 74, 46, 16]
  | 3 => [64, 0, 0, 0, 202, 64, 0, 0, 350, 202, 64, 0, 440, 350, 202, 64]
  | 4 => [256, 0, 0, 0, 862, 256, 0, 0, 1562, 862, 256, 0, 2002, 1562, 862, 256]
  | 5 => [1024, 0, 0, 0, 3610, 1024, 0, 0, 6734, 3610, 1024, 0, 8736, 6734, 3610, 1024]
  | _ => []

def tb2 : ℕ → List ℕ
  | 0 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 26, 10, 0, 0, 14, 10, 4, 0, 0, 0, 0, 0, 16, 0, 0, 0, 36, 14, 0, 0, 36, 26, 10, 0, 16, 14, 10, 4]
  | 2 => [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 46, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 0, 0, 0, 128, 46, 0, 0, 74, 46, 16, 0, 0, 0, 0, 0, 90, 0, 0, 0, 192, 74, 0, 0, 192, 128, 46, 0, 90, 74, 46, 16]
  | 3 => [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 0, 202, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 350, 0, 0, 0, 596, 202, 0, 0, 350, 202, 64, 0, 0, 0, 0, 0, 440, 0, 0, 0, 936, 350, 0, 0, 936, 596, 202, 0, 440, 350, 202, 64]
  | 4 => [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 862, 0, 0, 0, 862, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1562, 0, 0, 0, 2660, 862, 0, 0, 1562, 862, 256, 0, 0, 0, 0, 0, 2002, 0, 0, 0, 4296, 1562, 0, 0, 4296, 2660, 862, 0, 2002, 1562, 862, 256]
  | 5 => [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3610, 0, 0, 0, 3610, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6734, 0, 0, 0, 11516, 3610, 0, 0, 6734, 3610, 1024, 0, 0, 0, 0, 0, 8736, 0, 0, 0, 18936, 6734, 0, 0, 18936, 11516, 3610, 0, 8736, 6734, 3610, 1024]
  | _ => []

def tb3 : ℕ → List ℕ
  | 0 => [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]
  | 1 => [4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10, 0, 0, 0, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 26, 0, 0, 0, 26, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 0, 0, 0, 26, 10, 0, 0, 14, 10, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 36, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, 0, 0, 0, 68, 26, 0, 0, 36, 26, 10, 0, 0, 0, 0, 0, 16, 0, 0, 0, 36, 14, 0, 0, 36, 26, 10, 0, 16, 14, 10, 4]
  | 2 => [16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 46, 0, 0, 0, 46, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 128, 0, 0, 0, 128, 46, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 74, 0, 0, 0, 128, 46, 0, 0, 74, 46, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 90, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 192, 74, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 192, 0, 0, 0, 330, 128, 0, 0, 192, 128, 46, 0, 0, 0, 0, 0, 90, 0, 0, 0, 192, 74, 0, 0, 192, 128, 46, 0, 90, 74, 46, 16]
  | 3 => [64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 202, 0, 0, 0, 202, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 596, 0, 0, 0, 596, 202, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 350, 0, 0, 0, 596, 202, 0, 0, 350, 202, 64, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 440, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 936, 0, 0, 0, 936, 350, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 936, 0, 0, 0, 1576, 596, 0, 0, 936, 596, 202, 0, 0, 0, 0, 0, 440, 0, 0, 0, 936, 350, 0, 0, 936, 596, 202, 0, 440, 350, 202, 64]
  | 4 => [256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 862, 0, 0, 0, 862, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2660, 0, 0, 0, 2660, 862, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1562, 0, 0, 0, 2660, 862, 0, 0, 1562, 862, 256, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2002, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296, 0, 0, 0, 4296, 1562, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4296, 0, 0, 0, 7226, 2660, 0, 0, 4296, 2660, 862, 0, 0, 0, 0, 0, 2002, 0, 0, 0, 4296, 1562, 0, 0, 4296, 2660, 862, 0, 2002, 1562, 862, 256]
  | 5 => [1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3610, 0, 0, 0, 3610, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11516, 0, 0, 0, 11516, 3610, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6734, 0, 0, 0, 11516, 3610, 0, 0, 6734, 3610, 1024, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 8736, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18936, 0, 0, 0, 18936, 6734, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 18936, 0, 0, 0, 31968, 11516, 0, 0, 18936, 11516, 3610, 0, 0, 0, 0, 0, 8736, 0, 0, 0, 18936, 6734, 0, 0, 18936, 11516, 3610, 0, 8736, 6734, 3610, 1024]
  | _ => []

lemma a0v : a 0 = 4096 := by
  rw [eval_chain 0 tb0 (by decide +kernel) (by intro m hm; interval_cases m <;> decide +kernel)]
  decide +kernel

lemma a1v : a 1 = 37130 := by
  rw [eval_chain 1 tb1 (by decide +kernel) (by intro m hm; interval_cases m <;> decide +kernel)]
  decide +kernel

lemma a2v : a 2 = 131068 := by
  rw [eval_chain 2 tb2 (by decide +kernel) (by intro m hm; interval_cases m <;> decide +kernel)]
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_0_0 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 0 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 0).getD (k : ℕ) 0 else 0) = (tb3 (0 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_0_1 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 1 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 0).getD (k : ℕ) 0 else 0) = (tb3 (0 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_0_2 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 2 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 0).getD (k : ℕ) 0 else 0) = (tb3 (0 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_0_3 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 3 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 0).getD (k : ℕ) 0 else 0) = (tb3 (0 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_1_0 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 0 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 1).getD (k : ℕ) 0 else 0) = (tb3 (1 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_1_1 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 1 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 1).getD (k : ℕ) 0 else 0) = (tb3 (1 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_1_2 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 2 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 1).getD (k : ℕ) 0 else 0) = (tb3 (1 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_1_3 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 3 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 1).getD (k : ℕ) 0 else 0) = (tb3 (1 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_2_0 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 0 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 2).getD (k : ℕ) 0 else 0) = (tb3 (2 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_2_1 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 1 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 2).getD (k : ℕ) 0 else 0) = (tb3 (2 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_2_2 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 2 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 2).getD (k : ℕ) 0 else 0) = (tb3 (2 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_2_3 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 3 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 2).getD (k : ℕ) 0 else 0) = (tb3 (2 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_3_0 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 0 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 3).getD (k : ℕ) 0 else 0) = (tb3 (3 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_3_1 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 1 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 3).getD (k : ℕ) 0 else 0) = (tb3 (3 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_3_2 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 2 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 3).getD (k : ℕ) 0 else 0) = (tb3 (3 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_3_3 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 3 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 3).getD (k : ℕ) 0 else 0) = (tb3 (3 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_4_0 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 0 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 4).getD (k : ℕ) 0 else 0) = (tb3 (4 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_4_1 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 1 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 4).getD (k : ℕ) 0 else 0) = (tb3 (4 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_4_2 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 2 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 4).getD (k : ℕ) 0 else 0) = (tb3 (4 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma c3_4_3 : ∀ k' : Fin (4 ^ (3 + 1)), (k' : ℕ) / 64 = 3 → (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 4).getD (k : ℕ) 0 else 0) = (tb3 (4 + 1)).getD (k' : ℕ) 0 := by
  decide +kernel

lemma c3 (m : ℕ) (hm : m < 5) : ∀ k' : Fin (4 ^ (3 + 1)), (∑ k : Fin (4 ^ (3 + 1)),
    if TR 3 (finFunctionFinEquiv.symm k) (finFunctionFinEquiv.symm k')
      then (tb3 m).getD (k : ℕ) 0 else 0) = (tb3 (m + 1)).getD (k' : ℕ) 0 := by
  intro k'
  have hk : (k' : ℕ) < 256 := k'.isLt
  have hd : (k' : ℕ) / 64 = 0 ∨ (k' : ℕ) / 64 = 1 ∨ (k' : ℕ) / 64 = 2 ∨ (k' : ℕ) / 64 = 3 := by
    omega
  interval_cases m
  · rcases hd with h | h | h | h
    exacts [c3_0_0 k' h, c3_0_1 k' h, c3_0_2 k' h, c3_0_3 k' h]
  · rcases hd with h | h | h | h
    exacts [c3_1_0 k' h, c3_1_1 k' h, c3_1_2 k' h, c3_1_3 k' h]
  · rcases hd with h | h | h | h
    exacts [c3_2_0 k' h, c3_2_1 k' h, c3_2_2 k' h, c3_2_3 k' h]
  · rcases hd with h | h | h | h
    exacts [c3_3_0 k' h, c3_3_1 k' h, c3_3_2 k' h, c3_3_3 k' h]
  · rcases hd with h | h | h | h
    exacts [c3_4_0 k' h, c3_4_1 k' h, c3_4_2 k' h, c3_4_3 k' h]

lemma a3v : a 3 = 317878 := by
  rw [eval_chain 3 tb3 (by decide +kernel) (fun m hm => c3 m hm)]
  decide +kernel

/-- The generating-function identity for any sequence with the right first values and recurrence. -/
lemma series_aux (f : ℕ → ℚ) (h1 : f 1 = 37130) (h2 : f 2 = 131068) (h3 : f 3 = 317878)
    (h4 : f 4 = 629528)
    (hrec : ∀ m : ℕ, f (m + 5) = 4 * f (m + 4) - 6 * f (m + 3) + 4 * f (m + 2) - f (m + 1)) :
    PowerSeries.mk (fun n => if n = 0 then (0 : ℚ) else f n) * (1 - PowerSeries.X) ^ 4 =
      2 * PowerSeries.X * (18565 - 8726 * PowerSeries.X + 8193 * PowerSeries.X ^ 2
        - 2048 * PowerSeries.X ^ 3) := by
  have hL : ∀ F : PowerSeries ℚ, F * (1 - PowerSeries.X) ^ 4 =
      F - PowerSeries.C 4 * (F * PowerSeries.X ^ 1) + PowerSeries.C 6 * (F * PowerSeries.X ^ 2)
        - PowerSeries.C 4 * (F * PowerSeries.X ^ 3) + F * PowerSeries.X ^ 4 := by
    intro F
    simp only [map_ofNat]
    ring
  have hR : (2 * PowerSeries.X * (18565 - 8726 * PowerSeries.X + 8193 * PowerSeries.X ^ 2
      - 2048 * PowerSeries.X ^ 3) : PowerSeries ℚ) =
      PowerSeries.C 37130 * PowerSeries.X ^ 1 - PowerSeries.C 17452 * PowerSeries.X ^ 2
        + PowerSeries.C 16386 * PowerSeries.X ^ 3 - PowerSeries.C 4096 * PowerSeries.X ^ 4 := by
    simp only [map_ofNat]
    ring
  rw [hL, hR]
  ext n
  simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
    PowerSeries.coeff_C, PowerSeries.coeff_mk]
  match n with
  | 0 => norm_num
  | 1 => norm_num [h1]
  | 2 => norm_num [h1, h2]
  | 3 => norm_num [h1, h2, h3]
  | 4 => norm_num [h1, h2, h3, h4]
  | m + 5 =>
    have hq := hrec m
    have s1 : m + 5 - 1 = m + 4 := by omega
    have s2 : m + 5 - 2 = m + 3 := by omega
    have s3 : m + 5 - 3 = m + 2 := by omega
    have s4 : m + 5 - 4 = m + 1 := by omega
    have z5 : ¬ (m + 5 = 0) := by omega
    have z4 : ¬ (m + 4 = 0) := by omega
    have z3 : ¬ (m + 3 = 0) := by omega
    have z2 : ¬ (m + 2 = 0) := by omega
    have z1 : ¬ (m + 1 = 0) := by omega
    have l1 : 1 ≤ m + 5 := by omega
    have l2 : 2 ≤ m + 5 := by omega
    have l3 : 3 ≤ m + 5 := by omega
    have l4 : 4 ≤ m + 5 := by omega
    simp only [s1, s2, s3, s4, if_neg z5, if_neg z4, if_neg z3, if_neg z2, if_neg z1,
      if_pos l1, if_pos l2, if_pos l3, if_pos l4]
    linarith

end OMA.OeisA250882R1H1

theorem OMA.solution : OMA.R_oeis_a250882_R1.H1 := by
  unfold OMA.R_oeis_a250882_R1.H1
  have q0 : (OMA.S_oeis_a250882.a 0 : ℚ) = 4096 := by
    rw [OMA.OeisA250882R1H1.a0v]; norm_num
  have q1 : (OMA.S_oeis_a250882.a 1 : ℚ) = 37130 := by
    rw [OMA.OeisA250882R1H1.a1v]; norm_num
  have q2 : (OMA.S_oeis_a250882.a 2 : ℚ) = 131068 := by
    rw [OMA.OeisA250882R1H1.a2v]; norm_num
  have q3 : (OMA.S_oeis_a250882.a 3 : ℚ) = 317878 := by
    rw [OMA.OeisA250882R1H1.a3v]; norm_num
  have hrec : ∀ m : ℕ, (OMA.S_oeis_a250882.a (m + 4) : ℚ) = 4 * OMA.S_oeis_a250882.a (m + 3)
      - 6 * OMA.S_oeis_a250882.a (m + 2) + 4 * OMA.S_oeis_a250882.a (m + 1)
      - OMA.S_oeis_a250882.a m := by
    intro m
    exact_mod_cast OMA.OeisA250882R1H1.recA m
  have q4 : (OMA.S_oeis_a250882.a 4 : ℚ) = 629528 := by
    have h := hrec 0
    rw [show 0 + 4 = 4 from rfl, show 0 + 3 = 3 from rfl, show 0 + 2 = 2 from rfl,
      show 0 + 1 = 1 from rfl, q0, q1, q2, q3] at h
    rw [h]
    norm_num
  exact OMA.OeisA250882R1H1.series_aux (fun n => (OMA.S_oeis_a250882.a n : ℚ)) q1 q2 q3 q4
    (fun m => hrec (m + 1))
