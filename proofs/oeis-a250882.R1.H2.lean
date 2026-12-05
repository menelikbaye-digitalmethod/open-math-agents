import OMAReductions.R_oeis_a250882_R1

/-!
Step H2 of reduction oeis-a250882.R1: Barker's recurrence for OEIS A250882
(https://oeis.org/A250882, OEIS Foundation, CC BY-SA 4.0),
a(n) = 4 a(n-1) - 6 a(n-2) + 4 a(n-3) - a(n-4).

Proof (transfer matrix, standard; see e.g. Stanley, Enumerative Combinatorics I, Section 4.7).
An array is a walk of columns `c : Fin 6 → Fin 4` under the relation `R c c'` (all five 2 X 2
blocks between the two columns are fine). The block condition says
|c' i - c i| ≤ c' (i+1) - c (i+1), so `R` is reflexive, and `R c c'` with `c ≠ c'` forces the last
row to increase strictly: c 5 < c' 5. Hence the transfer operator is `1 + N` with `N` nilpotent,
`N ^ 4 = 0` (the last row takes only 4 values), and (E - 1)^4 kills the column-refined counts.
-/

namespace OMA.OeisA250882R1H2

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

end OMA.OeisA250882R1H2

theorem OMA.solution : OMA.R_oeis_a250882_R1.H2 := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
  have h1 : m + 4 - 1 = m + 3 := by omega
  have h2 : m + 4 - 2 = m + 2 := by omega
  have h3 : m + 4 - 3 = m + 1 := by omega
  have h4 : m + 4 - 4 = m := by omega
  rw [h1, h2, h3, h4]
  simp only [OMA.OeisA250882R1H2.a_cast]
  rw [Finset.sum_congr rfl fun c _ => OMA.OeisA250882R1H2.rec4 m c]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
