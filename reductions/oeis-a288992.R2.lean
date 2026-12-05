import OMAStatements.S_oeis_a288992
import Mathlib

/-!
# OEIS A288992: zero frequency and two finite-depth substitutions

Credit: the pair substitution is due to Clark Kimberling. The local word, prefix,
and rank lemmas through `a_bounds` are adapted from @ptc-prover-bot, PR #149395.

The open analytic hypothesis H1 asks whether the word has a zero density.
The other hypotheses are fixed-depth packet checks. Two separate external integer
computations give the following reproducible values; these are not kernel proofs
of the hypotheses. A transition reads one of 00, 01, 10 and stores the additional
length L and the number Z of emitted zeros. Depth one has a single state, with
weights (4,3), (3,2), (3,3). To lift the graph, retain one unmatched letter or
an empty buffer before the old graph. Append the token's output, stream its
complete pairs into the old graph, and retain the trailing unmatched letter.
Enumerate reachable states from the all-empty state. For a signed edge weight c,
start with D[0,s] = 0 and compute D[h+1,s] = min over edges s→t of c + D[h,t].

* Depth 21 has 3145706 states; the minimum of 100000L−128001Z over all
  28-edge paths is 61567726, and the minimum of 12816Z−10000L is 10338928.
  The largest single-edge length is 528511.
* Depth 13 has 12274 states; the minimum of 12899Z−10000L over all 7-edge
  paths is 14124 and the largest single-edge length is 5213.

The file proves the transfer through a possible cut inside the final packet,
explicit errors for each rank, and bounds on every subsequential limit, without
assuming convergence for the latter two conclusions. Desk note 672740 gives
a standalone forward checker. At depth 21 run it with 28 steps and coefficient
pairs (100000, −128001) and (−10000, 12816) for the bounds in this file.
-/
namespace OMA.R_oeis_a288992_R2
open OMA.S_oeis_a288992
open Filter
/-! ## Local structure of the words: letters are 0/1 and a 1 is always followed by 0 -/

theorem step_cons (a b : ℕ) (t : List ℕ) : step (a :: b :: t) = step [a,b] ++ step t := by
  simp [step]

theorem blk_cases (a b : ℕ) :
    step [a,b] = [0, 0, 1, 0] ∨ step [a,b] = [0, 0, 1] ∨ step [a,b] = [0, 0, 0] ∨ step [a,b] = [] := by
  simp only [step, List.append_nil]
  split_ifs <;> simp

theorem good_of_small (l : List ℕ) (hl : l.length ≤ 4)
    (h : ∀ i, i < 4 → l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i + 1) 0 = 0)) : (∀ i : ℕ, l.getD i 0 ≤ 1 ∧ (l.getD i 0 = 1 → l.getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i 4 with hi | hi
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega)]
    omega

theorem good_blk (a b : ℕ) : (∀ i : ℕ, (step [a,b]).getD i 0 ≤ 1 ∧ ((step [a,b]).getD i 0 = 1 → (step [a,b]).getD (i+1) 0 = 0)) := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;>
    refine good_of_small _ (by simp) (fun i hi => ?_) <;> interval_cases i <;> simp

theorem good_append {B s : List ℕ}
    (hB : ∀ i : ℕ, B.getD i 0 ≤ 1 ∧ (B.getD i 0 = 1 → B.getD (i+1) 0 = 0))
    (hs : ∀ i : ℕ, s.getD i 0 ≤ 1 ∧ (s.getD i 0 = 1 → s.getD (i+1) 0 = 0))
    (h0 : s.getD 0 0 = 0) :
    (∀ i : ℕ, (B ++ s).getD i 0 ≤ 1 ∧ ((B ++ s).getD i 0 = 1 → (B ++ s).getD (i+1) 0 = 0)) := by
  intro i
  rcases Nat.lt_or_ge i B.length with hi | hi
  · rw [List.getD_append _ _ _ _ hi]
    refine ⟨(hB i).1, fun h1 => ?_⟩
    rcases Nat.lt_or_ge (i + 1) B.length with hj | hj
    · rw [List.getD_append _ _ _ _ hj]
      exact (hB i).2 h1
    · rw [List.getD_append_right _ _ _ _ hj, show i + 1 - B.length = 0 by omega]
      exact h0
  · rw [List.getD_append_right _ _ _ _ hi, List.getD_append_right _ _ _ _ (by omega),
      show i + 1 - B.length = i - B.length + 1 by omega]
    exact hs (i - B.length)

theorem blk_head (a b : ℕ) (s : List ℕ) (h0 : s.getD 0 0 = 0) : (step [a,b] ++ s).getD 0 0 = 0 := by
  rcases blk_cases a b with h | h | h | h <;> rw [h] <;> first | rfl | (rw [List.nil_append]; exact h0)

theorem step_head : ∀ t : List ℕ, (step t).getD 0 0 = 0
  | a :: b :: t => by rw [step_cons]; exact blk_head a b _ (step_head t)
  | [] => by simp [step]
  | [_] => by simp [step]

theorem good_step : ∀ t : List ℕ, (∀ i : ℕ, (step t).getD i 0 ≤ 1 ∧ ((step t).getD i 0 = 1 → (step t).getD (i+1) 0 = 0))
  | a :: b :: t => by
      rw [step_cons]
      exact good_append (good_blk a b) (good_step t) (step_head t)
  | [] => by
      intro i
      simp [step]
  | [_] => by
      intro i
      simp [step]

/-! ## Prefix stability of the iterates -/

theorem step_prefix : ∀ u r : List ℕ, step u <+: step (u ++ r)
  | a :: b :: t, r => by
      rw [List.cons_append, List.cons_append, step_cons a b t, step_cons a b (t ++ r)]
      exact (List.prefix_append_right_inj _).mpr (step_prefix t r)
  | [], r => by simp [step]
  | [_], r => by simp [step]

theorem iter_prefix_succ (j : ℕ) : step^[j] [0, 0] <+: step^[j + 1] [0, 0] := by
  induction j with
  | zero => exact ⟨[1, 0], rfl⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' (n := j + 1), ← hr]
    exact step_prefix _ r

theorem getD_of_prefix {u v : List ℕ} (h : u <+: v) {i : ℕ} (hi : i < u.length) :
    v.getD i 0 = u.getD i 0 := by
  obtain ⟨r, rfl⟩ := h
  exact List.getD_append _ _ _ _ hi

/-! ## Consequences for A288991 -/

theorem A_le_one (k : ℕ) : A288991 k ≤ 1 := by
  unfold A288991
  rw [Function.iterate_succ_apply']
  exact (good_step _ (k - 1)).1

theorem no_two_ones {k : ℕ} (hk : 1 ≤ k) (h1 : A288991 k = 1) : A288991 (k + 1) = 0 := by
  unfold A288991 at h1 ⊢
  set U := step^[k + 2] [0, 0] with hU
  have hpre : U <+: step^[k + 1 + 2] [0, 0] := iter_prefix_succ (k + 2)
  have hlen : k - 1 < U.length := by
    by_contra hge
    rw [List.getD_eq_default _ _ (by omega)] at h1
    omega
  have hL : (step^[k + 1 + 2] [0, 0]).getD (k - 1) 0 = 1 := by rw [getD_of_prefix hpre hlen, h1]
  rw [show k + 1 - 1 = k - 1 + 1 by omega]
  rw [show k + 1 + 2 = (k + 2) + 1 by omega, Function.iterate_succ_apply'] at hL ⊢
  exact (good_step _ (k - 1)).2 hL

theorem Z_or (k : ℕ) (hk : 1 ≤ k) : (1 ≤ k ∧ A288991 k = 0) ∨ (1 ≤ k+1 ∧ A288991 (k+1) = 0) := by
  by_cases h : A288991 k = 0
  · exact Or.inl ⟨hk, h⟩
  · have h1 : A288991 k = 1 := by have := A_le_one k; omega
    exact Or.inr ⟨by omega, no_two_ones hk h1⟩

theorem Z_infinite : (Set.ofPred (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0)).Infinite := by
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  rcases Z_or (B + 1) (by omega) with h | h
  · have := hB h; omega
  · have := hB h; omega

theorem count_lower (i : ℕ) : i ≤ Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (2 * i + 1) := by
  induction i with
  | zero => omega
  | succ i ih =>
    rw [show 2 * (i + 1) + 1 = 2 * i + 1 + 1 + 1 by omega, Nat.count_succ, Nat.count_succ]
    rcases Z_or (2 * i + 1) (by omega) with h | h
    · rw [if_pos h]; split_ifs <;> omega
    · rw [if_pos h]; split_ifs <;> omega

theorem a_bounds (n : ℕ) (hn : 1 ≤ n) : n ≤ 2 * a n ∧ a n ≤ 2 * n := by
  have hmem : 1 ≤ a n ∧ A288991 (a n) = 0 := Nat.nth_mem_of_infinite Z_infinite (n - 1)
  have hcount : Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (a n) = n - 1 := Nat.count_nth_of_infinite Z_infinite (n - 1)
  have hle : Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (a n) ≤ a n := Nat.count_le (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0)
  have hup : a n < 2 * n + 1 :=
    Nat.nth_lt_of_lt_count (lt_of_lt_of_le (by omega : n - 1 < n) (count_lower n))
  have h1 := hmem.1
  constructor <;> omega


private lemma len_step (w : List ℕ) (hg : (∀ i : ℕ, w.getD i 0 ≤ 1 ∧ (w.getD i 0 = 1 → w.getD (i+1) 0 = 0))) :
    3 * (w.length / 2) ≤ (step w).length := by
  match w with
  | [] => simp
  | [x] => simp [step]
  | x :: y :: t =>
    have hx := (hg 0).1
    have hy := (hg 1).1
    have hxy := (hg 0).2
    simp at hx hy hxy
    have gt : (∀ i : ℕ, t.getD i 0 ≤ 1 ∧ (t.getD i 0 = 1 → t.getD (i+1) 0 = 0)) := by
      intro i
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc, List.getD] using hg (i+2)
    have ih := len_step t gt
    have hb : 3 ≤ (step [x,y]).length := by
      interval_cases x <;> interval_cases y <;> simp_all [step]
    rw [step_cons, List.length_append]
    simp only [List.length_cons]
    omega

private lemma word_good (t : ℕ) : (∀ i : ℕ, (step^[t] [0,0]).getD i 0 ≤ 1 ∧ ((step^[t] [0,0]).getD i 0 = 1 → (step^[t] [0,0]).getD (i+1) 0 = 0)) := by
  cases t with
  | zero =>
    apply good_of_small _ (by simp)
    intro i hi
    interval_cases i <;> decide
  | succ t => rw [Function.iterate_succ_apply']; exact good_step _

private lemma word_len (t : ℕ) : t + 4 ≤ (step^[t+1] [0,0]).length := by
  induction t with
  | zero => decide
  | succ t ih =>
    rw [Function.iterate_succ_apply' (n := t+1)]
    have h := len_step _ (word_good (t+1))
    omega

private lemma word_prefix {i j : ℕ} (h : i ≤ j) :
    step^[i] [0,0] <+: step^[j] [0,0] := by
  induction h with
  | refl => rfl
  | step h ih => exact ih.trans (iter_prefix_succ _)

private lemma prefix_count (j L : ℕ) (hj : L + 2 ≤ j) :
    ((step^[j] [0,0]).take L).count 0 = Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (L+1) := by
  induction L with
  | zero => simp [Nat.count_succ]
  | succ L ih =>
    have hs := word_len (L+2)
    rw [show L+2+1 = L+1+2 by omega] at hs
    have hpre := word_prefix (show L+1+2 ≤ j by omega)
    have hlen := hpre.length_le
    have hindex : L < (step^[j] [0,0]).length := by omega
    have he : A288991 (L+1) = (step^[j] [0,0])[L] := by
      unfold A288991
      simp only [Nat.add_sub_cancel]
      rw [← getD_of_prefix hpre (by omega : L < (step^[L+1+2] [0,0]).length)]
      simp [List.getD, hindex]
    rw [← List.take_concat_get' _ _ hindex, List.count_append, ih (by omega), Nat.count_succ (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (L+1)]
    by_cases hz : (step^[j] [0,0])[L] = 0
    · simp [he, hz]
    · simp [he, hz]

private lemma encode (w : List ℕ) : ∃ p : List (Fin 3), p.flatMap (fun p : Fin 3 => if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]) = step w := by
  match w with
  | [] => exact ⟨[], rfl⟩
  | [_] => exact ⟨[], rfl⟩
  | a :: b :: t =>
    obtain ⟨p,hp⟩ := encode t
    rw [step_cons, ← hp]
    rcases blk_cases a b with h|h|h|h <;> rw [h]
    · exact ⟨0::p,rfl⟩
    · exact ⟨1::p,rfl⟩
    · exact ⟨2::p,rfl⟩
    · exact ⟨p,rfl⟩

private lemma iter_mono {u v : List ℕ} (h : u <+: v) (d : ℕ) :
    step^[d] u <+: step^[d] v := by
  induction d with
  | zero => exact h
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    obtain ⟨r,hr⟩ := ih
    rw [← hr]
    exact step_prefix _ r

private lemma exp_mono (d : ℕ) (out : Fin 3 → List ℕ) (x y : List (Fin 3)) :
    step^[d] (x.flatMap out) <+: step^[d] ((x++y).flatMap out) := by
  apply iter_mono
  simp [List.flatMap_append]

private lemma exp_nil (d : ℕ) : step^[d] [] = [] := by
  induction d with
  | zero => rfl
  | succ d ih => rw [Function.iterate_succ_apply', ih]; rfl

private lemma prefix_compare {a b u : List ℕ} (ha : a <+: u) (hb : b <+: u)
    (hl : a.length ≤ b.length) : a <+: b := by
  rw [List.prefix_iff_eq_take.mp ha, List.prefix_iff_eq_take.mp hb]
  exact List.take_prefix_take_left hl

private lemma packet_prefix {b B : ℕ} (hb : 0 < b) {f : List ℕ → ℤ}
    (E : List (Fin 3) → List ℕ) (he : E [] = []) (mono : ∀ x y, E x <+: E (x++y))
    (h0 : f [] = 0) (hB : ∀ p q : List (Fin 3), q.length = b →
      f (E p) ≤ f (E (p++q)) ∧ (E (p++q)).length ≤ (E p).length+B) :
    ∀ (p : List (Fin 3)) (v : List ℕ), v <+: E p →
      ∃ u r : List ℕ, 0 ≤ f u ∧ v = u++r ∧ r.length ≤ B := by
  intro p v hv
  suffices aux : ∀ (xs acc : List (Fin 3)), 0 ≤ f (E acc) →
      E acc <+: v → v <+: E (acc++xs) →
      ∃ u r : List ℕ, 0 ≤ f u ∧ v = u++r ∧ r.length ≤ B by
    exact aux p [] (by rw [he,h0]) (by simp [he]) (by simpa using hv)
  intro xs
  induction nlast : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    intro acc hacc hav hvx
    let q := xs.take b ++ List.replicate (b-xs.length) 0
    have hq : q.length = b := by simp [q]; omega
    have h := hB acc q hq
    by_cases hvlen : v.length ≤ (E (acc++q)).length
    · obtain ⟨r,hr⟩ := hav
      refine ⟨_,r,hacc,hr.symm,?_⟩
      have hlen := congrArg List.length hr
      simp only [List.length_append] at hlen
      omega
    · have hfull : b ≤ xs.length := by
        by_contra! hs
        have ext : E (acc++xs) <+: E (acc++q) := by
          simpa [q, List.take_of_length_le hs.le, List.append_assoc] using
            mono (acc++xs) (List.replicate (b-xs.length) 0)
        exact hvlen (hvx.trans ext).length_le
      have eqn : q ++ xs.drop b = xs := by simp [q,Nat.sub_eq_zero_of_le hfull]
      have hpre : E (acc++q) <+: E (acc++xs) := by
        simpa only [List.append_assoc,eqn] using mono (acc++q) (xs.drop b)
      apply ih (xs.drop b).length (by simp; omega) (xs.drop b) rfl (acc++q) (le_trans hacc h.1)
      · exact prefix_compare hpre hvx (by omega)
      · simpa only [List.append_assoc,eqn] using hvx

/-- Existence of the zero density. No value is prescribed. -/
def H1 : Prop := CauchySeq (fun t : ℕ =>
  (Nat.count (fun i => 1 ≤ i ∧ A288991 i = 0) (t+1) : ℝ) / t)

/-- At depth 21 the score of every packet of 28 legal input pairs is nonnegative. -/
def H2 : Prop :=
  let out (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let image (p : List (Fin 3)) := step^[20] (p.flatMap out)
  let score (v : List ℕ) : ℤ := 100000*(v.length:ℤ)-128001*(v.count 0:ℤ)
  ∀ p q : List (Fin 3), q.length = 28 →
    score (image p) ≤ score (image (p++q)) ∧
    (image (p++q)).length ≤ (image p).length + 28*528511
/-- At depth 21 the upper score of every packet of 28 legal input pairs is nonnegative. -/
def H3 : Prop :=
  let out (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let image (p : List (Fin 3)) := step^[20] (p.flatMap out)
  let score (v : List ℕ) : ℤ := 12816*(v.count 0:ℤ)-10000*(v.length:ℤ)
  ∀ p q : List (Fin 3), q.length = 28 →
    score (image p) ≤ score (image (p++q)) ∧
    (image (p++q)).length ≤ (image p).length + 28*528511

lemma lower_prefix (h : H2) : ∀ w v : List ℕ, v <+: step^[21] w →
    128001 * v.count 0 ≤ 100000 * v.length + 128001*(28*528511) := by
  let out (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let E (p : List (Fin 3)) := step^[20] (p.flatMap out)
  let score (v : List ℕ) : ℤ := 100000*(v.length:ℤ)-128001*(v.count 0:ℤ)
  have hb := packet_prefix (B:=28*528511) (by decide : 0<28) E (exp_nil 20)
    (exp_mono 20 out) (by rfl : score [] = 0) h
  intro w v hv
  obtain ⟨p,hp⟩ := encode w
  have he : E p = step^[21] w := by
    change p.flatMap out = step w at hp
    dsimp only [E]
    rw [hp]
    exact (Function.iterate_succ_apply step _ w).symm
  obtain ⟨u,r,hs,rfl,hr⟩ := hb p v (he.symm ▸ hv)
  have hc := List.count_le_length (a:=0) (l:=r)
  simp only [List.count_append,List.length_append]
  dsimp only [score] at hs
  omega

private lemma upper_prefix (h : H3) : ∀ w v : List ℕ, v <+: step^[21] w →
    10000 * v.length ≤ 12816 * v.count 0 + 10000*(28*528511) := by
  let out (p : Fin 3) : List ℕ :=
    if p = 0 then [0,0,1,0] else if p = 1 then [0,0,1] else [0,0,0]
  let E (p : List (Fin 3)) := step^[20] (p.flatMap out)
  let score (v : List ℕ) : ℤ := 12816*(v.count 0:ℤ)-10000*(v.length:ℤ)
  have hb := packet_prefix (B:=28*528511) (by decide : 0<28) E (exp_nil 20)
    (exp_mono 20 out) (by rfl : score [] = 0) h
  intro w v hv
  obtain ⟨p,hp⟩ := encode w
  have he : E p = step^[21] w := by
    change p.flatMap out = step w at hp
    dsimp only [E]
    rw [hp]
    exact (Function.iterate_succ_apply step _ w).symm
  obtain ⟨u,r,hs,rfl,hr⟩ := hb p v (he.symm ▸ hv)
  simp only [List.count_append,List.length_append]
  dsimp only [score] at hs
  omega

private lemma rank_prefix (k n : ℕ) (hn : 1 ≤ n) :
    ∃ w v : List ℕ, v <+: step^[k] w ∧ v.length = a n ∧ v.count 0 = n := by
  let j := a n + 2 + k
  let v := (step^[j] [0,0]).take (a n)
  refine ⟨step^[a n+2] [0,0],v, ?_, ?_, ?_⟩
  · have h := List.take_prefix (a n) (step^[j] [0,0])
    simpa [j, Nat.add_comm (a n+2) k, Function.iterate_add_apply, v] using h
  · have h := word_len (a n + 1 + k)
    simp only [v, List.length_take, j]
    rw [show a n+1+k+1 = a n+2+k by omega] at h
    exact Nat.min_eq_left (by omega)
  · have h := prefix_count j (a n) (by dsimp [j]; omega)
    have hz : 1 ≤ a n ∧ A288991 (a n) = 0 := Nat.nth_mem_of_infinite Z_infinite (n-1)
    have hc : Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (a n) = n-1 := Nat.count_nth_of_infinite Z_infinite _
    rw [Nat.count_succ, if_pos hz, hc] at h
    exact h.trans (by omega)

private lemma rank_div_eq (n : ℕ) (hn : 1 ≤ n) :
    (Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (a n + 1) : ℝ) / (a n) = (n : ℝ) / (a n) := by
  have hz : 1 ≤ a n ∧ A288991 (a n) = 0 := Nat.nth_mem_of_infinite Z_infinite (n-1)
  have hc : Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (a n) = n-1 := Nat.count_nth_of_infinite Z_infinite _
  rw [Nat.count_succ, if_pos hz, hc, show n-1+1=n by omega]

/-- Finite errors, independent of n. The end of a long word can cut a packet
after any letter, including inside a pair's emitted block. -/
theorem rank_estimates (hl : H2) (hu : H3) (n : ℕ) (hn : 1 ≤ n) :
    128001*n ≤ 100000*a n+128001*(28*528511) ∧
    10000*a n ≤ 12816*n+10000*(28*528511) := by
  obtain ⟨w,v,hv,he,hz⟩ := rank_prefix 21 n hn
  obtain ⟨w',v',hv',he',hz'⟩ := rank_prefix 21 n hn
  simpa only [hz,he,hz',he'] using And.intro (lower_prefix hl w v hv) (upper_prefix hu w' v' hv')

/-- Every rank beyond the explicit cutoff has ratio in the conjectured decimal band. -/
theorem eventual_band (hl : H2) (hu : H3) {n : ℕ} (hn : 128001*(28*528511) ≤ n) :
    128*n ≤ 100*a n ∧ 100*a n < 129*n := by
  obtain ⟨h₁,h₂⟩ := rank_estimates hl hu n (by omega)
  constructor <;> omega

/-- The packet bounds constrain all subsequential limits without requiring a density. -/
theorem accumulation_bounds (hl : H2) (hu : H3) {s : ℕ → ℕ} {m : ℝ}
    (hs : Tendsto s atTop atTop)
    (hm : Tendsto (fun i => (a (s i):ℝ)/s i) atTop (nhds m)) :
    128001/100000 ≤ m ∧ m ≤ 12816/10000 := by
  have he (c : ℕ) : Tendsto (fun i => (c:ℝ)/s i) atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp hs
  have hlo : 128001 ≤ 100000*m+(0:ℝ) := by
    apply le_of_tendsto_of_tendsto tendsto_const_nhds
      ((tendsto_const_nhds.mul hm).add (he (128001*(28*528511))))
    filter_upwards [hs.eventually_ge_atTop 1] with i hi
    have h := (rank_estimates hl hu (s i) hi).1
    have h' : (128001:ℝ)*s i ≤ 100000*a (s i)+128001*(28*528511) := by exact_mod_cast h
    have hp : (0:ℝ)<s i := by exact_mod_cast hi
    change 128001 ≤ 100000*((a (s i):ℝ)/s i)+((128001*(28*528511):ℕ):ℝ)/s i
    push_cast
    field_simp [hp.ne']
    linarith
  have hhi : 10000*m ≤ (12816:ℝ)+0 := by
    apply le_of_tendsto_of_tendsto (tendsto_const_nhds.mul hm)
      (tendsto_const_nhds.add (he (10000*(28*528511))))
    filter_upwards [hs.eventually_ge_atTop 1] with i hi
    have h := (rank_estimates hl hu (s i) hi).2
    have h' : (10000:ℝ)*a (s i) ≤ 12816*s i+10000*(28*528511) := by exact_mod_cast h
    have hp : (0:ℝ)<s i := by exact_mod_cast hi
    change 10000*((a (s i):ℝ)/s i) ≤ 12816+((10000*(28*528511):ℕ):ℝ)/s i
    push_cast
    field_simp [hp.ne']
    linarith
  constructor <;> linarith

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a288992.main := by
  intro h1 h2 h3
  change CauchySeq (fun t : ℕ => (Nat.count (fun k : ℕ => 1 ≤ k ∧ A288991 k = 0) (t+1) : ℝ) / t) at h1
  obtain ⟨d, hd⟩ := cauchySeq_tendsto_of_complete h1
  have ht : Tendsto a atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨2*b+1, fun n hn => ?_⟩
    have := (a_bounds n (by omega)).1
    omega
  have hd' : Tendsto (fun n : ℕ => (n : ℝ) / a n) atTop (nhds d) := by
    apply (hd.comp ht).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact rank_div_eq n hn
  have hdpos : 0 < d := by
    have low : (1:ℝ)/2 ≤ d := by
      apply le_of_tendsto_of_tendsto tendsto_const_nhds hd'
      filter_upwards [eventually_ge_atTop 1] with n hn
      obtain ⟨h, hu⟩ := a_bounds n hn
      have hpos : (0:ℝ) < a n := by exact_mod_cast (by omega : 0 < a n)
      apply (le_div_iff₀ hpos).mpr
      have hu' : (a n : ℝ) ≤ 2*n := by exact_mod_cast hu
      linarith
    linarith
  have hm : Tendsto (fun n : ℕ => (a n : ℝ) / n) atTop (nhds d⁻¹) := by
    simpa [inv_div] using hd'.inv₀ hdpos.ne'
  obtain ⟨hlo,hhi⟩ := accumulation_bounds h2 h3 (s := id) tendsto_id hm
  refine ⟨d⁻¹, by linarith, by linarith, hm, ?_⟩
  intro n hn
  obtain ⟨hl, hu⟩ := a_bounds n hn
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hl' : (n:ℝ) ≤ 2*a n := by exact_mod_cast hl
  have hu' : (a n:ℝ) ≤ 2*n := by exact_mod_cast hu
  have hlow : (1:ℝ)/2 ≤ (a n:ℝ)/n := by apply (le_div_iff₀ hp).mpr; linarith
  have hupp : (a n:ℝ)/n ≤ 2 := by apply (div_le_iff₀ hp).mpr; linarith
  constructor <;> linarith

end OMA.R_oeis_a288992_R2
