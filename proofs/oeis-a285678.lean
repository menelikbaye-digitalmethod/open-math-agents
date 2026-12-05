import OMAStatements.S_oeis_a285678
import Mathlib

/-!
The {0010 -> 2}-transform of the Fibonacci word is 012 nu(fw) with nu(0) = 12, nu(1) = 010.
The Fibonacci word is 010010 rho(fw) with rho(0) = 10010, rho(1) = 010, a conjugate of the cube of
the morphism (`conj`, `block`); the scan reads each block rho(0) = 1·0010 as the output 1 2 and each
block rho(1) = 010 (always followed by a block 10010, since fw has no 11) as 0 1 0 (`sim`, `w_at`).
So the zeros of the transform are 0 and the two ends of the output blocks 010, one block for each 1
of the Fibonacci word (`zero_pos`); since the Fibonacci word has no 11 and no 000, consecutive zeros
of the transform are 2, 3 or 5 apart (`next_zero`). The slope identity is algebra in sqrt 5.
-/

namespace OMA.P285678

open OMA.S_oeis_a285678

lemma sig_append (u v : List ℕ) : sig (u ++ v) = sig u ++ sig v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [sig, ih]

lemma sig_prefix {u v : List ℕ} (h : u <+: v) : sig u <+: sig v := by
  obtain ⟨t, rfl⟩ := h
  exact ⟨sig t, (sig_append u t).symm⟩

lemma fib_prefix (n : ℕ) : fib n <+: fib (n + 1) := by
  induction n with
  | zero => exact ⟨[1], rfl⟩
  | succ n ih => exact sig_prefix ih

lemma fib_prefix_le {i K : ℕ} (h : i ≤ K) : fib i <+: fib K := by
  induction K, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ K _ ih => exact ih.trans (fib_prefix K)

lemma sig_cons_head (x : ℕ) (t : List ℕ) : ∃ r, sig (x :: t) = 0 :: r := by
  cases x <;> exact ⟨_, rfl⟩

lemma fib_head (n : ℕ) : ∃ t, fib n = 0 :: t := by
  induction n with
  | zero => exact ⟨[], rfl⟩
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    show ∃ r, sig (fib n) = 0 :: r
    rw [ht]; exact sig_cons_head 0 t

lemma length_sig_ge (u : List ℕ) : u.length ≤ (sig u).length := by
  induction u with
  | nil => simp [sig]
  | cons x t ih => cases x <;> simp [sig] <;> omega

lemma length_fib (n : ℕ) : n + 1 ≤ (fib n).length := by
  induction n with
  | zero => simp [fib]
  | succ n ih =>
    show n + 2 ≤ (sig (fib n)).length
    obtain ⟨t, ht⟩ := fib_head n
    rw [ht] at ih ⊢
    have := length_sig_ge t
    simp [sig] at ih ⊢
    omega

lemma letters_sig (u : List ℕ) : ∀ x ∈ sig u, x = 0 ∨ x = 1 := by
  induction u with
  | nil => simp [sig]
  | cons y t ih =>
    cases y with
    | zero =>
      intro x hx
      simp only [sig, List.mem_cons] at hx
      rcases hx with rfl | rfl | hx
      · left; rfl
      · right; rfl
      · exact ih x hx
    | succ m =>
      intro x hx
      simp only [sig, List.mem_cons] at hx
      rcases hx with rfl | hx
      · left; rfl
      · exact ih x hx

lemma letters_fib (n : ℕ) : ∀ x ∈ fib n, x = 0 ∨ x = 1 := by
  cases n with
  | zero => intro x hx; simp [fib] at hx; left; exact hx
  | succ n => exact letters_sig _

lemma sig_head (u : List ℕ) : sig u = [] ∨ ∃ t, sig u = 0 :: t := by
  cases u with
  | nil => left; rfl
  | cons x t => right; exact sig_cons_head x t

/-- No 11 in an image. -/
lemma no11 (u : List ℕ) : ¬ [1, 1] <:+: sig u := by
  induction u with
  | nil => simp [sig]
  | cons x t ih =>
    cases x with
    | zero =>
      show ¬ [1, 1] <:+: 0 :: 1 :: sig t
      rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (h | h | h)
      · simp at h
      · rcases sig_head t with h0 | ⟨r, hr⟩
        · rw [h0] at h; simp at h
        · rw [hr] at h; simp at h
      · exact ih h
    | succ n =>
      show ¬ [1, 1] <:+: 0 :: sig t
      rw [List.infix_cons_iff]
      rintro (h | h)
      · simp at h
      · exact ih h

/-- No 000 in the image of a word without 11. -/
lemma no000 (u : List ℕ) (hu : ¬ [1, 1] <:+: u) (hl : ∀ x ∈ u, x = 0 ∨ x = 1) :
    ¬ [0, 0, 0] <:+: sig u := by
  induction u with
  | nil => simp [sig]
  | cons x t ih =>
    have hu' : ¬ [1, 1] <:+: t := fun h => hu (h.trans (List.suffix_cons x t).isInfix)
    have hl' : ∀ y ∈ t, y = 0 ∨ y = 1 := fun y hy => hl y (by simp [hy])
    rcases hl x (by simp) with rfl | rfl
    · show ¬ [0, 0, 0] <:+: 0 :: 1 :: sig t
      rw [List.infix_cons_iff, List.infix_cons_iff]
      rintro (h | h | h)
      · simp at h
      · simp at h
      · exact ih hu' hl' h
    · show ¬ [0, 0, 0] <:+: 0 :: sig t
      rw [List.infix_cons_iff]
      rintro (h | h)
      · cases t with
        | nil => simp [sig] at h
        | cons y r =>
          rcases hl' y (by simp) with rfl | rfl
          · simp [sig] at h
          · exact hu ⟨[], r, by simp⟩
      · exact ih hu' hl' h

lemma fib_no11 (n : ℕ) : ¬ [1, 1] <:+: fib n := by
  cases n with
  | zero => intro h; have := h.length_le; simp [fib] at this
  | succ n => exact no11 _

lemma fib_no000 (n : ℕ) : ¬ [0, 0, 0] <:+: fib n := by
  cases n with
  | zero => intro h; have := h.length_le; simp [fib] at this
  | succ n => exact no000 _ (fib_no11 n) (letters_fib n)

lemma fw_eq {i K : ℕ} (h : i < K) : fw i = (fib K).getD i 0 := by
  unfold fw
  obtain ⟨t, ht⟩ := fib_prefix_le (show i + 1 ≤ K by omega)
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rw [← ht]
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hlen]

lemma fw_letter (i : ℕ) : fw i = 0 ∨ fw i = 1 := by
  unfold fw
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen]
  exact letters_fib _ _ (List.getElem_mem hlen)

/-- A pattern read at consecutive positions of a long enough list is an infix of it. -/
lemma infix_of_getD (l pat : List ℕ) (p : ℕ) (hlen : p + pat.length ≤ l.length)
    (hg : ∀ i < pat.length, l.getD (p + i) 0 = pat.getD i 0) : pat <:+: l := by
  have e : pat = (l.drop p).take pat.length := by
    apply List.ext_getElem
    · simp; omega
    · intro i h1 h2
      have := hg i h1
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem h1] at this
      simp only [Option.getD_some] at this
      simp [this]
  rw [e]
  exact (List.take_prefix _ _).isInfix.trans (List.drop_suffix _ _).isInfix

lemma F1 (p : ℕ) (h : fw p = 1) : fw (p + 1) = 0 := by
  rcases fw_letter (p + 1) with h1 | h1
  · exact h1
  · exfalso
    apply fib_no11 (p + 2)
    have hl := length_fib (p + 2)
    refine infix_of_getD _ _ p (by simp; omega) (fun i hi => ?_)
    simp at hi
    interval_cases i
    · rw [← fw_eq (by omega)]; simp [h]
    · rw [← fw_eq (by omega)]; simp [h1]

lemma F0 (p : ℕ) (h1 : fw p = 0) (h2 : fw (p + 1) = 0) : fw (p + 2) = 1 := by
  rcases fw_letter (p + 2) with h3 | h3
  · exfalso
    apply fib_no000 (p + 3)
    have hl := length_fib (p + 3)
    refine infix_of_getD _ _ p (by simp; omega) (fun i hi => ?_)
    simp at hi
    interval_cases i
    · rw [← fw_eq (by omega)]; simp [h1]
    · rw [← fw_eq (by omega)]; simp [h2]
    · rw [← fw_eq (by omega)]; simp [h3]
  · exact h3

/-- `fw i` read off any iterate that is long enough. -/
lemma fw_eq' {i K : ℕ} (h : i < (fib K).length) : fw i = (fib K).getD i 0 := by
  unfold fw
  have hlen : i < (fib (i + 1)).length := by have := length_fib (i + 1); omega
  rcases le_total K (i + 1) with hK | hK
  · obtain ⟨t, ht⟩ := fib_prefix_le hK
    rw [← ht, List.getD_eq_getElem?_getD, List.getElem?_append_left h, ← List.getD_eq_getElem?_getD]
  · obtain ⟨t, ht⟩ := fib_prefix_le hK
    rw [← ht, List.getD_eq_getElem?_getD (l := fib (i + 1) ++ t), List.getElem?_append_left hlen,
      ← List.getD_eq_getElem?_getD]

/-! ### A conjugate of the cube of the morphism -/

/-- `rho`: 0 -> 10010, 1 -> 010, a conjugate of the cube of the Fibonacci morphism. -/
def rho : List ℕ → List ℕ
  | [] => []
  | 0 :: t => 1 :: 0 :: 0 :: 1 :: 0 :: rho t
  | _ :: t => 0 :: 1 :: 0 :: rho t

lemma rho_append (u v : List ℕ) : rho (u ++ v) = rho u ++ rho v := by
  induction u with
  | nil => rfl
  | cons x t ih => cases x <;> simp [rho, ih]

lemma conj (u : List ℕ) : [0, 1, 0, 0, 1, 0] ++ rho u = sig (sig (sig u)) ++ [0, 1, 0, 0, 1, 0] := by
  induction u with
  | nil => rfl
  | cons x t ih =>
    rw [show x :: t = [x] ++ t from rfl, rho_append, sig_append, sig_append, sig_append,
      List.append_assoc (sig (sig (sig [x])))]
    rw [← ih, ← List.append_assoc, ← List.append_assoc]
    congr 1
    cases x <;> rfl

lemma length_rho_cons (x : ℕ) (t : List ℕ) :
    (rho (x :: t)).length = (if x = 0 then 5 else 3) + (rho t).length := by
  cases x <;> simp [rho] <;> omega

/-- Start of the block of letter `j` of the Fibonacci word inside `010010 rho(fw)`. -/
def P : ℕ → ℕ
  | 0 => 6
  | j + 1 => P j + (if fw j = 0 then 5 else 3)

/-- Start of the output block of letter `j` inside `012 nu(fw)`. -/
def Kk : ℕ → ℕ
  | 0 => 3
  | j + 1 => Kk j + (if fw j = 0 then 2 else 3)

lemma take_fib (j : ℕ) : (fib (j + 2)).take j = (List.range j).map fw := by
  apply List.ext_getElem
  · have := length_fib (j + 2)
    simp only [List.length_take, List.length_map, List.length_range]; omega
  · intro i h1 h2
    simp only [List.getElem_take, List.getElem_map, List.getElem_range]
    have hl : i < (fib (j + 2)).length := by rw [List.length_take] at h1; omega
    rw [fw_eq' hl, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl, Option.getD_some]

lemma P_eq (j : ℕ) : P j = 6 + (rho ((List.range j).map fw)).length := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [P, ih, List.range_succ, List.map_append, rho_append, List.length_append]
    simp only [List.map_cons, List.map_nil]
    rw [length_rho_cons]; simp [rho]; omega

/-- The block lemma: `fw` at `P j + r` is letter `r` of `rho [fw j]`. -/
lemma block (j r : ℕ) (hr : r < (rho [fw j]).length) :
    fw (P j + r) = (rho [fw j]).getD r 0 := by
  set U := fib (j + 2) with hU
  have hlenU : j + 3 ≤ U.length := length_fib (j + 2)
  have hj : j < U.length := by omega
  have hfj : U[j] = fw j := by
    rw [fw_eq' hj, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  have hsplit : U = (U.take j ++ [fw j]) ++ U.drop (j + 1) := by
    rw [List.append_assoc, List.singleton_append, ← hfj, ← List.drop_eq_getElem_cons hj,
      List.take_append_drop]
  have hconj := conj U
  have hlen3 : (sig (sig (sig U))).length = (rho U).length := by
    have := congrArg List.length hconj
    simp only [List.length_append, List.length_cons, List.length_nil] at this
    omega
  have hPj : P j = 6 + (rho (U.take j)).length := by rw [P_eq, ← take_fib j]
  have hdrop : 6 ≤ (rho (U.drop (j + 1))).length := by
    have hd : 2 ≤ (U.drop (j + 1)).length := by simp; omega
    obtain ⟨y, t, hyt⟩ := List.exists_cons_of_ne_nil (show U.drop (j + 1) ≠ [] by
      intro h; rw [h] at hd; simp at hd)
    have ht : t ≠ [] := by intro h; rw [hyt, h] at hd; simp at hd
    obtain ⟨y', t', hyt'⟩ := List.exists_cons_of_ne_nil ht
    rw [hyt, hyt', length_rho_cons, length_rho_cons]; split_ifs <;> omega
  have hrhoU : (rho U).length = (rho (U.take j)).length + (rho [fw j]).length +
      (rho (U.drop (j + 1))).length := by
    conv_lhs => rw [hsplit]
    rw [rho_append, rho_append]; simp only [List.length_append]
  have hidx : P j + r < (rho U).length := by omega
  have hfib : fib (j + 2 + 3) = sig (sig (sig U)) := rfl
  rw [fw_eq' (K := j + 2 + 3) (by rw [hfib, hlen3]; exact hidx)]
  have hget : (fib (j + 2 + 3)).getD (P j + r) 0 =
      ([0, 1, 0, 0, 1, 0] ++ rho U).getD (P j + r) 0 := by
    rw [hconj, hfib, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by rw [hlen3]; exact hidx)]
  rw [hget]
  have e : [0, 1, 0, 0, 1, 0] ++ rho U =
      (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]) ++ rho (U.drop (j + 1)) := by
    conv_lhs => rw [hsplit]
    rw [rho_append, rho_append]; simp only [List.append_assoc]
  have hl1 : ([0, 1, 0, 0, 1, 0] ++ rho (U.take j)).length = P j := by
    rw [List.length_append, hPj]; simp
  have hl2 : (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]).length =
      P j + (rho [fw j]).length := by
    rw [List.length_append, hl1]
  have hlt : P j + r < (([0, 1, 0, 0, 1, 0] ++ rho (U.take j)) ++ rho [fw j]).length := by
    rw [hl2]; omega
  have hle : ([0, 1, 0, 0, 1, 0] ++ rho (U.take j)).length ≤ P j + r := by rw [hl1]; omega
  rw [e, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt,
    List.getElem?_append_right hle, hl1, Nat.add_sub_cancel_left, ← List.getD_eq_getElem?_getD]

lemma blk0 (j : ℕ) (h : fw j = 0) :
    fw (P j) = 1 ∧ fw (P j + 1) = 0 ∧ fw (P j + 2) = 0 ∧ fw (P j + 3) = 1 ∧ fw (P j + 4) = 0 := by
  have b0 := block j 0 (by simp [h, rho]); have b1 := block j 1 (by simp [h, rho])
  have b2 := block j 2 (by simp [h, rho]); have b3 := block j 3 (by simp [h, rho])
  have b4 := block j 4 (by simp [h, rho])
  simp only [h, rho, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at b0 b1 b2 b3 b4
  exact ⟨b0, b1, b2, b3, b4⟩

lemma blk1 (j : ℕ) (h : fw j = 1) :
    fw (P j) = 0 ∧ fw (P j + 1) = 1 ∧ fw (P j + 2) = 0 ∧ fw (P j + 3) = 1 ∧ P (j + 1) = P j + 3 := by
  have b0 := block j 0 (by simp [h, rho]); have b1 := block j 1 (by simp [h, rho])
  have b2 := block j 2 (by simp [h, rho])
  simp only [h, rho, List.getD_cons_succ, List.getD_cons_zero, Nat.add_zero] at b0 b1 b2
  have hP : P (j + 1) = P j + 3 := by simp [P, h]
  obtain ⟨n0, -, -, -, -⟩ := blk0 (j + 1) (F1 j h)
  rw [hP] at n0
  exact ⟨b0, b1, b2, n0, hP⟩

/-! ### Simulating the scan block by block -/

lemma pos_succ (k : ℕ) : pos (k + 1) = if fw (pos k) = 0 ∧ fw (pos k + 1) = 0 ∧
    fw (pos k + 2) = 1 ∧ fw (pos k + 3) = 0 then pos k + 4 else pos k + 1 := rfl

lemma stepNo (k p : ℕ) (hk : pos k = p)
    (h : ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0)) : pos (k + 1) = p + 1 := by
  rw [pos_succ, hk, if_neg h]

lemma stepYes (k p : ℕ) (hk : pos k = p)
    (h : fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0) : pos (k + 1) = p + 4 := by
  rw [pos_succ, hk, if_pos h]

lemma wNo (k p : ℕ) (hk : pos k = p)
    (h : ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0)) : w k = fw p := by
  unfold w; rw [hk, if_neg h]

lemma wYes (k p : ℕ) (hk : pos k = p)
    (h : fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0) : w k = 2 := by
  unfold w; rw [hk, if_pos h]

lemma not_first {p : ℕ} (h : fw p = 1) :
    ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0) := by
  rw [h]; simp

lemma not_second {p : ℕ} (h : fw (p + 1) = 1) :
    ¬ (fw p = 0 ∧ fw (p + 1) = 0 ∧ fw (p + 2) = 1 ∧ fw (p + 3) = 0) := by
  rw [h]; simp

lemma sim (j : ℕ) : pos (Kk j) = P j := by
  induction j with
  | zero => show pos 3 = 6; decide
  | succ j ih =>
    rcases fw_letter j with h | h
    · obtain ⟨b0, b1, b2, b3, b4⟩ := blk0 j h
      have e1 := stepNo (Kk j) (P j) ih (not_first b0)
      have e2 := stepYes (Kk j + 1) (P j + 1) e1 ⟨b1, b2, b3, b4⟩
      have hK : Kk (j + 1) = Kk j + 1 + 1 := by simp [Kk, h]
      have hP : P (j + 1) = P j + 5 := by simp [P, h]
      rw [hK, e2, hP]
    · obtain ⟨b0, b1, b2, b3, hP⟩ := blk1 j h
      have e1 := stepNo (Kk j) (P j) ih (not_second b1)
      have e2 := stepNo (Kk j + 1) (P j + 1) e1 (not_first b1)
      have e3 := stepNo (Kk j + 1 + 1) (P j + 1 + 1) e2 (not_second b3)
      have hK : Kk (j + 1) = Kk j + 1 + 1 + 1 := by simp [Kk, h]
      rw [hK, e3, hP]

lemma w_at (j : ℕ) :
    (fw j = 0 → w (Kk j) = 1 ∧ w (Kk j + 1) = 2) ∧
      (fw j = 1 → w (Kk j) = 0 ∧ w (Kk j + 1) = 1 ∧ w (Kk j + 2) = 0) := by
  have hs := sim j
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨b0, b1, b2, b3, b4⟩ := blk0 j h
    have e1 := stepNo (Kk j) (P j) hs (not_first b0)
    exact ⟨by rw [wNo (Kk j) (P j) hs (not_first b0), b0],
      wYes (Kk j + 1) (P j + 1) e1 ⟨b1, b2, b3, b4⟩⟩
  · obtain ⟨b0, b1, b2, b3, -⟩ := blk1 j h
    have e1 := stepNo (Kk j) (P j) hs (not_second b1)
    have e2 := stepNo (Kk j + 1) (P j + 1) e1 (not_first b1)
    refine ⟨by rw [wNo (Kk j) (P j) hs (not_second b1), b0],
      by rw [wNo (Kk j + 1) (P j + 1) e1 (not_first b1), b1], ?_⟩
    rw [show Kk j + 2 = Kk j + 1 + 1 by ring, wNo (Kk j + 1 + 1) (P j + 1 + 1) e2 (not_second b3)]
    exact b2

lemma Kk_succ (j : ℕ) : Kk (j + 1) = Kk j + (if fw j = 0 then 2 else 3) := rfl

lemma w_small : w 0 = 0 ∧ w 1 = 1 ∧ w 2 = 2 := by decide

/-- Every position of a 0 in the transform is 0 or an end of an output block 010. -/
lemma zero_pos (k : ℕ) (hk : w k = 0) : k = 0 ∨ ∃ j, fw j = 1 ∧ (k = Kk j ∨ k = Kk j + 2) := by
  obtain ⟨h0, h1, h2⟩ := w_small
  by_cases hk3 : k < 3
  · interval_cases k
    · left; rfl
    · rw [h1] at hk; exact absurd hk (by decide)
    · rw [h2] at hk; exact absurd hk (by decide)
  right
  have hmono : ∀ j, j + 3 ≤ Kk j := by
    intro j; induction j with
    | zero => simp [Kk]
    | succ j ih => rw [Kk_succ]; split_ifs <;> omega
  have hex : ∃ j, k < Kk (j + 1) := ⟨k, by have := hmono (k + 1); omega⟩
  classical
  set j := Nat.find hex with hj
  have hjs : k < Kk (j + 1) := Nat.find_spec hex
  have hjl : Kk j ≤ k := by
    rcases Nat.eq_zero_or_pos j with hj0 | hj0
    · rw [hj0]; show 3 ≤ k; omega
    · obtain ⟨j', hj'⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have := Nat.find_min hex (show j' < j by omega)
      rw [hj']; omega
  obtain ⟨wa, wb⟩ := w_at j
  rcases fw_letter j with hf | hf
  · rw [Kk_succ, if_pos hf] at hjs
    have : k = Kk j ∨ k = Kk j + 1 := by omega
    rcases this with h | h
    · rw [h, (wa hf).1] at hk; exact absurd hk (by decide)
    · rw [h, (wa hf).2] at hk; exact absurd hk (by decide)
  · rw [Kk_succ, if_neg (by rw [hf]; decide)] at hjs
    have : k = Kk j ∨ k = Kk j + 1 ∨ k = Kk j + 2 := by omega
    rcases this with h | h | h
    · exact ⟨j, hf, Or.inl h⟩
    · rw [h, (wb hf).2.1] at hk; exact absurd hk (by decide)
    · exact ⟨j, hf, Or.inr h⟩

/-- After a 0 the next 0 comes 2, 3 or 5 places later. -/
lemma next_zero (k : ℕ) (hk : w k = 0) :
    (w (k + 2) = 0 ∧ ∀ i, 0 < i → i < 2 → w (k + i) ≠ 0) ∨
    (w (k + 3) = 0 ∧ ∀ i, 0 < i → i < 3 → w (k + i) ≠ 0) ∨
    (w (k + 5) = 0 ∧ ∀ i, 0 < i → i < 5 → w (k + i) ≠ 0) := by
  rcases zero_pos k hk with h | ⟨j, hj, h | h⟩ <;> subst h
  · right; right
    have hf0 : fw 0 = 0 := by decide
    have hf1 : fw 1 = 1 := by decide
    have hK1 : Kk 1 = 5 := by simp [Kk, hf0]
    obtain ⟨a, -⟩ := w_at 0
    obtain ⟨-, b⟩ := w_at 1
    have hK0 : Kk 0 = 3 := rfl
    rw [hK0] at a; rw [hK1] at b
    obtain ⟨-, h1, h2⟩ := w_small
    refine ⟨(b hf1).1, fun i hi1 hi2 => ?_⟩
    interval_cases i
    · rw [h1]; decide
    · rw [h2]; decide
    · rw [(a hf0).1]; decide
    · rw [(a hf0).2]; decide
  · left
    obtain ⟨-, c⟩ := w_at j
    refine ⟨(c hj).2.2, fun i hi1 hi2 => ?_⟩
    interval_cases i
    rw [(c hj).2.1]; decide
  · right
    have hj1 : fw (j + 1) = 0 := F1 j hj
    obtain ⟨d, -⟩ := w_at (j + 1)
    have hK1 : Kk (j + 1) = Kk j + 3 := by rw [Kk_succ, if_neg (by rw [hj]; decide)]
    have hK2 : Kk (j + 2) = Kk j + 5 := by rw [Kk_succ, if_pos hj1, hK1]
    rw [hK1] at d
    rcases fw_letter (j + 2) with hj2 | hj2
    · right
      have hj3 : fw (j + 3) = 1 := F0 (j + 1) hj1 hj2
      obtain ⟨e, -⟩ := w_at (j + 2)
      obtain ⟨-, f⟩ := w_at (j + 3)
      have hK3 : Kk (j + 3) = Kk j + 7 := by rw [Kk_succ, if_pos hj2, hK2]
      rw [hK2] at e; rw [hK3] at f
      refine ⟨by rw [show Kk j + 2 + 5 = Kk j + 7 by ring]; exact (f hj3).1, fun i hi1 hi2 => ?_⟩
      interval_cases i
      · rw [show Kk j + 2 + 1 = Kk j + 3 by ring, (d hj1).1]; decide
      · rw [show Kk j + 2 + 2 = Kk j + 3 + 1 by ring, (d hj1).2]; decide
      · rw [show Kk j + 2 + 3 = Kk j + 5 by ring, (e hj2).1]; decide
      · rw [show Kk j + 2 + 4 = Kk j + 5 + 1 by ring, (e hj2).2]; decide
    · left
      obtain ⟨-, e⟩ := w_at (j + 2)
      rw [hK2] at e
      refine ⟨by rw [show Kk j + 2 + 3 = Kk j + 5 by ring]; exact (e hj2).1, fun i hi1 hi2 => ?_⟩
      interval_cases i
      · rw [show Kk j + 2 + 1 = Kk j + 3 by ring, (d hj1).1]; decide
      · rw [show Kk j + 2 + 2 = Kk j + 3 + 1 by ring, (d hj1).2]; decide

lemma infinite_zeros : {k | w k = 0}.Infinite := by
  refine Set.infinite_of_not_bddAbove (fun ⟨B, hB⟩ => ?_)
  have key : ∀ m, ∃ k, m ≤ k ∧ w k = 0 := by
    intro m
    induction m with
    | zero => exact ⟨0, le_rfl, w_small.1⟩
    | succ m ih =>
      obtain ⟨k, hk, hw⟩ := ih
      rcases next_zero k hw with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
      · exact ⟨k + 2, by omega, h⟩
      · exact ⟨k + 3, by omega, h⟩
      · exact ⟨k + 5, by omega, h⟩
  obtain ⟨k, hk, hw⟩ := key (B + 1)
  have := hB hw; omega

lemma nth_gap (m g : ℕ) (hg0 : 0 < g)
    (hg : w (Nat.nth (fun k => w k = 0) m + g) = 0)
    (hgap : ∀ i, 0 < i → i < g → w (Nat.nth (fun k => w k = 0) m + i) ≠ 0) :
    Nat.nth (fun k => w k = 0) (m + 1) = Nat.nth (fun k => w k = 0) m + g := by
  have hinf := infinite_zeros
  set z := Nat.nth (fun k => w k = 0) m with hz
  have hpz : w z = 0 := Nat.nth_mem_of_infinite hinf m
  have hc : Nat.count (fun k => w k = 0) z = m := Nat.count_nth_of_infinite hinf m
  have hcount : ∀ i, 0 < i → i ≤ g → Nat.count (fun k => w k = 0) (z + i) = m + 1 := by
    intro i hi0 hi
    induction i with
    | zero => omega
    | succ i ih =>
      rcases Nat.eq_zero_or_pos i with h | hi'
      · subst h; rw [Nat.count_succ, hc, if_pos hpz]
      · rw [show z + (i + 1) = z + i + 1 by ring, Nat.count_succ, ih hi' (by omega),
          if_neg (hgap i hi' (by omega))]
  have := Nat.nth_count (p := fun k => w k = 0) hg
  rwa [hcount g hg0 le_rfl] at this

lemma nth_step (m : ℕ) :
    Nat.nth (fun k => w k = 0) (m + 1) = Nat.nth (fun k => w k = 0) m + 2 ∨
      Nat.nth (fun k => w k = 0) (m + 1) = Nat.nth (fun k => w k = 0) m + 3 ∨
      Nat.nth (fun k => w k = 0) (m + 1) = Nat.nth (fun k => w k = 0) m + 5 := by
  have hpz : w (Nat.nth (fun k => w k = 0) m) = 0 := Nat.nth_mem_of_infinite infinite_zeros m
  rcases next_zero _ hpz with ⟨h, g⟩ | ⟨h, g⟩ | ⟨h, g⟩
  · left; exact nth_gap m 2 (by norm_num) h g
  · right; left; exact nth_gap m 3 (by norm_num) h g
  · right; right; exact nth_gap m 5 (by norm_num) h g

lemma slopes : 1 / t + 1 / u + 1 / v = 1 := by
  have hs : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have ht : 1 / t = 2 * (4 - Real.sqrt 5) / 11 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold t
    linear_combination (-1 / 11 : ℝ) * hs
  have hu : 1 / u = (7 + Real.sqrt 5) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold u
    linear_combination (-1 / 44 : ℝ) * hs
  have hv : 1 / v = (3 * Real.sqrt 5 - 1) / 22 := by
    rw [one_div]; apply inv_eq_of_mul_eq_one_right; unfold v
    linear_combination (9 / 44 : ℝ) * hs
  rw [ht, hu, hv]; ring


end OMA.P285678

open OMA.S_oeis_a285678 OMA.P285678 in
theorem OMA.solution : type_of% @OMA.S_oeis_a285678.main := by
  refine ⟨slopes, fun n hn => ?_⟩
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 := ⟨n - 2, by omega⟩
  unfold a
  simp only [Nat.add_sub_cancel, show j + 2 - 1 = j + 1 by omega]
  rcases nth_step j with h | h | h <;> omega
