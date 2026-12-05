import OMAStatements.S_oeis_a305393

/-!
# Proof of OEIS A305393: First differences of A140102

We follow the structural induction framework of Dekking, Shallit, and Sloane (2020), Theorem 18
(Queens in exile, Electronic J. Combin. 27:1, #P1.52), streamlined into a completely finitary
list-prefix argument that avoids Tribonacci numeration representations and real-number estimates.

Specifically:
1. Starting from `IsGreedyPair X Y`, we show by strong induction that `M(n) = Y(n) - X(n)` (`n ≥ 1`,
   with `M(0) = 0`) equals the greedy complement of `{M(k), P(k) | 1 ≤ k < n}` where `P(n) = X(n) + Y(n)`,
   and both `(X₀, Y)` (setting `X₀ 0 = 0`) and `(M, P)` partition `ℕ>0` into strictly increasing
   complementary sequences whose upper sequence always has consecutive gaps `≥ 2`.
2. Any such complementary pair `(A, B)` has initial differences of `A` determined in finite blocks
   by the differences `B(r+1) - B(r)`: `[1] * (B 1 - 1) ++ [2]`, followed for each `r ≥ 1` by
   `[1] * (B(r+1) - B r - 2) ++ [2]`.
3. Defining the companion morphisms `τ'(0,1,2) = (10, 20, 0)` and `τ'' = τ ∘ τ'`, we prove via
   the finite word identity `0 :: τ'(τ(w)) = τ(τ(w)) ++ [0]` that `τ'` and `τ''` map prefixes of
   `2 :: trib` back into prefixes of `trib`. Notice `[1, 2] ++ delta(trib)` equals `mVal` applied to
   `τ''(2 :: trib)`.
4. Mutual induction on `k` matches `ΔY` and `ΔP` on `0..k` with `yVal ∘ th` and `pVal ∘ th`; the
   complement block decompositions produce strictly more than `k + 1` matching terms of `ΔX₀` and
   `ΔM` (because `(τ' 0).length = 2` at `r = 1` already advances the length by at least `k + 3`),
   closing the induction step via `ΔY = ΔX₀ + ΔM` and `ΔP = ΔX₀ + ΔY`.
-/

namespace OMA.P_oeis_a305393

open OMA.S_oeis_a305393

private def th (n : ℕ) : Fin 3 :=
  match n with
  | 0 => 2
  | k + 1 => trib k

private def tribPref (N : ℕ) : List (Fin 3) :=
  (List.range N).map trib

private def thPref (N : ℕ) : List (Fin 3) :=
  (List.range N).map th

private lemma thPref_succ (N : ℕ) : thPref (N + 1) = 2 :: tribPref N := by
  simp [thPref, tribPref, List.range_succ_eq_map, th, Function.comp_def]

private def tau' : Fin 3 → List (Fin 3)
  | 0 => [1, 0]
  | 1 => [2, 0]
  | 2 => [0]

private def tau'' : Fin 3 → List (Fin 3)
  | 0 => [0, 2, 0, 1]
  | 1 => [0, 0, 1]
  | 2 => [0, 1]

private def xVal : Fin 3 → ℕ
  | 0 => 2
  | 1 => 1
  | 2 => 1

private def mVal : Fin 3 → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 1

private def yVal : Fin 3 → ℕ
  | 0 => 3
  | 1 => 3
  | 2 => 2

private def pVal : Fin 3 → ℕ
  | 0 => 5
  | 1 => 4
  | 2 => 3

private lemma isPrefix_flatMap {α β : Type*} {l₁ l₂ : List α} (f : α → List β)
    (h : l₁ <+: l₂) : l₁.flatMap f <+: l₂.flatMap f := by
  rcases h with ⟨t, rfl⟩
  exact ⟨t.flatMap f, by simp [List.flatMap_append]⟩

private lemma tribStep_len_pos (x : Fin 3) : 1 ≤ (tribStep x).length := by
  fin_cases x <;> decide

private lemma flatMap_len_ge {α β : Type*} (f : α → List β) (hf : ∀ x, 1 ≤ (f x).length)
    (l : List α) : l.length ≤ (l.flatMap f).length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := hf a
    omega

private lemma tribWord_head (k : ℕ) : ∃ t, tribWord k = 0 :: t := by
  induction k with
  | zero => exact ⟨[], rfl⟩
  | succ k ih =>
    rcases ih with ⟨t, ht⟩
    refine ⟨1 :: t.flatMap tribStep, ?_⟩
    simp [tribWord, ht, tribStep]

private lemma tribWord_prefix_succ (k : ℕ) : tribWord k <+: tribWord (k + 1) := by
  induction k with
  | zero => exact ⟨[1], rfl⟩
  | succ k ih => exact isPrefix_flatMap tribStep ih

private lemma tribWord_prefix_le {k m : ℕ} (h : k ≤ m) : tribWord k <+: tribWord m := by
  induction h with
  | refl => exact List.prefix_rfl
  | step _ ih => exact ih.trans (tribWord_prefix_succ _)

private lemma tribWord_len_ge (k : ℕ) : k + 1 ≤ (tribWord k).length := by
  induction k with
  | zero => simp [tribWord]
  | succ k ih =>
    rcases tribWord_head k with ⟨t, ht⟩
    have hge := flatMap_len_ge tribStep tribStep_len_pos t
    have hlen : (tribWord k).length = t.length + 1 := by simp [ht]
    simp only [tribWord, ht, List.flatMap_cons, List.length_append]
    have h0 : (tribStep 0).length = 2 := rfl
    omega

private lemma prefix_getD_eq {α : Type*} (d : α) {l₁ l₂ : List α} (h : l₁ <+: l₂)
    {i : ℕ} (hi : i < l₁.length) : l₁.getD i d = l₂.getD i d := by
  rcases h with ⟨t, rfl⟩
  simp [List.getD, List.getElem?_append_left hi]

private lemma trib_eq_getD_of_lt {i k : ℕ} (hi : i < (tribWord k).length) :
    trib i = (tribWord k).getD i 0 := by
  unfold trib
  have hi2 : i < (tribWord i).length := tribWord_len_ge i
  have h1 := prefix_getD_eq 0 (tribWord_prefix_le (le_max_left i k)) hi2
  have h2 := prefix_getD_eq 0 (tribWord_prefix_le (le_max_right i k)) hi
  exact h1.trans h2.symm

private lemma tribPref_eq_take {N k : ℕ} (hN : N ≤ (tribWord k).length) :
    tribPref N = (tribWord k).take N := by
  apply List.ext_getElem
  · simp [tribPref, List.length_take, hN]
  · intro i hi1 hi2
    have hiN : i < N := by simpa [tribPref] using hi1
    have hik : i < (tribWord k).length := lt_of_lt_of_le hiN hN
    simp only [tribPref, List.getElem_map, List.getElem_range, List.getElem_take]
    have hgd := trib_eq_getD_of_lt hik
    simpa [List.getD, hik] using hgd

private lemma list_flatMap_congr_left {α β : Type*} {l : List α} {f g : α → List β}
    (h : ∀ x ∈ l, f x = g x) : l.flatMap f = l.flatMap g := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [List.flatMap_cons]
    rw [h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem a hx))]

private lemma tribPref_prefix_tribWord {N k : ℕ} (hN : N ≤ (tribWord k).length) :
    tribPref N <+: tribWord k := by
  rw [tribPref_eq_take hN]
  exact List.take_prefix N (tribWord k)

private lemma tau'_comp_tribStep_single (x : Fin 3) :
    0 :: (tribStep x).flatMap tau' = (tribStep x).flatMap tribStep ++ [0] := by
  fin_cases x <;> rfl

private lemma tau'_comm_tribStep (w : List (Fin 3)) :
    0 :: (w.flatMap tribStep).flatMap tau' = (w.flatMap tribStep).flatMap tribStep ++ [0] := by
  induction w with
  | nil => rfl
  | cons x t ih =>
    simp only [List.flatMap_cons, List.flatMap_append]
    have hx := tau'_comp_tribStep_single x
    have hcons : 0 :: ((tribStep x).flatMap tau' ++ (t.flatMap tribStep).flatMap tau') =
        (0 :: (tribStep x).flatMap tau') ++ (t.flatMap tribStep).flatMap tau' := rfl
    rw [hcons, hx, List.append_assoc]
    have hstep : [0] ++ (t.flatMap tribStep).flatMap tau' =
        0 :: (t.flatMap tribStep).flatMap tau' := rfl
    rw [hstep, ih]
    simp [List.append_assoc]

private lemma prefix_append_singleton_of_le {α : Type*} {p l : List α} {a : α}
    (hp : p <+: l ++ [a]) (hlen : p.length ≤ l.length) : p <+: l := by
  rcases hp with ⟨t, ht⟩
  have htake := congrArg (List.take p.length) ht
  have hp1 : List.take p.length (p ++ t) = p := by simp
  have hp2 : List.take p.length (l ++ [a]) = l.take p.length := by
    rw [List.take_append_of_le_length hlen]
  rw [hp1, hp2] at htake
  rw [htake]
  exact List.take_prefix p.length l

private lemma tau'_len_pos (x : Fin 3) : 1 ≤ (tau' x).length := by
  fin_cases x <;> decide

private lemma prefix_eq_take {α : Type*} {p l : List α} (h : p <+: l) :
    p = l.take p.length := by
  rcases h with ⟨t, rfl⟩
  simp

private lemma thPref_tau'_eq (N : ℕ) :
    (thPref (N + 1)).flatMap tau' = tribPref ((thPref (N + 1)).flatMap tau').length ∧
      (1 ≤ N → N + 2 ≤ ((thPref (N + 1)).flatMap tau').length) := by
  have hN1 : N + 1 ≤ (tribWord (N + 1)).length := by
    have := tribWord_len_ge (N + 1)
    omega
  have hNlt : N < (tribWord (N + 1)).length := by omega
  have hpref : tribPref N <+: tribWord (N + 1) := tribPref_prefix_tribWord (le_of_lt hNlt)
  rcases hpref with ⟨rest, hrest⟩
  have hrest_ne : rest ≠ [] := by
    intro hr
    rw [hr, List.append_nil] at hrest
    have hlen : (tribPref N).length = N := by simp [tribPref]
    have hlen_eq := congrArg List.length hrest
    omega
  have hrest_len : 1 ≤ (rest.flatMap tau').length := by
    have h1 := flatMap_len_ge tau' tau'_len_pos rest
    have h2 : 1 ≤ rest.length := List.length_pos_of_ne_nil hrest_ne
    omega
  have hw2 : (thPref (N + 1)).flatMap tau' ++ rest.flatMap tau' = tribWord (N + 2) ++ [0] := by
    rw [thPref_succ, List.flatMap_cons]
    have h0 : tau' 2 = [0] := rfl
    rw [h0, List.singleton_append, List.cons_append, ← List.flatMap_append, hrest]
    have hw2_def : tribWord (N + 2) = (tribWord (N + 1)).flatMap tribStep := rfl
    have hw1_def : tribWord (N + 1) = (tribWord N).flatMap tribStep := rfl
    rw [hw2_def, hw1_def]
    exact tau'_comm_tribStep (tribWord N)
  have hsub : (thPref (N + 1)).flatMap tau' <+: tribWord (N + 2) ++ [0] := ⟨rest.flatMap tau', hw2⟩
  have htot := congrArg List.length hw2
  simp only [List.length_append, List.length_singleton] at htot
  have hle : ((thPref (N + 1)).flatMap tau').length ≤ (tribWord (N + 2)).length := by omega
  have hpref2 : (thPref (N + 1)).flatMap tau' <+: tribWord (N + 2) :=
    prefix_append_singleton_of_le hsub hle
  have htake := tribPref_eq_take hle
  have heq : (thPref (N + 1)).flatMap tau' =
      tribPref ((thPref (N + 1)).flatMap tau').length := by
    rw [htake]
    exact prefix_eq_take hpref2
  refine ⟨heq, fun h1 => ?_⟩
  have hbase : ((thPref (N + 1)).flatMap tau').length =
      ((tribPref N).flatMap tau').length + 1 := by
    simp [thPref_succ, tau']
  have ht0 : trib 0 = 0 := rfl
  have hdecomp : tribPref N = 0 :: (List.range (N - 1)).map (fun j => trib (j + 1)) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
    simp [tribPref, List.range_succ_eq_map, ht0, Function.comp_def]
  rw [hbase, hdecomp, List.flatMap_cons]
  have h0len : (tau' 0).length = 2 := rfl
  have hmaplen := flatMap_len_ge tau' tau'_len_pos ((List.range (N - 1)).map (fun j => trib (j + 1)))
  simp only [List.length_append, List.length_map, List.length_range] at h0len hmaplen ⊢
  omega

private lemma tau''_eq_flatMap (x : Fin 3) : tau'' x = (tau' x).flatMap tribStep := by
  fin_cases x <;> rfl

private lemma flatMap_tau'' (l : List (Fin 3)) :
    l.flatMap tau'' = (l.flatMap tau').flatMap tribStep := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [tau''_eq_flatMap, List.flatMap_append, ih]

private lemma tau''_len_ge2 (x : Fin 3) : 2 ≤ (tau'' x).length := by
  fin_cases x <;> decide

private lemma flatMap_tau''_len (l : List (Fin 3)) : 2 * l.length ≤ (l.flatMap tau'').length := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := tau''_len_ge2 a
    omega

private lemma thPref_tau''_eq (N : ℕ) :
    (thPref (N + 1)).flatMap tau'' = tribPref ((thPref (N + 1)).flatMap tau'').length ∧
      2 * (N + 1) ≤ ((thPref (N + 1)).flatMap tau'').length := by
  have h1 := (thPref_tau'_eq N).1
  set L := ((thPref (N + 1)).flatMap tau').length
  have hle : L ≤ (tribWord (N + 2)).length := by
    have hlt : N < (tribWord (N + 1)).length := by
      have := tribWord_len_ge (N + 1); omega
    have hp : thPref (N + 1) <+: 2 :: tribWord (N + 1) := by
      rw [thPref_succ]
      exact List.cons_prefix_cons.mpr ⟨rfl, tribPref_prefix_tribWord (le_of_lt hlt)⟩
    have htot : ((2 :: tribWord (N + 1)).flatMap tau').length = (tribWord (N + 2)).length + 1 := by
      have := congrArg List.length (tau'_comm_tribStep (tribWord N))
      simpa [tribWord, tau'] using this
    have hne : (thPref (N + 1)) ≠ 2 :: tribWord (N + 1) := by
      intro heq
      have := congrArg List.length heq
      simp [thPref] at this
      omega
    rcases hp with ⟨rest, hrest⟩
    have hrest_ne : rest ≠ [] := by
      intro hr
      rw [hr, List.append_nil] at hrest
      exact hne hrest
    have hrest_pos : 1 ≤ (rest.flatMap tau').length :=
      Nat.le_trans (List.length_pos_of_ne_nil hrest_ne) (flatMap_len_ge tau' tau'_len_pos rest)
    have hsum : L + (rest.flatMap tau').length = (tribWord (N + 2)).length + 1 := by
      have := congrArg List.length (congrArg (List.flatMap tau') hrest)
      simp only [List.flatMap_append, List.length_append] at this
      omega
    omega
  have hpref : (thPref (N + 1)).flatMap tau'' <+: tribWord (N + 3) := by
    rw [flatMap_tau'', h1]
    have hp : tribPref L <+: tribWord (N + 2) := tribPref_prefix_tribWord hle
    exact isPrefix_flatMap tribStep hp
  have hlen3 : ((thPref (N + 1)).flatMap tau'').length ≤ (tribWord (N + 3)).length := hpref.length_le
  have heq : (thPref (N + 1)).flatMap tau'' =
      tribPref ((thPref (N + 1)).flatMap tau'').length := by
    rw [tribPref_eq_take hlen3]
    exact prefix_eq_take hpref
  refine ⟨heq, ?_⟩
  have hlen := flatMap_tau''_len (thPref (N + 1))
  simpa [thPref] using hlen

private lemma delta_eq_tau''_mVal (x : Fin 3) : delta x = (tau'' x).map mVal := by
  fin_cases x <;> rfl

private lemma delta_prefix_eq_mVal (N : ℕ) :
    [1, 2] ++ ((List.range N).map trib).flatMap delta =
      ((thPref (N + 1)).flatMap tau'').map mVal := by
  rw [thPref_succ, List.flatMap_cons, List.map_append]
  have h0 : (tau'' 2).map mVal = [1, 2] := rfl
  rw [h0]
  congr 1
  simp only [tribPref, List.map_flatMap]
  induction (List.range N).map trib with
  | nil => rfl
  | cons a t ih => simp [List.flatMap_cons, delta_eq_tau''_mVal, ih]

private structure CompPair (A B : ℕ → ℕ) : Prop where
  A0 : A 0 = 0
  B0 : B 0 = 0
  strictMonoA : StrictMono A
  strictMonoB : StrictMono B
  disj : ∀ i j, 1 ≤ i → 1 ≤ j → A i ≠ B j
  cover : ∀ m, 0 < m → (∃ i, 1 ≤ i ∧ A i = m) ∨ (∃ j, 1 ≤ j ∧ B j = m)
  gapB : ∀ k, B k + 2 ≤ B (k + 1)

private lemma CompPair.B_ge_two_mul {A B : ℕ → ℕ} (h : CompPair A B) (r : ℕ) :
    2 * r ≤ B r := by
  induction r with
  | zero => simp [h.B0]
  | succ r ih =>
    have := h.gapB r
    omega

private lemma CompPair.A_eq_of_lt_B1 {A B : ℕ → ℕ} (h : CompPair A B) :
    ∀ j, j ≤ B 1 - 1 → A j = j := by
  intro j hj
  induction j with
  | zero => exact h.A0
  | succ j ih =>
    have hB1 : 2 ≤ B 1 := by simpa using h.B_ge_two_mul 1
    have hj1 : j ≤ B 1 - 1 := by omega
    have hAj := ih hj1
    have hlt1 : A j < A (j + 1) := h.strictMonoA (Nat.lt_succ_self j)
    have hjpos : 0 < j + 1 := Nat.succ_pos j
    have hmem : (∃ i, 1 ≤ i ∧ A i = j + 1) ∨ (∃ k, 1 ≤ k ∧ B k = j + 1) := h.cover (j + 1) hjpos
    rcases hmem with ⟨i, _, hi⟩ | ⟨k, hk, hk_eq⟩
    · have hlti : j < i := h.strictMonoA.lt_iff_lt.mp (by omega)
      have hleA : A (j + 1) ≤ A i := h.strictMonoA.monotone hlti
      omega
    · have hleB : B 1 ≤ B k := h.strictMonoB.monotone hk
      omega

private lemma CompPair.A_B1 {A B : ℕ → ℕ} (h : CompPair A B) : A (B 1) = B 1 + 1 := by
  have hB1 : 2 ≤ B 1 := by simpa using h.B_ge_two_mul 1
  have hprev : A (B 1 - 1) = B 1 - 1 := h.A_eq_of_lt_B1 (B 1 - 1) (le_refl _)
  have hlt : B 1 - 1 < A (B 1) := by
    rw [← hprev]
    exact h.strictMonoA (by omega)
  have hne : A (B 1) ≠ B 1 := h.disj (B 1) 1 (by omega) (le_refl 1)
  have hcov := h.cover (B 1 + 1) (by omega)
  rcases hcov with ⟨i, _, hi⟩ | ⟨k, hk, hk_eq⟩
  · have hlti : B 1 - 1 < i := h.strictMonoA.lt_iff_lt.mp (by omega)
    have hleA : A (B 1) ≤ A i := h.strictMonoA.monotone (by omega)
    omega
  · have hB2 : B 1 + 2 ≤ B 2 := h.gapB 1
    rcases Nat.lt_trichotomy k 1 with hklt | rfl | hkgt
    · omega
    · omega
    · have hle : B 2 ≤ B k := h.strictMonoB.monotone hkgt
      omega

private lemma CompPair.interval {A B : ℕ → ℕ} (h : CompPair A B) (r : ℕ) (hr : 1 ≤ r) :
    A (B r + 1 - r) = B r + 1 ∧
      ∀ j, j ≤ B (r + 1) - B r - 2 → A (B r + 1 - r + j) = B r + 1 + j := by
  induction r, hr using Nat.le_induction with
  | base =>
    have hB1 : 2 ≤ B 1 := by simpa using h.B_ge_two_mul 1
    have hbase : A (B 1 + 1 - 1) = B 1 + 1 := by
      simpa using h.A_B1
    refine ⟨hbase, fun j hj => ?_⟩
    induction j with
    | zero => simpa using hbase
    | succ j ih =>
      have hgap1 : B 1 + 2 ≤ B (1 + 1) := h.gapB 1
      have hj' : j ≤ B (1 + 1) - B 1 - 2 := by omega
      have hAj := ih hj'
      have hlt : A (B 1 + 1 - 1 + j) < A (B 1 + 1 - 1 + (j + 1)) := h.strictMonoA (by omega)
      have hcov := h.cover (B 1 + 1 + (j + 1)) (by omega)
      rcases hcov with ⟨i, _, hi⟩ | ⟨k, hk, hk_eq⟩
      · have hlti : B 1 + 1 - 1 + j < i := h.strictMonoA.lt_iff_lt.mp (by omega)
        have hleA : A (B 1 + 1 - 1 + (j + 1)) ≤ A i := h.strictMonoA.monotone hlti
        omega
      · rcases le_or_gt k 1 with hkle | hkgt
        · have : k = 1 := by omega
          subst this
          omega
        · have hB2 : B (1 + 1) ≤ B k := h.strictMonoB.monotone hkgt
          omega
  | succ r hr ih =>
    rcases ih with ⟨hAr, hstep⟩
    have hBr : 2 * r ≤ B r := h.B_ge_two_mul r
    have hgapr : B r + 2 ≤ B (r + 1) := h.gapB r
    have hgapr1 : B (r + 1) + 2 ≤ B (r + 1 + 1) := h.gapB (r + 1)
    have hind : B r + 1 - r + (B (r + 1) - B r - 2) + 1 = B (r + 1) + 1 - (r + 1) := by omega
    have hprev := hstep (B (r + 1) - B r - 2) (le_refl _)
    have hprev_eq : B r + 1 + (B (r + 1) - B r - 2) = B (r + 1) - 1 := by omega
    rw [hprev_eq] at hprev
    have hlt_prev : B (r + 1) - 1 < A (B (r + 1) + 1 - (r + 1)) := by
      have : B r + 1 - r + (B (r + 1) - B r - 2) < B (r + 1) + 1 - (r + 1) := by omega
      have := h.strictMonoA this
      omega
    have hne : A (B (r + 1) + 1 - (r + 1)) ≠ B (r + 1) :=
      h.disj _ (r + 1) (by omega) (by omega)
    have hcov := h.cover (B (r + 1) + 1) (by omega)
    have hbase : A (B (r + 1) + 1 - (r + 1)) = B (r + 1) + 1 := by
      rcases hcov with ⟨i, _, hi⟩ | ⟨k, hk, hk_eq⟩
      · have hlti : B r + 1 - r + (B (r + 1) - B r - 2) < i := h.strictMonoA.lt_iff_lt.mp (by omega)
        have hleA : A (B (r + 1) + 1 - (r + 1)) ≤ A i := h.strictMonoA.monotone (by omega)
        omega
      · rcases le_or_gt k (r + 1) with hkle | hkgt
        · have hleB : B k ≤ B (r + 1) := h.strictMonoB.monotone hkle
          omega
        · have hleB : B (r + 1 + 1) ≤ B k := h.strictMonoB.monotone hkgt
          omega
    refine ⟨hbase, fun j hj => ?_⟩
    induction j with
    | zero => simpa using hbase
    | succ j ihj =>
      have hj' : j ≤ B (r + 1 + 1) - B (r + 1) - 2 := by omega
      have hAj := ihj hj'
      have hlt : A (B (r + 1) + 1 - (r + 1) + j) < A (B (r + 1) + 1 - (r + 1) + (j + 1)) :=
        h.strictMonoA (by omega)
      have hcov' := h.cover (B (r + 1) + 1 + (j + 1)) (by omega)
      rcases hcov' with ⟨i, _, hi⟩ | ⟨k, hk, hk_eq⟩
      · have hlti : B (r + 1) + 1 - (r + 1) + j < i := h.strictMonoA.lt_iff_lt.mp (by omega)
        have hleA : A (B (r + 1) + 1 - (r + 1) + (j + 1)) ≤ A i := h.strictMonoA.monotone hlti
        omega
      · rcases le_or_gt k (r + 1) with hkle | hkgt
        · have hleB : B k ≤ B (r + 1) := h.strictMonoB.monotone hkle
          omega
        · have hleB : B (r + 1 + 1) ≤ B k := h.strictMonoB.monotone hkgt
          omega

private lemma diffSlice_const_add {A : ℕ → ℕ} (base len : ℕ)
    (hstep : ∀ j, j ≤ len → A (base + j) = A base + j) :
    ((List.range len).map fun j => A (base + j + 1) - A (base + j)) = List.replicate len 1 := by
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.replicate_succ']
    have hih := ih (fun j hj => hstep j (Nat.le_succ_of_le hj))
    rw [hih]
    have h1 := hstep len (Nat.le_succ len)
    have h2 := hstep (len + 1) (le_refl _)
    rw [← Nat.add_assoc] at h2
    have hdiff : A (base + len + 1) - A (base + len) = 1 := by omega
    rw [hdiff]

private lemma map_range_shift {α : Type*} (f : ℕ → α) (a b : ℕ) :
    (List.range (a + b)).map f =
      (List.range a).map f ++ (List.range b).map (fun j => f (a + j)) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [← Nat.add_assoc, List.range_succ, List.map_append, List.map_singleton,
      List.range_succ, List.map_append, List.map_singleton, ih, List.append_assoc]

private lemma CompPair.diff_block {A B : ℕ → ℕ} (h : CompPair A B) (k : ℕ) :
    ((List.range (B (k + 1) - k)).map fun i => A (i + 1) - A i) =
      (List.replicate (B 1 - 1) 1 ++ [2]) ++
        ((List.range k).map (fun r => r + 1)).flatMap
          (fun r => List.replicate (B (r + 1) - B r - 2) 1 ++ [2]) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Nat.sub_zero, List.range_zero, List.map_nil, List.flatMap_nil,
      List.append_nil]
    have hB1 : 2 ≤ B 1 := by simpa using h.B_ge_two_mul 1
    have hsplit : B 1 = (B 1 - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [map_range_shift, List.range_one, List.map_singleton]
    have hconst := diffSlice_const_add (A := A) 0 (B 1 - 1) (fun j hj => by
      have hAj := h.A_eq_of_lt_B1 j hj
      have hA0 := h.A0
      simp only [Nat.zero_add]
      omega)
    simp only [Nat.zero_add] at hconst
    rw [hconst]
    have hAprev := h.A_eq_of_lt_B1 (B 1 - 1) (le_refl _)
    have hAB1 := h.A_B1
    have hlast : A ((B 1 - 1) + 1) - A (B 1 - 1) = 2 := by
      have h1 : (B 1 - 1) + 1 = B 1 := by omega
      rw [h1, hAB1, hAprev]
      omega
    simp only [Nat.add_zero]
    rw [hlast]
  | succ k ih =>
    have hBk1 : 2 * (k + 1) ≤ B (k + 1) := h.B_ge_two_mul (k + 1)
    have hgap : B (k + 1) + 2 ≤ B (k + 2) := h.gapB (k + 1)
    have hk_le : k + 1 ≤ B (k + 1) := by omega
    have hsplit_idx : B (k + 2) - (k + 1) =
        (B (k + 1) - k) + ((B (k + 2) - B (k + 1) - 2) + 1) := by omega
    have hdiff_split : ((List.range (B (k + 2) - (k + 1))).map fun i => A (i + 1) - A i) =
        ((List.range (B (k + 1) - k)).map fun i => A (i + 1) - A i) ++
          ((List.range ((B (k + 2) - B (k + 1) - 2) + 1)).map
            fun j => A (B (k + 1) - k + j + 1) - A (B (k + 1) - k + j)) := by
      conv_lhs => rw [hsplit_idx]
      rw [map_range_shift]
    rw [hdiff_split, ih]
    conv_rhs =>
      rw [List.range_succ, List.map_append, List.map_singleton,
        List.flatMap_append, List.flatMap_singleton, ← List.append_assoc]
    congr 1
    rcases h.interval (k + 1) (by omega) with ⟨hstart, hsteps⟩
    have hid : B (k + 1) + 1 - (k + 1) = B (k + 1) - k := by omega
    rw [hid] at hstart hsteps
    rw [List.range_succ, List.map_append, List.map_singleton]
    have hconst := diffSlice_const_add (A := A) (B (k + 1) - k) (B (k + 2) - B (k + 1) - 2)
      (fun j hj => by rw [hsteps j hj, hstart])
    rw [hconst]
    congr 1
    have hprev := hsteps (B (k + 2) - B (k + 1) - 2) (le_refl _)
    have hnext := (h.interval (k + 2) (by omega)).1
    have hid2 : B (k + 2) + 1 - (k + 2) = B (k + 1) - k + (B (k + 2) - B (k + 1) - 2) + 1 := by
      omega
    have hlast : A (B (k + 1) - k + (B (k + 2) - B (k + 1) - 2) + 1) -
        A (B (k + 1) - k + (B (k + 2) - B (k + 1) - 2)) = 2 := by
      rw [← hid2, hnext, hprev]
      omega
    rw [hlast]

private def X0 (X : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else X n

private def Mseq (X Y : ℕ → ℕ) (n : ℕ) : ℕ :=
  if n = 0 then 0 else Y n - X n

private def Pseq (X Y : ℕ → ℕ) (n : ℕ) : ℕ :=
  X0 X n + Y n

private lemma X_pos_of_greedy {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) {n : ℕ} (hn : 1 ≤ n) :
    0 < X n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · have hX1 := h.2.1; omega
  · exact ((h.2.2.2 n h2).1.1).1

private lemma X_lt_Y_of_greedy {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) {n : ℕ} (hn : 1 ≤ n) :
    X n < Y n := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h2
  · have hX1 := h.2.1; have hY1 := h.2.2.1; omega
  · exact ((h.2.2.2 n h2).2.1).1

private lemma X0_strictMono {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : StrictMono (X0 X) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 1 ≤ b := hab
    have hb0 : b ≠ 0 := Nat.ne_of_gt hab
    have hXbpos := X_pos_of_greedy h hb
    simp [X0, hb0, hXbpos]
  · have hb : 2 ≤ b := by omega
    simp only [X0, Nat.ne_of_gt ha, Nat.ne_of_gt (by omega : 0 < b), ↓reduceIte]
    have hXb := (h.2.2.2 b hb).1
    have hXnot : ¬ Used X Y b (X b) := hXb.1.2
    rcases Nat.eq_or_lt_of_le ha with rfl | ha2
    · have hne : X b ≠ X 1 := fun heq => hXnot (Or.inr ⟨1, le_refl 1, hb, Or.inl heq⟩)
      have hpos : 0 < X b := hXb.1.1
      have hX1 : X 1 = 1 := h.2.1
      have ha_eq : X (Nat.succ 0) = 1 := hX1
      omega
    · have hXa := (h.2.2.2 a ha2).1
      have hle : X a ≤ X b := by
        by_contra hlt
        have hblt : X b < X a := Nat.lt_of_not_le hlt
        have huseda : Used X Y a (X b) := by
          by_contra hnua
          exact Nat.not_lt.mpr (hXa.2 ⟨hXb.1.1, hnua⟩) hblt
        rcases huseda with h0 | ⟨k, hk1, hka, hkxy⟩
        · exact hXnot (Or.inl h0)
        · exact hXnot (Or.inr ⟨k, hk1, lt_trans hka hab, hkxy⟩)
      have hne : X b ≠ X a := fun heq => hXnot (Or.inr ⟨a, ha, hab, Or.inl heq⟩)
      omega

private lemma X0_ne_Y {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ i j, 1 ≤ i → 1 ≤ j → X0 X i ≠ Y j := by
  intro i j hi hj
  simp only [X0, Nat.ne_of_gt hi, ↓reduceIte]
  rcases Nat.lt_or_ge j i with hji | hij
  · have hi2 : 2 ≤ i := by omega
    have hXnot := ((h.2.2.2 i hi2).1.1).2
    exact fun heq => hXnot (Or.inr ⟨j, hj, hji, Or.inr heq⟩)
  · have hXiXj : X i ≤ X j := by
      have hmono := (X0_strictMono h).monotone hij
      simpa [X0, Nat.ne_of_gt hi, Nat.ne_of_gt hj] using hmono
    have hlt := X_lt_Y_of_greedy h hj
    omega

private lemma M_isLeast {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ n, 1 ≤ n →
      IsLeast {d | 0 < d ∧ ∀ k, 1 ≤ k → k < n → d ≠ Mseq X Y k ∧ d ≠ Pseq X Y k}
        (Mseq X Y n) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases Nat.eq_or_lt_of_le hn with rfl | hn2
    · refine ⟨⟨by simp [Mseq, h.2.1, h.2.2.1], fun k hk1 hklt => by omega⟩, fun d hd => ?_⟩
      simp only [Mseq, h.2.1, h.2.2.1]
      exact hd.1
    · set S : Set ℕ :=
        {d | 0 < d ∧ ∀ k, 1 ≤ k → k < n → d ≠ Mseq X Y k ∧ d ≠ Pseq X Y k}
      have hSne : S.Nonempty := by
        let bound := 1 + (Finset.range n).sup (fun k => Mseq X Y k + Pseq X Y k)
        refine ⟨bound, by dsimp [bound]; omega, fun k _ hkn => ?_⟩
        have hle : Mseq X Y k + Pseq X Y k ≤ (Finset.range n).sup (fun k => Mseq X Y k + Pseq X Y k) :=
          Finset.le_sup (f := fun k => Mseq X Y k + Pseq X Y k) (Finset.mem_range.mpr hkn)
        omega
      let d0 := sInf S
      have hd0 : IsLeast S d0 := ⟨Nat.sInf_mem hSne, fun _ hx => Nat.sInf_le hx⟩
      have hd0_pos : 0 < d0 := hd0.1.1
      have hMk_lt : ∀ k, 1 ≤ k → k < n → Mseq X Y k < d0 := by
        intro k hk1 hkn
        have hk_least := ih k hkn hk1
        have hle : Mseq X Y k ≤ d0 := by
          apply hk_least.2
          refine ⟨hd0_pos, fun j hj1 hjk => ?_⟩
          exact hd0.1.2 j hj1 (lt_trans hjk hkn)
        have hne := (hd0.1.2 k hk1 hkn).1
        omega
      let y0 := X n + d0
      have hy0_lt : X n < y0 := by omega
      have hX_mono := X0_strictMono h
      have hy0_not_used : ¬ Used X Y n y0 := by
        intro hu
        rcases hu with h0 | ⟨k, hk1, hkn, hkxy⟩
        · have hXpos := X_pos_of_greedy h hn
          have hY0 := h.1
          omega
        · rcases hkxy with hxy | hxy
          · have hXkXn : X k < X n := by
              simpa [X0, Nat.ne_of_gt hk1, Nat.ne_of_gt hn] using hX_mono hkn
            omega
          · have hXkXn : X k < X n := by
              simpa [X0, Nat.ne_of_gt hk1, Nat.ne_of_gt hn] using hX_mono hkn
            have hMk := hMk_lt k hk1 hkn
            have hXleY : X k ≤ Y k := Nat.le_of_lt (X_lt_Y_of_greedy h hk1)
            simp only [Mseq, Nat.ne_of_gt hk1, ↓reduceIte] at hMk
            omega
      have hy0_not_forb : ¬ Forbidden X Y n (y0 - X n) := by
        intro hf
        rcases hf with ⟨k, hk1, hkn, hd⟩
        have heq : y0 - X n = d0 := by omega
        rw [heq] at hd
        have hne := hd0.1.2 k hk1 hkn
        simp only [Mseq, Pseq, X0, Nat.ne_of_gt hk1, ↓reduceIte] at hne
        omega
      have hYn_least := (h.2.2.2 n hn2).2
      have hYn_eq : Y n = y0 := by
        refine hYn_least.unique ⟨⟨hy0_lt, hy0_not_used, hy0_not_forb⟩, fun y hy => ?_⟩
        have hylt : X n < y := hy.1
        have hy_S : y - X n ∈ S := by
          refine ⟨by omega, fun k hk1 hkn => ?_⟩
          have hnf := hy.2.2
          constructor <;> intro heq <;> apply hnf <;> refine ⟨k, hk1, hkn, ?_⟩
          · left; simpa [Mseq, Nat.ne_of_gt hk1] using heq
          · right; simpa [Pseq, X0, Nat.ne_of_gt hk1, Nat.add_comm] using heq
        have hle := hd0.2 hy_S
        omega
      have hMn_eq : Mseq X Y n = d0 := by
        simp only [Mseq, Nat.ne_of_gt hn, ↓reduceIte, hYn_eq]
        omega
      rwa [hMn_eq]

private lemma M_strictMono {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : StrictMono (Mseq X Y) := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hb : 1 ≤ b := hab
    have hMpos : 0 < Mseq X Y b := (M_isLeast h b hb).1.1
    simpa [Mseq] using hMpos
  · have hb_least := (M_isLeast h b (by omega)).1
    have ha_least := M_isLeast h a ha
    have hle : Mseq X Y a ≤ Mseq X Y b := by
      apply ha_least.2
      refine ⟨hb_least.1, fun k hk1 hka => ?_⟩
      exact hb_least.2 k hk1 (lt_trans hka hab)
    have hne : Mseq X Y b ≠ Mseq X Y a := (hb_least.2 a ha hab).1
    omega

private lemma M_ne_P {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ i j, 1 ≤ i → 1 ≤ j → Mseq X Y i ≠ Pseq X Y j := by
  intro i j hi hj
  rcases Nat.lt_or_ge j i with hji | hij
  · exact ((M_isLeast h i hi).1.2 j hj hji).2
  · have hMiMj : Mseq X Y i ≤ Mseq X Y j := (M_strictMono h).monotone hij
    have hXj : 0 < X j := X_pos_of_greedy h hj
    have hXleY : X j ≤ Y j := Nat.le_of_lt (X_lt_Y_of_greedy h hj)
    simp only [Mseq, Pseq, X0, Nat.ne_of_gt hj, ↓reduceIte] at hMiMj ⊢
    omega

private lemma Y_strictMono {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : StrictMono Y := by
  intro a b hab
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · have hY0 : Y 0 = 0 := h.1
    have hX := X_pos_of_greedy h hab
    have hXY := X_lt_Y_of_greedy h hab
    omega
  · have hb : 1 ≤ b := by omega
    have ha0 : a ≠ 0 := Nat.ne_of_gt ha
    have hb0 : b ≠ 0 := by omega
    have hXlt : X0 X a < X0 X b := X0_strictMono h hab
    have hMlt : Mseq X Y a < Mseq X Y b := M_strictMono h hab
    have hXaY := Nat.le_of_lt (X_lt_Y_of_greedy h ha)
    have hXbY := Nat.le_of_lt (X_lt_Y_of_greedy h hb)
    simp only [X0, Mseq, ha0, hb0, ↓reduceIte] at hXlt hMlt
    omega

private lemma P_strictMono {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : StrictMono (Pseq X Y) := by
  intro a b hab
  have h1 := X0_strictMono h hab
  have h2 := Y_strictMono h hab
  simp only [Pseq]
  omega

private lemma Y_gap {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) (k : ℕ) :
    Y k + 2 ≤ Y (k + 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [Nat.zero_add]
    have hY0 := h.1; have hY1 := h.2.2.1; omega
  · have hXlt : X0 X k < X0 X (k + 1) := X0_strictMono h (Nat.lt_add_one k)
    have hMlt : Mseq X Y k < Mseq X Y (k + 1) := M_strictMono h (Nat.lt_add_one k)
    have hXkY := Nat.le_of_lt (X_lt_Y_of_greedy h hk)
    have hXk1Y := Nat.le_of_lt (X_lt_Y_of_greedy h (Nat.succ_pos k))
    simp only [X0, Mseq, Nat.ne_of_gt hk, Nat.succ_ne_zero, ↓reduceIte] at hXlt hMlt
    omega

private lemma P_gap {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) (k : ℕ) :
    Pseq X Y k + 2 ≤ Pseq X Y (k + 1) := by
  have hX := X0_strictMono h (Nat.lt_add_one k)
  have hY := Y_gap h k
  simp only [Pseq]
  omega

private lemma X0_Y_cover {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ m, 0 < m → (∃ i, 1 ≤ i ∧ X0 X i = m) ∨ (∃ j, 1 ≤ j ∧ Y j = m) := by
  intro m hm
  have hmono : ∀ n, n ≤ X0 X n := (X0_strictMono h).id_le
  have hlt : m < X0 X (m + 1) := lt_of_lt_of_le (Nat.lt_succ_self m) (hmono (m + 1))
  have hleast := (h.2.2.2 (m + 1) (by omega)).1
  have hused : Used X Y (m + 1) m := by
    by_contra hnu
    have : X0 X (m + 1) ≤ m := by
      simpa [X0] using hleast.2 ⟨hm, hnu⟩
    omega
  rcases hused with h0 | ⟨k, hk1, _, hkxy⟩
  · have hY0 := h.1; omega
  · rcases hkxy with rfl | rfl
    · exact Or.inl ⟨k, hk1, by simp [X0, Nat.ne_of_gt hk1]⟩
    · exact Or.inr ⟨k, hk1, rfl⟩

private lemma M_P_cover {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ m, 0 < m → (∃ i, 1 ≤ i ∧ Mseq X Y i = m) ∨ (∃ j, 1 ≤ j ∧ Pseq X Y j = m) := by
  intro m hm
  have hmono : ∀ n, n ≤ Mseq X Y n := (M_strictMono h).id_le
  have hlt : m < Mseq X Y (m + 1) := lt_of_lt_of_le (Nat.lt_succ_self m) (hmono (m + 1))
  have hleast := M_isLeast h (m + 1) (by omega)
  have hforb : ¬ ∀ k, 1 ≤ k → k < m + 1 → m ≠ Mseq X Y k ∧ m ≠ Pseq X Y k := by
    intro hall
    exact Nat.not_lt.mpr (hleast.2 ⟨hm, hall⟩) hlt
  push Not at hforb
  rcases hforb with ⟨k, hk1, _, hne⟩
  by_cases hMk : m = Mseq X Y k
  · exact Or.inl ⟨k, hk1, hMk.symm⟩
  · exact Or.inr ⟨k, hk1, (hne hMk).symm⟩

private lemma compPair_XY {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : CompPair (X0 X) Y where
  A0 := rfl
  B0 := h.1
  strictMonoA := X0_strictMono h
  strictMonoB := Y_strictMono h
  disj := X0_ne_Y h
  cover := X0_Y_cover h
  gapB := Y_gap h

private lemma compPair_MP {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) : CompPair (Mseq X Y) (Pseq X Y) where
  A0 := rfl
  B0 := by simp [Pseq, X0, h.1]
  strictMonoA := M_strictMono h
  strictMonoB := P_strictMono h
  disj := M_ne_P h
  cover := M_P_cover h
  gapB := P_gap h

private lemma tau'_map_xVal (t : Fin 3) :
    (tau' t).map xVal = List.replicate (yVal t - 2) 1 ++ [2] := by
  fin_cases t <;> rfl

private lemma tau''_map_mVal (t : Fin 3) :
    (tau'' t).map mVal = List.replicate (pVal t - 2) 1 ++ [2] := by
  fin_cases t <;> rfl

private lemma xVal_add_mVal (t : Fin 3) : xVal t + mVal t = yVal t := by
  fin_cases t <;> rfl

private lemma xVal_add_yVal (t : Fin 3) : xVal t + yVal t = pVal t := by
  fin_cases t <;> rfl

private lemma map_range_eq_thPref_idx {α : Type*} {n : ℕ} {f : ℕ → α} {g : Fin 3 → α}
    (heq : (List.range n).map f = (thPref n).map g) {k : ℕ} (hk : k < n) :
    f k = g (th k) := by
  have hget := congrArg (fun l => l[k]?) heq
  simpa [thPref, List.getElem?_range hk] using hget

private lemma list_map_take_eq {β : Type*} (f : ℕ → β) (n m : ℕ) (hnm : n ≤ m) :
    (List.range n).map f <+: (List.range m).map f := by
  rw [show m = n + (m - n) by omega, map_range_shift]
  exact ⟨_, rfl⟩

private lemma M_block_eq {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) (k : ℕ)
    (hP : ∀ r, 1 ≤ r → r ≤ k → Pseq X Y (r + 1) - Pseq X Y r = pVal (th r)) :
    ((List.range (Pseq X Y (k + 1) - k)).map fun i => Mseq X Y (i + 1) - Mseq X Y i) =
      (thPref (Pseq X Y (k + 1) - k)).map mVal ∧
      k + 1 < Pseq X Y (k + 1) - k := by
  have hcompMP := compPair_MP h
  have hblockM := hcompMP.diff_block k
  have hP1 : Pseq X Y 1 = 3 := by
    simp [Pseq, X0, h.2.1, h.2.2.1]
  have hflat_P :
      (List.replicate (Pseq X Y 1 - 1) 1 ++ [2]) ++
        ((List.range k).map (fun r => r + 1)).flatMap
          (fun r => List.replicate (Pseq X Y (r + 1) - Pseq X Y r - 2) 1 ++ [2]) =
        [mVal 2] ++ ((thPref (k + 1)).flatMap tau'').map mVal := by
    rw [hP1, thPref_succ, List.flatMap_cons, List.map_append, ← List.append_assoc]
    have hbaseM : List.replicate (3 - 1) 1 ++ [2] = [mVal 2] ++ (tau'' 2).map mVal := rfl
    rw [hbaseM]
    congr 1
    unfold tribPref
    rw [List.map_flatMap, List.flatMap_map, List.flatMap_map]
    apply list_flatMap_congr_left
    intro j hj
    rw [List.mem_range] at hj
    rw [hP (j + 1) (by omega) (by omega), tau''_map_mVal]
    rfl
  have hM_rhs :
      [mVal 2] ++ ((thPref (k + 1)).flatMap tau'').map mVal =
        (thPref (1 + ((thPref (k + 1)).flatMap tau'').length)).map mVal := by
    conv_rhs => rw [Nat.add_comm 1 _, thPref_succ, List.map_cons]
    rw [← (thPref_tau''_eq k).1]
    rfl
  have hlenM_eq : Pseq X Y (k + 1) - k = 1 + ((thPref (k + 1)).flatMap tau'').length := by
    have := congrArg List.length (hblockM.trans (hflat_P.trans hM_rhs))
    simpa [thPref] using this
  have hM_eq_list :
      ((List.range (Pseq X Y (k + 1) - k)).map fun i => Mseq X Y (i + 1) - Mseq X Y i) =
        (thPref (Pseq X Y (k + 1) - k)).map mVal := by
    rw [hblockM, hflat_P, hM_rhs, ← hlenM_eq]
  have hlen := (thPref_tau''_eq k).2
  exact ⟨hM_eq_list, by omega⟩

private lemma greedy_diff_eq_th {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) :
    ∀ k : ℕ, ∀ r ≤ k,
      Y (r + 1) - Y r = yVal (th r) ∧ Pseq X Y (r + 1) - Pseq X Y r = pVal (th r) := by
  intro k
  induction k with
  | zero =>
    intro r hr
    have hr0 : r = 0 := Nat.le_zero.mp hr
    subst hr0
    simp only [Nat.zero_add, th, yVal, pVal, Pseq, X0, Nat.one_ne_zero, ↓reduceIte]
    have hY0 := h.1
    have hX1 := h.2.1
    have hY1 := h.2.2.1
    omega
  | succ k ih =>
    have hcompXY := compPair_XY h
    have hblockX := hcompXY.diff_block k
    have hY1 : Y 1 = 2 := h.2.2.1
    have hflat_Y :
        (List.replicate (Y 1 - 1) 1 ++ [2]) ++
          ((List.range k).map (fun r => r + 1)).flatMap
            (fun r => List.replicate (Y (r + 1) - Y r - 2) 1 ++ [2]) =
          [xVal 2] ++ ((thPref (k + 1)).flatMap tau').map xVal := by
      rw [hY1, thPref_succ, List.flatMap_cons, List.map_append, ← List.append_assoc]
      have hbaseX : List.replicate (2 - 1) 1 ++ [2] = [xVal 2] ++ (tau' 2).map xVal := rfl
      rw [hbaseX]
      congr 1
      unfold tribPref
      rw [List.map_flatMap, List.flatMap_map, List.flatMap_map]
      apply list_flatMap_congr_left
      intro j hj
      rw [List.mem_range] at hj
      rw [(ih (j + 1) (by omega)).1, tau'_map_xVal]
      rfl
    have hX_rhs :
        [xVal 2] ++ ((thPref (k + 1)).flatMap tau').map xVal =
          (thPref (1 + ((thPref (k + 1)).flatMap tau').length)).map xVal := by
      conv_rhs => rw [Nat.add_comm 1 _, thPref_succ, List.map_cons]
      rw [← (thPref_tau'_eq k).1]
      rfl
    have hlenX_eq : Y (k + 1) - k = 1 + ((thPref (k + 1)).flatMap tau').length := by
      have := congrArg List.length (hblockX.trans (hflat_Y.trans hX_rhs))
      simpa [thPref] using this
    have hX_eq_list :
        ((List.range (Y (k + 1) - k)).map fun i => X0 X (i + 1) - X0 X i) =
          (thPref (Y (k + 1) - k)).map xVal := by
      rw [hblockX, hflat_Y, hX_rhs, ← hlenX_eq]
    have hk_boundX : k + 1 < Y (k + 1) - k := by
      have hYge : 2 * (k + 1) ≤ Y (k + 1) := hcompXY.B_ge_two_mul (k + 1)
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · omega
      · have hlen := (thPref_tau'_eq k).2 hkpos
        omega
    rcases M_block_eq h k (fun r _ hrk => (ih r hrk).2) with ⟨hM_eq_list, hk_boundM⟩
    have hdX : X0 X (k + 2) - X0 X (k + 1) = xVal (th (k + 1)) :=
      map_range_eq_thPref_idx hX_eq_list hk_boundX
    have hdM : Mseq X Y (k + 2) - Mseq X Y (k + 1) = mVal (th (k + 1)) :=
      map_range_eq_thPref_idx hM_eq_list hk_boundM
    have hdY : Y (k + 2) - Y (k + 1) = yVal (th (k + 1)) := by
      have hk1 : 1 ≤ k + 1 := by omega
      have hk2 : 1 ≤ k + 2 := by omega
      have hYeq1 : Y (k + 1) = X0 X (k + 1) + Mseq X Y (k + 1) := by
        have := Nat.le_of_lt (X_lt_Y_of_greedy h hk1)
        simp [X0, Mseq]; omega
      have hYeq2 : Y (k + 2) = X0 X (k + 2) + Mseq X Y (k + 2) := by
        have := Nat.le_of_lt (X_lt_Y_of_greedy h hk2)
        simp [X0, Mseq]; omega
      have hXle := Nat.le_of_lt (X0_strictMono h (by omega : k + 1 < k + 2))
      have hMle := Nat.le_of_lt (M_strictMono h (by omega : k + 1 < k + 2))
      have hval := xVal_add_mVal (th (k + 1))
      omega
    have hdP : Pseq X Y (k + 2) - Pseq X Y (k + 1) = pVal (th (k + 1)) := by
      have hP1eq : Pseq X Y (k + 1) = X0 X (k + 1) + Y (k + 1) := rfl
      have hP2eq : Pseq X Y (k + 2) = X0 X (k + 2) + Y (k + 2) := rfl
      have hXle := Nat.le_of_lt (X0_strictMono h (by omega : k + 1 < k + 2))
      have hYle := Nat.le_of_lt (Y_strictMono h (by omega : k + 1 < k + 2))
      have hval := xVal_add_yVal (th (k + 1))
      omega
    intro r hr
    rcases Nat.lt_or_eq_of_le hr with hrlt | rfl
    · exact ih r (Nat.lt_succ_iff.mp hrlt)
    · exact ⟨hdY, hdP⟩

private lemma M_diff_all {X Y : ℕ → ℕ} (h : IsGreedyPair X Y) (i : ℕ) :
    a X Y (i + 1) = mVal (trib i) := by
  have hP := fun r (_ : 1 ≤ r) (hr : r ≤ i + 1) => (greedy_diff_eq_th h (i + 1) r hr).2
  rcases M_block_eq h (i + 1) hP with ⟨hM_eq_list, hbound⟩
  have hdm : Mseq X Y (i + 2) - Mseq X Y (i + 1) = mVal (th (i + 1)) :=
    map_range_eq_thPref_idx hM_eq_list (by omega)
  simpa [a, Mseq, th] using hdm

private lemma solution_aux :
    ∀ X Y : ℕ → ℕ, IsGreedyPair X Y → ∀ N : ℕ,
      ((List.range N).map fun i => a X Y (i + 1)) <+:
        [1, 2] ++ ((List.range N).map trib).flatMap delta := by
  intro X Y h N
  have ha : ((List.range N).map fun i => a X Y (i + 1)) = (tribPref N).map mVal := by
    simp only [tribPref, List.map_map]
    apply List.map_congr_left
    intro i _
    exact M_diff_all h i
  rw [ha, delta_prefix_eq_mVal N]
  have hpre := (thPref_tau''_eq N).1
  have hlen := (thPref_tau''_eq N).2
  have hle : N ≤ ((thPref (N + 1)).flatMap tau'').length := by omega
  have hsub : tribPref N <+: (thPref (N + 1)).flatMap tau'' := by
    rw [hpre]
    exact list_map_take_eq trib N ((thPref (N + 1)).flatMap tau'').length hle
  exact List.IsPrefix.map mVal hsub

end OMA.P_oeis_a305393

theorem OMA.solution : type_of% @OMA.S_oeis_a305393.main :=
  OMA.P_oeis_a305393.solution_aux
