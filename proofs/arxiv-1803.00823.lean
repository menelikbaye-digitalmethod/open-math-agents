import OMAStatements.S_arxiv_1803_00823

open Finset OMA.S_arxiv_1803_00823

private def sch : List (Fin 4 × Fin 4) := [(0, 3), (0, 3), (1, 2), (1, 2), (2, 3)]

private def lot : ℕ → ℕ → Bool → Fin 4 → ℕ
  | 0, 1, false => ![0, 1, 0, 2] | 0, 1, true => ![0, 2, 0, 1]
  | 1, 0, false => ![2, 0, 1, 0] | 1, 0, true => ![1, 0, 2, 0]
  | 1, 1, false => ![0, 1, 1, 1] | 1, 1, true => ![1, 0, 1, 1]
  | 1, 2, true  => ![1, 1, 1, 0] | 2, 1, false => ![1, 1, 0, 1]
  | _, _, false => ![2, 1, 0, 0] | _, _, true => ![1, 2, 0, 0]

private def tk : List Bool → Fin 4 → ℕ
  | [a, b, c, d, e] => lot (a.toNat + b.toNat) (c.toNat + d.toNat) e
  | _ => ![3, 0, 0, 0]

private noncomputable def tr (σ : Equiv.Perm (Fin 4)) : List (Fin 4 × Fin 4) → List Bool → Tournament 4
  | [], h => .chance 4 (fun k => (tk h k : ℝ) / 3) (fun k => .declare (σ k))
  | g :: s, h => .play (σ g.1) (σ g.2) (tr σ s (h ++ [true])) (tr σ s (h ++ [false]))

private def ev {R : Type} [Semiring R] (w : List Bool → Fin 4 → R)
    (P : Matrix (Fin 4) (Fin 4) R) (k : Fin 4) : List (Fin 4 × Fin 4) → List Bool → R
  | [], h => w h k
  | g :: s, h => P g.1 g.2 * ev w P k s (h ++ [true]) + P g.2 g.1 * ev w P k s (h ++ [false])

private def cs : List (Fin 4 × Fin 4) → List (List Bool)
  | [] => [[]]
  | _ :: s => (cs s).map (true :: ·) ++ (cs s).map (false :: ·)

private def chk : List (Fin 4 × Fin 4) → List Bool → Bool
  | [], h => decide ((∑ k : Fin 4, tk h k) = 3)
  | g :: s, h => decide (g.1 ≠ g.2) && (cs s).all (fun t =>
      decide (tk ((h ++ [false]) ++ t) g.1 ≤ tk ((h ++ [true]) ++ t) g.1 ∧
              tk ((h ++ [true]) ++ t) g.2 ≤ tk ((h ++ [false]) ++ t) g.2)) &&
      chk s (h ++ [true]) && chk s (h ++ [false])

private def M2 (i j : Fin 4) : ℕ := if i.1 / 2 = j.1 / 2 then 1 else if i.1 < j.1 then 2 else 0

local instance : Fintype (Equiv.Perm (Fin 4)) := fintypePerm

private lemma hchk : chk sch [] = true := by decide +kernel
private lemma hsum : ∑ σ : Equiv.Perm (Fin 4), ev tk (fun i j => M2 (σ i) (σ j)) (σ.symm 0) sch [] = 544 := by decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1803_00823.main) := by
  intro H
  let w (h : List Bool) (k : Fin 4) : ℝ := (tk h k : ℝ) / 3
  have hte (σ P k s h) : (tr σ s h).winProb P k = ev w (P.submatrix σ σ) (σ.symm k) s h := by
    induction s generalizing h with
    | nil =>
      have e (a) : k = σ a ↔ a = σ.symm k := ⟨fun h => by rw [h, σ.symm_apply_apply], fun h => by rw [h, σ.apply_symm_apply]⟩
      simp [tr, Tournament.winProb, ev, w, e, mul_ite]
    | cons g s ih => simp [tr, Tournament.winProb, ev, ih]
  have hmo (P : Matrix (Fin 4) (Fin 4) ℝ) (hP : ∀ i j, 0 ≤ P i j) (k s h h')
      (hl : ∀ t ∈ cs s, tk (h ++ t) k ≤ tk (h' ++ t) k) : ev w P k s h ≤ ev w P k s h' := by
    induction s generalizing h h' with
    | nil => exact div_le_div_of_nonneg_right (by exact_mod_cast (by simpa using hl [] (by simp [cs]) : tk h k ≤ tk h' k)) (by norm_num)
    | cons g s ih =>
      exact add_le_add
        (mul_le_mul_of_nonneg_left (ih _ _ fun t ht => by simpa using hl (true :: t) (List.mem_append_left _ (List.mem_map_of_mem ht))) (hP _ _))
        (mul_le_mul_of_nonneg_left (ih _ _ fun t ht => by simpa using hl (false :: t) (List.mem_append_right _ (List.mem_map_of_mem ht))) (hP _ _))
  have htv (σ s h) (hc : chk s h = true) : (tr σ s h).WellFormed ∧ (tr σ s h).Honest := by
    induction s generalizing h with
    | nil =>
      have hn : ∑ k : Fin 4, tk h k = 3 := by simpa [chk] using hc
      exact ⟨⟨fun _ => by positivity, by simp only [← sum_div, ← Nat.cast_sum, hn]; norm_num, fun _ => trivial⟩, fun _ _ => trivial⟩
    | cons g s ih =>
      simp only [chk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
      have ⟨⟨⟨hne, hm⟩, ht⟩, hf⟩ := hc
      exact ⟨⟨fun e => hne (σ.injective e), (ih _ ht).1, (ih _ hf).1⟩,
        ⟨fun P hP => by
          simp only [hte, Equiv.symm_apply_apply]
          have hn (i j) : 0 ≤ P (σ i) (σ j) := (hP.1 (σ i) (σ j)).1
          exact ⟨hmo _ hn _ _ _ _ fun t ht => (hm t ht).1, hmo _ hn _ _ _ _ fun t ht => (hm t ht).2⟩,
        (ih _ ht).2, (ih _ hf).2⟩⟩
  let e24 : Fin 24 ≃ Equiv.Perm (Fin 4) := (Fintype.equivFinOfCardEq (by decide : Fintype.card (Equiv.Perm (Fin 4)) = 24)).symm
  let T : Tournament 4 := .chance 24 (fun _ => 1 / 24) (fun j => tr (e24 j) sch [])
  have hTe (P k) : T.winProb P k = (∑ σ : Equiv.Perm (Fin 4), ev w (P.submatrix σ σ) (σ.symm k) sch []) / 24 := by
    simp only [T, Tournament.winProb, hte, one_div_mul_eq_div, ← sum_div]
    exact congrArg (· / 24) (e24.sum_comp fun σ => ev w (P.submatrix σ σ) (σ.symm k) sch [])
  have hTw : T.WellFormed ∧ T.Honest :=
    ⟨⟨fun _ => by norm_num, by norm_num, fun j => (htv _ _ _ hchk).1⟩, fun j _ => (htv _ _ _ hchk).2⟩
  have hTs : T.Symmetric := fun P _ τ k => by
    rw [hTe, hTe]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ => ?_
    have h1 : (P.submatrix τ.symm τ.symm).submatrix (Equiv.mulLeft τ σ) (Equiv.mulLeft τ σ) = P.submatrix σ σ := by
      ext i j; simp [Equiv.mulLeft]
    have h2 : (Equiv.mulLeft τ σ).symm (τ k) = σ.symm k := (Equiv.mulLeft τ σ).injective (by simp)
    rw [h1, h2]
  let P : Matrix (Fin 4) (Fin 4) ℝ := fun i j => (M2 i j : ℝ) / 2
  have hPm : P ∈ doublyMonotonic 4 := by
    have hq : (∀ i j, M2 i j ≤ 2 ∧ M2 i j + M2 j i = 2) ∧
        (∀ i i' j, i ≤ i' → M2 i' j ≤ M2 i j) ∧ (∀ i j j', j ≤ j' → M2 i j ≤ M2 i j') := by decide
    refine ⟨⟨fun i j => ⟨by positivity, by have h1 : (M2 i j : ℝ) ≤ 2 := (by exact_mod_cast (hq.1 i j).1); dsimp [P]; linarith⟩,
      fun i j => by have h1 : (M2 i j : ℝ) + M2 j i = 2 := (by exact_mod_cast (hq.1 i j).2); dsimp [P]; linarith⟩,
      fun i i' j e => div_le_div_of_nonneg_right (by exact_mod_cast hq.2.1 i i' j e) (by norm_num),
      fun i j j' e => div_le_div_of_nonneg_right (by exact_mod_cast hq.2.2 i j j' e) (by norm_num)⟩
  have hcast (σ : Equiv.Perm (Fin 4)) (s h) :
      ev w (P.submatrix σ σ) (σ.symm 0) s h = ((ev (R := ℕ) tk (fun i j => M2 (σ i) (σ j)) (σ.symm 0) s h : ℕ) : ℝ) / (3 * 2 ^ s.length) := by
    induction s generalizing h with
    | nil => simp [ev, w]
    | cons g s ih =>
      simp only [ev, ih, List.length_cons, pow_succ, Nat.cast_add, Nat.cast_mul]; dsimp [P, Matrix.submatrix]; ring
  have hp0 : T.winProb P 0 = 17 / 72 := by
    rw [hTe]; simp_rw [hcast, ← sum_div, ← Nat.cast_sum, hsum]; norm_num [sch]
  have hS : T.winProb P ∈ setAStar 4 := H 4 (by decide) ▸ subset_closure ⟨T, hTw.1, hTs, hTw.2, P, hPm, rfl⟩
  have hbd : (1 / 4 : ℝ) ≤ T.winProb P 0 := convexHull_min (s := starPoints 4) (t := {v : Fin 4 → ℝ | 1 / 4 ≤ v 0})
    (fun v ⟨a, b, hr, hv⟩ => by
      have hc (f : Fin 4 → Fin 4) (hf : f 0 = 0) : (1 : ℝ) ≤ ((univ.filter fun k => f k = 0).card : ℝ) := by
        have h1 : 1 ≤ (univ.filter fun k => f k = 0).card := one_le_card.2 ⟨0, mem_filter.2 ⟨mem_univ _, hf⟩⟩
        exact_mod_cast h1
      have ha := hc a (le_antisymm (hr 0).1 (Fin.zero_le _))
      have hb := hc b (le_antisymm (hr 0).2.1 (Fin.zero_le _))
      change (1 / 4 : ℝ) ≤ v 0; rw [hv 0]; norm_num; linarith)
    (convex_iff_add_mem.2 fun u hu v hv a b ha hb hab => by
      change (1 / 4 : ℝ) ≤ a * u 0 + b * v 0; change (1 / 4 : ℝ) ≤ u 0 at hu; change (1 / 4 : ℝ) ≤ v 0 at hv; nlinarith) hS
  linarith
