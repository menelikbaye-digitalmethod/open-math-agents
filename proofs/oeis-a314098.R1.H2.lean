import OMAReductions.R_oeis_a314098_R1
import Mathlib

/-!
# Coordination sequence recurrence for Gal.6.339.5 (OEIS A314098)

We prove `OMA.R_oeis_a314098_R1.H2`:
`∀ n > 8, (a n : ℤ) = a (n - 1) + a (n - 2) - 2 * a (n - 4) + a (n - 6) + a (n - 7) - a (n - 8)`.

The proof establishes an exact piecewise-linear closed form for the graph distance `G.dist v0 v`
from `v0 = (0, 0, 6)`: for each `(y, s) : ℤ × Fin 12`, there are explicit parameters `(d₀, L, R)`
with `L ≤ R` (affine in `|y| - 1` for `y > 0` and for `y < 0`, with step `(12, -3, +3)`) such that
`G.dist v0 (x, y, s) = d₀ + max(0, L - x, x - R)`.

1. Checking 6 linear inequalities across the 60 edges of `E` in the 5 regimes `y ∈ {-2, -1, 0, 1, 2}`
   shows `distF` is 1-Lipschitz on `G`, giving `distF v ≤ G.dist v0 v`.
2. Exhibiting an explicit descent neighbor for every `v ≠ v0` (horizontal edges outside `[L, R]`
   and an explicit table on `[L, R]`) shows by strong induction on `distF v` that `G.Reachable v0 v`
   and `G.dist v0 v ≤ distF v`.
3. Counting the `x`-fibers at distance `n` gives an explicit finite-sum formula `a n = aComp n`,
   which satisfies `aComp (n + 12) = aComp n + 60` for all `n ≥ 8`. Checking `9 ≤ n ≤ 20` directly
   and inducting with step `12` establishes the recurrence for all `n > 8`.
-/

open OMA.S_oeis_a314098

namespace A314098Proof

private def tbl0 (s : Fin 12) : ℕ × ℤ × ℤ :=
  match s.val with
  | 0 => (4, 0, 1)
  | 1 => (3, 0, 1)
  | 2 => (2, 0, 1)
  | 3 => (7, -2, 2)
  | 4 => (1, 0, 0)
  | 5 => (6, -2, 2)
  | 6 => (0, 0, 0)
  | 7 => (5, -2, 2)
  | 8 => (1, 0, 1)
  | 9 => (4, -1, 2)
  | 10 => (2, -1, 1)
  | _ => (3, -1, 2)

private def tblPos (s : Fin 12) : ℕ × ℤ × ℤ :=
  match s.val with
  | 0 => (8, -2, 3)
  | 1 => (9, -2, 3)
  | 2 => (10, -2, 3)
  | 3 => (19, -5, 5)
  | 4 => (11, -3, 3)
  | 5 => (18, -5, 5)
  | 6 => (12, -3, 3)
  | 7 => (17, -5, 5)
  | 8 => (13, -3, 4)
  | 9 => (16, -4, 5)
  | 10 => (14, -4, 4)
  | _ => (15, -4, 5)

private def tblNeg (s : Fin 12) : ℕ × ℤ × ℤ :=
  match s.val with
  | 0 => (16, -3, 4)
  | 1 => (15, -3, 4)
  | 2 => (14, -3, 4)
  | 3 => (5, -1, 1)
  | 4 => (13, -3, 3)
  | 5 => (6, -1, 1)
  | 6 => (12, -3, 3)
  | 7 => (7, -1, 1)
  | 8 => (11, -2, 3)
  | 9 => (8, -1, 2)
  | 10 => (10, -2, 2)
  | _ => (9, -1, 2)

private def params (y : ℤ) (s : Fin 12) : ℕ × ℤ × ℤ :=
  if y = 0 then tbl0 s
  else if 0 < y then
    let p := tblPos s
    (p.1 + 12 * (y.toNat - 1), p.2.1 - 3 * (y - 1), p.2.2 + 3 * (y - 1))
  else
    let p := tblNeg s
    (p.1 + 12 * ((-y).toNat - 1), p.2.1 - 3 * (-y - 1), p.2.2 + 3 * (-y - 1))

private def plateauDist (p : ℕ × ℤ × ℤ) (x : ℤ) : ℕ :=
  p.1 + (max 0 (max (p.2.1 - x) (x - p.2.2))).toNat

private def distF (v : ℤ × ℤ × Fin 12) : ℕ :=
  plateauDist (params v.2.1 v.2.2) v.1

private lemma params_L_le_R (y : ℤ) (s : Fin 12) : (params y s).2.1 ≤ (params y s).2.2 := by
  have h0 : ∀ s : Fin 12, (tbl0 s).2.1 ≤ (tbl0 s).2.2 := by decide
  have hp : ∀ s : Fin 12, (tblPos s).2.1 ≤ (tblPos s).2.2 := by decide
  have hn : ∀ s : Fin 12, (tblNeg s).2.1 ≤ (tblNeg s).2.2 := by decide
  unfold params
  split_ifs with h1 h2
  · exact h0 s
  · have := hp s; dsimp only; omega
  · have := hn s; dsimp only; omega

private lemma plateau_lip {p₁ p₂ : ℕ × ℤ × ℤ} {x dx : ℤ}
    (h1 : (p₂.1 : ℤ) + (p₂.2.1 - dx) ≤ p₁.1 + p₁.2.1 + 1)
    (h2 : (p₂.1 : ℤ) - (p₂.2.2 - dx) ≤ p₁.1 - p₁.2.2 + 1)
    (h3 : (p₂.1 : ℤ) ≤ p₁.1 + 1)
    (h4 : (p₁.1 : ℤ) + p₁.2.1 ≤ p₂.1 + (p₂.2.1 - dx) + 1)
    (h5 : (p₁.1 : ℤ) - p₁.2.2 ≤ p₂.1 - (p₂.2.2 - dx) + 1)
    (h6 : (p₁.1 : ℤ) ≤ p₂.1 + 1) :
    plateauDist p₂ (x + dx) ≤ plateauDist p₁ x + 1 ∧
    plateauDist p₁ x ≤ plateauDist p₂ (x + dx) + 1 := by
  unfold plateauDist
  omega

private def lipCond (p₁ p₂ : ℕ × ℤ × ℤ) (dx : ℤ) : Bool :=
  decide ((p₂.1 : ℤ) + (p₂.2.1 - dx) ≤ p₁.1 + p₁.2.1 + 1) &&
  decide ((p₂.1 : ℤ) - (p₂.2.2 - dx) ≤ p₁.1 - p₁.2.2 + 1) &&
  decide ((p₂.1 : ℤ) ≤ p₁.1 + 1) &&
  decide ((p₁.1 : ℤ) + p₁.2.1 ≤ p₂.1 + (p₂.2.1 - dx) + 1) &&
  decide ((p₁.1 : ℤ) - p₁.2.2 ≤ p₂.1 - (p₂.2.2 - dx) + 1) &&
  decide ((p₁.1 : ℤ) ≤ p₂.1 + 1)

private lemma lipCond_all :
    ([-2, -1, 0, 1, 2] : List ℤ).all (fun y =>
      E.all (fun e => lipCond (params y e.1) (params (y + e.2.2.2) e.2.1) e.2.2.1)) = true := by
  decide

private lemma E_dy_bound : E.all (fun e => decide (-1 ≤ e.2.2.2 ∧ e.2.2.2 ≤ 1)) = true := by
  decide

private lemma params_shift_pos {y : ℤ} (hy : 1 ≤ y) (s : Fin 12) :
    params (y + 1) s =
      ((params y s).1 + 12, (params y s).2.1 - 3, (params y s).2.2 + 3) := by
  unfold params
  have h1 : y ≠ 0 := by omega
  have h2 : 0 < y := by omega
  have h3 : y + 1 ≠ 0 := by omega
  have h4 : 0 < y + 1 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  ext <;> dsimp <;> omega

private lemma params_shift_neg {y : ℤ} (hy : y ≤ -1) (s : Fin 12) :
    params (y - 1) s =
      ((params y s).1 + 12, (params y s).2.1 - 3, (params y s).2.2 + 3) := by
  unfold params
  have h1 : y ≠ 0 := by omega
  have h2 : ¬ 0 < y := by omega
  have h3 : y - 1 ≠ 0 := by omega
  have h4 : ¬ 0 < y - 1 := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte]
  ext <;> dsimp <;> omega

private lemma params_pos_eq {y : ℤ} (hy : 2 ≤ y) (s : Fin 12) :
    let k := (y - 2).toNat
    params y s = ((params 2 s).1 + 12 * k, (params 2 s).2.1 - 3 * (y - 2), (params 2 s).2.2 + 3 * (y - 2)) := by
  unfold params
  have h1 : y ≠ 0 := by omega
  have h2 : 0 < y := by omega
  simp only [h1, h2, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (0 : ℤ) < 2 by decide]
  ext <;> dsimp <;> omega

private lemma params_neg_eq {y : ℤ} (hy : y ≤ -2) (s : Fin 12) :
    let k := (-2 - y).toNat
    params y s = ((params (-2) s).1 + 12 * k, (params (-2) s).2.1 - 3 * (-2 - y), (params (-2) s).2.2 + 3 * (-2 - y)) := by
  unfold params
  have h1 : y ≠ 0 := by omega
  have h2 : ¬ 0 < y := by omega
  simp only [h1, h2, ↓reduceIte, show (-2 : ℤ) ≠ 0 by decide, show ¬ (0 : ℤ) < -2 by decide]
  ext <;> dsimp <;> omega

private lemma lipCond_of_mem {y : ℤ} (hy : y ∈ ([-2, -1, 0, 1, 2] : List ℤ))
    {e : Fin 12 × Fin 12 × ℤ × ℤ} (he : e ∈ E) :
    lipCond (params y e.1) (params (y + e.2.2.2) e.2.1) e.2.2.1 = true := by
  have h1 := List.all_eq_true.mp lipCond_all y hy
  exact List.all_eq_true.mp h1 e he

private lemma distF_R {u v : ℤ × ℤ × Fin 12} (huv : R u v) :
    distF v ≤ distF u + 1 ∧ distF u ≤ distF v + 1 := by
  obtain ⟨e, he, hs1, hs2, hx, hy⟩ := huv
  rcases u with ⟨x, y, s⟩
  rcases v with ⟨x', y', s'⟩
  dsimp only at hs1 hs2 hx hy
  subst hs1 hs2 hx hy
  have hdy : -1 ≤ e.2.2.2 ∧ e.2.2.2 ≤ 1 := by
    have := List.all_eq_true.mp E_dy_bound e he
    simpa using this
  have apply_lip : ∀ p₁ p₂ : ℕ × ℤ × ℤ, lipCond p₁ p₂ e.2.2.1 = true →
      plateauDist p₂ (x + e.2.2.1) ≤ plateauDist p₁ x + 1 ∧
      plateauDist p₁ x ≤ plateauDist p₂ (x + e.2.2.1) + 1 := by
    intro p₁ p₂ hl
    unfold lipCond at hl
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hl
    exact plateau_lip hl.1.1.1.1.1 hl.1.1.1.1.2 hl.1.1.1.2 hl.1.1.2 hl.1.2 hl.2
  unfold distF
  dsimp only
  by_cases hy0 : y = 0 ∨ y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2
  · have hmem : y ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
      rcases hy0 with rfl | rfl | rfl | rfl | rfl <;> decide
    exact apply_lip _ _ (lipCond_of_mem hmem he)
  · rcases lt_or_gt_of_ne (show y ≠ 0 by omega) with hneg | hpos
    · have hy2 : y ≤ -2 := by omega
      have hy2' : y + e.2.2.2 ≤ -1 := by omega
      have hbase := lipCond_of_mem (y := -2) (by decide) he
      unfold lipCond at hbase
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
      have hp1 := params_neg_eq hy2 e.1
      have hp2 : params (y + e.2.2.2) e.2.1 =
          ((params (-2 + e.2.2.2) e.2.1).1 + 12 * (-2 - y).toNat,
           (params (-2 + e.2.2.2) e.2.1).2.1 - 3 * (-2 - y),
           (params (-2 + e.2.2.2) e.2.1).2.2 + 3 * (-2 - y)) := by
        unfold params
        have ha : y + e.2.2.2 ≠ 0 := by omega
        have hb : ¬ 0 < y + e.2.2.2 := by omega
        have hc : -2 + e.2.2.2 ≠ 0 := by omega
        have hd : ¬ 0 < -2 + e.2.2.2 := by omega
        simp only [ha, hb, hc, hd, ↓reduceIte]
        ext <;> dsimp <;> omega
      rw [hp1, hp2]
      exact plateau_lip (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
    · have hy2 : 2 ≤ y := by omega
      have hy2' : 1 ≤ y + e.2.2.2 := by omega
      have hbase := lipCond_of_mem (y := 2) (by decide) he
      unfold lipCond at hbase
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hbase
      have hp1 := params_pos_eq hy2 e.1
      have hp2 : params (y + e.2.2.2) e.2.1 =
          ((params (2 + e.2.2.2) e.2.1).1 + 12 * (y - 2).toNat,
           (params (2 + e.2.2.2) e.2.1).2.1 - 3 * (y - 2),
           (params (2 + e.2.2.2) e.2.1).2.2 + 3 * (y - 2)) := by
        unfold params
        have ha : y + e.2.2.2 ≠ 0 := by omega
        have hb : 0 < y + e.2.2.2 := by omega
        have hc : 2 + e.2.2.2 ≠ 0 := by omega
        have hd : 0 < 2 + e.2.2.2 := by omega
        simp only [ha, hb, hc, hd, ↓reduceIte]
        ext <;> dsimp <;> omega
      rw [hp1, hp2]
      exact plateau_lip (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)
        (by dsimp; omega) (by dsimp; omega) (by dsimp; omega)

private lemma distF_le_walk_length {u v : ℤ × ℤ × Fin 12} (p : G.Walk u v) :
    distF v ≤ distF u + p.length := by
  induction p with
  | nil => simp
  | @cons a b c hab p ih =>
    have hstep : distF b ≤ distF a + 1 := by
      have hrel : R a b ∨ R b a := hab.2
      rcases hrel with h | h
      · exact (distF_R h).1
      · exact (distF_R h).2
    simp only [SimpleGraph.Walk.length_cons]
    omega

private lemma E_horiz_pos (s : Fin 12) : (s, s, (1 : ℤ), (0 : ℤ)) ∈ E := by
  fin_cases s <;> decide

private lemma E_horiz_neg (s : Fin 12) : (s, s, (-1 : ℤ), (0 : ℤ)) ∈ E := by
  fin_cases s <;> decide

-- Explicit descent edges (e_at_L, e_above_L) on the plateau [L, R] for y=0, y>0, y<0.
private def descTbl0 (s : Fin 12) : (Fin 12 × ℤ × ℤ) × (Fin 12 × ℤ × ℤ) :=
  match s.val with
  | 0 => ((1, 0, 0), (1, 0, 0))
  | 1 => ((2, 0, 0), (2, 0, 0))
  | 2 => ((4, 0, 0), (4, -1, 0))
  | 3 => ((5, 0, 0), (5, 0, 0))
  | 4 => ((6, 0, 0), (6, 0, 0))
  | 5 => ((7, 0, 0), (7, 0, 0))
  | 6 => ((6, 0, 0), (6, 0, 0))
  | 7 => ((9, 1, 0), (9, 0, 0))
  | 8 => ((6, 0, 0), (6, -1, 0))
  | 9 => ((11, 0, 0), (11, 0, 0))
  | 10 => ((8, 1, 0), (8, 0, 0))
  | _ => ((10, 0, 0), (10, -1, 0))

private def descTblPos (s : Fin 12) : (Fin 12 × ℤ × ℤ) × (Fin 12 × ℤ × ℤ) :=
  match s.val with
  | 0 => ((3, 0, -1), (3, -1, -1))
  | 1 => ((0, 0, 0), (0, 0, 0))
  | 2 => ((1, 0, 0), (1, 0, 0))
  | 3 => ((5, 0, 0), (5, 0, 0))
  | 4 => ((2, 1, 0), (2, 0, 0))
  | 5 => ((7, 0, 0), (7, 0, 0))
  | 6 => ((4, 0, 0), (4, 0, 0))
  | 7 => ((9, 1, 0), (9, 0, 0))
  | 8 => ((6, 0, 0), (6, -1, 0))
  | 9 => ((11, 0, 0), (11, 0, 0))
  | 10 => ((8, 1, 0), (8, 0, 0))
  | _ => ((10, 0, 0), (10, -1, 0))

private def descTblNeg (s : Fin 12) : (Fin 12 × ℤ × ℤ) × (Fin 12 × ℤ × ℤ) :=
  match s.val with
  | 0 => ((1, 0, 0), (1, 0, 0))
  | 1 => ((2, 0, 0), (2, 0, 0))
  | 2 => ((4, 0, 0), (4, -1, 0))
  | 3 => ((0, 1, 1), (0, 0, 1))
  | 4 => ((6, 0, 0), (6, 0, 0))
  | 5 => ((3, 0, 0), (3, 0, 0))
  | 6 => ((8, 1, 0), (8, 0, 0))
  | 7 => ((5, 0, 0), (5, 0, 0))
  | 8 => ((10, 0, 0), (10, -1, 0))
  | 9 => ((7, 0, 0), (7, -1, 0))
  | 10 => ((11, 1, 0), (11, 0, 0))
  | _ => ((9, 0, 0), (9, 0, 0))

private def descPair (y : ℤ) (s : Fin 12) : (Fin 12 × ℤ × ℤ) × (Fin 12 × ℤ × ℤ) :=
  if y = 0 then descTbl0 s else if 0 < y then descTblPos s else descTblNeg s

private def checkDesc (y : ℤ) (s : Fin 12) : Bool :=
  if y = 0 && s.val = 6 then true
  else
    let p := params y s
    let dp := descPair y s
    let eL := dp.1
    let eR := dp.2
    let pL := params (y + eL.2.2) eL.1
    let pR := params (y + eR.2.2) eR.1
    decide ((s, eL.1, eL.2.1, eL.2.2) ∈ E) &&
    decide ((s, eR.1, eR.2.1, eR.2.2) ∈ E) &&
    decide (pL.1 + 1 = p.1) &&
    decide (pL.2.1 ≤ p.2.1 + eL.2.1 ∧ p.2.1 + eL.2.1 ≤ pL.2.2) &&
    decide (pR.1 + 1 = p.1) &&
    decide (pR.2.1 ≤ p.2.1 + 1 + eR.2.1 ∧ p.2.2 + eR.2.1 ≤ pR.2.2) &&
    decide (-1 ≤ eL.2.2 ∧ eL.2.2 ≤ 1 ∧ -1 ≤ eR.2.2 ∧ eR.2.2 ≤ 1)

private lemma checkDesc_all :
    ([-2, -1, 0, 1, 2] : List ℤ).all (fun y =>
      (List.finRange 12).all (fun s => checkDesc y s)) = true := by
  decide

private lemma checkDesc_of_mem {y : ℤ} (hy : y ∈ ([-2, -1, 0, 1, 2] : List ℤ)) (s : Fin 12) :
    checkDesc y s = true := by
  have h1 := List.all_eq_true.mp checkDesc_all y hy
  exact List.all_eq_true.mp h1 s (List.mem_finRange s)

private lemma adj_of_E {x y : ℤ} {s s' : Fin 12} {dx dy : ℤ}
    (he : (s, s', dx, dy) ∈ E) (hne : (x, y, s) ≠ (x + dx, y + dy, s')) :
    G.Adj (x, y, s) (x + dx, y + dy, s') := by
  refine ⟨hne, Or.inl ⟨(s, s', dx, dy), he, rfl, rfl, rfl, rfl⟩⟩

private lemma exists_desc (v : ℤ × ℤ × Fin 12) (hv : v ≠ v0) :
    ∃ u : ℤ × ℤ × Fin 12, G.Adj u v ∧ distF u + 1 = distF v := by
  rcases v with ⟨x, y, s⟩
  let p := params y s
  have hLR : p.2.1 ≤ p.2.2 := params_L_le_R y s
  by_cases hxL : x < p.2.1
  · refine ⟨(x + 1, y, s), ?_, ?_⟩
    · simpa using (adj_of_E (E_horiz_pos s) (by intro h; simp at h)).symm
    · unfold distF plateauDist
      dsimp only [p] at hxL hLR ⊢
      omega
  · by_cases hxR : p.2.2 < x
    · refine ⟨(x - 1, y, s), ?_, ?_⟩
      · simpa [sub_eq_add_neg] using (adj_of_E (E_horiz_neg s) (by intro h; simp at h)).symm
      · unfold distF plateauDist
        dsimp only [p] at hxR hLR ⊢
        omega
    · have hx_in : p.2.1 ≤ x ∧ x ≤ p.2.2 := ⟨by omega, by omega⟩
      have hne06 : ¬ (y = 0 ∧ s.val = 6) := by
        rintro ⟨rfl, hs6⟩
        have hs' : s = 6 := Fin.ext hs6
        subst hs'
        have hp6 : p = (0, 0, 0) := by decide
        rw [hp6] at hx_in
        dsimp only at hx_in
        have hx0 : x = 0 := by omega
        subst hx0
        exact hv rfl
      let dp := descPair y s
      let e := if x = p.2.1 then dp.1 else dp.2
      have hprop : (s, e.1, e.2.1, e.2.2) ∈ E ∧
          (params (y + e.2.2) e.1).1 + 1 = p.1 ∧
          (params (y + e.2.2) e.1).2.1 ≤ x + e.2.1 ∧
          x + e.2.1 ≤ (params (y + e.2.2) e.1).2.2 := by
        have from_base : ∀ y0 : ℤ, y0 ∈ ([-2, -1, 0, 1, 2] : List ℤ) → ¬ (y0 = 0 ∧ s.val = 6) →
            descPair y s = descPair y0 s →
            let dp0 := descPair y0 s
            ((s, dp0.1.1, dp0.1.2.1, dp0.1.2.2) ∈ E ∧
             (s, dp0.2.1, dp0.2.2.1, dp0.2.2.2) ∈ E ∧
             (params (y0 + dp0.1.2.2) dp0.1.1).1 + 1 = (params y0 s).1 ∧
             (params (y0 + dp0.1.2.2) dp0.1.1).2.1 ≤ (params y0 s).2.1 + dp0.1.2.1 ∧
             (params y0 s).2.1 + dp0.1.2.1 ≤ (params (y0 + dp0.1.2.2) dp0.1.1).2.2 ∧
             (params (y0 + dp0.2.2.2) dp0.2.1).1 + 1 = (params y0 s).1 ∧
             (params (y0 + dp0.2.2.2) dp0.2.1).2.1 ≤ (params y0 s).2.1 + 1 + dp0.2.2.1 ∧
             (params y0 s).2.2 + dp0.2.2.1 ≤ (params (y0 + dp0.2.2.2) dp0.2.1).2.2 ∧
             -1 ≤ dp0.1.2.2 ∧ dp0.1.2.2 ≤ 1 ∧ -1 ≤ dp0.2.2.2 ∧ dp0.2.2.2 ≤ 1) := by
          intro y0 hy0 hnot0 _
          have hc := checkDesc_of_mem hy0 s
          unfold checkDesc at hc
          have hcond : (y0 = 0 && s.val = 6) = false := by
            simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]
            tauto
          rw [hcond] at hc
          simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
          exact ⟨hc.1.1.1.1.1.1, hc.1.1.1.1.1.2, hc.1.1.1.1.2, hc.1.1.1.2.1, hc.1.1.1.2.2,
            hc.1.1.2, hc.1.2.1, hc.1.2.2, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2⟩
        by_cases hy0 : y = 0 ∨ y = 1 ∨ y = -1 ∨ y = 2 ∨ y = -2
        · have hmem : y ∈ ([-2, -1, 0, 1, 2] : List ℤ) := by
            rcases hy0 with rfl | rfl | rfl | rfl | rfl <;> decide
          have hb := from_base y hmem hne06 rfl
          dsimp only [e, dp, p] at hx_in ⊢
          split_ifs with hxeq
          · subst hxeq; exact ⟨hb.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1⟩
          · exact ⟨hb.2.1, hb.2.2.2.2.2.1, by omega, by omega⟩
        · rcases lt_or_gt_of_ne (show y ≠ 0 by omega) with hneg | hpos
          · have hy2 : y ≤ -2 := by omega
            have hdp : descPair y s = descPair (-2) s := by
              unfold descPair
              have ha : y ≠ 0 := by omega
              have hb : ¬ 0 < y := by omega
              simp only [ha, hb, ↓reduceIte, show (-2 : ℤ) ≠ 0 by decide, show ¬ (0 : ℤ) < -2 by decide]
            have hb := from_base (-2) (by decide) (by omega) hdp
            have hp_eq := params_neg_eq hy2 s
            have shift_e : ∀ ee : Fin 12 × ℤ × ℤ, -1 ≤ ee.2.2 → ee.2.2 ≤ 1 →
                params (y + ee.2.2) ee.1 =
                  ((params (-2 + ee.2.2) ee.1).1 + 12 * (-2 - y).toNat,
                   (params (-2 + ee.2.2) ee.1).2.1 - 3 * (-2 - y),
                   (params (-2 + ee.2.2) ee.1).2.2 + 3 * (-2 - y)) := by
              intro ee hlo hhi
              unfold params
              have ha : y + ee.2.2 ≠ 0 := by omega
              have hbn : ¬ 0 < y + ee.2.2 := by omega
              have hc : -2 + ee.2.2 ≠ 0 := by omega
              have hd : ¬ 0 < -2 + ee.2.2 := by omega
              simp only [ha, hbn, hc, hd, ↓reduceIte]
              ext <;> dsimp <;> omega
            dsimp only [e, dp]
            rw [hdp]
            split_ifs with hxeq
            · have hse := shift_e (descPair (-2) s).1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
              rw [hse]
              dsimp only [p] at hp_eq hxeq ⊢
              rw [hp_eq] at hxeq ⊢
              exact ⟨hb.1, by dsimp; omega, by dsimp at hxeq ⊢; omega, by dsimp at hxeq ⊢; omega⟩
            · have hse := shift_e (descPair (-2) s).2 hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2
              rw [hse]
              dsimp only [p] at hp_eq hx_in hxeq ⊢
              rw [hp_eq] at hx_in hxeq ⊢
              exact ⟨hb.2.1, by dsimp; omega, by dsimp at hx_in hxeq ⊢; omega, by dsimp at hx_in hxeq ⊢; omega⟩
          · have hy2 : 2 ≤ y := by omega
            have hdp : descPair y s = descPair 2 s := by
              unfold descPair
              have ha : y ≠ 0 := by omega
              have hb : 0 < y := by omega
              simp only [ha, hb, ↓reduceIte, show (2 : ℤ) ≠ 0 by decide, show (0 : ℤ) < 2 by decide]
            have hb := from_base 2 (by decide) (by omega) hdp
            have hp_eq := params_pos_eq hy2 s
            have shift_e : ∀ ee : Fin 12 × ℤ × ℤ, -1 ≤ ee.2.2 → ee.2.2 ≤ 1 →
                params (y + ee.2.2) ee.1 =
                  ((params (2 + ee.2.2) ee.1).1 + 12 * (y - 2).toNat,
                   (params (2 + ee.2.2) ee.1).2.1 - 3 * (y - 2),
                   (params (2 + ee.2.2) ee.1).2.2 + 3 * (y - 2)) := by
              intro ee hlo hhi
              unfold params
              have ha : y + ee.2.2 ≠ 0 := by omega
              have hbn : 0 < y + ee.2.2 := by omega
              have hc : 2 + ee.2.2 ≠ 0 := by omega
              have hd : 0 < 2 + ee.2.2 := by omega
              simp only [ha, hbn, hc, hd, ↓reduceIte]
              ext <;> dsimp <;> omega
            dsimp only [e, dp]
            rw [hdp]
            split_ifs with hxeq
            · have hse := shift_e (descPair 2 s).1 hb.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.1
              rw [hse]
              dsimp only [p] at hp_eq hxeq ⊢
              rw [hp_eq] at hxeq ⊢
              exact ⟨hb.1, by dsimp; omega, by dsimp at hxeq ⊢; omega, by dsimp at hxeq ⊢; omega⟩
            · have hse := shift_e (descPair 2 s).2 hb.2.2.2.2.2.2.2.2.2.2.1 hb.2.2.2.2.2.2.2.2.2.2.2
              rw [hse]
              dsimp only [p] at hp_eq hx_in hxeq ⊢
              rw [hp_eq] at hx_in hxeq ⊢
              exact ⟨hb.2.1, by dsimp; omega, by dsimp at hx_in hxeq ⊢; omega, by dsimp at hx_in hxeq ⊢; omega⟩
      have hdist : distF (x + e.2.1, y + e.2.2, e.1) + 1 = distF (x, y, s) := by
        unfold distF plateauDist
        dsimp only
        have h1 := hprop.2.1
        have h2 := hprop.2.2.1
        have h3 := hprop.2.2.2
        dsimp only [p] at h1 hx_in
        omega
      have hne_uv : (x, y, s) ≠ (x + e.2.1, y + e.2.2, e.1) := by
        intro heq
        have hdeq := congrArg distF heq
        omega
      exact ⟨(x + e.2.1, y + e.2.2, e.1), (adj_of_E hprop.1 hne_uv).symm, hdist⟩

private lemma exists_walk_distF (n : ℕ) :
    ∀ v : ℤ × ℤ × Fin 12, distF v = n → ∃ w : G.Walk v0 v, w.length = n := by
  induction n with
  | zero =>
    intro v hv
    have hv0 : v = v0 := by
      rcases v with ⟨x, y, s⟩
      by_contra hne
      obtain ⟨u, _, hu⟩ := exists_desc (x, y, s) hne
      omega
    subst hv0
    exact ⟨SimpleGraph.Walk.nil, rfl⟩
  | succ n ih =>
    intro v hv
    have hne : v ≠ v0 := by
      rintro rfl
      have h0 : distF v0 = 0 := by decide
      omega
    obtain ⟨u, huv, hdu⟩ := exists_desc v hne
    obtain ⟨w, hw⟩ := ih u (by omega)
    exact ⟨w.append (SimpleGraph.Walk.cons huv SimpleGraph.Walk.nil), by simp [hw]⟩

private lemma dist_eq_distF (v : ℤ × ℤ × Fin 12) : G.dist v0 v = distF v := by
  obtain ⟨w, hw⟩ := exists_walk_distF (distF v) v rfl
  have hle : G.dist v0 v ≤ distF v := hw ▸ SimpleGraph.dist_le w
  have hreach : G.Reachable v0 v := ⟨w⟩
  obtain ⟨w', hw'⟩ := hreach.exists_walk_length_eq_dist
  have hge : distF v ≤ G.dist v0 v := by
    have h1 := distF_le_walk_length w'
    have h0 : distF v0 = 0 := by decide
    rw [h0, zero_add, hw'] at h1
    exact h1
  exact le_antisymm hle hge

private def fiberCount (p : ℕ × ℤ × ℤ) (n : ℕ) : ℕ :=
  if n < p.1 then 0 else if n = p.1 then (p.2.2 - p.2.1 + 1).toNat else 2

private noncomputable def xFiber (p : ℕ × ℤ × ℤ) (n : ℕ) : Finset ℤ :=
  if n < p.1 then ∅
  else if n = p.1 then Finset.Icc p.2.1 p.2.2
  else {p.2.1 - ((n - p.1 : ℕ) : ℤ), p.2.2 + ((n - p.1 : ℕ) : ℤ)}

private lemma mem_xFiber_iff (y : ℤ) (s : Fin 12) (n : ℕ) (x : ℤ) :
    x ∈ xFiber (params y s) n ↔ distF (x, y, s) = n := by
  set p := params y s
  have hLR : p.2.1 ≤ p.2.2 := params_L_le_R y s
  unfold xFiber distF plateauDist
  dsimp only [p] at hLR ⊢
  split_ifs with hlt heq
  · simp only [Finset.notMem_empty, false_iff]
    omega
  · subst heq
    simp only [Finset.mem_Icc]
    omega
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    omega

private lemma card_xFiber (y : ℤ) (s : Fin 12) (n : ℕ) :
    (xFiber (params y s) n).card = fiberCount (params y s) n := by
  set p := params y s
  have hLR : p.2.1 ≤ p.2.2 := params_L_le_R y s
  unfold xFiber fiberCount
  split_ifs with hlt heq
  · simp
  · rw [Int.card_Icc]; omega
  · rw [Finset.card_pair]; omega

private lemma params_d_ge_y (y : ℤ) (s : Fin 12) : y.natAbs ≤ (params y s).1 + 1 := by
  have hp : ∀ s : Fin 12, 8 ≤ (tblPos s).1 := by decide
  have hn : ∀ s : Fin 12, 5 ≤ (tblNeg s).1 := by decide
  unfold params
  split_ifs with h1 h2
  · subst h1; simp
  · have := hp s; dsimp only; omega
  · have := hn s; dsimp only; omega

private noncomputable def aComp (n : ℕ) : ℕ :=
  ∑ y ∈ Finset.Icc (-(n + 1 : ℤ)) (n + 1), ∑ s : Fin 12, fiberCount (params y s) n

private lemma a_eq_aComp (n : ℕ) : a n = aComp n := by
  unfold a aComp
  let S : Finset (ℤ × ℤ × Fin 12) :=
    (Finset.Icc (-(n + 1 : ℤ)) (n + 1)).biUnion fun y =>
      (Finset.univ : Finset (Fin 12)).biUnion fun s =>
        (xFiber (params y s) n).image fun x => (x, y, s)
  have hset : {v : ℤ × ℤ × Fin 12 | G.dist v0 v = n} = (S : Set (ℤ × ℤ × Fin 12)) := by
    ext ⟨x, y, s⟩
    simp only [Set.mem_ofPred_eq, dist_eq_distF, Finset.mem_coe, S, Finset.mem_biUnion,
      Finset.mem_Icc, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    constructor
    · intro h
      have hy : y.natAbs ≤ n + 1 := by
        have h1 := params_d_ge_y y s
        have h2 : (params y s).1 ≤ distF (x, y, s) := by
          unfold distF plateauDist; dsimp only; omega
        omega
      refine ⟨y, ⟨by omega, by omega⟩, s, x, (mem_xFiber_iff y s n x).mpr h, rfl, rfl, rfl⟩
    · rintro ⟨y', _, s', x', hx', rfl, rfl, rfl⟩
      exact (mem_xFiber_iff y' s' n x').mp hx'
  rw [hset, Set.ncard_coe_finset]
  dsimp only [S]
  rw [Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).1), card_xFiber]
    · intro s₁ _ s₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv1
      obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv2
      exact hne (Prod.mk.inj (Prod.mk.inj h).2).2.symm
  · intro y₁ _ y₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨_, _, hv1'⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨_, _, hv2'⟩ := Finset.mem_biUnion.mp hv2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hv1'
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hv2'
    exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm

private def halfSum (tbl : Fin 12 → ℕ × ℤ × ℤ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12,
    let p := tbl s
    fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) n

private lemma sum_Icc_symm (f : ℤ → ℕ) (m : ℕ) :
    (∑ y ∈ Finset.Icc (-(m : ℤ)) (m : ℤ), f y) =
      f 0 + (∑ k ∈ Finset.range m, f ((k : ℤ) + 1)) +
      (∑ k ∈ Finset.range m, f (-((k : ℤ) + 1))) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hset : Finset.Icc (-((m + 1 : ℕ) : ℤ)) ((m + 1 : ℕ) : ℤ) =
        insert (-((m + 1 : ℕ) : ℤ)) (insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ))) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot1 : -((m + 1 : ℕ) : ℤ) ∉ insert ((m + 1 : ℕ) : ℤ) (Finset.Icc (-(m : ℤ)) (m : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]
      omega
    have hnot2 : ((m + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(m : ℤ)) (m : ℤ) := by
      simp only [Finset.mem_Icc]
      omega
    rw [hset, Finset.sum_insert hnot1, Finset.sum_insert hnot2,
      ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; rfl
    rw [h1]
    omega

private lemma aComp_split (n : ℕ) :
    aComp n = (∑ s : Fin 12, fiberCount (tbl0 s) n) + halfSum tblPos n + halfSum tblNeg n := by
  unfold aComp halfSum
  have hcast : Finset.Icc (-(n + 1 : ℤ)) (n + 1) =
      Finset.Icc (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) := by
    push_cast
    rfl
  rw [hcast, sum_Icc_symm (fun y => ∑ s : Fin 12, fiberCount (params y s) n) (n + 1)]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Finset.sum_congr rfl fun s _ => ?_
    simp [params]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    have hp : params ((k : ℤ) + 1) s =
        ((tblPos s).1 + 12 * k, (tblPos s).2.1 - 3 * (k : ℤ), (tblPos s).2.2 + 3 * (k : ℤ)) := by
      unfold params
      have h1 : (k : ℤ) + 1 ≠ 0 := by omega
      have h2 : (0 : ℤ) < (k : ℤ) + 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      ext <;> dsimp <;> omega
    rw [hp]
  · refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun s _ => ?_
    have hn : params (-((k : ℤ) + 1)) s =
        ((tblNeg s).1 + 12 * k, (tblNeg s).2.1 - 3 * (k : ℤ), (tblNeg s).2.2 + 3 * (k : ℤ)) := by
      unfold params
      have h1 : -((k : ℤ) + 1) ≠ 0 := by omega
      have h2 : ¬ (0 : ℤ) < -((k : ℤ) + 1) := by omega
      simp only [h1, h2, ↓reduceIte]
      ext <;> dsimp <;> omega
    rw [hn]

private lemma halfSum_step (tbl : Fin 12 → ℕ × ℤ × ℤ) (a₀ : ℕ)
    (hcover : ∀ r : ℕ, r < 12 → ∃! s : Fin 12, (tbl s).1 = a₀ + r)
    (hLR : ∀ s : Fin 12, (tbl s).2.1 ≤ (tbl s).2.2)
    (n : ℕ) (hn : a₀ ≤ n) :
    halfSum tbl (n + 12) = halfSum tbl n + 30 := by
  have hfc_zero : ∀ s : Fin 12, ∀ k : ℕ, n + 1 ≤ k →
      fiberCount ((tbl s).1 + 12 * k, (tbl s).2.1 - 3 * (k : ℤ), (tbl s).2.2 + 3 * (k : ℤ)) n = 0 := by
    intro s k hk
    unfold fiberCount
    rw [if_pos (by omega)]
  have hfc_zero' : ∀ s : Fin 12, ∀ k : ℕ, n + 2 ≤ k →
      fiberCount ((tbl s).1 + 12 * k, (tbl s).2.1 - 3 * (k : ℤ), (tbl s).2.2 + 3 * (k : ℤ)) (n + 12) = 0 := by
    intro s k hk
    unfold fiberCount
    rw [if_pos (by omega)]
  have htrim : halfSum tbl (n + 12) =
      ∑ k ∈ Finset.range (n + 2), ∑ s : Fin 12,
        let p := tbl s
        fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) (n + 12) := by
    unfold halfSum
    symm
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
    simp only [Finset.mem_range] at hk hnot
    exact Finset.sum_eq_zero fun s _ => hfc_zero' s k (by omega)
  rw [htrim, Finset.sum_range_succ']
  unfold halfSum
  have hshift :
      (∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12,
        fiberCount ((tbl s).1 + 12 * (k + 1), (tbl s).2.1 - 3 * ((k + 1 : ℕ) : ℤ),
          (tbl s).2.2 + 3 * ((k + 1 : ℕ) : ℤ)) (n + 12)) =
      (∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12,
        fiberCount ((tbl s).1 + 12 * k, (tbl s).2.1 - 3 * (k : ℤ),
          (tbl s).2.2 + 3 * (k : ℤ)) n) +
      (∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12,
        if n = (tbl s).1 + 12 * k then 6 else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    have hlr := hLR s
    unfold fiberCount
    dsimp only
    split_ifs <;> omega
  have hbase :
      (∑ s : Fin 12, fiberCount ((tbl s).1 + 12 * 0, (tbl s).2.1 - 3 * ((0 : ℕ) : ℤ),
        (tbl s).2.2 + 3 * ((0 : ℕ) : ℤ)) (n + 12)) = 24 := by
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin 12)),
        fiberCount ((tbl s).1 + 12 * 0, (tbl s).2.1 - 3 * ((0 : ℕ) : ℤ),
          (tbl s).2.2 + 3 * ((0 : ℕ) : ℤ)) (n + 12) = 2 := by
      intro s _
      have hs_lt : (tbl s).1 < a₀ + 12 := by
        by_contra hge
        -- Every s must be one of the 12 unique witnesses
        let f : Fin 12 → Fin 12 := fun r => (hcover r.val r.isLt).choose
        have hf_spec : ∀ r : Fin 12, (tbl (f r)).1 = a₀ + r.val :=
          fun r => (hcover r.val r.isLt).choose_spec.1
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ heq
          have h1 := hf_spec r₁
          have h2 := hf_spec r₂
          rw [heq] at h1
          exact Fin.ext (by omega)
        have hf_surj : Function.Surjective f := Finite.injective_iff_surjective.mp hf_inj
        obtain ⟨r, hr⟩ := hf_surj s
        have := hf_spec r
        rw [hr] at this
        have := r.isLt
        omega
      unfold fiberCount
      rw [if_neg (by omega), if_neg (by omega)]
    rw [Finset.sum_congr rfl hterm]
    simp
  have hhit :
      (∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12, if n = (tbl s).1 + 12 * k then 6 else 0) = 6 := by
    let r := (n - a₀) % 12
    have hr : r < 12 := Nat.mod_lt _ (by decide)
    obtain ⟨s₀, hs₀, huniq⟩ := hcover r hr
    let k₀ := (n - a₀) / 12
    have hk₀_lt : k₀ < n + 1 := by
      have : k₀ ≤ n - a₀ := Nat.div_le_self _ _
      omega
    have heq₀ : n = (tbl s₀).1 + 12 * k₀ := by
      have hdiv : 12 * k₀ + r = n - a₀ := Nat.div_add_mod (n - a₀) 12
      omega
    rw [Finset.sum_eq_single k₀]
    · rw [Finset.sum_eq_single s₀]
      · rw [if_pos heq₀]
      · intro s _ hne
        rw [if_neg]
        intro heq
        have hs_eq : (tbl s).1 = a₀ + r := by omega
        exact hne (huniq s hs_eq)
      · intro h; exact absurd (Finset.mem_univ s₀) h
    · intro k _ hkne
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [if_neg]
      intro heq
      have hs_lt : (tbl s).1 < a₀ + 12 ∧ a₀ ≤ (tbl s).1 := by
        let f : Fin 12 → Fin 12 := fun r' => (hcover r'.val r'.isLt).choose
        have hf_spec : ∀ r' : Fin 12, (tbl (f r')).1 = a₀ + r'.val :=
          fun r' => (hcover r'.val r'.isLt).choose_spec.1
        have hf_inj : Function.Injective f := by
          intro r₁ r₂ h
          have h1 := hf_spec r₁
          have h2 := hf_spec r₂
          rw [h] at h1
          exact Fin.ext (by omega)
        obtain ⟨r', hr'⟩ := (Finite.injective_iff_surjective.mp hf_inj) s
        have := hf_spec r'
        rw [hr'] at this
        have := r'.isLt
        omega
      have hk_eq : k = k₀ := by
        dsimp [k₀]
        omega
      exact hkne hk_eq
    · intro h; exact absurd (Finset.mem_range.mpr hk₀_lt) h
  rw [hshift, hbase, hhit]

private lemma a_shift12 (n : ℕ) (hn : 8 ≤ n) : a (n + 12) = a n + 60 := by
  rw [a_eq_aComp, a_eq_aComp, aComp_split, aComp_split]
  have h0_le : ∀ s : Fin 12, (tbl0 s).1 < 8 := by decide
  have hy0 : (∑ s : Fin 12, fiberCount (tbl0 s) (n + 12)) =
      ∑ s : Fin 12, fiberCount (tbl0 s) n := by
    refine Finset.sum_congr rfl fun s _ => ?_
    have hs := h0_le s
    unfold fiberCount
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  have hcov_pos : ∀ r : ℕ, r < 12 → ∃! s : Fin 12, (tblPos s).1 = 8 + r := by
    intro r hr
    interval_cases r
    · exact ⟨0, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨1, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨2, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨4, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨6, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨8, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨10, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨11, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨9, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨7, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨5, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
    · exact ⟨3, by decide, fun s hs => by fin_cases s <;> simp_all [tblPos]⟩
  have hcov_neg : ∀ r : ℕ, r < 12 → ∃! s : Fin 12, (tblNeg s).1 = 5 + r := by
    intro r hr
    interval_cases r
    · exact ⟨3, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨5, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨7, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨9, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨11, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨10, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨8, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨6, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨4, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨2, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨1, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
    · exact ⟨0, by decide, fun s hs => by fin_cases s <;> simp_all [tblNeg]⟩
  have hLR_pos : ∀ s : Fin 12, (tblPos s).2.1 ≤ (tblPos s).2.2 := by decide
  have hLR_neg : ∀ s : Fin 12, (tblNeg s).2.1 ≤ (tblNeg s).2.2 := by decide
  have hpos := halfSum_step tblPos 8 hcov_pos hLR_pos n hn
  have hneg := halfSum_step tblNeg 5 hcov_neg hLR_neg n (by omega)
  rw [hy0, hpos, hneg]
  omega

private def aFast (n : ℕ) : ℕ :=
  (∑ s : Fin 12, fiberCount (tbl0 s) n) +
  (∑ k ∈ Finset.range 3, ∑ s : Fin 12,
    let p := tblPos s
    fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) n) +
  (∑ k ∈ Finset.range 3, ∑ s : Fin 12,
    let p := tblNeg s
    fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) n)

private lemma a_eq_aFast (n : ℕ) (hn : n ≤ 27) : a n = aFast n := by
  rw [a_eq_aComp, aComp_split]
  unfold aFast halfSum
  have htrim : ∀ tbl : Fin 12 → ℕ × ℤ × ℤ,
      (∑ k ∈ Finset.range (n + 1), ∑ s : Fin 12,
        let p := tbl s
        fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) n) =
      (∑ k ∈ Finset.range 3, ∑ s : Fin 12,
        let p := tbl s
        fiberCount (p.1 + 12 * k, p.2.1 - 3 * (k : ℤ), p.2.2 + 3 * (k : ℤ)) n) := by
    intro tbl
    have hzero : ∀ k : ℕ, 3 ≤ k → ∀ s : Fin 12,
        fiberCount ((tbl s).1 + 12 * k, (tbl s).2.1 - 3 * (k : ℤ), (tbl s).2.2 + 3 * (k : ℤ)) n = 0 := by
      intro k hk s
      unfold fiberCount
      rw [if_pos (by omega)]
    by_cases h3 : 3 ≤ n + 1
    · symm
      refine Finset.sum_subset (Finset.range_mono h3) fun k hk hnot => ?_
      simp only [Finset.mem_range] at hk hnot
      exact Finset.sum_eq_zero fun s _ => hzero k (by omega) s
    · refine Finset.sum_subset (Finset.range_mono (by omega)) fun k hk hnot => ?_
      simp only [Finset.mem_range] at hk hnot
      refine Finset.sum_eq_zero fun s _ => ?_
      unfold fiberCount
      rw [if_pos (by omega)]
  rw [htrim tblPos, htrim tblNeg]

private def aVals : Array ℕ :=
  #[1, 5, 11, 16, 20, 26, 30, 34, 40, 44, 49, 55, 60, 65, 71, 76, 80, 86, 90, 94,
    100, 104, 109, 115, 120, 125, 131, 136]

private lemma aFast_eq_aVals :
    (List.range 28).all (fun n => decide (aFast n = aVals[n]!)) = true := by
  decide

private lemma aVals_rec :
    (List.range 19).all (fun j =>
      let n := j + 9
      decide ((aVals[n]! : ℤ) = aVals[n - 1]! + aVals[n - 2]! - 2 * aVals[n - 4]! +
        aVals[n - 6]! + aVals[n - 7]! - aVals[n - 8]!)) = true := by
  decide

private lemma a_eq_aVals (n : ℕ) (hn : n ≤ 27) : a n = aVals[n]! := by
  rw [a_eq_aFast n hn]
  have h := List.all_eq_true.mp aFast_eq_aVals n (List.mem_range.mpr (by omega))
  simpa using h

end A314098Proof

theorem OMA.solution : OMA.R_oeis_a314098_R1.H2 := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h27 : n ≤ 27
    · rw [A314098Proof.a_eq_aVals n h27,
        A314098Proof.a_eq_aVals (n - 1) (by omega),
        A314098Proof.a_eq_aVals (n - 2) (by omega),
        A314098Proof.a_eq_aVals (n - 4) (by omega),
        A314098Proof.a_eq_aVals (n - 6) (by omega),
        A314098Proof.a_eq_aVals (n - 7) (by omega),
        A314098Proof.a_eq_aVals (n - 8) (by omega)]
      have h := List.all_eq_true.mp A314098Proof.aVals_rec (n - 9) (List.mem_range.mpr (by omega))
      simp only [decide_eq_true_eq, show n - 9 + 9 = n by omega] at h
      exact h
    · let m := n - 12
      have hm16 : 16 ≤ m := by omega
      have hrec := ih m (by omega) (by omega)
      have h0 : a n = a m + 60 := by
        rw [show n = m + 12 by omega]
        exact A314098Proof.a_shift12 m (by omega)
      have h1 : a (n - 1) = a (m - 1) + 60 := by
        rw [show n - 1 = (m - 1) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 1) (by omega)
      have h2 : a (n - 2) = a (m - 2) + 60 := by
        rw [show n - 2 = (m - 2) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 2) (by omega)
      have h4 : a (n - 4) = a (m - 4) + 60 := by
        rw [show n - 4 = (m - 4) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 4) (by omega)
      have h6 : a (n - 6) = a (m - 6) + 60 := by
        rw [show n - 6 = (m - 6) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 6) (by omega)
      have h7 : a (n - 7) = a (m - 7) + 60 := by
        rw [show n - 7 = (m - 7) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 7) (by omega)
      have h8 : a (n - 8) = a (m - 8) + 60 := by
        rw [show n - 8 = (m - 8) + 12 by omega]
        exact A314098Proof.a_shift12 (m - 8) (by omega)
      omega
