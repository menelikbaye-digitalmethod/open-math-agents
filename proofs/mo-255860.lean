import OMAStatements.S_mo_255860
import Mathlib

open OMA.S_mo_255860
namespace WalkProof
noncomputable section
open Classical
local instance ft (n : ℕ) : Fintype (SimpleGraph (V n)) := Fintype.ofFinite _
private def code {n : ℕ} (G : SimpleGraph (V n)) : ℝ := ((Fintype.equivFin _ G).val : ℝ)
private theorem cinj (n : ℕ) : Function.Injective (@code n) := by
  intro a b h
  apply (Fintype.equivFin _).injective
  apply Fin.ext
  exact Nat.cast_injective (R := ℝ) h
private def row {n : ℕ} (G : SimpleGraph (V n)) (t : ℕ) : Row n := fun j =>
  if t = 0 then initial n j else if j.val = t then code G else
    if h : t < n+2 then if j.val < t ∧ G.Adj ⟨t,h⟩ j then 2 else 0 else 0
private def rows {n : ℕ} (G : SimpleGraph (V n)) (t : ℕ) := ((List.range (t+1)).map (row G)).reverse
private def step {n : ℕ} (t : ℕ) (x : Row n) (e : SimpleGraph (V n)) :=
  row (if t = 0 then e else if h : t < n+2 then Function.invFun (@code n) (x ⟨t,h⟩) else e) (t+1)
private theorem push {n : ℕ} (p : PMF (SimpleGraph (V n))) (t : ℕ) (h : t < n+2) :
    path p step (t+1) = p.map (fun G => rows G (t+1)) := by
  induction t with
  | zero =>
    have hz (G : SimpleGraph (V n)) : row G 0 = initial n := by funext j; simp [row]
    simp [path, step, rows, List.range_succ, hz]
  | succ t ih =>
    rw [path, ih (by omega), PMF.bind_map]
    rw [← PMF.bind_pure_comp]
    congr 1
    funext G
    have eq : ∀ e, step (t+1) ((rows G (t+1)).headD (initial n)) e :: rows G (t+1) = rows G (t+2) := by
      intro e
      have hr : rows G (t+1) = row G (t+1) :: rows G t := by simp [rows, List.range_succ]
      have hs : rows G (t+2) = row G (t+2) :: rows G (t+1) := by simp [rows, List.range_succ]
      rw [hs, hr]
      simp [step, h, row, Function.leftInverse_invFun (cinj n) G]
    simp only [Function.comp_apply, eq]
    exact PMF.map_const _ _
private theorem read_rows {n : ℕ} (G : SimpleGraph (V n)) : readGraph (rows G (n+1)) = G := by
  classical
  have hm (i j : V n) : mat (rows G (n+1)) i j = row G i.val j := by
    simp [mat, rows, i.isLt]
  have low (i j : V n) (h : i < j) : row G i.val j = 0 := by
    have hv : i.val < j.val := h
    have hj : j ≠ 0 := by intro he; subst j; exact (not_lt_of_ge (Fin.zero_le _)) h
    simp [row, initial, hj, ne_of_gt hv, not_lt_of_ge hv.le, i.isLt]
  have high (i j : V n) (h : i < j) : row G j.val i = if G.Adj i j then 2 else 0 := by
    have hv : i.val < j.val := h
    simp [row, show j.val ≠ 0 by omega, ne_of_lt hv, j.isLt, hv, G.adj_comm j i]
  ext i j
  change (i ≠ j ∧ (mat _ i j + mat _ j i)/2 = 1) ↔ G.Adj i j
  rw [hm, hm]
  rcases lt_trichotomy i j with h|rfl|h
  · rw [low _ _ h, high _ _ h]; by_cases ha : G.Adj i j <;> norm_num [ha, ne_of_lt h]
  · simp
  · rw [low _ _ h, high _ _ h, G.adj_comm j i]; by_cases ha : G.Adj i j <;> norm_num [ha, ne_of_gt h]
end
end WalkProof

theorem OMA.solution : type_of% @OMA.S_mo_255860.main := by
  intro n p
  constructor
  · refine ⟨_, inferInstance, p, WalkProof.step, ?_⟩
    rw [WalkProof.push p n (by omega), PMF.map_comp]
    simp only [Function.comp_def, WalkProof.read_rows]
    exact PMF.map_id p
  · intro Z h G he
    have hh := he 0 0
    simp [h, initial] at hh
