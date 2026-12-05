import OMAStatements.S_mo_289732
import Mathlib.Tactic.NormDet

namespace SubdividedClaw

open Matrix Polynomial

def branch (i j : Fin 7) : Prop :=
  (i = 0 ∧ 1 ≤ j.val ∧ j.val ≤ 3) ∨
    (1 ≤ i.val ∧ i.val ≤ 3 ∧ j.val = i.val + 3)

def tree : SimpleGraph (Fin 7) where
  Adj i j := branch i j ∨ branch j i
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨by unfold branch; decide⟩

instance : DecidableRel tree.Adj := fun i j => by
  unfold tree branch
  infer_instance

lemma degs : ∀ i : Fin 7, tree.degree i = ![3, 2, 2, 2, 1, 1, 1] i := by
  decide

lemma isTree : tree.IsTree := by
  have reach (v : Fin 7) : tree.Reachable 0 v := by
    fin_cases v
    · exact .refl _
    · exact SimpleGraph.Adj.reachable (by decide : tree.Adj 0 1)
    · exact SimpleGraph.Adj.reachable (by decide : tree.Adj 0 2)
    · exact SimpleGraph.Adj.reachable (by decide : tree.Adj 0 3)
    · exact (SimpleGraph.Adj.reachable (by decide : tree.Adj 0 1)).trans
        (SimpleGraph.Adj.reachable (by decide : tree.Adj 1 4))
    · exact (SimpleGraph.Adj.reachable (by decide : tree.Adj 0 2)).trans
        (SimpleGraph.Adj.reachable (by decide : tree.Adj 2 5))
    · exact (SimpleGraph.Adj.reachable (by decide : tree.Adj 0 3)).trans
        (SimpleGraph.Adj.reachable (by decide : tree.Adj 3 6))
  apply SimpleGraph.isTree_iff_connected_and_card.mpr
  refine ⟨⟨fun u v => (reach u).symm.trans (reach v)⟩, ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  decide

lemma noCenter : ¬ ∃ c : Fin 7, ∀ u v : Fin 7,
    tree.Adj u v ↔ ((u = c ∧ v ≠ c) ∨ (v = c ∧ u ≠ c)) := by
  decide

def pencil {R : Type*} [CommRing R] (x : R) : Matrix (Fin 7) (Fin 7) R :=
  !![x - 3, 1, 1, 1, 0, 0, 0;
     1, x - 2, 0, 0, 1, 0, 0;
     1, 0, x - 2, 0, 0, 1, 0;
     1, 0, 0, x - 2, 0, 0, 1;
     0, 1, 0, 0, x - 1, 0, 0;
     0, 0, 1, 0, 0, x - 1, 0;
     0, 0, 0, 1, 0, 0, x - 1]

set_option maxHeartbeats 2000000 in
lemma pencil_det {R : Type*} [CommRing R] (x : R) :
    (pencil x).det = x * (x ^ 2 - 3 * x + 1) ^ 2 * (x ^ 2 - 6 * x + 7) := by
  unfold pencil
  eval_det
  ring

set_option maxHeartbeats 1000000 in
lemma poly : (tree.lapMatrix ℝ).charpoly =
    X * (X ^ 2 - 3 * X + 1) ^ 2 * (X ^ 2 - 6 * X + 7) := by
  rw [Matrix.charpoly, ← pencil_det]
  congr 1
  ext i j : 1
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.charmatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      Matrix.diagonal_apply, degs, SimpleGraph.adjMatrix, tree, branch, pencil,
      Matrix.cons_val, map_ofNat]

lemma factor (a b s p : ℝ) (hs : a + b = s) (hp : a * b = p) :
    X ^ 2 - C s * X + C p = (X - C a) * (X - C b) := by
  apply Polynomial.funext
  intro x
  simp
  linear_combination x * hs - hp

lemma abundance : 7 < 4 * (tree.lapMatrix ℝ).charpoly.roots.count
    (OMA.S_mo_289732.mu2 tree) := by
  let a := (3 - Real.sqrt 5) / 2
  let b := (3 + Real.sqrt 5) / 2
  let c := 3 - Real.sqrt 2
  let d := 3 + Real.sqrt 2
  have hab : X ^ 2 - 3 * X + 1 = (X - C a) * (X - C b) := by
    simpa only [map_ofNat, map_one] using factor a b 3 1 (by dsimp [a, b]; ring)
      (by dsimp [a, b]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)])
  have hcd : X ^ 2 - 6 * X + 7 = (X - C c) * (X - C d) := by
    simpa only [map_ofNat] using factor c d 6 7 (by dsimp [c, d]; ring)
      (by dsimp [c, d]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)])
  have hr : (tree.lapMatrix ℝ).charpoly.roots =
      {0} + 2 • ({a} + {b}) + ({c} + {d} : Multiset ℝ) := by
    rw [poly, hab, hcd]
    simp [roots_mul, X_sub_C_ne_zero, roots_pow]
  have hs5 : 1 < Real.sqrt 5 := by norm_num [Real.lt_sqrt]
  have ht5 : Real.sqrt 5 < 3 := by norm_num [Real.sqrt_lt']
  have ht2 : Real.sqrt 2 < 2 := by norm_num [Real.sqrt_lt']
  have ha : 0 < a := by dsimp [a]; linarith
  have h1 : a < 1 := by dsimp [a]; linarith
  have hb : a < b := by dsimp [a, b]; linarith
  have hc : a < c := by dsimp [c]; linarith
  have hd : a < d := by dsimp [d]; linarith [Real.sqrt_nonneg 2]
  have hmu : OMA.S_mo_289732.mu2 tree = a := by
    apply IsLeast.csInf_eq
    constructor
    · exact ⟨by simp [hr, two_smul], ha⟩
    · intro y hy
      obtain ⟨hy, hpos⟩ := hy
      simp only [hr, two_smul, Multiset.mem_add, Multiset.mem_singleton] at hy
      rcases hy with ((h | (h | h) | (h | h)) | h | h) <;> subst y <;> linarith
  rw [hmu, hr]
  simp [two_smul, ne_of_lt hb, ne_of_lt hc, ne_of_lt hd, ne_of_gt ha]

end SubdividedClaw

open SubdividedClaw

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289732.main) := by
  intro claim
  exact noCenter (claim 7 (by decide) tree isTree abundance)
