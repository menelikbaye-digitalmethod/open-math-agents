import OMAStatements.S_mo_366630
import Mathlib.Algebra.BigOperators.Fin

open SimpleGraph

theorem OMA.solution : type_of% @OMA.S_mo_366630.main := by
  intro n hn
  let G := starGraph (0 : Fin (n * n + 1))
  let f : Fin (n * n + 1) → ℝ := fun i => if i = 0 then n else 1
  refine ⟨G, inferInstanceAs (DecidableRel (starGraph (0 : Fin (n * n + 1))).Adj), ?_, f, ?_, ?_⟩
  · intro v w hw
    have h := (isTree_starGraph (0 : Fin (n * n + 1))).isAcyclic
    have hp := (h.isPath_iff_isTrail w).mpr hw
    have := h.subsingleton_path v v
    have eq : (⟨w, hp⟩ : G.Path v v) = ⟨.nil, .nil⟩ := Subsingleton.elim _ _
    exact congrArg (fun p : G.Path v v => p.val.length) eq
  · intro hf
    have h := congrFun hf 0
    simp [f, Nat.ne_of_gt hn] at h
  · funext i
    refine Fin.cases ?_ (fun j => ?_) i <;>
      simp [G, f, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, adjMatrix_apply,
        Ne.symm (Fin.succ_ne_zero _), starGraph_adj, Pi.smul_apply, smul_eq_mul]
