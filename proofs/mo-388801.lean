import OMAStatements.S_mo_388801

-- Problem: An operator-norm inequality for a regular uniform hypergraph
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_388801.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open scoped BigOperators
open OMA.S_mo_388801

namespace MO388801

def edges : Finset (Fin 3 → Fin 3) := {id}

theorem incident (v : Fin 3) :
    edges.filter (fun e => v ∈ Finset.univ.image e) = edges := by
  simp [edges]

theorem ordered : ∀ e ∈ edges, StrictMono e := by
  intro e he
  have h : e = id := Finset.mem_singleton.mp he
  subst e
  exact strictMono_id

theorem degree (v : Fin 3) :
    (edges.filter (fun e => v ∈ Finset.univ.image e)).card = 1 := by
  rw [incident]
  exact Finset.card_singleton _

theorem coordinates {x : Fin 3 → ℂ} {z : ℂ}
    (h : ∀ v, (∑ e ∈ edges.filter (fun e => v ∈ Finset.univ.image e),
      ∏ j ∈ Finset.univ.filter (fun j => e j ≠ v), x (e j)) = z * x v ^ (3 - 1)) :
    x 1 * x 2 = z * x 0 ^ 2 ∧ x 0 * x 2 = z * x 1 ^ 2 ∧
      x 0 * x 1 = z * x 2 ^ 2 := by
  have h0 : Finset.univ.filter (fun j : Fin 3 => j ≠ 0) = {1, 2} := by decide
  have h1 : Finset.univ.filter (fun j : Fin 3 => j ≠ 1) = {0, 2} := by decide
  have h2 : Finset.univ.filter (fun j : Fin 3 => j ≠ 2) = {0, 1} := by decide
  have n12 : (1 : Fin 3) ≠ 2 := by decide
  have n02 : (0 : Fin 3) ≠ 2 := by decide
  have n01 : (0 : Fin 3) ≠ 1 := by decide
  simp only [incident] at h
  exact ⟨by simpa [edges, h0, n12] using h 0,
    by simpa [edges, h1, n02] using h 1,
    by simpa [edges, h2, n01] using h 2⟩

theorem eigen_one : Eigen edges 1 := by
  refine ⟨fun _ => 1, ⟨0, one_ne_zero⟩, ?_⟩
  intro v
  rw [incident]
  simp [edges]

theorem eigen_bound {z : ℂ} (hz : Eigen edges z) : ‖z‖ ≤ 1 := by
  obtain ⟨x, ⟨v, hv⟩, hx⟩ := hz
  obtain ⟨h0, h1, h2⟩ := coordinates hx
  let a := ‖x 0‖
  let b := ‖x 1‖
  let c := ‖x 2‖
  have e0 : b * c = ‖z‖ * a ^ 2 := by
    simpa only [norm_mul, norm_pow] using congrArg (fun w : ℂ => ‖w‖) h0
  have e1 : a * c = ‖z‖ * b ^ 2 := by
    simpa only [norm_mul, norm_pow] using congrArg (fun w : ℂ => ‖w‖) h1
  have e2 : a * b = ‖z‖ * c ^ 2 := by
    simpa only [norm_mul, norm_pow] using congrArg (fun w : ℂ => ‖w‖) h2
  have hcoord (i : Fin 3) : ‖x i‖ ^ 2 ≤ a ^ 2 + b ^ 2 + c ^ 2 := by
    fin_cases i <;> dsimp [a, b, c] <;>
      linarith only [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖, sq_nonneg ‖x 2‖]
  have hpos := lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hv)) (hcoord v)
  by_contra! hgt
  nlinarith only [e0, e1, e2, sq_nonneg (a - b), sq_nonneg (b - c),
    sq_nonneg (c - a), mul_pos (sub_pos.mpr hgt) hpos]

theorem radius : IsRadius edges 1 := by
  exact ⟨⟨1, eigen_one, norm_one⟩, fun _ hz => eigen_bound hz⟩

def row (j v : Fin 3) : ℂ := if v = j then 1 else 0

theorem row_norm (j : Fin 3) : UniformL2 (row j) = Real.sqrt (1 / 3) := by
  have entry (v : Fin 3) : ‖row j v‖ ^ 2 = (if v = j then 1 else 0 : ℝ) := by
    by_cases hv : v = j <;> simp [row, hv]
  simp [UniformL2, entry]

theorem violation :
    ¬ (‖∑ e ∈ edges, ∏ j, row j (e j)‖ ≤ (1 : ℝ) * 3 * ∏ j, UniformL2 (row j)) := by
  intro h
  let s := Real.sqrt (1 / 3 : ℝ)
  have hs : s ^ 2 = 1 / 3 := Real.sq_sqrt (by norm_num)
  have hdiag (j : Fin 3) : row j j = 1 := by simp [row]
  have hle : 1 ≤ 3 * s ^ 3 := by
    simpa [edges, row_norm, hdiag, s] using h
  have hc : 3 * s ^ 3 = s := by linear_combination 3 * s * hs
  rw [hc] at hle
  nlinarith only [hle, hs, sq_nonneg (s - 1)]

end MO388801

open MO388801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_388801.main) := by
  intro h
  exact violation (h 3 3 1 (by decide) (by decide) edges ordered degree 1 radius row)
