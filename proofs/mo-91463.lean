import OMAStatements.S_mo_91463

/-!
MathOverflow 91463: solutions of `x_j' = m_j / ∏_{k ≠ j} (x_j - x_k)` cannot stay distinct for all
time. The proof uses two conserved or monotone quantities, from the Lagrange interpolation
identities `∑_j x_j / q'(x_j) = 0` and `∑_j x_j^3 / q'(x_j) = 1` for four distinct nodes:
* `G = ∑_j x_j^2 / (2 m_j)` has `G' = ∑_j x_j / q'(x_j) = 0`, so it is constant, which bounds every
  `x_j^2` by `2 m_j G(0)`;
* `H = ∑_j x_j^4 / (4 m_j)` has `H' = ∑_j x_j^3 / q'(x_j) = 1`, so `H(t) = H(0) + t → ∞`.

Since the first bound keeps `H` bounded, the solution cannot exist (with distinct points) for all
`t ≥ 0`.
-/

namespace OMA.MO91463

open Finset

lemma prod_erase (y : Fin 4 → ℝ) :
    ∏ k ∈ univ.erase 0, (y 0 - y k) = (y 0 - y 1) * (y 0 - y 2) * (y 0 - y 3) ∧
    ∏ k ∈ univ.erase 1, (y 1 - y k) = (y 1 - y 0) * (y 1 - y 2) * (y 1 - y 3) ∧
    ∏ k ∈ univ.erase 2, (y 2 - y k) = (y 2 - y 0) * (y 2 - y 1) * (y 2 - y 3) ∧
    ∏ k ∈ univ.erase 3, (y 3 - y k) = (y 3 - y 0) * (y 3 - y 1) * (y 3 - y 2) := by
  have e0 : (univ.erase (0 : Fin 4)) = {1, 2, 3} := by decide
  have e1 : (univ.erase (1 : Fin 4)) = {0, 2, 3} := by decide
  have e2 : (univ.erase (2 : Fin 4)) = {0, 1, 3} := by decide
  have e3 : (univ.erase (3 : Fin 4)) = {0, 1, 2} := by decide
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp only [e0, e1, e2, e3]
    rw [prod_insert (by decide), prod_insert (by decide), prod_singleton]
    ring

end OMA.MO91463

open Finset OMA.MO91463 in
theorem OMA.solution : type_of% @OMA.S_mo_91463.main := by
  intro m hm x hx hd
  have hm0 : ∀ j, m j ≠ 0 := fun j => (hm j).ne'
  -- the derivative of `∑ c_j x_j^(n+1) / ((n+1) m_j)` is `∑_j x_j^n / q'(x_j)`
  have key : ∀ t, 0 ≤ t → ∀ n : ℕ,
      HasDerivAt (fun s => ∑ j, x s j ^ (n + 1) / ((n + 1) * m j))
        (∑ j, x t j ^ n / ∏ k ∈ univ.erase j, (x t j - x t k)) t := by
    intro t ht n
    refine (HasDerivAt.fun_sum fun j _ => ((hx t ht j).pow (n + 1)).div_const _).congr_deriv ?_
    refine sum_congr rfl fun j _ => ?_
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    set P := ∏ k ∈ univ.erase j, (x t j - x t k)
    push_cast
    rw [show (n + 1 : ℝ) * x t j ^ n * (m j / P) / ((n + 1) * m j) =
      x t j ^ n / P * (((n + 1) * m j) / ((n + 1) * m j)) by ring,
      div_self (mul_ne_zero hn (hm0 j)), mul_one]
  have hval : ∀ t, 0 ≤ t →
      (∑ j, x t j ^ 1 / ∏ k ∈ univ.erase j, (x t j - x t k)) = 0 ∧
      (∑ j, x t j ^ 3 / ∏ k ∈ univ.erase j, (x t j - x t k)) = 1 := by
    intro t ht
    have h := hd t ht
    obtain ⟨p0, p1, p2, p3⟩ := prod_erase (x t)
    have d : ∀ i j : Fin 4, i ≠ j → x t i - x t j ≠ 0 := fun i j hij => sub_ne_zero.2 (h hij)
    have d01 := d 0 1 (by decide); have d02 := d 0 2 (by decide); have d03 := d 0 3 (by decide)
    have d10 := d 1 0 (by decide); have d12 := d 1 2 (by decide); have d13 := d 1 3 (by decide)
    have d20 := d 2 0 (by decide); have d21 := d 2 1 (by decide); have d23 := d 2 3 (by decide)
    have d30 := d 3 0 (by decide); have d31 := d 3 1 (by decide); have d32 := d 3 2 (by decide)
    simp only [Fin.sum_univ_four, p0, p1, p2, p3]
    constructor <;> field_simp <;> ring
  -- mean value theorem on `[0, t]`
  have mvt : ∀ (F : ℝ → ℝ) (c : ℝ), (∀ t, 0 ≤ t → HasDerivAt F c t) →
      ∀ t, 0 < t → F t = F 0 + c * t := by
    intro F c hF t ht
    obtain ⟨ξ, -, hξ⟩ := exists_hasDerivAt_eq_slope F (fun _ => c) ht
      (fun s hs => (hF s hs.1).continuousAt.continuousWithinAt)
      (fun s hs => hF s hs.1.le)
    rw [sub_zero, eq_div_iff ht.ne'] at hξ
    linarith
  set G : ℝ → ℝ := fun s => ∑ j, x s j ^ (1 + 1) / ((1 + 1) * m j)
  set H : ℝ → ℝ := fun s => ∑ j, x s j ^ (3 + 1) / ((3 + 1) * m j)
  have hG : ∀ t, 0 ≤ t → HasDerivAt G 0 t := fun t ht => by
    have := key t ht 1
    push_cast at this
    rwa [(hval t ht).1] at this
  have hH : ∀ t, 0 ≤ t → HasDerivAt H 1 t := fun t ht => by
    have := key t ht 3
    push_cast at this
    rwa [(hval t ht).2] at this
  have hnn : ∀ s i, 0 ≤ x s i ^ (1 + 1) / ((1 + 1) * m i) := fun s i => by
    norm_num
    exact div_nonneg (sq_nonneg _) (by linarith [hm i])
  set E := G 0
  have hE0 : 0 ≤ E := sum_nonneg fun j _ => hnn 0 j
  -- each `x_j^4 / (4 m_j)` is at most `m_j E^2`
  have hbound : ∀ t, 0 < t → H t ≤ E ^ 2 * ∑ j, m j := by
    intro t ht
    have hGt : G t = E := by rw [mvt G 0 hG t ht]; ring
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    have hj : x t j ^ (1 + 1) / ((1 + 1) * m j) ≤ E := by
      rw [← hGt]
      exact single_le_sum (f := fun j => x t j ^ (1 + 1) / ((1 + 1) * m j))
        (fun i _ => hnn t i) (mem_univ j)
    have hmj := hm j
    rw [div_le_iff₀ (by positivity)] at hj
    rw [div_le_iff₀ (by positivity)]
    have h2 : 0 ≤ x t j ^ 2 := sq_nonneg _
    have : x t j ^ (3 + 1) = (x t j ^ 2) ^ 2 := by ring
    rw [this]
    norm_num at hj
    nlinarith [mul_le_mul hj hj h2 (by positivity)]
  set t := |E ^ 2 * ∑ j, m j - H 0| + 1
  have ht : 0 < t := by positivity
  have h1 := mvt H 1 hH t ht
  have h2 := hbound t ht
  have h3 := le_abs_self (E ^ 2 * ∑ j, m j - H 0)
  linarith
