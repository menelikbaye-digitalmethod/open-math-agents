import OMAStatements.S_mo_130479
import Mathlib

/-!
Credit: @follperson with Codex for the shorter proof. A Codex worker (gpt-6.1-sol)
constructed the derivative argument. The coordinating agent (gpt-6.2-astra) verified
and submitted it. The original Lean proof was contributed by Marcus Buffett.

At a local maximum, the derivative along a feasible transfer of mass from i to j is
nonpositive. Directly differentiating the finite quadratic sum gives nbSum(j)-nbSum(i).
This replaces the explicit quadratic expansion and epsilon estimates in the previous proof.

The feasible-direction construction is adapted from the previously merged proof (Apache-2.0):
https://github.com/lefttosolve2/open-math-agents/blob/23e87db405465498ddc674904f9b2640ded11096/proofs/mo-130479.lean
The mathematical argument originates in Pedro Martins Rodrigues's question:
https://mathoverflow.net/questions/130479
-/

namespace OMA.P130479

open OMA.S_mo_130479 Filter Topology

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma key (x : Fin n → ℝ) (hxs : x ∈ simplex n) (hx : IsLocalMaxOn (f G) (simplex n) x)
    (i j : Fin n) (hi : 0 < x i) : nbSum G x j ≤ nbSum G x i := by
  by_cases hij : i = j
  · subst hij; exact le_rfl
  set v : Fin n → ℝ := fun a => (if a = j then 1 else 0) - (if a = i then 1 else 0) with hv
  have hmem : ∀ ε ∈ Set.Ioo (0 : ℝ) (x i), x + ε • v ∈ simplex n := by
    rintro ε ⟨h0, h1⟩
    refine ⟨fun a => ?_, ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv]
      have := hxs.1 a
      by_cases ha : a = i
      · subst ha; simp only [if_neg hij, if_true]; linarith
      · simp only [if_neg ha]; split_ifs <;> nlinarith
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hv, Finset.sum_add_distrib,
        ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
        hxs.2]
      ring
  have ht : Tendsto (fun ε : ℝ => x + ε • v) (𝓝[>] 0) (𝓝[simplex n] x) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · apply tendsto_nhdsWithin_of_tendsto_nhds
      have : Continuous fun ε : ℝ => x + ε • v := continuous_const.add (continuous_id.smul continuous_const)
      simpa using this.tendsto 0
    · filter_upwards [Ioo_mem_nhdsGT hi] with ε hε using hmem ε hε
  have hloc : IsLocalMaxOn (fun ε : ℝ => f G (x + ε • v)) (Set.Ioi 0) 0 := by
    change ∀ᶠ ε in 𝓝[>] (0 : ℝ), f G (x + ε • v) ≤ f G (x + 0 • v)
    simpa using ht.eventually hx
  have d (a : Fin n) : HasDerivAt (fun t : ℝ => x a + t * v a) (v a) 0 := by
    convert! ((hasDerivAt_id (0 : ℝ)).mul_const (v a)).const_add (x a) using 1 <;> simp
  have hd0 := ((HasDerivAt.fun_sum (u := Finset.univ) fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun b _ =>
      ((d a).mul (d b)).const_mul (if G.Adj a b then (1 : ℝ) else 0))).const_mul (1/2 : ℝ)
  have he : (1/2 : ℝ) * ∑ a, ∑ b, (if G.Adj a b then (1 : ℝ) else 0) *
      (v a * x b + x a * v b) = nbSum G x j - nbSum G x i := by
    simp [hv, mul_add, mul_sub, sub_mul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, nbSum, Finset.sum_filter, G.adj_comm]
    ring
  have hd : HasDerivAt (fun ε : ℝ => f G (x + ε • v))
      (nbSum G x j - nbSum G x i) 0 := by
    simpa only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, mul_assoc, zero_mul, add_zero, he] using hd0
  have hd' := hloc.hasFDerivWithinAt_nonpos hd.hasFDerivAt.hasFDerivWithinAt
    (show (1 : ℝ) ∈ posTangentConeAt (Set.Ioi 0) (0 : ℝ) by
      simp [one_mem_posTangentConeAt_iff_mem_closure])
  simpa using hd'

end OMA.P130479

open OMA.S_mo_130479 OMA.P130479 in
theorem OMA.solution : type_of% @OMA.S_mo_130479.main := by
  intro n G _ x hxs hx
  exact ⟨fun i j hi => key G x hxs hx i j hi,
    fun i j hi hj => le_antisymm (key G x hxs hx j i hj) (key G x hxs hx i j hi)⟩
