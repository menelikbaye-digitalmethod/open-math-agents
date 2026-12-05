import FormalConjectures.Mathoverflow.«17560»

/-! Shorter proof of `Mathoverflow17560.mathoverflow_17560.variants.all_nats`.

Reused from the incumbent proof: the overall strategy (the `m`-th forward difference of `s ↦ s ^ x` is an integer
at integer points, and by iterating the mean value theorem it equals the `m`-th derivative at some point `t`); the
formula `(∏ i ∈ range k, (x - i)) * s ^ (x - k)` for the `k`-th derivative, proved from `hasDerivAt_rpow_const`
and `prod_range_succ`; the decay of this expression for `m > x`; and the contradiction with an integer lying
strictly between consecutive integers.

What is different: there is no difference operator, no `ContDiffOn` and no `iteratedDeriv`. The single lemma `L`
takes any family `F` with `F j' = F (j + 1)` on `[a, ∞)` and `F 0` integral on `ℕ`, and finds `t ≥ a` with `F k t`
an integer, by induction on `k` (apply the hypothesis to `F j (s + 1) - F j s`, then the mean value theorem once).
Integrality is membership in the subring `⊥` of `ℝ`. Only `|F m t| < 1` (from a limit) and `F m t ≠ 0` are used, so
any natural `m > x` works, and neither `0 ≤ x`, the floor of `x` nor the sign of the product is needed. -/
open Real Finset Filter

theorem OMA.solution : type_of% @Mathoverflow17560.mathoverflow_17560.variants.all_nats := by
  intro x hx
  by_contra! h
  let ⟨m, l⟩ := exists_nat_gt x
  let P k := ∏ i ∈ range k, (x - i)
  let R : Subring ℝ := ⊥
  let ⟨a, A⟩ := eventually_atTop.1 (((tendsto_rpow_neg_atTop (sub_pos.2 l)).const_mul (P m)).abs.eventually_lt_const (u := 1) (by simp) |>.and (eventually_gt_atTop 0))
  let rec L : ∀ k (F : ℕ → ℝ → ℝ), (∀ j, ∀ s ≥ a, HasDerivAt (F j) (F (j + 1) s) s) →
      (∀ n : ℕ, F 0 n ∈ R) → ∃ t ≥ a, F k t ∈ R
    | 0, F, _, i =>
      let ⟨n, w⟩ := exists_nat_ge a
      ⟨n, w, i n⟩
    | k + 1, F, d, i =>
      let ⟨t, w, z⟩ := L k (fun j s => F j (s + 1) - F j s)
        (fun j s w => ((d j _ (by grind)).comp_add_const ..).sub (d j s w))
        fun n => sub_mem (mod_cast i (n + 1)) (i n)
      let ⟨c, u, e⟩ := exists_hasDerivAt_eq_slope _ _ (lt_add_one t)
        (HasDerivAt.continuousOn fun s u => d k s (w.trans u.1)) fun s u => d k s (w.trans u.1.le)
      ⟨c, w.trans u.1.le, by simp_all⟩
  let ⟨t, u, z, e⟩ := L m (fun k s => P k * s ^ (-(k - x)))
    (fun k s w => ((hasDerivAt_rpow_const (.inl (A s w).2.ne')).const_mul _).congr_deriv
      (by simp [P, prod_range_succ, sub_sub]; ring))
    fun n => by
      cases hx n
      simp_all [P]
  have b := A t u
  rw_mod_cast [← e, eq_intCast, Int.abs_lt_one_iff] at b
  simp_all [P, prod_eq_zero_iff, sub_eq_zero, rpow_def_of_pos]
