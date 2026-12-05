import OMAStatements.S_mo_461840
import Mathlib
open OMA.S_mo_461840 Filter Topology
private theorem commLim {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {a : ℕ → Op H} {b : Op H} (h : WLim a b) (d : Op H) : WLim (fun n => a n * d - d * a n) (b * d - d * b) := by
  intro u v
  simpa only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.mul_apply, inner_sub_right, ← ContinuousLinearMap.adjoint_inner_left] using (h u (d v)).sub (h (d.adjoint u) v)
theorem OMA.solution : type_of% @OMA.S_mo_461840.main := by
  intro H _ _ _ x y c h hx hz ⟨b,hb⟩
  have single (i : ℤ) : b * x i - x i * b = y i * x i - x i * y i := by
    have evt : ∀ᶠ n : ℕ in atTop, total y n * x i - x i * total y n = y i * x i - x i * y i := by
      filter_upwards [eventually_ge_atTop i.natAbs] with n hn
      have hi : i ∈ box n := by simp only [box, Finset.mem_Icc]; omega
      rw [total, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_eq_single i
      · intro j _ hj
        exact sub_eq_zero.mpr (h i j hj.symm).eq.symm
      · exact fun hn => (hn hi).elim
    ext v
    apply ext_inner_left ℂ
    intro u
    exact tendsto_nhds_unique (commLim hb (x i) u v) (tendsto_const_nhds.congr' (evt.mono fun n hn => by rw [← hn]))
  apply hz
  have eqn (n : ℕ) : mean x n * b - b * mean x n = mean (fun i => x i * y i - y i * x i) n := by
    simp only [mean,total, smul_mul_assoc, mul_smul_comm, ← smul_sub, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have hi := congrArg Neg.neg (single i)
    simpa using hi
  simpa only [eqn, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, sub_self] using commLim hx b
