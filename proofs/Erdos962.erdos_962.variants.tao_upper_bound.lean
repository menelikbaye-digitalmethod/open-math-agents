import FormalConjectures.ErdosProblems.«962»

/-!
# A square-root bound for Erdős 962

If m < k², the first multiple of k strictly above m has the form kq with
1 ≤ q ≤ k. It belongs to the interval from m+1 to m+k, yet every prime
factor divides k or q and is consequently at most k.
-/

theorem OMA.solution : type_of% @Erdos962.erdos_962.variants.tao_upper_bound := by
  classical
  refine ⟨fun _ => 0, fun δ hδ => .of_forall fun _ => by simpa using hδ, .of_forall fun n => ?_⟩
  simp only [add_zero, one_mul]
  apply Real.le_sqrt_of_sq_le
  obtain ⟨m, hmn, hall⟩ : Erdos962.Erdos962Prop n (Erdos962.k n) :=
    Nat.findGreatest_spec (Nat.zero_le n) (⟨0, n.zero_le, by simp⟩ : Erdos962.Erdos962Prop n 0)
  generalize Erdos962.k n = k at *
  norm_cast
  by_contra! hs
  have hk : 0 < k := Nat.pos_of_ne_zero fun h => by simp [h] at hs
  have hq : m / k < k := (Nat.div_lt_iff_lt_mul hk).2 (by nlinarith)
  have := Nat.mod_lt m hk
  have := Nat.mod_add_div m k
  obtain ⟨p, hp, hpk, hdiv⟩ := hall (k - m % k) ⟨by omega, by omega⟩
  rw [show m + (k - m % k) = k * (m / k + 1) by rw [Nat.mul_add]; omega] at hdiv
  exact hpk.not_ge ((hp.dvd_mul.1 hdiv).elim (Nat.le_of_dvd hk) fun h => (Nat.le_of_dvd (Nat.succ_pos _) h).trans hq)
