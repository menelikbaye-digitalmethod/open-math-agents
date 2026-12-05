import FormalConjectures.ErdosProblems.«1136»

/-! The reflection used by @Genbox and Prajwal Hendre pairs each member of
the initial interval lying in A with a distinct member outside A. -/
open Set Filter

theorem OMA.solution : type_of% @Erdos1136.erdos_1136.variants.upper_bound := by
  intro A hA
  refine liminf_le_of_frequently_le (frequently_atTop.2 fun k => ⟨2^k+1, k.lt_two_pow_self.le.step, ?_⟩)
    (isBoundedUnder_of ⟨0, fun _ => by positivity⟩)
  let I := Iio (2^k+1)
  have b := ncard_le_ncard_of_injOn (s := I ∩ A) (t := I \ A) (2^k - ·)
    (fun x ⟨hx, ha⟩ => ⟨Nat.lt_succ_of_le (Nat.sub_le ..),
      fun h => hA x ha _ h k (by change x < 2^k+1 at hx; omega)⟩)
    (fun x hx y hy h => by have := hx.1; have := hy.1; simp [I] at *; omega)
  have e := ncard_inter_add_ncard_sdiff_eq_ncard I A
  rw [Nat.ncard_Iio] at e
  simp [partialDensity, inter_comm A]
  rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ two_pos]
  dsimp [I] at b e
  norm_cast
  omega
