import OMAReductions.R_oeis_a103794_R2

-- OEIS A103794: count the roots modulo a prime using the multiplicative group.
-- Credit: @csjune

namespace OMA.A103794LocalRoots

open Finset OMA.R_oeis_a103794_R2

theorem primitive_to_root {K : Type*} [Field K] {p : ℕ} (hp : p.Prime) {z : K}
    (hz : IsPrimitiveRoot z p) : ((z-1)⁻¹+1)^p = ((z-1)⁻¹)^p := by
  apply (ratio_pow (inv_ne_zero (sub_ne_zero.mpr (hz.ne_one hp.one_lt)))).2
  simpa using hz.pow_eq_one

theorem local_root_count {p q : ℕ} (hp : p.Prime) [Fact q.Prime] :
    (Finset.univ.filter (fun x : ZMod q => (x+1)^p = x^p)).card =
      if p ∣ q-1 then p-1 else 0 := by
  classical
  have he : (Finset.univ.filter (fun x : ZMod q => (x+1)^p = x^p)).card =
      (primitiveRoots p (ZMod q)).card := by
    refine Finset.card_bij' (fun x _ => 1+x⁻¹) (fun z _ => (z-1)⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      exact (mem_primitiveRoots hp.pos).2 (root_to_primitive hp (Finset.mem_filter.mp hx).2)
    · intro z hz
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        primitive_to_root hp ((mem_primitiveRoots hp.pos).1 hz)⟩
    · intro x hx
      simp
    · intro z hz
      simp
  rw [he]
  by_cases hd : p ∣ q-1
  · rw [if_pos hd]
    have hc := IsCyclic.card_orderOf_eq_totient (α := (ZMod q)ˣ) (d := p)
      (by simpa only [ZMod.card_units] using hd)
    have hpos : 0 < (Finset.univ.filter (fun u : (ZMod q)ˣ => orderOf u = p)).card := by
      rw [hc]
      exact Nat.totient_pos.mpr hp.pos
    obtain ⟨u, hu⟩ := Finset.card_pos.mp hpos
    have hu' : orderOf (u : ZMod q) = p := orderOf_units.trans (Finset.mem_filter.mp hu).2
    have hpr : IsPrimitiveRoot (u : ZMod q) p := hu' ▸ IsPrimitiveRoot.orderOf _
    exact hpr.card_primitiveRoots.trans (Nat.totient_prime hp)
  · rw [if_neg hd, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hpr := (mem_primitiveRoots hp.pos).1 hz
    have hz0 : z ≠ 0 := by rintro rfl; simpa [hp.ne_zero] using hpr.pow_eq_one
    exact hd (hpr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hz0)

end OMA.A103794LocalRoots

theorem OMA.solution : OMA.R_oeis_a103794_R2.H1 :=
  fun p q hp _ => OMA.A103794LocalRoots.local_root_count (p := p) (q := q) hp
