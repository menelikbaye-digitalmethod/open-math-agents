import OMAStatements.S_mo_324776
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_324776.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  refine ⟨?_, ?_⟩
  · intro x
    unfold OMA.S_mo_324776.HasMu
    have h : (fun d : ℕ => (((PowerSeries.trunc d) '' {x}).ncard : ℝ) / (p : ℝ) ^ d)
        = fun d : ℕ => ((p : ℝ)⁻¹) ^ d := by
      funext d
      rw [Set.image_singleton, Set.ncard_singleton]
      simp
    rw [h]
    apply tendsto_pow_atTop_nhds_zero_of_lt_one
    · positivity
    · exact inv_lt_one_of_one_lt₀ hp1
  · have hinj : Function.Injective
        (fun q : Polynomial (ZMod p) => (q.toFinsupp.coeff : ℕ →₀ ZMod p)) := by
      intro a b hab
      apply Polynomial.toFinsupp_injective
      cases ha : a.toFinsupp
      cases hb : b.toFinsupp
      simp only [ha, hb] at hab
      rw [hab]
    have hcount : Countable (Polynomial (ZMod p)) := hinj.countable
    refine ⟨Set.range (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))),
      Set.countable_range _, ?_⟩
    unfold OMA.S_mo_324776.HasMu
    have key : ∀ d : ℕ, ((PowerSeries.trunc d) ''
        (Set.range (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))))).ncard = p ^ d := by
      intro d
      have himg : (PowerSeries.trunc d) ''
          (Set.range (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))))
          = (Polynomial.degreeLT (ZMod p) d : Set (Polynomial (ZMod p))) := by
        ext q
        constructor
        · rintro ⟨f, _, rfl⟩
          exact Polynomial.mem_degreeLT.mpr (PowerSeries.degree_trunc_lt f d)
        · intro hq
          have hq' : q.degree < d := Polynomial.mem_degreeLT.mp hq
          refine ⟨(q : PowerSeries (ZMod p)), ⟨q, rfl⟩, ?_⟩
          ext m
          rw [PowerSeries.coeff_trunc, Polynomial.coeff_coe]
          split_ifs with hm
          · rfl
          · symm
            apply Polynomial.coeff_eq_zero_of_degree_lt
            exact lt_of_lt_of_le hq' (by exact_mod_cast (not_lt.mp hm))
      rw [himg, ← Nat.card_coe_set_eq]
      have e := (Polynomial.degreeLTEquiv (ZMod p) d).toEquiv
      have he : Nat.card ((Polynomial.degreeLT (ZMod p) d : Set (Polynomial (ZMod p))))
          = Nat.card (Fin d → ZMod p) := Nat.card_congr e
      rw [he]
      simp [Nat.card_eq_fintype_card, ZMod.card]
    have h : (fun d : ℕ => (((PowerSeries.trunc d) ''
        (Set.range (fun q : Polynomial (ZMod p) => (q : PowerSeries (ZMod p))))).ncard : ℝ)
          / (p : ℝ) ^ d) = fun _ : ℕ => (1 : ℝ) := by
      funext d
      rw [key d]
      push_cast
      exact div_self (by positivity)
    rw [h]
    exact tendsto_const_nhds
