import OMAStatements.S_mo_513601
import Mathlib

open OMA.S_mo_513601

theorem OMA.solution : type_of% @OMA.S_mo_513601.main := by
  refine ⟨2, fun p n hp hN => ?_⟩
  have hn : 1 ≤ n := by rcases n with _ | n; { simp at hN }; omega
  have hq : 0 < p ^ n := pow_pos hp.pos n
  have cay (G : Type) [Group G] (hG : Nat.card G = p ^ n) :
      ∃ φ : G →* Equiv.Perm (Fin (p ^ n)), Function.Injective φ := by
    have : Finite G := Nat.finite_of_card_ne_zero (by omega)
    let e : G ≃ Fin (p ^ n) := Finite.equivFinOfCardEq hG
    exact ⟨e.permCongrHom.toMonoidHom.comp (MulAction.toPermHom G G), fun g h hgh => by
      simpa using congrArg (fun σ : Equiv.Perm G => σ 1) (e.permCongrHom.injective hgh)⟩
  refine le_antisymm (Nat.sInf_le cay) (le_csInf ⟨p ^ n, cay⟩ fun m hm => not_lt.mp fun hlt => ?_)
  have : NeZero (p ^ n) := ⟨hq.ne'⟩
  obtain ⟨φ, hφ⟩ := hm (Multiplicative (ZMod (p ^ n))) (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod])
  let σ := φ (Multiplicative.ofAdd (1 : ZMod (p ^ n)))
  have hσ : orderOf σ = p ^ n := by rw [orderOf_injective φ hφ, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hdvd : p ^ n ∣ p ^ (n - 1) := by
    rw [← hσ, ← Equiv.Perm.lcm_cycleType]
    refine Multiset.lcm_dvd.2 fun k hk => ?_
    obtain ⟨j, hj, rfl⟩ := (Nat.dvd_prime_pow hp).1 (hσ ▸ Equiv.Perm.dvd_of_mem_cycleType hk)
    have hkm : p ^ j ≤ m := (Equiv.Perm.le_card_support_of_mem_cycleType hk).trans ((Finset.card_le_univ _).trans (by simp))
    have hjn : j < n := lt_of_le_of_ne hj fun e => by subst e; omega
    exact pow_dvd_pow p (by omega)
  exact (pow_lt_pow_right₀ hp.one_lt (by omega : n - 1 < n)).not_ge (Nat.le_of_dvd (pow_pos hp.pos _) hdvd)
