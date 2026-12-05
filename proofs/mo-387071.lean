import OMAStatements.S_mo_387071
import Mathlib

namespace OMA.W278

theorem dvd_two_pow_sub_one (n : ℕ) (hn : 0 < n) (h : n ∣ 2 ^ n - 1) : n = 1 := by
  by_contra hne
  set p := n.minFac with hp
  have pp : p.Prime := Nat.minFac_prime hne
  have pn : p ∣ n := Nat.minFac_dvd n
  have h1 : ((2 : ZMod p)) ^ n = 1 := by
    have : (p : ℕ) ∣ 2 ^ n - 1 := pn.trans h
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have := (ZMod.natCast_eq_zero_iff _ p).mpr this
    rw [Nat.cast_sub h2] at this
    push_cast at this
    exact sub_eq_zero.mp this
  have : Fact p.Prime := ⟨pp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    rw [h0, zero_pow hn.ne'] at h1
    exact zero_ne_one h1
  have hp1 : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set d := orderOf (2 : ZMod p)
  have dn : d ∣ n := orderOf_dvd_of_pow_eq_one h1
  have dp : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hp1
  have dpos : 0 < d := Nat.pos_of_dvd_of_pos dn hn
  have dlt : d < p := by
    have := Nat.le_of_dvd (by have := pp.two_le; omega) dp
    omega
  have d1 : d = 1 := by
    by_contra hd
    have := Nat.minFac_le_of_dvd (by omega) dn
    omega
  have : (2 : ZMod p) = 1 := by
    have := pow_orderOf_eq_one (2 : ZMod p)
    rw [show orderOf (2 : ZMod p) = d from rfl, d1, pow_one] at this
    exact this
  have h3 : ((1 : ℕ) : ZMod p) = 0 := by
    have : (2 : ZMod p) - 1 = 0 := sub_eq_zero.mpr this
    norm_num at this
  rw [ZMod.natCast_eq_zero_iff] at h3
  exact pp.one_lt.ne' (Nat.dvd_one.mp h3)

theorem conj_pow {G : Type} [Group G] (a c : G) (h : c * a * c⁻¹ = a ^ 2) (k : ℕ) :
    c ^ k * a * (c ^ k)⁻¹ = a ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : c ^ (k + 1) * a * (c ^ (k + 1))⁻¹ = c ^ k * (c * a * c⁻¹) * (c ^ k)⁻¹ := by
      group
    have e2 : c ^ k * a ^ 2 * (c ^ k)⁻¹ = (c ^ k * a * (c ^ k)⁻¹) ^ 2 := by
      rw [sq, sq]; group
    rw [e, h, e2, ih, ← pow_mul, pow_succ]

end OMA.W278

theorem OMA.solution : type_of% @OMA.S_mo_387071.main := by
  intro G _ _ a b hrel
  have ha : a = 1 := by
    set c := b⁻¹ * a * b with hc
    have hk := OMA.W278.conj_pow a c hrel (orderOf c)
    rw [pow_orderOf_eq_one, one_mul, inv_one, mul_one] at hk
    have oc : orderOf c = orderOf a := by
      rw [hc]
      have : b⁻¹ * a * b = MulAut.conj b⁻¹ a := by simp
      rw [this, MulEquiv.orderOf_eq]
    rw [oc] at hk
    set n := orderOf a
    have npos : 0 < n := orderOf_pos a
    have h1 : a ^ (2 ^ n - 1) = 1 := by
      have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      have : a ^ (2 ^ n - 1) * a = a := by
        rw [← pow_succ, Nat.sub_add_cancel h2]
        exact hk.symm
      simpa using this
    have := OMA.W278.dvd_two_pow_sub_one n npos (orderOf_dvd_of_pow_eq_one h1)
    exact orderOf_eq_one_iff.mp this
  refine ⟨ha, fun hcl => ?_⟩
  subst ha
  refine ⟨⟨b, fun g => ?_⟩⟩
  have : g ∈ Subgroup.zpowers b := by
    have hs : Subgroup.closure ({1, b} : Set G) = Subgroup.zpowers b := by
      rw [Set.insert_eq, Subgroup.closure_union, Subgroup.closure_singleton_one, bot_sup_eq,
        Subgroup.zpowers_eq_closure]
    rw [← hs, hcl]
    exact Subgroup.mem_top g
  exact Subgroup.mem_zpowers_iff.mp this
