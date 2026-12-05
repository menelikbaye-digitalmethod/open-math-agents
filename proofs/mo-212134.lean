import OMAStatements.S_mo_212134

-- Problem: mo-212134
-- Upstream: formal-conjectures :0 (declaration OMA.S_mo_212134.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
import Mathlib

namespace MO212134

open OMA.S_mo_212134

private def black {m n : ℕ} (u : Cell m n) : Prop :=
  (u.1.val + u.2.val) % 2 = 0

private theorem black_flip {m n : ℕ} {u v : Cell m n} (h : SideAdjacent u v) :
    black u ↔ ¬ black v := by
  unfold black
  rcases h with ⟨he, h | h⟩ | ⟨he, h | h⟩ <;>
    rw [he] <;> omega

theorem sign_admissible {m n : ℕ} (σ : Equiv.Perm (Cell m n)) (h : Admissible σ) :
    Equiv.Perm.sign σ = (-1 : ℤˣ) ^ σ.cycleFactorsFinset.card := by
  classical
  have flip (x : Cell m n) (hx : x ∈ σ.support) : black (σ x) ↔ ¬ black x :=
    black_flip ((h x).resolve_left (Equiv.Perm.mem_support.mp hx))
  have hc : (σ.support.filter black).card = (σ.support.filter (fun x => ¬black x)).card := by
    refine Finset.card_bij (fun x _ => σ x) ?_ (fun _ _ _ _ e => σ.injective e) ?_
    · intro x hx
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Equiv.Perm.apply_mem_support.mpr hs, fun hbx => (flip x hs).mp hbx hb⟩
    · intro y hy
      obtain ⟨hs, hb⟩ := Finset.mem_filter.mp hy
      obtain ⟨x, rfl⟩ := σ.surjective y
      have hx := Equiv.Perm.apply_mem_support.mp hs
      refine ⟨x, Finset.mem_filter.mpr ⟨hx, ?_⟩, rfl⟩
      by_contra hn
      exact hb ((flip x hx).mpr hn)
  have hcard := Finset.card_filter_add_card_filter_not (s := σ.support) black
  have evenSupport : Even σ.support.card :=
    ⟨(σ.support.filter black).card, by omega⟩
  rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sum_cycleType, pow_add,
    evenSupport.neg_one_pow, one_mul]
  simp only [Equiv.Perm.cycleType_def, Multiset.card_map, Finset.card_val]

open scoped Classical

theorem move_product {m n p : ℕ} (σ : Equiv.Perm (Cell m n)) :
    (∏ v, moveMatrix m n p (σ v) v) =
      (if Admissible σ then (1 : ZMod p) else 0) := by
  classical
  by_cases h : Admissible σ
  · rw [if_pos h]
    exact Finset.prod_eq_one fun v _ => if_pos (h v)
  · rw [if_neg h]
    obtain ⟨v, hv⟩ := Classical.not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

theorem det_eq_count {m n p : ℕ} (hp : p.Prime) :
    (moveMatrix m n p).det = (coloredTilingCount m n p : ZMod p) := by
  classical
  have hc : ((p - 1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub hp.one_le, ZMod.natCast_self, Nat.cast_one, zero_sub]
  rw [Matrix.det_apply', coloredTilingCount, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [move_product]
  by_cases h : Admissible σ
  · rw [if_pos h, if_pos h, mul_one, sign_admissible σ h, Nat.cast_pow, hc]
    simp
  · simp [h]

end MO212134

theorem OMA.solution : type_of% @OMA.S_mo_212134.main := by
  classical
  intro m n p _ _ hp
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Matrix.mulVec_surjective_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
    isUnit_iff_ne_zero, MO212134.det_eq_count hp, ne_eq, ZMod.natCast_eq_zero_iff]
