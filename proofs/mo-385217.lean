import OMAStatements.S_mo_385217
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div

open Polynomial OMA.S_mo_385217

theorem OMA.solution : type_of% @OMA.S_mo_385217.main := by
  intro q hq s
  have fermat [hq' : Fact q.Prime] : Represents (1 - (X - C s) ^ (q - 1)) s := fun t => by
    simp only [eval_sub, eval_one, eval_pow, eval_X, eval_C]
    split_ifs with h
    · subst h; rw [sub_self, zero_pow (by have := hq'.out.two_le; omega), sub_zero]
    · rw [ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr h), sub_self]
  refine ⟨⟨fun ⟨P, hP⟩ => ?_, fun h => ?_⟩, fun hp P hP => ?_⟩
  · by_contra! h
    set p := q.minFac
    have hp := Nat.minFac_prime h.1
    have hlt : p < q := lt_of_le_of_ne (Nat.minFac_le hq) fun e => h.2 (e ▸ hp)
    have hne : (p : ZMod q) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]; exact fun hd => (Nat.le_of_dvd hp.pos hd).not_gt hlt
    have ⟨c, hc⟩ := sub_dvd_eval_sub (s + p) s P
    rw [hP (s + p), if_neg (by simpa), hP s, if_pos rfl, add_sub_cancel_left] at hc
    have := Fact.mk hp
    have h0 := congrArg (ZMod.castHom (Nat.minFac_dvd q) (ZMod p)) hc
    rw [zero_sub, map_neg, map_one, map_mul, map_natCast, ZMod.natCast_self, zero_mul,
      neg_eq_zero] at h0
    exact one_ne_zero h0
  · rcases h with rfl | hp
    · exact ⟨1, fun t => by rw [if_pos (Subsingleton.elim t s), eval_one]⟩
    · have := Fact.mk hp; exact ⟨_, fermat⟩
  · have := Fact.mk hp
    have hP0 : P ≠ 0 := fun h => by simpa [h] using hP s
    refine ⟨?_, fun hd => eq_of_natDegree_lt_card_of_eval_eq P _ Function.injective_id
      (fun t => by rw [id, hP t, fermat t]) ?_⟩
    · have h := card_le_degree_of_subset_roots (p := P) (Z := Finset.univ.erase s) fun a ha => by
        rw [mem_roots hP0, IsRoot.def, hP a, if_neg (Finset.mem_erase.mp (Finset.mem_def.mp ha)).1]
      simpa [Finset.card_erase_of_mem] using h
    · rw [ZMod.card]
      exact max_lt hd <| (natDegree_sub_le _ _).trans_lt <| max_lt (by simp [hp.pos]) <|
        natDegree_pow_le.trans_lt (by rw [natDegree_X_sub_C, mul_one]; exact Nat.sub_lt hp.pos one_pos)
