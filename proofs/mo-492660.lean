import OMAStatements.S_mo_492660
import Mathlib

-- Proof. The order is a strict total order (`lt_trans'`, `lt_total'`; irreflexive since 0 ≠ 1).
-- A down-set D of a finite T satisfies IS(|D|, T) = D (`ds_IS`). For J ⊆ I the coset x + H_J
-- lies in x + H_I, and IS(a, T) is a down-set of T; so A ∩ (x + H_J) is a down-set of x + H_J.

namespace MO492660Aux

open OMA.S_mo_492660

variable {n : ℕ}

theorem lt_trans' {x y z : Fin n → ZMod 2} (hxy : LexLt x y) (hyz : LexLt y z) : LexLt x z := by
  obtain ⟨i, hxi, hyi, hi⟩ := hxy
  obtain ⟨j, hyj, hzj, hj⟩ := hyz
  rcases lt_trichotomy i j with h | rfl | h
  · exact ⟨j, by rw [hi j h, hyj], hzj, fun k hk => (hi k (h.trans hk)).trans (hj k hk)⟩
  · simp [hyi] at hyj
  · exact ⟨i, hxi, by rw [← hj i h, hyi], fun k hk => (hi k hk).trans (hj k (h.trans hk))⟩

theorem lt_total' {x y : Fin n → ZMod 2} (hne : x ≠ y) : LexLt x y ∨ LexLt y x := by
  obtain ⟨i, hi, hmax⟩ := (Finset.univ.filter fun k => x k ≠ y k).exists_max_image id
    (by simpa [Finset.filter_nonempty_iff, funext_iff] using hne)
  have habove : ∀ k, i < k → x k = y k := fun k hk =>
    by_contra fun h => not_lt.mpr (hmax k (by simp [h])) hk
  have : ∀ a b : ZMod 2, a ≠ b → (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by decide
  rcases this _ _ (Finset.mem_filter.mp hi).2 with ⟨h0, h1⟩ | ⟨h1, h0⟩
  · exact .inl ⟨i, h0, h1, habove⟩
  · exact .inr ⟨i, h0, h1, fun k hk => (habove k hk).symm⟩

theorem ds_IS (T D : Set (Fin n → ZMod 2)) (hDT : D ⊆ T)
    (hdown : ∀ x ∈ D, ∀ y ∈ T, LexLt y x → y ∈ D) : IS D.ncard T = D := by
  ext x
  constructor
  · intro hx
    by_contra hxD
    refine hx.2.not_ge (Set.ncard_le_ncard (fun y hy => ⟨hDT hy, ?_⟩) (Set.toFinite _))
    exact (lt_total' fun h : y = x => hxD (h ▸ hy)).resolve_right fun h => hxD (hdown y hy x hx.1 h)
  · intro hx
    refine ⟨hDT hx, Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun y hy =>
      hdown x hx y hy.1 hy.2).mpr ⟨x, hx, ?_⟩) (Set.toFinite _)⟩
    rintro ⟨-, i, h0, h1, -⟩
    simp [h0] at h1

end MO492660Aux

open OMA.S_mo_492660 in
theorem OMA.solution : type_of% @OMA.S_mo_492660.main := by
  intro n I J A hJI hI x
  have hT : coset J x ⊆ coset I x := fun y hy i hi => hy i (fun hj => hi (hJI hj))
  refine MO492660Aux.ds_IS _ _ Set.inter_subset_right fun z hz y hy hyz => ⟨?_, hy⟩
  have hz' := (Set.ext_iff.mp (hI x) z).mpr ⟨hz.1, hT hz.2⟩
  exact ((Set.ext_iff.mp (hI x) y).mp ⟨hT hy, hz'.2.trans_le' (Set.ncard_le_ncard (fun w hw =>
    ⟨hw.1, MO492660Aux.lt_trans' hw.2 hyz⟩) (Set.toFinite _))⟩).1
