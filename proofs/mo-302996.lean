import OMAStatements.S_mo_302996
import Mathlib
open OMA.S_mo_302996
private def M (y x : Bool) := y = false ∧ x = true
private def T (i : Ordinal) (x : Bool) := (i = 1 ∧ x = false) ∨ 2 ≤ i
private lemma inds {i : Ordinal} (h : i < 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  have ho : i < Ordinal.omega0 := h.trans (Ordinal.natCast_lt_omega0 3)
  obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp ho
  have hn : n < 3 := by exact_mod_cast h
  interval_cases n <;> norm_num
 theorem OMA.solution : type_of% @OMA.S_mo_302996.main := by
  intro a
  constructor
  · rintro ⟨D, ⟨d⟩, m, t, H⟩
    by_contra! h
    have h2 : (1 : Ordinal)+1 < a := lt_trans (by norm_num) h
    have h1 : (0 : Ordinal)+1 < a := lt_trans (by norm_num) h
    obtain ⟨e, he, -⟩ := H.comp 0 h1 (.eq 0 0) (fun _ => d)
    obtain ⟨u, hu, U⟩ := H.comp 2 h (.eq 0 0) (fun _ => d)
    have e1 : t 1 e := by simpa using he
    have e2 : t 2 e := H.accum 1 2 (by norm_num) (lt_trans (by norm_num) h) e e1
    have eu := (U e).2 ⟨e2,rfl⟩
    have u2 := (H.member 1 h2 u e eu).2 e1
    obtain ⟨r, hr, R⟩ := H.comp 1 h2 (.neg (.mem 0 0)) (fun _ => d)
    have r2 : t 2 r := by norm_num at hr; exact hr
    have ru := (U r).2 ⟨r2,rfl⟩
    have r1 := (H.member 1 h2 u r ru).1 u2
    have rr : m r r ↔ t 1 r ∧ ¬ m r r := R r
    tauto
  · intro h
    refine ⟨Bool, inferInstance, M, T, ?_⟩
    constructor
    · intro x y H; cases x <;> cases y <;> specialize H false <;> simp_all [M]
    · intro i hi p e
      have hi' := inds (lt_of_le_of_lt (le_self_add) (lt_of_lt_of_le hi h))
      rcases hi' with rfl|rfl|rfl
      · exact ⟨false, by norm_num [T], by intro y; norm_num [M,T]⟩
      · by_cases hp : val M T p (fun n => Nat.casesOn n false e)
        · refine ⟨true, by norm_num [T], ?_⟩; intro y; cases y <;> simp_all [M,T] <;> norm_num at *
        · refine ⟨false, by norm_num [T], ?_⟩; intro y; cases y <;> simp_all [M,T] <;> norm_num at *
      · exact False.elim ((not_lt_of_ge h) hi)
    · intro i hi x y hm
      obtain ⟨rfl,rfl⟩ := hm
      rcases inds (lt_of_le_of_lt le_self_add (lt_of_lt_of_le hi h)) with rfl|rfl|rfl <;> norm_num [T] at *
    · intro i j ij hj x hx
      rcases inds (ij.trans_le (hj.trans_le h).le) with rfl|rfl|rfl <;> rcases inds (hj.trans_le h) with rfl|rfl|rfl <;> norm_num [T] at *
    · intro _ x hx; norm_num [T] at hx
