import OMAStatements.S_mo_100099
import Mathlib

open OMA.S_mo_100099

private lemma A {a p t} {P : ℕ → Fin p → Sym2 (Mathematician a)} {u v} :
    (collab P t).Adj u v ↔ u ≠ v ∧ ∃ y ≤ t, ∃ j, P y j = s(u, v) := by
  simp only [collab, SimpleGraph.fromRel_adj, Sym2.eq_swap (a := v), or_self]

private lemma W {a p L t T} {P : ℕ → Fin p → Sym2 (Mathematician a)} (H : Admissible L P)
    {u v} (w : (collab P t).Walk u v) (hb : u.1 + w.length * L ≤ T) :
    ∃ w' : (collab P T).Walk u v, w'.length = w.length ∧ v.1 ≤ T := by
  induction w with
  | nil => exact ⟨.nil, rfl, by simpa using hb⟩
  | @cons u x v h w ih =>
    simp only [SimpleGraph.Walk.length_cons, Nat.add_mul, one_mul] at hb
    obtain ⟨ne, y, -, j, hj⟩ := A.1 h
    have hu : u.1 ≤ y ∧ y < u.1 + L := (H y j).2 u (hj ▸ Sym2.mem_mk_left u x)
    have hx : x.1 ≤ y ∧ y < x.1 + L := (H y j).2 x (hj ▸ Sym2.mem_mk_right u x)
    obtain ⟨w', l, hv⟩ := ih (by omega)
    exact ⟨.cons (A.2 ⟨ne, y, by omega, j, hj⟩) w', by simp [l], hv⟩

theorem OMA.solution : type_of% @OMA.S_mo_100099.main := by
  intro a p L e P H n _
  let T := e.1 + n * L
  obtain ⟨c, hc⟩ := (((Set.finite_Iic T).prod Set.finite_univ).subset fun v (hv : (collab P T).edist e v = n) => by
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_eq_coe hv
    exact ⟨(W (T := T) H w (by simp [T, hw])).choose_spec.2, trivial⟩ :
      {v : Mathematician a | (collab P T).edist e v = n}.Finite).exists_encard_eq_coe
  refine ⟨T, c, fun t ht => (congrArg Set.encard (Set.ext fun v => ?_)).trans hc⟩
  change _ = (n : ℕ∞) ↔ _ = (n : ℕ∞)
  have hm : (collab P t).edist e v ≤ (collab P T).edist e v :=
    SimpleGraph.edist_anti fun _ _ h => by obtain ⟨ne, y, hy, j, hj⟩ := A.1 h; exact A.2 ⟨ne, y, hy.trans ht.le, j, hj⟩
  have eqd (hle : (collab P t).edist e v ≤ n) : (collab P t).edist e v = (collab P T).edist e v := by
    obtain ⟨w, hw⟩ := SimpleGraph.exists_walk_of_edist_ne_top (ne_top_of_le_ne_top (ENat.natCast_ne_top n) hle)
    obtain ⟨w', l, -⟩ := W (T := T) H w (Nat.add_le_add_left (Nat.mul_le_mul_right L (ENat.natCast_le_natCast.1 (hw.le.trans hle))) e.1)
    exact le_antisymm hm (by simpa [l, hw] using w'.edist_le)
  exact ⟨fun h => eqd h.le ▸ h, fun h => (eqd (hm.trans_eq h)).trans h⟩
