import OMAStatements.S_mo_138635

namespace BoxPartition

open OMA.S_mo_138635

lemma bounds {s : Finset ℝ} {p : ℝ × ℝ} (h : p ∈ cells s) :
    p.1 ∈ s ∧ p.2 ∈ s ∧
      (p.1 = p.2 ∨ (p.1 < p.2 ∧ ∀ t ∈ s, ¬ (p.1 < t ∧ t < p.2))) := by
  have hp := Finset.mem_filter.mp h
  exact ⟨(Finset.mem_product.mp hp.1).1, (Finset.mem_product.mp hp.1).2, hp.2⟩

lemma of_bounds {s : Finset ℝ} {p : ℝ × ℝ}
    (ha : p.1 ∈ s) (hb : p.2 ∈ s)
    (h : p.1 = p.2 ∨ (p.1 < p.2 ∧ ∀ t ∈ s, ¬ (p.1 < t ∧ t < p.2))) :
    p ∈ cells s :=
  Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨ha, hb⟩, h⟩

lemma uniqueCell {s : Finset ℝ} {p q : ℝ × ℝ} {x : ℝ}
    (hp : p ∈ cells s) (hq : q ∈ cells s)
    (hpx : inCell p x) (hqx : inCell q x) : p = q := by
  have lower {a b : ℝ × ℝ} (ha : a ∈ cells s) (hb : b ∈ cells s)
      (hax : inCell a x) (hbx : inCell b x) : a.1 ≤ b.1 := by
    by_contra! hab
    have hx : b.1 < x := hab.trans_le hax.1
    have hb' : b.1 < b.2 := hx.trans_le hbx.2.1
    have hxb : x < b.2 := by
      rcases hbx.2.2 with heq | hlt
      · exact (hb'.ne heq).elim
      · exact hlt.2
    rcases (bounds hb).2.2 with heq | hlt
    · exact hb'.ne heq
    · exact hlt.2 a.1 (bounds ha).1 ⟨hab, hax.1.trans_lt hxb⟩
  have upper {a b : ℝ × ℝ} (ha : a ∈ cells s) (hb : b ∈ cells s)
      (hax : inCell a x) (hbx : inCell b x) : a.2 ≤ b.2 := by
    by_contra! hab
    have hx : x < a.2 := hbx.2.1.trans_lt hab
    have ha' : a.1 < a.2 := hax.1.trans_lt hx
    have hxa : a.1 < x := by
      rcases hax.2.2 with heq | hlt
      · exact (ha'.ne heq).elim
      · exact hlt.1
    rcases (bounds ha).2.2 with heq | hlt
    · exact ha'.ne heq
    · exact hlt.2 b.2 (bounds hb).2.1 ⟨hxa.trans_le hbx.2.1, hab⟩
  exact Prod.ext (le_antisymm (lower hp hq hpx hqx) (lower hq hp hqx hpx))
    (le_antisymm (upper hp hq hpx hqx) (upper hq hp hqx hpx))

lemma cellWithin {s : Finset ℝ} {l u x : ℝ}
    (hl : l ∈ s) (hu : u ∈ s) (hlx : l ≤ x) (hxu : x ≤ u) :
    ∃ p ∈ cells s, l ≤ p.1 ∧ p.2 ≤ u ∧ inCell p x := by
  by_cases hx : x ∈ s
  · exact ⟨(x, x), of_bounds hx hx (Or.inl rfl), hlx, hxu, le_rfl, le_rfl, Or.inl rfl⟩
  have hl' : l < x := hlx.lt_of_ne fun h => hx (h ▸ hl)
  have hu' : x < u := hxu.lt_of_ne fun h => hx (h.symm ▸ hu)
  let below := s.filter fun t => t < x
  let above := s.filter fun t => x < t
  have hlb : l ∈ below := Finset.mem_filter.mpr ⟨hl, hl'⟩
  have hua : u ∈ above := Finset.mem_filter.mpr ⟨hu, hu'⟩
  let a := below.max' ⟨l, hlb⟩
  let b := above.min' ⟨u, hua⟩
  have ha := Finset.mem_filter.mp (Finset.max'_mem below ⟨l, hlb⟩)
  have hb := Finset.mem_filter.mp (Finset.min'_mem above ⟨u, hua⟩)
  refine ⟨(a,b), of_bounds ha.1 hb.1 (Or.inr ⟨ha.2.trans hb.2, ?_⟩),
    Finset.le_max' below l hlb, Finset.min'_le above u hua,
    ha.2.le, hb.2.le, Or.inr ⟨ha.2, hb.2⟩⟩
  intro t ht h
  rcases lt_trichotomy t x with htx | rfl | hxt
  · exact h.1.not_ge (Finset.le_max' below t (Finset.mem_filter.mpr ⟨ht, htx⟩))
  · exact hx ht
  · exact h.2.not_ge (Finset.min'_le above t (Finset.mem_filter.mpr ⟨ht, hxt⟩))

end BoxPartition

open OMA.S_mo_138635 BoxPartition

theorem OMA.solution : type_of% @OMA.S_mo_138635.main := by
  intro n d lo hi _
  classical
  constructor
  · intro p hp
    have hc := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hp).1
    refine ⟨fun j => ((p j).1 + (p j).2) / 2, fun j => ?_⟩
    rcases (bounds (hc j)).2.2 with heq | hlt
    · unfold inCell
      exact ⟨by linarith, by linarith, Or.inl heq⟩
    · unfold inCell
      exact ⟨by linarith [hlt.1], by linarith [hlt.1], Or.inr
        ⟨by linarith [hlt.1], by linarith [hlt.1]⟩⟩
  · intro x
    constructor
    · rintro ⟨i, hi'⟩
      have hc (j : Fin d) : ∃ p ∈ cells (endpoints lo hi j),
          lo i j ≤ p.1 ∧ p.2 ≤ hi i j ∧ inCell p (x j) := by
        apply cellWithin _ _ (hi' j).1 (hi' j).2
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
      choose p hp hpl hpu hpx using hc
      have hp' : p ∈ pieces lo hi := Finset.mem_filter.mpr
        ⟨Fintype.mem_piFinset.mpr hp, i, fun j => ⟨hpl j, hpu j⟩⟩
      refine ⟨p, ⟨hp', hpx⟩, fun q hq => ?_⟩
      have hqc := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hq.1).1
      exact funext fun j => uniqueCell (hqc j) (hp j) (hq.2 j) (hpx j)
    · rintro ⟨p, ⟨hp, hpx⟩, _⟩
      obtain ⟨i, hi'⟩ := (Finset.mem_filter.mp hp).2
      exact ⟨i, fun j => ⟨(hi' j).1.trans (hpx j).1, (hpx j).2.1.trans (hi' j).2⟩⟩
