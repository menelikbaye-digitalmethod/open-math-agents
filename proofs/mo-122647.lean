import OMAStatements.S_mo_122647

open Filter Topology OMA.S_mo_122647

namespace OMA.S_mo_122647

private abbrev Plane := EuclideanSpace ℝ (Fin 2)

private def normal (i : Fin 7) : ℝ × ℝ :=
  match i.val with
  | 0 => (10, 0)
  | 1 => (6, 8)
  | 2 => (-2, 10)
  | 3 => (-9, 4)
  | 4 => (-9, -4)
  | 5 => (-2, -10)
  | _ => (6, -8)

private def dot (i : Fin 7) (x : Plane) : ℝ :=
  (normal i).1 * x 0 + (normal i).2 * x 1

/-- Intersect a half-space with the square of side length two centered at the origin. -/
private def cap (i : Fin 7) : Set Plane :=
  {x | -1 ≤ x 0 ∧ x 0 ≤ 1 ∧ -1 ≤ x 1 ∧ x 1 ≤ 1 ∧ 4 ≤ dot i x}

private theorem cap_convex (i : Fin 7) : Convex ℝ (cap i) := by
  have coordLinear (j : Fin 2) : IsLinearMap ℝ (fun x : Plane => x j) :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have dotLinear : IsLinearMap ℝ (dot i) := by
    constructor
    · intro x y
      simp only [dot, PiLp.add_apply]
      ring
    · intro a x
      simp only [dot, PiLp.smul_apply, smul_eq_mul]
      ring
  exact (convex_halfSpace_ge (coordLinear 0) (-1)).inter
    ((convex_halfSpace_le (coordLinear 0) 1).inter
      ((convex_halfSpace_ge (coordLinear 1) (-1)).inter
        ((convex_halfSpace_le (coordLinear 1) 1).inter (convex_halfSpace_ge dotLinear 4))))

private noncomputable def point (i : Fin 7) : Plane :=
  WithLp.toLp 2 ![(normal i).1 / 10, (normal i).2 / 10]

set_option maxHeartbeats 1500000 in
/-- The two points cover the two consecutive triples after the omitted index. -/
private theorem point_cover (missing i : Fin 7) (hi : i ≠ missing) :
    point (missing + 2) ∈ cap i ∨ point (missing + 5) ∈ cap i := by
  fin_cases missing <;> fin_cases i <;> first
    | exact (hi rfl).elim
    | norm_num [cap, dot, point, normal, PiLp.toLp_apply, Fin.val_add]

private theorem cap_gap_disjoint (i : Fin 7) (x : Plane)
    (hi : x ∈ cap i) (hj : x ∈ cap (i + 3)) : False := by
  obtain ⟨hxlo, hxhi, hylo, hyhi, hleft⟩ := hi
  have hright : 4 ≤ dot (i + 3) x := hj.2.2.2.2
  fin_cases i <;>
    norm_num [dot, normal, Fin.val_add] at hleft hright <;> linarith

private theorem six_pierceable (s : Finset (Fin 7)) (hs : s.card = 6) :
    Pierceable 2 cap s := by
  classical
  obtain ⟨missing, _, hm⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := s) (t := Finset.univ) (by simp [hs])
  refine ⟨{point (missing + 2), point (missing + 5)}, Finset.card_le_two, ?_⟩
  intro i hi
  rcases point_cover missing i (fun h => hm (h ▸ hi)) with h | h
  · exact ⟨point (missing + 2), by simp, h⟩
  · exact ⟨point (missing + 5), by simp, h⟩

private theorem good_count : (goodSubfamilies 2 6 cap).card = 7 := by
  classical
  unfold goodSubfamilies
  rw [Finset.filter_true_of_mem fun s hs => six_pierceable s (Finset.mem_powersetCard.mp hs).2,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  decide

private theorem univ_not_pierceable : ¬ Pierceable 2 cap Finset.univ := by
  classical
  rintro ⟨P, hP, hcover⟩
  obtain ⟨p, q, hpq⟩ : ∃ p q : Plane, P ⊆ {p, q} := by
    by_cases htwo : P.card = 2
    · obtain ⟨p, q, _, rfl⟩ := Finset.card_eq_two.mp htwo
      exact ⟨p, q, Finset.Subset.rfl⟩
    by_cases hone : P.card = 1
    · obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp hone
      exact ⟨p, p, by simp⟩
    have hempty : P = ∅ := Finset.card_eq_zero.mp (by omega)
    exact ⟨0, 0, by simp [hempty]⟩
  have covers (i : Fin 7) : p ∈ cap i ∨ q ∈ cap i := by
    obtain ⟨x, hxP, hxi⟩ := hcover i (Finset.mem_univ i)
    have hx := hpq hxP
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Or.inl hxi
    · exact Or.inr hxi
  have opposite (i : Fin 7) : p ∈ cap i ↔ p ∉ cap (i + 3) := by
    constructor
    · intro h h'
      exact cap_gap_disjoint i p h h'
    · intro h
      rcases covers i with hp | hq
      · exact hp
      rcases covers (i + 3) with hp' | hq'
      · exact (h hp').elim
      · exact (cap_gap_disjoint i q hq hq').elim
  -- The edges cycle through 0, 3, 6, 2, 5, 1, 4, and back to 0.
  have e0 : p ∈ cap 0 ↔ p ∉ cap 3 := opposite 0
  have e3 : p ∈ cap 3 ↔ p ∉ cap 6 := opposite 3
  have e6 : p ∈ cap 6 ↔ p ∉ cap 2 := opposite 6
  have e2 : p ∈ cap 2 ↔ p ∉ cap 5 := opposite 2
  have e5 : p ∈ cap 5 ↔ p ∉ cap 1 := opposite 5
  have e1 : p ∈ cap 1 ↔ p ∉ cap 4 := opposite 1
  have e4 : p ∈ cap 4 ↔ p ∉ cap 0 := opposite 4
  clear opposite covers hcover hpq hP P q
  tauto

private theorem pierceable_card_le_six (s : Finset (Fin 7)) (hs : Pierceable 2 cap s) :
    s.card ≤ 6 := by
  have hle : s.card ≤ 7 := by simpa using s.card_le_univ
  by_contra! hgt
  have heq : s = Finset.univ := s.eq_univ_of_card (by simpa using (show s.card = 7 by omega))
  exact univ_not_pierceable (heq ▸ hs)

end OMA.S_mo_122647

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_122647.main) := by
  rintro ⟨β, hβ⟩
  obtain ⟨hlim, hbound⟩ := hβ 2 2 (by decide) (by decide)
  have hchoose : Nat.choose 7 6 = 7 := by decide
  have hupper (α : ℝ) (hpos : 0 < α) (hle : α ≤ 1) : β α 2 2 ≤ 6 / 7 := by
    have hlocal : α * (Nat.choose 7 6 : ℝ) ≤ (goodSubfamilies 2 6 cap).card := by
      rw [hchoose, good_count]
      norm_num
      linarith
    obtain ⟨s, hsize, hpierce⟩ :=
      (hbound α hpos hle).2 7 (by decide) cap cap_convex hlocal
    have hcard : (s.card : ℝ) ≤ 6 := by exact_mod_cast pierceable_card_le_six s hpierce
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 7)).2
    exact (by simpa only [Nat.cast_ofNat] using hsize :
      β α 2 2 * 7 ≤ (s.card : ℝ)).trans hcard
  have hlim_upper : (1 : ℝ) ≤ 6 / 7 := by
    apply le_of_tendsto hlim
    filter_upwards [Ioc_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with α hα
    exact hupper α hα.1 hα.2
  norm_num at hlim_upper
