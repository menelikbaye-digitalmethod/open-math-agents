import OMAStatements.S_arxiv_2206_10115
-- Credit: @Oceanswave

/-! Filtered rings with unit degree zero and additive degree are noncommutative BFDs. -/

open scoped Classical
open OMA.S_arxiv_2206_10115 (HasDegree)

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_10115.main := by
  intro R _ _ F _ hexh hunit hdeg
  let deg (a : R) : ℕ := Nat.find (hexh a)
  have hHasDeg : ∀ {a : R}, a ≠ 0 → HasDegree F a (deg a) :=
    fun ha => ⟨ha, Nat.find_spec (hexh _), fun j hj => Nat.find_min (hexh _) hj⟩
  have hdeg_uniq : ∀ {a : R} {i : ℕ}, HasDegree F a i → deg a = i := fun {a i} hi => by
    have h1 := hHasDeg hi.1; by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · exact hi.2.2 (deg a) h h1.2.1
    · exact h1.2.2 i h hi.2.1
  have hdom : ∀ a b : R, a * b = 0 → a = 0 ∨ b = 0 := fun a b hab => by
    by_contra h; push Not at h
    exact (hdeg a b (deg a) (deg b) (hHasDeg h.1) (hHasDeg h.2)).1 hab
  have hdeg_mul : ∀ {a b : R}, a ≠ 0 → b ≠ 0 → deg (a * b) = deg a + deg b :=
    fun ha hb => hdeg_uniq (hdeg _ _ _ _ (hHasDeg ha) (hHasDeg hb))
  have hpos : ∀ {a : R}, a ≠ 0 → ¬ IsUnit a → 0 < deg a := fun {a} ha hnu => by
    by_contra h; have h0 : deg a = 0 := by omega
    exact hnu (hunit a ha (h0 ▸ (hHasDeg ha).2.1))
  have hfac : ∀ n : ℕ, ∀ a : R, a ≠ 0 → deg a = n → ¬ IsUnit a →
      ∃ xs : List R, (∀ x ∈ xs, Irreducible x) ∧ xs.prod = a := by
    intro n; induction n using Nat.strong_induction_on with | _ n ih =>
    intro a ha hda hnu
    by_cases hirr : Irreducible a
    · exact ⟨[a], fun x hx => (List.mem_singleton.1 hx) ▸ hirr, by
        rw [List.prod_cons, List.prod_nil, mul_one]⟩
    · obtain ⟨b, c, rfl, hnb, hnc⟩ : ∃ b c : R, a = b * c ∧ ¬ IsUnit b ∧ ¬ IsUnit c := by
        by_contra h; exact hirr ⟨hnu, fun b c hbc => by
          by_contra hbc'
          exact h ⟨b, c, hbc, fun hb => hbc' (Or.inl hb), fun hc => hbc' (Or.inr hc)⟩⟩
      have hb0 : b ≠ 0 := fun h => ha (by rw [h, zero_mul])
      have hc0 : c ≠ 0 := fun h => ha (by rw [h, mul_zero])
      have hbc : deg b + deg c = n := (hdeg_mul hb0 hc0).symm.trans hda
      have hbp : 0 < deg b := hpos hb0 hnb; have hcp : 0 < deg c := hpos hc0 hnc
      obtain ⟨xs, hxs, rfl⟩ := ih (deg b) (by omega) b hb0 rfl hnb
      obtain ⟨ys, hys, rfl⟩ := ih (deg c) (by omega) c hc0 rfl hnc
      exact ⟨xs ++ ys, fun x hx => (List.mem_append.1 hx).elim (hxs x) (hys x), List.prod_append⟩
  have hlen : ∀ xs : List R, (∀ x ∈ xs, Irreducible x) →
      xs.prod ≠ 0 ∧ xs.length ≤ deg xs.prod := by
    intro xs; induction xs with
    | nil => intro _; exact ⟨one_ne_zero, Nat.zero_le _⟩
    | cons x xs ih =>
      intro hxs
      have hx : Irreducible x := hxs x (List.mem_cons.2 (Or.inl rfl))
      have hx0 : x ≠ 0 := fun h => by
        subst h; rcases hx.isUnit_or_isUnit (mul_zero (0 : R)).symm with hu | hu <;>
          exact not_isUnit_zero hu
      have ⟨hp0, hlp⟩ := ih fun y hy => hxs y (List.mem_cons.2 (Or.inr hy))
      have hxp : 0 < deg x := hpos hx0 hx.not_isUnit
      rw [List.prod_cons, List.length_cons, hdeg_mul hx0 hp0]
      exact ⟨fun h => (hdom x xs.prod h).elim hx0 hp0, by omega⟩
  exact ⟨hdom, fun a ha => ⟨fun hnu => hfac (deg a) a ha rfl hnu,
    ⟨deg a, fun xs hxs hprod => by rw [← hprod]; exact (hlen xs hxs).2⟩⟩⟩
