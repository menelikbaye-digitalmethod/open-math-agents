import OMAStatements.S_oeis_a366412

namespace OMA.A366412Aux

open OMA.S_oeis_a366412

/-- The candidate a for given (b, e). -/
def ca (b e : ℕ) : ℕ := (b * b * 7529536 / e - b) / 13

/-- The candidate c for given (b, e). -/
def cc (b e : ℕ) : ℕ := (b * 7529536 - e) / 13

/-- Boolean test: if (ca, b, cc) is a 13-digit solution, it is trivial or an extension. -/
def qb (b e : ℕ) : Bool :=
  !(decide (537824 ≤ ca b e ∧ ca b e < 7529536 ∧ cc b e < 7529536 ∧
      (ca b e * 14 + b) * cc b e = ca b e * (b * 7529536 + cc b e))) ||
  decide ((ca b e = b * 579195 ∧ cc b e = b * 579195) ∨
    (ca b e = ca b e / 14 * 14 + b ∧ b * 537824 ≤ cc b e ∧
      38416 ≤ ca b e / 14 ∧ ca b e / 14 < 537824 ∧ cc b e - b * 537824 < 537824 ∧
      (ca b e / 14 * 14 + b) * (cc b e - b * 537824) =
        ca b e / 14 * (b * 537824 + (cc b e - b * 537824))))

theorem qb_all : (List.range 14).all (fun b => (List.range 182).all (fun e => qb b e)) = true := by
  decide

theorem check (b : ℕ) (hb : b < 14) (e : ℕ) (he : e < 182)
    (h : 537824 ≤ ca b e ∧ ca b e < 7529536 ∧ cc b e < 7529536 ∧
      (ca b e * 14 + b) * cc b e = ca b e * (b * 7529536 + cc b e)) :
    (ca b e = b * 579195 ∧ cc b e = b * 579195) ∨
    (ca b e = ca b e / 14 * 14 + b ∧ b * 537824 ≤ cc b e ∧
      38416 ≤ ca b e / 14 ∧ ca b e / 14 < 537824 ∧ cc b e - b * 537824 < 537824 ∧
      (ca b e / 14 * 14 + b) * (cc b e - b * 537824) =
        ca b e / 14 * (b * 537824 + (cc b e - b * 537824))) := by
  have hq : qb b e = true := by
    have := qb_all
    rw [List.all_eq_true] at this
    have h2 := this b (List.mem_range.mpr hb)
    rw [List.all_eq_true] at h2
    exact h2 e (List.mem_range.mpr he)
  unfold qb at hq
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hq
  rcases hq with hq | hq
  · exact absurd h hq
  · exact hq

theorem key (a b c : ℕ) (h : IsSol 14 6 a b c) (hb : 1 ≤ b) :
    ∃ e < 182, c = cc b e ∧ a = ca b e := by
  obtain ⟨ha1, ha2, hb2, hc, heq⟩ := h
  norm_num at ha1 ha2 hc heq
  have h1 : c * (13 * a + b) = a * b * 7529536 := by nlinarith
  have hc0 : 1 ≤ c := by
    rcases Nat.eq_zero_or_pos c with h0 | h0
    · subst h0; nlinarith
    · exact h0
  have h2 : 13 * c < b * 7529536 := by nlinarith
  obtain ⟨e, he⟩ : ∃ e, b * 7529536 = 13 * c + e := ⟨b * 7529536 - 13 * c, by omega⟩
  have h3 : (13 * a + b) * e = b * b * 7529536 := by
    have : ((13 * a + b) * e : ℤ) = b * b * 7529536 := by
      have h1' : ((c : ℤ) * (13 * a + b)) = a * b * 7529536 := by exact_mod_cast h1
      have he' : ((b : ℤ) * 7529536) = 13 * c + e := by exact_mod_cast he
      linear_combination (-(13 * (a : ℤ) + b)) * he' - 13 * h1'
    exact_mod_cast this
  have hbb : b * b ≤ 169 := by nlinarith
  have h4 : e * 6991713 ≤ 1272491584 := by nlinarith
  have he0 : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h0 | h0
    · subst h0; nlinarith
    · exact h0
  have h5 : b * b * 7529536 / e = 13 * a + b := Nat.div_eq_of_eq_mul_left he0 h3.symm
  refine ⟨e, by omega, by unfold cc; omega, ?_⟩
  unfold ca; rw [h5]; omega

theorem rep6 : repunit 14 6 = 579195 := by decide
theorem rep7 : repunit 14 7 = 8108731 := by decide

theorem noNew6 : ¬ HasNew 14 6 := by
  rintro ⟨a, b, c, hs, ⟨_, _, hbc, hall⟩, hext⟩
  have hs' := hs
  obtain ⟨ha1, ha2, hb2, hc, heq⟩ := hs
  norm_num at ha1 ha2 hb2 hc heq
  have hb : 1 ≤ b := by
    rcases Nat.eq_zero_or_pos b with h0 | h0
    · subst h0
      have : c = 0 := by nlinarith
      exact absurd ⟨rfl, this⟩ hbc
    · exact h0
  obtain ⟨e, he, hc', ha'⟩ := key a b c hs' hb
  subst hc' ha'
  rcases check b hb2 e he ⟨ha1, ha2, hc, heq⟩ with h | h
  · exact hall ⟨by rw [rep6]; exact h.1, by rw [rep6]; exact h.2⟩
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := h
    exact hext ⟨_, _, by norm_num, ⟨by norm_num; exact q3, by norm_num; exact q4, hb2,
      by norm_num; exact q5, by norm_num; exact q6⟩, q1, by norm_num; omega⟩

theorem new7 : HasNew 14 7 := by
  refine ⟨7665284, 11, 89196032, by unfold IsSol; norm_num, ⟨by norm_num, by norm_num, by norm_num,
    by unfold AllDigitsEqual; rw [rep7]; norm_num⟩, ?_⟩
  rintro ⟨a', c', _, _, h1, _⟩
  omega

end OMA.A366412Aux

open OMA.S_oeis_a366412 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a366412.main) := by
  intro h
  exact h 14 (by norm_num) (by norm_num) 6 (by norm_num) OMA.A366412Aux.noNew6 OMA.A366412Aux.new7

-- The statement statements/oeis-a366412.lean is now merged upstream; this proof was re-checked against it (tools/check.sh: accepted).
