import OMAStatements.S_mo_379751
import Mathlib

open OMA.S_mo_379751

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_379751.main) := by
  intro h
  let f : ℝ → ℝ := fun x => x ^ 2
  have hd (x : ℝ) : deriv f x = 2 * x := by
    dsimp [f]
    simp
  have hi : hits f 1 0 = {0} := by
    ext x
    simp [hits, f]
    aesop
  obtain ⟨m,r,d,hr,hdp,_,hm⟩ := h f (by dsimp [f]; fun_prop) (by simp [f]) (by simp [hd]) ⟨1, by norm_num, hi⟩
  have he : hits f r (-d/2) = ∅ := by
    ext x
    simp only [hits, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨_, hx⟩
    dsimp [f] at hx
    nlinarith [sq_nonneg x]
  have hz := hm (-d/2) (by rw [abs_of_neg (by linarith)]; linarith) (by simp [he]) (by simp [he])
  simp [he] at hz
  let a := min (r/2) (min (d/2) (1/2))
  have ha : 0 < a := by dsimp [a]; positivity
  have har : a < r := lt_of_le_of_lt (min_le_left ..) (by linarith)
  have had : a ≤ d/2 := (min_le_right ..).trans (min_le_left ..)
  have hao : a ≤ 1/2 := (min_le_right ..).trans (min_le_right ..)
  have hp : hits f r (a^2) = {a, -a} := by
    ext x
    simp only [hits, f, Set.mem_setOf_eq, sq_eq_sq_iff_eq_or_eq_neg, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> simpa [abs_of_pos ha] using har)
  have ht := hm (a^2) (by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [mul_nonneg ha.le (show 0 ≤ 1 - a by linarith)]) (by simp [hp]) (by
    intro x hx
    rw [hp] at hx
    rcases hx with h1 | h2
    · rw [h1, hd]; positivity
    · have : x = -a := h2
      rw [this, hd]; nlinarith)
  have hne : a ≠ -a := by linarith
  simp [hp, hne] at ht
  omega
