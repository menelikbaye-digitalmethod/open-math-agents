import OMAStatements.S_oeis_a069228

namespace OMA.R_oeis_a069228_R1

open OMA.S_oeis_a069228 Function Filter

/-- Exclude the orbit through the pair (44, 117), which returns after 36 steps. -/
def H1 : Prop := ∀ n : ℕ, (a (n + 2), a (n + 3)) ≠ (44, 117)

/-- Exclude periodic pairs whose second entry is larger than 409. -/
def H2 : Prop := ∀ i j : ℕ, i < j → 409 < a (i + 3) →
  (a (i + 2), a (i + 3)) ≠ (a (j + 2), a (j + 3))

lemma pair_bounds (n : ℕ) :
    2 ≤ a (n + 2) ∧ 2 ≤ a (n + 3) ∧ (a (n + 2)).Coprime (a (n + 3)) := by
  induction n with
  | zero => decide
  | succ n ih =>
    obtain ⟨hx, hy, hcop⟩ := ih
    let x := a (n + 2)
    let y := a (n + 3)
    let d := (y + x).gcd 4
    change 2 ≤ y ∧ 2 ≤ (y + x) / d ∧ y.Coprime ((y + x) / d)
    change 2 ≤ x at hx
    change 2 ≤ y at hy
    change x.Coprime y at hcop
    have hne : x ≠ y := by
      intro h
      have hg : x.gcd x = 1 := by simpa only [h] using hcop.gcd_eq_one
      simp at hg
      omega
    have hd : d ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
    have hmul : (y + x) / d * d = y + x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
    refine ⟨hy, ?_, ?_⟩
    · by_contra! h
      have hle := Nat.mul_le_mul_right d (show (y + x) / d ≤ 1 by omega)
      rw [Nat.one_mul, hmul] at hle
      omega
    · apply (Nat.coprime_self_add_right.mpr hcop.symm).coprime_dvd_right
      exact ⟨d, hmul.symm⟩

lemma predecessor_bound (n : ℕ) : a (n + 2) ≤ 4 * a (n + 3) := by
  let s := a (n + 2) + a (n + 1)
  have hd : s.gcd 4 ≤ 4 := Nat.le_of_dvd (by decide) (Nat.gcd_dvd_right _ _)
  have hmul : s.gcd 4 * a (n + 3) = s := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  calc
    a (n + 2) ≤ s := Nat.le_add_right _ _
    _ = s.gcd 4 * a (n + 3) := hmul.symm
    _ ≤ 4 * a (n + 3) := Nat.mul_le_mul_right _ hd

set_option maxRecDepth 4096 in
set_option maxHeartbeats 16000000 in
/-- Starting at a coprime pair with `2 ≤ x ≤ p ≤ 409`, the recurrence either
produces an entry greater than `p` or reaches `(44, 117)`. -/
lemma small_peak (step : ℕ × ℕ → ℕ × ℕ)
    (hstep : ∀ x y, step (x, y) = (y, (y + x) / (y + x).gcd 4))
    (x p : ℕ) (hx : 2 ≤ x) (hxp : x ≤ p) (hp : p ≤ 409) (hc : x.Coprime p) :
    ∃ k : ℕ, p < (step^[k] (x, p)).2 ∨ step^[k] (x, p) = (44, 117) := by
  let test (bound : ℕ) : ℕ → ℕ → ℕ → Bool :=
    Nat.rec (motive := fun _ => ℕ → ℕ → Bool)
      (fun _ _ => false)
      (fun _ rest u v => (bound < v || (u == 44 && v == 117)) ||
        rest v ((v + u) / (v + u).gcd 4))
  let row (bound : ℕ) := (List.range (bound + 1)).all fun u =>
    u < 2 || u.gcd bound != 1 || test bound 185 u bound
  have table : (List.range 410).all row = true := by decide +kernel
  have hrow := List.all_eq_true.mp table p (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp hrow x (List.mem_range.mpr (by omega))
  have accepted : test p 185 x p = true := by
    simpa [Nat.not_lt.mpr hx, hc.gcd_eq_one] using entry
  have sound (fuel u v : ℕ) (pass : test p fuel u v = true) :
      ∃ k : ℕ, p < (step^[k] (u, v)).2 ∨ step^[k] (u, v) = (44, 117) := by
    induction fuel generalizing u v with
    | zero => simp [test] at pass
    | succ fuel ih =>
      change ((decide (p < v) || (u == 44 && v == 117)) ||
        test p fuel v ((v + u) / (v + u).gcd 4)) = true at pass
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at pass
      rcases pass with (large | ⟨rfl, rfl⟩) | later
      · exact ⟨0, Or.inl large⟩
      · exact ⟨0, Or.inr rfl⟩
      · obtain ⟨k, hk⟩ := ih _ _ later
        exact ⟨k + 1, by simpa only [iterate_succ_apply, hstep] using hk⟩
  exact sound 185 x p accepted

/-- Finite sublevel sets of the second coordinate imply divergence, since its
predecessor is at most four times as large. -/
lemma tendsto_of_distinct_pairs
    (hi : Injective (fun n : ℕ => (a (n + 2), a (n + 3)))) : Tendsto a atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 3).1
  apply tendsto_atTop.2
  intro B
  let box : Set (ℕ × ℕ) := Set.Iic (4 * B) ×ˢ Set.Iic B
  have finiteBox : box.Finite := (Set.finite_le_nat _).prod (Set.finite_le_nat _)
  have outside : ∀ᶠ n : ℕ in atTop, (a (n + 2), a (n + 3)) ∉ box := by
    rw [← Nat.cofinite_eq_atTop]
    exact hi.tendsto_cofinite finiteBox.compl_mem_cofinite
  filter_upwards [outside] with n hn
  by_contra! h
  apply hn
  exact ⟨(predecessor_bound n).trans (Nat.mul_le_mul_left _ h.le), h.le⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a069228.main := by
  intro avoid high
  let state (n : ℕ) := (a (n + 2), a (n + 3))
  let step (v : ℕ × ℕ) := (v.2, (v.2 + v.1) / (v.2 + v.1).gcd 4)
  have follow (n k : ℕ) : step^[k] (state n) = state (n + k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply', ih]; rfl
  have noReturn (i j : ℕ) (hij : i < j) (h : state i = state j) : False := by
    have repeats (k : ℕ) : state (i + k) = state (j + k) := by
      simpa only [follow] using congrArg (step^[k]) h
    let values := Set.range (fun k : ℕ => (state (i + k)).2)
    have upper : BddAbove values := by
      refine ⟨409, ?_⟩
      rintro z ⟨k, rfl⟩
      by_contra! large
      exact high (i + k) (j + k) (by omega) large (repeats k)
    obtain ⟨p, ⟨k, hk⟩, maximum⟩ := upper.exists_isGreatest_of_nonempty (Set.range_nonempty _)
    have after (n : ℕ) (hn : i ≤ n) : (state n).2 ≤ p := by
      apply maximum
      exact ⟨n - i, by simp only [Nat.add_sub_of_le hn]⟩
    let m := j + k
    have hm : i < m := by dsimp [m]; omega
    have peak : (state m).2 = p := (congrArg Prod.snd (repeats k)).symm.trans hk
    have first : (state m).1 ≤ p := by
      have hprev := after (m - 1) (by omega)
      change a (m - 1 + 3) ≤ p at hprev
      change a (m + 2) ≤ p
      rwa [show m - 1 + 3 = m + 2 by omega] at hprev
    have hp : p ≤ 409 := by
      by_contra! large
      exact high (i + k) (j + k) (by omega) (by simpa only [← hk] using large) (repeats k)
    obtain ⟨hx, _, hc⟩ := pair_bounds m
    have hstate : ((state m).1, p) = state m := by rw [← peak]
    obtain ⟨t, ht⟩ := small_peak step (fun _ _ => rfl) (state m).1 p hx first hp (peak ▸ hc)
    rw [hstate, follow] at ht
    rcases ht with above | visit
    · exact (not_lt_of_ge (after (m + t) (by omega))) above
    · exact avoid (m + t) visit
  apply tendsto_of_distinct_pairs
  intro i j h
  rcases lt_trichotomy i j with hij | heq | hji
  · exact False.elim (noReturn i j hij h)
  · exact heq
  · exact False.elim (noReturn j i hji h.symm)

end OMA.R_oeis_a069228_R1
