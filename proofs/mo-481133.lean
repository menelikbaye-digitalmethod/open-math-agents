import OMAStatements.S_mo_481133

/-!
# Optimal restriction of a Markov path law to a smaller alphabet

Source: https://mathoverflow.net/questions/481133
Credit: @pq321
-/

namespace MarkovRestriction
open OMA.S_mo_481133

variable {d : ℕ} {s : Finset (V d)} {K L : Kernel d} {u v : Row d}

private lemma nonneg_mass (hK : Stoch K) (hu : Prob u) (n : ℕ) (p : OMA.S_mo_481133.Path d n) :
    0 ≤ mass K u n p := by
  induction n generalizing u with
  | zero => exact hu.1 p
  | succ n ih =>
    obtain ⟨i,p⟩ := p
    exact mul_nonneg (hu.1 i) (ih (hK i) p)

private lemma sum_mass (hK : Stoch K) (hu : Prob u) (n : ℕ) :
    ∑ p : OMA.S_mo_481133.Path d n, mass K u n p = 1 := by
  induction n generalizing u with
  | zero => exact hu.2
  | succ n ih =>
    change (∑ p : V d × OMA.S_mo_481133.Path d n, u p.1 * mass K (K p.1) n p.2) = 1
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, fun i => ih (hK i), mul_one]
    exact hu.2

private lemma outside_mass (hK : ∀ i, On s (K i)) (hu : On s u)
    (n : ℕ) (p : OMA.S_mo_481133.Path d n) (hp : inside s n p = false) : mass K u n p = 0 := by
  induction n generalizing u with
  | zero => exact hu p (by simpa [inside, retained] using hp)
  | succ n ih =>
    obtain ⟨i,p⟩ := p
    by_cases hi : i ∈ s
    · have ht : inside s n p = false := by simpa [inside, retained, hi] using hp
      simp [mass, ih (hK i) p ht]
    · simp [mass, hu i hi]

private lemma dominate (hK : Stoch K) (hu : Prob u)
    (hr : ∀ i ∈ s, ∀ j ∈ s, K i j ≤ L i j) (hv : ∀ i ∈ s, u i ≤ v i)
    (n : ℕ) (p : OMA.S_mo_481133.Path d n) (hp : inside s n p = true) :
    mass K u n p ≤ mass L v n p := by
  induction n generalizing u v with
  | zero => exact hv p (by simpa [inside, retained] using hp)
  | succ n ih =>
    obtain ⟨i,p⟩ := p
    obtain ⟨hi,ht⟩ : i ∈ s ∧ inside s n p = true := by simpa [inside, retained] using hp
    exact mul_le_mul (hv i hi) (ih (hK i) (hr i hi) p ht)
      (nonneg_mass hK (hK i) n p) ((hu.1 i).trans (hv i hi))

private lemma error_overlap (hK : Stoch K) (hL : Stoch L) (hu : Prob u) (hv : Prob v)
    (n : ℕ) : error K L u v n =
      2 * (1 - ∑ p : OMA.S_mo_481133.Path d n, min (mass K u n p) (mass L v n p)) := by
  unfold error
  have h (x y : ℝ) : |x-y| = x+y-2*min x y := by
    rcases le_total x y with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  simp only [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    sum_mass hK hu, sum_mass hL hv]
  ring

/-- Push every discarded state onto one retained state. -/
private def redirect (s : Finset (V d)) (a : V d) (u : Row d) (j : V d) : ℝ :=
  ∑ i, if (if i ∈ s then i else a) = j then u i else 0

private lemma redirect_prob {a : V d} (hu : Prob u) : Prob (redirect s a u) := by
  refine ⟨fun j => Finset.sum_nonneg (fun i _ => ?_), ?_⟩
  · exact ite_nonneg (hu.1 i) le_rfl
  · unfold redirect
    rw [Finset.sum_comm]
    simpa using hu.2

private lemma redirect_on {a : V d} (ha : a ∈ s) : On s (redirect s a u) := by
  intro j hj
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : i ∈ s
  · simp [hi, show i ≠ j by rintro rfl; exact hj hi]
  · simp [hi, show a ≠ j by rintro rfl; exact hj ha]

private lemma redirect_ge {a : V d} (hu : Prob u) {j : V d} (hj : j ∈ s) :
    u j ≤ redirect s a u j := by
  unfold redirect
  have h := Finset.single_le_sum (s := Finset.univ)
    (f := fun i : V d => if (if i ∈ s then i else a) = j then u i else 0)
    (fun i _ => ite_nonneg (hu.1 i) le_rfl) (Finset.mem_univ j)
  simpa [hj] using h

theorem result : type_of% @OMA.S_mo_481133.main := by
  intro d K u hK hu s hs
  obtain ⟨a,ha⟩ := hs
  constructor
  · let L : Kernel d := fun i => redirect s a (K i)
    let v := redirect s a u
    have hL : Stoch L := fun i => redirect_prob (hK i)
    have hv : Prob v := redirect_prob hu
    have onL : ∀ i, On s (L i) := fun _ => redirect_on ha
    have onv : On s v := redirect_on ha
    refine ⟨L,v,hL,hv,onv,onL,fun n => ?_⟩
    rw [error_overlap hK hL hu hv]
    unfold survival
    congr 2
    apply Finset.sum_congr rfl
    intro p _
    cases hp : inside s n p with
    | false => simp [outside_mass onL onv n p hp, nonneg_mass hK hu n p]
    | true =>
      have h := dominate (L := L) (v := v) hK hu
        (fun i _ _ hj => redirect_ge (hK i) hj) (fun _ hj => redirect_ge hu hj) n p hp
      simp [h]
  · intro L v hL hv onv onL n
    rw [error_overlap hK hL hu hv]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply sub_le_sub_left
    apply Finset.sum_le_sum
    intro p _
    cases hp : inside s n p with
    | false => simp [outside_mass onL onv n p hp]
    | true => simp

end MarkovRestriction

theorem OMA.solution : type_of% @OMA.S_mo_481133.main :=
  MarkovRestriction.result
