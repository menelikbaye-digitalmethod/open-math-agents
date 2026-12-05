import OMAStatements.S_mo_299216

open OMA.S_mo_299216 MeasureTheory
open scoped BigOperators

private theorem score_decreases {P V dP dV : ℝ}
    (hP : 0 < P) (hV : 0 < V) (hP' : 0 ≤ P + dP) (hdV : dV ≠ 0)
    (hcmp : 2 * dP * V ≤ 3 * P * dV) :
    (P + dP)^2 / (V + dV)^3 < P^2 / V^3 := by
  let q := dP / P
  let r := dV / V
  have hq : -1 ≤ q := (le_div_iff₀ hP).mpr (by linarith)
  have hrne : r ≠ 0 := div_ne_zero hdV hV.ne'
  have hqr : 2*q ≤ 3*r := by
    change 2 * (dP / P) ≤ 3 * (dV / V)
    rw [← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ hP hV]
    linarith only [hcmp]
  have hr : -(2/3 : ℝ) ≤ r := by linarith
  have hden : 0 < (1+r)^3 := pow_pos (by linarith) _
  have hs : (1+q)^2 ≤ (1+3/2*r)^2 := by
    have hh : 0 ≤ ((1+3/2*r) - (1+q)) * ((1+3/2*r) + (1+q)) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hh]
  have hb : (1+3/2*r)^2 < (1+r)^3 := by
    have hh : 0 < r^2*(3/4+r) :=
      mul_pos (sq_pos_of_ne_zero hrne) (by linarith)
    nlinarith only [hh]
  have hfrac : (1+q)^2 / (1+r)^3 < 1 := (div_lt_one hden).mpr (hs.trans_lt hb)
  have hpn : P + dP = P * (1+q) := by
    dsimp [q]
    field_simp
  have hvn : V + dV = V * (1+r) := by
    dsimp [r]
    field_simp
  rw [hpn, hvn, mul_pow, mul_pow, mul_div_mul_comm]
  simpa only [mul_one] using mul_lt_mul_of_pos_left hfrac (by positivity : 0 < P^2/V^3)

theorem OMA.solution : type_of% @OMA.S_mo_299216.main := by
  constructor
  · intro ι _ _ v p hv hp
    classical
    let C : Finset (Finset ι) := Finset.univ.filter Finset.Nonempty
    have hC : C.Nonempty :=
      ⟨{Classical.arbitrary ι}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _⟩⟩
    obtain ⟨A, hA, hmin⟩ := Finset.exists_min_image C (momentScore v p) hC
    have hAn : A.Nonempty := (Finset.mem_filter.mp hA).2
    have hleast (B : Finset ι) (hBn : B.Nonempty) :
        momentScore v p A ≤ momentScore v p B :=
      hmin B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBn⟩)
    let V := ∑ i ∈ A, v i
    let P := ∑ i ∈ A, p i
    have hV : 0 < V := Finset.sum_pos (fun i _ => hv i) hAn
    have hP : 0 < P := Finset.sum_pos (fun i _ => hp i) hAn
    refine ⟨A, hAn, hleast, fun i => ?_⟩
    have hratio : p i / v i < 3*P/(2*V) ↔ 2*p i*V < 3*P*v i := by
      rw [div_lt_div_iff₀ (hv i) (by positivity : 0 < 2*V)]
      constructor <;> intro H <;> linarith only [H]
    rw [hratio]
    constructor
    · intro hi
      by_cases herase : (A.erase i).Nonempty
      · by_contra! hbad
        have hperase : (∑ j ∈ A.erase i, p j) = P - p i := by
          have hh := Finset.sum_erase_add (s := A) p hi
          dsimp [P]
          linarith
        have hverase : (∑ j ∈ A.erase i, v j) = V - v i := by
          have hh := Finset.sum_erase_add (s := A) v hi
          dsimp [V]
          linarith
        have hp' : 0 ≤ P + (-p i) := by
          rw [← sub_eq_add_neg, ← hperase]
          exact (Finset.sum_pos (fun j _ => hp j) herase).le
        have hh := score_decreases hP hV hp' (neg_ne_zero.mpr (hv i).ne')
          (show 2*(-p i)*V ≤ 3*P*(-v i) by linarith only [hbad])
        have hleast' := hleast (A.erase i) herase
        change P^2 / V^3 ≤ (∑ j ∈ A.erase i, p j)^2 / (∑ j ∈ A.erase i, v j)^3 at hleast'
        rw [hperase, hverase, sub_eq_add_neg, sub_eq_add_neg] at hleast'
        exact (not_lt_of_ge hleast') hh
      · have he : A = {i} := by
          ext j
          constructor
          · intro hj
            by_contra hji
            exact herase ⟨j, Finset.mem_erase.mpr ⟨by simpa using hji, hj⟩⟩
          · intro hj
            rwa [Finset.mem_singleton.mp hj]
        have hv1 : V = v i := by simp [V, he]
        have hp1 : P = p i := by simp [P, he]
        rw [hv1, hp1]
        nlinarith only [mul_pos (hp i) (hv i)]
    · intro hi
      by_contra hnot
      have hh := score_decreases hP hV (add_nonneg hP.le (hp i).le) (hv i).ne' hi.le
      have hleast' := hleast (insert i A) (Finset.insert_nonempty _ _)
      change P^2 / V^3 ≤ (∑ j ∈ insert i A, p j)^2 / (∑ j ∈ insert i A, v j)^3 at hleast'
      rw [Finset.sum_insert hnot, Finset.sum_insert hnot, add_comm (p i), add_comm (v i)] at hleast'
      exact (not_lt_of_ge hleast') hh
  · intro μ _ F G ε hF hG hε z
    rw [← integral_sub (hF z) (hG z)]
    refine abs_integral_le_integral_abs.trans ?_
    have hi := ((hF z).sub (hG z)).abs
    calc
      (∫ y, |F (z-y)-G (z-y)| ∂μ) ≤ ∫ _y : ℝ, ε ∂μ :=
        integral_mono hi (integrable_const _) (fun y => hε (z-y))
      _ = ε := by simp
