import OMAStatements.S_mo_48026
import Mathlib

namespace OMA.P48026
open Real Finset OMA.S_mo_48026

lemma key0 {x y : ℝ} (hx0 : 0 < x) :
    1 - exp (-y) ≤ (1 - exp (-x)) * exp ((y - x) / (exp x - 1)) := by
  have hD : 0 < exp x - 1 := by linarith [add_one_lt_exp hx0.ne']
  have hD' := hD.ne'
  have e1 : (y - x) / (exp x - 1) + 1 ≤ exp ((y - x) / (exp x - 1)) := add_one_le_exp _
  have e2 : (x - y) + 1 ≤ exp (x - y) := add_one_le_exp _
  have e3 : exp (-y) = exp (-x) * exp (x - y) := by rw [← exp_add]; ring_nf
  have e4 : 1 - exp (-x) = (exp x - 1) * exp (-x) := by
    rw [sub_mul, exp_neg, mul_inv_cancel₀ (exp_pos x).ne']; ring
  have hex : 0 < exp (-x) := exp_pos _
  have hc : 0 ≤ 1 - exp (-x) := by rw [e4]; positivity
  calc 1 - exp (-y) ≤ 1 - exp (-x) + exp (-x) * (y - x) := by rw [e3]; nlinarith
    _ = (1 - exp (-x)) * ((y - x) / (exp x - 1) + 1) := by
        rw [e4]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left e1 hc

lemma le_of_root {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (u : ℝ)
    (hu : 0 < u) (hodds : odds b u = ∑ i, a i) (t : ℝ) (ht : 0 < t) :
    likelihood a b t ≤ likelihood a b u⁻¹ := by
  unfold likelihood
  have hA : ∀ s : ℝ, ∏ i, exp (-a i / s) = exp (-(∑ i, a i) * s⁻¹) := by
    intro s
    rw [← exp_sum]
    congr 1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    simp only [div_eq_mul_inv, neg_mul]
  rw [hA, hA, inv_inv]
  have hfac : ∀ j, 1 - exp (-b j / t) ≤
      (1 - exp (-b j / u⁻¹)) * exp (b j * (t⁻¹ - u) / (exp (b j * u) - 1)) := by
    intro j
    have h := key0 (x := b j * u) (y := b j * t⁻¹) (mul_pos (hb j) hu)
    have e1 : -b j / t = -(b j * t⁻¹) := by rw [neg_div, div_eq_mul_inv]
    have e2 : -b j / u⁻¹ = -(b j * u) := by rw [neg_div, div_inv_eq_mul]
    have e3 : b j * (t⁻¹ - u) = b j * t⁻¹ - b j * u := by ring
    rw [e1, e2, e3]
    exact h
  have hnn : ∀ j, 0 ≤ 1 - exp (-b j / t) := by
    intro j
    have h1 : -b j / t ≤ 0 := by rw [neg_div]; have := div_pos (hb j) ht; linarith
    have := exp_le_exp.mpr h1
    rw [exp_zero] at this
    linarith
  have hP := Finset.prod_le_prod (s := Finset.univ) (fun j _ => hnn j) (fun j _ => hfac j)
  rw [Finset.prod_mul_distrib, ← exp_sum] at hP
  have hsum : ∑ j, b j * (t⁻¹ - u) / (exp (b j * u) - 1) = (t⁻¹ - u) * ∑ i, a i := by
    rw [← hodds]
    unfold odds
    rw [Finset.mul_sum]
    congr 1
    ext j
    ring
  rw [hsum] at hP
  have hE : exp (-(∑ i, a i) * t⁻¹) * exp ((t⁻¹ - u) * ∑ i, a i) = exp (-(∑ i, a i) * u) := by
    rw [← exp_add]; ring_nf
  calc exp (-(∑ i, a i) * t⁻¹) * ∏ j, (1 - exp (-b j / t))
      ≤ exp (-(∑ i, a i) * t⁻¹) * ((∏ j, (1 - exp (-b j / u⁻¹))) * exp ((t⁻¹ - u) * ∑ i, a i)) :=
        mul_le_mul_of_nonneg_left hP (exp_pos _).le
    _ = (exp (-(∑ i, a i) * t⁻¹) * exp ((t⁻¹ - u) * ∑ i, a i)) * ∏ j, (1 - exp (-b j / u⁻¹)) := by
        ring
    _ = _ := by rw [hE]

lemma odds_strictAnti {k : ℕ} (b : Fin k → ℝ) (hb : ∀ j, 0 < b j) (hk : 0 < k) {u v : ℝ}
    (hu : 0 < u) (huv : u < v) : odds b v < odds b u := by
  unfold odds
  apply Finset.sum_lt_sum_of_nonempty ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  intro j _
  have h1 : 0 < b j * u := mul_pos (hb j) hu
  have h2 : b j * u < b j * v := mul_lt_mul_of_pos_left huv (hb j)
  have h3 := add_one_lt_exp h1.ne'
  have h4 := exp_lt_exp.mpr h2
  exact div_lt_div_of_pos_left (hb j) (by linarith) (by linarith)

lemma exists_root {m k : ℕ} (a : Fin m → ℝ) (b : Fin k → ℝ) (ha : ∀ i, 0 < a i)
    (hb : ∀ j, 0 < b j) (hm : 0 < m) (hk : 0 < k) :
    ∃ u, 0 < u ∧ odds b u = ∑ i, a i := by
  have hA : 0 < ∑ i, a i := Finset.sum_pos (fun i _ => ha i) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  have hterm_nonneg : ∀ j u, 0 < u → 0 ≤ b j / (exp (b j * u) - 1) := by
    intro j u hu
    have h0 : 0 < b j * u := mul_pos (hb j) hu
    have := add_one_lt_exp h0.ne'
    exact div_nonneg (hb j).le (by linarith)
  have hcont : ∀ u1 u2 : ℝ, 0 < u1 → ContinuousOn (odds b) (Set.Icc u1 u2) := by
    intro u1 u2 hu1
    show ContinuousOn (fun u => ∑ j, b j / (exp (b j * u) - 1)) _
    apply continuousOn_finsetSum
    intro j _
    apply ContinuousOn.div continuousOn_const (by fun_prop)
    intro x hx
    have h0 : 0 < b j * x := mul_pos (hb j) (lt_of_lt_of_le hu1 hx.1)
    have := add_one_lt_exp h0.ne'
    linarith
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  set A := ∑ i, a i with hAdef
  set u2 : ℝ := k / A with hu2
  have hu2pos : 0 < u2 := div_pos hkpos hA
  have hup : odds b u2 ≤ A := by
    unfold odds
    have hle : ∀ j, b j / (exp (b j * u2) - 1) ≤ 1 / u2 := by
      intro j
      have h0 : 0 < b j * u2 := mul_pos (hb j) hu2pos
      have h1 := add_one_le_exp (b j * u2)
      calc b j / (exp (b j * u2) - 1) ≤ b j / (b j * u2) :=
            div_le_div_of_nonneg_left (hb j).le h0 (by linarith)
        _ = 1 / u2 := by field_simp [(hb j).ne']
    calc ∑ j, b j / (exp (b j * u2) - 1) ≤ ∑ _j : Fin k, 1 / u2 :=
          Finset.sum_le_sum (fun j _ => hle j)
      _ = A := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hu2]
          field_simp
  set j0 : Fin k := ⟨0, hk⟩
  set c : ℝ := b j0 / A with hc
  have hcpos : 0 < c := div_pos (hb j0) hA
  set u1 : ℝ := log (1 + c) / b j0 with hu1
  have hlogpos : 0 < log (1 + c) := log_pos (by linarith)
  have hu1pos : 0 < u1 := div_pos hlogpos (hb j0)
  have hlow : A ≤ odds b u1 := by
    unfold odds
    have hexp : exp (b j0 * u1) = 1 + c := by
      rw [hu1, mul_div_cancel₀ _ (hb j0).ne', exp_log (by linarith)]
    have hterm : b j0 / (exp (b j0 * u1) - 1) = A := by
      rw [hexp, hc]; field_simp [(hb j0).ne']; ring
    rw [← hterm]
    exact Finset.single_le_sum (f := fun j => b j / (exp (b j * u1) - 1))
      (fun j _ => hterm_nonneg j u1 hu1pos) (Finset.mem_univ j0)
  have hu12 : u1 ≤ u2 := by
    have h1 : log (1 + c) ≤ c := by
      have := log_le_sub_one_of_pos (show 0 < 1 + c by linarith); linarith
    have h2 : u1 ≤ c / b j0 := div_le_div_of_nonneg_right h1 (hb j0).le
    have h3 : c / b j0 = 1 / A := by rw [hc]; field_simp [(hb j0).ne']
    have h4 : 1 / A ≤ u2 := by
      rw [hu2]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hk) hA.le
    linarith
  obtain ⟨u, hu, hval⟩ := intermediate_value_Icc' hu12 (hcont u1 u2 hu1pos) ⟨hup, hlow⟩
  exact ⟨u, lt_of_lt_of_le hu1pos hu.1, hval⟩

end OMA.P48026

open Real OMA.S_mo_48026 OMA.P48026 in
theorem OMA.solution : type_of% @OMA.S_mo_48026.main := by
  intro m k a b ha hb hmk
  have part2 : 0 < m → 0 < k → ∃! u : ℝ,
      0 < u ∧ odds b u = ∑ i, a i ∧ Maximizes (likelihood a b) u⁻¹ := by
    intro hm hk
    obtain ⟨u, hu, hodds⟩ := exists_root a b ha hb hm hk
    refine ⟨u, ⟨hu, hodds, inv_pos.mpr hu, fun t ht => le_of_root a b hb u hu hodds t ht⟩, ?_⟩
    rintro y ⟨hy, hyodds, -⟩
    rcases lt_trichotomy y u with h | h | h
    · have := odds_strictAnti b hb hk hy h; linarith
    · exact h
    · have := odds_strictAnti b hb hk hu h; linarith
  refine ⟨⟨?_, ?_⟩, part2⟩
  · rintro ⟨s, hs, hmax⟩
    by_contra hcon
    rcases Nat.eq_zero_or_pos m with hm0 | hm
    · subst hm0
      have hk : 0 < k := by omega
      have hlt : likelihood a b s < likelihood a b (s / 2) := by
        unfold likelihood
        simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        apply Finset.prod_lt_prod_of_nonempty
        · intro j _
          have h1 : -b j / s < 0 := by rw [neg_div]; have := div_pos (hb j) hs; linarith
          have := exp_lt_exp.mpr h1
          rw [exp_zero] at this
          linarith
        · intro j _
          have h0 : 0 < b j / s := div_pos (hb j) hs
          have e : -b j / (s / 2) = 2 * (-b j / s) := by field_simp
          have h1 : -b j / (s / 2) < -b j / s := by rw [e, neg_div]; linarith
          have := exp_lt_exp.mpr h1
          linarith
        · exact ⟨⟨0, hk⟩, Finset.mem_univ _⟩
      have := hmax (s / 2) (by linarith)
      linarith
    · have hk0 : k = 0 := by
        by_contra h
        exact hcon ⟨hm, Nat.pos_of_ne_zero h⟩
      subst hk0
      have hlt : likelihood a b s < likelihood a b (2 * s) := by
        unfold likelihood
        simp only [Finset.univ_eq_empty, Finset.prod_empty, mul_one]
        apply Finset.prod_lt_prod_of_nonempty
        · intro i _
          exact exp_pos _
        · intro i _
          have h0 : 0 < a i / s := div_pos (ha i) hs
          have e : -a i / (2 * s) = (-a i / s) / 2 := by field_simp
          have h1 : -a i / s < -a i / (2 * s) := by rw [e, neg_div]; linarith
          exact exp_lt_exp.mpr h1
        · exact ⟨⟨0, hm⟩, Finset.mem_univ _⟩
      have := hmax (2 * s) (by linarith)
      linarith
  · rintro ⟨hm, hk⟩
    obtain ⟨u, ⟨hu, -, hmax⟩, -⟩ := part2 hm hk
    exact ⟨_, hmax⟩
