import OMAStatements.S_mo_198512
import Mathlib

namespace OMA.P_mo_198512

open Filter OMA.S_mo_198512

lemma term_bound (s : ℂ) (m n : ℕ) :
    ‖term s m n‖ ≤ 1 / (m : ℝ) ^ s.re * (1 / (n : ℝ) ^ s.re) := by
  unfold term
  split_ifs with h
  · have hm : 0 < m := by omega
    have hn : 0 < n := by omega
    rw [norm_mul, norm_mul, norm_div, norm_div, norm_one, Complex.norm_natCast_cpow_of_pos hm,
      Complex.norm_natCast_cpow_of_pos hn]
    have hj : ‖(jacobiSym (m : ℤ) n : ℂ)‖ ≤ 1 := by
      rcases jacobiSym.trichotomy (m : ℤ) n with h | h | h <;> simp [h]
    calc _ ≤ 1 * (1 / (m : ℝ) ^ s.re * (1 / (n : ℝ) ^ s.re)) :=
          mul_le_mul_of_nonneg_right hj (by positivity)
      _ = _ := one_mul _
  · rw [norm_zero]
    positivity

lemma conv (s : ℂ) (hs : 1 < s.re) : ∃ z : ℂ, Tendsto (rect s) atTop (nhds z) := by
  have hg : Summable (fun n : ℕ => 1 / (n : ℝ) ^ s.re) := Real.summable_one_div_nat_rpow.mpr hs
  have hgg : Summable (fun x : ℕ × ℕ => 1 / (x.1 : ℝ) ^ s.re * (1 / (x.2 : ℝ) ^ s.re)) :=
    hg.mul_of_nonneg hg (fun _ => by positivity) (fun _ => by positivity)
  have hF : Summable (fun x : ℕ × ℕ => term s x.1 x.2) :=
    Summable.of_norm_bounded hgg (fun x => term_bound s x.1 x.2)
  refine ⟨∑' x : ℕ × ℕ, term s x.1 x.2, ?_⟩
  have ht : Tendsto (fun p : ℕ × ℕ => Finset.range p.1 ×ˢ Finset.range p.2) atTop atTop :=
    tendsto_atTop_finset_of_monotone
      (fun p p' h => Finset.product_subset_product (Finset.range_mono h.1) (Finset.range_mono h.2))
      (fun x => ⟨(x.1 + 1, x.2 + 1), by simp⟩)
  have h1 := hF.hasSum.comp ht
  refine h1.congr (fun p => ?_)
  simp only [rect, Function.comp]
  rw [Finset.sum_product_right]

lemma term_sq (s : ℝ) (q m : ℕ) (hq : q % 2 = 1) :
    term (s : ℂ) m (q ^ 2) =
      ((if Nat.Coprime m (q ^ 2) ∧ m % 4 = 1 then
        1 / (m : ℝ) ^ s * (1 / ((q ^ 2 : ℕ) : ℝ) ^ s) else 0 : ℝ) : ℂ) := by
  have hN : q ^ 2 % 4 = 1 := by
    obtain ⟨c, rfl⟩ : ∃ c, q = 2 * c + 1 := ⟨q / 2, by omega⟩
    have : (2 * c + 1) ^ 2 = 1 + 4 * (c ^ 2 + c) := by ring
    rw [this, Nat.add_mul_mod_self_left]
  unfold term
  by_cases h : Nat.Coprime m (q ^ 2) ∧ m % 4 = 1
  · rw [if_pos ⟨h.1, h.2, hN⟩, if_pos h]
    have hj : jacobiSym (m : ℤ) (q ^ 2) = 1 := by
      rw [jacobiSym.pow_right]
      apply jacobiSym.sq_one
      rw [Int.gcd_natCast_natCast]
      exact (Nat.coprime_pow_right_iff (by norm_num) m q).mp h.1
    rw [hj, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_div,
      Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_cpow (Nat.cast_nonneg _)]
    simp
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg h]
    simp

lemma no_conv (s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) (z : ℂ)
    (hz : Tendsto (rect (s : ℂ)) atTop (nhds z)) : False := by
  have h1 := Metric.tendsto_nhds.mp hz (1 / 2) (by norm_num)
  obtain ⟨⟨M0, N0⟩, h2⟩ := Filter.eventually_atTop.mp h1
  set q : ℕ := 2 * N0 + 1 with hq
  have hqN : N0 ≤ q ^ 2 := by nlinarith
  set f : ℕ → ℝ := fun m => if Nat.Coprime m (q ^ 2) ∧ m % 4 = 1 then
        1 / (m : ℝ) ^ s * (1 / ((q ^ 2 : ℕ) : ℝ) ^ s) else 0 with hf
  have hf0 : ∀ m, 0 ≤ f m := by
    intro m
    simp only [hf]
    split_ifs
    · positivity
    · exact le_rfl
  have hrow : ∀ M, M0 ≤ M → ∑ m ∈ Finset.range M, f m ≤ 1 := by
    intro M hM
    have ha := h2 (M, q ^ 2 + 1) ⟨hM, by simp; omega⟩
    have hb := h2 (M, q ^ 2) ⟨hM, hqN⟩
    have hd : rect (s : ℂ) (M, q ^ 2 + 1) - rect (s : ℂ) (M, q ^ 2)
        = ((∑ m ∈ Finset.range M, f m : ℝ) : ℂ) := by
      simp only [rect, Finset.sum_range_succ, add_sub_cancel_left]
      rw [Complex.ofReal_sum]
      exact Finset.sum_congr rfl (fun m _ => term_sq s q m (by omega))
    have hn : ‖rect (s : ℂ) (M, q ^ 2 + 1) - rect (s : ℂ) (M, q ^ 2)‖ < 1 := by
      have := dist_triangle_right (rect (s : ℂ) (M, q ^ 2 + 1)) (rect (s : ℂ) (M, q ^ 2)) z
      rw [← dist_eq_norm]
      linarith
    rw [hd, Complex.norm_real, Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn.le
  have hall : ∀ M, ∑ m ∈ Finset.range M, f m ≤ 1 := by
    intro M
    refine le_trans ?_ (hrow (max M M0) (le_max_right _ _))
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono (le_max_left _ _)) (fun m _ _ => hf0 m)
  have hsum : Summable f := summable_of_sum_range_le hf0 hall
  have hinj : Function.Injective (fun j : ℕ => 1 + 4 * j * q) := by
    intro a b hab
    simp only at hab
    have : 4 * a * q = 4 * b * q := by omega
    have hq0 : 0 < q := by omega
    have := Nat.eq_of_mul_eq_mul_right hq0 this
    omega
  have hsub : Summable (fun j : ℕ => f (1 + 4 * j * q)) := hsum.comp_injective hinj
  set c : ℝ := 1 / ((4 * q + 1 : ℕ) : ℝ) ^ s * (1 / ((q ^ 2 : ℕ) : ℝ) ^ s) with hc
  have hq0 : 0 < q := by omega
  have hcpos : 0 < c := by
    have h3 : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by positivity
    have h4 : (0 : ℝ) < ((q ^ 2 : ℕ) : ℝ) := by positivity
    positivity
  have hle : ∀ j : ℕ, c * (1 / (j : ℝ) ^ s) ≤ f (1 + 4 * j * q) := by
    intro j
    have hcond : Nat.Coprime (1 + 4 * j * q) (q ^ 2) ∧ (1 + 4 * j * q) % 4 = 1 := by
      refine ⟨Nat.Coprime.pow_right 2 ((Nat.coprime_add_mul_right_left 1 q (4 * j)).mpr
        (Nat.coprime_one_left q)), ?_⟩
      rw [mul_assoc, Nat.add_mul_mod_self_left]
    simp only [hf]
    rw [if_pos hcond]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [Real.zero_rpow hs0.ne']
      positivity
    · have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      have h3 : (0 : ℝ) < ((4 * q + 1 : ℕ) : ℝ) := by positivity
      have h5 : ((1 + 4 * j * q : ℕ) : ℝ) ≤ ((4 * q + 1 : ℕ) : ℝ) * (j : ℝ) := by
        have : 1 + 4 * j * q ≤ (4 * q + 1) * j := by nlinarith
        exact_mod_cast this
      have h6 : ((1 + 4 * j * q : ℕ) : ℝ) ^ s ≤ ((4 * q + 1 : ℕ) : ℝ) ^ s * (j : ℝ) ^ s := by
        rw [← Real.mul_rpow h3.le hjr.le]
        exact Real.rpow_le_rpow (by positivity) h5 hs0.le
      have h7 : (0 : ℝ) < ((1 + 4 * j * q : ℕ) : ℝ) ^ s := by positivity
      have h8 : 1 / (((4 * q + 1 : ℕ) : ℝ) ^ s * (j : ℝ) ^ s) ≤ 1 / ((1 + 4 * j * q : ℕ) : ℝ) ^ s :=
        one_div_le_one_div_of_le h7 h6
      have h9 : (0 : ℝ) ≤ 1 / ((q ^ 2 : ℕ) : ℝ) ^ s := by positivity
      calc c * (1 / (j : ℝ) ^ s)
          = 1 / (((4 * q + 1 : ℕ) : ℝ) ^ s * (j : ℝ) ^ s) * (1 / ((q ^ 2 : ℕ) : ℝ) ^ s) := by
            rw [hc]; ring
        _ ≤ 1 / ((1 + 4 * j * q : ℕ) : ℝ) ^ s * (1 / ((q ^ 2 : ℕ) : ℝ) ^ s) :=
            mul_le_mul_of_nonneg_right h8 h9
  have hcg : Summable (fun j : ℕ => c * (1 / (j : ℝ) ^ s)) :=
    Summable.of_nonneg_of_le (fun j => by positivity) hle hsub
  have hg : Summable (fun j : ℕ => 1 / (j : ℝ) ^ s) := (summable_mul_left_iff hcpos.ne').mp hcg
  have := Real.summable_one_div_nat_rpow.mp hg
  linarith

end OMA.P_mo_198512

open Filter OMA.S_mo_198512 OMA.P_mo_198512 in
theorem OMA.solution : type_of% @OMA.S_mo_198512.main := by
  refine ⟨fun s hs => conv s hs, ?_⟩
  intro σ hσ
  by_contra hlt
  rw [not_le] at hlt
  set s : ℝ := (max σ 0 + 1) / 2 with hs
  have hm : max σ 0 < 1 := max_lt hlt one_pos
  have h0 : 0 ≤ max σ 0 := le_max_right _ _
  have h1 : σ ≤ max σ 0 := le_max_left _ _
  obtain ⟨z, hz⟩ := hσ (s : ℂ) (by rw [Complex.ofReal_re]; linarith)
  exact no_conv s (by linarith) (by linarith) z hz
