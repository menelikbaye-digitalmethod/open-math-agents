import OMAStatements.S_mo_402997
import Mathlib

namespace OMA.P_mo_402997

open OMA.S_mo_402997

/-- Indicator of the lattice segment from `(0,0)` to `(1,1)`. -/
noncomputable def F (v : Fin 2 → ℤ) : ℝ :=
  if v 0 = v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 then 1 else 0

/-- Indicator of the lattice segment from `(1,0)` to `(0,1)`. -/
noncomputable def G (v : Fin 2 → ℤ) : ℝ :=
  if v 0 + v 1 = 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1 then 1 else 0

lemma int_between {a b c : ℤ} {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : (c : ℝ) = t * a + (1 - t) * b) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    0 ≤ c ∧ c ≤ 1 := by
  have ha0' : (0 : ℝ) ≤ a := by exact_mod_cast ha0
  have ha1' : (a : ℝ) ≤ 1 := by exact_mod_cast ha1
  have hb0' : (0 : ℝ) ≤ b := by exact_mod_cast hb0
  have hb1' : (b : ℝ) ≤ 1 := by exact_mod_cast hb1
  have h1t : 0 ≤ 1 - t := by linarith
  constructor
  · have : (0 : ℝ) ≤ c := by rw [h]; positivity
    exact_mod_cast this
  · have : (c : ℝ) ≤ 1 := by
      rw [h]; nlinarith [mul_le_mul_of_nonneg_left ha1' ht0, mul_le_mul_of_nonneg_left hb1' h1t]
    exact_mod_cast this

/-- An indicator of a set `S` that contains every lattice point on a segment between two of its
points is log-concave. -/
lemma indicator_logConcave (S : (Fin 2 → ℤ) → Prop) [DecidablePred S]
    (hS : ∀ (x y z : Fin 2 → ℤ) (t : ℝ), 0 ≤ t → t ≤ 1 →
      (∀ i, (z i : ℝ) = t * x i + (1 - t) * y i) → S x → S y → S z) :
    IsLogConcave (fun v => if S v then (1 : ℝ) else 0) := by
  refine ⟨fun x => by
    show 0 ≤ (if S x then (1 : ℝ) else 0)
    split_ifs <;> norm_num, ?_⟩
  intro x y z t ht0 ht1 hz
  by_cases hzS : S z
  · simp only [hzS, if_true]
    apply mul_le_one₀
    · apply Real.rpow_le_one (by split_ifs <;> norm_num) (by split_ifs <;> norm_num) ht0
    · apply Real.rpow_nonneg; split_ifs <;> norm_num
    · apply Real.rpow_le_one (by split_ifs <;> norm_num) (by split_ifs <;> norm_num)
      linarith
  · simp only [hzS, if_false]
    have hxy : ¬ S x ∨ ¬ S y := by
      by_contra hc
      rw [not_or, not_not, not_not] at hc
      exact hzS (hS x y z t ht0 ht1 hz hc.1 hc.2)
    rcases hxy with hx | hy
    · rcases eq_or_lt_of_le ht0 with h0 | h0
      · subst h0
        have : z = y := by
          funext i
          have := hz i
          simp at this
          exact_mod_cast this
        subst this
        simp [hzS]
      · simp [hx, Real.zero_rpow h0.ne']
    · rcases eq_or_lt_of_le ht1 with h1 | h1
      · subst h1
        have : z = x := by
          funext i
          have := hz i
          simp at this
          exact_mod_cast this
        subst this
        simp [hzS]
      · have : (1 - t) ≠ 0 := by linarith
        simp [hy, Real.zero_rpow this]

lemma F_lc : IsLogConcave F := by
  have := indicator_logConcave (fun v : Fin 2 → ℤ => v 0 = v 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1) ?_
  · exact this
  intro x y z t ht0 ht1 hz hx hy
  have h0 := hz 0
  have h1 := hz 1
  refine ⟨?_, int_between ht0 ht1 h0 hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩
  have : (z 0 : ℝ) = z 1 := by
    rw [h0, h1, hx.1, hy.1]
  exact_mod_cast this

lemma G_lc : IsLogConcave G := by
  have := indicator_logConcave (fun v : Fin 2 → ℤ => v 0 + v 1 = 1 ∧ 0 ≤ v 0 ∧ v 0 ≤ 1) ?_
  · exact this
  intro x y z t ht0 ht1 hz hx hy
  have h0 := hz 0
  have h1 := hz 1
  refine ⟨?_, int_between ht0 ht1 h0 hx.2.1 hx.2.2 hy.2.1 hy.2.2⟩
  have hx' : (x 0 : ℝ) + x 1 = 1 := by exact_mod_cast hx.1
  have hy' : (y 0 : ℝ) + y 1 = 1 := by exact_mod_cast hy.1
  have : (z 0 : ℝ) + z 1 = 1 := by
    rw [h0, h1]; linear_combination t * hx' + (1 - t) * hy'
  exact_mod_cast this

lemma F_supp : (Function.support F).Finite := by
  apply Set.Finite.subset (Set.toFinite ({![0, 0], ![1, 1]} : Set (Fin 2 → ℤ)))
  intro v hv
  simp only [Function.mem_support, F, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at hv
  obtain ⟨h01, h0, h1⟩ := hv
  have hv0 : v 0 = 0 ∨ v 0 = 1 := by omega
  rcases hv0 with h | h
  · left; funext i; fin_cases i <;> simp [h, ← h01]
  · right; funext i; fin_cases i <;> simp [h, ← h01]

lemma G_supp : (Function.support G).Finite := by
  apply Set.Finite.subset (Set.toFinite ({![1, 0], ![0, 1]} : Set (Fin 2 → ℤ)))
  intro v hv
  simp only [Function.mem_support, G, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
    not_not] at hv
  obtain ⟨h01, h0, h1⟩ := hv
  have hv0 : v 0 = 1 ∧ v 1 = 0 ∨ v 0 = 0 ∧ v 1 = 1 := by omega
  rcases hv0 with h | h
  · left; funext i; fin_cases i <;> simp [h.1, h.2]
  · right; funext i; fin_cases i <;> simp [h.1, h.2]

lemma F_nonneg (v : Fin 2 → ℤ) : 0 ≤ F v := F_lc.1 v
lemma G_nonneg (v : Fin 2 → ℤ) : 0 ≤ G v := G_lc.1 v

lemma summ (z : Fin 2 → ℤ) : Summable (fun w => F w * G (z - w)) := by
  apply summable_of_finite_support
  apply F_supp.subset
  intro w hw
  simp only [Function.mem_support, ne_eq] at hw ⊢
  intro h
  exact hw (by rw [h, zero_mul])

lemma conv_ge (z w : Fin 2 → ℤ) (h : F w * G (z - w) = 1) : 1 ≤ conv F G z := by
  rw [← h]
  exact (summ z).le_tsum w (fun j _ => mul_nonneg (F_nonneg _) (G_nonneg _))

lemma conv_mid : conv F G ![1, 1] = 0 := by
  have : (fun w => F w * G (![1, 1] - w)) = fun _ => 0 := by
    funext w
    simp only [F, G, Pi.sub_apply]
    split_ifs with h1 h2 <;> simp_all <;> omega
  unfold conv
  rw [this, tsum_zero]

end OMA.P_mo_402997

open OMA.P_mo_402997 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_402997.main) := by
  intro h
  have hc := (h 2 F G F_supp G_supp F_lc G_lc).2 ![1, 0] ![1, 2] ![1, 1] (1 / 2)
    (by norm_num) (by norm_num) (by intro i; fin_cases i <;> norm_num)
  rw [conv_mid] at hc
  have ha : 1 ≤ OMA.S_mo_402997.conv F G ![1, 0] :=
    conv_ge _ ![0, 0] (by simp [F, G])
  have hb : 1 ≤ OMA.S_mo_402997.conv F G ![1, 2] :=
    conv_ge _ ![1, 1] (by simp [F, G])
  have h1 := Real.one_le_rpow ha (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 := Real.one_le_rpow hb (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2)
  nlinarith
