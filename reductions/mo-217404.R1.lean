import OMAStatements.S_mo_217404

/-!
# Four-color words and simultaneous thirds on a circle

Sample the sum of the four cumulative distributions in equal increments. A
prefix rounding of the resulting matrix produces one colored bead per
increment. Vanishing relative error along an unbounded sequence of word
lengths suffices because the attainable mass vectors form a compact set.
Taking complements accounts for the circular arc through the seam.

The prefix rounding in the second hypothesis follows mathematically from
D. E. Knuth, *Two-way rounding*, https://doi.org/10.1137/S0895480194264757,
using the two orders on the increments given by time and by color.
-/

namespace OMA.R_mo_217404_R1

open Set MeasureTheory OMA.S_mo_217404
open scoped unitInterval

/-- For every precision n, some multiplicity m ≥ n works for every balanced
word at that multiplicity. The two inequalities bound the absolute count
error by m / n. The value s = 2 selects the complementary pair of intervals. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∃ m : ℕ, n ≤ m ∧ ∀ w : Fin (12 * m) → Fin 4,
    (∀ i, (Finset.univ.filter (fun j => w j = i)).card = 3 * m) →
    let C := fun (i : Fin 4) (k : Fin (12 * m + 1)) =>
      (Finset.univ.filter (fun j : Fin (12 * m) => j.val < k.val ∧ w j = i)).card
    ∃ k : Fin 4 → Fin (12 * m + 1), Monotone k ∧
      ∃ s : ℕ, (s = 1 ∨ s = 2) ∧ ∀ i,
        C i (k 1) + C i (k 3) ≤ C i (k 0) + C i (k 2) + s * m + m / n ∧
        C i (k 0) + C i (k 2) + s * m ≤ C i (k 1) + C i (k 3) + m / n

/-- Round a finite matrix of cumulative color masses to a color word.
An integral column total advances by one bead at a time. -/
def H2 : Prop :=
  ∀ m : ℕ, 0 < m → ∀ V : Fin 4 → Fin (12 * m + 1) → ℝ,
    (∀ i, Monotone (V i)) → (∀ i, V i 0 = 0) →
    (∀ i, V i (Fin.last (12 * m)) = 3 * (m : ℝ)) →
    (∀ k, ∑ i, V i k = (k.val : ℝ)) →
    ∃ w : Fin (12 * m) → Fin 4,
      (∀ i, (Finset.univ.filter (fun j => w j = i)).card = 3 * m) ∧
      ∀ (i : Fin 4) (k : Fin (12 * m + 1)),
        |((Finset.univ.filter (fun j : Fin (12 * m) => j.val < k.val ∧ w j = i)).card : ℝ)
          - V i k| ≤ 1

/-- Choose ordered points at equally spaced levels of total cumulative mass.
Distinct levels force their preimages to be strictly ordered. -/
lemma sample_levels (F : Fin 4 → I → ℝ) (hcont : ∀ i, Continuous (F i))
    (hmono : ∀ i, Monotone (F i)) (hzero : ∀ i, F i 0 = 0) (hone : ∀ i, F i 1 = 1)
    (m : ℕ) (hm : 0 < m) :
    ∃ x : Fin (12 * m + 1) → I, Monotone x ∧
      (∀ k, ∑ i, (3 * (m : ℝ)) * F i (x k) = (k.val : ℝ)) ∧
      (∀ i, F i (x 0) = 0) ∧ (∀ i, F i (x (Fin.last (12 * m))) = 1) := by
  classical
  let G : I → ℝ := fun t => ∑ i, (3 * (m : ℝ)) * F i t
  have hc : Continuous G := continuous_finsetSum _ fun i _ => continuous_const.mul (hcont i)
  have hg : Monotone G := fun a b hab => Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hmono i hab) (by positivity)
  have g0 : G 0 = 0 := by simp [G, hzero]
  have g1 : G 1 = 12 * (m : ℝ) := by
    simp [G, hone, Fin.sum_univ_four]
    ring
  have along (k : Fin (12 * m + 1)) : ∃ t : I, G t = (k.val : ℝ) ∧
      (k = 0 → t = 0) ∧ (k = Fin.last (12 * m) → t = 1) := by
    by_cases hz : k = 0
    · subst k
      refine ⟨0, by simpa using g0, fun _ => rfl, ?_⟩
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    by_cases hl : k = Fin.last (12 * m)
    · subst k
      exact ⟨1, by simpa using g1, fun e => (hz e).elim, fun _ => rfl⟩
    have mem : (k.val : ℝ) ∈ Icc (G 0) (G 1) := by
      rw [g0, g1]
      exact ⟨by positivity, by exact_mod_cast (show k.val ≤ 12 * m by omega)⟩
    obtain ⟨t, ht⟩ := intermediate_value_univ (0 : I) 1 hc mem
    exact ⟨t, ht, fun e => (hz e).elim, fun e => (hl e).elim⟩
  choose x hx hx0 hx1 using along
  have hxm : Monotone x := by
    apply StrictMono.monotone
    intro j k hj
    apply lt_of_not_ge
    intro h
    have H := hg h
    rw [hx, hx] at H
    exact (not_le_of_gt (show (j.val : ℝ) < k.val by exact_mod_cast hj)) H
  exact ⟨x, hxm, hx, fun i => (hx0 0 rfl) ▸ hzero i,
    fun i => (hx1 (Fin.last (12 * m)) rfl) ▸ hone i⟩

private lemma approx_cuts (h₁ : H1) (h₂ : H2) (F : Fin 4 → I → ℝ)
    (hc : ∀ i, Continuous (F i)) (hm : ∀ i, Monotone (F i))
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 1)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Fin 4 → I, Monotone p ∧ ∃ s : ℕ, (s = 1 ∨ s = 2) ∧ ∀ i,
      |F i (p 1) - F i (p 0) + (F i (p 3) - F i (p 2)) - (s : ℝ) / 3| < ε := by
  classical
  obtain ⟨n, hn⟩ := exists_nat_gt (5 / ε)
  have hnpos : 0 < n := Nat.cast_pos.mp (lt_trans (by positivity : (0 : ℝ) < 5 / ε) hn)
  obtain ⟨m, hnm, hsplit⟩ := h₁ n hnpos
  have hmp : 0 < m := hnpos.trans_le hnm
  let D := m / n
  have hbound : (D : ℝ) + 4 < ε * m := by
    have floor_bound : (D : ℝ) * n ≤ m := by exact_mod_cast Nat.div_mul_le_self m n
    have mult_bound : (n : ℝ) ≤ m := by exact_mod_cast hnm
    have scale : (5 : ℝ) < ε * n := by simpa [mul_comm] using (div_lt_iff₀ hε).mp hn
    apply (mul_lt_mul_iff_of_pos_right (Nat.cast_pos.mpr hnpos : (0 : ℝ) < n)).mp
    linarith only [floor_bound, mult_bound, mul_lt_mul_of_pos_right scale (Nat.cast_pos.mpr hmp)]
  obtain ⟨x, hx, hsum, hx0, hx1⟩ := sample_levels F hc hm h0 h1 m hmp
  let V := fun (i : Fin 4) (j : Fin (12 * m + 1)) => (3 * (m : ℝ)) * F i (x j)
  obtain ⟨w, hw, hprefix⟩ := h₂ m hmp V
    (fun i _ _ hj => mul_le_mul_of_nonneg_left (hm i (hx hj)) (by positivity))
    (fun i => by simp [V, hx0]) (fun i => by simp [V, hx1]) hsum
  obtain ⟨k, hk, s, hs, hcounts⟩ := hsplit w hw
  refine ⟨x ∘ k, hx.comp hk, s, hs, fun i => ?_⟩
  let C := fun (j : Fin (12 * m + 1)) =>
    (Finset.univ.filter (fun u : Fin (12 * m) => u.val < j.val ∧ w u = i)).card
  have b₁ : (C (k 1) : ℝ) + C (k 3) ≤ C (k 0) + (C (k 2) : ℝ) + (s : ℝ) * m + D := by
    exact_mod_cast (hcounts i).1
  have b₂ : (C (k 0) : ℝ) + C (k 2) + (s : ℝ) * m ≤ C (k 1) + (C (k 3) : ℝ) + D := by
    exact_mod_cast (hcounts i).2
  have b (j : Fin 4) : -1 ≤ (C (k j) : ℝ) - (3 * (m : ℝ)) * F i (x (k j)) ∧
      (C (k j) : ℝ) - (3 * (m : ℝ)) * F i (x (k j)) ≤ 1 := (abs_le.mp (hprefix i (k j)))
  let A := F i (x (k 1)) - F i (x (k 0)) + (F i (x (k 3)) - F i (x (k 2))) - (s : ℝ) / 3
  have pos : 0 < 3 * (m : ℝ) := by positivity
  have prod_pos : 0 < (m : ℝ) * ε := mul_pos (Nat.cast_pos.mpr hmp) hε
  have room : (D : ℝ) + 4 < (3 * (m : ℝ)) * ε := by linarith only [hbound, prod_pos]
  change |A| < ε
  apply abs_lt.mpr
  constructor
  · apply lt_of_mul_lt_mul_left (a := 3 * (m : ℝ)) _ pos.le
    dsimp [A]
    linarith only [room, b₂, (b 1).2, (b 3).2, (b 0).1, (b 2).1]
  · apply lt_of_mul_lt_mul_left (a := 3 * (m : ℝ)) _ pos.le
    dsimp [A]
    linarith only [room, b₁, (b 1).1, (b 3).1, (b 0).2, (b 2).2]

private lemma exact_cuts (h₁ : H1) (h₂ : H2) (F : Fin 4 → I → ℝ)
    (hc : ∀ i, Continuous (F i)) (hm : ∀ i, Monotone (F i))
    (h0 : ∀ i, F i 0 = 0) (h1 : ∀ i, F i 1 = 1) :
    ∃ p : Fin 4 → I, Monotone p ∧
      ((∀ i, F i (p 1) - F i (p 0) + (F i (p 3) - F i (p 2)) = 1 / 3) ∨
       (∀ i, F i (p 1) - F i (p 0) + (F i (p 3) - F i (p 2)) = 2 / 3)) := by
  let S := {p : Fin 4 → I | Monotone p}
  let A := fun (p : Fin 4 → I) (i : Fin 4) => F i (p 1) - F i (p 0) + (F i (p 3) - F i (p 2))
  let B := fun (p : Fin 4 → I) (i : Fin 4) => 1 - A p i
  have ca : ∀ i, Continuous fun p => A p i := fun i =>
    ((hc i |>.comp (continuous_apply 1)).sub (hc i |>.comp (continuous_apply 0))).add
      ((hc i |>.comp (continuous_apply 3)).sub (hc i |>.comp (continuous_apply 2)))
  have cS : IsCompact S := isClosed_monotone.isCompact
  have closed : IsClosed (A '' S ∪ B '' S) :=
    ((cS.image (continuous_pi (fun i => ca i))).union
      (cS.image (continuous_pi (fun i => continuous_const.sub (ca i))))).isClosed
  have mem : (fun _ : Fin 4 => (1 : ℝ) / 3) ∈ A '' S ∪ B '' S := by
    rw [← closed.closure_eq, Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨p, hp, s, hcase, hs⟩ := approx_cuts h₁ h₂ F hc hm h0 h1 ε hε
    rcases hcase with rfl | rfl
    · refine ⟨A p, Or.inl ⟨p, hp, rfl⟩, (dist_pi_lt_iff hε).2 (fun i => ?_)⟩
      simpa [A, Real.dist_eq, abs_sub_comm] using hs i
    · refine ⟨B p, Or.inr ⟨p, hp, rfl⟩, (dist_pi_lt_iff hε).2 (fun i => ?_)⟩
      rw [Real.dist_eq]
      change |1 / 3 - (1 - A p i)| < ε
      convert hs i using 2
      dsimp [A]
      ring
  rcases mem with ⟨p, hp, h⟩ | ⟨p, hp, h⟩
  · exact ⟨p, hp, Or.inl fun i => congrFun h i⟩
  · refine ⟨p, hp, Or.inr (fun i => ?_)⟩
    have e := congrFun h i
    change 1 - A p i = 1 / 3 at e
    change A p i = 2 / 3
    linarith

private lemma cumulative_diff (μ : Measure ℝ) [IsFiniteMeasure μ] {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : μ.real (Ioc a b) = μ.real (Ioc 0 b) - μ.real (Ioc 0 a) := by
  have h := measureReal_union (μ := μ) (Ioc_disjoint_Ioc_of_le (a := (0 : ℝ)) (b := a)
    (c := a) (d := b) le_rfl) measurableSet_Ioc
  rw [Ioc_union_Ioc_eq_Ioc ha hab] at h
  linarith

private lemma cumulative_continuous (μ : Measure ℝ) [IsFiniteMeasure μ] [NullSingletonClass μ] :
    Continuous (fun x : I => μ.real (Ioc 0 (x : ℝ))) := by
  have H := intervalIntegral.continuousOn_primitive (a := 0) (b := 1) (μ := μ)
    (f := fun _ : ℝ => (1 : ℝ)) (integrable_const 1).integrableOn
  simpa [setIntegral_const, Set.domRestrict_def] using H.domRestrict

private lemma third_of_real (μ : Measure ℝ) [IsFiniteMeasure μ] (s : Set ℝ)
    (h : μ.real s = 1 / 3) : μ s = (1 : ENNReal) / 3 := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top μ s) (by norm_num)).mp
  simpa [ENNReal.toReal_div, measureReal_def] using h

theorem main : H1 → H2 → type_of% @OMA.S_mo_217404.main := by
  intro h₁ h₂ μ hprob hnull hsupport
  let (i : Fin 4) : IsProbabilityMeasure (μ i) := hprob i
  let (i : Fin 4) : NullSingletonClass (μ i) := hnull i
  let F := fun (i : Fin 4) (t : I) => (μ i).real (Ioc 0 (t : ℝ))
  have h0 (i : Fin 4) : F i 0 = 0 := by simp [F]
  have h1 (i : Fin 4) : F i 1 = 1 := by
    change ((μ i) (Ioc 0 1)).toReal = 1
    rw [measure_congr Ioc_ae_eq_Icc, hsupport i]
    simp
  have hm (i : Fin 4) : Monotone (F i) := fun _ _ h => measureReal_mono (Ioc_subset_Ioc_right h)
  obtain ⟨p, hp, h⟩ := exact_cuts h₁ h₂ F (fun i => cumulative_continuous (μ i)) hm h0 h1
  have h01 : (p 0 : ℝ) ≤ p 1 := hp (by decide : (0 : Fin 4) ≤ 1)
  have h12 : (p 1 : ℝ) ≤ p 2 := hp (by decide : (1 : Fin 4) ≤ 2)
  have h23 : (p 2 : ℝ) ≤ p 3 := hp (by decide : (2 : Fin 4) ≤ 3)
  have hd (i : Fin 4) (a b : I) (hab : (a : ℝ) ≤ b) :
      (μ i).real (Ioc (a : ℝ) b) = F i b - F i a := cumulative_diff (μ i) a.2.1 hab
  rcases h with h | h
  · refine ⟨p 0, p 1, p 2, p 3, (p 0).2, (p 1).2, (p 2).2, (p 3).2, fun i => ?_⟩
    apply third_of_real
    simp only [circleArc, if_pos h01, if_pos h23]
    rw [← measureReal_congr (μ := μ i) (Ioc_ae_eq_Icc.union Ioc_ae_eq_Icc),
      measureReal_union (Ioc_disjoint_Ioc_of_le h12) measurableSet_Ioc,
      hd i _ _ h01, hd i _ _ h23, h i]
  · have sep : ¬ (p 3 : ℝ) ≤ p 0 := by
      intro he
      have e01 : p 0 = p 1 := Subtype.ext (le_antisymm h01 (h12.trans (h23.trans he)))
      have e23 : p 2 = p 3 := Subtype.ext (le_antisymm h23 (he.trans (h01.trans h12)))
      have z := h 0
      rw [e01, e23] at z
      norm_num at z
    refine ⟨p 1, p 2, p 3, p 0, (p 1).2, (p 2).2, (p 3).2, (p 0).2, fun i => ?_⟩
    apply third_of_real
    simp only [circleArc, if_pos h12, if_neg sep]
    rw [← measureReal_congr (μ := μ i) (Ioc_ae_eq_Icc.union (Ioc_ae_eq_Icc.union Ioc_ae_eq_Icc))]
    rw [measureReal_union
      (Set.disjoint_union_right.mpr ⟨Ioc_disjoint_Ioc_of_le h23, (Ioc_disjoint_Ioc_of_le h01).symm⟩)
      (measurableSet_Ioc.union measurableSet_Ioc),
      measureReal_union (Ioc_disjoint_Ioc_of_le (h01.trans (h12.trans h23))).symm measurableSet_Ioc,
      hd i _ _ h12, cumulative_diff (μ i) (p 3).2.1 (p 3).2.2]
    change F i (p 2) - F i (p 1) + (F i 1 - F i (p 3) + F i (p 0)) = 1 / 3
    linarith only [h i, h1 i]

end OMA.R_mo_217404_R1
