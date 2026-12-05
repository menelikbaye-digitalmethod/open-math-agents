import OMAReductions.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

open MeasureTheory Filter

theorem OMA.solution : OMA.R_wp_banach_s_problem_is_there_an_ergodic_system_with_simple_lebesgue_spectrum_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  classical
  intro n t
  dsimp only
  intro p w hp hw hbound e he
  let μ : Measure UnitAddCircle := AddCircle.haarAddCircle
  let P := Fin n → UnitAddCircle → ℝ
  let D (f g : P) := ∑ i, ∫ z, |f i z - g i z| ∂μ
  let u : ℝ := e / 2 ^ (t + 1)
  have hu : 0 < u := by dsimp [u]; positivity
  refine ⟨u, hu, ?_⟩
  intro R hC hstart hstep
  let F {k : ℕ} (L : Fin k → ℤ) : P := fun i z => p i z * ∏ j, w (L j) i z
  have hF {k : ℕ} (L : Fin k → ℤ) (i : Fin n) : Continuous (F L i) := by
    apply (hp i).mul
    exact continuous_finsetProd _ (fun j _ => hw (L j) i)
  have intC {a : UnitAddCircle → ℝ} (ha : Continuous a) : Integrable a μ :=
    integrableOn_univ.mp (ha.continuousOn.integrableOn_compact isCompact_univ)
  have boundStep {k : ℕ} (L : Fin k → ℤ) (m : ℤ) (f g : P)
      (hf : R k f) (hg : R (k+1) g) :
      D (fun i z => F L i z * w m i z) g ≤
        2 * D (F L) f + D (fun i z => f i z * w m i z) g := by
    unfold D
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    have hA := hF L i
    have hf' := hC k f hf i
    have hg' := hC (k+1) g hg i
    have hw' := hw m i
    rw [← integral_const_mul, ← integral_add (intC (by fun_prop)) (intC (by fun_prop))]
    apply integral_mono (intC (by fun_prop)) (intC (by fun_prop))
    intro z
    calc
      |F L i z * w m i z - g i z| =
          |(F L i z - f i z) * w m i z + (f i z * w m i z - g i z)| := by ring_nf
      _ ≤ |(F L i z - f i z) * w m i z| + |f i z * w m i z - g i z| := abs_add_le ..
      _ ≤ 2 * |F L i z - f i z| + |f i z * w m i z - g i z| := by
        rw [abs_mul, mul_comm (2 : ℝ)]
        exact add_le_add (mul_le_mul_of_nonneg_left (hbound m i z) (abs_nonneg _)) le_rfl
  let Good (B : (j : ℕ) → (Fin j → ℤ) → ℤ) {k : ℕ} (L : Fin k → ℤ) :=
    ∀ j : Fin k, B j (fun i => L ⟨i.val, i.isLt.trans j.isLt⟩) < L j
  have paths (k : ℕ) (hk : k ≤ t) :
      ∃ B, ∀ L : Fin k → ℤ, Good B L →
        ∃ g, R k g ∧ D (F L) g ≤ (2 ^ (k+1) - 1) * u := by
    induction k with
    | zero =>
      refine ⟨fun _ _ => 0, ?_⟩
      intro L _
      obtain ⟨g, hg, hd⟩ := hstart
      refine ⟨g, hg, ?_⟩
      norm_num [F, D, μ]
      exact hd
    | succ k ih =>
      obtain ⟨B, hB⟩ := ih (by omega)
      have nextBound (A : Fin k → ℤ) : ∃ b : ℤ, ∀ m ≥ b, Good B A →
          ∃ g, R (k+1) g ∧ D (fun i z => F A i z * w m i z) g ≤
            (2 ^ (k+1+1) - 1) * u := by
        by_cases ha : Good B A
        · obtain ⟨f, hf, hd⟩ := hB A ha
          obtain ⟨b, hb⟩ := eventually_atTop.mp (hstep k (by omega) f hf)
          refine ⟨b, ?_⟩
          intro m hm _
          obtain ⟨g, hg, herr⟩ := hb m hm
          refine ⟨g, hg, (boundStep A m f g hf hg).trans ?_⟩
          change D (fun i z => f i z * w m i z) g ≤ u at herr
          rw [pow_succ (2 : ℝ) (k+1)]
          linarith
        · exact ⟨0, fun _ _ h => (ha h).elim⟩
      choose K hK using nextBound
      let B' : (j : ℕ) → (Fin j → ℤ) → ℤ := fun j A =>
        if h : j = k then K (fun i => A (Fin.cast h.symm i)) else B j A
      refine ⟨B', ?_⟩
      intro L hL
      let A : Fin k → ℤ := fun i => L i.castSucc
      have ha : Good B A := by
        intro j
        have h := hL j.castSucc
        simpa [B', Nat.ne_of_lt j.isLt, A] using h
      have hm : K A < L (Fin.last k) := by
        have h := hL (Fin.last k)
        simp [B'] at h
        convert h using 2
        congr 1
      obtain ⟨g, hg, hd⟩ := hK A _ hm.le ha
      refine ⟨g, hg, ?_⟩
      have hprod : F L = fun i z => F A i z * w (L (Fin.last k)) i z := by
        funext i z
        simp only [F, Fin.prod_univ_castSucc (fun j => w (L j) i z), A, mul_assoc]
      rwa [hprod]
  obtain ⟨B, hB⟩ := paths t le_rfl
  refine ⟨B, ?_⟩
  intro L hL
  obtain ⟨g, hg, hdist⟩ := hB L hL
  refine ⟨g, hg, hdist.trans ?_⟩
  have heq : (2 : ℝ) ^ (t+1) * u = e := by
    dsimp [u]
    field_simp
  linarith
