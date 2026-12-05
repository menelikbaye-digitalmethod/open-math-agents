import OMAStatements.S_oeis_a269684

-- Problem: A269684: Number of length-n 0..2 arrays with no repeated value differing from the previous repeated value by plus or minus one modulo 2+1.
-- Upstream: formal-conjectures statements/oeis-a269684.lean:0 (declaration OMA.S_oeis_a269684.main)
-- Credit: @agchua (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.
-- Proof idea: let V(m, p, v) count the admissible arrays of length m+1 that start with v when p
-- is the latest repeated value before them. Splitting off the second entry u (Fin.consEquiv):
-- V(m+1, p, v) = [compat p v] V(m, v, v) + Sum_{u != v} V(m, p, u). On 0..2 a repeated value is
-- compatible with r iff it equals r. With F = Sum_v V(., none, v), G = Sum_r V(., r, r) and
-- T = Sum_r Sum_v V(., r, v) this gives F' = 2F + G, G' = T, T' = G + 2T, so a(n+1) = F(n)
-- satisfies a(n+3) = 4a(n+2) - 3a(n+1) - 2a(n), with a(1), a(2), a(3) = 3, 9, 27. The closed form
-- follows by induction (2 and 1 +- sqrt 2 are the roots of x^3 - 4x^2 + 3x + 2), and the g.f. by
-- comparing coefficients.

namespace P1A269684

open OMA.S_oeis_a269684

theorem ok_cc (p : Option ℕ) (x y : ℕ) (t : List ℕ) :
    ok p (x :: y :: t) = if x = y then compat p x && ok (some x) (y :: t) else ok p (y :: t) := by
  rw [ok.eq_1]

theorem ok_one (p : Option ℕ) (x : ℕ) : ok p [x] = true := by
  simp [ok]

theorem hL (m : ℕ) (x : Fin (m + 1) → Fin 3) :
    List.ofFn (fun i => ((x i : Fin 3) : ℕ)) =
      ((x 0 : Fin 3) : ℕ) :: List.ofFn (fun i => ((Fin.tail x i : Fin 3) : ℕ)) :=
  List.ofFn_succ

theorem consSplit (m : ℕ) (P : List ℕ → Bool) :
    (∑ x : Fin (m + 1) → Fin 3,
        if P (List.ofFn (fun i => ((x i : Fin 3) : ℕ))) = true then (1 : ℕ) else 0) =
      ∑ v : Fin 3, ∑ t : Fin m → Fin 3,
        if P ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 3) : ℕ))) = true then (1 : ℕ) else 0 := by
  have h1 := Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Fin 3)).symm
    (fun x : Fin (m + 1) → Fin 3 =>
      if P (List.ofFn (fun i => ((x i : Fin 3) : ℕ))) = true then (1 : ℕ) else 0)
    (fun p : Fin 3 × (Fin m → Fin 3) =>
      if P ((p.1 : ℕ) :: List.ofFn (fun i => ((p.2 i : Fin 3) : ℕ))) = true then (1 : ℕ) else 0)
    (fun x => congrArg (fun l => if P l = true then (1 : ℕ) else 0) (hL m x))
  exact h1.trans (Fintype.sum_prod_type _)

end P1A269684

open OMA.S_oeis_a269684 P1A269684 in
theorem OMA.solution : type_of% @OMA.S_oeis_a269684.main := by
  obtain ⟨V, hVd⟩ : ∃ V : ℕ → Option ℕ → Fin 3 → ℕ, ∀ m p v, V m p v =
      ∑ t : Fin m → Fin 3,
        (if ok p ((v : ℕ) :: List.ofFn (fun i => ((t i : Fin 3) : ℕ))) = true then (1 : ℕ)
          else 0) :=
    ⟨_, fun _ _ _ => rfl⟩
  have hV0 : ∀ p v, V 0 p v = 1 := by
    intro p v
    rw [hVd, Fintype.sum_unique, List.ofFn_zero, if_pos (ok_one p (v : ℕ))]
  have hV1 : ∀ m p v, V (m + 1) p v = ∑ u : Fin 3,
      (if v = u then (if compat p (v : ℕ) = true then V m (some (v : ℕ)) u else 0)
        else V m p u) := by
    intro m p v
    rw [hVd, consSplit m (fun l => ok p ((v : ℕ) :: l))]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    by_cases h : v = u
    · have hvu : (v : ℕ) = (u : ℕ) := congrArg Fin.val h
      rw [if_pos h, hVd]
      cases hc : compat p (v : ℕ)
      · rw [if_neg (show ¬ (false = true) by decide)]
        refine Finset.sum_eq_zero (fun t _ => ?_)
        rw [ok_cc, if_pos hvu, hc, Bool.false_and, if_neg (show ¬ (false = true) by decide)]
      · rw [if_pos rfl]
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [ok_cc, if_pos hvu, hc, Bool.true_and]
    · rw [if_neg h, hVd]
      refine Finset.sum_congr rfl (fun t _ => ?_)
      rw [ok_cc, if_neg (show ¬ ((v : ℕ) = (u : ℕ)) from fun h' => h (Fin.ext h'))]
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℕ, ∀ m, F m = ∑ v : Fin 3, V m none v := ⟨_, fun _ => rfl⟩
  obtain ⟨G, hG⟩ : ∃ G : ℕ → ℕ, ∀ m, G m = ∑ r : Fin 3, V m (some (r : ℕ)) r :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨T, hT⟩ : ∃ T : ℕ → ℕ, ∀ m, T m = ∑ r : Fin 3, ∑ v : Fin 3, V m (some (r : ℕ)) v :=
    ⟨_, fun _ => rfl⟩
  have e : ∀ m, F (m + 1) = 2 * F m + G m ∧ G (m + 1) = T m ∧ T (m + 1) = G m + 2 * T m := by
    intro m
    simp [hF, hG, hT, Fin.sum_univ_three, hV1, compat, pm]
    omega
  have hAa : ∀ m, a (m + 1) = F m := by
    intro m
    rw [hF]
    unfold a
    rw [Finset.card_filter, consSplit m (ok none)]
    exact Finset.sum_congr rfl (fun v _ => (hVd m none v).symm)
  have hF0 : F 0 = 3 ∧ F 1 = 9 ∧ F 2 = 27 := by
    have := e 0
    have := e 1
    simp only [zero_add, Nat.reduceAdd] at *
    simp [hF, hG, hT, hV0] at *
    omega
  have hrecF : ∀ k, F (k + 3) + 3 * F (k + 1) + 2 * F k = 4 * F (k + 2) := by
    intro k
    have h1 := e k
    have h2 := e (k + 1)
    have h3 := e (k + 2)
    simp only [add_assoc, Nat.reduceAdd] at h2 h3
    omega
  refine ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ : ∃ b : ℕ → ℚ, ∀ n, b n = F n := ⟨_, fun _ => rfl⟩
    simp only [hAa, ← hb]
    have gfb : PowerSeries.mk b *
        ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)) =
        3 * (1 - PowerSeries.X) := by
      have e : PowerSeries.mk b *
          ((1 - 2 * PowerSeries.X) * (1 - 2 * PowerSeries.X - PowerSeries.X ^ 2)) =
          PowerSeries.mk b
            - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4 * (PowerSeries.mk b * PowerSeries.X ^ 1)
            + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3 * (PowerSeries.mk b * PowerSeries.X ^ 2)
            + (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2 *
              (PowerSeries.mk b * PowerSeries.X ^ 3) := by
        rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 4,
          map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3,
          map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 2]
        ring
      have e2 : (3 * (1 - PowerSeries.X) : PowerSeries ℚ) =
          (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3 * PowerSeries.X ^ 0
            - (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3 * PowerSeries.X ^ 1 := by
        rw [map_ofNat (PowerSeries.C : ℚ →+* PowerSeries ℚ) 3]
        ring
      rw [e, e2]
      ext m
      simp only [map_add, map_sub, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow',
        PowerSeries.coeff_mk, PowerSeries.coeff_C]
      rcases Nat.lt_or_ge m 3 with hm | hm
      · interval_cases m <;> norm_num [hb, hF0]
      · obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
        simp (disch := omega) only [if_pos, if_neg]
        have := hrecF k
        qify at this
        simp [hb, show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
        linarith
    rw [mul_assoc, gfb]
    ring
  · have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    obtain ⟨c, hc⟩ : ∃ c : ℕ → ℝ, ∀ x, c x = 3 * (-2 ^ (1 + x) + (1 - Real.sqrt 2) ^ (1 + x) +
        (1 + Real.sqrt 2) ^ (1 + x)) / 2 := ⟨_, fun _ => rfl⟩
    have trip : ∀ m, (F m : ℝ) = c (m + 1) ∧ (F (m + 1) : ℝ) = c (m + 2) ∧
        (F (m + 2) : ℝ) = c (m + 3) := by
      intro m
      induction m with
      | zero =>
        simp only [hc, hF0, zero_add]
        norm_num
        refine ⟨?_, ?_, ?_⟩ <;> nlinarith [hsq]
      | succ k ih =>
        obtain ⟨i1, i2, i3⟩ := ih
        refine ⟨i2, i3, ?_⟩
        rw [hc] at i1 i2 i3 ⊢
        have h := hrecF k
        rify at h
        linear_combination h + 4 * i3 - 3 * i2 - 2 * i1 -
          (3 / 2) * ((1 + Real.sqrt 2) ^ (k + 2) * (Real.sqrt 2 - 1) -
            (1 - Real.sqrt 2) ^ (k + 2) * (1 + Real.sqrt 2)) * hsq
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hAa m, (trip m).1, hc]
