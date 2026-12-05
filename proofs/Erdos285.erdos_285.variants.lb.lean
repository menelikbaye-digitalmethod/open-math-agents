import FormalConjectures.ErdosProblems.«285»

open Real

theorem OMA.solution : type_of% @Erdos285.erdos_285.variants.lb := by
  intro f S hS h
  have he1 : 0 < exp 1 - 1 := by linarith [add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
  refine ⟨fun k => (-(exp 1 - 1) / exp 1) / ((k : ℝ) + 1), ?_, fun k hk => ?_⟩
  · rw [show (1 : ℕ → ℝ) = fun _ => 1 from rfl, Asymptotics.isLittleO_one_iff]
    simpa [div_eq_mul_inv] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (-(exp 1 - 1) / exp 1)
  · obtain ⟨n, hn, h0, hsum, hlast⟩ := (h k hk).1
    have hpos (i : Fin (k + 1)) : 1 ≤ n i := by
      by_contra hc; exact h0 ⟨i, by omega⟩
    have hgap (d : ℕ) : ∀ i : Fin (k + 1), i.val + d = k → n i + d ≤ n (Fin.last k) := by
      induction d with
      | zero => intro i hi; rw [show i = Fin.last k from Fin.ext (by simp; omega)]; omega
      | succ d ih =>
        intro i hi
        have hlt : i.val + 1 < k + 1 := by omega
        have h1 : n i < n ⟨i.val + 1, hlt⟩ := hn (Fin.lt_def.mpr (by simp))
        have h2 := ih ⟨i.val + 1, hlt⟩ (by simp; omega)
        omega
    let m := n (Fin.last k) - k
    have hm1 : 1 ≤ m := by
      have h1 := hgap k 0 (by simp)
      have h2 := hpos 0
      omega
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hsumle : ∑ i : Fin (k + 1),
        (log ((m : ℝ) + i.val + 1) - log ((m : ℝ) + i.val)) ≤ ∑ i : Fin (k + 1), (1 : ℝ) / n i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hle : n i ≤ m + i.val := by
        have := hgap (k - i.val) i (by have := i.isLt; omega); omega
      have hni : (0 : ℝ) < n i := by exact_mod_cast hpos i
      have hx : (0 : ℝ) < (m : ℝ) + i.val := by positivity
      have h1 := log_le_sub_one_of_pos (show (0 : ℝ) < ((m : ℝ) + i.val + 1) / ((m : ℝ) + i.val) by positivity)
      rw [log_div (by positivity) hx.ne'] at h1
      have h2 : (1 : ℝ) / ((m : ℝ) + i.val) ≤ 1 / n i :=
        one_div_le_one_div_of_le hni (by exact_mod_cast hle)
      have h3 : ((m : ℝ) + i.val + 1) / ((m : ℝ) + i.val) - 1 = 1 / ((m : ℝ) + i.val) := by
        field_simp; ring
      linarith
    have htel : ∑ i : Fin (k + 1), (log ((m : ℝ) + i.val + 1) - log ((m : ℝ) + i.val)) =
        log ((m : ℝ) + (k + 1 : ℕ)) - log (m : ℝ) := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => log ((m : ℝ) + i + 1) - log ((m : ℝ) + i))]
      simpa [add_assoc] using Finset.sum_range_sub (fun i : ℕ => log ((m : ℝ) + i)) (k + 1)
    have hexp : (m : ℝ) + (k + 1 : ℕ) ≤ exp 1 * m := by
      have hlog : log ((m : ℝ) + (k + 1 : ℕ)) ≤ 1 + log (m : ℝ) := by linarith
      calc (m : ℝ) + (k + 1 : ℕ) = exp (log ((m : ℝ) + (k + 1 : ℕ))) :=
            (exp_log (by positivity)).symm
        _ ≤ exp (1 + log (m : ℝ)) := exp_le_exp.mpr hlog
        _ = exp 1 * m := by rw [exp_add, exp_log hmpos]
    have hmN : (m : ℝ) = (f k : ℝ) - k := by
      rw [← hlast, show m = n (Fin.last k) - k from rfl, Nat.cast_sub]
      have := hgap k 0 (by simp); omega
    rw [hmN] at hexp
    have hkey : exp 1 * ((k : ℝ) + 1) - (exp 1 - 1) ≤ (exp 1 - 1) * (f k : ℝ) := by
      push_cast at hexp; nlinarith
    have heq : (1 + (-(exp 1 - 1) / exp 1) / ((k : ℝ) + 1)) * exp 1 / (exp 1 - 1) * ((k : ℝ) + 1) =
        (exp 1 * ((k : ℝ) + 1) - (exp 1 - 1)) / (exp 1 - 1) := by
      have hk1 : (0 : ℝ) < k + 1 := by positivity
      field_simp; ring
    show (1 + (-(exp 1 - 1) / exp 1) / ((k : ℝ) + 1)) * exp 1 / (exp 1 - 1) * ((k : ℝ) + 1) ≤ f k
    rw [heq, div_le_iff₀ he1]
    linarith
