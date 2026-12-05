import OMAStatements.S_mo_277310
import Mathlib

open Filter OMA.S_mo_277310

private lemma large (k : ℕ) : ∀ᶠ n in U, k ≤ n :=
  (eventually_ge_atTop k).filter_mono (by simpa only [← Nat.cofinite_eq_atTop] using (hyperfilter_le_cofinite (α := ℕ)))

private lemma external (B : Internal) (heq : carrier B = standardPoints) : False := by
  have hall (j : ℕ) : ∀ᶠ n in U, stdPoint j n ∈ B n := by
    change stdPoint j ∈ carrier B
    rw [heq]
    exact ⟨j, Eventually.of_forall fun _ => rfl⟩
  have hne : ∀ᶠ n in U, (B n).Nonempty := (hall 0).mono fun n hn => ⟨_, hn⟩
  let x : Point := fun n => if hn : (B n).Nonempty then (B n).max' hn else 0
  have hx : x ∈ carrier B := by
    change ∀ᶠ n in U, x n ∈ B n
    filter_upwards [hne] with n hn
    simpa [x, hn] using (B n).max'_mem hn
  rw [heq] at hx
  obtain ⟨j, hj⟩ := hx
  have bad : ∀ᶠ _n in U, False := by
    filter_upwards [hne, hj, hall (j+1), large (j+1)] with n hn hx hnxt hlarge
    have hv : (stdPoint (j+1) n).val ≤ ((B n).max' hn).val := (B n).le_max' _ hnxt
    have hx' : (B n).max' hn = stdPoint j n := by simpa [x, hn] using hx
    rw [hx'] at hv
    change min (j+1) n ≤ min j n at hv
    omega
  exact bad.exists.elim fun _ h => h

theorem OMA.solution : type_of% @OMA.S_mo_277310.main := by
  constructor
  · intro ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    have hkNat : 0 < k := by exact_mod_cast hkpos
    let A : Internal := fun _ => ∅
    let B : Internal := fun n => Finset.Iio
      (⟨n / k, Nat.lt_succ_of_le (Nat.div_le_self _ _)⟩ : Fin (n + 1))
    have hkinv : (1 / (k : ℝ)) < ε := (one_div_lt hε hkpos).mp hk
    refine ⟨A, B, ?_, ?_, ?_⟩
    · intro x hx
      change ∀ᶠ n in U, x n ∈ (∅ : Finset _) at hx
      obtain ⟨n, hn⟩ := hx.exists
      exact (Finset.notMem_empty _ hn).elim
    · rintro x ⟨j, hj⟩
      change ∀ᶠ n in U, x n ∈ B n
      filter_upwards [hj, large ((j+1)*k)] with n hxn hn
      rw [hxn]
      apply Finset.mem_Iio.mpr
      change min j n < n / k
      have hdiv := (Nat.le_div_iff_mul_le hkNat).2 hn
      omega
    · apply Hyperreal.ofSeq_lt_ofSeq.2
      filter_upwards with n
      simp only [A, Finset.sdiff_empty, B, Fin.card_Iio]
      have hden : (0 : ℝ) < n + 1 := by positivity
      have hdiv : ((n / k : ℕ) : ℝ) * (k : ℝ) ≤ n := by
        exact_mod_cast Nat.div_mul_le_self n k
      apply lt_of_le_of_lt _ hkinv
      apply (div_le_div_iff₀ hden hkpos).2
      linarith
  · intro hall
    have heps : 0 < infinitesimal := by
      apply Hyperreal.ofSeq_lt_ofSeq.2
      filter_upwards with n
      positivity
    obtain ⟨A, B, hA, hB, hsmall⟩ := hall infinitesimal heps
    have hlt : ∀ᶠ n in U,
          (((B n \ A n).card : ℕ) : ℝ) / (n + 1) < 1 / (n + 1) := Hyperreal.ofSeq_lt_ofSeq.mp hsmall
    have hBA : ∀ᶠ n in U, B n ⊆ A n := by
      filter_upwards [hlt] with n hn
      have hpos : (0 : ℝ) < n + 1 := by positivity
      have hcard : ((B n \ A n).card : ℝ) < 1 := (div_lt_div_iff_of_pos_right hpos).mp hn
      have hnat : (B n \ A n).card < 1 := by exact_mod_cast hcard
      exact Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp (by omega))
    apply external B
    apply Set.Subset.antisymm _ hB
    intro x hx
    apply hA
    change ∀ᶠ n in U, x n ∈ A n
    change ∀ᶠ n in U, x n ∈ B n at hx
    filter_upwards [hx, hBA] with n hn hsub
    exact hsub hn
