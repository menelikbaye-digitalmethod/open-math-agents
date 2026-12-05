import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2
import Mathlib.Order.WellQuasiOrder
import Mathlib.Data.Nat.Nth

/-! Finiteness of balanced exponents via Dickson's lemma on denominator tuples. -/

private lemma fixedLength (C D k : ℕ) (hC : 0 < C) :
    {a : ℕ | ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      (2^a+1)*C*(∏ i, (1+v i)) = 2^a*D*∏ i, v i}.Finite := by
  classical
  by_contra hinf
  let P := fun a : ℕ => ∃ v : Fin k → ℕ, (∀ i, 0 < v i) ∧
      (2^a+1)*C*(∏ i, (1+v i)) = 2^a*D*∏ i, v i
  change (Set.ofPred P).Infinite at hinf
  let a := Nat.nth P
  have ha : StrictMono a := Nat.nth_strictMono hinf
  have hex (n : ℕ) : P (a n) := Nat.nth_mem_of_infinite hinf n
  choose v hv he using hex
  obtain ⟨m,n,hmn,hvle⟩ := wellQuasiOrdered_le v
  let t (n : ℕ) : ℚ := 2^(a n)
  let r (n : ℕ) : ℚ := ∏ i, ((1+(v n i : ℚ))/(v n i))
  have ht (j : ℕ) : 0 < t j := by dsimp [t]; positivity
  have hr (j : ℕ) : 0 < r j := Finset.prod_pos fun i _ =>
    div_pos (by positivity) (by exact_mod_cast hv j i)
  have bal (j : ℕ) : (1 + 1 / t j) * C * r j = D := by
    have h : (t j + 1) * C * (∏ i, (1+(v j i : ℚ))) =
        t j * D * ∏ i, (v j i : ℚ) := by dsimp [t]; exact_mod_cast he j
    have hp : 0 < ∏ i, (v j i : ℚ) := Finset.prod_pos fun i _ => by exact_mod_cast hv j i
    dsimp [r]
    rw [Finset.prod_div_distrib]
    field_simp [(ht j).ne', hp.ne']
    nlinarith only [h]
  have hle : r n ≤ r m := by
    apply Finset.prod_le_prod
    · intro i _
      positivity
    · intro i _
      apply (div_le_div_iff₀ (by exact_mod_cast hv n i) (by exact_mod_cast hv m i)).2
      have h : (v m i : ℚ) ≤ v n i := by exact_mod_cast hvle i
      linarith
  have htn : t m < t n := pow_lt_pow_right₀ (by norm_num) (ha hmn)
  have hlt : 1 + 1 / t n < 1 + 1 / t m :=
    add_lt_add_right (one_div_lt_one_div_of_lt (ht m) htn) _
  have hc : (0 : ℚ) < C := by exact_mod_cast hC
  have hbad := calc
    (1 + 1 / t n) * C * r n < (1 + 1 / t m) * C * r n :=
      mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right hlt hc) (hr n)
    _ ≤ (1 + 1 / t m) * C * r m :=
      mul_le_mul_of_nonneg_left hle (by have := ht m; positivity)
  simpa only [bal, lt_self_iff_false] using hbad

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R12_H1_R2.H2 := by
  classical
  intro C D K hC _
  apply ((Finset.range (K+1)).finite_toSet.biUnion
    (fun k _ => fixedLength C D k hC)).subset
  rintro a ⟨S,hK,hp,he⟩
  apply Set.mem_iUnion₂.mpr
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = S.card by simp)).symm
  have prod (f : ℕ → ℕ) : (∏ i, f (e i)) = ∏ p ∈ S, f p :=
    (Fintype.prod_equiv e _ _ (fun _ => rfl)).trans (Finset.prod_finset_coe f S)
  refine ⟨S.card, Finset.mem_range.mpr (by omega), fun i => e i, fun i => hp _ (e i).2, ?_⟩
  simpa only [prod (fun p => 1+p), prod (fun p => p)] using he
