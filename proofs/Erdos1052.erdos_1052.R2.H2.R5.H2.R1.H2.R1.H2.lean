import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R1

/-! For a fixed number of factors, Dickson's lemma supplies two
componentwise ordered tuples from any sequence of positive denominators.
The factor ratios then decrease, whereas the equation forces them to increase. -/

-- Credit: @gallak87

open scoped BigOperators

private def factorRatio (p : ℕ) : ℚ := (1 + (p : ℚ)) / (p : ℚ)

private theorem factorRatio_pos {p : ℕ} (hp : 0 < p) : 0 < factorRatio p := by
  unfold factorRatio
  have h : 0 < (p : ℚ) := by exact_mod_cast hp
  positivity

private theorem factorRatio_compare {p q : ℕ} (hp : 0 < p) (hpq : p ≤ q) :
    factorRatio q ≤ factorRatio p := by
  have hp' : 0 < (p : ℚ) := by exact_mod_cast hp
  have hpq' : (p : ℚ) ≤ q := by exact_mod_cast hpq
  unfold factorRatio
  apply (div_le_div_iff₀ (hp'.trans_le hpq') hp').2
  nlinarith

private theorem product_eq_ratio {A B x : ℕ} {S : Finset ℕ} (hA : 0 < A)
    (hS : ∀ p ∈ S, 0 < p)
    (heq : (x + 1) * A * (∏ p ∈ S, (1 + p)) = x * B * ∏ p ∈ S, p) :
    (∏ p ∈ S, factorRatio p) = ((x : ℚ) * B) / (((x : ℚ) + 1) * A) := by
  have hA' : 0 < (A : ℚ) := by exact_mod_cast hA
  have hden : (∏ p ∈ S, (p : ℚ)) ≠ 0 :=
    (Finset.prod_pos (fun p hp => by exact_mod_cast hS p hp)).ne'
  have heq' := congrArg (fun n : ℕ => (n : ℚ)) heq
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_prod] at heq'
  simp only [factorRatio, Finset.prod_div_distrib]
  apply (div_eq_div_iff hden (by positivity)).2
  simpa only [mul_assoc, mul_comm, mul_left_comm] using heq'

private theorem bound_fixed_card {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (k : ℕ) :
    ∃ L : ℕ, ∀ (S : Finset ℕ) (x : ℕ),
      S.card = k → (∀ p ∈ S, 0 < p) →
      (x + 1) * A * (∏ p ∈ S, (1 + p)) = x * B * ∏ p ∈ S, p → x ≤ L := by
  classical
  by_contra! hunbounded
  choose S x hsize hpositive heq hx using hunbounded
  let index : ℕ → ℕ := Nat.rec 0 (fun _ previous => x previous)
  let value (n : ℕ) : ℕ := x (index n)
  have hvalue : StrictMono value := by
    apply strictMono_nat_of_lt_succ
    intro n
    exact hx (index (n + 1))
  let enumerate (n : ℕ) : Fin k ≃ ↥(S (index n)) :=
    (Finset.equivFinOfCardEq (hsize (index n))).symm
  let tuple (n : ℕ) (i : Fin k) : ℕ := (enumerate n i).val
  have htuple_pos (n : ℕ) (i : Fin k) : 0 < tuple n i :=
    hpositive (index n) _ (enumerate n i).property
  have hprod (n : ℕ) : (∏ i : Fin k, factorRatio (tuple n i)) =
      ∏ p ∈ S (index n), factorRatio p := by
    calc
      _ = ∏ p : ↥(S (index n)), factorRatio p :=
        Fintype.prod_equiv (enumerate n) _ _ (fun _ => rfl)
      _ = _ := Finset.prod_coe_sort _ _
  obtain ⟨i, j, hij, hle⟩ := wellQuasiOrdered_le tuple
  have hproduct : (∏ t : Fin k, factorRatio (tuple j t)) ≤
      ∏ t : Fin k, factorRatio (tuple i t) :=
    Finset.prod_le_prod
      (fun t _ => (factorRatio_pos (htuple_pos j t)).le)
      (fun t _ => factorRatio_compare (htuple_pos i t) (hle t))
  rw [hprod j, hprod i, product_eq_ratio hA (hpositive (index j)) (heq (index j)),
    product_eq_ratio hA (hpositive (index i)) (heq (index i))] at hproduct
  have hA' : 0 < (A : ℚ) := by exact_mod_cast hA
  have hB' : 0 < (B : ℚ) := by exact_mod_cast hB
  have hvalues : (value i : ℚ) < value j := by exact_mod_cast hvalue hij
  change ((value j : ℚ) * B) / (((value j : ℚ) + 1) * A) ≤
    ((value i : ℚ) * B) / (((value i : ℚ) + 1) * A) at hproduct
  have hcross := (div_le_div_iff₀ (by positivity) (by positivity)).1 hproduct
  have hgap := mul_pos (mul_pos hA' hB') (sub_pos.mpr hvalues)
  nlinarith

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R5_H2_R1_H2_R1.H2 := by
  classical
  intro A B K hA
  by_cases hB : 0 < B
  · choose L hL using bound_fixed_card hA hB
    refine ⟨(Finset.range (K + 1)).sup L, ?_⟩
    intro S x hsize hS heq
    exact (hL S.card S x rfl hS heq).trans
      (Finset.le_sup (f := L) (Finset.mem_range.mpr (Nat.lt_succ_of_le hsize)))
  · refine ⟨0, ?_⟩
    intro S x _ hS heq
    have hB0 : B = 0 := by omega
    have hpos : 0 < ∏ p ∈ S, (1 + p) := Finset.prod_pos (fun _ _ => by omega)
    have hleft : 0 < (x + 1) * A * (∏ p ∈ S, (1 + p)) := by positivity
    simp only [hB0, Nat.mul_zero, Nat.zero_mul] at heq
    omega
