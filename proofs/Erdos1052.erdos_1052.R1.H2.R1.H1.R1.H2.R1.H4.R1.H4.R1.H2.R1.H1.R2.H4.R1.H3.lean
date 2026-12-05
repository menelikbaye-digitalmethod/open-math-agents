import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1

/-!
The path estimate uses a reduced weight at 3 because any simple prime
supplying its factor is at least 83. Splitting the terminal primes into
Mersenne primes and shifts supported on 2 and 17 gives a rational upper
bound strictly below two. The leaf estimate is from the merged proof.
-/

namespace Erdos1052DistantSupplier

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_nonneg fiber_bound master_gen mersenne_bound one_add_le_B
    prime_dvd_prime_pow zleaf_bound zleaf_form)

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def weight (q : ℕ) : ℚ :=
  if q = 3 then (4/3) * B 83
  else if q = 7 then 64/51
  else if q = 13 then 56/51
  else if q = 31 then 256/243
  else if q = 61 then 248/243
  else if q = 127 then 256/253
  else B q

private theorem weightBounds {q : ℕ} (hq : q.Prime) :
    1 + 1 / (q : ℚ) ≤ weight q ∧ weight q ≤ B q := by
  by_cases h : q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 31 ∨ q = 61 ∨ q = 127
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num [weight, B]
  · push Not at h
    simp only [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, if_false, le_refl, and_true]
    exact one_add_le_B hq.two_le

-- A finite divisibility check gives all the small prime suppliers at once.
private theorem supplierBelow {p c b : ℕ} (hp : p.Prime) (hd : c ∣ p + 1)
    {Q : ℕ → Prop} (checked : ∀ q : Fin b, c ∣ q.val + 1 → q.val.Prime → Q q.val) :
    b ≤ p ∨ Q p := by
  by_cases h : p < b
  · exact Or.inr (checked ⟨p, h⟩ hd hp)
  · exact Or.inl (by omega)

set_option maxRecDepth 4096 in
private theorem weightStep {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (hfar : ∀ p ∈ P, 3 ∣ p + 1 → 83 ≤ p)
    {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p + 1)
    (hcw : weight c ≠ B c) :
    (1 + 1 / (c : ℚ)) * weight p ≤ weight c := by
  have hpp := (hP p hp).1
  have scaled {u c' : ℕ} (hu : 2 ≤ u) (hle : u ≤ p) :
      (1 + 1 / (c' : ℚ)) * weight p ≤ (1 + 1 / (c' : ℚ)) * B u :=
    mul_le_mul_of_nonneg_left ((weightBounds hpp).2.trans (B_anti hu hle)) (by positivity)
  have special : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
    by_contra! h
    exact hcw (by simp [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2])
  rcases special with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (scaled (c' := 3) (by decide) (hfar p hp hd)).trans (by norm_num [weight])
  · rcases supplierBelow (b := 27) (Q := fun q => q = 13) hpp hd (by decide +kernel) with hlarge | rfl
    · exact (scaled (c' := 7) (by decide) hlarge).trans (by norm_num [weight, B])
    · norm_num [weight, B]
  · exact (scaled (c' := 13) (by decide) ((supplierBelow (b := 103) (Q := fun _ => False) hpp hd (by decide +kernel)).resolve_right id)).trans
      (by norm_num [weight, B])
  · rcases supplierBelow (b := 123) (Q := fun q => q = 61) hpp hd (by decide +kernel) with hlarge | rfl
    · exact (scaled (c' := 31) (by decide) hlarge).trans (by norm_num [weight, B])
    · norm_num [weight, B]
  · exact (scaled (c' := 61) (by decide) ((supplierBelow (b := 487) (Q := fun _ => False) hpp hd (by decide +kernel)).resolve_right id)).trans
      (by norm_num [weight, B])
  · exact (scaled (c' := 127) (by decide) ((supplierBelow (b := 507) (Q := fun _ => False) hpp hd (by decide +kernel)).resolve_right id)).trans
      (by norm_num [weight, B])

private theorem leavesSeventeen {L : Finset ℕ}
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ L, B q ≤ (289/286) * ((68/66) * (136/134)) := by
  classical
  let U := L.filter (fun q => 17 ^ 2 ∣ q + 1)
  let T := L.filter (fun q => ¬ 17 ^ 2 ∣ q + 1)
  have hU : ∏ q ∈ U, B q ≤ 289/286 := by
    have h := zleaf_bound (z := 17) (by decide) 2 (by decide) U (by
      intro q hq
      obtain ⟨hqL, hd⟩ := mem_filter.mp hq
      obtain ⟨_, k, j, hk, hj, hshape⟩ := hL q hqL
      refine ⟨k,j,hk,?_,hshape⟩
      by_contra! hlt
      have h1 : j = 1 := by omega
      rw [hshape, h1, pow_one, pow_two] at hd
      have hdiv : 17 ∣ 2 ^ k := Nat.dvd_of_mul_dvd_mul_right (by decide) hd
      exact (by decide : ¬ 17 ∣ 2) ((by decide : Nat.Prime 17).dvd_of_dvd_pow hdiv))
    norm_num [B] at h ⊢
    exact h
  have hT : ∏ q ∈ T.erase 67, B q ≤ 136/134 := by
    have h := fiber_bound (u := 136) (by decide) (T.erase 67) (by
      intro q hq
      obtain ⟨hne,hqT⟩ := mem_erase.mp hq
      obtain ⟨hqL, hnd⟩ := mem_filter.mp hqT
      obtain ⟨hp,k,j,hk,hj,hshape⟩ := hL q hqL
      have hj1 : j = 1 := by
        by_contra h
        apply hnd
        rw [hshape]
        exact (pow_dvd_pow 17 (by omega)).mul_left _
      rw [hj1, pow_one] at hshape
      have hk4 : 4 ≤ k := by
        by_contra! hlt
        interval_cases k <;> norm_num at hshape
        · have he : q = 33 := by omega
          rw [he] at hp
          norm_num at hp
        · exact hne (by omega)
        · have he : q = 135 := by omega
          rw [he] at hp
          norm_num at hp
      refine ⟨k - 3, by omega, ?_⟩
      calc
        q + 1 = 2 ^ k * 17 := hshape
        _ = 2 ^ ((k - 3) + 3) * 17 := congrArg (fun l : ℕ => 2 ^ l * 17) (by omega)
        _ = 2 ^ (k - 3) * 136 := by rw [pow_add]; ring)
    norm_num [B] at h ⊢
    exact h
  have hT' : ∏ q ∈ T, B q ≤ (68/66) * (136/134) := by
    by_cases h67 : 67 ∈ T
    · rw [← mul_prod_erase T B h67]
      rw [show B 67 = 68/66 by norm_num [B]]
      exact mul_le_mul_of_nonneg_left hT (by norm_num)
    · rw [Finset.erase_eq_of_notMem h67] at hT
      exact hT.trans (by norm_num)
  have hn : 0 ≤ ∏ q ∈ T, B q := Finset.prod_nonneg fun q hq =>
    B_nonneg (hL q (mem_filter.mp hq).1).1.one_lt.le
  rw [← Finset.prod_filter_mul_prod_filter_not L (fun q => 17 ^ 2 ∣ q + 1) B]
  exact mul_le_mul hU hT' hn (by norm_num)

/-- When every simple supplier of 3 is at least 83, the path estimate is less than two. -/
private theorem distantSupplierImpossible {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 4 ≤ e)
    (hfar : ∀ p ∈ P, 3 ∣ p + 1 → 83 ≤ p) : False := by
  classical
  have hz : Nat.Prime 17 := by decide
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (N := {17}) hP hK (by positivity) E weight
    (fun q hq => weightBounds (hP q hq).1)
    (fun p hp c hc hd _ hw => weightStep hP hfar hp hc hd hw)
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < weight q := by
    have h := (weightBounds (hP q (hLP hq)).1).1
    exact lt_of_lt_of_le (by positivity) h
  have hM : ∏ q ∈ M, weight q ≤
      ((4/3) * B 83 * (64/51) * (256/243) * (256/253)) * (2048/2047) := by
    have hh := mersenne_bound weight M
      (fun q hq => (hP q (hLP (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
      (fun q hq => ⟨hpos q (mem_filter.mp hq).1, (weightBounds (hP q (hLP (mem_filter.mp hq).1)).1).2⟩)
      (by norm_num [weight,B])
    norm_num [weight, B] at hh ⊢
    exact hh
  have hZ : ∏ q ∈ Z, weight q ≤ (289/286) * ((68/66) * (136/134)) := by
    have hzShape : ∀ q ∈ Z, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
      intro q hq
      obtain ⟨hqL, hnm⟩ := mem_filter.mp hq
      obtain ⟨hqP, hq2⟩ := hP q (hLP hqL)
      exact ⟨hqP, zleaf_form hz (by decide) hqP hq2 (hleaf q hqL) hnm⟩
    exact (Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (fun q hq => (weightBounds (hzShape q hq).1).2)).trans (leavesSeventeen hzShape)
  have hSplit : ∏ q ∈ L, weight q = (∏ q ∈ M, weight q) * ∏ q ∈ Z, weight q :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) weight).symm
  rw [hSplit] at hmain
  have hmCap : 1 + 1 / (2 : ℚ)^m ≤ 1 + 1 / (2 : ℚ)^11 := by
    gcongr
    norm_num
  have heCap : ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) ≤ 83522 / 83521 := by
    have hpow : (17 : ℚ) ^ 4 ≤ (17 : ℚ) ^ e := pow_le_pow_right₀ (by norm_num) he
    push_cast
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    norm_num at hpow ⊢
    linarith
  have hCore0 : 0 ≤ ((1 + 17 ^ e : ℕ) : ℚ) / ((17 ^ e : ℕ) : ℚ) := by positivity
  have hM0 : 0 ≤ ∏ q ∈ M, weight q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have hZ0 : 0 ≤ ∏ q ∈ Z, weight q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have heqBound := mul_le_mul hmCap heCap hCore0 (by positivity)
  have hleafBound := mul_le_mul hM hZ hZ0 (hM0.trans hM)
  have hcap := hmain.trans (mul_le_mul heqBound hleafBound (mul_nonneg hM0 hZ0) (by positivity))
  norm_num [B] at hcap

end Erdos1052DistantSupplier

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R1.H3 := by
  intro m e P hP E he hm hfar
  exact Erdos1052DistantSupplier.distantSupplierImpossible hP E hm he hfar
