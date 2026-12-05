import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1

-- Step Erdos1052.erdos_1052.R2.H2.R3.H2.R3.H1.R1.H2.R1.H1
-- Credit: @dogaozden (Claude Opus 5.5); the unitary-divisor product formula is from @adammcarter / @mijuny (merged step Erdos1052.erdos_1052.R2.H1.R2.H1.R3.H1)
-- t with odd part of 1 + t equal to 1 are t = 2^j - 1 with distinct j >= 2, so sum j >= m(m+3)/2; and sum over S of v2(1+t) <= a + 1.

namespace OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1_H1

theorem sum_v2_S_le {c a : ℕ} {S : Finset ℕ} (hc : Odd c) (ha : 1 ≤ a)
    (hP : ∀ p ∈ S, p.Prime ∧ ¬ p ∣ 2 ^ a * c)
    (heq : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) *
      (∏ p ∈ S, (1 + p)) = (2 * (2 ^ a * c)) * ∏ p ∈ S, p) :
    (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 := by
  have hc0 : c ≠ 0 := by
    rintro rfl
    have := Nat.odd_iff.mp hc
    omega
  have hb0 : 2 ^ a * c ≠ 0 := mul_ne_zero (by positivity) hc0
  have h2b : 2 ∣ 2 ^ a * c := Dvd.dvd.mul_right (dvd_pow_self 2 (by omega)) c
  have hP2 : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := fun p hp =>
    ⟨(hP p hp).1, fun h => (hP p hp).2 (h ▸ h2b)⟩
  generalize hu : (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) = u at heq
  have hu0 : u ≠ 0 := by
    rw [← hu]
    exact Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hS0 : ∏ p ∈ S, (1 + p) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ => by positivity)
  have hSp0 : ∏ p ∈ S, p ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hP q hq).1.ne_zero)
  have hnd : ¬ 2 ∣ ∏ p ∈ S, p := by
    intro h
    obtain ⟨p, hp, hd⟩ := (Prime.dvd_finset_prod_iff Nat.prime_two.prime _).mp h
    exact (hP2 p hp).2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hP2 p hp).1).mp hd).symm
  have hB : (2 ^ a * c).factorization 2 = a := by
    rw [Nat.factorization_mul (by positivity) hc0, Finsupp.add_apply, Nat.prime_two.factorization_pow,
      Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.not_two_dvd_nat, add_zero]
  have hS2 : (∏ p ∈ S, (1 + p)).factorization 2 = ∑ t ∈ S, (1 + t).factorization 2 := by
    rw [Nat.factorization_prod (fun p _ => by positivity), Finsupp.finsetSum_apply]
  have key := congrArg (fun x : ℕ => x.factorization 2) heq
  rw [Nat.factorization_mul hu0 hS0, Nat.factorization_mul (mul_ne_zero two_ne_zero hb0) hSp0,
    Nat.factorization_mul two_ne_zero hb0] at key
  simp only [Finsupp.add_apply, hS2, hB, Nat.Prime.factorization_self Nat.prime_two,
    Nat.factorization_eq_zero_of_not_dvd hnd] at key
  omega

theorem distinct_sum_bound (J : Finset ℕ) :
    (∀ j ∈ J, 2 ≤ j) → J.card * (J.card + 3) ≤ 2 * ∑ j ∈ J, j := by
  refine Finset.induction_on_max J (by simp) ?_
  intro a s hlt ih hJ
  have has : a ∉ s := fun h => lt_irrefl a (hlt a h)
  have ih' := ih (fun j hj => hJ j (Finset.mem_insert_of_mem hj))
  have hsub : s ⊆ Finset.Ico 2 a := fun x hx =>
    Finset.mem_Ico.mpr ⟨hJ x (Finset.mem_insert_of_mem hx), hlt x hx⟩
  have hc := Finset.card_le_card hsub
  rw [Nat.card_Ico] at hc
  have ha2 : 2 ≤ a := hJ a (Finset.mem_insert_self a s)
  have hc' : s.card + 2 ≤ a := by omega
  rw [Finset.card_insert_of_notMem has, Finset.sum_insert has]
  nlinarith

end OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1_H1

open OpusB_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1_H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1.H1 := by
  unfold OMA.R_Erdos1052_erdos_1052_R2_H2_R3_H2_R3_H1_R1_H2_R1.H1
  intro c hc _hcf a S
  dsimp only
  intro ha hS hP heq
  have hsum := sum_v2_S_le hc (by omega) hP heq
  set M := S.filter (fun t => ordCompl[2] (1 + t) = 1) with hM
  have hpow : ∀ t ∈ M, 2 ^ (1 + t).factorization 2 = 1 + t := by
    intro t ht
    have h1 := (Finset.mem_filter.mp ht).2
    have h2 := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
    rw [h1, mul_one] at h2
    exact h2
  have hinj : Set.InjOn (fun t => (1 + t).factorization 2) M := by
    intro x hx y hy hxy
    simp only at hxy
    have e1 := hpow x hx
    have e2 := hpow y hy
    rw [hxy] at e1
    omega
  have h2 : ∀ j ∈ M.image (fun t => (1 + t).factorization 2), 2 ≤ j := by
    intro j hj
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hj
    have h3 : 3 ≤ t := (Finset.mem_Icc.mp (hS (Finset.mem_filter.mp ht).1)).1
    have e := hpow t ht
    by_contra hlt
    have hle : 2 ^ (1 + t).factorization 2 ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_one] at hle
    omega
  have hb := distinct_sum_bound _ h2
  rw [Finset.card_image_of_injOn hinj, Finset.sum_image hinj] at hb
  try dsimp only at hb
  have hMS : ∑ t ∈ M, (1 + t).factorization 2 ≤ ∑ t ∈ S, (1 + t).factorization 2 :=
    Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
  omega
