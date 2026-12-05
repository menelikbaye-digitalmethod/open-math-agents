import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2

/-!
# Repeated five and the binary index in the two-prime branch of Erdős 1052

For binary exponent at least thirteen, a finite abundance inequality forces five to be
one of the two repeated odd primes. The remaining branches correspond to the exponent
of five being twice an odd number, four times an odd number, or divisible by 131072.
A binary exponent with no prime factor above one hundred divides 2009932422331561.
-/

/-
A finite certificate for the odd binary kernel with simple primes 3 or 1 modulo 3.
The geometric reciprocal bound and quadruple-spacing arguments come from
`Erdos1052C7` and `Erdos1052C11` in merged reduction #6451.  The new cutoff
splits off the finitely tabulated smooth odd parts and bounds every omitted
part by an Euler-product deficit. The finite certificate specifies the root
weights, the two finite sets and the resulting mass budget.
-/
namespace SixteenKernel
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance)

theorem one_sub_sum_mul_prod_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hx : ∀ i ∈ s, 0 ≤ x i) : (1 - ∑ i ∈ s, x i) * ∏ i ∈ s, (1 + x i) ≤ 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha]
    have hxa := hx a (Finset.mem_insert_self a s)
    have ih' := ih (fun i hi => hx i (Finset.mem_insert_of_mem hi))
    have hP : 0 ≤ ∏ i ∈ s, (1 + x i) := Finset.prod_nonneg fun i hi => by
      linarith [hx i (Finset.mem_insert_of_mem hi)]
    have hσ : 0 ≤ ∑ i ∈ s, x i := Finset.sum_nonneg fun i hi => hx i (Finset.mem_insert_of_mem hi)
    nlinarith [mul_nonneg (mul_nonneg hxa (add_nonneg hσ hxa)) hP]

theorem geom_inv_le {z : ℕ} (hz : 2 ≤ z) (J : Finset ℕ) :
    ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ (z : ℚ) / ((z : ℚ) - 1) := by
  have hzq : (2 : ℚ) ≤ z := by exact_mod_cast hz
  have hx0 : (0 : ℚ) ≤ 1 / (z : ℚ) := by positivity
  have hx1 : 1 / (z : ℚ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  obtain ⟨M, hM⟩ : ∃ M, J ⊆ Finset.range M :=
    ⟨J.sup id + 1, fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj))⟩
  calc ∑ j ∈ J, (1 / (z : ℚ)) ^ j ≤ ∑ j ∈ Finset.range M, (1 / (z : ℚ)) ^ j :=
        Finset.sum_le_sum_of_subset_of_nonneg hM (fun j _ _ => pow_nonneg hx0 j)
    _ ≤ (1 / (z : ℚ)) ^ 0 / (1 - 1 / (z : ℚ)) := by
        rw [Finset.range_eq_Ico]; exact geom_sum_Ico_le_of_lt_one hx0 hx1
    _ = (z : ℚ) / ((z : ℚ) - 1) := by
        have hz0 : (z : ℚ) ≠ 0 := by linarith
        have hz1 : (z : ℚ) - 1 ≠ 0 := by linarith
        field_simp

-- The sum of 1/u over a finite set of positive numbers all of whose primes lie in N.
theorem smooth_recip : ∀ (N : Finset ℕ), (∀ z ∈ N, z.Prime) →
    ∀ U : Finset ℕ, (∀ u ∈ U, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ N) →
    ∑ u ∈ U, 1 / (u : ℚ) ≤ ∏ z ∈ N, ((z : ℚ) / ((z : ℚ) - 1)) := by
  intro N
  induction N using Finset.induction_on with
  | empty =>
    intro _ U hU
    have hsub : U ⊆ {1} := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      by_contra h1
      have h1' : u ≠ 1 := fun e => h1 (Finset.mem_singleton.mpr e)
      exact absurd (hr _ (Nat.minFac_prime h1') (Nat.minFac_dvd u)) (Finset.notMem_empty _)
    calc ∑ u ∈ U, 1 / (u : ℚ) ≤ ∑ u ∈ ({1} : Finset ℕ), 1 / (u : ℚ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ = ∏ z ∈ (∅ : Finset ℕ), ((z : ℚ) / ((z : ℚ) - 1)) := by simp
  | insert z N0 hzN0 ih =>
    intro hN U hU
    have hzp := hN z (Finset.mem_insert_self z N0)
    have hN0 : ∀ z' ∈ N0, z'.Prime := fun z' h' => hN z' (Finset.mem_insert_of_mem h')
    have hφ : ∀ u ∈ U, u / z ^ u.factorization z ≠ 0 ∧
        ∀ r : ℕ, r.Prime → r ∣ u / z ^ u.factorization z → r ∈ N0 := fun u hu => by
      obtain ⟨h0, hr⟩ := hU u hu
      refine ⟨(Nat.ordCompl_pos z h0).ne', fun r hrp hrd => ?_⟩
      rcases Finset.mem_insert.mp (hr r hrp (hrd.trans (Nat.ordCompl_dvd u z))) with rfl | h
      · exact absurd hrd (Nat.not_dvd_ordCompl hrp h0)
      · exact h
    have hmul : ∀ u : ℕ, z ^ u.factorization z * (u / z ^ u.factorization z) = u := fun u =>
      Nat.ordProj_mul_ordCompl_eq_self u z
    obtain ⟨V, hV⟩ : ∃ V : Finset ℕ, V = U.image (fun u => u / z ^ u.factorization z) := ⟨_, rfl⟩
    have hmaps : ∀ u ∈ U, u / z ^ u.factorization z ∈ V := fun u hu => by
      rw [hV]
      exact Finset.mem_image_of_mem _ hu
    have hz2 : (2 : ℚ) ≤ z := by exact_mod_cast hzp.two_le
    have hzq0 : (0 : ℚ) ≤ (z : ℚ) / ((z : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    have hfib : ∀ v ∈ V, ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) ≤
        (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by
      intro v hv
      have hinj : ∀ u1 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          ∀ u2 ∈ U.filter (fun u => u / z ^ u.factorization z = v),
          u1.factorization z = u2.factorization z → u1 = u2 := fun u1 h1 u2 h2 he => by
        have e1 := hmul u1
        have e2 := hmul u2
        rw [(Finset.mem_filter.mp h1).2] at e1
        rw [(Finset.mem_filter.mp h2).2, ← he] at e2
        exact e1.symm.trans e2
      have hrew : ∑ u ∈ U.filter (fun u => u / z ^ u.factorization z = v), 1 / (u : ℚ) =
          ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), 1 / (v : ℚ) * (1 / (z : ℚ)) ^ j := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun u hu => ?_
        have e1 := hmul u
        rw [(Finset.mem_filter.mp hu).2] at e1
        have e2 : (u : ℚ) = (z : ℚ) ^ u.factorization z * (v : ℚ) := by
          have := congrArg (Nat.cast : ℕ → ℚ) e1
          push_cast at this
          rw [← this]
        rw [e2, one_div_pow, one_div_mul_one_div, mul_comm]
      rw [hrew, ← Finset.mul_sum]
      have hg := geom_inv_le hzp.two_le ((U.filter (fun u => u / z ^ u.factorization z = v)).image
        (fun u => u.factorization z))
      have hv0 : (0 : ℚ) ≤ 1 / (v : ℚ) := by positivity
      calc 1 / (v : ℚ) * ∑ j ∈ (U.filter (fun u => u / z ^ u.factorization z = v)).image
              (fun u => u.factorization z), (1 / (z : ℚ)) ^ j
          ≤ 1 / (v : ℚ) * ((z : ℚ) / ((z : ℚ) - 1)) := mul_le_mul_of_nonneg_left hg hv0
        _ = (z : ℚ) / ((z : ℚ) - 1) * (1 / (v : ℚ)) := by ring
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun u => u / z ^ u.factorization z) (t := V) hmaps]
    refine (Finset.sum_le_sum hfib).trans ?_
    rw [← Finset.mul_sum, Finset.prod_insert hzN0]
    have hV' : ∀ v ∈ V, v ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ v → r ∈ N0 := fun v hv => by
      rw [hV] at hv
      obtain ⟨u0, hu0, rfl⟩ := Finset.mem_image.mp hv
      exact hφ u0 hu0
    exact mul_le_mul_of_nonneg_left (ih hN0 V hV') hzq0

theorem quad_tail : ∀ (n : ℕ) (Q : Finset ℕ) (X : ℕ), Q.card = n → 4 ≤ X → (∀ q ∈ Q, X ≤ q + 1) →
    (∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1) →
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
  intro n
  induction n with
  | zero =>
    intro Q X hQ hX _ _
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    rw [Finset.card_eq_zero.mp hQ, Finset.prod_empty, le_div_iff₀ (by linarith)]
    linarith
  | succ n ih =>
    intro Q X hcard hX hge hq4
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨q, hqQ, hqmin⟩ : ∃ q ∈ Q, ∀ p ∈ Q, q ≤ p :=
      ⟨Q.min' hne, Finset.min'_mem Q hne, fun p hp => Finset.min'_le Q p hp⟩
    have hXq : X ≤ q + 1 := hge q hqQ
    have ih' := ih (Q.erase q) (4 * (q + 1)) (by rw [Finset.card_erase_of_mem hqQ, hcard]; rfl)
      (by omega)
      (fun x hx => hq4 q hqQ x (Finset.mem_of_mem_erase hx)
        (lt_of_le_of_ne (hqmin x (Finset.mem_of_mem_erase hx)) (Finset.ne_of_mem_erase hx).symm))
      (fun x hx y hy => hq4 x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy))
    have hX' : (4 : ℚ) ≤ X := by exact_mod_cast hX
    have hXq' : (X : ℚ) ≤ (q : ℚ) + 1 := by exact_mod_cast hXq
    have hB0 : (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := div_nonneg (by linarith) (by linarith)
    rw [← Finset.mul_prod_erase Q _ hqQ]
    calc ((q : ℚ) + 1) / ((q : ℚ) - 1) * ∏ x ∈ Q.erase q, (((x : ℚ) + 1) / ((x : ℚ) - 1))
        ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) *
            (3 * ((4 * (q + 1) : ℕ) : ℚ) / (3 * ((4 * (q + 1) : ℕ) : ℚ) - 8)) :=
          mul_le_mul_of_nonneg_left ih' hB0
      _ ≤ 3 * ((q : ℚ) + 1) / (3 * ((q : ℚ) + 1) - 8) := by
          push_cast
          rw [div_mul_div_comm, div_le_div_iff₀ (by nlinarith) (by linarith)]
          nlinarith
      _ ≤ 3 * (X : ℚ) / (3 * (X : ℚ) - 8) := by
          rw [div_le_div_iff₀ (by linarith) (by linarith)]
          nlinarith

private theorem quad_spacing {u : ℕ} (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u) : ∀ q ∈ Q, ∀ q' ∈ Q, q < q' → 4 * (q + 1) ≤ q' + 1 := by
    intro q hq q' hq' hlt
    obtain ⟨h3, k, hk, he⟩ := hQ q hq
    obtain ⟨h3', k', hk', he'⟩ := hQ q' hq'
    have hkk : k < k' := by
      by_contra hcon
      have : 2 ^ k' ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ k' * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    by_cases h1 : k' = k + 1
    · subst h1
      rw [pow_succ] at he'
      have : q' + 1 = 2 * (q + 1) := by rw [he', he]; ring
      omega
    · have : 2 ^ (k + 2) ≤ 2 ^ k' := Nat.pow_le_pow_right (by norm_num) (by omega)
      have : 2 ^ (k + 2) * u ≤ 2 ^ k' * u := Nat.mul_le_mul_right _ this
      have e : 2 ^ (k + 2) * u = 4 * (2 ^ k * u) := by ring
      omega

-- One fiber (fixed odd part u, 3 ∤ u) of leaves q = 2^k u - 1 with q + 1 ≡ 2 (mod 3): two leaves
-- of the fiber differ by a factor 2^j with j ≥ 2 (j = 1 would change the residue mod 3), and the
-- least one is ≥ 2u - 1 (u ≡ 1) or ≥ 4u - 1 (u ≡ 2).
theorem fiber3 {u : ℕ} (hu : 3 ≤ u) (Q : Finset ℕ)
    (hQ : ∀ q ∈ Q, (q + 1) % 3 = 2 ∧ ∃ k, 1 ≤ k ∧ q + 1 = 2 ^ k * u) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ 1 + (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) := by
  have hq4 := quad_spacing Q hQ
  have huq : (3 : ℚ) ≤ u := by exact_mod_cast hu
  by_cases h1 : u % 3 = 1
  · have hge : ∀ q ∈ Q, 2 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨_, k, hk, he⟩ := hQ q hq
      have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      have : 2 ^ 1 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
      omega
    have h := quad_tail Q.card Q (2 * u) rfl (by omega) hge hq4
    rw [if_pos h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 4) ≠ 0 := by linarith
    have hB : (3 * ((2 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 4 / (3 * (u : ℚ) - 4) = 3 * (u : ℚ) / (3 * (u : ℚ) - 4) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring
  · have hge : ∀ q ∈ Q, 4 * u ≤ q + 1 := by
      intro q hq
      obtain ⟨h3, k, hk, he⟩ := hQ q hq
      by_cases hk1 : k = 1
      · subst hk1
        omega
      · have : 2 ^ 2 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        have : 2 ^ 2 * u ≤ 2 ^ k * u := Nat.mul_le_mul_right _ this
        omega
    have h := quad_tail Q.card Q (4 * u) rfl (by omega) hge hq4
    rw [if_neg h1]
    refine h.trans (le_of_eq ?_)
    have hA : (3 * (u : ℚ) - 2) ≠ 0 := by linarith
    have hB : (3 * ((4 * u : ℕ) : ℚ) - 8) ≠ 0 := by push_cast; linarith
    have e : 1 + 2 / (3 * (u : ℚ) - 2) = 3 * (u : ℚ) / (3 * (u : ℚ) - 2) := by
      rw [eq_div_iff hA, add_mul, div_mul_cancel₀ _ hA]
      ring
    rw [e, div_eq_div_iff hB hA]
    push_cast
    ring

-- The N-leaves q (q + 1 = 2^k u, u > 1 with all primes in N, q + 1 ≡ 2 mod 3): grouped by u,
-- the product is at most ∏ (1 + x(u)) ≤ 1 / (1 - Σ x(u)) ≤ 1 / (1 - D).
theorem xw_le {u c : ℕ} (hc : 2 ≤ c) (hu : c ≤ u) :
    (if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
  have hcq : (2 : ℚ) ≤ c := by exact_mod_cast hc
  have huq : (c : ℚ) ≤ u := by exact_mod_cast hu
  have h1 : 4 / (3 * (u : ℚ) - 4) ≤ 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) := by
    have e : 4 / 3 * (3 * (c : ℚ) / (3 * (c : ℚ) - 4)) * (1 / (u : ℚ)) =
        4 * (c : ℚ) / ((3 * (c : ℚ) - 4) * u) := by
      field_simp
    rw [e, div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith
  split_ifs
  · exact h1
  · refine le_trans ?_ h1
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    linarith

private theorem truncated_leaf {S D H : Finset ℕ} {X B : ℕ} (hX : 4 ≤ X) (hB : 5 ≤ B)
    (hSp : ∀ z ∈ S, z.Prime)
    (hd : ∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hmin : ∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u)
    (hH : ∀ q ∈ H, 2 ∣ q+1 ∧ (q+1)%3=2 ∧
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∣ q+1 → r ∈ S) ∧
      ((q+1)/2^(q+1).factorization 2 ∈ D → X < q))
    {T : ℚ} (hT : (D.card : ℚ)*(8/(3*((X : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T)
    (hT1 : T < 1) : ∏ q ∈ H, (((q : ℚ)+1)/((q : ℚ)-1)) ≤ 1/(1-T) := by
  classical
  let od := fun q : ℕ => (q+1)/2^(q+1).factorization 2
  let U := H.image od ∪ D
  have hDU : D ⊆ U := Finset.subset_union_right
  have hmap : ∀ q ∈ H, od q ∈ U := fun q hq => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hq)
  have ord (q) (hq : q ∈ H) : 1 ≤ (q+1).factorization 2 ∧ q+1=2^(q+1).factorization 2*od q :=
    ⟨Nat.prime_two.factorization_pos_of_dvd (by omega) (hH q hq).1, (Nat.ordProj_mul_ordCompl_eq_self (q+1) 2).symm⟩
  have hs (u) (hu : u ∈ U) : u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S := by
    rcases Finset.mem_union.mp hu with hi | hi
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hi
      have h0 : q+1 ≠ 0 := by omega
      exact ⟨(Nat.ordCompl_pos 2 h0).ne',fun r hr he => (hH q hq).2.2.1 r hr
        (fun h => by subst r; exact Nat.not_dvd_ordCompl Nat.prime_two h0 he)
        (he.trans (Nat.ordCompl_dvd _ _))⟩
    · exact hd u hi
  let A : ℚ := 8/(3*((X : ℚ)+2)-8)
  let F := fun u : ℕ => if u % 3 = 1 then 4 / (3 * (u : ℚ) - 4) else 2 / (3 * (u : ℚ) - 2)
  let W := fun u : ℕ => if u ∈ D then A else F u
  have hXq : (4 : ℚ) ≤ X := by exact_mod_cast hX
  have hBq : (5 : ℚ) ≤ B := by exact_mod_cast hB
  have hA : 0 ≤ A := div_nonneg (by norm_num) (by linarith)
  have hnon (u) (hu : u ∈ U) : 0 ≤ W u := by
    by_cases h : u ∈ D
    · simpa only [W,if_pos h] using hA
    · have hmin' : B ≤ u := hmin u (hs u hu).1 (hs u hu).2 h
      have huq : (B : ℚ) ≤ u := by exact_mod_cast hmin'
      simp only [W,if_neg h,F]; split_ifs <;> exact div_nonneg (by norm_num) (by linarith)
  have hbq (u) (q) (hq : q ∈ H.filter (fun q => od q = u)) :
      (q+1)%3=2 ∧ ∃ k, 1≤k ∧ q+1=2^k*u := by
    obtain ⟨h,he⟩ := Finset.mem_filter.mp hq
    exact ⟨(hH q h).2.1,_,(ord q h).1,he ▸ (ord q h).2⟩
  have hf (u) (hu : u ∈ U) :
      (∏ q ∈ H.filter (fun q => od q = u), (((q : ℚ)+1)/((q : ℚ)-1))) ≤ 1+W u := by
    by_cases h : u ∈ D
    · have hh := quad_tail _ (H.filter (fun q => od q = u)) (X+2) rfl (by omega)
        (fun q hq => by
          obtain ⟨hHq,huq⟩ := Finset.mem_filter.mp hq
          have := (hH q hHq).2.2.2 (huq ▸ h : od q ∈ D)
          omega) (quad_spacing _ (hbq u))
      refine hh.trans_eq ?_
      simp only [W,if_pos h,A,Nat.cast_add,Nat.cast_ofNat]
      rw [eq_comm, eq_div_iff (by linarith : 3*((X:ℚ)+2)-8 ≠ 0),add_mul,
        div_mul_cancel₀ _ (by linarith)]
      ring
    · have huB := hmin u (hs u hu).1 (hs u hu).2 h
      simp only [W,if_neg h,F]
      exact fiber3 (by omega) _ (hbq u)
  have hp := Finset.prod_le_prod (s := U) (fun u _ => Finset.prod_nonneg (f := fun q : ℕ => ((q:ℚ)+1)/((q:ℚ)-1)) (fun q hq => by
    have hn : 1 ≤ q := by have := (hH q (Finset.mem_filter.mp hq).1).1; omega
    have hq' : (1:ℚ) ≤ q := by exact_mod_cast hn
    exact div_nonneg (by positivity) (by linarith))) hf
  rw [Finset.prod_fiberwise_of_maps_to hmap] at hp
  let c : ℚ := 4/3*(3*(B:ℚ)/(3*(B:ℚ)-4))
  have hc : 0 ≤ c := mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
  have hmass : (∑ u ∈ U\D, W u) ≤ c*(∏ z ∈ S, (z:ℚ)/((z:ℚ)-1) - ∑ u ∈ D, 1/(u:ℚ)) := by
    have hsum := Finset.sum_le_sum (s := U\D) (f := W) (g := fun u : ℕ => c*(1/(u:ℚ))) (fun u hu => by
      obtain ⟨hu,hd'⟩ := Finset.mem_sdiff.mp hu
      simp only [W,if_neg hd']
      exact xw_le (by omega : 2 ≤ B) (hmin u (hs u hu).1 (hs u hu).2 hd'))
    rw [← Finset.mul_sum] at hsum
    rw [Finset.sum_sdiff_eq_sub (f := fun u : ℕ => 1/(u:ℚ)) hDU] at hsum
    exact hsum.trans (mul_le_mul_of_nonneg_left (sub_le_sub_right (smooth_recip S hSp U hs) _) hc)
  have hds : ∑ u ∈ D, W u = (D.card : ℚ)*A := by
    rw [Finset.sum_congr rfl (g := fun _ => A) (fun u hu => if_pos hu)]
    simp [nsmul_eq_mul]
  have hwhole : ∑ u ∈ U, W u ≤ T := by
    rw [← Finset.sum_sdiff (f := W) hDU, hds]
    dsimp only [c] at hmass
    dsimp only [A]; linarith only [hmass,hT]
  have hprod := one_sub_sum_mul_prod_le U W hnon
  have hnn : 0 ≤ ∏ u ∈ U, (1+W u) := Finset.prod_nonneg fun u hu => by linarith [hnon u hu]
  refine hp.trans ?_
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hwhole hnn]
theorem certificate_upper {n X B : ℕ} {S C D : Finset ℕ} {β : ℕ → ℚ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1)
    (ha : 13 ≤ padicValNat 2 n) (hX : 4 ≤ X) (hB : 5 ≤ B)
    (hd : ∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hmin : ∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u)
    (hC : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ S → (q = 3 ∨ q % 3 = 1) → q ≤ X →
      (q+1)/2^(q+1).factorization 2 ∈ D → q ∈ C)
    (hC1 : ∀ q ∈ C, 1 ≤ β q)
    (hbase : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ S → (p = 3 ∨ p % 3 = 1) →
      1+1/(p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (hstep : ∀ p c : ℕ, p.Prime → p ≠ 2 → p ∉ S → (p = 3 ∨ p % 3 = 1) →
      c.Prime → c ≠ 2 → c ∉ S → (c = 3 ∨ c % 3 = 1) → c ∣ p+1 →
      β c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*β p ≤ β c)
    {T : ℚ} (hT : (D.card : ℚ)*(8/(3*((X : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T)
    (hT1 : T < 1) :
    (2 : ℚ) ≤ (1+1/(2 : ℚ)^13)*(∏ z ∈ S, (1+1/(z : ℚ)^2))*(∏ q ∈ C, β q)/(1-T) := by
  classical
  have h0 := hn.2.ne'
  have hfac (z : ℕ) (hz : z ∈ S) : 2 ≤ n.factorization z :=
    (((hS z).1 hz).1.pow_dvd_iff_le_factorization h0).mp ((hS z).1 hz).2.2
  let P := (n.primeFactors.erase 2).filter (fun r => r ∉ S)
  have hp : ∀ p ∈ P, p.Prime ∧ p ≠ 2 := by
    intro p h
    obtain ⟨hp',_⟩ := Finset.mem_filter.mp h
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp'), Finset.ne_of_mem_erase hp'⟩
  have hmem {p} (h : p ∈ P) : p ∉ S ∧ (p=3 ∨ p%3=1) := by
    obtain ⟨hp',hs'⟩ := Finset.mem_filter.mp h
    refine ⟨hs',or_iff_not_imp_left.mpr (fun h => hres p (Finset.mem_of_mem_erase hp') (Finset.ne_of_mem_erase hp') h hs')⟩
  have hsimp : ∀ r ∈ n.primeFactors, r ≠ 2 → r ∉ S → n.factorization r = 1 := by
    intro r hr hr2 hrs
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hh := hrp.factorization_pos_of_dvd h0 (Nat.dvd_of_mem_primeFactors hr)
    by_contra hne
    exact hrs ((hS r).2 ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization h0).mpr (by omega)⟩)
  have heq : (n.primeFactors.erase 2).filter (fun r => r ∈ S) = S := by
    ext r
    constructor
    · intro h; exact (Finset.mem_filter.mp h).2
    · intro hr
      obtain ⟨pp, hn2, hd⟩ := (hS r).1 hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hn2,Nat.mem_primeFactors.mpr
        ⟨pp, (dvd_pow_self r (by decide : 2 ≠ 0)).trans hd, h0⟩⟩,hr⟩
  have E := kernel_balance hn (OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_dvd_of_isUnitaryPerfect hn) hsimp
  rw [heq, Nat.factorization_def n Nat.prime_two] at E
  let K := ∏ z ∈ S, z^n.factorization z
  let K' := ∏ z ∈ S, (1+z^n.factorization z)
  have hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ S := by
    intro c hcp hd
    obtain ⟨z,hz,hdz⟩ := (Prime.dvd_finsetProd_iff hcp.prime _).mp hd
    rwa [(Nat.prime_dvd_prime_iff_eq hcp ((hS z).1 hz).1).mp (hcp.dvd_of_dvd_pow hdz)]
  have hk : 0 < K := Finset.prod_pos fun z hz => pow_pos ((hS z).1 hz).1.pos _
  have hratio : (K' : ℚ)/K ≤ ∏ z ∈ S, (1+1/(z : ℚ)^2) := by
    dsimp only [K,K']
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_le_prod (by intros; positivity)
    intro z hz
    have hq : (2:ℚ) ≤ z := by exact_mod_cast ((hS z).1 hz).1.two_le
    have hh := pow_le_pow_right₀ (by linarith : (1:ℚ) ≤ z) (hfac z hz)
    have hpos : (0 : ℚ) < (z : ℚ) ^ n.factorization z := by positivity
    have hrew : (1+(z : ℚ)^n.factorization z)/(z : ℚ)^n.factorization z =
        1+1/(z : ℚ)^n.factorization z := by field_simp; ring
    rw [hrew]
    linarith [one_div_le_one_div_of_le (by positivity : (0:ℚ) < (z : ℚ)^2) hh]
  have hbinary := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^13)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have hb (p) (h : p ∈ P) := hbase p (hp p h).1 (hp p h).2 (hmem h).1 (hmem h).2
  obtain ⟨L,hLP,hL,hin⟩ := master_gen hp hK hk E β hb (fun p hp' c hc hd _ he =>
    hstep p c (hp p hp').1 (hp p hp').2 (hmem hp').1 (hmem hp').2
      (hp c hc).1 (hp c hc).2 (hmem hc).1 (hmem hc).2 hd he)
  have h1D : 1 ∈ D := by
    by_contra hh
    have := hmin 1 (by decide) (fun r hr hd => (hr.not_dvd_one hd).elim) hh
    omega
  let H := L.filter (fun q => q ∉ C)
  have hHH {q} (hq : q ∈ H) := Finset.mem_filter.mp hq
  have htr := truncated_leaf (S := S) (H := H) hX hB (fun z hz => ((hS z).1 hz).1) hd hmin (fun q hq => by
    obtain ⟨hql,hqc⟩ := hHH hq
    have hqp := hLP hql
    have hpp := hp q hqp
    obtain ⟨hns,hmod⟩ := hmem hqp
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hqc (hC 3 hpp.1 hpp.2 hns (Or.inl rfl) (by omega) (by
        rw [show (3:ℕ)+1=2^2 by decide, Nat.factorization_pow_self Nat.prime_two]; exact h1D))
    have hmod' := hmod.resolve_left hq3
    obtain ⟨j,hj⟩ := hpp.1.odd_of_ne_two hpp.2
    refine ⟨by omega, by omega, hL q hql, fun hu => ?_⟩
    by_contra! hsmall
    exact hqc (hC q hpp.1 hpp.2 hns hmod hsmall hu)) hT hT1
  have hnn {q} (h : q ∈ L) : 1 ≤ β q := (le_add_of_nonneg_right (by positivity : (0:ℚ) ≤ 1/(q:ℚ))).trans (hb q (hLP h)).1
  have high := (Finset.prod_le_prod (s := H) (fun q hq => (zero_le_one.trans (hnn (hHH hq).1)))
    (fun q hq => (hb q (hLP (hHH hq).1)).2)).trans htr
  have low : (∏ q ∈ L.filter (fun q => q ∈ C), β q) ≤ ∏ q ∈ C, β q :=
    Finset.prod_le_prod_of_subset_of_one_le (fun q hq => (Finset.mem_filter.mp hq).2)
      (fun q hq => zero_le_one.trans (hnn (Finset.mem_filter.mp hq).1)) (fun q hq _ => hC1 q hq)
  have hc0 : 0 ≤ ∏ q ∈ C, β q := Finset.prod_nonneg fun q hq => zero_le_one.trans (hC1 q hq)
  have both := mul_le_mul low high (Finset.prod_nonneg (fun q hq => zero_le_one.trans (hnn (hHH hq).1))) hc0
  change (∏ q ∈ L.filter (fun q => q ∈ C), β q)*(∏ q ∈ L.filter (fun q => q ∉ C), β q) ≤ _ at both
  rw [Finset.prod_filter_mul_prod_filter_not] at both
  have hfull := hin.trans (mul_le_mul_of_nonneg_left both (by positivity))
  have coeff : (1+1/(2:ℚ)^padicValNat 2 n)*((K' : ℚ)/K) ≤
      (1+1/(2:ℚ)^13)*(∏ z ∈ S, (1+1/(z : ℚ)^2)) :=
    mul_le_mul (by linarith) hratio (by positivity) (by positivity)
  have h' := hfull.trans (mul_le_mul_of_nonneg_right coeff (mul_nonneg hc0 (by positivity : 0 ≤ (1:ℚ)/(1-T))))
  simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h'

end SixteenKernel

/- # Finite certificates for the two repeated odd primes when both exceed five
The universal path majorant improves the factor (p+1)/(p−1) at ten small
primes and at 3. Each line of the finite table lists the repeated primes
below 29, their smooth positive integers through 1000, and the possible
prime leaves through 1000 with one of those odd parts. -/
namespace SmallRepeatedPairs
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (one_add_le_B B_anti)

private theorem pairProduct {S F : Finset ℕ} {f : ℕ → ℚ} {v : ℚ}
    (hFS : F ⊆ S) (hc : S.card=2) (hn : ∀ p∈S, 0 ≤ f p)
    (hv : ∀ p∈S, p∉F → f p ≤ v) :
    ∏ p∈S, f p ≤ (∏ p∈F, f p)*v^(2-F.card) := by
  rw [←Finset.prod_sdiff hFS, mul_comm (∏ p∈F, f p)]
  apply mul_le_mul_of_nonneg_right _ (Finset.prod_nonneg fun p hp => hn p (hFS hp))
  have bound := Finset.prod_le_prod (s:=S \ F) (f:=f) (g:=fun _ => v)
    (fun p hp => hn p (Finset.mem_sdiff.mp hp).1)
    (fun p hp => hv p (Finset.mem_sdiff.mp hp).1 (Finset.mem_sdiff.mp hp).2)
  simpa [Finset.card_sdiff_of_subset hFS,hc] using bound

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem finiteInputs {S : Finset ℕ} (hc : S.card=2) (hz : ∀ p∈S, p.Prime ∧ 7 ≤ p) :
    ∃ (B : ℕ) (C D : Finset ℕ) (β : ℕ → ℚ) (T : ℚ),
    5 ≤ B ∧
    (∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) ∧
    (∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u) ∧
    (∀ q : ℕ, q.Prime → q ≠ 2 → q ∉ S → (q = 3 ∨ q % 3 = 1) → q ≤ 1000 →
      (q+1)/2^(q+1).factorization 2 ∈ D → q ∈ C) ∧
    (∀ q ∈ C, 1 ≤ β q) ∧
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ S → (p = 3 ∨ p % 3 = 1) →
      1+1/(p : ℚ) ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1)) ∧
    (∀ p c : ℕ, p.Prime → p ≠ 2 → p ∉ S → (p = 3 ∨ p % 3 = 1) →
      c.Prime → c ≠ 2 → c ∉ S → (c = 3 ∨ c % 3 = 1) → c ∣ p+1 →
      β c ≠ ((c : ℚ)+1)/((c : ℚ)-1) → (1+1/(c : ℚ))*β p ≤ β c) ∧
    ((D.card : ℚ)*(8/(3*((1000 : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T) ∧
    T < 1 ∧
    (1+1/(2 : ℚ)^13)*(∏ z ∈ S, (1+1/(z : ℚ)^2))*(∏ q ∈ C, β q)/(1-T)<2 := by
  let β : ℕ → ℚ := fun x =>
    if x=3 then (4/3 : ℚ) else
    if x=7 then (6228711/5000000 : ℚ) else
    if x=13 then (2725061/2500000 : ℚ) else
    if x=31 then (10534981/10000000 : ℚ) else
    if x=37 then (5215891/5000000 : ℚ) else
    if x=43 then (10266667/10000000 : ℚ) else
    if x=61 then (5102881/5000000 : ℚ) else
    if x=73 then (10157261/10000000 : ℚ) else
    if x=103 then (2024331/2000000 : ℚ) else
    if x=127 then (5049449/5000000 : ℚ) else
    if x=151 then (5043179/5000000 : ℚ) else
    ((x:ℚ)+1)/((x:ℚ)-1)
  let rows : Finset (Finset ℕ × Finset ℕ × Finset ℕ) := {
    (∅, {1}, {3,7,31,127}),
    ({7}, {1,7,49,343}, {3,13,31,97,127,223}),
    ({11}, {1,11,121}, {3,7,31,43,127,241,967}),
    ({13}, {1,13,169}, {3,7,31,103,127,337}),
    ({17}, {1,17,289}, {3,7,31,67,127,271,577}),
    ({19}, {1,19,361}, {3,7,31,37,127,151,607}),
    ({23}, {1,23,529}, {3,7,31,127,367}),
    ({7,11}, {1,7,11,49,77,121,343,539,847}, {3,13,31,43,97,127,223,241,307,967}),
    ({7,13}, {1,7,13,49,91,169,343,637}, {3,31,97,103,127,181,223,337,727}),
    ({7,17}, {1,7,17,49,119,289,343,833}, {3,13,31,67,97,127,223,271,577}),
    ({7,19}, {1,7,19,49,133,343,361,931}, {3,13,31,37,97,127,151,223,607}),
    ({7,23}, {1,7,23,49,161,343,529}, {3,13,31,97,127,223,367,643}),
    ({11,13}, {1,11,13,121,143,169}, {3,7,31,43,103,127,241,337,571,967}),
    ({11,17}, {1,11,17,121,187,289}, {3,7,31,43,67,127,241,271,373,577,967}),
    ({11,19}, {1,11,19,121,209,361}, {3,7,31,37,43,127,151,241,607,967}),
    ({11,23}, {1,11,23,121,253,529}, {3,7,31,43,127,241,367,967}),
    ({13,17}, {1,13,17,169,221,289}, {3,7,31,67,103,127,271,337,577,883}),
    ({13,19}, {1,13,19,169,247,361}, {3,7,31,37,103,127,151,337,607}),
    ({13,23}, {1,13,23,169,299,529}, {3,7,31,103,127,337,367}),
    ({17,19}, {1,17,19,289,323,361}, {3,7,31,37,67,127,151,271,577,607}),
    ({17,23}, {1,17,23,289,391,529}, {3,7,31,67,127,271,367,577}),
    ({19,23}, {1,19,23,361,437,529}, {3,7,31,37,127,151,367,607}) }
  let small : Finset ℕ := {7,11,13,17,19,23}
  let F := S.filter (fun z => z<29)
  have fs : F ⊆ S := Finset.filter_subset _ _
  have fl : F ⊆ small := by
    intro z h
    have z29 := (Finset.mem_filter.mp h).2
    have en : ∀ i : Fin 29, 7 ≤ i.val → i.val.Prime → i.val∈small := by decide +kernel
    exact en ⟨z,z29⟩ (hz z (fs h)).2 (hz z (fs h)).1
  have fc : F.card ≤ 2 := hc ▸ Finset.card_le_card fs
  have tableExists : ∀ f ∈ small.powerset, f.card ≤ 2 →
      ∃ r ∈ rows, r.1=f := by decide +kernel
  obtain ⟨⟨G,D,C⟩,row,eq⟩ := tableExists F (Finset.mem_powerset.mpr fl) fc
  change G=F at eq
  subst G
  let B : ℕ := if F.card=2 then 1000 else 29
  let U (f : Finset ℕ) := (∏ z∈f, (z : ℚ)/((z : ℚ)-1))*(29/28 : ℚ)^(2-f.card)
  let R (f : Finset ℕ) := (∏ z∈f, (1+1/(z : ℚ)^2))*(1+1/(29:ℚ)^2)^(2-f.card)
  let tail (f d : Finset ℕ) :=
    let b : ℕ := if f.card=2 then 1000 else 29
    (d.card : ℚ)*(8/(3*((1000 : ℚ)+2)-8))+
      (4/3*(3*(b : ℚ)/(3*(b : ℚ)-4)))*(U f-∑u∈d, 1/(u : ℚ))
  have b5 : 5≤B := by dsimp [B]; split <;> decide
  have bq : (5:ℚ) ≤ B := by exact_mod_cast b5
  have large {z} (hs : z∈S) (hf : z∉F) : 29 ≤ z := by
    by_contra! h
    exact hf (Finset.mem_filter.mpr ⟨hs,h⟩)
  have ub : ∏ z∈S, (z : ℚ)/((z : ℚ)-1) ≤ U F := by
    apply pairProduct fs hc
    · intro z h
      have h7 : (7:ℚ) ≤ z := by exact_mod_cast (hz z h).2
      exact div_nonneg (by positivity) (by linarith)
    · intro z h hf
      have h29 : (29:ℚ) ≤ z := by exact_mod_cast large h hf
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have rb : ∏ z∈S, (1+1/(z : ℚ)^2) ≤ R F := by
    apply pairProduct fs hc
    · intro z h; positivity
    · intro z h hf
      have h29 : (29:ℚ) ≤ z := by exact_mod_cast large h hf
      have le : (29:ℚ)^2 ≤ (z:ℚ)^2 := by nlinarith
      linarith [one_div_le_one_div_of_le (by norm_num : (0:ℚ)<29^2) le]
  have standard (p : ℕ) (hp : p ∉ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ)) :
      β p = ((p : ℚ)+1)/((p : ℚ)-1) := by
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hp
    obtain ⟨n3,n7,n13,n31,n37,n43,n61,n73,n103,n127,n151⟩ := hp
    simp only [β, if_neg n3, if_neg n7, if_neg n13, if_neg n31, if_neg n37, if_neg n43, if_neg n61, if_neg n73, if_neg n103, if_neg n127, if_neg n151]
  have base : ∀ p : ℕ, p.Prime → p ≠ 2 → p ∉ S → (p=3 ∨ p%3=1) →
      1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    intro p pp p2 ps pr
    by_cases hp : p∈({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
    · rw [standard p hp]; exact ⟨one_add_le_B pp.two_le,le_rfl⟩
  have finiteStep : ∀ c ∈ ({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ), ∀ p : Fin 1001, c ∣ p.val+1 →
      (p.val=3 ∨ p.val%3=1) → p.val≠2 → p.val.Prime → (1+1/(c:ℚ))*β p.val ≤ β c := by
    decide +kernel
  have far : ∀ c ∈ ({7,13,31,37,43,61,73,103,127,151} : Finset ℕ), (1+1/(c:ℚ))*(1002/1000) ≤ β c := by decide +kernel
  have transw : ∀ p c : ℕ, p.Prime → p≠2 → p∉S → (p=3 ∨ p%3=1) →
      c.Prime → c≠2 → c∉S → (c=3 ∨ c%3=1) → c∣p+1 →
      β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) → (1+1/(c:ℚ))*β p ≤ β c := by
    intro p c pp p2 ps pr cp hc2 cs cr d ne
    have cm : c∈({3,7,13,31,37,43,61,73,103,127,151} : Finset ℕ) := by by_contra h; exact ne (standard c h)
    by_cases ph : p≤1000
    · exact finiteStep c cm ⟨p,Nat.lt_succ_of_le ph⟩ d pr p2 pp
    have c3 : c≠3 := by rintro rfl; rcases pr with h|h <;> omega
    have cm' : c∈({7,13,31,37,43,61,73,103,127,151} : Finset ℕ) := (Finset.mem_insert.mp cm).resolve_left c3
    have lim := (base p pp p2 ps pr).2.trans (B_anti (a:=1001) (by decide) (by omega))
    have eq : (((1001:ℕ):ℚ)+1)/(((1001:ℕ):ℚ)-1) = 1002/1000 := by norm_num
    rw [eq] at lim
    exact (mul_le_mul_of_nonneg_left lim (by positivity)).trans (far c cm')
  have validD : ∀ r ∈ rows, ∀ u ∈ r.2.1, u≠0 ∧ u.primeFactors ⊆ r.1 := by decide +kernel
  have validSmall : ∀ r ∈ rows, ∀ i : Fin (if r.1.card=2 then 1000 else 29),
      i.val≠0 → i.val.primeFactors ⊆ r.1 → i.val∈r.2.1 := by decide +kernel
  have validC : ∀ r ∈ rows, ∀ i : Fin 1001, i.val≠2 → (i.val=3 ∨ i.val%3=1) →
      (i.val+1)/2^(i.val+1).factorization 2 ∈ r.2.1 → i.val ∉ r.1 → i.val.Prime →
      i.val∈r.2.2 := by decide +kernel
  have ok : ∀ r ∈ rows,
      (∀ q∈r.2.2, 1 ≤ β q) ∧ tail r.1 r.2.1<1 ∧
      (1+1/(2:ℚ)^13)*R r.1*(∏ q∈r.2.2, β q)/(1-tail r.1 r.2.1) < 2 := by decide +kernel
  obtain ⟨okC,ok1,ok2⟩ := ok _ row
  refine ⟨B,C,D,β,tail F D,b5,?_,?_,?_,okC,base,transw,?_,ok1,?_⟩
  · intro u h
    obtain ⟨h0,hf⟩ := validD _ row u h
    exact ⟨h0,fun p hp hd => fs (hf (Nat.mem_primeFactors.mpr ⟨hp,hd,h0⟩))⟩
  · intro u h0 hf hn
    by_contra! hub
    apply hn (validSmall _ row ⟨u,hub⟩ h0 ?_)
    intro p hp
    have hd := Nat.dvd_of_mem_primeFactors hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have ps := hf p pp hd
    by_cases f2 : F.card=2
    · have eq := Finset.eq_of_subset_of_card_le fs (by omega)
      exact eq.symm ▸ ps
    · have ub29 : u<29 := by simpa only [B,if_neg f2] using hub
      have p29 := Nat.le_of_dvd (by omega : 0<u) hd
      exact Finset.mem_filter.mpr ⟨ps,by omega⟩
  · intro q hp h2 hs hr hq hd
    exact validC _ row ⟨q,Nat.lt_succ_of_le hq⟩ h2 hr hd (fun h => hs (fs h)) hp
  · change _ ≤ (D.card : ℚ)*(8/(3*((1000:ℚ)+2)-8))+
      (4/3*(3*(B:ℚ)/(3*(B:ℚ)-4)))*(U F-∑u∈D,1/(u:ℚ))
    have pos : 0 ≤ (4/3 : ℚ)*(3*(B:ℚ)/(3*(B:ℚ)-4)) :=
      mul_nonneg (by norm_num) (div_nonneg (by positivity) (by linarith))
    exact add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right ub _) pos) _
  · have nn : 0 ≤ ∏ q∈C, β q := Finset.prod_nonneg fun q hq => zero_le_one.trans (okC q hq)
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left rb (by positivity)) nn)
      (by linarith)) ok2
end SmallRepeatedPairs

namespace SixteenKernel

theorem five_repeated {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ z, z ∈ S ↔ z.Prime ∧ z ≠ 2 ∧ z^2 ∣ n)
    (hc : S.card=2) (h3 : n.factorization 3=1)
    (hres : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1)
    (ha : 13 ≤ padicValNat 2 n) : 5 ∈ S := by
  by_contra h5
  have hz : ∀ p ∈ S, p.Prime ∧ 7 ≤ p := by
    intro p hp
    obtain ⟨hpp,hp2,hd⟩ := (hS p).mp hp
    have hp3 : p ≠ 3 := by
      intro heq
      subst p
      have := (hpp.pow_dvd_iff_le_factorization hn.2.ne').mp hd
      omega
    have hp5 : p ≠ 5 := fun h => h5 (h ▸ hp)
    refine ⟨hpp,?_⟩
    by_contra! hlt
    interval_cases p <;> first | omega | norm_num at hpp
  obtain ⟨B,C,D,β,T,hB,hD,hmin,hC,hC1,hbase,hstep,hT,hT1,hlt⟩ := SmallRepeatedPairs.finiteInputs hc hz
  exact (not_le.mpr hlt) (certificate_upper hn hS hres ha (by decide : 4≤1000) hB
    hD hmin hC hC1 hbase hstep hT hT1)

end SixteenKernel

/- Coprime residue-two binary divisors force distinct repeated odd prime bases. -/
namespace BinaryPairs
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem seed {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 2 = 1)
    (hd : d ∣ padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2) (hpow : p ∣ 2^d+1) : p∣n := by
  obtain ⟨k,hk⟩ := hd
  have ho : Odd k := Nat.odd_iff.mpr (by
    rw [hk,Nat.mul_mod] at ha
    have : k%2=0 ∨ k%2=1 := by omega
    rcases this with h | h
    · simp [h] at ha
    · exact h)
  have lift := Odd.nat_add_dvd_pow_add_pow (2^d) 1 ho
  rw [one_pow,←pow_mul,←hk] at lift
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  exact (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo
    (by rw [fact2_eq,add_comm]; exact hpow.trans lift))


theorem coprime_pair {n d u v : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 2 = 1)
    (hc : S.card = 2) (h5 : 5∈S)
    (hs : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hu : u∣2^d+1) (hv : v∣2^d+1) (hu2 : u%2=1) (hv2 : v%2=1)
    (hu3 : u%3=2) (hv3 : v%3=2) (hu5 : ¬5∣u) (hv5 : ¬5∣v) (hcuv : u.Coprime v) :
    ¬d∣padicValNat 2 n := by
  intro hd
  have get (b : ℕ) (hb : b∣2^d+1) (h2 : b%2=1) (h3 : b%3=2) (h5b : ¬5∣b) :
      ∃ p, p.Prime ∧ p∣b ∧ p∈S ∧ 5≠p := by
    obtain ⟨p,hp,hpb,hp3⟩ := exists_prime_mod3 b h3
    have hp2 : p≠2 := by rintro rfl; omega
    have hpn := seed hn ha hd hp hp2 (hpb.trans hb)
    have hpS : p∈S := by
      by_contra hh
      have := hs p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) hp2 (by omega) hh
      omega
    exact ⟨p,hp,hpb,hpS,fun eq => h5b (eq ▸ hpb)⟩
  obtain ⟨p,hp,hpu,hpS,h5p⟩:= get u hu hu2 hu3 hu5
  obtain ⟨q,_,hqv,hqS,h5q⟩:= get v hv hv2 hv3 hv5
  have hpq : p≠q := by
    rintro rfl
    have one := Nat.dvd_gcd hpu hqv
    rw [hcuv] at one
    exact hp.not_dvd_one one
  have sub : ({5,p,q}:Finset ℕ) ⊆ S := by
    simp only [Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨h5,hpS,hqS⟩
  have bound := Finset.card_le_card sub
  simp [h5p,h5q,hpq,hc] at bound

/-- These binary indices each supply two coprime residue-two divisors. -/
theorem excluded {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2 = 1) (hc : S.card = 2) (h5 : 5∈S)
    (hs : ∀ p ∈ n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) :
    ∀ d∈({97, 103, 157, 163, 181, 193, 211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499, 523, 541, 571, 577, 601, 607, 631, 169, 961, 1369, 1849, 3721, 4489, 5329, 6241} : Finset ℕ), ¬d∣padicValNat 2 n := by
  let rows : List (ℕ × ℕ) := [(97, 971), (103, 415141630193), (157, 17751783757817897), (163, 1023398150341859), (181, 1811), (193, 6563), (211, 4643), (223, 219256122131), (229, 18754643), (241, 2411), (271, 115417966565804897), (283, 2486265371), (307, 1249678499), (331, 5297), (337, 21569), (349, 131282633), (367, 146264881313513), (373, 694579497316894264425661243659806371972188318857), (379, 728040923721821697586308784409), (397, 13499), (409, 176596029450915408652219208387), (421, 4211), (439, 5612260289), (463, 88119307925269041107418404833666787), (487, 227020551154913939039124941009), (499, 163673), (523, 11694270587), (541, 86561), (571, 9137), (577, 75011), (601, 9293424294571360217), (607, 115331), (631, 8309009), (169, 4929910764223610387), (961, 845740940776943899258211), (1369, 547313788615883), (1849, 38048723), (3721, 491621075484040796981451538889), (4489, 260363), (5329, 3272921259201183512962018481), (6241, 603492304300702976513)]
  have keys : ∀ d∈({97, 103, 157, 163, 181, 193, 211, 223, 229, 241, 271, 283, 307, 331, 337, 349, 367, 373, 379, 397, 409, 421, 439, 463, 487, 499, 523, 541, 571, 577, 601, 607, 631, 169, 961, 1369, 1849, 3721, 4489, 5329, 6241} : Finset ℕ), ∃ t ∈ rows, t.1=d := by decide +kernel
  have cert : ∀ t ∈ rows, let d:=t.1; let u:=t.2; let v:=(2^d+1)/(3*u)
      u∣2^d+1 ∧ v∣2^d+1 ∧ u%2=1 ∧ v%2=1 ∧ u%3=2 ∧ v%3=2 ∧ ¬5∣u ∧ ¬5∣v ∧ u.Coprime v := by decide +kernel
  intro d hd
  obtain ⟨t,ht,rfl⟩:=keys d hd
  obtain ⟨a,b,c,d,e,f,g,h,i⟩:=cert t ht
  exact coprime_pair hn ha hc h5 hs a b c d e f g h i
end BinaryPairs

/- # The square of nineteen cannot divide the binary index when five is repeated
The two larger binary divisors were located by FactorDB. The Lucas tests and
all divisibilities below are checked independently in the Lean kernel. -/
namespace IndexSquare
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_two_mul_of_src)

private theorem prime358711 : Nat.Prime 358711 := by
  refine lucas_primality 358711 (3 : ZMod 358711) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 358711 - 1 = 2^1*3^1*5^1*11^1*1087^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1087)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime668867 : Nat.Prime 668867 := by
  refine lucas_primality 668867 (2 : ZMod 668867) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 668867 - 1 = 2^1*11^1*30403^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 30403)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime4304533 : Nat.Prime 4304533 := by
  refine lucas_primality 4304533 (2 : ZMod 4304533) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4304533 - 1 = 2^2*3^1*358711^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime358711).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime5494301 : Nat.Prime 5494301 := by
  refine lucas_primality 5494301 (2 : ZMod 5494301) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 5494301 - 1 = 2^2*5^2*7^1*47^1*167^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 47)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 167)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime8375593 : Nat.Prime 8375593 := by
  refine lucas_primality 8375593 (10 : ZMod 8375593) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 8375593 - 1 = 2^3*3^1*163^1*2141^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2141)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime17218133 : Nat.Prime 17218133 := by
  refine lucas_primality 17218133 (2 : ZMod 17218133) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 17218133 - 1 = 2^2*4304533^1 by decide] at hd
  simp only [hr.dvd_mul] at hd
  rcases hd with h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime4304533).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime29423041 : Nat.Prime 29423041 := by
  refine lucas_primality 29423041 (11 : ZMod 29423041) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 29423041 - 1 = 2^6*3^1*5^1*30649^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 30649)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime39714817 : Nat.Prime 39714817 := by
  refine lucas_primality 39714817 (11 : ZMod 39714817) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 39714817 - 1 = 2^17*3^1*101^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 101)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime151836701 : Nat.Prime 151836701 := by
  refine lucas_primality 151836701 (2 : ZMod 151836701) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 151836701 - 1 = 2^2*5^2*239^1*6353^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 239)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6353)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime472509887 : Nat.Prime 472509887 := by
  refine lucas_primality 472509887 (5 : ZMod 472509887) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 472509887 - 1 = 2^1*43^1*5494301^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime5494301).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime502535581 : Nat.Prime 502535581 := by
  refine lucas_primality 502535581 (2 : ZMod 502535581) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 502535581 - 1 = 2^2*3^1*5^1*8375593^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime8375593).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime302701111787 : Nat.Prime 302701111787 := by
  refine lucas_primality 302701111787 (2 : ZMod 302701111787) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 302701111787 - 1 = 2^1*41^1*5519^1*668867^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5519)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime668867).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime3666499598977 : Nat.Prime 3666499598977 := by
  refine lucas_primality 3666499598977 (7 : ZMod 3666499598977) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3666499598977 - 1 = 2^7*3^1*19^1*502535581^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime502535581).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime19419815666711 : Nat.Prime 19419815666711 := by
  refine lucas_primality 19419815666711 (11 : ZMod 19419815666711) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 19419815666711 - 1 = 2^1*5^1*112787^1*17218133^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 112787)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime17218133).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime32039950417697 : Nat.Prime 32039950417697 := by
  refine lucas_primality 32039950417697 (3 : ZMod 32039950417697) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 32039950417697 - 1 = 2^5*13^1*163^1*472509887^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime472509887).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime1941704738098513 : Nat.Prime 1941704738098513 := by
  refine lucas_primality 1941704738098513 (7 : ZMod 1941704738098513) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1941704738098513 - 1 = 2^4*3^1*263^1*1013^1*151836701^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 263)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1013)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime151836701).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime3091013220039056449 : Nat.Prime 3091013220039056449 := by
  refine lucas_primality 3091013220039056449 (13 : ZMod 3091013220039056449) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3091013220039056449 - 1 = 2^6*3^1*829^1*19419815666711^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 829)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime19419815666711).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime3411165361170528803 : Nat.Prime 3411165361170528803 := by
  refine lucas_primality 3411165361170528803 (2 : ZMod 3411165361170528803) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3411165361170528803 - 1 = 2^1*53233^1*32039950417697^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53233)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime32039950417697).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime354004455607901970620743681 : Nat.Prime 354004455607901970620743681 := by
  refine lucas_primality 354004455607901970620743681 (26 : ZMod 354004455607901970620743681) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 354004455607901970620743681 - 1 = 2^19*3^1*5^1*7^1*271^1*277^1*283^1*302701111787^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 271)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 277)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 283)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime302701111787).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime6874301617534827509350575768454356245025403 : Nat.Prime 6874301617534827509350575768454356245025403 := by
  refine lucas_primality 6874301617534827509350575768454356245025403 (3 : ZMod 6874301617534827509350575768454356245025403) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 6874301617534827509350575768454356245025403 - 1 = 2^1*3^1*7^1*19^2*43^1*3091013220039056449^1*3411165361170528803^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 43)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime3091013220039056449).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime3411165361170528803).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem seed {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 2 = 1)
    (hd : d ∣ padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2) (hpow : p ∣ 2^d+1) : p∣n := by
  obtain ⟨k,hk⟩ := hd
  have ho : Odd k := Nat.odd_iff.mpr (by
    rw [hk,Nat.mul_mod] at ha
    have : k%2=0 ∨ k%2=1 := by omega
    rcases this with h | h
    · simp [h] at ha
    · exact h)
  have lift := Odd.nat_add_dvd_pow_add_pow (2^d) 1 ho
  rw [one_pow,←pow_mul,←hk] at lift
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  exact (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo
    (by rw [fact2_eq,add_comm]; exact hpow.trans lift))

private theorem simpleSucc {n p t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hp : p.Prime) (hp2 : p≠2) (hpn : p∣n)
    (hs : p∉S) (ht : Nat.Coprime t 2) (hd : t∣p+1) : t∣n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have hpos := fact_pos hmem
  have hlt : ¬2 ≤ n.factorization p := fun h => hs ((hS p).mpr
    ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  apply ht.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hmem ?_)
  rwa [show n.factorization p=1 by omega,pow_one,add_comm]

private theorem full {S : Finset ℕ} (hc : S.card = 2) {x y : ℕ} (hx : x∈S) (hy : y∈S)
    (hn : x≠y) : S=({x,y} : Finset ℕ) := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hx hy
  · rw [hc,Finset.card_pair hn]


theorem no361 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (h5 : 5∈S)
    (ha : padicValNat 2 n %2=1)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) : ¬361∣padicValNat 2 n := by
  intro hd
  have residual {z : ℕ} (hp : z.Prime) (h2 : z≠2) (h3 : z%3=2) (hpn : z∣n) : z∈S := by
    by_contra h
    have := hr z (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) h2 (by omega) h
    omega
  have q0 := seed (p:=174763) hn ha ((by decide : 19∣361).trans hd) (by norm_num) (by decide) (by decide)
  have sets : S=({5,174763}:Finset ℕ) ∨ S=({5,43691}:Finset ℕ) := by
    by_cases h:174763∈S
    · exact Or.inl (full hc h5 h (by decide))
    · have H := simpleSucc (t:=43691) hn hS (by norm_num) (by decide) q0 h (by decide) (by decide)
      exact Or.inr (full hc h5 (residual (by norm_num) (by decide) (by decide) H) (by decide))
  let q : ℕ := 6874301617534827509350575768454356245025403
  let c : ℕ := (q+1)/4
  have qn : q∣n := seed hn ha hd prime6874301617534827509350575768454356245025403 (by decide) (by decide +kernel)
  have outside : q∉S := by rcases sets with h|h <;> rw [h] <;> decide
  have cn := simpleSucc (t:=c) hn hS prime6874301617534827509350575768454356245025403 (by decide) qn outside (by decide) (by decide)
  obtain ⟨r,rp,rd,rr⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1.exists_prime_mod3 c (by decide)
  have r2 : r≠2 := by rintro rfl; exact (by decide : ¬2∣c) rd
  have rS := residual rp r2 rr (rd.trans cn)
  rcases sets with h|h
  · rw [h] at rS
    simp only [Finset.mem_insert,Finset.mem_singleton] at rS
    rcases rS with rfl|rfl
    · exact (by decide : ¬5∣c) rd
    · exact (by decide : ¬174763∣c) rd
  · rw [h] at rS
    simp only [Finset.mem_insert,Finset.mem_singleton] at rS
    rcases rS with rfl|rfl
    · exact (by decide : ¬5∣c) rd
    · exact (by decide : ¬43691∣c) rd
end IndexSquare

/- # Two repeated odd primes cannot support the binary shell at index 343
The two larger binary divisors were located by FactorDB. The Lucas tests and
all divisibilities below are checked independently in the Lean kernel. -/
namespace SevenShell
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_two_mul_of_src)

private theorem prime4363953127297 : Nat.Prime 4363953127297 := by
  refine lucas_primality 4363953127297 (5 : ZMod 4363953127297) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 4363953127297 - 1 = 2^7*3^1*7^2*127^1*337^1*5419^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 127)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 337)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5419)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime2513690593 : Nat.Prime 2513690593 := by
  refine lucas_primality 2513690593 (5 : ZMod 2513690593) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2513690593 - 1 = 2^5*3^1*7^3*97^1*787^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 97)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 787)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide


private theorem seed {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n % 2 = 1)
    (hd : d ∣ padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2) (hpow : p ∣ 2^d+1) : p∣n := by
  obtain ⟨k,hk⟩ := hd
  have ho : Odd k := Nat.odd_iff.mpr (by
    rw [hk,Nat.mul_mod] at ha
    have : k%2=0 ∨ k%2=1 := by omega
    rcases this with h | h
    · simp [h] at ha
    · exact h)
  have lift := Odd.nat_add_dvd_pow_add_pow (2^d) 1 ho
  rw [one_pow,←pow_mul,←hk] at lift
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hn, hn.2.ne'⟩
  exact (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo
    (by rw [fact2_eq,add_comm]; exact hpow.trans lift))

private theorem simpleSucc {n p t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hp : p.Prime) (hp2 : p≠2) (hpn : p∣n)
    (hs : p∉S) (ht : Nat.Coprime t 2) (hd : t∣p+1) : t∣n := by
  have hmem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
  have hpos := fact_pos hmem
  have hlt : ¬2 ≤ n.factorization p := fun h => hs ((hS p).mpr
    ⟨hp,hp2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  apply ht.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hmem ?_)
  rwa [show n.factorization p=1 by omega,pow_one,add_comm]

private theorem full {S : Finset ℕ} (hc : S.card = 2) {x y : ℕ} (hx : x∈S) (hy : y∈S)
    (hn : x≠y) : S=({x,y} : Finset ℕ) := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using And.intro hx hy
  · rw [hc,Finset.card_pair hn]

/-- The first two seven-power shells determine both repeated primes. -/
theorem fortyNine {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2)
    (ha : padicValNat 2 n %2=1)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) (hd : 49∣padicValNat 2 n) :
    S=({43,4363953127297} : Finset ℕ) ∨ S=({11,4363953127297} : Finset ℕ) := by
  have residual {q : ℕ} (hq : q.Prime) (hq2 : q≠2) (hq3 : q≠3) (hm : q%3≠1) (hd : q∣n) : q∈S := by
    by_contra h; exact hm (hr q (Nat.mem_primeFactors.mpr ⟨hq,hd,hn.2.ne'⟩) hq2 hq3 h)
  have q43 := seed (p:=43) hn ha ((by decide : 7∣49).trans hd) (by norm_num) (by decide) (by decide)
  have qR := seed (p:=4363953127297) hn ha hd prime4363953127297 (by decide) (by decide)
  have one : 43∈S ∨ 11∈S := or_iff_not_imp_left.mpr (fun hs => residual (by norm_num) (by decide) (by decide)
    (by decide) (simpleSucc hn hS (by norm_num : Nat.Prime 43) (by decide) q43 hs (by decide) (by decide)))
  have zs : 4363953127297∈S := by
    by_contra hR
    have step := fun {t : ℕ} => simpleSucc (t:=t) hn hS prime4363953127297 (by decide) qR hR
    have h19 := (hS 19).mpr ⟨by norm_num,by decide,step (by decide) (by decide)⟩
    have h829 : 829∣n := step (by decide) (by decide)
    have h829s : 829∉S := by
      rcases one with h | h
      · rw [full hc h h19 (by decide)]; decide
      · rw [full hc h h19 (by decide)]; decide
    have h5 : 5∈S := residual (by norm_num) (by decide) (by decide) (by decide)
      (simpleSucc hn hS (by norm_num : Nat.Prime 829) (by decide) h829 h829s (by decide) (by decide))
    rcases one with h | h
    · rw [full hc h h19 (by decide)] at h5; norm_num at h5
    · rw [full hc h h19 (by decide)] at h5; norm_num at h5
  exact one.imp (fun h => full hc h zs (by decide)) (fun h => full hc h zs (by decide))

/-- If there are two repeated odd primes and every simple odd prime other
than 3 is one modulo three, the binary exponent avoids all multiples of 343. -/
theorem no343 {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2)
    (ha : padicValNat 2 n %2=1)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) : ¬343∣padicValNat 2 n := by
  intro hd
  have sets := fortyNine hn hS hc ha hr ((by decide : 49∣343).trans hd)
  have q := seed (p:=2513690593) hn ha hd prime2513690593 (by decide) (by decide +kernel)
  have nq : 2513690593∉S := by rcases sets with h|h <;> rw [h] <;> decide
  have df : 29∣n := simpleSucc hn hS prime2513690593 (by decide) q nq (by decide) (by decide)
  have nf : 29∉S := by rcases sets with h|h <;> rw [h] <;> decide
  have eq := hr 29 (Nat.mem_primeFactors.mpr ⟨by norm_num,df,hn.2.ne'⟩) (by decide) (by decide) nf
  omega
end SevenShell

namespace BinaryIndex

theorem small_prime_squares {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (h5 : 5∈S)
    (ha : padicValNat 2 n %2=1)
    (hi : ∀ p : ℕ, p.Prime → p∣padicValNat 2 n → p%3=1)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    {p : ℕ} (hp : p.Prime) (hle : p≤100) : ¬p^2∣padicValNat 2 n := by
  intro h
  have hd : p∣padicValNat 2 n := (dvd_pow_self p (by decide : 2 ≠ 0)).trans h
  have hh : ∀ q : Fin 101, Nat.Prime (q:ℕ) → (q:ℕ)%3=1 → (q:ℕ)=7 ∨ (q:ℕ)=13 ∨ (q:ℕ)=19 ∨ (q:ℕ)=31 ∨ (q:ℕ)=37 ∨ (q:ℕ)=43 ∨ (q:ℕ)=61 ∨ (q:ℕ)=67 ∨ (q:ℕ)=73 ∨ (q:ℕ)=79 ∨ (q:ℕ)=97 := by decide +kernel
  have hh' := hh ⟨p,by omega⟩ hp (hi p hp hd)
  change p=7 ∨ p=13 ∨ p=19 ∨ p=31 ∨ p=37 ∨ p=43 ∨ p=61 ∨ p=67 ∨ p=73 ∨ p=79 ∨ p=97 at hh'
  rcases hh' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases SevenShell.fortyNine hn hS hc ha hr h with hpair | hpair <;> rw [hpair] at h5 <;> norm_num at h5
  · exact BinaryPairs.excluded hn ha hc h5 hr 169 (by decide) h
  · exact IndexSquare.no361 hn hS hc h5 ha hr h
  · exact BinaryPairs.excluded hn ha hc h5 hr 961 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 1369 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 1849 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 3721 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 4489 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 5329 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 6241 (by decide) h
  · exact BinaryPairs.excluded hn ha hc h5 hr 97 (by decide) hd

/-- Under the repeated-five hypothesis, every 100-smooth index divides a fixed squarefree integer. -/
theorem smooth_dvd {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (h5 : 5∈S)
    (ha : padicValNat 2 n %2=1)
    (hi : ∀ p : ℕ, p.Prime → p∣padicValNat 2 n → p%3=1)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hsmooth : ∀ p : ℕ, p.Prime → p∣padicValNat 2 n → p≤100) :
    padicValNat 2 n ∣ 2009932422331561 := by
  let a := padicValNat 2 n
  have ha0 : a ≠ 0 := by dsimp [a]; omega
  have h97 := BinaryPairs.excluded hn ha hc h5 hr 97 (by decide)
  apply (Nat.factorization_le_iff_dvd ha0 (by decide : (2009932422331561:ℕ) ≠ 0)).mp
  intro p
  by_cases hd : p∣a
  · by_cases hp : p.Prime
    · have hl := hsmooth p hp hd
      have hsmall := small_prime_squares hn hS hc h5 ha hi hr hp hl
      have hu : a.factorization p < 2 := lt_of_not_ge (fun hh => hsmall ((hp.pow_dvd_iff_le_factorization ha0).mpr hh))
      have ht : ∀ q : Fin 101, Nat.Prime (q:ℕ) → (q:ℕ)%3=1 → (q:ℕ)≠97 → (q:ℕ)∣2009932422331561 := by decide +kernel
      have hpm := ht ⟨p,by omega⟩ hp (hi p hp hd) (by change p≠97; rintro rfl; exact h97 hd)
      have hm : p^1∣2009932422331561 := by simpa only [pow_one] using hpm
      exact (Nat.le_of_lt_succ hu).trans ((hp.pow_dvd_iff_le_factorization (by decide)).mp hm)
    · exact (Nat.factorization_eq_zero_of_not_prime a hp).le.trans (Nat.zero_le _)
  · exact (Nat.factorization_eq_zero_of_not_dvd hd).le.trans (Nat.zero_le _)

end BinaryIndex

/- # The dyadic valuation of the exponent at 5, with two repeated odd primes
Most levels have two coprime odd divisors of 5^(2^k)+1 congruent to 2 modulo 3.
At three further levels a pair of short prime successor chains gives a collision.
FactorDB supplied candidate factors. All primality and divisibility certificates
are checked in the Lean kernel. -/
namespace FiveShell
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact_pos dvd_two_mul_of_src cop2)

private theorem prime668867 : Nat.Prime 668867 := by
  refine lucas_primality 668867 (2 : ZMod 668867) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 668867 - 1 = 2^1*11^1*30403^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 11)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 30403)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime8375593 : Nat.Prime 8375593 := by
  refine lucas_primality 8375593 (10 : ZMod 8375593) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 8375593 - 1 = 2^3*3^1*163^1*2141^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 163)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2141)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime29423041 : Nat.Prime 29423041 := by
  refine lucas_primality 29423041 (11 : ZMod 29423041) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 29423041 - 1 = 2^6*3^1*5^1*30649^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 30649)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime39714817 : Nat.Prime 39714817 := by
  refine lucas_primality 39714817 (11 : ZMod 39714817) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 39714817 - 1 = 2^17*3^1*101^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 101)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime151836701 : Nat.Prime 151836701 := by
  refine lucas_primality 151836701 (2 : ZMod 151836701) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 151836701 - 1 = 2^2*5^2*239^1*6353^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 239)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6353)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime502535581 : Nat.Prime 502535581 := by
  refine lucas_primality 502535581 (2 : ZMod 502535581) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 502535581 - 1 = 2^2*3^1*5^1*8375593^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime8375593).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime302701111787 : Nat.Prime 302701111787 := by
  refine lucas_primality 302701111787 (2 : ZMod 302701111787) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 302701111787 - 1 = 2^1*41^1*5519^1*668867^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5519)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime668867).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime3666499598977 : Nat.Prime 3666499598977 := by
  refine lucas_primality 3666499598977 (7 : ZMod 3666499598977) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3666499598977 - 1 = 2^7*3^1*19^1*502535581^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 19)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime502535581).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime1941704738098513 : Nat.Prime 1941704738098513 := by
  refine lucas_primality 1941704738098513 (7 : ZMod 1941704738098513) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 1941704738098513 - 1 = 2^4*3^1*263^1*1013^1*151836701^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 263)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1013)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime151836701).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime354004455607901970620743681 : Nat.Prime 354004455607901970620743681 := by
  refine lucas_primality 354004455607901970620743681 (26 : ZMod 354004455607901970620743681) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 354004455607901970620743681 - 1 = 2^19*3^1*5^1*7^1*271^1*277^1*283^1*302701111787^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h | h | h | h | h | h | h | h
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 271)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 277)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 283)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have e := (Nat.prime_dvd_prime_iff_eq hr prime302701111787).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide


private theorem iterPow (k : ℕ) : (fun r : ℕ => r*r)^[k] 5 = 5^(2^k) := by
  induction k with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply',ih,pow_succ (2:ℕ),pow_mul,pow_two]

private theorem blocks {k : ℕ} (hk : k ∈ ({3,5,7,8,9,10,11,12,13,14,15} : Finset ℕ)) :
    ∃ b c : ℕ, b%6=5 ∧ c%6=5 ∧ 2*b*c=5^(2^k)+1 ∧ Nat.Coprime b c := by
  rw [←iterPow]
  simp only [Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨17, ((fun r : ℕ => r*r)^[3] 5+1)/(2*17), by decide +kernel⟩
  · exact ⟨641, ((fun r : ℕ => r*r)^[5] 5+1)/(2*641), by decide +kernel⟩
  · exact ⟨257, ((fun r : ℕ => r*r)^[7] 5+1)/(2*257), by decide +kernel⟩
  · exact ⟨4563566430220614493697, ((fun r : ℕ => r*r)^[8] 5+1)/(2*4563566430220614493697), by decide +kernel⟩
  · exact ⟨19457, ((fun r : ℕ => r*r)^[9] 5+1)/(2*19457), by decide +kernel⟩
  · exact ⟨222098200322834700098885633, ((fun r : ℕ => r*r)^[10] 5+1)/(2*222098200322834700098885633), by decide +kernel⟩
  · exact ⟨1503233, ((fun r : ℕ => r*r)^[11] 5+1)/(2*1503233), by decide +kernel⟩
  · exact ⟨125960554963956072449, ((fun r : ℕ => r*r)^[12] 5+1)/(2*125960554963956072449), by decide +kernel⟩
  · exact ⟨163841, ((fun r : ℕ => r*r)^[13] 5+1)/(2*163841), by decide +kernel⟩
  · exact ⟨1367005311397627489855671697409, ((fun r : ℕ => r*r)^[14] 5+1)/(2*1367005311397627489855671697409), by decide +kernel⟩
  · exact ⟨65537, ((fun r : ℕ => r*r)^[15] 5+1)/(2*65537), by decide +kernel⟩

/-- The exponent at 5 is twice or four times an odd number, or divisible by 2^17. -/
theorem excluded {n k u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (h5 : 5∈S)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hu : Odd u) (he : n.factorization 5 = 2^k*u) (hk : 3≤k) (h16 : k≤16) : False := by
  obtain ⟨y,hy⟩ := Finset.card_eq_one.mp (show (S.erase 5).card=1 by
    rw [Finset.card_erase_of_mem h5,hc])
  have hyS : y∈S := (Finset.mem_erase.mp (show y∈S.erase 5 by rw [hy]; simp)).2
  have same {p : ℕ} (hp : p∈S) (h5p : p≠5) : p=y := by
    have hem := Finset.mem_erase.mpr ⟨h5p,hp⟩
    simpa only [hy,Finset.mem_singleton] using hem
  have pf5 := Nat.mem_primeFactors.mpr ⟨Nat.prime_five,
    (dvd_pow_self 5 (by decide : 2≠0)).trans ((hS 5).mp h5).2.2,hn.2.ne'⟩
  have lift : 5^(2^k)+1 ∣ 1+5^n.factorization 5 := by
    rw [he,pow_mul,add_comm 1]; simpa only [one_pow] using
      hu.nat_add_dvd_pow_add_pow (5^(2^k)) 1
  have root {q : ℕ} (hp : q.Prime) (h2 : q≠2) (hd : q∣5^(2^k)+1) : q∣n :=
    (cop2 hp h2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn pf5 (hd.trans lift))
  have bad {q : ℕ} (hp : q.Prime) (h2 : q≠2) (h5q : q≠5) (hm : q%3=2) (hd : q∣n) : y=q := by
    have h3 : q≠3 := by omega
    have hf := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
    apply Eq.symm; apply same _ h5q
    by_contra hh; have := hr q hf h2 h3 hh; omega
  have step {p q : ℕ} (hp : p.Prime) (h2 : p≠2) (h5p : p≠5) (hy : y≠p) (hd : p∣n)
      (hq : Nat.Coprime q 2) (hqp : q∣p+1) : q∣n := by
    have hf := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
    have h0 := fact_pos hf
    have hlt : ¬2 ≤ n.factorization p := fun h => hy (same
      ((hS p).mpr ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩) h5p).symm
    apply hq.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hf ?_)
    rwa [show n.factorization p=1 by omega,pow_one,add_comm]
  have near {p q : ℕ} (hp : p.Prime) (h2 : p≠2) (h5p : p≠5) (hd : p∣n)
      (hq : q.Prime) (hq2 : q≠2) (hq5 : q≠5) (hm : q%3=2) (hqp : q∣p+1) : y=p ∨ y=q :=
    or_iff_not_imp_left.mpr (fun h => bad hq hq2 hq5 hm (step hp h2 h5p h hd (cop2 hq hq2) hqp))
  by_cases k4 : k=4
  · subst k
    have d := root (by norm_num : Nat.Prime 2593) (by decide) (by decide)
    have e := root prime29423041 (by decide) (by decide)
    have h11 := near prime29423041 (by decide) (by decide) e (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide)
    have hy : y≠2593 := by clear * - h11; omega
    have f := step (q:=1297) (by norm_num : Nat.Prime 2593) (by decide) (by decide) hy d (by decide) (by decide)
    have l := near (by norm_num : Nat.Prime 1297) (by decide) (by decide) f (by norm_num : Nat.Prime 59)
      (by decide) (by decide) (by decide) (by decide)
    have m := near (by norm_num : Nat.Prime 1297) (by decide) (by decide) f (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide)
    clear * - h11 l m
    omega
  by_cases k6 : k=6
  · subst k
    have d := root (by norm_num : Nat.Prime 769) (by decide) (by decide)
    have e := root prime3666499598977 (by decide) (by decide)
    have l := near (by norm_num : Nat.Prime 769) (by decide) (by decide) d (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide)
    have m := near prime3666499598977 (by decide) (by decide) e (by norm_num : Nat.Prime 113)
      (by decide) (by decide) (by decide) (by decide)
    clear * - l m
    omega
  by_cases k16 : k=16
  · subst k
    have dp (p : ℕ) (hp : p.Prime) (h2 : p≠2)
        (div : p ∣ (fun r : ℕ => r*r)^[16] 5 + 1) : p∣n := root hp h2 (by rwa [iterPow] at div)
    have d := dp _ prime39714817 (by decide) (by decide +kernel)
    have e := dp _ prime354004455607901970620743681 (by decide) (by decide +kernel)
    have l := near prime39714817 (by decide) (by decide) d (by norm_num : Nat.Prime 11)
      (by decide) (by decide) (by decide) (by decide)
    have m := near prime39714817 (by decide) (by decide) d (by norm_num : Nat.Prime 138863)
      (by decide) (by decide) (by decide) (by decide)
    have f := step (q:=1941704738098513) prime354004455607901970620743681 (by decide) (by decide)
      (by clear * - l m; omega) e (by decide) (by decide)
    have mm := near prime1941704738098513 (by decide) (by decide) f (by norm_num : Nat.Prime 23)
      (by decide) (by decide) (by decide) (by decide)
    clear * - l m mm
    omega
  have low : ∀ i : Fin 17, (3 : ℕ) ≤ i.val → i.val ≠ 4 → i.val ≠ 6 → i.val ≠ 16 →
      i.val ∈ ({3,5,7,8,9,10,11,12,13,14,15} : Finset ℕ) := by decide +kernel
  obtain ⟨b,c,hb,hc',heq,co⟩ := blocks (k:=k) (low ⟨k,Nat.lt_succ_of_le h16⟩ hk k4 k6 k16)
  have oddBlock {d : ℕ} (hd : d%6=5) (dd : d∣5^(2^k)+1) : y∣d := by
    obtain ⟨q,hq,hqd,h3⟩ := exists_prime_mod3 d (by omega)
    have h2 : q≠2 := by rintro rfl; omega
    have h5q : q≠5 := by
      rintro rfl
      have hpow : 5∣5^(2^k) := dvd_pow_self _ (by positivity)
      have : 5∣1 := (Nat.dvd_add_right hpow).mp (hqd.trans dd)
      omega
    exact (bad hq h2 h5q h3 (root hq h2 (hqd.trans dd))).symm ▸ hqd
  have hby := oddBlock hb (heq ▸ (dvd_mul_of_dvd_left (dvd_mul_left b 2) c))
  have hcy := oddBlock hc' (heq ▸ dvd_mul_left c (2*b))
  exact ((hS y).mp hyS).1.not_dvd_one (co.gcd_eq_one ▸ Nat.dvd_gcd hby hcy)

/-- The three surviving divisibility classes for the exponent at 5. -/
theorem remaining {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (hc : S.card=2) (h5 : 5∈S)
    (hr : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (heven : Even (n.factorization 5)) :
    n.factorization 5 % 4 = 2 ∨ n.factorization 5 % 8 = 4 ∨ 131072∣n.factorization 5 := by
  let e := n.factorization 5
  let k := padicValNat 2 e
  let u := Nat.divMaxPow e 2
  have he0 : e≠0 := (Nat.prime_five.factorization_pos_of_dvd hn.2.ne'
    ((dvd_pow_self 5 (by decide : 2≠0)).trans ((hS 5).mp h5).2.2)).ne'
  have he : e=2^k*u := (Nat.pow_padicValNat_mul_divMaxPow 2 e).symm
  have hu : Odd u := Nat.not_even_iff_odd.mp (fun h =>
    Nat.not_dvd_divMaxPow (by decide : 1<2) he0 (even_iff_two_dvd.mp h))
  have kd : k≠0 := by
    intro h
    have eu : e=u := by simpa only [h,pow_zero,one_mul] using he
    exact (Nat.not_even_iff_odd.mpr hu) (eu ▸ (show Even e from heven))
  by_cases high : 17≤k
  · right; right
    change 2^17∣e
    rw [he]
    exact (pow_dvd_pow _ high).trans (dvd_mul_right ..)
  have low : k≤2 := by
    by_contra h
    exact excluded hn hS hc h5 hr hu he (by omega) (by omega)
  change e%4=2 ∨ e%8=4 ∨ 131072∣e
  have odd := Nat.odd_iff.mp hu
  have h : k=1 ∨ k=2 := by omega
  rcases h with h | h
  · rw [he,h]; left; omega
  · rw [he,h]; right; left; omega
end FiveShell

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1

/-- The bound when the exponent of five is twice an odd number. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 4 = 2 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    padicValNat 2 n ≤ A

/-- The bound when the exponent of five is four times an odd number. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → n.factorization 5 % 8 = 4 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    padicValNat 2 n ≤ A

/-- The bound when the exponent of five is divisible by two to the seventeenth power. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    S.card = 2 → 5 ∈ S → 131072 ∣ n.factorization 5 →
    n.factorization 3 = 1 → padicValNat 2 n % 6 = 1 →
    (∀ p : ℕ, p.Prime → p ∣ padicValNat 2 n → p % 3 = 1) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ S → p % 3 = 1) →
    (∀ z ∈ S, z % 3 = 2 → Even (n.factorization z)) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    (∀ p : ℕ, p.Prime → p ≤ 100 → ¬ p ^ 2 ∣ padicValNat 2 n) →
    (∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2.H1 := by
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩ ⟨A₃,h₃⟩
  refine ⟨max 2009932422331561 (max A₁ (max A₂ A₃)), ?_⟩
  intro n hn S hS hc _ _ h3 ha hi hr heven hsrc
  have hconst : 2009932422331561 ≤ max 2009932422331561 (max A₁ (max A₂ A₃)) := le_max_left _ _
  by_cases hlow : padicValNat 2 n < 13
  · exact (by omega : padicValNat 2 n ≤ 2009932422331561).trans hconst
  have h5 : 5 ∈ S := SixteenKernel.five_repeated hn hS hc h3 hr (by omega)
  have ha2 : padicValNat 2 n % 2 = 1 := by omega
  have hsq : ∀ p : ℕ, p.Prime → p ≤ 100 → ¬p^2 ∣ padicValNat 2 n :=
    fun _ hp hl => BinaryIndex.small_prime_squares hn hS hc h5 ha2 hi hr hp hl
  by_cases hlarge : ∃ p : ℕ, p.Prime ∧ p ∣ padicValNat 2 n ∧ 100 < p
  · rcases FiveShell.remaining hn hS hc h5 hr (heven 5 h5 (by decide)) with h | h | h
    · have hb := h₁ n hn S hS hc h5 h h3 ha hi hr heven hsrc hsq hlarge
      exact hb.trans ((le_max_left _ _).trans (le_max_right _ _))
    · have hb := h₂ n hn S hS hc h5 h h3 ha hi hr heven hsrc hsq hlarge
      exact hb.trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
    · have hb := h₃ n hn S hS hc h5 h h3 ha hi hr heven hsrc hsq hlarge
      exact hb.trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  · have hsmooth := BinaryIndex.smooth_dvd hn hS hc h5 ha2 hi hr (fun p hp hd =>
      Nat.le_of_not_gt (fun hg => hlarge ⟨p,hp,hd,hg⟩))
    exact (Nat.le_of_dvd (by decide) hsmooth).trans hconst

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H1_R1
