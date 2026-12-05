import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2

/-!
# A single exceptional prime in the binary exponent of a unitary perfect number

We count prime indices equal to two modulo three with their full multiplicities.
Once five is repeated, the binary exponent factors as a single exceptional index
times a complementary index supported at primes one modulo three. The two binary
factors are coprime, and a simple odd prime must supply the exceptional repeated
base to odd order. The remaining bounds distinguish the possible small indices.

The repeated-five estimate is reused from the companion reduction in PR #51490, building on #6451.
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

theorem truncated_leaf {S D H : Finset ℕ} {X B : ℕ} (hX : 4 ≤ X) (hB : 5 ≤ B)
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

namespace TwentyFour
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen kernel_balance one_add_le_B)

/-- Specialization of the smooth-tail certificate of #51490 to an explicitly weighted
repeated product and externally identified occupied simple factors. -/
theorem upper {a K K' X B : ℕ} {S P C D : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (res : ∀ p∈P, p=3 ∨ p%3=1)
    (sp : ∀ z∈S, z.Prime) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈S) (hk : 0<K)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*∏ p∈P,p)
    (ha : 13≤a) {F T : ℚ} (hF : (K':ℚ)/K ≤ F)
    (hX : 4≤X) (hB : 5≤B)
    (hd : ∀ u ∈ D, u ≠ 0 ∧ ∀ r : ℕ, r.Prime → r ∣ u → r ∈ S)
    (hmin : ∀ u : ℕ, u ≠ 0 → (∀ r : ℕ, r.Prime → r ∣ u → r ∈ S) → u ∉ D → B ≤ u)
    (hC : ∀ q : ℕ, q.Prime → q ≠ 2 → (q = 3 ∨ q % 3 = 1) → q ≤ X →
      (q+1)/2^(q+1).factorization 2 ∈ D → q ∈ C)
    (β : ℕ → ℚ) (hC1 : ∀ q∈C, 1≤β q)
    (hb : ∀p∈P, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀ p∈P, ∀ c∈P, c∣p+1 → β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) →
      (1+1/(c:ℚ))*β p≤β c)
    (hT : (D.card : ℚ)*(8/(3*((X : ℚ)+2)-8)) +
      (4/3*(3*(B : ℚ)/(3*(B : ℚ)-4)))*
      (∏ z ∈ S, ((z : ℚ)/((z : ℚ)-1)) - ∑ u ∈ D, 1/(u : ℚ)) ≤ T)
    (hT1 : T<1)
    (gap : (1+1/(2:ℚ)^13)*F*(∏ q∈C, β q)/(1-T)<2) : False := by
  classical
  obtain ⟨L,hLP,hL,hin⟩ := master_gen hP hK hk E β hb (fun p hp c hc hd _ he => step p hp c hc hd he)
  have h1D : 1 ∈ D := by
    by_contra hh
    have := hmin 1 (by decide) (fun r hr hd => (hr.not_dvd_one hd).elim) hh
    omega
  let H := L.filter (fun q => q ∉ C)
  have hHH {q} (hq : q ∈ H) := Finset.mem_filter.mp hq
  have htr := SixteenKernel.truncated_leaf (S := S) (H := H) hX hB sp hd hmin (fun q hq => by
    obtain ⟨hql,hqc⟩ := hHH hq
    have hqp := hLP hql
    have hpp := hP q hqp
    have hmod := res q hqp
    have hq3 : q ≠ 3 := by
      rintro rfl
      exact hqc (hC 3 hpp.1 hpp.2 (Or.inl rfl) (by omega) (by
        rw [show (3:ℕ)+1=2^2 by decide, Nat.factorization_pow_self Nat.prime_two]; exact h1D))
    have hmod' := hmod.resolve_left hq3
    obtain ⟨j,hj⟩ := hpp.1.odd_of_ne_two hpp.2
    refine ⟨by omega, by omega, hL q hql, fun hu => ?_⟩
    by_contra! hsmall
    exact hqc (hC q hpp.1 hpp.2 hmod hsmall hu)) hT hT1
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
  have hbinary := one_div_le_one_div_of_le (by positivity : (0:ℚ) < 2^13)
    (pow_le_pow_right₀ (by norm_num : (1:ℚ) ≤ 2) ha)
  have coeff := mul_le_mul (show (1:ℚ)+1/2^a≤1+1/2^13 by linarith) hF (by positivity) (by positivity)
  have h' := hfull.trans (mul_le_mul_of_nonneg_right coeff (mul_nonneg hc0 (by positivity : 0 ≤ (1:ℚ)/(1-T))))
  exact (not_le.mpr gap) (by simpa only [div_eq_mul_inv, one_mul, mul_assoc] using h')

set_option maxHeartbeats 9000000 in
set_option maxRecDepth 16000 in
theorem exclude_large {a K K' y : ℕ} {P : Finset ℕ} (hy : y.Prime) (big : 257≤y)
    (hP : ∀ p∈P, p.Prime ∧ p≠2) (res : ∀ p∈P, p=3 ∨ p%3=1)
    (hK : ∀ c : ℕ, c.Prime → c ∣ K → c∈({5,y} : Finset ℕ)) (hk : 0<K)
    (E : (2^a+1)*K'*(∏ p∈P, (p+1))=2^(a+1)*K*∏ p∈P,p)
    (ha : 13≤a) (hF : (K':ℚ)/K ≤ (1+1/(5:ℚ)^6)*(1+1/(257:ℚ)^2))
    (h13 : ∀p∈P, ¬13∣p+1) (h7 : ∀p∈P, 7∣p+1 → p=13) : False := by
  let C := ({3,7,19,31,79,127,199,499,1249,1279,1999,4999,5119,8191,12799,20479,31249,49999,51199,79999,81919,131071} : Finset ℕ)
  let D := ({1,5,25,125,625,3125,15625,78125,390625} : Finset ℕ)
  let A := ({3,7,13,19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1993,1999} : Finset ℕ)
  let G := ({19,31,37,61,73,79,127,157,199,313,397,487,499,997,1249,1993,1999} : Finset ℕ)
  let T : ℚ := 115714954306083 / 17257423300000000
  let β (p:ℕ) : ℚ := if p∈A then if p=3 then 4 / 3 else if p=7 then 1230769231 / 1000000000 else if p=13 then 14 / 13 else if p=19 then 274348423 / 250000000 else if p=31 then 262887657 / 250000000 else if p=37 then 1042524007 / 1000000000 else if p=61 then 101868967 / 100000000 else if p=73 then 253772291 / 250000000 else if p=79 then 1023181457 / 1000000000 else if p=127 then 1008668243 / 1000000000 else if p=157 then 126298961 / 125000000 else if p=199 then 1007715321 / 1000000000 else if p=313 then 1003996803 / 1000000000 else if p=397 then 125334593 / 125000000 else if p=487 then 1002259191 / 1000000000 else if p=499 then 250894799 / 250000000 else if p=997 then 1001572037 / 1000000000 else if p=1249 then 125110097 / 125000000 else if p=1993 then 1000568457 / 1000000000 else if p=1999 then 1000625391 / 1000000000 else 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  let N (p:ℕ) : ℕ := if p=19 then 49 else if p=31 then 109 else if p=37 then 134 else if p=61 then 887 else if p=73 then 1459 else if p=79 then 194 else if p=127 then 2539 else if p=157 then 502 else if p=199 then 749 else if p=313 then 2503 else if p=397 then 12703 else if p=487 then 9739 else if p=499 then 1274 else if p=997 then 3520 else if p=1249 then 24979 else if p=1993 then 30001 else if p=1999 then 15991 else 2
  have hsp (r) (hr : r∈({5,y}:Finset ℕ)) : r.Prime := by
    rcases Finset.mem_insert.mp hr with rfl|h
    · decide
    · simpa only [Finset.mem_singleton.mp h] using hy
  have hD (u) (hu : u∈D) : u≠0 ∧ ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ) := by
    have f : ∀u∈D, ∃j:Fin 9, u=5^j.val := by decide +kernel
    obtain ⟨j,rfl⟩ := f u hu
    exact ⟨by positivity,fun r hr hd => Finset.mem_insert.mpr (Or.inl
      ((Nat.prime_dvd_prime_iff_eq hr (by decide)).mp (hr.dvd_of_dvd_pow hd)))⟩
  have hmin (u) (h0 : u≠0) (hfac : ∀r : ℕ, r.Prime → r∣u → r∈({5,y}:Finset ℕ)) (notD:u∉D) : 257≤u := by
    by_contra! sm
    let j := u.factorization 5
    let v := u/5^j
    have ve : 5^j*v=u := Nat.ordProj_mul_ordCompl_eq_self u 5
    have one : v=1 := by
      by_contra h
      have rp := Nat.minFac_prime h
      have rd := Nat.minFac_dvd v
      have un := rd.trans (Nat.ordCompl_dvd u 5)
      have n5 : v.minFac≠5 := by
        intro eq
        rw [eq] at rd
        exact Nat.not_dvd_ordCompl (by decide : Nat.Prime 5) h0 rd
      have yn := Finset.mem_singleton.mp ((Finset.mem_insert.mp (hfac _ rp un)).resolve_left n5)
      rw [yn] at un
      have := Nat.le_of_dvd (by omega : 0<u) un
      omega
    rw [one,mul_one] at ve
    have jl : j<4 := by
      by_contra! h
      have i := Nat.pow_le_pow_right (by decide : 0<5) h
      change 625≤5^j at i
      omega
    have tab : ∀i:Fin 4, 5^i.val∈D := by decide +kernel
    exact notD (ve ▸ tab ⟨j,jl⟩)
  have hC (q) (qp:q.Prime) (_ : q≠2) (qr : q=3 ∨ q%3=1) (qX:q≤150000)
      (od:(q+1)/2^(q+1).factorization 2 ∈ D) : q∈C := by
    let k := (q+1).factorization 2
    let u := (q+1)/2^k
    have eq : 2^k*u=q+1 := Nat.ordProj_mul_ordCompl_eq_self (q+1) 2
    have pos : 0<u := Nat.ordCompl_pos 2 (by omega : q+1≠0)
    have hk : k<18 := by
      by_contra! h
      have i := Nat.pow_le_pow_right (by decide : 0<2) h
      have t : 2^k≤2^k*u := Nat.le_mul_of_pos_right _ pos
      change 262144 ≤ 2^k at i
      omega
    let V := ({2,7,11,17,19,23,29,31} : Finset ℕ)
    have tab : ∀k:Fin 18, ∀u∈D, let p:=2^k.val*u-1
        150000<p ∨ (p≠3 ∧ p%3≠1) ∨ p∈C ∨ p<2 ∨ ∃v∈V, 2≤v ∧ v<p ∧ v∣p := by decide +kernel
    have g := tab ⟨k,hk⟩ u od
    change 150000<2^k*u-1 ∨ _ at g
    rw [eq, Nat.add_sub_cancel] at g
    rcases g with h|h|h|h|⟨v,_,lo,hi,hd⟩
    · omega
    · exact (h.1 (qr.resolve_right h.2)).elim
    · exact h
    · have := qp.two_le; omega
    · exact (Nat.not_prime_of_dvd_of_lt hd lo hi qp).elim
  have fb (p) (h:p∉A) : β p = ((p:ℚ)+1)/((p:ℚ)-1) := by simp only [β,if_neg h]
  have baseT : ∀p∈A, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by decide +kernel
  have hb (p) (hp:p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h:p∈A
    · exact baseT p h
    · rw [fb p h]; exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have far : ∀ c∈G, 0<c ∧ 2≤N c ∧ (1+1/(c:ℚ))*(((N c:ℕ):ℚ)+1)/(((N c:ℕ):ℚ)-1)≤β c := by decide +kernel
  let Vnear := ({2,5,7,11,13,17,97,107} : Finset ℕ)
  have near : ∀c∈G, ∀j:Fin ((N c+1)/c+1), let p:=c*j.val-1
      (p≠3 ∧ p%3≠1) ∨ (7∣p+1 ∧ p≠13) ∨ 13∣p+1 ∨ (∃v∈Vnear, 2≤v ∧ v<p ∧ v∣p) ∨ (1+1/(c:ℚ))*β p≤β c := by
    intro c hc
    simp only [G,Finset.mem_insert,Finset.mem_singleton] at hc
    rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  have step (p) (hp:p∈P) (c) (_:c∈P) (hd:c∣p+1) (ne:β c≠((c:ℚ)+1)/((c:ℚ)-1)) :
      (1+1/(c:ℚ))*β p≤β c := by
    have cA:c∈A := by by_contra h; exact ne (fb c h)
    have cases : ∀c∈A, c=3 ∨ c=7 ∨ c=13 ∨ c∈G := by decide +kernel
    rcases cases c cA with rfl|rfl|rfl|hc
    · rcases res p hp with rfl|r <;> omega
    · have h := h7 p hp hd; subst p; decide +kernel
    · exact (h13 p hp hd).elim
    by_cases large : N c ≤ p
    · have le := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.B_anti (far c hc).2.1 large
      exact (mul_le_mul_of_nonneg_left ((hb p hp).2.trans le) (by positivity : (0:ℚ)≤1+1/(c:ℚ))).trans
        (by simpa only [mul_div_assoc] using (far c hc).2.2)
    obtain ⟨j,hj⟩ := hd
    have jb : j≤(N c+1)/c := (Nat.le_div_iff_mul_le (far c hc).1).mpr
      (by rw [Nat.mul_comm,←hj]; omega)
    have g := near c hc ⟨j,by omega⟩
    change (c*j-1≠3 ∧ _) ∨ _ at g
    rw [←hj, Nat.add_sub_cancel] at g
    rcases g with h|⟨d,no⟩|d|⟨v,_,lo,hi,vd⟩|le
    · exact (h.2 ((res p hp).resolve_left h.1)).elim
    · exact (no (h7 p hp d)).elim
    · exact (h13 p hp d).elim
    · exact (Nat.not_prime_of_dvd_of_lt vd lo hi (hP p hp).1).elim
    · exact le
  apply upper hP res hsp hK hk E ha hF (X:=150000) (by decide) (B:=257) (by decide) hD hmin hC β (by decide +kernel) hb step (T:=T)
  · have yne : (5:ℕ)≠y := by omega
    rw [Finset.prod_pair yne]
    have yQ : (257:ℚ)≤y := by exact_mod_cast big
    have rat : (y:ℚ)/(y-1)≤257/256 := by
      rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
    have best : (D.card:ℚ)*(8/(3*((150000:ℚ)+2)-8))+
        (4/3*(3*(257:ℚ)/(3*257-4)))*((5:ℚ)/(5-1)*(257/256)-∑u∈D,1/(u:ℚ)) ≤ T := by decide +kernel
    norm_num at best ⊢
    linarith
  · decide +kernel
  · decide +kernel

theorem second_bound {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no2 : ∀p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (ha : 13≤padicValNat 2 n) (he : 6≤n.factorization 5) (cls : n.factorization 5%4=2) : y<257 := by
  classical
  by_contra! big
  let S := ({5,y}:Finset ℕ)
  have hS : ∀p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n := pair
  have hres : ∀p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1 := no2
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
  have hyP : y.Prime := ((hS y).1 (by simp [S])).1
  have hne : (5:ℕ)≠y := by omega
  have nd7 : 7∉S := by simp only [S,Finset.mem_insert,Finset.mem_singleton]; omega
  have nd13 : 13∉S := by simp only [S,Finset.mem_insert,Finset.mem_singleton]; omega
  have hodd : Odd (2*(n.factorization 5/4)+1) := ⟨_,rfl⟩
  have dv : 13∣1+5^n.factorization 5 := by
    have t := hodd.nat_add_dvd_pow_add_pow (5^2) 1
    simp only [one_pow, ←pow_mul] at t
    rw [show 2*(2*(n.factorization 5/4)+1)=n.factorization 5 by omega,Nat.add_comm] at t
    exact (by decide : 13∣1+5^2).trans (by simpa only [Nat.add_comm] using t)
  have dk : 13∣K' := dv.trans (Finset.dvd_prod_of_mem _ (by simp [S] : 5∈S))
  obtain ⟨_,_,unique,_,_,_,seed,occupied⟩ := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.facts hp hK E
  have h13p := seed 13 (by decide) (by decide) nd13 dk
  have t13 := occupied 13 (by decide) (by decide) nd13 dk
  have t7 (p) (h:p∈P) (d:7∣p+1) : p=13 := unique 7 (by decide) (by decide) nd7 p h 13 h13p d (by decide)
  have hf : 2≤n.factorization y := hfac y (by simp [S])
  have yQ : (257:ℚ)≤y := by exact_mod_cast big
  have h51 : (1:ℚ)/5^n.factorization 5≤1/5^6 := one_div_le_one_div_of_le (by positivity)
    (pow_le_pow_right₀ (by norm_num) he)
  have hy1 : (1:ℚ)/(y:ℚ)^n.factorization y≤1/257^2 := one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_left₀ (by norm_num : (0:ℚ)≤257) yQ 2).trans (pow_le_pow_right₀ (by linarith) hf))
  have hF : (K':ℚ)/K≤ (1+1/(5:ℚ)^6)*(1+1/(257:ℚ)^2) := by
    dsimp only [K,K',S]
    rw [Finset.prod_pair hne,Finset.prod_pair hne]
    push_cast
    have h5pos : (5:ℚ)^n.factorization 5 ≠ 0 := by positivity
    have hypos : (y:ℚ)^n.factorization y ≠ 0 := pow_ne_zero _ (by linarith)
    rw [show (1+(5:ℚ)^n.factorization 5)*(1+(y:ℚ)^n.factorization y)/
        ((5:ℚ)^n.factorization 5*(y:ℚ)^n.factorization y)=
        (1+1/(5:ℚ)^n.factorization 5)*(1+1/(y:ℚ)^n.factorization y) by field_simp; ring]
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  exact exclude_large hyP big hp (fun p h => (hmem h).2) hK hk E ha hF t13 t7

end TwentyFour


/- The 11 outcome for a bounded exceptional binary partner. The binary shell bridge follows #51490. -/
namespace BoundedPartners
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq fact_pos cop2 dvd_two_mul_of_src)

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

private theorem prime3033169 : Nat.Prime 3033169 := by
  refine lucas_primality 3033169 (7 : ZMod 3033169) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 3033169-1=2^4*3^1*29^1*2179^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2179)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime2991673 : Nat.Prime 2991673 := by
  refine lucas_primality 2991673 (7 : ZMod 2991673) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 2991673-1=2^3*3^2*37^1*1123^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 37)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1123)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime8831418697 : Nat.Prime 8831418697 := by
  refine lucas_primality 8831418697 (15 : ZMod 8831418697) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 8831418697-1=2^3*3^2*41^1*2991673^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime2991673).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime67254877 : Nat.Prime 67254877 := by
  refine lucas_primality 67254877 (2 : ZMod 67254877) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 67254877-1=2^2*3^2*13^1*131^1*1097^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 13)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 131)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 1097)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime28059810762433 : Nat.Prime 28059810762433 := by
  refine lucas_primality 28059810762433 (5 : ZMod 28059810762433) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 28059810762433-1=2^6*3^1*41^1*53^1*67254877^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 41)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 53)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr prime67254877).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem prime62020897 : Nat.Prime 62020897 := by
  refine lucas_primality 62020897 (15 : ZMod 62020897) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 62020897-1=2^5*3^1*7^1*17^1*61^1*89^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 17)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 61)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 89)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

set_option maxRecDepth 8000 in
theorem only_eleven {n y d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no2 : ∀p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (ha : padicValNat 2 n%2=1) (hd : d.Prime) (dmod : d%3=2) (da : d∣padicValNat 2 n)
    (ymod : y%3=2) (lo : 2*d+1≤y) (binary : y∣2^d+1) (hi : y<257) : d=5 ∧ y=11 := by
  have yp := ((pair y).mp (by simp)).1
  have reject (p q : ℕ) (pp : p.Prime) (p2 : p≠2) (pb : p∣2^d+1) (out : p∉({5,y}:Finset ℕ))
      (qp : q.Prime) (q2 : q≠2) (q3 : q≠3) (outq : q∉({5,y}:Finset ℕ)) (qm : q%3≠1) (div : q∣p+1) : False := by
    have hpn := seed hn ha da pp p2 pb
    have hqn := simpleSucc hn pair pp p2 hpn out (cop2 qp q2) div
    exact qm (no2 q (Nat.mem_primeFactors.mpr ⟨qp,hqn,hn.2.ne'⟩) q2 q3 outq)
  let D := ({5,11,17,23,29,41,47,53,59,71,83,89,101,107,113}:Finset ℕ)
  let Y := ({2,5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,173,179,191,197,227,233,239,251}:Finset ℕ)
  have gd : ∀i:Fin 128, i.val.Prime → i.val≠2 → i.val%3=2 → i.val∈D := by decide +kernel
  have gy : ∀i:Fin 257, i.val.Prime → i.val%3=2 → i.val∈Y := by decide +kernel
  have dn : d≠2 := by rintro rfl; omega
  have dm := gd ⟨d,by omega⟩ hd dn dmod
  have ym := gy ⟨y,hi⟩ yp ymod
  have tab : ∀i∈D, ∀j∈Y, 2*i+1≤j → j∣2^i+1 → (i=5 ∧ j=11) ∨ (i=29 ∧ j=59) ∨ (i=41 ∧ j=83) ∨ (i=53 ∧ j=107) ∨ (i=89 ∧ j=179) ∨ (i=113 ∧ j=227) := by decide +kernel
  rcases tab d dm y ym lo binary with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · exact (reject 3033169 43331 prime3033169 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 43331) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (reject 8831418697 23 prime8831418697 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (reject 28059810762433 11 prime28059810762433 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (reject 62020897 2459 prime62020897 (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 2459) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
  · exact (reject 48817 11 (by norm_num : Nat.Prime 48817) (by decide) (by decide) (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide) (by decide) (by decide) (by decide)).elim
end BoundedPartners


/- Finite binary-index exclusions. The descent uses the seed and simple successor
bridges of the bounded-partner proof, whose binary lift follows #51490. -/
namespace BoundedPartners
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (cop2)

private theorem window_prime56409643 : Nat.Prime 56409643 := by
  refine lucas_primality 56409643 (3 : ZMod 56409643) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 56409643-1=2^1*3^3*71^1*14713^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 3)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 71)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 14713)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide

private theorem window_prime14102411 : Nat.Prime 14102411 := by
  refine lucas_primality 14102411 (2 : ZMod 14102411) (by reduce_mod_char) ?_
  intro r hr hd
  rw [show 14102411-1=2^1*5^1*7^1*29^1*6947^1 by decide] at hd
  simp only [hr.dvd_mul,or_assoc] at hd
  rcases hd with h|h|h|h|h
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 2)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 7)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 29)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide
  · have eq := (Nat.prime_dvd_prime_iff_eq hr (by norm_num : Nat.Prime 6947)).mp (hr.dvd_of_dvd_pow h)
    subst r; reduce_mod_char; decide


set_option maxRecDepth 8000 in
theorem index_window {n y d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (pair : ∀p, p∈({5,y}:Finset ℕ) ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (no2 : ∀p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (ha : padicValNat 2 n%2=1) (hd : d.Prime) (dmod : d%3=2) (da : d∣padicValNat 2 n)
    (ymod : y%3=2) (binary : y∣2^d+1) (h29 : 29≤d) : 101≤d := by
  by_contra h
  have first (p : ℕ) (hp : p.Prime) (p2 : p≠2) (pb : p∣2^d+1) : p∣n :=
    seed hn ha da hp p2 pb
  have step (p t : ℕ) (hp : p.Prime) (p2 : p≠2) (pn : p∣n) (pm : p%3=1)
      (ht : t.Prime) (t2 : t≠2) (tp : t∣p+1) : t∣n := by
    have out : p∉({5,y}:Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl|rfl) <;> omega
    exact simpleSucc hn pair hp p2 pn out (cop2 ht t2) tp
  have stop (q : ℕ) (hq : q.Prime) (qn : q∣n) (q2 : q≠2) (q3 : q≠3) (q5 : q≠5)
      (qm : q%3≠1) (qb : ¬q∣2^d+1) : False := by
    have qy : q≠y := fun e => qb (e ▸ binary)
    have out : q∉({5,y}:Finset ℕ) := by simp [q5,qy]
    exact qm (no2 q (Nat.mem_primeFactors.mpr ⟨hq,qn,hn.2.ne'⟩) q2 q3 out)
  have tab : ∀ i : Fin 101, 29 ≤ i.val → i.val.Prime → i.val%3=2 →
      i.val=29 ∨ i.val=41 ∨ i.val=47 ∨ i.val=53 ∨ i.val=59 ∨ i.val=71 ∨ i.val=83 ∨ i.val=89 := by
    decide +kernel
  rcases tab ⟨d,by omega⟩ h29 hd dmod with h|h|h|h|h|h|h|h <;> change d=_ at h <;> subst d
  · have h3033169 := first 3033169 prime3033169 (by decide) (by decide)
    have h43331 := step 3033169 43331 prime3033169 (by decide) h3033169 (by decide) (by norm_num : Nat.Prime 43331) (by decide) (by decide)
    exact stop 43331 (by norm_num : Nat.Prime 43331) h43331 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h8831418697 := first 8831418697 prime8831418697 (by decide) (by decide)
    have h23 := step 8831418697 23 prime8831418697 (by decide) h8831418697 (by decide) (by norm_num : Nat.Prime 23) (by decide) (by decide)
    exact stop 23 (by norm_num : Nat.Prime 23) h23 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h283 := first 283 (by norm_num : Nat.Prime 283) (by decide) (by decide)
    have h71 := step 283 71 (by norm_num : Nat.Prime 283) (by decide) h283 (by decide) (by norm_num : Nat.Prime 71) (by decide) (by decide)
    exact stop 71 (by norm_num : Nat.Prime 71) h71 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h28059810762433 := first 28059810762433 prime28059810762433 (by decide) (by decide)
    have h11 := step 28059810762433 11 prime28059810762433 (by decide) h28059810762433 (by decide) (by norm_num : Nat.Prime 11) (by decide) (by decide)
    exact stop 11 (by norm_num : Nat.Prime 11) h11 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h37171 := first 37171 (by norm_num : Nat.Prime 37171) (by decide) (by decide)
    have h9293 := step 37171 9293 (by norm_num : Nat.Prime 37171) (by decide) h37171 (by decide) (by norm_num : Nat.Prime 9293) (by decide) (by decide)
    exact stop 9293 (by norm_num : Nat.Prime 9293) h9293 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h56409643 := first 56409643 window_prime56409643 (by decide) (by decide)
    have h14102411 := step 56409643 14102411 window_prime56409643 (by decide) h56409643 (by decide) window_prime14102411 (by decide) (by decide)
    exact stop 14102411 window_prime14102411 h14102411 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h155377 := first 155377 (by norm_num : Nat.Prime 155377) (by decide) (by decide)
    have h77689 := step 155377 77689 (by norm_num : Nat.Prime 155377) (by decide) h155377 (by decide) (by norm_num : Nat.Prime 77689) (by decide) (by decide)
    have h17 := step 77689 17 (by norm_num : Nat.Prime 77689) (by decide) h77689 (by decide) (by norm_num : Nat.Prime 17) (by decide) (by decide)
    exact stop 17 (by norm_num : Nat.Prime 17) h17 (by decide) (by decide) (by decide) (by decide) (by decide)
  · have h62020897 := first 62020897 prime62020897 (by decide) (by decide)
    have h2459 := step 62020897 2459 prime62020897 (by decide) h62020897 (by decide) (by norm_num : Nat.Prime 2459) (by decide) (by decide)
    exact stop 2459 (by norm_num : Nat.Prime 2459) h2459 (by decide) (by decide) (by decide) (by decide) (by decide)

end BoundedPartners


/- An odd alternating geometric sum detects a second residue-two prime
in the binary source whenever the residue-two prime index occurs twice. -/
namespace OrdinaryBinaryIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src fact_pos)

private theorem no_five {u : ℕ} (hu : Odd u) : ¬5∣2^u+1 := by
  intro h
  have bad := (ZMod.natCast_eq_zero_iff (2^u+1) 5).mpr h
  push_cast at bad
  have he : (2:ZMod 5)^u = -1 := by linear_combination bad
  have hs : ((2:ZMod 5)^u)^2 = -1 := by
    rw [←pow_mul,mul_comm,pow_mul,show (2:ZMod 5)^2=-1 by decide,hu.neg_one_pow]
  rw [he] at hs
  exact (by decide : (1:ZMod 5) ≠ -1) (by simpa using hs)

-- Binary modular exponentiation and the Lucas test, following the verifier
-- in the merged reduction of MSE 4756846.
set_option maxRecDepth 12000 in
private theorem prime_of_cert (p a : ℕ) (L : List ℕ) :
    let power := Nat.binaryRec (motive := fun _ => ℕ) (1 % p)
      (fun b _ t => (if b then a * (t * t) else t * t) % p)
    (decide (1 < p) && (p - 1 == L.prod) && (power (p - 1) == 1) &&
      L.all (fun q => power ((p - 1) / q) != 1)) = true →
    (∀ q ∈ L, q.Prime) → p.Prime := by
  intro power hc hL
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    bne_iff_ne, ne_eq] at hc
  obtain ⟨⟨⟨hp, hprod⟩, hfull⟩, hall⟩ := hc
  have cast_power (n : ℕ) : (power n : ZMod p) = (a : ZMod p) ^ n := by
    induction n using Nat.binaryRec with
    | zero => simp [power, Nat.binaryRec_zero, ZMod.natCast_mod]
    | bit b n ih =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      change (((if b then a * (power n * power n) else power n * power n) % p : ℕ) : ZMod p) =
        (a : ZMod p) ^ (n.bit b)
      rw [ZMod.natCast_mod]
      cases b
      · simp [Nat.bit, two_mul, pow_add, ih]
      · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]
  have power_lt (n : ℕ) : power n < p := by
    induction n using Nat.binaryRec with
    | zero => exact Nat.mod_lt _ (by omega)
    | bit b n _ =>
      unfold power
      rw [Nat.binaryRec_eq b n (Or.inl (by
        change ((1 % p) * (1 % p)) % p = 1 % p
        simpa only [one_mul] using (Nat.mul_mod 1 1 p).symm))]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · simpa only [hfull, Nat.cast_one] using (cast_power (p - 1)).symm
  · intro q hq hqd h
    rw [hprod] at hqd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hqd
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq (hL x hx)).mp hqx
    subst hqx'
    have hcast : (power ((p - 1) / q) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      rw [cast_power, h, Nat.cast_one]
    have hmod := (ZMod.natCast_eq_natCast_iff' _ _ _).mp hcast
    exact hall q hx (by simpa only [Nat.mod_eq_of_lt (power_lt _), Nat.mod_eq_of_lt hp] using hmod)

set_option maxRecDepth 10000 in
private theorem prime174763 : Nat.Prime 174763 := by
  apply prime_of_cert 174763 17 [2, 3, 3, 7, 19, 73] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime715827883 : Nat.Prime 715827883 := by
  apply prime_of_cert 715827883 5 [2, 3, 7, 11, 31, 151, 331] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime3033169 : Nat.Prime 3033169 := by
  apply prime_of_cert 3033169 7 [2, 2, 2, 2, 3, 29, 2179] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime116131 : Nat.Prime 116131 := by
  apply prime_of_cert 116131 2 [2, 3, 5, 7, 7, 79] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime25781083 : Nat.Prime 25781083 := by
  apply prime_of_cert 25781083 5 [2, 3, 37, 116131] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | exact prime116131 | norm_num
set_option maxRecDepth 10000 in
private theorem prime920753 : Nat.Prime 920753 := by
  apply prime_of_cert 920753 3 [2, 2, 2, 2, 7, 8221] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime2932031007403 : Nat.Prime 2932031007403 := by
  apply prime_of_cert 2932031007403 3 [2, 3, 7, 7, 43, 127, 337, 5419] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime2991673 : Nat.Prime 2991673 := by
  apply prime_of_cert 2991673 7 [2, 2, 2, 3, 3, 37, 1123] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime8831418697 : Nat.Prime 8831418697 := by
  apply prime_of_cert 8831418697 15 [2, 2, 2, 3, 3, 41, 2991673] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime2991673 | norm_num
set_option maxRecDepth 10000 in
private theorem prime768614336404564651 : Nat.Prime 768614336404564651 := by
  apply prime_of_cert 768614336404564651 3 [2, 3, 5, 5, 7, 11, 13, 31, 41, 61, 151, 331, 1321] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime7327657 : Nat.Prime 7327657 := by
  apply prime_of_cert 7327657 19 [2, 2, 2, 3, 3, 7, 7, 31, 67] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime281833 : Nat.Prime 281833 := by
  apply prime_of_cert 281833 5 [2, 2, 2, 3, 11743] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime121369 : Nat.Prime 121369 := by
  apply prime_of_cert 121369 7 [2, 2, 2, 3, 13, 389] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime22366891 : Nat.Prime 22366891 := by
  apply prime_of_cert 22366891 3 [2, 3, 3, 5, 7, 13, 2731] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime201487636602438195784363 : Nat.Prime 201487636602438195784363 := by
  apply prime_of_cert 201487636602438195784363 3 [2, 3, 7, 79, 2731, 8191, 121369, 22366891] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime121369 | exact prime22366891 | norm_num
set_option maxRecDepth 10000 in
private theorem prime104124649 : Nat.Prime 104124649 := by
  apply prime_of_cert 104124649 7 [2, 2, 2, 3, 53, 109, 751] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime21427369 : Nat.Prime 21427369 := by
  apply prime_of_cert 21427369 7 [2, 2, 2, 3, 251, 3557] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime33268033 : Nat.Prime 33268033 := by
  apply prime_of_cert 33268033 5 [2, 2, 2, 2, 2, 2, 3, 3, 7, 37, 223] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime5112697847507 : Nat.Prime 5112697847507 := by
  apply prime_of_cert 5112697847507 2 [2, 43, 1787, 33268033] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | exact prime33268033 | norm_num
set_option maxRecDepth 10000 in
private theorem prime2077756847362348863128179 : Nat.Prime 2077756847362348863128179 := by
  apply prime_of_cert 2077756847362348863128179 3 [2, 3, 29, 109, 21427369, 5112697847507] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime21427369 | exact prime5112697847507 | norm_num
set_option maxRecDepth 10000 in
private theorem prime649657 : Nat.Prime 649657 := by
  apply prime_of_cert 649657 5 [2, 2, 2, 3, 3, 7, 1289] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime699053 : Nat.Prime 699053 := by
  apply prime_of_cert 699053 2 [2, 2, 174763] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl
  all_goals first | exact prime174763 | norm_num
set_option maxRecDepth 10000 in
private theorem prime77158673929 : Nat.Prime 77158673929 := by
  apply prime_of_cert 77158673929 11 [2, 2, 2, 3, 3, 3, 7, 73, 699053] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime699053 | norm_num
set_option maxRecDepth 10000 in
private theorem prime56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 := by
  apply prime_of_cert 56713727820156410577229101238628035243 3 [2, 3, 3, 7, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime649657 | exact prime77158673929 | norm_num
set_option maxRecDepth 10000 in
private theorem prime4506937 : Nat.Prime 4506937 := by
  apply prime_of_cert 4506937 11 [2, 2, 2, 3, 7, 139, 193] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime18717738334417 : Nat.Prime 18717738334417 := by
  apply prime_of_cert 18717738334417 5 [2, 2, 2, 2, 3, 3, 11, 19, 23, 131, 151, 1367] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime158927 : Nat.Prime 158927 := by
  apply prime_of_cert 158927 5 [2, 229, 347] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime64206509 : Nat.Prime 64206509 := by
  apply prime_of_cert 64206509 2 [2, 2, 101, 158927] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | exact prime158927 | norm_num
set_option maxRecDepth 10000 in
private theorem prime3980803559 : Nat.Prime 3980803559 := by
  apply prime_of_cert 3980803559 13 [2, 31, 64206509] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl
  all_goals first | exact prime64206509 | norm_num
set_option maxRecDepth 10000 in
private theorem prime153649 : Nat.Prime 153649 := by
  apply prime_of_cert 153649 7 [2, 2, 2, 2, 3, 3, 11, 97] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime599479 : Nat.Prime 599479 := by
  apply prime_of_cert 599479 6 [2, 3, 11, 31, 293] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime220553 : Nat.Prime 220553 := by
  apply prime_of_cert 220553 3 [2, 2, 2, 19, 1451] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime33057806959 : Nat.Prime 33057806959 := by
  apply prime_of_cert 33057806959 3 [2, 3, 3, 11, 757, 220553] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime220553 | norm_num
set_option maxRecDepth 10000 in
private theorem prime71925114571 : Nat.Prime 71925114571 := by
  apply prime_of_cert 71925114571 2 [2, 3, 5, 29527, 81197] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime242099935645987 : Nat.Prime 242099935645987 := by
  apply prime_of_cert 242099935645987 3 [2, 3, 3, 11, 17, 71925114571] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime71925114571 | norm_num
set_option maxRecDepth 10000 in
private theorem prime267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 := by
  apply prime_of_cert 267823007376498379256993682056860433753700498963798805883563 3 [2, 3, 3, 7, 19, 23, 67, 73, 89, 199, 683, 5347, 20857, 153649, 599479, 33057806959, 242099935645987] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime153649 | exact prime599479 | exact prime33057806959 | exact prime242099935645987 | norm_num
set_option maxRecDepth 10000 in
private theorem prime197002597249 : Nat.Prime 197002597249 := by
  apply prime_of_cert 197002597249 7 [2, 2, 2, 2, 2, 2, 2, 3, 3, 59, 197, 14713] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime964517 : Nat.Prime 964517 := by
  apply prime_of_cert 964517 3 [2, 2, 7, 7, 7, 19, 37] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime129629 : Nat.Prime 129629 := by
  apply prime_of_cert 129629 3 [2, 2, 23, 1409] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime11925869 : Nat.Prime 11925869 := by
  apply prime_of_cert 11925869 2 [2, 2, 23, 129629] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | exact prime129629 | norm_num
set_option maxRecDepth 10000 in
private theorem prime398731 : Nat.Prime 398731 := by
  apply prime_of_cert 398731 3 [2, 3, 5, 13291] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl
  all_goals first | norm_num
set_option maxRecDepth 10000 in
private theorem prime3987311 : Nat.Prime 3987311 := by
  apply prime_of_cert 3987311 11 [2, 5, 398731] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl
  all_goals first | exact prime398731 | norm_num
set_option maxRecDepth 10000 in
private theorem prime1348959352853811313 : Nat.Prime 1348959352853811313 := by
  apply prime_of_cert 1348959352853811313 7 [2, 2, 2, 2, 3, 3, 197, 11925869, 3987311] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact prime3987311 | exact prime11925869 | norm_num
set_option maxRecDepth 10000 in
private theorem prime25792643401363 : Nat.Prime 25792643401363 := by
  apply prime_of_cert 25792643401363 3 [2, 3, 3, 67, 277, 16417, 4703] (by decide +kernel)
  intro q hq
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | norm_num
private lemma binary_factor {n u p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : Odd (padicValNat 2 n))
    (hu : u∣padicValNat 2 n) (hp : p.Prime) (hp2 : p≠2) (hs : p∣2^u+1) : p∣n := by
  obtain ⟨k,hk⟩ := hu
  have hOdd : Odd k := ha.of_dvd_nat (hk ▸ dvd_mul_left ..)
  have hfull := hOdd.nat_add_dvd_pow_add_pow (2^u) 1
  rw [one_pow,←pow_mul,←hk] at hfull
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  exact (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo (by rw [fact2_eq,add_comm];exact hs.trans hfull))

/-- Every binary source at a divisor of the ordinary cofactor is supported on 3 and primes 1 mod 3. -/
theorem pure_cofactor {n d m y u : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n %2=1) (hm : padicValNat 2 n=d*m) (hnd : ¬d∣m)
    (hord : orderOf (2:ZMod y)=2*d) (hset : S={5,y})
    (res : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hu : u∣m) {p : ℕ} (hp : p.Prime) (hp3 : p≠3) (hpseed : p∣2^u+1) : p%3=1 := by
  have hda : u∣padicValNat 2 n := hu.trans (hm ▸ dvd_mul_left ..)
  have huo := (Nat.odd_iff.mpr ha).of_dvd_nat hda
  have hp2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 huo.pos.ne';omega
  have hp5 : p≠5 := fun e => no_five huo (e ▸ hpseed)
  have hpy : p≠y := by
    rintro rfl
    have hz := (ZMod.natCast_eq_zero_iff (2^u+1) p).mpr hpseed
    push_cast at hz
    have hpow : (2:ZMod p)^(2*u)=1 := by
      rw [mul_comm,pow_mul,(show (2:ZMod p)^u=-1 by linear_combination hz)]
      norm_num
    have hdvd := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hord] at hdvd
    exact hnd ((Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) hdvd).trans hu)
  exact res p (Nat.mem_primeFactors.mpr ⟨hp,binary_factor hn (Nat.odd_iff.mpr ha) hda hp hp2 hpseed,hn.2.ne'⟩)
    hp2 hp3 (by simp [hset,hp5,hpy])

private theorem idx_cut {n d m y t : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n %2=1) (hm : padicValNat 2 n=d*m) (hd : d.Prime)
    (hord : orderOf (2:ZMod y)=2*d) (hy3 : y%3=2) (hnd : ¬d∣m) (hset : S={5,y})
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (res : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (ht : t∈({7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307}:Finset ℕ)) : ¬t∣m := by
  intro htm
  have haO := Nat.odd_iff.mpr ha
  have hta : t∣padicValNat 2 n := htm.trans (hm ▸ dvd_mul_left ..)
  have jt : d*t∣padicValNat 2 n := hm ▸ Nat.mul_dvd_mul_left d htm
  have src (p : ℕ) (hp : p.Prime) (hp2 : p≠2) (hpd : p∣2^t+1) := binary_factor hn haO hta hp hp2 hpd
  have edge (p q : ℕ) (hp : p.Prime) (h1 : p%3=1) (hpn : p∣n) (hdv : q∣p+1) (cop : q.Coprime 2) : q∣n := by
    have mem := Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩
    have pos := fact_pos mem
    have ns : p∉S := by simp [hset,show p≠5 by omega,show p≠y by omega]
    have e : n.factorization p=1 := by
      by_contra hl
      exact ns ((hS p).mpr ⟨hp,by omega,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩)
    apply cop.dvd_of_dvd_mul_left (dvd_two_mul_of_src hn mem ?_)
    rwa [e,pow_one,add_comm]
  have pin (q : ℕ) (hp : q.Prime) (r : q%3=2) (h2 : q≠2) (h5 : q≠5) (hq : q∣n) : y=q := by
    by_contra h
    have := res q (Nat.mem_primeFactors.mpr ⟨hp,hq,hn.2.ne'⟩) h2 (by omega) (by simp [hset,h5,Ne.symm h])
    omega
  have idx (k : ℕ) (hk : k.Prime) (ok : (2:ZMod y)^(2*k)=1) : d=k := by
    have dv := orderOf_dvd_iff_pow_eq_one.mpr ok
    rw [hord] at dv
    exact (Nat.prime_dvd_prime_iff_eq hd hk).mp (Nat.dvd_of_mul_dvd_mul_left (by decide : 0<2) dv)
  have blocked (D : ℕ) (h3 : D%3=2) (h2 : ¬2∣D) (h5 : ¬5∣D) (hy : ¬y∣D) (div : D∣2^(d*t)+1) : False := by
    obtain ⟨q,hq,hqD,qr⟩ := exists_prime_mod3 D h3
    have hp2 : q≠2 := fun e => h2 (e ▸ hqD)
    have eq := pin q hq qr hp2 (fun e => h5 (e ▸ hqD)) (binary_factor hn haO jt hq hp2 (hqD.trans div))
    exact hy (eq ▸ hqD)
  have purebad (D : ℕ) (r : D%3=2) (dv : D∣2^t+1) : False := by
    obtain ⟨q,hq,hD,qr⟩ := exists_prime_mod3 D r
    have eq := pure_cofactor hn ha hm hnd hord hset res htm hq (by omega) (hD.trans dv)
    omega
  simp only [Finset.mem_insert,Finset.mem_singleton] at ht
  rcases ht with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> subst t
  · have s43 := src 43 (by norm_num) (by decide) (by decide +kernel)
    have s11 := edge 43 11 (by norm_num) (by decide) s43 (by decide) (by decide)
    have y11 := pin 11 (by norm_num) (by decide) (by decide) (by decide) s11
    have eq := idx 5 (by decide) (by rw [y11];decide +kernel)
    exact blocked 281 (by decide) (by decide) (by decide) (by rw [y11];decide) (by rw [eq];decide +kernel)
  · have s2731 := src 2731 (by norm_num) (by decide) (by decide +kernel)
    have s683 := edge 2731 683 (by norm_num) (by decide) s2731 (by decide) (by decide)
    have y683 := pin 683 (by norm_num) (by decide) (by decide) (by decide) s683
    have eq := idx 11 (by decide) (by rw [y683];decide +kernel)
    exact blocked 2003 (by decide) (by decide) (by decide) (by rw [y683];decide) (by rw [eq];decide +kernel)
  · have s174763 := src 174763 prime174763 (by decide) (by decide +kernel)
    have s43691 := edge 174763 43691 prime174763 (by decide) s174763 (by decide) (by decide)
    have y43691 := pin 43691 (by norm_num) (by decide) (by decide) (by decide) s43691
    have eq := idx 17 (by decide) (by rw [y43691];decide +kernel)
    exact blocked 17795830908608814443 (by decide) (by decide) (by decide) (by rw [y43691];decide) (by rw [eq];decide +kernel)
  · have s715827883 := src 715827883 prime715827883 (by decide) (by decide +kernel)
    have s59 := edge 715827883 59 prime715827883 (by decide) s715827883 (by decide) (by decide)
    have y59 := pin 59 (by norm_num) (by decide) (by decide) (by decide) s59
    have s3033169 := edge 715827883 3033169 prime715827883 (by decide) s715827883 (by decide) (by decide)
    have s43331 := edge 3033169 43331 prime3033169 (by decide) s3033169 (by decide) (by decide)
    have y43331 := pin 43331 (by norm_num) (by decide) (by decide) (by decide) s43331
    exact (by decide : (59:ℕ)≠43331) (y59.symm.trans y43331)
  · have s25781083 := src 25781083 prime25781083 (by decide) (by decide +kernel)
    have s920753 := edge 25781083 920753 prime25781083 (by decide) s25781083 (by decide) (by decide)
    have y920753 := pin 920753 prime920753 (by decide) (by decide) (by decide) s920753
    have hpow : (2 : ZMod y)^8221=1 := by rw [y920753]; reduce_mod_char
    have dv := orderOf_dvd_iff_pow_eq_one.mpr hpow
    rw [hord] at dv
    obtain ⟨z,hz⟩ := dv
    have bad : 2∣8221 := ⟨d*z,by rw [hz];ring⟩
    exact (by decide : ¬ (2:ℕ)∣8221) bad
  · have s2932031007403 := src 2932031007403 prime2932031007403 (by decide) (by decide +kernel)
    have s83 := edge 2932031007403 83 prime2932031007403 (by decide) s2932031007403 (by decide) (by decide)
    have y83 := pin 83 (by norm_num) (by decide) (by decide) (by decide) s83
    have s8831418697 := edge 2932031007403 8831418697 prime2932031007403 (by decide) s2932031007403 (by decide) (by decide)
    have s23 := edge 8831418697 23 prime8831418697 (by decide) s8831418697 (by decide) (by decide)
    have y23 := pin 23 (by norm_num) (by decide) (by decide) (by decide) s23
    exact (by decide : (83:ℕ)≠23) (y83.symm.trans y23)
  · have s768614336404564651 := src 768614336404564651 prime768614336404564651 (by decide) (by decide +kernel)
    have s37171 := edge 768614336404564651 37171 prime768614336404564651 (by decide) s768614336404564651 (by decide) (by decide)
    have s9293 := edge 37171 9293 (by norm_num) (by decide) s37171 (by decide) (by decide)
    have y9293 := pin 9293 (by norm_num) (by decide) (by decide) (by decide) s9293
    have s2833 := edge 768614336404564651 2833 prime768614336404564651 (by decide) s768614336404564651 (by decide) (by decide)
    have s109 := edge 2833 109 (by norm_num) (by decide) s2833 (by decide) (by decide)
    have s11 := edge 109 11 (by norm_num) (by decide) s109 (by decide) (by decide)
    have y11 := pin 11 (by norm_num) (by decide) (by decide) (by decide) s11
    exact (by decide : (9293:ℕ)≠11) (y9293.symm.trans y11)
  · have s7327657 := src 7327657 prime7327657 (by decide) (by decide +kernel)
    have s281833 := edge 7327657 281833 prime7327657 (by decide) s7327657 (by decide) (by decide)
    have s41 := edge 281833 41 prime281833 (by decide) s281833 (by decide) (by decide)
    have y41 := pin 41 (by norm_num) (by decide) (by decide) (by decide) s41
    have s491 := edge 281833 491 prime281833 (by decide) s281833 (by decide) (by decide)
    have y491 := pin 491 (by norm_num) (by decide) (by decide) (by decide) s491
    exact (by decide : (41:ℕ)≠491) (y41.symm.trans y491)
  · have s1753 := src 1753 (by norm_num) (by decide) (by decide +kernel)
    have s877 := edge 1753 877 (by norm_num) (by decide) s1753 (by decide) (by decide)
    have s439 := edge 877 439 (by norm_num) (by decide) s877 (by decide) (by decide)
    have s11 := edge 439 11 (by norm_num) (by decide) s439 (by decide) (by decide)
    have y11 := pin 11 (by norm_num) (by decide) (by decide) (by decide) s11
    have eq := idx 5 (by decide) (by rw [y11];decide +kernel)
    exact blocked 581874971 (by decide) (by decide) (by decide) (by rw [y11];decide) (by rw [eq];decide +kernel)
  · have s201487636602438195784363 := src 201487636602438195784363 prime201487636602438195784363 (by decide) (by decide +kernel)
    have s617 := edge 201487636602438195784363 617 prime201487636602438195784363 (by decide) s201487636602438195784363 (by decide) (by decide)
    have y617 := pin 617 (by norm_num) (by decide) (by decide) (by decide) s617
    have s683 := edge 201487636602438195784363 683 prime201487636602438195784363 (by decide) s201487636602438195784363 (by decide) (by decide)
    have y683 := pin 683 (by norm_num) (by decide) (by decide) (by decide) s683
    exact (by decide : (617:ℕ)≠683) (y617.symm.trans y683)
  · exact purebad 971 (by decide) (by decide +kernel)
  · exact purebad 415141630193 (by decide) (by decide +kernel)
  · have s104124649 := src 104124649 prime104124649 (by decide) (by decide +kernel)
    have s3067 := edge 104124649 3067 prime104124649 (by decide) s104124649 (by decide) (by decide)
    have s59 := edge 3067 59 (by norm_num) (by decide) s3067 (by decide) (by decide)
    have y59 := pin 59 (by norm_num) (by decide) (by decide) (by decide) s59
    have s2077756847362348863128179 := src 2077756847362348863128179 prime2077756847362348863128179 (by decide) (by decide +kernel)
    have s17 := edge 2077756847362348863128179 17 prime2077756847362348863128179 (by decide) s2077756847362348863128179 (by decide) (by decide)
    have y17 := pin 17 (by norm_num) (by decide) (by decide) (by decide) s17
    exact (by decide : (59:ℕ)≠17) (y59.symm.trans y17)
  · have s56713727820156410577229101238628035243 := src 56713727820156410577229101238628035243 prime56713727820156410577229101238628035243 (by decide) (by decide +kernel)
    have s11 := edge 56713727820156410577229101238628035243 11 prime56713727820156410577229101238628035243 (by decide) s56713727820156410577229101238628035243 (by decide) (by decide)
    have y11 := pin 11 (by norm_num) (by decide) (by decide) (by decide) s11
    have s251 := edge 56713727820156410577229101238628035243 251 prime56713727820156410577229101238628035243 (by decide) s56713727820156410577229101238628035243 (by decide) (by decide)
    have y251 := pin 251 (by norm_num) (by decide) (by decide) (by decide) s251
    exact (by decide : (11:ℕ)≠251) (y11.symm.trans y251)
  · have s4506937 := src 4506937 prime4506937 (by decide) (by decide +kernel)
    have s17 := edge 4506937 17 prime4506937 (by decide) s4506937 (by decide) (by decide)
    have y17 := pin 17 (by norm_num) (by decide) (by decide) (by decide) s17
    have s71 := edge 4506937 71 prime4506937 (by decide) s4506937 (by decide) (by decide)
    have y71 := pin 71 (by norm_num) (by decide) (by decide) (by decide) s71
    exact (by decide : (17:ℕ)≠71) (y17.symm.trans y71)
  · have s18717738334417 := src 18717738334417 prime18717738334417 (by decide) (by decide +kernel)
    have s2351 := edge 18717738334417 2351 prime18717738334417 (by decide) s18717738334417 (by decide) (by decide)
    have y2351 := pin 2351 (by norm_num) (by decide) (by decide) (by decide) s2351
    have s3980803559 := edge 18717738334417 3980803559 prime18717738334417 (by decide) s18717738334417 (by decide) (by decide)
    have y3980803559 := pin 3980803559 prime3980803559 (by decide) (by decide) (by decide) s3980803559
    exact (by decide : (2351:ℕ)≠3980803559) (y2351.symm.trans y3980803559)
  · exact purebad 17751783757817897 (by decide) (by decide +kernel)
  · exact purebad 1023398150341859 (by decide) (by decide +kernel)
  · exact purebad 1811 (by decide) (by decide +kernel)
  · exact purebad 6563 (by decide) (by decide +kernel)
  · have s267823007376498379256993682056860433753700498963798805883563 := src 267823007376498379256993682056860433753700498963798805883563 prime267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide +kernel)
    have s197002597249 := edge 267823007376498379256993682056860433753700498963798805883563 197002597249 prime267823007376498379256993682056860433753700498963798805883563 (by decide) s267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide)
    have s964517 := edge 197002597249 964517 prime197002597249 (by decide) s197002597249 (by decide) (by decide)
    have y964517 := pin 964517 prime964517 (by decide) (by decide) (by decide) s964517
    have s1348959352853811313 := edge 267823007376498379256993682056860433753700498963798805883563 1348959352853811313 prime267823007376498379256993682056860433753700498963798805883563 (by decide) s267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide)
    have s11 := edge 1348959352853811313 11 prime1348959352853811313 (by decide) s1348959352853811313 (by decide) (by decide)
    have y11 := pin 11 (by norm_num) (by decide) (by decide) (by decide) s11
    exact (by decide : (964517:ℕ)≠11) (y964517.symm.trans y11)
  · exact purebad 4643 (by decide) (by decide +kernel)
  · exact purebad 219256122131 (by decide) (by decide +kernel)
  · exact purebad 18754643 (by decide) (by decide +kernel)
  · exact purebad 2411 (by decide) (by decide +kernel)
  · exact purebad 115417966565804897 (by decide) (by decide +kernel)
  · have s25792643401363 := src 25792643401363 prime25792643401363 (by decide) (by decide +kernel)
    have s113 := edge 25792643401363 113 prime25792643401363 (by decide) s25792643401363 (by decide) (by decide)
    have y113 := pin 113 (by norm_num) (by decide) (by decide) (by decide) s113
    have s131 := edge 25792643401363 131 prime25792643401363 (by decide) s25792643401363 (by decide) (by decide)
    have y131 := pin 131 (by norm_num) (by decide) (by decide) (by decide) s131
    exact (by decide : (113:ℕ)≠131) (y113.symm.trans y131)
  · exact purebad 2486265371 (by decide) (by decide +kernel)
  · exact purebad 1249678499 (by decide) (by decide +kernel)


theorem ordinary_large {n d m y p : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n %2=1) (hm : padicValNat 2 n=d*m) (hd : d.Prime)
    (hord : orderOf (2:ZMod y)=2*d) (hy3 : y%3=2) (hnd : ¬d∣m) (hset : S={5,y})
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (res : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1)
    (hp : p.Prime) (h3 : p%3=1) (hpm : p∣m) : 312<p := by
  by_contra! low
  have table : ∀ i : Fin 313, i.val.Prime → i.val%3=1 →
    i.val∈({7,13,19,31,37,43,61,67,73,79,97,103,109,127,139,151,157,163,181,193,199,211,223,229,241,271,277,283,307}:Finset ℕ) := by decide +kernel
  exact idx_cut hn ha hm hd hord hy3 hnd hset hS res (table ⟨p,by omega⟩ hp h3) hpm


end OrdinaryBinaryIndex


/- An odd alternating geometric sum detects a second residue-two prime
in the binary source whenever the residue-two prime index occurs twice. -/
namespace SquareBinaryIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src)

/-- The odd shell is congruent to its exponent modulo every divisor of the old factor. -/
theorem shell {x d : ℕ} (hd : Odd d) :
    ∃ Q : ℕ, x^d+1=(x+1)*Q ∧ ∀ p, p ∣ x+1 → Q%p=d%p := by
  obtain ⟨Q,hQ⟩ := (show x+1∣x^d+1 by simpa only [one_pow] using hd.nat_add_dvd_pow_add_pow x 1)
  refine ⟨Q,hQ,?_⟩
  have hcast : (x:ℤ)^d+1=((x:ℤ)+1)*Q := by exact_mod_cast hQ
  have hgeo := geom_sum_mul_neg (-(x:ℤ)) d
  rw [hd.neg_pow] at hgeo
  have eq : (Q:ℤ)=∑ i∈Finset.range d, (-(x:ℤ))^i := by
    apply mul_right_cancel₀ (show (x:ℤ)+1 ≠ 0 by positivity)
    linear_combination -hcast - hgeo
  intro p hp
  have hzero := (ZMod.natCast_eq_zero_iff (x+1) p).mpr hp
  push_cast at hzero
  have hneg : -(x:ZMod p)=1 := by linear_combination -hzero
  have hf := congrArg (Int.castRingHom (ZMod p)) eq
  exact (ZMod.natCast_eq_natCast_iff' Q d p).mp (by simpa [hneg] using hf)

private theorem no_five {u : ℕ} (hu : Odd u) : ¬5∣2^u+1 := by
  intro h
  have bad := (ZMod.natCast_eq_zero_iff (2^u+1) 5).mpr h
  push_cast at bad
  have he : (2:ZMod 5)^u = -1 := by linear_combination bad
  have hs : ((2:ZMod 5)^u)^2 = -1 := by
    rw [←pow_mul,mul_comm,pow_mul,show (2:ZMod 5)^2=-1 by decide,hu.neg_one_pow]
  rw [he] at hs
  exact (by decide : (1:ZMod 5) ≠ -1) (by simpa using hs)

/-- The second binary shell has a residue-two prime different from both 5 and the old witness. -/
private theorem old_free {d b : ℕ} (hd : d.Prime) (ho : Odd d) (h3 : d%3=2)
    (hc : (d-1).Coprime b) : ¬d∣2^b+1 := by
  intro h
  have : Fact d.Prime := ⟨hd⟩
  have h2 : (2:ZMod d)≠0 := by
    intro he
    have dv := (ZMod.natCast_eq_zero_iff 2 d).mp (by simpa using he)
    have eq := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_two).mp dv
    have := Nat.odd_iff.mp ho
    omega
  have hzero := (ZMod.natCast_eq_zero_iff (2^b+1) d).mpr h
  push_cast at hzero
  have hneg : (2:ZMod d)^b=-1 := by linear_combination hzero
  have h2b : orderOf (2:ZMod d) ∣ 2*b := orderOf_dvd_iff_pow_eq_one.mpr (by
    rw [mul_comm,pow_mul,hneg]
    norm_num)
  have hcop := hc.coprime_dvd_left (ZMod.orderOf_dvd_card_sub_one h2)
  have ht := orderOf_dvd_iff_pow_eq_one.mp (hcop.dvd_of_dvd_mul_right h2b)
  have hthree := (ZMod.natCast_eq_zero_iff 3 d).mp (by
    push_cast
    linear_combination ht)
  have := (Nat.prime_dvd_prime_iff_eq hd Nat.prime_three).mp hthree
  omega

/-- A sorted list of residue-two indices, with repetitions allowed, gives a different
residue-two prime factor of the binary seed at every step. -/
theorem fresh_list (L : List ℕ) (order : L.Pairwise (·≤·))
    (H : ∀ d∈L, d.Prime ∧ Odd d ∧ d%3=2) :
    ∃ T : Finset ℕ, T.card=L.length ∧ ∀ q∈T, q.Prime ∧ q%3=2 ∧ q∣2^L.prod+1 := by
  induction L with
  | nil => exact ⟨∅,rfl,by simp⟩
  | cons d L ih =>
    obtain ⟨le,sort⟩ := List.pairwise_cons.mp order
    have ht := fun e (he : e∈L) => H e (List.mem_cons_of_mem d he)
    obtain ⟨hd,ho,h3⟩ := H d (by simp)
    obtain ⟨T,car,hT⟩ := ih sort ht
    have bOdd : Odd L.prod := Nat.coprime_two_left.mp (Nat.coprime_list_prod_right_iff.mpr
      (fun e he => (ht e he).2.1.coprime_two_left))
    have cop : (d-1).Coprime L.prod := Nat.coprime_list_prod_right_iff.mpr (fun e he =>
      ((ht e he).1.coprime_iff_not_dvd.mpr (by
        intro h
        have hh := Nat.le_of_dvd (show 0<d-1 by have := hd.two_le; omega) h
        have := le e he
        have := hd.two_le
        omega)).symm)
    have old := old_free hd ho h3 cop
    obtain ⟨Q,hQ,rule⟩ := shell (x:=2^L.prod) ho
    have hthree : 3∣2^L.prod+1 := by simpa only [one_pow] using bOdd.nat_add_dvd_pow_add_pow 2 1
    obtain ⟨q,hq,hqQ,hq3⟩ := exists_prime_mod3 Q ((rule 3 hthree).trans h3)
    have qold : ¬q∣2^L.prod+1 := by
      intro hh
      have dmod := (rule q hh).symm.trans (Nat.mod_eq_zero_of_dvd hqQ)
      have eq := (Nat.prime_dvd_prime_iff_eq hq hd).mp (Nat.dvd_of_mod_eq_zero dmod)
      exact old (eq ▸ hh)
    have new : q∉T := fun hh => qold (hT q hh).2.2
    have hprod : 2^(d::L).prod+1=(2^L.prod+1)*Q := by
      simpa only [List.prod_cons,mul_comm d L.prod,pow_mul] using hQ
    refine ⟨insert q T,by simp [new,car],?_⟩
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact ⟨hq,hq3,hprod ▸ hqQ.trans (dvd_mul_left ..)⟩
    · obtain ⟨hpp,hpr,hpd⟩ := hT p hp
      exact ⟨hpp,hpr,hprod ▸ hpd.trans (dvd_mul_right ..)⟩

/-- Count the prime factors of the binary exponent with multiplicity. The prime 5
is always unavailable to the residue-two binary witnesses. -/
theorem multiplicity {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2=1)
    (hs : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) :
    (((padicValNat 2 n).primeFactorsList.filter (fun p => p%3=2)).length) ≤
      (S.filter (fun p => p%3=2 ∧ p≠5)).card := by
  let a := padicValNat 2 n
  let L := a.primeFactorsList.filter (fun p => p%3=2)
  have hao : Odd a := Nat.odd_iff.mpr ha
  have hL : L.prod∣a := by
    conv_rhs => rw [←Nat.prod_primeFactorsList hao.pos.ne']
    exact (List.filter_sublist ..).prod_dvd_prod
  have hho : Odd L.prod := hao.of_dvd_nat hL
  have sort : L.Pairwise (·≤·) := (Nat.primeFactorsList_sorted a).pairwise.sublist (List.filter_sublist ..)
  obtain ⟨T,hc,hT⟩ := fresh_list L sort (fun p hp => by
    obtain ⟨hf,hr⟩ := List.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactorsList hf, hho.of_dvd_nat (List.dvd_prod hp),of_decide_eq_true hr⟩)
  have dh : 2^L.prod+1∣2^a+1 := by
    obtain ⟨k,hk⟩ := hL
    have hko : Odd k := hao.of_dvd_nat (hk ▸ dvd_mul_left ..)
    rw [hk,pow_mul]
    simpa only [one_pow] using hko.nat_add_dvd_pow_add_pow (2^L.prod) 1
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have sub : T ⊆ S.filter (fun p => p%3=2 ∧ p≠5) := by
    intro p hp
    obtain ⟨hpp,hr,hd⟩ := hT p hp
    have div := hd.trans dh
    have hp2 : p≠2 := by
      rintro rfl
      have := dvd_pow_self 2 hao.pos.ne'
      omega
    have hpn := (cop2 hpp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo (by rw [fact2_eq,add_comm];exact div))
    refine Finset.mem_filter.mpr ⟨?_,hr,fun eq => no_five hao (eq ▸ div)⟩
    by_contra hh
    have := hs p (Nat.mem_primeFactors.mpr ⟨hpp,hpn,hn.2.ne'⟩) hp2 (by omega) hh
    omega
  change L.length ≤ _
  exact hc ▸ Finset.card_le_card sub

/-- Specialization of the multiplicity bound when only one repeated binary base remains. -/
theorem prime_square_free {n d y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n%2=1)
    (hs : ∀ p∈n.primeFactors,p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1)
    (hd : d.Prime) (h3 : d%3=2) : ¬d^2∣padicValNat 2 n := by
  let a := padicValNat 2 n
  let L := a.primeFactorsList.filter (fun p => p%3=2)
  have mul := multiplicity hn ha hs
  have sub : (({5,y}:Finset ℕ).filter fun p => p%3=2 ∧ p≠5) ⊆ {y} := by
    intro p hp
    obtain ⟨hp,h⟩ := Finset.mem_filter.mp hp
    simpa [h.2] using hp
  have le : L.length ≤ 1 := mul.trans (by simpa only [Finset.card_singleton] using Finset.card_le_card sub)
  have hc : L.count d ≤ L.length := List.count_le_length
  have eq : L.count d=a.factorization d := by
    dsimp [L]
    rw [List.count_filter (p:=fun p : ℕ => decide (p%3=2)) (by simp [h3]),Nat.primeFactorsList_count_eq]
  intro bad
  have := (hd.pow_dvd_iff_le_factorization (show a≠0 by dsimp [a]; omega)).mp bad
  omega

/-- A common odd prime of an exponent and its power-plus-one source repeats in that source. -/
theorem common_square {p a b : ℕ} (hp : p.Prime) (ho : Odd p) (ha : p∣a)
    (hs : p∣b^a+1) : p^2∣b^a+1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨c,hc⟩ := ha
  have hcast := (ZMod.natCast_eq_zero_iff (b^a+1) p).mpr hs
  push_cast at hcast
  rw [hc,mul_comm p c,pow_mul,ZMod.pow_card] at hcast
  have old : p∣b^c+1 := (ZMod.natCast_eq_zero_iff _ p).mp (by push_cast; exact hcast)
  obtain ⟨Q,hQ,rule⟩ := shell (x:=b^c) ho
  have qq := Nat.dvd_of_mod_eq_zero ((rule p old).trans (Nat.mod_self p))
  rw [hc,mul_comm p c,pow_mul,hQ,pow_two]
  exact Nat.mul_dvd_mul old qq

theorem coprime_binary {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : Odd (padicValNat 2 n)) (hy : ¬y∣padicValNat 2 n)
    (rep : ∀ p : ℕ, p.Prime → p≠2 → p^2∣n → p=5 ∨ p=y) :
    (padicValNat 2 n).Coprime (2^(padicValNat 2 n)+1) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hpb
  have hpo := ha.of_dvd_nat hpa
  have hp2 : p≠2 := by have := Nat.odd_iff.mp hpo; omega
  have sq := common_square hp hpo hpa hpb
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hpn := ((cop2 hp hp2).pow_left 2).dvd_of_dvd_mul_left
    (dvd_two_mul_of_src hn htwo (by rw [fact2_eq,add_comm];exact sq))
  rcases rep p hp hp2 hpn with rfl|rfl
  · exact no_five ha hpb
  · exact hy hpa

theorem coprime_quotient {x d Q : ℕ} (ho : Odd d) (hc : d.Coprime (x^d+1))
    (eq : x^d+1=(x+1)*Q) : (x+1).Coprime Q := by
  obtain ⟨Z,hZ,rule⟩ := shell (x:=x) ho
  have zz : Z=Q := Nat.eq_of_mul_eq_mul_left (by omega : 0<x+1) (hZ.symm.trans eq)
  subst Z
  apply Nat.coprime_of_dvd
  intro p hp hpx hpQ
  have hpd := Nat.dvd_of_mod_eq_zero ((rule p hpx).symm.trans (Nat.mod_eq_zero_of_dvd hpQ))
  exact hp.not_dvd_one (hc ▸ Nat.dvd_gcd hpd (eq ▸ hpx.trans (dvd_mul_right ..)))

/-- Once the binary exponent is d*m and the order witness y is the other repeated prime,
the complementary source is coprime to the old source and supported on primes 1 modulo 3. -/
theorem split_source {n d m y : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (ha : padicValNat 2 n % 2=1) (hm : padicValNat 2 n=d*m)
    (hy : ¬y∣padicValNat 2 n) (hyold : y∣2^d+1) (hset : S={5,y})
    (hS : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (res : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉S → p%3=1) :
    (padicValNat 2 n).Coprime (2^(padicValNat 2 n)+1) ∧
    ∃ Q : ℕ, 2^(padicValNat 2 n)+1=(2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p∣Q → p%3=1 := by
  have hao := Nat.odd_iff.mpr ha
  have hc := coprime_binary hn hao hy (fun p hp hp2 h => by
    have mem := (hS p).mpr ⟨hp,hp2,h⟩
    simpa only [hset,Finset.mem_insert,Finset.mem_singleton] using mem)
  have md : m∣padicValNat 2 n := hm ▸ dvd_mul_left m d
  have dd : d∣padicValNat 2 n := hm ▸ dvd_mul_right d m
  have mo := hao.of_dvd_nat md
  have hdo := hao.of_dvd_nat dd
  obtain ⟨Q,hQ,-⟩ := shell (x:=2^d) mo
  have eq : 2^(padicValNat 2 n)+1=(2^d+1)*Q := by simpa only [hm,pow_mul] using hQ
  have mc := hc.coprime_dvd_left md
  rw [hm,pow_mul] at mc
  have cQ := coprime_quotient mo mc hQ
  refine ⟨hc,Q,eq,cQ,?_⟩
  intro p hp hpd
  have fresh : ¬p∣2^d+1 := fun h => hp.not_dvd_one (cQ ▸ Nat.dvd_gcd h hpd)
  have div := hpd.trans (show Q∣2^(padicValNat 2 n)+1 from eq ▸ dvd_mul_left ..)
  have hp2 : p≠2 := by rintro rfl; have := dvd_pow_self 2 hao.pos.ne';omega
  have hp3 : p≠3 := fun e => fresh (e ▸ (by simpa only [one_pow] using hdo.nat_add_dvd_pow_add_pow 2 1))
  have ne5 : p≠5 := fun e => no_five hao (e ▸ div)
  have ney : p≠y := fun e => fresh (e ▸ hyold)
  have htwo := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have hpn := (cop2 hp hp2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn htwo (by rw [fact2_eq,add_comm];exact div))
  exact res p (Nat.mem_primeFactors.mpr ⟨hp,hpn,hn.2.ne'⟩) hp2 hp3 (by simp [hset,ne5,ney])
end SquareBinaryIndex


/- Uniqueness of the residue-two prime index when five is repeated. -/
namespace ResidueIndex
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)

private theorem full {S : Finset ℕ} (hc : S.card = 2) {x y : ℕ}
    (hx : x∈S) (hy : y∈S) (hxy : x≠y) : S=({x,y} : Finset ℕ) := by
  apply Eq.symm
  apply Finset.eq_of_subset_of_card_le
  · simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using And.intro hx hy
  · simp [hc, hxy]

theorem unique {a n : ℕ} {S : Finset ℕ} (hc : S.card=2) (h5 : 5∈S)
    (ha : a%2=1) (hindex : ∃ d : ℕ, d.Prime ∧ d%3=2 ∧ d∣a)
    (hw : ∀ d : ℕ, d.Prime → d∣a → d%3=2 → ∃ r∈S, r%3=2 ∧ Even (n.factorization r) ∧
      orderOf (2 : ZMod r) = 2*d ∧ 2*d+1≤r ∧ r∣2^d+1) :
    ∃ d y : ℕ, d.Prime ∧ d%3=2 ∧ d∣a ∧ S=({5,y} : Finset ℕ) ∧
      y%3=2 ∧ Even (n.factorization y) ∧ orderOf (2 : ZMod y) = 2*d ∧
      2*d+1≤y ∧ y∣2^d+1 ∧
      ∀ t : ℕ, t.Prime → t∣a → t%3=2 → t=d := by
  have big {t : ℕ} (ht : t.Prime) (htd : t∣a) (h3 : t%3=2) : 5 ≤ t := by
    have x := ht.two_le
    have ne : t≠2 := by rintro rfl; omega
    omega
  obtain ⟨d,hd,hr,hdvd⟩ := hindex
  obtain ⟨y,hyS,hy3,he,ho,hybig,hyb⟩ := hw d hd hdvd hr
  have hd5 := big hd hdvd hr
  have hset := full hc h5 hyS (by omega)
  refine ⟨d,y,hd,hr,hdvd,hset,hy3,he,ho,hybig,hyb,?_⟩
  intro t ht hta ht3
  have ht5 := big ht hta ht3
  obtain ⟨z,hz,_,_,hzord,hzbig,_⟩ := hw t ht hta ht3
  rw [hset] at hz
  simp only [Finset.mem_insert,Finset.mem_singleton] at hz
  rcases hz with rfl | rfl <;> omega

theorem cofactor {a d : ℕ} (ha : a%2=1) (h3 : ¬3∣a) (hd3 : d%3=2)
    (hdvd : d∣a) (hsq : ¬ d^2∣a)
    (hu : ∀ t : ℕ, t.Prime → t∣a → t%3=2 → t=d) :
    ∃ m : ℕ, a=d*m ∧ ¬d∣m ∧ m%6=1 ∧
      (∀ t : ℕ, t.Prime → t∣m → t%3=1) ∧ a%6=5 := by
  obtain ⟨m,hm⟩ := hdvd
  have hd : ¬d∣m := by
    intro h
    exact hsq (hm ▸ (by simpa only [pow_two] using Nat.mul_dvd_mul_left d h))
  have h3m : ¬3∣m := fun h => h3 (h.trans (hm ▸ dvd_mul_left m d))
  have hall (q : ℕ) (hq : q.Prime) (hqm : q∣m) : q%3=1 := by
    have hqa : q∣a := hqm.trans (hm ▸ dvd_mul_left m d)
    by_contra h
    have hn0 : q%3≠0 := by
      intro hh
      exact h3 ((Nat.dvd_of_mod_eq_zero hh).trans hqa)
    have eq := hu q hq hqa (by omega)
    exact hd (eq ▸ hqm)
  have hm3 : m%3=1 := by
    by_contra h
    have hnon : m%3≠0 := fun hh => h3m (Nat.dvd_of_mod_eq_zero hh)
    obtain ⟨q,hq,hdm,hqr⟩ := exists_prime_mod3 m (by omega)
    have := hall q hq hdm
    omega
  have hm2 : m%2=1 := by
    have hr : a%2=(d%2*(m%2))%2 := by rw [hm,Nat.mul_mod]
    by_contra h; have h0 : m%2=0 := by omega
    simp [h0,ha] at hr
  have ha3 : a%3=2 := by rw [hm,Nat.mul_mod,hd3,hm3]
  exact ⟨m,hm,hd,by omega,hall,by omega⟩
end ResidueIndex

namespace ResidueIndex

/-- The first four prime indices have a single possible exceptional partner. -/
theorem fixed_partner {d y : ℕ} (hp : y.Prime) (hy : y%3=2) (hd : y∣2^d+1) :
    (d=5 → y=11) ∧ (d=11 → y=683) ∧ (d=17 → y=43691) ∧ (d=23 → y=2796203) := by
  have pin (c : ℕ) (hc : c.Prime) (eq : 2^d+1=3*c) : y=c := by
    rw [eq] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · have := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h
      omega
    · exact (Nat.prime_dvd_prime_iff_eq hp hc).mp h
  refine ⟨?_,?_,?_,?_⟩ <;> rintro rfl <;> apply pin <;> norm_num1
end ResidueIndex

/- The binary factor supplies the exceptional repeated prime to odd order. -/
namespace ResidueSupply
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1 (fact2_eq cop2 dvd_two_mul_of_src fact_pos)

private theorem no_five {a : ℕ} (ha : a%2=1) : ¬5∣2^a+1 := by
  have hperiod : (2^4:ℕ) ≡ 1 [MOD 5] := by decide
  have hh := hperiod.pow (a/4)
  rw [←pow_mul,one_pow] at hh
  have hm : 2^a ≡ 2^(a%4) [MOD 5] := by
    calc 2^a = 2^(4*(a/4))*2^(a%4) := by rw [←pow_add]; congr 1; omega
         _ ≡ 1*2^(a%4) [MOD 5] := hh.mul_right _
         _ = 2^(a%4) := one_mul _
  intro hd
  have hx : (2^a+1)%5 = 0 := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod] at hx
  change 2^a%5=2^(a%4)%5 at hm
  rcases (show a%4=1 ∨ a%4=3 by omega) with h|h <;> rw [h] at hm <;> norm_num at hm hx <;> omega

private theorem binary_mod_nine {a : ℕ} (ha : a%6=5) : (2^a+1)%9=6 := by
  have h : (2^6:ℕ) ≡ 1 [MOD 9] := by decide
  have h' := h.pow (a/6)
  rw [←pow_mul,one_pow] at h'
  have hm : 2^a ≡ 32 [MOD 9] := by
    calc 2^a = 2^(6*(a/6))*32 := by rw [show 32=(2:ℕ)^5 by decide, ←pow_add]; congr 1; omega
         _ ≡ 1*32 [MOD 9] := h'.mul_right _
         _ = 32 := by decide
  exact hm.add_right 1

theorem odd_multiplicity {N y : ℕ} (hN : N%3=2) (hy : y.Prime) (hy3 : y%3=2)
    (hall : ∀ r : ℕ, r.Prime → r∣N → r%3=2 → r=y) : Odd (N.factorization y) := by
  let m := N / y^(N.factorization y)
  have hN0 : N≠0 := by omega
  have hm : y^(N.factorization y)*m=N := Nat.ordProj_mul_ordCompl_eq_self N y
  have hmY : ¬y∣m := Nat.not_dvd_ordCompl hy hN0
  have hmD : m∣N := hm ▸ dvd_mul_left _ _
  have hm3 : m%3=1 := by
    by_contra hh
    have h0 : m%3≠0 := by
      intro h
      have dd := (Nat.dvd_of_mod_eq_zero h).trans hmD
      omega
    obtain ⟨p,hp,hd,hr⟩ := exists_prime_mod3 m (by omega)
    exact hmY (hall p hp (hd.trans hmD) hr ▸ hd)
  by_contra hnot
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp hnot
  have hy2 : y^2 ≡ 1 [MOD 3] := by
    change y^2%3=1%3
    rw [pow_two,Nat.mul_mod,hy3]
  have hpow := hy2.pow k
  rw [one_pow,←pow_mul,show 2*k=N.factorization y by omega] at hpow
  have h := congrArg (· %3) hm
  change y^(N.factorization y)%3=1%3 at hpow
  rw [Nat.mul_mod,hm3,hpow,hN] at h
  contradiction

theorem binary_odd {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (ha : padicValNat 2 n %6=5)
    (hp : y.Prime) (hy : y%3=2) (hy3 : y≠3)
    (hres : ∀ p∈n.primeFactors,p≠2 → p≠3 → p∉({5,y} : Finset ℕ) → p%3=1) :
    Odd ((2^padicValNat 2 n+1).factorization y) := by
  let a := padicValNat 2 n
  let N := (2^a+1)/3
  have h9 := binary_mod_nine ha
  change (2^a+1)%9=6 at h9
  have heq : 3*N=2^a+1 := by dsimp [N]; omega
  have hN : N%3=2 := by dsimp [N]; omega
  have hall (r : ℕ) (hr : r.Prime) (hd : r∣N) (hr3 : r%3=2) : r=y := by
    have hseed := hd.trans (heq ▸ dvd_mul_left N 3)
    have ha1 : 1≤a := by dsimp [a]; omega
    have h2dvd : 2∣2^a := dvd_pow_self 2 (by omega)
    have hr2 : r≠2 := by rintro rfl; omega
    have hbin := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
    have hrn := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn hbin (by rw [fact2_eq,add_comm]; exact hseed))
    have hset : r∈({5,y}:Finset ℕ) := by
      by_contra ho
      have := hres r (Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩) hr2 (by omega) ho
      omega
    have h5 : r≠5 := by rintro rfl; exact no_five (by dsimp [a]; omega) hseed
    simpa [h5] using hset
  have hodd := odd_multiplicity hN hp hy hall
  change Odd ((2^a+1).factorization y)
  rw [←heq,Nat.factorization_mul (by decide) (by omega : N≠0),Finsupp.add_apply]
  simpa [Nat.Prime.factorization Nat.prime_three,Finsupp.single_apply,hy3,Ne.symm hy3] using hodd

theorem extra_source {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : y.Prime)
    (hy2 : y≠2) (he : Even (n.factorization y))
    (hb : Odd ((2^padicValNat 2 n+1).factorization y)) :
    ∃ r ∈ n.primeFactors, r≠2 ∧ r≠y ∧ y∣1+r^n.factorization r := by
  let T := n.primeFactors.erase 2
  let f := fun r : ℕ => 1+r^n.factorization r
  have ht : 2∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have E : (2^padicValNat 2 n+1)*(∏ r∈T,f r)=2*n := by
    have hh := Finset.mul_prod_erase n.primeFactors f ht
    rw [←prod_eq_two_mul hn]
    simpa only [T,f,fact2_eq,add_comm (2^padicValNat 2 n) 1] using hh
  by_contra hh
  have hnoy : ¬ y∣∏ r∈T,f r := by
    intro h
    obtain ⟨r,hr,hd⟩ := (Prime.dvd_finsetProd_iff hp.prime _).mp h
    obtain ⟨hr2,hrn⟩ := Finset.mem_erase.mp hr
    by_cases hrey : r=y
    · subst r
      have hpos := fact_pos hrn
      have hdiv := dvd_pow_self y (show n.factorization y≠0 by omega)
      change y∣1+y^n.factorization y at hd
      have h1 := (Nat.dvd_add_left hdiv).mp hd
      exact hp.not_dvd_one h1
    · exact hh ⟨r,hrn,hr2,hrey,hd⟩
  have prod0 : (∏ r∈T,f r)≠0 := Finset.prod_ne_zero_iff.mpr (fun r _ => by dsimp [f]; omega)
  have eq := congrArg (fun z : ℕ => z.factorization y) E
  change ((2^padicValNat 2 n+1)*(∏ r∈T,f r)).factorization y=(2*n).factorization y at eq
  rw [Nat.factorization_mul (by positivity) prod0,Nat.factorization_mul (by decide) hn.2.ne',
      Finsupp.add_apply,Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hnoy,
      Nat.factorization_eq_zero_of_not_dvd (show ¬ y∣2 from fun h =>
        hy2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),zero_add,add_zero] at eq
  exact (Nat.not_even_iff_odd.mpr hb) (eq.symm ▸ he)

/-- The five-source supplies an even valuation to the exceptional base. -/
theorem five_even {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : y.Prime)
    (hy : y%3=2) (hy2 : y≠2) (h5 : 5∈n.primeFactors) (he : Even (n.factorization 5))
    (hres : ∀ p∈n.primeFactors, p≠2 → p≠3 → p∉({5,y}:Finset ℕ) → p%3=1) :
    Even ((1+5^n.factorization 5).factorization y) := by
  let F := 1+5^n.factorization 5
  let N := F/2
  obtain ⟨k,hk⟩ := he
  have h12 : F%12=2 := by
    have hz : (5^2 : ℕ) ≡ 1 [MOD 12] := by decide
    have hh := hz.pow k
    rw [←pow_mul,one_pow] at hh
    have hb : F=1+5^(2*k) := by dsimp [F]; congr 2; omega
    rw [hb,Nat.add_mod]; change 5^(2*k)%12=1%12 at hh; rw [hh]; decide
  have hFN : F=2*N := by dsimp [N]; omega
  have hN : N%3=1 := by dsimp [N]; omega
  have hnodd : N%2=1 := by dsimp [N]; omega
  have hall (r : ℕ) (hr : r.Prime) (hrN : r∣N) (hr3 : r%3=2) : r=y := by
    have hrF : r∣F := hFN ▸ hrN.trans (dvd_mul_left ..)
    have hr2 : r≠2 := by rintro rfl; omega
    have hr5 : r≠5 := by
      rintro rfl
      have hpos := fact_pos h5
      have hv : 5∣5^n.factorization 5 := dvd_pow_self _ (by omega)
      exact (by dsimp [F] at hrF; omega)
    have hrn := (cop2 hr hr2).dvd_of_dvd_mul_left (dvd_two_mul_of_src hn h5 hrF)
    by_contra h
    have hh := hres r (Nat.mem_primeFactors.mpr ⟨hr,hrn,hn.2.ne'⟩) hr2 (by omega) (by simp [hr5,h])
    omega
  have hprod : (N*y)%3=2 := by rw [Nat.mul_mod,hN,hy]
  have hh := odd_multiplicity hprod hp hy (fun r hr hd h3 => by
    rcases hr.dvd_mul.mp hd with h|h
    · exact hall r hr h h3
    · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp h)
  rw [Nat.factorization_mul (by omega) hp.ne_zero,Finsupp.add_apply,hp.factorization_self] at hh
  change Even (F.factorization y)
  rw [hFN,Nat.factorization_mul (by decide) (by omega),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (show ¬y∣2 from fun h => hy2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)),zero_add]
  exact Nat.even_iff.mpr (by have := Nat.odd_iff.mp hh; omega)

/-- An ordinary, simple odd prime must supply the exceptional base. -/
theorem ordinary_source {n y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (hp : y.Prime)
    (hy2 : y≠2) (h5 : 5∈n.primeFactors) (he : Even (n.factorization y))
    (hb : Odd ((2^padicValNat 2 n+1).factorization y))
    (hf : Even ((1+5^n.factorization 5).factorization y))
    (hS : ∀ r, r∈({5,y}:Finset ℕ) ↔ r.Prime ∧ r≠2 ∧ r^2∣n) :
    ∃ r∈n.primeFactors, r≠2 ∧ r≠5 ∧ r≠y ∧ n.factorization r=1 ∧
      Odd ((r+1).factorization y) ∧ y∣r+1 ∧ 2*y≤r+1 := by
  classical
  let f := fun r : ℕ => 1+r^n.factorization r
  let T := (n.primeFactors.erase 2).erase 5
  have h2 := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,two_dvd_of_isUnitaryPerfect hn,hn.2.ne'⟩
  have h5' : 5∈n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨by decide,h5⟩
  have eq : (2^padicValNat 2 n+1)*(f 5*(∏ r∈T,f r))=2*n := by
    have hh := Finset.mul_prod_erase n.primeFactors f h2
    rw [←prod_eq_two_mul hn, ←hh, ←Finset.mul_prod_erase _ f h5']
    simp [T,f,fact2_eq,add_comm]
  have hfn (r) : f r≠0 := by dsimp [f]; omega
  have hprod := Finset.prod_ne_zero_iff.mpr (fun r (_ : r∈T) => hfn r)
  have h := congrArg (fun z : ℕ => z.factorization y) eq
  change ((2^padicValNat 2 n+1)*(f 5*∏ r∈T,f r)).factorization y=(2*n).factorization y at h
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero (hfn _) hprod),
    Nat.factorization_mul (hfn _) hprod,Nat.factorization_mul (by decide) hn.2.ne'] at h
  simp only [Finsupp.add_apply] at h
  rw [Nat.factorization_eq_zero_of_not_dvd (show ¬y∣2 from fun hd => hy2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd))] at h
  simp only [zero_add] at h
  have hOdd : Odd ((∏ r∈T,f r).factorization y) := by
    change Even ((f 5).factorization y) at hf
    apply Nat.odd_iff.mpr
    have := Nat.odd_iff.mp hb
    have := Nat.even_iff.mp he
    have := Nat.even_iff.mp hf
    omega
  have hex : ∃ r∈T, Odd ((f r).factorization y) := by
    by_contra! hall
    apply (Nat.not_even_iff_odd.mpr hOdd)
    rw [Nat.factorization_prod_apply (fun r _ => hfn r)]
    exact Finset.even_sum _ (fun r hr => Nat.not_odd_iff_even.mp (hall r hr))
  obtain ⟨r,hr,ho⟩ := hex
  obtain ⟨hr5,hr⟩ := Finset.mem_erase.mp hr
  obtain ⟨hr2,hr⟩ := Finset.mem_erase.mp hr
  have hd : y∣f r := by
    by_contra hh
    rw [Nat.factorization_eq_zero_of_not_dvd hh] at ho
    simp at ho
  have hry : r≠y := by
    intro hEq
    subst r
    have hpow := dvd_pow_self y (show n.factorization y≠0 by have := fact_pos hr; omega)
    dsimp [f] at hd
    exact hp.not_dvd_one ((Nat.dvd_add_left hpow).mp hd)
  have hrp := Nat.prime_of_mem_primeFactors hr
  have he1 : n.factorization r=1 := by
    have hpos := fact_pos hr
    by_contra! hx
    have hmem := (hS r).mpr ⟨hrp,hr2,(hrp.pow_dvd_iff_le_factorization hn.2.ne').mpr (by omega)⟩
    simp [hr5,hry] at hmem
  simp only [f,he1,pow_one,add_comm 1 r] at hd ho
  refine ⟨r,hr,hr2,hr5,hry,he1,ho,hd,?_⟩
  obtain ⟨k,hk⟩ := hd
  have hodd := hrp.eq_two_or_odd.resolve_left hr2
  have hyodd := hp.eq_two_or_odd.resolve_left hy2
  have hk2 : 2≤k := by
    by_contra! hh
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl
    · simp at hk
    · rw [mul_one] at hk
      omega
  have := Nat.mul_le_mul_left y hk2
  omega

end ResidueSupply

namespace ResidueSupply
/-- The multiplier supplied by a simple odd prime is four modulo six. -/
theorem supplier_stride {r y : ℕ} (hr : r%3=1) (hr2 : Odd r) (hy : y%3=2)
    (hy2 : Odd y) (hd : y∣r+1) : ∃ k : ℕ, k%6=4 ∧ r+1=y*k ∧ 4*y≤r+1 := by
  obtain ⟨k,hk⟩ := hd
  have h3 := congrArg (·%3) hk
  rw [Nat.add_mod,Nat.mul_mod,hr,hy] at h3
  have h2 := congrArg (·%2) hk
  rw [Nat.add_mod,Nat.mul_mod,Nat.odd_iff.mp hr2,Nat.odd_iff.mp hy2] at h2
  have hm : k%6=4 := by omega
  refine ⟨k,hm,hk,?_⟩
  rw [hk,Nat.mul_comm y k]
  exact Nat.mul_le_mul_right y (by omega : 4≤k)
end ResidueSupply

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1

/-- The exceptional binary index is five. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (d = 5 ∧ y = 11) → a ≤ A

/-- The exceptional index is eleven, seventeen, or twenty-three. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    ((d = 11 ∧ y = 683) ∨ (d = 17 ∧ y = 43691) ∨ (d = 23 ∧ y = 2796203)) → a ≤ A

/-- The exceptional prime index is at least one hundred and one. -/
def H3 : Prop :=
  ∃ A : ℕ, ∀ n a d m y : ℕ, Erdos1052.IsUnitaryPerfect n → a = padicValNat 2 n →
    (∀ p, p ∈ ({5,y} : Finset ℕ) ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n) →
    n.factorization 3 = 1 → a = d*m → a % 6 = 5 → d.Prime → d % 3 = 2 →
    ¬ d ∣ m → m % 6 = 1 → (∀ t : ℕ, t.Prime → t ∣ m → t % 3 = 1 ∧ 312 < t) →
    (d ≤ 23 → 313 ≤ m) →
    (∀ u : ℕ, u ∣ m → ∀ p : ℕ, p.Prime → p ≠ 3 → p ∣ 2^u+1 → p % 3 = 1) →
    y.Prime → y % 3 = 2 → 2*d+1 ≤ y → orderOf (2 : ZMod y) = 2*d → y ∣ 2^d+1 →
    Even (n.factorization 5) → Even (n.factorization y) →
    (6 ≤ n.factorization 5 → n.factorization 5 % 4 = 2 → d = 5 ∧ y = 11) →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → p ∉ ({5,y} : Finset ℕ) → p % 3 = 1) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ 5 ∣ 1+r^n.factorization r) →
    a.Coprime (2^a+1) →
    (∃ Q : ℕ, 2^a+1 = (2^d+1)*Q ∧ (2^d+1).Coprime Q ∧
      ∀ p : ℕ, p.Prime → p ∣ Q → p % 3 = 1) →
    Odd ((2^a+1).factorization y) →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ r ≠ 5 ∧ r ≠ y ∧ n.factorization r = 1 ∧
      Odd ((r+1).factorization y) ∧ ∃ k : ℕ, k%6 = 4 ∧ r+1 = y*k ∧ 4*y ≤ r+1) →
    (101 ≤ d) → a ≤ A

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2.H2 := by
  rintro ⟨A₁,h₁⟩ ⟨A₂,h₂⟩ ⟨A₃,h₃⟩
  refine ⟨max 23 (max A₁ (max A₂ A₃)), ?_⟩
  intro n hn S hS hc _ _ h3 ha hnot3 hex hw _ hr heven hsrc
  set a := padicValNat 2 n with hA
  by_cases hlow : a < 24
  · exact (by omega : a ≤ 23).trans (le_max_left ..)
  have h5 := SixteenKernel.five_repeated hn hS hc h3 hr (by omega)
  obtain ⟨d,y,hd,hd3,hda,hset,hy3,hey,ho,hybig,hydiv,hu⟩ :=
    ResidueIndex.unique hc h5 ha hex hw
  have hyS : y∈S := by simp [hset]
  have hyp := (hS y).mp hyS
  have hns := SquareBinaryIndex.prime_square_free hn ha (hset ▸ hr) hd hd3
  obtain ⟨m,hm,hnd,hm6,hmp,ha6⟩ := ResidueIndex.cofactor ha hnot3 hd3 hda hns hu
  have hdy : d ≠ y := by omega
  have hny : ¬ y∣a := fun hh => hdy (hu y hyp.1 hh hy3).symm
  obtain ⟨hcp,hQ⟩ := SquareBinaryIndex.split_source hn ha hm hny hydiv hset hS hr
  have hrough (t : ℕ) (ht : t.Prime) (hmt : t∣m) : t%3=1 ∧ 312<t :=
    ⟨hmp t ht hmt,OrdinaryBinaryIndex.ordinary_large hn ha hm hd ho hy3 hnd hset hS hr ht (hmp t ht hmt) hmt⟩
  have hlarge (hle : d≤23) : 313 ≤ m := by
    have hmone : m≠1 := by
      intro hone
      rw [hone,mul_one] at hm
      omega
    obtain ⟨q,hq,hqm⟩ := Nat.exists_prime_and_dvd hmone
    obtain ⟨hq3,hq312⟩ := hrough q hq hqm
    have hql := Nat.le_of_dvd (by omega : 0 < m) hqm
    omega
  have hpure (u : ℕ) (hu : u∣m) (p : ℕ) (hpp : p.Prime) (hp3 : p≠3) (hb : p∣2^u+1) : p%3=1 :=
    OrdinaryBinaryIndex.pure_cofactor hn ha hm hnd ho hset hr hu hpp hp3 hb
  subst S
  have he5 := heven 5 h5 (by decide)
  have h5n := ((hS 5).mp h5).2.2
  have h5p : 5∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide,(by decide : 5∣5^2).trans h5n,hn.2.ne'⟩
  have hb := ResidueSupply.binary_odd hn ha6 hyp.1 hy3 (by omega) hr
  have hf := ResidueSupply.five_even hn hyp.1 hy3 hyp.2.1 h5p he5 hr
  have hd5 : 5≤d := by
    have := hd.two_le
    have h2 : d≠2 := by rintro rfl; omega
    omega
  have hcut (he : 6≤n.factorization 5) (cls : n.factorization 5%4=2) : d=5 ∧ y=11 :=
    BoundedPartners.only_eleven hn hS hr ha hd hd3 hda hy3 hybig hydiv (TwentyFour.second_bound hn hS hr (by omega) he cls)
  obtain ⟨r,hrn,hr2,hr5,hry,hr1,hro,hrd,-⟩ := ResidueSupply.ordinary_source hn hyp.1 hyp.2.1 h5p hey hb hf hS
  have hrp := Nat.prime_of_mem_primeFactors hrn
  have hr3 : r≠3 := by rintro rfl; have := Nat.le_of_dvd (by decide : 0<3+1) hrd; omega
  have hrmod := hr r hrn hr2 hr3 (by simp [hr5,hry])
  have hstride := ResidueSupply.supplier_stride hrmod (Nat.odd_iff.mpr (hrp.eq_two_or_odd.resolve_left hr2)) hy3 (Nat.odd_iff.mpr (hyp.1.eq_two_or_odd.resolve_left hyp.2.1)) hrd
  have hsup : ∃ q∈n.primeFactors,q≠2 ∧ q≠5 ∧ q≠y ∧ n.factorization q=1 ∧ Odd ((q+1).factorization y) ∧ ∃ k : ℕ, k%6=4 ∧ q+1=y*k ∧ 4*y≤q+1 :=
    ⟨r,hrn,hr2,hr5,hry,hr1,hro,hstride⟩
  have hs5 : ∃ r∈n.primeFactors,r≠2 ∧ r≠5 ∧ 5∣1+r^n.factorization r := by
    rcases hsrc 5 h5 with h|h
    · exact False.elim (ResidueSupply.no_five ha ((by decide : 5∣5^2).trans h))
    · exact h
  have hfix := ResidueIndex.fixed_partner hyp.1 hy3 hydiv
  have hsmall : d=5 ∨ d=11 ∨ d=17 ∨ d=23 ∨ 29≤d := by
    by_contra! hh
    obtain ⟨hne5,hne11,hne17,hne23,hlt⟩ := hh
    interval_cases d <;> omega
  rcases hsmall with h|h|h|h|h
  · have H := h₁ n a d m y hn hA hS h3 hm ha6 hd hd3 hnd hm6 hrough hlarge hpure hyp.1 hy3 hybig ho hydiv he5 hey hcut hr hs5 hcp hQ hb hsup ⟨h,hfix.1 h⟩
    omega
  · have H := h₂ n a d m y hn hA hS h3 hm ha6 hd hd3 hnd hm6 hrough hlarge hpure hyp.1 hy3 hybig ho hydiv he5 hey hcut hr hs5 hcp hQ hb hsup (Or.inl ⟨h,hfix.2.1 h⟩)
    omega
  · have H := h₂ n a d m y hn hA hS h3 hm ha6 hd hd3 hnd hm6 hrough hlarge hpure hyp.1 hy3 hybig ho hydiv he5 hey hcut hr hs5 hcp hQ hb hsup (Or.inr (Or.inl ⟨h,hfix.2.2.1 h⟩))
    omega
  · have H := h₂ n a d m y hn hA hS h3 hm ha6 hd hd3 hnd hm6 hrough hlarge hpure hyp.1 hy3 hybig ho hydiv he5 hey hcut hr hs5 hcp hQ hb hsup (Or.inr (Or.inr ⟨h,hfix.2.2.2 h⟩))
    omega
  · have H := h₃ n a d m y hn hA hS h3 hm ha6 hd hd3 hnd hm6 hrough hlarge hpure hyp.1 hy3 hybig ho hydiv he5 hey hcut hr hs5 hcp hQ hb hsup (BoundedPartners.index_window hn hS hr ha hd hd3 hda hy3 hydiv h)
    omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H2_R2_H2_R1
