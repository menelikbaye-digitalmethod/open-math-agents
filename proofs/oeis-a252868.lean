import OMAStatements.S_oeis_a252868

open OMA.S_oeis_a252868

namespace A252868Proof

private theorem eventually_large {a : ℕ → ℕ}
    (hi : Set.InjOn a {n | 1 ≤ n}) (B : ℕ) :
    ∃ N, ∀ n, N ≤ n → B < a n := by
  have hf : ({n | 1 ≤ n ∧ a n ≤ B} : Set ℕ).Finite :=
    ((Set.finite_le_nat B).subset (by rintro _ ⟨j, hj, rfl⟩; exact hj.2)).of_finite_image
      (hi.mono fun _ h => h.1)
  obtain ⟨N, hN⟩ := hf.bddAbove
  refine ⟨max 1 (N + 1), fun n hn => lt_of_not_ge fun h => ?_⟩
  have hn1 : 1 ≤ n := (le_max_left ..).trans hn
  have hle : n ≤ N := hN (show n ∈ ({n | 1 ≤ n ∧ a n ≤ B} : Set ℕ) from ⟨hn1, h⟩)
  omega

private theorem bounded_factors {m B : ℕ} (hm : Squarefree m)
    (h : ∀ p, Nat.Prime p → p ∣ m → p ≤ B) :
    m ≤ ∏ i ∈ Finset.range (B + 1), (i + 1) := by
  calc
    m = ∏ p ∈ m.primeFactors, p := (Nat.prod_primeFactors_of_squarefree hm).symm
    _ ≤ ∏ p ∈ m.primeFactors, (p + 1) := Finset.prod_le_prod' fun _ _ => Nat.le_succ _
    _ ≤ ∏ i ∈ Finset.range (B + 1), (i + 1) := by
      apply Finset.prod_le_prod_of_subset_of_one_le'
      · intro p hp
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)))
      · intros
        omega

private theorem weight_le_index {p m : ℕ} (hp : Nat.Prime p) (hd : p ∣ m) (hm : m ≠ 0) :
    2 ^ Nat.count Nat.Prime p ≤ index m :=
  Finset.single_le_sum (f := fun p => 2 ^ Nat.count Nat.Prime p)
    (fun _ _ => Nat.zero_le _) (Nat.mem_primeFactors.mpr ⟨hp, hd, hm⟩)

private theorem pair_coprime {p r : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hne : p ≠ r) : p.Coprime r :=
  hp.coprime_iff_not_dvd.mpr fun h => hne ((Nat.dvd_prime hr).mp h |>.resolve_left hp.ne_one)

private theorem pair_index_lt {p r q : ℕ} (hp : Nat.Prime p) (hr : Nat.Prime r)
    (hpr : p < r) (hrq : r < q) :
    index (p * r) < 2 ^ Nat.count Nat.Prime q := by
  have hc := pair_coprime hp hr hpr.ne
  have he := Nat.count_strict_mono hp hpr
  have hf := Nat.count_strict_mono hr hrq
  rw [index, hc.primeFactors_mul, hp.primeFactors, hr.primeFactors,
    Finset.singleton_union, Finset.sum_insert (by simpa using hpr.ne), Finset.sum_singleton]
  calc
    _ < 2 ^ Nat.count Nat.Prime r + 2 ^ Nat.count Nat.Prime r :=
      Nat.add_lt_add_right (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) he) _
    _ = 2 ^ (Nat.count Nat.Prime r + 1) := by rw [pow_succ]; omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hf

private theorem bounded_index {m K : ℕ} (hm : Squarefree m) (hk : index m ≤ K) :
    m ≤ ∏ i ∈ Finset.range (Nat.nth Nat.Prime K + 1), (i + 1) := by
  apply bounded_factors hm
  intro p hp hd
  apply (Nat.count_le_iff_le_nth Nat.infinite_setOfPred_prime).mp
  exact (Nat.lt_pow_self (by decide : 1 < (2 : ℕ))).le.trans
    ((weight_le_index hp hd hm.ne_zero).trans hk)

-- Once a missing value shares a prime with a sufficiently late term, it must also
-- share a prime with the next term. Otherwise the greedy rule would bound the next choice.
private theorem missing_tail {a : ℕ → ℕ} (ha : IsA252868 a)
    (hi : Set.InjOn a {n | 1 ≤ n}) (hs : ∀ n, 1 ≤ n → Squarefree (a n))
    (recurs : ∀ p, Nat.Prime p → ∀ N, ∃ n, N ≤ n ∧ p ∣ a n)
    {m : ℕ} (hm : Squarefree m) (hm1 : m ≠ 1) (hu : ∀ n, 1 ≤ n → a n ≠ m) :
    ∃ N, ∀ n, N ≤ n → ¬ m.Coprime (a n) := by
  obtain ⟨N, hN⟩ := eventually_large hi
    (∏ i ∈ Finset.range (Nat.nth Nat.Prime (index m) + 1), (i + 1))
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm1
  obtain ⟨s, hsn, hps⟩ := recurs p hp (max N 2)
  have hsN : N ≤ s := (le_max_left ..).trans hsn
  have hs2 : 2 ≤ s := (le_max_right ..).trans hsn
  refine ⟨s, fun n hn => ?_⟩
  induction n, hn using Nat.le_induction with
  | base => exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨p, hp, hd, hps⟩
  | succ n hn ih =>
    intro hc
    have h4 : 4 ≤ n + 2 := by omega
    have cand : Candidate a (n + 2) m := by
      refine ⟨hm, fun j hj _ => hu j hj, by simpa using ih, ?_⟩
      rwa [show n + 2 - 1 = n + 1 by omega]
    exact (not_le_of_gt (hN (n + 2) (by omega)))
      (bounded_index (hs _ (by omega)) ((ha.2 _ h4).2 _ cand))

private theorem prefix_bound (a : ℕ → ℕ) (N : ℕ) :
    ∃ B, ∀ j, j < N → a j ≤ B := by
  obtain ⟨B, hB⟩ := ((Set.finite_lt_nat N).image a).bddAbove
  exact ⟨B, fun j hj => hB ⟨j, hj, rfl⟩⟩

private theorem prime_recurs {a : ℕ → ℕ} (ha : IsA252868 a)
    (hi : Set.InjOn a {n | 1 ≤ n}) (hs : ∀ n, 1 ≤ n → Squarefree (a n))
    (adjacent : ∀ n, 2 ≤ n → (a n).Coprime (a (n + 1)))
    (p : ℕ) (hp : Nat.Prime p) (N : ℕ) : ∃ n, N ≤ n ∧ p ∣ a n := by
  by_contra! absent
  obtain ⟨A, hA⟩ := prefix_bound a N
  let C := max A p
  have large_factor (D : ℕ) : ∃ L, ∀ n, L ≤ n → ∃ r, Nat.Prime r ∧ r ∣ a n ∧ D < r := by
    obtain ⟨L, hL⟩ := eventually_large hi (∏ i ∈ Finset.range (D + 1), (i + 1))
    refine ⟨max L 1, fun n hn => ?_⟩
    by_contra! h
    exact (not_le_of_gt (hL n ((le_max_left ..).trans hn)))
      (bounded_factors (hs n ((le_max_right ..).trans hn)) h)
  obtain ⟨L, hL⟩ := large_factor C
  let T := max (L + 2) (N + 4)
  obtain ⟨B, hB⟩ := prefix_bound a T
  let D := max B C
  obtain ⟨U, hU⟩ := large_factor D
  have hex : ∃ n, 1 ≤ n ∧ ∃ q, Nat.Prime q ∧ q ∣ a n ∧ D < q :=
    ⟨max U 1, le_max_right .., hU _ (le_max_left ..)⟩
  classical
  -- At the first term with a prime above D, a smaller product can use p and a
  -- prime from two terms earlier. The large factor r also keeps that product out of the prefix.
  let n := Nat.find hex
  obtain ⟨hn, q, hq, hqd, hDq⟩ := Nat.find_spec hex
  change 1 ≤ n at hn
  change q ∣ a n at hqd
  have hT : T ≤ n := by
    by_contra! h
    exact (not_le_of_gt hDq) ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hs n hn).ne_zero) hqd).trans
      ((hB n h).trans (le_max_left ..)))
  have hL' : L ≤ n - 2 := by dsimp [T] at hT; omega
  have hN' : N ≤ n - 1 := by dsimp [T] at hT; omega
  have h4 : 4 ≤ n := by dsimp [T] at hT; omega
  obtain ⟨r, hr, hrd, hCr⟩ := hL (n - 2) hL'
  have hrD : r ≤ D := by
    by_contra! h
    exact Nat.find_min hex (show n - 2 < n by omega) ⟨by omega, r, hr, hrd, h⟩
  have hpr : p < r := (le_max_right ..).trans_lt hCr
  have hrn : ¬ r ∣ a (n - 1) := fun hd =>
    (by
      have hc := adjacent (n - 2) (by omega)
      rw [show n - 2 + 1 = n - 1 by omega] at hc
      exact (Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, hrd, hd⟩) hc)
  have cand : Candidate a n (p * r) := by
    refine ⟨(Nat.squarefree_mul (pair_coprime hp hr hpr.ne)).mpr
      ⟨hp.squarefree, hr.squarefree⟩, ?_, ?_, ?_⟩
    · intro j hj _ he
      have hd : p ∣ a j := he ▸ dvd_mul_right p r
      by_cases hjN : j < N
      · have hdr : r ∣ a j := he ▸ dvd_mul_left r p
        exact (not_le_of_gt hCr)
          ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hs j hj).ne_zero) hdr).trans
            ((hA j hjN).trans (le_max_left ..)))
      · exact absent j (by omega) hd
    · exact Nat.Prime.not_coprime_iff_dvd.mpr ⟨r, hr, dvd_mul_left r p, hrd⟩
    · exact (hp.coprime_iff_not_dvd.mpr (absent _ hN')).mul_left
        (hr.coprime_iff_not_dvd.mpr hrn)
  exact (not_lt_of_ge ((ha.2 n h4).2 _ cand))
    ((pair_index_lt hp hr hpr (hrD.trans_lt hDq)).trans_le
      (weight_le_index hq hqd (hs n hn).ne_zero))

private theorem pair_hit {p q x : ℕ} (hp : Nat.Prime p) (hq : Nat.Prime q)
    (h : ¬ (p * q).Coprime x) : p ∣ x ∨ q ∣ x := by
  by_contra! hn
  exact h ((hp.coprime_iff_not_dvd.mpr hn.1).mul_left (hq.coprime_iff_not_dvd.mpr hn.2))

private theorem missing_impossible {a : ℕ → ℕ} (ha : IsA252868 a)
    (hi : Set.InjOn a {n | 1 ≤ n}) (hs : ∀ n, 1 ≤ n → Squarefree (a n))
    (adjacent : ∀ n, 2 ≤ n → (a n).Coprime (a (n + 1)))
    {m : ℕ} (hm : Squarefree m) (hm1 : m ≠ 1) (hu : ∀ n, 1 ≤ n → a n ≠ m) :
    False := by
  have recurs := prime_recurs ha hi hs adjacent
  obtain ⟨N, hN⟩ := missing_tail ha hi hs recurs hm hm1 hu
  obtain ⟨B, hB⟩ := prefix_bound a N
  obtain ⟨p, hpB, hp⟩ := Nat.exists_infinite_primes (max B m + 1)
  obtain ⟨q, hpq, hq⟩ := Nat.exists_infinite_primes (p + 1)
  obtain ⟨r, hqr, hr⟩ := Nat.exists_infinite_primes (q + 1)
  -- Each pair product is missing because it is too large for the prefix and
  -- coprime to m. Each later term must then meet all three pairs.
  have pair_tail (s t : ℕ) (hsp : Nat.Prime s) (htp : Nat.Prime t)
      (hsB : max B m < s) (htB : max B m < t) (hne : s ≠ t) :
      ∃ L, ∀ n, L ≤ n → s ∣ a n ∨ t ∣ a n := by
    have hsf := (Nat.squarefree_mul (pair_coprime hsp htp hne)).mpr
      ⟨hsp.squarefree, htp.squarefree⟩
    have h1 : s * t ≠ 1 := fun he =>
      hsp.ne_one (Nat.dvd_one.mp (he ▸ dvd_mul_right s t))
    have hcm : (s * t).Coprime m := by
      have hnd (u : ℕ) (hu : m < u) : ¬ u ∣ m := fun hd =>
        (not_le_of_gt hu) (Nat.le_of_dvd (Nat.pos_of_ne_zero hm.ne_zero) hd)
      exact (hsp.coprime_iff_not_dvd.mpr (hnd s ((le_max_right ..).trans_lt hsB))).mul_left
        (htp.coprime_iff_not_dvd.mpr (hnd t ((le_max_right ..).trans_lt htB)))
    have hmissing : ∀ n, 1 ≤ n → a n ≠ s * t := by
      intro n hn he
      by_cases h : n < N
      · have hd : s ∣ a n := he ▸ dvd_mul_right s t
        exact (not_le_of_gt hsB)
          ((Nat.le_of_dvd (Nat.pos_of_ne_zero (hs n hn).ne_zero) hd).trans
            ((hB n h).trans (le_max_left ..)))
      · exact hN n (by omega) (he.symm ▸ hcm.symm)
    obtain ⟨L, hL⟩ := missing_tail ha hi hs recurs hsf h1 hmissing
    exact ⟨L, fun n hn => pair_hit hsp htp (hL n hn)⟩
  obtain ⟨I, hI⟩ := pair_tail p q hp hq (by omega) (by omega) (by omega)
  obtain ⟨J, hJ⟩ := pair_tail p r hp hr (by omega) (by omega) (by omega)
  obtain ⟨K, hK⟩ := pair_tail q r hq hr (by omega) (by omega) (by omega)
  let n := max 2 (max I (max J K))
  have hn : 2 ≤ n ∧ I ≤ n ∧ J ≤ n ∧ K ≤ n := by dsimp [n]; omega
  have cp := adjacent n hn.1
  have disjoint (s : ℕ) (hsp : Nat.Prime s) : ¬ (s ∣ a n ∧ s ∣ a (n + 1)) :=
    fun h => (Nat.Prime.not_coprime_iff_dvd.mpr ⟨s, hsp, h.1, h.2⟩) cp
  have hIp := hI n (by omega)
  have hJp := hJ n (by omega)
  have hKp := hK n (by omega)
  have hIn := hI (n + 1) (by omega)
  have hJn := hJ (n + 1) (by omega)
  have hKn := hK (n + 1) (by omega)
  have dp := disjoint p hp
  have dq := disjoint q hq
  have dr := disjoint r hr
  rcases hIp with hpn | hqn
  · have hqNext := hIn.resolve_left (fun h => dp ⟨hpn, h⟩)
    have hrNext := hJn.resolve_left (fun h => dp ⟨hpn, h⟩)
    exact hKp.elim (fun h => dq ⟨h, hqNext⟩) (fun h => dr ⟨h, hrNext⟩)
  · have hpNext := hIn.resolve_right (fun h => dq ⟨hqn, h⟩)
    have hrNext := hKn.resolve_left (fun h => dq ⟨hqn, h⟩)
    exact hJp.elim (fun h => dp ⟨h, hpNext⟩) (fun h => dr ⟨h, hrNext⟩)

end A252868Proof

open A252868Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a252868.main := by
  intro a ha
  have hs (n : ℕ) (hn : 1 ≤ n) : Squarefree (a n) := by
    by_cases h : n ≤ 3
    · rw [ha.1 n hn h]
      interval_cases n
      · exact squarefree_one
      · exact Nat.prime_two.squarefree
      · exact Nat.prime_three.squarefree
    · exact (ha.2 n (by omega)).1.1
  have distinct (j n : ℕ) (hj : 1 ≤ j) (hjn : j < n) : a j ≠ a n := by
    by_cases h : n ≤ 3
    · rw [ha.1 j hj (by omega), ha.1 n (by omega) h]
      omega
    · exact (ha.2 n (by omega)).1.2.1 j hj hjn
  have hi : Set.InjOn a {n | 1 ≤ n} := by
    intro j hj n hn he
    change 1 ≤ j at hj
    change 1 ≤ n at hn
    rcases lt_trichotomy j n with h | h | h
    · exact (distinct j n hj h he).elim
    · exact h
    · exact (distinct n j hn h he.symm).elim
  have adjacent (n : ℕ) (hn : 2 ≤ n) : (a n).Coprime (a (n + 1)) := by
    rcases eq_or_lt_of_le hn with rfl | h
    · rw [ha.1 2 (by decide) (by decide), ha.1 (2 + 1) (by decide) (by decide)]
      decide
    · have hc := (ha.2 (n + 1) (by omega)).1.2.2.2
      simpa using hc.symm
  refine ⟨hi, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨n, hn, rfl⟩
    exact hs n hn
  · intro m hm
    change Squarefree m at hm
    by_cases h : m = 1
    · exact ⟨1, show 1 ≤ (1 : ℕ) from le_rfl, (ha.1 1 le_rfl (by decide)).trans h.symm⟩
    · by_contra hu
      exact missing_impossible ha hi hs adjacent hm h
        (fun n hn he => hu ⟨n, hn, he⟩)
