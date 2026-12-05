import OMAStatements.S_oeis_a272771

open OMA.S_oeis_a272771

private theorem divisorCount_lt_double {k : ℕ} (hk : 0 < k) :
    divisorCount k < divisorCount (2 * k) := by
  -- Doubling injects the divisors into the larger set and misses 1.
  let doubled := k.divisors.image (fun d => 2 * d)
  have hcard : doubled.card = k.divisors.card :=
    Finset.card_image_iff.mpr (fun x _ y _ hxy => by omega)
  have hsubset : doubled ⊆ (2 * k).divisors := by
    intro d hd
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨Nat.mul_dvd_mul_left 2 (Nat.dvd_of_mem_divisors he), by omega⟩
  have hone : 1 ∉ doubled := by
    intro h
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp h
    omega
  have hproper : doubled ⊂ (2 * k).divisors :=
    (Finset.ssubset_iff_of_subset hsubset).mpr
      ⟨1, Nat.one_mem_divisors.mpr (by omega), hone⟩
  simpa only [divisorCount, hcard] using Finset.card_lt_card hproper

private theorem interval_le_of_global_maximizer {p k : ℕ} (hk : 1 ≤ k)
    (hmax : ∀ j ∈ Finset.Icc 1 (2 * p), divisorCount j ≤ divisorCount k) :
    p ≤ k := by
  by_contra! hkp
  have hd : 2 * k ∈ Finset.Icc 1 (2 * p) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  exact (not_lt_of_ge (hmax _ hd)) (divisorCount_lt_double hk)

private theorem a_isMaximizer (n : ℕ) : isMaximizer (prime n) (a n) := by
  classical
  unfold a
  exact Nat.find_spec _

private theorem a_le_of_isMaximizer {n k : ℕ} (hk : isMaximizer (prime n) k) :
    a n ≤ k := by
  classical
  unfold a
  exact Nat.find_min' _ hk

theorem OMA.solution : type_of% @OMA.S_oeis_a272771.main := by
  intro n _
  have hp : (prime n).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have hp2 := hp.two_le
  obtain ⟨ha_mem, ha_max⟩ := a_isMaximizer n
  obtain ⟨ha_lo, ha_hi⟩ := Finset.mem_Icc.mp ha_mem
  have ha_count : divisorCount (prime n) < divisorCount (a n) :=
    (divisorCount_lt_double hp.pos).trans_le
      (ha_max _ (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩))
  have hp_count : divisorCount (prime n) = 2 := by
    rw [divisorCount, hp.divisors, Finset.card_pair]
    exact ne_of_lt (by omega)
  have ha4 : 4 ≤ a n := by
    by_contra! ha_lt
    have ha_small : a n = 2 ∨ a n = 3 := by omega
    have ha_two : divisorCount (a n) = 2 := by
      rcases ha_small with h | h <;> rw [h] <;> decide
    omega
  -- Every global maximizer lies in the prime interval, so the interval maximum is global.
  have hglobal_nonempty : (Finset.Icc 1 (2 * prime n)).Nonempty :=
    ⟨prime n, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
  obtain ⟨b, hb_mem, hb_max⟩ :=
    Finset.exists_max_image (Finset.Icc 1 (2 * prime n)) divisorCount hglobal_nonempty
  obtain ⟨hb_lo, hb_hi⟩ := Finset.mem_Icc.mp hb_mem
  have hb_interval : b ∈ Finset.Icc (prime n) (2 * prime n) :=
    Finset.mem_Icc.mpr ⟨interval_le_of_global_maximizer hb_lo hb_max, hb_hi⟩
  have ha_global : ∀ j ∈ Finset.Icc 1 (2 * prime n), divisorCount j ≤ divisorCount (a n) :=
    fun j hj => (hb_max j hj).trans (ha_max b hb_interval)
  refine ⟨ha4, by omega, ?_⟩
  intro j hj hj_lt
  by_contra! hj_count
  have hj_max : ∀ k ∈ Finset.Icc 1 (2 * prime n), divisorCount k ≤ divisorCount j :=
    fun k hk => (ha_global k hk).trans hj_count
  have hj_interval : j ∈ Finset.Icc (prime n) (2 * prime n) :=
    Finset.mem_Icc.mpr ⟨interval_le_of_global_maximizer hj hj_max, by omega⟩
  have hj_maximizer : isMaximizer (prime n) j :=
    ⟨hj_interval, fun k hk => (ha_max k hk).trans hj_count⟩
  exact (not_le_of_gt hj_lt) (a_le_of_isMaximizer hj_maximizer)
