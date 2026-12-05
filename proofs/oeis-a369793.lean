import OMAStatements.S_oeis_a369793

namespace OMA.S_oeis_a369793

private theorem semiperimeter_mem {k : ℕ} (hk : 0 < k) :
    semiperimeter k ∈ k.divisors.image (fun d => d + k / d) := by
  rw [semiperimeter, dif_neg (Nat.ne_of_gt hk)]
  exact Finset.min'_mem _ _

private theorem semiperimeter_realized {k : ℕ} (hk : 0 < k) :
    ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u * v = k ∧ u + v = semiperimeter k := by
  obtain ⟨d, hd, hsum⟩ := Finset.mem_image.mp (semiperimeter_mem hk)
  have harea := Nat.mul_div_cancel_left' (Nat.mem_divisors.mp hd).1
  have hu : 0 < d := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.ne_of_gt hk) (by simpa [h] using harea.symm)
  have hv : 0 < k / d := by
    apply Nat.pos_of_ne_zero
    intro h
    exact (Nat.ne_of_gt hk) (by simpa [h] using harea.symm)
  exact ⟨d, k / d, hu, hv, harea, hsum⟩

private theorem semiperimeter_pos {k : ℕ} (hk : 0 < k) : 0 < semiperimeter k := by
  obtain ⟨u, v, hu, _, _, h⟩ := semiperimeter_realized hk
  omega

private theorem semiperimeter_le {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    semiperimeter (u * v) ≤ u + v := by
  have hne := Nat.ne_of_gt (Nat.mul_pos hu hv)
  rw [semiperimeter, dif_neg hne]
  apply Finset.min'_le
  exact Finset.mem_image.mpr
    ⟨u, Nat.mem_divisors.mpr ⟨dvd_mul_right u v, hne⟩, by
      rw [Nat.mul_div_cancel_left v hu]⟩

private theorem semiperimeter_prime {p : ℕ} (hp : p.Prime) : semiperimeter p = p + 1 := by
  obtain ⟨d, hd, hsum⟩ := Finset.mem_image.mp (semiperimeter_mem hp.pos)
  rcases ((Nat.dvd_prime hp).mp (Nat.mem_divisors.mp hd).1) with rfl | rfl
  · simpa [Nat.add_comm] using hsum.symm
  · simpa [Nat.div_self hp.pos] using hsum.symm

private theorem area_le {k : ℕ} (hk : 0 < k) : k ≤ semiperimeter k ^ 2 / 4 := by
  obtain ⟨u, v, _, _, harea, hsum⟩ := semiperimeter_realized hk
  rw [← hsum, ← harea, Nat.le_div_iff_mul_le (by decide : 0 < 4)]
  zify
  nlinarith [sq_nonneg ((u : ℤ) - (v : ℤ))]

private theorem indegree_eq {n : ℕ} (hn : 0 < n) :
    (a n : ℕ∞) = {k : ℕ | Edge k n}.encard := by
  unfold a
  rw [← Set.encard_coe_eq_coe_finsetCard]
  congr 1
  ext k
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Icc, Set.mem_ofPred_eq, Edge]
  constructor
  · rintro ⟨⟨hk, _⟩, h⟩
    exact ⟨hk, hn, h⟩
  · rintro ⟨hk, _, h⟩
    exact ⟨⟨hk, h ▸ area_le hk⟩, h⟩

/-- Yuen's descent: above six a composite drops in one step and a prime in two. -/
private theorem descends {k : ℕ} (hk : 6 < k) :
    semiperimeter k < k ∨ semiperimeter (semiperimeter k) < k := by
  by_cases hp : k.Prime
  · right
    obtain ⟨m, hm⟩ := hp.odd_of_ne_two (by omega)
    have hfactor : k + 1 = 2 * (m + 1) := by omega
    rw [semiperimeter_prime hp, hfactor]
    exact (semiperimeter_le (by decide : 0 < 2) (Nat.succ_pos m)).trans_lt (by omega)
  · left
    obtain ⟨u, ⟨v, harea⟩, hu, hlt⟩ := Nat.exists_dvd_of_not_prime2 (by omega) hp
    have hv : 2 ≤ v := by
      by_contra! h
      interval_cases v <;> simp_all
    have hsum : 4 < u + v := by
      by_contra! h
      have huv : u = 2 ∧ v = 2 := by omega
      simp [huv.1, huv.2] at harea
      omega
    have hstrict : u + v < u * v := by
      zify at hu hv hsum ⊢
      nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hv)]
    exact harea.symm ▸ (semiperimeter_le (by omega) (by omega)).trans_lt hstrict

private theorem small_values :
    semiperimeter 1 = 2 ∧ semiperimeter 2 = 3 ∧ semiperimeter 3 = 4 ∧
    semiperimeter 4 = 4 ∧ semiperimeter 5 = 6 ∧ semiperimeter 6 = 5 := by
  decide

private def terminal (k : ℕ) : Prop := k = 4 ∨ k = 5 ∨ k = 6

private theorem terminal_step {k : ℕ} (hk : terminal k) : terminal (semiperimeter k) := by
  obtain ⟨_, _, _, h4, h5, h6⟩ := small_values
  rcases hk with rfl | rfl | rfl <;> simp [terminal, h4, h5, h6]

private theorem terminal_iterate {k : ℕ} (hk : terminal k) (t : ℕ) :
    terminal ((semiperimeter^[t]) k) := by
  induction t with
  | zero => exact hk
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact terminal_step ih

private theorem reaches_terminal (k : ℕ) (hk : 0 < k) :
    ∃ t : ℕ, terminal ((semiperimeter^[t]) k) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases hlarge : 6 < k
    · have hpos := semiperimeter_pos hk
      rcases descends hlarge with hd | hd
      · obtain ⟨t, ht⟩ := ih _ hd hpos
        exact ⟨t + 1, ht⟩
      · obtain ⟨t, ht⟩ := ih _ hd (semiperimeter_pos hpos)
        exact ⟨t + 2, ht⟩
    · have hsmall : k ≤ 6 := by omega
      obtain ⟨h1, h2, h3, _, _, _⟩ := small_values
      interval_cases k
      · refine ⟨3, ?_⟩
        simp [Function.iterate_succ_apply, h1, h2, h3, terminal]
      · refine ⟨2, ?_⟩
        simp [Function.iterate_succ_apply, h2, h3, terminal]
      · exact ⟨1, Or.inl h3⟩
      · exact ⟨0, Or.inl rfl⟩
      · exact ⟨0, Or.inr (Or.inl rfl)⟩
      · exact ⟨0, Or.inr (Or.inr rfl)⟩

private theorem terminal_of_periodic {k p : ℕ} (hk : 0 < k) (hp : 0 < p)
    (hper : Function.IsPeriodicPt semiperimeter p k) : terminal k := by
  obtain ⟨t, ht⟩ := reaches_terminal k hk
  have hle : t ≤ t * p := Nat.le_mul_of_pos_right t hp
  have hreturn : (semiperimeter^[t * p]) k = k := hper.const_mul t
  rw [← hreturn, ← Nat.sub_add_cancel hle, Function.iterate_add_apply]
  exact terminal_iterate ht _

private theorem cycle_edges (k n : ℕ) :
    CycleEdge k n ↔ (k = 4 ∧ n = 4) ∨ (k = 5 ∧ n = 6) ∨ (k = 6 ∧ n = 5) := by
  obtain ⟨_, _, _, h4, h5, h6⟩ := small_values
  constructor
  · rintro ⟨⟨hk, _, rfl⟩, t, ht⟩
    have hper : Function.IsPeriodicPt semiperimeter (t + 1) k := ht
    rcases terminal_of_periodic hk (Nat.succ_pos t) hper with rfl | rfl | rfl
    · exact Or.inl ⟨rfl, h4⟩
    · exact Or.inr (Or.inl ⟨rfl, h5⟩)
    · exact Or.inr (Or.inr ⟨rfl, h6⟩)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨⟨by decide, by decide, h4⟩, 0, rfl⟩
    · exact ⟨⟨by decide, by decide, h5⟩, 1, h6⟩
    · exact ⟨⟨by decide, by decide, h6⟩, 1, h5⟩

end OMA.S_oeis_a369793

open OMA.S_oeis_a369793 in
theorem OMA.solution : type_of% @OMA.S_oeis_a369793.main := by
  refine ⟨?_, fun _ hn => indegree_eq hn, cycle_edges⟩
  intro k n hk hn
  simp [Edge, hk, hn]
