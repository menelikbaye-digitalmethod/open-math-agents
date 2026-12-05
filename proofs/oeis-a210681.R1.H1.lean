import OMAReductions.R_oeis_a210681_R1

-- Step H1 of reduction oeis-a210681.R1 (reductions/oeis-a210681.R1.lean)
-- Credit: @julianibarz
open OMA.S_oeis_a210681 (IsPractical)

private theorem practical_represent_lt_twice {m : ℕ} (hm : IsPractical m)
    {x : ℕ} (hx : x < 2 * m) : ∃ s ⊆ m.divisors, ∑ d ∈ s, d = x := by
  by_cases hx' : x < m
  · exact hm.2 x hx'
  obtain ⟨s, hs, hsum⟩ := hm.2 (x - m) (by omega)
  have hnot : m ∉ s := by
    intro hmem
    have hle : m ≤ ∑ d ∈ s, d := Finset.single_le_sum (fun d _ => Nat.zero_le d) hmem
    omega
  refine ⟨insert m s, ?_, ?_⟩
  · exact Finset.insert_subset_iff.mpr ⟨Nat.mem_divisors_self _ hm.1.ne', hs⟩
  · rw [Finset.sum_insert hnot, hsum]
    omega

private theorem practical_mul_step {m n p : ℕ} (hm : IsPractical m)
    (hn : IsPractical n) (hmn : m ∣ n) (hp : p.Prime)
    (hc : m.Coprime p) (hbound : p ≤ 2 * m) : IsPractical (n * p) := by
  have hpos := Nat.mul_pos hn.1 hp.pos
  refine ⟨hpos, fun x hx => ?_⟩
  have hrem : x % p < 2 * m := lt_of_lt_of_le (Nat.mod_lt _ hp.pos) hbound
  have hquot : x / p < n := (Nat.div_lt_iff_lt_mul hp.pos).2 hx
  obtain ⟨s, hs, hsum⟩ := practical_represent_lt_twice hm hrem
  obtain ⟨t, ht, htsum⟩ := hn.2 _ hquot
  let scale : ℕ ↪ ℕ := ⟨fun d => p * d, fun _ _ h => mul_left_cancel₀ hp.ne_zero h⟩
  have hdisj : Disjoint s (t.map scale) := by
    refine Finset.disjoint_left.mpr fun d hds hdt => ?_
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hdt
    have hpd : p ∣ scale a := ⟨a, rfl⟩
    have hpm := hpd.trans (Nat.mem_divisors.mp (hs hds)).1
    have hpg := Nat.dvd_gcd hpm (dvd_refl p)
    rw [hc.gcd_eq_one] at hpg
    exact hp.ne_one (Nat.dvd_one.mp hpg)
  refine ⟨s ∪ t.map scale, ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hpos.ne'⟩
    rcases Finset.mem_union.mp hd with hd | hd
    · exact (Nat.mem_divisors.mp (hs hd)).1.trans (hmn.trans (dvd_mul_right n p))
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hd
      change p * a ∣ n * p
      rw [Nat.mul_comm n p]
      exact Nat.mul_dvd_mul_left p (Nat.mem_divisors.mp (ht ha)).1
  · rw [Finset.sum_union hdisj, hsum, Finset.sum_map]
    change x % p + ∑ a ∈ t, p * a = x
    rw [← Finset.mul_sum, htsum]
    exact Nat.mod_add_div x p

theorem OMA.solution : OMA.R_oeis_a210681_R1.H1 := by
  intro m p e hm hp hc hbound
  induction e with
  | zero => simpa only [pow_zero, mul_one] using hm
  | succ e ih =>
    rw [pow_succ, ← mul_assoc]
    exact practical_mul_step hm ih (dvd_mul_right _ _) hp hc hbound

