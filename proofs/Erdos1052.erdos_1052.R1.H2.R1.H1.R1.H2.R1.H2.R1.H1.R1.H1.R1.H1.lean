import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-! The repeated-5 case with `padicValNat 2 n ≡ 10 (mod 20)`. -/

namespace WallFiveTenResidual

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one one_add_pow_dvd_of_odd_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)

def wall : Finset ℕ := {3, 7, 41, 79, 157, 313}

def seed (m : ℕ) : ℕ := (2 ^ m + 1) / 1025

structure Ctx (m : ℕ) (R : Finset ℕ) : Prop where
  prime_odd : ∀ p ∈ R, p.Prime ∧ p ≠ 2
  avoids : ∀ p ∈ R, p ∉ insert 5 wall
  m_lower : 6010 ≤ m
  cross : (2 ^ m + 1) * 8192 * ∏ p ∈ R, (p + 1) =
    2 ^ (m + 1) * 5125 * ∏ p ∈ R, p
  balance : seed m * ∏ p ∈ R, (p + 1) = 2 ^ (m - 12) * 5 * ∏ p ∈ R, p

set_option maxHeartbeats 2000000 in
theorem normalize {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5)
    (he : n.factorization 5 = 4)
    (hm : padicValNat 2 n % 20 = 10) (hbig : 6010 ≤ padicValNat 2 n)
    (hW : ∀ p ∈ wall, p ∣ n) :
    ∃ R, Ctx (padicValNat 2 n) R := by
  let m := padicValNat 2 n
  change m % 20 = 10 at hm
  change 6010 ≤ m at hbig
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({5} : Finset ℕ))
  let R := P \ wall
  obtain ⟨h5, hs⟩ := simple_of_unique_repeated hn.2.ne' hS
  have hp5 : Nat.Prime 5 := by decide
  have h5mem : 5 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp5, h5, hn.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hn h5mem (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  change (2 ^ m + 1) * (1 + 5 ^ 4) * ∏ p ∈ P, (p + 1) =
    2 ^ (m + 1) * 5 ^ 4 * ∏ p ∈ P, p at E
  have hWall : ∀ p ∈ wall, p.Prime ∧ p ≠ 2 ∧ p ≠ 5 := by decide +kernel
  have hWP : wall ⊆ P := by
    intro p hp
    obtain ⟨hprime, hp2, hp5⟩ := hWall p hp
    exact mem_filter.mpr ⟨mem_erase.mpr ⟨hp2, Nat.mem_primeFactors.mpr
      ⟨hprime, hW p hp, hn.2.ne'⟩⟩, by simpa using hp5⟩
  have hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2 :=
    fun p hp => hP p (mem_sdiff.mp hp).1
  have hAvoid : ∀ p ∈ R, p ∉ insert 5 wall := by
    intro p hp hbad
    obtain ⟨hpP, hpW⟩ := mem_sdiff.mp hp
    rcases Finset.mem_insert.mp hbad with rfl | hw
    · exact (mem_filter.mp hpP).2 (by simp)
    · exact hpW hw
  have hwall_num : (1 + 5 ^ 4) * ∏ p ∈ wall, (p + 1) = 3339260682240 := by
    decide +kernel
  have hwall_den : 5 ^ 4 * ∏ p ∈ wall, p = 2089076049375 := by
    decide +kernel
  have hSp : (∏ p ∈ R, (p + 1)) * (∏ p ∈ wall, (p + 1)) = ∏ p ∈ P, (p + 1) :=
    Finset.prod_sdiff hWP
  have hS0 : (∏ p ∈ R, p) * (∏ p ∈ wall, p) = ∏ p ∈ P, p := Finset.prod_sdiff hWP
  have hFull : (2 ^ m + 1) * 3339260682240 * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * 2089076049375 * ∏ p ∈ R, p := by
    rw [← hwall_num, ← hwall_den]
    rw [← hSp, ← hS0] at E
    linear_combination E
  have hCross : (2 ^ m + 1) * 8192 * ∏ p ∈ R, (p + 1) =
      2 ^ (m + 1) * 5125 * ∏ p ∈ R, p := by
    apply Nat.eq_of_mul_eq_mul_left (n := 407624595) (by decide)
    linear_combination hFull
  have hseed_dvd : 1025 ∣ 2 ^ m + 1 := by
    simpa [add_comm] using (one_add_pow_dvd_of_odd_mul (z := 2) (e0 := 10) hm)
  have hSeed : 1025 * seed m = 2 ^ m + 1 := Nat.mul_div_cancel' hseed_dvd
  have hBalance : seed m * ∏ p ∈ R, (p + 1) = 2 ^ (m - 12) * 5 * ∏ p ∈ R, p := by
    apply Nat.eq_of_mul_eq_mul_left (n := 1025 * 8192) (by decide)
    have hPow : 2 ^ (m + 1) = 8192 * 2 ^ (m - 12) := by
      rw [← show 13 + (m - 12) = m + 1 by omega, pow_add, show (2 : ℕ) ^ 13 = 8192 by norm_num]
    rw [← hSeed, hPow] at hCross
    linear_combination hCross
  exact ⟨R, hR, hAvoid, hbig, hCross, hBalance⟩

theorem Ctx.excludes {m : ℕ} {R : Finset ℕ} (C : Ctx m R)
    {c : ℕ} (hc : c ∈ insert 5 wall) : c ∉ R := fun h => C.avoids c h hc

theorem Ctx.small {m : ℕ} {R : Finset ℕ} (C : Ctx m R) :
    ∀ p ∈ R, p ≠ 3 ∧ p ≠ 7 := by
  intro p hp
  exact ⟨fun h => C.excludes (c := 3) (by decide) (h ▸ hp),
    fun h => C.excludes (c := 7) (by decide) (h ▸ hp)⟩

theorem Ctx.mem_of_dvd_left {m : ℕ} {R : Finset ℕ} (C : Ctx m R)
    {c : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5)
    (hd : c ∣ seed m * ∏ p ∈ R, (p + 1)) : c ∈ R := by
  rw [C.balance] at hd
  rcases hc.dvd_mul.mp hd with hK | hR
  · rcases hc.dvd_mul.mp hK with h2 | h5
    · exact False.elim (hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp (hc.dvd_of_dvd_pow h2)))
    · exact False.elim (hc5 ((Nat.prime_dvd_prime_iff_eq hc (by decide)).mp h5))
  · obtain ⟨p, hp, hcp⟩ := (Prime.dvd_finsetProd_iff hc.prime _).mp hR
    rwa [(Nat.prime_dvd_prime_iff_eq hc (C.prime_odd p hp).1).mp hcp]

theorem Ctx.closed {m : ℕ} {R : Finset ℕ} (C : Ctx m R)
    {c p : ℕ} (hc : c.Prime) (hc2 : c ≠ 2) (hc5 : c ≠ 5) (hp : p ∈ R)
    (hd : c ∣ p + 1) : c ∈ R :=
  C.mem_of_dvd_left hc hc2 hc5 ((hd.trans (Finset.dvd_prod_of_mem (fun p => p + 1) hp)).mul_left _)

theorem Ctx.no_fortyone {m : ℕ} {R : Finset ℕ} (C : Ctx m R) :
    ∀ p ∈ R, ¬ 41 ∣ p + 1 := by
  intro p hp hd
  exact C.excludes (c := 41) (by decide) (C.closed (by decide) (by decide) (by decide) hp hd)

theorem Ctx.no_twentyfive_total {m : ℕ} {R : Finset ℕ} (C : Ctx m R) :
    ¬ 25 ∣ seed m * ∏ p ∈ R, (p + 1) := by
  intro hd
  have hdiv : 5 * 5 ∣ 5 * (2 ^ (m - 12) * ∏ p ∈ R, p) := by
    rw [← mul_left_comm, ← mul_assoc, ← C.balance]
    exact hd
  have h5 := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 5) hdiv
  have hp5 : Nat.Prime 5 := by decide
  rcases hp5.dvd_mul.mp h5 with htwo | hR
  · have hf := (Nat.prime_dvd_prime_iff_eq hp5 Nat.prime_two).mp (hp5.dvd_of_dvd_pow htwo)
    omega
  · obtain ⟨p, hp, hdp⟩ := (Prime.dvd_finsetProd_iff hp5.prime _).mp hR
    have he := (Nat.prime_dvd_prime_iff_eq hp5 (C.prime_odd p hp).1).mp hdp
    exact C.excludes (c := 5) (by decide) (he.symm ▸ hp)

theorem Ctx.no_twentyfive {m : ℕ} {R : Finset ℕ} (C : Ctx m R) :
    ¬ 25 ∣ ∏ p ∈ R, (p + 1) := fun h => C.no_twentyfive_total (h.mul_left _)

end WallFiveTenResidual

/-
The five-divisible branch of the fixed repeated-5 exponent has at most one
prime-path root with odd part 5. Its contribution and the pure Mersenne tail
are bounded separately using the merged prime-path estimates.
-/

open scoped BigOperators

namespace Erdos1052FiveDivisible

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (master_gen mersenne_bound two_pow_of_no_odd_prime B_anti B_nonneg one_add_le_B)

private def B (q : ℕ) : ℚ := ((q : ℚ) + 1) / ((q : ℚ) - 1)

private def merWeight (q : ℕ) : ℚ := if q = 3 ∨ q = 7 then 1 else B q

private theorem bound_pure (L : Finset ℕ)
    (hp : ∀ q ∈ L, q.Prime) (hsmall : ∀ q ∈ L, q ≠ 3 ∧ q ≠ 7)
    (hshape : ∀ q ∈ L, ∃ k, q + 1 = 2 ^ k) :
    ∏ q ∈ L, B q ≤ B 31 * B 127 * (2048 / 2047) := by
  have hEq (q : ℕ) (hq : q ∈ L) : merWeight q = B q := by
    simp [merWeight, (hsmall q hq).1, (hsmall q hq).2]
  rw [Finset.prod_congr rfl (fun q hq => (hEq q hq).symm)]
  have hbd := mersenne_bound merWeight L hp hshape
    (fun q hq => by
      rw [hEq q hq]
      exact ⟨lt_of_lt_of_le (by positivity) (one_add_le_B (hp q hq).two_le), le_rfl⟩)
    (by norm_num [merWeight, B])
  have h3 : merWeight 3 = 1 := by norm_num [merWeight]
  have h7 : merWeight 7 = 1 := by norm_num [merWeight]
  have h31 : merWeight 31 = B 31 := by norm_num [merWeight]
  have h127 : merWeight 127 = B 127 := by norm_num [merWeight]
  simpa only [h3, h7, h31, h127, one_mul] using hbd

private theorem five_unique {R : Finset ℕ} (h25 : ¬ 25 ∣ ∏ p ∈ R, (p + 1))
    {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hd : 5 ∣ p + 1) (he : 5 ∣ q + 1) : p = q := by
  by_contra hne
  apply h25
  have hsub : ({p, q} : Finset ℕ) ⊆ R := insert_subset hp (singleton_subset_iff.mpr hq)
  have hprod := Finset.prod_dvd_prod_of_subset {p, q} R (fun t => t + 1) hsub
  rw [Finset.prod_pair hne] at hprod
  exact (mul_dvd_mul hd he).trans hprod

private theorem five_floor {q k : ℕ} (hq : q.Prime) (he : q + 1 = 5 * 2 ^ k) :
    19 ≤ q := by
  by_cases hk : 2 ≤ k
  · have h := Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    norm_num at h
    omega
  interval_cases k
  · have eq : q = 4 := by norm_num at he; omega
    subst q
    norm_num at hq
  · have eq : q = 9 := by norm_num at he; omega
    subst q
    norm_num at hq

theorem impossible {m : ℕ} {R : Finset ℕ} (hm : 64 ≤ m)
    (hR : ∀ p ∈ R, p.Prime ∧ p ≠ 2) (hsmall : ∀ p ∈ R, p ≠ 3 ∧ p ≠ 7)
    (E : (2 ^ m + 1) * 8192 * ∏ p ∈ R, (p + 1) = 2 ^ (m + 1) * 5125 * ∏ p ∈ R, p)
    (h41 : ∀ p ∈ R, ¬ 41 ∣ p + 1) (h25 : ¬ 25 ∣ ∏ p ∈ R, (p + 1)) : False := by
  classical
  let N : Finset ℕ := {5, 41}
  have hK (p : ℕ) (hp : p.Prime) (hd : p ∣ 5125) : p ∈ N := by
    have hfac : p ∣ 5 ^ 3 * 41 := by simpa using hd
    rcases hp.dvd_mul.mp hfac with h | h
    · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp (hp.dvd_of_dvd_pow h)
      simp [N, hEq]
    · have hEq := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 41)).mp h
      simp [N, hEq]
  obtain ⟨L, hLR, hL, hlo⟩ := master_gen hR hK (by decide) E B
    (fun p hp => ⟨one_add_le_B (hR p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ h => (h rfl).elim)
  let A := L.filter (fun q => ¬ 5 ∣ q + 1)
  let F := L.filter (fun q => 5 ∣ q + 1)
  have hOdd (q : ℕ) (hq : q ∈ L) (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2)
      (hd : c ∣ q + 1) : c = 5 := by
    have hmem := hL q hq c hc hc2 hd
    rcases (by simpa [N] using hmem : c = 5 ∨ c = 41) with h | rfl
    · exact h
    · exact (h41 q (hLR hq) hd).elim
  have hA : ∏ q ∈ A, B q ≤ B 31 * B 127 * (2048 / 2047) := by
    refine bound_pure A
      (fun q hq => (hR q (hLR (mem_filter.mp hq).1)).1)
      (fun q hq => hsmall q (hLR (mem_filter.mp hq).1)) fun q hq => ?_
    obtain ⟨hqL, hq5⟩ := mem_filter.mp hq
    exact two_pow_of_no_odd_prime fun c hc hc2 hd =>
      hq5 (hOdd q hqL c hc hc2 hd ▸ hd)
  have hF : ∏ q ∈ F, B q ≤ B 19 := by
    by_cases hne : F.Nonempty
    · obtain ⟨q, hq⟩ := hne
      obtain ⟨hqL, hq5⟩ := mem_filter.mp hq
      have hsingle : F = {q} := by
        refine eq_singleton_iff_unique_mem.mpr ⟨hq, fun p hp => ?_⟩
        obtain ⟨hpL, hp5⟩ := mem_filter.mp hp
        exact five_unique h25 (hLR hpL) (hLR hqL) hp5 hq5
      obtain ⟨d, hd⟩ := hq5
      have hpow : ∃ k, d = 2 ^ k := two_pow_of_no_odd_prime fun c hc hc2 hcd => by
        have hcq : c ∣ q + 1 := by rw [hd]; exact hcd.mul_left _
        have hc5 := hOdd q hqL c hc hc2 hcq
        subst c
        apply h25
        apply Dvd.dvd.trans _ (Finset.dvd_prod_of_mem (fun p => p + 1) (hLR hqL))
        rw [hd]
        exact mul_dvd_mul (dvd_refl 5) hcd
      obtain ⟨k, hk⟩ := hpow
      have hq19 := five_floor (hR q (hLR hqL)).1 (hk ▸ hd)
      rw [hsingle, Finset.prod_singleton]
      exact B_anti (by decide) hq19
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.prod_empty]
      norm_num [B]
  have hsplit : (∏ q ∈ A, B q) * (∏ q ∈ F, B q) = ∏ q ∈ L, B q := by
    simpa [A, F] using Finset.prod_filter_mul_prod_filter_not L (fun q => ¬ 5 ∣ q + 1) B
  have hF0 : 0 ≤ ∏ q ∈ F, B q := Finset.prod_nonneg fun q hq =>
    B_nonneg (hR q (hLR (mem_filter.mp hq).1)).1.one_lt.le
  have hupper : ∏ q ∈ L, B q ≤ (B 31 * B 127 * (2048 / 2047)) * B 19 := by
    rw [← hsplit]
    exact mul_le_mul hA hF hF0 (by norm_num [B])
  have hfac : 1 + 1 / (2 : ℚ) ^ m ≤ 1 + 1 / (2 : ℚ) ^ 64 := by
    have hpow : (2 : ℚ) ^ 64 ≤ (2 : ℚ) ^ m := pow_le_pow_right₀ (by norm_num) hm
    gcongr
  have hL0 : 0 ≤ ∏ q ∈ L, B q := Finset.prod_nonneg fun q hq =>
    B_nonneg (hR q (hLR hq)).1.one_lt.le
  have hbound : (1 + 1 / (2 : ℚ) ^ m) * (8192 / 5125) * ∏ q ∈ L, B q ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (8192 / 5125) * ((B 31 * B 127 * (2048 / 2047)) * B 19) := by
    gcongr
  have hstrict : (1 + 1 / (2 : ℚ) ^ 64) * (8192 / 5125) *
      ((B 31 * B 127 * (2048 / 2047)) * B 19) < 2 := by norm_num [B]
  exact (not_lt_of_ge hlo) (hbound.trans_lt hstrict)

end Erdos1052FiveDivisible

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  refine ⟨6009, ?_⟩
  intro n hn hS he hm hbig hW _ _ _ _ _ _
  obtain ⟨R, C⟩ := WallFiveTenResidual.normalize hn hS he hm hbig hW
  exact (Erdos1052FiveDivisible.impossible ((by decide : 64 ≤ 6010).trans C.m_lower)
    C.prime_odd C.small C.cross C.no_fortyone C.no_twentyfive).elim
