import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2

/-!
The merged reduction R1 splits the sole-17, a = 4 (mod 8) case by the unique
simple 3-supplier below 83: a pure supplier in {5, 11, 23, 47}, the mixed
supplier 41 (already proved), or no such supplier (already proved). This
file settles the 47-supplier by the same reduced path-weights used for
distant suppliers (minimum 7/13/31/61/127-suppliers and the 17-leaf
bound of R1.H3), and leaves the 5-, 11- and 23-supplier bounds as
hypotheses. Those three weights still straddle 2 under the same estimate.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (B_anti B_nonneg facts fiber_bound kernel_balance_one master_gen mersenne_bound
    one_add_le_B prime_dvd_prime_pow two_pow_of_no_odd_prime zleaf_bound zleaf_form)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1 (kk_le table_close)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2 (zleaves_17)

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    5 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    11 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 32 = 0 → padicValNat 2 n % 8 = 4 →
    23 ∣ n → padicValNat 2 n ≤ A

lemma small_supplier (p : ℕ) (hlt : p < 83) (hp : p.Prime)
    (h2 : p ≠ 2) (h3 : 3 ∣ p+1) (h9 : ¬ 9 ∣ p+1) (h5 : ¬ 5 ∣ p+1) :
    p ∈ ({5, 11, 23, 47} : Finset ℕ) ∨ p = 41 := by
  have table : ∀ i : Fin 83, i.val.Prime → i.val ≠ 2 → 3 ∣ i.val+1 →
      ¬ 9 ∣ i.val+1 → ¬ 5 ∣ i.val+1 →
      i.val ∈ ({5, 11, 23, 47} : Finset ℕ) ∨ i.val = 41 := by decide
  exact table ⟨p, hlt⟩ hp h2 h3 h9 h5

/- Path weights and the 17-leaf bound, copied from the merged proof of R1.H3,
   except that the 3-weight may be pinned to a smaller supplier. -/

theorem supplierSeven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 7 ∣ p + 1) :
    p = 13 ∨ 27 ≤ p := by
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega

theorem supplierThirteen {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 13 ∣ p + 1) :
    103 ≤ p := by
  by_contra! hb
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 25 ∨ p = 51 ∨ p = 77 := by omega
  rcases hex with rfl | rfl | rfl <;> norm_num at hp

theorem supplierThirtyOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 31 ∣ p + 1) :
    p = 61 ∨ 123 ≤ p := by
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  omega

theorem supplierSixtyOne {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 61 ∣ p + 1) :
    487 ≤ p := by
  by_contra! hb
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 121 ∨ p = 243 ∨ p = 365 := by omega
  rcases hex with rfl | rfl | rfl <;> norm_num at hp

theorem supplierOneTwentySeven {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hd : 127 ∣ p + 1) :
    507 ≤ p := by
  by_contra! hb
  obtain ⟨j, hj⟩ := hd
  obtain ⟨k, hk⟩ := hp.odd_of_ne_two hp2
  have hex : p = 253 := by omega
  rw [hex] at hp
  norm_num at hp

theorem leavesSeventeen {L : Finset ℕ}
    (hL : ∀ q ∈ L, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j) :
    ∏ q ∈ L, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ (289/286) * ((68/66) * (136/134)) := by
  classical
  let B : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let U := L.filter (fun q => 17 ^ 2 ∣ q + 1)
  let T := L.filter (fun q => ¬ 17 ^ 2 ∣ q + 1)
  have hU : ∏ q ∈ U, B q ≤ 289/286 := by
    have h := zleaf_bound (z := 17) (by decide) 2 (by decide) U (by
      intro q hq
      obtain ⟨hqL, hd⟩ := mem_filter.mp hq
      obtain ⟨_, k, j, hk, hj, hshape⟩ := hL q hqL
      refine ⟨k, j, hk, ?_, hshape⟩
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
      obtain ⟨hne, hqT⟩ := mem_erase.mp hq
      obtain ⟨hqL, hnd⟩ := mem_filter.mp hqT
      obtain ⟨hp, k, j, hk, hj, hshape⟩ := hL q hqL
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

/-- When every simple 3-supplier is at least `s ∈ {47, 83}`, the path estimate
    is strictly less than two for `m ≥ 11` and `e ≥ 4`. -/
theorem supplierAtLeastImpossible {s m e : ℕ} {P : Finset ℕ}
    (hs47 : 47 ≤ s) (hs : s = 47 ∨ s = 83)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (hm : 11 ≤ m) (he : 4 ≤ e)
    (hfar : ∀ p ∈ P, 3 ∣ p + 1 → s ≤ p) : False := by
  classical
  let B : ℕ → ℚ := fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)
  let weight : ℕ → ℕ → ℚ := fun s q =>
    if q = 3 then (4/3) * B s
    else if q = 7 then 64/51
    else if q = 13 then 56/51
    else if q = 31 then 256/243
    else if q = 61 then 248/243
    else if q = 127 then 256/253
    else B q
  have weightBounds {q : ℕ} (hq : q.Prime) :
      1 + 1 / (q : ℚ) ≤ weight s q ∧ weight s q ≤ B q := by
    by_cases h : q = 3 ∨ q = 7 ∨ q = 13 ∨ q = 31 ∨ q = 61 ∨ q = 127
    · rcases h with rfl | rfl | rfl | rfl | rfl | rfl
      · have hpos : (0 : ℚ) < (s : ℚ) - 1 := by
          have : (1 : ℕ) < s := by omega
          have : (1 : ℚ) < (s : ℚ) := by exact_mod_cast this
          linarith
        have ones : (1 : ℚ) ≤ B s := by
          dsimp [B]
          exact (le_div_iff₀ hpos).mpr (by linarith)
        have lo : (1 : ℚ) + 1 / 3 ≤ weight s 3 := by
          change (1 : ℚ) + 1 / 3 ≤ (4 / 3) * B s
          have : (1 : ℚ) + 1 / 3 = (4 : ℚ) / 3 := by norm_num
          rw [this]
          exact le_mul_of_one_le_right (by norm_num : (0 : ℚ) ≤ (4 : ℚ) / 3) ones
        have hi : weight s 3 ≤ B 3 := by
          dsimp [weight, B]
          have hB : B s ≤ B 47 := by
            dsimp [B]
            exact B_anti (by decide : 2 ≤ 47) hs47
          have hnum : (4 : ℚ) / 3 * B 47 ≤ B 3 := by dsimp [B]; norm_num
          exact (mul_le_mul_of_nonneg_left hB (by norm_num)).trans hnum
        exact ⟨lo, hi⟩
      · norm_num [weight, B]
      · norm_num [weight, B]
      · norm_num [weight, B]
      · norm_num [weight, B]
      · norm_num [weight, B]
    · push Not at h
      simp only [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, if_false, le_refl, and_true]
      exact one_add_le_B hq.two_le
  have weightStep {p c : ℕ} (hp : p ∈ P) (hc : c ∈ P) (hd : c ∣ p + 1)
      (hcw : weight s c ≠ B c) :
      (1 + 1 / (c : ℚ)) * weight s p ≤ weight s c := by
    obtain ⟨hpp, hp2⟩ := hP p hp
    have scaled {u c' : ℕ} (hu : 2 ≤ u) (hle : u ≤ p) :
        (1 + 1 / (c' : ℚ)) * weight s p ≤ (1 + 1 / (c' : ℚ)) * B u := by
      have hBp : B p ≤ B u := by
        dsimp [B]
        exact B_anti hu hle
      exact mul_le_mul_of_nonneg_left ((weightBounds hpp).2.trans hBp) (by positivity)
    have special : c = 3 ∨ c = 7 ∨ c = 13 ∨ c = 31 ∨ c = 61 ∨ c = 127 := by
      by_contra! h
      exact hcw (by simp [weight, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2])
    rcases special with rfl | rfl | rfl | rfl | rfl | rfl
    · have hs2 : 2 ≤ s := le_trans (by decide : 2 ≤ 47) hs47
      exact (scaled (c' := 3) hs2 (hfar p hp hd)).trans (by
        dsimp [weight, B]
        have : (1 : ℚ) + 1 / 3 = 4 / 3 := by norm_num
        rw [this])
    · rcases supplierSeven hpp hp2 hd with rfl | hlarge
      · norm_num [weight, B]
      · exact (scaled (c' := 7) (by decide) hlarge).trans (by norm_num [weight, B])
    · exact (scaled (c' := 13) (by decide) (supplierThirteen hpp hp2 hd)).trans
        (by norm_num [weight, B])
    · rcases supplierThirtyOne hpp hp2 hd with rfl | hlarge
      · norm_num [weight, B]
      · exact (scaled (c' := 31) (by decide) hlarge).trans (by norm_num [weight, B])
    · exact (scaled (c' := 61) (by decide) (supplierSixtyOne hpp hp2 hd)).trans
        (by norm_num [weight, B])
    · exact (scaled (c' := 127) (by decide) (supplierOneTwentySeven hpp hp2 hd)).trans
        (by norm_num [weight, B])
  have hz : Nat.Prime 17 := by decide
  have hK := prime_dvd_prime_pow (e := e) hz
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen (N := {17}) hP hK (by positivity) E (weight s)
    (fun q hq => weightBounds (hP q hq).1)
    (fun p hp c hc hd _ hw => weightStep hp hc hd hw)
  let M := L.filter (fun q => ∃ k : ℕ, q + 1 = 2 ^ k)
  let Z := L.filter (fun q => ¬ ∃ k : ℕ, q + 1 = 2 ^ k)
  have hpos (q : ℕ) (hq : q ∈ L) : 0 < weight s q := by
    have h := (weightBounds (hP q (hLP hq)).1).1
    exact lt_of_lt_of_le (by positivity) h
  have hM : ∏ q ∈ M, weight s q ≤
      ((4/3) * B s * (64/51) * (256/243) * (256/253)) * (2048/2047) := by
    have hh := mersenne_bound (weight s) M
      (fun q hq => (hP q (hLP (mem_filter.mp hq).1)).1)
      (fun q hq => (mem_filter.mp hq).2)
      (fun q hq => ⟨hpos q (mem_filter.mp hq).1,
        (weightBounds (hP q (hLP (mem_filter.mp hq).1)).1).2⟩)
      (by
        -- 1 ≤ weight s 3,7,31,127
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact le_trans (by norm_num : (1 : ℚ) ≤ 1 + 1 / 3)
            (weightBounds (by decide : Nat.Prime 3)).1
        · norm_num [weight, B]
        · norm_num [weight, B]
        · norm_num [weight, B])
    -- mersenne_bound concludes ≤ (β 3 * β 7 * β 31 * β 127) * (2048/2047)
    simpa [weight] using hh
  have hZ : ∏ q ∈ Z, weight s q ≤ (289/286) * ((68/66) * (136/134)) := by
    have hzShape : ∀ q ∈ Z, q.Prime ∧ ∃ k j, 1 ≤ k ∧ 1 ≤ j ∧ q + 1 = 2 ^ k * 17 ^ j := by
      intro q hq
      obtain ⟨hqL, hnm⟩ := mem_filter.mp hq
      obtain ⟨hqP, hq2⟩ := hP q (hLP hqL)
      exact ⟨hqP, zleaf_form hz (by decide) hqP hq2 (hleaf q hqL) hnm⟩
    exact (Finset.prod_le_prod (fun q hq => (hpos q (mem_filter.mp hq).1).le)
      (fun q hq => (weightBounds (hzShape q hq).1).2)).trans (leavesSeventeen hzShape)
  have hSplit : ∏ q ∈ L, weight s q = (∏ q ∈ M, weight s q) * ∏ q ∈ Z, weight s q :=
    (Finset.prod_filter_mul_prod_filter_not L (fun q => ∃ k : ℕ, q + 1 = 2 ^ k) (weight s)).symm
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
  have hM0 : 0 ≤ ∏ q ∈ M, weight s q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have hZ0 : 0 ≤ ∏ q ∈ Z, weight s q := Finset.prod_nonneg fun q hq => (hpos q (mem_filter.mp hq).1).le
  have heqBound := mul_le_mul hmCap heCap hCore0 (by positivity)
  have hleafBound := mul_le_mul hM hZ hZ0 (hM0.trans hM)
  have hcap := hmain.trans (mul_le_mul heqBound hleafBound (mul_nonneg hM0 hZ0) (by positivity))
  rcases hs with rfl | rfl
  · -- s = 47: numeric bound < 2 (precomputed)
    dsimp [weight, B] at hcap
    norm_num at hcap
  · -- s = 83: the already-known distant-supplier bound
    dsimp [weight, B] at hcap
    norm_num at hcap

/-! The mixed supplier 41, copied from the merged proof of R1.H2. -/

lemma bound_of_forty_one {m e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ m + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 17 ^ e * ∏ p ∈ P, p)
    (h41 : 41 ∈ P) (he : 2 ≤ e) (hm : 20 ≤ m) : False := by
  classical
  let weight41 : ℕ → ℚ := fun p =>
    if p = 3 then 7 / 5 else if p = 7 then 6 / 5 else ((p : ℚ) + 1) / ((p : ℚ) - 1)
  have weight41_bounds {p : ℕ} (hp : p.Prime) :
      1 + 1 / (p : ℚ) ≤ weight41 p ∧ weight41 p ≤ ((p : ℚ) + 1) / ((p : ℚ) - 1) := by
    by_cases h3 : p = 3
    · subst p
      norm_num [weight41]
    by_cases h7 : p = 7
    · subst p
      norm_num [weight41]
    simpa [weight41, h3, h7] using one_add_le_B hp.two_le
  have hK := prime_dvd_prime_pow (e := e) (by decide : Nat.Prime 17)
  obtain ⟨_, _, unique, _⟩ := facts hP hK E
  obtain ⟨L, hLP, hleaf, hmain⟩ := master_gen hP hK (by positivity) E weight41
    (fun p hp => weight41_bounds (hP p hp).1) (by
      intro p hp c _ hd _ hw
      have hc : c = 3 ∨ c = 7 := by
        by_contra! h
        exact hw (by simp [weight41, h.1, h.2])
      rcases hc with rfl | rfl
      · obtain rfl := unique 3 (by decide) (by decide) (by decide) p hp 41 h41 hd (by decide)
        norm_num [weight41]
      · obtain rfl := unique 7 (by decide) (by decide) (by decide) p hp 41 h41 hd (by decide)
        norm_num [weight41])
  have hpos (p) (hp : p ∈ L) : 0 < weight41 p :=
    lt_of_lt_of_le (by positivity) (weight41_bounds (hP p (hLP hp)).1).1
  have hleaf17 (p) (hp : p ∈ L) (c : ℕ) (hc : c.Prime) (hc2 : c ≠ 2)
      (hd : c ∣ p + 1) : c = 17 := mem_singleton.mp (hleaf p hp c hc hc2 hd)
  let M := L.filter (fun p => ¬ 17 ∣ p + 1)
  let Z := L.filter (fun p => 17 ∣ p + 1)
  have hM := mersenne_bound weight41 M
    (fun p hp => (hP p (hLP (mem_filter.mp hp).1)).1)
    (fun p hp => two_pow_of_no_odd_prime (fun c hc hc2 hd =>
      (mem_filter.mp hp).2 (hleaf17 p (mem_filter.mp hp).1 c hc hc2 hd ▸ hd)))
    (fun p hp => ⟨hpos p (mem_filter.mp hp).1,
      (weight41_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2⟩) (by norm_num [weight41])
  have hZ := (Finset.prod_le_prod (s := Z)
    (fun p hp => (hpos p (mem_filter.mp hp).1).le)
    (fun p hp => (weight41_bounds (hP p (hLP (mem_filter.mp hp).1)).1).2)).trans
    (zleaves_17 (fun p hp => hP p (hLP hp)) hleaf17)
  have hZ0 : 0 ≤ ∏ p ∈ Z, weight41 p :=
    Finset.prod_nonneg fun p hp => (hpos p (mem_filter.mp hp).1).le
  have hsplit : (∏ p ∈ L, weight41 p) = (∏ p ∈ M, weight41 p) * ∏ p ∈ Z, weight41 p := by
    rw [mul_comm]
    exact (Finset.prod_filter_mul_prod_filter_not L (fun p => 17 ∣ p + 1) weight41).symm
  rw [hsplit] at hmain
  have hcap := hmain.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul hM hZ hZ0 (by norm_num [weight41])) (by positivity))
  exact table_close hm hcap (by positivity) (kk_le (by decide) (le_refl 17) he)
    (by dsimp [weight41]; norm_num) (by norm_num) (le_refl _) (by dsimp [weight41]; norm_num)

theorem main : H1 → H2 → H3 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2.H4 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 19 (max A (max B C)), fun n h hrep he hm => ?_⟩
  by_cases low : padicValNat 2 n ≤ 19
  · exact low.trans (le_max_left _ _)
  have hz : Nat.Prime 17 := by norm_num
  have he2 := (hz.pow_dvd_iff_le_factorization h.2.ne').mp ((hrep 17).mpr rfl).2.2
  have he4 : 4 ≤ n.factorization 17 := by omega
  obtain ⟨hzn, hs⟩ := simple_of_unique_repeated h.2.ne' hrep
  have hzpf := Nat.mem_primeFactors.mpr ⟨hz, hzn, h.2.ne'⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({17} : Finset ℕ))
  have in_n (p) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have hK : ∀ q : ℕ, q.Prime → q ∣ 17 ^ n.factorization 17 → q ∈ ({17} : Finset ℕ) :=
    fun q hq hd => Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hq hz).mp (hq.dvd_of_dvd_pow hd))
  obtain ⟨close, _, uniq, _, _, sq, _, _⟩ := facts hP hK E
  by_cases far : ∀ p ∈ P, 3 ∣ p+1 → 83 ≤ p
  · exact (supplierAtLeastImpossible (s := 83) (by decide) (Or.inr rfl) hP E
      (by omega) he4 far).elim
  push Not at far
  obtain ⟨p, hp, hd, hlt⟩ := far
  have not5 : ¬ 5 ∣ p+1 := by
    intro pays
    have hf := close 5 (by norm_num) (by norm_num) (by decide) p hp pays
    have eq := uniq 3 (by norm_num) (by norm_num) (by decide) p hp 5 hf hd (by norm_num)
    subst p
    norm_num at pays
  have not9 := sq 3 (by norm_num) (by norm_num) (by decide) p hp
  rcases small_supplier p hlt (hP p hp).1 (hP p hp).2 hd not9 not5 with pure | rfl
  · -- p ∈ {5, 11, 23, 47}
    have hpmem : p ∈ ({5, 11, 23, 47} : Finset ℕ) := pure
    simp only [mem_insert, mem_singleton] at hpmem
    rcases hpmem with rfl | rfl | rfl | rfl
    · exact (hA n h hrep he hm (in_n 5 hp)).trans
        ((le_max_left A (max B C)).trans (le_max_right _ _))
    · exact (hB n h hrep he hm (in_n 11 hp)).trans
        ((le_max_left B C).trans ((le_max_right A (max B C)).trans (le_max_right _ _)))
    · exact (hC n h hrep he hm (in_n 23 hp)).trans
        ((le_max_right B C).trans ((le_max_right A (max B C)).trans (le_max_right _ _)))
    · -- 47: every 3-supplier equals 47, hence ≥ 47; contradiction for m ≥ 11
      have h47 : 47 ∈ P := hp
      have hfar47 : ∀ q ∈ P, 3 ∣ q + 1 → 47 ≤ q := by
        intro q hq hdq
        have := uniq 3 (by decide) (by decide) (by decide) q hq 47 h47 hdq (by decide)
        subst q
        exact le_rfl
      exact (supplierAtLeastImpossible (s := 47) (by decide) (Or.inl rfl) hP E
        (by omega) he4 hfar47).elim
  · -- p = 41
    have h7 := close 7 (by norm_num) (by norm_num) (by decide) 41 hp (by norm_num)
    have hm20 : 20 ≤ padicValNat 2 n := by omega
    exact (bound_of_forty_one hP E hp he2 hm20).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R4
