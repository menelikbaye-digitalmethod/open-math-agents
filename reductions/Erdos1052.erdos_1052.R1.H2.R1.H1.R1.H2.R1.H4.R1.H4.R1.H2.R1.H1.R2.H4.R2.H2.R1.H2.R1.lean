import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1

/-!
With the ten prescribed simple primes and 26161 present, the balance forces
271 or 487 once the dyadic exponent reaches 20. If both occur, the lower
product bound excludes 541 and 577.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts fiber_bound kernel_balance_one master_gen one_add_le_B prime_dvd_prime_pow
    two_pow_mul_pow_of_odd_primes_eq zleaf_bound)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1
  (far_step kk_le lower_kill table_close)

set_option maxRecDepth 20000 in
/-- Following the fiber decomposition in the parent reduction, bound the
leaves beyond the finite list by the exponent of 17 in their successors. -/
private lemma leaf_product {L : Finset ℕ} {w : ℕ → ℚ}
    (hp : ∀ x ∈ L, x.Prime ∧ x ≠ 2)
    (hl : ∀ x ∈ L, ∀ c : ℕ, c.Prime → c ≠ 2 → c ∣ x + 1 → c = 17)
    (hw : ∀ x ∈ L, 0 ≤ w x ∧ w x ≤ ((x : ℚ) + 1) / (x - 1))
    (hr : ∀ x ∈ ({3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607} : Finset ℕ), 1 ≤ w x) :
    ∏ x ∈ L, w x ≤
      (∏ x ∈ ({3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607} : Finset ℕ), w x) *
        (65536 / 65534 * (69632 / 69630) * (73984 / 73982) * (78608 / 78606) *
          (83521 / 83518)) := by
  classical
  let roots : Finset ℕ := {3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607}
  let cut (j : ℕ) := 16 - 4 * j
  let tailPart (j : ℕ) : ℚ :=
    if j < 4 then
      let u : ℚ := 2 ^ cut j * 17 ^ j
      u / (u - 2)
    else 17 ^ 4 / (17 ^ 4 - 3)
  have short_leaf {k j q : ℕ} (hj : j < 4) (hk : 1 ≤ k) (hcut : k ≤ cut j)
      (hprime : q.Prime) (eq : q + 1 = 2 ^ k * 17 ^ j) : q ∈ roots := by
    have hq : q = 2 ^ k * 17 ^ j - 1 := by omega
    subst q
    interval_cases j <;> norm_num [cut] at hcut <;> interval_cases k <;>
      first | decide | (exfalso; norm_num at hprime)
  have representation (x : ℕ) (hx : x ∈ L) : ∃ k j : ℕ, 1 ≤ k ∧ x + 1 = 2 ^ k * 17 ^ j := by
    obtain ⟨k, j, h⟩ := two_pow_mul_pow_of_odd_primes_eq (by omega : x + 1 ≠ 0) (hl x hx)
    refine ⟨k, j, ?_, h⟩
    by_contra! small
    have hk : k = 0 := by omega
    simp only [hk, pow_zero, one_mul] at h
    have hodd := (hp x hx).1.odd_of_ne_two (hp x hx).2
    have ho : Odd (17 ^ j : ℕ) := (by decide : Odd (17 : ℕ)).pow
    rw [← h] at ho
    rw [Nat.odd_iff] at hodd ho
    omega
  choose! K J H using representation
  let S := L.filter (fun x => x ∉ roots)
  have hs (x : ℕ) (hx : x ∈ S) := Finset.mem_filter.mp hx
  have fiber (j : ℕ) (hj : j ∈ Finset.range 5) :
      ∏ x ∈ S.filter (fun x => min (J x) 4 = j), w x ≤ tailPart j := by
    let T := S.filter (fun x => min (J x) 4 = j)
    have ht (x : ℕ) (hx : x ∈ T) := Finset.mem_filter.mp hx
    have major := Finset.prod_le_prod (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).1)
      (fun x (hx : x ∈ T) => (hw x (hs x (ht x hx).1).1).2)
    apply major.trans
    by_cases low : j < 4
    · let u := 2 ^ cut j * 17 ^ j
      have hu : 3 ≤ u := by dsimp [u]; interval_cases j <;> decide
      have b := fiber_bound hu T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        have hxL := (hs x hS).1
        have hxJ : J x = j := by omega
        obtain ⟨hk, eq⟩ := H x hxL
        rw [hxJ] at eq
        have wide : cut j < K x := by
          by_contra! small
          exact (hs x hS).2 (short_leaf low hk small (hp x hxL).1 eq)
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt wide)
        refine ⟨d, by omega, ?_⟩
        rw [eq, hd, pow_add]
        dsimp [u]
        ring)
      simpa [u, tailPart, low] using b
    · have hj4 : j = 4 := by have := Finset.mem_range.mp hj; omega
      have b := zleaf_bound (z := 17) (by decide) 4 (by decide) T (fun x hx => by
        obtain ⟨hS, hj'⟩ := ht x hx
        obtain ⟨hk, eq⟩ := H x (hs x hS).1
        exact ⟨K x, J x, hk, by omega, eq⟩)
      simpa [tailPart, low] using b
  have small : ∏ x ∈ L.filter (fun x => x ∈ roots), w x ≤ ∏ x ∈ roots, w x :=
    Finset.prod_le_prod_of_subset_of_one_le
      (fun _ hx => (Finset.mem_filter.mp hx).2)
      (fun x hx => (hw x (Finset.mem_filter.mp hx).1).1)
      (fun x hx _ => hr x hx)
  have tail : ∏ x ∈ S, w x ≤ ∏ j ∈ Finset.range 5, tailPart j := by
    rw [← Finset.prod_fiberwise_of_maps_to (g := fun x => min (J x) 4) (t := Finset.range 5)
      (fun x _ => Finset.mem_range.mpr (by omega))]
    exact Finset.prod_le_prod (fun j _ => Finset.prod_nonneg fun x hx =>
      (hw x (hs x (Finset.mem_filter.mp hx).1).1).1) fiber
  have total := mul_le_mul small tail
    (Finset.prod_nonneg fun x hx => (hw x (hs x hx).1).1)
    (Finset.prod_nonneg fun x hx => zero_le_one.trans (hr x hx))
  have htail : (∏ j ∈ Finset.range 5, tailPart j) =
      65536 / 65534 * (69632 / 69630) * (73984 / 73982) * (78608 / 78606) *
        (83521 / 83518) := by
    norm_num [Finset.prod_range_succ, tailPart, cut]
  rw [htail] at total
  simpa only [S, Finset.prod_filter_mul_prod_filter_not] using total

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private lemma force_271_or_487 {a e : ℕ} {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2 ^ a + 1) * (1 + 17 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (a + 1) * 17 ^ e * ∏ p ∈ P, p)
    (ha : 20 ≤ a) (he : 4 ≤ e)
    (hcore : insert 26161 ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127} : Finset ℕ) ⊆ P) :
    271 ∈ P ∨ 487 ∈ P := by
  classical
  by_contra! absent
  obtain ⟨no271, no487⟩ := absent
  let core := insert 26161 ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127} : Finset ℕ)
  let blocked : Finset ℕ := {5, 29, 37}
  let fixed : Finset ℕ := {3, 7, 11, 13, 31, 103}
  let reserved := insert 127 fixed
  let supplier : ℕ → ℕ
    | 3 => 11
    | 7 => 13
    | 11 => 43
    | 13 => 103
    | 31 => 61
    | 103 | 127 => 26161
    | _ => 0
  let flex : Finset ℕ := {43, 61, 67, 577, 1087, 1153, 1951, 2143}
  let cutoff : ℕ → ℕ
    | 43 => 128
    | 61 | 67 => 34
    | 577 | 2143 => 4
    | 1087 => 16
    | 1153 => 8
    | 1951 => 6
    | _ => 1
  let B (p : ℕ) : ℚ := ((p : ℚ) + 1) / ((p : ℚ) - 1)
  let step (p : ℕ) : ℚ := 1 + 1 / (p : ℚ)
  let w43 := step 43 * B 5503
  let w61 := step 61 * B 2073
  let w103 := step 103 * B 26161
  let value : ℕ → ℚ
    | 3 => step 3 * (step 11 * w43)
    | 7 => step 7 * (step 13 * w103)
    | 11 => step 11 * w43
    | 13 => step 13 * w103
    | 31 => step 31 * w61
    | 43 => w43
    | 61 => w61
    | 67 => step 67 * B 2277
    | 103 => w103
    | 127 => step 127
    | 577 => step 577 * (step 1153 * B 9223)
    | 1087 => step 1087 * B 17391
    | 1153 => step 1153 * B 9223
    | 1951 => step 1951 * B 11705
    | 2143 => step 2143 * B 8571
    | _ => 1
  let weight (p : ℕ) : ℚ :=
    if p = 271 then 1 else if p ∈ reserved ∪ flex then value p else B p

  have h17 : Nat.Prime 17 := by decide
  have hK := prime_dvd_prime_pow (e := e) h17
  obtain ⟨close, _, unique, _, _, square, _, _⟩ := facts hP hK E
  have blockedTable : ∀ d ∈ blocked, d.Prime ∧ d ≠ 2 ∧ d ∉ ({17} : Finset ℕ) ∧
      (2 : ℚ) ≤ ∏ q ∈ insert d core, (1 + 1 / (q : ℚ)) := by decide +kernel
  have blockedOut (d : ℕ) (hd : d ∈ blocked) : d ∉ P := fun hin =>
    lower_kill hP h17 E (Finset.insert_subset hin hcore) (blockedTable d hd).2.2.2
  have reservedTable : ∀ c ∈ reserved, c.Prime ∧ c ≠ 2 ∧ c ∉ ({17} : Finset ℕ) ∧
      supplier c ∈ core ∧ c ∣ supplier c + 1 := by decide +kernel
  have receiver (p : ℕ) (hp : p ∈ P) (c : ℕ) (hc : c ∈ reserved) (hd : c ∣ p + 1) :
      p = supplier c := by
    obtain ⟨cp, c2, c17, hs, hdiv⟩ := reservedTable c hc
    exact unique c cp c2 c17 p hp (supplier c) (hcore hs) hd hdiv
  -- A short successor must survive closure, uniqueness, and the square divisor test.
  let eligible (p : ℕ) : Prop :=
    p ≠ 487 ∧ (∀ d ∈ blocked, ¬ d ∣ p + 1) ∧
      (∀ c ∈ reserved, c ∣ p + 1 → p = supplier c) ∧
      ¬ 43 * 43 ∣ p + 1 ∧ p.Prime
  have eligible_of_mem (p : ℕ) (hp : p ∈ P) : eligible p := by
    refine ⟨fun eq => no487 (eq ▸ hp), ?_, receiver p hp, ?_, (hP p hp).1⟩
    · intro d hd hdiv
      obtain ⟨dp, d2, d17, _⟩ := blockedTable d hd
      exact blockedOut d hd (close d dp d2 d17 p hp hdiv)
    · exact square 43 (by decide) (by decide) (by decide) p hp
  have base : ∀ c ∈ reserved ∪ flex, step c ≤ value c ∧ value c ≤ B c := by decide +kernel
  have fixedBound : ∀ c ∈ fixed, step c * weight (supplier c) ≤ weight c := by decide +kernel
  have far : ∀ c ∈ flex, 2 ≤ c * cutoff c - 1 ∧ step c * B (c * cutoff c - 1) ≤ weight c := by
    decide +kernel
  have near : ∀ c ∈ flex, ∀ k : Fin (cutoff c), eligible (c * k.val - 1) →
      step c * weight (c * k.val - 1) ≤ weight c := by
    dsimp only [eligible, blocked, reserved, fixed]
    decide +kernel

  have bounds (p : ℕ) (hp : p ∈ P) : step p ≤ weight p ∧ weight p ≤ B p := by
    have p271 : p ≠ 271 := fun eq => no271 (eq ▸ hp)
    by_cases ht : p ∈ reserved ∪ flex
    · simpa only [weight, if_neg p271, if_pos ht] using base p ht
    · simp only [weight, if_neg p271, if_neg ht]
      exact ⟨one_add_le_B (hP p hp).1.two_le, le_rfl⟩
  -- The least odd divisor determines which path receives the successor.
  have edge : ∀ p ∈ P, ∀ c ∈ P, c ∣ p + 1 →
      (∀ d : ℕ, d.Prime → d ≠ 2 → d ∉ ({17} : Finset ℕ) → d ∣ p + 1 → c ≤ d) →
      weight c ≠ B c → step c * weight p ≤ weight c := by
    intro p hp c hc hd least changed
    by_cases hcFixed : c ∈ fixed
    · rw [receiver p hp c (Finset.mem_insert_of_mem hcFixed) hd]
      exact fixedBound c hcFixed
    by_cases hc127 : c = 127
    · subst c
      have hpp := receiver p hp 127 (Finset.mem_insert_self _ _) hd
      change p = 26161 at hpp
      subst p
      have impossible := least 103 (by decide) (by decide) (by decide) (by decide)
      omega
    have hcFlex : c ∈ flex := by
      by_contra hnf
      exact changed (by simp [weight, reserved, hc127, hcFixed, hnf, show c ≠ 271 from
        fun eq => no271 (eq ▸ hc)])
    obtain ⟨k, hk⟩ := hd
    by_cases large : cutoff c ≤ k
    · have hle := Nat.mul_le_mul_left c large
      exact far_step (far c hcFlex).1 (by omega) (bounds p hp).2 (far c hcFlex).2
    · have eq : c * k - 1 = p := by omega
      simpa only [eq] using near c hcFlex ⟨k, by omega⟩ (by simpa only [eq] using eligible_of_mem p hp)

  obtain ⟨L, sub, hl, hmaster⟩ := master_gen hP hK (by positivity) E weight bounds edge
  let roots : Finset ℕ := {3, 7, 31, 67, 127, 271, 577, 1087, 2311, 8191, 78607}
  have rootOK : ∀ x ∈ roots, 1 ≤ weight x := by decide +kernel
  have hleaves := leaf_product (fun p hp => hP p (sub hp))
    (fun p hp c cp c2 hd => Finset.mem_singleton.mp (hl p hp c cp c2 hd))
    (fun p hp => ⟨(show 0 ≤ step p by positivity).trans (bounds p (sub hp)).1, (bounds p (sub hp)).2⟩)
    rootOK
  have htotal := hmaster.trans (mul_le_mul_of_nonneg_left hleaves (by positivity))
  exact table_close ha htotal (by positivity) (kk_le (by decide : 1 ≤ 17) (le_rfl : 17 ≤ 17) he)
    (Finset.prod_nonneg fun p hp => zero_le_one.trans (rootOK p hp))
    (by norm_num) le_rfl (by
      change (1 + 1 / (2 : ℚ) ^ 20) * (((1 + 17 ^ 4 : ℕ) : ℚ) / ((17 ^ 4 : ℕ) : ℚ)) *
        ((∏ p ∈ roots, weight p) * _) < 2
      norm_num [roots, weight, reserved, fixed, flex, value, w43, w61, w103, step, B,
        Finset.prod_insert, Finset.prod_singleton])

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127} : Finset ℕ), q ∣ n) →
    26161 ∣ n → ¬ 823 ∣ n →
    271 ∣ n → ¬ 487 ∣ n → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127} : Finset ℕ), q ∣ n) →
    26161 ∣ n → ¬ 823 ∣ n →
    487 ∣ n → ¬ 271 ∣ n → padicValNat 2 n ≤ A

def H3 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    n.factorization 17 % 256 = 0 → padicValNat 2 n % 8 = 4 →
    ¬ 3 ∣ padicValNat 2 n →
    (∀ q ∈ ({3, 7, 11, 13, 31, 43, 61, 67, 103, 127} : Finset ℕ), q ∣ n) →
    26161 ∣ n → ¬ 823 ∣ n →
    271 ∣ n → 487 ∣ n → ¬ 541 ∣ n → ¬ 577 ∣ n → padicValNat 2 n ≤ A

section

set_option maxRecDepth 20000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨max 19 (max A (max B C)), fun n h rep he ha h3 hcore h26161 no823 => ?_⟩
  by_cases small : padicValNat 2 n ≤ 19
  · omega
  have h17 : Nat.Prime 17 := by decide
  have he2 := (h17.pow_dvd_iff_le_factorization h.2.ne').mp ((rep 17).mpr rfl).2.2
  obtain ⟨h17n, simple⟩ := simple_of_unique_repeated h.2.ne' rep
  obtain ⟨hP, E⟩ := kernel_balance_one h
    (Nat.mem_primeFactors.mpr ⟨h17, h17n, h.2.ne'⟩) (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at E
  let P := (n.primeFactors.erase 2).filter (fun p => p ∉ ({17} : Finset ℕ))
  let smallCore : Finset ℕ := {3, 7, 11, 13, 31, 43, 61, 67, 103, 127}
  let core := insert 26161 smallCore
  have dvd_of_mem (p : ℕ) (hp : p ∈ P) : p ∣ n :=
    (Nat.mem_primeFactors.mp (Finset.mem_erase.mp (Finset.mem_filter.mp hp).1).2).2.1
  have mem_of_dvd (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (hd : p ∣ n) : p ∈ P :=
    Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨h2, Nat.mem_primeFactors.mpr ⟨hp, hd, h.2.ne'⟩⟩,
      by simpa using h17⟩
  have corePrimes : ∀ p ∈ smallCore, p.Prime ∧ p ≠ 2 ∧ p ≠ 17 := by
    intro p hp
    simp only [smallCore, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have smallSub : smallCore ⊆ P := by
    intro p hp
    obtain ⟨prime, h2, hne17⟩ := corePrimes p hp
    exact mem_of_dvd p prime h2 hne17 (hcore p hp)
  have sub : core ⊆ P :=
    Finset.insert_subset (mem_of_dvd 26161 (by norm_num) (by decide) (by decide) h26161) smallSub
  have either := force_271_or_487 hP E (by omega) (by omega) sub
  by_cases d271 : 271 ∣ n
  · by_cases d487 : 487 ∣ n
    · have h271 := mem_of_dvd 271 (by norm_num) (by decide) (by decide) d271
      have h487 := mem_of_dvd 487 (by norm_num) (by decide) (by decide) d487
      have exclude (p : ℕ) (hp : p ∈ ({541, 577} : Finset ℕ)) : ¬ p ∣ n := by
        intro hd
        have cert : ∀ q ∈ ({541, 577} : Finset ℕ), q.Prime ∧ q ≠ 2 ∧ q ≠ 17 ∧
            (2 : ℚ) ≤ ∏ x ∈ insert q (insert 271 (insert 487 core)), (1 + 1 / (x : ℚ)) := by
          intro q hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;>
            norm_num [core, smallCore, Finset.prod_insert, Finset.prod_singleton]
        obtain ⟨prime, h2, hne17, hprod⟩ := cert p hp
        exact lower_kill hP h17 E
          (Finset.insert_subset (mem_of_dvd p prime h2 hne17 hd)
            (Finset.insert_subset h271 (Finset.insert_subset h487 sub))) hprod
      have bound := hC n h rep he ha h3 hcore h26161 no823 d271 d487
        (exclude 541 (by decide)) (exclude 577 (by decide))
      omega
    · have bound := hA n h rep he ha h3 hcore h26161 no823 d271 d487
      omega
  · have d487 := dvd_of_mem 487 (either.resolve_left fun hx => d271 (dvd_of_mem 271 hx))
    have bound := hB n h rep he ha h3 hcore h26161 no823 d487 d271
    omega

end

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H1_R2_H4_R2_H2_R1_H2_R1
