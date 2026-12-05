import OMAReductions.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1

namespace ModCertificates

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x => squareChain m t ((x * x) % m)

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem prime_of_certificate (k t a : ℕ) (hk : 0 < k) (hsize : k < 2 ^ (t + 1))
    (hc : let m := k * 2 ^ (t + 1) + 1
          squareChain m t (modularPower m a k) + 1 = m) :
    (k * 2 ^ (t + 1) + 1).Prime := by
  let m := k * 2 ^ (t + 1) + 1
  change m.Prime
  change squareChain m t (modularPower m a k) + 1 = m at hc
  have hm : 0 < m := by dsimp [m]; omega
  have hm' : 1 < m := by
    dsimp [m]
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    dsimp [m]
    rw [pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    simp [Nat.dvd_iff_mod_eq_zero, hmOdd] at h2m
  let : Fact d.Prime := ⟨hd⟩
  let : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    push_cast at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    dsimp [m]
    nlinarith
  omega



/-- Kernel-checkable exponents for the first coefficient tier. -/
private def expW : ℕ → ℕ
  | 4861 => 2492
  | 8929 => 1966
  | 9323 => 3013
  | 12527 => 2435
  | 13007 => 1655
  | 16519 => 3434
  | 16987 => 2748
  | 17597 => 3799
  | 22727 => 1371
  | 24151 => 2508
  | 25171 => 2456
  | 25343 => 1989
  | 29629 => 1498
  | 30091 => 2184
  | 41809 => 1402
  | 42257 => 2667
  | 42409 => 1506
  | 45737 => 2375
  | 48091 => 1476
  | 56543 => 2501
  | 57467 => 1259
  | 60737 => 1411
  | 61519 => 1290
  | 65539 => 1822
  | 73849 => 1202
  | 76261 => 2156
  | 77521 => 3336
  | 82267 => 2904
  | 88007 => 2843
  | 89003 => 1285
  | 89521 => 1564
  | 90019 => 3470
  | 90529 => 2518
  | 91291 => 3432
  | 98327 => 2911
  | 101363 => 1953
  | 104089 => 3550
  | 104207 => 1371
  | 106637 => 1579
  | 109639 => 1426
  | 111439 => 1366
  | 116731 => 1736
  | 124561 => 3236
  | 126743 => 2117
  | 127711 => 1496
  | 132887 => 1363
  | 136429 => 1462
  | 138143 => 1225
  | 143401 => 1324
  | 143629 => 2082
  | 145637 => 1531
  | 148669 => 1718
  | 149239 => 1666
  | 154823 => 3725
  | 156887 => 3627
  | 158507 => 1651
  | 160159 => 1906
  | 165931 => 2204
  | 168109 => 1834
  | 170267 => 1595
  | 172741 => 1440
  | 175759 => 1482
  | 182957 => 1843
  | 185177 => 2279
  | 186023 => 4089
  | 190283 => 1857
  | 191071 => 2176
  | 192013 => 3768
  | 195443 => 2873
  | 201709 => 2726
  | 201947 => 1463
  | 202219 => 3110
  | 204301 => 2492
  | 204623 => 1909
  | 205913 => 3641
  | 208729 => 2426
  | 209179 => 1398
  | 209371 => 3540
  | 212419 => 2302
  | 213859 => 2246
  | 213901 => 2192
  | 215417 => 1271
  | 216023 => 2073
  | 218521 => 3668
  | 220771 => 2968
  | 221251 => 4064
  | 226099 => 2386
  | 228233 => 1597
  | 229249 => 3446
  | 231799 => 2102
  | 234211 => 2992
  | 235577 => 2351
  | 238801 => 1992
  | 239431 => 1716
  | 239543 => 1949
  | 242357 => 3507
  | 243137 => 1231
  | 247609 => 1438
  | 248401 => 2368
  | 249079 => 2842
  | 249107 => 2023
  | 252983 => 1913
  | 253733 => 1293
  | 258173 => 3161
  | 258443 => 3857
  | 258691 => 2180
  | 260207 => 1223
  | 260363 => 3621
  | 261593 => 1229
  | 263387 => 1419
  | 266003 => 4089
  | 267511 => 3748
  | 270241 => 1600
  | _ => 0

/-- The certificate data needed by `prime_of_certificate` for coefficient `k`. -/
private def certOk (k : ℕ) : Prop :=
  let t := expW k - 1
  let m := k * 2 ^ (t + 1) + 1
  0 < k ∧ 0 < expW k ∧ k < 2 ^ (t + 1) ∧
    squareChain m t (modularPower m 3 k) + 1 = m

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
private theorem primeCert (k : ℕ) (h : certOk k) : (k * 2 ^ expW k + 1).Prime := by
  dsimp [certOk] at h
  obtain ⟨hk0, hn0, hsize, hc⟩ := h
  have hs : expW k - 1 + 1 = expW k := Nat.sub_add_cancel hn0
  have hp := prime_of_certificate k (expW k - 1) 3 hk0 hsize hc
  rwa [hs] at hp


end ModCertificates

open ModCertificates

set_option maxRecDepth 50000 in
set_option maxHeartbeats 400000000 in
theorem OMA.solution : OMA.R_SierpinskiNumber_prime_sierpinski_problem_R1_H1_R1_H2_R1.H1 := by
  intro k hk
  refine ⟨expW k, ?_, ?_⟩
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · exact primeCert k (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp [certOk] <;> decide +kernel)
