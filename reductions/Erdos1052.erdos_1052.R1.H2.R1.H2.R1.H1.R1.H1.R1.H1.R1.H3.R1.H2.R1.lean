import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1

/-! Seed restrictions for the three-prime kernel of the F8 case. -/

namespace OMA.FermatEightSeed

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.Erdos1052C17
  (class_root neg_one_of_dvd neg_one_ne_one no_div odd_mult pow_mod_class)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.Erdos1052C22
  (component_divisor dvd_pow_add_one_of_eq)

private theorem seed_mod_512 {z a : ℕ} (hz : z.Prime) (hz₂ : 2 < z)
    (ha : 256 ∣ a) (hd : z ∣ 2 ^ a + 1) : z % 512 = 1 := by
  let _ : Fact z.Prime := ⟨hz⟩
  obtain ⟨m, rfl⟩ := ha
  have hneg : ((2 : ZMod z) ^ m) ^ 256 = -1 := by
    rw [← pow_mul, mul_comm]
    exact neg_one_of_dvd hd
  have horder : orderOf ((2 : ZMod z) ^ m) = 2 ^ (8 + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := 8)
      (by rw [show (2 : ℕ) ^ 8 = 256 by decide, hneg]; exact neg_one_ne_one hz₂)
      (by rw [show (2 : ℕ) ^ (8 + 1) = 256 * 2 by decide, pow_mul, hneg]; norm_num)
  have hnonzero : (2 : ZMod z) ^ m ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by decide)] at hneg
    exact one_ne_zero (neg_eq_zero.mp hneg.symm)
  obtain ⟨k, hk⟩ := horder ▸ ZMod.orderOf_dvd_card_sub_one hnonzero
  norm_num at hk
  omega

private theorem seed_dvd_reduced {r b a k : ℕ} (ha : a = 256 * k)
    (hb : 2 ^ 256 ≡ b [MOD r]) (hd : r ∣ 2 ^ a + 1) : r ∣ b ^ k + 1 := by
  rw [ha, pow_mul] at hd
  exact ((hb.pow k).add_right 1 |>.dvd_iff dvd_rfl).mp hd

private theorem seed_12289_impossible {a : ℕ} (ha : a % 512 = 256)
    (hd : 12289 ∣ 2 ^ a + 1) : False := by
  obtain ⟨k, hak⟩ : ∃ k : ℕ, a = 256 * (2 * k + 1) := ⟨a / 512, by omega⟩
  have h := pow_mod_class (B := 997) (o := 24) (by decide)
    (seed_dvd_reduced hak (b := 997) (by decide) hd)
  have hlt : (2 * k + 1) % 24 < 24 := Nat.mod_lt _ (by decide)
  have hodd : (2 * k + 1) % 24 % 2 = 1 := by omega
  generalize (2 * k + 1) % 24 = t at h hlt hodd
  interval_cases t <;> first | (norm_num at hodd; done) | norm_num at h

set_option maxRecDepth 10000 in
set_option maxHeartbeats 800000 in
private theorem small_seed_prime {z a : ℕ} (hz : z.Prime) (hlo : 2626 ≤ z)
    (hhi : z ≤ 24989) (ha : a % 512 = 256) (hseed : z ∣ 2 ^ a + 1) :
    z = 13313 := by
  have ha₂ : 256 ∣ a := ⟨2 * (a / 512) + 1, by omega⟩
  have hmod := seed_mod_512 hz (by omega) ha₂ hseed
  let u := z / 512
  have heq : z = 512 * u + 1 := by dsimp [u]; omega
  have hul : 5 ≤ u := by omega
  have huh : u ≤ 48 := by omega
  have htab (v : ℕ) (hv₁ : 5 ≤ v) (hv₂ : v ≤ 48) (hp : (512 * v + 1).Prime) :
      v = 24 ∨ v = 26 ∨ ∃ t : ℕ, Odd t ∧ ((2 : ℕ) ^ 256) ^ t % (512 * v + 1) = 1 := by
    interval_cases v <;> first
    | (norm_num at hp; done)
    | (norm_num; done)
    | exact Or.inr (Or.inr ⟨9, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨15, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨19, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨21, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨23, by decide, by decide⟩)
    | exact Or.inr (Or.inr ⟨35, by decide, by decide⟩)
  rcases htab u hul huh (heq ▸ hz) with hu | hu | ⟨t, ht, hm⟩
  · have hz' : z = 12289 := by omega
    exact (seed_12289_impossible ha (hz' ▸ hseed)).elim
  · omega
  · exact (no_div (by omega) ht (heq.symm ▸ hm) ha₂ hseed).elim

set_option maxRecDepth 10000 in
private theorem large_companion {a : ℕ} (ha : a % 512 = 256)
    (h : 13313 ∣ 2 ^ a + 1) : 39937 ∣ 2 ^ a + 1 :=
  class_root (q := 39937) (o := 104) (t := 52) (by omega) h
    (by decide) (by decide) rfl (by decide) (by decide)

private theorem forced_repeat_of_forbidden_successor {n r q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hr : r.Prime) (hr₂ : r ≠ 2) (hrn : r ∣ n)
    (hq₂ : q.Coprime 2) (hq : q ∣ r + 1) (hqn : ¬ q ∣ n) : r ∈ S := by
  by_contra hrs
  have hsq : ¬ r ^ 2 ∣ n := fun hd => hrs ((hS r).mpr ⟨hr, hr₂, hd⟩)
  have hlt : n.factorization r < 2 := by
    by_contra! hge
    exact hsq ((hr.pow_dvd_iff_le_factorization hn.2.ne').mpr hge)
  have hpos := hr.factorization_pos_of_dvd hn.2.ne' hrn
  have hsimple : n.factorization r = 1 := by omega
  exact hqn (component_divisor hn hr hrn hq₂ (by simpa only [hsimple, pow_one] using hq))

-- Uses note #237541 for the rank-three description, supplied here as an explicit hypothesis.
-- PR #8836 supplies the companion 39937 and identifies 1051 as its forbidden successor factor.
-- Here the companion excludes the last small seed prime in the F8 rank-three shape.
theorem rankThree_noOtherSeed {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hshape : S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321}) (hlo : 2626 ≤ z) (hhi : z ≤ 24989)
    (ha : padicValNat 2 n % 512 = 256) (h1051 : ¬ 1051 ∣ n) :
    ¬ z ∣ 2 ^ padicValNat 2 n + 1 := by
  intro hs
  have hzs : z ∈ S := by rw [hshape]; simp
  have hz := ((hS z).mp hzs).1
  have h13313 := small_seed_prime hz hlo hhi ha hs
  have hfac : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  have h39937 : 39937 ∣ n :=
    component_divisor hn Nat.prime_two h2 (by decide) (by rw [hfac]; exact large_companion ha (h13313 ▸ hs))
  have hs39937 : 39937 ∈ S :=
    forced_repeat_of_forbidden_successor hn hS (by norm_num) (by decide) h39937
      (by decide) (by decide) h1051
  rw [hshape, h13313] at hs39937
  norm_num at hs39937

private theorem rankThree_forbid_seed_divisor {n z d r q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hshape : S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321}) (hhi : z ≤ 24989) (ha : padicValNat 2 n % 512 = 256)
    (hr : r.Prime) (hrbig : 24989 < r) (hrP : r ≠ 1238926361552897) (hrQ : r ≠ 93461639715357977769163558199606896584051237541638188580280321)
    (hq₂ : q.Coprime 2) (hq : q ∣ r + 1) (hqn : ¬ q ∣ n)
    (hseed : r ∣ 2 ^ (256 * d) + 1) : ¬ d ∣ padicValNat 2 n / 256 := by
  let a := padicValNat 2 n
  change a % 512 = 256 at ha
  intro hd
  change d ∣ a / 256 at hd
  obtain ⟨j, hj⟩ := hd
  have hodd : Odd (a / 256) := ⟨a / 512, by omega⟩
  rw [hj] at hodd
  have hjodd := (Nat.odd_mul.mp hodd).2
  have hdecomp : a = (256 * d) * j := by
    calc a = 256 * (a / 256) := by omega
      _ = (256 * d) * j := by rw [hj, Nat.mul_assoc]
  have hfac : n.factorization 2 = a := Nat.factorization_def n Nat.prime_two
  have h2 : 2 ∣ n := Nat.dvd_of_factorization_pos (by omega : n.factorization 2 ≠ 0)
  have hrcop : r.Coprime 2 := (hr.odd_of_ne_two (by omega)).coprime_two_right
  have hrn : r ∣ n := component_divisor hn Nat.prime_two h2 hrcop (by
    rw [hfac, hdecomp]
    exact hseed.trans (odd_mult hjodd))
  have hrs := forced_repeat_of_forbidden_successor hn hS hr (by omega) hrn hq₂ hq hqn
  rw [hshape] at hrs
  simp [show r ≠ z by omega, hrP, hrQ] at hrs

-- Each listed divisor of a/256 would produce a third repeated prime larger than 24989.
set_option maxRecDepth 20000 in
set_option maxHeartbeats 800000 in
theorem rankThree_oddPartRestrictions {n z : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hshape : S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321}) (hhi : z ≤ 24989) (ha : padicValNat 2 n % 512 = 256)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 → q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    ∀ d ∈ ([9, 13, 19, 21, 23, 35, 37, 41, 49, 57, 61, 79] : List ℕ), ¬ d ∣ padicValNat 2 n / 256 := by
  have block (d r q : ℕ) (hr : r.Prime) (hrbig : 24989 < r) (hrP : r ≠ 1238926361552897) (hrQ : r ≠ 93461639715357977769163558199606896584051237541638188580280321)
      (hqp : q.Prime) (hqbig : q < 2100) (hqb : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ))
      (hq₂ : q.Coprime 2) (hq : q ∣ r + 1) (hseed : r ∣ 2 ^ (256 * d) + 1) :=
    rankThree_forbid_seed_divisor hn hS hshape hhi ha hr hrbig hrP hrQ hq₂ hq (hforb q hqp hqbig hqb) hseed
  intro d hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block 9 101377 173 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 13 39937 1051 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 19 12451841 13 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 21 1376257 13 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 23 5369857 17 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 35 8995841 71 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 37 37889 421 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 41 83969 311 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 49 301057 109 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 57 15817729 661 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 61 2810881 17 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)
  · exact block 79 80897 97 (by norm_num) (by decide) (by decide) (by decide) (by norm_num) (by decide) (by decide) (by decide) (by decide) (by apply dvd_pow_add_one_of_eq (by decide); push_cast; reduce_mod_char)

end OMA.FermatEightSeed

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1

-- The classification in note #237541 places rank three in this branch.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 512 = 256 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    ∀ z : ℕ, S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321} → z ≤ 24989 →
    (¬ z ∣ 2 ^ padicValNat 2 n + 1) →
    (∀ d ∈ ([9, 13, 19, 21, 23, 35, 37, 41, 49, 57, 61, 79] : List ℕ),
      ¬ d ∣ padicValNat 2 n / 256) →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 2100 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →
    223 ∣ n → 607 ∣ n → 48 ≤ padicValNat 2 n →
    5001 / 5000 < ∏ z ∈ S, (1 + 5 / (z : ℚ)) →
    2 ≤ S.card → S.card ≤ 44 → (∀ z ∈ S, 2626 ≤ z) → (∃ z ∈ S, z ≤ 1100219) →
    padicValNat 2 n % 512 = 256 →
    1238926361552897 ^ 8 ∣ n →
    n.factorization 1238926361552897 % 32 ≠ 16 →
    n.factorization 1238926361552897 % 64 ≠ 32 →
    (¬ ∃ z : ℕ, S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321} ∧ z ≤ 24989) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
  rintro ⟨A₁, h₁⟩ ⟨A₂, h₂⟩
  refine ⟨max A₁ A₂, ?_⟩
  intro n hn hsqf S hS hadm hadmProd h4 h3 h5 h7 h19 hN h16 h64 h31 hwhite
    h223 h607 h48 hthick hcardlo hcardhi hlo hsmall ha hp8 hp32 hp64
  by_cases h : ∃ z : ℕ, S = {z, 1238926361552897, 93461639715357977769163558199606896584051237541638188580280321} ∧ z ≤ 24989
  · obtain ⟨z, hshape, hzhi⟩ := h
    have hforb (q : ℕ) (hq : q.Prime) (hqlt : q < 2100)
        (hqnot : q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ)) : ¬ q ∣ n := by
      intro hqn
      rcases hwhite q hq hqn hqlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact hqnot (by decide)
    have hzlo : 2626 ≤ z := hlo z (by rw [hshape]; simp)
    have hnoSeed := OMA.FermatEightSeed.rankThree_noOtherSeed hn hS hshape hzlo hzhi ha
      (hforb 1051 (by norm_num) (by decide) (by decide))
    have hoddPart := OMA.FermatEightSeed.rankThree_oddPartRestrictions hn hS hshape hzhi ha hforb
    exact (h₁ n hn hsqf S hS hadm hadmProd h4 h3 h5 h7 h19 hN h16 h64 h31 hwhite
      h223 h607 h48 hthick hcardlo hcardhi hlo hsmall ha hp8 hp32 hp64 z hshape hzhi
      hnoSeed hoddPart).trans (le_max_left _ _)
  · exact (h₂ n hn hsqf S hS hadm hadmProd h4 h3 h5 h7 h19 hN h16 h64 h31 hwhite
      h223 h607 h48 hthick hcardlo hcardhi hlo hsmall ha hp8 hp32 hp64 h).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
