import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2


/-! The fresh-layer argument and the support cap start from the merged parent
reduction 67670. Here the base is the odd repeated component 14379237889.
New layer primes cannot be 2 since they do not divide the preceding layer.
Counting these primes fixes the exponent of 65537 at 128. The exterior
valuation of 14379237889 is then divided between simple and repeated donors. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.Erdos1052H2H1 (component_dvd lift_odd_dvd)

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2 (erdos1052_fresh_layer_general)

private theorem card_cap {S : Finset ℕ} (h : 65537 ∈ S)
    (hf : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hp : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097) :
    S.card ≤ 121 := by
  let f (z : ℕ) := (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ)))
  have hden {z : ℕ} (hz : z ∈ S) : 0 < (z:ℚ)-2-(S.card:ℚ) := by
    have : (S.card:ℚ) + 3 ≤ z := by exact_mod_cast (hf z hz).2
    linarith
  have hle {z : ℕ} (hz : z ∈ S) : 1 ≤ f z := by
    dsimp [f]
    apply (le_div_iff₀ (hden hz)).mpr
    linarith [Nat.cast_nonneg (α := ℚ) S.card]
  have hrest : 1 ≤ ∏ z ∈ S.erase 65537, f z :=
    Finset.one_le_prod (fun _ hz => hle (Finset.mem_of_mem_erase hz))
  change (∏ z ∈ S, f z) ≤ _ at hp
  rw [← Finset.mul_prod_erase _ _ h] at hp
  have h1 : f 65537 ≤ 2101/2097 := (le_mul_of_one_le_right (by linarith [hle h]) hrest).trans hp
  have hh := (div_le_iff₀ (hden h)).mp h1
  norm_num at hh
  by_contra! hh'
  have hh'' : (122 : ℚ) ≤ S.card := by exact_mod_cast hh'
  linarith

private theorem mem_repeated_of_mod3 {n q : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h2 : 2 ∣ n) (h5 : 5 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (h3S : 3 ∉ S) (h5S : 5 ∉ S)
    (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ≠ 5) (hq3 : q % 3 = 2) (hqn : q ∣ n) :
    q ∈ S := by
  by_contra hqS
  obtain ⟨K, K', P, hP, hK, _, _, hE, hmem⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7.setup7 hn hS h2
  obtain ⟨_, _, hunique, _, _, _, _, _⟩ :=
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1.facts hP hK hE
  exact hq5 (hunique 3 (by decide) (by decide) h3S q
    ((hmem q).mpr ⟨hq, hq2, hqn, hqS⟩) 5
    ((hmem 5).mpr ⟨by decide, by decide, h5, h5S⟩) (by omega) (by decide))

private theorem component_layer_count {m r : ℕ} {S : Finset ℕ} {b : ℕ} (hb : b % 3 = 1) (hbo : Odd b) (hr2 : r ≠ 2)
    (hr : r.Prime) (hrOdd : Odd r) (hr3 : r % 3 = 2) (hrd : r ∣ b ^ m + 1)
    (hforce : ∀ q : ℕ, q.Prime → q % 3 = 2 → q ≠ 2 → q ∣ b ^ m + 1 → q ∈ S)
    (hlayer : ∀ x r : ℕ, r.Prime → Odd r → r % 3 = 2 → x % 3 = 1 →
      r ∣ x + 1 → ∃ q : ℕ, q.Prime ∧ q ≠ r ∧ q % 3 = 2 ∧
        q ∣ x ^ r + 1 ∧ ¬ q ∣ x + 1) :
    padicValNat r m < S.card := by
  classical
  let k := padicValNat r m
  obtain ⟨u, hu⟩ : r ^ k ∣ m := pow_padicValNat_dvd
  let a (i : ℕ) := u * r ^ i
  have ha_succ (i : ℕ) : a (i + 1) = a i * r := by
    dsimp [a]
    rw [pow_succ, mul_assoc]
  have hlevel_m (i : ℕ) (hi : i ≤ k) : b ^ a i + 1 ∣ b ^ m + 1 := by
    have ha : m = a i * r ^ (k - i) := by
      calc
        m = r ^ k * u := hu
        _ = u * (r ^ i * r ^ (k - i)) := by
          rw [← pow_add, Nat.add_sub_of_le hi, mul_comm]
        _ = a i * r ^ (k - i) := by rw [mul_assoc]
    rw [ha, pow_mul b (a i) (r ^ (k - i))]
    simpa using (hrOdd.pow (n := k - i)).nat_add_dvd_pow_add_pow (b ^ a i) 1
  have hlevel_succ (i : ℕ) : b ^ a i + 1 ∣ b ^ a (i + 1) + 1 := by
    rw [ha_succ, pow_mul b (a i) r]
    simpa using hrOdd.nat_add_dvd_pow_add_pow (b ^ a i) 1
  let : Fact r.Prime := ⟨hr⟩
  have hzero : (b : ZMod r) ^ u + 1 = 0 := by
    have hz := (ZMod.natCast_eq_zero_iff _ r).mpr hrd
    push_cast at hz
    rw [hu, mul_comm (r ^ k) u, pow_mul, ZMod.pow_card_pow] at hz
    exact hz
  have hbase (i : ℕ) : r ∣ b ^ a i + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ r).mp
    push_cast
    dsimp [a]
    rw [pow_mul, ZMod.pow_card_pow]
    exact hzero
  have hmod (i : ℕ) : b ^ a i % 3 = 1 := by
    change b ^ a i ≡ 1 [MOD 3]
    simpa using (show b ≡ 1 [MOD 3] from hb).pow (a i)
  let T (i : ℕ) := S.filter (fun q => q ∣ b ^ a i + 1)
  have hcard (i : ℕ) (hi : i ≤ k) : i + 1 ≤ (T i).card := by
    induction i with
    | zero =>
      have hmem : r ∈ T 0 := Finset.mem_filter.mpr ⟨hforce r hr hr3 hr2 hrd, hbase 0⟩
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    | succ i ih =>
      obtain ⟨q, hq, _, hq3, hqnext, hqprev⟩ :=
        hlayer (b ^ a i) r hr hrOdd hr3 (hmod i) (hbase i)
      have hqdiv : q ∣ b ^ a (i + 1) + 1 := by
        rwa [ha_succ, pow_mul]
      have hq2 : q ≠ 2 := by
        rintro rfl
        exact hqprev ((hbo.pow (n := a i)).add_odd (by decide : Odd 1)).two_dvd
      have hqS := hforce q hq hq3 hq2 (hqdiv.trans (hlevel_m (i + 1) hi))
      have hqT : q ∈ T (i + 1) := Finset.mem_filter.mpr ⟨hqS, hqdiv⟩
      have hqnot : q ∉ T i := fun h => hqprev (Finset.mem_filter.mp h).2
      have hsub : insert q (T i) ⊆ T (i + 1) := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp
        · exact hqT
        · obtain ⟨hpS, hpd⟩ := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨hpS, hpd.trans (hlevel_succ i)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hqnot] at hle
      exact (Nat.add_le_add_right (ih (Nat.le_of_succ_le hi)) 1).trans hle
  exact (hcard k le_rfl).trans (Finset.card_le_card (Finset.filter_subset _ _))

set_option maxHeartbeats 1000000 in
private theorem exact_exponent {n : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (h5 : 5 ∣ n) (h2 : 2 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hadm : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (hthin : ∏ z ∈ S, (((z:ℚ)+1)/((z:ℚ)-2-(S.card:ℚ))) ≤ 2101/2097)
    (hF : 65537 ∈ S) (hQ : 14379237889 ∈ S)
    (he : n.factorization 65537 % 256 = 128)
    (hf : n.factorization 14379237889 % 8192 = 4096)
    (hcross : n.factorization 65537 ≤ 121 + 2*padicValNat 65537 (n.factorization 14379237889)) :
    n.factorization 65537 = 128 := by
  let f := n.factorization 14379237889
  have hFprime := ((hS _).mp hF).1
  obtain ⟨hQprime, _, hQsq⟩ := (hS _).mp hQ
  have hQn : 14379237889 ∣ n := (dvd_pow_self _ (by decide : 2 ≠ 0)).trans hQsq
  have hseed : 65537 ∣ 14379237889 ^ f + 1 := by
    apply lift_odd_dvd (d := 4096) hf
    have minus : (14379237889 : ZMod 65537)^4096 = -1 := by reduce_mod_char
    apply (ZMod.natCast_eq_zero_iff _ 65537).mp
    push_cast
    rw [minus]
    exact neg_add_cancel 1
  have hforce (q : ℕ) (hp : q.Prime) (h3 : q%3=2) (hne : q ≠ 2)
      (hd : q ∣ 14379237889 ^ f + 1) : q ∈ S := by
    have hf2 : Even f := Nat.even_iff.mpr (by
      calc f % 2 = (f % 8192) % 2 := (Nat.mod_mod_of_dvd f (by decide : 2 ∣ 8192)).symm
           _ = 0 := by rw [show f % 8192 = 4096 from hf])
    have hno5 : ¬ 5 ∣ 14379237889 ^ f + 1 := by
      obtain ⟨k, hk⟩ := hf2.two_dvd
      have hm : 14379237889 ^ f + 1 ≡ 2 [MOD 5] := by
        rw [hk, pow_mul]
        simpa using ((by decide : 14379237889 ^ 2 ≡ 1 [MOD 5]).pow k).add_right 1
      intro h
      have hh := Nat.mod_eq_zero_of_dvd h
      change (14379237889 ^ f + 1) % 5 = 2 at hm
      exact (by decide : (2 : ℕ) ≠ 0) (hm.symm.trans hh)
    apply mem_repeated_of_mod3 hn h2 h5 hS
    · intro h
      exact (by decide : ¬128 ≤ 3) (hadm 3 h).1
    · intro h
      exact (by decide : ¬128 ≤ 5) (hadm 5 h).1
    · exact hp
    · exact hne
    · exact fun h => hno5 (h ▸ hd)
    · exact h3
    · exact component_dvd hn hQprime hQn hp hne hd
  have hc := component_layer_count (b := 14379237889) (m := f)
    (by decide) (by decide) (by decide : 65537 ≠ 2) hFprime
    (by decide) (by decide) hseed hforce (fun _ _ => erdos1052_fresh_layer_general)
  have hcap := card_cap hF hadm hthin
  change padicValNat 65537 (n.factorization 14379237889) < S.card at hc
  clear * - he hcross hc hcap
  omega

private theorem donor_alternative {n : ℕ} {S : Finset ℕ}
    (hn : n ≠ 0) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hF : 65537 ∈ S) (hQ : 14379237889 ∈ S) (hc : S.card ≤ 121)
    (h : n.factorization 14379237889 = 1 +
      ∑ p ∈ ((n.primeFactors.erase 2).erase 65537).erase 14379237889,
        (1+p^n.factorization p).factorization 14379237889) :
    let T := ((n.primeFactors.erase 2).erase 65537).erase 14379237889
    n.factorization 14379237889 ≤ 1 + 2 * ∑ p ∈ T.filter (· ∉ S), (1+p).factorization 14379237889 ∨
      ∃ p ∈ T, p ∈ S ∧ n.factorization 14379237889 ≤
        1 + 238 * (1+p^n.factorization p).factorization 14379237889 := by
  classical
  let T := ((n.primeFactors.erase 2).erase 65537).erase 14379237889
  let R := T.filter (· ∈ S)
  let w := fun p : ℕ => (1+p^n.factorization p).factorization 14379237889
  have sumSimple : ∑ p ∈ T.filter (· ∉ S), w p =
      ∑ p ∈ T.filter (· ∉ S), (1+p).factorization 14379237889 := by
    apply Finset.sum_congr rfl
    intro p hp
    obtain ⟨hT,hs⟩ := Finset.mem_filter.mp hp
    obtain ⟨_,hT⟩ := Finset.mem_erase.mp hT
    obtain ⟨_,hT⟩ := Finset.mem_erase.mp hT
    obtain ⟨hne,hP⟩ := Finset.mem_erase.mp hT
    obtain ⟨prime, dvd, _⟩ := Nat.mem_primeFactors.mp hP
    have pos := prime.factorization_pos_of_dvd hn dvd
    have hlt : ¬ 2 ≤ n.factorization p := fun hi =>
      hs ((hS p).mpr ⟨prime, hne, (prime.pow_dvd_iff_le_factorization hn).mpr hi⟩)
    simp [w, show n.factorization p = 1 by omega]
  have sumTotal : (∑ p ∈ R, w p) + (∑ p ∈ T.filter (· ∉ S), w p) = ∑ p ∈ T, w p :=
    Finset.sum_filter_add_sum_filter_not T (· ∈ S) w
  change n.factorization 14379237889 = 1 + ∑ p ∈ T, w p at h
  change n.factorization 14379237889 ≤ 1 + 2 * (∑ p ∈ T.filter (· ∉ S), (1+p).factorization 14379237889) ∨ _
  rw [← sumSimple]
  by_cases large : n.factorization 14379237889 ≤ 1 + 2 * ∑ p ∈ T.filter (· ∉ S), w p
  · exact Or.inl large
  right
  have hR : R.Nonempty := by
    by_contra! hempty
    rw [hempty, Finset.sum_empty, zero_add] at sumTotal
    omega
  obtain ⟨p, hp, hmax⟩ := R.exists_max_image w hR
  have sub : R ⊆ (S.erase 65537).erase 14379237889 := by
    intro q hq
    obtain ⟨hqT,hqS⟩ := Finset.mem_filter.mp hq
    obtain ⟨hneQ, hqT⟩ := Finset.mem_erase.mp hqT
    exact Finset.mem_erase.mpr ⟨hneQ,Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hqT).1,hqS⟩⟩
  have cR : R.card ≤ 119 := by
    have hh := Finset.card_le_card sub
    have hm : 14379237889 ∈ S.erase 65537 := Finset.mem_erase.mpr ⟨by decide, hQ⟩
    rw [Finset.card_erase_of_mem hm, Finset.card_erase_of_mem hF] at hh
    omega
  have hsum : (∑ q ∈ R, w q) ≤ 119 * w p :=
    (Finset.sum_le_card_nsmul R w (w p) hmax).trans (Nat.mul_le_mul_right _ cR)
  exact ⟨p,(Finset.mem_filter.mp hp).1,(Finset.mem_filter.mp hp).2,by change n.factorization 14379237889 ≤ 1 + 238 * w p; omega⟩

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 14379237889
    let e := n.factorization 65537
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase 65537).erase Q
    let u := ∑ p ∈ T, (1+p^n.factorization p).factorization Q
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    a % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ a) →
    e % 256 = 128 →
    (∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ e) →
    14379237889 ∈ S → 16 ∣ f →
    padicValNat 65537 (a) ≤ 119 →
    (f % 8192 = 4096 ∧
     4096*65537^4 ∣ f ∧
     e ≤ 121+2*padicValNat 65537 (f) ∧
     f = 1+padicValNat 14379237889 (e) +
       u ∧
     f ≤ 2*u) → e=128 → f=1+u →
    f ≤ 1+2*∑ p ∈ T.filter (· ∉ S), (1+p).factorization Q → a ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    let Q := 14379237889
    let e := n.factorization 65537
    let f := n.factorization Q
    let T := ((n.primeFactors.erase 2).erase 65537).erase Q
    let u := ∑ p ∈ T, (1+p^n.factorization p).factorization Q
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 →
    31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∣ n → 80 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, z = 65537 ∨ 40422 ≤ z) →
    8191 ∣ n → ¬ 7933 ∣ n → ¬ 16381 ∣ n → 19423 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 40422 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967 ∨
        q = 8191 ∨ q = 19423) →
    ¬ (126943 ∣ n ∧ ¬ 126943 ^ 2 ∣ n ∧ 131071 ∣ n ∧ ¬ 131071 ^ 2 ∣ n ∧
       155383 ∣ n ∧ ¬ 155383 ^ 2 ∣ n ∧ 262111 ∣ n ∧ ¬ 262111 ^ 2 ∣ n) →
    a % 32 = 16 → 65537 ∈ S →
    (∀ d ∈ ({3, 7, 17, 31, 41, 43, 73, 83, 109} : Finset ℕ), ¬ d ∣ a) →
    e % 256 = 128 →
    (∀ d ∈ ({7, 13, 41} : Finset ℕ), ¬ d ∣ e) →
    14379237889 ∈ S → 16 ∣ f →
    padicValNat 65537 (a) ≤ 119 →
    (f % 8192 = 4096 ∧
     4096*65537^4 ∣ f ∧
     e ≤ 121+2*padicValNat 65537 (f) ∧
     f = 1+padicValNat 14379237889 (e) +
       u ∧
     f ≤ 2*u) → e=128 → f=1+u →
    (∃ p ∈ T, p ∈ S ∧ f ≤ 1+238*(1+p^n.factorization p).factorization Q) → a ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 := by
  classical
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  refine ⟨max A B, ?_⟩
  intro n; dsimp only; intro hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf16 hbound hcross
  have htwo : 2 ∣ n := dvd_of_one_le_padicValNat ((by decide : 1 ≤ 80).trans h80)
  have efix := exact_exponent hn h5 htwo hS hadm hthin hF hQ he hcross.1 hcross.2.2.1
  have htotal := hcross.2.2.2.1
  rw [efix, padicValNat.eq_zero_of_not_dvd (by decide : ¬14379237889 ∣ 128), Nat.add_zero] at htotal
  rcases donor_alternative hn.2.ne' hS hF hQ (card_cap hF hadm hthin) htotal with simple | repeated
  · exact (hA n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf16 hbound hcross efix htotal simple).trans (le_max_left _ _)
  · exact (hB n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf16 hbound hcross efix htotal repeated).trans (le_max_right _ _)

theorem necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2.H2 → H1 ∧ H2 := by
  rintro ⟨A,h⟩
  constructor <;> refine ⟨A, ?_⟩
  all_goals intro n; dsimp only; intro hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf16 hbound hcross _ _ _; exact h n hn hns S hS hadm hthin h4 h3 h5 h7 h19 hsup h16 h64 h31 h223 h607 h3967 h80 hY hge h8191 h7933 h16381 h19423 hall hsimple hfour hm hF hma he hde hQ hf16 hbound hcross

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R2_H2_R1
