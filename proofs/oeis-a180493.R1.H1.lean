import OMAReductions.R_oeis_a180493_R1

-- Step oeis-a180493.R1.H1: hypothesis H1 of reduction oeis-a180493.R1
-- Credit: @pankajarm
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 1000 → (A180491 (prime n) ∣ (prime n).factorial ↔ n ∈ listed)

namespace OMA_oeis_a180493_R1_H1

open OMA.S_oeis_a180493

private def primes89 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89]

private def witPrimes : List ℕ :=
  [7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma primes89_all_prime : ∀ q ∈ primes89, q.Prime := by
  decide

private lemma witPrimes_all_prime : ∀ q ∈ witPrimes, q.Prime ∧ 7 ≤ q := by
  decide

private lemma exists_dvd_primes89 : ∀ m : ℕ, 2 ≤ m → m ≤ 89 → ∃ q ∈ primes89, q ∣ m := by
  decide

private def isPrime7921 (k : ℕ) : Bool :=
  Nat.ble 2 k && primes89.all (fun q => Nat.beq k q || Nat.beq (k % q) 0 == false)

private lemma isPrime7921_iff (k : ℕ) (hk : k < 7921) :
    isPrime7921 k = true ↔ k.Prime := by
  unfold isPrime7921
  simp only [Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Nat.beq_eq, beq_iff_eq, Bool.eq_false_iff, ne_eq]
  constructor
  · rintro ⟨hk2, hall⟩
    rw [Nat.prime_def_le_sqrt]
    refine ⟨hk2, ?_⟩
    intro m hm2 hmsqrt hmdvd
    have hmsq : m * m ≤ k := Nat.le_sqrt.mp hmsqrt
    have hm89 : m ≤ 89 := by
      by_contra hgt
      have hm90 : 90 ≤ m := by omega
      have : 90 * 90 ≤ m * m := Nat.mul_le_mul hm90 hm90
      omega
    obtain ⟨q, hqmem, hqdvd⟩ := exists_dvd_primes89 m hm2 hm89
    have hqle : q ≤ m := Nat.le_of_dvd (by omega) hqdvd
    have hqlt : q < k := by
      have : 2 * m ≤ m * m := Nat.mul_le_mul_right m hm2
      omega
    have hqk : q ∣ k := hqdvd.trans hmdvd
    rcases hall q hqmem with rfl | hne
    · omega
    · exact hne (Nat.mod_eq_zero_of_dvd hqk)
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro q hqmem
    have hqp : q.Prime := primes89_all_prime q hqmem
    by_cases heq : k = q
    · exact Or.inl heq
    · right
      intro hmod
      have hdvd : q ∣ k := Nat.dvd_of_mod_eq_zero hmod
      exact heq ((Nat.prime_dvd_prime_iff_eq hqp hp).mp hdvd).symm

private def isListed (n : ℕ) : Bool :=
  (Nat.ble 1 n && Nat.ble n 19) ||
  (Nat.ble 21 n && Nat.ble n 27) ||
  Nat.beq n 29 || Nat.beq n 30 || Nat.beq n 35 ||
  Nat.beq n 38 || Nat.beq n 39 || Nat.beq n 40 || Nat.beq n 53

private lemma isListed_iff (n : ℕ) : isListed n = true ↔ n ∈ listed := by
  unfold isListed listed
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq,
    Finset.mem_union, Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
  omega

private def a180491Go (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, k, acc => a180491Go m fuel (k + 1) (acc * (m % k))

private lemma a180491Go_eq (m : ℕ) : ∀ fuel k acc : ℕ,
    a180491Go m fuel k acc = acc * ∏ i ∈ Finset.Ico k (k + fuel), (m % i)
  | 0, k, acc => by simp [a180491Go]
  | fuel + 1, k, acc => by
    unfold a180491Go
    rw [a180491Go_eq m fuel (k + 1) (acc * (m % k))]
    have hIco : Finset.Ico k (k + (fuel + 1)) = insert k (Finset.Ico (k + 1) (k + 1 + fuel)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.prod_insert (by simp)]
    ring

private def a180491Fast (m : ℕ) : ℕ :=
  a180491Go m (m - 2) 2 1

private lemma a180491Fast_eq (m : ℕ) (hm : 2 ≤ m) : a180491Fast m = A180491 m := by
  unfold a180491Fast A180491
  rw [a180491Go_eq, one_mul]
  have : 2 + (m - 2) = m := by omega
  rw [this]

private def modInvGo (d : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, s0, _ => s0
  | fuel + 1, a, b, s0, s1 =>
    match Nat.beq b 0 with
    | true => s0
    | false =>
      let q := a / b
      let r := a % b
      let s2 := (s0 + d - (q * s1) % d) % d
      modInvGo d fuel b r s1 s2

private def modInv (j d : ℕ) : ℕ :=
  if Nat.ble d 1 then 0 else modInvGo d 25 d (j % d) 0 1

private def countIntDiv (p j lo hi d : ℕ) : ℕ :=
  if Nat.ble hi lo then 0
  else
    let inv := modInv j d
    if Nat.beq ((j * inv) % d) 1 then
      let r := (p * inv) % d
      (hi + d - r) / d - (lo + d - r) / d
    else 0

private lemma countIntDiv_le (p j lo hi d : ℕ) (hd : 1 ≤ d) (hj : 1 ≤ j)
    (hdiv : ∀ k ∈ Finset.Ioc lo hi, p / k = j) :
    countIntDiv p j lo hi d ≤ ((Finset.Ioc lo hi).filter (fun k => d ∣ p % k)).card := by
  unfold countIntDiv
  split_ifs with hle
  · exact Nat.zero_le _
  · dsimp only
    split_ifs with hinv
    · have hinv' : (j * modInv j d) % d = 1 := Nat.beq_eq.mp hinv
      set inv := modInv j d
      set r := (p * inv) % d
      have hr : r < d := Nat.mod_lt _ (by omega)
      set a := (lo + d - r) / d
      set b := (hi + d - r) / d
      have hcard_eq : (Finset.Ico a b).card = b - a := Nat.card_Ico a b
      rw [← hcard_eq]
      refine Finset.card_le_card_of_injOn (fun t => r + t * d) ?_ ?_
      · intro t ht
        simp only [Finset.mem_coe, Finset.mem_Ico] at ht
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ioc]
        have hlo : lo < r + t * d := by
          have h1 : lo + d - r < (t + 1) * d := by
            have := Nat.lt_mul_of_div_lt (by omega : (lo + d - r) / d < t + 1) (by omega : 0 < d)
            linarith
          have h2 : (t + 1) * d = r + t * d + d - r := by
            have : (t + 1) * d = t * d + d := by ring
            omega
          omega
        have hhi : r + t * d ≤ hi := by
          have h1 : (t + 1) * d ≤ hi + d - r := by
            calc (t + 1) * d ≤ b * d := Nat.mul_le_mul_right d ht.2
              _ ≤ hi + d - r := Nat.div_mul_le_self (hi + d - r) d
          have h2 : (t + 1) * d = r + t * d + d - r := by
            have : (t + 1) * d = t * d + d := by ring
            omega
          omega
        refine ⟨⟨hlo, hhi⟩, ?_⟩
        have hmem : r + t * d ∈ Finset.Ioc lo hi := Finset.mem_Ioc.mpr ⟨hlo, hhi⟩
        have hquot : p / (r + t * d) = j := hdiv (r + t * d) hmem
        have hmod_eq : p % (r + t * d) = p - j * (r + t * d) := by
          have hdm := Nat.div_add_mod p (r + t * d)
          rw [hquot, Nat.mul_comm] at hdm
          omega
        rw [hmod_eq]
        have hle_mul : j * (r + t * d) ≤ p := by
          have hdm := Nat.div_add_mod p (r + t * d)
          rw [hquot, Nat.mul_comm] at hdm
          omega
        have hmod1 : (j * (r + t * d)) % d = p % d := by
          calc (j * (r + t * d)) % d
              = (j * r + j * t * d) % d := by ring_nf
            _ = (j * r) % d := Nat.add_mul_mod_self_right (j * r) (j * t) d
            _ = (j * ((p * inv) % d)) % d := rfl
            _ = (j * (p * inv)) % d := Nat.mul_mod_mod j (p * inv) d
            _ = (p * (j * inv)) % d := by ring_nf
            _ = (p * ((j * inv) % d)) % d := (Nat.mul_mod_mod p (j * inv) d).symm
            _ = (p * 1) % d := by rw [hinv']
            _ = p % d := by simp
        exact (Nat.modEq_iff_dvd' hle_mul).mp hmod1
      · intro t₁ _ t₂ _ heq
        dsimp only at heq
        have hmul : t₁ * d = t₂ * d := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) hmul
    · exact Nat.zero_le _

private def vpFact (p q : ℕ) : ℕ :=
  p / q + p / (q ^ 2) + p / (q ^ 3) + p / (q ^ 4)

private lemma vpFact_eq (p q : ℕ) (hq : q.Prime) (hq7 : 7 ≤ q) (hp : p < 7920) :
    p.factorial.factorization q = vpFact p q := by
  have hlt : p < q ^ 5 := by
    have h1 : 16807 = 7 ^ 5 := by decide
    have h2 : 7 ^ 5 ≤ q ^ 5 := Nat.pow_le_pow_left hq7 5
    omega
  have hlog : Nat.log q p < 5 := by
    by_cases hp0 : p = 0
    · subst hp0; simp
    · exact Nat.log_lt_of_lt_pow hp0 hlt
  rw [Nat.factorization_factorial hq hlog]
  have hIco : Finset.Ico 1 5 = {1, 2, 3, 4} := by decide
  rw [hIco]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    pow_one, Nat.reduceEqDiff, or_self, not_false_eq_true]
  unfold vpFact
  omega

private def sumIntervalsGo (p q : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, j, acc =>
    let lo := p / (j + 1)
    let hi := min (p / j) (p - 1)
    let c1 := countIntDiv p j lo hi q
    let c2 := if Nat.ble (q * q) p then countIntDiv p j lo hi (q * q) else 0
    sumIntervalsGo p q fuel (j + 1) (acc + c1 + c2)

private def sumIntervals (p q J : ℕ) : ℕ :=
  sumIntervalsGo p q J 1 0

private lemma sumIntervalsGo_eq (p q : ℕ) : ∀ fuel j acc : ℕ,
    sumIntervalsGo p q fuel j acc =
      acc + ∑ i ∈ Finset.Ico j (j + fuel),
        (countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) q +
         if q * q ≤ p then countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) else 0)
  | 0, j, acc => by simp [sumIntervalsGo]
  | fuel + 1, j, acc => by
    unfold sumIntervalsGo
    rw [sumIntervalsGo_eq p q fuel (j + 1)]
    have hIco : Finset.Ico j (j + (fuel + 1)) = insert j (Finset.Ico (j + 1) (j + 1 + fuel)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp)]
    simp only [Nat.ble_eq]
    omega

private lemma e12_le_factorization (q m : ℕ) (hq : q.Prime) (hm : m ≠ 0) :
    (if q ∣ m then 1 else 0) + (if q * q ∣ m then 1 else 0) ≤ m.factorization q := by
  by_cases h2 : q * q ∣ m
  · have h1 : q ∣ m := dvd_trans (dvd_mul_right q q) h2
    have hpow : q ^ 2 ∣ m := by simpa [sq] using h2
    have hle : 2 ≤ m.factorization q := (hq.pow_dvd_iff_le_factorization hm).mp hpow
    simp [h1, h2, hle]
  · by_cases h1 : q ∣ m
    · have hpow : q ^ 1 ∣ m := by simpa using h1
      have hle : 1 ≤ m.factorization q := (hq.pow_dvd_iff_le_factorization hm).mp hpow
      simp [h1, h2, hle]
    · simp [h1, h2]

private lemma sumIntervals_le_factorization (p q J : ℕ) (hp : p.Prime) (hq : q.Prime)
    (hJp : J < p) :
    sumIntervals p q J ≤ (A180491 p).factorization q := by
  unfold sumIntervals
  rw [sumIntervalsGo_eq, zero_add]
  have hnz : ∀ k ∈ Finset.Ico 2 p, p % k ≠ 0 := by
    intro k hk hzero
    simp only [Finset.mem_Ico] at hk
    have hdvd : k ∣ p := Nat.dvd_of_mod_eq_zero hzero
    rcases (Nat.prime_def.mp hp).2 k hdvd with h1 | h2 <;> omega
  rw [A180491, Nat.factorization_prod_apply hnz]
  set I : ℕ → Finset ℕ := fun i => Finset.Ioc (p / (i + 1)) (min (p / i) (p - 1))
  have hdiv_I : ∀ i ∈ Finset.Ico 1 (1 + J), ∀ k ∈ I i, p / k = i := by
    intro i hi k hk
    simp only [Finset.mem_Ico] at hi
    simp only [I, Finset.mem_Ioc, le_min_iff] at hk
    have h1 : i * k ≤ p := by
      calc i * k ≤ i * (p / i) := Nat.mul_le_mul_left i hk.2.1
        _ ≤ p := Nat.mul_div_le p i
    have h2 : p < (i + 1) * k := by
      have : p / (i + 1) < k := hk.1
      have := Nat.lt_mul_of_div_lt this (by omega : 0 < i + 1)
      linarith
    exact Nat.div_eq_of_lt_le h1 h2
  have hsub_I : ∀ i ∈ Finset.Ico 1 (1 + J), I i ⊆ Finset.Ico 2 p := by
    intro i hi k hk
    simp only [Finset.mem_Ico] at hi ⊢
    simp only [I, Finset.mem_Ioc, le_min_iff] at hk
    have hi_le : i + 1 ≤ p := by omega
    have hge1 : 1 ≤ p / (i + 1) := Nat.div_pos hi_le (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (↑(Finset.Ico 1 (1 + J))) I := by
    intro i hi j hj hne
    change Disjoint (I i) (I j)
    rw [Finset.disjoint_left]
    intro k hki hkj
    have h1 := hdiv_I i hi k hki
    have h2 := hdiv_I j hj k hkj
    exact hne (h1.symm.trans h2)
  have hstep : ∀ i ∈ Finset.Ico 1 (1 + J),
      countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) q +
      (if q * q ≤ p then countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) else 0) ≤
      ∑ k ∈ I i, (p % k).factorization q := by
    intro i hi
    simp only [Finset.mem_Ico] at hi
    have hq1 : 1 ≤ q := hq.one_lt.le
    have hq2 : 1 ≤ q * q := by nlinarith
    have hc1 := countIntDiv_le p i (p / (i + 1)) (min (p / i) (p - 1)) q hq1 hi.1 (hdiv_I i (Finset.mem_Ico.mpr hi))
    have hc2 : (if q * q ≤ p then countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) else 0) ≤
        ((I i).filter (fun k => q * q ∣ p % k)).card := by
      split_ifs
      · exact countIntDiv_le p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) hq2 hi.1 (hdiv_I i (Finset.mem_Ico.mpr hi))
      · exact Nat.zero_le _
    calc countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) q +
          (if q * q ≤ p then countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) else 0)
        ≤ ((I i).filter (fun k => q ∣ p % k)).card + ((I i).filter (fun k => q * q ∣ p % k)).card :=
          Nat.add_le_add hc1 hc2
      _ = (∑ k ∈ I i, if q ∣ p % k then 1 else 0) + (∑ k ∈ I i, if q * q ∣ p % k then 1 else 0) := by
          simp [Finset.sum_boole]
      _ = ∑ k ∈ I i, ((if q ∣ p % k then 1 else 0) + (if q * q ∣ p % k then 1 else 0)) :=
          (Finset.sum_add_distrib).symm
      _ ≤ ∑ k ∈ I i, (p % k).factorization q := by
          refine Finset.sum_le_sum fun k hk => ?_
          exact e12_le_factorization q (p % k) hq (hnz k (hsub_I i (Finset.mem_Ico.mpr hi) hk))
  calc ∑ i ∈ Finset.Ico 1 (1 + J),
        (countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) q +
         if q * q ≤ p then countIntDiv p i (p / (i + 1)) (min (p / i) (p - 1)) (q * q) else 0)
      ≤ ∑ i ∈ Finset.Ico 1 (1 + J), ∑ k ∈ I i, (p % k).factorization q := Finset.sum_le_sum hstep
    _ = ∑ k ∈ (Finset.Ico 1 (1 + J)).biUnion I, (p % k).factorization q :=
        (Finset.sum_biUnion hdisj).symm
    _ ≤ ∑ k ∈ Finset.Ico 2 p, (p % k).factorization q := by
        refine Finset.sum_le_sum_of_subset ?_
        rw [Finset.biUnion_subset]
        exact hsub_I

private def checkOnePrime (k idx q J : ℕ) : Bool :=
  if Nat.beq q 0 then
    isListed idx && Nat.ble k 241 && Nat.beq (Nat.factorial k % a180491Fast k) 0
  else
    !isListed idx && witPrimes.contains q && Nat.blt J k && Nat.blt (vpFact k q) (sumIntervals k q J)

private lemma checkOnePrime_sound (k idx q J : ℕ) (hk : k.Prime) (hk_lt : k < 7920)
    (h : checkOnePrime k idx q J = true) :
    A180491 k ∣ k.factorial ↔ idx ∈ listed := by
  unfold checkOnePrime at h
  split_ifs at h with hq0
  · simp only [Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    have hlist : idx ∈ listed := (isListed_iff idx).mp h.1.1
    have hdvd : A180491 k ∣ k.factorial := by
      rw [← a180491Fast_eq k hk.two_le]
      exact Nat.dvd_of_mod_eq_zero h.2
    exact ⟨fun _ => hlist, fun _ => hdvd⟩
  · simp only [Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem, decide_eq_true_eq,
      Nat.blt_eq] at h
    obtain ⟨⟨⟨hnotl, hqmem⟩, hJk⟩, hlt⟩ := h
    have hnotlist : idx ∉ listed := by
      intro hm
      have := (isListed_iff idx).mpr hm
      rw [this] at hnotl
      contradiction
    obtain ⟨hqPrime, hq7⟩ := witPrimes_all_prime q hqmem
    have hnotdvd : ¬ A180491 k ∣ k.factorial := by
      intro hdvd
      have hle_fac : (A180491 k).factorization q ≤ k.factorial.factorization q :=
        (Nat.factorization_le_iff_dvd (by
          rw [A180491]
          exact Finset.prod_ne_zero_iff.mpr fun m hm h0 => by
            simp only [Finset.mem_Ico] at hm
            rcases (Nat.prime_def.mp hk).2 m (Nat.dvd_of_mod_eq_zero h0) with h1 | h2 <;> omega)
          (Nat.factorial_ne_zero k)).mpr hdvd q
      have h1 := sumIntervals_le_factorization k q J hk hqPrime hJk
      have h2 := vpFact_eq k q hqPrime hq7 hk_lt
      omega
    exact ⟨fun hd => (hnotdvd hd).elim, fun hm => (hnotlist hm).elim⟩

private def scanRange : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, _, c, ws => some (c, ws)
  | len + 1, k, c, ws =>
    if isPrime7921 k then
      match ws with
      | [] => none
      | (q, J) :: rest =>
        if checkOnePrime k (c + 1) q J then
          scanRange len (k + 1) (c + 1) rest
        else none
    else
      scanRange len (k + 1) c ws

private lemma scanRange_sound : ∀ len k c ws c' ws',
    k + len ≤ 7920 →
    c = Nat.count Nat.Prime k →
    scanRange len k c ws = some (c', ws') →
    c' = Nat.count Nat.Prime (k + len) ∧
    ∀ m : ℕ, k ≤ m → m < k + len → m.Prime →
      (A180491 m ∣ m.factorial ↔ (Nat.count Nat.Prime m + 1) ∈ listed)
  | 0, k, c, ws, c', ws', _, hc, h => by
    simp only [scanRange, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨h.1 ▸ hc, fun m h1 h2 _ => by omega⟩
  | len + 1, k, c, ws, c', ws', hle, hc, h => by
    unfold scanRange at h
    have hk_lt : k < 7920 := by omega
    have hcnt_succ : Nat.count Nat.Prime (k + 1) = Nat.count Nat.Prime k + if k.Prime then 1 else 0 :=
      Nat.count_succ Nat.Prime k
    cases hp : isPrime7921 k
    · rw [hp] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      have hnp : ¬ k.Prime := by
        intro hkp
        have := (isPrime7921_iff k (by omega)).mpr hkp
        rw [this] at hp
        contradiction
      have hc1 : c = Nat.count Nat.Prime (k + 1) := by
        rw [hcnt_succ, if_neg hnp, add_zero, hc]
      have ⟨hc', hall⟩ := scanRange_sound len (k + 1) c ws c' ws' (by omega) hc1 h
      refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 len] using hc', ?_⟩
      intro m hm1 hm2 hmp
      rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
      · exact (hnp hmp).elim
      · exact hall m (by omega) (by omega) hmp
    · rw [hp] at h
      simp only [↓reduceIte] at h
      have hkp : k.Prime := (isPrime7921_iff k (by omega)).mp hp
      cases ws with
      | nil => simp at h
      | cons hd rest =>
        rcases hd with ⟨q, J⟩
        dsimp only at h
        split_ifs at h with hchk
        · have hc1 : c + 1 = Nat.count Nat.Prime (k + 1) := by
            rw [hcnt_succ, if_pos hkp, hc]
          have ⟨hc', hall⟩ := scanRange_sound len (k + 1) (c + 1) rest c' ws' (by omega) hc1 h
          refine ⟨by simpa [Nat.add_assoc, Nat.add_comm 1 len] using hc', ?_⟩
          intro m hm1 hm2 hmp
          rcases Nat.eq_or_lt_of_le hm1 with rfl | hlt
          · rw [← hc]
            exact checkOnePrime_sound k (c + 1) q J hkp hk_lt hchk
          · exact hall m (by omega) (by omega) hmp

private def scanBlocks : ℕ → ℕ → ℕ → List (ℕ × ℕ) → Option (ℕ × List (ℕ × ℕ))
  | 0, _, c, ws => some (c, ws)
  | blocks + 1, k, c, ws =>
    match scanRange 99 k c ws with
    | none => none
    | some (c1, ws1) => scanBlocks blocks (k + 99) c1 ws1

private lemma scanBlocks_sound : ∀ blocks k c ws c' ws',
    k + blocks * 99 ≤ 7920 →
    c = Nat.count Nat.Prime k →
    scanBlocks blocks k c ws = some (c', ws') →
    c' = Nat.count Nat.Prime (k + blocks * 99) ∧
    ∀ m : ℕ, k ≤ m → m < k + blocks * 99 → m.Prime →
      (A180491 m ∣ m.factorial ↔ (Nat.count Nat.Prime m + 1) ∈ listed)
  | 0, k, c, ws, c', ws', _, hc, h => by
    simp only [scanBlocks, Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨by simpa [h.1] using hc, fun m h1 h2 _ => by omega⟩
  | blocks + 1, k, c, ws, c', ws', hle, hc, h => by
    unfold scanBlocks at h
    cases hstep : scanRange 99 k c ws with
    | none => simp [hstep] at h
    | some p1 =>
      rcases p1 with ⟨c1, ws1⟩
      simp only [hstep] at h
      have ⟨hc1, hall1⟩ := scanRange_sound 99 k c ws c1 ws1 (by omega) hc hstep
      have ⟨hc', hall2⟩ := scanBlocks_sound blocks (k + 99) c1 ws1 c' ws' (by omega) hc1 h
      refine ⟨by simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm 99] using hc', ?_⟩
      intro m hm1 hm2 hmp
      by_cases hlt : m < k + 99
      · exact hall1 m hm1 hlt hmp
      · exact hall2 m (by omega) (by omega) hmp

set_option maxRecDepth 4000 in
private def allWitnesses : List (ℕ × ℕ) :=
[
  (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0),
  (0,0), (0,0), (0,0), (11,5), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (0,0), (11,8), (0,0), (0,0), (7,12), (11,10),
  (17,6), (19,6), (0,0), (7,16), (17,7), (0,0), (0,0), (0,0), (19,8), (13,12), (23,7), (13,12), (17,9), (19,6), (31,5), (23,8),
  (11,18), (19,10), (23,7), (29,7), (0,0), (11,15), (17,10), (23,8), (29,6), (31,6), (37,6), (41,5), (43,5), (29,8), (19,9), (31,7),
  (19,7), (37,7), (31,6), (37,6), (47,6), (37,8), (53,5), (59,5), (31,8), (37,7), (43,7), (47,7), (29,9), (37,6), (41,6), (19,15),
  (59,6), (61,5), (71,5), (41,8), (47,8), (43,8), (41,8), (37,7), (41,7), (43,6), (47,6), (59,6), (67,6), (71,5), (79,5), (83,5),
  (53,8), (41,8), (43,8), (61,6), (67,6), (53,7), (83,5), (89,5), (67,7), (37,10), (59,8), (53,9), (59,6), (61,6), (67,6), (73,6),
  (41,9), (79,6), (71,7), (53,7), (67,8), (59,7), (53,8), (71,7), (61,6), (73,6), (41,7), (83,6), (43,8), (71,7), (79,7), (89,7),
  (67,6), (73,6), (79,6), (83,6), (79,7), (97,6), (89,7), (73,8), (73,7), (67,8), (97,7), (89,6), (83,8), (29,9), (79,8), (83,8),
  (73,9), (83,7), (97,7), (89,8), (79,6), (83,6), (97,6), (89,8), (83,8), (47,8), (67,8), (71,7), (79,7), (89,6), (97,6), (61,11),
  (83,9), (89,8), (67,10), (89,9), (89,8), (59,7), (61,10), (97,6), (97,8), (53,12), (83,9), (97,7), (71,10), (97,8), (79,10), (89,8),
  (61,10), (53,9), (83,10), (61,9), (79,9), (83,8), (67,9), (89,8), (59,12), (59,10), (67,7), (61,9), (67,9), (71,8), (89,8), (83,9),
  (73,9), (71,10), (71,9), (73,10), (73,8), (79,9), (97,8), (71,12), (41,12), (73,7), (67,10), (97,8), (59,10), (89,12), (79,8), (83,10),
  (89,10), (67,12), (97,10), (41,14), (79,8), (47,12), (59,10), (61,10), (79,8), (83,9), (71,9), (83,10), (61,11), (79,10), (89,10), (79,8),
  (59,11), (79,10), (89,7), (89,9), (79,9), (83,9), (67,14), (73,11), (67,12), (41,12), (97,11), (47,12), (89,10), (89,9), (89,10), (71,10),
  (83,9), (61,21), (73,14), (97,12), (83,10), (83,9), (97,7), (59,12), (67,12), (71,9), (97,10), (89,9), (47,15), (97,7), (73,11), (89,10),
  (61,13), (97,9), (97,11), (97,8), (79,9), (83,12), (73,14), (73,12), (89,12), (97,9), (89,12), (83,13), (67,12), (53,14), (61,10), (97,11),
  (61,12), (79,10), (97,8), (67,13), (59,12), (79,10), (73,12), (83,9), (59,12), (67,14), (83,14), (61,12), (67,10), (71,10), (73,11), (53,19),
  (79,12), (89,10), (47,13), (59,14), (53,15), (83,12), (61,13), (89,12), (79,12), (83,14), (89,10), (97,10), (67,13), (47,15), (79,12), (83,12),
  (67,18), (97,12), (83,12), (97,14), (79,11), (73,10), (83,11), (89,12), (41,17), (67,14), (71,12), (73,9), (83,12), (71,12), (73,10), (89,15),
  (43,18), (73,12), (53,18), (43,15), (41,14), (97,12), (59,11), (43,18), (47,16), (89,12), (79,14), (53,21), (79,9), (83,12), (67,13), (83,12),
  (61,32), (89,13), (97,13), (79,16), (53,20), (89,16), (41,18), (61,15), (83,15), (71,14), (73,18), (79,12), (83,12), (89,14), (83,13), (97,12),
  (71,15), (43,15), (79,14), (83,11), (59,12), (71,13), (59,18), (83,13), (97,13), (89,14), (71,12), (83,12), (67,15), (97,12), (83,19), (73,30),
  (73,17), (83,11), (43,26), (79,15), (89,12), (31,20), (37,15), (59,15), (71,12), (73,14), (89,10), (97,10), (73,15), (89,16), (79,24), (83,18),
  (59,20), (83,15), (79,16), (97,20), (73,11), (47,22), (97,16), (53,14), (59,15), (67,11), (71,15), (97,12), (79,13), (89,12), (67,12), (41,17),
  (97,13), (53,15), (79,16), (89,16), (89,15), (61,15), (97,10), (61,19), (73,15), (83,12), (97,12), (37,35), (71,14), (67,13), (97,15), (61,14),
  (59,15), (79,18), (89,13), (71,12), (29,19), (97,15), (47,20), (59,15), (73,12), (97,22), (83,16), (89,12), (73,21), (59,15), (97,12), (71,15),
  (79,20), (83,15), (97,15), (71,15), (79,18), (61,20), (67,15), (79,20), (59,16), (59,15), (73,23), (59,15), (97,14), (97,20), (83,14), (47,20),
  (89,20), (61,13), (79,14), (71,16), (83,15), (89,13), (97,13), (71,18), (79,11), (71,15), (73,20), (89,16), (79,20), (67,18), (59,18), (97,13),
  (67,18), (73,13), (79,15), (83,11), (89,18), (97,21), (79,17), (67,17), (83,14), (97,17), (71,15), (97,13), (89,15), (71,20), (59,17), (83,18),
  (73,15), (89,15), (97,14), (73,17), (71,16), (59,17), (67,27), (71,15), (67,13), (67,14), (97,15), (71,24), (73,17), (53,23), (83,18), (61,24),
  (67,15), (47,30), (79,15), (61,18), (71,19), (79,16), (83,15), (67,15), (73,20), (89,14), (71,16), (67,13), (97,20), (79,13), (89,15), (71,14),
  (73,15), (89,26), (79,21), (97,16), (71,22), (79,15), (83,19), (37,18), (73,17), (43,22), (89,27), (71,16), (73,16), (83,14), (73,20), (71,23),
  (79,19), (41,21), (79,16), (89,17), (67,18), (71,15), (73,12), (83,13), (97,14), (41,30), (73,18), (67,17), (71,20), (53,28), (79,16), (83,13),
  (89,16), (67,21), (79,23), (97,14), (97,15), (89,25), (41,24), (97,21), (47,22), (53,30), (59,18), (61,20), (67,18), (89,12), (67,24), (97,12),
  (89,16), (83,18), (71,15), (89,14), (83,19), (79,14), (79,22), (97,16), (83,30), (89,18), (73,14), (97,35), (79,15), (97,16), (61,23), (71,18),
  (41,24), (79,15), (89,15), (73,19), (83,22), (43,23), (53,23), (83,16), (61,21), (71,20), (73,21), (83,15), (89,15), (97,15), (79,18), (89,18),
  (79,15), (89,15), (79,23), (43,20), (53,18), (83,13), (47,30), (89,16), (53,26), (83,31), (73,24), (79,16), (83,16), (89,14), (83,15), (89,18),
  (73,21), (73,27), (79,18), (73,24), (97,17), (79,24), (83,20), (83,16), (97,21), (97,16), (67,20), (83,18), (79,16), (97,17), (67,24), (61,20),
  (61,32), (79,19), (83,15), (89,14), (31,22), (97,19), (43,30), (83,18), (71,16), (71,14), (83,15), (41,26), (67,19), (83,27), (89,18), (71,15),
  (79,17), (79,28), (83,21), (97,23), (89,16), (83,18), (97,16), (61,27), (89,24), (79,27), (73,19), (71,20), (89,14), (89,20), (43,27), (73,31),
  (89,23), (71,18), (73,20), (97,22), (83,20), (37,42), (97,15), (61,23), (73,19), (73,28), (73,26), (73,24), (71,32), (89,21), (89,20), (97,18),
  (53,23), (83,26), (89,25), (83,23), (79,20), (97,15), (73,22), (47,21), (59,18), (97,13), (97,16), (73,16), (79,15), (71,36), (89,25), (79,24),
  (89,33), (79,25), (89,20), (97,17), (97,24), (79,22), (71,30), (73,40), (89,14), (41,36), (73,25), (79,25), (97,18), (61,23), (83,19), (89,20),
  (73,21), (53,22), (97,21), (71,24), (89,27), (83,23), (73,33), (79,20), (79,29), (37,32), (89,18), (19,44), (83,28), (97,20), (41,27), (97,22),
  (37,41), (71,24), (71,53), (79,20), (83,18), (41,30), (43,30), (67,27), (83,18), (61,26), (67,26), (71,20), (97,20), (43,26), (97,16), (29,28),
  (79,21), (71,24), (79,24), (23,48), (97,14), (79,32), (71,36), (73,22), (89,29), (79,30), (89,19), (83,16), (73,27), (83,34), (61,40), (79,32),
  (89,29), (97,24), (71,30), (73,30), (79,27), (79,20), (71,21), (71,26), (89,16), (47,30), (53,24), (97,27), (67,32), (79,20), (83,18), (89,20),
  (73,35), (97,18), (47,40), (71,23), (73,25), (83,23), (61,30), (89,24), (53,30), (43,30), (47,24), (59,24), (73,21), (41,27), (83,24), (67,33),
  (89,19), (89,20), (97,18), (43,30), (83,28), (89,28), (67,24), (89,34), (79,20), (89,20), (43,27), (53,28), (73,40), (73,25), (83,24), (61,25),
  (53,32), (61,29), (73,35), (83,35), (37,35), (79,20), (83,24), (67,48), (97,19), (61,40), (97,21), (43,33), (97,28), (71,24), (89,30), (97,18),
  (89,26), (47,30), (83,22), (61,24), (71,21), (47,33), (83,20), (89,16), (97,16), (43,26), (83,23), (59,22), (97,27), (67,23), (73,25), (79,25),
  (89,20), (97,18), (37,42), (97,30), (89,24), (67,28), (89,29), (89,21), (97,19), (83,25), (73,31), (89,28), (67,21), (83,22), (73,27), (83,22),
  (89,20), (19,47), (97,16), (47,35), (47,39), (97,30), (67,36), (37,30), (53,34), (59,30), (83,26), (73,25), (79,33), (89,19), (83,28), (41,37),
  (79,32), (79,51), (89,34), (97,21), (97,40), (73,27), (43,32), (89,23), (61,35), (71,22), (73,20), (83,21), (73,30), (83,26), (97,22), (29,32),
  (73,24), (53,34), (71,47), (29,49), (67,29), (83,25), (83,32), (67,30), (71,30), (53,44), (83,39), (61,42), (71,42), (97,26), (79,41), (83,42),
  (89,22), (83,25), (79,32), (97,23), (89,27), (83,30), (89,21), (97,21), (79,24), (83,29), (97,20), (97,25), (59,29), (83,26), (71,21), (59,33),
  (71,24), (89,22), (79,34), (61,42), (97,30), (47,35), (53,28), (79,24), (71,35), (73,28), (79,23), (89,21), (97,20), (41,34), (47,30), (71,21),
  (59,29), (97,24), (83,37), (89,20), (79,29), (71,55), (53,35), (97,37), (61,32), (89,20), (73,30), (67,27), (97,24), (41,34), (59,32), (97,32),
  (67,25), (97,36), (89,22), (47,60), (97,22), (59,40), (97,26), (37,55), (83,31), (89,30), (97,30), (89,46), (89,26), (97,36), (71,26), (73,36),
  (97,42), (89,26), (79,33), (29,36), (31,30), (43,28), (47,27), (61,28), (79,24), (83,21), (89,18), (79,37), (89,24), (97,32), (43,42), (41,44),
  (83,32), (59,41), (73,39), (73,25), (71,33), (61,24), (53,35), (89,36), (59,28), (89,28), (53,43), (97,21), (83,20), (89,36), (89,34), (79,28),
  (67,30), (73,30), (37,49), (79,30), (83,26), (89,22), (53,33), (79,28)
]

set_option maxRecDepth 4000 in
set_option maxHeartbeats 8000000 in
private theorem scan_all_ok : scanBlocks 80 0 0 allWitnesses = some (1000, []) := rfl

end OMA_oeis_a180493_R1_H1

theorem OMA.solution : OMA.R_oeis_a180493_R1.H1 := by
  have hmain := OMA_oeis_a180493_R1_H1.scanBlocks_sound 80 0 0
    OMA_oeis_a180493_R1_H1.allWitnesses 1000 [] (by omega) (by simp)
    OMA_oeis_a180493_R1_H1.scan_all_ok
  obtain ⟨hcount, hall⟩ := hmain
  intro n hn1 hn1000
  have hlt_cnt : n - 1 < Nat.count Nat.Prime 7920 := by
    have : 0 + 80 * 99 = 7920 := by decide
    rw [this] at hcount
    omega
  have hp_lt : OMA.S_oeis_a180493.prime n < 7920 := by
    unfold OMA.S_oeis_a180493.prime
    exact Nat.nth_lt_of_lt_count hlt_cnt
  have hp_prime : (OMA.S_oeis_a180493.prime n).Prime := by
    unfold OMA.S_oeis_a180493.prime
    exact Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hp_cnt : Nat.count Nat.Prime (OMA.S_oeis_a180493.prime n) = n - 1 := by
    unfold OMA.S_oeis_a180493.prime
    exact Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime (n - 1)
  have hres := hall (OMA.S_oeis_a180493.prime n) (Nat.zero_le _) (by omega) hp_prime
  rw [hp_cnt, show n - 1 + 1 = n by omega] at hres
  exact hres
