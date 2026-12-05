import OMAStatements.S_oeis_a241786

namespace OMA.S_oeis_a241786_Proof

open OMA.S_oeis_a241786

/-- Valuation of `A - c` at a prime `p` equals valuation of `c` when `p ^ B ∣ A` and `0 < c < p ^ B`. -/
lemma factorization_sub_eq_of_dvd_of_lt {p B A c : ℕ} (hp : p.Prime)
    (hA : p ^ B ∣ A) (hc0 : 0 < c) (hc : c < p ^ B) (hcA : c ≤ A) :
    (A - c).factorization p = c.factorization p := by
  have hAc0 : A - c ≠ 0 := by
    have hle : p ^ B ≤ A := Nat.le_of_dvd (Nat.lt_of_lt_of_le hc0 hcA) hA
    omega
  set e := c.factorization p
  have he_dvd : p ^ e ∣ c := Nat.ordProj_dvd c p
  have he_lt : e < B := by
    by_contra h
    push Not at h
    have h1 : p ^ B ≤ p ^ e := Nat.pow_le_pow_right hp.pos h
    have h2 : p ^ e ≤ c := Nat.le_of_dvd hc0 he_dvd
    omega
  have he1_le : e + 1 ≤ B := he_lt
  have he1_dvd_A : p ^ (e + 1) ∣ A := dvd_trans (Nat.pow_dvd_pow p he1_le) hA
  have he_dvd_A : p ^ e ∣ A := dvd_trans (Nat.pow_dvd_pow p (Nat.le_succ e)) he1_dvd_A
  have h_le : e ≤ (A - c).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hAc0]
    exact Nat.dvd_sub he_dvd_A he_dvd
  have h_lt : (A - c).factorization p < e + 1 := by
    by_contra h
    push Not at h
    have h_dvd_sub : p ^ (e + 1) ∣ A - c := (hp.pow_dvd_iff_le_factorization hAc0).mpr h
    have h_dvd_c : p ^ (e + 1) ∣ c := by
      have hsub := Nat.dvd_sub he1_dvd_A h_dvd_sub
      rwa [Nat.sub_sub_self hcA] at hsub
    have h_le_c : e + 1 ≤ c.factorization p := (hp.pow_dvd_iff_le_factorization hc0.ne').mp h_dvd_c
    omega
  omega

/-- Fundamental Additivity Lemma: if `p ^ a ∣ M` and `r < p ^ a`, then
`(M + r)!.factorization p = M!.factorization p + r!.factorization p`. -/
lemma factorization_factorial_add_of_dvd_of_lt {p a M r : ℕ} (hp : p.Prime)
    (hM : p ^ a ∣ M) (hr : r < p ^ a) :
    (M + r).factorial.factorization p =
      M.factorial.factorization p + r.factorial.factorization p := by
  have : Fact p.Prime := ⟨hp⟩
  set b := max (a + 1) (Nat.log p (M + r) + 1)
  have hb1 : Nat.log p (M + r) < b := by omega
  have hb2 : Nat.log p M < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_right M r)) hb1
  have hb3 : Nat.log p r < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.le_add_left r M)) hb1
  have h_eq : ∀ n, Nat.log p n < b →
      n.factorial.factorization p = ∑ j ∈ Finset.Ico 1 b, n / p ^ j := by
    intro n hn
    rw [Nat.factorization_def _ hp]
    exact padicValNat_factorial hn
  rw [h_eq (M + r) hb1, h_eq M hb2, h_eq r hb3, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hja : j ≤ a
  · have h_dvd : p ^ j ∣ M := dvd_trans (Nat.pow_dvd_pow p hja) hM
    exact Nat.add_div_of_dvd_right h_dvd
  · push Not at hja
    have hr_lt_pj : r < p ^ j := lt_of_lt_of_le hr (Nat.pow_le_pow_right hp.pos (le_of_lt hja))
    rw [Nat.div_eq_of_lt hr_lt_pj, add_zero]
    rcases hM with ⟨c, rfl⟩
    set q := c / p ^ (j - a)
    set s := c % p ^ (j - a)
    have hcs : p ^ (j - a) * q + s = c := Nat.div_add_mod c (p ^ (j - a))
    have hs_lt : s < p ^ (j - a) := Nat.mod_lt c (pow_pos hp.pos _)
    have hpj : p ^ a * p ^ (j - a) = p ^ j := by
      rw [← pow_add, Nat.add_sub_of_le (le_of_lt hja)]
    have hM_eq : p ^ a * c = p ^ j * q + p ^ a * s := by
      calc p ^ a * c = p ^ a * (p ^ (j - a) * q + s) := by rw [hcs]
        _ = (p ^ a * p ^ (j - a)) * q + p ^ a * s := by ring
        _ = p ^ j * q + p ^ a * s := by rw [hpj]
    have hrem1 : p ^ a * s < p ^ j := by
      calc p ^ a * s < p ^ a * p ^ (j - a) := Nat.mul_lt_mul_of_pos_left hs_lt (pow_pos hp.pos _)
        _ = p ^ j := hpj
    have hrem2 : p ^ a * s + r < p ^ j := by
      have h1 : p ^ a * s + r < p ^ a * s + p ^ a := Nat.add_lt_add_left hr _
      have h2 : p ^ a * s + p ^ a = p ^ a * (s + 1) := by ring
      have h3 : p ^ a * (s + 1) ≤ p ^ a * p ^ (j - a) :=
        Nat.mul_le_mul_left _ hs_lt
      omega
    have hdiv1 : (p ^ j * q + p ^ a * s) / p ^ j = q := by
      rw [Nat.mul_add_div (pow_pos hp.pos j), Nat.div_eq_of_lt hrem1, add_zero]
    have hdiv2 : (p ^ j * q + (p ^ a * s + r)) / p ^ j = q := by
      rw [Nat.mul_add_div (pow_pos hp.pos j), Nat.div_eq_of_lt hrem2, add_zero]
    rw [hM_eq, add_assoc, hdiv1, hdiv2]

/-- Factorial valuation across any interval `(a, a + Q]`. -/
lemma factorization_factorial_add_eq_sum {p a Q : ℕ} :
    (a + Q).factorial.factorization p =
      a.factorial.factorization p + ∑ u ∈ Finset.Icc 1 Q, (a + u).factorization p := by
  induction Q with
  | zero => simp
  | succ Q ih =>
    have h1 : a + (Q + 1) = (a + Q) + 1 := by omega
    rw [h1, Nat.factorial_succ, Nat.factorization_mul (by omega) (Nat.factorial_ne_zero _),
        Finsupp.add_apply, ih]
    have hIcc : Finset.Icc 1 (Q + 1) = insert (Q + 1) (Finset.Icc 1 Q) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hIcc, Finset.sum_insert (by simp), h1]
    ring

/-- The `i`-th prime (0-indexed: `p 0 = 2, p 1 = 3, ...`). -/
noncomputable def nthPrime (i : ℕ) : ℕ := Nat.nth Nat.Prime i

lemma nthPrime_prime (i : ℕ) : (nthPrime i).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

lemma nthPrime_strictMono : StrictMono nthPrime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

lemma nthPrime_zero : nthPrime 0 = 2 := by
  simp [nthPrime]

/-- Every prime `≤ N` is `nthPrime i` for some `i`, and `nthPrime` enumerates all primes in order. -/
lemma primeFactorsList_dedup_factorial_prefix {N n : ℕ} (hN : nthPrime n ≤ N) :
    ((Nat.primeFactorsList N.factorial).dedup.take (n + 1)) =
      List.ofFn (fun i : Fin (n + 1) => nthPrime i.val) := by
  have hmem : ∀ p : ℕ, p ∈ (Nat.primeFactorsList N.factorial).dedup ↔ p.Prime ∧ p ≤ N := by
    intro p
    rw [List.mem_dedup, Nat.mem_primeFactorsList (Nat.factorial_ne_zero N)]
    constructor
    · rintro ⟨hp, hdvd⟩
      exact ⟨hp, (hp.dvd_factorial).mp hdvd⟩
    · rintro ⟨hp, hle⟩
      exact ⟨hp, (hp.dvd_factorial).mpr hle⟩
  have hsorted : ((Nat.primeFactorsList N.factorial).dedup).Pairwise (· < ·) := by
    have h1 : (Nat.primeFactorsList N.factorial).Pairwise (· ≤ ·) :=
      (Nat.primeFactorsList_sorted N.factorial).pairwise
    have h2 : ((Nat.primeFactorsList N.factorial).dedup).Pairwise (· ≤ ·) :=
      h1.sublist (List.dedup_sublist _)
    have h3 : ((Nat.primeFactorsList N.factorial).dedup).Nodup := List.nodup_dedup _
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp h2 i j hi hj hij)
        (fun heq => Nat.ne_of_lt hij ((List.Nodup.getElem_inj_iff h3).mp heq))
  set L := (Nat.primeFactorsList N.factorial).dedup
  have hsub : ∀ i : Fin (n + 1), nthPrime i.val ∈ L := by
    intro i
    rw [hmem]
    exact ⟨nthPrime_prime i.val, le_trans (nthPrime_strictMono.monotone (Nat.lt_succ_iff.mp i.isLt)) hN⟩
  have hlen : n + 1 ≤ L.length := by
    have hcard : (Finset.univ : Finset (Fin (n + 1))).card ≤ L.toFinset.card := by
      apply Finset.card_le_card_of_injOn (fun i : Fin (n + 1) => nthPrime i.val)
      · intro i _
        exact List.mem_toFinset.mpr (hsub i)
      · intro i _ j _ hij
        exact Fin.ext (nthPrime_strictMono.injective hij)
    have hle2 : L.toFinset.card ≤ L.length := List.toFinset_card_le L
    simpa using le_trans hcard hle2
  have hget : ∀ i (hi_lt : i < n + 1) (hiL : i < L.length), L[i] = nthPrime i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      intro hi_lt hiL
      have hLi_prime : L[i].Prime := ((hmem L[i]).mp (List.getElem_mem hiL)).1
      have h_ge : nthPrime i ≤ L[i] := by
        by_contra hlt
        push Not at hlt
        have hk : nthPrime (Nat.count Nat.Prime L[i]) = L[i] := Nat.nth_count hLi_prime
        set k := Nat.count Nat.Prime L[i]
        have hki : k < i := by
          by_contra hge
          push Not at hge
          have := nthPrime_strictMono.monotone hge
          omega
        have hkL : k < L.length := lt_trans hki hiL
        have hLk : L[k] = nthPrime k := ih k hki (lt_trans hki hi_lt) hkL
        have hltL : L[k] < L[i] := List.pairwise_iff_getElem.mp hsorted k i hkL hiL hki
        omega
      have h_le : L[i] ≤ nthPrime i := by
        have hmem_i : nthPrime i ∈ L := hsub ⟨i, hi_lt⟩
        rcases List.mem_iff_getElem.mp hmem_i with ⟨m, hmL, hm⟩
        have him : i ≤ m := by
          by_contra hmlt
          push Not at hmlt
          have hLm : L[m] = nthPrime m := ih m hmlt (lt_trans hmlt hi_lt) hmL
          have : nthPrime m < nthPrime i := nthPrime_strictMono hmlt
          omega
        rcases eq_or_lt_of_le him with rfl | hlt
        · exact le_of_eq hm
        · exact le_of_lt (hm ▸ List.pairwise_iff_getElem.mp hsorted i m hiL hmL hlt)
      exact le_antisymm h_le h_ge
  apply List.ext_getElem
  · simp [List.length_take, hlen]
  · intro i hi1 hi2
    have hi_lt : i < n + 1 := by simpa using hi2
    have hiL : i < L.length := lt_of_lt_of_le hi_lt hlen
    rw [List.getElem_take, List.getElem_ofFn]
    exact hget i hi_lt hiL

/-- Existence of an even `2 * k ≥ nthPrime n` with prescribed parity pattern `(0, ..., 0, 1)` on the
first `n + 1` primes. -/
lemma exists_even_parity_pattern (n : ℕ) :
    ∃ k : ℕ, 1 ≤ k ∧ nthPrime n ≤ 2 * k ∧
      (∀ i : Fin (n + 1),
        (2 * k).factorial.factorization (nthPrime i.val) % 2 =
          if i = Fin.last n then 1 else 0) := by
  let p : Fin (n + 1) → ℕ := fun i => nthPrime i.val
  have hp : ∀ i, (p i).Prime := fun i => nthPrime_prime i.val
  have hp_inj : Function.Injective p := fun i j hij => Fin.ext (nthPrime_strictMono.injective hij)
  let Φ : ℕ → (Fin (n + 1) → ZMod 2) := fun N i =>
    ((N.factorial.factorization (p i) : ℕ) : ZMod 2)
  let P : ℕ → ℕ := fun t => ∏ i : Fin (n + 1), p i ^ t
  have hP_pos : ∀ t, 0 < P t := fun t => Finset.prod_pos fun i _ => pow_pos (hp i).pos t
  have hP_dvd_pow : ∀ t i, p i ^ t ∣ P t := fun t i =>
    Finset.dvd_prod_of_mem (fun j => p j ^ t) (Finset.mem_univ i)
  have hP_mul : ∀ t₁ t₂, P (t₁ + t₂) = P t₁ * P t₂ := by
    intro t₁ t₂
    simp only [P, pow_add, Finset.prod_mul_distrib]
  have hP_dvd : ∀ {t₁ t₂}, t₁ ≤ t₂ → P t₁ ∣ P t₂ := by
    intro t₁ t₂ hle
    rw [← Nat.add_sub_of_le hle, hP_mul]
    exact dvd_mul_right _ _
  -- Define A t as the Set of parity vectors achieved by positive multiples of P t.
  let A : ℕ → Set (Fin (n + 1) → ZMod 2) := fun t =>
    {v | ∃ m : ℕ, 1 ≤ m ∧ Φ (m * P t) = v}
  have hA_anti : ∀ {t₁ t₂}, t₁ ≤ t₂ → A t₂ ⊆ A t₁ := by
    intro t₁ t₂ hle v hv
    rcases hv with ⟨m, hm, hΦ⟩
    rcases hP_dvd hle with ⟨c, hc⟩
    have hc_pos : 1 ≤ c := by
      have hpos := hP_pos t₂
      rw [hc] at hpos
      exact Nat.pos_of_mul_pos_left hpos
    refine ⟨m * c, Nat.mul_le_mul hm hc_pos, ?_⟩
    rw [mul_assoc, ← mul_comm (P t₁) c, ← hc]
    exact hΦ
  -- Choose T ≥ 1 minimizing (A t).ncard among t ≥ 1.
  have hne : (Set.range fun t : ℕ => (A (t + 1)).ncard).Nonempty := ⟨_, 0, rfl⟩
  let cmin := sInf (Set.range fun t : ℕ => (A (t + 1)).ncard)
  have hcmin_mem : cmin ∈ Set.range fun t : ℕ => (A (t + 1)).ncard := Nat.sInf_mem hne
  rcases hcmin_mem with ⟨T₀, hT₀⟩
  dsimp only at hT₀
  set T := T₀ + 1
  have hT_pos : 1 ≤ T := Nat.succ_pos T₀
  have hA_stab : ∀ t, T ≤ t → A t = A T := by
    intro t ht
    apply Set.eq_of_subset_of_ncard_le (hA_anti ht)
    have hle : cmin ≤ (A t).ncard := by
      apply Nat.sInf_le
      refine ⟨t - 1, ?_⟩
      dsimp only
      have hteq : t - 1 + 1 = t := by omega
      rw [hteq]
    exact hT₀.symm ▸ hle
  -- A T is closed under addition!
  have hA_add : ∀ u ∈ A T, ∀ v ∈ A T, u + v ∈ A T := by
    intro u hu v hv
    rcases hv with ⟨m₂, hm₂, hΦ₂⟩
    set N₂ := m₂ * P T
    set t' := max T (N₂ + 1)
    have ht'T : T ≤ t' := le_max_left _ _
    have hu' : u ∈ A t' := by rwa [hA_stab t' ht'T]
    rcases hu' with ⟨m₁, hm₁, hΦ₁⟩
    set N₁ := m₁ * P t'
    have hN₂_lt : ∀ i : Fin (n + 1), N₂ < p i ^ t' := by
      intro i
      have h2 : 2 ≤ p i := (hp i).two_le
      have hpow : N₂ + 1 < 2 ^ (N₂ + 1) := Nat.lt_two_pow_self
      have hle1 : 2 ^ (N₂ + 1) ≤ 2 ^ t' := Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
      have hle2 : 2 ^ t' ≤ p i ^ t' := Nat.pow_le_pow_left h2 t'
      omega
    have hΦ_sum : Φ (N₁ + N₂) = u + v := by
      ext i
      simp only [Φ, Pi.add_apply]
      have hdvd : p i ^ t' ∣ N₁ := dvd_mul_of_dvd_right (hP_dvd_pow t' i) m₁
      rw [factorization_factorial_add_of_dvd_of_lt (hp i) hdvd (hN₂_lt i), Nat.cast_add]
      exact congrArg₂ (· + ·) (congrFun hΦ₁ i) (congrFun hΦ₂ i)
    rcases hP_dvd ht'T with ⟨c, hc⟩
    refine ⟨m₁ * c + m₂, by omega, ?_⟩
    have hEq : (m₁ * c + m₂) * P T = N₁ + N₂ := by
      dsimp only [N₁, N₂]
      rw [add_mul, mul_assoc, mul_comm c (P T), ← hc]
    rw [hEq, hΦ_sum]
  -- Every standard basis vector Pi.single j 1 belongs to A T!
  have hbasis : ∀ j : Fin (n + 1), Pi.single j (1 : ZMod 2) ∈ A T := by
    intro j
    set Q := P T
    have hQ_pos : 0 < Q := hP_pos T
    set B := Q
    have hQ_lt : ∀ i : Fin (n + 1), Q < p i ^ B := by
      intro i
      have h1 : Q < 2 ^ Q := Nat.lt_two_pow_self
      have h2 : 2 ^ Q ≤ p i ^ Q := Nat.pow_le_pow_left (hp i).two_le Q
      exact lt_of_lt_of_le h1 h2
    set M₀ := ∏ i : Fin (n + 1), p i ^ B
    have hM₀_ge2 : 2 ≤ M₀ := by
      have h0 : p ⟨0, Nat.succ_pos n⟩ ^ B ∣ M₀ :=
        Finset.dvd_prod_of_mem (fun i => p i ^ B) (Finset.mem_univ _)
      have hpos : 0 < M₀ := Finset.prod_pos fun i _ => pow_pos (hp i).pos B
      have hle : p ⟨0, Nat.succ_pos n⟩ ^ B ≤ M₀ := Nat.le_of_dvd hpos h0
      have hlt : Q < p ⟨0, Nat.succ_pos n⟩ ^ B := hQ_lt ⟨0, Nat.succ_pos n⟩
      omega
    set m₁ := M₀ - 1
    set m₂ := p j * M₀ - 1
    have hm₁_pos : 1 ≤ m₁ := by omega
    have hm₂_pos : 1 ≤ m₂ := by
      have : 2 ≤ p j * M₀ := le_trans hM₀_ge2 (Nat.le_mul_of_pos_left M₀ (hp j).pos)
      omega
    have hm₁_succ : m₁ + 1 = M₀ := Nat.sub_add_cancel (by omega)
    have hm₂_succ : m₂ + 1 = p j * M₀ := by
      have : 1 ≤ p j * M₀ := le_trans (by omega) (Nat.le_mul_of_pos_left M₀ (hp j).pos)
      exact Nat.sub_add_cancel this
    let D : ℕ → (Fin (n + 1) → ZMod 2) := fun m => Φ ((m + 1) * Q) + Φ (m * Q)
    have hD_mem : ∀ m, 1 ≤ m → D m ∈ A T := by
      intro m hm
      exact hA_add _ ⟨m + 1, by omega, rfl⟩ _ ⟨m, hm, rfl⟩
    have hD_eq : ∀ m i, D m i =
        ((∑ u ∈ Finset.Icc 1 Q, (m * Q + u).factorization (p i) : ℕ) : ZMod 2) := by
      intro m i
      simp only [D, Φ, Pi.add_apply]
      have hEq : (m + 1) * Q = m * Q + Q := by ring
      rw [hEq, factorization_factorial_add_eq_sum, Nat.cast_add]
      have hchar : ∀ a b : ZMod 2, a + b + a = b := by
        intro a b
        have : a + a = 0 := by decide +revert
        calc a + b + a = (a + a) + b := by ring
          _ = 0 + b := by rw [this]
          _ = b := zero_add b
      exact hchar _ _
    have hsum_diff : ∀ i : Fin (n + 1),
        (∑ u ∈ Finset.Icc 1 Q, (m₂ * Q + u).factorization (p i)) =
        (∑ u ∈ Finset.Icc 1 Q, (m₁ * Q + u).factorization (p i)) +
          (if i = j then 1 else 0) := by
      intro i
      have hIcc : Finset.Icc 1 Q = insert Q (Finset.Icc 1 (Q - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnotmem : Q ∉ Finset.Icc 1 (Q - 1) := by
        simp only [Finset.mem_Icc]
        omega
      rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
      have htail : ∑ u ∈ Finset.Icc 1 (Q - 1), (m₂ * Q + u).factorization (p i) =
          ∑ u ∈ Finset.Icc 1 (Q - 1), (m₁ * Q + u).factorization (p i) := by
        apply Finset.sum_congr rfl
        intro u hu
        simp only [Finset.mem_Icc] at hu
        have hc0 : 0 < Q - u := by omega
        have hc_lt : Q - u < p i ^ B := lt_trans (by omega) (hQ_lt i)
        have hdvd1 : p i ^ B ∣ (m₁ + 1) * Q := by
          rw [hm₁_succ]
          exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun k => p k ^ B) (Finset.mem_univ i)) Q
        have hdvd2 : p i ^ B ∣ (m₂ + 1) * Q := by
          rw [hm₂_succ]
          exact dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun k => p k ^ B) (Finset.mem_univ i)) (p j)) Q
        have h1 : m₁ * Q + u = (m₁ + 1) * Q - (Q - u) := by
          rw [add_mul, one_mul]; omega
        have h2 : m₂ * Q + u = (m₂ + 1) * Q - (Q - u) := by
          rw [add_mul, one_mul]; omega
        have hle1 : Q - u ≤ (m₁ + 1) * Q := by
          have : Q ≤ (m₁ + 1) * Q := Nat.le_mul_of_pos_left Q (by omega)
          omega
        have hle2 : Q - u ≤ (m₂ + 1) * Q := by
          have : Q ≤ (m₂ + 1) * Q := Nat.le_mul_of_pos_left Q (by omega)
          omega
        rw [h1, h2, factorization_sub_eq_of_dvd_of_lt (hp i) hdvd1 hc0 hc_lt hle1,
            factorization_sub_eq_of_dvd_of_lt (hp i) hdvd2 hc0 hc_lt hle2]
      rw [htail]
      have hterm1 : m₁ * Q + Q = M₀ * Q := by
        calc m₁ * Q + Q = (m₁ + 1) * Q := by ring
          _ = M₀ * Q := by rw [hm₁_succ]
      have hterm2 : m₂ * Q + Q = p j * (M₀ * Q) := by
        calc m₂ * Q + Q = (m₂ + 1) * Q := by ring
          _ = (p j * M₀) * Q := by rw [hm₂_succ]
          _ = p j * (M₀ * Q) := by ring
      rw [hterm1, hterm2,
          Nat.factorization_mul (hp j).ne_zero (mul_ne_zero (by omega) hQ_pos.ne'),
          Finsupp.add_apply, (hp j).factorization]
      by_cases hij : i = j
      · subst hij
        simp only [Finsupp.single_eq_same, ↓reduceIte]
        ring
      · have hne_p : p i ≠ p j := fun h => hij (hp_inj h)
        rw [Finsupp.single_eq_of_ne hne_p]
        simp only [hij, ↓reduceIte, zero_add, add_zero]
        rfl
    have hEq_single : D m₂ + D m₁ = Pi.single j (1 : ZMod 2) := by
      ext i
      rw [Pi.add_apply, hD_eq m₂ i, hD_eq m₁ i, hsum_diff i, Nat.cast_add]
      have hchar : ∀ a b : ZMod 2, a + b + a = b := by
        intro a b
        have : a + a = 0 := by decide +revert
        calc a + b + a = (a + a) + b := by ring
          _ = 0 + b := by rw [this]
          _ = b := zero_add b
      rw [hchar]
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    rw [← hEq_single]
    exact hA_add _ (hD_mem m₂ hm₂_pos) _ (hD_mem m₁ hm₁_pos)
  -- Finally, extract k from Pi.single (Fin.last n) 1 ∈ A T = A (max T (nthPrime n))!
  set t := max T (nthPrime n)
  have hmem : Pi.single (Fin.last n) (1 : ZMod 2) ∈ A t := by
    rw [hA_stab t (le_max_left _ _)]
    exact hbasis (Fin.last n)
  rcases hmem with ⟨m, hm, hΦ⟩
  have h2_dvd : 2 ∣ P t := by
    have h0 : p ⟨0, Nat.succ_pos n⟩ ^ t ∣ P t := hP_dvd_pow t ⟨0, Nat.succ_pos n⟩
    have hp0 : p ⟨0, Nat.succ_pos n⟩ = 2 := nthPrime_zero
    rw [hp0] at h0
    have ht1 : 1 ≤ t := le_trans hT_pos (le_max_left _ _)
    exact dvd_trans (dvd_pow_self 2 (by omega)) h0
  rcases h2_dvd with ⟨q, hq⟩
  refine ⟨m * q, ?_, ?_, ?_⟩
  · have hq_pos : 1 ≤ q := by
      have hpos := hP_pos t
      rw [hq] at hpos
      omega
    exact Nat.mul_le_mul hm hq_pos
  · have hEq : 2 * (m * q) = m * P t := by rw [hq]; ring
    rw [hEq]
    have hpn_dvd : nthPrime n ∣ P t := by
      have h1 : p (Fin.last n) ^ t ∣ P t := hP_dvd_pow t (Fin.last n)
      have ht1 : 1 ≤ t := le_trans hT_pos (le_max_left _ _)
      exact dvd_trans (dvd_pow_self _ (by omega)) h1
    have hpn_le : nthPrime n ≤ P t := Nat.le_of_dvd (hP_pos t) hpn_dvd
    exact le_trans hpn_le (Nat.le_mul_of_pos_left (P t) hm)
  · intro i
    have hEq : 2 * (m * q) = m * P t := by rw [hq]; ring
    rw [hEq]
    have hi := congrFun hΦ i
    simp only [Φ] at hi
    by_cases hij : i = Fin.last n
    · subst hij
      simp only [Pi.single_eq_same, ↓reduceIte] at hi ⊢
      have hne0 : ((m * P t).factorial.factorization (p (Fin.last n)) % 2 : ℕ) ≠ 0 := by
        intro h0
        have : ((m * P t).factorial.factorization (p (Fin.last n)) : ZMod 2) = 0 := by
          rw [ZMod.natCast_eq_zero_iff]
          exact Nat.dvd_of_mod_eq_zero h0
        rw [hi] at this
        exact one_ne_zero this
      have hlt2 := Nat.mod_lt ((m * P t).factorial.factorization (p (Fin.last n))) (by norm_num : 0 < 2)
      dsimp only [p] at hne0 hlt2
      omega
    · simp only [Pi.single_eq_of_ne hij, hij, ↓reduceIte] at hi ⊢
      rw [ZMod.natCast_eq_zero_iff] at hi
      exact Nat.mod_eq_zero_of_dvd hi

end OMA.S_oeis_a241786_Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a241786.main := by
  intro n
  rcases OMA.S_oeis_a241786_Proof.exists_even_parity_pattern n with ⟨k, hk1, hk_ge, hpar⟩
  refine ⟨k, hk1, ?_⟩
  unfold OMA.S_oeis_a241786.nbev
  set L := (Nat.primeFactorsList (2 * k).factorial).dedup
  set pred : ℕ → Bool := fun p => (2 * k).factorial.factorization p % 2 == 0
  have htake : L.take (n + 1) =
      List.ofFn (fun i : Fin (n + 1) => OMA.S_oeis_a241786_Proof.nthPrime i.val) :=
    OMA.S_oeis_a241786_Proof.primeFactorsList_dedup_factorial_prefix hk_ge
  have hlen : n + 1 ≤ L.length := by
    have h1 := congrArg List.length htake
    simp only [List.length_take, List.length_ofFn] at h1
    omega
  have hgetL : ∀ i (hi : i < n + 1), L[i]'(lt_of_lt_of_le hi hlen) =
      OMA.S_oeis_a241786_Proof.nthPrime i := by
    intro i hi
    have h1 : (L.take (n + 1))[i]'(by simp [List.length_take, hlen, hi]) =
        (List.ofFn (fun j : Fin (n + 1) => OMA.S_oeis_a241786_Proof.nthPrime j.val))[i]'(by simp [hi]) := by
      simp [htake]
    rw [List.getElem_take, List.getElem_ofFn] at h1
    exact h1
  have hsplit : L = L.take n ++ OMA.S_oeis_a241786_Proof.nthPrime n :: L.drop (n + 1) := by
    have h1 : L = L.take (n + 1) ++ L.drop (n + 1) := (List.take_append_drop (n + 1) L).symm
    have h2 : L.take (n + 1) = L.take n ++ [OMA.S_oeis_a241786_Proof.nthPrime n] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
          hgetL n (Nat.lt_succ_self n)]
    conv_lhs => rw [h1, h2, List.append_assoc, List.singleton_append]
  have hall_true : ∀ x ∈ L.take n, pred x = true := by
    intro x hx
    rcases List.mem_iff_getElem.mp hx with ⟨i, hi, rfl⟩
    have hi_lt : i < n := by
      rw [List.length_take, Nat.min_eq_left (by omega)] at hi
      exact hi
    rw [List.getElem_take, hgetL i (lt_trans hi_lt (Nat.lt_succ_self n))]
    have hpi := hpar ⟨i, lt_trans hi_lt (Nat.lt_succ_self n)⟩
    have hne : (⟨i, lt_trans hi_lt (Nat.lt_succ_self n)⟩ : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_last] at this
      omega
    simp only [hne, ↓reduceIte] at hpi
    simp [pred, hpi]
  have hfalse : pred (OMA.S_oeis_a241786_Proof.nthPrime n) = false := by
    have hpn := hpar (Fin.last n)
    simp only [↓reduceIte, Fin.val_last] at hpn
    simp [pred, hpn]
  have htw : L.takeWhile pred = L.take n := by
    have htw_app : ∀ (l₁ l₂ : List ℕ), (∀ x ∈ l₁, pred x = true) →
        (l₁ ++ l₂).takeWhile pred = l₁ ++ l₂.takeWhile pred := by
      intro l₁ l₂ h₁
      induction l₁ with
      | nil => simp
      | cons a t ih =>
        simp [h₁ a (by simp), ih (fun x hx => h₁ x (by simp [hx]))]
    conv_lhs => rw [hsplit]
    rw [htw_app (L.take n) _ hall_true]
    simp [hfalse]
  rw [htw, List.length_take, Nat.min_eq_left (by omega)]
