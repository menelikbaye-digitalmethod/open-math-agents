import OMAReductions.R_OeisA182126_conjecture3_R2

-- Step H3 of reduction OeisA182126.conjecture3.R2 (reductions/OeisA182126.conjecture3.R2.lean)
-- Credit: @julianibarz

/-! A bounded check of the prime values of the sequence. -/

namespace A182126FiniteCheck

private def noDivisor (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if d * d ≤ n then decide (n % d ≠ 0) && noDivisor n (d + 1) fuel else true

private theorem noDivisor_spec (n d fuel : ℕ) :
    noDivisor n d fuel = true ↔
      ∀ k, d ≤ k → k < d + fuel → k ≤ Nat.sqrt n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
      simp only [noDivisor, true_iff]
      omega
  | succ fuel ih =>
      rw [noDivisor]
      split
      next hd =>
        rw [Bool.and_eq_true, decide_eq_true_eq, ih]
        constructor
        · rintro ⟨h₀, hs⟩ k hdk hbound hsqrt
          by_cases heq : k = d
          · subst k
            exact fun hdvd => h₀ (Nat.dvd_iff_mod_eq_zero.mp hdvd)
          · exact hs k (by omega) (by omega) hsqrt
        · intro h
          refine ⟨?_, fun k hdk hbound hsqrt => h k (by omega) (by omega) hsqrt⟩
          exact fun hz => h d le_rfl (by omega) (Nat.le_sqrt.mpr hd)
            (Nat.dvd_iff_mod_eq_zero.mpr hz)
      next hd =>
        have hsqrt : Nat.sqrt n < d := Nat.sqrt_lt.mpr (Nat.lt_of_not_ge hd)
        simp only [true_iff]
        omega

-- All numbers tested lie below 101², so trial division through 100 suffices.
private def primeB (n : ℕ) : Bool :=
  decide (2 ≤ n) && noDivisor n 2 99

private theorem primeB_spec {n : ℕ} (hn : n < 10201) :
    primeB n = true ↔ n.Prime := by
  have hsqrt : Nat.sqrt n < 101 := Nat.sqrt_lt.mpr hn
  rw [primeB, Bool.and_eq_true, decide_eq_true_eq, noDivisor_spec, Nat.prime_def_le_sqrt]
  exact and_congr_right fun _ =>
    ⟨fun h k hk hk' => h k hk (by omega) hk', fun h k hk _ hk' => h k hk hk'⟩

private def firstPrime (k : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if primeB k then some k else firstPrime (k + 1) fuel

private theorem firstPrime_spec {k fuel q : ℕ} (hbound : k + fuel ≤ 10201)
    (h : firstPrime k fuel = some q) :
    k ≤ q ∧ q < k + fuel ∧ q.Prime ∧ ∀ m, k ≤ m → m < q → ¬ m.Prime := by
  induction fuel generalizing k with
  | zero => simp [firstPrime] at h
  | succ fuel ih =>
      rw [firstPrime] at h
      split at h
      next hp =>
        cases h
        exact ⟨le_rfl, by omega, (primeB_spec (by omega)).mp hp, by omega⟩
      next hp =>
        obtain ⟨hlo, hhi, hq, hno⟩ := ih (by omega) h
        refine ⟨by omega, by omega, hq, fun m hm hm' hmp => ?_⟩
        by_cases heq : m = k
        · subst m
          exact hp ((primeB_spec (by omega)).mpr hmp)
        · exact hno m (by omega) hm' hmp

private theorem firstPrime_eq_nth {i q : ℕ}
    (hbound : Nat.nth Nat.Prime i + 1 + 40 ≤ 10201)
    (h : firstPrime (Nat.nth Nat.Prime i + 1) 40 = some q) :
    Nat.nth Nat.Prime (i + 1) = q := by
  obtain ⟨hlo, _, hq, hno⟩ := firstPrime_spec hbound h
  have hinc : Nat.nth Nat.Prime i < Nat.nth Nat.Prime (i + 1) :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self i)
  apply le_antisymm
  · by_contra! hlt
    have hle := Nat.le_nth_of_lt_nth_succ (p := Nat.Prime) hlt hq
    omega
  · by_contra! hlt
    exact hno _ (by omega) hlt (Nat.prime_nth_prime _)


-- A successful check certifies both searches and the required property of the residue.
private def checkAt (p : ℕ) : Bool :=
  if primeB p then
    match firstPrime (p + 1) 40 with
    | none => false
    | some q =>
      match firstPrime (q + 1) 40 with
      | none => false
      | some r =>
        let a := p * q % r
        !primeB a || ([2, 7, 11, 13, 29] : List ℕ).contains a
  else true

private theorem checkAt_spec {i : ℕ} (hbound : Nat.nth Nat.Prime i < 10000)
    (h : checkAt (Nat.nth Nat.Prime i) = true)
    (ha : (Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) % Nat.nth Nat.Prime (i + 2)).Prime) :
    Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) % Nat.nth Nat.Prime (i + 2) ∈
      ([2, 7, 11, 13, 29] : List ℕ) := by
  let p := Nat.nth Nat.Prime i
  change p < 10000 at hbound
  change checkAt p = true at h
  have hp : primeB p = true := (primeB_spec (by omega)).mpr (Nat.prime_nth_prime i)
  have hbq : p + 1 + 40 ≤ 10201 := by omega
  cases hq : firstPrime (p + 1) 40 with
  | none => simp [checkAt, hp, hq] at h
  | some q =>
      have hqe : Nat.nth Nat.Prime (i + 1) = q := firstPrime_eq_nth hbq hq
      have hqlt := (firstPrime_spec hbq hq).2.1
      have hbr : q + 1 + 40 ≤ 10201 := by omega
      cases hr : firstPrime (q + 1) 40 with
      | none => simp [checkAt, hp, hq, hr] at h
      | some r =>
          have hre : Nat.nth Nat.Prime (i + 2) = r :=
            firstPrime_eq_nth (hqe ▸ hbr) (hqe ▸ hr)
          rw [hqe, hre] at ha ⊢
          have hrs := firstPrime_spec hbr hr
          have halt : p * q % r < 10201 :=
            (Nat.mod_lt _ hrs.2.2.1.pos).trans_le (hrs.2.1.le.trans hbr)
          have hpa : primeB (p * q % r) = true := (primeB_spec halt).mpr ha
          simpa [checkAt, hp, hq, hr, hpa, List.contains_iff_mem] using h

private def checkBlock (base : ℕ) : ℕ → Bool
  | 0 => true
  | len + 1 => checkAt (base + len) && checkBlock base len

private theorem checkBlock_spec {base len : ℕ} (h : checkBlock base len = true)
    (i : ℕ) (hi : i < len) : checkAt (base + i) = true := by
  induction len with
  | zero => omega
  | succ len ih =>
      rw [checkBlock, Bool.and_eq_true] at h
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h.1
      · exact ih h.2 hlt

private theorem extendCheck {base len : ℕ} (hbase : ∀ p < base, checkAt p = true)
    (hblock : checkBlock base len = true) :
    ∀ p < base + len, checkAt p = true := by
  intro p hp
  by_cases h : p < base
  · exact hbase p h
  · have hdiff : p - base < len := by omega
    simpa [Nat.add_sub_of_le (Nat.le_of_not_gt h)] using checkBlock_spec hblock (p - base) hdiff


-- Small blocks keep each kernel calculation within its own reduction budget.
private theorem checkedThrough0 : ∀ p < 0, checkAt p = true := by
  omega

set_option maxRecDepth 4096 in
private theorem checkedThrough250 : ∀ p < 250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough0 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough500 : ∀ p < 500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough750 : ∀ p < 750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough1000 : ∀ p < 1000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough1250 : ∀ p < 1250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough1000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough1500 : ∀ p < 1500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough1250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough1750 : ∀ p < 1750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough1500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough2000 : ∀ p < 2000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough1750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough2250 : ∀ p < 2250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough2000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough2500 : ∀ p < 2500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough2250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough2750 : ∀ p < 2750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough2500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough3000 : ∀ p < 3000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough2750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough3250 : ∀ p < 3250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough3000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough3500 : ∀ p < 3500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough3250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough3750 : ∀ p < 3750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough3500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough4000 : ∀ p < 4000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough3750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough4250 : ∀ p < 4250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough4000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough4500 : ∀ p < 4500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough4250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough4750 : ∀ p < 4750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough4500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough5000 : ∀ p < 5000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough4750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough5250 : ∀ p < 5250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough5000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough5500 : ∀ p < 5500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough5250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough5750 : ∀ p < 5750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough5500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough6000 : ∀ p < 6000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough5750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough6250 : ∀ p < 6250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough6000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough6500 : ∀ p < 6500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough6250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough6750 : ∀ p < 6750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough6500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough7000 : ∀ p < 7000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough6750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough7250 : ∀ p < 7250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough7000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough7500 : ∀ p < 7500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough7250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough7750 : ∀ p < 7750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough7500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough8000 : ∀ p < 8000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough7750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough8250 : ∀ p < 8250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough8000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough8500 : ∀ p < 8500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough8250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough8750 : ∀ p < 8750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough8500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough9000 : ∀ p < 9000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough8750 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough9250 : ∀ p < 9250, checkAt p = true :=
  extendCheck (len := 250) checkedThrough9000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough9500 : ∀ p < 9500, checkAt p = true :=
  extendCheck (len := 250) checkedThrough9250 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough9750 : ∀ p < 9750, checkAt p = true :=
  extendCheck (len := 250) checkedThrough9500 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkedThrough10000 : ∀ p < 10000, checkAt p = true :=
  extendCheck (len := 250) checkedThrough9750 (by rfl)

end A182126FiniteCheck

theorem OMA.solution : OMA.R_OeisA182126_conjecture3_R2.H3 := by
  intro n hn hbound hprime
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 1 := ⟨n - 1, by omega⟩
  have hterm : OeisA182126.a (i + 1) =
      Nat.nth Nat.Prime i * Nat.nth Nat.Prime (i + 1) % Nat.nth Nat.Prime (i + 2) := by
    simp [OeisA182126.a, OeisA182126.prime]
  rw [hterm] at hprime ⊢
  exact A182126FiniteCheck.checkAt_spec hbound
    (A182126FiniteCheck.checkedThrough10000 _ hbound) hprime
