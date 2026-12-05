import OMAReductions.R_mo_487119_R1_H2_R1

namespace OMA.R_mo_487119_R1_H2_R1_H2_R2

open OMA.S_mo_487119

theorem state_exists (number : ℕ) : ∃ state : ℕ → ℕ × ℕ,
    state 0 = (number, 1) ∧ (state (number - 1)).2 = finalB number ∧
    (∀ index, (state (index + 1)).1 = (state index).1 +
      Nat.gcd ((state index).1 + (state index).2) ((state index).1 - number + (index + 1))) ∧
    (∀ index, (state (index + 1)).2 = (state index).2 +
      Nat.gcd ((state index).1 + number - (index + 1)) ((state index).2 + index)) := by
  let update (pair : ℕ × ℕ) (index : ℕ) : ℕ × ℕ :=
    (pair.1 + Nat.gcd (pair.1 + pair.2) (pair.1 - number + (index + 1)),
     pair.2 + Nat.gcd (pair.1 + number - (index + 1)) (pair.2 + (index + 1) - 1))
  refine ⟨fun index => (List.range index).foldl update (number, 1), rfl, rfl, ?_, ?_⟩
  · intro index
    simp [List.range_succ, List.foldl_append, update]
  · intro index
    simp [List.range_succ, List.foldl_append, update]

theorem final_test {number horizon : ℕ} (orbit : ℕ → ℕ) (start : orbit 0 = 1)
    (updates : ∀ index < horizon, orbit (index + 1) = orbit index + 1 + Nat.gcd (orbit index) number)
    (inRange : horizon < number - 1) (accept : finalB number = number) :
    Nat.Coprime (2 * number + orbit horizon - 1) (2 * horizon + 1) := by
  obtain ⟨state, initial, terminal, firstStep, secondStep⟩ := state_exists number
  have firstBound (index : ℕ) : number ≤ (state index).1 := by
    induction index with
    | zero => simp [initial]
    | succ index inductionHyp => rw [firstStep]; omega
  have secondBound (index : ℕ) : index + 1 ≤ (state index).2 := by
    induction index with
    | zero => simp [initial]
    | succ index inductionHyp =>
      rw [secondStep]
      have pos := Nat.gcd_pos_of_pos_right ((state index).1 + number - (index + 1))
        (by omega : 0 < (state index).2 + index)
      omega
  have growth (index extra : ℕ) : (state index).2 + extra ≤ (state (index + extra)).2 := by
    induction extra with
    | zero => simp
    | succ extra inductionHyp =>
      change (state index).2 + extra + 1 ≤ (state ((index + extra) + 1)).2
      rw [secondStep]
      have bound := secondBound (index + extra)
      have pos := Nat.gcd_pos_of_pos_right ((state (index + extra)).1 + number - (index + extra + 1))
        (by omega : 0 < (state (index + extra)).2 + (index + extra))
      omega
  have secondEq (index : ℕ) (bound : index ≤ number - 1) : (state index).2 = index + 1 := by
    have lower := secondBound index
    obtain ⟨extra, total⟩ := Nat.exists_eq_add_of_le bound
    have upper := growth index extra
    rw [← total, terminal, accept] at upper
    omega
  have relation (index : ℕ) (bound : index ≤ horizon) : (state index).1 + (index + 1) = number + orbit index := by
    induction index with
    | zero => simp [initial, start]
    | succ index inductionHyp =>
      have previous := inductionHyp (by omega)
      have first := firstBound index
      have second := secondEq index (by omega)
      have add : (state index).1 + (state index).2 = number + orbit index := by omega
      have sub : (state index).1 - number + (index + 1) = orbit index := by omega
      rw [firstStep, updates index (by omega), add, sub, Nat.gcd_add_self_left, Nat.gcd_comm number]
      omega
  have previous := relation horizon le_rfl
  have first := firstBound horizon
  have current := secondEq horizon (by omega)
  have next := secondEq (horizon + 1) (by omega)
  have step := secondStep horizon
  have right : (state horizon).2 + horizon = 2 * horizon + 1 := by omega
  rw [right] at step
  have eq : 2 * number + orbit horizon - 1 =
      ((state horizon).1 + number - (horizon + 1)) + (2 * horizon + 1) := by omega
  change Nat.gcd _ _ = 1
  rw [eq, Nat.gcd_add_self_left]
  omega

theorem odd_divisor {number part : ℕ} (odd : number % 2 = 1) (divides : part ∣ number) : part % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one part with even | oddPart
  · have zero := Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero even).trans divides)
    omega
  · exact oddPart

theorem period_exists {small : ℕ} (nonunit : 1 < small) (odd : small % 2 = 1)
    (walk : ℕ → ℕ) (start : walk 0 = 1)
    (step : ∀ index, walk (index + 1) = walk index + 1 + Nat.gcd (walk index) small) :
    ∃ period : ℕ, 0 < period ∧ period < small ∧ 2 * period ≤ small + 1 ∧
      ∀ multiplier, walk (multiplier * period) = 1 + 2 * small * multiplier := by
  have info (index : ℕ) : 2 * index + 1 ≤ walk index ∧ walk index % 2 = 1 := by
    induction index with
    | zero => simp [start]
    | succ index inductionHyp =>
      have oddGcd := odd_divisor odd (Nat.gcd_dvd_right (walk index) small)
      rw [step]; omega
  have hit : ∃ index, walk index = small := by
    by_contra! missing
    have stays (index : ℕ) : walk index ≤ small := by
      induction index with
      | zero => rw [start]; omega
      | succ index inductionHyp =>
        have strict : walk index < small := lt_of_le_of_ne inductionHyp (missing index)
        have bound := Nat.le_of_dvd (by omega : 0 < small - walk index)
          (Nat.dvd_sub (Nat.gcd_dvd_right (walk index) small) (Nat.gcd_dvd_left (walk index) small))
        have oddGcd := odd_divisor odd (Nat.gcd_dvd_right (walk index) small)
        have data := info index
        rw [step]; omega
    have data := info small
    have bound := stays small
    omega
  obtain ⟨index, hit⟩ := hit
  have bound := (info index).1
  have restart : walk (index + 1) = 1 + 2 * small := by rw [step, hit, Nat.gcd_self]; omega
  have shift (offset : ℕ) : walk ((index + 1) + offset) = walk offset + 2 * small := by
    induction offset with
    | zero => simpa [start] using restart
    | succ offset inductionHyp =>
      rw [Nat.add_succ, step, step offset, inductionHyp, Nat.gcd_add_mul_right_left]
      omega
  refine ⟨index + 1, by omega, by omega, by omega, ?_⟩
  intro multiplier
  induction multiplier with
  | zero => simpa using start
  | succ multiplier inductionHyp =>
    rw [Nat.succ_mul, Nat.add_comm (multiplier * (index + 1)), shift, inductionHyp]
    ring

theorem missing_period_prime {small period : ℕ} (squarefree : Squarefree small)
    (positive : 0 < period) (smaller : period < small) :
    ∃ prime : ℕ, prime.Prime ∧ prime ∣ small ∧ ¬ prime ∣ period := by
  by_contra! all
  have included : small.primeFactors ⊆ period.primeFactors := by
    intro prime member
    obtain ⟨primality, divides, _⟩ := Nat.mem_primeFactors.mp member
    exact Nat.mem_primeFactors.mpr ⟨primality, all prime primality divides, by omega⟩
  have divides := (Nat.prod_primeFactors_dvd_iff (by omega : period ≠ 0)).2 included
  rw [Nat.prod_primeFactors_of_squarefree squarefree] at divides
  have bound := Nat.le_of_dvd positive divides
  omega

theorem alignment {prime period : ℕ} (primality : prime.Prime) (odd : prime % 2 = 1)
    (miss : ¬ prime ∣ period) : ∃ multiplier < prime, prime ∣ 2 * (multiplier * period) + 1 := by
  let : Fact prime.Prime := ⟨primality⟩
  have two : (2 : ZMod prime) ≠ 0 := by
    intro zero
    have divides : prime ∣ 2 := (ZMod.natCast_eq_zero_iff 2 prime).mp (by simpa using zero)
    have upper := Nat.le_of_dvd (by decide : 0 < 2) divides
    have lower := primality.two_le
    omega
  have nonzero : (period : ZMod prime) ≠ 0 := fun zero => miss ((ZMod.natCast_eq_zero_iff _ _).mp zero)
  let slope : ZMod prime := 2 * (period : ZMod prime)
  have invertible : slope ≠ 0 := mul_ne_zero two nonzero
  let residue : ZMod prime := -slope⁻¹
  refine ⟨residue.val, residue.val_lt, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  calc
    2 * (residue * (period : ZMod prime)) + 1 = residue * slope + 1 := by dsimp [slope]; ring
    _ = 0 := by simp [residue, invertible]

theorem period_obstruction {small large period prime multiplier : ℕ} (nonunit : 1 < small)
    (walk : ℕ → ℕ) (start : walk 0 = 1)
    (step : ∀ index, walk (index + 1) = walk index + 1 + Nat.gcd (walk index) small)
    (periodSmall : period < small)
    (restart : ∀ multiplier, walk (multiplier * period) = 1 + 2 * small * multiplier)
    (primality : prime.Prime) (below : multiplier < prime)
    (dividesIndex : prime ∣ 2 * (multiplier * period) + 1)
    (dividesSum : prime ∣ small * (large + multiplier))
    (largeBound : 1 < large) (separated : 2 * small * prime < large.minFac) :
    finalB (small * large) ≠ small * large := by
  intro accept
  let horizon := multiplier * period
  have finalValue : walk horizon = 1 + 2 * small * multiplier := restart multiplier
  have increasing : StrictMono walk := strictMono_nat_of_lt_succ fun index => by rw [step]; omega
  have finalBound : 1 + 2 * small * multiplier ≤ 2 * small * prime := by nlinarith
  have updated (index : ℕ) (before : index < horizon) :
      walk (index + 1) = walk index + 1 + Nat.gcd (walk index) (small * large) := by
    have strict := increasing before
    have lower := increasing.monotone (Nat.zero_le index)
    have coprime : Nat.Coprime large (walk index) := by
      apply Nat.coprime_of_dvd
      intro divisor isPrime dividesLarge dividesValue
      have min := Nat.minFac_le_of_dvd isPrime.two_le dividesLarge
      have max := Nat.le_of_dvd (by omega : 0 < walk index) dividesValue
      omega
    rw [coprime.gcd_mul_right_cancel_right small, step]
  have leastLe := Nat.minFac_le (by omega : 0 < large)
  have inRange : horizon < small * large - 1 := by
    have product := Nat.mul_le_mul (Nat.le_of_lt below) (Nat.le_of_lt periodSmall)
    have largeProduct : large ≤ small * large := Nat.le_mul_of_pos_left large (by omega)
    have margin : prime * small + 1 < large := by
      nlinarith [Nat.mul_pos (by omega : 0 < small) primality.pos]
    dsimp [horizon]
    omega
  have test := final_test walk start updated inRange accept
  have dividesTotal : prime ∣ 2 * (small * large) + walk horizon - 1 := by
    rw [finalValue, show 2 * (small * large) + (1 + 2 * small * multiplier) =
      2 * (small * (large + multiplier)) + 1 by ring, Nat.add_sub_cancel]
    exact dividesSum.trans (dvd_mul_left _ _)
  exact (Nat.not_coprime_of_dvd_of_dvd primality.one_lt dividesTotal dividesIndex) test

theorem rough_tail_congruence {small large period prime : ℕ} (nonunit : 1 < small)
    (walk : ℕ → ℕ) (start : walk 0 = 1)
    (step : ∀ index, walk (index + 1) = walk index + 1 + Nat.gcd (walk index) small)
    (periodSmall : period < small)
    (restart : ∀ multiplier, walk (multiplier * period) = 1 + 2 * small * multiplier)
    (primality : prime.Prime) (largeBound : 1 < large) (separated : 2 * small * prime < large.minFac)
    (congruence : 2 * period * large ≡ 1 [MOD prime]) : finalB (small * large) ≠ small * large := by
  let : Fact prime.Prime := ⟨primality⟩
  let residue : ZMod prime := -(large : ZMod prime)
  have modEq := (ZMod.natCast_eq_natCast_iff _ _ _).2 congruence
  push_cast at modEq
  have dividesIndex : prime ∣ 2 * (residue.val * period) + 1 := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [ZMod.natCast_zmod_val]
    calc
      _ = -(2 * (period : ZMod prime) * (large : ZMod prime)) + 1 := by dsimp [residue]; ring
      _ = 0 := by rw [modEq]; simp
  have dividesSum : prime ∣ large + residue.val := by
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    rw [ZMod.natCast_zmod_val]
    exact add_neg_cancel _
  exact period_obstruction nonunit walk start step periodSmall restart primality residue.val_lt dividesIndex
    (dividesSum.trans (dvd_mul_left _ _)) largeBound separated

theorem separated_squarefree {small large : ℕ} (nonunit : 1 < small) (odd : small % 2 = 1)
    (squarefree : Squarefree small) (largeBound : 1 < large) (separated : 2 * small ^ 2 < large.minFac) :
    finalB (small * large) ≠ small * large := by
  let walk (index : ℕ) := (fun value : ℕ => value + 1 + Nat.gcd value small)^[index] 1
  have start : walk 0 = 1 := rfl
  have step (index : ℕ) : walk (index + 1) = walk index + 1 + Nat.gcd (walk index) small := by
    simp [walk, Function.iterate_succ_apply']
  obtain ⟨period, positive, below, _, restart⟩ := period_exists nonunit odd walk start step
  obtain ⟨prime, primality, factor, miss⟩ := missing_period_prime squarefree positive below
  have bound := Nat.le_of_dvd (by omega : 0 < small) factor
  obtain ⟨multiplier, smaller, dividesIndex⟩ := alignment primality (odd_divisor odd factor) miss
  exact period_obstruction nonunit walk start step below restart primality smaller dividesIndex
    (factor.trans (dvd_mul_right small (large + multiplier))) largeBound
    (by nlinarith [Nat.mul_le_mul_left (2 * small) bound])

def H1 : Prop := ∀ number : ℕ, number % 2 = 1 → 1 < number → Squarefree number →
  (∀ small large : ℕ, number = small * large → 1 < small → 1 < large → large.minFac ≤ 2 * small ^ 2) →
  finalB number = number → number.Prime

def H2 : Prop := ∀ number : ℕ, number % 2 = 1 → 1 < number → ¬ Squarefree number →
  (∀ small large : ℕ, number = small * large → 1 < small → Squarefree small → 1 < large →
    large.minFac ≤ 2 * small ^ 2) →
  (∀ small large period prime : ℕ, number = small * large → 1 < small → 1 < large → period < small →
    (∀ multiplier : ℕ, (fun value : ℕ => value + 1 + Nat.gcd value small)^[multiplier * period] 1 =
      1 + 2 * small * multiplier) → prime.Prime → 2 * small * prime < large.minFac →
    ¬ 2 * period * large ≡ 1 [MOD prime]) → finalB number ≠ number

theorem main : H1 → H2 → OMA.R_mo_487119_R1_H2_R1.H2 := by
  intro squareCase repeatedCase number odd nonunit accept
  have positive : 1 < number := by omega
  have close (small large : ℕ) (product : number = small * large) (first : 1 < small)
      (sf : Squarefree small) (second : 1 < large) : large.minFac ≤ 2 * small ^ 2 := by
    by_contra! separated
    have factor : small ∣ number := product ▸ dvd_mul_right _ _
    exact (separated_squarefree first (odd_divisor odd factor) sf second separated) (product ▸ accept)
  by_cases sf : Squarefree number
  · exact squareCase number odd positive sf (fun small large product first second =>
      close small large product first (sf.squarefree_of_dvd (product ▸ dvd_mul_right _ _)) second) accept
  · apply False.elim
    apply repeatedCase number odd positive sf close _ accept
    intro small large period prime product first second periodSmall restart primality bound congruence
    let walk (index : ℕ) := (fun value : ℕ => value + 1 + Nat.gcd value small)^[index] 1
    have step (index : ℕ) : walk (index + 1) = walk index + 1 + Nat.gcd (walk index) small := by
      simp [walk, Function.iterate_succ_apply']
    exact rough_tail_congruence first walk rfl step periodSmall restart primality second bound congruence
      (product ▸ accept)

end OMA.R_mo_487119_R1_H2_R1_H2_R2
