import OMAStatements.S_oeis_a362527

-- uses note #635739

/-!
A prime is reachable by a specified time exactly when the backward walk from it reaches 2.
To undo width `w`, replace the current threshold `t` by the least prime at least `t-w`.
This separates intervals containing a whole square block from shorter windows that can
only cause a stall if their left endpoint is reachable. The initial 256 strict steps do
not require either hypothesis.
-/

namespace OMA.R_oeis_a362527_R3

open OMA.S_oeis_a362527

def H1 : Prop := ∀ side : ℕ, 178 ≤ side →
  ∃ prime : ℕ, prime.Prime ∧ side ^ 2 < prime ∧ prime < (side + 1) ^ 2

def H2 : Prop := ∀ index endpoint : ℕ, 256 < index → 31397 ≤ endpoint → endpoint.Prime →
  2 * endpoint + index ≤ index ^ 2 + 4 → endpoint + index < (endpoint.sqrt + 2) ^ 2 →
  (∀ prime : ℕ, endpoint < prime → prime ≤ endpoint + index → ¬ prime.Prime) →
  2 < (List.range (index - 1)).foldr (fun offset threshold =>
    Nat.find (Nat.exists_infinite_primes (threshold - (offset + 1)))) endpoint

theorem boundedPrimes (bound : ℕ) : BddAbove {prime : ℕ | prime.Prime ∧ prime ≤ bound} :=
  ⟨bound, fun _ member => member.2⟩

theorem recurrence (index : ℕ) (positive : 1 ≤ index) :
    a (index + 1) = sSup {prime : ℕ | prime.Prime ∧ prime ≤ a index + index} := by
  cases index with
  | zero => omega
  | succ index => rfl

theorem primeAt : ∀ index : ℕ, 1 ≤ index → (a index).Prime
  | 0, positive => by omega
  | 1, _ => Nat.prime_two
  | index + 2, _ => by
    rw [recurrence (index + 1) (by omega)]
    have inhabited : ({prime : ℕ | prime.Prime ∧ prime ≤ a (index + 1) + (index + 1)} : Set ℕ).Nonempty :=
      ⟨a (index + 1), primeAt (index + 1) (by omega), by omega⟩
    exact (Nat.sSup_mem inhabited (boundedPrimes _)).1

theorem stepBound (index : ℕ) (positive : 1 ≤ index) : a (index + 1) ≤ a index + index := by
  rw [recurrence index positive]
  exact csSup_le ⟨a index, primeAt index positive, by omega⟩ (fun _ member => member.2)

theorem reachStep {index target : ℕ} (positive : 1 ≤ index) (prime : target.Prime) :
    target ≤ a (index + 1) ↔ target ≤ a index + index := by
  refine ⟨fun reached => reached.trans (stepBound index positive), ?_⟩
  intro available
  rw [recurrence index positive]
  exact le_csSup (boundedPrimes _) ⟨prime, available⟩

theorem monotoneTerms : Monotone a := by
  apply monotone_nat_of_le_succ
  intro index
  cases index with
  | zero => exact Nat.zero_le _
  | succ index => exact (reachStep (by omega) (primeAt (index + 1) (by omega))).mpr (by omega)

theorem triangularBound : ∀ index : ℕ, 1 ≤ index → 2 * a index + index ≤ index ^ 2 + 4
  | 0, positive => by omega
  | 1, _ => by change 2 * 2 + 1 ≤ 1 ^ 2 + 4; decide
  | index + 2, _ => by
    have previous := triangularBound (index + 1) (by omega)
    have width := stepBound (index + 1) (by omega)
    nlinarith

theorem predecessor (width target current : ℕ) (prime : current.Prime) :
    Nat.find (Nat.exists_infinite_primes (target - width)) ≤ current ↔ target ≤ current + width := by
  constructor
  · intro allowed
    have lower := (Nat.find_spec (Nat.exists_infinite_primes (target - width))).1
    omega
  · intro allowed
    exact Nat.find_min' _ ⟨by omega, prime⟩

theorem reverseReach (steps target : ℕ) (prime : target.Prime) :
    target ≤ a (steps + 1) ↔ (List.range steps).foldr (fun offset threshold =>
      Nat.find (Nat.exists_infinite_primes (threshold - (offset + 1)))) target ≤ 2 := by
  induction steps generalizing target with
  | zero => rfl
  | succ steps before =>
    have prevPrime := (Nat.find_spec (Nat.exists_infinite_primes (target - (steps + 1)))).2
    rw [reachStep (by omega) prime, ← predecessor (steps + 1) target _ (primeAt (steps + 1) (by omega)), before _ prevPrime]
    simp only [List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem tableExact {limit : ℕ} (row : ℕ → ℕ) (start : row 0 = 2)
    (tested : ∀ index : Fin limit, (row (index.val + 1)).Prime ∧ row index.val < row (index.val + 1) ∧
      row (index.val + 1) ≤ row index.val + (index.val + 1) ∧
      ∀ offset : Fin (row index.val + (index.val + 1) - row (index.val + 1)),
        ¬ (row (index.val + 1) + offset.val + 1).Prime) :
    (∀ position : ℕ, position ≤ limit → a (position + 1) = row position) ∧
    (∀ index : ℕ, 1 ≤ index → index ≤ limit → a index < a (index + 1)) := by
  have equal (position : ℕ) (inside : position ≤ limit) : a (position + 1) = row position := by
    induction position with
    | zero => exact start.symm
    | succ position before =>
      have prior := before (by omega)
      obtain ⟨prime, _, fits, gap⟩ := tested ⟨position, by omega⟩
      change (row (position + 1)).Prime at prime
      change row (position + 1) ≤ row position + (position + 1) at fits
      change ∀ offset : Fin (row position + (position + 1) - row (position + 1)),
        ¬ (row (position + 1) + offset.val + 1).Prime at gap
      have width := stepBound (position + 1) (by omega)
      rw [prior] at width
      change a (position + 2) ≤ row position + (position + 1) at width
      apply le_antisymm _ ((reachStep (by omega) prime).mpr (by simpa only [prior] using fits))
      by_contra! above
      change row (position + 1) < a (position + 2) at above
      let offset := a (position + 2) - row (position + 1) - 1
      have short : offset < row position + (position + 1) - row (position + 1) := by dsimp [offset]; omega
      have cannot := gap ⟨offset, short⟩
      change ¬ (row (position + 1) + offset + 1).Prime at cannot
      have value : row (position + 1) + offset + 1 = a (position + 2) := by dsimp [offset]; omega
      exact cannot (value ▸ primeAt (position + 2) (by omega))
  refine ⟨equal, ?_⟩
  intro index positive inside
  cases index with
  | zero => omega
  | succ index =>
    rw [equal index (by omega), equal (index + 1) inside]
    exact (tested ⟨index, by omega⟩).2.1

theorem boundedTrial (cap value : ℕ) (short : value < cap * cap) : value.Prime ↔ 2 ≤ value ∧
    ∀ divisor : Fin cap, 2 ≤ divisor.val → divisor.val < value → value % divisor.val ≠ 0 := by
  constructor
  · intro prime
    obtain ⟨large, tests⟩ := Nat.prime_def_lt'.mp prime
    exact ⟨large, fun divisor two before divides => tests divisor.val two before (Nat.dvd_of_mod_eq_zero divides)⟩
  · rintro ⟨large, tests⟩
    refine Nat.prime_def_le_sqrt.mpr ⟨large, ?_⟩
    intro divisor two small divides
    have square := Nat.le_sqrt.mp small
    have inside : divisor < cap := small.trans_lt (Nat.sqrt_lt.mpr short)
    exact tests ⟨divisor, inside⟩ two (by change divisor < value; nlinarith) (Nat.mod_eq_zero_of_dvd divides)

theorem gapBarrier {index endpoint : ℕ} (two : 2 ≤ endpoint)
    (empty : ∀ prime : ℕ, endpoint < prime → prime ≤ endpoint + index → ¬ prime.Prime) :
    ∀ steps : ℕ, steps ≤ index → a (steps + 1) ≤ endpoint := by
  intro steps
  induction steps with
  | zero => intro _; exact two
  | succ steps before =>
    intro inside
    have previous := before (by omega)
    have width := stepBound (steps + 1) (by omega)
    change a (steps + 2) ≤ a (steps + 1) + (steps + 1) at width
    by_contra! beyond
    change endpoint < a (steps + 2) at beyond
    exact empty (a (steps + 2)) beyond (by omega) (primeAt (steps + 2) (by omega))

theorem reverseNecessary (strict : ∀ index : ℕ, 1 ≤ index → a index < a (index + 1)) : H2 := by
  intro index endpoint large _ prime _ _ empty
  have barrier := gapBarrier prime.two_le empty index (le_refl _)
  have missed := (strict index (by omega)).trans_le barrier
  cases index with
  | zero => omega
  | succ index =>
    exact lt_of_not_ge (fun accessible => (not_le_of_gt missed) ((reverseReach index endpoint prime).mpr accessible))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
theorem initialWindow : (∀ index : ℕ, 1 ≤ index → index ≤ 256 → a index < a (index + 1)) ∧ a 257 = 31397 := by
  let values : List ℕ := [2,3,5,7,11,13,19,23,31,37,47,53,61,73,83,97,113,127,139,157,173,193,211,233,257,281,307,331,359,383,409,439,467,499,523,557,593,619,653,691,727,761,797,839,883,919,953,997,1039,1087,1129,1171,1223,1259,1307,1361,1409,1459,1511,1567,1627,1669,1723,1783,1847,1907,1973,2039,2099,2161,2221,2287,2357,2423,2477,2551,2621,2693,2767,2843,2917,2971,3049,3121,3203,3271,3347,3433,3517,3593,3677,3767,3853,3943,4027,4111,4201,4297,4391,4483,4583,4679,4759,4861,4957,5059,5153,5237,5333,5441,5531,5641,5749,5861,5953,6067,6173,6287,6397,6491,6607,6719,6841,6961,7079,7193,7309,7433,7561,7687,7817,7937,8069,8191,8317,8447,8581,8713,8849,8971,9109,9241,9377,9511,9649,9791,9931,10069,10211,10357,10501,10651,10799,10949,11093,11243,11399,11551,11701,11839,11987,12143,12301,12457,12619,12781,12941,13103,13267,13421,13591,13759,13931,14087,14251,14423,14593,14767,14939,15107,15287,15467,15649,15823,16007,16189,16369,16553,16741,16927,17117,17299,17491,17683,17863,18049,18233,18427,18617,18803,19001,19183,19381,19583,19777,19979,20183,20389,20593,20789,20983,21193,21401,21613,21821,22031,22247,22453,22669,22877,23087,23297,23509,23719,23929,24151,24373,24593,24821,25037,25261,25471,25703,25933,26161,26393,26627,26863,27091,27329,27551,27791,28031,28229,28463,28703,28949,29191,29437,29683,29927,30169,30403,30649,30893,31147,31397]
  let row := fun index : ℕ => values[index]?.getD 0
  let test := fun value : ℕ => 2 ≤ value ∧ ∀ divisor : Fin 180,
    2 ≤ divisor.val → divisor.val < value → value % divisor.val ≠ 0
  let property := fun index : ℕ => row index + (index + 1) < 180 * 180 ∧
      test (row (index + 1)) ∧ row index < row (index + 1) ∧ row (index + 1) ≤ row index + (index + 1) ∧
      ∀ offset : Fin (row index + (index + 1) - row (index + 1)), ¬ test (row (index + 1) + offset.val + 1)
  have block (part : Fin 16) : ∀ offset : Fin 16, property (part.val * 16 + offset.val) := by
    fin_cases part <;> dsimp only [property, row, values, test] <;> decide +kernel
  have rows (index : Fin 256) : property index.val := by
    have limit := index.isLt
    let part : Fin 16 := ⟨index.val / 16, by omega⟩
    let within : Fin 16 := ⟨index.val % 16, by omega⟩
    have equality : part.val * 16 + within.val = index.val := by dsimp [part, within]; omega
    exact equality ▸ block part within
  obtain ⟨equal, strict⟩ := tableExact (limit := 256) row (by decide) (by
    intro index
    obtain ⟨short, passing, greater, bound, gap⟩ := rows index
    refine ⟨(boundedTrial 180 _ (bound.trans_lt short)).mpr passing, greater, bound, ?_⟩
    intro offset prime
    have limit := offset.isLt
    exact gap offset ((boundedTrial 180 _ (by omega)).mp prime))
  exact ⟨strict, (equal 256 (by decide)).trans (by decide)⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a362527.main := by
  intro squares reverse index positive
  by_cases short : index ≤ 256
  · exact initialWindow.1 index positive short
  have large : 31397 ≤ a index := initialWindow.2 ▸ monotoneTerms (show 257 ≤ index by omega)
  have root : 177 ≤ (a index).sqrt := Nat.le_sqrt'.mpr ((show 177 ^ 2 ≤ 31397 by decide).trans large)
  have isPrime := primeAt index positive
  by_contra! stopped
  have empty (prime : ℕ) (lower : a index < prime) (upper : prime ≤ a index + index) : ¬ prime.Prime := by
    intro primeIs
    exact (not_lt_of_ge stopped) (lower.trans_le ((reachStep positive primeIs).mpr upper))
  by_cases fits : ((a index).sqrt + 2) ^ 2 ≤ a index + index
  · obtain ⟨prime, primeIs, lower, upper⟩ := squares ((a index).sqrt + 1) (by omega)
    exact empty prime ((Nat.lt_succ_sqrt' _).trans lower) (upper.le.trans fits) primeIs
  · have barrier := reverse index (a index) (by omega) large isPrime (triangularBound index positive) (by omega) empty
    cases index with
    | zero => omega
    | succ index =>
      have reached := (reverseReach index (a (index + 1)) isPrime).mp (le_refl _)
      exact (not_lt_of_ge reached) barrier

end OMA.R_oeis_a362527_R3
