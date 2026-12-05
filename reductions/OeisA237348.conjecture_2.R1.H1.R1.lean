import OMAReductions.R_OeisA237348_conjecture_2_R1

/-! The compatible-pair bound follows from two separate parity counts. Beyond the
certified initial window, each count is tested only at sample sizes with at most
six significant binary digits. No infinitude or prime-gap estimate is assumed. -/

open Finset

namespace OMA.R_OeisA237348_conjecture_2_R1_H1_R1

def H1 : Prop :=
  ∀ (shift : Fin 10) (stop : ℕ), 256 < stop →
    let hits := (Ico 1 stop).filter fun idx => (Nat.nth Nat.Prime (idx - 1) + 2 * (shift.val + 1)).Prime
    (∃ digit level : ℕ, digit < 64 ∧ hits.card = digit * 2 ^ level) →
    ∀ parity : Fin 2, 31 * hits.card ≤ 100 * (hits.filter fun idx => idx % 2 = parity.val).card

def H2 : Prop :=
  ∀ (shift : Fin 10) (stop : ℕ), 256 < stop →
    let primeAt := fun idx : ℕ => Nat.nth Nat.Prime (idx - 1)
    let hits := (Ico 1 stop).filter fun idx => (primeAt (primeAt idx) + 2 * (shift.val + 1)).Prime
    (∃ digit level : ℕ, digit < 64 ∧ hits.card = digit * 2 ^ level) →
    ∀ parity : Fin 2, 26 * hits.card ≤ 100 * (hits.filter fun idx => idx % 2 = parity.val).card

theorem roundCount (size : ℕ) : ∃ digit level : ℕ, digit < 64 ∧ digit * 2 ^ level ≤ size ∧
    32 * size ≤ 33 * (digit * 2 ^ level) := by
  by_cases small : size < 64
  · exact ⟨size, 0, small, by simp, by simp; omega⟩
  let level := Nat.log 2 size - 5
  let unit := 2 ^ level
  have high : 5 ≤ Nat.log 2 size := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have logEq : Nat.log 2 size = level + 5 := by dsimp [level]; omega
  have lower : 32 * unit ≤ size := by
    have bound := Nat.pow_log_le_self 2 (show size ≠ 0 by omega)
    rw [logEq, pow_add] at bound
    simpa [unit, Nat.mul_comm] using bound
  have upper : size < 64 * unit := by
    have bound := Nat.lt_pow_succ_log_self (by decide : 1 < 2) size
    rw [show (Nat.log 2 size).succ = level + 6 by omega, pow_add] at bound
    simpa [unit, Nat.mul_comm] using bound
  have positive : 0 < unit := by dsimp [unit]; positivity
  let digit := size / unit
  have largeDigit : 32 ≤ digit := (Nat.le_div_iff_mul_le positive).mpr lower
  have smallDigit : digit < 64 := (Nat.div_lt_iff_lt_mul positive).mpr upper
  have rem := Nat.mod_add_div size unit
  rw [Nat.mul_comm unit (size / unit)] at rem
  change size % unit + digit * unit = size at rem
  have remLt := Nat.mod_lt size positive
  have floorBound := Nat.mul_le_mul_right unit largeDigit
  exact ⟨digit, level, smallDigit, by change digit * unit ≤ size; omega,
    by change 32 * size ≤ 33 * (digit * unit); omega⟩

theorem firstHit (count : ℕ → ℕ) (step : ∀ idx, count (idx + 1) ≤ count idx + 1)
    {start stop value : ℕ} (order : start ≤ stop) (lower : count start ≤ value) (upper : value ≤ count stop) :
    ∃ idx, start ≤ idx ∧ idx ≤ stop ∧ count idx = value := by
  revert upper
  induction stop, order using Nat.le_induction with
  | base => intro upper; exact ⟨start, le_rfl, le_rfl, by omega⟩
  | succ stop order ih =>
    intro upper
    by_cases already : value ≤ count stop
    · obtain ⟨idx, hlo, hhi, hvalue⟩ := ih already
      exact ⟨idx, hlo, by omega, hvalue⟩
    · have last := step stop
      exact ⟨stop + 1, by omega, le_rfl, by omega⟩

theorem intervalMono (pred : ℕ → Prop) [DecidablePred pred] :
    Monotone (fun stop : ℕ => (Ico 1 stop).filter pred) := by
  intro small large order
  apply filter_subset_filter
  intro idx hidx
  obtain ⟨lo, hi⟩ := mem_Ico.mp hidx
  exact mem_Ico.mpr ⟨lo, hi.trans_le order⟩

theorem intervalStep (pred : ℕ → Prop) [DecidablePred pred] (stop : ℕ) :
    ((Ico 1 (stop + 1)).filter pred).card ≤ ((Ico 1 stop).filter pred).card + 1 := by
  have sub : (Ico 1 (stop + 1)).filter pred ⊆ insert stop ((Ico 1 stop).filter pred) := by
    intro idx hidx
    obtain ⟨interval, good⟩ := mem_filter.mp hidx
    obtain ⟨lo, hi⟩ := mem_Ico.mp interval
    by_cases equal : idx = stop
    · exact mem_insert.mpr (.inl equal)
    · exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, by omega⟩, good⟩))
  exact (card_le_card sub).trans (card_insert_le _ _)

theorem interpolate (pred : ℕ → Prop) [DecidablePred pred] (weight : ℕ) (parity : Fin 2)
    (base : weight * ((Ico 1 256).filter pred).card ≤
      100 * (((Ico 1 256).filter pred).filter fun idx => idx % 2 = parity.val).card)
    (nodes : ∀ stop > 256, (∃ digit level : ℕ, digit < 64 ∧ ((Ico 1 stop).filter pred).card = digit * 2 ^ level) →
      weight * ((Ico 1 stop).filter pred).card ≤ 100 * (((Ico 1 stop).filter pred).filter fun idx => idx % 2 = parity.val).card)
    (stop : ℕ) (order : 256 ≤ stop) : 32 * weight * ((Ico 1 stop).filter pred).card ≤
      3300 * (((Ico 1 stop).filter pred).filter fun idx => idx % 2 = parity.val).card := by
  let count := fun idx : ℕ => ((Ico 1 idx).filter pred).card
  let cells := fun idx : ℕ => (((Ico 1 idx).filter pred).filter fun value => value % 2 = parity.val).card
  obtain ⟨digit, level, small, lower, ratio⟩ := roundCount (count stop)
  have selected : ∃ idx, 256 ≤ idx ∧ idx ≤ stop ∧ 32 * count stop ≤ 33 * count idx ∧
      (idx = 256 ∨ count idx = digit * 2 ^ level) := by
    by_cases early : digit * 2 ^ level ≤ count 256
    · exact ⟨256, le_rfl, order, by omega, .inl rfl⟩
    obtain ⟨idx, hlo, hhi, eqn⟩ := firstHit count (intervalStep pred) order (le_of_not_ge early) lower
    exact ⟨idx, hlo, hhi, by omega, .inr eqn⟩
  obtain ⟨idx, hlo, hhi, frac, node⟩ := selected
  have contribution : weight * count idx ≤ 100 * cells idx := by
    by_cases atBase : idx = 256
    · subst idx; exact base
    · exact nodes idx (by omega) ⟨digit, level, small, node.resolve_left atBase⟩
  have grows : cells idx ≤ cells stop := card_le_card (filter_subset_filter _ (intervalMono pred hhi))
  calc
    32 * weight * count stop = weight * (32 * count stop) := by ring
    _ ≤ weight * (33 * count idx) := Nat.mul_le_mul_left _ frac
    _ = 33 * (weight * count idx) := by ring
    _ ≤ 33 * (100 * cells idx) := Nat.mul_le_mul_left _ contribution
    _ ≤ 3300 * cells stop := by omega

theorem marginalAlgebra (ae ao be bo : ℕ)
    (hae : 3 * (ae + ao) ≤ 10 * ae) (hao : 3 * (ae + ao) ≤ 10 * ao)
    (hbe : be + bo ≤ 4 * be) (hbo : be + bo ≤ 4 * bo) :
    2 * ((ae + ao) * (be + bo)) ≤ 5 * (ae * be + ao * bo) := by
  zify at *
  have first := mul_nonneg (sub_nonneg.mpr hae) (sub_nonneg.mpr hbe)
  have second := mul_nonneg (sub_nonneg.mpr hao) (sub_nonneg.mpr hbo)
  nlinarith

theorem sharpRatio : 2 * ((3 + 7) * (3 + 1) : ℕ) = 5 * (3 * 3 + 7 * 1) := by decide

theorem pairMass (left right : Finset ℕ) (stop : ℕ)
    (hleft : ∀ parity : Fin 2, 3 * left.card ≤ 10 * (left.filter fun idx => idx % 2 = parity.val).card)
    (hright : ∀ parity : Fin 2, right.card ≤ 4 * (right.filter fun idx => idx % 2 = parity.val).card) :
    2 * (left.card * right.card) ≤ 5 * ((left.product right).filter fun pair => (pair.1 + pair.2) % 2 = stop % 2).card := by
  have eqn : (left.product right).filter (fun pair => (pair.1 + pair.2) % 2 = stop % 2) =
      (left.product right).filter (fun pair => (pair.1 % 2 = 0) = (pair.2 % 2 = stop % 2)) := by
    apply filter_congr
    intro pair _
    rw [eq_iff_iff]
    omega
  have leftOther : left.filter (fun idx => ¬ idx % 2 = 0) = left.filter (fun idx => idx % 2 = 1) := by
    apply filter_congr; intro idx _; omega
  have rightOther : right.filter (fun idx => ¬ idx % 2 = stop % 2) = right.filter (fun idx => idx % 2 = 1 - stop % 2) := by
    apply filter_congr; intro idx _; omega
  have leftTotal := card_filter_add_card_filter_not (s := left) (fun idx => idx % 2 = 0)
  have rightTotal := card_filter_add_card_filter_not (s := right) (fun idx => idx % 2 = stop % 2)
  rw [leftOther] at leftTotal
  rw [rightOther] at rightTotal
  have leftEven := hleft ⟨0, by decide⟩
  have leftOdd := hleft ⟨1, by decide⟩
  have compatible := hright ⟨stop % 2, by omega⟩
  have opposite := hright ⟨1 - stop % 2, by omega⟩
  rw [← leftTotal] at leftEven leftOdd
  rw [← rightTotal] at compatible opposite
  rw [eqn, product_eq_sprod, filter_product_card left right (fun idx => idx % 2 = 0) (fun idx => idx % 2 = stop % 2),
    leftOther, rightOther, ← leftTotal, ← rightTotal]
  exact marginalAlgebra _ _ _ _ leftEven leftOdd compatible opposite

theorem parityTotal (set : Finset ℕ) :
    (set.filter fun idx => idx % 2 = 0).card + (set.filter fun idx => idx % 2 = 1).card = set.card := by
  have other : set.filter (fun idx => ¬ idx % 2 = 0) = set.filter (fun idx => idx % 2 = 1) := by
    apply filter_congr; intro idx _; omega
  simpa only [other] using card_filter_add_card_filter_not (s := set) (fun idx => idx % 2 = 0)

theorem factorialGate {value : ℕ} (inside : 117 < value ∧ value < 13924) :
    value.Coprime (Nat.factorial 117) ↔ value.Prime := by
  constructor
  · intro coprime
    have fac := (Nat.coprime_factorial_iff (by omega : value ≠ 1)).mp coprime
    by_contra composite
    have sq := Nat.minFac_sq_le_self (by omega : 0 < value) composite
    have estimate := Nat.pow_le_pow_left (by omega : 118 ≤ value.minFac) 2
    omega
  · exact fun prime => prime.coprime_factorial_of_lt inside.1

theorem blockCounts (pred : ℕ → Prop) [DecidablePred pred] (tally : ℕ → ℕ) (empty : tally 0 = 0)
    (steps : ∀ block : Fin 16, tally (block.val + 1) = tally block.val +
      Nat.count (fun offset => pred (16 * block.val + offset)) 16) :
    ∀ block ≤ 16, Nat.count pred (16 * block) = tally block := by
  intro block
  induction block with
  | zero => simp [empty]
  | succ block ih =>
    intro bound
    rw [Nat.mul_succ, Nat.count_add, ih (by omega)]
    exact (steps ⟨block, by omega⟩).symm

theorem tableCells (pred mark : ℕ → Prop) [DecidablePred pred] [DecidablePred mark]
    (zero : ¬ mark 0) (agrees : ∀ idx, 0 < idx → idx < 256 → (mark idx ↔ pred idx))
    (parity : Fin 2) {stop : ℕ} (upper : stop ≤ 256) :
    (((Ico 1 stop).filter pred).filter fun idx => idx % 2 = parity.val).card =
      Nat.count (fun idx => mark idx ∧ idx % 2 = parity.val) stop := by
  rw [Nat.count_eq_card_filter_range]
  congr 1
  ext idx
  simp only [mem_filter, mem_Ico, mem_range]
  by_cases positive : 0 < idx
  · by_cases small : idx < stop
    · have eqn := agrees idx positive (small.trans_le upper)
      aesop
    · simp [small]
  · have eqn : idx = 0 := by omega
    subst idx
    simp [zero]

set_option maxRecDepth 22000 in
set_option maxHeartbeats 16000000 in
theorem finiteMargins (shift : Fin 10) (stream : Fin 2) (stop : ℕ) (lo : 128 < stop) (hi : stop ≤ 256) :
    let primeAt := fun idx : ℕ => Nat.nth Nat.Prime (idx - 1)
    let pred := fun idx => ((if stream.val = 0 then primeAt idx else primeAt (primeAt idx)) + 2 * (shift.val + 1)).Prime
    let hits := (Ico 1 stop).filter pred
    ∀ parity : Fin 2, (if stream.val = 0 then 31 else 26) * hits.card ≤ 100 * (hits.filter fun idx => idx % 2 = parity.val).card := by
  intro primeAt pred hits parity
  let ranks : Array (Array ℕ) := #[#[0,2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127],
    #[131,137,139,149,151,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,239,241,251,257,263,269,271,277,281,283,293,307],
    #[311,313,317,331,337,347,349,353,359,367,373,379,383,389,397,401,409,419,421,431,433,439,443,449,457,461,463,467,479,487,491,499],
    #[503,509,521,523,541,547,557,563,569,571,577,587,593,599,601,607,613,617,619,631,641,643,647,653,659,661,673,677,683,691,701,709],
    #[719,727,733,739,743,751,757,761,769,773,787,797,809,811,821,823,827,829,839,853,857,859,863,877,881,883,887,907,911,919,929,937],
    #[941,947,953,967,971,977,983,991,997,1009,1013,1019,1021,1031,1033,1039,1049,1051,1061,1063,1069,1087,1091,1093,1097,1103,1109,1117,1123,1129,1151,1153],
    #[1163,1171,1181,1187,1193,1201,1213,1217,1223,1229,1231,1237,1249,1259,1277,1279,1283,1289,1291,1297,1301,1303,1307,1319,1321,1327,1361,1367,1373,1381,1399,1409],
    #[1423,1427,1429,1433,1439,1447,1451,1453,1459,1471,1481,1483,1487,1489,1493,1499,1511,1523,1531,1543,1549,1553,1559,1567,1571,1579,1583,1597,1601,1607,1609,1613],
    #[1619,1621,1627,1637,1657,1663,1667,1669,1693,1697,1699,1709,1721,1723,1733,1741,1747,1753,1759,1777,1783,1787,1789,1801,1811,1823,1831,1847,1861,1867,1871,1873],
    #[1877,1879,1889,1901,1907,1913,1931,1933,1949,1951,1973,1979,1987,1993,1997,1999,2003,2011,2017,2027,2029,2039,2053,2063,2069,2081,2083,2087,2089,2099,2111,2113],
    #[2129,2131,2137,2141,2143,2153,2161,2179,2203,2207,2213,2221,2237,2239,2243,2251,2267,2269,2273,2281,2287,2293,2297,2309,2311,2333,2339,2341,2347,2351,2357,2371],
    #[2377,2381,2383,2389,2393,2399,2411,2417,2423,2437,2441,2447,2459,2467,2473,2477,2503,2521,2531,2539,2543,2549,2551,2557,2579,2591,2593,2609,2617,2621,2633,2647],
    #[2657,2659,2663,2671,2677,2683,2687,2689,2693,2699,2707,2711,2713,2719,2729,2731,2741,2749,2753,2767,2777,2789,2791,2797,2801,2803,2819,2833,2837,2843,2851,2857],
    #[2861,2879,2887,2897,2903,2909,2917,2927,2939,2953,2957,2963,2969,2971,2999,3001,3011,3019,3023,3037,3041,3049,3061,3067,3079,3083,3089,3109,3119,3121,3137,3163],
    #[3167,3169,3181,3187,3191,3203,3209,3217,3221,3229,3251,3253,3257,3259,3271,3299,3301,3307,3313,3319,3323,3329,3331,3343,3347,3359,3361,3371,3373,3389,3391,3407],
    #[3413,3433,3449,3457,3461,3463,3467,3469,3491,3499,3511,3517,3527,3529,3533,3539,3541,3547,3557,3559,3571,3581,3583,3593,3607,3613,3617,3623,3631,3637,3643,3659],
    #[3671,3673,3677,3691,3697,3701,3709,3719,3727,3733,3739,3761,3767,3769,3779,3793,3797,3803,3821,3823,3833,3847,3851,3853,3863,3877,3881,3889,3907,3911,3917,3919],
    #[3923,3929,3931,3943,3947,3967,3989,4001,4003,4007,4013,4019,4021,4027,4049,4051,4057,4073,4079,4091,4093,4099,4111,4127,4129,4133,4139,4153,4157,4159,4177,4201],
    #[4211,4217,4219,4229,4231,4241,4243,4253,4259,4261,4271,4273,4283,4289,4297,4327,4337,4339,4349,4357,4363,4373,4391,4397,4409,4421,4423,4441,4447,4451,4457,4463],
    #[4481,4483,4493,4507,4513,4517,4519,4523,4547,4549,4561,4567,4583,4591,4597,4603,4621,4637,4639,4643,4649,4651,4657,4663,4673,4679,4691,4703,4721,4723,4729,4733],
    #[4751,4759,4783,4787,4789,4793,4799,4801,4813,4817,4831,4861,4871,4877,4889,4903,4909,4919,4931,4933,4937,4943,4951,4957,4967,4969,4973,4987,4993,4999,5003,5009],
    #[5011,5021,5023,5039,5051,5059,5077,5081,5087,5099,5101,5107,5113,5119,5147,5153,5167,5171,5179,5189,5197,5209,5227,5231,5233,5237,5261,5273,5279,5281,5297,5303],
    #[5309,5323,5333,5347,5351,5381,5387,5393,5399,5407,5413,5417,5419,5431,5437,5441,5443,5449,5471,5477,5479,5483,5501,5503,5507,5519,5521,5527,5531,5557,5563,5569],
    #[5573,5581,5591,5623,5639,5641,5647,5651,5653,5657,5659,5669,5683,5689,5693,5701,5711,5717,5737,5741,5743,5749,5779,5783,5791,5801,5807,5813,5821,5827,5839,5843],
    #[5849,5851,5857,5861,5867,5869,5879,5881,5897,5903,5923,5927,5939,5953,5981,5987,6007,6011,6029,6037,6043,6047,6053,6067,6073,6079,6089,6091,6101,6113,6121,6131],
    #[6133,6143,6151,6163,6173,6197,6199,6203,6211,6217,6221,6229,6247,6257,6263,6269,6271,6277,6287,6299,6301,6311,6317,6323,6329,6337,6343,6353,6359,6361,6367,6373],
    #[6379,6389,6397,6421,6427,6449,6451,6469,6473,6481,6491,6521,6529,6547,6551,6553,6563,6569,6571,6577,6581,6599,6607,6619,6637,6653,6659,6661,6673,6679,6689,6691],
    #[6701,6703,6709,6719,6733,6737,6761,6763,6779,6781,6791,6793,6803,6823,6827,6829,6833,6841,6857,6863,6869,6871,6883,6899,6907,6911,6917,6947,6949,6959,6961,6967],
    #[6971,6977,6983,6991,6997,7001,7013,7019,7027,7039,7043,7057,7069,7079,7103,7109,7121,7127,7129,7151,7159,7177,7187,7193,7207,7211,7213,7219,7229,7237,7243,7247],
    #[7253,7283,7297,7307,7309,7321,7331,7333,7349,7351,7369,7393,7411,7417,7433,7451,7457,7459,7477,7481,7487,7489,7499,7507,7517,7523,7529,7537,7541,7547,7549,7559],
    #[7561,7573,7577,7583,7589,7591,7603,7607,7621,7639,7643,7649,7669,7673,7681,7687,7691,7699,7703,7717,7723,7727,7741,7753,7757,7759,7789,7793,7817,7823,7829,7841],
    #[7853,7867,7873,7877,7879,7883,7901,7907,7919,7927,7933,7937,7949,7951,7963,7993,8009,8011,8017,8039,8053,8059,8069,8081,8087,8089,8093,8101,8111,8117,8123,8147],
    #[8161,8167,8171,8179,8191,8209,8219,8221,8231,8233,8237,8243,8263,8269,8273,8287,8291,8293,8297,8311,8317,8329,8353,8363,8369,8377,8387,8389,8419,8423,8429,8431],
    #[8443,8447,8461,8467,8501,8513,8521,8527,8537,8539,8543,8563,8573,8581,8597,8599,8609,8623,8627,8629,8641,8647,8663,8669,8677,8681,8689,8693,8699,8707,8713,8719],
    #[8731,8737,8741,8747,8753,8761,8779,8783,8803,8807,8819,8821,8831,8837,8839,8849,8861,8863,8867,8887,8893,8923,8929,8933,8941,8951,8963,8969,8971,8999,9001,9007],
    #[9011,9013,9029,9041,9043,9049,9059,9067,9091,9103,9109,9127,9133,9137,9151,9157,9161,9173,9181,9187,9199,9203,9209,9221,9227,9239,9241,9257,9277,9281,9283,9293],
    #[9311,9319,9323,9337,9341,9343,9349,9371,9377,9391,9397,9403,9413,9419,9421,9431,9433,9437,9439,9461,9463,9467,9473,9479,9491,9497,9511,9521,9533,9539,9547,9551],
    #[9587,9601,9613,9619,9623,9629,9631,9643,9649,9661,9677,9679,9689,9697,9719,9721,9733,9739,9743,9749,9767,9769,9781,9787,9791,9803,9811,9817,9829,9833,9839,9851],
    #[9857,9859,9871,9883,9887,9901,9907,9923,9929,9931,9941,9949,9967,9973,10007,10009,10037,10039,10061,10067,10069,10079,10091,10093,10099,10103,10111,10133,10139,10141,10151,10159],
    #[10163,10169,10177,10181,10193,10211,10223,10243,10247,10253,10259,10267,10271,10273,10289,10301,10303,10313,10321,10331,10333,10337,10343,10357,10369,10391,10399,10427,10429,10433,10453,10457],
    #[10459,10463,10477,10487,10499,10501,10513,10529,10531,10559,10567,10589,10597,10601,10607,10613,10627,10631,10639,10651,10657,10663,10667,10687,10691,10709,10711,10723,10729,10733,10739,10753],
    #[10771,10781,10789,10799,10831,10837,10847,10853,10859,10861,10867,10883,10889,10891,10903,10909,10937,10939,10949,10957,10973,10979,10987,10993,11003,11027,11047,11057,11059,11069,11071,11083],
    #[11087,11093,11113,11117,11119,11131,11149,11159,11161,11171,11173,11177,11197,11213,11239,11243,11251,11257,11261,11273,11279,11287,11299,11311,11317,11321,11329,11351,11353,11369,11383,11393],
    #[11399,11411,11423,11437,11443,11447,11467,11471,11483,11489,11491,11497,11503,11519,11527,11549,11551,11579,11587,11593,11597,11617,11621,11633,11657,11677,11681,11689,11699,11701,11717,11719],
    #[11731,11743,11777,11779,11783,11789,11801,11807,11813,11821,11827,11831,11833,11839,11863,11867,11887,11897,11903,11909,11923,11927,11933,11939,11941,11953,11959,11969,11971,11981,11987,12007],
    #[12011,12037,12041,12043,12049,12071,12073,12097,12101,12107,12109,12113,12119,12143,12149,12157,12161,12163,12197,12203,12211,12227,12239,12241,12251,12253,12263,12269,12277,12281,12289,12301],
    #[12323,12329,12343,12347,12373,12377,12379,12391,12401,12409,12413,12421,12433,12437,12451,12457,12473,12479,12487,12491,12497,12503,12511,12517,12527,12539,12541,12547,12553,12569,12577,12583],
    #[12589,12601,12611,12613,12619,12637,12641,12647,12653,12659,12671,12689,12697,12703,12713,12721,12739,12743,12757,12763,12781,12791,12799,12809,12821,12823,12829,12841,12853,12889,12893,12899],
    #[12907,12911,12917,12919,12923,12941,12953,12959,12967,12973,12979,12983,13001,13003,13007,13009,13033,13037,13043,13049,13063,13093,13099,13103,13109,13121,13127,13147,13151,13159,13163,13171],
    #[13177,13183,13187,13217,13219,13229,13241,13249,13259,13267,13291,13297,13309,13313,13327,13331,13337,13339,13367,13381,13397,13399,13411,13417,13421,13441,13451,13457,13463,13469,13477,13487],
    #[13499,13513,13523,13537,13553,13567,13577,13591,13597,13613,13619,13627,13633,13649]]
  let flags : Array (Array ℕ) := #[#[14474150969008107246993392669772587587654856268602541606173041726239341159596,452312848583472089585671069411319366271129536036053857133419073433187147998],
    #[33725853839878359525603866479200374693534209660078176063521966800620850008404,28298454540328232361384409234560365510709024247523543080116753006793460994],
    #[79678374805441905999439376972552543420832942115029727665378506679883525896952,45657983925326792727628475421886440451333385230148553015497486528233109869436],
    #[65702004716369012082763357340295039970224015831267905979880867668843750950444,5442558428971505175232861047020271809366240035421353537588050068119148839054],
    #[32609219442441314723202443326444758993048519061781397176249724408511347317076,7237006440919382226519457974943569368118196386505395984737132374200582215714],
    #[55078967062482641354041341760595400612915152637892976720891943938005370056120,1648772958837667720562714848563222958637676832855892086834478152683779828220],
    #[74235846935117455176452021794503733214094636179904264477288233114169361270412,28962602411984400969248651235208710916286161527175855224660541980123780358806],
    #[3858863033914216104785646093340963426939829698587910062142688076294229874772,1130948842215932976794211876891766763524725587723478615403893253885464908066],
    #[38991267939037404924871215957583759473157730434668789099803029671417134540648,3735339272141387808675970102104959813701685486538098812087025662871594378828],
    #[21829397925666840813774946677313879277790415869315670099515888908929247453860,86858205185712099434864762856709660825607672877514486369702031350987368719066]]
  let rows : Array (Array (Array ℕ)) := #[#[#[0,2,5,5,7,8,8,10,12,14,17,17,21,22,23,26,26],#[0,4,5,10,12,13,16,17,18,18,18,20,20,21,23,24,25],#[0,4,6,7,7,8,9,11,13,15,15,15,16,16,16,16,17],#[0,4,6,6,8,10,10,11,12,12,12,12,13,15,15,15,15]],
    #[#[0,6,7,9,11,13,15,15,17,19,19,19,19,20,20,22,24],#[0,0,5,5,7,9,12,12,13,15,21,23,25,26,28,31,34],#[0,2,2,6,8,9,10,10,11,12,13,15,15,15,17,19,20],#[0,2,3,5,5,7,8,10,10,11,12,14,15,18,19,20,20]],
    #[#[0,3,7,11,15,18,21,26,29,31,33,37,40,44,49,53,54],#[0,7,12,15,20,24,25,29,31,34,36,39,43,45,47,52,56],#[0,6,9,12,14,17,18,21,23,28,30,33,35,37,39,41,46],#[0,3,7,10,12,15,16,19,21,23,26,29,30,33,35,38,41]],
    #[#[0,2,6,8,9,10,12,14,16,19,21,23,25,28,30,33,36],#[0,3,4,6,8,10,12,14,15,16,16,17,17,18,20,20,22],#[0,2,3,4,5,6,8,9,9,11,14,14,16,19,20,22,23],#[0,3,6,6,7,10,10,12,14,15,17,18,19,19,22,23,25]],
    #[#[0,6,8,11,14,17,21,22,23,25,25,26,26,28,30,32,34],#[0,1,5,6,9,10,12,14,18,20,25,28,32,34,35,38,40],#[0,1,4,8,9,11,13,14,15,17,18,20,22,23,24,24,25],#[0,3,4,7,9,11,13,14,15,17,18,21,22,24,25,26,26]],
    #[#[0,3,7,11,16,18,22,24,27,29,31,35,39,41,44,48,54],#[0,6,10,14,17,20,25,28,30,35,36,39,41,45,46,50,53],#[0,4,5,8,12,16,18,20,22,25,29,29,31,33,35,37,40],#[0,6,9,10,12,14,20,21,25,27,30,32,36,40,40,43,46]],
    #[#[0,2,5,5,7,10,11,13,15,18,20,22,24,26,28,29,30],#[0,4,6,11,14,15,17,21,23,25,25,27,28,30,33,34,37],#[0,2,5,7,8,9,10,12,12,12,14,15,18,18,20,22,23],#[0,4,7,8,11,11,11,11,13,14,15,16,18,19,20,22,23]],
    #[#[0,5,5,8,9,11,13,16,16,17,17,19,19,20,21,22,22],#[0,1,4,6,8,10,11,13,16,19,20,21,23,25,26,28,31],#[0,2,4,7,8,9,11,11,14,17,18,19,20,22,24,25,25],#[0,3,6,7,9,12,13,14,15,18,18,20,21,21,21,24,26]],
    #[#[0,4,10,16,21,23,26,29,35,40,44,48,50,53,55,58,63],#[0,4,6,9,10,14,18,20,23,26,28,30,32,34,38,41,43],#[0,3,5,7,10,12,14,16,18,21,24,26,30,34,35,35,36],#[0,4,8,12,15,19,21,23,26,30,35,37,41,42,43,47,49]],
    #[#[0,1,4,6,9,12,14,18,19,21,25,27,31,34,38,40,43],#[0,5,7,10,11,15,17,19,20,20,20,24,25,28,29,31,33],#[0,3,6,8,10,13,14,18,18,18,21,22,22,23,23,24,25],#[0,5,6,6,9,9,10,12,13,16,19,19,19,21,23,24,26]]]
  let sampleRank := fun idx : ℕ => (ranks[idx / 32]?.getD #[])[idx % 32]?.getD 0
  let mark := fun (which : Fin 10) (side : Fin 2) (idx : ℕ) => ((flags[which.val]?.getD #[])[side.val]?.getD 0).testBit idx = true
  let tally := fun (which : Fin 10) (side bit : Fin 2) (block : ℕ) =>
    (((rows[which.val]?.getD #[])[2 * side.val + bit.val]?.getD #[])[block]?.getD 0)
  let fast (value : ℕ) : Decidable value.Prime :=
    if bounds : 117 < value ∧ value < 13924 then decidable_of_iff _ (factorialGate bounds) else Nat.decidablePrime value
  let goodStep := fun idx : ℕ => let left := sampleRank (idx + 1); let right := sampleRank (idx + 2)
    left ≤ right ∧ right.Prime ∧ Nat.count (fun offset => (left + offset).Prime) (right - left) = 1
  have batches : ∀ batch : Fin 26, ∀ offset : Fin 64, 64 * batch.val + offset.val < 1612 →
      goodStep (64 * batch.val + offset.val) := by intro batch; fin_cases batch <;> decide
  have exactRank {idx : ℕ} (pos : 0 < idx) (small : idx ≤ 1613) : primeAt idx = sampleRank idx := by
    apply OMA.R_OeisA237348_conjecture_2_R1.rank_table sampleRank 1612 (by decide) _ pos small
    intro step
    have valid := batches ⟨step.val / 64, by omega⟩ ⟨step.val % 64, by omega⟩ (by dsimp; omega)
    change goodStep (64 * (step.val / 64) + step.val % 64) at valid
    rw [show 64 * (step.val / 64) + step.val % 64 = step.val by omega] at valid
    dsimp only [goodStep] at valid
    have same : fast = Nat.decidablePrime := Subsingleton.elim _ _
    rw [same] at valid
    exact valid
  have rangeOK : ∀ idx : Fin 256, 0 < idx.val → 0 < sampleRank idx.val ∧ sampleRank idx.val ≤ 1613 := by decide
  have raw : ∀ (which : Fin 10) (side : Fin 2) (idx : Fin 256), 0 < idx.val →
      (mark which side idx.val ↔ ((if side.val = 0 then sampleRank idx.val else sampleRank (sampleRank idx.val)) + 2 * (which.val + 1)).Prime) := by
    intro which side
    fin_cases which <;> fin_cases side <;> decide
  have agrees : ∀ idx, 0 < idx → idx < 256 → (mark shift stream idx ↔ pred idx) := by
    intro idx pos small
    have nested := rangeOK ⟨idx, small⟩ pos
    dsimp only [pred]
    rw [exactRank pos (by omega), exactRank nested.1 nested.2]
    exact raw shift stream ⟨idx, small⟩ pos
  have zeros : ∀ (which : Fin 10) (side bit : Fin 2), ¬ mark which side 0 ∧ tally which side bit 0 = 0 := by decide
  have deltas : ∀ (which : Fin 10) (side bit : Fin 2) (block : Fin 16),
      tally which side bit (block.val + 1) = tally which side bit block.val +
      Nat.count (fun offset => mark which side (16 * block.val + offset) ∧ (16 * block.val + offset) % 2 = bit.val) 16 := by
    intro which; fin_cases which <;> decide
  have rectangles : ∀ (which : Fin 10) (side bit : Fin 2) (box : Fin 8),
      (if side.val = 0 then 31 else 26) * (tally which side 0 (8 + box.val + 1) + tally which side 1 (8 + box.val + 1)) ≤
        100 * tally which side bit (8 + box.val) := by decide
  have cellEq (bit : Fin 2) (block : ℕ) (bound : block ≤ 16) :
      (((Ico 1 (16 * block)).filter pred).filter fun idx => idx % 2 = bit.val).card = tally shift stream bit block := by
    rw [tableCells pred (mark shift stream) (zeros shift stream bit).1 agrees bit (by omega)]
    exact blockCounts _ _ (zeros shift stream bit).2 (deltas shift stream bit) block bound
  let box : Fin 8 := ⟨(stop - 129) / 16, by omega⟩
  let block := 8 + box.val
  have leftBound : 16 * block ≤ stop := by dsimp [block, box]; omega
  have rightBound : stop ≤ 16 * (block + 1) := by dsimp [block, box]; omega
  have small : block + 1 ≤ 16 := by dsimp [block]; have := box.isLt; omega
  have lower := card_le_card (filter_subset_filter (fun idx : ℕ => idx % 2 = parity.val) (intervalMono pred leftBound))
  have upper := card_le_card (intervalMono pred rightBound)
  rw [cellEq parity block (by omega)] at lower
  have evenCount : (((Ico 1 (16 * (block + 1))).filter pred).filter fun idx => idx % 2 = 0).card =
      tally shift stream 0 (block + 1) := cellEq 0 (block + 1) small
  have oddCount : (((Ico 1 (16 * (block + 1))).filter pred).filter fun idx => idx % 2 = 1).card =
      tally shift stream 1 (block + 1) := cellEq 1 (block + 1) small
  rw [← parityTotal ((Ico 1 (16 * (block + 1))).filter pred), evenCount, oddCount] at upper
  have enclosed := rectangles shift stream parity box
  change (if stream.val = 0 then 31 else 26) * (tally shift stream 0 (block + 1) + tally shift stream 1 (block + 1)) ≤ 100 * tally shift stream parity block at enclosed
  have result := ((Nat.mul_le_mul_left _ upper).trans enclosed).trans (Nat.mul_le_mul_left _ lower)
  have same : fast = Nat.decidablePrime := Subsingleton.elim _ _
  rw [same] at result
  exact result

theorem main : H1 → H2 → OMA.R_OeisA237348_conjecture_2_R1.H1 := by
  intro singleHyp nestedHyp shift stop hstop
  let primeAt := fun idx : ℕ => Nat.nth Nat.Prime (idx - 1)
  let single := fun idx : ℕ => (primeAt idx + 2 * (shift.val + 1)).Prime
  let nested := fun idx : ℕ => (primeAt (primeAt idx) + 2 * (shift.val + 1)).Prime
  apply pairMass ((Ico 1 stop).filter single) ((Ico 1 stop).filter nested) stop
  · intro parity
    by_cases early : stop ≤ 256
    · have bound := finiteMargins shift 0 stop hstop early parity
      change 31 * ((Ico 1 stop).filter single).card ≤ 100 * (((Ico 1 stop).filter single).filter fun idx => idx % 2 = parity.val).card at bound
      omega
    · have bound := interpolate single 31 parity (finiteMargins shift 0 256 (by decide) le_rfl parity)
        (fun node large anchor => singleHyp shift node large anchor parity) stop (by omega)
      omega
  · intro parity
    by_cases early : stop ≤ 256
    · have bound := finiteMargins shift 1 stop hstop early parity
      change 26 * ((Ico 1 stop).filter nested).card ≤ 100 * (((Ico 1 stop).filter nested).filter fun idx => idx % 2 = parity.val).card at bound
      omega
    · have bound := interpolate nested 26 parity (finiteMargins shift 1 256 (by decide) le_rfl parity)
        (fun node large anchor => nestedHyp shift node large anchor parity) stop (by omega)
      omega

end OMA.R_OeisA237348_conjecture_2_R1_H1_R1
