import OMAReductions.R_oeis_a095812_R1
import Mathlib

/-!
# A095812 finite maximality certificate

Each positive square contributes one monomial. The weakly ordered triple
identity packs six times each coefficient into a 25-bit slot. The kernel
checks every forbidden coefficient up to 1734517, and also checks the 34
specified witnesses. Only two residue classes of tails remain as hypotheses.
-/

namespace OMA.A095812Packed

open scoped BigOperators

private def moment (weight : ℕ → ℕ) (power n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range n, (weight i) ^ power

private def pairs (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, weight j * moment weight 1 (j + 1)

private def triples (weight : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, weight k * pairs weight (k + 1)

private theorem moment_succ (weight : ℕ → ℕ) (power n : ℕ) :
    moment weight power (n + 1) = moment weight power n + weight n ^ power := by
  simp only [moment, Finset.sum_range_succ]

private theorem pairs_succ (weight : ℕ → ℕ) (n : ℕ) :
    pairs weight (n + 1) = pairs weight n + weight n * moment weight 1 (n + 1) := by
  simp only [pairs, Finset.sum_range_succ]

private theorem triples_succ (weight : ℕ → ℕ) (n : ℕ) :
    triples weight (n + 1) = triples weight n + weight n * pairs weight (n + 1) := by
  simp only [triples, Finset.sum_range_succ]

private theorem square_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 2 + moment weight 2 n = 2 * pairs weight n := by
  induction n with
  | zero => simp [moment, pairs]
  | succ n ih =>
    rw [moment_succ weight 1, moment_succ weight 2, pairs_succ,
      moment_succ weight 1, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 2 + (moment weight 2 n + weight n ^ 2) =
          (moment weight 1 n ^ 2 + moment weight 2 n) +
            2 * weight n * moment weight 1 n + 2 * weight n ^ 2 := by ring
      _ = _ := by rw [ih]; ring

private theorem cube_moment (weight : ℕ → ℕ) (n : ℕ) :
    moment weight 1 n ^ 3 + 3 * moment weight 1 n * moment weight 2 n +
      2 * moment weight 3 n = 6 * triples weight n := by
  induction n with
  | zero => simp [moment, triples]
  | succ n ih =>
    simp only [moment_succ, triples_succ, pairs_succ, pow_one]
    calc
      (moment weight 1 n + weight n) ^ 3 +
          3 * (moment weight 1 n + weight n) * (moment weight 2 n + weight n ^ 2) +
          2 * (moment weight 3 n + weight n ^ 3) =
        (moment weight 1 n ^ 3 + 3 * moment weight 1 n * moment weight 2 n +
          2 * moment weight 3 n) +
          3 * weight n * (moment weight 1 n ^ 2 + moment weight 2 n) +
          6 * weight n ^ 2 * moment weight 1 n + 6 * weight n ^ 3 := by ring
      _ = _ := by rw [ih, square_moment weight n]; ring

/-- Store a block of square monomials relative to its least exponent. -/
private def squareBlock (multiplier bound : ℕ) : ℕ → ℕ → ℕ
  | 0, first => if first < bound then 1 else 0
  | depth + 1, first =>
    let middle := first + 2 ^ depth
    let offset := 25 * multiplier * ((middle + 1) ^ 2 - (first + 1) ^ 2)
    squareBlock multiplier bound depth first +
      (squareBlock multiplier bound depth middle <<< offset)

private def squareSeries (multiplier : ℕ) : ℕ :=
  squareBlock multiplier 1317 11 0 <<< (25 * multiplier)

private def consecutiveSlots (first step count : ℕ) : ℕ :=
  let stride := 25 * step
  ((((1 : ℕ) <<< (stride * count)) - 1) /
    (((1 : ℕ) <<< stride) - 1)) <<< (25 * first)

private def residueBounds : List (ℕ × ℕ) :=
  [(1, 1734517), (2, 1734517), (3, 1734517), (5, 1734517), (6, 1734517)]

private def residueMask (maximum : ℕ) (box : ℕ × ℕ) : ℕ :=
  let lower := maximum + 1
  let first := lower + (box.1 + 8 - lower % 8) % 8
  if first ≤ box.2 then
    consecutiveSlots first 8 ((box.2 - first) / 8 + 1) <<< 24
  else 0

private def forbiddenSlots (maximum : ℕ) : ℕ :=
  residueBounds.foldl (fun mask box => mask ||| residueMask maximum box) 0

private def checkIndex (numerator repeated index : ℕ) : Bool :=
  let target := 6 * (index + 1)
  let guard := 2 ^ (24 : ℕ)
  let atLeast := numerator + (guard - target) * repeated
  let strictlyAbove := numerator + (guard - target - 1) * repeated
  ((atLeast ^^^ strictlyAbove) &&&
    forbiddenSlots (OMA.S_oeis_a095812.vals.getD index 0)) == 0

private def checkAll : Bool :=
  let s1 := squareSeries 1
  let s2 := squareSeries 2
  let s3 := squareSeries 3
  let numerator := s1 ^ 3 + 3 * s1 * s2 + 2 * s3
  let repeated := consecutiveSlots 0 1 1734518
  (List.range 34).all (fun i => checkIndex numerator repeated i)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
private theorem checked_masks : checkAll = true := by decide +kernel

end OMA.A095812Packed

namespace OMA.A095812Packed

open scoped BigOperators

private def packDigits (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) : ℕ :=
  ∑ i ∈ Finset.range length, digit i * base ^ i

private theorem packDigits_succ (base : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base digit (length + 1) =
      digit 0 + base * packDigits base (fun i => digit (i + 1)) length := by
  unfold packDigits
  rw [Finset.sum_range_succ', Finset.mul_sum, pow_zero, mul_one, add_comm (digit 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [pow_succ']
  ring

private theorem extract_digit (base : ℕ) (basePositive : 0 < base)
    (digit : ℕ → ℕ) (length index : ℕ) (within : index < length)
    (small : ∀ j < length, digit j < base) :
    (packDigits base digit length / base ^ index) % base = digit index := by
  induction length generalizing digit index with
  | zero => omega
  | succ length ih =>
    have firstSmall := small 0 (Nat.zero_lt_succ _)
    rw [packDigits_succ]
    cases index with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left]
      exact Nat.mod_eq_of_lt firstSmall
    | succ index =>
      have remove :
          (digit 0 + base * packDigits base (fun i => digit (i + 1)) length) / base =
            packDigits base (fun i => digit (i + 1)) length := by
        rw [Nat.add_mul_div_left _ _ basePositive, Nat.div_eq_of_lt firstSmall, zero_add]
      rw [pow_succ', ← Nat.div_div_eq_div_mul, remove]
      exact ih (fun i => digit (i + 1)) index (by omega) (fun i hi => small (i + 1) (by omega))

private theorem packDigits_add (base : ℕ) (f g : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => f i + g i) length =
      packDigits base f length + packDigits base g length := by
  simp only [packDigits, add_mul, Finset.sum_add_distrib]

private theorem packDigits_mul (base multiplier : ℕ) (digit : ℕ → ℕ) (length : ℕ) :
    packDigits base (fun i => multiplier * digit i) length =
      multiplier * packDigits base digit length := by
  simp only [packDigits, Finset.mul_sum, mul_assoc]

private theorem get_slot_bit (x i b : ℕ) (hb : b < 25) :
    (x / (2 ^ 25 : ℕ) ^ i % 2 ^ 25).testBit b = x.testBit (25 * i + b) := by
  rw [show (2 ^ 25 : ℕ) ^ i = 2 ^ (25 * i) by rw [pow_mul]]
  rw [Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow]
  simp [hb, Nat.add_comm]

private theorem mask_ne_zero (a b mask i : ℕ)
    (slotA : a / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 = 2 ^ 24)
    (slotB : b / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 = 2 ^ 24 - 1)
    (marked : mask.testBit (25 * i + 24) = true) :
    ((a ^^^ b) &&& mask) ≠ 0 := by
  have aBit : a.testBit (25 * i + 24) = true := by
    rw [← get_slot_bit a i 24 (by decide), slotA]
    decide
  have bBit : b.testBit (25 * i + 24) = false := by
    rw [← get_slot_bit b i 24 (by decide), slotB]
    decide
  intro hzero
  have bit := congrArg (fun x : ℕ => x.testBit (25 * i + 24)) hzero
  simp [Nat.testBit_and, Nat.testBit_xor, aBit, bBit, marked] at bit

private theorem power_geometric (q length : ℕ) (positive : 0 < q) :
    q ^ length = (q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1 := by
  induction length with
  | zero => simp
  | succ length ih =>
    rw [Finset.sum_range_succ, mul_add, pow_succ]
    have hq : q = 1 + (q - 1) := by omega
    calc
      q ^ length * q = q ^ length * (1 + (q - 1)) :=
        congrArg (q ^ length * ·) hq
      _ = q ^ length + (q - 1) * q ^ length := by ring
      _ = ((q - 1) * (∑ i ∈ Finset.range length, q ^ i) + 1) +
          (q - 1) * q ^ length :=
        congrArg (· + (q - 1) * q ^ length) ih
      _ = _ := by ring

private theorem geometric_quotient (q length : ℕ) (large : 1 < q) :
    (q ^ length - 1) / (q - 1) = ∑ i ∈ Finset.range length, q ^ i := by
  apply Nat.div_eq_of_eq_mul_right (show 0 < q - 1 by omega)
  rw [power_geometric q length (by omega), Nat.add_sub_cancel]

private theorem consecutiveSlots_eq_sum (first step count : ℕ) (stepPositive : 0 < step) :
    consecutiveSlots first step count =
      ∑ j ∈ Finset.range count, (2 ^ 25 : ℕ) ^ (first + step * j) := by
  have growth : 1 < (2 : ℕ) ^ (25 * step) := by
    exact one_lt_pow₀ (by decide) (by omega)
  simp only [consecutiveSlots, Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, geometric_quotient _ _ growth, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  rw [pow_add, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (2 ^ (25 * step * j) : ℕ)]
  congr 1
  simp [Nat.mul_assoc]

private theorem squareBlock_eq_sum (multiplier bound depth first : ℕ) :
    squareBlock multiplier bound depth first =
      ∑ j ∈ Finset.range (2 ^ depth),
        if first + j < bound then
          (2 : ℕ) ^ (25 * multiplier * ((first + j + 1) ^ 2 - (first + 1) ^ 2))
        else 0 := by
  induction depth generalizing first with
  | zero => simp [squareBlock]
  | succ depth ih =>
    rw [squareBlock, ih first, ih (first + 2 ^ depth)]
    rw [show (2 : ℕ) ^ (depth + 1) = 2 ^ depth + 2 ^ depth by rw [pow_succ]; omega,
      Finset.sum_range_add, Nat.shiftLeft_eq, Finset.sum_mul]
    congr 1
    apply Finset.sum_congr rfl
    intro j hj
    simp only [← add_assoc]
    by_cases inside : first + 2 ^ depth + j < bound
    · simp only [if_pos inside]
      have low : (first + 1) ^ 2 ≤ (first + 2 ^ depth + 1) ^ 2 :=
        Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_add_right first _) 1) 2
      have high : (first + 2 ^ depth + 1) ^ 2 ≤ (first + 2 ^ depth + j + 1) ^ 2 :=
        Nat.pow_le_pow_left (by omega) 2
      have offset :
          ((first + 2 ^ depth + j + 1) ^ 2 - (first + 2 ^ depth + 1) ^ 2) +
              ((first + 2 ^ depth + 1) ^ 2 - (first + 1) ^ 2) =
            (first + 2 ^ depth + j + 1) ^ 2 - (first + 1) ^ 2 := by omega
      rw [← pow_add, ← Nat.mul_add, offset]
    · simp [inside]

private theorem squareSeries_eq_moment (multiplier : ℕ) :
    squareSeries multiplier =
      moment (fun i => (2 ^ 25 : ℕ) ^ ((i + 1) ^ 2)) multiplier 1317 := by
  simp only [squareSeries, squareBlock_eq_sum, Nat.shiftLeft_eq, Finset.sum_mul,
    zero_add, one_pow, moment]
  have hfilter : (Finset.range (2 ^ 11)).filter (fun j => j < 1317) = Finset.range 1317 := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    norm_num
    omega
  calc
    _ = ∑ j ∈ Finset.range (2 ^ 11),
        if j < 1317 then ((2 ^ 25 : ℕ) ^ ((j + 1) ^ 2)) ^ multiplier else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      by_cases inside : j < 1317
      · simp only [if_pos inside]
        have low : 1 ≤ (j + 1) ^ 2 := by
          simpa only [one_pow] using Nat.pow_le_pow_left (show 1 ≤ j + 1 by omega) 2
        have exponent :
            25 * multiplier * ((j + 1) ^ 2 - 1) + 25 * multiplier =
              25 * ((j + 1) ^ 2 * multiplier) := by
          calc
            _ = 25 * multiplier * (((j + 1) ^ 2 - 1) + 1) := by ring
            _ = _ := by rw [Nat.sub_add_cancel low]; ring
        rw [← pow_add, exponent, pow_mul, pow_mul]
      · simp [inside]
    _ = _ := by rw [← Finset.sum_filter, hfilter]

end OMA.A095812Packed

namespace OMA.A095812Packed

open scoped BigOperators

private abbrev TripleIndex := Σ _ : ℕ, Σ _ : ℕ, ℕ

/-- The indices of a nondecreasing triple, stored in reverse order. -/
private def tripleIndices (cap : ℕ) : Finset TripleIndex :=
  (Finset.range cap).sigma (fun k => (Finset.range (k + 1)).sigma (fun j => Finset.range (j + 1)))

private def squaredTotal (t : TripleIndex) : ℕ :=
  (t.2.2 + 1) ^ 2 + (t.2.1 + 1) ^ 2 + (t.1 + 1) ^ 2

private def fiberCount (cap m : ℕ) : ℕ :=
  ((tripleIndices cap).filter (fun t => squaredTotal t = m)).card

private abbrev slotLength (cap : ℕ) : ℕ := 3 * cap ^ 2 + 1

private theorem mem_tripleIndices (cap : ℕ) (t : TripleIndex) :
    t ∈ tripleIndices cap ↔ t.1 < cap ∧ t.2.1 ≤ t.1 ∧ t.2.2 ≤ t.2.1 := by
  simp only [tripleIndices, Finset.mem_sigma, Finset.mem_range, Nat.lt_succ_iff]

private theorem total_lt_length (cap : ℕ) (t : TripleIndex) (ht : t ∈ tripleIndices cap) :
    squaredTotal t < slotLength cap := by
  obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices cap t).mp ht
  have hc : (t.1 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hb : (t.2.1 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have ha : (t.2.2 + 1) ^ 2 ≤ cap ^ 2 := Nat.pow_le_pow_left (by omega) 2
  dsimp [squaredTotal, slotLength]
  omega

private theorem fiberCount_le (cap m : ℕ) : fiberCount cap m ≤ cap ^ 2 := by
  have hcard : ((Finset.range cap) ×ˢ (Finset.range cap)).card = cap ^ 2 := by
    simp [Finset.card_product, pow_two]
  rw [← hcard, fiberCount]
  refine Finset.card_le_card_of_injOn (fun t : TripleIndex => (t.1, t.2.1)) ?_ ?_
  · intro t ht
    obtain ⟨hk, hj, _⟩ := (mem_tripleIndices cap t).mp (Finset.mem_filter.mp ht).1
    change (t.1, t.2.1) ∈ (Finset.range cap ×ˢ Finset.range cap)
    exact Finset.mem_product.mpr
      ⟨Finset.mem_range.mpr hk, Finset.mem_range.mpr (hj.trans_lt hk)⟩
  · rintro ⟨k, j, i⟩ ht ⟨k', j', i'⟩ hu heq
    have hk : k = k' := congrArg Prod.fst heq
    have hj : j = j' := congrArg Prod.snd heq
    subst k'
    subst j'
    have ht' := (Finset.mem_filter.mp ht).2
    have hu' := (Finset.mem_filter.mp hu).2
    dsimp [squaredTotal] at ht' hu'
    have hi : i = i' := by
      rcases lt_trichotomy i i' with lt | eq | gt
      · have h : (i + 1) ^ 2 < (i' + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
      · exact eq
      · have h : (i' + 1) ^ 2 < (i + 1) ^ 2 := Nat.pow_lt_pow_left (by omega) (by decide)
        omega
    subst i'
    rfl

private theorem fiberCount_eq_r (cap : ℕ) {m : ℕ} (hm : m < (cap + 1) ^ 2) :
    fiberCount cap m = OMA.S_oeis_a095812.r m := by
  unfold fiberCount OMA.S_oeis_a095812.r
  refine Finset.card_bij (fun t _ => (t.2.2 + 1, t.2.1 + 1, t.1 + 1)) ?_ ?_ ?_
  · intro t ht
    obtain ⟨inside, total⟩ := Finset.mem_filter.mp ht
    obtain ⟨hk, hj, hi⟩ := (mem_tripleIndices cap t).mp inside
    have hc := Nat.le_mul_self (t.1 + 1)
    rw [← pow_two] at hc
    dsimp [squaredTotal] at total
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
    exact ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩,
      by omega, by omega, total⟩
  · rintro ⟨k, j, i⟩ _ ⟨k', j', i'⟩ _ heq
    have hi : i + 1 = i' + 1 := congrArg Prod.fst heq
    have hj : j + 1 = j' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.1) heq
    have hk : k + 1 = k' + 1 := congrArg (fun t : ℕ × ℕ × ℕ => t.2.2) heq
    have hi' : i = i' := by omega
    have hj' : j = j' := by omega
    have hk' : k = k' := by omega
    subst i'
    subst j'
    subst k'
    rfl
  · rintro ⟨a, b, c⟩ hz
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at hz
    obtain ⟨⟨⟨ha, _⟩, ⟨hb, _⟩, ⟨hc, _⟩⟩, hab, hbc, total⟩ := hz
    have bound : c ≤ cap := by
      by_contra! large
      have larger : (cap + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
      omega
    refine ⟨⟨c - 1, b - 1, a - 1⟩, Finset.mem_filter.mpr ⟨?_, ?_⟩, ?_⟩
    · apply (mem_tripleIndices cap _).mpr
      dsimp only
      exact ⟨by omega, by omega, by omega⟩
    · change (a - 1 + 1) ^ 2 + (b - 1 + 1) ^ 2 + (c - 1 + 1) ^ 2 = m
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]
      exact total
    · change (a - 1 + 1, b - 1 + 1, c - 1 + 1) = (a, b, c)
      rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]

private theorem fiber_weight_sum (cap : ℕ) :
    packDigits (2 ^ 25) (fiberCount cap) (slotLength cap) =
      ∑ t ∈ tripleIndices cap, (2 ^ 25 : ℕ) ^ squaredTotal t := by
  have maps : ∀ t ∈ tripleIndices cap, squaredTotal t ∈ Finset.range (slotLength cap) :=
    fun t ht => Finset.mem_range.mpr (total_lt_length cap t ht)
  unfold packDigits
  rw [← Finset.sum_fiberwise_of_maps_to maps (fun t => (2 ^ 25 : ℕ) ^ squaredTotal t)]
  apply Finset.sum_congr rfl
  intro m hm
  calc
    fiberCount cap m * (2 ^ 25 : ℕ) ^ m =
        ∑ _t ∈ (tripleIndices cap).filter (fun t => squaredTotal t = m), (2 ^ 25 : ℕ) ^ m := by
      simp [fiberCount]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro t ht
      rw [(Finset.mem_filter.mp ht).2]

private theorem triple_weight_sum (cap : ℕ) :
    (∑ t ∈ tripleIndices cap, (2 ^ 25 : ℕ) ^ squaredTotal t) =
      triples (fun i => (2 ^ 25 : ℕ) ^ ((i + 1) ^ 2)) cap := by
  simp only [tripleIndices, Finset.sum_sigma, triples, pairs, moment, pow_one, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  apply Finset.sum_congr rfl
  intro j hj
  apply Finset.sum_congr rfl
  intro i hi
  simp [squaredTotal, pow_add, mul_comm]

private def packedNumber : ℕ :=
  squareSeries 1 ^ 3 + 3 * squareSeries 1 * squareSeries 2 + 2 * squareSeries 3

private theorem packedNumber_eq_digits :
    packedNumber = packDigits (2 ^ 25) (fun m => 6 * fiberCount 1317 m) (slotLength 1317) := by
  rw [packDigits_mul, fiber_weight_sum, triple_weight_sum, packedNumber,
    squareSeries_eq_moment 1, squareSeries_eq_moment 2, squareSeries_eq_moment 3]
  rw [cube_moment]

end OMA.A095812Packed

namespace OMA.A095812Packed

open scoped BigOperators
open OMA.S_oeis_a095812

private theorem pack_prefix (base count len : ℕ) (within : count ≤ len) :
    (∑ j ∈ Finset.range count, base ^ j) =
      packDigits base (fun i => if i < count then 1 else 0) len := by
  simp only [packDigits, ite_mul, one_mul, zero_mul]
  rw [← Finset.sum_filter]
  have h : (Finset.range len).filter (fun i => i < count) =
      Finset.range count := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [h]

private theorem repeated_eq_digits :
    consecutiveSlots 0 1 1734518 =
      packDigits (2 ^ 25) (fun i => if i < 1734518 then 1 else 0) (slotLength 1317) := by
  rw [consecutiveSlots_eq_sum 0 1 1734518 (by decide)]
  simpa only [zero_add, one_mul] using pack_prefix (2 ^ 25) 1734518 (slotLength 1317) (by decide)

private theorem guarded_slot (i bump : ℕ) (hi : i ≤ 1734517) (hb : bump ≤ 2 ^ 24) :
    (packedNumber + bump * consecutiveSlots 0 1 1734518) / (2 ^ 25 : ℕ) ^ i % 2 ^ 25 =
      6 * fiberCount 1317 i + bump := by
  let digits := fun j => 6 * fiberCount 1317 j + bump * (if j < 1734518 then 1 else 0)
  have packed : packDigits (2 ^ 25) digits (slotLength 1317) =
      packedNumber + bump * consecutiveSlots 0 1 1734518 := by
    dsimp only [digits]
    rw [packDigits_add, ← packedNumber_eq_digits, packDigits_mul, ← repeated_eq_digits]
  have small : ∀ j < slotLength 1317, digits j < 2 ^ 25 := by
    intro j hj
    have hjCount := fiberCount_le 1317 j
    by_cases inside : j < 1734518 <;> simp [digits, inside] <;> omega
  rw [← packed, extract_digit (2 ^ 25) (by decide) digits (slotLength 1317) i
    (by dsimp [slotLength]; omega) small]
  simp [digits, show i < 1734518 by omega]

private theorem consecutiveSlots_marked (first step count index : ℕ)
    (hs : 0 < step) (hi : index < count) :
    (consecutiveSlots first step count <<< 24).testBit
      (25 * (first + step * index) + 24) = true := by
  let slots := (Finset.range count).image (fun j => first + step * j)
  let digits := fun i => if i ∈ slots then 1 else 0
  let stop := first + step * count
  let m := first + step * index
  have allBelow : ∀ x ∈ slots, x < stop := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left (Finset.mem_range.mp hj) hs) first
  have marked : m ∈ slots := Finset.mem_image.mpr ⟨index, Finset.mem_range.mpr hi, rfl⟩
  have packed : consecutiveSlots first step count = packDigits (2 ^ 25) digits stop := by
    rw [consecutiveSlots_eq_sum first step count hs]
    simp only [packDigits, digits, ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
    have hf : (Finset.range stop).filter (fun i => i ∈ slots) = slots := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨And.right, fun h => ⟨allBelow x h, h⟩⟩
    rw [hf]
    symm
    apply Finset.sum_image
    intro i _ j _ heq
    exact Nat.eq_of_mul_eq_mul_left hs (Nat.add_left_cancel heq)
  have small : ∀ j < stop, digits j < 2 ^ 25 := by
    intro j _
    by_cases present : j ∈ slots <;> simp [digits, present]
  have hDigit : (consecutiveSlots first step count / (2 ^ 25 : ℕ) ^ m) % 2 ^ 25 = 1 := by
    rw [packed, extract_digit (2 ^ 25) (by decide) digits stop m (allBelow m marked) small]
    simp [digits, marked]
  have hBit : (consecutiveSlots first step count).testBit (25 * m) = true := by
    have bit0 : (consecutiveSlots first step count / (2 ^ 25 : ℕ) ^ m % 2 ^ 25).testBit 0 =
        true := by simpa only [hDigit] using Nat.testBit_one_zero
    rw [get_slot_bit _ _ 0 (by decide)] at bit0
    simpa only [Nat.add_zero] using bit0
  change (consecutiveSlots first step count <<< 24).testBit (25 * m + 24) = true
  simp [Nat.testBit_shiftLeft, hBit, show 24 ≤ 25 * m + 24 by omega]

private theorem foldl_or_preserves {α : Type*} (encode : α → ℕ) (items : List α)
    (mask bit : ℕ) (hMask : mask.testBit bit = true) :
    (items.foldl (fun a x => a ||| encode x) mask).testBit bit = true := by
  induction items generalizing mask with
  | nil => exact hMask
  | cons item items ih =>
    rw [List.foldl_cons]
    apply ih
    simp [Nat.testBit_or, hMask]

private theorem foldl_or_includes {α : Type*} (encode : α → ℕ) (items : List α)
    (mask bit : ℕ) (item : α) (member : item ∈ items)
    (hItem : (encode item).testBit bit = true) :
    (items.foldl (fun a x => a ||| encode x) mask).testBit bit = true := by
  induction items generalizing mask with
  | nil => simp at member
  | cons first rest ih =>
    rw [List.foldl_cons]
    rcases List.mem_cons.mp member with same | other
    · subst first
      apply foldl_or_preserves
      simp [Nat.testBit_or, hItem]
    · exact ih _ other

private theorem residueMask_marks (maximum residue limit m : ℕ) (hr : residue < 8)
    (hmod : m % 8 = residue) (lower : maximum < m) (upper : m ≤ limit) :
    (residueMask maximum (residue, limit)).testBit (25 * m + 24) = true := by
  let first := maximum + 1 + (residue + 8 - (maximum + 1) % 8) % 8
  have fmod : first % 8 = residue := by dsimp [first]; omega
  have fnear : first < maximum + 1 + 8 := by dsimp [first]; omega
  have fm : first ≤ m := by omega
  let index := (m - first) / 8
  have hm : m = first + 8 * index := by dsimp only [index]; omega
  have hi : index < (limit - first) / 8 + 1 := by dsimp only [index]; omega
  change (if first ≤ limit then
      consecutiveSlots first 8 ((limit - first) / 8 + 1) <<< 24 else 0).testBit
      (25 * m + 24) = true
  rw [if_pos (fm.trans upper)]
  simpa only [← hm] using
    consecutiveSlots_marked first 8 ((limit - first) / 8 + 1) index (by decide) hi

private theorem square_remainders (x : ℕ) :
    x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have small : ∀ i : Fin 8, i.val ^ 2 % 8 = 0 ∨ i.val ^ 2 % 8 = 1 ∨ i.val ^ 2 % 8 = 4 := by
    decide +kernel
  have reduced : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := by
    simpa only [pow_two] using Nat.mul_mod x x 8
  rw [reduced]
  exact small ⟨x % 8, Nat.mod_lt x (by decide)⟩

theorem count_zero_of_seven (m : ℕ) (hm : m % 8 = 7) : r m = 0 := by
  unfold r
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨a, b, c⟩ member
  have total := (Finset.mem_filter.mp member).2.2.2
  have rem : (((a ^ 2 % 8 + b ^ 2 % 8) % 8) + c ^ 2 % 8) % 8 = 7 := by
    rw [← Nat.add_mod (a ^ 2) (b ^ 2) 8, ← Nat.add_mod (a ^ 2 + b ^ 2) (c ^ 2) 8,
      total, hm]
  rcases square_remainders a with ha | ha | ha <;>
    rcases square_remainders b with hb | hb | hb <;>
      rcases square_remainders c with hc | hc | hc <;> omega

private theorem checked_index (i : ℕ) (hi : i < 34) :
    checkIndex packedNumber (consecutiveSlots 0 1 1734518) i = true := by
  exact List.all_eq_true.mp checked_masks i (List.mem_range.mpr hi)

theorem certified_upper (i m : ℕ) (hi : i < vals.length) (hm : m ≤ 1734517)
    (hmod : ¬ 4 ∣ m) (hc : r m = i + 1) : m ≤ vals.getD i 0 := by
  have hi' : i < 34 := by simpa only [vals, List.length_cons, List.length_nil] using hi
  have hfour : m % 4 ≠ 0 := fun h => hmod (Nat.dvd_of_mod_eq_zero h)
  have hseven : m % 8 ≠ 7 := fun h => by
    have hz := count_zero_of_seven m h
    omega
  have eligible : (m % 8, 1734517) ∈ residueBounds := by
    have cases : m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨ m % 8 = 5 ∨ m % 8 = 6 := by omega
    rcases cases with h | h | h | h | h <;> simp [residueBounds, h]
  let maximum := vals.getD i 0
  change m ≤ maximum
  by_contra! outside
  let target := 6 * (i + 1)
  let bump := 2 ^ 24 - target
  let guardSlots := consecutiveSlots 0 1 1734518
  let a := packedNumber + bump * guardSlots
  let b := packedNumber + (bump - 1) * guardSlots
  have zero : ((a ^^^ b) &&& forbiddenSlots maximum) = 0 :=
    eq_of_beq (checked_index i hi')
  have targetEq : 6 * fiberCount 1317 m = target := by
    rw [fiberCount_eq_r 1317 (m := m) (by omega), hc]
  have targetUpper : target < 2 ^ 24 := by dsimp [target]; omega
  have bumpUpper : bump ≤ 2 ^ 24 := Nat.sub_le _ _
  have posBump : 0 < bump := by dsimp [bump]; omega
  have aEq : 6 * fiberCount 1317 m + bump = 2 ^ 24 := by dsimp only [bump]; omega
  have bEq : 6 * fiberCount 1317 m + (bump - 1) = 2 ^ 24 - 1 := by dsimp only [bump]; omega
  have slotA : a / (2 ^ 25 : ℕ) ^ m % 2 ^ 25 = 2 ^ 24 :=
    (guarded_slot m bump hm bumpUpper).trans aEq
  have slotB : b / (2 ^ 25 : ℕ) ^ m % 2 ^ 25 = 2 ^ 24 - 1 :=
    (guarded_slot m (bump - 1) hm (by omega)).trans bEq
  have marked : (forbiddenSlots maximum).testBit (25 * m + 24) = true :=
    foldl_or_includes (residueMask maximum) residueBounds 0 (25 * m + 24)
      (m % 8, 1734517) eligible
      (residueMask_marks maximum (m % 8) 1734517 m (Nat.mod_lt _ (by decide)) rfl outside hm)
  exact mask_ne_zero a b (forbiddenSlots maximum) m slotA slotB marked zero

end OMA.A095812Packed

namespace OMA.R_oeis_a095812_R1_H2_R1

open OMA.S_oeis_a095812 OMA.A095812Packed

/-- The tail with discriminant `-m` in the primitive three-square formula. -/
def H1 : Prop := ∀ m : ℕ, 1734517 < m → m % 8 = 3 → 0 < r m → 34 < r m

/-- The tail with discriminant `-4*m` in the primitive three-square formula. -/
def H2 : Prop := ∀ m : ℕ, 1734517 < m → (m % 4 = 1 ∨ m % 4 = 2) → 0 < r m → 34 < r m

theorem main : H1 → H2 → OMA.R_oeis_a095812_R1.H2 := by
  intro h1 h2 i hi m hm
  obtain ⟨nd, counted⟩ : ¬ 4 ∣ m ∧ r m = i + 1 := hm
  by_cases finite : m ≤ 1734517
  · exact certified_upper i m hi finite nd counted
  · have tail : 1734517 < m := by omega
    have positive : 0 < r m := by omega
    have hi' : i < 34 := by simpa only [vals, List.length_cons, List.length_nil] using hi
    by_cases three : m % 8 = 3
    · have tooMany := h1 m tail three positive
      omega
    · have seven : m % 8 ≠ 7 := fun hz => by
        have equalZero := count_zero_of_seven m hz
        omega
      have nonzero : m % 4 ≠ 0 := fun hz => nd (Nat.dvd_of_mod_eq_zero hz)
      have residues : m % 4 = 1 ∨ m % 4 = 2 := by omega
      have tooMany := h2 m tail residues positive
      omega

end OMA.R_oeis_a095812_R1_H2_R1
