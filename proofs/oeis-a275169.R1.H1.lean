import OMAReductions.R_oeis_a275169_R1

namespace A275169Finite

def bitUnion (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => bitUnion f k ||| f k

theorem bitUnion_spec (f : ℕ → ℕ) (k n : ℕ) :
    (bitUnion f k).testBit n = true ↔ ∃ i < k, (f i).testBit n = true := by
  induction k with
  | zero => simp [bitUnion]
  | succ k ih => simp only [bitUnion, Nat.testBit_or, Bool.or_eq_true, ih, Nat.exists_lt_succ_right]

-- Each shift adds one summand to every represented index.
def squares : ℕ := bitUnion (fun z => 1 <<< (z ^ 2)) 613

def quadratic : ℕ := bitUnion (fun y => squares <<< (2 * y ^ 2)) 434

def represented : ℕ := bitUnion (fun x => quadratic <<< (x ^ 3)) 73

theorem single_spec (a n : ℕ) :
    (1 <<< a : ℕ).testBit n = true ↔ n = a := by
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
  simp [eq_comm]

theorem represented_spec (n : ℕ) (hn : n ≤ 375565) : represented.testBit n = true ↔
    ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  simp only [represented, quadratic, bitUnion_spec, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq]
  simp only [squares, bitUnion_spec, single_spec]
  constructor
  · rintro ⟨x, _, hx, y, _, hy, z, _, hz⟩
    exact ⟨x, y, z, by omega⟩
  · rintro ⟨x, y, z, he⟩
    have hx : x < 73 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 3
      norm_num at hpow
      omega
    have hy : y < 434 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      norm_num at hpow
      omega
    have hz : z < 613 := by
      by_contra! h
      have hpow := Nat.pow_le_pow_left h 2
      norm_num at hpow
      omega
    exact ⟨x, hx, by omega, y, hy, by omega, z, hz, by omega⟩

def exceptions : List ℕ := [
  15, 21, 47, 53, 79, 85, 92, 111, 117, 120, 181, 183, 245, 309, 311, 335,
  372, 373, 398, 405, 421, 437, 447, 501, 565, 573, 629, 636, 645, 655, 693,
  757, 791, 807, 820, 821, 853, 869, 885, 888, 949, 967, 1013, 1045, 1077,
  1141, 1205, 1223, 1269, 1271, 1303, 1461, 1555, 1591, 1613, 1653, 2087,
  2101, 2255, 2421, 2612, 2631, 2661, 2887, 2959, 3023, 3125, 3303, 3445,
  3535, 3557, 3661, 3821, 3836, 3893, 4047, 4207, 4311, 4405, 4495, 4668,
  4887, 5053, 5357, 5524, 6159, 6245, 6287, 6439, 6605, 6703, 6735, 7119,
  7141, 7439, 7591, 7853, 7951, 8021, 8191, 8231, 8399, 8583, 8709, 8933,
  9191, 9365, 9829, 9933, 10074, 10277, 10479, 11549, 11621, 12468, 12517,
  13413, 13621, 14799, 15205, 15527, 15959, 16101, 16549, 16679, 17919,
  18047, 18381, 18453, 18789, 19237, 19655, 20775, 21477, 22023, 22373,
  24375, 27357, 27749, 28415, 31461, 33573, 33791, 35125, 35498, 37199,
  48413, 48693, 52157, 53591, 60341, 61599, 67367, 70421, 71573, 72031,
  79911, 85877, 87781, 90663, 94053, 105223, 118399, 125607, 154909, 169485,
  174693, 183877, 201319, 202805, 243879, 248359, 345311, 375565]

def listBits : List ℕ → ℕ
  | [] => 0
  | a :: l => (1 <<< a) ||| listBits l

theorem listBits_spec (l : List ℕ) (n : ℕ) :
    (listBits l).testBit n = true ↔ n ∈ l := by
  induction l with
  | nil => simp [listBits]
  | cons a l ih => simp only [listBits, Nat.testBit_or, Bool.or_eq_true,
      single_spec, ih, List.mem_cons]

def below : ℕ := 2 ^ 375566 - 1

-- Flip the represented bits through 375565 and discard all higher bits.
set_option maxRecDepth 8192 in
theorem certificate : listBits exceptions = (below ^^^ represented) &&& below := by
  decide +kernel

theorem exceptions_spec (n : ℕ) : n ∈ exceptions ↔
    0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ, n = x ^ 3 + 2 * y ^ 2 + z ^ 2 := by
  by_cases hz : n = 0
  · subst n
    simp only [lt_irrefl, false_and, iff_false]
    decide +kernel
  rw [← listBits_spec, certificate, Nat.testBit_and, Nat.testBit_xor,
    below, Nat.testBit_two_pow_sub_one]
  by_cases hn : n ≤ 375565
  · have hlt : n < 375566 := by omega
    simp [hlt, hn, Nat.pos_of_ne_zero hz, ← represented_spec n hn]
  · have hlt : ¬n < 375566 := by omega
    simp [hlt, hn]

end A275169Finite

open A275169Finite

theorem OMA.solution : OMA.R_oeis_a275169_R1.H1 := by
  unfold OMA.R_oeis_a275169_R1.H1
  constructor
  · have hset : {n : ℕ | 0 < n ∧ n ≤ 375565 ∧ ¬ ∃ x y z : ℕ,
          n = x ^ 3 + 2 * y ^ 2 + z ^ 2} = (exceptions.toFinset : Set ℕ) := by
      ext n
      simpa only [Set.mem_ofPred_eq, Finset.mem_coe, List.mem_toFinset] using
        (exceptions_spec n).symm
    rw [hset, Set.ncard_coe_finset, List.toFinset_card_of_nodup]
    · decide +kernel
    · decide +kernel
  · exact ((exceptions_spec 375565).1 (by decide +kernel)).2.2
