import OMAStatements.S_oeis_a245229

namespace CubeCert

def next (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | d :: ds => (bits <<< d ^ 3) ||| next bits ds

def dp : ℕ → ℕ
  | 0 => 1
  | k + 1 => next (dp k) (List.range' 1 20)

lemma next_spec (bits n : ℕ) (ds : List ℕ) :
    (next bits ds).testBit n = true ↔
      ∃ d ∈ ds, d ^ 3 ≤ n ∧ bits.testBit (n - d ^ 3) = true := by
  induction ds with
  | nil => simp [next]
  | cons d ds ih =>
    simp [next, Nat.testBit_or, Nat.testBit_shiftLeft, ih]

lemma one_bit (n : ℕ) : (1 : ℕ).testBit n = true ↔ n = 0 := by
  cases n with
  | zero => decide
  | succ n =>
    have h : 1 < 2 ^ (n + 1) := by have := pow_pos (show 0 < 2 by decide) n; rw [pow_succ]; omega
    simp [Nat.testBit_eq_false_of_lt h]

lemma dp_spec (k n : ℕ) : (dp k).testBit n = true ↔
    ∃ L : List ℕ, L.length = k ∧ (∀ x ∈ L, 1 ≤ x ∧ x ≤ 20) ∧
      (L.map (fun x => x ^ 3)).sum = n := by
  induction k generalizing n with
  | zero =>
    simp only [dp, one_bit]
    constructor
    · intro h; subst n; exact ⟨[], by simp⟩
    · rintro ⟨L, h, _, hs⟩
      have : L = [] := List.length_eq_zero_iff.mp h
      simp [this] at hs
      omega
  | succ k ih =>
    simp only [dp, next_spec, List.mem_range']
    constructor
    · rintro ⟨d, hd, hdn, hb⟩
      obtain ⟨L, hlen, hbounds, hsum⟩ := (ih _).1 hb
      refine ⟨d :: L, by simp [hlen], ?_, ?_⟩
      · intro x hx; simp only [List.mem_cons] at hx
        rcases hx with rfl | hx
        · omega
        · exact hbounds x hx
      · simp only [List.map_cons, List.sum_cons, hsum]; omega
    · rintro ⟨L, hlen, hbounds, hsum⟩
      cases L with
      | nil => simp at hlen
      | cons d ds =>
        have hd := hbounds d (by simp)
        have hrest : ∀ x ∈ ds, 1 ≤ x ∧ x ≤ 20 := by
          intro x hx; exact hbounds x (by simp [hx])
        have heq : d^3 + (ds.map (fun x => x^3)).sum = n := by simpa using hsum
        refine ⟨d, ?_, ?_, ?_⟩
        · exact ⟨d - 1, by omega, by omega⟩
        · omega
        ·
          apply (ih _).2
          refine ⟨ds, by simpa using hlen, hrest, ?_⟩
          omega
end CubeCert

open OMA.S_oeis_a245229

lemma sumCubes_iff_bit (k n : ℕ) (hn : n ≤ 8042) :
    sumCubes k n ↔ (CubeCert.dp k).testBit n = true := by
  rw [CubeCert.dp_spec]
  constructor
  · rintro ⟨L, hlen, hpos, hsum⟩
    refine ⟨L, hlen, ?_, hsum⟩
    intro x hx
    have hpow : x ^ 3 ≤ n := by
      rw [← hsum]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨x, hx, rfl⟩)
    have hbound : x ≤ 20 := by
      by_contra hc
      have ht : 21 ^ 3 ≤ x ^ 3 := Nat.pow_le_pow_left (by omega) 3
      norm_num at ht
      omega
    exact ⟨hpos x hx, hbound⟩
  · rintro ⟨L, hlen, hbound, hsum⟩
    exact ⟨L, hlen, (fun x hx => (hbound x hx).1), hsum⟩
namespace CubeCert

def low : ℕ := dp 0 ||| dp 1 ||| dp 2 ||| dp 3 ||| dp 4 ||| dp 5 ||| dp 6
def mask : ℕ := (dp 7 ^^^ (dp 7 &&& low)) % 2 ^ 8043

lemma mask_spec (n : ℕ) (hn : n < 8043) : mask.testBit n = true ↔
    (dp 7).testBit n = true ∧ ∀ j ∈ Finset.range 7, (dp j).testBit n = false := by
  have small : (∀ j ∈ Finset.range 7, (dp j).testBit n = false) ↔
      (dp 0).testBit n = false ∧ (dp 1).testBit n = false ∧ (dp 2).testBit n = false ∧
      (dp 3).testBit n = false ∧ (dp 4).testBit n = false ∧ (dp 5).testBit n = false ∧
      (dp 6).testBit n = false := by
    constructor
    · intro h; exact ⟨h 0 (by decide), h 1 (by decide), h 2 (by decide), h 3 (by decide),
        h 4 (by decide), h 5 (by decide), h 6 (by decide)⟩
    · intro h j hj
      have hj' : j < 7 := Finset.mem_range.mp hj
      interval_cases j <;> tauto
  rw [small]
  simp only [mask, low, Nat.testBit_mod_two_pow, Nat.testBit_xor, Nat.testBit_and,
    Nat.testBit_or, hn, decide_true, Bool.true_and]
  generalize (dp 7).testBit n = b7
  generalize (dp 6).testBit n = b6
  generalize (dp 5).testBit n = b5
  generalize (dp 4).testBit n = b4
  generalize (dp 3).testBit n = b3
  generalize (dp 2).testBit n = b2
  generalize (dp 1).testBit n = b1
  generalize (dp 0).testBit n = b0
  cases b7 <;> cases b6 <;> cases b5 <;> cases b4 <;> cases b3 <;> cases b2 <;> cases b1 <;> cases b0 <;> decide
end CubeCert
namespace CubeCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma prime_bits : mask.bitIndices.filter (fun n => decide n.Prime) =
    [7,47,61,103,113,211,223,229,311,337,401,419,491,787,1021,1453,1489,1697,2039,3659,4703,5279] := by
  have hc : mask.bitIndices = [7, 14, 21, 42, 47, 49, 61, 77, 85, 87, 103, 106, 111, 112, 113, 122, 140, 148, 159, 166, 174, 178, 185, 204, 211, 223, 229, 230, 237, 276, 292, 295, 300, 302, 311, 327, 329, 337, 340, 356, 363, 390, 393, 401, 412, 419, 427, 438, 446, 453, 465, 491, 510, 518, 553, 616, 634, 635, 644, 670, 671, 679, 735, 787, 806, 833, 850, 852, 894, 913, 950, 958, 976, 1021, 1122, 1148, 1174, 1175, 1210, 1236, 1239, 1300, 1337, 1452, 1453, 1454, 1489, 1580, 1634, 1671, 1679, 1697, 1912, 1938, 1957, 1965, 2039, 2110, 2166, 2183, 2299, 2426, 2660, 3020, 3172, 3452, 3659, 3685, 3964, 4306, 4369, 4388, 4703, 4775, 4882, 4982, 5279, 5305, 5306, 5818, 8042] := by decide +kernel
  have h7 : Nat.Prime 7 := by norm_num
  have h14 : ¬ Nat.Prime 14 := by norm_num
  have h21 : ¬ Nat.Prime 21 := by norm_num
  have h42 : ¬ Nat.Prime 42 := by norm_num
  have h47 : Nat.Prime 47 := by norm_num
  have h49 : ¬ Nat.Prime 49 := by norm_num
  have h61 : Nat.Prime 61 := by norm_num
  have h77 : ¬ Nat.Prime 77 := by norm_num
  have h85 : ¬ Nat.Prime 85 := by norm_num
  have h87 : ¬ Nat.Prime 87 := by norm_num
  have h103 : Nat.Prime 103 := by norm_num
  have h106 : ¬ Nat.Prime 106 := by norm_num
  have h111 : ¬ Nat.Prime 111 := by norm_num
  have h112 : ¬ Nat.Prime 112 := by norm_num
  have h113 : Nat.Prime 113 := by norm_num
  have h122 : ¬ Nat.Prime 122 := by norm_num
  have h140 : ¬ Nat.Prime 140 := by norm_num
  have h148 : ¬ Nat.Prime 148 := by norm_num
  have h159 : ¬ Nat.Prime 159 := by norm_num
  have h166 : ¬ Nat.Prime 166 := by norm_num
  have h174 : ¬ Nat.Prime 174 := by norm_num
  have h178 : ¬ Nat.Prime 178 := by norm_num
  have h185 : ¬ Nat.Prime 185 := by norm_num
  have h204 : ¬ Nat.Prime 204 := by norm_num
  have h211 : Nat.Prime 211 := by norm_num
  have h223 : Nat.Prime 223 := by norm_num
  have h229 : Nat.Prime 229 := by norm_num
  have h230 : ¬ Nat.Prime 230 := by norm_num
  have h237 : ¬ Nat.Prime 237 := by norm_num
  have h276 : ¬ Nat.Prime 276 := by norm_num
  have h292 : ¬ Nat.Prime 292 := by norm_num
  have h295 : ¬ Nat.Prime 295 := by norm_num
  have h300 : ¬ Nat.Prime 300 := by norm_num
  have h302 : ¬ Nat.Prime 302 := by norm_num
  have h311 : Nat.Prime 311 := by norm_num
  have h327 : ¬ Nat.Prime 327 := by norm_num
  have h329 : ¬ Nat.Prime 329 := by norm_num
  have h337 : Nat.Prime 337 := by norm_num
  have h340 : ¬ Nat.Prime 340 := by norm_num
  have h356 : ¬ Nat.Prime 356 := by norm_num
  have h363 : ¬ Nat.Prime 363 := by norm_num
  have h390 : ¬ Nat.Prime 390 := by norm_num
  have h393 : ¬ Nat.Prime 393 := by norm_num
  have h401 : Nat.Prime 401 := by norm_num
  have h412 : ¬ Nat.Prime 412 := by norm_num
  have h419 : Nat.Prime 419 := by norm_num
  have h427 : ¬ Nat.Prime 427 := by norm_num
  have h438 : ¬ Nat.Prime 438 := by norm_num
  have h446 : ¬ Nat.Prime 446 := by norm_num
  have h453 : ¬ Nat.Prime 453 := by norm_num
  have h465 : ¬ Nat.Prime 465 := by norm_num
  have h491 : Nat.Prime 491 := by norm_num
  have h510 : ¬ Nat.Prime 510 := by norm_num
  have h518 : ¬ Nat.Prime 518 := by norm_num
  have h553 : ¬ Nat.Prime 553 := by norm_num
  have h616 : ¬ Nat.Prime 616 := by norm_num
  have h634 : ¬ Nat.Prime 634 := by norm_num
  have h635 : ¬ Nat.Prime 635 := by norm_num
  have h644 : ¬ Nat.Prime 644 := by norm_num
  have h670 : ¬ Nat.Prime 670 := by norm_num
  have h671 : ¬ Nat.Prime 671 := by norm_num
  have h679 : ¬ Nat.Prime 679 := by norm_num
  have h735 : ¬ Nat.Prime 735 := by norm_num
  have h787 : Nat.Prime 787 := by norm_num
  have h806 : ¬ Nat.Prime 806 := by norm_num
  have h833 : ¬ Nat.Prime 833 := by norm_num
  have h850 : ¬ Nat.Prime 850 := by norm_num
  have h852 : ¬ Nat.Prime 852 := by norm_num
  have h894 : ¬ Nat.Prime 894 := by norm_num
  have h913 : ¬ Nat.Prime 913 := by norm_num
  have h950 : ¬ Nat.Prime 950 := by norm_num
  have h958 : ¬ Nat.Prime 958 := by norm_num
  have h976 : ¬ Nat.Prime 976 := by norm_num
  have h1021 : Nat.Prime 1021 := by norm_num
  have h1122 : ¬ Nat.Prime 1122 := by norm_num
  have h1148 : ¬ Nat.Prime 1148 := by norm_num
  have h1174 : ¬ Nat.Prime 1174 := by norm_num
  have h1175 : ¬ Nat.Prime 1175 := by norm_num
  have h1210 : ¬ Nat.Prime 1210 := by norm_num
  have h1236 : ¬ Nat.Prime 1236 := by norm_num
  have h1239 : ¬ Nat.Prime 1239 := by norm_num
  have h1300 : ¬ Nat.Prime 1300 := by norm_num
  have h1337 : ¬ Nat.Prime 1337 := by norm_num
  have h1452 : ¬ Nat.Prime 1452 := by norm_num
  have h1453 : Nat.Prime 1453 := by norm_num
  have h1454 : ¬ Nat.Prime 1454 := by norm_num
  have h1489 : Nat.Prime 1489 := by norm_num
  have h1580 : ¬ Nat.Prime 1580 := by norm_num
  have h1634 : ¬ Nat.Prime 1634 := by norm_num
  have h1671 : ¬ Nat.Prime 1671 := by norm_num
  have h1679 : ¬ Nat.Prime 1679 := by norm_num
  have h1697 : Nat.Prime 1697 := by norm_num
  have h1912 : ¬ Nat.Prime 1912 := by norm_num
  have h1938 : ¬ Nat.Prime 1938 := by norm_num
  have h1957 : ¬ Nat.Prime 1957 := by norm_num
  have h1965 : ¬ Nat.Prime 1965 := by norm_num
  have h2039 : Nat.Prime 2039 := by norm_num
  have h2110 : ¬ Nat.Prime 2110 := by norm_num
  have h2166 : ¬ Nat.Prime 2166 := by norm_num
  have h2183 : ¬ Nat.Prime 2183 := by norm_num
  have h2299 : ¬ Nat.Prime 2299 := by norm_num
  have h2426 : ¬ Nat.Prime 2426 := by norm_num
  have h2660 : ¬ Nat.Prime 2660 := by norm_num
  have h3020 : ¬ Nat.Prime 3020 := by norm_num
  have h3172 : ¬ Nat.Prime 3172 := by norm_num
  have h3452 : ¬ Nat.Prime 3452 := by norm_num
  have h3659 : Nat.Prime 3659 := by norm_num
  have h3685 : ¬ Nat.Prime 3685 := by norm_num
  have h3964 : ¬ Nat.Prime 3964 := by norm_num
  have h4306 : ¬ Nat.Prime 4306 := by norm_num
  have h4369 : ¬ Nat.Prime 4369 := by norm_num
  have h4388 : ¬ Nat.Prime 4388 := by norm_num
  have h4703 : Nat.Prime 4703 := by norm_num
  have h4775 : ¬ Nat.Prime 4775 := by norm_num
  have h4882 : ¬ Nat.Prime 4882 := by norm_num
  have h4982 : ¬ Nat.Prime 4982 := by norm_num
  have h5279 : Nat.Prime 5279 := by norm_num
  have h5305 : ¬ Nat.Prime 5305 := by norm_num
  have h5306 : ¬ Nat.Prime 5306 := by norm_num
  have h5818 : ¬ Nat.Prime 5818 := by norm_num
  have h8042 : ¬ Nat.Prime 8042 := by norm_num
  rw [hc]
  simp [h7, h14, h21, h42, h47, h49, h61, h77, h85, h87, h103, h106, h111, h112, h113, h122, h140, h148, h159, h166, h174, h178, h185, h204, h211, h223, h229, h230, h237, h276, h292, h295, h300, h302, h311, h327, h329, h337, h340, h356, h363, h390, h393, h401, h412, h419, h427, h438, h446, h453, h465, h491, h510, h518, h553, h616, h634, h635, h644, h670, h671, h679, h735, h787, h806, h833, h850, h852, h894, h913, h950, h958, h976, h1021, h1122, h1148, h1174, h1175, h1210, h1236, h1239, h1300, h1337, h1452, h1453, h1454, h1489, h1580, h1634, h1671, h1679, h1697, h1912, h1938, h1957, h1965, h2039, h2110, h2166, h2183, h2299, h2426, h2660, h3020, h3172, h3452, h3659, h3685, h3964, h4306, h4369, h4388, h4703, h4775, h4882, h4982, h5279, h5305, h5306, h5818, h8042]

lemma prime_mask (n : ℕ) : n.Prime ∧ mask.testBit n = true ↔ n ∈ shown := by
  have h : n ∈ mask.bitIndices.filter (fun k => decide k.Prime) ↔ n ∈ shown := by
    rw [prime_bits]
    simp [shown]
  simpa only [List.mem_filter, Nat.mem_bitIndices, decide_eq_true_eq, and_comm] using h
end CubeCert

theorem OMA.solution : type_of% @OMA.S_oeis_a245229.main := by
  intro hyp
  ext n
  simp only [Set.mem_ofPred_eq]
  by_cases hn : n ≤ 8042
  · have hbits : inA018890 n ↔ (CubeCert.dp 7).testBit n = true ∧
          ∀ j ∈ Finset.range 7, (CubeCert.dp j).testBit n = false := by
      unfold inA018890
      rw [sumCubes_iff_bit 7 n hn]
      constructor
      · rintro ⟨h7, hl⟩
        refine ⟨h7, ?_⟩
        intro j hj
        have hj7 : j < 7 := Finset.mem_range.mp hj
        have hjfalse : ¬ (CubeCert.dp j).testBit n = true := by
          intro h
          exact hl j hj7 ((sumCubes_iff_bit j n hn).2 h)
        cases h : (CubeCert.dp j).testBit n <;> simp_all
      · rintro ⟨h7, hl⟩
        refine ⟨h7, ?_⟩
        intro j hj hs
        have hb := (sumCubes_iff_bit j n hn).1 hs
        have hf := hl j (Finset.mem_range.mpr hj)
        simp_all
    rw [← CubeCert.prime_mask n]
    rw [CubeCert.mask_spec n (by omega), ← hbits]
  · have hnnot : ¬ inA018890 n := fun h => hn (hyp.2 n h)
    have hnshown : n ∉ shown := by simp [shown]; omega
    simp [hnnot, hnshown]