import OMAReductions.R_oeis_a387907_R1_H1_R1

-- Reduction oeis-a387907.R1.H1.R1.H2.R1 of step oeis-a387907.R1.H1.R1.H2
-- Credit: @tugayabdulla
-- Extends the parent's mod-12500 sieve (last six digits of 2^n) to mod 62500 (last seven digits).

/-!
Reduction of `oeis-a387907.R1.H1.R1.H2` (`2^n` has an odd decimal digit, for `n ≥ 12` in 70 classes mod 12500).

The multiplicative order of `2` modulo `5^7` is `62500`, so for `n ≥ 7` the last seven decimal
digits of `2^n` depend only on `n mod 62500`. Each class mod 12500 of the step lifts to five
classes mod 62500; a kernel computation settles the 180 of the 350 lifts whose last
seven digits contain an odd digit. The 170 remaining classes mod 62500 are split, in
increasing order, into H1 and H2.
-/

namespace OMA.R_oeis_a387907_R1_H1_R1_H2_R1

/-- Part 1 of 2 of the lifts mod 62500 whose last seven digits are all even. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → n % 62500 ∈ ([543,13043,25543,38043,50543,2543,15043,27543,40043,52543,3043,15543,28043,40543,53043,7543,20043,32543,45043,57543,8043,20543,33043,45543,58043,50,12550,25050,37550,50050,2550,15050,27550,40050,52550,5050,17550,30050,42550,55050,6550,19050,31550,44050,56550,8550,21050,33550,46050,58550,9050,21550,34050,46550,59050,11050,23550,36050,48550,61050,66,12566,25066,37566,50066,4566,17066,29566,42066,54566,6066,18566,31066,43566,56066,7066,19566,32066,44566,57066,8566,21066,33566,46066,58566] : List ℕ) → ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- Part 2 of 2 of the lifts mod 62500 whose last seven digits are all even. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n % 62500 ∈ ([10066,22566,35066,47566,60066,11066,23566,36066,48566,61066,71,12571,25071,37571,50071,1071,13571,26071,38571,51071,3071,15571,28071,40571,53071,5571,18071,30571,43071,55571,7571,20071,32571,45071,57571,8571,21071,33571,46071,58571,10571,23071,35571,48071,60571,590,13090,25590,38090,50590,3090,15590,28090,40590,53090,4590,17090,29590,42090,54590,6590,19090,31590,44090,56590,7090,19590,32090,44590,57090,9090,21590,34090,46590,59090,9590,22090,34590,47090,59590,11590,24090,36590,49090,61590] : List ℕ) → ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- `2^a mod 10^7` has period `62500` once `a ≥ 7` (`2^62500 ≡ 1 mod 5^7`). -/
theorem period (q : ℕ) : ∀ a : ℕ, 7 ≤ a → 2 ^ (a + 62500 * q) % 10000000 = 2 ^ a % 10000000 := by
  induction q with
  | zero => intro a _; simp
  | succ q ih =>
    intro a ha
    rw [← ih a ha, show a + 62500 * (q + 1) = (a + 62500 * q) + 62500 by ring, pow_add]
    have h128 : 128 ∣ 2 ^ (a + 62500 * q) := by
      rw [show (128 : ℕ) = 2 ^ 7 by norm_num]; exact pow_dvd_pow 2 (by omega)
    obtain ⟨y, hy⟩ := h128
    have ht : 2 ^ 62500 = 1 + 78125 * (2 ^ 62500 / 78125) := by
      have := Nat.div_add_mod (2 ^ 62500) 78125
      have hperiod : (2 : ℕ) ^ 62500 % 78125 = 1 := by decide +kernel
      rw [hperiod] at this
      omega
    rw [ht, hy]
    rw [show 128 * y * (1 + 78125 * (2 ^ 62500 / 78125)) =
      128 * y + 10000000 * (y * (2 ^ 62500 / 78125)) by ring]
    exact Nat.add_mul_mod_self_left _ _ _

theorem reduce (n : ℕ) (hn : 7 ≤ n) : 2 ^ n % 10000000 = 2 ^ (n % 62500 + 62500) % 10000000 := by
  have h1 := period 1 n hn
  have h2 := period (n / 62500) (n % 62500 + 62500) (by omega)
  rw [show n % 62500 + 62500 + 62500 * (n / 62500) = n + 62500 * 1 by omega] at h2
  rw [← h1, h2]

theorem digit_mod7 (x i : ℕ) (hi : i < 7) : x / 10 ^ i % 10 = x % 10000000 / 10 ^ i % 10 := by
  have hd : 10 ^ i * 10 ∣ 10000000 := by
    rw [← pow_succ, show (10000000 : ℕ) = 10 ^ 7 by norm_num]
    exact Nat.pow_dvd_pow 10 (by omega)
  rw [← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_div_self (x % 10000000),
    Nat.mod_mod_of_dvd x hd]

set_option maxRecDepth 100000 in
theorem chk : (([43,543,2543,3043,5043,5543,7543,8043,10043,10543,50,1050,1550,2550,3550,4050,5050,6050,6550,7550,8550,9050,10050,11050,11550,66,1066,2066,2566,3566,4566,5066,6066,7066,7566,8566,9566,10066,11066,12066,71,571,1071,2571,3071,3571,5071,5571,6071,7571,8071,8571,10071,10571,11071,590,1590,2090,3090,4090,4590,5590,6590,7090,8090,9090,9590,10590,11590,12090] : List ℕ).flatMap (fun c => (List.range 5).map (fun j => c + 12500 * j))).filter (fun c => (List.range 7).all (fun i => 2 ^ (c + 62500) % 10000000 / 10 ^ i % 10 % 2 != 1)) =
    [543,13043,25543,38043,50543,2543,15043,27543,40043,52543,3043,15543,28043,40543,53043,7543,20043,32543,45043,57543,8043,20543,33043,45543,58043,50,12550,25050,37550,50050,2550,15050,27550,40050,52550,5050,17550,30050,42550,55050,6550,19050,31550,44050,56550,8550,21050,33550,46050,58550,9050,21550,34050,46550,59050,11050,23550,36050,48550,61050,66,12566,25066,37566,50066,4566,17066,29566,42066,54566,6066,18566,31066,43566,56066,7066,19566,32066,44566,57066,8566,21066,33566,46066,58566] ++
    [10066,22566,35066,47566,60066,11066,23566,36066,48566,61066,71,12571,25071,37571,50071,1071,13571,26071,38571,51071,3071,15571,28071,40571,53071,5571,18071,30571,43071,55571,7571,20071,32571,45071,57571,8571,21071,33571,46071,58571,10571,23071,35571,48071,60571,590,13090,25590,38090,50590,3090,15590,28090,40590,53090,4590,17090,29590,42090,54590,6590,19090,31590,44090,56590,7090,19590,32090,44590,57090,9090,21590,34090,46590,59090,9590,22090,34590,47090,59590,11590,24090,36590,49090,61590] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a387907_R1_H1_R1.H2 := by
  intro h1 h2 n hn hL
  by_cases hz : ∃ i, i < 7 ∧ 2 ^ (n % 62500 + 62500) % 10000000 / 10 ^ i % 10 % 2 = 1
  · obtain ⟨i, hi, hz⟩ := hz
    apply OMA.R_oeis_a387907_R1.odd_digit i
    rw [digit_mod7 _ i hi, reduce n (by omega)]
    exact hz
  · have hmem : n % 62500 ∈ (([43,543,2543,3043,5043,5543,7543,8043,10043,10543,50,1050,1550,2550,3550,4050,5050,6050,6550,7550,8550,9050,10050,11050,11550,66,1066,2066,2566,3566,4566,5066,6066,7066,7566,8566,9566,10066,11066,12066,71,571,1071,2571,3071,3571,5071,5571,6071,7571,8071,8571,10071,10571,11071,590,1590,2090,3090,4090,4590,5590,6590,7090,8090,9090,9590,10590,11590,12090] : List ℕ).flatMap (fun c => (List.range 5).map (fun j => c + 12500 * j))).filter (fun c => (List.range 7).all (fun i => 2 ^ (c + 62500) % 10000000 / 10 ^ i % 10 % 2 != 1)) := by
      rw [List.mem_filter]
      refine ⟨List.mem_flatMap.2 ⟨n % 12500, hL, List.mem_map.2 ⟨n % 62500 / 12500, List.mem_range.2 (by omega), by omega⟩⟩, ?_⟩
      rw [List.all_eq_true]
      intro i hi
      rw [List.mem_range] at hi
      exact bne_iff_ne.mpr (fun h => hz ⟨i, hi, h⟩)
    rw [chk] at hmem
    simp only [List.mem_append] at hmem
    rcases hmem with m1 | m2
    · exact h1 n hn m1
    · exact h2 n hn m2

end OMA.R_oeis_a387907_R1_H1_R1_H2_R1
