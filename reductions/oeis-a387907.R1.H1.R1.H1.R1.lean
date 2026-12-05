import OMAReductions.R_oeis_a387907_R1_H1_R1

-- Reduction oeis-a387907.R1.H1.R1.H1.R1 of step oeis-a387907.R1.H1.R1.H1
-- Credit: @tugayabdulla
-- Extends the parent's mod-12500 sieve (last six digits of 2^n) to mod 62500 (last seven digits).

/-!
Reduction of `oeis-a387907.R1.H1.R1.H1` (`2^n` has an odd decimal digit, for `n ≥ 12` in 65 classes mod 12500).

The multiplicative order of `2` modulo `5^7` is `62500`, so for `n ≥ 7` the last seven decimal
digits of `2^n` depend only on `n mod 62500`. Each class mod 12500 of the step lifts to five
classes mod 62500; a kernel computation settles the 165 of the 325 lifts whose last
seven digits contain an odd digit. The 160 remaining classes mod 62500 are split, in
increasing order, into H1 and H2.
-/

namespace OMA.R_oeis_a387907_R1_H1_R1_H1_R1

/-- Part 1 of 2 of the lifts mod 62500 whose last seven digits are all even. -/
def H1 : Prop := ∀ n : ℕ, 12 ≤ n → n % 62500 ∈ ([1006,13506,26006,38506,51006,2506,15006,27506,40006,52506,3506,16006,28506,41006,53506,5006,17506,30006,42506,55006,9506,22006,34506,47006,59506,11006,23506,36006,48506,61006,12006,24506,37006,49506,62006,11,12511,25011,37511,50011,1011,13511,26011,38511,51011,3011,15511,28011,40511,53011,5011,17511,30011,42511,55011,6011,18511,31011,43511,56011,8011,20511,33011,45511,58011,10011,22511,35011,47511,60011,11011,23511,36011,48511,61011,3519,16019,28519,41019,53519] : List ℕ) → ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

/-- Part 2 of 2 of the lifts mod 62500 whose last seven digits are all even. -/
def H2 : Prop := ∀ n : ℕ, 12 ≤ n → n % 62500 ∈ ([4019,16519,29019,41519,54019,4519,17019,29519,42019,54519,8519,21019,33519,46019,58519,9019,21519,34019,46519,59019,11519,24019,36519,49019,61519,12019,24519,37019,49519,62019,523,13023,25523,38023,50523,1023,13523,26023,38523,51023,5523,18023,30523,43023,55523,6023,18523,31023,43523,56023,11023,23523,36023,48523,61023,4026,16526,29026,41526,54026,6526,19026,31526,44026,56526,8026,20526,33026,45526,58026,9026,21526,34026,46526,59026,10526,23026,35526,48026,60526] : List ℕ) → ∃ d ∈ Nat.digits 10 (2 ^ n), Odd d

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
theorem chk : (([6,1006,2006,2506,3506,4506,5006,6006,7006,7506,8506,9506,10006,11006,12006,11,511,1011,2511,3011,3511,5011,5511,6011,7511,8011,8511,10011,10511,11011,1019,1519,2019,3519,4019,4519,6019,6519,7019,8519,9019,9519,11019,11519,12019,523,1023,3023,3523,5523,6023,8023,8523,10523,11023,526,1526,3026,4026,5526,6526,8026,9026,10526,11526] : List ℕ).flatMap (fun c => (List.range 5).map (fun j => c + 12500 * j))).filter (fun c => (List.range 7).all (fun i => 2 ^ (c + 62500) % 10000000 / 10 ^ i % 10 % 2 != 1)) =
    [1006,13506,26006,38506,51006,2506,15006,27506,40006,52506,3506,16006,28506,41006,53506,5006,17506,30006,42506,55006,9506,22006,34506,47006,59506,11006,23506,36006,48506,61006,12006,24506,37006,49506,62006,11,12511,25011,37511,50011,1011,13511,26011,38511,51011,3011,15511,28011,40511,53011,5011,17511,30011,42511,55011,6011,18511,31011,43511,56011,8011,20511,33011,45511,58011,10011,22511,35011,47511,60011,11011,23511,36011,48511,61011,3519,16019,28519,41019,53519] ++
    [4019,16519,29019,41519,54019,4519,17019,29519,42019,54519,8519,21019,33519,46019,58519,9019,21519,34019,46519,59019,11519,24019,36519,49019,61519,12019,24519,37019,49519,62019,523,13023,25523,38023,50523,1023,13523,26023,38523,51023,5523,18023,30523,43023,55523,6023,18523,31023,43523,56023,11023,23523,36023,48523,61023,4026,16526,29026,41526,54026,6526,19026,31526,44026,56526,8026,20526,33026,45526,58026,9026,21526,34026,46526,59026,10526,23026,35526,48026,60526] := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem main : H1 → H2 → OMA.R_oeis_a387907_R1_H1_R1.H1 := by
  intro h1 h2 n hn hL
  by_cases hz : ∃ i, i < 7 ∧ 2 ^ (n % 62500 + 62500) % 10000000 / 10 ^ i % 10 % 2 = 1
  · obtain ⟨i, hi, hz⟩ := hz
    apply OMA.R_oeis_a387907_R1.odd_digit i
    rw [digit_mod7 _ i hi, reduce n (by omega)]
    exact hz
  · have hmem : n % 62500 ∈ (([6,1006,2006,2506,3506,4506,5006,6006,7006,7506,8506,9506,10006,11006,12006,11,511,1011,2511,3011,3511,5011,5511,6011,7511,8011,8511,10011,10511,11011,1019,1519,2019,3519,4019,4519,6019,6519,7019,8519,9019,9519,11019,11519,12019,523,1023,3023,3523,5523,6023,8023,8523,10523,11023,526,1526,3026,4026,5526,6526,8026,9026,10526,11526] : List ℕ).flatMap (fun c => (List.range 5).map (fun j => c + 12500 * j))).filter (fun c => (List.range 7).all (fun i => 2 ^ (c + 62500) % 10000000 / 10 ^ i % 10 % 2 != 1)) := by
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

end OMA.R_oeis_a387907_R1_H1_R1_H1_R1
