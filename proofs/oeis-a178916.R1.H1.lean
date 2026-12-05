import OMAReductions.R_oeis_a178916_R1

open OMA.S_oeis_a178916

-- Lucas primality certificates. The list checker follows the implementation
-- in the merged OeisA245211 reduction-step proof.
private def powMod (a m : ℕ) : ℕ → ℕ :=
  Nat.binaryRec (1 % m) fun b _ r =>
    let square := r * r % m
    if b then square * a % m else square

private theorem powMod_eq (a m e : ℕ) : powMod a m e = a ^ e % m := by
  induction e using Nat.binaryRec' with
  | zero => simp [powMod]
  | bit b n hb ih =>
    unfold powMod at ih ⊢
    rw [Nat.binaryRec_eq b n (Or.inr hb), ih]
    cases b
    · simp only [Nat.bit_false, Bool.false_eq_true, if_false]
      rw [Nat.mul_comm 2 n, pow_mul, pow_two]
      exact (Nat.mul_mod _ _ _).symm
    · simp only [Nat.bit_true, if_true]
      rw [Nat.mul_comm 2 n, pow_succ, pow_mul, pow_two]
      rw [← Nat.mul_mod (a ^ n) (a ^ n) m, Nat.mod_mul_mod]

private theorem powMod_eq_one_iff {a m e : ℕ} (hm : 1 < m) :
    powMod a m e = 1 ↔ (a : ZMod m) ^ e = 1 := by
  rw [powMod_eq, ← Nat.cast_pow]
  simpa only [Nat.cast_one, Nat.mod_eq_of_lt hm] using
    (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 m).symm

private structure Certificate where
  prime : ℕ
  generator : ℕ
  factors : List ℕ

private def check (c : Certificate) (verified : List ℕ) : Bool :=
  decide (1 < c.prime) && decide (c.factors.prod = c.prime - 1) &&
    (c.factors.all (fun q => verified.contains q)) &&
    decide (powMod c.generator c.prime (c.prime - 1) = 1) &&
    c.factors.all (fun q => decide (powMod c.generator c.prime ((c.prime - 1) / q) ≠ 1))

private theorem check_sound {verified : List ℕ} (hv : ∀ p ∈ verified, Nat.Prime p)
    {c : Certificate} (h : check c verified = true) : c.prime.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.contains_eq_mem] at h
  obtain ⟨⟨⟨⟨hp, hprod⟩, hknown⟩, hg⟩, horder⟩ := h
  apply lucas_primality c.prime (c.generator : ZMod c.prime) ((powMod_eq_one_iff hp).mp hg)
  intro q hq hd
  rw [← hprod] at hd
  have hqmem := mem_list_primes_of_dvd_prod hq.prime
    (fun r hr => (hv r (hknown r hr)).prime) hd
  exact fun heq => horder q hqmem ((powMod_eq_one_iff hp).mpr heq)

private def checkAll : List Certificate → List ℕ → Bool
  | [], _ => true
  | c :: cs, verified => check c verified && checkAll cs (c.prime :: verified)

private theorem checkAll_sound (cs : List Certificate) (verified : List ℕ)
    (hv : ∀ p ∈ verified, Nat.Prime p) (h : checkAll cs verified = true) :
    ∀ p ∈ cs.map Certificate.prime, Nat.Prime p := by
  induction cs generalizing verified with
  | nil => simp
  | cons c cs ih =>
    change (check c verified && checkAll cs (c.prime :: verified)) = true at h
    rw [Bool.and_eq_true] at h
    obtain ⟨hc, hs⟩ := h
    have hp := check_sound hv hc
    intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact hp
    · refine ih (c.prime :: verified) (fun r hr => ?_) hs p hmem
      rcases List.mem_cons.mp hr with rfl | hr
      · exact hp
      · exact hv r hr

private def known_0 : List ℕ := []
private theorem known_0_sound : ∀ q ∈ known_0, Nat.Prime q := by simp [known_0]

private def group_1 : List Certificate := [
  ⟨2, 1, []⟩,
  ⟨3, 2, [2]⟩,
  ⟨5, 2, [2, 2]⟩,
  ⟨7, 3, [2, 3]⟩,
  ⟨11, 2, [2, 5]⟩,
  ⟨13, 2, [2, 2, 3]⟩,
  ⟨17, 3, [2, 2, 2, 2]⟩,
  ⟨19, 2, [2, 3, 3]⟩,
  ⟨23, 5, [2, 11]⟩,
  ⟨29, 2, [2, 2, 7]⟩]
private def known_1 := group_1.map Certificate.prime ++ known_0

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_1_checked : checkAll group_1 known_0 = true := by decide +kernel

private theorem known_1_sound : ∀ q ∈ known_1, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_0_sound group_1_checked q h
  · exact known_0_sound q h

private def group_2 : List Certificate := [
  ⟨31, 3, [2, 3, 5]⟩,
  ⟨37, 2, [2, 2, 3, 3]⟩,
  ⟨41, 6, [2, 2, 2, 5]⟩,
  ⟨43, 3, [2, 3, 7]⟩,
  ⟨47, 5, [2, 23]⟩,
  ⟨53, 2, [2, 2, 13]⟩,
  ⟨59, 2, [2, 29]⟩,
  ⟨61, 2, [2, 2, 3, 5]⟩,
  ⟨67, 2, [2, 3, 11]⟩,
  ⟨71, 7, [2, 5, 7]⟩]
private def known_2 := group_2.map Certificate.prime ++ known_1

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_2_checked : checkAll group_2 known_1 = true := by decide +kernel

private theorem known_2_sound : ∀ q ∈ known_2, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_1_sound group_2_checked q h
  · exact known_1_sound q h

private def group_3 : List Certificate := [
  ⟨73, 5, [2, 2, 2, 3, 3]⟩,
  ⟨79, 3, [2, 3, 13]⟩,
  ⟨83, 2, [2, 41]⟩,
  ⟨89, 3, [2, 2, 2, 11]⟩,
  ⟨97, 5, [2, 2, 2, 2, 2, 3]⟩,
  ⟨101, 2, [2, 2, 5, 5]⟩,
  ⟨103, 5, [2, 3, 17]⟩,
  ⟨107, 2, [2, 53]⟩,
  ⟨113, 3, [2, 2, 2, 2, 7]⟩,
  ⟨127, 3, [2, 3, 3, 7]⟩]
private def known_3 := group_3.map Certificate.prime ++ known_2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_3_checked : checkAll group_3 known_2 = true := by decide +kernel

private theorem known_3_sound : ∀ q ∈ known_3, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_2_sound group_3_checked q h
  · exact known_2_sound q h

private def group_4 : List Certificate := [
  ⟨131, 2, [2, 5, 13]⟩,
  ⟨137, 3, [2, 2, 2, 17]⟩,
  ⟨149, 2, [2, 2, 37]⟩,
  ⟨157, 5, [2, 2, 3, 13]⟩,
  ⟨163, 2, [2, 3, 3, 3, 3]⟩,
  ⟨167, 5, [2, 83]⟩,
  ⟨173, 2, [2, 2, 43]⟩,
  ⟨179, 2, [2, 89]⟩,
  ⟨181, 2, [2, 2, 3, 3, 5]⟩,
  ⟨197, 2, [2, 2, 7, 7]⟩]
private def known_4 := group_4.map Certificate.prime ++ known_3

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_4_checked : checkAll group_4 known_3 = true := by decide +kernel

private theorem known_4_sound : ∀ q ∈ known_4, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_3_sound group_4_checked q h
  · exact known_3_sound q h

private def group_5 : List Certificate := [
  ⟨211, 2, [2, 3, 5, 7]⟩,
  ⟨233, 3, [2, 2, 2, 29]⟩,
  ⟨239, 7, [2, 7, 17]⟩,
  ⟨241, 7, [2, 2, 2, 2, 3, 5]⟩,
  ⟨251, 6, [2, 5, 5, 5]⟩,
  ⟨257, 3, [2, 2, 2, 2, 2, 2, 2, 2]⟩,
  ⟨269, 2, [2, 2, 67]⟩,
  ⟨271, 6, [2, 3, 3, 3, 5]⟩,
  ⟨277, 5, [2, 2, 3, 23]⟩,
  ⟨283, 3, [2, 3, 47]⟩]
private def known_5 := group_5.map Certificate.prime ++ known_4

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_5_checked : checkAll group_5 known_4 = true := by decide +kernel

private theorem known_5_sound : ∀ q ∈ known_5, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_4_sound group_5_checked q h
  · exact known_4_sound q h

private def group_6 : List Certificate := [
  ⟨293, 2, [2, 2, 73]⟩,
  ⟨317, 2, [2, 2, 79]⟩,
  ⟨331, 3, [2, 3, 5, 11]⟩,
  ⟨349, 2, [2, 2, 3, 29]⟩,
  ⟨367, 6, [2, 3, 61]⟩,
  ⟨397, 5, [2, 2, 3, 3, 11]⟩,
  ⟨431, 7, [2, 5, 43]⟩,
  ⟨433, 5, [2, 2, 2, 2, 3, 3, 3]⟩,
  ⟨457, 13, [2, 2, 2, 3, 19]⟩,
  ⟨467, 2, [2, 233]⟩]
private def known_6 := group_6.map Certificate.prime ++ known_5

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_6_checked : checkAll group_6 known_5 = true := by decide +kernel

private theorem known_6_sound : ∀ q ∈ known_6, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_5_sound group_6_checked q h
  · exact known_5_sound q h

private def group_7 : List Certificate := [
  ⟨479, 13, [2, 239]⟩,
  ⟨487, 3, [2, 3, 3, 3, 3, 3]⟩,
  ⟨571, 3, [2, 3, 5, 19]⟩,
  ⟨601, 7, [2, 2, 2, 3, 5, 5]⟩,
  ⟨613, 2, [2, 2, 3, 3, 17]⟩,
  ⟨643, 11, [2, 3, 107]⟩,
  ⟨653, 2, [2, 2, 163]⟩,
  ⟨683, 5, [2, 11, 31]⟩,
  ⟨727, 5, [2, 3, 11, 11]⟩,
  ⟨757, 2, [2, 2, 3, 3, 3, 7]⟩]
private def known_7 := group_7.map Certificate.prime ++ known_6

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_7_checked : checkAll group_7 known_6 = true := by decide +kernel

private theorem known_7_sound : ∀ q ∈ known_7, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_6_sound group_7_checked q h
  · exact known_6_sound q h

private def group_8 : List Certificate := [
  ⟨827, 2, [2, 7, 59]⟩,
  ⟨877, 2, [2, 2, 3, 73]⟩,
  ⟨881, 3, [2, 2, 2, 2, 5, 11]⟩,
  ⟨947, 2, [2, 11, 43]⟩,
  ⟨971, 6, [2, 5, 97]⟩,
  ⟨1009, 11, [2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨1021, 10, [2, 2, 3, 5, 17]⟩,
  ⟨1087, 3, [2, 3, 181]⟩,
  ⟨1433, 3, [2, 2, 2, 179]⟩,
  ⟨1447, 3, [2, 3, 241]⟩]
private def known_8 := group_8.map Certificate.prime ++ known_7

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_8_checked : checkAll group_8 known_7 = true := by decide +kernel

private theorem known_8_sound : ∀ q ∈ known_8, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_7_sound group_8_checked q h
  · exact known_7_sound q h

private def group_9 : List Certificate := [
  ⟨1559, 19, [2, 19, 41]⟩,
  ⟨1609, 7, [2, 2, 2, 3, 67]⟩,
  ⟨1613, 3, [2, 2, 13, 31]⟩,
  ⟨1667, 2, [2, 7, 7, 17]⟩,
  ⟨1699, 3, [2, 3, 283]⟩,
  ⟨1933, 5, [2, 2, 3, 7, 23]⟩,
  ⟨1973, 2, [2, 2, 17, 29]⟩,
  ⟨1979, 2, [2, 23, 43]⟩,
  ⟨2161, 23, [2, 2, 2, 2, 3, 3, 3, 5]⟩,
  ⟨2213, 2, [2, 2, 7, 79]⟩]
private def known_9 := group_9.map Certificate.prime ++ known_8

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_9_checked : checkAll group_9 known_8 = true := by decide +kernel

private theorem known_9_sound : ∀ q ∈ known_9, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_8_sound group_9_checked q h
  · exact known_8_sound q h

private def group_10 : List Certificate := [
  ⟨2647, 3, [2, 3, 3, 3, 7, 7]⟩,
  ⟨2887, 5, [2, 3, 13, 37]⟩,
  ⟨3049, 11, [2, 2, 2, 3, 127]⟩,
  ⟨3061, 6, [2, 2, 3, 3, 5, 17]⟩,
  ⟨3299, 2, [2, 17, 97]⟩,
  ⟨3391, 3, [2, 3, 5, 113]⟩,
  ⟨3607, 5, [2, 3, 601]⟩,
  ⟨3769, 7, [2, 2, 2, 3, 157]⟩,
  ⟨4327, 3, [2, 3, 7, 103]⟩,
  ⟨4337, 3, [2, 2, 2, 2, 271]⟩]
private def known_10 := group_10.map Certificate.prime ++ known_9

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_10_checked : checkAll group_10 known_9 = true := by decide +kernel

private theorem known_10_sound : ∀ q ∈ known_10, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_9_sound group_10_checked q h
  · exact known_9_sound q h

private def group_11 : List Certificate := [
  ⟨4349, 2, [2, 2, 1087]⟩,
  ⟨4447, 3, [2, 3, 3, 13, 19]⟩,
  ⟨4561, 11, [2, 2, 2, 2, 3, 5, 19]⟩,
  ⟨4789, 2, [2, 2, 3, 3, 7, 19]⟩,
  ⟨5051, 2, [2, 5, 5, 101]⟩,
  ⟨5281, 7, [2, 2, 2, 2, 2, 3, 5, 11]⟩,
  ⟨5503, 3, [2, 3, 7, 131]⟩,
  ⟨7489, 7, [2, 2, 2, 2, 2, 2, 3, 3, 13]⟩,
  ⟨7561, 13, [2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨7681, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 5]⟩]
private def known_11 := group_11.map Certificate.prime ++ known_10

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_11_checked : checkAll group_11 known_10 = true := by decide +kernel

private theorem known_11_sound : ∀ q ∈ known_11, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_10_sound group_11_checked q h
  · exact known_10_sound q h

private def group_12 : List Certificate := [
  ⟨10091, 2, [2, 5, 1009]⟩,
  ⟨12239, 13, [2, 29, 211]⟩,
  ⟨12473, 3, [2, 2, 2, 1559]⟩,
  ⟨12893, 3, [2, 2, 11, 293]⟩,
  ⟨14197, 11, [2, 2, 3, 7, 13, 13]⟩,
  ⟨14813, 2, [2, 2, 7, 23, 23]⟩,
  ⟨15121, 11, [2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨18149, 2, [2, 2, 13, 349]⟩,
  ⟨19157, 2, [2, 2, 4789]⟩,
  ⟨20161, 13, [2, 2, 2, 2, 2, 2, 3, 3, 5, 7]⟩]
private def known_12 := group_12.map Certificate.prime ++ known_11

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_12_checked : checkAll group_12 known_11 = true := by decide +kernel

private theorem known_12_sound : ∀ q ∈ known_12, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_11_sound group_12_checked q h
  · exact known_11_sound q h

private def group_13 : List Certificate := [
  ⟨22079, 7, [2, 7, 19, 83]⟩,
  ⟨25219, 2, [2, 3, 3, 3, 467]⟩,
  ⟨26489, 3, [2, 2, 2, 7, 11, 43]⟩,
  ⟨29131, 2, [2, 3, 5, 971]⟩,
  ⟨30241, 11, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨30491, 2, [2, 5, 3049]⟩,
  ⟨32257, 15, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 7]⟩,
  ⟨34057, 5, [2, 2, 2, 3, 3, 11, 43]⟩,
  ⟨34457, 3, [2, 2, 2, 59, 73]⟩,
  ⟨35281, 23, [2, 2, 2, 2, 3, 3, 5, 7, 7]⟩]
private def known_13 := group_13.map Certificate.prime ++ known_12

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_13_checked : checkAll group_13 known_12 = true := by decide +kernel

private theorem known_13_sound : ∀ q ∈ known_13, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_12_sound group_13_checked q h
  · exact known_12_sound q h

private def group_14 : List Certificate := [
  ⟨36299, 2, [2, 18149]⟩,
  ⟨40343, 5, [2, 23, 877]⟩,
  ⟨56509, 2, [2, 2, 3, 17, 277]⟩,
  ⟨67843, 14, [2, 3, 3, 3769]⟩,
  ⟨71153, 3, [2, 2, 2, 2, 4447]⟩,
  ⟨80651, 2, [2, 5, 5, 1613]⟩,
  ⟨91373, 3, [2, 2, 53, 431]⟩,
  ⟨102881, 3, [2, 2, 2, 2, 2, 5, 643]⟩,
  ⟨120977, 3, [2, 2, 2, 2, 7561]⟩,
  ⟨151201, 17, [2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7]⟩]
private def known_14 := group_14.map Certificate.prime ++ known_13

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_14_checked : checkAll group_14 known_13 = true := by decide +kernel

private theorem known_14_sound : ∀ q ∈ known_14, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_13_sound group_14_checked q h
  · exact known_13_sound q h

private def group_15 : List Certificate := [
  ⟨152767, 3, [2, 3, 3, 3, 3, 23, 41]⟩,
  ⟨159707, 2, [2, 47, 1699]⟩,
  ⟨161281, 23, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7]⟩,
  ⟨182747, 2, [2, 91373]⟩,
  ⟨201611, 2, [2, 5, 20161]⟩,
  ⟨205763, 2, [2, 102881]⟩,
  ⟨211681, 13, [2, 2, 2, 2, 2, 3, 3, 3, 5, 7, 7]⟩,
  ⟨241921, 17, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 7]⟩,
  ⟨259201, 14, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5]⟩,
  ⟨282241, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 5, 7, 7]⟩]
private def known_15 := group_15.map Certificate.prime ++ known_14

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_15_checked : checkAll group_15 known_14 = true := by decide +kernel

private theorem known_15_sound : ∀ q ∈ known_15, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_14_sound group_15_checked q h
  · exact known_14_sound q h

private def group_16 : List Certificate := [
  ⟨322571, 2, [2, 5, 32257]⟩,
  ⟨362897, 3, [2, 2, 2, 2, 37, 613]⟩,
  ⟨363541, 2, [2, 2, 3, 5, 73, 83]⟩,
  ⟨364687, 5, [2, 3, 7, 19, 457]⟩,
  ⟨373199, 7, [2, 7, 19, 23, 61]⟩,
  ⟨411527, 5, [2, 205763]⟩,
  ⟨541507, 5, [2, 3, 7, 12893]⟩,
  ⟨565603, 2, [2, 3, 107, 881]⟩,
  ⟨574687, 3, [2, 3, 3, 7, 4561]⟩,
  ⟨578827, 2, [2, 3, 3, 3, 3, 3, 3, 397]⟩]
private def known_16 := group_16.map Certificate.prime ++ known_15

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_16_checked : checkAll group_16 known_15 = true := by decide +kernel

private theorem known_16_sound : ∀ q ∈ known_16, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_15_sound group_16_checked q h
  · exact known_15_sound q h

private def group_17 : List Certificate := [
  ⟨595201, 7, [2, 2, 2, 2, 2, 2, 2, 2, 3, 5, 5, 31]⟩,
  ⟨629843, 5, [2, 41, 7681]⟩,
  ⟨725789, 2, [2, 2, 7, 7, 7, 23, 23]⟩,
  ⟨921157, 2, [2, 2, 3, 29, 2647]⟩,
  ⟨1088641, 17, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7]⟩,
  ⟨1147711, 13, [2, 3, 5, 67, 571]⟩,
  ⟨1280623, 11, [2, 3, 7, 30491]⟩,
  ⟨1451521, 13, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7]⟩,
  ⟨1814413, 2, [2, 2, 3, 151201]⟩,
  ⟨2177281, 13, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7]⟩]
private def known_17 := group_17.map Certificate.prime ++ known_16

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_17_checked : checkAll group_17 known_16 = true := by decide +kernel

private theorem known_17_sound : ∀ q ∈ known_17, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_16_sound group_17_checked q h
  · exact known_16_sound q h

private def group_18 : List Certificate := [
  ⟨2268001, 11, [2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 7]⟩,
  ⟨2540173, 2, [2, 2, 3, 211681]⟩,
  ⟨2575933, 2, [2, 2, 3, 97, 2213]⟩,
  ⟨2903041, 19, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 7]⟩,
  ⟨3265949, 2, [2, 2, 7, 7, 19, 877]⟩,
  ⟨3423751, 6, [2, 3, 5, 5, 5, 5, 11, 83]⟩,
  ⟨3628811, 2, [2, 5, 19, 71, 269]⟩,
  ⟨4494097, 7, [2, 2, 2, 2, 3, 3, 3, 101, 103]⟩,
  ⟨5238293, 2, [2, 2, 107, 12239]⟩,
  ⟨5656031, 17, [2, 5, 565603]⟩]
private def known_18 := group_18.map Certificate.prime ++ known_17

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_18_checked : checkAll group_18 known_17 = true := by decide +kernel

private theorem known_18_sound : ∀ q ∈ known_18, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_17_sound group_18_checked q h
  · exact known_17_sound q h

private def group_19 : List Certificate := [
  ⟨5702401, 7, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 11]⟩,
  ⟨6652801, 31, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨6944387, 7, [2, 19, 182747]⟩,
  ⟨7257629, 2, [2, 2, 7, 259201]⟩,
  ⟨7484401, 23, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨9211571, 2, [2, 5, 921157]⟩,
  ⟨10886401, 13, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7]⟩,
  ⟨14515213, 5, [2, 2, 3, 17, 71153]⟩,
  ⟨18144001, 13, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 7]⟩,
  ⟨20542507, 5, [2, 3, 3423751]⟩]
private def known_19 := group_19.map Certificate.prime ++ known_18

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_19_checked : checkAll group_19 known_18 = true := by decide +kernel

private theorem known_19_sound : ∀ q ∈ known_19, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_18_sound group_19_checked q h
  · exact known_18_sound q h

private def group_20 : List Certificate := [
  ⟨21772811, 2, [2, 5, 2177281]⟩,
  ⟨25401611, 2, [2, 5, 13, 37, 5281]⟩,
  ⟨29030401, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7]⟩,
  ⟨29937601, 13, [2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨32659201, 29, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7]⟩,
  ⟨36288017, 3, [2, 2, 2, 2, 2268001]⟩,
  ⟨39916801, 26, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨54418409, 3, [2, 2, 2, 11, 653, 947]⟩,
  ⟨79833613, 2, [2, 2, 3, 6652801]⟩,
  ⟨107775361, 13, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 7, 11]⟩]
private def known_20 := group_20.map Certificate.prime ++ known_19

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_20_checked : checkAll group_20 known_19 = true := by decide +kernel

private theorem known_20_sound : ∀ q ∈ known_20, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_19_sound group_20_checked q h
  · exact known_19_sound q h

private def group_21 : List Certificate := [
  ⟨119750417, 3, [2, 2, 2, 2, 7484401]⟩,
  ⟨134223697, 5, [2, 2, 2, 2, 3, 3, 3, 157, 1979]⟩,
  ⟨157475237, 2, [2, 2, 83, 331, 1433]⟩,
  ⟨159667229, 2, [2, 2, 7, 5702401]⟩,
  ⟨171072001, 37, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 11]⟩,
  ⟨199584001, 13, [2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 5, 7, 11]⟩,
  ⟨239500847, 5, [2, 13, 9211571]⟩,
  ⟨279417613, 5, [2, 2, 3, 43, 541507]⟩,
  ⟨319334401, 38, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨359251213, 2, [2, 2, 3, 29937601]⟩]
private def known_21 := group_21.map Certificate.prime ++ known_20

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_21_checked : checkAll group_21 known_20 = true := by decide +kernel

private theorem known_21_sound : ∀ q ∈ known_21, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_20_sound group_21_checked q h
  · exact known_20_sound q h

private def group_22 : List Certificate := [
  ⟨399168019, 10, [2, 3, 3, 61, 363541]⟩,
  ⟨439084817, 3, [2, 2, 2, 2, 1933, 14197]⟩,
  ⟨479001629, 2, [2, 2, 7, 19, 47, 19157]⟩,
  ⟨490159067, 2, [2, 4337, 56509]⟩,
  ⟨756823381, 6, [2, 2, 3, 5, 433, 29131]⟩,
  ⟨958003201, 19, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨1437004817, 3, [2, 2, 2, 2, 13, 37, 61, 3061]⟩,
  ⟨1538440433, 3, [2, 2, 2, 2, 17, 5656031]⟩,
  ⟨1916006459, 2, [2, 1667, 574687]⟩,
  ⟨2395008001, 34, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 5, 7, 11]⟩]
private def known_22 := group_22.map Certificate.prime ++ known_21

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_22_checked : checkAll group_22 known_21 = true := by decide +kernel

private theorem known_22_sound : ∀ q ∈ known_22, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_21_sound group_22_checked q h
  · exact known_21_sound q h

private def group_23 : List Certificate := [
  ⟨2490808321, 43, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 7, 11, 13]⟩,
  ⟨2874009601, 13, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨3113510401, 41, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨3353011229, 2, [2, 2, 7, 3299, 36299]⟩,
  ⟨3832012801, 34, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩,
  ⟨4311014441, 3, [2, 2, 2, 5, 107775361]⟩,
  ⟨4790016029, 2, [2, 2, 7, 171072001]⟩,
  ⟨4807626353, 3, [2, 2, 2, 2, 43, 103, 67843]⟩,
  ⟨5269017601, 29, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 11]⟩,
  ⟨5748019201, 13, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 11]⟩]
private def known_23 := group_23.map Certificate.prime ++ known_22

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_23_checked : checkAll group_23 known_22 = true := by decide +kernel

private theorem known_23_sound : ∀ q ∈ known_23, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_22_sound group_23_checked q h
  · exact known_22_sound q h

private def group_24 : List Certificate := [
  ⟨6227020867, 2, [2, 3, 11, 163, 578827]⟩,
  ⟨12454041629, 2, [2, 2, 7, 17, 89, 149, 1973]⟩,
  ⟨18681062401, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨24908083201, 19, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨27738547201, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 7, 13]⟩,
  ⟨31135104017, 3, [2, 2, 2, 2, 433, 4494097]⟩,
  ⟨31701196801, 11, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 13]⟩,
  ⟨32050842353, 3, [2, 2, 2, 2, 47, 1609, 26489]⟩,
  ⟨37362124801, 23, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨43589145617, 3, [2, 2, 2, 2, 167, 479, 34057]⟩]
private def known_24 := group_24.map Certificate.prime ++ known_23

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_24_checked : checkAll group_24 known_23 = true := by decide +kernel

private theorem known_24_sound : ∀ q ∈ known_24, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_23_sound group_24_checked q h
  · exact known_23_sound q h

private def group_25 : List Certificate := [
  ⟨49816166431, 6, [2, 3, 5, 317, 5238293]⟩,
  ⟨56043187201, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 7, 11, 13]⟩,
  ⟨62270208017, 3, [2, 2, 2, 2, 3391, 1147711]⟩,
  ⟨68497228823, 5, [2, 11, 3113510401]⟩,
  ⟨74724249631, 3, [2, 3, 5, 2490808321]⟩,
  ⟨80951270459, 2, [2, 19, 827, 2575933]⟩,
  ⟨87178291219, 2, [2, 3, 3, 89, 54418409]⟩,
  ⟨174356582419, 2, [2, 3, 3, 17, 131, 197, 22079]⟩,
  ⟨261534873617, 3, [2, 2, 2, 2, 683, 4349, 5503]⟩,
  ⟨348713164829, 3, [2, 2, 7, 53, 571, 411527]⟩]
private def known_25 := group_25.map Certificate.prime ++ known_24

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_25_checked : checkAll group_25 known_24 = true := by decide +kernel

private theorem known_25_sound : ∀ q ∈ known_25, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_24_sound group_25_checked q h
  · exact known_24_sound q h

private def group_26 : List Certificate := [
  ⟨408648240001, 29, [2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 5, 7, 7, 11, 13]⟩,
  ⟨435891456017, 3, [2, 2, 2, 2, 173, 157475237]⟩,
  ⟨523069747217, 3, [2, 2, 2, 2, 251, 349, 373199]⟩,
  ⟨610248038423, 5, [2, 11, 27738547201]⟩,
  ⟨697426329623, 5, [2, 11, 31701196801]⟩,
  ⟨784604620831, 3, [2, 3, 5, 17, 1538440433]⟩,
  ⟨871782912067, 12, [2, 3, 11, 643, 20542507]⟩,
  ⟨958961203351, 3, [2, 3, 5, 5, 17, 257, 757, 1933]⟩,
  ⟨1046139494419, 2, [2, 3, 3, 433, 134223697]⟩,
  ⟨1133317785601, 17, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 7, 7, 11, 13, 13]⟩]
private def known_26 := group_26.map Certificate.prime ++ known_25

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_26_checked : checkAll group_26 known_25 = true := by decide +kernel

private theorem known_26_sound : ∀ q ∈ known_26, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_25_sound group_26_checked q h
  · exact known_25_sound q h

private def group_27 : List Certificate := [
  ⟨1220496076831, 13, [2, 3, 5, 83, 490159067]⟩,
  ⟨1307674368043, 5, [2, 3, 7, 61, 14813, 34457]⟩,
  ⟨2615348736019, 2, [2, 3, 3, 127, 7489, 152767]⟩,
  ⟨3923023104041, 3, [2, 2, 2, 5, 29, 487, 6944387]⟩,
  ⟨5230697472053, 2, [2, 2, 13, 159707, 629843]⟩,
  ⟨6538371840017, 3, [2, 2, 2, 2, 408648240001]⟩,
  ⟨7846046208097, 7, [2, 2, 2, 2, 2, 3, 17, 4807626353]⟩,
  ⟨9153720576001, 29, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 7, 11, 13]⟩,
  ⟨10461394944001, 46, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 13]⟩,
  ⟨11769069312001, 19, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 13]⟩]
private def known_27 := group_27.map Certificate.prime ++ known_26

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_27_checked : checkAll group_27 known_26 = true := by decide +kernel

private theorem known_27_sound : ∀ q ∈ known_27, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_26_sound group_27_checked q h
  · exact known_26_sound q h

private def group_28 : List Certificate := [
  ⟨13076743680029, 2, [2, 2, 7, 1280623, 364687]⟩,
  ⟨14384418048001, 47, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 11, 13]⟩,
  ⟨15692092416001, 19, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 5, 5, 5, 7, 7, 11, 13]⟩,
  ⟨16999766784023, 5, [2, 11, 1021, 756823381]⟩,
  ⟨18307441152019, 2, [2, 3, 3, 137, 12473, 595201]⟩,
  ⟨19615115520037, 2, [2, 2, 3, 3, 17, 32050842353]⟩]
private def known_28 := group_28.map Certificate.prime ++ known_27

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
private theorem group_28_checked : checkAll group_28 known_27 = true := by decide +kernel

private theorem known_28_sound : ∀ q ∈ known_28, Nat.Prime q := by
  intro q hq
  rcases List.mem_append.mp hq with h | h
  · exact checkAll_sound _ _ known_27_sound group_28_checked q h
  · exact known_27_sound q h

private def gaps : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 65792
  | 3 => 16843008
  | 4 => 4312073472
  | 5 => 1129693906688
  | 6 => 1978051500377856
  | 7 => 72359964048034560
  | 8 => 202986535979028518656
  | 9 => 136968011791788855333120
  | 10 => 20556480542406553850678016
  | 11 => 5284276167696544772488233216
  | 12 => 79572900010417001692775128320
  | 13 => 1199125378365651014691988602438400
  | 14 => 160983037172652411412780351275340544
  | 15 => 49280556059347644124569804885896407808
  | _ => 0

private def logScale (n : ℕ) : ℕ := if 8 ≤ n then 4 else if 4 ≤ n then 2 else 1

private theorem scale_le (n : ℕ) (hn : 1 < n) :
    (logScale n : ℝ) ≤ 2 * Real.log n := by
  have htwo := Real.log_two_gt_d9
  unfold logScale
  split
  · rename_i h
    have hn' : ((2:ℝ)^3) ≤ n := by norm_num; exact_mod_cast h
    have he := Real.log_le_log (by norm_num : 0 < (2:ℝ)^3) hn'
    rw [Real.log_pow] at he
    norm_num at he ⊢
    linarith
  · split
    · rename_i h
      have hn' : ((2:ℝ)^2) ≤ n := by norm_num; exact_mod_cast h
      have he := Real.log_le_log (by norm_num : 0 < (2:ℝ)^2) hn'
      rw [Real.log_pow] at he
      norm_num at he ⊢
      linarith
    · have hn' : (2:ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
      have he := Real.log_le_log (by norm_num : (0:ℝ) < 2) hn'
      norm_num
      linarith

private def valid (n k d : ℕ) : Bool :=
  decide (0 < d ∧ 4 * d ≤ 3 * n * (logScale n)^2) &&
    known_28.contains (k * n.factorial + d)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem checked : ∀ i j : Fin 16, 1 < i.val → 1 ≤ j.val → j.val ≤ i.val →
    valid i.val j.val (gaps i.val / 256^j.val % 256) = true := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a178916_R1.H1 := by
  intro n hn ht k hk hkn
  let d := gaps n / 256^k % 256
  have hv : valid n k d = true :=
    checked ⟨n, by omega⟩ ⟨k, by omega⟩ hn hk hkn
  simp only [valid, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at hv
  obtain ⟨⟨hd, hb⟩, hp⟩ := hv
  refine ⟨k * n.factorial + d, known_28_sound _ hp, by omega, ?_⟩
  have hsq : (logScale n : ℝ)^2 ≤ (2 * Real.log n)^2 :=
    pow_le_pow_left₀ (by positivity) (scale_le n hn) 2
  have hr : (4:ℝ) * d ≤ 3 * n * (logScale n : ℝ)^2 := by exact_mod_cast hb
  have hmul := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 3 * (n:ℝ))
  push_cast
  nlinarith
