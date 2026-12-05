import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1

-- Binary exponentiation lets the kernel verify each Lucas witness directly.
private theorem binary_power {m : ℕ} (a : ZMod m) (e : ℕ) :
    npowBinRec e a = a ^ e := by
  induction e with
  | zero => rw [npowBinRec_zero, pow_zero]
  | succ e ih => rw [npowBinRec_succ, ih, pow_succ]

private theorem lucasList (p a : ℕ) (fs : List ℕ) (prod : p - 1 = fs.prod)
    (primes : ∀ q ∈ fs, Nat.Prime q)
    (full : npowBinRec (p - 1) (a : ZMod p) = 1)
    (partialPowers : fs.all (fun q => decide (npowBinRec ((p - 1) / q) (a : ZMod p) ≠ 1)) = true) :
    Nat.Prime p := by
  apply lucas_primality p (a : ZMod p) (by simpa only [binary_power] using full)
  intro q hq hd
  rw [prod] at hd
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hq (primes r hr)).mp hqr
  rw [← binary_power]
  exact of_decide_eq_true ((List.all_eq_true.mp partialPowers) _ hr)

private theorem prime_212292779 : Nat.Prime 212292779 := by
  apply lucasList 212292779 2 [2, 947, 112087]
  · decide
  · intro q hq
    have hsub : ([2, 947, 112087] : List ℕ) ⊆ [2, 947, 112087] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

private theorem prime_137130883 : Nat.Prime 137130883 := by
  apply lucasList 137130883 2 [2, 3, 7, 3265021]
  · decide
  · intro q hq
    have hsub : ([2, 3, 7, 3265021] : List ℕ) ⊆ [2, 3, 7, 3265021] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

private theorem prime_3291141193 : Nat.Prime 3291141193 := by
  apply lucasList 3291141193 5 [2, 2, 2, 3, 137130883]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 3, 137130883] : List ℕ) ⊆ [2, 3, 137130883] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_137130883
  · decide +kernel
  · decide +kernel

private theorem prime_13164564773 : Nat.Prime 13164564773 := by
  apply lucasList 13164564773 2 [2, 2, 3291141193]
  · decide
  · intro q hq
    have hsub : ([2, 2, 3291141193] : List ℕ) ⊆ [2, 3291141193] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl
    · norm_num
    · exact prime_3291141193
  · decide +kernel
  · decide +kernel

private theorem prime_77764617112817456421627629713 : Nat.Prime 77764617112817456421627629713 := by
  apply lucasList 77764617112817456421627629713 5 [2, 2, 2, 2, 3, 11, 139, 379133, 212292779, 13164564773]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 3, 11, 139, 379133, 212292779, 13164564773] : List ℕ) ⊆ [2, 3, 11, 139, 379133, 212292779, 13164564773] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · exact prime_212292779
    · exact prime_13164564773
  · decide +kernel
  · decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The certified prime Q divides 2^556 + 1. Its shift Q + 1 forces 80651,
-- and 80651 + 1 forces 13. Both Q + 1 and 13 + 1 supply 7, forcing 49 ∣ n.
private theorem exclude_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 1112 = 556) : False := by
  have hn0 := hn.2.ne'
  have h3sq := ((honly 3).mpr rfl).2.2
  have h3mem := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 2) h3sq, hn0⟩
  have simple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hp := Nat.prime_of_mem_primeFactors hr
    have hpos := hp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have hlt : ¬ 2 ≤ n.factorization r := fun hle =>
      hr3 ((honly r).mp ⟨hp, hr2, (hp.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  obtain ⟨hP, hbalance⟩ := kernel_balance_one hn h3mem (by decide) simple
  obtain ⟨child, root, uniqueSource, _⟩ :=
    facts hP (prime_dvd_prime_pow (e := n.factorization 3) Nat.prime_three) hbalance
  rw [← Nat.factorization_def n Nat.prime_two] at hmod
  have hroot := (show 77764617112817456421627629713 ∣ 2 ^ 556 + 1 by
    rw [show (556 : ℕ) = 200 * 2 + 156 by decide, pow_add, pow_mul]
    decide +kernel).trans
    (two_pow_add_one_dvd_of_odd_mul (d := 556) hmod)
  have hq := root 77764617112817456421627629713 prime_77764617112817456421627629713 (by decide) (by decide) hroot
  have hx := child 80651 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have hy := child 13 (by norm_num) (by decide) (by decide) _ hx (by decide)
  have heq := uniqueSource 7 (by norm_num) (by decide) (by decide) _ hq _ hy (by decide) (by decide)
  exact (by decide : 77764617112817456421627629713 ≠ 13) heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R2_H3_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hsolo _ _ _ _ hmod
  exact (exclude_residue hn hsolo hmod).elim
