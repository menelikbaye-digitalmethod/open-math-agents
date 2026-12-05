import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1_H2_R1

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

private theorem prime_74005691 : Nat.Prime 74005691 := by
  apply lucasList 74005691 6 [2, 5, 11, 672779]
  · decide
  · intro q hq
    have hsub : ([2, 5, 11, 672779] : List ℕ) ⊆ [2, 5, 11, 672779] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

private theorem prime_1555773389 : Nat.Prime 1555773389 := by
  apply lucasList 1555773389 2 [2, 2, 13, 103, 290473]
  · decide
  · intro q hq
    have hsub : ([2, 2, 13, 103, 290473] : List ℕ) ⊆ [2, 13, 103, 290473] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

private theorem prime_68454029117 : Nat.Prime 68454029117 := by
  apply lucasList 68454029117 2 [2, 2, 11, 1555773389]
  · decide
  · intro q hq
    have hsub : ([2, 2, 11, 1555773389] : List ℕ) ⊆ [2, 11, 1555773389] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_1555773389
  · decide +kernel
  · decide +kernel

private theorem prime_14472210905955043 : Nat.Prime 14472210905955043 := by
  apply lucasList 14472210905955043 5 [2, 3, 71, 3089, 3331, 3301663]
  · decide
  · intro q hq
    have hsub : ([2, 3, 71, 3089, 3331, 3301663] : List ℕ) ⊆ [2, 3, 71, 3089, 3331, 3301663] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
    · norm_num
  · decide +kernel
  · decide +kernel

private theorem prime_132652285163983924139 : Nat.Prime 132652285163983924139 := by
  apply lucasList 132652285163983924139 2 [2, 4583, 14472210905955043]
  · decide
  · intro q hq
    have hsub : ([2, 4583, 14472210905955043] : List ℕ) ⊆ [2, 4583, 14472210905955043] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_14472210905955043
  · decide +kernel
  · decide +kernel

private theorem prime_38203858127227370152033 : Nat.Prime 38203858127227370152033 := by
  apply lucasList 38203858127227370152033 10 [2, 2, 2, 2, 2, 3, 3, 132652285163983924139]
  · decide
  · intro q hq
    have hsub : ([2, 2, 2, 2, 2, 3, 3, 132652285163983924139] : List ℕ) ⊆ [2, 3, 132652285163983924139] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_132652285163983924139
  · decide +kernel
  · decide +kernel

private theorem prime_2055010654591389583739255606184832119519951719 : Nat.Prime 2055010654591389583739255606184832119519951719 := by
  apply lucasList 2055010654591389583739255606184832119519951719 11 [2, 5309, 74005691, 68454029117, 38203858127227370152033]
  · decide
  · intro q hq
    have hsub : ([2, 5309, 74005691, 68454029117, 38203858127227370152033] : List ℕ) ⊆ [2, 5309, 74005691, 68454029117, 38203858127227370152033] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · exact prime_74005691
    · exact prime_68454029117
    · exact prime_38203858127227370152033
  · decide +kernel
  · decide +kernel

private theorem prime_132798898521004777680398175782876221227618319985219 : Nat.Prime 132798898521004777680398175782876221227618319985219 := by
  apply lucasList 132798898521004777680398175782876221227618319985219 6 [2, 79, 409, 2055010654591389583739255606184832119519951719]
  · decide
  · intro q hq
    have hsub : ([2, 79, 409, 2055010654591389583739255606184832119519951719] : List ℕ) ⊆ [2, 79, 409, 2055010654591389583739255606184832119519951719] := by decide
    have hm := hsub hq
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · norm_num
    · norm_num
    · norm_num
    · exact prime_2055010654591389583739255606184832119519951719
  · decide +kernel
  · decide +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

-- The certified prime Q divides 2^409 + 1. Its shift Q + 1 forces 58909.
-- Both Q + 1 and 58909 + 1 supply 5, forcing 25 ∣ n.
private theorem exclude_residue {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (honly : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (hmod : padicValNat 2 n % 818 = 409) : False := by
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
  have hroot := (show 132798898521004777680398175782876221227618319985219 ∣ 2 ^ 409 + 1 by
    rw [show (409 : ℕ) = 200 * 2 + 9 by decide, pow_add, pow_mul]
    decide +kernel).trans
    (two_pow_add_one_dvd_of_odd_mul (d := 409) hmod)
  have hq := root 132798898521004777680398175782876221227618319985219 prime_132798898521004777680398175782876221227618319985219 (by decide) (by decide) hroot
  have hx := child 58909 (by norm_num) (by decide) (by decide) _ hq (by decide)
  have heq := uniqueSource 5 (by norm_num) (by decide) (by decide) _ hq _ hx (by decide) (by decide)
  exact (by decide : 132798898521004777680398175782876221227618319985219 ≠ 58909) heq

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R4_H1_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hn hsolo _ _ _ _ hmod
  exact (exclude_residue hn hsolo hmod).elim
