import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3

/-! Four incompatible residue classes for the exponent of two in a unitary perfect number. -/

namespace OMA.Erdos1052BundlePrimes

-- Repeated squaring keeps the intermediate arithmetic in the kernel small.
def residue (n a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | d + 1, e => (residue n a d (e / 2) ^ 2 * a ^ (e % 2)) % n

lemma residue_eq {n a : ℕ} (hn : 1 < n) (d e : ℕ) (he : e < 2 ^ d) :
    residue n a d e = a ^ e % n := by
  induction d generalizing e with
  | zero =>
    have : e = 0 := by simpa using he
    simp [this, residue, Nat.mod_eq_of_lt hn]
  | succ d ih =>
    have hh : e / 2 < 2 ^ d := by
      rw [pow_succ] at he
      omega
    have split : e / 2 * 2 + e % 2 = e := by omega
    rw [residue, ih _ hh, Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod,
      ← pow_mul, ← pow_add, split]

lemma certified (p a d : ℕ) (L : List ℕ) (hp : 1 < p) (hd : p ≤ 2 ^ d)
    (hprod : L.prod = p - 1) (hpr : ∀ q ∈ L, Nat.Prime q)
    (hfull : residue p a d (p - 1) = 1)
    (hpart : ∀ q ∈ L, residue p a d ((p - 1) / q) ≠ 1) : p.Prime := by
  have hlt : p - 1 < 2 ^ d := by omega
  have test (e : ℕ) (he : e < 2 ^ d) :
      (a : ZMod p) ^ e = 1 ↔ residue p a d e = 1 := by
    rw [residue_eq hp _ _ he, ← Nat.cast_pow, ← Nat.cast_one,
      ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hp]
  refine lucas_primality p (a : ZMod p) ((test _ hlt).mpr hfull) ?_
  intro q hq hdiv
  rw [← hprod] at hdiv
  obtain ⟨r, hr, hqr⟩ := (Prime.dvd_prod_iff hq.prime).mp hdiv
  have eq := (Nat.prime_dvd_prime_iff_eq hq (hpr _ hr)).mp hqr
  exact fun h => hpart q (eq ▸ hr) ((test _ (lt_of_le_of_lt (Nat.div_le_self ..) hlt)).mp h)

lemma prime1407323 : Nat.Prime 1407323 := by
  apply certified _ 5 21 [2, 7, 100523] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1593583 : Nat.Prime 1593583 := by
  apply certified _ 5 21 [2, 3, 47, 5651] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime16887877 : Nat.Prime 16887877 := by
  apply certified _ 5 25 [2, 2, 3, 1407323] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime1407323]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime21705241 : Nat.Prime 21705241 := by
  apply certified _ 7 25 [2, 2, 2, 3, 5, 191, 947] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime27855029 : Nat.Prime 27855029 := by
  apply certified _ 2 25 [2, 2, 991, 7027] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime34878073 : Nat.Prime 34878073 := by
  apply certified _ 5 26 [2, 2, 2, 3, 19, 76487] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime59005559 : Nat.Prime 59005559 := by
  apply certified _ 7 26 [2, 983, 30013] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime86574721 : Nat.Prime 86574721 := by
  apply certified _ 11 27 [2, 2, 2, 2, 2, 2, 2, 3, 5, 67, 673] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime589793557 : Nat.Prime 589793557 := by
  apply certified _ 5 30 [2, 2, 3, 11, 113, 39541] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1831882271 : Nat.Prime 1831882271 := by
  apply certified _ 7 31 [2, 5, 3119, 58733] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1854165013 : Nat.Prime 1854165013 := by
  apply certified _ 2 31 [2, 2, 3, 7, 281, 78553] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime47616096551 : Nat.Prime 47616096551 := by
  apply certified _ 7 36 [2, 5, 5, 11, 86574721] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime86574721]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime233128306493 : Nat.Prime 233128306493 := by
  apply certified _ 2 38 [2, 2, 19, 919, 1637, 2039] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime439827436787 : Nat.Prime 439827436787 := by
  apply certified _ 2 39 [2, 3727, 59005559] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime59005559]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime585916144109 : Nat.Prime 585916144109 := by
  apply certified _ 2 40 [2, 2, 79, 1854165013] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime1854165013]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1988170086631 : Nat.Prime 1988170086631 := by
  apply certified _ 6 41 [2, 3, 5, 7, 13, 457, 1593583] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime1593583]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime54660981897803 : Nat.Prime 54660981897803 := by
  apply certified _ 2 46 [2, 7, 140167, 27855029] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime27855029]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1958346987901459 : Nat.Prime 1958346987901459 := by
  apply certified _ 3 51 [2, 3, 7, 11, 7187, 589793557] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime589793557]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime6059942424051287 : Nat.Prime 6059942424051287 := by
  apply certified _ 5 53 [2, 83, 83, 439827436787] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime439827436787]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime2024020769633129857 : Nat.Prime 2024020769633129857 := by
  apply certified _ 5 61 [2, 2, 2, 2, 2, 2, 2, 3, 83, 157, 907, 20897, 21341] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime203948178144992163293 : Nat.Prime 203948178144992163293 := by
  apply certified _ 2 68 [2, 2, 107, 809, 16887877, 34878073] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime16887877, prime34878073]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime1245514201104379165363 : Nat.Prime 1245514201104379165363 := by
  apply certified _ 3 71 [2, 3, 3, 3, 3, 13, 157, 79111, 47616096551] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime47616096551]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime28446190055464352013730996921 : Nat.Prime 28446190055464352013730996921 := by
  apply certified _ 11 95 [2, 2, 2, 3, 3, 5, 7, 269, 8293, 21705241, 233128306493] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime21705241, prime233128306493]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime31942895365945771388863597711223 : Nat.Prime 31942895365945771388863597711223 := by
  apply certified _ 7 105 [2, 7, 1831882271, 1245514201104379165363] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime1831882271, prime1245514201104379165363]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime78628716829994155080184337578036547 : Nat.Prime 78628716829994155080184337578036547 := by
  apply certified _ 2 116 [2, 7, 47, 585916144109, 203948178144992163293] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime585916144109, prime203948178144992163293]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime31564691484812973455619452714322119681 : Nat.Prime 31564691484812973455619452714322119681 := by
  apply certified _ 31 125 [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 193, 31942895365945771388863597711223] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime31942895365945771388863597711223]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime991350861792566307250964128183884784577 : Nat.Prime 991350861792566307250964128183884784577 := by
  apply certified _ 3 130 [2, 2, 2, 2, 2, 2, 197, 78628716829994155080184337578036547] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime78628716829994155080184337578036547]
    norm_num
  · decide +kernel
  · decide +kernel

lemma prime3649242312614474433351969822813739057633 : Nat.Prime 3649242312614474433351969822813739057633 := by
  apply certified _ 5 132 [2, 2, 2, 2, 2, 3, 3, 223, 281, 1889, 54660981897803, 1958346987901459] (by decide) (by decide) (by decide)
  · simp only [List.forall_mem_cons, prime54660981897803, prime1958346987901459]
    norm_num
  · decide +kernel
  · decide +kernel

end OMA.Erdos1052BundlePrimes

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (kernel_balance_one facts prime_dvd_three_pow)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul)

namespace OMA.Erdos1052BundlePrimes

lemma exclude {m e k : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (balance : (2 ^ m + 1) * (1 + 3 ^ e) * ∏ p ∈ P, (p + 1) =
      2 ^ (m + 1) * 3 ^ e * ∏ p ∈ P, p)
    (hk : k ∈ ({193, 281, 197, 157} : Finset ℕ)) (hm : m % (16 * k) = 8 * k) : False := by
  obtain ⟨nextPrime, seedPrime, uniqueParent, avoidSeed, _, avoidSquare, _, _⟩ :=
    facts hP prime_dvd_three_pow balance
  have hbase : 2 ^ (8 * k) + 1 ∣ 2 ^ m + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    simpa only [← Nat.mul_assoc] using hm
  have seed {q : ℕ} (hprime : q.Prime) (hlt : 3 < q) (hd : q ∣ 2 ^ (8 * k) + 1) : q ∈ P :=
    seedPrime q hprime (by omega) (by simpa using (show q ≠ 3 by omega)) (hd.trans hbase)
  have step {p q : ℕ} (hp : p ∈ P) (hq : q.Prime) (hlt : 3 < q) (hd : q ∣ p + 1) : q ∈ P :=
    nextPrime q hq (by omega) (by simpa using (show q ≠ 3 by omega)) p hp hd
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · -- The two distinct parents of 7 would contribute two copies of 7.
    have hp := seed (q := 37057) (by norm_num) (by decide) (by decide +kernel)
    have hr := seed prime31564691484812973455619452714322119681 (by decide) (by decide +kernel)
    exact absurd (uniqueParent 7 (by decide) (by decide) (by decide) _ hp _ hr
      (by decide) (by decide)) (by decide)
  · -- The successor of 46643 is divisible by the square of 13.
    have hp := seed prime3649242312614474433351969822813739057633 (by decide) (by decide +kernel)
    have hr := step (q := 46643) hp (by norm_num) (by decide) (by decide)
    exact avoidSquare 13 (by decide) (by decide) (by decide) _ hr (by decide)
  · -- The chains from the large seed and from 257 both reach 11.
    have hp := seed prime991350861792566307250964128183884784577 (by decide) (by decide +kernel)
    have hr := step hp prime28446190055464352013730996921 (by decide) (by decide)
    have hs := seed (q := 257) (by norm_num) (by decide) (by decide +kernel)
    have ht := step (q := 43) hs (by norm_num) (by decide) (by decide)
    exact absurd (uniqueParent 11 (by decide) (by decide) (by decide) _ hr _ ht
      (by decide) (by decide)) (by decide)
  · -- Here 257 occurs in the binary factor and in the successor of 1988170086631.
    have hp := seed prime2024020769633129857 (by decide) (by decide +kernel)
    have hr := step hp prime6059942424051287 (by decide) (by decide)
    have hs := step hr prime1988170086631 (by decide) (by decide)
    have hd : 257 ∣ 2 ^ (8 * 157) + 1 := by decide +kernel
    exact avoidSeed 257 (by norm_num) (by decide) (by decide) (hd.trans hbase) _ hs (by decide)

end OMA.Erdos1052BundlePrimes

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R2_H4_R3.H3 := by
  refine ⟨0, ?_⟩
  rintro n hn hrep ⟨k, hk, hm⟩
  have hn0 := hn.2.ne'
  have hs : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hpos := hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hsmall : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hrep p).mp ⟨hprime, hp2, (hprime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3sq := ((hrep 3).mpr rfl).2.2
  have h3 : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, dvd_trans (by decide : 3 ∣ 3 ^ 2) h3sq, hn0⟩
  obtain ⟨hP, balance⟩ := kernel_balance_one hn h3 (by decide) hs
  rw [Nat.factorization_def n Nat.prime_two] at balance
  exact (OMA.Erdos1052BundlePrimes.exclude hP balance hk hm).elim
