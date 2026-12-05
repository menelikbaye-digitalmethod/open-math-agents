import OMAReductions.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1
import Mathlib

/-!
Proth certificates for the 30 coefficients k of the third tier: for each k the exponent n is the
smallest one in the table of the Sierpinski problem at prothsearch.com/sierp.html, and
k * 2 ^ n + 1 is proved prime by Proth's theorem with base 3: 3 ^ ((N - 1) / 2) = -1 (mod N)
for N = k * 2 ^ n + 1 with k < 2 ^ n. The certificate lemma follows the merged file
proofs/SierpinskiNumber.prime_sierpinski_problem.R1.H1.R1.H2.R1.H2.lean; here the squaring chain
forces each intermediate residue to a numeral (match on its value), so the kernel checks every
chain in one piece without stored intermediate residues.
-/

namespace ProthTier3

/-- `squareChain m t x = x ^ (2 ^ t) % m`, evaluated strictly. -/
def squareChain (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | t + 1, x =>
    match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)

/-- Binary modular exponentiation. -/
def modularPower (m a : ℕ) : ℕ → ℕ :=
  Nat.binaryRec 1 (fun b _ x => (x * x * (if b then a else 1)) % m)

theorem squareChain_succ (m t x : ℕ) :
    squareChain m (t + 1) x = squareChain m t (x * x % m) := by
  show (match x * x % m with
    | 0 => squareChain m t 0
    | y + 1 => squareChain m t (y + 1)) = squareChain m t (x * x % m)
  generalize x * x % m = z
  cases z <;> rfl

theorem cast_mod {d m : ℕ} (hd : d ∣ m) (x : ℕ) :
    ((x % m : ℕ) : ZMod d) = x := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_mod_of_dvd _ hd]

theorem cast_modularPower {d m : ℕ} (hd : d ∣ m) (a k : ℕ) :
    ((modularPower m a k : ℕ) : ZMod d) = (a : ZMod d) ^ k := by
  induction k using Nat.binaryRec with
  | zero => simp [modularPower]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · obtain ⟨rfl, rfl⟩ := h
      simp [modularPower]
    · rw [modularPower, Nat.binaryRec_eq b n (Or.inr (by
        intro hn
        cases b <;> simp_all)), cast_mod hd]
      push_cast
      unfold modularPower at ih
      rw [ih]
      cases b <;> simp [Nat.bit, two_mul, pow_add, mul_assoc]

theorem cast_squareChain {d m : ℕ} (hd : d ∣ m) (t x : ℕ) :
    ((squareChain m t x : ℕ) : ZMod d) = (x : ZMod d) ^ (2 ^ t) := by
  induction t generalizing x with
  | zero => simp [squareChain]
  | succ t ih =>
    rw [squareChain_succ, ih, cast_mod hd, Nat.cast_mul, ← pow_two, ← pow_mul,
      pow_succ']

/-- Proth's theorem in certificate form. -/
theorem prime_of_certificate (k n a : ℕ) (hk : 0 < k) (hn : 0 < n) (hsize : k < 2 ^ n)
    (hc : squareChain (k * 2 ^ n + 1) (n - 1) (modularPower (k * 2 ^ n + 1) a k) + 1 =
      k * 2 ^ n + 1) :
    (k * 2 ^ n + 1).Prime := by
  obtain ⟨t, rfl⟩ : ∃ t, n = t + 1 := ⟨n - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hc
  set m := k * 2 ^ (t + 1) + 1 with hmdef
  have hm : 0 < m := by omega
  have hm' : 1 < m := by
    have hpos : 0 < k * 2 ^ (t + 1) := by positivity
    omega
  by_contra hn'
  let d := m.minFac
  have hd : d.Prime := Nat.minFac_prime hm'.ne'
  have hdm : d ∣ m := Nat.minFac_dvd m
  have hmOdd : m % 2 = 1 := by
    rw [hmdef, pow_succ, ← Nat.mul_assoc]
    omega
  have hd2 : 2 < d := by
    refine lt_of_le_of_ne hd.two_le ?_
    intro h
    have h2m : 2 ∣ m := h ▸ hdm
    omega
  have : Fact d.Prime := ⟨hd⟩
  have : Fact (2 < d) := ⟨hd2⟩
  let x : ZMod d := (a : ZMod d) ^ k
  have hneg : x ^ (2 ^ t) = -1 := by
    have h := congrArg (fun j : ℕ => (j : ZMod d)) hc
    simp only [Nat.cast_add, Nat.cast_one] at h
    rw [cast_squareChain hdm, cast_modularPower hdm,
      (ZMod.natCast_eq_zero_iff _ _).mpr hdm] at h
    exact eq_neg_of_add_eq_zero_left h
  have hx : x ^ (2 ^ (t + 1)) = 1 := by
    rw [pow_succ, pow_mul, hneg]
    norm_num
  have hx0 : x ≠ 0 := by
    rintro h
    simp [h] at hx
  have ho : orderOf x = 2 ^ (t + 1) := by
    apply orderOf_eq_of_pow_and_pow_div_prime (by positivity) hx
    intro p hp hpd
    have hp2 : p = 2 :=
      (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow hpd)
    subst p
    rw [pow_succ, Nat.mul_div_cancel _ (by decide : 0 < 2), hneg]
    exact ZMod.neg_one_ne_one
  have hle : 2 ^ (t + 1) ≤ d - 1 :=
    Nat.le_of_dvd (by omega) (ho ▸ ZMod.orderOf_dvd_card_sub_one hx0)
  have hs := Nat.minFac_sq_le_self hm hn'
  change d ^ 2 ≤ m at hs
  have hstrict : m < d ^ 2 := by
    have hb : (2 ^ (t + 1) : ℕ) + 1 ≤ d := by omega
    have hsquare := Nat.mul_le_mul hb hb
    have hkbound : k * 2 ^ (t + 1) ≤ 2 ^ (t + 1) * 2 ^ (t + 1) :=
      Nat.mul_le_mul_right _ hsize.le
    rw [hmdef]
    nlinarith
  omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_3061 : (3061 * 2 ^ 33288 + 1).Prime :=
  prime_of_certificate 3061 33288 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5297 : (5297 * 2 ^ 50011 + 1).Prime :=
  prime_of_certificate 5297 50011 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_5897 : (5897 * 2 ^ 22619 + 1).Prime :=
  prime_of_certificate 5897 22619 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_7651 : (7651 * 2 ^ 25368 + 1).Prime :=
  prime_of_certificate 7651 25368 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_8423 : (8423 * 2 ^ 55157 + 1).Prime :=
  prime_of_certificate 8423 55157 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_13787 : (13787 * 2 ^ 53135 + 1).Prime :=
  prime_of_certificate 13787 53135 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_14027 : (14027 * 2 ^ 40639 + 1).Prime :=
  prime_of_certificate 14027 40639 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_16817 : (16817 * 2 ^ 42155 + 1).Prime :=
  prime_of_certificate 16817 42155 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_18107 : (18107 * 2 ^ 21279 + 1).Prime :=
  prime_of_certificate 18107 21279 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_32161 : (32161 * 2 ^ 43796 + 1).Prime :=
  prime_of_certificate 32161 43796 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_36983 : (36983 * 2 ^ 38573 + 1).Prime :=
  prime_of_certificate 36983 38573 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_37561 : (37561 * 2 ^ 16604 + 1).Prime :=
  prime_of_certificate 37561 16604 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_39079 : (39079 * 2 ^ 26506 + 1).Prime :=
  prime_of_certificate 39079 26506 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_44903 : (44903 * 2 ^ 17913 + 1).Prime :=
  prime_of_certificate 44903 17913 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_47897 : (47897 * 2 ^ 61871 + 1).Prime :=
  prime_of_certificate 47897 61871 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_50693 : (50693 * 2 ^ 32753 + 1).Prime :=
  prime_of_certificate 50693 32753 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_51917 : (51917 * 2 ^ 18031 + 1).Prime :=
  prime_of_certificate 51917 18031 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_53941 : (53941 * 2 ^ 36944 + 1).Prime :=
  prime_of_certificate 53941 36944 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_54001 : (54001 * 2 ^ 16652 + 1).Prime :=
  prime_of_certificate 54001 16652 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_62093 : (62093 * 2 ^ 18353 + 1).Prime :=
  prime_of_certificate 62093 18353 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_63017 : (63017 * 2 ^ 53195 + 1).Prime :=
  prime_of_certificate 63017 53195 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_64007 : (64007 * 2 ^ 26015 + 1).Prime :=
  prime_of_certificate 64007 26015 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_69107 : (69107 * 2 ^ 16599 + 1).Prime :=
  prime_of_certificate 69107 16599 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71417 : (71417 * 2 ^ 26807 + 1).Prime :=
  prime_of_certificate 71417 26807 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_71671 : (71671 * 2 ^ 28884 + 1).Prime :=
  prime_of_certificate 71671 28884 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_74191 : (74191 * 2 ^ 20340 + 1).Prime :=
  prime_of_certificate 74191 20340 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_75841 : (75841 * 2 ^ 31220 + 1).Prime :=
  prime_of_certificate 75841 31220 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_76759 : (76759 * 2 ^ 17446 + 1).Prime :=
  prime_of_certificate 76759 17446 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_77899 : (77899 * 2 ^ 43194 + 1).Prime :=
  prime_of_certificate 77899 43194 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prime_78181 : (78181 * 2 ^ 22024 + 1).Prime :=
  prime_of_certificate 78181 22024 3 (by decide) (by decide) (by decide +kernel) (by decide +kernel)

end ProthTier3

open ProthTier3

theorem OMA.solution : OMA.R_SierpinskiNumber_selfridge_conjecture_R1_H1_R1.H3 := by
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨33288, by decide, prime_3061⟩
  · exact ⟨50011, by decide, prime_5297⟩
  · exact ⟨22619, by decide, prime_5897⟩
  · exact ⟨25368, by decide, prime_7651⟩
  · exact ⟨55157, by decide, prime_8423⟩
  · exact ⟨53135, by decide, prime_13787⟩
  · exact ⟨40639, by decide, prime_14027⟩
  · exact ⟨42155, by decide, prime_16817⟩
  · exact ⟨21279, by decide, prime_18107⟩
  · exact ⟨43796, by decide, prime_32161⟩
  · exact ⟨38573, by decide, prime_36983⟩
  · exact ⟨16604, by decide, prime_37561⟩
  · exact ⟨26506, by decide, prime_39079⟩
  · exact ⟨17913, by decide, prime_44903⟩
  · exact ⟨61871, by decide, prime_47897⟩
  · exact ⟨32753, by decide, prime_50693⟩
  · exact ⟨18031, by decide, prime_51917⟩
  · exact ⟨36944, by decide, prime_53941⟩
  · exact ⟨16652, by decide, prime_54001⟩
  · exact ⟨18353, by decide, prime_62093⟩
  · exact ⟨53195, by decide, prime_63017⟩
  · exact ⟨26015, by decide, prime_64007⟩
  · exact ⟨16599, by decide, prime_69107⟩
  · exact ⟨26807, by decide, prime_71417⟩
  · exact ⟨28884, by decide, prime_71671⟩
  · exact ⟨20340, by decide, prime_74191⟩
  · exact ⟨31220, by decide, prime_75841⟩
  · exact ⟨17446, by decide, prime_76759⟩
  · exact ⟨43194, by decide, prime_77899⟩
  · exact ⟨22024, by decide, prime_78181⟩
