import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2

-- Credit: @CodeWhale44 (Jared Whalen, research direction). AI-assisted proof by Codex.
-- Uses the unitary product and odd-multiple lemmas of the original reductions and the
-- repeated-17 branch of @DPS0340. Prior dyadic exclusions through level 7 and the
-- 17-adic supply count were reported in desk note 220004. FactorDB supplied large
-- numerical factors; the proof verifies the required modular identities itself.
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (exists_prime_mod3)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (prod_eq_two_mul one_add_pow_dvd_of_odd_mul)

def H1 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    ((∃ u : ℕ, n.factorization 17 = 512 * u ∧ u % 2 = 1 ∧
        ∀ d ∈ ({11, 13, 29, 37, 43, 79, 83} : Finset ℕ), ¬ d ∣ u) ∨
      (∃ u : ℕ, n.factorization 17 = 1024 * u ∧ u % 2 = 1 ∧
        ∀ d ∈ ({3, 5, 7, 17, 29, 37, 41, 59} : Finset ℕ), ¬ d ∣ u)) →
    padicValNat 2 n ≤ A

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 17) →
    4 ∣ n.factorization 17 → padicValNat 2 n % 8 = 4 → ¬ 5 ∣ n →
    (∀ p ∈ ({3, 7, 11, 13, 31, 43, 61} : Finset ℕ), p ∣ n) →
    32768 ∣ n.factorization 17 →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 17 ^ n.factorization 17 → p % 196608 = 1) →
    padicValNat 2 n ≤ A

theorem source_dvd {n b p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hb : b ∈ n.primeFactors) (hp : p.Prime) (hp2 : p ≠ 2)
    (h : p ∣ 1 + b ^ n.factorization b) : p ∣ n := by
  have hd := h.trans (Finset.dvd_prod_of_mem (fun q => 1 + q ^ n.factorization q) hb)
  rw [prod_eq_two_mul hn] at hd
  exact (hp.dvd_mul.mp hd).resolve_left (fun h2 => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2))

private theorem simple {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17)
    (hp : p.Prime) (h2 : p ≠ 2) (hz : p ≠ 17) (hd : p ∣ n) : n.factorization p = 1 := by
  have one := (hp.pow_dvd_iff_le_factorization (k := 1) hn.2.ne').mp (by simpa using hd)
  have hlt : ¬ 2 ≤ n.factorization p := fun h => hz ((hu p).mp ⟨hp,h2,(hp.pow_dvd_iff_le_factorization hn.2.ne').mpr h⟩)
  omega

private theorem collision {n c p q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hu : ∀ r, r.Prime ∧ r ≠ 2 ∧ r ^ 2 ∣ n ↔ r = 17)
    (hc : c.Prime) (hc2 : c ≠ 2) (hcz : c ≠ 17)
    (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors) (hne : p ≠ q)
    (h1 : c ∣ 1 + p ^ n.factorization p) (h2 : c ∣ 1 + q ^ n.factorization q) : False := by
  let f := fun r : ℕ => 1 + r ^ n.factorization r
  have hq' := Finset.mem_erase.mpr ⟨Ne.symm hne, hq⟩
  have hd := Nat.mul_dvd_mul h1 (h2.trans (Finset.dvd_prod_of_mem f hq'))
  change c * c ∣ f p * ∏ r ∈ n.primeFactors.erase p, f r at hd
  rw [Finset.mul_prod_erase _ _ hp] at hd
  change c * c ∣ ∏ r ∈ n.primeFactors, (1 + r ^ n.factorization r) at hd
  rw [prod_eq_two_mul hn] at hd
  have hcop : Nat.Coprime c 2 := (hc.coprime_iff_not_dvd).mpr (fun h => hc2 ((Nat.prime_dvd_prime_iff_eq hc Nat.prime_two).mp h))
  exact hcz ((hu c).mp ⟨hc,hc2,(hcop.pow_left 2).dvd_of_dvd_mul_left (by simpa [pow_two] using hd)⟩)

private theorem deep_order {p e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (he : 32768 ∣ e) (hd : p ∣ 1 + 17 ^ e) : 65536 ∣ p-1 := by
  obtain ⟨t,rfl⟩ := he
  let : Fact p.Prime := ⟨hp⟩
  let x := (17 : ZMod p) ^ t
  have hh := (ZMod.natCast_eq_zero_iff ..).mpr hd
  push_cast at hh
  have minus : x ^ (2 ^ 15 : ℕ) = -1 := by
    change ((17 : ZMod p) ^ t) ^ 32768 = -1
    rw [← pow_mul, Nat.mul_comm t]
    linear_combination hh
  have negne : (-1 : ZMod p) ≠ 1 := by
    intro hh'
    have zz : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -hh'
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp zz))
  have top : x ^ (2 ^ (15+1) : ℕ) = 1 := by rw [pow_succ 2 15, pow_mul, minus]; norm_num
  have eq := orderOf_eq_prime_pow (p := 2) (n := 15) (by rwa [minus]) top
  have nz : x ≠ 0 := by
    intro hx
    rw [hx, zero_pow (by norm_num : 2 ^ (15+1) ≠ 0)] at top
    exact zero_ne_one top
  have hv := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  rw [eq] at hv
  exact hv

private theorem deep_residue {p : ℕ} (least : 2 ≤ p) (h : 65536 ∣ p-1)
    (r0 : p % 3 ≠ 0) (r2 : p % 3 ≠ 2) : p % 196608 = 1 := by
  have d3 : 3 ∣ p-1 := by omega
  have both : 196608 ∣ p-1 := (show Nat.Coprime 3 65536 by decide).mul_dvd_of_dvd_of_dvd d3 h
  obtain ⟨k,hk⟩ := both
  have eq : p = 1 + 196608*k := by omega
  simp [eq, Nat.add_mod]


private theorem checked_mod {d m : ℕ} (h : 1 + npowBinRecAuto d (17 : ZMod (m+1)) = 0) :
    m+1 ∣ 1 + 17^d := by
  apply (ZMod.natCast_eq_zero_iff ..).mp
  push_cast
  change 1 + npowRecAuto d (17 : ZMod (m+1)) = 0
  rwa [npowRec_eq_npowBinRec]


private theorem next_power {d e : ℕ} (hd : d ∣ e) (cut : e % (2*d) ≠ d) : 2*d ∣ e := by
  obtain ⟨u,rfl⟩ := hd
  have even : u % 2 = 0 := by
    by_contra h
    have hu : u % 2 = 1 := by omega
    apply cut
    rw [Nat.mul_comm 2 d, Nat.mul_mod_mul_left, hu, Nat.mul_one]
  obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero even
  exact ⟨k, by rw [hk]; ring⟩

private theorem odd_factor_cut {e h u z : ℕ} (eq : e = h*u) (oddU : u % 2 = 1)
    (cut : e % (2*(h*z)) ≠ h*z) : ¬ z ∣ u := by
  rintro ⟨v,rfl⟩
  have oddV : v % 2 = 1 := by
    by_contra h'
    have vz : v % 2 = 0 := by omega
    rw [Nat.mul_mod, vz, Nat.mul_zero] at oddU
    contradiction
  apply cut
  rw [eq, ← Nat.mul_assoc, Nat.mul_comm 2 (h*z), Nat.mul_mod_mul_left, oddV, Nat.mul_one]


private theorem unpack_middle {e d : ℕ} (h : e % (2*d) = d) :
    ∃ u, e = d*u ∧ u % 2 = 1 := by
  refine ⟨2*(e/(2*d))+1, ?_, by omega⟩
  calc
    e = (2*d)*(e/(2*d)) + e%(2*d) := (Nat.div_add_mod e (2*d)).symm
    _ = d*(2*(e/(2*d))+1) := by rw [h]; ring

private theorem power14 (k : ℕ) :
    (7 : ZMod 17787322369) ^ k = npowBinRecAuto k (7 : ZMod 17787322369) := by
  change npowRecAuto k (7 : ZMod 17787322369) = _
  rw [npowRec_eq_npowBinRec]

private theorem prime_fourteen : Nat.Prime 17787322369 := by
  apply lucas_primality _ (7 : ZMod 17787322369)
  · rw [power14]; decide +kernel
  · intro q hq hd
    have hf : 17787322369 - 1 = (2:ℕ)^16 * 3^2 * 53 * 569 := by decide
    rw [hf] at hd
    rcases hq.dvd_mul.mp hd with h | h
    · rcases hq.dvd_mul.mp h with h | h
      · rcases hq.dvd_mul.mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 2)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [power14]; decide +kernel
        · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h)
          subst q; rw [power14]; decide +kernel
      · have := (Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 53)).mp h
        subst q; rw [power14]; decide +kernel
    · have := (Nat.prime_dvd_prime_iff_eq hq (by norm_num : Nat.Prime 569)).mp h
      subst q; rw [power14]; decide +kernel

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hu he ha h5 hfixed
  let e := n.factorization 17
  have mem {p : ℕ} (hp : p.Prime) (hd : p ∣ n) : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp,hd,hn.2.ne'⟩
  have hz := (hu 17).mpr rfl
  have zmem := mem hz.1 ((dvd_pow_self 17 (by decide : 2 ≠ 0)).trans hz.2.2)
  have fixed11 : 11 ∣ n := hfixed 11 (by decide)
  have fixed13 : 13 ∣ n := hfixed 13 (by decide)
  have e11 := simple hn hu (by decide : Nat.Prime 11) (by decide) (by decide) fixed11
  have e13 := simple hn hu (by decide : Nat.Prime 13) (by decide) (by decide) fixed13
  have noNeg {p : ℕ} (hp : p.Prime) (oddp : p ≠ 2) (n11 : p ≠ 11) (n17 : p ≠ 17)
      (res : p % 3 = 2) (div : p ∣ 1 + 17 ^ e) : False := by
    have dp := source_dvd hn zmem hp oddp div
    have es := simple hn hu hp oddp n17 dp
    exact collision hn hu (by decide : Nat.Prime 3) (by decide) (by decide)
      (mem hp dp) (mem (by decide) fixed11) n11 (by rw [es,pow_one]; omega) (by rw [e11]; decide)
  have neg {d w : ℕ} (hw : w % 3 = 2) (h2 : ¬ 2 ∣ w) (h11 : ¬ 11 ∣ w)
      (h17 : ¬ 17 ∣ w) (hd : w ∣ 1 + 17 ^ d) : e % (2*d) ≠ d := by
    intro rem
    obtain ⟨p,hp,div,res⟩ := exists_prime_mod3 w hw
    exact noNeg hp (fun eq => h2 (eq ▸ div)) (fun eq => h11 (eq ▸ div)) (fun eq => h17 (eq ▸ div)) res
      (div.trans (hd.trans (one_add_pow_dvd_of_odd_mul rem)))
  have forbid5 {d p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17)
      (hnext : 5 ∣ 1+p) (hd : p ∣ 1+17^d) : e % (2*d) ≠ d := by
    intro rem
    have dp := source_dvd hn zmem hp h2 (hd.trans (one_add_pow_dvd_of_odd_mul rem))
    exact h5 (source_dvd hn (mem hp dp) (by decide) (by decide) (by
      rw [simple hn hu hp h2 h17 dp, pow_one]; exact hnext))
  have forbid7 {d p : ℕ} (hp : p.Prime) (h2 : p ≠ 2) (h17 : p ≠ 17) (h13 : p ≠ 13)
      (hnext : 7 ∣ 1+p) (hd : p ∣ 1+17^d) : e % (2*d) ≠ d := by
    intro rem
    have dp := source_dvd hn zmem hp h2 (hd.trans (one_add_pow_dvd_of_odd_mul rem))
    exact collision hn hu (by decide : Nat.Prime 7) (by decide) (by decide)
      (mem hp dp) (mem (by decide) fixed13) h13
      (by rw [simple hn hu hp h2 h17 dp, pow_one]; exact hnext) (by rw [e13]; decide)
  have cut4 : e % 8 ≠ 4 := forbid7 (d := 4) (p := 41761) (by norm_num) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 41760) (d := 4) (by decide +kernel))
  have cut8 : e % 16 ≠ 8 := forbid7 (d := 8) (p := 18913) (by norm_num) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 18912) (d := 8) (by decide +kernel))
  have cut16 : e % 32 ≠ 16 := neg (d := 16) (w := 257) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 256) (d := 16) (by decide +kernel))
  have cut32 : e % 64 ≠ 32 := neg (d := 32) (w := 1409) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 1408) (d := 32) (by decide +kernel))
  have cut64 : e % 128 ≠ 64 := forbid5 (d := 64) (p := 769) (by norm_num) (by decide) (by decide) (by decide) (checked_mod (m := 768) (d := 64) (by decide +kernel))
  have cut128 : e % 256 ≠ 128 := neg (d := 128) (w := 3329) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 3328) (d := 128) (by decide +kernel))
  have cut256 : e % 512 ≠ 256 := neg (d := 256) (w := 416420137483480695801857) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 416420137483480695801856) (d := 256) (by decide +kernel))
  have cut2048 : e % 4096 ≠ 2048 := neg (d := 2048) (w := 52556480513) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 52556480512) (d := 2048) (by decide +kernel))
  have cut4096 : e % 8192 ≠ 4096 := neg (d := 4096) (w := 4169729) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 4169728) (d := 4096) (by decide +kernel))
  have cut8192 : e % 16384 ≠ 8192 := neg (d := 8192) (w := 65537) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 65536) (d := 8192) (by decide +kernel))
  have cut16384 : e % 32768 ≠ 16384 := forbid5 (d := 16384) (p := 17787322369) prime_fourteen (by decide) (by decide) (by decide) (checked_mod (m := 17787322368) (d := 16384) (by decide +kernel))
  have initial : 4 ∣ e := he
  have hcases : e % 1024 = 512 ∨ e % 2048 = 1024 ∨ 32768 ∣ e := by
    by_cases h9 : e % 1024 = 512
    · exact Or.inl h9
    by_cases h10 : e % 2048 = 1024
    · exact Or.inr (Or.inl h10)
    right; right
    have d8 := next_power initial cut4
    have d16 := next_power d8 cut8
    have d32 := next_power d16 cut16
    have d64 := next_power d32 cut32
    have d128 := next_power d64 cut64
    have d256 := next_power d128 cut128
    have d512 := next_power d256 cut256
    have d1024 := next_power d512 h9
    have d2048 := next_power d1024 h10
    have d4096 := next_power d2048 cut2048
    have d8192 := next_power d4096 cut4096
    have d16384 := next_power d8192 cut8192
    exact next_power d16384 cut16384
  rcases hcases with mid | mid | deep
  · obtain ⟨u, eq, oddU⟩ := unpack_middle (d := 512) mid
    apply (hA n hn hu he ha h5 hfixed (Or.inl ⟨u,eq,oddU,?_⟩)).trans (le_max_left A B)
    intro z hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have bad : e % 11264 ≠ 5632 := neg (d := 5632) (w := 4618241) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 4618240) (d := 5632) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 13312 ≠ 6656 := neg (d := 6656) (w := 1051649) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 1051648) (d := 6656) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 29696 ≠ 14848 := forbid5 (d := 14848) (p := 534529) (by norm_num) (by decide) (by decide) (by decide) (checked_mod (m := 534528) (d := 14848) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 37888 ≠ 18944 := forbid5 (d := 18944) (p := 4205569) (by norm_num) (by decide) (by decide) (by decide) (checked_mod (m := 4205568) (d := 18944) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 44032 ≠ 22016 := neg (d := 22016) (w := 176129) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 176128) (d := 22016) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 80896 ≠ 40448 := neg (d := 40448) (w := 80897) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 80896) (d := 40448) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 84992 ≠ 42496 := neg (d := 42496) (w := 424961) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 424960) (d := 42496) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
  · obtain ⟨u, eq, oddU⟩ := unpack_middle (d := 1024) mid
    apply (hA n hn hu he ha h5 hfixed (Or.inr ⟨u,eq,oddU,?_⟩)).trans (le_max_left A B)
    intro z hz'
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have bad : e % 6144 ≠ 3072 := forbid5 (d := 3072) (p := 12289) (by norm_num) (by decide) (by decide) (by decide) (checked_mod (m := 12288) (d := 3072) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 10240 ≠ 5120 := neg (d := 5120) (w := 778241) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 778240) (d := 5120) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 14336 ≠ 7168 := neg (d := 7168) (w := 329729) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 329728) (d := 7168) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 34816 ≠ 17408 := neg (d := 17408) (w := 557057) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 557056) (d := 17408) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 59392 ≠ 29696 := neg (d := 29696) (w := 59393) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 59392) (d := 29696) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 75776 ≠ 37888 := neg (d := 37888) (w := 151553) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 151552) (d := 37888) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 83968 ≠ 41984 := neg (d := 41984) (w := 83969) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 83968) (d := 41984) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
    · have bad : e % 120832 ≠ 60416 := neg (d := 60416) (w := 120833) (by decide) (by decide) (by decide) (by decide) (checked_mod (m := 120832) (d := 60416) (by decide +kernel))
      exact odd_factor_cut eq oddU bad
  · apply (hB n hn hu he ha h5 hfixed deep ?_).trans (le_max_right A B)
    intro p hp hp2 hd
    have div := deep_order hp hp2 deep hd
    have ep := hp.two_le
    have pos : 0 < p-1 := Nat.sub_pos_of_lt ep
    have lower := Nat.le_of_dvd pos div
    have large : 65537 ≤ p := by omega
    have nn : p % 3 ≠ 2 := fun hh => noNeg hp hp2 (by omega) (by omega) hh hd
    have nt : p % 3 ≠ 0 := by
      intro rr
      have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) hp).mp (Nat.dvd_of_mod_eq_zero rr)
      exact (show 3 < p by omega).ne eq
    exact deep_residue ep div nt nn

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R3_H3_R2_H1_R1


