import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1

/-!
A proper Fermat divisor of an exact semiprime is one of its two prime factors.
At fourteen heights its successor duplicates a fixed seven or seventeen
source. In the mixed phase explicit chains from the Fermat factor exclude
multiples of four, five, six and eleven, together with index two.

The Fermat divisor data are from the FermatSearch factor table.
Every residue used below is checked by bounded modular squaring in Lean.
-/

/- Finite Fermat-height exclusions using already supplied simple-prime slots.
The exact factor data are from the FermatSearch factor table. -/

namespace OMA.Erdos1052Semiprime

private theorem square_remainder (D s : ℕ) :
    (Nat.rec (2 % D) (fun _ x => x ^ 2 % D) s) = 2 ^ (2 ^ s) % D := by
  induction s with
  | zero => simp
  | succ s ih =>
    change (Nat.rec (2 % D) (fun _ x => x ^ 2 % D) s) ^ 2 % D =
      2 ^ (2 ^ (s + 1)) % D
    rw [ih, pow_succ (2 : ℕ) s, pow_mul]
    simpa only [pow_two] using (Nat.mul_mod (2 ^ (2 ^ s)) (2 ^ (2 ^ s)) D).symm

private theorem seed_divisor_of_square {s D : ℕ} (hD : 1 < D)
    (hRes : (Nat.rec (2 % D) (fun _ x => x ^ 2 % D) s) = D - 1) :
    D ∣ 2 ^ (2 ^ s) + 1 := by
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, ← square_remainder, hRes, Nat.mod_eq_of_lt hD,
    Nat.sub_add_cancel hD.le, Nat.mod_self]

private theorem proper_divisor_eq_seed_prime {D q r : ℕ}
    (hq : q.Prime) (hr : r.Prime) (hD : 1 < D) (hDlt : D < q * r)
    (hDiv : D ∣ q * r) : D = q ∨ D = r := by
  obtain ⟨x, y, hx, hy, hxy⟩ := Nat.dvd_mul.mp hDiv
  rcases (Nat.dvd_prime hq).mp hx with h | h <;>
    rcases (Nat.dvd_prime hr).mp hy with h' | h'
  · rw [h, h', one_mul] at hxy
    exact (Nat.ne_of_gt hD hxy.symm).elim
  · exact Or.inr (by simpa only [h, h', Nat.one_mul] using hxy.symm)
  · exact Or.inl (by simpa only [h, h', Nat.mul_one] using hxy.symm)
  · rw [h, h'] at hxy
    exact (Nat.ne_of_lt hDlt hxy.symm).elim

private theorem collision_of_known_divisor {s q r D p : ℕ}
    (hs : 8 ≤ s) (hq : q.Prime) (hr : r.Prime)
    (hSeed : q * r = 2 ^ (2 ^ s) + 1)
    (hqClean : 1000 < q → ¬ p ∣ q + 1) (hrClean : 1000 < r → ¬ p ∣ r + 1)
    (hD : 1000 < D) (hSmall : D < 2 ^ 255) (hShift : p ∣ D + 1)
    (hRes : (Nat.rec (2 % D) (fun _ x => x ^ 2 % D) s) = D - 1) : False := by
  have hIndex : 255 ≤ 2 ^ s :=
    (by decide : 255 ≤ (2 : ℕ) ^ 8).trans (Nat.pow_le_pow_right (by decide) hs)
  have hBound : (2 : ℕ) ^ 255 ≤ 2 ^ (2 ^ s) := Nat.pow_le_pow_right (by decide) hIndex
  have hProper : D < q * r := by
    rw [hSeed]
    exact hSmall.trans_le (hBound.trans (Nat.le_succ _))
  have hOne : 1 < D := (by decide : 1 ≤ 1000).trans_lt hD
  have hDiv : D ∣ q * r := by rw [hSeed]; exact seed_divisor_of_square hOne hRes
  rcases proper_divisor_eq_seed_prime hq hr hOne hProper hDiv with he | he
  · exact hqClean (he ▸ hD) (he ▸ hShift)
  · exact hrClean (he ▸ hD) (he ▸ hShift)

/-- Each listed Fermat height has a certified proper divisor whose successor
duplicates the already used ordinary slot for seven or seventeen. -/
theorem pure_forbidden_heights {s q r : ℕ}
    (hs : 8 ≤ s) (hq : q.Prime) (hr : r.Prime)
    (hSeed : q * r = 2 ^ (2 ^ s) + 1)
    (h7q : 1000 < q → ¬ 7 ∣ q + 1) (h7r : 1000 < r → ¬ 7 ∣ r + 1)
    (h17q : 1000 < q → ¬ 17 ∣ q + 1) (h17r : 1000 < r → ¬ 17 ∣ r + 1) :
    s ∉ ({61, 64, 66, 73, 75, 81, 86, 99, 107, 132, 147, 164, 166, 195} : Finset ℕ) := by
  intro hCase
  simp only [Finset.mem_insert, Finset.mem_singleton] at hCase
  rcases hCase with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact collision_of_known_divisor (D := 4057181540151185357230047233) hs hq hr hSeed h17q h17r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 2634732075339197803231444993) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 4457323664018586376077313) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 188894659314785808547841) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 520961043404985083798310879233) hs hq hr hSeed h17q h17r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 5241902353849032101525979137) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 6195449970597928748332522715641578258433) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 329244355096077565991935730125897729) hs hq hr hSeed h17q h17r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 3346902437331832346018436558958369334886401) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 46842071212744845599962218807393559947324348854918184961) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 2230074519853062314153571827264836150598041600001) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 343390041044181900054983258125842173093877961821829176754177) hs hq hr hSeed h17q h17r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 8005705634611551271269985633916919970948098093294822472135213057) hs hq hr hSeed h7q h7r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)
  · exact collision_of_known_divisor (D := 9761213910603494986281795830720869047027739722070601061612088452553113601) hs hq hr hSeed h17q h17r
      (by decide) (by decide +kernel) (by decide) (by decide +kernel)

end OMA.Erdos1052Semiprime

/- Four exclusions for the Fermat index in the mixed exponent-eleven case. -/

namespace OMA.Erdos1052E11MixedIndex

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow)

private theorem dvd_two_pow_sub_one {d m s : ℕ}
    (hbase : (2 : ℕ)^m ≡ 1 [MOD d]) (hm : m ∣ s) : d ∣ 2^s - 1 := by
  obtain ⟨t, rfl⟩ := hm
  apply (Nat.modEq_iff_dvd' (one_le_pow₀ (by decide : 1 ≤ (2 : ℕ)))).mp
  rw [pow_mul]
  simpa only [one_pow] using (Nat.ModEq.pow t hbase).symm

private theorem odd_two_pow_sub_one {s : ℕ} (hs : 0 < s) : Odd ((2 : ℕ)^s - 1) := by
  have hEven : Even ((2 : ℕ)^s) := even_iff_two_dvd.mpr (dvd_pow_self 2 hs.ne')
  obtain ⟨j, hj⟩ := hEven
  have hPos : 0 < (2 : ℕ)^s := by positivity
  exact ⟨j - 1, by omega⟩

private theorem divides_fermat_shift {s d m p q : ℕ} (hs : 0 < s)
    (hq : q = 2^(2^s) + 1) (hm : m ∣ s) (hbase : (2 : ℕ)^m ≡ 1 [MOD d])
    (hp : p ∣ 2^d + 1) : p ∣ q + 1 := by
  obtain ⟨t, ht⟩ := dvd_two_pow_sub_one hbase hm
  have hOdd : Odd t := (Nat.odd_mul.mp (ht ▸ odd_two_pow_sub_one hs)).2
  have hDiv : 2^d + 1 ∣ 2^(2^s - 1) + 1 := by
    rw [ht, pow_mul]
    simpa only [one_pow] using hOdd.nat_add_dvd_pow_add_pow (x := (2 : ℕ)^d) (y := 1)
  have hexp : 2^s - 1 + 1 = (2 : ℕ)^s := Nat.sub_add_cancel (one_le_pow₀ (by decide))
  have hshift : q + 1 = 2 * (2^(2^s - 1) + 1) := by
    calc
      q + 1 = (2 : ℕ)^(2^s) + 1 + 1 := congrArg (· + 1) hq
      _ = 2^(2^s - 1 + 1) + 1 + 1 := congrArg (fun v : ℕ => 2^v + 1 + 1) hexp.symm
      _ = 2^(2^s - 1) * 2 + 1 + 1 := by rw [pow_succ]
      _ = _ := by ring
  rw [hshift]
  exact (hp.trans hDiv).mul_left _

private theorem prime_715827883 : Nat.Prime 715827883 := by
  refine lucas_primality 715827883 (5 : ZMod 715827883) ?_ ?_
  · rw [show 715827883 - 1 = 715827882 by decide]
    reduce_mod_char
  · intro q hq hd
    have hfactor : 715827883 - 1 = ([2, 3, 7, 11, 31, 151, 331] : List ℕ).prod := by norm_num
    rw [hfactor] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    have hxPrime : Nat.Prime x := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
    have hqx' : q = x := (Nat.prime_dvd_prime_iff_eq hq hxPrime).mp hqx
    subst q
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [show (715827883 - 1) / 2 = 357913941 by decide]
      have hpow : (5 : ZMod 715827883) ^ 357913941 = ((715827882 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 3 = 238609294 by decide]
      have hpow : (5 : ZMod 715827883) ^ 238609294 = ((151888732 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 7 = 102261126 by decide]
      have hpow : (5 : ZMod 715827883) ^ 102261126 = ((131416656 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 11 = 65075262 by decide]
      have hpow : (5 : ZMod 715827883) ^ 65075262 = ((423957234 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 31 = 23091222 by decide]
      have hpow : (5 : ZMod 715827883) ^ 23091222 = ((4096 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 151 = 4740582 by decide]
      have hpow : (5 : ZMod 715827883) ^ 4740582 = ((451339760 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)
    · rw [show (715827883 - 1) / 331 = 2162622 by decide]
      have hpow : (5 : ZMod 715827883) ^ 2162622 = ((446444286 : ℕ) : ZMod 715827883) := by
        push_cast
        reduce_mod_char
      rw [hpow]
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.zmod_ne_one (by decide)

theorem mixed_index_restrictions {a s q : ℕ} {P : Finset ℕ} (hs : 0 < s)
    (hq : q ∈ P) (hq3 : q % 3 = 2) (hqF : q = 2^(2^s) + 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a + 1) * (1 + 3^11) * (∏ p ∈ P, (p + 1)) =
      2^(a + 1) * 3^11 * (∏ p ∈ P, p)) :
    (¬4 ∣ s) ∧ (¬5 ∣ s) ∧ (¬6 ∣ s) ∧ (¬11 ∣ s) := by
  have hK : ∀ p : ℕ, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨step, _, unique, _, _, _, fromCore, _⟩ := facts hP hK E
  have h67 : 67 ∈ P := fromCore 67 (by norm_num) (by decide) (by decide) (by decide)
  have h661 : 661 ∈ P := fromCore 661 (by norm_num) (by decide) (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h4
    have hd : 331 ∣ q + 1 := divides_fermat_shift hs hqF h4
      (show (2 : ℕ)^4 ≡ 1 [MOD 15] by decide) (by norm_num)
    have he := unique 331 (by norm_num) (by decide) (by decide) q hq 661 h661 hd (by decide)
    exact (by decide : (661 : ℕ) % 3 ≠ 2) (he ▸ hq3)
  · intro h5
    have hd : 715827883 ∣ q + 1 := divides_fermat_shift hs hqF h5
      (show (2 : ℕ)^5 ≡ 1 [MOD 31] by decide) (by norm_num)
    have h715 : 715827883 ∈ P := step 715827883 prime_715827883 (by decide) (by decide) q hq hd
    have h59 : 59 ∈ P := step 59 (by norm_num) (by decide) (by decide) _ h715 (by norm_num)
    have h303 : 3033169 ∈ P := step 3033169 (by norm_num) (by decide) (by decide) _ h715 (by norm_num)
    have he := unique 5 (by decide) (by decide) (by decide) 59 h59 3033169 h303
      (by decide) (by norm_num)
    exact (by decide : (59 : ℕ) ≠ 3033169) he
  · intro h6
    have h19d : 19 ∣ q + 1 := divides_fermat_shift hs hqF h6
      (show (2 : ℕ)^6 ≡ 1 [MOD 9] by decide) (by norm_num)
    have h5419d : 5419 ∣ q + 1 := divides_fermat_shift hs hqF h6
      (show (2 : ℕ)^6 ≡ 1 [MOD 21] by decide) (by norm_num)
    have h19 : 19 ∈ P := step 19 (by norm_num) (by decide) (by decide) q hq h19d
    have h5419 : 5419 ∈ P := step 5419 (by norm_num) (by decide) (by decide) q hq h5419d
    have he := unique 5 (by decide) (by decide) (by decide) 19 h19 5419 h5419
      (by decide) (by norm_num)
    exact (by decide : (19 : ℕ) ≠ 5419) he
  · intro h11
    have hd : 2796203 ∣ q + 1 := divides_fermat_shift hs hqF h11
      (show (2 : ℕ)^11 ≡ 1 [MOD 23] by decide) (by norm_num)
    have h279 : 2796203 ∈ P := step 2796203 (by norm_num) (by decide) (by decide) q hq hd
    have h5419 : 5419 ∈ P := step 5419 (by norm_num) (by decide) (by decide) _ h279 (by norm_num)
    have h271 : 271 ∈ P := step 271 (by norm_num) (by decide) (by decide) _ h5419 (by norm_num)
    have he := unique 17 (by decide) (by decide) (by decide) 271 h271 67 h67
      (by decide) (by decide)
    exact (by decide : (271 : ℕ) ≠ 67) he

theorem mixed_index_restrictions_of_seed {a s q : ℕ} {P : Finset ℕ} (hs : 0 < s)
    (hq : q.Prime) (hq3 : q % 3 = 2) (hqF : q = 2^(2^s) + 1) (hSeed : q ∣ 2^a + 1)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^a + 1) * (1 + 3^11) * (∏ p ∈ P, (p + 1)) =
      2^(a + 1) * 3^11 * (∏ p ∈ P, p)) :
    (¬4 ∣ s) ∧ (¬5 ∣ s) ∧ (¬6 ∣ s) ∧ (¬11 ∣ s) := by
  have hK : ∀ p : ℕ, p.Prime → p ∣ 3^11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by decide)
  obtain ⟨_, fromSeed, _⟩ := facts hP hK E
  have hpow : 1 < (2 : ℕ)^(2^s) := one_lt_pow₀ (by decide) (by positivity)
  have hq2 : q ≠ 2 := by omega
  have hqNot : q ∉ ({3} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  exact mixed_index_restrictions hs (fromSeed q hq hq2 hqNot hSeed) hq3 hqF hP E

end OMA.Erdos1052E11MixedIndex

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1_H1_R1

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (facts kernel_balance_one prime_dvd_prime_pow)

/-- The pure semiprime balance after eliminating fourteen explicit Fermat heights. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n s q r : ℕ, 0 < s → 1000 ^ 6 < 2 ^ s →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 2 = 2 ^ s → n.factorization 3 = 11 → 5 ∣ n →
    q.Prime → r.Prime → q % 3 = 2 → r % 12 = 1 → q.Coprime r →
    q * r = 2 ^ (2 ^ s) + 1 →
    orderOf (2 : ZMod q) = 2 ^ (s + 1) →
    orderOf (2 : ZMod r) = 2 ^ (s + 1) →
    s ∉ ({61, 64, 66, 73, 75, 81, 86, 99, 107, 132, 147, 164, 166, 195} : Finset ℕ) →
    2 ^ s ≤ B

/-- The mixed Fermat-prime balance outside the incompatible index classes. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n s u q r : ℕ, 0 < s → Odd u → 1000 ^ 6 < 2 ^ s * u →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 2 = 2 ^ s * u → n.factorization 3 = 11 → 5 ∣ n →
    q.Prime → r.Prime → q % 3 = 2 → r % 12 = 1 → q.Coprime r →
    q * r = 2 ^ (2 ^ s * u) + 1 →
    u.Prime → q = 2 ^ (2 ^ s) + 1 → orderOf (2 : ZMod r) = 2 ^ (s + 1) * u →
    s ≠ 2 → (¬ 4 ∣ s) → (¬ 5 ∣ s) → (¬ 6 ∣ s) → (¬ 11 ∣ s) →
    2 ^ s * u ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1.H1 := by
  intro hPure hMixed
  obtain ⟨B, bPure⟩ := hPure
  obtain ⟨C, bMixed⟩ := hMixed
  refine ⟨max B C, ?_⟩
  intro n s u q r hs hu hlarge hUP hRepeated hTwo hThree hFive hq hr hq3 hr12 hcop hprod hShape
  have hn0 : n ≠ 0 := hUP.2.ne'
  have hSimple : ∀ p ∈ n.primeFactors, p ≠ 2 → p ≠ 3 → n.factorization p = 1 := by
    intro p hp hp2 hp3
    have hPrime := Nat.prime_of_mem_primeFactors hp
    have hPos := hPrime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
    have hNot : ¬ 2 ≤ n.factorization p := fun hle =>
      hp3 ((hRepeated p).mp ⟨hPrime, hp2, (hPrime.pow_dvd_iff_le_factorization hn0).mpr hle⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one hUP h3pf (by decide) hSimple
  rw [hThree, hTwo] at E
  have hK : ∀ p : ℕ, p.Prime → p ∣ 3 ^ 11 → p ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow Nat.prime_three
  obtain ⟨hStep, hFromSeed, hUnique, hSeedUnused, _, _, hFromCore, _⟩ := facts hP hK E
  have hFixed := E1052Strip.forced_fixed hStep hFromCore
  have hqSeed : q ∣ 2 ^ (2 ^ s * u) + 1 := hprod ▸ dvd_mul_right q r
  have hrSeed : r ∣ 2 ^ (2 ^ s * u) + 1 := hprod ▸ dvd_mul_left r q
  let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({3} : Finset ℕ))
  have h83 : 83 ∈ P := hFixed (by decide)
  have h67 : 67 ∈ P := hFixed (by decide)
  have hUnused (w : ℕ) (hw : w.Prime) (hSeed : w ∣ 2 ^ (2 ^ s * u) + 1)
      (hBig : 1000 < w) : (¬ 7 ∣ w + 1) ∧ (¬ 17 ∣ w + 1) := by
    have hw2 : w ≠ 2 := by omega
    have hw3 : w ≠ 3 := by omega
    have hwP := hFromSeed w hw hw2 (by simpa only [Finset.mem_singleton] using hw3) hSeed
    refine ⟨?_, ?_⟩
    · intro hd
      have he := hUnique 7 (by decide) (by decide) (by decide) w hwP 83 h83 hd (by decide)
      omega
    · intro hd
      have he := hUnique 17 (by decide) (by decide) (by decide) w hwP 67 h67 hd (by decide)
      omega
  rcases hShape with ⟨rfl, hqOrder, hrOrder⟩ | ⟨huPrime, hqForm, hrOrder⟩
  · have hlarge' : 1000 ^ 6 < 2 ^ s := by simpa only [Nat.mul_one] using hlarge
    have hs8 : 8 ≤ s := by
      by_contra! hSmall
      have hPow : (2 : ℕ) ^ s ≤ 2 ^ 8 := Nat.pow_le_pow_right (by decide) hSmall.le
      exact (not_lt_of_ge (hPow.trans (by decide : (2 : ℕ) ^ 8 ≤ 1000 ^ 6))) hlarge'
    have hprod' : q * r = 2 ^ (2 ^ s) + 1 := by simpa only [Nat.mul_one] using hprod
    have hNo := OMA.Erdos1052Semiprime.pure_forbidden_heights hs8 hq hr hprod'
      (fun hqBig => (hUnused q hq hqSeed hqBig).1)
      (fun hrBig => (hUnused r hr hrSeed hrBig).1)
      (fun hqBig => (hUnused q hq hqSeed hqBig).2)
      (fun hrBig => (hUnused r hr hrSeed hrBig).2)
    have hTwo' : n.factorization 2 = 2 ^ s := by simpa only [Nat.mul_one] using hTwo
    simpa only [Nat.mul_one] using
      (bPure n s q r hs hlarge' hUP hRepeated hTwo' hThree hFive hq hr hq3 hr12 hcop
        hprod' hqOrder hrOrder hNo).trans (le_max_left B C)
  · have hs2 : s ≠ 2 := by
      intro hes
      have hq17 : q = 17 := by norm_num [hqForm, hes]
      have hSeed17 : 17 ∣ 2 ^ (2 ^ s * u) + 1 := hq17 ▸ hqSeed
      exact hSeedUnused 17 (by decide) (by decide) (by decide) hSeed17 67 h67 (by decide)
    obtain ⟨h4, h5, h6, h11⟩ :=
      OMA.Erdos1052E11MixedIndex.mixed_index_restrictions_of_seed hs hq hq3 hqForm hqSeed hP E
    exact (bMixed n s u q r hs hu hlarge hUP hRepeated hTwo hThree hFive hq hr hq3 hr12 hcop
      hprod huPrime hqForm hrOrder hs2 h4 h5 h6 h11).trans (le_max_right B C)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H2_R3_H2_R1_H1_R1
