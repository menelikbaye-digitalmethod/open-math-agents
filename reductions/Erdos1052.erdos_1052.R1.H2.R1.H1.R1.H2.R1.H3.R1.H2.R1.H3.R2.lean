import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1

/-! Reduction of the high power-of-two branch for the exponent of five.

For a unitary perfect number whose only repeated odd prime is five,
write e for its exponent. Assuming 1024 divides e, the two residual cases
are e = 4194304 modulo 8388608 and 536870912 dividing e.

In PR #51603, HerbertResearcher separates three cases for a, the exponent
of two in n: a odd, a equal to two modulo four, and a divisible by four.
The two cases here concern the exponent of two in e.

The factors of the generalized Fermat numbers used below come from Wilfrid
Keller's base-five table (http://www.prothsearch.com/GFN05.html). The Lean
proof verifies every divisibility using modular powers. In four cases
successive forced primes yield a repeated odd prime. The other cases use
the even-exponent residue theorem of PianothShaveck. The balance equation
and the forced-prime rules are due to adammcarter.
-/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 hiding H1 H2 H3 H4 main

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    n.factorization 5 % 8388608 = 4194304 → padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) → 283 < n.factorization 5 →
    Even (n.factorization 5) →
    (∀ d, 3 ≤ d → d ≤ 283 → d ≠ 4 → n.factorization 5 % (2 * d) ≠ d) →
    (Odd (padicValNat 2 n) → ∀ d, d ∣ padicValNat 2 n → d % 6 = 1) →
    padicValNat 2 n % 14 ≠ 7 →
    (∀ r ∈ ({2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 21, 22, 23, 25, 26, 27, 28, 29, 30, 31, 32} : Finset ℕ),
      padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) →
    (∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ 1 + 5 ^ n.factorization 5 → p % 3 = 1) →
    536870912 ∣ n.factorization 5 → padicValNat 2 n ≤ A

theorem five_factor {q r : ℕ} (h : 1 + (5 : ZMod q)^(2^r)=0) : q∣1+5^(2^r) := by
  apply (ZMod.natCast_eq_zero_iff _ q).mp
  push_cast
  exact h

theorem bad_factor {e q r : ℕ}
    (res : ∀p:ℕ,p.Prime → p≠2 → p∣1+5^e → p%3=1)
    (odd : ¬2∣q) (rem : q%3=2) (power : q∣1+5^(2^r))
    (cls : e%(2*(2^r))=2^r) : False := by
  obtain ⟨p,hp,d,bad⟩ := exists_prime_mod3 q rem
  have seed := (d.trans power).trans (one_add_pow_dvd_of_odd_mul cls)
  have := res p hp (fun eq=>odd (eq ▸ d)) seed
  omega

theorem prime1639391317 : Nat.Prime 1639391317 := by
  apply lucas_primality 1639391317 (2 : ZMod 1639391317)
  · rw [show 1639391317-1=1639391316 by decide]
    reduce_mod_char
  · intro q hq divides
    rw [show 1639391317-1=([2^2, 3^1, 32077^1, 4259^1] : List ℕ).prod by decide] at divides
    obtain ⟨t,tm,d⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at tm
    rcases tm with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (1639391317-1)/2=819695658 by decide]
      have val : (2 : ZMod 1639391317)^819695658=((1639391316 : ℕ) : ZMod 1639391317) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (1639391317-1)/3=546463772 by decide]
      have val : (2 : ZMod 1639391317)^546463772=((825156438 : ℕ) : ZMod 1639391317) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (1639391317-1)/32077=51108 by decide]
      have val : (2 : ZMod 1639391317)^51108=((1183627944 : ℕ) : ZMod 1639391317) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (1639391317-1)/4259=384924 by decide]
      have val : (2 : ZMod 1639391317)^384924=((387869054 : ℕ) : ZMod 1639391317) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)

theorem prime19988838858438475777 : Nat.Prime 19988838858438475777 := by
  apply lucas_primality 19988838858438475777 (10 : ZMod 19988838858438475777)
  · rw [show 19988838858438475777-1=19988838858438475776 by decide]
    reduce_mod_char
  · intro q hq divides
    rw [show 19988838858438475777-1=([2^22, 3^2, 17^1, 19^1, 1639391317^1] : List ℕ).prod by decide] at divides
    obtain ⟨t,tm,d⟩ := (Prime.dvd_prod_iff hq.prime).mp divides
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at tm
    rcases tm with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (19988838858438475777-1)/2=9994419429219237888 by decide]
      have val : (10 : ZMod 19988838858438475777)^9994419429219237888=((19988838858438475776 : ℕ) : ZMod 19988838858438475777) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (19988838858438475777-1)/3=6662946286146158592 by decide]
      have val : (10 : ZMod 19988838858438475777)^6662946286146158592=((11616525207791739419 : ℕ) : ZMod 19988838858438475777) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (19988838858438475777-1)/17=1175814050496380928 by decide]
      have val : (10 : ZMod 19988838858438475777)^1175814050496380928=((10001334335952382376 : ℕ) : ZMod 19988838858438475777) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (19988838858438475777-1)/19=1052044150444130304 by decide]
      have val : (10 : ZMod 19988838858438475777)^1052044150444130304=((15459605083607811790 : ℕ) : ZMod 19988838858438475777) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq prime1639391317).mp (hq.dvd_of_dvd_pow d)
      subst q
      rw [show (19988838858438475777-1)/1639391317=12192841728 by decide]
      have val : (10 : ZMod 19988838858438475777)^12192841728=((15548744749978548977 : ℕ) : ZMod 19988838858438475777) := by
        push_cast
        reduce_mod_char
      rw [val]
      exact zmod_ne_one (by decide)

theorem excluded_balance {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P,p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+5^e)*∏p∈P,(p+1)=2^(a+1)*5^e*∏p∈P,p)
    (even : Even e) :
    ∀r∈([10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 23, 24, 25, 26, 27, 28] : List ℕ), e%(2*2^r)≠2^r := by
  have res := fun p hp hn hd => OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.core_residue hP E even (p:=p) hp hn hd
  obtain ⟨nextP,_,unique,_,_,square,seed,_⟩ := facts hP (hK5 e) E
  intro r hr cls
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bad_factor (q:=222098200322834700098885633) res (by decide) (by decide) (five_factor (q:=222098200322834700098885633) (r:=10) (by
      rw [show (2:ℕ)^10 = 1024 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=1503233) res (by decide) (by decide) (five_factor (q:=1503233) (r:=11) (by
      rw [show (2:ℕ)^11 = 2048 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=125960554963956072449) res (by decide) (by decide) (five_factor (q:=125960554963956072449) (r:=12) (by
      rw [show (2:ℕ)^12 = 4096 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=163841) res (by decide) (by decide) (five_factor (q:=163841) (r:=13) (by
      rw [show (2:ℕ)^13 = 8192 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=1367005311397627489855671697409) res (by decide) (by decide) (five_factor (q:=1367005311397627489855671697409) (r:=14) (by
      rw [show (2:ℕ)^14 = 16384 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=65537) res (by decide) (by decide) (five_factor (q:=65537) (r:=15) (by
      rw [show (2:ℕ)^15 = 32768 by decide]
      reduce_mod_char)) cls
  · have root := seed 39714817 (by norm_num) (by decide) (by decide)
      ((show 39714817∣1+5^(2^(16 : ℕ)) from (five_factor (q:=39714817) (r:=16) (by
      rw [show (2:ℕ)^16 = 65536 by decide]
      reduce_mod_char))).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 138863 (by norm_num) (by decide) (by decide) 39714817 root (by decide)
    exact (by decide : 39714817≠138863) (unique 11 (by decide) (by decide) (by decide) 39714817 root 138863 child (by decide) (by decide))
  · have root := seed 786433 (by norm_num) (by decide) (by decide)
      ((show 786433∣1+5^(2^(17 : ℕ)) from (five_factor (q:=786433) (r:=17) (by
      rw [show (2:ℕ)^17 = 131072 by decide]
      reduce_mod_char))).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 35747 (by norm_num) (by decide) (by decide) 786433 root (by decide)
    exact square 3 (by decide) (by decide) (by decide) 35747 child (by decide)
  · have root := seed 14155777 (by norm_num) (by decide) (by decide)
      ((show 14155777∣1+5^(2^(18 : ℕ)) from (five_factor (q:=14155777) (r:=18) (by
      rw [show (2:ℕ)^18 = 262144 by decide]
      reduce_mod_char))).trans (one_add_pow_dvd_of_odd_mul cls))
    exact square 13 (by decide) (by decide) (by decide) 14155777 root (by decide)
  · exact bad_factor (q:=7340033) res (by decide) (by decide) (five_factor (q:=7340033) (r:=19) (by
      rw [show (2:ℕ)^19 = 524288 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=729938285969318871041) res (by decide) (by decide) (five_factor (q:=729938285969318871041) (r:=20) (by
      rw [show (2:ℕ)^20 = 1048576 by decide]
      reduce_mod_char)) cls
  · have root := seed 19988838858438475777 prime19988838858438475777 (by decide) (by decide)
      ((show 19988838858438475777∣1+5^(2^(21 : ℕ)) from (five_factor (q:=19988838858438475777) (r:=21) (by
      rw [show (2:ℕ)^21 = 2097152 by decide]
      reduce_mod_char))).trans (one_add_pow_dvd_of_odd_mul cls))
    have child := nextP 73009 (by norm_num) (by decide) (by decide) 19988838858438475777 root (by decide)
    exact square 7 (by decide) (by decide) (by decide) 73009 child (by decide)
  · exact bad_factor (q:=167772161) res (by decide) (by decide) (five_factor (q:=167772161) (r:=23) (by
      rw [show (2:ℕ)^23 = 8388608 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=2483027969) res (by decide) (by decide) (five_factor (q:=2483027969) (r:=24) (by
      rw [show (2:ℕ)^24 = 16777216 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=314999075504129) res (by decide) (by decide) (five_factor (q:=314999075504129) (r:=25) (by
      rw [show (2:ℕ)^25 = 33554432 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=2002828612599809) res (by decide) (by decide) (five_factor (q:=2002828612599809) (r:=26) (by
      rw [show (2:ℕ)^26 = 67108864 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=7019508791246849) res (by decide) (by decide) (five_factor (q:=7019508791246849) (r:=27) (by
      rw [show (2:ℕ)^27 = 134217728 by decide]
      reduce_mod_char)) cls
  · exact bad_factor (q:=77651902757601281) res (by decide) (by decide) (five_factor (q:=77651902757601281) (r:=28) (by
      rw [show (2:ℕ)^28 = 268435456 by decide]
      reduce_mod_char)) cls

theorem promote {e d:ℕ} (hd:d∣e) (h:e%(d*2)≠d) : d*2∣e := by
  obtain ⟨t,rfl⟩ := hd
  rw [Nat.mul_mod_mul_left] at h
  apply Nat.mul_dvd_mul_left
  apply Nat.dvd_of_mod_eq_zero
  by_contra! bad
  have one : t%2=1 := by omega
  exact h (by rw [one,mul_one])

theorem high_exponent {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hs : ∀p,p.Prime ∧ p≠2 ∧ p^2∣n ↔ p=5)
    (high : 1024∣n.factorization 5) :
    4194304∣n.factorization 5 ∧
      (n.factorization 5%8388608=4194304 ∨ 536870912∣n.factorization 5) := by
  let e:=n.factorization 5
  obtain ⟨hp,_,E⟩ := setup hn hs
  change 1024∣e at high
  have even : Even e := Nat.even_iff.mpr (by omega)
  have xs:=excluded_balance hp E even
  have s10 : e%2048≠1024 := xs 10 (by decide)
  have d11 : 2048∣e := promote high s10
  have s11 : e%4096≠2048 := xs 11 (by decide)
  have d12 : 4096∣e := promote d11 s11
  have s12 : e%8192≠4096 := xs 12 (by decide)
  have d13 : 8192∣e := promote d12 s12
  have s13 : e%16384≠8192 := xs 13 (by decide)
  have d14 : 16384∣e := promote d13 s13
  have s14 : e%32768≠16384 := xs 14 (by decide)
  have d15 : 32768∣e := promote d14 s14
  have s15 : e%65536≠32768 := xs 15 (by decide)
  have d16 : 65536∣e := promote d15 s15
  have s16 : e%131072≠65536 := xs 16 (by decide)
  have d17 : 131072∣e := promote d16 s16
  have s17 : e%262144≠131072 := xs 17 (by decide)
  have d18 : 262144∣e := promote d17 s17
  have s18 : e%524288≠262144 := xs 18 (by decide)
  have d19 : 524288∣e := promote d18 s18
  have s19 : e%1048576≠524288 := xs 19 (by decide)
  have d20 : 1048576∣e := promote d19 s19
  have s20 : e%2097152≠1048576 := xs 20 (by decide)
  have d21 : 2097152∣e := promote d20 s20
  have s21 : e%4194304≠2097152 := xs 21 (by decide)
  have d22 : 4194304∣e := promote d21 s21
  refine ⟨d22,?_⟩
  by_cases h:e%8388608=4194304
  · exact Or.inl h
  right
  have d23 : 8388608∣e := promote d22 h
  have s23 : e%16777216≠8388608 := xs 23 (by decide)
  have d24 : 16777216∣e := promote d23 s23
  have s24 : e%33554432≠16777216 := xs 24 (by decide)
  have d25 : 33554432∣e := promote d24 s24
  have s25 : e%67108864≠33554432 := xs 25 (by decide)
  have d26 : 67108864∣e := promote d25 s25
  have s26 : e%134217728≠67108864 := xs 26 (by decide)
  have d27 : 134217728∣e := promote d26 s26
  have s27 : e%268435456≠134217728 := xs 27 (by decide)
  have d28 : 268435456∣e := promote d27 s27
  have s28 : e%536870912≠268435456 := xs 28 (by decide)
  have d29 : 536870912∣e := promote d28 s28
  exact d29

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
  rintro ⟨A,first⟩ ⟨B,second⟩
  refine ⟨max A B,?_⟩
  intro n hn hs he even sieve oddA a14 aVal residue high _ _ _
  rcases (high_exponent hn hs high).2 with exact22 | higher
  · exact (first n hn hs he even sieve oddA a14 aVal residue exact22).trans (le_max_left _ _)
  · exact (second n hn hs he even sieve oddA a14 aVal residue higher).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R2
