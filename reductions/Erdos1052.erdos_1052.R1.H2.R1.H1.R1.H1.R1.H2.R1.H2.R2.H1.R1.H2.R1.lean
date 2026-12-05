import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1

/-!
# Two prime paths in the exponent-thirteen 31 branch

The original bound is equivalent to two assertions about actual paths with
q+1 = 2^k p and positive, variable k. A single path has bounded exponent
whenever its complement is bounded. The finite prime computation and the
three-factor exponent obstruction restrict both remaining assertions.
-/

-- Credit: @sobrien032

/- Finite successor-path obstructions from Robbyn Gerhardt.
The certificate and its arithmetic verification are independently generated. -/
-- uses note #261438
-- uses note #262110
namespace Forest31Team
open Finset

private theorem residue_square {p : ℕ} (w e x y : ℕ) (he : e<2^w) :
    ((Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ) (fun _ _ t => t)
      (fun _ rec i z t => rec (i/2) (z*z%p) (if i%2=0 then t else t*z%p)) w e x y : ℕ) : ZMod p)
        = (y:ZMod p)*(x:ZMod p)^e := by
  induction w generalizing e x y with
  | zero =>
    have e0 : e=0 := by simpa using he
    subst e
    simp
  | succ w ih =>
    have hs : e/2<2^w := (Nat.div_lt_iff_lt_mul (by decide : 0<2)).mpr (by simpa [pow_succ] using he)
    simp only [ih _ _ _ hs, ZMod.natCast_mod, Nat.cast_mul]
    have rep := Nat.mod_add_div e 2
    by_cases even : e%2=0
    · rw [if_pos even,←pow_two,←pow_mul]
      rw [even,zero_add] at rep
      rw [rep]
    · rw [if_neg even,ZMod.natCast_mod,Nat.cast_mul,←pow_two,←pow_mul,mul_assoc,←pow_succ']
      congr 2
      omega

private theorem divisor_orders {p F : ℕ} (hp : 2≤p) (hf : 0<F) (size : p≤F^2) (b : ZMod p)
    (whole : b^F=1) (proper : ∀ q, q.Prime → q∣F → IsUnit (b^(F/q)-1)) : p.Prime := by
  by_contra notprime
  let q := p.minFac
  have hq : q.Prime := Nat.minFac_prime (by omega)
  let _ : Fact q.Prime := ⟨hq⟩
  let f := ZMod.castHom (Nat.minFac_dvd p) (ZMod q)
  have hwhole : (f b)^F=1 := by rw [←map_pow,whole,map_one]
  have nz : f b≠0 := by
    intro z
    rw [z,zero_pow hf.ne'] at hwhole
    exact zero_ne_one hwhole
  have ord : orderOf (f b)=F := by
    apply orderOf_eq_of_pow_and_pow_div_prime hf hwhole
    intro r prime div eq
    have unit := (proper r prime div).map f
    rw [map_sub,map_pow,map_one,eq,sub_self] at unit
    exact not_isUnit_zero unit
  have divides : F∣q-1 := ord ▸ orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one nz)
  have hq2 := hq.two_le
  have shorter := Nat.le_of_dvd (by omega : 0<q-1) divides
  have small : q^2≤p := Nat.minFac_sq_le_self (by omega) notprime
  have larger := Nat.pow_lt_pow_left (by omega : F<q) (by decide : (2:ℕ)≠0)
  omega

private theorem certify_prime (p g w F : ℕ) (fs : List ℕ)
    (limits : 2≤p ∧ 0<F ∧ p≤F^2 ∧ F<2^w) (fac : fs.prod = F) (pr : ∀ q ∈ fs, q.Prime) :
    let power (e : ℕ) := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → ℕ)
      (fun _ _ t => t) (fun _ rec i z t => rec (i/2) (z*z%p) (if i%2=0 then t else t*z%p)) w e g 1
    power F = 1 → fs.dedup.all (fun q => decide ((power (F/q)+p-1).Coprime p)) = true → p.Prime := by
  intro power whole parts
  have ev (e : ℕ) (he : e ≤ F) : ((power e : ℕ) : ZMod p) = (g : ZMod p)^e := by
    simpa [power] using residue_square (p:=p) w e g 1 (he.trans_lt limits.2.2.2)
  apply divisor_orders limits.1 limits.2.1 limits.2.2.1 (g : ZMod p) (by rw [←ev _ le_rfl,whole]; simp)
  intro q hq dv
  have d : q ∣ (fs : Multiset ℕ).prod := by simpa only [Multiset.prod_coe,fac] using dv
  obtain ⟨r,hr,dd⟩ := hq.prime.exists_mem_multiset_dvd d
  have hrl : r ∈ fs := hr
  have eq := (Nat.prime_dvd_prime_iff_eq hq (pr r hrl)).mp dd
  subst r
  have cop := of_decide_eq_true (List.all_eq_true.mp parts q (List.mem_dedup.mpr hrl))
  have unit := (ZMod.isUnit_iff_coprime _ _).mpr cop
  have pos : 1 ≤ power (F/q)+p := by have := limits.1; omega
  simpa only [Nat.cast_sub pos,Nat.cast_add,Nat.cast_one,ZMod.natCast_self,add_zero,ev _ (Nat.div_le_self _ _)] using unit

private theorem lift_index {a d : ℕ} (res : a%(2*d)=d) : 2^d+1 ∣ (2:ℕ)^a+1 := by
  let j := a/(2*d)
  have rep : a=d*(2*j+1) := by
    have := Nat.mod_add_div a (2*d)
    rw [res] at this
    dsimp [j]
    linear_combination -this
  rw [rep,pow_mul]
  have odd : Odd (2*j+1) := ⟨j,rfl⟩
  simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (x:=2^d) (y:=1)

private theorem source_member {a p : ℕ} {U : Finset ℕ} (pr : ∀ r∈U,r.Prime)
    (E : (2^a+1)*2^22*(∏ q∈U,(q+1)) = 2^(a+1)*(3^8*11*31)*(∏ q∈U,q))
    (hp : p.Prime) (ord : ¬p ∣ 2*(3^8*11*31))
    (dv : p ∣ (2^a+1)*2^22*(∏ q∈U,(q+1))) : p∈U := by
  rw [E] at dv
  rcases hp.dvd_mul.mp dv with left | right
  · rcases hp.dvd_mul.mp left with dy | fixed
    · exact (ord (dvd_mul_of_dvd_left (hp.dvd_of_dvd_pow dy) _)).elim
    · exact (ord (dvd_mul_of_dvd_right fixed _)).elim
  · obtain ⟨r,hr,dd⟩ := hp.prime.exists_mem_finset_dvd right
    rwa [(Nat.prime_dvd_prime_iff_eq hp (pr r hr)).mp dd]

private theorem prime_2 : Nat.Prime 2 := by norm_num
private theorem prime_3 : Nat.Prime 3 := by norm_num
private theorem prime_5 : Nat.Prime 5 := by norm_num
private theorem prime_7 : Nat.Prime 7 := by norm_num
private theorem prime_13 : Nat.Prime 13 := by norm_num
private theorem prime_17 : Nat.Prime 17 := by norm_num
private theorem prime_19 : Nat.Prime 19 := by norm_num
private theorem prime_23 : Nat.Prime 23 := by norm_num
private theorem prime_29 : Nat.Prime 29 := by norm_num
private theorem prime_31 : Nat.Prime 31 := by norm_num
private theorem prime_43 : Nat.Prime 43 := by norm_num
private theorem prime_47 : Nat.Prime 47 := by norm_num
private theorem prime_53 : Nat.Prime 53 := by norm_num
private theorem prime_59 : Nat.Prime 59 := by norm_num
private theorem prime_67 : Nat.Prime 67 := by norm_num
private theorem prime_73 : Nat.Prime 73 := by norm_num
private theorem prime_79 : Nat.Prime 79 := by norm_num
private theorem prime_83 : Nat.Prime 83 := by norm_num
private theorem prime_89 : Nat.Prime 89 := by norm_num
private theorem prime_97 : Nat.Prime 97 := by norm_num
private theorem prime_139 : Nat.Prime 139 := by norm_num
private theorem prime_151 : Nat.Prime 151 := by norm_num
private theorem prime_167 : Nat.Prime 167 := by norm_num
private theorem prime_193 : Nat.Prime 193 := by norm_num
private theorem prime_197 : Nat.Prime 197 := by norm_num
private theorem prime_211 : Nat.Prime 211 := by norm_num
private theorem prime_227 : Nat.Prime 227 := by norm_num
private theorem prime_251 : Nat.Prime 251 := by norm_num
private theorem prime_257 : Nat.Prime 257 := by norm_num
private theorem prime_331 : Nat.Prime 331 := by norm_num
private theorem prime_337 : Nat.Prime 337 := by norm_num
private theorem prime_347 : Nat.Prime 347 := by norm_num
private theorem prime_349 : Nat.Prime 349 := by norm_num
private theorem prime_353 : Nat.Prime 353 := by norm_num
private theorem prime_359 : Nat.Prime 359 := by norm_num
private theorem prime_383 : Nat.Prime 383 := by norm_num
private theorem prime_389 : Nat.Prime 389 := by norm_num
private theorem prime_419 : Nat.Prime 419 := by norm_num
private theorem prime_463 : Nat.Prime 463 := by norm_num
private theorem prime_491 : Nat.Prime 491 := by norm_num
private theorem prime_503 : Nat.Prime 503 := by norm_num
private theorem prime_601 : Nat.Prime 601 := by norm_num
private theorem prime_613 : Nat.Prime 613 := by norm_num
private theorem prime_647 : Nat.Prime 647 := by norm_num
private theorem prime_719 : Nat.Prime 719 := by norm_num
private theorem prime_751 : Nat.Prime 751 := by norm_num
private theorem prime_773 : Nat.Prime 773 := by norm_num
private theorem prime_823 : Nat.Prime 823 := by norm_num
private theorem prime_1091 : Nat.Prime 1091 := by norm_num
private theorem prime_1097 : Nat.Prime 1097 := by norm_num
private theorem prime_1321 : Nat.Prime 1321 := by norm_num
private theorem prime_1367 : Nat.Prime 1367 := by norm_num
private theorem prime_1451 : Nat.Prime 1451 := by norm_num
private theorem prime_1733 : Nat.Prime 1733 := by norm_num
private theorem prime_1801 : Nat.Prime 1801 := by norm_num
private theorem prime_2179 : Nat.Prime 2179 := by norm_num
private theorem prime_2243 : Nat.Prime 2243 := by norm_num
private theorem prime_2351 : Nat.Prime 2351 := by norm_num
private theorem prime_2531 : Nat.Prime 2531 := by norm_num
private theorem prime_2731 : Nat.Prime 2731 := by norm_num
private theorem prime_2801 : Nat.Prime 2801 := by norm_num
private theorem prime_2833 : Nat.Prime 2833 := by norm_num
private theorem prime_2887 : Nat.Prime 2887 := by norm_num
private theorem prime_4051 : Nat.Prime 4051 := by norm_num
private theorem prime_4643 : Nat.Prime 4643 := by norm_num
private theorem prime_5347 : Nat.Prime 5347 := by norm_num
private theorem prime_5419 : Nat.Prime 5419 := by norm_num
private theorem prime_6679 : Nat.Prime 6679 := by norm_num
private theorem prime_6947 : Nat.Prime 6947 := by norm_num
private theorem prime_8101 : Nat.Prime 8101 := by norm_num
private theorem prime_8191 : Nat.Prime 8191 := by norm_num
private theorem prime_8963 : Nat.Prime 8963 := by norm_num
private theorem prime_8971 : Nat.Prime 8971 := by norm_num
private theorem prime_11621 : Nat.Prime 11621 :=
  certify_prime 11621 9015 9 332 [2, 2, 83] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_2, prime_83, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_12239 : Nat.Prime 12239 :=
  certify_prime 12239 7617 8 211 [211] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_211, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14713 : Nat.Prime 14713 :=
  certify_prime 14713 4396 10 613 [613] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_613, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_15643 : Nat.Prime 15643 :=
  certify_prime 15643 7399 8 158 [2, 79] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_79, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_21821 : Nat.Prime 21821 :=
  certify_prime 21821 1168 11 1091 [1091] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1091, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_37967 : Nat.Prime 37967 :=
  certify_prime 37967 17756 9 463 [463] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_463, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_40949 : Nat.Prime 40949 :=
  certify_prime 40949 29331 9 353 [353] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_353, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_52673 : Nat.Prime 52673 :=
  certify_prime 52673 36491 10 823 [823] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_823, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_55457 : Nat.Prime 55457 :=
  certify_prime 55457 44474 11 1733 [1733] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1733, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_73961 : Nat.Prime 73961 :=
  certify_prime 73961 5676 11 1849 [43, 43] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_43, prime_43, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_75403 : Nat.Prime 75403 :=
  certify_prime 75403 65269 10 531 [3, 3, 59] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3, prime_3, prime_59, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_81197 : Nat.Prime 81197 :=
  certify_prime 81197 64180 9 383 [383] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_383, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_121369 : Nat.Prime 121369 :=
  certify_prime 121369 49099 9 389 [389] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_389, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_129401 : Nat.Prime 129401 :=
  certify_prime 129401 10312 10 647 [647] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_647, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_174763 : Nat.Prime 174763 :=
  certify_prime 174763 113642 9 511 [7, 73] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_7, prime_73, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_220553 : Nat.Prime 220553 :=
  certify_prime 220553 45239 11 1451 [1451] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1451, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_258803 : Nat.Prime 258803 :=
  certify_prime 258803 4 17 129401 [129401] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_129401, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_335567 : Nat.Prime 335567 :=
  certify_prime 335567 100770 12 2179 [2179] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2179, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_414991 : Nat.Prime 414991 :=
  certify_prime 414991 234897 10 783 [3, 3, 3, 29] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3, prime_3, prime_3, prime_29, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_699053 : Nat.Prime 699053 :=
  certify_prime 699053 16 18 174763 [174763] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_174763, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1331299 : Nat.Prime 1331299 :=
  certify_prime 1331299 262144 17 73961 [73961] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_73961, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1441883 : Nat.Prime 1441883 :=
  certify_prime 1441883 782246 16 55457 [55457] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_55457, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1562887 : Nat.Prime 1562887 :=
  certify_prime 1562887 578842 13 6679 [6679] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_6679, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1896229 : Nat.Prime 1896229 :=
  certify_prime 1896229 137776 16 52673 [52673] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_52673, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2489947 : Nat.Prime 2489947 :=
  certify_prime 2489947 64 19 414991 [414991] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_414991, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2749447 : Nat.Prime 2749447 :=
  certify_prime 2749447 535659 15 21821 [21821] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_21821, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2796203 : Nat.Prime 2796203 :=
  certify_prime 2796203 1804337 11 2047 [23, 89] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_23, prime_89, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_4506937 : Nat.Prime 4506937 :=
  certify_prime 4506937 1124666 15 26827 [139, 193] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_139, prime_193, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_14102411 : Nat.Prime 14102411 :=
  certify_prime 14102411 6288457 13 6947 [6947] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_6947, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_18754643 : Nat.Prime 18754643 :=
  certify_prime 18754643 2816039 16 40949 [40949] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_40949, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_19628971 : Nat.Prime 19628971 :=
  certify_prime 19628971 1598816 14 8963 [8963] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_8963, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_35679139 : Nat.Prime 35679139 :=
  certify_prime 35679139 26482603 14 8403 [3, 2801] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3, prime_2801, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_56409643 : Nat.Prime 56409643 :=
  certify_prime 56409643 53217898 14 14713 [14713] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_14713, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_67254877 : Nat.Prime 67254877 :=
  certify_prime 67254877 39290922 14 9873 [3, 3, 1097] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3, prime_3, prime_1097, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_104124649 : Nat.Prime 104124649 :=
  certify_prime 104124649 86338154 16 39803 [53, 751] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_53, prime_751, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_251906329 : Nat.Prime 251906329 :=
  certify_prime 251906329 246226614 15 17928 [2, 2, 2, 3, 3, 3, 83] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_2, prime_2, prime_3, prime_3, prime_3, prime_83, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_420778751 : Nat.Prime 420778751 :=
  certify_prime 420778751 174061839 16 48089 [19, 2531] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_19, prime_2531, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_529510939 : Nat.Prime 529510939 :=
  certify_prime 529510939 113130690 18 258803 [258803] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_258803, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_611065913 : Nat.Prime 611065913 :=
  certify_prime 611065913 266593942 17 75403 [75403] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_75403, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_715827883 : Nat.Prime 715827883 :=
  certify_prime 715827883 308386926 16 49981 [151, 331] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_151, prime_331, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_974510869 : Nat.Prime 974510869 :=
  certify_prime 974510869 617617794 21 1331299 [1331299] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1331299, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1591582393 : Nat.Prime 1591582393 :=
  certify_prime 1591582393 1471264942 18 171359 [349, 491] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_349, prime_491, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2030149279 : Nat.Prime 2030149279 :=
  certify_prime 2030149279 1665343656 16 49761 [3, 3, 3, 19, 97] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3, prime_3, prime_3, prime_19, prime_97, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3853149761 : Nat.Prime 3853149761 :=
  certify_prime 3853149761 93735025 18 230080 [2, 2, 2, 2, 2, 2, 5, 719] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_5, prime_719, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_11281292593 : Nat.Prime 11281292593 :=
  certify_prime 11281292593 7384169134 21 1441883 [1441883] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1441883, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_18533742247 : Nat.Prime 18533742247 :=
  certify_prime 18533742247 3936126951 21 1896229 [1896229] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1896229, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_33057806959 : Nat.Prime 33057806959 :=
  certify_prime 33057806959 25789327052 18 220553 [220553] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_220553, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_58745093521 : Nat.Prime 58745093521 :=
  certify_prime 58745093521 41471655129 19 358672 [2, 2, 2, 2, 29, 773] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_2, prime_2, prime_2, prime_29, prime_773, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_71925114571 : Nat.Prime 71925114571 :=
  certify_prime 71925114571 47851371169 19 405985 [5, 81197] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_5, prime_81197, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_77158673929 : Nat.Prime 77158673929 :=
  certify_prime 77158673929 19746619458 20 699053 [699053] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_699053, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_88114244437 : Nat.Prime 88114244437 :=
  certify_prime 88114244437 82355390884 22 2489947 [2489947] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2489947, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_165768537521 : Nat.Prime 165768537521 :=
  certify_prime 165768537521 148744090248 20 678445 [5, 47, 2887] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_5, prime_47, prime_2887, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_197002597249 : Nat.Prime 197002597249 :=
  certify_prime 197002597249 66269524965 21 1487744 [2, 2, 2, 2, 2, 2, 2, 59, 197] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_2, prime_59, prime_197, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_219256122131 : Nat.Prime 219256122131 :=
  certify_prime 219256122131 111158934825 20 671134 [2, 335567] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2, prime_335567, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_415141630193 : Nat.Prime 415141630193 :=
  certify_prime 415141630193 371407806377 28 251906329 [251906329] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_251906329, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_609216967367 : Nat.Prime 609216967367 :=
  certify_prime 609216967367 561282861341 22 2749447 [2749447] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2749447, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1275445943747 : Nat.Prime 1275445943747 :=
  certify_prime 1275445943747 1018487873436 22 2778253 [227, 12239] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_227, prime_12239, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2812085643403 : Nat.Prime 2812085643403 :=
  certify_prime 2812085643403 1377971267143 25 19628971 [19628971] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_19628971, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_2932031007403 : Nat.Prime 2932031007403 :=
  certify_prime 2932031007403 536295307752 21 1826203 [337, 5419] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_337, prime_5419, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_11248342573613 : Nat.Prime 11248342573613 :=
  certify_prime 11248342573613 16 42 2812085643403 [2812085643403] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2812085643403, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_13562889751591 : Nat.Prime 13562889751591 :=
  certify_prime 13562889751591 7085582534391 23 7868429 [503, 15643] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_503, prime_15643, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_18717738334417 : Nat.Prime 18717738334417 :=
  certify_prime 18717738334417 10411130086296 23 4747591 [23, 151, 1367] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_23, prime_151, prime_1367, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_28059810762433 : Nat.Prime 28059810762433 :=
  certify_prime 28059810762433 36120752308 27 67254877 [67254877] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_67254877, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_116503103764643 : Nat.Prime 116503103764643 :=
  certify_prime 116503103764643 65489195555553 35 18533742247 [18533742247] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_18533742247, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_206487726925483 : Nat.Prime 206487726925483 :=
  certify_prime 206487726925483 51630314293860 30 611065913 [611065913] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_611065913, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_242099935645987 : Nat.Prime 242099935645987 :=
  certify_prime 242099935645987 186518681366362 37 71925114571 [71925114571] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_71925114571, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_436199348634773 : Nat.Prime 436199348634773 :=
  certify_prime 436199348634773 298200398616423 40 609216967367 [609216967367] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_609216967367, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1238926361552897 : Nat.Prime 1238926361552897 :=
  certify_prime 1238926361552897 437771075092802 32 3853149761 [3853149761] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_3853149761, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_59649589127497217 : Nat.Prime 59649589127497217 :=
  certify_prime 59649589127497217 20416608684428934 47 116503103764643 [116503103764643] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_116503103764643, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_768614336404564651 : Nat.Prime 768614336404564651 :=
  certify_prime 768614336404564651 689526141571250481 31 1650622525 [5, 5, 151, 331, 1321] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_5, prime_5, prime_151, prime_331, prime_1321, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_3011347479614249131 : Nat.Prime 3011347479614249131 :=
  certify_prime 3011347479614249131 2284159686420162591 37 88114244437 [88114244437] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_88114244437, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_57912614113275649087721 : Nat.Prime 57912614113275649087721 :=
  certify_prime 57912614113275649087721 12190088266157509011350 44 11248342573613 [11248342573613] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_11248342573613, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_201487636602438195784363 : Nat.Prime 201487636602438195784363 :=
  certify_prime 201487636602438195784363 54952312660306887436147 42 2714978531149 [2731, 8191, 121369] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_2731, prime_8191, prime_121369, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1511103107581937986112879 : Nat.Prime 1511103107581937986112879 :=
  certify_prime 1511103107581937986112879 603002392400423546126541 49 436199348634773 [436199348634773] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_436199348634773, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5143794978208916904728240117 : Nat.Prime 5143794978208916904728240117 :=
  certify_prime 5143794978208916904728240117 2590419672512950329890085511 81 1511103107581937986112879 [1511103107581937986112879] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_1511103107581937986112879, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_845100400152152934331135470251 : Nat.Prime 845100400152152934331135470251 :=
  certify_prime 845100400152152934331135470251 364285090198641746324982930783 50 1101160828846081 [31, 601, 1801, 4051, 8101] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_31, prime_601, prime_1801, prime_4051, prime_8101, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_56713727820156410577229101238628035243 : Nat.Prime 56713727820156410577229101238628035243 :=
  certify_prime 56713727820156410577229101238628035243 22445624994803253486401677233366892811 64 10286240331776795851 [73, 337, 5419, 77158673929] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_73, prime_337, prime_5419, prime_77158673929, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_146015998229939627978883160681418486308944251 : Nat.Prime 146015998229939627978883160681418486308944251 :=
  certify_prime 146015998229939627978883160681418486308944251 138564684047536938808248648511734732808035096 93 5143794978208916904728240117 [5143794978208916904728240117] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_5143794978208916904728240117, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_62357403192785191176690552862561408838653121833643 : Nat.Prime 62357403192785191176690552862561408838653121833643 :=
  certify_prime 62357403192785191176690552862561408838653121833643 10546183583615840104237053879702988106041789652277 83 9671406556917033397649407 [167, 57912614113275649087721] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_167, prime_57912614113275649087721, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_1046183622564446793972631570534611069350392574077339085483 : Nat.Prime 1046183622564446793972631570534611069350392574077339085483 :=
  certify_prime 1046183622564446793972631570534611069350392574077339085483 646112928583677052611898756383111097621221597313802241318 95 39280441970271533045495476811 [31, 420778751, 3011347479614249131] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_31, prime_420778751, prime_3011347479614249131, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_267823007376498379256993682056860433753700498963798805883563 : Nat.Prime 267823007376498379256993682056860433753700498963798805883563 :=
  certify_prime 267823007376498379256993682056860433753700498963798805883563 148775995253797823270990179429105773305910247086630890419686 100 813078539386368699308327788069 [19, 5347, 33057806959, 242099935645987] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_19, prime_5347, prime_33057806959, prime_242099935645987, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)
private theorem prime_5058345723951854688505665428846313806490903121677364358901199128608233 : Nat.Prime 5058345723951854688505665428846313806490903121677364358901199128608233 :=
  certify_prime 5058345723951854688505665428846313806490903121677364358901199128608233 2437484539062283177949869239612279133124779767741141875853916479019011 147 146015998229939627978883160681418486308944251 [146015998229939627978883160681418486308944251] (by decide) (by decide)
    (by simp only [List.forall_mem_cons]; exact ⟨prime_146015998229939627978883160681418486308944251, List.forall_mem_nil _⟩)
    (by decide +kernel) (by decide +kernel)

/-- Gerhardt's 31 excluded odd-multiple classes, independently certified from the balance. -/
theorem extra_indices {a : ℕ} {U : Finset ℕ} (pr : ∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧ p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (E : (2^a+1)*2^22*(∏ p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏ p∈U,p)) :
    ∀ d ∈ ({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256} : Finset ℕ), a%(2*d)≠d := by
  have sup : ∀ q∈U,q.Prime := fun q h => (pr q h).1
  have start {p d : ℕ} (hp : p.Prime) (reg : ¬p∣2*(3^8*11*31))
      (dv : p∣2^d+1) (res : a%(2*d)=d) : p∈U :=
    source_member sup E hp reg (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dv.trans (lift_index res)) _) _)
  have nextPrime {p q : ℕ} (hp : p.Prime) (reg : ¬p∣2*(3^8*11*31))
      (dv : p∣q+1) (hq : q∈U) : p∈U :=
    source_member sup E hp reg (dvd_mul_of_dvd_right (dv.trans (Finset.dvd_prod_of_mem (fun r : ℕ => r+1) hq)) _)
  have endPath {p : ℕ} (bad : p=43 ∨ p∈({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) (hp : p∈U) : False :=
    bad.elim (pr p hp).2.2.2.2.1 (pr p hp).2.2.2.2.2
  intro d hd bad
  simp only [Finset.mem_insert,Finset.mem_singleton] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact endPath (by decide) (start prime_43 (by decide) (by decide) bad)
  · exact endPath (by decide) (nextPrime prime_43 (by decide) (by decide) (start prime_257 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_43 (by decide) (by decide) (start prime_2796203 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_59 (by decide) (by decide) (start prime_715827883 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (nextPrime prime_83 (by decide) (by decide) (start prime_2932031007403 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (start prime_165768537521 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_29 (by decide) (by decide) (nextPrime prime_1275445943747 (by decide) (by decide) (start prime_28059810762433 (by decide) (by decide) bad))))
  · exact endPath (by decide) (nextPrime prime_13 (by decide) (by decide) (nextPrime prime_2833 (by decide) (by decide) (start prime_768614336404564651 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_17 (by decide) (by decide) (nextPrime prime_2243 (by decide) (by decide) (nextPrime prime_8971 (by decide) (by decide) (nextPrime prime_14102411 (by decide) (by decide) (start prime_56409643 (by decide) (by decide) bad)))))
  · exact endPath (by decide) (nextPrime prime_43 (by decide) (by decide) (start prime_201487636602438195784363 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (start prime_529510939 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_19 (by decide) (by decide) (start prime_845100400152152934331135470251 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_974510869 (by decide) (by decide) (start prime_415141630193 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (start prime_104124649 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (nextPrime prime_251 (by decide) (by decide) (start prime_56713727820156410577229101238628035243 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (nextPrime prime_37967 (by decide) (by decide) (nextPrime prime_13562889751591 (by decide) (by decide) (start prime_59649589127497217 (by decide) (by decide) bad))))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_419 (by decide) (by decide) (start prime_1591582393 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_17 (by decide) (by decide) (start prime_4506937 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (nextPrime prime_2351 (by decide) (by decide) (start prime_18717738334417 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_13 (by decide) (by decide) (start prime_11281292593 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_17 (by decide) (by decide) (nextPrime prime_67 (by decide) (by decide) (start prime_62357403192785191176690552862561408838653121833643 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_359 (by decide) (by decide) (start prime_58745093521 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_19 (by decide) (by decide) (start prime_1046183622564446793972631570534611069350392574077339085483 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (start prime_35679139 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (start prime_197002597249 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_197002597249 (by decide) (by decide) (start prime_267823007376498379256993682056860433753700498963798805883563 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_43 (by decide) (by decide) (start prime_4643 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_2030149279 (by decide) (by decide) (start prime_219256122131 (by decide) (by decide) bad)))
  · exact endPath (by decide) (nextPrime prime_5 (by decide) (by decide) (nextPrime prime_29 (by decide) (by decide) (nextPrime prime_347 (by decide) (by decide) (nextPrime prime_1562887 (by decide) (by decide) (start prime_18754643 (by decide) (by decide) bad)))))
  · exact endPath (by decide) (nextPrime prime_7 (by decide) (by decide) (start prime_5058345723951854688505665428846313806490903121677364358901199128608233 (by decide) (by decide) bad))
  · exact endPath (by decide) (nextPrime prime_13 (by decide) (by decide) (nextPrime prime_11621 (by decide) (by decide) (nextPrime prime_206487726925483 (by decide) (by decide) (start prime_1238926361552897 (by decide) (by decide) bad))))

end Forest31Team

/- A finite upper bound for the next prime in an odd residual support, in terms
of the two integers of its balance equation. -/
namespace Forest31Bound
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen two_pow_of_no_odd_prime)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti one_add_le_B tail_bound)


private theorem count_prime_factors (S : Finset ℕ) (f : ℕ → ℕ)
    (pr : ∀ p ∈ S, (f p).Prime) : (∏ p ∈ S, f p).primeFactorsList.length = S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S off ih =>
    have fp := pr p (mem_insert_self ..)
    have fs (q : ℕ) (hq : q ∈ S) := pr q (mem_insert_of_mem hq)
    rw [prod_insert off, card_insert_of_notMem off]
    have perm := Nat.perm_primeFactorsList_mul fp.ne_zero
      (Finset.prod_ne_zero_iff.mpr (fun q hq => (fs q hq).ne_zero))
    simpa [Nat.primeFactorsList_prime fp, ih fs, Nat.add_comm] using perm.length_eq

private theorem charged {D a b : ℕ} {U S : Finset ℕ}
    (hD : 0<D) (cop : ∀ p∈U, D.Coprime p) (sub : S⊆U)
    (root : ∀ p∈S, ∃ q, q.Prime ∧ q≠2 ∧ q∣D ∧ q∣p+1)
    (bal : (2^a+1)*2^b*(∏ p∈U,(p+1)) = 2^a*D*(∏ p∈U,p)) :
    S.card ≤ D.primeFactorsList.length := by
  classical
  let f (p : ℕ) := if h : p∈S then Classical.choose (root p h) else 1
  have hf (p : ℕ) (h : p∈S) : (f p).Prime ∧ f p≠2 ∧ f p∣D ∧ f p∣p+1 := by
    simpa [f,h] using Classical.choose_spec (root p h)
  let v := ∏ p∈S, f p
  have one : v ∣ ∏ p∈U,(p+1) :=
    (prod_dvd_prod_of_dvd f (fun p => p+1) (fun p h => (hf p h).2.2.2)).trans
      (prod_dvd_prod_of_subset S U _ sub)
  have dv : v ∣ 2^a*D*(∏ p∈U,p) := bal ▸ one.mul_left _
  have prim : ∀ p∈S, (f p).Prime := fun p h => (hf p h).1
  have odd : v.Coprime 2 := Nat.Coprime.prod_left fun p h =>
    (Nat.coprime_primes (prim p h) Nat.prime_two).mpr (hf p h).2.1
  have rest : v.Coprime (∏ p∈U,p) := Nat.Coprime.prod_left fun p h =>
    Nat.Coprime.prod_right fun q hq => (cop q hq).coprime_dvd_left ((hf p h).2.2.1)
  have dvD : v ∣ D := (odd.pow_right a).dvd_of_dvd_mul_left (rest.dvd_of_dvd_mul_right dv)
  have le := (Nat.primeFactorsList_sublist_of_dvd dvD hD.ne').length_le
  rwa [show v.primeFactorsList.length=S.card from count_prime_factors S f prim] at le

private theorem dyadic_spacing {p q : ℕ} (small : p<q)
    (hp : ∃ k:ℕ, p+1=2^k) (hq : ∃ k:ℕ, q+1=2^k) : 2*p+1≤q := by
  obtain ⟨k,hk⟩ := hp
  obtain ⟨j,hj⟩ := hq
  have lt : k<j := by
    by_contra! le
    have h := Nat.pow_le_pow_right (by decide : 0<2) le
    omega
  have bound := Nat.pow_le_pow_right (by decide : 0<2) (show k+1≤j by omega)
  rw [pow_succ] at bound
  omega

theorem forest_bound {U : Finset ℕ} {a b D m : ℕ}
    (hD : 0<D) (hm : 4 ≤ m) (prime : ∀ p∈U, p.Prime ∧ p≠2)
    (floor : ∀ p∈U, m ≤ p) (cop : ∀ p∈U, D.Coprime p)
    (bal : (2^a+1)*2^b*(∏ p∈U,(p+1)) = 2^a*D*(∏ p∈U,p)) :
    (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((2:ℚ)^(b+1)/D)*
      ((fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) m)^D.primeFactorsList.length * (((m:ℚ)+1)/(m-3)) := by
  classical
  have E : (2^a+1)*2^(b+1)*(∏ p∈U,(p+1))=2^(a+1)*D*(∏ p∈U,p) := by
    rw [pow_succ,pow_succ]
    linear_combination 2*bal
  obtain ⟨L,sub,roots,weight⟩ := master_gen (N:=D.primeFactors) prime
    (fun c hc cd => Nat.mem_primeFactors.mpr ⟨hc,cd,hD.ne'⟩) hD E (fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1))
    (fun p hp => ⟨one_add_le_B (prime p hp).1.two_le, le_rfl⟩)
    (fun _ _ _ _ _ _ ne => False.elim (ne rfl))
  let M := L.filter (fun p => ∃ k:ℕ, p+1=2^k)
  let S := L.filter (fun p => ¬∃ k:ℕ, p+1=2^k)
  have cs : S.card≤D.primeFactorsList.length := by
    apply charged hD cop ((filter_subset _ _).trans sub) _ bal
    intro p hp
    obtain ⟨hl,no⟩ := mem_filter.mp hp
    by_contra! fail
    apply no
    apply two_pow_of_no_odd_prime
    intro q hq htwo hdiv
    have mbr := roots p hl q hq htwo hdiv
    exact fail q hq htwo (Nat.mem_primeFactors.mp mbr).2.1 hdiv
  have cap1 : 1 ≤ (fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) m := by
    have zm : (4:ℚ)≤ m := by exact_mod_cast hm
    exact (le_div_iff₀ (show (0:ℚ) < m-1 by linarith)).mpr (by linarith)
  have positive {p : ℕ} (h : p∈L) : 0≤ (fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) p := by
    have : (2:ℚ)≤ p := by exact_mod_cast (prime p (sub h)).1.two_le
    exact div_nonneg (by positivity) (by linarith)
  have charged_prod : (∏ p∈S,(fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) p)≤((fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) m)^D.primeFactorsList.length := calc
    _ ≤ ∏ _p∈S,(fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) m := prod_le_prod (fun p h => positive (mem_filter.mp h).1)
      (fun p h => B_anti (by omega : 2 ≤ m) (floor p (sub (mem_filter.mp h).1)))
    _ = _ ^ S.card := prod_const ..
    _ ≤ _ := pow_le_pow_right₀ cap1 cs
  have pure_prod : (∏ p∈M,(fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) p)≤((m:ℚ)+1)/(m-3) :=
    tail_bound M.card M m rfl hm (fun p h => floor p (sub (mem_filter.mp h).1))
      (fun p h q hq lt => dyadic_spacing lt (mem_filter.mp h).2 (mem_filter.mp hq).2)
  have prodall := mul_le_mul charged_prod pure_prod
    (prod_nonneg (fun p h => positive (mem_filter.mp h).1)) (pow_nonneg (by linarith) _)
  have split := prod_filter_mul_prod_filter_not L (fun p => ∃ k:ℕ, p+1=2^k) (fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1))
  change (∏ p∈M,(fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) p)*(∏ p∈S,(fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) p)=_ at split
  rw [mul_comm] at split
  rw [split] at prodall
  push_cast at weight
  change (2:ℚ) ≤ (1+1/(2:ℚ)^a)*((2:ℚ)^(b+1)/D)*(∏ q ∈ L, (fun q : ℕ => ((q : ℚ)+1)/((q : ℚ)-1)) q) at weight
  calc (2:ℚ) ≤ _ := weight
       _ ≤ _ := by rw [mul_assoc ((1+1/(2:ℚ)^a)*_)]; exact mul_le_mul_of_nonneg_left prodall (by positivity)

/-- The inverse of the geometric tail loses at most the sum of the individual
reciprocal losses. -/
private theorem inverse_loss {x : ℚ} (hx : 4≤x) (k : ℕ) :
    1-(2*(k:ℚ)+4)/(x+1) ≤ ((x-1)/(x+1))^k*((x-3)/(x+1)) := by
  let A := (x-1)/(x+1)
  let B := (x-3)/(x+1)
  have xp : 0<x+1 := by linarith
  have ha : 0≤A := div_nonneg (by linarith) xp.le
  have upper : A≤1 := (div_le_one xp).mpr (by linarith)
  have hb : B≤1 := (div_le_one xp).mpr (by linarith)
  have hb' := mul_le_mul_of_nonneg_right (pow_le_one₀ ha upper (n:=k))
    (sub_nonneg.mpr hb)
  have bern := one_add_mul_sub_le_pow (show -1≤A by linarith) k
  have ident : (1:ℚ)-(2*(k:ℚ)+4)/(x+1) = 1 + (k:ℚ)*(A-1) - (1-B) := by
    dsimp [A,B]
    field_simp
    ring
  rw [ident]
  change _ ≤ A^k*B
  linarith

theorem next_upper {U : Finset ℕ} {a b D m : ℕ}
    (hD : 0<D) (hm : 4 ≤ m) (ba : b<a) (prime : ∀ p∈U, p.Prime ∧ p≠2)
    (floor : ∀ p∈U, m ≤ p) (cop : ∀ p∈U, D.Coprime p)
    (bal : (2^a+1)*2^b*(∏ p∈U,(p+1)) = 2^a*D*(∏ p∈U,p)) :
    (m+1)*(2*D) ≤ (m+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) := by
  let k := D.primeFactorsList.length
  let z : ℚ := (2:ℚ)^(b+1)
  let x : ℚ := m
  have hx : 4≤x := by dsimp [x]; exact_mod_cast hm
  have xd : (0:ℚ)<D := by exact_mod_cast hD
  have zp : 0<z := by dsimp [z]; positivity
  have x1 : 0<x+1 := by linarith
  have xm : 0<x-1 := by linarith
  have xt : 0<x-3 := by linarith
  let S := ((x+1)/(x-1))^k*((x+1)/(x-3))
  let T := ((x-1)/(x+1))^k*((x-3)/(x+1))
  have st : S*T=1 := by
    dsimp [S,T]
    rw [show ∀ A B C D : ℚ, A*B*(C*D)=(A*C)*(B*D) by intros; ring, ← mul_pow]
    have h : ((x+1)/(x-1))*((x-1)/(x+1))=1 := by field_simp
    rw [h,one_pow,one_mul]
    field_simp
  have non : 0≤T := by dsimp [T]; positivity
  have nonS : 0≤S := by dsimp [S]; positivity
  have aexp : z ≤ (2:ℚ)^a := pow_le_pow_right₀ (by norm_num) ba
  have weight := forest_bound hD hm prime floor cop bal
  change (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(z/D)*_ * _ at weight
  rw [mul_assoc ((1+1/(2:ℚ)^a)*(z/D))] at weight
  change (2:ℚ) ≤ (1+1/(2:ℚ)^a)*(z/D)*S at weight
  have cap : (2:ℚ) ≤ ((z+1)/D)*S := calc
    _ ≤ _ := weight
    _ ≤ (1+1/z)*(z/D)*S := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (add_le_add_right (one_div_le_one_div_of_le zp aexp) 1)
        (div_nonneg zp.le xd.le)) nonS
    _ = _ := by field_simp
  have wt := mul_le_mul_of_nonneg_right cap non
  rw [mul_assoc, st, mul_one] at wt
  have up : (2:ℚ)*T*D ≤ z+1 := (le_div_iff₀ xd).mp wt
  have low := inverse_loss hx k
  change _ ≤ T at low
  have both := (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left low (by norm_num : (0:ℚ)≤2)) xd.le).trans up
  have lt := mul_le_mul_of_nonneg_right both x1.le
  have alg : (2*(1-(2*(k:ℚ)+4)/(x+1))*(D:ℚ))*(x+1)
      = (x+1)*(2*D)-4*D*((k:ℚ)+2) := by field_simp; ring
  rw [alg] at lt
  have result : (x+1)*(2*(D:ℚ)) ≤ (x+1)*(z+1)+4*D*((k:ℚ)+2) := by linarith
  dsimp only [x,z,k] at result
  exact_mod_cast result

end Forest31Bound

/- Finite increasing-prime descent for the normalized exponent-thirteen balance. -/

namespace Forest31Prefix
open Finset

theorem positive_defect {a b D : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) : 2^b<D := by
  by_contra! low
  have monotone : (∏ q∈S,q) ≤ ∏ q∈S,(q+1) := Finset.prod_le_prod' fun q _ => Nat.le_succ q
  have pos : 0 < 2^b * ∏ q∈S,(q+1) := Nat.mul_pos (by positivity)
    (Finset.prod_pos fun q _ => Nat.succ_pos q)
  have bad : (2^a+1)*(2^b*∏ q∈S,(q+1)) ≤ 2^a*(2^b*∏ q∈S,(q+1)) := calc
    _ = 2^a*(D*∏ q∈S,q) := by simpa only [mul_assoc] using E
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul low monotone)
  exact (Nat.not_le_of_lt (Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) pos)) bad

theorem exponent_of_balance {a b D : ℕ} {S : Finset ℕ}
    (ha : 0<a) (oddD : Odd D) (pr : ∀ q∈S, q.Prime ∧ q≠2)
    (E : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) :
    a=b+∑ q∈S,(q+1).factorization 2 := by
  have tw : 2∣2^a := dvd_pow_self 2 (Nat.ne_of_gt ha)
  have oddF : ¬2∣2^a+1 := by omega
  have v := congrArg (fun z : ℕ => z.factorization 2) E
  have suc (q : ℕ) (_h : q∈S) : q+1≠0 := Nat.succ_ne_zero q
  have num : (∏ q∈S,(q+1)) ≠ 0 := Finset.prod_ne_zero_iff.mpr suc
  have den : (∏ q∈S,q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q h => (pr q h).1.ne_zero
  have dne : D≠0 := fun h => (by simp [h] at oddD)
  have zeros : (∑ q∈S,q.factorization 2) = 0 := Finset.sum_eq_zero fun q h =>
    Nat.factorization_eq_zero_of_not_dvd (fun div => (pr q h).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (pr q h).1).mp div).symm)
  simp only [Nat.factorization_mul (a:=(2^a+1)*2^b) (by positivity) num,
    Nat.factorization_mul (a:=2^a+1) (b:=2^b) (by positivity) (by positivity),
    Nat.factorization_mul (a:=2^a*D) (mul_ne_zero (by positivity) dne) den,
    Nat.factorization_mul (a:=2^a) (by positivity) dne, Finsupp.add_apply,
    Nat.factorization_prod_apply suc, Nat.factorization_prod_apply (fun q h => (pr q h).1.ne_zero),
    Nat.factorization_pow_self Nat.prime_two, Nat.factorization_eq_zero_of_not_dvd oddF,
    Nat.factorization_eq_zero_of_not_dvd oddD.not_two_dvd_nat, zeros, Nat.zero_add, Nat.add_zero] at v
  exact v.symm

theorem terminal {a b D : ℕ} (ha : 0<a) (oddD : Odd D)
    (E : (2^a+1)*2^b = 2^a*D) : a=b ∧ D=2^b+1 := by
  have e := exponent_of_balance (S:=∅) ha oddD (by simp) (by simpa using E)
  simp at e
  rw [e] at E
  exact ⟨e,Nat.eq_of_mul_eq_mul_left (by positivity : 0<2^b) ((Nat.mul_comm _ _).trans E).symm⟩

theorem next {a b D p : ℕ} {S : Finset ℕ}
    (oddD : Odd D) (pr : ∀ q∈S, q.Prime ∧ q≠2)
    (hp : p∈S) (least : ∀ q∈S,p≤q)
    (E : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) :
    ∃ k u : ℕ, 0<k ∧ Odd u ∧ p+1=2^k*u ∧ u∣D ∧ Odd (D/u*p) ∧
      (2^a+1)*2^(b+k)*(∏ q∈S.erase p,(q+1)) = 2^a*(D/u*p)*(∏ q∈S.erase p,q) ∧
      2^(b+k)<D/u*p ∧
      (D/u*p-2^(b+k))+D/u = 2^k*(D-2^b) ∧ D<(p+1)*(D-2^b) := by
  obtain ⟨k,u,off,shape⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=p+1) (by omega) 2 (by decide)
  have ou := ((Nat.prime_two.coprime_iff_not_dvd).mpr off).odd_of_left
  have op := (pr p hp).1.odd_of_ne_two (pr p hp).2
  have hk : 0<k := by
    by_contra! low
    have eq : k=0 := by omega
    simp only [eq,pow_zero,one_mul] at shape
    have op' := Nat.odd_iff.mp op
    have ou' := Nat.odd_iff.mp ou
    omega
  have upos : 0<u := by
    have un : u≠0 := fun e => off (e ▸ dvd_zero _)
    omega
  have powlo : 2≤2^k := by simpa using Nat.pow_le_pow_right (by decide : 0<2) hk
  have u_lt : u<p := by
    have u2 := Nat.mul_le_mul_right u powlo
    have pp := (pr p hp).1.two_le
    omega
  have cop : u.Coprime (∏ q∈S,q) := Nat.Coprime.prod_right fun q h =>
    (Nat.coprime_of_lt_prime (Nat.ne_of_gt upos) (lt_of_lt_of_le u_lt (least q h)) (pr q h).1).symm
  have div : u ∣ 2^a*D*(∏ q∈S,q) := by
    rw [←E]
    apply dvd_mul_of_dvd_right
    apply dvd_trans _ (Finset.dvd_prod_of_mem (fun q : ℕ => q+1) hp)
    rw [shape]
    exact dvd_mul_left _ _
  have ud : u∣D := (ou.coprime_two_right.pow_right a).dvd_of_dvd_mul_left
    (cop.dvd_of_dvd_mul_right div)
  have du : D/u*u=D := Nat.div_mul_cancel ud
  have coodd : Odd (D/u) := (Nat.odd_mul.mp (du.symm ▸ oddD)).1
  have raw := ThirteenEleven.erase_member_balance hp E
  have step : (2^a+1)*2^(b+k)*(∏ q∈S.erase p,(q+1)) = 2^a*(D/u*p)*(∏ q∈S.erase p,q) := by
    apply Nat.eq_of_mul_eq_mul_left upos
    calc
      _ = ((2^a+1)*2^b)*(p+1)*(∏ q∈S.erase p,(q+1)) := by rw [shape,pow_add]; ring
      _ = (2^a*D)*p*(∏ q∈S.erase p,q) := raw
      _ = _ := by
        conv_lhs => rw [←du]
        ring
  have old := positive_defect E
  have new := positive_defect step
  have update : (D/u*p)+D/u=2^k*D := calc
    _ = D/u*(p+1) := by ring
    _ = 2^k*(D/u*u) := by rw [shape]; ring
    _ = _ := by rw [du]
  have upd_old : 2^k*(D-2^b)+2^(b+k)=2^k*D := calc
    _ = 2^k*((D-2^b)+2^b) := by rw [pow_add]; ring
    _ = _ := by rw [Nat.sub_add_cancel old.le]
  have debt : (D/u*p-2^(b+k))+D/u=2^k*(D-2^b) := by omega
  have lower : D < (p+1)*(D-2^b) := calc
    _ = D/u*u := du.symm
    _ < (2^k*(D-2^b))*u := Nat.mul_lt_mul_of_pos_right (by omega) upos
    _ = _ := by rw [shape]; ring
  exact ⟨k,u,hk,ou,shape,ud,coodd.mul op,step,new,debt,lower⟩

theorem restore {a b D p k u : ℕ} {S : Finset ℕ} (hp : p∈S)
    (sh : p+1=2^k*u) (ud : u∣D)
    (E : (2^a+1)*2^(b+k)*(∏ q∈S.erase p,(q+1)) =
      2^a*(D/u*p)*(∏ q∈S.erase p,q)) :
    (2^a+1)*2^b*(∏ q∈S,(q+1))=2^a*D*(∏ q∈S,q) := by
  rw [←Finset.mul_prod_erase S (fun q : ℕ => q+1) hp,
      ←Finset.mul_prod_erase S (fun q : ℕ => q) hp]
  calc
    _ = u*((2^a+1)*2^(b+k)*(∏ q∈S.erase p,(q+1))) := by rw [sh,pow_add]; ring
    _ = u*(2^a*(D/u*p)*(∏ q∈S.erase p,q)) := by rw [E]
    _ = 2^a*(D/u*u)*(p*(∏ q∈S.erase p,q)) := by ring
    _ = _ := by rw [Nat.div_mul_cancel ud]

theorem canonical_shape {p k u : ℕ} (ou : Odd u) (sh : p+1=2^k*u) :
    (p+1).factorization 2=k ∧ (p+1)/2^k=u := by
  have un : u≠0 := fun e => (by simp [e] at ou)
  rw [sh,Nat.factorization_mul (by positivity) un,Finsupp.add_apply,
    Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd ou.not_two_dvd_nat]
  simp

theorem next_coprime {D p u : ℕ} {S : Finset ℕ}
    (pr : ∀ q∈S, q.Prime) (hp : p∈S) (ud : u∣D)
    (cop : ∀ q∈S, D.Coprime q) : ∀ q∈S.erase p, (D/u*p).Coprime q := by
  intro q hq
  obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hq
  exact ((cop q mem).coprime_dvd_left (Nat.div_dvd_of_dvd ud)).mul_left
    ((Nat.coprime_primes (pr p hp) (pr q mem)).mpr ne.symm)

theorem live_exponent {a b D : ℕ} {S : Finset ℕ}
    (ha : 0<a) (oddD : Odd D) (pr : ∀ q∈S, q.Prime ∧ q≠2) (live : S.Nonempty)
    (E : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) : b<a := by
  obtain ⟨k,u,hk,_,_,_,od,balance,_⟩ := next oddD pr (Finset.min'_mem S live)
    (fun q h => Finset.min'_le S q h) E
  have := exponent_of_balance ha od (fun q h => pr q (Finset.mem_of_mem_erase h)) balance
  omega

theorem initial_balance {a : ℕ} {S : Finset ℕ}
    (E : (2^a+1)*2^22*(∏ q∈S,(q+1)) = 2^(a+1)*(3^8*11*31)*(∏ q∈S,q)) :
    (2^a+1)*2^21*(∏ q∈S,(q+1)) = 2^a*2237301*(∏ q∈S,q) := by
  rw [pow_succ (2:ℕ) a] at E
  nlinarith only [E]

theorem dyadic_divisor {p k u D m : ℕ} (ou : Odd u)
    (shape : p+1=2^k*u) (ud : u∣D) (sm : p+1 < 2^(m+1)) : p+1∣2^m*D := by
  have un : 0<u := by
    have := Nat.odd_iff.mp ou
    omega
  have powlo : 2^k ≤ p+1 := shape ▸ Nat.le_mul_of_pos_right _ un
  have hkm : k ≤ m := by
    by_contra! too
    exact (Nat.not_le_of_lt sm) ((Nat.pow_le_pow_right (by decide : 0<2) too).trans powlo)
  rw [shape]
  exact mul_dvd_mul (pow_dvd_pow 2 hkm) ud

end Forest31Prefix

/- A finite exclusion of all increasing paths whose first prime is at least 71. -/

namespace Forest31Prefix
open Finset

theorem quotient_upper {a b D m : ℕ} {S : Finset ℕ} (hm : 4≤ m) (ab : b<a)
    (pr : ∀ q∈S,q.Prime ∧ q≠2) (least : ∀ q∈S,m≤q) (cop : ∀ q∈S,D.Coprime q)
    (E : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) :
    m+1 ≤ 4*D*(D.primeFactorsList.length+2)/(2*D-(2^(b+1)+1)) := by
  have hd := positive_defect E
  have hD : 0<D := lt_of_le_of_lt (Nat.zero_le _) hd
  have H := Forest31Bound.next_upper hD hm ab pr least cop E
  have pos : 0 < 2*D-(2^(b+1)+1) := by rw [pow_succ]; omega
  apply (Nat.le_div_iff_mul_le pos).mpr
  rw [Nat.mul_sub]
  omega

theorem updated_length {D u p : ℕ} (hD : 0<D) (dv : u∣D) (pp : p.Prime) :
    (D/u*p).primeFactorsList.length =
      D.primeFactorsList.length+1-u.primeFactorsList.length := by
  have hu : u≠0 := by rintro rfl; simp at dv; omega
  have hd : D/u≠0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd hD dv) (Nat.pos_of_ne_zero hu))
  have x := (Nat.perm_primeFactorsList_mul hd hu).length_eq
  have y := (Nat.perm_primeFactorsList_mul hd pp.ne_zero).length_eq
  rw [Nat.div_mul_cancel dv,List.length_append] at x
  rw [List.length_append,Nat.primeFactorsList_prime pp] at y
  simp only [List.length_cons,List.length_nil] at y
  omega

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem min_below_71 {a : ℕ} {U : Finset ℕ} (ha : 0<a)
    (pr : ∀ q∈U,q.Prime ∧ q≠2) (cop : ∀ q∈U,Nat.Coprime 2237301 q)
    (E : (2^a+1)*2^21*(∏ q∈U,(q+1)) = 2^a*2237301*(∏ q∈U,q)) :
    ∃ p∈U, p≤70 := by
  let rows : List (ℕ × ℕ × ℕ × ℕ) := [
    (71,3,9,2),(107,2,27,3),(127,7,1,0),(131,2,33,2),(191,6,3,1),(197,1,99,3),(241,1,121,2),
    (263,3,33,2),(283,2,71,1),(383,7,3,1),(431,4,27,3),(523,2,131,1),(557,1,279,3),
    (593,1,297,4),(641,1,321,2),(647,3,81,4),(743,3,93,2),(761,1,381,2),(787,2,197,1),
    (863,5,27,3),(967,3,121,2),(971,2,243,5),(991,5,31,1),(1051,2,263,1),(1151,7,9,2),(1181,1,591,2),
    (1187,2,297,4),(1277,1,639,3),(1283,2,321,2),(1451,2,363,3),(1487,4,93,2),(1523,2,381,2),
    (1531,2,383,1),(1571,2,393,2),(1583,4,99,3)]
  have valid : rows.all (fun t => decide (t.1+1=2^t.2.1*t.2.2.1 ∧ Odd t.2.2.1 ∧
      t.2.2.1.primeFactorsList.length=t.2.2.2))=true := by decide +kernel
  let bad : List ℕ := [5,7,13,17,19,23,29,37,41,43,47,53,59,61,67,79,83,89,97,103,109,113,137,139,157,163,173,181,193,199,211,227,229,239,269,271,281,293,307,331,337,367,379,439,499,547,577,601,607,619,661,691,727,811]
  have certified : bad.all (fun t => decide (1<t ∧ t.Coprime 2 ∧ t.Coprime 2237301))=true := by decide +kernel
  have separated : rows.all (fun t => bad.all (fun w => decide (¬t.1∣w)))=true := by decide +kernel
  let test := fun (p w : ℕ) =>
    if w=0 then decide (p∈rows.map Prod.fst)
    else if w%2=0 then decide (1<w/2 ∧ w/2<p ∧ w/2∣p)
    else decide (w/2∈bad ∧ w/2∣p+1)
  have use (p w : ℕ) (hp : p.Prime) (fac : ∀ r∈bad,¬r∣p+1)
      (passed : test p w=true) : p∈rows.map Prod.fst := by
    dsimp only [test] at passed
    split at passed
    · exact of_decide_eq_true passed
    · split at passed
      · obtain ⟨lo,hi,d⟩ := of_decide_eq_true passed
        rcases (Nat.dvd_prime hp).mp d with h|h <;> omega
      · obtain ⟨mem,dv⟩ := of_decide_eq_true passed
        exact (fac _ mem dv).elim
  have coverage (p : ℕ) (pl : 71≤p) (ph : p≤1640) (hp : p.Prime)
      (fac : ∀ r∈bad,¬r∣p+1) : p∈rows.map Prod.fst := by
    have cell (start len : ℕ) (ws : List ℕ) (hl : ws.length=len)
        (ck : ∀ i : Fin len,test (start+i.val) (ws[i.val]'(by rw [hl]; exact i.isLt))=true)
        (lo : start≤p) (hi : p<start+len) : p∈rows.map Prod.fst := by
      let i : Fin len := ⟨p-start,by omega⟩
      have e : start+i.val=p := by dsimp [i]; omega
      have res := ck i
      rw [e] at res
      exact use _ _ hp fac res
    by_cases q871 : p<871
    · by_cases q471 : p<471
      · by_cases q271 : p<271
        · by_cases q151 : p<151
          · by_cases q111 : p<111
            · exact cell 71 40 [0,4,75,4,6,4,14,4,11,4,6,4,15,4,10,4,6,4,11,4,14,4,6,4,10,4,15,4,6,4,35,4,27,4,6,4,0,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 111 40 [6,4,39,4,10,4,6,4,14,4,22,4,6,4,10,4,0,4,6,4,0,4,14,4,6,4,47,4,11,4,6,4,22,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q191 : p<191
            · exact cell 151 40 [39,4,6,4,10,4,159,4,6,4,14,4,83,4,6,4,15,4,26,4,6,4,59,4,10,4,6,4,11,4,15,4,6,4,10,4,22,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q231 : p<231
              · exact cell 191 40 [0,4,195,4,6,4,0,4,11,4,6,4,14,4,10,4,6,4,22,4,107,4,6,4,10,4,14,4,6,4,26,4,15,4,6,4,39,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 231 40 [6,4,27,4,10,4,6,4,11,4,0,4,6,4,10,4,26,4,6,4,15,4,22,4,6,4,87,4,14,4,6,4,0,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
        · by_cases q351 : p<351
          · by_cases q311 : p<311
            · exact cell 271 40 [35,4,6,4,10,4,279,4,6,4,95,4,0,4,6,4,14,4,34,4,6,4,15,4,10,4,6,4,26,4,14,4,6,4,10,4,15,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 311 40 [27,4,315,4,6,4,107,4,22,4,6,4,34,4,10,4,6,4,14,4,167,4,6,4,10,4,27,4,6,4,22,4,14,4,6,4,59,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q391 : p<391
            · exact cell 351 40 [6,4,119,4,10,4,6,4,11,4,38,4,6,4,10,4,47,4,6,4,14,4,35,4,6,4,26,4,11,4,6,4,0,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q431 : p<431
              · exact cell 391 40 [34,4,6,4,10,4,399,4,6,4,135,4,26,4,6,4,22,4,11,4,6,4,14,4,10,4,6,4,11,4,423,4,6,4,10,4,14,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 431 40 [0,4,15,4,6,4,38,4,11,4,6,4,75,4,10,4,6,4,11,4,22,4,6,4,10,4,459,4,6,4,15,4,59,4,6,4,27,4,14,4] (by decide) (by decide +kernel) (by omega) (by omega)
      · by_cases q671 : p<671
        · by_cases q551 : p<551
          · by_cases q511 : p<511
            · exact cell 471 40 [6,4,22,4,10,4,6,4,11,4,26,4,6,4,10,4,123,4,6,4,83,4,34,4,6,4,14,4,11,4,6,4,15,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 511 40 [14,4,6,4,10,4,22,4,6,4,59,4,0,4,6,4,34,4,46,4,6,4,26,4,10,4,6,4,14,4,543,4,6,4,10,4,275,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q591 : p<591
            · exact cell 551 40 [38,4,14,4,6,4,0,4,26,4,6,4,95,4,10,4,6,4,11,4,27,4,6,4,10,4,35,4,6,4,14,4,22,4,6,4,15,4,38,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q631 : p<631
              · exact cell 591 40 [6,4,0,4,10,4,6,4,11,4,15,4,6,4,10,4,39,4,6,4,26,4,615,4,6,4,207,4,11,4,6,4,14,4,10,4,6,4,34,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 631 40 [159,4,6,4,10,4,14,4,6,4,0,4,15,4,6,4,0,4,22,4,6,4,219,4,10,4,6,4,11,4,663,4,6,4,10,4,46,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
        · by_cases q751 : p<751
          · by_cases q711 : p<711
            · exact cell 671 40 [22,4,675,4,6,4,227,4,14,4,6,4,39,4,10,4,6,4,26,4,347,4,6,4,10,4,34,4,6,4,27,4,38,4,6,4,14,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 711 40 [6,4,46,4,10,4,6,4,11,4,14,4,6,4,10,4,15,4,6,4,34,4,735,4,6,4,22,4,11,4,6,4,0,4,10,4,6,4,14,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q791 : p<791
            · exact cell 751 40 [95,4,6,4,10,4,759,4,6,4,0,4,14,4,6,4,26,4,11,4,6,4,87,4,10,4,6,4,38,4,22,4,6,4,10,4,0,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q831 : p<831
              · exact cell 791 40 [14,4,26,4,6,4,15,4,34,4,6,4,22,4,10,4,6,4,11,4,15,4,6,4,10,4,38,4,6,4,275,4,207,4,6,4,47,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 831 40 [6,4,14,4,10,4,6,4,11,4,58,4,6,4,10,4,14,4,6,4,46,4,15,4,6,4,27,4,11,4,6,4,0,4,10,4,6,4,22,4] (by decide) (by decide +kernel) (by omega) (by omega)
    · by_cases q1271 : p<1271
      · by_cases q1071 : p<1071
        · by_cases q951 : p<951
          · by_cases q911 : p<911
            · exact cell 871 40 [26,4,6,4,10,4,879,4,6,4,15,4,27,4,6,4,75,4,14,4,6,4,38,4,10,4,6,4,58,4,34,4,6,4,10,4,455,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 911 40 [39,4,22,4,6,4,14,4,11,4,6,4,26,4,10,4,6,4,11,4,14,4,6,4,10,4,15,4,6,4,315,4,46,4,6,4,159,4,26,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q991 : p<991
            · exact cell 951 40 [6,4,107,4,10,4,6,4,14,4,62,4,6,4,10,4,0,4,6,4,0,4,14,4,6,4,327,4,22,4,6,4,83,4,10,4,6,4,46,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q1031 : p<1031
              · exact cell 991 40 [0,4,6,4,10,4,999,4,6,4,14,4,34,4,6,4,38,4,11,4,6,4,27,4,10,4,6,4,11,4,15,4,6,4,10,4,26,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 1031 40 [87,4,95,4,6,4,34,4,11,4,6,4,14,4,10,4,6,4,11,4,0,4,6,4,10,4,14,4,6,4,119,4,15,4,6,4,22,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
        · by_cases q1151 : p<1151
          · by_cases q1111 : p<1111
            · exact cell 1071 40 [6,4,58,4,10,4,6,4,26,4,46,4,6,4,10,4,35,4,6,4,15,4,1095,4,6,4,123,4,14,4,6,4,47,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 1111 40 [22,4,6,4,10,4,27,4,6,4,38,4,563,4,6,4,14,4,11,4,6,4,22,4,10,4,6,4,34,4,14,4,6,4,10,4,62,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q1191 : p<1191
            · exact cell 1151 40 [0,4,1155,4,6,4,26,4,38,4,6,4,195,4,10,4,6,4,14,4,587,4,6,4,10,4,22,4,6,4,0,4,14,4,6,4,0,4,58,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q1231 : p<1231
              · exact cell 1191 40 [6,4,399,4,10,4,6,4,22,4,1203,4,6,4,10,4,34,4,6,4,14,4,1215,4,6,4,15,4,46,4,6,4,35,4,10,4,6,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 1231 40 [15,4,6,4,10,4,1239,4,6,4,34,4,22,4,6,4,58,4,11,4,6,4,14,4,10,4,6,4,11,4,26,4,6,4,10,4,14,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
      · by_cases q1471 : p<1471
        · by_cases q1351 : p<1351
          · by_cases q1311 : p<1311
            · exact cell 1271 40 [62,4,38,4,6,4,0,4,11,4,6,4,0,4,10,4,6,4,11,4,35,4,6,4,10,4,119,4,6,4,15,4,327,4,6,4,219,4,14,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 1311 40 [6,4,26,4,10,4,6,4,11,4,1323,4,6,4,10,4,167,4,6,4,22,4,62,4,6,4,14,4,26,4,6,4,34,4,10,4,6,4,38,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q1391 : p<1391
            · exact cell 1351 40 [14,4,6,4,10,4,46,4,6,4,455,4,58,4,6,4,39,4,74,4,6,4,459,4,10,4,6,4,14,4,1383,4,6,4,10,4,38,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q1431 : p<1431
              · exact cell 1391 40 [26,4,14,4,6,4,22,4,11,4,6,4,46,4,10,4,6,4,11,4,34,4,6,4,10,4,26,4,6,4,14,4,179,4,6,4,15,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 1431 40 [6,4,479,4,10,4,6,4,11,4,22,4,6,4,10,4,363,4,6,4,0,4,1455,4,6,4,62,4,11,4,6,4,14,4,10,4,6,4,26,4] (by decide) (by decide +kernel) (by omega) (by omega)
        · by_cases q1551 : p<1551
          · by_cases q1511 : p<1511
            · exact cell 1471 40 [47,4,6,4,10,4,14,4,6,4,27,4,15,4,6,4,0,4,11,4,6,4,167,4,10,4,6,4,11,4,38,4,6,4,10,4,22,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · exact cell 1511 40 [15,4,34,4,6,4,74,4,14,4,6,4,0,4,10,4,6,4,22,4,0,4,6,4,10,4,58,4,6,4,46,4,387,4,6,4,14,4,11,4] (by decide) (by decide +kernel) (by omega) (by omega)
          · by_cases q1591 : p<1591
            · exact cell 1551 40 [6,4,15,4,10,4,6,4,11,4,14,4,6,4,10,4,15,4,6,4,0,4,22,4,6,4,38,4,11,4,6,4,0,4,10,4,6,4,14,4] (by decide) (by decide +kernel) (by omega) (by omega)
            · by_cases q1631 : p<1631
              · exact cell 1591 40 [74,4,6,4,10,4,35,4,6,4,179,4,14,4,6,4,135,4,11,4,6,4,539,4,10,4,6,4,11,4,1623,4,6,4,10,4,75,4,6,4] (by decide) (by decide +kernel) (by omega) (by omega)
              · exact cell 1631 10 [14,4,46,4,6,4,15,4,22,4] (by decide) (by decide +kernel) (by omega) (by omega)
  let bound := fun (b D n : ℕ) => 4*D*(n+2)/(2*D-(2^(b+1)+1))
  let check : ℕ → ℕ → ℕ → ℕ → ℕ → Bool := Nat.rec (fun _ _ _ _ => false)
    (fun _ recur b D n floor =>
      let cap := bound b D n
      decide (D≠2^b+1) && decide (cap≤1641) &&
        rows.all (fun t =>
          if floor<t.1 ∧ t.1+1≤cap ∧ D<(t.1+1)*(D-2^b) ∧ t.2.2.1∣D then
            recur (b+t.2.1) (D/t.2.2.1*t.1) (n+1-t.2.2.2) t.1
          else true))
  have sound (fuel b D n floor : ℕ) (S : Finset ℕ) (od : Odd D)
      (ps : ∀ q∈S,q.Prime ∧ q≠2) (cp : ∀ q∈S,D.Coprime q)
      (dd : ∀ r∈bad,r.Coprime D) (len : n=D.primeFactorsList.length) (fl : 70≤floor) (above : ∀ q∈S,floor<q)
      (bal : (2^a+1)*2^b*(∏ q∈S,(q+1)) = 2^a*D*(∏ q∈S,q)) :
      check fuel b D n floor ≠ true := by
    induction fuel generalizing b D n floor S with
    | zero => change false ≠ true; decide
    | succ fuel ih =>
      let cap := bound b D n
      intro hc
      change (decide (D≠2^b+1) && decide (cap≤1641) && rows.all _) = true at hc
      simp only [Bool.and_eq_true,decide_eq_true_eq] at hc
      obtain ⟨⟨ne,caple⟩,all⟩ := hc
      have live : S.Nonempty := by
        by_contra dead
        have empty := Finset.not_nonempty_iff_eq_empty.mp dead
        exact ne (terminal ha od (by simpa [empty] using bal)).2
      let p := S.min' live
      have pm : p∈S := Finset.min'_mem S live
      have least : ∀ q∈S,p≤q := fun q h => Finset.min'_le S q h
      have lp := above p pm
      have pp := (ps p pm).1
      have ea := live_exponent ha od ps live bal
      have cap1 : p+1 ≤ cap := by simpa only [cap,bound,len] using
        (quotient_upper (m:=p) (by omega) ea ps least cp bal)
      obtain ⟨k,u,hk,ou,sh,ud,od',bal',_,_,cut⟩ := next od ps pm least bal
      have allFactors (r : ℕ) (hr : r∈bad) : ¬r∣p+1 := by
        intro d
        rw [sh] at d
        obtain ⟨gt,cp2,_⟩ := of_decide_eq_true (List.all_eq_true.mp certified r hr)
        have rd := ((cp2.pow_right k).dvd_of_dvd_mul_left d).trans ud
        have self := (dd r hr).coprime_dvd_right rd
        have eq : r=1 := by simpa using self
        omega
      have member := coverage p (by omega) (by omega) pp allFactors
      obtain ⟨⟨q,j,v,c⟩,mem,eq⟩ := List.mem_map.mp member
      change q=p at eq
      subst q
      obtain ⟨sh',ov,vc⟩ := of_decide_eq_true (List.all_eq_true.mp valid (p,j,v,c) mem)
      obtain ⟨vk,vu⟩ := canonical_shape ou sh
      obtain ⟨vj,vv⟩ := canonical_shape ov sh'
      have jk : j=k := vj.symm.trans vk
      subst j
      have uv : v=u := vv.symm.trans vu
      subst v
      have hit := List.all_eq_true.mp all (p,k,u,c) mem
      change (if floor<p ∧ p+1≤cap ∧ D<(p+1)*(D-2^b) ∧ u∣D then
        check fuel (b+k) (D/u*p) (n+1-c) p else true)=true at hit
      rw [if_pos ⟨lp,cap1,cut,ud⟩] at hit
      apply ih (b:=b+k) (D:=D/u*p) (n:=n+1-c) (floor:=p) (S:=S.erase p) od'
        (fun q h => ps q (Finset.mem_of_mem_erase h))
        (next_coprime (fun q h => (ps q h).1) pm ud cp) _ _ (by omega) _ bal' hit
      · intro r hr
        have rho := of_decide_eq_true (List.all_eq_true.mp
          (List.all_eq_true.mp separated (p,k,u,c) mem) r hr)
        exact ((dd r hr).coprime_dvd_right (Nat.div_dvd_of_dvd ud)).mul_right
          (pp.coprime_iff_not_dvd.mpr rho).symm
      · change u.primeFactorsList.length=c at vc
        rw [len,←vc]
        exact (updated_length (lt_of_le_of_lt (Nat.zero_le _) (positive_defect bal)) ud pp).symm
      · intro q hq
        obtain ⟨nq,mq⟩ := Finset.mem_erase.mp hq
        exact lt_of_le_of_ne (least q mq) nq.symm
  by_contra! off
  have extend (i b D n f : ℕ) (xs : List (ℕ × ℕ × ℕ × ℕ))
      (good : D≠2^b+1 ∧ bound b D n ≤ 1641)
      (closed : ((rows.filter (fun t => decide (f<t.1 ∧ t.1+1≤bound b D n ∧
        D<(t.1+1)*(D-2^b) ∧ t.2.2.1∣D))).map
          (fun t => (b+t.2.1,D/t.2.2.1*t.1,n+1-t.2.2.2,t.1)))=xs)
      (down : ∀ t∈xs,check i t.1 t.2.1 t.2.2.1 t.2.2.2=true) : check (i+1) b D n f=true := by
    change (decide (D≠2^b+1) && decide (bound b D n≤1641) && rows.all _)=true
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨good,List.all_eq_true.mpr ?_⟩
    intro t ht
    by_cases h : f<t.1 ∧ t.1+1≤bound b D n ∧ D<(t.1+1)*(D-2^b) ∧ t.2.2.1∣D
    · simp only [h]
      apply down (b+t.2.1,D/t.2.2.1*t.1,n+1-t.2.2.2,t.1)
      rw [←closed]
      exact List.mem_map.mpr ⟨t,List.mem_filter.mpr ⟨ht,decide_eq_true h⟩,rfl⟩
    · simp only [h,if_false]
  have c71_107_127_131_191 : check 6 41 2245088466507 7 191=true := by decide +kernel
  have c71_107_127_131_283 : check 6 37 140556014163 7 283=true := by decide +kernel
  have c71_107_127_131_383 : check 6 42 4501931322891 7 383=true := by decide +kernel
  have c71_107_127_131_523 : check 6 37 140783494023 7 523=true := by decide +kernel
  have c71_107_127_131_557 : check 6 36 70399947973 5 557=true := by decide +kernel
  have c71_107_127_131_641 : check 6 36 70416485151 6 641=true := by decide +kernel
  have c71_107_127_131 : check 7 35 35263169631 7 131=true := by
    exact extend 6 35 35263169631 7 131 [(41,2245088466507,7,191),(37,140556014163,7,283),(42,4501931322891,7,383),(37,140783494023,7,523),(36,70399947973,5,557),(36,70416485151,6,641)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_107_127_131_191
      · exact c71_107_127_131_283
      · exact c71_107_127_131_383
      · exact c71_107_127_131_523
      · exact c71_107_127_131_557
      · exact c71_107_127_131_641)
  have c71_107_127_191 : check 7 39 565556636601 8 191=true := by decide +kernel
  have c71_107_127_197 : check 7 34 17676448899 6 197=true := by decide +kernel
  have c71_107_127_263 : check 7 36 70795523763 7 263=true := by decide +kernel
  have c71_107_127_283 : check 7 35 35407240209 8 283=true := by decide +kernel
  have c71_107_127_383 : check 7 40 1134074302713 8 383=true := by decide +kernel
  have c71_107_127_431 : check 7 37 141800413249 6 431=true := by decide +kernel
  have c71_107_127_557 : check 7 34 17734338039 6 557=true := by decide +kernel
  have c71_107_127_593 : check 7 34 17736267677 5 593=true := by decide +kernel
  have c71_107_127 : check 8 33 8883088533 8 127=true := by
    exact extend 7 33 8883088533 8 127 [(35,35263169631,7,131),(39,565556636601,8,191),(34,17676448899,6,197),(36,70795523763,7,263),(35,35407240209,8,283),(40,1134074302713,8,383),(37,141800413249,6,431),(34,17734338039,6,557),(34,17736267677,5,593)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_107_127_131
      · exact c71_107_127_191
      · exact c71_107_127_197
      · exact c71_107_127_263
      · exact c71_107_127_283
      · exact c71_107_127_383
      · exact c71_107_127_431
      · exact c71_107_127_557
      · exact c71_107_127_593)
  have c71_107_131 : check 8 28 277662753 6 131=true := by decide +kernel
  have c71_107_191 : check 8 32 4453201863 7 191=true := by decide +kernel
  have c71_107_197 : check 8 27 139184637 5 197=true := by decide +kernel
  have c71_107_263 : check 8 29 557445069 6 263=true := by decide +kernel
  have c71_107_283 : check 8 28 278797167 7 283=true := by decide +kernel
  have c71_107_383 : check 8 33 8929718919 7 383=true := by decide +kernel
  have c71_107_431 : check 8 30 1116538687 5 431=true := by decide +kernel
  have c71_107 : check 9 26 69945579 7 107=true := by
    exact extend 8 26 69945579 7 107 [(33,8883088533,8,127),(28,277662753,6,131),(32,4453201863,7,191),(27,139184637,5,197),(29,557445069,6,263),(28,278797167,7,283),(33,8929718919,7,383),(30,1116538687,5,431)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_107_127
      · exact c71_107_131
      · exact c71_107_191
      · exact c71_107_197
      · exact c71_107_263
      · exact c71_107_283
      · exact c71_107_383
      · exact c71_107_431)
  have c71_127_131_191_283 : check 6 41 2258091479871 9 283=true := by decide +kernel
  have c71_127_131_191_383 : check 6 46 72325420037847 9 383=true := by decide +kernel
  have c71_127_131_191_431 : check 6 43 9043300271631 7 431=true := by decide +kernel
  have c71_127_131_191_523 : check 6 41 2261746039491 9 523=true := by decide +kernel
  have c71_127_131_191_557 : check 6 40 1131004771641 7 557=true := by decide +kernel
  have c71_127_131_191_647 : check 6 42 4525147158349 6 647=true := by decide +kernel
  have c71_127_131_191 : check 7 39 566517650427 9 191=true := by
    exact extend 6 39 566517650427 9 191 [(41,2258091479871,9,283),(46,72325420037847,9,383),(43,9043300271631,7,431),(41,2261746039491,9,523),(40,1131004771641,7,557),(42,4525147158349,6,647)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_127_131_191_283
      · exact c71_127_131_191_383
      · exact c71_127_131_191_431
      · exact c71_127_131_191_523
      · exact c71_127_131_191_557
      · exact c71_127_131_191_647)
  have c71_127_131_283 : check 7 35 35467405443 9 283=true := by decide +kernel
  have c71_127_131_383 : check 7 40 1136001361851 9 383=true := by decide +kernel
  have c71_127_131_431 : check 7 37 142041365523 7 431=true := by decide +kernel
  have c71_127_131_523 : check 7 35 35524806903 9 523=true := by decide +kernel
  have c71_127_131_557 : check 7 34 17764472853 7 557=true := by decide +kernel
  have c71_127_131 : check 8 33 8898182991 9 131=true := by
    exact extend 7 33 8898182991 9 131 [(39,566517650427,9,191),(35,35467405443,9,283),(40,1136001361851,9,383),(37,142041365523,7,431),(35,35524806903,9,523),(34,17764472853,7,557)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_127_131_191
      · exact c71_127_131_283
      · exact c71_127_131_383
      · exact c71_127_131_431
      · exact c71_127_131_523
      · exact c71_127_131_557)
  have c71_127_191 : check 8 37 142710553161 10 191=true := by decide +kernel
  have c71_127_197 : check 8 32 4460412339 8 197=true := by decide +kernel
  have c71_127_263 : check 8 34 17864291043 9 263=true := by decide +kernel
  have c71_127_283 : check 8 33 8934537249 10 283=true := by decide +kernel
  have c71_127_383 : check 8 38 286168281993 10 383=true := by decide +kernel
  have c71_127_431 : check 8 35 35781412689 8 431=true := by decide +kernel
  have c71_127_557 : check 8 32 4475019879 8 557=true := by decide +kernel
  have c71_127 : check 9 31 2241527013 10 127=true := by
    exact extend 8 31 2241527013 10 127 [(33,8898182991,9,131),(37,142710553161,10,191),(32,4460412339,8,197),(34,17864291043,9,263),(33,8934537249,10,283),(38,286168281993,10,383),(35,35781412689,8,431),(32,4475019879,8,557)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_127_131
      · exact c71_127_191
      · exact c71_127_197
      · exact c71_127_263
      · exact c71_127_283
      · exact c71_127_383
      · exact c71_127_431
      · exact c71_127_557)
  have c71_131 : check 9 26 70064433 8 131=true := by decide +kernel
  have c71_191 : check 9 30 1123705143 9 191=true := by decide +kernel
  have c71_197 : check 9 25 35121357 7 197=true := by decide +kernel
  have c71_263 : check 9 27 140663709 8 263=true := by decide +kernel
  have c71_283 : check 9 26 70350687 9 283=true := by decide +kernel
  have c71_383 : check 9 31 2253293559 9 383=true := by decide +kernel
  have c71_431 : check 9 28 281743407 7 431=true := by decide +kernel
  have c71 : check 10 24 17649819 9 71=true := by
    exact extend 9 24 17649819 9 71 [(26,69945579,7,107),(31,2241527013,10,127),(26,70064433,8,131),(30,1123705143,9,191),(25,35121357,7,197),(27,140663709,8,263),(26,70350687,9,283),(31,2253293559,9,383),(28,281743407,7,431)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71_107
      · exact c71_127
      · exact c71_131
      · exact c71_191
      · exact c71_197
      · exact c71_263
      · exact c71_283
      · exact c71_383
      · exact c71_431)
  have c107 : check 10 23 8866341 8 107=true := by decide +kernel
  have c127 : check 10 28 284137227 11 127=true := by decide +kernel
  have c131 : check 10 23 8881407 9 131=true := by decide +kernel
  have c191 : check 10 27 142441497 10 191=true := by decide +kernel
  have c197 : check 10 22 4452003 8 197=true := by decide +kernel
  have c263 : check 10 24 17830611 9 263=true := by decide +kernel
  have c : check 11 21 2237301 10 70=true := by
    exact extend 10 21 2237301 10 70 [(24,17649819,9,71),(23,8866341,8,107),(28,284137227,11,127),(23,8881407,9,131),(27,142441497,10,191),(22,4452003,8,197),(24,17830611,9,263)] (by decide) (by decide +kernel) (by
      intro x hx
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      · exact c71
      · exact c107
      · exact c127
      · exact c131
      · exact c191
      · exact c197
      · exact c263)
  have cert := c
  apply sound 11 21 2237301 10 70 U (by decide) pr cop _ (by decide +kernel)
    (by decide) off E cert
  intro r hr
  exact (of_decide_eq_true (List.all_eq_true.mp certified r hr)).2.2


end Forest31Prefix

/- Smallest-prime conclusion for the original unnormalized balance. -/

namespace Forest31Prefix
open Finset

theorem first_four {a : ℕ} {U : Finset ℕ} (ha : 0<a)
    (hp : ∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (E : (2^a+1)*2^22*(∏ p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏ p∈U,p)) :
    ∃ p∈U, (∀ q∈U,p≤q) ∧ p∈({23,47,53,61} : Finset ℕ) := by
  have bal := initial_balance E
  have prime (q : ℕ) (h : q∈U) : q.Prime ∧ q≠2 := ⟨(hp q h).1,(hp q h).2.1⟩
  have cop (q : ℕ) (h : q∈U) : Nat.Coprime 2237301 q := by
    obtain ⟨pq,_,el,th,_,ban⟩ := hp q h
    have nz : q≠3 := by
      intro eq
      rw [eq] at ban
      exact ban (by decide)
    change (3^8*11*31).Coprime q
    exact (((Nat.coprime_primes Nat.prime_three pq).mpr nz.symm).pow_left 8 |>.mul_left
      ((Nat.coprime_primes (by decide) pq).mpr el.symm)).mul_left
      ((Nat.coprime_primes (by decide) pq).mpr th.symm)
  obtain ⟨q,mq,lq⟩ := min_below_71 ha prime cop bal
  have live : U.Nonempty := ⟨q,mq⟩
  let p := U.min' live
  have pm := Finset.min'_mem U live
  have least : ∀ z∈U, p≤z := fun z h => Finset.min'_le U z h
  have p70 : p≤70 := (least q mq).trans lq
  obtain ⟨k,u,_,ou,shape,ud,_,_,_,_,cut⟩ := next (by decide : Odd 2237301) prime pm least bal
  obtain ⟨pp,_,_,p31,p43,ban⟩ := hp p pm
  have p17 : p≠17 := by
    intro eq
    rw [eq] at ban
    exact ban (by decide)
  have d := dyadic_divisor (m:=7) ou shape ud (by norm_num; omega)
  let ok := fun z : ℕ => decide (z+1∣2^7*2237301) && decide (2237301<(z+1)*(2237301-2^21)) &&
    decide (z≠17 ∧ z≠31 ∧ z≠43) && decide z.Prime
  have tab : (List.range 71).filter ok = [23,47,53,61] := by decide +kernel
  have lst : p∈([23,47,53,61] : List ℕ) := by
    rw [←tab]
    refine List.mem_filter.mpr ⟨List.mem_range.mpr (by omega),?_⟩
    simp only [ok,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨⟨d,cut⟩,p17,p31,p43⟩,pp⟩
  exact ⟨p,pm,least,by simpa using lst⟩

end Forest31Prefix

/- Finite sorted-prime paths for the normalized 31 balance. -/
namespace Forest31LegalTree
open Finset

/-- Generate a legal finite run by removing the least remaining prime. -/
theorem run_of_balance {a b D : ℕ} {S : Finset ℕ}
    (ha : 0<a) (odd : Odd D) (prime : ∀ p∈S, p.Prime ∧ p≠2)
    (floor : ∀ p∈S, 4 ≤ p) (cop : ∀ p∈S, D.Coprime p)
    (bal : (2^a+1)*2^b*(∏ p∈S,(p+1))=2^a*D*(∏ p∈S,p)) :
    Relation.ReflTransGen
      (fun x y : ℕ × ℕ × Finset ℕ =>
  let b := x.1
  let D := x.2.1
  let S := x.2.2
  ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
    p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
    (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
    y=(b+k,D/u*p,S.erase p))
      (b,D,S) (a,2^a+1,∅) := by
  induction S using Finset.strongInductionOn generalizing b D with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|hne
    · obtain ⟨eq,eqD⟩ := Forest31Prefix.terminal ha odd (by simpa using bal)
      subst a
      subst D
      exact .refl
    let p := S.min' hne
    have hp : p∈S := min'_mem _ _
    have least : ∀ q∈S, p≤q := fun q hq => min'_le S q hq
    obtain ⟨k,u,hk,ou,eq,ud,odd',bal',_,_,lower⟩ :=
      Forest31Prefix.next odd prime hp least bal
    have gap := Forest31Prefix.positive_defect bal
    have live := Forest31Prefix.live_exponent ha odd prime hne bal
    have upper := Forest31Bound.next_upper (lt_of_le_of_lt (Nat.zero_le _) gap)
      (floor p hp) live prime least cop bal
    apply Relation.ReflTransGen.head (b := (b+k,D/u*p,S.erase p))
    · exact ⟨p,hp,k,u,(prime p hp).1,least,eq,hk,ou,ud,gap,lower,upper,rfl⟩
    · exact ih (S.erase p) (Finset.erase_ssubset hp) odd'
        (fun q h => prime q (mem_of_mem_erase h)) (fun q h => floor q (mem_of_mem_erase h))
        (Forest31Prefix.next_coprime (fun q h => (prime q h).1) hp ud cop) bal'

/-- Each local transition preserves the exact balance backwards from the terminal state. -/
theorem run_to_balance {a b D : ℕ} {S : Finset ℕ} (run :
    Relation.ReflTransGen
      (fun x y : ℕ × ℕ × Finset ℕ =>
  let b := x.1
  let D := x.2.1
  let S := x.2.2
  ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
    p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
    (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
    y=(b+k,D/u*p,S.erase p))
      (b,D,S) (a,2^a+1,∅)) :
    (2^a+1)*2^b*(∏ p∈S,(p+1))=2^a*D*(∏ p∈S,p) := by
  let balance (x : ℕ × ℕ × Finset ℕ) :=
    (2^a+1)*2^x.1*(∏ p∈x.2.2,(p+1))=2^a*x.2.1*(∏ p∈x.2.2,p)
  change balance (b,D,S)
  refine Relation.ReflTransGen.head_induction_on (motive := fun x _ => balance x) run ?_ ?_
  · simp [balance,Nat.mul_comm]
  · intro x y step _ ih
    rcases x with ⟨b,D,S⟩
    obtain ⟨p,hp,k,u,_,_,shape,_,_,dvd,_,_,_,rfl⟩ := step
    dsimp only [balance] at ih ⊢
    exact Forest31Prefix.restore hp shape dvd ih

end Forest31LegalTree

namespace Forest31Ref

/-- The residues of a pure prime path modulo its first prime, paired with
its odd remainders, distinguish every vertex. Both successor data can be
cancelled one step backwards, including at a repeated remainder. -/
theorem path_states {n D B : ℕ} (p k r : ℕ → ℕ)
    (prime : ∀ i ≤ n, (p i).Prime ∧ p i ≠ 2)
    (inc : ∀ i < n, p i < p (i+1))
    (edge : ∀ i < n, p (i+1) + 1 = 2^(k i) * p i)
    (odd : ∀ i ≤ n, Odd (r i)) (bound : ∀ i ≤ n, r i ≤ B)
    (remEdge : ∀ i < n, r (i+1) + D = 2^(k i) * r i) :
    n+1 ≤ (B+1)*p 0 := by
  have start := prime 0 (Nat.zero_le n)
  have top (i) (hi : i+1 ≤ n) : p 0 < p (i+1) := by
    induction i with
    | zero => exact inc 0 hi
    | succ j ih => exact (ih (by omega)).trans (inc (j+1) hi)
  have atzero (j) (hj : j ≤ n) (h : p 0 ≡ p j [MOD p 0]) : j = 0 := by
    have dv : p 0 ∣ p j := Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using h.symm)
    have eq := (Nat.prime_dvd_prime_iff_eq start.1 (prime j hj).1).mp dv
    cases j with
    | zero => rfl
    | succ j => exact False.elim ((top j hj).ne eq)
  have recov (i) (hi : i < n) :
      (r (i+1) + D).factorization 2 = k i := by
    obtain ⟨u,hu⟩ := odd i hi.le
    rw [remEdge i hi, Nat.factorization_mul (by positivity) (by omega),
      Finsupp.add_apply, Nat.factorization_pow_self Nat.prime_two,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ r i), Nat.add_zero]
  have distinguish (i j : ℕ) (hi : i ≤ n) (hj : j ≤ n) (hr : r i = r j)
      (hm : p i ≡ p j [MOD p 0]) : i = j := by
    induction i generalizing j with
    | zero => exact (atzero j hj hm).symm
    | succ i ih =>
      cases j with
      | zero => exact atzero (i+1) hi hm.symm
      | succ j =>
        have exp : k i = k j := by rw [← recov i hi, hr, recov j hj]
        have rhs := congrArg (· + D) hr
        rw [remEdge i hi, remEdge j hj, ← exp] at rhs
        have rr : r i = r j := Nat.eq_of_mul_eq_mul_left (by positivity) rhs
        have scale := hm.add_right 1
        rw [edge i hi, edge j hj, ← exp] at scale
        have cp : (p 0).Coprime (2^(k i)) :=
          ((Nat.coprime_primes start.1 Nat.prime_two).mpr start.2).pow_right _
        have pp := Nat.ModEq.cancel_left_of_coprime cp scale
        exact congrArg Nat.succ (ih j (by omega) (by omega) rr pp)
  let state (i : Fin (n+1)) : Fin (B+1) × Fin (p 0) :=
    (⟨r i, Nat.lt_succ_of_le (bound i (by omega))⟩,
      ⟨p i % p 0, Nat.mod_lt _ start.1.pos⟩)
  have inj : Function.Injective state := by
    intro i j eq
    apply Fin.ext
    apply distinguish i j (by omega) (by omega)
    · exact congrArg (fun v : Fin (B+1) × Fin (p 0) => v.1.val) eq
    · exact congrArg (fun v : Fin (B+1) × Fin (p 0) => v.2.val) eq
  simpa only [Fintype.card_prod, Fintype.card_fin] using Fintype.card_le_of_injective state inj

/-- A fixed rational terminal balance bounds both the length and the total
dyadic cost of a path of odd primes, uniformly in its edge multipliers. -/
theorem terminal_bound {n D C F : ℕ} (p k s : ℕ → ℕ) (hd : Odd D)
    (hc : Even C) (hf : 0 < F) (zero : s 0 = 0)
    (prime : ∀ i ≤ n, (p i).Prime ∧ p i ≠ 2)
    (cost : ∀ i < n, 0 < k i ∧ s (i+1) = s i + k i)
    (edge : ∀ i < n, p (i+1) + 1 = 2^(k i) * p i)
    (terminal : D*p n = C*2^(s n) + F) :
    n+1 ≤ (max D F+1)*p 0 ∧ s n ≤ (max D F+1)*p 0*(D+max D F) := by
  let r (i : ℕ) := D*p i - C*2^(s i)
  have big (i) (hi : i < n) : 2 ≤ 2^(k i) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (cost i hi).1
  have lin (i) (hi : i < n) : 2^(k i) * (D*p i) = D*p (i+1) + D := by
    calc
      _ = D*(2^(k i)*p i) := by ring
      _ = _ := by rw [← edge i hi]; ring
  have bin (i) (hi : i < n) : 2^(k i) * (C*2^(s i)) = C*2^(s (i+1)) := by
    rw [(cost i hi).2,pow_add]
    ring
  have pos (i) (hi : i ≤ n) : C*2^(s i) < D*p i := by
    induction hi using Nat.decreasingInduction with
    | self => omega
    | of_succ i hi ih =>
      apply Nat.lt_of_mul_lt_mul_left (a := 2^(k i))
      rw [lin i hi,bin i hi]
      omega
  have eqr (i) (hi : i ≤ n) : C*2^(s i) + r i = D*p i :=
    Nat.add_sub_of_le (pos i hi).le
  have remEdge (i) (hi : i < n) : r (i+1) + D = 2^(k i) * r i := by
    have x := congrArg (2^(k i) * ·) (eqr i hi.le)
    rw [Nat.mul_add,bin i hi,lin i hi,←eqr (i+1) hi] at x
    omega
  have hb (i) (hi : i ≤ n) : r i ≤ max D F := by
    induction hi using Nat.decreasingInduction with
    | self =>
      have h := eqr n le_rfl
      have upper := le_max_right D F
      omega
    | of_succ i hi ih =>
      have h := remEdge i hi
      have t := Nat.mul_le_mul_right (r i) (big i hi)
      have upper := le_max_left D F
      omega
  have ho (i) (hi : i ≤ n) : Odd (r i) := by
    obtain ⟨u,hu⟩ := hd.mul ((prime i hi).1.odd_of_ne_two (prime i hi).2)
    obtain ⟨v,hv⟩ := hc.mul_right (2^(s i))
    have h := eqr i hi
    apply Nat.odd_iff.mpr
    omega
  have inc (i) (hi : i < n) : p i < p (i+1) := by
    have base := (prime i hi.le).1.two_le
    have dbl := Nat.mul_le_mul_right (p i) (big i hi)
    have h := edge i hi
    omega
  have len := path_states p k r prime inc edge ho hb remEdge
  have step (i) (hi : i < n) : k i ≤ D+max D F := by
    have rpos : 0 < r i := Nat.sub_pos_of_lt (pos i hi.le)
    have h := Nat.le_mul_of_pos_right (2^(k i)) rpos
    have e := remEdge i hi
    have upper := hb (i+1) hi
    have kk := (k i).lt_two_pow_self
    omega
  have total (i) (hi : i ≤ n) : s i ≤ i*(D+max D F) := by
    induction i with
    | zero => simp [zero]
    | succ i ih =>
      rw [(cost i hi).2,Nat.succ_mul]
      exact Nat.add_le_add (ih (by omega)) (step i hi)
  exact ⟨len,(total n le_rfl).trans (Nat.mul_le_mul_right _ (by omega))⟩

private theorem strip_two {a b s X Y : ℕ} (ha : 0 < a) (hx : Odd X) (hy : Odd Y)
    (bal : (2^a+1)*2^(b+s+1)*X = 2^(a+1)*Y) :
    a = b+s ∧ X*(2^a+1) = Y := by
  have seed : Odd (2^a+1) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    exact ⟨2^j, by rw [pow_succ]; ring⟩
  have val (k u : ℕ) (hu : Odd u) : (2^k*u).factorization 2 = k := by
    obtain ⟨z,hz⟩ := hu
    rw [Nat.factorization_mul (by positivity) (by omega),Finsupp.add_apply,
      Nat.factorization_pow_self Nat.prime_two,Nat.factorization_eq_zero_of_not_dvd (by omega)]
    simp
  have eq : 2^(b+s+1)*(X*(2^a+1)) = 2^(a+1)*Y := by
    convert bal using 1
    ring
  have exp := congrArg (fun d : ℕ => d.factorization 2) eq
  change (2^(b+s+1)*(X*(2^a+1))).factorization 2 = (2^(a+1)*Y).factorization 2 at exp
  rw [val _ _ (hx.mul seed),val _ _ hy] at exp
  refine ⟨by omega,?_⟩
  rw [exp] at eq
  exact Nat.eq_of_mul_eq_mul_left (by positivity) eq

theorem normalized_path_bound {n a b D X : ℕ} (p k s : ℕ → ℕ)
    (ha : 0 < a) (hb : 0 < b) (hd : Odd D) (hx : Odd X) (zero : s 0 = 0)
    (prime : ∀ i ≤ n, (p i).Prime ∧ p i ≠ 2)
    (cost : ∀ i < n, 0 < k i ∧ s (i+1) = s i+k i)
    (edge : ∀ i < n, p (i+1)+1 = 2^(k i)*p i)
    (bal : (2^a+1)*2^(b+s n+1)*X = 2^(a+1)*(D*p n)) :
    a ≤ b+(max D X+1)*p 0*(D+max D X) := by
  obtain ⟨length,oddPart⟩ := strip_two ha hx
    (hd.mul ((prime n le_rfl).1.odd_of_ne_two (prime n le_rfl).2)) bal
  have even : Even (X*2^b) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hb.ne'
    exact ⟨X*2^j,by rw [pow_succ]; ring⟩
  have terminal : D*p n = (X*2^b)*2^(s n)+X := by
    rw [← oddPart,length,pow_add]
    ring
  have hxf : 0 < X := by obtain ⟨u,hu⟩ := hx; omega
  have measure := (terminal_bound p k s hd even hxf zero prime cost edge terminal).2
  omega

/-- Successor factors of a pure dyadic donor path cancel exactly. -/
theorem path_product {n : ℕ} (p k s : ℕ → ℕ) (zero : s 0 = 0)
    (cost : ∀ i < n, s (i+1) = s i+k i)
    (edge : ∀ i < n, p (i+1)+1 = 2^(k i)*p i) :
    (∏ i ∈ Finset.range (n+1), (p i+1))*p n =
    (p 0+1)*2^(s n)*(∏ i ∈ Finset.range (n+1), p i) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    have prior := ih (fun i hi => cost i (by omega)) (fun i hi => edge i (by omega))
    rw [Finset.prod_range_succ (n:=n+1),Finset.prod_range_succ (n:=n+1),
      cost n (by omega),pow_add,edge n (by omega)]
    linear_combination (2^(k n)*p (n+1))*prior

private theorem path_scale {n : ℕ} (p k s : ℕ → ℕ) (zero : s 0=0) (pos : 0<p 0)
    (cost : ∀ i<n, 0<k i ∧ s (i+1)=s i+k i)
    (edge : ∀ i<n, p (i+1)+1=2^(k i)*p i) :
    2^(s n)*(p 0-1)+1 ≤ p n ∧ p n ≤ 2^(s n)*p 0 := by
  induction n with
  | zero => simp [zero]; omega
  | succ n ih =>
    obtain ⟨lo,hi⟩ := ih (fun i h => cost i (by omega)) (fun i h => edge i (by omega))
    obtain ⟨kp,cs⟩ := cost n (by omega)
    have two : 2 ≤ 2^(k n) := by simpa using Nat.pow_le_pow_right (by decide : 0<2) kp
    have h := edge n (by omega)
    have l := Nat.mul_le_mul_left (2^(k n)) lo
    have u := Nat.mul_le_mul_left (2^(k n)) hi
    rw [cs,pow_add]
    constructor <;> nlinarith only [h,two,l,u]

private theorem large_start {P Q s A D X w : ℕ} (px : 0<X) (pr : 0<P)
    (lo : 2^s*(P-1)+1 ≤ Q) (hi : Q ≤ 2^s*P)
    (oddPart : (P+1)*A = 2^w*X) (eq : D*Q = X*(2^(21+w+s)+1))
    (large : 4*(2^21*A)+4 < P) : 21+w+s ≤ 21+4*A := by
  let C := 2^21*A
  let t := 2^s
  have mass : D*Q = X + C*t*(P+1) := by
    calc
      D*Q = X + 2^21*2^s*(2^w*X) := by rw [eq,pow_add,pow_add]; ring
      _ = _ := by rw [←oddPart]; dsimp only [C,t]; ring
  change Q ≤ t*P at hi
  change t*(P-1)+1 ≤ Q at lo
  change 4*C+4<P at large
  have gap : C+1 ≤ D := by
    by_contra! nope
    have ub := Nat.mul_le_mul (show D ≤ C by omega) hi
    nlinarith only [ub,mass,px,Nat.zero_le (C*t)]
  have lower := Nat.mul_le_mul gap (show t*(P-1) ≤ Q by omega)
  have small : t*P ≤ 2*X := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pr.ne'
    simp only [Nat.succ_sub_one] at lower
    have scaled := Nat.mul_le_mul_left t (show 4*C+2 ≤ j+1 by omega)
    nlinarith only [scaled,lower,mass]
  have out : 2^(w+s)*P ≤ (4*A)*P := by
    calc
      _ = 2^w*(t*P) := by dsimp only [t]; rw [pow_add]; ring
      _ ≤ 2^w*(2*X) := Nat.mul_le_mul_left _ small
      _ = 2*((P+1)*A) := by rw [oddPart]; ring
      _ ≤ _ := by nlinarith only [Nat.mul_le_mul_left A pr]
  have powBound := Nat.le_of_mul_le_mul_right out pr
  have cost := (w+s).lt_two_pow_self.le.trans powBound
  omega


/-- In the 31 residual, all exponents arising from one pure path with a
bounded complement are uniformly bounded. -/
theorem residual_one_path_free (K : ℕ) : ∃ M : ℕ, ∀ (a n : ℕ) (U : Finset ℕ) (p k : ℕ → ℕ),
    0 < a → (∀ q ∈ U, q.Prime ∧ q ≠ 2) →
    (2^a+1)*2^22*(∏ q ∈ U, (q+1)) = 2^(a+1)*(3^8*11*31)*(∏ q ∈ U, q) →
    (∀ i ≤ n, p i ∈ U) → Set.InjOn p (Finset.range (n+1)) →
    (∀ q ∈ U \ (Finset.range (n+1)).image p, q ≤ K) →
    (∀ i < n, 0 < k i ∧ p (i+1)+1=2^(k i)*p i) → a ≤ M := by
  classical
  let outside := (K+1)^(K+1)
  let T := 4*(2^21*outside)+4
  let Y := (T+1)*outside
  let L := 3^8*11*31*outside
  let H := max L Y
  refine ⟨max (21+4*outside) (21+Y+(H+1)*T*(L+H)),?_⟩
  intro a n U p k ha prime E member hinj bounded edge
  let R := Finset.range (n+1)
  let P := R.image p
  let V := U \ P
  let s (i : ℕ) := ∑ j ∈ Finset.range i, k j
  have sp (i) : s (i+1) = s i+k i := Finset.sum_range_succ _ _
  have sz : s 0 = 0 := by simp [s]
  have hP : P ⊆ U := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hq
    exact member i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  have vp (q) (hq : q∈V) := prime q (Finset.sdiff_subset hq)
  have pp (i) (hi : i≤n) := prime (p i) (member i hi)
  have os : Odd (∏ q ∈ V, q) := Finset.prod_induction _ Odd
    (fun _ _ x y => x.mul y) (by decide) (fun q hq => (vp q hq).1.odd_of_ne_two (vp q hq).2)
  let D := (3^8*11*31)*(∏ q ∈ V, q)
  let Z := (p 0+1)*(∏ q ∈ V, (q+1))
  have hd : Odd D := (by decide : Odd (3^8*11*31 : ℕ)).mul os
  have zpos : 0 < Z := Nat.mul_pos (by omega) (Finset.prod_pos fun _ _ => by omega)
  obtain ⟨w,X,hx,Zeq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n:=Z) zpos.ne' 2 (by decide)
  have ox : Odd X := Nat.odd_iff.mpr (by omega)
  have xpos : 0 < X := by omega
  have leX : X ≤ Z := by rw [Zeq]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have lew : w ≤ Z := (w.lt_two_pow_self.le).trans (by
    rw [Zeq]; exact Nat.le_mul_of_pos_right _ xpos)
  have expanded : (2^a+1)*2^22*((∏ q∈V,(q+1))*(∏ i∈R,(p i+1))) =
      2^(a+1)*(3^8*11*31)*((∏ q∈V,q)*(∏ i∈R,p i)) := by
    rw [←Finset.prod_sdiff (f:=fun q : ℕ => q+1) hP,←Finset.prod_sdiff (f:=fun q : ℕ => q) hP] at E
    have e₁ : (∏ q∈P,(q+1)) = ∏ i∈R,(p i+1) :=
      Finset.prod_image (f:=fun q : ℕ => q+1) hinj
    have e₂ : (∏ q∈P,q) = ∏ i∈R,p i :=
      Finset.prod_image (f:=fun q : ℕ => q) hinj
    rw [e₁,e₂] at E
    exact E
  have tel := path_product p k s sz (fun i _ => sp i) (fun i hi => (edge i hi).2)
  change (∏ i∈R,(p i+1))*p n=(p 0+1)*2^(s n)*(∏ i∈R,p i) at tel
  have prodpos : 0 < ∏ i∈R,p i :=
    Finset.prod_pos fun i hi => (pp i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).1.pos
  have norm : (2^a+1)*2^(21+w+s n+1)*X = 2^(a+1)*(D*p n) := by
    apply Nat.eq_of_mul_eq_mul_right prodpos
    calc
      _ = ((2^a+1)*2^22)*((2^w*X)*2^(s n)*(∏ i∈R,p i)) := by
        rw [show 21+w+s n+1=22+w+s n by omega,pow_add,pow_add]
        ring
      _ = ((2^a+1)*2^22)*(∏ q∈V,(q+1))*((p 0+1)*2^(s n)*(∏ i∈R,p i)) := by
        rw [←Zeq]
        dsimp only [Z]
        ring
      _ = ((2^a+1)*2^22*((∏ q∈V,(q+1))*(∏ i∈R,(p i+1))))*p n := by
        rw [←tel]
        ring
      _ = _ := by rw [expanded]; dsimp only [D]; ring
  have final := normalized_path_bound p k s ha (by omega : 0<21+w) hd ox sz pp
    (fun i hi => ⟨(edge i hi).1,sp i⟩) (fun i hi => (edge i hi).2) norm
  have vsub : V ⊆ Finset.range (K+1) :=
    fun q hq => Finset.mem_range.mpr (Nat.lt_succ_of_le (bounded q hq))
  have vcard : V.card ≤ K+1 := (Finset.card_le_card vsub).trans_eq (Finset.card_range _)
  have prodBound (f : ℕ → ℕ) (hf : ∀ q∈V, f q≤K+1) : (∏ q∈V,f q) ≤ outside := by
    calc
      _ ≤ ∏ _q∈V,(K+1) := Finset.prod_le_prod' hf
      _ = (K+1)^V.card := by rw [Finset.prod_const]
      _ ≤ _ := Nat.pow_le_pow_right (by omega) vcard
  have hDL : D ≤ L := Nat.mul_le_mul_left _ (prodBound id (fun q hq => (bounded q hq).trans (by omega)))
  have hA : (∏ q∈V,(q+1)) ≤ outside :=
    prodBound (fun q => q+1) (fun q hq => Nat.succ_le_succ (bounded q hq))
  by_cases first : p 0 ≤ T
  · apply le_trans _ (le_max_right _ _)
    have hZY : Z ≤ Y := Nat.mul_le_mul (Nat.succ_le_succ first) hA
    have hmax : max D X ≤ H := max_le_max hDL (leX.trans hZY)
    apply final.trans
    exact Nat.add_le_add (Nat.add_le_add_left (lew.trans hZY) 21)
      (Nat.mul_le_mul (Nat.mul_le_mul (Nat.succ_le_succ hmax) first) (Nat.add_le_add hDL hmax))
  · apply le_trans _ (le_max_left _ _)
    have ppos := (pp 0 (Nat.zero_le n)).1.pos
    obtain ⟨lo,hi⟩ := path_scale p k s sz ppos (fun i h => ⟨(edge i h).1,sp i⟩)
      (fun i h => (edge i h).2)
    obtain ⟨size,last⟩ := strip_two ha ox (hd.mul ((pp n le_rfl).1.odd_of_ne_two
      (pp n le_rfl).2)) norm
    have big : 4*(2^21*(∏ q∈V,(q+1)))+4 < p 0 :=
      lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hA)) _)
        (lt_of_not_ge first)
    rw [size] at last ⊢
    exact (large_start xpos ppos lo hi Zeq last.symm big).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left _ hA) 21)


end Forest31Ref

/- # Dyadic phases in the exponent-thirteen branch with 31 -/

namespace Forest31NT
open Finset

/-- In this dyadic interval only four of the ten available powers of three occur. -/
theorem dyadic_gap {m i j : ℕ} (hj : j ≤ 9)
    (low : 32*2^m ≤ 33*(2^i*3^j)) (high : 4*(2^i*3^j) < 5*2^m) :
    (j=0 ∧ m=i) ∨ (j=2 ∧ m=i+3) ∨ (j=7 ∧ m=i+11) ∨ (j=9 ∧ m=i+14) := by
  have im : i ≤ m := by
    by_contra! no
    have h := Nat.pow_le_pow_right (by decide : 0<2) (show m+1 ≤ i by omega)
    rw [pow_succ] at h
    have l := Nat.le_mul_of_pos_right (2^i) (by positivity : 0<3^j)
    omega
  let d := m-i
  have mi : m=i+d := by dsimp [d]; omega
  rw [mi,pow_add] at low high
  have L : 32*2^d ≤ 33*3^j := by
    apply Nat.le_of_mul_le_mul_left (c:=2^i) (by simpa only [mul_left_comm,mul_comm,mul_assoc] using low)
    positivity
  have H : 4*3^j < 5*2^d := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    simpa [mul_left_comm,mul_comm,mul_assoc] using high
  have dlt : d < 15 := by
    by_contra! no
    have down := Nat.pow_le_pow_right (by decide : 0<2) no
    have up := Nat.pow_le_pow_right (by decide : 0<3) hj
    norm_num at down up
    omega
  have table : ∀ k : Fin 10, ∀ e : Fin 15,
      32*2^e.val ≤ 33*3^k.val → 4*3^k.val < 5*2^e.val →
      (k.val=0 ∧ e.val=0) ∨ (k.val=2 ∧ e.val=3) ∨ (k.val=7 ∧ e.val=11) ∨
      (k.val=9 ∧ e.val=14) := by decide
  have cases := table ⟨j,by omega⟩ ⟨d,dlt⟩ L H
  change (j=0 ∧ d=0) ∨ (j=2 ∧ d=3) ∨ (j=7 ∧ d=11) ∨ (j=9 ∧ d=14) at cases
  omega

/-- A roughly dyadic source has one of four possible three-valuations.
Both the source and its induced forest weight appear explicitly. -/
theorem phase {m i j D : ℕ} {W : ℚ} (hj : j ≤ 9)
    (low : 32*2^m ≤ 33*D) (high : 32*D ≤ 33*2^m)
    (charge : (D:ℚ)*W=(2:ℚ)^i*3^j) (one : 1≤W) (cap : W≤19683/16384) :
    (j=0 ∧ m=i) ∨ (j=2 ∧ m=i+3) ∨ (j=7 ∧ m=i+11) ∨ (j=9 ∧ m=i+14) := by
  apply dyadic_gap hj
  · have low' : (32:ℚ)*2^m ≤ 33*D := by exact_mod_cast low
    have dw := mul_le_mul_of_nonneg_left one (show 0≤(D:ℚ) by positivity)
    rw [mul_one,charge] at dw
    exact_mod_cast (low'.trans (mul_le_mul_of_nonneg_left dw (by norm_num : (0:ℚ)≤33)))
  · have high' : (32:ℚ)*D ≤ 33*2^m := by exact_mod_cast high
    have dw := mul_le_mul_of_nonneg_left cap (show 0≤(D:ℚ) by positivity)
    rw [charge] at dw
    have hpos : 0 < (2:ℚ)^m := by positivity
    have : (4:ℚ)*(2^i*3^j) < 5*2^m := by linarith
    exact_mod_cast this

/-- Three nonzero dyadic source phases cannot spend exactly nine threes. -/
theorem at_most_two {i j k : ℕ} (sum : i+j+k=9)
    (first : i=2 ∨ i=7 ∨ i=9) (second : j=2 ∨ j=7 ∨ j=9)
    (third : k=2 ∨ k=7 ∨ k=9) : False := by omega

/-- A pure two-power allocation contains neither a ternary seed factor nor a
ternary successor factor. Its odd source is consequently one modulo three. -/
theorem zero_phase_mod {D i : ℕ} {S : Finset ℕ} (oddD : Odd D)
    (pr : ∀ p∈S, p.Prime ∧ p≠3)
    (bal : D*(∏ p∈S,(p+1))=2^i*3^0*(∏ p∈S,p)) : D%3=1 := by
  have no : 3 ∉ S := fun h => (pr 3 h).2 rfl
  have val := ThirteenEleven.pool_valuation (fun p hp => (pr p hp).1) bal 3
  simp [no] at val
  have dpos := oddD.pos
  have three : ¬3∣D := fun div =>
    (Nat.ne_of_gt (Nat.prime_three.factorization_pos_of_dvd dpos.ne' div)) val.1
  have allone (p) (hp : p∈S) : p%3=1 := by
    have zero : ¬p%3=0 := fun h => (pr p hp).2
      ((Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr p hp).1).mp (Nat.dvd_of_mod_eq_zero h)).symm
    have two : ¬p%3=2 := by
      intro h
      have div : 3∣p+1 := Nat.dvd_of_mod_eq_zero (by omega)
      have cost := Nat.prime_three.factorization_pos_of_dvd (Nat.succ_ne_zero p) div
      exact (Nat.ne_of_gt cost) (val.2 p hp)
    omega
  have allfac (p : ℕ) (hp : p∈D.primeFactorsList) : p%3=1 := by
    have prime := Nat.prime_of_mem_primeFactorsList hp
    have dvd := Nat.dvd_of_mem_primeFactorsList hp
    have two : p≠2 := fun eq => (Nat.not_even_iff_odd.mpr oddD)
      (even_iff_two_dvd.mpr (eq ▸ dvd))
    have thr : p≠3 := fun eq => three (eq ▸ dvd)
    exact allone p (ThirteenEleven.source_divisor (fun q h => (pr q h).1) bal prime two thr dvd)
  have go (L : List ℕ) (all : ∀ p∈L, p%3=1) : L.prod%3=1 := by
    induction L with
    | nil => decide
    | cons p L ih =>
      rw [List.prod_cons, Nat.mul_mod, all p (by simp),
        ih (fun q h => all q (List.mem_cons_of_mem _ h))]
  simpa only [Nat.prod_primeFactorsList dpos.ne'] using go D.primeFactorsList allfac

/-- The odd geometric quotient has the residue of the multiplier when the
base is minus one modulo three. Use the integral geometric series before reduction. -/
theorem quotient_mod {b t Q : ℕ} (hb : Odd b) (ht : Odd t)
    (hq : (2^b+1)*Q=2^(b*t)+1) : Q%3=t%3 := by
  let x : ℤ := (2:ℤ)^b
  have eq : (x+1)*(Q:ℤ)=x^t+1 := by
    dsimp only [x]
    rw [← pow_mul]
    exact_mod_cast hq
  have series := geom_sum_mul (-x) t
  rw [ht.neg_pow] at series
  have cancel : (x+1)*((Q:ℤ) - ∑ j∈range t, (-x)^j)=0 := by
    linear_combination eq + series
  have xp : 0 < x+1 := by dsimp only [x]; positivity
  have qeq := sub_eq_zero.mp ((mul_eq_zero.mp cancel).resolve_left xp.ne')
  have modEq := congrArg (Int.cast : ℤ→ZMod 3) qeq
  have x3 : (x : ZMod 3) = -1 := by
    dsimp only [x]
    push_cast
    rw [show (2:ZMod 3) = -1 by decide, hb.neg_one_pow]
  push_cast at modEq
  rw [x3] at modEq
  apply (ZMod.natCast_eq_natCast_iff' Q t 3).mp
  simpa using modEq

/-- A quotient of consecutive binary sources lies on the lower side of its
dyadic scale, within a relative factor 33/32 from exponent five onward. -/
theorem quotient_size {b t Q : ℕ} (hb : 5≤b) (ht : 0<t)
    (formula : (2^b+1)*Q=2^(b*t)+1) :
    32*2^(b*t-b) ≤ 33*Q ∧ Q ≤ 2^(b*t-b) := by
  have hbt : b≤b*t := Nat.le_mul_of_pos_right _ ht
  have decomposition : 2^(b*t) = 2^b*2^(b*t-b) := by
    rw [←pow_add]; congr 1; omega
  rw [decomposition] at formula
  have base : (32:ℕ)≤2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have xlo : (32:ℚ)≤2^b := by exact_mod_cast base
  have rel : ((2:ℚ)^b+1)*Q=2^b*2^(b*t-b)+1 := by exact_mod_cast formula
  have ylo : (1:ℚ) ≤ 2^(b*t-b) := one_le_pow₀ (by norm_num)
  have qlo : (Q:ℚ) ≤ (2:ℚ)^(b*t-b) := by
    apply (mul_le_mul_iff_right₀ (show 0<(2:ℚ)^b+1 by positivity)).mp
    nlinarith only [rel,ylo]
  have low : (32:ℚ)*2^(b*t-b) ≤ 33*Q := by
    nlinarith only [rel,mul_nonneg (sub_nonneg.mpr xlo) (sub_nonneg.mpr qlo)]
  exact ⟨by exact_mod_cast low, by exact_mod_cast qlo⟩

/-- Every subforest has weight below the common limiting ratio of the full balance. -/
theorem weight_cap {a : ℕ} {R : Finset ℕ} (pr : ∀ p∈R, p.Prime)
    (bal : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p))
    {S : Finset ℕ} (sub : S⊆R) :
    (∏ p∈S, (1+1/(p:ℚ))) ≤ 19683/16384 := by
  have less : (∏ p∈S, (1+1/(p:ℚ))) ≤ ∏ p∈R, (1+1/(p:ℚ)) :=
    Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => by positivity)
      (fun p h _ => le_add_of_nonneg_right (by positivity))
  have full := ThirteenPhase.scalar (fun p h => (pr p h).pos) bal
  push_cast at full
  rw [pow_succ] at full
  let z : ℚ := ∏ p∈R, (1+1/(p:ℚ))
  change ((2:ℚ)^a+1)*2^15*z=2^a*2*3^9 at full
  have zp : 1≤z := ThirteenPhase.weight_one_le R
  apply less.trans
  change z≤19683/16384
  by_contra! no
  have positive := mul_pos (show 0<(2:ℚ)^a by positivity) (sub_pos.mpr no)
  nlinarith only [full,zp,positive]

/-- The forest of the first binary source must use a nonzero charge. -/
theorem first_charge {b i j : ℕ} {S R : Finset ℕ} (hb : 5≤b) (hj : j≤9)
    (pr : ∀ p∈R, p.Prime) {a : ℕ}
    (global : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p))
    (sub : S⊆R) (bal : (2^b+1)*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) :
    j=2 ∨ j=7 ∨ j=9 := by
  have scalar := ThirteenPhase.scalar (fun p h => (pr p (sub h)).pos) bal
  push_cast at scalar
  have large : 32≤2^b := Nat.pow_le_pow_right (by decide : 0<2) hb
  have one := ThirteenPhase.weight_one_le S
  have cases := phase (m:=b) (D:=2^b+1) hj (by omega) (by omega)
    (by exact_mod_cast scalar) one (weight_cap pr global sub)
  rcases cases with ⟨rfl,rfl⟩ | hz | hz | hz
  · simp only [pow_zero,mul_one] at scalar
    have h := mul_le_mul_of_nonneg_left one (show (0:ℚ)≤2^b+1 by positivity)
    rw [mul_one,scalar] at h
    linarith
  · exact Or.inl hz.1
  · exact Or.inr (Or.inl hz.1)
  · exact Or.inr (Or.inr hz.1)

/-- A quotient whose odd multiplier is zero or two modulo three must take
one of the positive dyadic phases. -/
theorem quotient_charge {b t Q i j : ℕ} {S R : Finset ℕ} (hb : 5≤b) (ob : Odd b)
    (ot : Odd t) (bad : t%3 ≠ 1) (formula : (2^b+1)*Q=2^(b*t)+1)
    (hj : j≤9) (pr : ∀ p∈R, p.Prime ∧ p≠3) {a : ℕ}
    (global : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p))
    (sub : S⊆R) (bal : Q*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p)) :
    j=2 ∨ j=7 ∨ j=9 := by
  have scalar := ThirteenPhase.scalar (fun p h => (pr p (sub h)).1.pos) bal
  push_cast at scalar
  obtain ⟨low,high⟩ := quotient_size hb ot.pos formula
  have cases := phase hj low (show 32*Q≤33*2^(b*t-b) by omega) scalar
    (ThirteenPhase.weight_one_le S) (weight_cap (fun p h => (pr p h).1) global sub)
  rcases cases with ⟨rfl,_⟩ | hz | hz | hz
  · have whole : Odd (2^(b*t)+1) := by
      have ht : b*t≠0 := (Nat.mul_pos ob.pos ot.pos).ne'
      exact (Even.pow_of_ne_zero (by decide : Even 2) ht).add_one
    have oddQ : Odd Q := (Nat.odd_mul.mp (formula.symm ▸ whole)).2
    have z := zero_phase_mod oddQ (fun p h => pr p (sub h)) bal
    exact (bad ((quotient_mod ob ot formula).symm.trans z)).elim
  · exact Or.inl hz.1
  · exact Or.inr (Or.inl hz.1)
  · exact Or.inr (Or.inr hz.1)

/-- Two independently ternary-costly odd multiplier layers are incompatible
with the total nine at every base exponent b at least five. -/
theorem sparse {b t u : ℕ} {R : Finset ℕ} (hb : 5≤b) (ob : Odd b) (ot : Odd t) (ou : Odd u)
    (bt : t%3≠1) (bu : u%3≠1) (pr : ∀ p∈R, p.Prime ∧ p≠2 ∧ p≠3)
    (bal : (2^(b*t*u)+1)*2^15*(∏ p∈R,(p+1))=2^(b*t*u+1)*3^9*(∏ p∈R,p)) :
    False := by
  let a := b*t*u
  have tl : 3≤t := by have parity := Nat.odd_iff.mp ot; omega
  have ul : 3≤u := by have parity := Nat.odd_iff.mp ou; omega
  have hbt : b≤b*t := Nat.le_mul_of_pos_right _ ot.pos
  have large : 14≤a := by dsimp only [a]; nlinarith only [hb,tl,ul,hbt,Nat.mul_le_mul hbt ul]
  have cut₁ : 2^b+1 ∣ 2^(b*t)+1 := by
    simpa only [pow_mul,one_pow] using ot.nat_add_dvd_pow_add_pow (2^b) 1
  have cut₂ : 2^(b*t)+1 ∣ 2^(b*t*u)+1 := by
    simpa only [pow_mul,one_pow] using ou.nat_add_dvd_pow_add_pow (2^(b*t)) 1
  obtain ⟨Q,hQ⟩ := cut₁
  obtain ⟨P,hP⟩ := cut₂
  have g : (2^a+1)*2^15*(∏ p∈R,(p+1))=2^(a+1)*3^9*(∏ p∈R,p) := bal
  have neutral : (2^b+1)*(Q*P)*(∏ p∈R,(p+1))=2^(a-14)*3^9*(∏ p∈R,p) := by
    apply Nat.eq_of_mul_eq_mul_left (show 0<2^15 by decide)
    have exp : a+1=15+(a-14) := by omega
    rw [exp,pow_add] at g
    have identity : 2^a+1=(2^b+1)*(Q*P) := by rw [←mul_assoc,←hQ]; exact hP
    rw [identity] at g
    simpa only [mul_assoc,mul_left_comm,mul_comm] using g
  obtain ⟨X,sX,i,j,k,l,bX,bY,_,sum₁⟩ := ThirteenEleven.allocation pr neutral
  obtain ⟨Y,sY,o,p,v,w,bZ,bP,_,sum₂⟩ :=
    ThirteenEleven.allocation (fun q h => pr q (Finset.mem_sdiff.mp h).1) bY
  have sx := first_charge hb (by omega : j≤9) (fun q h => (pr q h).1) g sX bX
  have p3 (q : ℕ) (h : q∈R) := And.intro (pr q h).1 (pr q h).2.2
  have s1 : Y⊆R := fun q h => (Finset.mem_sdiff.mp (sY h)).1
  have s2 : (R\X)\Y⊆R := fun q h => (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
  have sy := quotient_charge hb ob ot bt hQ.symm (by omega : p≤9) p3 g s1 bZ
  have sz := quotient_charge (hb.trans hbt) (ob.mul ot) ou bu hP.symm
    (by omega : w≤9) p3 g s2 bP
  exact at_most_two (by omega : j+p+w=9) sx sy sz

/-- The two-layer exclusion applies directly to the reduced 31-balance;
no unitary-perfect witness or exponent sieve is needed. -/
theorem sparse_31 {a b t u : ℕ} {U : Finset ℕ}
    (pr : ∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ))
    (eq : (2^a+1)*2^22*(∏ p∈U,(p+1))=2^(a+1)*(3^8*11*31)*(∏ p∈U,p))
    (hb : 5≤b) (ob : Odd b) (ot : Odd t) (ou : Odd u)
    (bt : t%3≠1) (bu : u%3≠1) : a≠b*t*u := by
  rintro rfl
  let R := insert 11 (insert 31 U)
  have h31 : 31∉U := fun h => (pr 31 h).2.2.2.1 rfl
  have h11 : 11∉insert 31 U := by
    have no : 11∉U := fun h => (pr 11 h).2.2.1 rfl
    simpa using no
  apply sparse (R:=R) hb ob ot ou bt bu
  · intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hr
    · decide
    rcases Finset.mem_insert.mp hr with rfl | h
    · decide
    obtain ⟨pp,h2,_,_,_,hs⟩ := pr p h
    exact ⟨pp,h2,fun eq => hs (Finset.mem_insert.mpr (Or.inl eq))⟩
  · simp only [R,Finset.prod_insert h11,Finset.prod_insert h31]
    linear_combination 3 * eq

end Forest31NT

namespace Forest31Board
open Finset

theorem normalize {a : ℕ} {U : Finset ℕ} :
    (2^a+1)*2^22*(∏ q∈U,(q+1))=2^(a+1)*(3^8*11*31)*(∏ q∈U,q) ↔
    (2^a+1)*2^21*(∏ q∈U,(q+1))=2^a*2237301*(∏ q∈U,q) := by
  rw [pow_succ (2:ℕ) a]
  have u : (2:ℕ)^22 = 2*2^21 := by decide
  rw [u, show (3^8*11*31:ℕ) = 2237301 by decide]
  constructor
  · intro e
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    linear_combination e
  · intro e
    linear_combination 2*e

/-- A prime at the top of the finite support must divide the source. -/
theorem support_le_seed {a b D : ℕ} {S : Finset ℕ}
    (pr : ∀ p∈S,p.Prime ∧ p≠2)
    (bal : (2^a+1)*2^b*(∏ p∈S,(p+1))=2^a*D*(∏ p∈S,p)) :
    ∀ p∈S,p≤2^a+1 := by
  intro q hq
  let m := S.max' ⟨q,hq⟩
  have hm : m∈S := max'_mem ..
  have pm := (pr m hm).1
  have no2 : ¬m∣2 := fun dv => (pr m hm).2 ((Nat.prime_dvd_prime_iff_eq pm Nat.prime_two).mp dv)
  have nprod : ¬ m∣∏ p∈S,(p+1) := by
    intro dv
    obtain ⟨p,hp,hdiv⟩ := pm.prime.exists_mem_finset_dvd dv
    have cmp : p≤ m := le_max' S _ hp
    have lower := Nat.le_of_dvd (Nat.succ_pos p) hdiv
    have op := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2)
    have om := Nat.odd_iff.mp (pm.odd_of_ne_two (pr m hm).2)
    have eq : p=m := by omega
    rw [eq] at hdiv
    exact pm.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_right (dvd_refl m)).mp hdiv))
  have dv : m ∣ (2^a+1)*2^b*(∏ p∈S,(p+1)) := by
    rw [bal]
    exact (dvd_prod_of_mem (fun p:ℕ => p) hm).mul_left _
  have seed := (pm.dvd_mul.mp ((pm.dvd_mul.mp dv).resolve_right nprod)).resolve_right
    (fun dv => no2 (pm.dvd_of_dvd_pow dv))
  exact (le_max' S _ hq).trans (Nat.le_of_dvd (by positivity) seed)

end Forest31Board

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
open Finset

/-- Can the residual support, outside a fixed finite interval, be covered by two
prime paths? Each step of a path uses an actual equality q+1=2^k p with k>0.
The local inequalities restrict each next prime in the increasing computation
before the terminal exponent a is known. -/
def H1 : Prop :=
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  ∃ B : ℕ, ∀ a U, good a U → ∃ V W : Finset ℕ, path U V ∧ path U W ∧ cover U V W B

/-- When two paths cover all primes outside a fixed bound, must one path have
uniformly bounded vertices? The paths may overlap and may consist of a single
vertex. The integer K may depend on the bound for the complement. -/
def H2 : Prop :=
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  ∀ B : ℕ, ∃ K : ℕ, ∀ a U, good a U → ∀ V W : Finset ℕ, path U V → path U W →
    cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K)

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H2 := by
  classical
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  intro first second
  change (∃ B : ℕ, ∀ a U, good a U → ∃ V W : Finset ℕ, path U V ∧ path U W ∧ cover U V W B) at first
  change (∀ B : ℕ, ∃ K : ℕ, ∀ a U, good a U → ∀ V W : Finset ℕ, path U V → path U W → cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K)) at second
  obtain ⟨B,hB⟩ := first
  obtain ⟨K,hK⟩ := second B
  obtain ⟨M,hM⟩ := Forest31Ref.residual_one_path_free (max B K)
  refine ⟨max M 256,?_⟩
  intro a U ha sieve pr no E supplier
  by_cases large : 256<a
  swap
  · exact (Nat.le_of_not_gt large).trans (le_max_right _ _)
  apply le_trans ?_ (le_max_left _ _)
  have simple (p : ℕ) (hp : p∈U) := And.intro (pr p hp).1 (pr p hp).2.1
  have floor : ∀ p∈U,4≤p := by
    intro p hp
    obtain ⟨pp,p2,_,_,_,rest⟩ := pr p hp
    have pn : p≠3 := by
      rintro rfl
      exact rest (by decide)
    have := pp.two_le
    omega
  have cop : ∀ p∈U, (2237301:ℕ).Coprime p := by
    intro p hp
    obtain ⟨pp,_,p11,p31,_,rest⟩ := pr p hp
    have p3 : p≠3 := by
      rintro rfl
      exact rest (by decide)
    rw [show (2237301:ℕ)=3^8*11*31 by decide]
    exact ((((Nat.coprime_primes Nat.prime_three pp).mpr p3.symm).pow_left 8).mul_left
      ((Nat.coprime_primes (by decide : Nat.Prime 11) pp).mpr p11.symm)).mul_left
      ((Nat.coprime_primes (by decide : Nat.Prime 31) pp).mpr p31.symm)
  have goodU : good a U := by
    refine ⟨?_,large,sieve,pr,no,supplier,Forest31Team.extra_indices pr E,?_,?_⟩
    · exact Forest31LegalTree.run_of_balance (by omega) (by decide) simple floor cop
        (Forest31Board.normalize.mp E)
    · intros b t u
      exact Forest31NT.sparse_31 pr E
    · exact Forest31Prefix.first_four (by omega) pr E
  obtain ⟨V,W,pv,pw,both⟩ := hB a U goodU
  have useOne (A X : Finset ℕ) (actual : path U A) (small : ∀ p∈X, p≤K)
      (coverage : cover U A X B) : a≤M := by
    obtain ⟨n,p,k,rfl,mem,inj,edge⟩ := actual
    refine hM a n U p k (by omega) simple E mem inj ?_ edge
    intro q hq
    obtain ⟨hu,off⟩ := mem_sdiff.mp hq
    by_cases hx : q∈X
    · exact (small q hx).trans (le_max_right _ _)
    · exact (coverage q hu off hx).trans (le_max_left _ _)
  rcases hK a U goodU V W pv pw both with small|small
  · exact useOne W V pw small (fun p hp a b => both p hp b a)
  · exact useOne V W pv small both

/-- The converse ensures both path statements hold whenever the original
registered uniform exponent bound holds. -/
theorem converse (original : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1.H2) : H1 ∧ H2 := by
  classical
  let next := fun x y : ℕ × ℕ × Finset ℕ =>
    let b := x.1
    let D := x.2.1
    let S := x.2.2
    ∃ p ∈ S, ∃ k u : ℕ, p.Prime ∧ (∀ q ∈ S, p ≤ q) ∧
      p+1=2^k*u ∧ 0<k ∧ Odd u ∧ u∣D ∧ 2^b<D ∧ D<(p+1)*(D-2^b) ∧
      (p+1)*(2*D) ≤ (p+1)*(2^(b+1)+1)+4*D*(D.primeFactorsList.length+2) ∧
      y=(b+k,D/u*p,S.erase p)
  let good := fun (a : ℕ) (U : Finset ℕ) =>
    Relation.ReflTransGen next (21,2237301,U) (a,2^a+1,∅) ∧ 256<a ∧
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) ∧
    (∀ p∈U, p.Prime ∧ p≠2 ∧ p≠11 ∧ p≠31 ∧ p≠43 ∧
      p∉({3,5,7,13,17,19,103,617,398581} : Finset ℕ)) ∧
    (¬11∣2^a+1) ∧ (∃! q : ℕ, q∈U ∧ 11∣q+1) ∧
    (∀ d∈({7,8,23,31,43,47,53,61,71,79,93,101,103,109,127,128,129,139,151,163,167,179,191,193,197,199,211,223,229,251,256}:Finset ℕ), a%(2*d)≠d) ∧
    (∀ b t u : ℕ, 5≤b → Odd b → Odd t → Odd u → t%3≠1 → u%3≠1 → a≠b*t*u) ∧
    ∃ p∈U, (∀ q∈U, p≤q) ∧ p∈({23,47,53,61}:Finset ℕ)
  let path := fun (U V : Finset ℕ) =>
    ∃ (n : ℕ) (p k : ℕ→ℕ), V=(Finset.range (n+1)).image p ∧
      (∀ i≤n,p i∈U) ∧ Set.InjOn p (Finset.range (n+1)) ∧
      ∀ i<n, 0<k i ∧ p (i+1)+1=2^(k i)*p i
  let cover := fun (U V W : Finset ℕ) (B : ℕ) => ∀ p∈U, p∉V → p∉W → p≤B
  obtain ⟨M,hM⟩ := original
  have bounded {a U} (c : good a U) : ∀ p∈U, p≤2^M+1 := by
    obtain ⟨run,large,sieve,prime,no,sup,_⟩ := c
    have E := Forest31LegalTree.run_to_balance run
    have h' := hM a U (by omega) sieve prime no (Forest31Board.normalize.mpr E) sup
    intro p hp
    exact (Forest31Board.support_le_seed (fun p hp => ⟨(prime p hp).1,(prime p hp).2.1⟩) E p hp).trans
      (Nat.add_le_add_right (Nat.pow_le_pow_right (by decide : 0<2) h') 1)
  constructor
  · change ∃ B : ℕ, ∀ a U, good a U → ∃ V W : Finset ℕ, path U V ∧ path U W ∧ cover U V W B
    refine ⟨2^M+1,?_⟩
    intro a U c
    have cap := bounded c
    obtain ⟨_,_,_,_,_,sup,_⟩ := c
    obtain ⟨p,hp,_⟩ := sup
    have singleton : path U {p} := by
      refine ⟨0,fun _ => p,fun _ => 1,by simp,fun _ _ => hp.1,?_,fun i hi => by omega⟩
      intro i hi j hj _
      have a := mem_range.mp hi
      have b := mem_range.mp hj
      omega
    exact ⟨{p},{p},singleton,singleton,fun q hq _ _ => cap q hq⟩
  · change ∀ B : ℕ, ∃ K : ℕ, ∀ a U, good a U → ∀ V W : Finset ℕ, path U V → path U W → cover U V W B → (∀ p∈V, p≤K) ∨ (∀ p∈W, p≤K)
    intro B
    refine ⟨2^M+1,?_⟩
    intro a U c V W P _ _
    obtain ⟨n,p,k,rfl,mem,_,_⟩ := P
    apply Or.inl
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact bounded c _ (mem i (by have := mem_range.mp hi; omega))
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H2_R1
