import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1
-- Step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R2.H1.R1.H2.R1
-- Credit: @muhuuh

/-!
The hypotheses are contradictory. Since `a mod 818 = 409`, `2 ^ 409 + 1` divides `2 ^ a + 1`.
The prime `Q = 18791937710720575305760721588966789412396307` divides `2 ^ 409 + 1` (Lucas certificates below),
so `Q` is a simple prime of `n`. Then `418303 ∣ Q + 1` makes `418303` simple, and `398581 ∣ 1 + 3 ^ 13`
makes `398581` simple. Now `19` divides both `398581 + 1` and `418303 + 1`, so `19` has two sources,
which the balance equation forbids.
-/

namespace OMA.P_Erdos1052_409_q44_e13

lemma lucas_ne_one' {p a e r : ℕ}
    (hpow : (a : ZMod p) ^ e = ((r : ℕ) : ZMod p))
    (hr : r % p ≠ 1 % p) : (a : ZMod p) ^ e ≠ 1 := by
  rw [hpow]
  intro h
  have h1 : ((r : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  exact hr ((ZMod.natCast_eq_natCast_iff' r 1 p).mp h1)

theorem prime_p8 : Nat.Prime 76097821 := by
  refine lucas_primality 76097821 (2 : ZMod 76097821) ?_
    (fun q hq hd => ?_)
  · rw [show 76097821 - 1 = 76097820 from by norm_num]
    reduce_mod_char
  · have e : 76097821 - 1 =
        [2 ^ 2, 3 ^ 1, 5 ^ 1, 613 ^ 1, 2069 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76097821 - 1) / 2 = 38048910 from by norm_num]
      exact lucas_ne_one' (r := 76097820) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76097821 - 1) / 3 = 25365940 from by norm_num]
      exact lucas_ne_one' (r := 46208610) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76097821 - 1) / 5 = 15219564 from by norm_num]
      exact lucas_ne_one' (r := 67095305) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76097821 - 1) / 613 = 124140 from by norm_num]
      exact lucas_ne_one' (r := 30497368) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (76097821 - 1) / 2069 = 36780 from by norm_num]
      exact lucas_ne_one' (r := 12914119) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_p22 : Nat.Prime 2215559895519021440219 := by
  refine lucas_primality 2215559895519021440219 (2 : ZMod 2215559895519021440219) ?_
    (fun q hq hd => ?_)
  · rw [show 2215559895519021440219 - 1 = 2215559895519021440218 from by norm_num]
    reduce_mod_char
  · have e : 2215559895519021440219 - 1 =
        [2 ^ 1, 1129 ^ 1, 95327 ^ 1, 2216611 ^ 1, 4643593 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2215559895519021440219 - 1) / 2 = 1107779947759510720109 from by norm_num]
      exact lucas_ne_one' (r := 2215559895519021440218) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2215559895519021440219 - 1) / 1129 = 1962409119148823242 from by norm_num]
      exact lucas_ne_one' (r := 1416418593578258713070) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2215559895519021440219 - 1) / 95327 = 23241682792063334 from by norm_num]
      exact lucas_ne_one' (r := 54393070102524422779) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2215559895519021440219 - 1) / 2216611 = 999525805619038 from by norm_num]
      exact lucas_ne_one' (r := 2061247776838817749616) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (2215559895519021440219 - 1) / 4643593 = 477121895807626 from by norm_num]
      exact lucas_ne_one' (r := 1743328227015456420489) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_p29a : Nat.Prime 15693914088789197333748406063 := by
  refine lucas_primality 15693914088789197333748406063 (3 : ZMod 15693914088789197333748406063) ?_
    (fun q hq hd => ?_)
  · rw [show 15693914088789197333748406063 - 1 = 15693914088789197333748406062 from by norm_num]
    reduce_mod_char
  · have e : 15693914088789197333748406063 - 1 =
        [2 ^ 1, 3 ^ 1, 983 ^ 1, 1201 ^ 1, 2215559895519021440219 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15693914088789197333748406063 - 1) / 2 = 7846957044394598666874203031 from by norm_num]
      exact lucas_ne_one' (r := 15693914088789197333748406062) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15693914088789197333748406063 - 1) / 3 = 5231304696263065777916135354 from by norm_num]
      exact lucas_ne_one' (r := 8483771467723401273347300050) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15693914088789197333748406063 - 1) / 983 = 15965324607110068498218114 from by norm_num]
      exact lucas_ne_one' (r := 7311836770873431575613559823) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15693914088789197333748406063 - 1) / 1201 = 13067372263771188454411662 from by norm_num]
      exact lucas_ne_one' (r := 147774568708574136303104669) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_p22).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (15693914088789197333748406063 - 1) / 2215559895519021440219 = 7083498 from by norm_num]
      exact lucas_ne_one' (r := 11287063483670632452592277455) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_p29b : Nat.Prime 62775656355156789334993624253 := by
  refine lucas_primality 62775656355156789334993624253 (2 : ZMod 62775656355156789334993624253) ?_
    (fun q hq hd => ?_)
  · rw [show 62775656355156789334993624253 - 1 = 62775656355156789334993624252 from by norm_num]
    reduce_mod_char
  · have e : 62775656355156789334993624253 - 1 =
        [2 ^ 2, 15693914088789197333748406063 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (62775656355156789334993624253 - 1) / 2 = 31387828177578394667496812126 from by norm_num]
      exact lucas_ne_one' (r := 62775656355156789334993624252) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_p29a).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (62775656355156789334993624253 - 1) / 15693914088789197333748406063 = 4 from by norm_num]
      exact lucas_ne_one' (r := 16) (by push_cast; reduce_mod_char)
        (by norm_num)

theorem prime_Q : Nat.Prime 18791937710720575305760721588966789412396307 := by
  refine lucas_primality 18791937710720575305760721588966789412396307 (3 : ZMod 18791937710720575305760721588966789412396307) ?_
    (fun q hq hd => ?_)
  · rw [show 18791937710720575305760721588966789412396307 - 1 = 18791937710720575305760721588966789412396306 from by norm_num]
    reduce_mod_char
  · have e : 18791937710720575305760721588966789412396307 - 1 =
        [2 ^ 1, 3 ^ 1, 7 ^ 1, 229 ^ 1, 409 ^ 1, 76097821 ^ 1, 62775656355156789334993624253 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 2 = 9395968855360287652880360794483394706198153 from by norm_num]
      exact lucas_ne_one' (r := 18791937710720575305760721588966789412396306) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 3 = 6263979236906858435253573862988929804132102 from by norm_num]
      exact lucas_ne_one' (r := 4269206768110167759221037730824435197672310) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 7 = 2684562530102939329394388798423827058913758 from by norm_num]
      exact lucas_ne_one' (r := 12021731095482476072148934146633840645085231) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 229 = 82060863365592031902885247113392093503914 from by norm_num]
      exact lucas_ne_one' (r := 15227578827736661931973714623475649196785931) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 409 = 45946057972421944512862399973023934993634 from by norm_num]
      exact lucas_ne_one' (r := 8775822706851921358293844169666179390213422) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_p8).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 76097821 = 246944491494974281928003189328729786 from by norm_num]
      exact lucas_ne_one' (r := 1775020633304349379576379200712736118555119) (by push_cast; reduce_mod_char)
        (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_p29b).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (18791937710720575305760721588966789412396307 - 1) / 62775656355156789334993624253 = 299350716532602 from by norm_num]
      exact lucas_ne_one' (r := 12542012648208481620567780427268405145354770) (by push_cast; reduce_mod_char)
        (by norm_num)

end OMA.P_Erdos1052_409_q44_e13

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow kernel_balance_one) in
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 (two_pow_add_one_dvd_of_odd_mul) in
theorem OMA.solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R1.H1 := by
  refine ⟨0, fun n h hiff he _ _ _ b409 _ _ _ _ => ?_⟩
  exfalso
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.not_le.mp this)) hpos
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by simp [he])
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  rw [he] at E
  have hK3 : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 13 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  obtain ⟨S1, S2, S3, -, -, -, S7, -⟩ := facts hP hK3 E
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  have hd : 2 ^ 409 + 1 ∣ 2 ^ n.factorization 2 + 1 := by
    apply two_pow_add_one_dvd_of_odd_mul
    rw [Nat.factorization_def n Nat.prime_two]
    simpa using b409
  have hQd : 18791937710720575305760721588966789412396307 ∣ 2 ^ n.factorization 2 + 1 := by
    refine dvd_trans ?_ hd
    rw [show (2:ℕ) ^ 409 = (2 ^ 200) ^ 2 * 2 ^ 9 by rw [← pow_mul, ← pow_add]]
    norm_num
  have gQ := S2 18791937710720575305760721588966789412396307 OMA.P_Erdos1052_409_q44_e13.prime_Q (by norm_num) (hnz (by norm_num)) hQd
  have g418303 := S1 418303 (by norm_num) (by norm_num) (hnz (by norm_num)) 18791937710720575305760721588966789412396307 gQ (by norm_num)
  have g398581 := S7 398581 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
  have h19 := S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 398581 g398581
    418303 g418303 (by norm_num) (by norm_num)
  norm_num at h19
