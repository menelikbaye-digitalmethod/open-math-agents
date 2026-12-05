import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-! The 49 possible prime divisors of the binary exponent in this step are all impossible. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts exists_prime_mod3 zmod_ne_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (setup hK5 mod_of_dvd_two_mod_four)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1 (tpd)

-- Two factors congruent to 2 modulo 3 each supply a prime in that class.
-- A shared prime violates squarefreeness. Distinct primes both supply 3.
private theorem collision {m x y : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2)
    (E : (2^m+1)*(1+5^4)*∏ p ∈ P, (p+1) = 2^(m+1)*5^4*∏ p ∈ P, p)
    (hd : x*y ∣ 2^m+1) (hx : x%3=2) (hy : y%3=2)
    (h2 : ¬ 2 ∣ x*y) (h5 : ¬ 5 ∣ x*y) : False := by
  obtain ⟨p, hp, hpx, hp3⟩ := exists_prime_mod3 _ hx
  obtain ⟨r, hr, hry, hr3⟩ := exists_prime_mod3 _ hy
  obtain ⟨_, source, unique, _, square, _⟩ := facts hP (hK5 4) E
  have pd : p ∣ x*y := dvd_mul_of_dvd_left hpx _
  have rd : r ∣ x*y := dvd_mul_of_dvd_right hry _
  have p2 : p ≠ 2 := fun h => h2 (h ▸ pd)
  have r2 : r ≠ 2 := fun h => h2 (h ▸ rd)
  have p5 : p ∉ ({5} : Finset ℕ) := fun h => h5 (Finset.mem_singleton.mp h ▸ pd)
  have r5 : r ∉ ({5} : Finset ℕ) := fun h => h5 (Finset.mem_singleton.mp h ▸ rd)
  have eq := unique 3 Nat.prime_three (by decide) (by decide)
    p (source p hp p2 p5 (pd.trans hd)) r (source r hr r2 r5 (rd.trans hd)) (by omega) (by omega)
  subst r
  exact square p hp p2 p5 ((Nat.mul_dvd_mul hpx hry).trans hd)

private theorem cert_16271191 : Nat.Prime 16271191 := by
  refine lucas_primality 16271191 (3 : ZMod 16271191) ?_ (fun q hq hd => ?_)
  · rw [show 16271191-1 = 16271190 by norm_num]
    reduce_mod_char
  · have e : 16271191-1 = [2^1, 3^2, 5^1, 13^1, 13907^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (16271191-1)/2 = 8135595 by norm_num]
      have val : (3 : ZMod 16271191)^8135595 = ((16271190 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (16271191-1)/3 = 5423730 by norm_num]
      have val : (3 : ZMod 16271191)^5423730 = ((8194362 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (16271191-1)/5 = 3254238 by norm_num]
      have val : (3 : ZMod 16271191)^3254238 = ((8919392 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (16271191-1)/13 = 1251630 by norm_num]
      have val : (3 : ZMod 16271191)^1251630 = ((1707681 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (16271191-1)/13907 = 1170 by norm_num]
      have val : (3 : ZMod 16271191)^1170 = ((8578763 : ℕ) : ZMod 16271191) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)

private theorem cert_2099331561841897633 : Nat.Prime 2099331561841897633 := by
  refine lucas_primality 2099331561841897633 (5 : ZMod 2099331561841897633) ?_ (fun q hq hd => ?_)
  · rw [show 2099331561841897633-1 = 2099331561841897632 by norm_num]
    reduce_mod_char
  · have e : 2099331561841897633-1 = [2^5, 3^1, 103^1, 1723^1, 7573^1, 16271191^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/2 = 1049665780920948816 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^1049665780920948816 = ((2099331561841897632 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/3 = 699777187280632544 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^699777187280632544 = ((1058763549603042455 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/103 = 20381859823707744 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^20381859823707744 = ((675176481286211120 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/1723 = 1218416460732384 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^1218416460732384 = ((152153450199180832 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/7573 = 277212671575584 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^277212671575584 = ((1195501153986876115 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq cert_16271191).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (2099331561841897633-1)/16271191 = 129021382752 by norm_num]
      have val : (5 : ZMod 2099331561841897633)^129021382752 = ((91376326722939956 : ℕ) : ZMod 2099331561841897633) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)

private theorem cert_28136152951 : Nat.Prime 28136152951 := by
  refine lucas_primality 28136152951 (3 : ZMod 28136152951) ?_ (fun q hq hd => ?_)
  · rw [show 28136152951-1 = 28136152950 by norm_num]
    reduce_mod_char
  · have e : 28136152951-1 = [2^1, 3^1, 5^2, 89^1, 409^1, 5153^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/2 = 14068076475 by norm_num]
      have val : (3 : ZMod 28136152951)^14068076475 = ((28136152950 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/3 = 9378717650 by norm_num]
      have val : (3 : ZMod 28136152951)^9378717650 = ((11386162250 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/5 = 5627230590 by norm_num]
      have val : (3 : ZMod 28136152951)^5627230590 = ((26390882960 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/89 = 316136550 by norm_num]
      have val : (3 : ZMod 28136152951)^316136550 = ((20452359429 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/409 = 68792550 by norm_num]
      have val : (3 : ZMod 28136152951)^68792550 = ((6473505318 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (28136152951-1)/5153 = 5460150 by norm_num]
      have val : (3 : ZMod 28136152951)^5460150 = ((1203028526 : ℕ) : ZMod 28136152951) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)

private theorem cert_6415042872829 : Nat.Prime 6415042872829 := by
  refine lucas_primality 6415042872829 (2 : ZMod 6415042872829) ?_ (fun q hq hd => ?_)
  · rw [show 6415042872829-1 = 6415042872828 by norm_num]
    reduce_mod_char
  · have e : 6415042872829-1 = [2^2, 3^1, 19^1, 28136152951^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (6415042872829-1)/2 = 3207521436414 by norm_num]
      have val : (2 : ZMod 6415042872829)^3207521436414 = ((6415042872828 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (6415042872829-1)/3 = 2138347624276 by norm_num]
      have val : (2 : ZMod 6415042872829)^2138347624276 = ((5513590596486 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (6415042872829-1)/19 = 337633835412 by norm_num]
      have val : (2 : ZMod 6415042872829)^337633835412 = ((5595927131180 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq cert_28136152951).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (6415042872829-1)/28136152951 = 228 by norm_num]
      have val : (2 : ZMod 6415042872829)^228 = ((4725953501725 : ℕ) : ZMod 6415042872829) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)

private theorem cert_252587078442657646537 : Nat.Prime 252587078442657646537 := by
  refine lucas_primality 252587078442657646537 (7 : ZMod 252587078442657646537) ?_ (fun q hq hd => ?_)
  · rw [show 252587078442657646537-1 = 252587078442657646536 by norm_num]
    reduce_mod_char
  · have e : 252587078442657646537-1 = [2^3, 3^1, 829^1, 1979^1, 6415042872829^1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (252587078442657646537-1)/2 = 126293539221328823268 by norm_num]
      have val : (7 : ZMod 252587078442657646537)^126293539221328823268 = ((252587078442657646536 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (252587078442657646537-1)/3 = 84195692814219215512 by norm_num]
      have val : (7 : ZMod 252587078442657646537)^84195692814219215512 = ((91113023978569296893 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (252587078442657646537-1)/829 = 304688876287886184 by norm_num]
      have val : (7 : ZMod 252587078442657646537)^304688876287886184 = ((41419836156254860211 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (252587078442657646537-1)/1979 = 127633692997805784 by norm_num]
      have val : (7 : ZMod 252587078442657646537)^127633692997805784 = ((155956975335571249879 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)
    · have eq := (Nat.prime_dvd_prime_iff_eq hq cert_6415042872829).mp (hq.dvd_of_dvd_pow hqx)
      subst q
      rw [show (252587078442657646537-1)/6415042872829 = 39374184 by norm_num]
      have val : (7 : ZMod 252587078442657646537)^39374184 = ((246987769618861362929 : ℕ) : ZMod 252587078442657646537) := by
        push_cast
        reduce_mod_char
      exact val ▸ zmod_ne_one (by norm_num)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  rintro n h hS he h4 _ _ _ _ _ _ _ _ _ ⟨q, hq, hd⟩
  exfalso
  obtain ⟨hP, _, E⟩ := setup h hS
  rw [he] at E
  have binary {t : ℕ} (ht : t % 2 = 1) (htd : t ∣ padicValNat 2 n) := tpd (mod_of_dvd_two_mod_four htd ht h4)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hdvd := binary (t := 653) (by decide) hd
    rw [show (2:ℕ)^1306 = (2^200)^6*2^106 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 116673471615955250495594573135811240886324188129761242915544029656699856458302557265416070842833803773721563973361830433807413
    let y : ℕ := ((2^200)^6*2^106+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^6*2^106+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 683) (by decide) hd
    rw [show (2:ℕ)^1366 = (2^200)^6*2^166 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 4247404264818657138999305956174050798533446150193040233
    let y : ℕ := ((2^200)^6*2^166+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^6*2^166+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 821) (by decide) hd
    rw [show (2:ℕ)^1642 = (2^200)^8*2^42 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 356378849959441965290887469317261822121
    let y : ℕ := ((2^200)^8*2^42+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^8*2^42+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 977) (by decide) hd
    rw [show (2:ℕ)^1954 = (2^200)^9*2^154 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 415313933724293297909
    let y : ℕ := ((2^200)^9*2^154+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^9*2^154+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 983) (by decide) hd
    rw [show (2:ℕ)^1966 = (2^200)^9*2^166 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 58042290388362682867843450704105989041563718448695272948070108188381449993146029057104148286828648684412927427677660259424677410530229908996508124301790353418194439507243272190945388689581633894090335049216392917
    let y : ℕ := ((2^200)^9*2^166+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^9*2^166+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1021) (by decide) hd
    rw [show (2:ℕ)^2042 = (2^200)^10*2^42 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 2602302719893536465167937651457982266208076221947415075532269423818127857128021332728468925039095416430362814455676928193502636276871592970151602277352322065845053382144208431937683995240898925068693
    let y : ℕ := ((2^200)^10*2^42+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^10*2^42+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1061) (by decide) hd
    rw [show (2:ℕ)^2122 = (2^200)^10*2^122 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 49459577
    let y : ℕ := ((2^200)^10*2^122+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^10*2^122+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1153) (by decide) hd
    rw [show (2:ℕ)^2306 = (2^200)^11*2^106 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 109361035361
    let y : ℕ := ((2^200)^11*2^106+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^11*2^106+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1193) (by decide) hd
    rw [show (2:ℕ)^2386 = (2^200)^11*2^186 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 55665356141
    let y : ℕ := ((2^200)^11*2^186+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^11*2^186+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1213) (by decide) hd
    rw [show (2:ℕ)^2426 = (2^200)^12*2^26 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 25893760589
    let y : ℕ := ((2^200)^12*2^26+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^12*2^26+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1277) (by decide) hd
    rw [show (2:ℕ)^2554 = (2^200)^12*2^154 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 858916543349369
    let y : ℕ := ((2^200)^12*2^154+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^12*2^154+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1279) (by decide) hd
    rw [show (2:ℕ)^2558 = (2^200)^12*2^158 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 4290691997
    let y : ℕ := ((2^200)^12*2^158+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^12*2^158+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1291) (by decide) hd
    rw [show (2:ℕ)^2582 = (2^200)^12*2^182 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 5024694586458429351986046167371826130316951956646312584533
    let y : ℕ := ((2^200)^12*2^182+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^12*2^182+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1321) (by decide) hd
    rw [show (2:ℕ)^2642 = (2^200)^13*2^42 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 57179215517
    let y : ℕ := ((2^200)^13*2^42+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^13*2^42+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1373) (by decide) hd
    rw [show (2:ℕ)^2746 = (2^200)^13*2^146 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 123906905264936191900371461
    let y : ℕ := ((2^200)^13*2^146+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^13*2^146+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1423) (by decide) hd
    rw [show (2:ℕ)^2846 = (2^200)^14*2^46 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 5693
    let y : ℕ := ((2^200)^14*2^46+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^14*2^46+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1433) (by decide) hd
    rw [show (2:ℕ)^2866 = (2^200)^14*2^66 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 44461655778705001209464244077
    let y : ℕ := ((2^200)^14*2^66+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^14*2^66+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1447) (by decide) hd
    rw [show (2:ℕ)^2894 = (2^200)^14*2^94 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 4913817247313447742761
    let y : ℕ := ((2^200)^14*2^94+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^14*2^94+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1459) (by decide) hd
    rw [show (2:ℕ)^2918 = (2^200)^14*2^118 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 30277164043193
    let y : ℕ := ((2^200)^14*2^118+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^14*2^118+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1499) (by decide) hd
    rw [show (2:ℕ)^2998 = (2^200)^14*2^198 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 36123396542237915182866917
    let y : ℕ := ((2^200)^14*2^198+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^14*2^198+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1523) (by decide) hd
    rw [show (2:ℕ)^3046 = (2^200)^15*2^46 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 108020109149
    let y : ℕ := ((2^200)^15*2^46+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^15*2^46+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1531) (by decide) hd
    rw [show (2:ℕ)^3062 = (2^200)^15*2^62 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 108970457
    let y : ℕ := ((2^200)^15*2^62+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^15*2^62+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1553) (by decide) hd
    rw [show (2:ℕ)^3106 = (2^200)^15*2^106 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 16733127737
    let y : ℕ := ((2^200)^15*2^106+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^15*2^106+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1559) (by decide) hd
    rw [show (2:ℕ)^3118 = (2^200)^15*2^118 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 34925072803457
    let y : ℕ := ((2^200)^15*2^118+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^15*2^118+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1613) (by decide) hd
    rw [show (2:ℕ)^3226 = (2^200)^16*2^26 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 13309353353
    let y : ℕ := ((2^200)^16*2^26+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^16*2^26+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1637) (by decide) hd
    rw [show (2:ℕ)^3274 = (2^200)^16*2^74 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 815385398072737702720655993198444443220477127444742407505851066980572555159340053208159643519743914706017891640754129769856404309832668299134735019522351240977129000190401779549496312365916185970230545384942546680901120684449685965156958570117616835563166076569133588765449650996932921824760635129016085487267080424104683158477017241939770732223051634114661586681017721066350068990450367804268293861859794987795638249067777877114534825339004294822616826908517
    let y : ℕ := ((2^200)^16*2^74+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^16*2^74+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1669) (by decide) hd
    rw [show (2:ℕ)^3338 = (2^200)^16*2^138 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 603008777268061313
    let y : ℕ := ((2^200)^16*2^138+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^16*2^138+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1723) (by decide) hd
    rw [show (2:ℕ)^3446 = (2^200)^17*2^46 by rw [← pow_mul, ← pow_add]] at hdvd
    obtain ⟨step, seed, _, _, _, square, _⟩ := facts hP (hK5 4) E
    have hp := seed 2099331561841897633 cert_2099331561841897633 (by decide) (by decide) ((by norm_num : 2099331561841897633 ∣ (2^200)^17*2^46+1).trans hdvd)
    have hb := step 17 (by norm_num) (by decide) (by decide) 2099331561841897633 hp (by norm_num)
    exact square 3 Nat.prime_three (by decide) (by decide) 17 hb (by norm_num)
  · have hdvd := binary (t := 1741) (by decide) hd
    rw [show (2:ℕ)^3482 = (2^200)^17*2^82 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 171393333624397704393043468680497
    let y : ℕ := ((2^200)^17*2^82+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^17*2^82+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1759) (by decide) hd
    rw [show (2:ℕ)^3518 = (2^200)^17*2^118 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 1259804876441
    let y : ℕ := ((2^200)^17*2^118+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^17*2^118+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1787) (by decide) hd
    rw [show (2:ℕ)^3574 = (2^200)^17*2^174 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 264375929
    let y : ℕ := ((2^200)^17*2^174+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^17*2^174+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1801) (by decide) hd
    rw [show (2:ℕ)^3602 = (2^200)^18*2^2 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 23233706849
    let y : ℕ := ((2^200)^18*2^2+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^18*2^2+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1871) (by decide) hd
    rw [show (2:ℕ)^3742 = (2^200)^18*2^142 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 1502718062508964750742788380740008792272513900926961080265393963047862962920160864992552187410634642159268960885477834671665680369888434492512891170489925820674101878337939746725200314632726420570943709684044617374275810103424991150000296297495571082871669451978346234173411587843159053647839832160176924389218562002820238941633040712770875541928964466255641716852072950625930557339926179211630429578339821114255238744456182837688437783773230355223349473736561795802475569024325609576437384521936609779813356280187253812222533657807661203797728265041720156089
    let y : ℕ := ((2^200)^18*2^142+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^18*2^142+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1877) (by decide) hd
    rw [show (2:ℕ)^3754 = (2^200)^18*2^154 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 3210412279966649
    let y : ℕ := ((2^200)^18*2^154+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^18*2^154+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1901) (by decide) hd
    rw [show (2:ℕ)^3802 = (2^200)^19*2^2 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 141266106162590159669461269109571715955677696190832232721168719067483352014697925609033044953977310370211418712701623126380205453025868261460450873147229341738695351604026243894844245546694124923805921281761299950983861859021843240160034544744168651461804526194219495998717302929568664520430321649891569509880799942190916029046218645285588630407177815019959872913509676007499461472584270247378684253852310676830989036238539588696909817354531185344820996273075472689162349148373607898292891268672129624820701110806620390091297
    let y : ℕ := ((2^200)^19*2^2+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^2+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1907) (by decide) hd
    rw [show (2:ℕ)^3814 = (2^200)^19*2^14 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 948679334770882116578007929
    let y : ℕ := ((2^200)^19*2^14+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^14+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1913) (by decide) hd
    rw [show (2:ℕ)^3826 = (2^200)^19*2^26 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 1591150987961
    let y : ℕ := ((2^200)^19*2^26+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^26+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1973) (by decide) hd
    rw [show (2:ℕ)^3946 = (2^200)^19*2^146 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 6314120873
    let y : ℕ := ((2^200)^19*2^146+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^146+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1979) (by decide) hd
    rw [show (2:ℕ)^3958 = (2^200)^19*2^158 by rw [← pow_mul, ← pow_add]] at hdvd
    obtain ⟨step, seed, _, _, _, square, _⟩ := facts hP (hK5 4) E
    have hp := seed 252587078442657646537 cert_252587078442657646537 (by decide) (by decide) ((by norm_num : 252587078442657646537 ∣ (2^200)^19*2^158+1).trans hdvd)
    have hb := step 197 (by norm_num) (by decide) (by decide) 252587078442657646537 hp (by norm_num)
    exact square 3 Nat.prime_three (by decide) (by decide) 197 hb (by norm_num)
  · have hdvd := binary (t := 1997) (by decide) hd
    rw [show (2:ℕ)^3994 = (2^200)^19*2^194 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 3276805409
    let y : ℕ := ((2^200)^19*2^194+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^194+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 1999) (by decide) hd
    rw [show (2:ℕ)^3998 = (2^200)^19*2^198 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 189513197
    let y : ℕ := ((2^200)^19*2^198+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^19*2^198+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2003) (by decide) hd
    rw [show (2:ℕ)^4006 = (2^200)^20*2^6 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 250739578049
    let y : ℕ := ((2^200)^20*2^6+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^20*2^6+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2053) (by decide) hd
    rw [show (2:ℕ)^4106 = (2^200)^20*2^106 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 45092093
    let y : ℕ := ((2^200)^20*2^106+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^20*2^106+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2087) (by decide) hd
    rw [show (2:ℕ)^4174 = (2^200)^20*2^174 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 92053397
    let y : ℕ := ((2^200)^20*2^174+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^20*2^174+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2113) (by decide) hd
    rw [show (2:ℕ)^4226 = (2^200)^21*2^26 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 1216494706859915129
    let y : ℕ := ((2^200)^21*2^26+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^21*2^26+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2129) (by decide) hd
    rw [show (2:ℕ)^4258 = (2^200)^21*2^58 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 451991976928000319496195197770521473
    let y : ℕ := ((2^200)^21*2^58+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^21*2^58+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2161) (by decide) hd
    rw [show (2:ℕ)^4322 = (2^200)^21*2^122 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 14170964957
    let y : ℕ := ((2^200)^21*2^122+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^21*2^122+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2179) (by decide) hd
    rw [show (2:ℕ)^4358 = (2^200)^21*2^158 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 409199473997
    let y : ℕ := ((2^200)^21*2^158+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^21*2^158+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
  · have hdvd := binary (t := 2203) (by decide) hd
    rw [show (2:ℕ)^4406 = (2^200)^22*2^6 by rw [← pow_mul, ← pow_add]] at hdvd
    let x : ℕ := 379808347181
    let y : ℕ := ((2^200)^22*2^6+1)/(5*x)
    apply collision hP E ((show x*y ∣ (2^200)^22*2^6+1 by norm_num [x,y]).trans hdvd) <;> norm_num [x,y]
