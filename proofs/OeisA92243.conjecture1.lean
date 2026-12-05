import FormalConjectures.OEIS.«92243»

/-! A finite certificate for the prime-gap score. A number in the scan range is
composite precisely when it has a prime divisor at most 1920, apart from the
small prime cases handled directly. Each block verifies its ending prime
index, last prime, last gap, and cumulative score in the Lean kernel.

Based on the original certificate by Vincent T. Mossman and hafidh561. Each
checkpoint below names the next odd candidate and the state after scanning
up to that boundary. The generic step checks the transition in the kernel. -/

open OeisA92243

namespace OMA.PrimeGap

structure State where
  index : ℕ
  last : ℕ
  gap : ℕ
  score : ℤ
  deriving DecidableEq

def next (s : State) (p : ℕ) : State :=
  let gap := p - s.last
  ⟨s.index + 1, p, gap, s.score + ((gap : ℤ) - s.gap).sign⟩

def Valid (b : ℕ) (s : State) : Prop :=
  2 ≤ s.index ∧ Nat.count Nat.Prime b = s.index + 1 ∧
  Nat.nth Nat.Prime s.index = s.last ∧ OeisA92243.primeGap s.index = s.gap ∧ a s.index = s.score

lemma score_succ {i : ℕ} (hi : 2 ≤ i) :
    a (i + 1) = a i + ((OeisA92243.primeGap (i + 1) : ℤ) - OeisA92243.primeGap i).sign := by
  simp only [a, if_neg (show ¬ i + 1 ≤ 1 by omega), if_neg (show ¬ i ≤ 1 by omega)]
  exact Finset.sum_Icc_succ_top (by omega : 2 ≤ i + 1) _

lemma valid_next {b : ℕ} {s : State} (hs : Valid b s) (hp : b.Prime) :
    Valid (b+1) (next s b) := by
  obtain ⟨hi, hc, hl, hg, ha⟩ := hs
  have hn : Nat.nth Nat.Prime (s.index + 1) = b := hc ▸ Nat.nth_count hp
  have hgap : OeisA92243.primeGap (s.index+1) = b - s.last := by simp [OeisA92243.primeGap, hn, hl]
  exact ⟨by dsimp [next]; omega, by simp [next, Nat.count_succ, hc, hp],
    hn, hgap, by simp [next, score_succ hi, hgap, hg, ha]⟩

lemma valid_skip {b : ℕ} {s : State} (hs : Valid b s) (hp : ¬ b.Prime) :
    Valid (b+1) s :=
  ⟨hs.1, by simpa only [Nat.count_succ, if_neg hp, add_zero] using hs.2.1,
    hs.2.2⟩


-- All possible composite scan entries have a prime factor at most 1920.
def sieveProduct : ℕ := 330299814997665459752503875936311543658654867563977165754682006007076789023726298028755353475271999414453764134871401945863424316247498974525140884502213619463897242701793280976314619522940952707678656355866315555813453709146270396483864711972590100553162544989477344756108882470964672146103057849578011704570100638149372613055636349494040526380005363336573870322107486828807474961912982325253455883323020690855949007426633568611938908672810913185726817817735856245280443222830596087494005801000571579740438132076783124492309104396505888935213078665394872422903777412625904361394221872967927700481448076066485794738700362833072432132949703400435636025207134810624436376055618005498163855585536582182713434179261367383522239622181965584795602707040077669355630046755401445847804541645846120576194385396822416810

set_option maxRecDepth 16384 in
lemma product_dvd_fact : sieveProduct ∣ Nat.factorial 1920 :=
  Nat.dvd_of_mod_eq_zero (by rfl)

set_option maxRecDepth 16384 in
lemma small_divisors : ((List.range 1920).all fun i => sieveProduct ^ 10 % (i+1) == 0) = true := by
  decide +kernel

lemma divides_sieve {q : ℕ} (hq : q.Prime) (hle : q ≤ 1920) : q ∣ sieveProduct := by
  have hem : q-1 ∈ List.range 1920 := List.mem_range.mpr (by have := hq.two_le; omega)
  have h := List.all_eq_true.mp small_divisors (q-1) hem
  apply hq.dvd_of_dvd_pow (n := 10)
  apply Nat.dvd_of_mod_eq_zero
  simpa [Nat.sub_add_cancel hq.one_le] using h

def smallTest (n : ℕ) : Bool :=
  if n ≤ 43 then decide n.Prime else Nat.gcd n 60415263063373835637355132068513997507264512000000000 == 1

lemma small_spec (n : ℕ) (hle : n ≤ 1920) : smallTest n = true ↔ n.Prime := by
  unfold smallTest
  split_ifs with h
  · simp
  have hf : Nat.factorial 43 = 60415263063373835637355132068513997507264512000000000 := by rfl
  rw [← hf, beq_iff_eq]
  change n.Coprime (Nat.factorial 43) ↔ n.Prime
  constructor
  · intro hc
    by_contra hnp
    have hm := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hmin := (Nat.coprime_factorial_iff (by omega : n ≠ 1)).mp hc
    nlinarith
  · intro hp
    exact hp.coprime_factorial_of_lt (by omega)

def test (n : ℕ) : Bool :=
  if n ≤ 1920 then smallTest n else
    n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && Nat.gcd n sieveProduct == 1

lemma test_spec (n : ℕ) (hn : n < 3666582) : test n = true ↔ n.Prime := by
  unfold test
  split_ifs with hsmall
  · exact small_spec n hsmall
  simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have hfac := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
    have hp := Nat.minFac_prime (by omega : n ≠ 1)
    have hbound : n.minFac ≤ 1920 := by nlinarith
    have bad := Nat.not_coprime_of_dvd_of_dvd hp.one_lt (Nat.minFac_dvd n)
      (divides_sieve hp hbound)
    exact bad h.2
  · intro hp
    have hm (q : ℕ) (hq : q.Prime) (hle : q ≤ 1920) : n % q ≠ 0 := by
      intro h
      exact (hp.eq_one_or_self_of_dvd q (Nat.dvd_of_mod_eq_zero h)).elim
        hq.ne_one (by omega)
    exact ⟨⟨⟨hm 2 (by decide) (by decide), hm 3 (by decide) (by decide)⟩,
      hm 5 (by decide) (by decide)⟩, by
      exact hp.coprime_iff_not_dvd.mpr fun hd => hsmall (hp.dvd_factorial.mp (hd.trans product_dvd_fact))⟩

lemma initial : Valid 6 ⟨2,5,2,1⟩ := by
  refine ⟨by decide, by decide +kernel, Nat.nth_prime_two_eq_five, ?_, OeisA92243.a_2⟩
  simp [OeisA92243.primeGap, Nat.nth_prime_two_eq_five, Nat.nth_prime_one_eq_three]

def scanOdd : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ → State
  | 0, _, i, last, gap, score => ⟨i, last, gap, score⟩
  | k+1, b, i, last, gap, score =>
    if test b then
      scanOdd k (b+2) (i+1) b (b-last) (score + ((b-last : ℕ) - (gap : ℤ)).sign)
    else scanOdd k (b+2) i last gap score

lemma odd_valid (k b : ℕ) (s : State) (hs : Valid b s) (hodd : Odd b)
    (hlo : 5 ≤ b) (hbound : b+2*k ≤ 3666583) :
    Valid (b+2*k) (scanOdd k b s.index s.last s.gap s.score) := by
  induction k generalizing b s with
  | zero => simpa [scanOdd] using hs
  | succ k ih =>
    obtain ⟨j, hj⟩ := hodd
    have heven : ¬ (b+1).Prime := by
      intro hp
      obtain ⟨z, hz⟩ := hp.odd_of_ne_two (by omega)
      omega
    have hn : Odd (b+2) := ⟨j+1, by omega⟩
    have he : b+2*(k+1) = b+2+2*k := by omega
    have hlt : b < 3666582 := by omega
    rw [he]
    by_cases hp : b.Prime
    · simpa only [scanOdd, (test_spec b hlt).mpr hp, if_true, next] using
        ih (b+2) (next s b) (valid_skip (valid_next hs hp) heven) hn (by omega) (by omega)
    · have hno : test b = false := Bool.eq_false_iff.mpr (mt (test_spec b hlt).mp hp)
      simpa only [scanOdd, hno, Bool.false_eq_true, if_false] using
        ih (b+2) s (valid_skip (valid_skip hs hp) heven) hn (by omega) (by omega)

lemma odd_advance {b k : ℕ} {s t : State} (hs : Valid b s)
    (ho : Odd b) (hl : 5 ≤ b) (hb : b + 2*k ≤ 3666583)
    (hscan : scanOdd k b s.index s.last s.gap s.score = t) : Valid (b+2*k) t :=
  hscan ▸ odd_valid k b s hs ho hl hb


lemma block0 : Valid 7 ⟨2, 5, 2, 1⟩ := valid_skip initial (by decide)

set_option maxRecDepth 100000 in
section
set_option maxHeartbeats 10000000 in
section

/-- Certify one checkpoint from the preceding one. The numerical obligations
are evaluated at each concrete application of this lemma. -/
lemma checkpoint {b : ℕ} {s : State} (hs : Valid b s) {e : ℕ} {t : State}
    (odd : Odd b := by decide +kernel) (lo : 5 ≤ b := by decide +kernel)
    (bound : e ≤ 3666583 := by decide +kernel)
    (width : b + 2*((e-b)/2) = e := by decide +kernel)
    (scan : scanOdd ((e-b)/2) b s.index s.last s.gap s.score = t := by decide +kernel) :
    Valid e t := by
  have h := odd_advance hs odd lo (width.le.trans bound) scan
  exact width ▸ h

lemma block1 : Valid 16391 ⟨1899, 16381, 12, 35⟩ := checkpoint block0
lemma block2 : Valid 32775 ⟨3512, 32771, 22, 37⟩ := checkpoint block1
lemma block3 : Valid 49159 ⟨5051, 49157, 18, 32⟩ := checkpoint block2
lemma block4 : Valid 65543 ⟨6543, 65539, 2, 38⟩ := checkpoint block3
lemma block5 : Valid 81927 ⟨8008, 81919, 18, 53⟩ := checkpoint block4
lemma block6 : Valid 98311 ⟨9438, 98299, 2, 66⟩ := checkpoint block5
lemma block7 : Valid 114695 ⟨10847, 114691, 2, 51⟩ := checkpoint block6
lemma block8 : Valid 131079 ⟨12250, 131071, 8, 68⟩ := checkpoint block7
lemma block9 : Valid 147463 ⟨13631, 147457, 6, 69⟩ := checkpoint block8
lemma block10 : Valid 163847 ⟨14999, 163841, 22, 83⟩ := checkpoint block9
lemma block11 : Valid 180231 ⟨16356, 180221, 10, 54⟩ := checkpoint block10
lemma block12 : Valid 196615 ⟨17704, 196613, 16, 61⟩ := checkpoint block11
lemma block13 : Valid 212999 ⟨19044, 212987, 6, 47⟩ := checkpoint block12
lemma block14 : Valid 229383 ⟨20378, 229373, 22, 49⟩ := checkpoint block13
lemma block15 : Valid 245767 ⟨21694, 245759, 6, 39⟩ := checkpoint block14
lemma block16 : Valid 262151 ⟨23000, 262147, 8, 54⟩ := checkpoint block15
lemma block17 : Valid 278535 ⟨24317, 278503, 2, 13⟩ := checkpoint block16
lemma block18 : Valid 294919 ⟨25606, 294911, 18, 37⟩ := checkpoint block17
lemma block19 : Valid 311303 ⟨26899, 311299, 6, 39⟩ := checkpoint block18
lemma block20 : Valid 327687 ⟨28222, 327673, 6, 42⟩ := checkpoint block19
lemma block21 : Valid 344071 ⟨29503, 344053, 14, 33⟩ := checkpoint block20
lemma block22 : Valid 360455 ⟨30788, 360439, 18, 27⟩ := checkpoint block21
lemma block23 : Valid 376839 ⟨32055, 376837, 14, 57⟩ := checkpoint block22
lemma block24 : Valid 393223 ⟨33334, 393209, 6, 26⟩ := checkpoint block23
lemma block25 : Valid 409607 ⟨34578, 409597, 8, 28⟩ := checkpoint block24
lemma block26 : Valid 425991 ⟨35852, 425989, 2, 25⟩ := checkpoint block25
lemma block27 : Valid 442375 ⟨37125, 442367, 4, 29⟩ := checkpoint block26
lemma block28 : Valid 458759 ⟨38367, 458747, 18, 33⟩ := checkpoint block27
lemma block29 : Valid 475143 ⟨39627, 475141, 32, 18⟩ := checkpoint block28
lemma block30 : Valid 491527 ⟨40882, 491503, 2, 17⟩ := checkpoint block29
lemma block31 : Valid 507911 ⟨42132, 507907, 6, -1⟩ := checkpoint block30
lemma block32 : Valid 524295 ⟨43389, 524287, 18, 5⟩ := checkpoint block31
lemma block33 : Valid 540679 ⟨44622, 540677, 48, 21⟩ := checkpoint block32
lemma block34 : Valid 557063 ⟨45859, 557059, 2, 33⟩ := checkpoint block33
lemma block35 : Valid 573447 ⟨47087, 573437, 28, 29⟩ := checkpoint block34
lemma block36 : Valid 589831 ⟨48340, 589829, 18, 58⟩ := checkpoint block35
lemma block37 : Valid 606215 ⟨49568, 606181, 8, 51⟩ := checkpoint block36
lemma block38 : Valid 622599 ⟨50804, 622577, 6, 71⟩ := checkpoint block37
lemma block39 : Valid 638983 ⟨51999, 638977, 6, 40⟩ := checkpoint block38
lemma block40 : Valid 655367 ⟨53227, 655357, 6, 38⟩ := checkpoint block39
lemma block41 : Valid 671751 ⟨54438, 671743, 14, 49⟩ := checkpoint block40
lemma block42 : Valid 688135 ⟨55672, 688133, 22, 41⟩ := checkpoint block41
lemma block43 : Valid 704519 ⟨56883, 704507, 30, 58⟩ := checkpoint block42
lemma block44 : Valid 720903 ⟨58097, 720901, 2, 66⟩ := checkpoint block43
lemma block45 : Valid 737287 ⟨59323, 737281, 2, 53⟩ := checkpoint block44
lemma block46 : Valid 753671 ⟨60508, 753659, 12, 12⟩ := checkpoint block45
lemma block47 : Valid 770055 ⟨61737, 770053, 6, 20⟩ := checkpoint block46
lemma block48 : Valid 786439 ⟨62946, 786433, 2, 42⟩ := checkpoint block47
lemma block49 : Valid 802823 ⟨64161, 802811, 12, 60⟩ := checkpoint block48
lemma block50 : Valid 819207 ⟨65347, 819187, 14, 53⟩ := checkpoint block49
lemma block51 : Valid 835591 ⟨66569, 835559, 6, 44⟩ := checkpoint block50
lemma block52 : Valid 851975 ⟨67763, 851971, 14, 46⟩ := checkpoint block51
lemma block53 : Valid 868359 ⟨68969, 868349, 12, 66⟩ := checkpoint block52
lemma block54 : Valid 884743 ⟨70168, 884717, 18, 71⟩ := checkpoint block53
lemma block55 : Valid 901127 ⟨71356, 901111, 14, 82⟩ := checkpoint block54
lemma block56 : Valid 917511 ⟨72546, 917503, 32, 86⟩ := checkpoint block55
lemma block57 : Valid 933895 ⟨73747, 933893, 10, 64⟩ := checkpoint block56
lemma block58 : Valid 950279 ⟨74927, 950269, 18, 66⟩ := checkpoint block57
lemma block59 : Valid 966663 ⟨76115, 966661, 2, 47⟩ := checkpoint block58
lemma block60 : Valid 983047 ⟨77278, 982981, 8, 73⟩ := checkpoint block59
lemma block61 : Valid 999431 ⟨78459, 999389, 12, 55⟩ := checkpoint block60
lemma block62 : Valid 1015815 ⟨79667, 1015813, 44, 69⟩ := checkpoint block61
lemma block63 : Valid 1032199 ⟨80844, 1032193, 2, 87⟩ := checkpoint block62
lemma block64 : Valid 1048583 ⟨82024, 1048573, 2, 92⟩ := checkpoint block63
lemma block65 : Valid 1064967 ⟨83183, 1064957, 4, 81⟩ := checkpoint block64
lemma block66 : Valid 1081351 ⟨84378, 1081337, 6, 118⟩ := checkpoint block65
lemma block67 : Valid 1097735 ⟨85557, 1097729, 12, 122⟩ := checkpoint block66
lemma block68 : Valid 1114119 ⟨86756, 1114117, 6, 165⟩ := checkpoint block67
lemma block69 : Valid 1130503 ⟨87918, 1130501, 4, 144⟩ := checkpoint block68
lemma block70 : Valid 1146887 ⟨89082, 1146881, 4, 145⟩ := checkpoint block69
lemma block71 : Valid 1163271 ⟨90287, 1163263, 6, 134⟩ := checkpoint block70
lemma block72 : Valid 1179655 ⟨91465, 1179649, 8, 152⟩ := checkpoint block71
lemma block73 : Valid 1196039 ⟨92654, 1196033, 4, 118⟩ := checkpoint block72
lemma block74 : Valid 1212423 ⟨93793, 1212401, 4, 101⟩ := checkpoint block73
lemma block75 : Valid 1228807 ⟨94963, 1228789, 6, 103⟩ := checkpoint block74
lemma block76 : Valid 1245191 ⟨96113, 1245187, 18, 126⟩ := checkpoint block75
lemma block77 : Valid 1261575 ⟨97291, 1261571, 4, 152⟩ := checkpoint block76
lemma block78 : Valid 1277959 ⟨98460, 1277957, 46, 126⟩ := checkpoint block77
lemma block79 : Valid 1294343 ⟨99627, 1294339, 30, 137⟩ := checkpoint block78
lemma block80 : Valid 1310727 ⟨100786, 1310723, 4, 134⟩ := checkpoint block79
lemma block81 : Valid 1327111 ⟨101952, 1327099, 8, 146⟩ := checkpoint block80
lemma block82 : Valid 1343495 ⟨103109, 1343491, 12, 99⟩ := checkpoint block81
lemma block83 : Valid 1359879 ⟨104247, 1359871, 12, 130⟩ := checkpoint block82
lemma block84 : Valid 1376263 ⟨105407, 1376257, 20, 115⟩ := checkpoint block83
lemma block85 : Valid 1392647 ⟨106564, 1392631, 12, 117⟩ := checkpoint block84
lemma block86 : Valid 1409031 ⟨107738, 1409027, 10, 128⟩ := checkpoint block85
lemma block87 : Valid 1425415 ⟨108869, 1425371, 4, 121⟩ := checkpoint block86
lemma block88 : Valid 1441799 ⟨110055, 1441771, 14, 127⟩ := checkpoint block87
lemma block89 : Valid 1458183 ⟨111213, 1458179, 10, 123⟩ := checkpoint block88
lemma block90 : Valid 1474567 ⟨112362, 1474559, 10, 118⟩ := checkpoint block89
lemma block91 : Valid 1490951 ⟨113527, 1490941, 8, 107⟩ := checkpoint block90
lemma block92 : Valid 1507335 ⟨114699, 1507321, 20, 96⟩ := checkpoint block91
lemma block93 : Valid 1523719 ⟨115841, 1523707, 6, 82⟩ := checkpoint block92
lemma block94 : Valid 1540103 ⟨116972, 1540087, 8, 76⟩ := checkpoint block93
lemma block95 : Valid 1556487 ⟨118119, 1556473, 20, 65⟩ := checkpoint block94
lemma block96 : Valid 1572871 ⟨119268, 1572869, 16, 58⟩ := checkpoint block95
lemma block97 : Valid 1589255 ⟨120391, 1589251, 2, 35⟩ := checkpoint block96
lemma block98 : Valid 1605639 ⟨121549, 1605631, 2, -7⟩ := checkpoint block97
lemma block99 : Valid 1622023 ⟨122681, 1622009, 16, -18⟩ := checkpoint block98
lemma block100 : Valid 1638407 ⟨123840, 1638353, 4, -20⟩ := checkpoint block99
lemma block101 : Valid 1654791 ⟨124973, 1654789, 2, -14⟩ := checkpoint block100
lemma block102 : Valid 1671175 ⟨126128, 1671161, 22, -14⟩ := checkpoint block101
lemma block103 : Valid 1687559 ⟨127264, 1687549, 18, -1⟩ := checkpoint block102
lemma block104 : Valid 1703943 ⟨128413, 1703941, 38, 2⟩ := checkpoint block103
lemma block105 : Valid 1720327 ⟨129549, 1720321, 14, -31⟩ := checkpoint block104
lemma block106 : Valid 1736711 ⟨130665, 1736701, 12, -32⟩ := checkpoint block105
lemma block107 : Valid 1753095 ⟨131836, 1753093, 24, -33⟩ := checkpoint block106
lemma block108 : Valid 1769479 ⟨132937, 1769473, 32, -61⟩ := checkpoint block107
lemma block109 : Valid 1785863 ⟨134085, 1785857, 4, -47⟩ := checkpoint block108
lemma block110 : Valid 1802247 ⟨135226, 1802239, 8, -67⟩ := checkpoint block109
lemma block111 : Valid 1818631 ⟨136360, 1818617, 6, -71⟩ := checkpoint block110
lemma block112 : Valid 1835015 ⟨137523, 1835003, 4, -62⟩ := checkpoint block111
lemma block113 : Valid 1851399 ⟨138629, 1851391, 18, -72⟩ := checkpoint block112
lemma block114 : Valid 1867783 ⟨139801, 1867771, 2, -93⟩ := checkpoint block113
lemma block115 : Valid 1884167 ⟨140929, 1884133, 12, -91⟩ := checkpoint block114
lemma block116 : Valid 1900551 ⟨142070, 1900543, 2, -57⟩ := checkpoint block115
lemma block117 : Valid 1916935 ⟨143209, 1916921, 4, -59⟩ := checkpoint block116
lemma block118 : Valid 1933319 ⟨144347, 1933301, 12, -64⟩ := checkpoint block117
lemma block119 : Valid 1949703 ⟨145480, 1949657, 18, -104⟩ := checkpoint block118
lemma block120 : Valid 1966087 ⟨146604, 1966079, 30, -92⟩ := checkpoint block119
lemma block121 : Valid 1982471 ⟨147705, 1982467, 20, -66⟩ := checkpoint block120
lemma block122 : Valid 1998855 ⟨148857, 1998839, 12, -80⟩ := checkpoint block121
lemma block123 : Valid 2015239 ⟨150004, 2015213, 10, -81⟩ := checkpoint block122
lemma block124 : Valid 2031623 ⟨151127, 2031611, 12, -78⟩ := checkpoint block123
lemma block125 : Valid 2048007 ⟨152252, 2048003, 10, -105⟩ := checkpoint block124
lemma block126 : Valid 2064391 ⟨153384, 2064389, 10, -113⟩ := checkpoint block125
lemma block127 : Valid 2080775 ⟨154498, 2080763, 4, -90⟩ := checkpoint block126
lemma block128 : Valid 2097159 ⟨155610, 2097143, 10, -121⟩ := checkpoint block127
lemma block129 : Valid 2113543 ⟨156741, 2113523, 10, -140⟩ := checkpoint block128
lemma block130 : Valid 2129927 ⟨157879, 2129903, 12, -132⟩ := checkpoint block129
lemma block131 : Valid 2146311 ⟨159005, 2146307, 4, -111⟩ := checkpoint block130
lemma block132 : Valid 2162695 ⟨160143, 2162681, 18, -143⟩ := checkpoint block131
lemma block133 : Valid 2179079 ⟨161260, 2179063, 14, -141⟩ := checkpoint block132
lemma block134 : Valid 2195463 ⟨162373, 2195461, 18, -117⟩ := checkpoint block133
lemma block135 : Valid 2211847 ⟨163487, 2211821, 4, -102⟩ := checkpoint block134
lemma block136 : Valid 2228231 ⟨164597, 2228221, 12, -121⟩ := checkpoint block135
lemma block137 : Valid 2244615 ⟨165704, 2244611, 22, -141⟩ := checkpoint block136
lemma block138 : Valid 2260999 ⟨166848, 2260967, 6, -155⟩ := checkpoint block137
lemma block139 : Valid 2277383 ⟨167986, 2277377, 10, -171⟩ := checkpoint block138
lemma block140 : Valid 2293767 ⟨169083, 2293757, 6, -169⟩ := checkpoint block139
lemma block141 : Valid 2310151 ⟨170207, 2310137, 30, -164⟩ := checkpoint block140
lemma block142 : Valid 2326535 ⟨171291, 2326517, 10, -133⟩ := checkpoint block141
lemma block143 : Valid 2342919 ⟨172409, 2342869, 30, -113⟩ := checkpoint block142
lemma block144 : Valid 2359303 ⟨173513, 2359267, 6, -143⟩ := checkpoint block143
lemma block145 : Valid 2375687 ⟨174620, 2375671, 30, -145⟩ := checkpoint block144
lemma block146 : Valid 2392071 ⟨175761, 2392067, 10, -134⟩ := checkpoint block145
lemma block147 : Valid 2408455 ⟨176860, 2408437, 6, -137⟩ := checkpoint block146
lemma block148 : Valid 2424839 ⟨177974, 2424833, 6, -129⟩ := checkpoint block147
lemma block149 : Valid 2441223 ⟨179082, 2441221, 12, -150⟩ := checkpoint block148
lemma block150 : Valid 2457607 ⟨180196, 2457569, 6, -137⟩ := checkpoint block149
lemma block151 : Valid 2473991 ⟨181310, 2473979, 12, -157⟩ := checkpoint block150
lemma block152 : Valid 2490375 ⟨182419, 2490337, 8, -191⟩ := checkpoint block151
lemma block153 : Valid 2506759 ⟨183535, 2506729, 6, -232⟩ := checkpoint block152
lemma block154 : Valid 2523143 ⟨184634, 2523139, 6, -239⟩ := checkpoint block153
lemma block155 : Valid 2539527 ⟨185765, 2539519, 6, -242⟩ := checkpoint block154
lemma block156 : Valid 2555911 ⟨186865, 2555897, 4, -212⟩ := checkpoint block155
lemma block157 : Valid 2572295 ⟨187974, 2572289, 10, -242⟩ := checkpoint block156
lemma block158 : Valid 2588679 ⟨189110, 2588671, 2, -253⟩ := checkpoint block157
lemma block159 : Valid 2605063 ⟨190209, 2605039, 18, -243⟩ := checkpoint block158
lemma block160 : Valid 2621447 ⟨191307, 2621431, 44, -277⟩ := checkpoint block159
lemma block161 : Valid 2637831 ⟨192425, 2637799, 2, -295⟩ := checkpoint block160
lemma block162 : Valid 2654215 ⟨193541, 2654213, 4, -291⟩ := checkpoint block161
lemma block163 : Valid 2670599 ⟨194641, 2670589, 18, -274⟩ := checkpoint block162
lemma block164 : Valid 2686983 ⟨195746, 2686979, 6, -245⟩ := checkpoint block163
lemma block165 : Valid 2703367 ⟨196860, 2703347, 6, -231⟩ := checkpoint block164
lemma block166 : Valid 2719751 ⟨198007, 2719747, 6, -235⟩ := checkpoint block165
lemma block167 : Valid 2736135 ⟨199062, 2736131, 42, -211⟩ := checkpoint block166
lemma block168 : Valid 2752519 ⟨200168, 2752517, 4, -235⟩ := checkpoint block167
lemma block169 : Valid 2768903 ⟨201277, 2768897, 4, -252⟩ := checkpoint block168
lemma block170 : Valid 2785287 ⟨202375, 2785273, 12, -244⟩ := checkpoint block169
lemma block171 : Valid 2801671 ⟨203469, 2801641, 20, -208⟩ := checkpoint block170
lemma block172 : Valid 2818055 ⟨204612, 2818043, 10, -217⟩ := checkpoint block171
lemma block173 : Valid 2834439 ⟨205730, 2834417, 4, -228⟩ := checkpoint block172
lemma block174 : Valid 2850823 ⟨206842, 2850811, 14, -232⟩ := checkpoint block173
lemma block175 : Valid 2867207 ⟨207936, 2867107, 8, -253⟩ := checkpoint block174
lemma block176 : Valid 2883591 ⟨209013, 2883577, 14, -250⟩ := checkpoint block175
lemma block177 : Valid 2899975 ⟨210105, 2899943, 12, -238⟩ := checkpoint block176
lemma block178 : Valid 2916359 ⟨211204, 2916343, 6, -249⟩ := checkpoint block177
lemma block179 : Valid 2932743 ⟨212304, 2932711, 8, -234⟩ := checkpoint block178
lemma block180 : Valid 2949127 ⟨213389, 2949119, 6, -232⟩ := checkpoint block179
lemma block181 : Valid 2965511 ⟨214491, 2965499, 16, -237⟩ := checkpoint block180
lemma block182 : Valid 2981895 ⟨215593, 2981887, 14, -237⟩ := checkpoint block181
lemma block183 : Valid 2998279 ⟨216702, 2998253, 10, -222⟩ := checkpoint block182
lemma block184 : Valid 3014663 ⟨217807, 3014659, 6, -220⟩ := checkpoint block183
lemma block185 : Valid 3031047 ⟨218882, 3031043, 12, -218⟩ := checkpoint block184
lemma block186 : Valid 3047431 ⟨219972, 3047423, 4, -196⟩ := checkpoint block185
lemma block187 : Valid 3063815 ⟨221050, 3063803, 4, -185⟩ := checkpoint block186
lemma block188 : Valid 3080199 ⟨222164, 3080167, 8, -180⟩ := checkpoint block187
lemma block189 : Valid 3096583 ⟨223283, 3096571, 18, -205⟩ := checkpoint block188
lemma block190 : Valid 3112967 ⟨224357, 3112943, 10, -200⟩ := checkpoint block189
lemma block191 : Valid 3129351 ⟨225463, 3129323, 34, -188⟩ := checkpoint block190
lemma block192 : Valid 3145735 ⟨226548, 3145721, 10, -194⟩ := checkpoint block191
lemma block193 : Valid 3162119 ⟨227640, 3162101, 34, -189⟩ := checkpoint block192
lemma block194 : Valid 3178503 ⟨228754, 3178499, 10, -164⟩ := checkpoint block193
lemma block195 : Valid 3194887 ⟨229861, 3194881, 2, -165⟩ := checkpoint block194
lemma block196 : Valid 3211271 ⟨230983, 3211213, 6, -144⟩ := checkpoint block195
lemma block197 : Valid 3227655 ⟨232076, 3227641, 2, -166⟩ := checkpoint block196
lemma block198 : Valid 3244039 ⟨233181, 3244013, 4, -198⟩ := checkpoint block197
lemma block199 : Valid 3260423 ⟨234274, 3260417, 10, -196⟩ := checkpoint block198
lemma block200 : Valid 3276807 ⟨235370, 3276803, 4, -203⟩ := checkpoint block199
lemma block201 : Valid 3293191 ⟨236465, 3293183, 6, -180⟩ := checkpoint block200
lemma block202 : Valid 3309575 ⟨237544, 3309571, 8, -168⟩ := checkpoint block201
lemma block203 : Valid 3325959 ⟨238636, 3325957, 14, -182⟩ := checkpoint block202
lemma block204 : Valid 3342343 ⟨239725, 3342341, 10, -150⟩ := checkpoint block203
lemma block205 : Valid 3358727 ⟨240777, 3358723, 20, -157⟩ := checkpoint block204
lemma block206 : Valid 3375111 ⟨241873, 3375109, 26, -141⟩ := checkpoint block205
lemma block207 : Valid 3391495 ⟨242977, 3391489, 12, -177⟩ := checkpoint block206
lemma block208 : Valid 3407879 ⟨244068, 3407857, 6, -186⟩ := checkpoint block207
lemma block209 : Valid 3424263 ⟨245167, 3424261, 12, -185⟩ := checkpoint block208
lemma block210 : Valid 3440647 ⟨246281, 3440627, 6, -165⟩ := checkpoint block209
lemma block211 : Valid 3457031 ⟨247364, 3457019, 12, -141⟩ := checkpoint block210
lemma block212 : Valid 3473415 ⟨248428, 3473399, 16, -144⟩ := checkpoint block211
lemma block213 : Valid 3489799 ⟨249467, 3489793, 12, -132⟩ := checkpoint block212
lemma block214 : Valid 3506183 ⟨250562, 3506179, 8, -132⟩ := checkpoint block213
lemma block215 : Valid 3522567 ⟨251627, 3522559, 8, -147⟩ := checkpoint block214
lemma block216 : Valid 3538951 ⟨252687, 3538949, 16, -125⟩ := checkpoint block215
lemma block217 : Valid 3555335 ⟨253763, 3555311, 42, -113⟩ := checkpoint block216
lemma block218 : Valid 3571719 ⟨254866, 3571699, 18, -94⟩ := checkpoint block217
lemma block219 : Valid 3588103 ⟨255943, 3588097, 20, -70⟩ := checkpoint block218
lemma block220 : Valid 3604487 ⟨257024, 3604481, 30, -25⟩ := checkpoint block219
lemma block221 : Valid 3620871 ⟨258141, 3620843, 4, -14⟩ := checkpoint block220
lemma block222 : Valid 3637255 ⟨259243, 3637223, 6, -10⟩ := checkpoint block221
lemma block223 : Valid 3653639 ⟨260284, 3653603, 4, -24⟩ := checkpoint block222
lemma block224 : Valid 3666583 ⟨261150, 3666581, 42, 1⟩ := checkpoint block223

end

end

end OMA.PrimeGap

theorem OMA.solution : type_of% @OeisA92243.conjecture1 := by
  refine ⟨261150, by decide, ?_⟩
  have h : OeisA92243.a 261150 = 1 := OMA.PrimeGap.block224.2.2.2.2
  omega
