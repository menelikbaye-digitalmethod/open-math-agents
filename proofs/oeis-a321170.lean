import OMAStatements.S_oeis_a321170
import Mathlib

/-! Powers of the Fibonacci companion matrix at powers of five. -/

namespace OMA.A321170

abbrev Mat := Matrix (Fin 2) (Fin 2) ℤ

def Q : Mat := !![1,1;1,0]
def base : Mat := !![489,353;353,136]

theorem qpow (n : ℕ) : Q ^ (n + 1) =
    !![(Nat.fib (n + 2) : ℤ), Nat.fib (n + 1); Nat.fib (n + 1), Nat.fib n] := by
  induction n with
  | zero => norm_num [Q]
  | succ n ih =>
    rw [pow_succ, ih]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q, Matrix.mul_apply, Fin.sum_univ_two, Nat.fib_add_two] <;> omega

theorem matrix_start : ∃ E : Mat, Q ^ 2500 = 1 + (625 : ℤ) • (base + (625 : ℤ) • E) := by
  let x : ℤ := ((Nat.fib 2501 : ℤ) - 305626) / 390625
  let y : ℤ := ((Nat.fib 2500 : ℤ) - 220625) / 390625
  let z : ℤ := ((Nat.fib 2499 : ℤ) - 85001) / 390625
  refine ⟨!![x,y;y,z], ?_⟩
  have hQ := qpow 2499
  change Q ^ 2500 = _ at hQ
  rw [hQ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;>
    norm_num [x,y,z,base]

theorem pow5_expand (c : ℤ) (B : Mat) : (1 + c • B)^5 =
    1 + (5*c) • B + (10*c^2) • B^2 + (10*c^3) • B^3 +
      (5*c^4) • B^4 + (c^5) • B^5 := by
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm]
  module

theorem matrix_five_step (d : ℤ) (E : Mat) :
    ∃ E' : Mat, (1 + (625*d) • (base + (625 : ℤ) • E))^5 =
      1 + (5*(625*d)) • (base + (625 : ℤ) • E') := by
  let B := base + (625 : ℤ) • E
  refine ⟨E + (2*d) • B^2 + (1250*d^2) • B^3 + (390625*d^3) • B^4 +
    (48828125*d^4) • B^5, ?_⟩
  rw [pow5_expand]
  change 1 + _ • B + _ • B^2 + _ • B^3 + _ • B^4 + _ • B^5 = _
  conv_lhs => arg 1; arg 1; arg 1; arg 1; arg 2; rw [show B = base + (625 : ℤ) • E from rfl]
  simp only [smul_add, smul_smul]
  module

theorem matrix_one_shift (s : ℕ) (hs : 4 ≤ s) :
    ∃ E : Mat, Q^(4*5^s) = 1 + (5^s:ℤ) • (base + (625:ℤ) • E) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t with
  | zero => exact matrix_start
  | succ t ih =>
    obtain ⟨E, hE⟩ := ih
    obtain ⟨E', hE'⟩ := matrix_five_step (5^t) E
    refine ⟨E', ?_⟩
    rw [show 4*5^(4+(t+1)) = (4*5^(4+t))*5 by ring, pow_mul, hE]
    convert hE' using 1 <;> ring_nf

theorem matrix_shift (s a : ℕ) (hs : 4 ≤ s) :
    ∃ E : Mat, Q^(4*5^s*a) = 1 + (5^s:ℤ) • ((a:ℤ) • base + (625:ℤ) • E) := by
  obtain ⟨D, hD⟩ := matrix_one_shift s hs
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  let B := base + (625 : ℤ) • D
  induction a with
  | zero => exact ⟨0, by simp⟩
  | succ a ih =>
    obtain ⟨E, hE⟩ := ih
    let A := (a : ℤ) • base + (625 : ℤ) • E
    refine ⟨E+D+(5^t:ℤ) • (A*B), ?_⟩
    rw [Nat.mul_succ, pow_add, hE, hD]
    change (1 + _ • A) * (1 + _ • B) = _
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, mul_smul_comm]
    dsimp only [A, B]
    simp only [smul_add, smul_smul, pow_add]
    push_cast
    module

theorem scalar_five (u l : ℤ) (B : Mat) : ∃ E : Mat,
    (u • (1:Mat) + (5*l) • B)^5 = u^5 • (1:Mat) + (25*l) • E := by
  refine ⟨u^4 • B + (10*u^3*l) • B^2 + (50*u^2*l^2) • B^3 +
    (125*u*l^3) • B^4 + (125*l^4) • B^5, ?_⟩
  simp only [pow_succ, pow_zero, one_mul, mul_one, mul_add, add_mul,
    smul_mul_assoc, mul_smul_comm, smul_smul, smul_add]
  module

theorem matrix_anchor (s : ℕ) (hs : 1 ≤ s) :
    ∃ E : Mat, Q^(5^s) = ((3:ℤ)^(5^(s-1))) • (1:Mat) + (5^s:ℤ) • E := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t with
  | zero =>
    refine ⟨Q, ?_⟩
    have hQ := qpow 4
    change Q ^ 5 = _ at hQ
    change Q ^ 5 = (3:ℤ) • (1:Mat) + (5:ℤ) • Q
    rw [hQ]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply] <;> norm_num [Q]
  | succ t ih =>
    obtain ⟨E,hE⟩ := ih
    obtain ⟨D,hD⟩ := scalar_five ((3:ℤ)^(5^t)) (5^t) E
    refine ⟨D, ?_⟩
    simp only [Nat.add_sub_cancel_left] at hE ⊢
    rw [show 5^(1+(t+1)) = 5^(1+t)*5 by ring, pow_mul, hE]
    convert hD using 1 <;> ring_nf

theorem matrix_neg_anchor (s : ℕ) (hs : 1 ≤ s) :
    ∃ E : Mat, Q^(2*5^s) = -(1:Mat) + (5^s:ℤ) • E := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hs
  clear hs
  induction t with
  | zero =>
    refine ⟨!![18,11;11,7], ?_⟩
    have hQ := qpow 9
    change Q ^ 10 = _ at hQ
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hQ, Matrix.one_apply]
  | succ t ih =>
    obtain ⟨E,hE⟩ := ih
    obtain ⟨D,hD⟩ := scalar_five (-1) (5^t) E
    refine ⟨D, ?_⟩
    rw [show 2*5^(1+(t+1)) = (2*5^(1+t))*5 by ring, pow_mul, hE]
    rw [show (-1:ℤ)^5 = -1 by decide] at hD
    simp only [neg_one_smul] at hD
    convert hD using 1 <;> ring_nf

end OMA.A321170

namespace OMA.A321170

theorem qcol (n : ℕ) :
    (Q^n) 0 0 = (Nat.fib (n+1) : ℤ) ∧ (Q^n) 0 1 = (Nat.fib n : ℤ) := by
  cases n with
  | zero => norm_num
  | succ n => rw [qpow]; simp

theorem fib_shift (s a n : ℕ) (hs : 4 ≤ s) :
    ∃ Z : ℤ, (Nat.fib (n+4*5^s*a) : ℤ) - (n+4*5^s*a : ℕ) =
      (Nat.fib n : ℤ) - n + 5^s *
        ((a:ℤ) * (353 * (Nat.fib (n+1) : ℤ) + 136 * (Nat.fib n : ℤ) - 4) + 625*Z) := by
  obtain ⟨E,hE⟩ := matrix_shift s a hs
  refine ⟨(Q^n*E) 0 1, ?_⟩
  have hg := (qcol (n+4*5^s*a)).2.symm
  rw [pow_add, hE] at hg
  simp only [mul_add, mul_one, mul_smul_comm, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul] at hg
  rw [hg]
  have hb : (Q^n * base) 0 1 =
      353 * (Nat.fib (n+1) : ℤ) + 136 * (Nat.fib n : ℤ) := by
    simp [Matrix.mul_apply, Fin.sum_univ_two, base, (qcol n).1, (qcol n).2, mul_comm]
  rw [hb,(qcol n).2]
  push_cast
  ring

end OMA.A321170

namespace OMA.A321170

def defect (n : ℕ) : ℤ := (Nat.fib n : ℤ) - n

def slope (n : ℕ) : ℤ := 353 * (Nat.fib (n+1) : ℤ) + 136 * (Nat.fib n : ℤ) - 4

def slopeDepth (n : ℕ) : ℕ := if n % 4 = 1 then if n % 5 = 0 then 3 else 1 else 0

theorem hensel_test {s c a : ℕ} {D R G Z : ℤ} (hc : c ≤ 3)
    (h : R = D + 5^s * ((a:ℤ)*G + 625*Z))
    (hR : (5:ℤ)^(s+c+1) ∣ R)
    (hG : ∃ w : ℤ, G = 5^c*w ∧ ¬5 ∣ w) :
    ((5:ℤ)^(s+c+1) ∣ D ↔ 5 ∣ a) := by
  obtain ⟨w, rfl, hw⟩ := hG
  obtain ⟨b,hb⟩ : (5:ℤ)^(c+1) ∣ 625 := by
    interval_cases c <;> norm_num
  have hs : (5:ℤ)^s ≠ 0 := by positivity
  have hc' : (5:ℤ)^c ≠ 0 := by positivity
  have hdiff : (5:ℤ)^(s+c+1) ∣ D ↔ (5:ℤ)^(s+c+1) ∣ R-D := by
    constructor
    · exact fun hD => dvd_sub hR hD
    · intro hd
      simpa using dvd_sub hR hd
  rw [hdiff]
  have expand : R-D = 5^(s+c) * ((a:ℤ)*w + 5*b*Z) := by
    rw [h, hb, pow_add, pow_succ]
    ring
  rw [expand, pow_succ, mul_dvd_mul_iff_left (by positivity : (5:ℤ)^(s+c) ≠ 0)]
  have h5 : Prime (5:ℤ) := by norm_num
  have hd : (5:ℤ) ∣ 5*b*Z := ⟨b*Z, by ring⟩
  rw [dvd_add_left hd, h5.dvd_mul, or_iff_left hw]
  exact_mod_cast Iff.rfl

end OMA.A321170

namespace OMA.A321170

def rootSet (n : ℕ) : Set ℤ :=
  if n % 4 = 1 then if n % 5 = 0 then {0, 5, -5} else {1, -1} else {0}

end OMA.A321170

/-! The table records consecutive Fibonacci residues every four indices. The kernel checks each transition and all four intervening residue tests. -/

namespace OMA.A321170

def localDepth (n : ℕ) : ℕ := if n%4 = 1 then if n%5 = 0 then 3 else 1 else 0

def localRoot (n p : ℕ) : Bool :=
  if n%4 = 1 then
    if n%5 = 0 then n%p == 0 || n%p == 5%p || (n+5)%p == 0
    else n%p == 1%p || (n+1)%p == 0
  else n%p == 0

def levelTest (n a d k : ℕ) : Bool :=
  decide (k > 4+d) || ((a % 5^k == n % 5^k) == localRoot n (5^(k-d)))

def localTest (n a b : ℕ) : Bool :=
  let d := localDepth n
  let v := 353*b + 136*a
  (v % 5^d == 4 % 5^d) && !(v % 5^(d+1) == 4 % 5^(d+1)) &&
    levelTest n a d 4 && levelTest n a d 5 && levelTest n a d 6 && levelTest n a d 7

def leafCheck : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, a, b, a', b' => a == a' && b == b'
  | t+1, n, a, b, a', b' =>
    localTest n a b && leafCheck t (n+1) b ((a+b)%78125) a' b'

theorem leafCheck_spec (t n a' b' : ℕ)
    (h : leafCheck t n (Nat.fib n % 78125) (Nat.fib (n+1) % 78125) a' b' = true) :
    Nat.fib (n+t) % 78125 = a' ∧ Nat.fib (n+t+1) % 78125 = b' ∧
    ∀ j, j < t → localTest (n+j) (Nat.fib (n+j) % 78125) (Nat.fib (n+j+1) % 78125) = true := by
  induction t generalizing n with
  | zero =>
    simpa [leafCheck] using h
  | succ t ih =>
    rw [leafCheck, Bool.and_eq_true] at h
    have hstep := h.2
    rw [← Nat.add_mod, ← Nat.fib_add_two] at hstep
    obtain ⟨p,q,hall⟩ := ih (n+1) hstep
    refine ⟨by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using p,
      by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using q, ?_⟩
    intro j hj
    obtain _ | j := j
    · simpa using h.1
    · simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hall j (by omega)

abbrev Row := ℕ × ℕ × ℕ

def seqCheck : List Row → ℕ → ℕ → ℕ → Bool
  | [], n, _, _ => n == 2500
  | (r, a', b') :: rows, n, a, b =>
    (n ≤ r) && leafCheck (r-n) n a b a' b' && seqCheck rows r a' b'

theorem seqCheck_spec (rows : List Row) (n : ℕ)
    (h : seqCheck rows n (Nat.fib n % 78125) (Nat.fib (n+1) % 78125) = true) :
    ∀ i, n ≤ i → i < 2500 → localTest i (Nat.fib i % 78125) (Nat.fib (i+1) % 78125) = true := by
  induction rows generalizing n with
  | nil =>
    simp [seqCheck] at h
    omega
  | cons row rows ih =>
    obtain ⟨r,x,y⟩ := row
    simp only [seqCheck, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hr,hleaf⟩,htail⟩ := h
    obtain ⟨hx,hy,hall⟩ := leafCheck_spec _ _ _ _ hleaf
    have he : n+(r-n)=r := by omega
    rw [he] at hx hy
    subst x
    subst y
    intro i hi hi'
    by_cases hir : i < r
    · have ht := hall (i-n) (by omega)
      simpa [Nat.add_sub_of_le hi] using ht
    · exact ih r htail i (by omega) hi'

def sampleRows : List Row := [
  (4, 3, 5), (8, 21, 34), (12, 144, 233), (16, 987, 1597), (20, 6765, 10946),
  (24, 46368, 75025), (28, 5311, 45479), (32, 68934, 8953), (36, 8477, 17192), (40, 68530, 33266),
  (44, 2483, 59420), (48, 26976, 70174), (52, 30099, 41173), (56, 27467, 61787), (60, 5920, 711),
  (64, 13973, 21315), (68, 13766, 70369), (72, 4264, 2518), (76, 16082, 25382), (80, 30185, 18906),
  (84, 38963, 28835), (88, 8181, 26689), (92, 18304, 1738), (96, 41822, 63602), (100, 40075, 52851),
  (104, 4328, 71980), (108, 68346, 60384), (112, 5344, 38208), (116, 47187, 50822), (120, 12465, 5046),
  (124, 40068, 62625), (128, 33636, 42704), (132, 39134, 1928), (136, 5927, 48917), (140, 2355, 27991),
  (144, 10558, 68895), (148, 71551, 63649), (152, 21549, 64148), (156, 1167, 72887), (160, 64745, 55436),
  (164, 61423, 2665), (168, 52716, 41344), (172, 73214, 52368), (176, 69157, 12732), (180, 20260, 36756),
  (184, 72663, 10185), (188, 19631, 34539), (192, 64754, 75338), (196, 43022, 24077), (200, 2025, 15076),
  (204, 49278, 3330), (208, 30421, 8234), (212, 7419, 54308), (216, 21512, 59422), (220, 65040, 49146),
  (224, 43143, 50225), (228, 2586, 68054), (232, 53084, 35528), (236, 56502, 24392), (240, 29930, 57091),
  (244, 74883, 62745), (248, 25501, 69624), (252, 25499, 33998), (256, 74867, 12112), (260, 29820, 50786),
  (264, 55748, 30890), (268, 47916, 9194), (272, 45289, 33468), (276, 34732, 68832), (280, 41585, 57731),
  (284, 21988, 22785), (288, 34206, 23639), (292, 61204, 64563), (296, 3597, 37677), (300, 42100, 42926),
  (304, 56728, 28430), (308, 42496, 77959), (312, 6369, 48533), (316, 2087, 27397), (320, 8240, 65121),
  (324, 55593, 37825), (328, 68411, 43404), (332, 32659, 31628), (336, 3952, 21742), (340, 73130, 42441),
  (344, 39208, 40970), (348, 45076, 9974), (352, 41949, 28848), (356, 14192, 35712), (360, 57395, 64886),
  (364, 75073, 27865), (368, 77491, 52044), (372, 76739, 23943), (376, 69057, 37432), (380, 16035, 3706),
  (384, 43188, 66635), (388, 51906, 72114), (392, 7654, 47538), (396, 1672, 26277), (400, 4050, 58276),
  (404, 26678, 69155), (408, 26446, 35184), (412, 2194, 20883), (416, 67037, 32872), (420, 76440, 52971),
  (424, 77418, 25425), (428, 74861, 46879), (432, 55984, 68353), (436, 4527, 40967), (440, 53830, 62166),
  (444, 59783, 3570), (448, 52151, 40949), (452, 70899, 48698), (456, 53517, 65562), (460, 69345, 19611),
  (464, 41273, 71715), (468, 63316, 13644), (472, 11314, 23793), (476, 15882, 74782), (480, 21735, 30931),
  (484, 58138, 63610), (488, 72731, 23714), (492, 60354, 24263), (496, 37247, 68002), (500, 44125, 61126),
  (504, 37253, 47380), (508, 60396, 36159), (512, 73019, 49483), (516, 60112, 75847), (520, 35265, 12696),
  (524, 30493, 13025), (528, 21936, 354), (532, 44934, 67578), (536, 58227, 3942), (540, 50155, 38141),
  (544, 58483, 28670), (548, 46726, 6299), (552, 34224, 15423), (556, 36592, 23537), (560, 65670, 71211),
  (564, 32473, 6190), (568, 5391, 50244), (572, 5264, 33018), (576, 31457, 24632), (580, 58685, 61281),
  (584, 66838, 13710), (588, 18556, 34689), (592, 63054, 72863), (596, 32197, 6602), (600, 6075, 51476),
  (604, 10328, 41230), (608, 66221, 2759), (612, 62594, 56208), (616, 59437, 72), (620, 40965, 22421),
  (624, 71068, 625), (628, 65886, 60079), (632, 77634, 29303), (636, 8802, 66917), (640, 62105, 48491),
  (644, 35308, 38145), (648, 28801, 62274), (652, 10049, 7148), (656, 41542, 65887), (660, 46370, 63436),
  (664, 48673, 65665), (668, 59966, 5594), (672, 58589, 51618), (676, 37657, 43232), (680, 48760, 16631),
  (684, 69288, 73185), (688, 45631, 26914), (692, 15754, 37088), (696, 64647, 76452), (700, 46150, 29326),
  (704, 24028, 50705), (708, 43921, 13109), (712, 49044, 41058), (716, 65012, 39922), (720, 15415, 4021),
  (724, 42893, 66350), (728, 50461, 69804), (732, 75959, 31653), (736, 12502, 73642), (740, 11555, 15091),
  (744, 68383, 31995), (748, 76501, 52624), (752, 76499, 23873), (756, 68367, 36362), (760, 11445, 74411),
  (764, 11748, 15765), (768, 70791, 35944), (772, 15039, 1468), (776, 34482, 52457), (780, 70085, 53231),
  (784, 65488, 7660), (788, 75831, 389), (792, 74704, 73188), (796, 56472, 43177), (800, 8100, 72801),
  (804, 228, 75805), (808, 71621, 67209), (812, 32369, 4033), (816, 76837, 39147), (820, 36740, 35621),
  (824, 24093, 53950), (828, 53786, 29529), (832, 39909, 74628), (836, 69327, 24117), (840, 54755, 16066),
  (844, 1458, 10220), (848, 33576, 55474), (852, 77324, 65598), (856, 38942, 13087), (860, 39020, 26011),
  (864, 77948, 12740), (868, 37866, 63169), (872, 30864, 38818), (876, 21932, 52307), (880, 44535, 14831),
  (884, 55438, 51510), (888, 31031, 33239), (892, 5529, 24913), (896, 7672, 63027), (900, 48175, 25651),
  (904, 17053, 38405), (908, 71196, 8809), (912, 12569, 23258), (916, 16787, 75872), (920, 26815, 39096),
  (924, 14668, 41550), (928, 75861, 17379), (932, 47609, 1978), (936, 23027, 74592), (940, 35455, 51416),
  (944, 68908, 50945), (948, 56276, 70824), (952, 12524, 54198), (956, 31392, 74187), (960, 50970, 74486),
  (964, 12898, 56590), (968, 39316, 9144), (972, 27939, 7418), (976, 7, 42782), (980, 50235, 57681),
  (984, 39138, 48485), (988, 67481, 47339), (992, 42604, 48513), (996, 74497, 57877), (1000, 10125, 44126),
  (1004, 74503, 16630), (1008, 42646, 72284), (1012, 67769, 20608), (1016, 41112, 71972), (1020, 63765, 14446),
  (1024, 14618, 29150), (1028, 38561, 33354), (1032, 20934, 48078), (1036, 29852, 68817), (1040, 31780, 43016),
  (1044, 36358, 76045), (1048, 66476, 20549), (1052, 38349, 67798), (1056, 45717, 63412), (1060, 47295, 63586),
  (1064, 50973, 69190), (1068, 75141, 30119), (1072, 6264, 63518), (1076, 46832, 23882), (1080, 9060, 25531),
  (1084, 16588, 76710), (1088, 28931, 42689), (1092, 29679, 65863), (1096, 22572, 27727), (1100, 50200, 50101),
  (1104, 16328, 10480), (1108, 64096, 23259), (1112, 41719, 74208), (1116, 71687, 27447), (1120, 69465, 39796),
  (1124, 23943, 16750), (1128, 20011, 77454), (1132, 38009, 56678), (1136, 11677, 6792), (1140, 43730, 68991),
  (1144, 60058, 7395), (1148, 64176, 60899), (1152, 76674, 28273), (1156, 3792, 58887), (1160, 27995, 71436),
  (1164, 35923, 50540), (1168, 67216, 47969), (1172, 43964, 50868), (1176, 6157, 73732), (1180, 77260, 74631),
  (1184, 65913, 58060), (1188, 71631, 19289), (1192, 44879, 76963), (1196, 8147, 50702), (1200, 12150, 43576),
  (1204, 76903, 19955), (1208, 57421, 17984), (1212, 12544, 27808), (1216, 30387, 20422), (1220, 43915, 37021),
  (1224, 42643, 4350), (1228, 20211, 71554), (1232, 20709, 27778), (1236, 46627, 44767), (1240, 71305, 51216),
  (1244, 61883, 1245), (1248, 49376, 35624), (1252, 49374, 13748), (1256, 61867, 60612), (1260, 71195, 19911),
  (1264, 45873, 640), (1268, 15541, 62694), (1272, 62914, 47593), (1276, 34232, 36082), (1280, 20460, 48731),
  (1284, 30863, 70660), (1288, 39331, 55264), (1292, 10079, 3688), (1296, 31222, 48677), (1300, 52225, 24551),
  (1304, 21853, 45055), (1308, 22621, 56459), (1312, 58369, 37658), (1316, 73462, 50897), (1320, 65240, 6121),
  (1324, 70718, 70075), (1328, 39161, 15654), (1332, 47159, 39503), (1336, 56577, 26492), (1340, 36380, 67816),
  (1344, 41833, 57595), (1348, 22076, 22849), (1352, 34574, 24223), (1356, 63692, 68587), (1360, 20645, 65261),
  (1364, 2698, 75740), (1368, 76366, 74294), (1372, 63114, 53693), (1376, 52932, 67182), (1380, 73035, 25956),
  (1384, 67688, 36385), (1388, 10156, 72489), (1392, 3404, 2288), (1396, 13672, 21652), (1400, 14175, 71151),
  (1404, 7428, 7655), (1408, 37821, 60559), (1412, 22944, 25633), (1416, 44662, 40747), (1420, 55315, 25221),
  (1424, 30043, 57675), (1428, 76861, 66004), (1432, 39234, 13728), (1436, 41527, 30092), (1440, 17080, 40666),
  (1444, 78033, 20195), (1448, 60401, 22574), (1452, 32274, 59698), (1456, 9267, 4687), (1460, 32595, 51236),
  (1464, 62648, 41465), (1468, 15316, 4644), (1472, 44564, 69168), (1476, 62257, 10782), (1480, 610, 6306),
  (1484, 20138, 33360), (1488, 62231, 70964), (1492, 24854, 72763), (1496, 33622, 47752), (1500, 54250, 27126),
  (1504, 33628, 64005), (1508, 24896, 30284), (1512, 62519, 69858), (1516, 22112, 68097), (1520, 14140, 16196),
  (1524, 76868, 45275), (1528, 55186, 66354), (1532, 75059, 28578), (1536, 1477, 55567), (1540, 13405, 47891),
  (1544, 14233, 45295), (1548, 8101, 34799), (1552, 42474, 42048), (1556, 54842, 25162), (1560, 28920, 55961),
  (1564, 69473, 54065), (1568, 66766, 9994), (1572, 7264, 15893), (1576, 62207, 23132), (1580, 37560, 67906),
  (1584, 44463, 61585), (1588, 39306, 50689), (1592, 74429, 58863), (1596, 12947, 48852), (1600, 16200, 48726),
  (1604, 22328, 57855), (1608, 61971, 43759), (1612, 20844, 14083), (1616, 5812, 54822), (1620, 19840, 57171),
  (1624, 54943, 32875), (1628, 52261, 16704), (1632, 76509, 5928), (1636, 14552, 24792), (1640, 25355, 11366),
  (1644, 6683, 54770), (1648, 21426, 59524), (1652, 65174, 49398), (1656, 44167, 51887), (1660, 9620, 1311),
  (1664, 23173, 35415), (1668, 74466, 12219), (1672, 29339, 50118), (1676, 52782, 26107), (1680, 27635, 54506),
  (1684, 62538, 42935), (1688, 19506, 11664), (1692, 74004, 38713), (1696, 29772, 24952), (1700, 56275, 57826),
  (1704, 51653, 67330), (1708, 70921, 22859), (1712, 54169, 14558), (1716, 73887, 922), (1720, 72415, 70021),
  (1724, 42393, 20475), (1728, 68086, 73304), (1732, 43584, 23903), (1736, 2627, 15892), (1740, 52930, 9216),
  (1744, 55383, 48620), (1748, 22251, 18624), (1752, 22249, 3623), (1756, 55367, 6737), (1760, 52820, 43536),
  (1764, 1873, 63640), (1768, 38416, 11319), (1772, 32664, 15593), (1776, 33982, 19707), (1780, 48960, 44231),
  (1784, 74363, 55535), (1788, 2831, 32014), (1792, 23579, 12313), (1796, 5972, 54177), (1800, 18225, 54426),
  (1804, 43478, 14305), (1808, 51746, 45709), (1812, 6244, 71283), (1816, 70087, 62647), (1820, 15615, 54746),
  (1824, 39218, 8075), (1828, 24536, 1779), (1832, 54409, 4378), (1836, 43827, 28867), (1840, 18005, 41441),
  (1844, 4083, 26845), (1848, 10576, 68349), (1852, 69949, 60973), (1856, 10317, 45962), (1860, 2270, 26386),
  (1864, 5573, 60615), (1868, 36741, 7294), (1872, 17239, 68568), (1876, 5807, 3932), (1880, 23410, 37081),
  (1884, 1813, 21260), (1888, 67406, 33614), (1892, 1279, 57788), (1896, 19672, 58402), (1900, 58300, 38526),
  (1904, 75928, 55030), (1908, 4446, 34184), (1912, 33319, 28008), (1916, 72537, 5622), (1920, 5690, 11346),
  (1924, 45418, 73800), (1928, 77861, 36504), (1932, 30859, 25478), (1936, 60027, 63717), (1940, 76830, 29916),
  (1944, 9033, 67570), (1948, 64526, 52449), (1952, 52024, 65198), (1956, 65267, 13312), (1960, 14220, 27986),
  (1964, 34273, 26340), (1968, 69441, 144), (1972, 61189, 52793), (1976, 46382, 56907), (1980, 29110, 33056),
  (1984, 1138, 18235), (1988, 56981, 16464), (1992, 7104, 18888), (1996, 70872, 37627), (2000, 20250, 10126),
  (2004, 70878, 33255), (2008, 7146, 66409), (2012, 57269, 40983), (2016, 3112, 64222), (2020, 42640, 17946),
  (2024, 60993, 61400), (2028, 71811, 21229), (2032, 51059, 9078), (2036, 51227, 42317), (2040, 73155, 52766),
  (2044, 70233, 14545), (2048, 27851, 49049), (2052, 46599, 16298), (2056, 63967, 65037), (2060, 10545, 48336),
  (2064, 9848, 38940), (2068, 58391, 67994), (2072, 8264, 46393), (2076, 77582, 22382), (2080, 66060, 32156),
  (2084, 72338, 46460), (2088, 49681, 58689), (2092, 41054, 51863), (2096, 3322, 69977), (2100, 60325, 47351),
  (2104, 28328, 27105), (2108, 59846, 64259), (2112, 78094, 32083), (2116, 18062, 4072), (2120, 48340, 74546),
  (2124, 7818, 49000), (2128, 6386, 34079), (2132, 36884, 33303), (2136, 17427, 42792), (2140, 6980, 31866),
  (2144, 31433, 24020), (2148, 56801, 58149), (2152, 53674, 70523), (2156, 6417, 44887), (2160, 69370, 9311),
  (2164, 10423, 20290), (2168, 3591, 54594), (2172, 14714, 49368), (2176, 21282, 56607), (2180, 56135, 34381),
  (2184, 59163, 27810), (2188, 45506, 4039), (2192, 25004, 463), (2196, 51397, 77327), (2200, 22275, 72076),
  (2204, 26403, 36580), (2208, 6296, 27734), (2212, 17669, 1308), (2216, 39262, 59547), (2220, 22790, 24896),
  (2224, 42143, 36600), (2228, 37836, 75054), (2232, 66459, 20028), (2236, 36752, 65142), (2240, 34555, 45341),
  (2244, 48883, 17870), (2248, 73251, 1624), (2252, 73249, 71623), (2256, 48867, 30987), (2260, 34445, 67161),
  (2264, 35998, 48515), (2268, 61291, 38069), (2272, 2414, 61718), (2276, 33732, 3332), (2280, 77460, 39731),
  (2284, 39738, 40410), (2288, 44456, 8764), (2292, 37079, 20938), (2296, 58847, 59677), (2300, 62350, 6176),
  (2304, 65103, 61680), (2308, 2746, 34959), (2312, 32244, 26783), (2316, 66712, 74397), (2320, 44115, 25246),
  (2324, 7718, 24200), (2328, 9911, 66029), (2332, 61659, 47378), (2336, 31077, 31242), (2340, 77755, 15066),
  (2344, 44458, 74220), (2348, 77201, 35724), (2352, 27199, 19598), (2356, 35067, 23337), (2360, 62020, 65636),
  (2364, 8448, 45490), (2368, 75241, 18419), (2372, 49489, 5318), (2376, 36807, 18807), (2380, 51910, 48206),
  (2384, 14063, 6135), (2388, 46531, 72864), (2392, 77279, 35163), (2396, 25672, 17027), (2400, 24300, 5901),
  (2404, 66303, 24280), (2408, 49196, 7809), (2412, 43694, 30383), (2416, 22287, 48622), (2420, 34190, 75596),
  (2424, 60793, 11800), (2428, 736, 7004), (2432, 22484, 37228), (2436, 402, 19217), (2440, 58455, 19166),
  (2444, 18158, 36820), (2448, 68651, 4199), (2452, 71774, 70698), (2456, 43142, 21937), (2460, 73970, 4736),
  (2464, 5898, 11215), (2468, 45441, 73769), (2472, 77814, 36418), (2476, 30507, 24907), (2480, 57610, 59806),
  (2484, 60263, 3110), (2488, 51731, 40089), (2492, 67479, 43138), (2496, 29997, 27502), (2500, 64375, 71251)
]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 10000000 in
theorem finite_survey (i : ℕ) (h : i < 2500) :
    localTest i (Nat.fib i % 78125) (Nat.fib (i+1) % 78125) = true := by
  apply seqCheck_spec sampleRows 0 _ i (by omega) h
  decide +kernel

end OMA.A321170

namespace OMA.A321170

theorem depth_le (n : ℕ) : slopeDepth n ≤ 3 := by
  by_cases h : n%4=1 <;> by_cases h' : n%5=0 <;> simp [slopeDepth,h,h']

theorem survey_diff (p a b : ℕ) : a % p = b % p ↔ (p : ℤ) ∣ (a:ℤ) - b :=
  Nat.ModEq.comm.trans Nat.modEq_iff_dvd

theorem survey_root (n p : ℕ) : localRoot n p = true ↔
    ∃ z ∈ rootSet n, (p:ℤ) ∣ (n:ℤ)-z := by
  have zero (a : ℕ) : a % p = 0 ↔ (p:ℤ) ∣ (a:ℤ) := by simpa using survey_diff p a 0
  by_cases h4 : n%4=1 <;> by_cases h5 : n%5=0 <;>
    simp [localRoot,rootSet,h4,h5,zero,survey_diff,or_and_right,exists_or] <;> tauto

theorem survey_slope (n d : ℕ) (hd : d ≤ 7) :
    (353*(Nat.fib (n+1)%78125)+136*(Nat.fib n%78125))%(5^d) = 4%(5^d) ↔
    (5:ℤ)^d ∣ slope n := by
  have hp : (5:ℕ)^d ∣ 78125 := pow_dvd_pow 5 hd
  have red (a : ℕ) : a % 78125 ≡ a [MOD 5^d] := Nat.mod_mod_of_dvd a hp
  have h := ((red (Nat.fib (n+1))).mul_left 353).add ((red (Nat.fib n)).mul_left 136)
  rw [show (353*(Nat.fib (n+1)%78125)+136*(Nat.fib n%78125))%(5^d) =
    (353*Nat.fib (n+1)+136*Nat.fib n)%(5^d) from h, survey_diff]
  simp [slope]

theorem residue_survey (r : ℕ) (hr : r < 2500) :
    ((5:ℤ)^(slopeDepth r) ∣ slope r ∧ ¬(5:ℤ)^(slopeDepth r + 1) ∣ slope r) ∧
    ∀ k, 4 ≤ k → k ≤ 4+slopeDepth r →
    ((5:ℤ)^k ∣ defect r ↔ ∃ z ∈ rootSet r, (5:ℤ)^(k-slopeDepth r) ∣ (r:ℤ)-z) := by
  have hh := finite_survey r hr
  have hd := depth_le r
  unfold localTest at hh
  simp only [Bool.and_eq_true] at hh
  obtain ⟨⟨⟨⟨⟨hlo,hhi⟩,h4⟩,h5⟩,h6⟩,h7⟩ := hh
  change localDepth r ≤ 3 at hd
  refine ⟨⟨(survey_slope r _ (by omega : localDepth r ≤ 7)).mp (by simpa using hlo), ?_⟩, ?_⟩
  · intro h
    have hx := (survey_slope r _ (by omega : localDepth r+1 ≤ 7)).mpr h
    simp [hx] at hhi
  · intro k hk hk'
    change k ≤ 4+localDepth r at hk'
    have hle : k ≤ 7 := by omega
    have hl : levelTest r (Nat.fib r%78125) (localDepth r) k = true := by
      interval_cases k <;> assumption
    have hp : (5:ℕ)^k ∣ 78125 := pow_dvd_pow 5 hle
    have hb : (Nat.fib r % 5^k == r % 5^k) = localRoot r (5^(k-localDepth r)) := by
      simpa [levelTest,not_lt.mpr hk',Nat.mod_mod_of_dvd _ hp] using hl
    have ht : Nat.fib r % 5^k = r % 5^k ↔ localRoot r (5^(k-localDepth r)) = true := by
      rw [← hb]; simp
    rw [survey_diff, survey_root] at ht
    simpa [defect,localDepth,slopeDepth] using ht

end OMA.A321170

/-! Extend the initial residue survey from one period to every index. -/

namespace OMA.A321170

theorem divides_iff_of_diff {p x y : ℤ} (h : p ∣ x-y) : p ∣ x ↔ p ∣ y := by
  constructor <;> intro h'
  · simpa using dvd_sub h' h
  · simpa using dvd_add h h'

theorem projection (n : ℕ) :
    (625:ℤ) ∣ slope n - slope (n%2500) ∧
    ∃ Z : ℤ, defect n = defect (n%2500) +
      625 * ((n/2500:ℕ) * slope (n%2500) + 625*Z) := by
  let r := n%2500
  let a := n/2500
  have hn : r + 4*5^4*a = n := by dsimp [r,a]; omega
  have hn1 : (r+1) + 4*5^4*a = n+1 := by omega
  obtain ⟨u,hu⟩ := fib_shift 4 a r (by decide)
  obtain ⟨v,hv⟩ := fib_shift 4 a (r+1) (by decide)
  rw [hn] at hu
  rw [hn1] at hv
  have hnr : (n:ℤ) = r + 2500*(a:ℤ) := by exact_mod_cast (by omega : n = r + 2500*a)
  push_cast at hv
  norm_num only [Nat.reducePow, Int.reducePow] at hu hv
  refine ⟨?_, ⟨u,hu⟩⟩
  refine ⟨353*(a*(353*(Nat.fib (r+2):ℤ) + 136*(Nat.fib (r+1):ℤ)) + 625*v) +
    136*(a*(353*(Nat.fib (r+1):ℤ) + 136*(Nat.fib r:ℤ)) + 625*u), ?_⟩
  change slope n - slope r = _
  unfold slope
  linear_combination 353*hv + 136*hu + 489*hnr

theorem global_survey_of_finite (depth_le : ∀ n : ℕ, slopeDepth n ≤ 3)
    (residue_survey : ∀ r : ℕ, r < 2500 →
      ((5:ℤ)^(slopeDepth r) ∣ slope r ∧ ¬(5:ℤ)^(slopeDepth r + 1) ∣ slope r) ∧
      ∀ k, 4 ≤ k → k ≤ 4+slopeDepth r →
        ((5:ℤ)^k ∣ defect r ↔ ∃ z ∈ rootSet r, (5:ℤ)^(k-slopeDepth r) ∣ (r:ℤ)-z))
    (n : ℕ) :
    (∃ u : ℤ, slope n = 5^(slopeDepth n)*u ∧ ¬5 ∣ u) ∧
    ∀ k, 4 ≤ k → k ≤ 4+slopeDepth n →
    ((5:ℤ)^k ∣ defect n ↔ ∃ z ∈ rootSet n, (5:ℤ)^(k-slopeDepth n) ∣ (n:ℤ)-z) := by
  let r := n%2500
  have hr : r < 2500 := Nat.mod_lt _ (by decide)
  have r4 : r%4=n%4 := Nat.mod_mod_of_dvd _ (by decide)
  have r5 : r%5=n%5 := Nat.mod_mod_of_dvd _ (by decide)
  have hd : slopeDepth r = slopeDepth n := by simp [slopeDepth, r4,r5]
  have hU : rootSet r = rootSet n := by simp [rootSet,r4,r5]
  let d := slopeDepth n
  obtain ⟨⟨hdv,hnv⟩,hlevels⟩ := residue_survey r hr
  rw [hd] at hdv hnv hlevels
  rw [hU] at hlevels
  obtain ⟨hs, Z, hZ⟩ := projection n
  change (625:ℤ) ∣ slope n - slope r at hs
  have h4 : (5:ℤ)^d ∣ 625 :=
    pow_dvd_pow 5 (show d ≤ 4 by have := depth_le n; omega)
  have h4' : (5:ℤ)^(d+1) ∣ 625 :=
    pow_dvd_pow 5 (show d+1 ≤ 4 by have := depth_le n; omega)
  obtain ⟨u,hu⟩ := (divides_iff_of_diff (h4.trans hs)).mpr hdv
  refine ⟨⟨u,hu,?_⟩,?_⟩
  · intro h5
    apply hnv
    apply (divides_iff_of_diff (h4'.trans hs)).mp
    obtain ⟨t, ht⟩ := h5
    exact ⟨t, by rw [hu,ht,pow_succ]; ring⟩
  · intro k hk hk'
    have hD : (5:ℤ)^(4+d) ∣ defect n - defect r := by
      obtain ⟨v,hv⟩ := hdv
      obtain ⟨w,hw⟩ := h4
      refine ⟨(n/2500:ℕ)*v+w*Z,?_⟩
      change defect n = defect r + 625*((n/2500:ℕ)*slope r + 625*Z) at hZ
      rw [hZ,hv,pow_add]
      norm_num only [Int.reducePow]
      linear_combination 625*Z*hw
    rw [divides_iff_of_diff ((pow_dvd_pow (5:ℤ) hk').trans hD), hlevels k hk hk']
    have hnr : (625:ℤ) ∣ (n:ℤ)-(r:ℤ) := by dsimp [r]; omega
    have hnr' := (pow_dvd_pow (5:ℤ) (show k-slopeDepth n ≤ 4 by omega)).trans hnr
    apply exists_congr
    intro z
    exact and_congr_right fun _ => (divides_iff_of_diff (x:=(n:ℤ)-z) (y:=(r:ℤ)-z)
      (by simpa using hnr')).symm

end OMA.A321170

namespace OMA.A321170

theorem branch_step {n s c r a : ℕ} {z Z : ℤ} (hc : c ≤ 3)
    (hr : r = n + 4*5^s*a)
    (hnear : (5:ℤ)^(s+1) ∣ (r:ℤ)-z)
    (hfix : (5:ℤ)^(s+c+1) ∣ defect r)
    (hdelta : defect r = defect n + 5^s * ((a:ℤ)*slope n + 625*Z))
    (hg : ∃ u : ℤ, slope n = 5^c*u ∧ ¬5 ∣ u) :
    ((5:ℤ)^(s+c+1) ∣ defect n ↔ (5:ℤ)^(s+1) ∣ (n:ℤ)-z) := by
  rw [hensel_test hc hdelta hfix hg]
  have eqdiff : (r:ℤ)-(n:ℤ) = 5^s*(4*(a:ℤ)) := by rw [hr]; push_cast; ring
  have iffsub : (5:ℤ)^(s+1) ∣ (n:ℤ)-z ↔ (5:ℤ)^(s+1) ∣ (r:ℤ)-(n:ℤ) := by
    constructor <;> intro h
    · rw [show (r:ℤ)-(n:ℤ) = ((r:ℤ)-z)-((n:ℤ)-z) by ring]
      exact dvd_sub hnear h
    · rw [show (n:ℤ)-z = ((r:ℤ)-z)-((r:ℤ)-(n:ℤ)) by ring]
      exact dvd_sub hnear h
  rw [iffsub, eqdiff, pow_succ, mul_dvd_mul_iff_left (by positivity : (5:ℤ)^s ≠ 0)]
  have hp : Prime (5:ℤ) := by norm_num
  rw [hp.dvd_mul, or_iff_right (by norm_num)]
  exact_mod_cast Iff.rfl

theorem branches_complete (n c : ℕ) (U : Set ℤ)
    (hbase : (5:ℤ)^(4+c) ∣ defect n ↔ ∃ u ∈ U, (5:ℤ)^4 ∣ (n:ℤ)-u)
    (hlift : ∀ s, 4 ≤ s → ∀ u ∈ U, (5:ℤ)^s ∣ (n:ℤ)-u →
      ((5:ℤ)^(s+c+1) ∣ defect n ↔ (5:ℤ)^(s+1) ∣ (n:ℤ)-u)) :
    ∀ s, 4 ≤ s → ((5:ℤ)^(s+c) ∣ defect n ↔ ∃ u ∈ U, (5:ℤ)^s ∣ (n:ℤ)-u) := by
  intro s hs
  induction s, hs using Nat.le_induction with
  | base => exact hbase
  | succ s hs ih =>
    have hs1 : s+1+c = s+c+1 := by omega
    rw [hs1]
    constructor
    · intro h
      obtain ⟨u,hu,hn⟩ := ih.mp ((pow_dvd_pow (5:ℤ) (by omega : s+c ≤ s+c+1)).trans h)
      exact ⟨u,hu,(hlift s hs u hu hn).mp h⟩
    · rintro ⟨u,hu,hnext⟩
      have hn := (pow_dvd_pow (5:ℤ) (by omega : s ≤ s+1)).trans hnext
      exact (hlift s hs u hu hn).mpr hnext

end OMA.A321170

/-! Lift each fixed-point congruence using the derivative and the exact anchor in its residue class. -/

namespace OMA.A321170

theorem roots_of_anchors
    (anchors : ∀ n s : ℕ, 4 ≤ s → ∀ z ∈ rootSet n, (5:ℤ)^s ∣ (n:ℤ)-z →
      ∃ r a : ℕ, r=n+4*5^s*a ∧ (5:ℤ)^(s+1) ∣ (r:ℤ)-z ∧
        (5:ℤ)^(s+slopeDepth n+1) ∣ defect r)
    (k n : ℕ) (hk : 5 ≤ k) :
    (5:ℤ)^k ∣ defect n ↔ ∃ z ∈ rootSet n, (5:ℤ)^(k-slopeDepth n) ∣ (n:ℤ)-z := by
  let d := slopeDepth n
  obtain ⟨hgrad,hsurvey⟩ := global_survey_of_finite depth_le residue_survey n
  by_cases hsmall : k ≤ 4+d
  · exact hsurvey k (by omega) hsmall
  have hbase := hsurvey (4+d) (by omega) (by rfl)
  have hbase' : (5:ℤ)^(4+d) ∣ defect n ↔ ∃ z ∈ rootSet n, (5:ℤ)^4 ∣ (n:ℤ)-z := by
    simpa [d] using hbase
  have hbranch := branches_complete n d (rootSet n) hbase' (by
    intro s hs z hz hn
    obtain ⟨r,a,hr,hnr,hfix⟩ := anchors n s hs z hz hn
    obtain ⟨Z,hZ⟩ := fib_shift s a n hs
    apply branch_step (r:=r) (a:=a) (Z:=Z) (depth_le n) hr hnr hfix _ hgrad
    rw [hr]
    exact hZ) (k-d) (by omega)
  have he : k-d+d=k := by omega
  rw [he] at hbranch
  exact hbranch

end OMA.A321170

/-! Construct arbitrarily precise fixed points in the classes of 0, 1, −1, 5 and −5. -/

namespace OMA.A321170.Anchor
abbrev M := Matrix (Fin 2) (Fin 2) ℤ

theorem scalarPowers (u d : ℤ) (E : M) (j : ℕ) : ∃ C : M,
    (u • (1:M) + d • E)^j = u^j • (1:M) + d • C := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨C,hC⟩ := ih
    refine ⟨u^j • E + u • C + d • (C*E), ?_⟩
    rw [pow_succ,hC]
    simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      smul_smul, smul_add, pow_succ]
    module

theorem negativeEntry (Q : M) (q d : ℕ) (hd : d ≤ 2*q) (V E : M)
    (hm : Q^(2*q) = -(1:M) + (q:ℤ) • E)
    (hv : Q^d*V = 1) (he : V 0 1 = (d:ℤ)) :
    (q:ℤ) ∣ (Q^(2*q-d)) 0 1 - (2*q-d:ℕ) := by
  have h : Q^(2*q-d) = Q^(2*q)*V := by
    calc
      _ = Q^(2*q-d)*(Q^d*V) := by rw [hv, mul_one]
      _ = Q^(2*q)*V := by rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hd]
  rw [h, hm, add_mul, neg_mul, one_mul, smul_mul_assoc]
  simp only [Matrix.add_apply, Matrix.neg_apply, Matrix.smul_apply, smul_eq_mul, he]
  rw [Int.natCast_sub hd]
  push_cast
  exact ⟨(E*V) 0 1 - 2, by ring⟩

theorem zeroEntry (Q : M) (q j : ℕ) (u : ℤ) (E : M)
    (h : Q^q = u • (1:M) + (q:ℤ) • E) :
    (q:ℤ) ∣ (Q^(q*j)) 0 1 - (q*j:ℕ) := by
  obtain ⟨C,hC⟩ := scalarPowers u q E j
  rw [pow_mul, h, hC]
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
    show (0:Fin 2) ≠ 1 by decide, if_false, mul_zero, zero_add, Nat.cast_mul]
  exact ⟨C 0 1 - j, by ring⟩

theorem shiftWitness (n s k b : ℕ) (z : ℤ) (hks : s+1 ≤ k)
    (h4 : n ≡ b [MOD 4])
    (hn : (5:ℤ)^s ∣ (n:ℤ)-z) (hb : (5:ℤ)^k ∣ (b:ℤ)-z) :
    ∃ a : ℕ, b+4*5^k*n = n+4*5^s*a ∧ (5:ℤ)^(s+1) ∣ (b+4*5^k*n:ℕ)-z := by
  let r := b+4*5^k*n
  have hrz : (5:ℤ)^k ∣ (r:ℤ)-z := by
    obtain ⟨w,hw⟩ := hb
    refine ⟨w+4*n, ?_⟩
    dsimp [r]
    push_cast
    linear_combination hw
  have hr4 : n ≡ r [MOD 4] := by
    dsimp [r]
    rw [mul_assoc, Nat.modEq_add_modulus_mul_iff]
    exact h4
  have hr5 : n ≡ r [MOD 5^s] := by
    apply Nat.modEq_iff_dvd.mpr
    push_cast
    have hh := dvd_sub ((pow_dvd_pow (5:ℤ) (show s ≤ k by omega)).trans hrz) hn
    simpa only [sub_sub_sub_cancel_right] using hh
  have hr : n ≤ r := by
    have hpos : 1 ≤ 4*5^k := by exact Nat.succ_le_of_lt (by positivity)
    have := Nat.mul_le_mul_right n hpos
    dsimp [r]
    omega
  have hc : Nat.Coprime 4 (5^s) := (by decide : Nat.Coprime 4 5).pow_right _
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' hr).mp ((Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hr4,hr5⟩)
  exact ⟨a,show r = n+4*5^s*a by omega, (pow_dvd_pow (5:ℤ) hks).trans hrz⟩

end OMA.A321170.Anchor

namespace OMA.A321170

theorem anchor_mod_four (k : ℕ) : 5^k ≡ 1 [MOD 4] := by
  simpa using (show 5 ≡ 1 [MOD 4] by decide).pow k

theorem anchorSmall (n k : ℕ) (hk : 4 ≤ k) (z : ℤ) (hz : z ∈ rootSet n) :
    ∃ b : ℕ, n ≡ b [MOD 4] ∧ (5:ℤ)^k ∣ (b:ℤ)-z ∧ (5:ℤ)^k ∣ defect b := by
  let q : ℕ := 5^k
  have hq4 : q%4 = 1 := anchor_mod_four k
  have hq : 625 ≤ q := by
    exact Nat.pow_le_pow_right (by decide : 0<5) hk
  have castq : (q:ℤ) = 5^k := by simp [q]
  have hnz : z = 0 ∨ n%4=1 ∧ (z=1 ∨ z=5 ∨ z = -1 ∨ z = -5) := by
    unfold rootSet at hz
    split at hz
    · split at hz <;> simp at hz <;> tauto
    · simp at hz
      exact Or.inl hz
  rcases hnz with rfl | ⟨hn, h | h | h | h⟩
  · obtain ⟨E,hE⟩ := matrix_anchor k (by omega)
    refine ⟨q * (n%4), ?_, ?_, ?_⟩
    · change n%4 = _%4
      rw [Nat.mul_mod, hq4]
      simp
    · rw [← castq]
      simp
    · rw [defect, ← (qcol _).2, ← castq]
      exact Anchor.zeroEntry Q q _ _ E hE
  · subst z
    exact ⟨1,hn,by simp,by norm_num [defect]⟩
  · subst z
    exact ⟨5,hn,by simp,by norm_num [defect]⟩
  · subst z
    obtain ⟨E,hE⟩ := matrix_neg_anchor k (by omega)
    refine ⟨2*q-1, ?_, ?_, ?_⟩
    · change n%4 = _%4
      omega
    · rw [← castq, Int.natCast_sub (by omega : 1 ≤ 2*q)]
      push_cast
      exact ⟨2,by ring⟩
    · rw [defect, ← (qcol _).2, ← castq]
      exact Anchor.negativeEntry Q q 1 (by omega) !![0,1;1,-1] E hE
        (by decide +kernel) (by decide)
  · subst z
    obtain ⟨E,hE⟩ := matrix_neg_anchor k (by omega)
    refine ⟨2*q-5, ?_, ?_, ?_⟩
    · change n%4 = _%4
      omega
    · rw [← castq, Int.natCast_sub (by omega : 5 ≤ 2*q)]
      push_cast
      exact ⟨2,by ring⟩
    · rw [defect, ← (qcol _).2, ← castq]
      exact Anchor.negativeEntry Q q 5 (by omega) !![-3,5;5,-8] E hE
        (by decide +kernel) (by decide)

theorem anchor_witness (n s : ℕ) (hs : 4 ≤ s) (z : ℤ) (hz : z ∈ rootSet n)
    (hn : (5:ℤ)^s ∣ (n:ℤ)-z) :
    ∃ r a : ℕ, r=n+4*5^s*a ∧ (5:ℤ)^(s+1) ∣ (r:ℤ)-z ∧
      (5:ℤ)^(s+slopeDepth n+1) ∣ defect r := by
  let k := s+slopeDepth n+1
  have hk : 4 ≤ k := by dsimp [k]; omega
  obtain ⟨b,h4,hb,hfix⟩ := anchorSmall n k hk z hz
  obtain ⟨a,ha,hnear⟩ := Anchor.shiftWitness n s k b z (by dsimp [k]; omega) h4 hn hb
  refine ⟨b+4*5^k*n,a,ha,hnear,?_⟩
  obtain ⟨Z,hZ⟩ := fib_shift k n b hk
  change (5:ℤ)^k ∣ (Nat.fib (b+4*5^k*n):ℤ) - (b+4*5^k*n:ℕ)
  rw [hZ]
  exact dvd_add hfix (dvd_mul_right ..)

end OMA.A321170

namespace OMA.A321170

def fixedClass (k n : ℕ) : Prop :=
  let q := 5^k
  let u := 5^(k-1)
  let t := 5^(k-3)
  n % q = 0 ∨ n % 4 = 1 ∧
    (n % u = 1 ∨ n % u = u - 1 ∨ n % t = 0 ∨ n % t = 5 ∨ n % t = t - 5)

instance (k n : ℕ) : Decidable (fixedClass k n) := by unfold fixedClass; infer_instance

end OMA.A321170

namespace OMA.A321170

private theorem posResidue (q n a : ℕ) (h : a < q) :
    (q:ℤ) ∣ (n:ℤ)-a ↔ n%q=a := by
  rw [← Nat.modEq_iff_dvd]
  change a%q=n%q ↔ _
  rw [Nat.mod_eq_of_lt h, eq_comm]

private theorem negResidue (q n a : ℕ) (hp : 0<a) (h : a<q) :
    (q:ℤ) ∣ (n:ℤ)- -(a:ℤ) ↔ n%q=q-a := by
  rw [← posResidue q n (q-a) (by omega), Int.natCast_sub (by omega : a ≤ q)]
  rw [show (n:ℤ)-(q-a : ℤ) = ((n:ℤ)- -(a:ℤ))-q by ring,
    dvd_sub_left (dvd_refl (q:ℤ))]

private theorem zeroResidue (q n : ℕ) (hq : 0<q) :
    (q:ℤ) ∣ (n:ℤ) ↔ n%q=0 := by simpa using posResidue q n 0 hq

theorem fixed_of_roots {k n : ℕ} (hk : 5 ≤ k)
    (hr : (5:ℤ)^k ∣ defect n ↔
      ∃ z ∈ rootSet n, (5:ℤ)^(k-slopeDepth n) ∣ (n:ℤ)-z) :
    Nat.fib n % 5^k = n % 5^k ↔ fixedClass k n := by
  let t : ℕ := 5^(k-3)
  let u : ℕ := 5^(k-1)
  let q : ℕ := 5^k
  have tcast : (5:ℤ)^(k-3)=(t:ℤ) := by simp [t]
  have ucast : (5:ℤ)^(k-1)=(u:ℤ) := by simp [u]
  have qcast : (5:ℤ)^k=(q:ℤ) := by simp [q]
  have ht : 5<t := lt_of_lt_of_le (by decide : 5 < 5^2)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hu : 1<u := lt_of_lt_of_le (by decide : 1 < 5^1)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hq : 0<q := pow_pos (by decide) _
  have ht5 : 5 ∣ t := pow_dvd_pow _ (by omega : 1 ≤ k-3)
  have hu5 : 5 ∣ u := pow_dvd_pow _ (by omega : 1 ≤ k-1)
  have htq : t ∣ q := pow_dvd_pow _ (by omega : k-3 ≤ k)
  have hsmall : (n%t=0 ∨ n%t=5 ∨ n%t=t-5) → n%5=0 := by
    have hh := Nat.mod_mod_of_dvd n ht5
    have hz := Nat.mod_eq_zero_of_dvd ht5
    omega
  have hunit : (n%u=1 ∨ n%u=u-1) → n%5≠0 := by
    have hh := Nat.mod_mod_of_dvd n hu5
    have hz := Nat.mod_eq_zero_of_dvd hu5
    omega
  have hzero : n%q=0 → n%t=0 := by
    intro hm
    rw [← Nat.mod_mod_of_dvd n htq,hm,Nat.zero_mod]
  have hd : Nat.fib n % 5^k=n%5^k ↔ (5:ℤ)^k ∣ defect n := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat,defect,Nat.ModEq,eq_comm] using
      (Nat.modEq_iff_dvd (a:=n) (b:=Nat.fib n) (n:=5^k))
  rw [hd,hr]
  change _ ↔ (n%q=0 ∨ n%4=1 ∧ (n%u=1 ∨ n%u=u-1 ∨ n%t=0 ∨ n%t=5 ∨ n%t=t-5))
  by_cases h4 : n%4=1
  · by_cases h5 : n%5=0
    · simp only [rootSet,slopeDepth,h4,h5,if_true,Set.exists_mem_insert,
        Set.mem_singleton_iff,exists_eq_left,sub_zero,true_and,tcast]
      change ((t:ℤ) ∣ (n:ℤ) ∨ (t:ℤ) ∣ (n:ℤ)-5 ∨ (t:ℤ) ∣ (n:ℤ)- -5) ↔ _
      have hp := posResidue t n 5 ht
      have hn := negResidue t n 5 (by decide) ht
      norm_num only [Nat.cast_ofNat] at hp hn
      rw [zeroResidue t n (by omega), hp, hn]
      constructor
      · exact fun h => Or.inr (Or.inr (Or.inr h))
      · rintro (hz | hp' | hn' | h)
        · exact Or.inl (hzero hz)
        · exact (hunit (Or.inl hp') h5).elim
        · exact (hunit (Or.inr hn') h5).elim
        · exact h
    · simp only [rootSet,slopeDepth,h4,h5,if_true,if_false,Set.exists_mem_insert,
        Set.mem_singleton_iff,exists_eq_left,true_and,ucast]
      change ((u:ℤ) ∣ (n:ℤ)-1 ∨ (u:ℤ) ∣ (n:ℤ)- -1) ↔ _
      have hp := posResidue u n 1 hu
      have hn := negResidue u n 1 (by decide) hu
      norm_num only [Nat.cast_one] at hp hn
      rw [hp, hn]
      constructor
      · rintro (hp'|hn')
        · exact Or.inr (Or.inl hp')
        · exact Or.inr (Or.inr (Or.inl hn'))
      · rintro (hz | hp' | hn' | h)
        · exact (h5 (hsmall (Or.inl (hzero hz)))).elim
        · exact Or.inl hp'
        · exact Or.inr hn'
        · exact (h5 (hsmall h)).elim
  · simp only [rootSet,slopeDepth,h4,if_false,Nat.sub_zero,Set.mem_singleton_iff,
      exists_eq_left,sub_zero,false_and,or_false,qcast]
    exact zeroResidue q n hq

end OMA.A321170

/-! Sort the three periodic classes and the two exceptional terms in each interval. -/

namespace FibGap

def periodic (t n : ℕ) : Prop :=
  n % (4*t) = t ∨ n % (4*t) = 2*t-5 ∨ n % (4*t) = 5

def raw (t n : ℕ) : Prop :=
  n % 4 = 1 ∧ (n % t = 0 ∨ n % t = 5 ∨ n % t = t-5 ∨
    n % (25*t) = 1 ∨ n % (25*t) = 25*t-1)

private theorem little {t r : ℕ} (ht : 25 ≤ t) (h4 : t%4=1)
    (hr : r < 4*t) :
    (r%4=1 ∧ (r%t=0 ∨ r%t=5 ∨ r%t=t-5)) ↔
    (r=t ∨ r=2*t-5 ∨ r=5) := by
  generalize hq : r/t = q
  have hq4 : q < 4 := hq ▸ (Nat.div_lt_iff_lt_mul (by omega)).2 hr
  have h := Nat.mod_add_div r t
  have hv := Nat.mod_lt r (show 0<t by omega)
  rw [hq] at h
  interval_cases q <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.mul_succ] at h <;> omega

private theorem big {t n : ℕ} (ht : 25 ≤ t) (h4 : t%4=1)
    (lo : 25*t ≤ n) (hi : n < 125*t) :
    (n%4=1 ∧ (n%(25*t)=1 ∨ n%(25*t)=25*t-1)) ↔
    (n=50*t-1 ∨ n=100*t+1) := by
  generalize hq : n/(25*t) = q
  have hq5 : q < 5 := hq ▸ (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
  have h := Nat.mod_add_div n (25*t)
  have hv := Nat.mod_lt n (show 0<25*t by omega)
  rw [hq] at h
  interval_cases q <;> simp only [Nat.mul_zero, Nat.mul_one, Nat.mul_succ] at h <;> omega

theorem raw_iff {t n : ℕ} (ht : 25 ≤ t) (h4 : t%4=1)
    (lo : 25*t ≤ n) (hi : n < 125*t) :
    raw t n ↔ periodic t n ∨ n=50*t-1 ∨ n=100*t+1 := by
  have hsmall := little ht h4 (Nat.mod_lt n (show 0<4*t by omega))
  rw [Nat.mod_mod_of_dvd n (show 4 ∣ 4*t from dvd_mul_right ..),
      Nat.mod_mod_of_dvd n (show t ∣ 4*t from dvd_mul_left ..)] at hsmall
  have hbig := big ht h4 lo hi
  change _ ↔ periodic t n at hsmall
  rw [← hsmall, ← hbig]
  unfold raw
  simp only [← or_assoc, ← and_or_left]

end FibGap

namespace FibGap

def diffs (t : ℕ) : List ℕ :=
  let x := t - 5
  let y := 2 * (t+5)
  let trip := [x,y,x]
  (List.replicate 6 trip).flatten ++ [x,4,y-4,x] ++
  (List.replicate 11 trip).flatten ++ [x,y-4,4,x] ++ (List.replicate 6 trip).flatten

def row (t i : ℕ) : List ℕ :=
  let a := (25+4*i)*t
  let b := (26+4*i)*t-5
  let c := (28+4*i)*t+5
  if i=6 then [a,b,50*t-1,c] else if i=18 then [a,b,100*t+1,c] else [a,b,c]

private theorem scanStep {a b d : ℕ} {ds bs : List ℕ}
    (h : a+d=b) (rest : ds.scanl (·+·) b = b::bs) :
    (d::ds).scanl (·+·) a = a::b::bs := by
  rw [List.scanl_cons, h, rest]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 900000 in
theorem scan_eq {t : ℕ} (ht : 25 ≤ t) :
    (diffs t).scanl (·+·) (25*t) = (List.range 25).flatMap (row t) ++ [125*t] := by
  repeat' refine scanStep (by norm_num1 <;> omega) ?_
  rfl

theorem mem_row {t n i : ℕ} :
    n ∈ row t i ↔
    n=(25+4*i)*t ∨ n=(26+4*i)*t-5 ∨ n=(28+4*i)*t+5 ∨
      (i=6 ∧ n=50*t-1) ∨ (i=18 ∧ n=100*t+1) := by
  by_cases h : i=6 <;> by_cases h' : i=18 <;> simp [row,h,h'] <;> tauto

end FibGap

namespace FibGap

private theorem mem_to_mod {t n : ℕ} (ht : 25 ≤ t)
    (hm : ∃ i < 25, n ∈ row t i) :
    periodic t n ∨ n=50*t-1 ∨ n=100*t+1 := by
  obtain ⟨i, _, hi⟩ := hm
  rcases mem_row.mp hi with ha | hb | hc | h | h
  · left; left
    have hh : n = t + (4*t)*(6+i) := by rw [ha]; ring
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · left; right; left
    have hh : n = (2*t-5) + (4*t)*(6+i) := by
      rw [hb]
      ring_nf
      omega
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · left; right; right
    have hh : n = 5 + (4*t)*(7+i) := by rw [hc]; ring
    rw [hh, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · exact Or.inr (Or.inl h.2)
  · exact Or.inr (Or.inr h.2)

private theorem mod_to_mem {t n : ℕ} (ht : 25 ≤ t) (lo : 25*t ≤ n)
    (hi : n < 125*t) (hm : periodic t n ∨ n=50*t-1 ∨ n=100*t+1) :
    ∃ i < 25, n ∈ row t i := by
  rcases hm with h | he | he
  · set q := n/(4*t) with hq
    have hq6 : 6 ≤ q := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
    have hq32 : q < 32 := (Nat.div_lt_iff_lt_mul (by omega)).2 (by omega)
    have hdecomp : n%(4*t)+(4*t)*q=n := Nat.mod_add_div .. 
    obtain ⟨i, hiq⟩ := Nat.exists_eq_add_of_le hq6
    rw [hiq] at hdecomp
    rcases h with ha | hb | hc
    · rw [ha] at hdecomp
      have hi25 : i<25 := by
        by_contra! hf
        have heq : i=25 := by omega
        rw [heq] at hdecomp
        omega
      refine ⟨i,hi25,mem_row.mpr (Or.inl ?_)⟩
      rw [← hdecomp]; ring
    · rw [hb] at hdecomp
      have hi25 : i<25 := by
        by_contra! hf
        have heq : i=25 := by omega
        rw [heq] at hdecomp
        omega
      refine ⟨i,hi25,mem_row.mpr (Or.inr (Or.inl ?_))⟩
      ring_nf at hdecomp ⊢
      omega
    · rw [hc] at hdecomp
      cases i with
      | zero => simp at hdecomp; omega
      | succ i =>
        refine ⟨i,by omega,mem_row.mpr (Or.inr (Or.inr (Or.inl ?_)))⟩
        rw [← hdecomp]; ring
  · exact ⟨6,by decide,mem_row.mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,he⟩))))⟩
  · exact ⟨18,by decide,mem_row.mpr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,he⟩))))⟩

theorem scan_membership {t n : ℕ} (ht : 25 ≤ t) (lo : 25*t ≤ n)
    (hi : n < 125*t) :
    n ∈ (diffs t).scanl (·+·) (25*t) ↔ periodic t n ∨ n=50*t-1 ∨ n=100*t+1 := by
  rw [scan_eq ht]
  simp only [List.mem_append, List.mem_flatMap, List.mem_range, List.mem_singleton]
  have hne : n ≠ 125*t := by omega
  simp only [hne, or_false]
  exact ⟨mem_to_mod ht, mod_to_mem ht lo hi⟩

theorem endpoint {t : ℕ} (ht : 25 ≤ t) :
    125*t ∈ (diffs t).scanl (·+·) (25*t) := by
  rw [scan_eq ht]; simp

end FibGap

namespace FibGap

theorem diffs_length (t : ℕ) : (diffs t).length = 77 := by rfl

theorem diffs_pos {t : ℕ} (ht : 25 ≤ t) (x : ℕ) (hx : x ∈ diffs t) : 0 < x := by
  simp [diffs, List.mem_flatten] at hx
  omega

theorem diffs_sum {t : ℕ} (ht : 25 ≤ t) : 25*t + (diffs t).sum = 125*t := by
  let x := t-5
  let y := 2*(t+5)
  have hx : x=t-5 := rfl
  have hy : y=2*(t+5) := rfl
  have cyc : ([x,y,x] : List ℕ).sum = 4*t := by simp [x,y]; omega
  have repSum (k : ℕ) : ((List.replicate k [x,y,x]).flatten).sum = k*(4*t) := by
    induction k with
    | zero => simp
    | succ k ih => rw [List.replicate_succ, List.flatten_cons, List.sum_append_nat, cyc, ih]; ring
  change 25*t + ((List.replicate 6 [x,y,x]).flatten ++ [x,4,y-4,x] ++
    (List.replicate 11 [x,y,x]).flatten ++ [x,y-4,4,x] ++ (List.replicate 6 [x,y,x]).flatten).sum = _
  simp only [List.sum_append_nat, repSum, List.sum_cons, List.sum_nil]
  omega

end FibGap

/-! Count the increasing partial sums and recover the one-based sequence index. -/

namespace OMA.A321170
open OMA.S_oeis_a321170

theorem scanBounds {l : List ℕ} {a n : ℕ} (h : n ∈ l.scanl (·+·) a) :
    a ≤ n ∧ n ≤ a + l.sum := by
  induction l generalizing a with
  | nil =>
    have he : n = a := by simpa using h
    subst n
    simp
  | cons x l ih =>
    simp only [List.scanl_cons, List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · have := ih h
      rw [List.sum_cons]
      omega

theorem scanNodup (l : List ℕ) (a : ℕ) (hp : ∀ x ∈ l, 0 < x) :
    (l.scanl (·+·) a).Nodup := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih =>
    rw [List.scanl_cons, List.nodup_cons]
    constructor
    · intro h
      have := (scanBounds h).1
      have := hp x (by simp)
      omega
    · exact ih _ (fun x hx => hp x (by simp [hx]))

theorem intervalRank {a b : ℕ} (l : List ℕ) (hp : ∀ x ∈ l, 0 < x)
    (hs : a+l.sum=b) (hend : b ∈ l.scanl (·+·) a)
    (hterms : ∀ n, a ≤ n → n ≤ b → (IsTerm n ↔ n ∈ l.scanl (·+·) a)) :
    ((Finset.range b).filter IsTerm).card =
      ((Finset.range a).filter IsTerm).card + l.length := by
  let L := (l.scanl (·+·) a).toFinset
  have hu : (Finset.range b).filter IsTerm =
      (Finset.range a).filter IsTerm ∪ L.erase b := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union, Finset.mem_erase,
      L, List.mem_toFinset]
    constructor
    · rintro ⟨hn, h⟩
      by_cases ha : n < a
      · exact Or.inl ⟨ha,h⟩
      · exact Or.inr ⟨by omega, (hterms n (by omega) (by omega)).mp h⟩
    · rintro (⟨hn,h⟩ | ⟨hn,h⟩)
      · exact ⟨by omega,h⟩
      · obtain ⟨hlo,hhi⟩ := scanBounds h
        exact ⟨by omega, (hterms n hlo (by omega)).mpr h⟩
  have hd : Disjoint ((Finset.range a).filter IsTerm) (L.erase b) := by
    rw [Finset.disjoint_left]
    intro n hn hm
    have hl := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
    have hu := (scanBounds (List.mem_toFinset.mp (Finset.mem_erase.mp hm).2)).1
    omega
  have he : b ∈ L := List.mem_toFinset.mpr hend
  rw [hu, Finset.card_union_of_disjoint hd, Finset.card_erase_of_mem he,
    List.toFinset_card_of_nodup (scanNodup l a hp), List.length_scanl]
  omega

end OMA.A321170

namespace OMA.A321170
open OMA.S_oeis_a321170

def baseCount : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | len+1, n, a, b =>
    (if 0 < n ∧ a % 5 ^ (Nat.log 5 n + 1) = n then 1 else 0) +
      baseCount len (n+1) b (a+b)

theorem intervalCount (len n : ℕ) :
    baseCount len n (Nat.fib n) (Nat.fib (n+1)) +
      ((Finset.range n).filter IsTerm).card =
      ((Finset.range (n+len)).filter IsTerm).card := by
  induction len generalizing n with
  | zero => simp [baseCount]
  | succ len ih =>
    have h := ih (n+1)
    rw [Finset.range_add_one, Finset.filter_insert] at h
    have hn : n ∉ (Finset.range n).filter IsTerm := by simp
    rw [baseCount, ← Nat.fib_add_two]
    by_cases ht : IsTerm n
    · rw [if_pos ht, Finset.card_insert_of_notMem hn] at h
      rw [if_pos ht]
      simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
    · rw [if_neg ht] at h
      rw [if_neg ht]
      simpa only [Nat.zero_add, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h

set_option maxRecDepth 20000 in
set_option maxHeartbeats 1600000 in
theorem initialRank : ((Finset.range (5 ^ 4)).filter IsTerm).card = 38 := by
  have h := intervalCount 625 0
  have hb : baseCount 625 0 0 1 = 38 := by decide +kernel
  simpa [hb] using h.symm

end OMA.A321170

namespace OMA.A321170

open OMA.S_oeis_a321170

abbrev FixedCharacterization : Prop :=
  ∀ k n : ℕ, 5 ≤ k → (Nat.fib n % 5^k = n % 5^k ↔ fixedClass k n)

private theorem level_facts {m : ℕ} (hm : 4 ≤ m) :
    25 ≤ 5^(m-2) ∧ (5^(m-2))%4=1 ∧
    5^m=25*5^(m-2) ∧ 5^(m+1)=125*5^(m-2) := by
  have ht : 5^2 ≤ (5:ℕ)^(m-2) := Nat.pow_le_pow_right (by decide) (by omega)
  have h4 := (show Nat.ModEq 4 5 1 by decide).pow (m-2)
  have he : (5:ℕ)^m = 25*5^(m-2) := calc
    _ = 5^(2+(m-2)) := by congr 1; omega
    _ = _ := by rw [pow_add]; rfl
  exact ⟨ht,by simpa [Nat.ModEq] using h4,he,by rw [pow_succ,he]; ring⟩

theorem halfOpenTerms (cl : FixedCharacterization) {m n : ℕ}
    (hm : 4 ≤ m) (lo : 5^m ≤ n) (hi : n < 5^(m+1)) :
    IsTerm n ↔ n ∈ (gapPattern m).scanl (·+·) (5^m) := by
  obtain ⟨ht,h4,he,he1⟩ := level_facts hm
  have hpos : 0<n := lt_of_lt_of_le (by positivity) lo
  have hlo : 25*5^(m-2) ≤ n := he ▸ lo
  have hhi : n < 125*5^(m-2) := he1 ▸ hi
  have hclass : fixedClass (m+1) n ↔ FibGap.raw (5^(m-2)) n := by
    simp only [fixedClass, Nat.mod_eq_of_lt hi, Nat.ne_of_gt hpos, false_or,
      Nat.add_sub_cancel, show m+1-3=m-2 by omega, he, FibGap.raw]
    tauto
  have hterm : IsTerm n ↔ fixedClass (m+1) n := by
    simpa only [IsTerm, Nat.log_eq_of_pow_le_of_lt_pow lo hi, hpos, true_and,
      Nat.mod_eq_of_lt hi] using cl (m+1) n (by omega)
  rw [hterm,hclass, FibGap.raw_iff ht h4 hlo hhi, he]
  exact (FibGap.scan_membership ht hlo hhi).symm

private theorem start_scan (l : List ℕ) (a : ℕ) : a ∈ l.scanl (·+·) a := by
  cases l <;> simp

theorem closedTerms (cl : FixedCharacterization) {m n : ℕ}
    (hm : 4 ≤ m) (lo : 5^m ≤ n) (hi : n ≤ 5^(m+1)) :
    IsTerm n ↔ n ∈ (gapPattern m).scanl (·+·) (5^m) := by
  obtain hlt | rfl := hi.lt_or_eq
  · exact halfOpenTerms cl hm lo hlt
  · have hn : (5:ℕ)^(m+1)<5^(m+1+1) := by
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    have ht := (halfOpenTerms cl (by omega : 4 ≤ m+1) (Nat.le_refl _) hn).mpr
      (start_scan _ _)
    obtain ⟨hmin,_,he,he1⟩ := level_facts hm
    have hend : (5:ℕ)^(m+1) ∈ (gapPattern m).scanl (·+·) (5^m) := by
      rw [he,he1]
      exact FibGap.endpoint hmin
    exact ⟨fun _ => hend, fun _ => ht⟩

theorem solved_from_characterization (cl : FixedCharacterization) :
    ∀ m : ℕ, 4 ≤ m →
    ((Finset.range (5^m)).filter IsTerm).card + 1 = 39 + (m-4)*77 ∧
    ∀ n : ℕ, 5^m ≤ n → n ≤ 5^(m+1) →
      (IsTerm n ↔ n ∈ (gapPattern m).scanl (·+·) (5^m)) := by
  intro m hm
  refine ⟨?_,fun n lo hi => closedTerms cl hm lo hi⟩
  induction m, hm using Nat.le_induction with
  | base => simpa using initialRank
  | succ m hm ih =>
    obtain ⟨hmin,_,he,he1⟩ := level_facts hm
    have hsum : 5^m + (gapPattern m).sum = 5^(m+1) := by
      rw [he, he1]; exact FibGap.diffs_sum hmin
    have hend : 5^(m+1) ∈ (gapPattern m).scanl (·+·) (5^m) := by
      rw [he,he1]; exact FibGap.endpoint hmin
    have h := intervalRank (gapPattern m) (FibGap.diffs_pos hmin) hsum hend
      (fun _ => closedTerms cl hm)
    rw [h]
    have hl : (gapPattern m).length=77 := FibGap.diffs_length _
    omega

end OMA.A321170

theorem OMA.solution : type_of% @OMA.S_oeis_a321170.main := by
  apply OMA.A321170.solved_from_characterization
  intro k n hk
  exact OMA.A321170.fixed_of_roots hk
    (OMA.A321170.roots_of_anchors OMA.A321170.anchor_witness k n hk)
