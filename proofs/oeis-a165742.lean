import OMAStatements.S_oeis_a165742

/-!
The gaps between consecutive products of powers of 2 and 7 tend to infinity.
Tijdeman proved a stronger lower bound in 1973. Theorem 1.3 of Languasco, Luca,
Moree, and Togbé gives an explicit version for two fixed primes.
https://doi.org/10.1007/s12188-025-00293-9

Here we bound the solutions to each fixed-difference equation. We encode them
as quadratic integers of prime-power norm with the other prime dividing one
coefficient to a large power. Comparing elements of equal norm that vanish at the same root modulo the
norm prime turns that divisibility into a bound on the exponents.
-/

namespace A165742

open QuadraticAlgebra

abbrev Quad (d t : ℤ) := QuadraticAlgebra ℤ (-d) t

lemma norm_coords {d t : ℤ} (z : Quad d t) :
    z.norm = z.re ^ 2 + t * z.re * z.im + d * z.im ^ 2 := by
  rw [QuadraticAlgebra.norm_def]
  ring

lemma norm_discriminant {d t : ℤ} (z : Quad d t) :
    4 * z.norm = (2 * z.re + t * z.im) ^ 2 + (4 * d - t ^ 2) * z.im ^ 2 := by
  rw [norm_coords]
  ring

lemma unit_fourth {d t : ℤ} (hd : 4 ≤ 4 * d - t ^ 2)
    {z : Quad d t} (hz : z.norm = 1) : z ^ 4 = 1 := by
  have h := norm_discriminant z
  rw [hz] at h
  by_cases hzero : z.im = 0
  · have hs : z.re ^ 2 = (1 : ℤ) ^ 2 := by simpa [norm_coords, hzero] using hz
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with hp | hn
    · have he : z = 1 := QuadraticAlgebra.ext hp hzero
      simp [he]
    · have he : z = -1 := QuadraticAlgebra.ext hn hzero
      norm_num [he]
  · have hi : 1 ≤ z.im ^ 2 := by
      have hs : z.im ^ 2 ≠ 0 := pow_ne_zero _ hzero
      have hnonneg := sq_nonneg z.im
      omega
    have hmul := mul_le_mul_of_nonneg_left hi (show 0 ≤ 4 * d - t ^ 2 by omega)
    have hs : (2 * z.re + t * z.im) ^ 2 ≤ 0 := by linarith
    have htrace : 2 * z.re + t * z.im = 0 :=
      eq_zero_of_pow_eq_zero (le_antisymm hs (sq_nonneg _))
    have hstar : star z = -z := by
      apply QuadraticAlgebra.ext
      · simp only [re_star, re_neg]
        linarith
      · simp
    have heq := QuadraticAlgebra.algebraMap_norm_eq_mul_star z
    rw [hz, map_one, hstar, mul_neg] at heq
    have hsq : z ^ 2 = -1 := by
      rw [pow_two]
      exact neg_eq_iff_eq_neg.mp heq.symm
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]
    norm_num

lemma pow_coords {d t : ℤ} (z : Quad d t) (n : ℕ) :
    ∃ r i : ℤ, (z ^ (n + 1)).re = z.re ^ (n + 1) + z.im * r ∧
      (z ^ (n + 1)).im = ((n : ℤ) + 1) * z.re ^ n * z.im + z.im ^ 2 * i := by
  induction n with
  | zero => exact ⟨0, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨r, i, hr, hi⟩ := ih
    refine ⟨r * z.re - d * (z ^ (n + 1)).im,
      r + i * z.re + t * (((n : ℤ) + 1) * z.re ^ n + z.im * i), ?_, ?_⟩
    · rw [pow_succ z (n + 1), QuadraticAlgebra.re_mul, hr, pow_succ z.re (n + 1)]
      ring
    · rw [pow_succ z (n + 1), QuadraticAlgebra.im_mul, hr, hi, pow_succ z.re n,
        Nat.cast_succ]
      ring

lemma re_pow_not_dvd {d t : ℤ} {z : Quad d t} {q : ℕ} [hq : Fact q.Prime]
    (ha : ¬ (q : ℤ) ∣ z.re) (hb : (q : ℤ) ∣ z.im) (n : ℕ) :
    ¬ (q : ℤ) ∣ (z ^ n).re := by
  cases n with
  | zero =>
    simpa using (Nat.prime_iff_prime_int.mp hq.out).not_isUnit ∘ isUnit_of_dvd_one
  | succ n =>
    obtain ⟨r, i, hr, hi⟩ := pow_coords z n
    rw [hr, dvd_add_left (dvd_mul_of_dvd_left hb _)]
    exact fun h => ha ((Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h)

lemma im_pow_dvd {d t divisor : ℤ} {z : Quad d t} (hd : divisor ∣ z.im) (n : ℕ) :
    divisor ∣ (z ^ n).im := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨_, i, _, hi⟩ := pow_coords z n
    rw [hi]
    exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left (hd.trans (dvd_pow_self _ (by decide))) _)

lemma lift_im {d t : ℤ} {q : ℕ} [hq : Fact q.Prime]
    {z : Quad d t} {s e m : ℕ} {b u : ℤ}
    (hs : e < s) (hz : z.im = (q : ℤ) ^ s * b) (hb : ¬ (q : ℤ) ∣ b)
    (ha : ¬ (q : ℤ) ∣ z.re) (hm : 0 < m)
    (hmu : (m : ℤ) = (q : ℤ) ^ e * u) (hu : ¬ (q : ℤ) ∣ u) :
    ∃ c : ℤ, (z ^ m).im = (q : ℤ) ^ (s + e) * c ∧ ¬ (q : ℤ) ∣ c := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  obtain ⟨_, i, _, hi⟩ := pow_coords z n
  have heq : (q : ℤ) ^ s = (q : ℤ) ^ e * (q : ℤ) ^ (s - e) := by
    rw [← pow_add, Nat.add_sub_of_le hs.le]
  have hrem : (q : ℤ) ^ s * (b ^ 2 * i) =
      (q : ℤ) ^ e * ((q : ℤ) ^ (s - e) * (b ^ 2 * i)) := by
    conv_lhs => rw [heq]
    ring
  refine ⟨u * z.re ^ n * b + (q : ℤ) ^ (s - e) * (b ^ 2 * i), ?_, ?_⟩
  · simp only [Nat.cast_succ] at hmu
    rw [hi, hz, hmu, pow_add]
    calc
      _ = (q : ℤ) ^ s * ((q : ℤ) ^ e * (u * z.re ^ n * b) + (q : ℤ) ^ s * (b ^ 2 * i)) := by ring
      _ = _ := by
        rw [hrem]
        ring
  · have hdiv : (q : ℤ) ∣ (q : ℤ) ^ (s - e) := dvd_pow_self _ (by omega)
    rw [dvd_add_left (dvd_mul_of_dvd_left hdiv _)]
    have hprime : Prime (q : ℤ) := Nat.prime_iff_prime_int.mp hq.out
    exact fun h => (hprime.dvd_or_dvd h).elim
      (fun h' => (hprime.dvd_or_dvd h').elim hu (fun hh => ha (hprime.dvd_of_dvd_pow hh))) hb

-- Lifting the exponent for the second coefficient when the first is a unit modulo q.
lemma exact_im_dvd {d t : ℤ} {q : ℕ} [hq : Fact q.Prime] {m : ℕ}
    (hm : 0 < m) {z : Quad d t} {s : ℕ} {b : ℤ}
    (hs : 2 ≤ s) (hz : z.im = (q : ℤ) ^ s * b) (hb : ¬ (q : ℤ) ∣ b)
    (ha : ¬ (q : ℤ) ∣ z.re) :
    ∃ c : ℤ, (z ^ m).im = (q : ℤ) ^ (s + padicValNat q m) * c ∧ ¬ (q : ℤ) ∣ c := by
  induction m using Nat.strong_induction_on generalizing z s b with
  | h m ih =>
    by_cases hmdiv : q ∣ m
    · obtain ⟨k, hk⟩ := hmdiv
      have hkpos : 0 < k := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hk; omega
      have hkm : k < m := by
        rw [hk]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hq.out.one_lt hkpos
      obtain ⟨c, hc, hcn⟩ := lift_im (z := z) (q := q) (e := 1) (m := q) (u := 1)
        (by omega : 1 < s) hz hb ha hq.out.pos (by simp) (by
          exact (Nat.prime_iff_prime_int.mp hq.out).not_isUnit ∘ isUnit_of_dvd_one)
      have hzq : (q : ℤ) ∣ z.im := by
        rw [hz]
        exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      have haq := re_pow_not_dvd ha hzq q
      obtain ⟨f, hf, hfn⟩ := ih k hkm hkpos (z := z ^ q) (s := s + 1)
        (by omega) hc hcn haq
      use f
      rw [← pow_mul, ← hk] at hf
      rw [hk, padicValNat.mul hq.out.ne_zero hkpos.ne', padicValNat_self, ← hk]
      simpa only [Nat.add_assoc] using And.intro hf hfn
    · have hn : ¬ (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hmdiv
      simpa only [padicValNat.eq_zero_of_not_dvd hmdiv, Nat.add_zero] using
        lift_im (z := z) (e := 0) (u := (m : ℤ)) (by omega : 0 < s) hz hb ha hm (by simp) hn

lemma im_pow_bound {d t : ℤ} {q : ℕ} [hq : Fact q.Prime] {z : Quad d t}
    (ha : ¬ (q : ℤ) ∣ z.re) (hb : z.im ≠ 0) (hdiv : (q : ℤ) ^ 2 ∣ z.im)
    {m y : ℕ} (hm : 0 < m) (hy : (q : ℤ) ^ y ∣ (z ^ m).im) :
    q ^ y ≤ z.im.natAbs * m := by
  let s := padicValInt q z.im
  have hs : 2 ≤ s := ((padicValInt_dvd_iff 2 z.im).mp hdiv).resolve_left hb
  obtain ⟨b, hb'⟩ := padicValInt_dvd (p := q) z.im
  have hbq : ¬ (q : ℤ) ∣ b := by
    rintro ⟨c, rfl⟩
    have hh : (q : ℤ) ^ (s + 1) ∣ z.im := by
      use c
      rw [hb', pow_succ, mul_assoc]
    have := ((padicValInt_dvd_iff (s + 1) z.im).mp hh).resolve_left hb
    change s + 1 ≤ s at this
    omega
  obtain ⟨c, hc, hcq⟩ := exact_im_dvd hm hs hb' hbq ha
  have hy' : y ≤ s + padicValNat q m := by
    by_contra! h
    have hmore : (q : ℤ) ^ (s + padicValNat q m + 1) ∣ (z ^ m).im :=
      (pow_dvd_pow _ (by omega)).trans hy
    rw [hc, pow_succ, mul_dvd_mul_iff_left (pow_ne_zero _ (by exact_mod_cast hq.out.ne_zero))] at hmore
    exact hcq hmore
  calc
    q ^ y ≤ q ^ (s + padicValNat q m) := Nat.pow_le_pow_right hq.out.pos hy'
    _ = q ^ s * q ^ padicValNat q m := pow_add ..
    _ ≤ z.im.natAbs * m := Nat.mul_le_mul
      (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (by
        simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr (padicValInt_dvd (p := q) z.im)))
      (Nat.le_of_dvd hm pow_padicValNat_dvd)

def valueAt {d t : ℤ} {p : ℕ} (r : ZMod p) (z : Quad d t) : ZMod p :=
  (z.re : ZMod p) + (z.im : ZMod p) * r

-- Evaluation at one root modulo p vanishes, and evaluation at the other is nonzero.
def SplitAt {d t : ℤ} {p : ℕ} (r : ZMod p) (z : Quad d t) : Prop :=
  valueAt r z = 0 ∧ valueAt ((t : ZMod p) - r) z ≠ 0

def evalHom {d t : ℤ} {p : ℕ} (r : ZMod p)
    (hr : r ^ 2 = (t : ZMod p) * r - (d : ZMod p)) : Quad d t →* ZMod p where
  toFun := valueAt r
  map_one' := by simp [valueAt]
  map_mul' x y := by
    simp only [valueAt, re_mul, im_mul, Int.cast_add, Int.cast_mul, Int.cast_neg]
    linear_combination -((x.im : ZMod p) * (y.im : ZMod p)) * hr

lemma valueAt_pow {d t : ℤ} {p : ℕ} {r : ZMod p}
    (hr : r ^ 2 = (t : ZMod p) * r - (d : ZMod p)) (z : Quad d t) (n : ℕ) :
    valueAt r (z ^ n) = (valueAt r z) ^ n :=
  map_pow (evalHom r hr) z n

lemma splitAt_pow {d t : ℤ} {p : ℕ} [Fact p.Prime] {r : ZMod p}
    (hr : r ^ 2 = (t : ZMod p) * r - (d : ZMod p))
    {z : Quad d t} (hz : SplitAt r z) {n : ℕ} (hn : n ≠ 0) :
    SplitAt r (z ^ n) := by
  have hother : ((t : ZMod p) - r) ^ 2 =
      (t : ZMod p) * ((t : ZMod p) - r) - (d : ZMod p) := by
    linear_combination hr
  exact ⟨by rw [valueAt_pow hr, hz.1, zero_pow hn], by
    rw [valueAt_pow hother]
    exact pow_ne_zero _ hz.2⟩

lemma valueAt_add {d t : ℤ} {p : ℕ} (r : ZMod p) (z : Quad d t) :
    valueAt r z + valueAt ((t : ZMod p) - r) z = ((2 * z.re + t * z.im : ℤ) : ZMod p) := by
  simp [valueAt]
  ring

lemma splitAt_im {d t : ℤ} {p : ℕ} {r : ZMod p} {z : Quad d t}
    (hz : SplitAt r z) : ¬ (p : ℤ) ∣ z.im := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro hb
  obtain ⟨h₁, h₂⟩ := hz
  apply h₂
  simpa [valueAt, hb] using h₁

lemma exists_splitAt {d t : ℤ} {p : ℕ} [Fact p.Prime] {z : Quad d t}
    (hn : (z.norm : ZMod p) = 0) (hb : (z.im : ZMod p) ≠ 0)
    (ht : ((2 * z.re + t * z.im : ℤ) : ZMod p) ≠ 0) :
    ∃ r : ZMod p, r ^ 2 = (t : ZMod p) * r - (d : ZMod p) ∧ SplitAt r z := by
  let r : ZMod p := -(z.re : ZMod p) / (z.im : ZMod p)
  have hzero : valueAt r z = 0 := by
    dsimp [valueAt, r]
    rw [mul_comm (z.im : ZMod p), div_mul_cancel₀ _ hb, add_neg_cancel]
  refine ⟨r, ?_, hzero, ?_⟩
  · rw [norm_coords] at hn
    push_cast at hn
    dsimp [r]
    field_simp
    linear_combination hn
  · have hsum := valueAt_add r z
    rw [hzero, zero_add] at hsum
    rwa [hsum]

-- The two coefficients of x * star y are divisible by the common norm.
-- The quotient has norm one and its fourth power is one.
lemma norm_power_agree {d t : ℤ} {p : ℕ} [hp : Fact p.Prime] {r : ZMod p}
    (hd : 4 ≤ 4 * d - t ^ 2) {x y : Quad d t} {n : ℕ}
    (hx : x.norm = (p : ℤ) ^ n) (hy : y.norm = (p : ℤ) ^ n)
    (hox : SplitAt r x) (hoy : SplitAt r y) :
    x ^ 4 = y ^ 4 := by
  let N : ℤ := (p : ℤ) ^ n
  have hN : N ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
  let v : Quad d t := x * star y
  have him : v.im = x.im * y.re - x.re * y.im := by simp [v]; ring
  have hre : v.re = x.re * (y.re + t * y.im) + d * x.im * y.im := by simp [v]
  have himp : (v.im : ZMod p) = 0 := by
    rw [him]
    push_cast
    have h₁ := hox.1
    have h₂ := hoy.1
    unfold valueAt at h₁ h₂
    linear_combination (x.im : ZMod p) * h₂ - (y.im : ZMod p) * h₁
  let s := x.im * (2 * y.re + t * y.im) - v.im
  have hsp : ¬ (p : ℤ) ∣ s := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hx' : (x.im : ZMod p) ≠ 0 := fun h =>
      splitAt_im hox ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
    have ht' : ((2 * y.re + t * y.im : ℤ) : ZMod p) ≠ 0 := by
      rw [← valueAt_add r y, hoy.1, zero_add]
      exact hoy.2
    have he : (s : ZMod p) = (x.im : ZMod p) * ((2 * y.re + t * y.im : ℤ) : ZMod p) := by
      simp only [s, Int.cast_sub, Int.cast_mul, himp, sub_zero]
    rw [he]
    exact mul_ne_zero hx' ht'
  have hsprod : s * v.im = N * (x.im ^ 2 - y.im ^ 2) := by
    calc
      _ = x.im ^ 2 * y.norm - y.im ^ 2 * x.norm := by
        dsimp [s]
        rw [him, norm_coords x, norm_coords y]
        ring
      _ = _ := by rw [hx, hy]; dsimp [N]; ring
  have hprime := Nat.prime_iff_prime_int.mp hp.out
  have hdivim : N ∣ v.im := hprime.pow_dvd_of_dvd_mul_left n hsp ⟨_, hsprod⟩
  have hreprod : y.im * v.re = x.im * y.norm - v.im * (y.re + t * y.im) := by
    rw [hre, him, norm_coords y]
    ring
  have hdivre : N ∣ v.re := by
    apply hprime.pow_dvd_of_dvd_mul_left n (splitAt_im hoy)
    rw [hreprod, hy]
    exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left hdivim _)
  let C := algebraMap ℤ (Quad d t)
  obtain ⟨u, hu⟩ := QuadraticAlgebra.algebraMap_dvd_iff.mpr ⟨hdivre, hdivim⟩
  change x * star y = C N * u at hu
  have hy' : y * star y = C N := by
    rw [← QuadraticAlgebra.algebraMap_norm_eq_mul_star, hy]
  have heq : C N * x = C N * (y * u) := by
    calc
      _ = y * (x * star y) := by rw [← hy']; ring
      _ = _ := by rw [hu]; ring
  have he : x = y * u := by
    apply QuadraticAlgebra.ext
    · apply mul_left_cancel₀ hN
      simpa [C] using congrArg QuadraticAlgebra.re heq
    · apply mul_left_cancel₀ hN
      simpa [C] using congrArg QuadraticAlgebra.im heq
  have hnu : u.norm = 1 := by
    have hn := congrArg (fun z : Quad d t => z.norm) he
    rw [map_mul, hx, hy] at hn
    apply mul_left_cancel₀ hN
    simpa [N] using hn.symm
  rw [he, mul_pow, unit_fourth hd hnu, mul_one]

lemma cube_le_two_pow (n : ℕ) (hn : 10 ≤ n) : n ^ 3 ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases he : n = 9
    · subst n
      decide
    have hn' : 10 ≤ n := by omega
    calc
      (n + 1) ^ 3 ≤ 2 * n ^ 3 := by
        have h : 4 * (n + 1) ≤ 5 * n := by omega
        have hpow := Nat.pow_le_pow_left h 3
        norm_num [mul_pow] at hpow
        omega
      _ ≤ 2 * 2 ^ n := Nat.mul_le_mul_left _ (ih hn')
      _ = 2 ^ (n + 1) := by rw [pow_succ, Nat.mul_comm]

lemma bound_polynomial {p A B c n : ℕ} (hp : 1 < p)
    (h : p ^ n ≤ A * (B * n) ^ 2 + c) : n ≤ max 10 (A * B ^ 2 + c) := by
  by_cases hn : n < 10
  · exact le_trans hn.le (le_max_left _ _)
  have hnpos : 0 < n := by omega
  have hconst : c ≤ c * n ^ 2 := by
    have hpos : 1 ≤ n ^ 2 := Nat.succ_le_of_lt (pow_pos hnpos 2)
    simpa only [mul_one] using Nat.mul_le_mul_left c hpos
  have hu : A * (B * n) ^ 2 + c ≤ (A * B ^ 2 + c) * n ^ 2 := by
    calc
      _ ≤ A * (B * n) ^ 2 + c * n ^ 2 := Nat.add_le_add_left hconst _
      _ = _ := by ring
  have hlower : n ^ 3 ≤ p ^ n :=
    le_trans (cube_le_two_pow n (by omega)) (Nat.pow_le_pow_left (by omega) n)
  have htotal := hlower.trans (h.trans hu)
  rw [show n ^ 3 = n * n ^ 2 by ring] at htotal
  exact (Nat.le_of_mul_le_mul_right htotal (pow_pos hnpos 2)).trans (le_max_right _ _)

lemma re_coprime_of_norm {p q : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime] (hpq : p ≠ q)
    {d t : ℤ} {z : Quad d t} {n : ℕ} (hn : z.norm = (p : ℤ) ^ n)
    (him : (q : ℤ) ∣ z.im) : ¬ (q : ℤ) ∣ z.re := by
  intro hre
  have h : (q : ℤ) ∣ (p : ℤ) ^ n := by
    rw [← hn, norm_coords]
    exact dvd_add (dvd_add (hre.trans (dvd_pow_self _ (by decide)))
      (dvd_mul_of_dvd_right him _)) (dvd_mul_of_dvd_right (him.trans (dvd_pow_self _ (by decide))) _)
  have hpdiv : q ∣ p := by
    exact_mod_cast (Nat.prime_iff_prime_int.mp hq.out).dvd_of_dvd_pow h
  exact hpq (((Nat.dvd_prime hp.out).mp hpdiv).resolve_left hq.out.ne_one).symm

-- A fixed element of this residue class suffices to compare all the others.
lemma bound_one_root {p q A c offset : ℕ} [hp : Fact p.Prime] [hq : Fact q.Prime]
    (hpq : p ≠ q) {d t : ℤ} (hd : 4 ≤ 4 * d - t ^ 2)
    (r : ZMod p) (hr : r ^ 2 = (t : ZMod p) * r - (d : ZMod p)) :
    ∃ B : ℕ, ∀ (n y : ℕ) (z : Quad d t), 0 < n → 2 ≤ y →
      p ^ (n + offset) = A * (q ^ y) ^ 2 + c →
      z.norm = (p : ℤ) ^ (2 * n) → SplitAt r z → (q : ℤ) ^ y ∣ z.im → n ≤ B := by
  by_cases hex : ∃ n₀ : ℕ, 0 < n₀ ∧ ∃ z₀ : Quad d t,
      z₀.norm = (p : ℤ) ^ (2 * n₀) ∧ SplitAt r z₀ ∧ (q : ℤ) ^ 2 ∣ z₀.im
  · obtain ⟨n₀, hn₀, z₀, hz₀, hor₀, hq₀⟩ := hex
    have hq₀' : (q : ℤ) ∣ z₀.im := (dvd_pow_self _ (by decide)).trans hq₀
    have hre := re_coprime_of_norm hpq hz₀ hq₀'
    have him : z₀.im ≠ 0 := fun he => splitAt_im hor₀ (he ▸ dvd_zero _)
    refine ⟨max 10 (A * (8 * z₀.im.natAbs) ^ 2 + c), ?_⟩
    intro n y z hn hy heq hz hov hdiv
    have hzn : (z ^ (2 * n₀)).norm = (p : ℤ) ^ ((2 * n) * (2 * n₀)) := by
      rw [map_pow, hz, ← pow_mul]
    have hzn₀ : (z₀ ^ (2 * n)).norm = (p : ℤ) ^ ((2 * n) * (2 * n₀)) := by
      rw [map_pow, hz₀, ← pow_mul, Nat.mul_comm (2 * n₀)]
    have hpow := norm_power_agree hd hzn hzn₀
      (splitAt_pow hr hov (by omega)) (splitAt_pow hr hor₀ (by omega))
    have hpow' : z ^ (8 * n₀) = z₀ ^ (8 * n) := by
      rw [← pow_mul, ← pow_mul] at hpow
      simpa only [Nat.mul_comm _ 4, ← Nat.mul_assoc] using hpow
    have hdiv₀ : (q : ℤ) ^ y ∣ (z₀ ^ (8 * n)).im := by
      rw [← hpow']
      exact im_pow_dvd hdiv _
    have hlinear' := im_pow_bound hre him hq₀ (show 0 < 8 * n by omega) hdiv₀
    have hlinear : q ^ y ≤ (8 * z₀.im.natAbs) * n := by
      simpa only [Nat.mul_left_comm, Nat.mul_assoc] using hlinear'
    have hmono : p ^ n ≤ p ^ (n + offset) := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [heq] at hmono
    refine bound_polynomial hp.out.one_lt (hmono.trans ?_)
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hlinear 2)) _
  · refine ⟨0, ?_⟩
    intro n y z hn hy _ hz hov hdiv
    exact (hex ⟨n, hn, z, hz, hov, (pow_dvd_pow _ hy).trans hdiv⟩).elim

lemma bound_encoded {p q A c offset : ℕ} [Fact p.Prime] [Fact q.Prime] (hpq : p ≠ q)
    {d t : ℤ} (hd : 4 ≤ 4 * d - t ^ 2)
    (enc : ∀ n y : ℕ, 0 < n → 2 ≤ y → p ^ (n + offset) = A * (q ^ y) ^ 2 + c →
      ∃ z : Quad d t, z.norm = (p : ℤ) ^ (2 * n) ∧ (q : ℤ) ^ y ∣ z.im ∧
        (z.im : ZMod p) ≠ 0 ∧ ((2 * z.re + t * z.im : ℤ) : ZMod p) ≠ 0) :
    ∃ B : ℕ, ∀ n y : ℕ, 0 < n → 2 ≤ y → p ^ (n + offset) = A * (q ^ y) ^ 2 + c → n ≤ B := by
  classical
  have H (r : ZMod p) : ∃ B : ℕ, ∀ (n y : ℕ) (z : Quad d t), 0 < n → 2 ≤ y →
        p ^ (n + offset) = A * (q ^ y) ^ 2 + c → z.norm = (p : ℤ) ^ (2 * n) →
        (q : ℤ) ^ y ∣ z.im → r ^ 2 = (t : ZMod p) * r - (d : ZMod p) →
        SplitAt r z → n ≤ B := by
    by_cases hr : r ^ 2 = (t : ZMod p) * r - (d : ZMod p)
    · obtain ⟨B, hb⟩ := bound_one_root (p := p) (q := q) (A := A) (c := c) (offset := offset)
        hpq hd r hr
      exact ⟨B, fun n y z hn hy he hnorm hdiv _ hor => hb n y z hn hy he hnorm hor hdiv⟩
    · exact ⟨0, fun _ _ _ _ _ _ _ _ h _ => (hr h).elim⟩
  choose bound hb using H
  refine ⟨Finset.univ.sup bound, ?_⟩
  intro n y hn hy he
  obtain ⟨z, hnorm, hdiv, him, htrace⟩ := enc n y hn hy he
  have hnorm0 : (z.norm : ZMod p) = 0 := by
    rw [hnorm, Int.cast_pow, Int.cast_natCast, ZMod.natCast_self, zero_pow (by omega)]
  obtain ⟨r, hr, hor⟩ := exists_splitAt hnorm0 him htrace
  exact (hb r n y z hn hy he hnorm hdiv hr hor).trans
    (Finset.le_sup (s := Finset.univ) (f := bound) (Finset.mem_univ r))

lemma encoded_seven {A c : ℕ} (hA : A = 1 ∨ A = 2) (hc : 0 < c) :
    ∃ B : ℕ, ∀ n y : ℕ, 0 < n → 2 ≤ y → 7 ^ n = A * (2 ^ y) ^ 2 + c → n ≤ B := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hApos : 0 < (A : ℤ) := by omega
  have hcpos : 0 < (c : ℤ) := by exact_mod_cast hc
  have hd : 4 ≤ 4 * ((A : ℤ) * (c : ℤ)) - (0 : ℤ) ^ 2 := by
    have h := mul_pos hApos hcpos
    omega
  suffices H : ∀ n y : ℕ, 0 < n → 2 ≤ y → 7 ^ (n + 0) = A * (2 ^ y) ^ 2 + c →
      ∃ z : Quad ((A : ℤ) * (c : ℤ)) 0, z.norm = (7 : ℤ) ^ (2 * n) ∧
        (2 : ℤ) ^ y ∣ z.im ∧ (z.im : ZMod 7) ≠ 0 ∧ ((2 * z.re + 0 * z.im : ℤ) : ZMod 7) ≠ 0 by
    simpa only [Nat.add_zero] using
      bound_encoded (p := 7) (q := 2) (A := A) (c := c) (offset := 0) (by decide) hd H
  intro n y hn _ he
  -- Use the square of x * sqrt A + sqrt (-c), written in the integral basis 1, ω.
  let x : ℤ := (2 : ℤ) ^ y
  have heZ : (7 : ℤ) ^ n = (A : ℤ) * x ^ 2 + (c : ℤ) := by
    dsimp [x]
    exact_mod_cast (show 7 ^ n = A * (2 ^ y) ^ 2 + c by simpa using he)
  let z : Quad ((A : ℤ) * (c : ℤ)) 0 := ⟨(A : ℤ) * x ^ 2 - (c : ℤ), 2 * x⟩
  have hx : (x : ZMod 7) ≠ 0 := by
    simp only [x, Int.cast_pow, Int.cast_ofNat]
    exact pow_ne_zero _ (by decide)
  refine ⟨z, ?_, ?_, ?_, ?_⟩
  · rw [norm_coords, Nat.mul_comm 2 n, pow_mul, heZ]
    change ((A : ℤ) * x ^ 2 - c) ^ 2 + 0 * ((A : ℤ) * x ^ 2 - c) * (2 * x) +
      (A : ℤ) * (c : ℤ) * (2 * x) ^ 2 = ((A : ℤ) * x ^ 2 + c) ^ 2
    ring
  · change x ∣ 2 * x
    exact dvd_mul_left ..
  · change ((2 * x : ℤ) : ZMod 7) ≠ 0
    push_cast
    exact mul_ne_zero (by decide) hx
  · have hAz : (A : ZMod 7) ≠ 0 := by
      rcases hA with h | h <;> rw [h] <;> decide
    have hEq := congrArg (fun k : ℤ => (k : ZMod 7)) heZ
    push_cast at hEq
    rw [show (7 : ZMod 7) = 0 by decide, zero_pow hn.ne'] at hEq
    have htrace : ((2 * z.re + 0 * z.im : ℤ) : ZMod 7) = 4 * (A : ZMod 7) * (x : ZMod 7) ^ 2 := by
      change ((2 * ((A : ℤ) * x ^ 2 - c) + 0 * (2 * x) : ℤ) : ZMod 7) = _
      push_cast
      linear_combination 2 * hEq
    rw [htrace]
    exact mul_ne_zero (mul_ne_zero (by decide) hAz) (pow_ne_zero _ hx)

lemma encoded_two {A c : ℕ} (hA : A = 1 ∨ A = 7) (hc : 0 < c) :
    ∃ B : ℕ, ∀ n y : ℕ, 0 < n → 2 ≤ y → 2 ^ (n + 2) = A * (7 ^ y) ^ 2 + c → n ≤ B := by
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  by_cases hex : ∃ n y : ℕ, 0 < n ∧ 2 ^ (n + 2) = A * (7 ^ y) ^ 2 + c
  · let D : ℤ := (A : ℤ) * (c : ℤ)
    have hD : (8 : ℤ) ∣ D + 1 := by
      obtain ⟨n, y, hn, he⟩ := hex
      have h2 : (2 : ZMod 8) ^ (n + 2) = 0 := by
        rw [show n + 2 = 3 + (n - 1) by omega, pow_add,
          show (2 : ZMod 8) ^ 3 = 0 by decide, zero_mul]
      have h7 : ((7 : ZMod 8) ^ y) ^ 2 = 1 := by
        rw [← pow_mul, Nat.mul_comm y, pow_mul, show (7 : ZMod 8) ^ 2 = 1 by decide, one_pow]
      have hA2 : (A : ZMod 8) ^ 2 = 1 := by
        rcases hA with h | h <;> rw [h] <;> decide
      have hmod := congrArg (fun k : ℕ => (k : ZMod 8)) he
      push_cast at hmod
      rw [h2, h7, mul_one] at hmod
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (D + 1) 8).mp
      dsimp [D]
      push_cast
      linear_combination (A : ZMod 8) * hmod.symm - hA2
    obtain ⟨e, he⟩ := hD
    let d : ℤ := 2 * e
    have hde : 4 * d - 1 = D := by dsimp [d]; omega
    have hd : 4 ≤ 4 * d - (1 : ℤ) ^ 2 := by
      have hApos : 0 < (A : ℤ) := by omega
      have hcpos : 0 < (c : ℤ) := by exact_mod_cast hc
      have hpos : 0 < D := mul_pos hApos hcpos
      rw [one_pow, hde]
      omega
    apply bound_encoded (p := 2) (q := 7) (A := A) (c := c) (offset := 2) (by decide) hd
    intro n y _ _ hnumeq
    -- For powers of 2 use ω = (1 + sqrt (-D)) / 2 and divide the square by four.
    let x : ℤ := (7 : ℤ) ^ y
    let M : ℤ := (A : ℤ) * x ^ 2
    let X : ℤ := M - 2 * (2 : ℤ) ^ n
    let a : ℤ := (X - x) / 2
    let z : Quad d 1 := ⟨a, x⟩
    have hAodd : (A : ZMod 2) = 1 := by
      rcases hA with h | h <;> rw [h] <;> decide
    have hxodd : (x : ZMod 2) = 1 := by simp [x, show (7 : ZMod 2) = 1 by decide]
    have hXmath : (2 : ℤ) ^ (n + 2) = M + (c : ℤ) := by
      dsimp [M, x]
      exact_mod_cast hnumeq
    have hsum : 4 * (2 : ℤ) ^ n = M + (c : ℤ) := by
      rw [pow_add] at hXmath
      norm_num at hXmath
      linarith
    have hdvd : (2 : ℤ) ∣ X - x := by
      apply (ZMod.intCast_zmod_eq_zero_iff_dvd (X - x) 2).mp
      dsimp [X, M]
      push_cast
      simp [show (2 : ZMod 2) = 0 by decide, hxodd, hAodd]
    have hXa : 2 * a + x = X := by
      dsimp [a]
      have hv := Int.ediv_mul_cancel hdvd
      omega
    refine ⟨z, ?_, dvd_refl _, ?_, ?_⟩
    · have hN : 4 * z.norm = (2 * (2 : ℤ) ^ n) ^ 2 := by
        calc
          _ = X ^ 2 + D * x ^ 2 := by
            rw [norm_discriminant]
            change (2 * a + 1 * x) ^ 2 + (4 * d - 1 ^ 2) * x ^ 2 = _
            rw [one_mul, one_pow, hXa, hde]
          _ = _ := by
            have hcEq : (c : ℤ) = 4 * (2 : ℤ) ^ n - M := by linarith
            rw [show D * x ^ 2 = M * (c : ℤ) by dsimp [D, M]; ring, hcEq]
            dsimp [X]
            ring
      rw [Nat.mul_comm 2 n, pow_mul]
      rw [mul_pow] at hN
      exact mul_left_cancel₀ (show (4 : ℤ) ≠ 0 by decide) (by simpa using hN)
    · change (x : ZMod 2) ≠ 0
      rw [hxodd]
      decide
    · change ((2 * a + 1 * x : ℤ) : ZMod 2) ≠ 0
      push_cast
      simp [show (2 : ZMod 2) = 0 by decide, hxodd]
  · exact ⟨0, fun n y hn _ h => (hex ⟨n, y, hn, h⟩).elim⟩

lemma bound_powers_in_parity {p q : ℕ}
    (hpq : (p = 7 ∧ q = 2) ∨ (p = 2 ∧ q = 7)) {c : ℕ} (hc : 0 < c)
    (r : ℕ) (hr : r ≤ 1) :
    ∃ B : ℕ, ∀ n y : ℕ, p ^ n = q ^ r * (q ^ y) ^ 2 + c → p ^ n ≤ B := by
  have hbig : ∃ N : ℕ, ∀ n y : ℕ, 3 ≤ n → 2 ≤ y →
      p ^ n = q ^ r * (q ^ y) ^ 2 + c → n ≤ N := by
    rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hA : 2 ^ r = 1 ∨ 2 ^ r = 2 := by interval_cases r <;> decide
      obtain ⟨N, hN⟩ := encoded_seven hA hc
      exact ⟨N, fun n y hn hy he => hN n y (by omega) hy he⟩
    · have hA : 7 ^ r = 1 ∨ 7 ^ r = 7 := by interval_cases r <;> decide
      obtain ⟨N, hN⟩ := encoded_two hA hc
      refine ⟨N + 2, fun n y hn hy he => ?_⟩
      have hs : n - 2 + 2 = n := by omega
      have hb := hN (n - 2) y (by omega) hy (by rwa [hs])
      omega
  obtain ⟨N, hN⟩ := hbig
  have hp : 0 < p := by rcases hpq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> decide
  have hq : 0 < q := by rcases hpq with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
  refine ⟨max (p ^ N) (max (p ^ 2) (q ^ r * (q ^ 1) ^ 2 + c)), ?_⟩
  intro n y he
  by_cases hn : 3 ≤ n
  · by_cases hy : 2 ≤ y
    · exact (Nat.pow_le_pow_right hp (hN n y hn hy he)).trans (le_max_left _ _)
    · rw [he]
      have hyl := Nat.pow_le_pow_right hq (show y ≤ 1 by omega)
      exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hyl 2)) _).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · exact (Nat.pow_le_pow_right hp (show n ≤ 2 by omega)).trans
      ((le_max_left _ _).trans (le_max_right _ _))

lemma bound_pure_powers {p q : ℕ} (hpq : (p = 7 ∧ q = 2) ∨ (p = 2 ∧ q = 7))
    {c : ℕ} (hc : 0 < c) :
    ∃ B : ℕ, ∀ n k : ℕ, p ^ n = q ^ k + c → p ^ n ≤ B := by
  obtain ⟨B₀, h₀⟩ := bound_powers_in_parity hpq hc 0 (by decide)
  obtain ⟨B₁, h₁⟩ := bound_powers_in_parity hpq hc 1 (by decide)
  refine ⟨max B₀ B₁, ?_⟩
  intro n k he
  let y := k / 2
  let r := k % 2
  have hk : k = r + y * 2 := by dsimp [r, y]; omega
  have hpow : q ^ k = q ^ r * (q ^ y) ^ 2 := by rw [← pow_mul, ← pow_add, ← hk]
  rw [hpow] at he
  have hr : r = 0 ∨ r = 1 := by dsimp [r]; omega
  rcases hr with hr | hr
  · rw [hr] at he
    exact (h₀ n y he).trans (le_max_left _ _)
  · rw [hr] at he
    exact (h₁ n y he).trans (le_max_right _ _)

lemma bound_pure_gaps (K : ℕ) {p q : ℕ} (hpq : (p = 7 ∧ q = 2) ∨ (p = 2 ∧ q = 7)) :
    ∃ B : ℕ, ∀ n k : ℕ, q ^ k < p ^ n → p ^ n - q ^ k ≤ K → p ^ n ≤ B := by
  classical
  have h (c : ℕ) : ∃ B : ℕ, ∀ n k : ℕ, 0 < c → p ^ n = q ^ k + c → p ^ n ≤ B := by
    by_cases hc : 0 < c
    · obtain ⟨B, hB⟩ := bound_pure_powers hpq hc
      exact ⟨B, fun n k _ he => hB n k he⟩
    · exact ⟨0, fun _ _ hc' _ => (hc hc').elim⟩
  choose bound hb using h
  refine ⟨(Finset.range (K + 1)).sup bound, ?_⟩
  intro n k hlt hgap
  let c := p ^ n - q ^ k
  have hc : 0 < c := Nat.sub_pos_of_lt hlt
  have hsum : p ^ n = q ^ k + c := by dsimp [c]; omega
  have hmem : c ∈ Finset.range (K + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hgap)
  exact (hb c n k hc hsum).trans (Finset.le_sup (f := bound) hmem)

lemma bound_small_gaps (K : ℕ) :
    ∃ B : ℕ, ∀ u v : ℕ, OMA.S_oeis_a165742.IsForm u → OMA.S_oeis_a165742.IsForm v →
      u < v → v - u ≤ K → u ≤ B := by
  obtain ⟨boundTwo, hTwo⟩ := bound_pure_gaps K (p := 2) (q := 7) (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨boundSeven, hSeven⟩ := bound_pure_gaps K (p := 7) (q := 2) (Or.inl ⟨rfl, rfl⟩)
  let M := max (K + 1) (max boundTwo boundSeven)
  refine ⟨K * M, ?_⟩
  rintro u v ⟨i, j, rfl⟩ ⟨k, l, rfl⟩ hlt hgap
  -- Remove the common powers. Each remaining prime can occur on only one side.
  let m := min i k
  let n := min j l
  let g : ℕ := 2 ^ m * 7 ^ n
  let u' : ℕ := 2 ^ (i - m) * 7 ^ (j - n)
  let v' : ℕ := 2 ^ (k - m) * 7 ^ (l - n)
  have hg : 0 < g := by dsimp [g]; positivity
  have hfactor (a b : ℕ) (ha : m ≤ a) (hb : n ≤ b) :
      2 ^ a * 7 ^ b = g * (2 ^ (a - m) * 7 ^ (b - n)) := by
    dsimp [g]
    calc
      2 ^ a * 7 ^ b = (2 ^ m * 2 ^ (a - m)) * (7 ^ n * 7 ^ (b - n)) := by
        rw [← pow_add, ← pow_add, Nat.add_sub_of_le ha, Nat.add_sub_of_le hb]
      _ = _ := by ring
  have hu : 2 ^ i * 7 ^ j = g * u' := hfactor i j (min_le_left ..) (min_le_left ..)
  have hv : 2 ^ k * 7 ^ l = g * v' := hfactor k l (min_le_right ..) (min_le_right ..)
  rw [hu, hv] at hlt hgap
  have hlt' : u' < v' := Nat.lt_of_mul_lt_mul_left hlt
  rw [← Nat.mul_sub_left_distrib] at hgap
  have hp : 0 < v' - u' := Nat.sub_pos_of_lt hlt'
  have hgK : g ≤ K := by
    exact (Nat.le_of_dvd (Nat.mul_pos hg hp) (dvd_mul_right g (v' - u'))).trans hgap
  have hres : v' - u' ≤ K := by
    exact (Nat.le_of_dvd (Nat.mul_pos hg hp) (dvd_mul_left (v' - u') g)).trans hgap
  have hi : i - m = 0 ∨ k - m = 0 := by
    rcases le_total i k with h | h
    · simp [m, min_eq_left h]
    · simp [m, min_eq_right h]
  have hj : j - n = 0 ∨ l - n = 0 := by
    rcases le_total j l with h | h
    · simp [n, min_eq_left h]
    · simp [n, min_eq_right h]
  have hb : v' ≤ M := by
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · have h : u' = 1 := by simp [u', hi, hj]
      exact (show v' ≤ K + 1 by omega).trans (le_max_left ..)
    · have h : u' = 7 ^ (j - n) := by simp [u', hi]
      have h' : v' = 2 ^ (k - m) := by simp [v', hj]
      rw [h, h'] at hlt' hres
      rw [h']
      exact (hTwo (k - m) (j - n) hlt' hres).trans
        ((le_max_left _ _).trans (le_max_right ..))
    · have h : u' = 2 ^ (i - m) := by simp [u', hj]
      have h' : v' = 7 ^ (l - n) := by simp [v', hi]
      rw [h, h'] at hlt' hres
      rw [h']
      exact (hSeven (l - n) (i - m) hlt' hres).trans
        ((le_max_right _ _).trans (le_max_right ..))
    · rw [show v' = 1 by simp [v', hi, hj]]
      exact (show 1 ≤ K + 1 by omega).trans (le_max_left ..)
  rw [hu]
  exact hlt.le.trans (Nat.mul_le_mul hgK hb)

end A165742

theorem OMA.solution : type_of% @OMA.S_oeis_a165742.main := by
  open Filter OMA.S_oeis_a165742 in
  have hpow : Set.range (fun i : ℕ => 2 ^ i) ⊆ Set.ofPred IsForm := by
    rintro _ ⟨i, rfl⟩
    exact ⟨i, 0, by simp⟩
  have hinf : (Set.ofPred IsForm).Infinite :=
    (Set.infinite_range_of_injective (Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)))).mono hpow
  refine Filter.tendsto_atTop_atTop.mpr ?_
  intro K
  obtain ⟨B, hB⟩ := A165742.bound_small_gaps K
  refine ⟨B + 2, fun n hn => ?_⟩
  let k := n - 1
  have hkn : k + 1 = n := by dsimp [k]; omega
  have hb₁ : b n = Nat.nth IsForm k := rfl
  have hb₂ : b (n + 1) = Nat.nth IsForm (k + 1) := by
    simp [b, hkn]
  have hlt : b n < b (n + 1) := by
    rw [hb₁, hb₂]
    exact Nat.nth_strictMono hinf (Nat.lt_succ_self k)
  have hu : IsForm (b n) := by rw [hb₁]; exact Nat.nth_mem_of_infinite hinf k
  have hv : IsForm (b (n + 1)) := by rw [hb₂]; exact Nat.nth_mem_of_infinite hinf (k + 1)
  have hgen : k ≤ b n := by
    rw [hb₁]
    exact Nat.le_nth (fun h => (hinf h).elim)
  have hlarge : B < b n := by omega
  change K ≤ b (n + 1) - b n
  by_contra! h
  exact hlarge.not_ge (hB _ _ hu hv hlt h.le)
