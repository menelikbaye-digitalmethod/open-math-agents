import OMAStatements.S_oeis_a192993

/-!
# A bounded third cut after a pair of the same parity

Three suffix widths contain a same-parity pair d < e = d+2k. The two prefix
roots then differ from a decimal rescaling by a positive t. Their equations
give a finite range for t and the longer cut's prefix root for each k. Every
third cut has width below e+2k. The comparison of norms excludes prime N and
twice odd primes; the suffix must also be a square residue modulo 1000.

H1 isolates the binary quadratic form argument. H2 tests the quotient and
remainder at the bounded third position. Bounds on the prefix parameters
and the third position apply at all decimal lengths.
-/

namespace OMA.R_oeis_a192993_R2

open OMA.S_oeis_a192993

/-- Two distinct representations in this sector of the same quadratic form
exclude prime norms and norms equal to twice an odd prime. -/
def H1 : Prop := ∀ N D u v x y : ℕ,
  1 ≤ D → 0 < u → 0 < v → 0 < x → 0 < y → x < y →
  x^2+D*u^2=N → y^2+D*v^2=N → x^2<D*u^2 → y^2<D*v^2 →
  ¬ N.Prime ∧ ∀ p : ℕ, p.Prime → p ≠ 2 → N ≠ 2*p

/-- After choosing a pair whose suffix lengths have the same parity, the third
cut is confined to the displayed interval. The two prefix parameters B and t
also lie in finite ranges for each k. -/
def H2 : Prop := ∀ b c B k t j : ℕ,
  let d := (Nat.digits 10 (b^2)).length
  let e := (Nat.digits 10 (c^2)).length
  let N := c^2 + 10^e * B^2
  0<b → b<c → 0<B → 0<k → 0<t → e=d+2*k →
  c^2=b^2+10^d*t*(2*10^k*B+t) →
  t*(2*10^k*B+t)<10^(2*k) → 2*B<10^k →
  ¬N.Prime → (∀ p : ℕ, p.Prime → p ≠ 2 → N ≠ 2*p) →
  (∃ r : ℕ, N ≡ r^2 [MOD 1000]) →
  0<j → j<e+2*k → j≠d → j≠e →
  0<N/10^j → (Nat.digits 10 (N%10^j)).length=j →
  ¬(IsSquare (N%10^j) ∧ IsSquare (N/10^j))

/-- For two suffix squares of the same integer, the ordered roots force strictly ordered widths. -/
theorem width_lt {x y A B d e : ℕ} (hxy : x < y) (hyfit : y^2 < 10^e)
    (hN : x^2 + 10^d*A^2 = y^2 + 10^e*B^2) : d < e := by
  have hs : x^2 < y^2 := Nat.pow_lt_pow_left hxy (by decide)
  by_contra! he
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le he
  rw [pow_add, Nat.mul_assoc] at hN
  have hm := congrArg (fun n : ℕ => n % 10^e) hN
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hs.trans hyfit),
    Nat.mod_eq_of_lt hyfit] at hm
  omega

/-- Two cuts of equal width parity determine positive integer gaps in the width and prefix root. -/
theorem same_parity_gap {x y A B d e : ℕ} (hxy : x < y) (hyfit : y^2 < 10^e)
    (hpar : d % 2 = e % 2) (hN : x^2 + 10^d*A^2 = y^2 + 10^e*B^2) :
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ e = d + 2*k ∧ A = 10^k*B + t ∧
      y^2 = x^2 + 10^d*t*(2*10^k*B+t) ∧ t*(2*10^k*B+t) < 10^(2*k) ∧ 2*B < 10^k := by
  have hwidth := width_lt hxy hyfit hN
  let k := e/2 - d/2
  have hk : 0 < k := by dsimp [k]; omega
  have he : e = d + 2*k := by dsimp [k]; omega
  have power : 10^e*B^2 = 10^d*(10^k*B)^2 := by
    rw [he, pow_add, two_mul, pow_add]
    ring
  rw [power] at hN
  have hs : x^2 < y^2 := Nat.pow_lt_pow_left hxy (by decide)
  have smaller : (10^k*B)^2 < A^2 :=
    Nat.lt_of_mul_lt_mul_left (by omega : 10^d*(10^k*B)^2 < 10^d*A^2)
  have hroot : 10^k*B < A := by
    by_contra! h
    exact (not_le_of_gt smaller) (Nat.pow_le_pow_left h 2)
  let t := A - 10^k*B
  have ht : 0 < t := Nat.sub_pos_of_lt hroot
  have hA : A = 10^k*B + t := by dsimp [t]; omega
  have expand : x^2 + 10^d * (10^k*B + t)^2 =
      (x^2 + 10^d*t*(2*10^k*B+t)) + 10^d*(10^k*B)^2 := by ring
  rw [hA, expand] at hN
  have square : y^2 = x^2 + 10^d*t*(2*10^k*B+t) := (Nat.add_right_cancel hN).symm
  have hsmall : t*(2*10^k*B+t) < 10^(2*k) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10^d)
    calc
      10^d*(t*(2*10^k*B+t)) ≤ y^2 := by rw [square, ← Nat.mul_assoc]; omega
      _ < 10^e := hyfit
      _ = 10^d*10^(2*k) := by rw [he, pow_add]
  have hB : 2*B < 10^k := by
    apply Nat.lt_of_mul_lt_mul_left (a := 10^k)
    calc
      10^k*(2*B) ≤ 2*10^k*B+t := by rw [show 10^k*(2*B) = 2*10^k*B by ring]; omega
      _ ≤ t*(2*10^k*B+t) := Nat.le_mul_of_pos_left _ ht
      _ < 10^(2*k) := hsmall
      _ = 10^k*10^k := by rw [two_mul, pow_add]
  exact ⟨k, t, hk, ht, he, hA, square, hsmall, hB⟩

/-- The gap formula for the canonical decimal widths of two cuts of N. -/
theorem canonical_gap {N x y A B : ℕ} (hxy : x < y)
    (hpar : (Nat.digits 10 (x^2)).length % 2 = (Nat.digits 10 (y^2)).length % 2)
    (hx : N = x^2 + 10^(Nat.digits 10 (x^2)).length * A^2)
    (hy : N = y^2 + 10^(Nat.digits 10 (y^2)).length * B^2) :
    let d := (Nat.digits 10 (x^2)).length
    let e := (Nat.digits 10 (y^2)).length
    ∃ k t : ℕ, 0 < k ∧ 0 < t ∧ e = d + 2*k ∧ A = 10^k*B + t ∧
      y^2 = x^2 + 10^d*t*(2*10^k*B+t) ∧ t*(2*10^k*B+t) < 10^(2*k) ∧ 2*B < 10^k :=
  same_parity_gap hxy (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) hpar (hx.symm.trans hy)

/-- Moving to a larger suffix root reduces the square prefix by more than the
power of ten accounted for by the width change. -/
theorem later_prefix_lt {y z B C e f : ℕ} (hyz : y < z) (hzfit : z^2 < 10^f)
    (hN : y^2 + 10^e*B^2 = z^2 + 10^f*C^2) : 10^(f-e)*C^2 < B^2 := by
  have hef := width_lt hyz hzfit hN
  have scale : (10 : ℕ)^f = 10^e * 10^(f-e) := by
    rw [← pow_add]
    exact congrArg (fun n : ℕ => 10^n) (by omega)
  rw [scale, Nat.mul_assoc] at hN
  have hs : y^2 < z^2 := Nat.pow_lt_pow_left hyz (by decide)
  exact Nat.lt_of_mul_lt_mul_left (by omega : 10^e*(10^(f-e)*C^2) < 10^e*B^2)

/-- The first equal-parity gap bounds the next gap, retaining the factor from the final prefix. -/
theorem weighted_gap {x y z A B C d e f : ℕ} (hxy : x < y) (hyz : y < z)
    (hyfit : y^2 < 10^e) (hzfit : z^2 < 10^f) (hpar : d%2 = e%2)
    (hxyN : x^2 + 10^d*A^2 = y^2 + 10^e*B^2)
    (hyzN : y^2 + 10^e*B^2 = z^2 + 10^f*C^2) : 4*(10^(f-e)*C^2) < 10^(e-d) := by
  obtain ⟨k, _, _, _, he, _, _, _, hB⟩ := same_parity_gap hxy hyfit hpar hxyN
  calc
    4*(10^(f-e)*C^2) < 4*B^2 := Nat.mul_lt_mul_of_pos_left (later_prefix_lt hyz hzfit hyzN) (by decide)
    _ = (2*B)^2 := by ring
    _ < (10^k)^2 := Nat.pow_lt_pow_left hB (by decide)
    _ = 10^(e-d) := by rw [show e-d = 2*k by omega, two_mul, pow_add, pow_two]

/-- Three increasing cuts have a strictly smaller second width gap when the first two
widths agree modulo two and the last prefix is positive. -/
theorem descending_gap {x y z A B C d e f : ℕ} (hxy : x < y) (hyz : y < z)
    (hyfit : y^2 < 10^e) (hzfit : z^2 < 10^f) (hpar : d%2 = e%2) (hC : 0 < C)
    (hxyN : x^2 + 10^d*A^2 = y^2 + 10^e*B^2)
    (hyzN : y^2 + 10^e*B^2 = z^2 + 10^f*C^2) : f-e < e-d := by
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp
  calc
    10^(f-e) ≤ 10^(f-e)*C^2 := Nat.le_mul_of_pos_right _ (Nat.pow_pos hC)
    _ ≤ 4*(10^(f-e)*C^2) := Nat.le_mul_of_pos_left _ (by decide)
    _ < 10^(e-d) := weighted_gap hxy hyz hyfit hzfit hpar hxyN hyzN

private theorem normalize_cut {N s : ℕ}
    (h : ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = N) :
    ∃ u : ℕ, 0 < u ∧
      s ^ 2 + 10 ^ ((Nat.digits 10 (s ^ 2)).length % 2) * u ^ 2 = N ∧
      s ^ 2 < 10 ^ ((Nat.digits 10 (s ^ 2)).length % 2) * u ^ 2 := by
  obtain ⟨a, ha, hN⟩ := h
  let k := (Nat.digits 10 (s ^ 2)).length
  have split : (10 : ℕ) ^ k = 10 ^ (k % 2) * (10 ^ (k / 2)) ^ 2 := calc
    (10 : ℕ) ^ k = 10 ^ (k % 2 + (k / 2) * 2) := congrArg (fun j : ℕ => 10 ^ j) (by omega)
    _ = _ := by rw [pow_add, pow_mul]
  have square : a ^ 2 * 10 ^ k = 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2 := by
    rw [split, mul_pow]
    exact mul_left_comm _ _ _
  have shorter : s ^ 2 < 10 ^ k := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
  have bound : 10 ^ k ≤ a ^ 2 * 10 ^ k := calc
    10 ^ k = 1 * 10 ^ k := (one_mul _).symm
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt (show 0 < a ^ 2 by positivity))
  refine ⟨a * 10 ^ (k / 2), by positivity, ?_, ?_⟩
  · change s ^ 2 + 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2 = N
    rw [← square, add_comm]
    exact hN
  · change s ^ 2 < 10 ^ (k % 2) * (a * 10 ^ (k / 2)) ^ 2
    rw [← square]
    exact shorter.trans_le bound

/-- Two of three decimal suffixes give ordered representations by the same quadratic form. -/
theorem three_to_pair {N x y z : ℕ}
    (hx : 0 < x ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (x ^ 2)).length + x ^ 2 = N)
    (hy : 0 < y ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (y ^ 2)).length + y ^ 2 = N)
    (hz : 0 < z ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (z ^ 2)).length + z ^ 2 = N)
    (hxy : x < y) (hyz : y < z) :
    ∃ D u v b c : ℕ, 1 ≤ D ∧ 0 < u ∧ 0 < v ∧ 0 < b ∧ 0 < c ∧ b < c ∧
      b ^ 2 + D * u ^ 2 = N ∧ c ^ 2 + D * v ^ 2 = N ∧ b ^ 2 < D * u ^ 2 ∧ c ^ 2 < D * v ^ 2 := by
  let good (s : ℕ) :=
    0 < s ∧ ∃ a : ℕ, 0 < a ∧ a ^ 2 * 10 ^ (Nat.digits 10 (s ^ 2)).length + s ^ 2 = N
  let len (s : ℕ) := (Nat.digits 10 (s ^ 2)).length
  have pair : ∃ b c : ℕ, good b ∧ good c ∧ b < c ∧ len b % 2 = len c % 2 := by
    by_cases he : len x % 2 = len y % 2
    · exact ⟨x, y, hx, hy, hxy, he⟩
    by_cases hf : len x % 2 = len z % 2
    · exact ⟨x, z, hx, hz, hxy.trans hyz, hf⟩
    exact ⟨y, z, hy, hz, hyz, by omega⟩
  obtain ⟨b, c, hb, hc, hbc, parity⟩ := pair
  obtain ⟨u, hu, hbN, hblt⟩ := normalize_cut hb.2
  obtain ⟨v, hv, hcN, hclt⟩ := normalize_cut hc.2
  change (Nat.digits 10 (b ^ 2)).length % 2 = (Nat.digits 10 (c ^ 2)).length % 2 at parity
  rw [← parity] at hcN hclt
  exact ⟨10 ^ (len b % 2), u, v, b, c, Nat.succ_le_of_lt (by positivity),
    hu, hv, hb.1, hc.1, hbc, hbN, hcN, hblt, hclt⟩

/-- Failure of a square-residue test at width k bounds the total number of cuts. -/
theorem ways_le_of_no_square_residue {N k : ℕ}
    (hr : ∀ s : ℕ, ¬ N ≡ s^2 [MOD 10^k]) : ways N ≤ k - 1 := by
  let cuts : Set (ℕ × ℕ) := {p | 0 < p.1 ∧ 0 < p.2 ∧
    p.1^2 * 10^(Nat.digits 10 (p.2^2)).length + p.2^2 = N}
  let width (p : ℕ × ℕ) := (Nat.digits 10 (p.2^2)).length
  have residue (p : ℕ × ℕ) (hp : p ∈ cuts) : N ≡ p.2^2 [MOD 10^(width p)] := by
    rw [← hp.2.2]
    exact Nat.mul_modulus_add_modEq_iff.mpr (Nat.ModEq.refl _)
  have maps : Set.MapsTo width cuts (Set.Ioo 0 k) := by
    intro p hp
    have hw : 0 < width p := by
      change 0 < (Nat.digits 10 (p.2^2)).length
      rw [Nat.length_digits 10 _ (by decide) (pow_ne_zero _ hp.2.1.ne')]
      omega
    refine ⟨hw, ?_⟩
    by_contra! h
    exact hr p.2 ((residue p hp).of_dvd (Nat.pow_dvd_pow 10 h))
  have inj : Set.InjOn width cuts := by
    rintro ⟨a,x⟩ ha ⟨b,y⟩ hb h
    have rx := residue (a,x) ha
    have ry := residue (b,y) hb
    rw [h] at rx
    have xfit : x^2 < 10^(width (b,y)) := by
      rw [← h]
      exact Nat.lt_base_pow_length_digits (by decide : 1 < 10)
    have yfit : y^2 < 10^(width (b,y)) := Nat.lt_base_pow_length_digits (by decide : 1 < 10)
    have hsq : x^2 = y^2 := by
      exact (Nat.mod_eq_of_modEq rx xfit).symm.trans (Nat.mod_eq_of_modEq ry yfit)
    have eqxy : x = y := by nlinarith
    subst y
    have e : a^2 * 10^(Nat.digits 10 (x^2)).length + x^2 =
        b^2 * 10^(Nat.digits 10 (x^2)).length + x^2 := ha.2.2.trans hb.2.2.symm
    have hsmall := Nat.eq_of_mul_eq_mul_right
      (by positivity : 0 < 10^(Nat.digits 10 (x^2)).length) (Nat.add_right_cancel e)
    exact Prod.ext (by nlinarith) rfl
  have h := Set.ncard_le_ncard_of_injOn width maps inj (Set.finite_Ioo 0 k)
  simpa [cuts, ways] using h

/-- Extract three cuts in increasing order of suffix root. The counting argument
uses the two_lt_ncard_iff approach of the first merged reduction for A192993. -/
theorem ordered_three {N : ℕ} (big : 2 < ways N) :
    ∃ x y z : ℕ,
      (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (x^2)).length+x^2=N) ∧
      (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (y^2)).length+y^2=N) ∧
      (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (z^2)).length+z^2=N) ∧
      x < y ∧ y < z := by
  unfold ways at big
  obtain ⟨⟨a,x⟩, ⟨b,y⟩, ⟨c,z⟩, ha,hb,hc,hab,hac,hbc⟩ :=
    (Set.two_lt_ncard_iff (Set.finite_of_ncard_pos (by omega))).mp big
  change 0<a ∧ 0<x ∧ a^2*10^(Nat.digits 10 (x^2)).length + x^2=N at ha
  change 0<b ∧ 0<y ∧ b^2*10^(Nat.digits 10 (y^2)).length + y^2=N at hb
  change 0<c ∧ 0<z ∧ c^2*10^(Nat.digits 10 (z^2)).length + z^2=N at hc
  have uniq (a b x : ℕ) (h : a^2*10^(Nat.digits 10 (x^2)).length+x^2 =
      b^2*10^(Nat.digits 10 (x^2)).length+x^2) : a=b := by
    have h' := Nat.eq_of_mul_eq_mul_right
      (by positivity : 0<10^(Nat.digits 10 (x^2)).length) (Nat.add_right_cancel h)
    nlinarith
  have xy : x≠y := by rintro rfl; exact hab (by rw [uniq _ _ _ (ha.2.2.trans hb.2.2.symm)])
  have xz : x≠z := by rintro rfl; exact hac (by rw [uniq _ _ _ (ha.2.2.trans hc.2.2.symm)])
  have yz : y≠z := by rintro rfl; exact hbc (by rw [uniq _ _ _ (hb.2.2.trans hc.2.2.symm)])
  have sx : (0<x ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (x^2)).length+x^2=N) :=
    ⟨ha.2.1,a,ha.1,ha.2.2⟩
  have sy : (0<y ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (y^2)).length+y^2=N) :=
    ⟨hb.2.1,b,hb.1,hb.2.2⟩
  have sz : (0<z ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (z^2)).length+z^2=N) :=
    ⟨hc.2.1,c,hc.1,hc.2.2⟩
  rcases lt_or_gt_of_ne xy with h|h
  · rcases lt_or_gt_of_ne yz with i|i
    · exact ⟨x,y,z,sx,sy,sz,h,i⟩
    · rcases lt_or_gt_of_ne xz with j|j
      · exact ⟨x,z,y,sx,sz,sy,j,i⟩
      · exact ⟨z,x,y,sz,sx,sy,j,h⟩
  · rcases lt_or_gt_of_ne xz with i|i
    · exact ⟨y,x,z,sy,sx,sz,h,i⟩
    · rcases lt_or_gt_of_ne yz with j|j
      · exact ⟨y,z,x,sy,sz,sx,j,i⟩
      · exact ⟨z,y,x,sz,sy,sx,j,h⟩

private theorem exclude_third (check : H2) {N b c s : ℕ}
    (hb : 0<b ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (b^2)).length+b^2=N)
    (hc : 0<c ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (c^2)).length+c^2=N)
    (hs : 0<s ∧ ∃ a : ℕ, 0<a ∧ a^2*10^(Nat.digits 10 (s^2)).length+s^2=N)
    (hbc : b<c) (hsb : s≠b) (hsc : s≠c)
    (hpar : (Nat.digits 10 (b^2)).length%2=(Nat.digits 10 (c^2)).length%2)
    (hprime : ¬N.Prime) (htwice : ∀ p : ℕ, p.Prime → p≠2 → N≠2*p)
    (hres : ∃ r : ℕ, N ≡ r^2 [MOD 1000]) : False := by
  obtain ⟨bpos,A,_,hA⟩ := hb
  obtain ⟨_,B,Bpos,hB⟩ := hc
  obtain ⟨spos,C,Cpos,hC⟩ := hs
  let d := (Nat.digits 10 (b^2)).length
  let e := (Nat.digits 10 (c^2)).length
  let j := (Nat.digits 10 (s^2)).length
  have eqb : N=b^2+10^d*A^2 := by rw [← hA]; dsimp [d]; ac_rfl
  have eqc : N=c^2+10^e*B^2 := by rw [← hB]; dsimp [e]; ac_rfl
  have eqs : N=s^2+10^j*C^2 := by rw [← hC]; dsimp [j]; ac_rfl
  obtain ⟨k,t,hk,ht,he,_,hgap,hsmall,hprefix⟩ :=
    canonical_gap hbc hpar eqb eqc
  change e=d+2*k at he
  have fit (x : ℕ) : x^2 < 10^(Nat.digits 10 (x^2)).length :=
    Nat.lt_base_pow_length_digits (by decide : 1<10)
  have js : ∀ {a r U V : ℕ}, a≠r →
      (N=a^2+10^(Nat.digits 10 (a^2)).length*U^2) →
      (N=r^2+10^(Nat.digits 10 (r^2)).length*V^2) →
      (Nat.digits 10 (a^2)).length ≠ (Nat.digits 10 (r^2)).length := by
    intro a r U V hne ha hr
    rcases lt_or_gt_of_ne hne with h|h
    · exact (width_lt h (fit r) (ha.symm.trans hr)).ne
    · exact (width_lt h (fit a) (hr.symm.trans ha)).ne'
  have jpos : 0<j := by
    dsimp [j]
    rw [Nat.length_digits 10 _ (by decide) (pow_ne_zero _ spos.ne')]
    omega
  have jbound : j<e+2*k := by
    rcases lt_or_gt_of_ne hsc with h|h
    · have h' : j<e := width_lt h (fit c) (eqs.symm.trans eqc)
      omega
    · have h' : j-e < e-d := descending_gap hbc h (fit c) (fit s)
          hpar Cpos (eqb.symm.trans eqc) (eqc.symm.trans eqs)
      omega
  have cutmod : N % 10^j = s^2 := by
    apply Nat.mod_eq_of_modEq _ (fit s)
    rw [eqs]
    exact Nat.modEq_add_modulus_mul_iff.mpr (Nat.ModEq.refl _) |>.symm
  have cutdiv : N / 10^j = C^2 := by
    rw [eqs, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt (fit s), zero_add]
  have h := check b c B k t j bpos hbc Bpos hk ht he hgap hsmall hprefix
  rw [← eqc] at h
  apply h hprime htwice hres jpos jbound (js hsb eqs eqb) (js hsc eqs eqc)
  · rw [cutdiv]; positivity
  · rw [cutmod]
  · rw [cutdiv, cutmod]
    exact ⟨⟨s,pow_two _⟩, ⟨C,pow_two _⟩⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a192993.main := by
  intro norm check
  have bound (N : ℕ) : ways N ≤ 2 := by
    by_contra! big
    obtain ⟨x,y,z,sx,sy,sz,hxy,hyz⟩ := ordered_three big
    obtain ⟨D,u,v,b,c,hD,hu,hv,hb,hc,hbc,e1,e2,s1,s2⟩ :=
      three_to_pair sx sy sz hxy hyz
    obtain ⟨hprime,htwice⟩ := norm N D u v b c hD hu hv hb hc hbc e1 e2 s1 s2
    have hres : ∃ r : ℕ, N ≡ r^2 [MOD 1000] := by
      by_contra! hn
      exact big.not_ge (ways_le_of_no_square_residue (k:=3) hn)
    let L (s : ℕ) := (Nat.digits 10 (s^2)).length
    by_cases h : L x % 2 = L y % 2
    · exact exclude_third check sx sy sz hxy (hxy.trans hyz).ne' hyz.ne' h hprime htwice hres
    by_cases h' : L x % 2 = L z % 2
    · exact exclude_third check sx sz sy (hxy.trans hyz) hxy.ne' hyz.ne h' hprime htwice hres
    exact exclude_third check sy sz sx hyz hxy.ne (hxy.trans hyz).ne (by change L y%2=L z%2; omega)
      hprime htwice hres
  have predicates : (fun n => 1 < ways n) = (fun n => ways n = 2) := by
    funext n
    apply propext
    have := bound n
    omega
  intro n _
  rw [predicates]

end OMA.R_oeis_a192993_R2
