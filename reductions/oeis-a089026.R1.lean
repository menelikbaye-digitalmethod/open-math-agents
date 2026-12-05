import OMAStatements.S_oeis_a089026

/-!
A reduction of the Eldar–Ordowski conjecture to prime cubes in reduced numerators.
The base-p prefix argument is related to Example 2 of Jianqiang Zhao,
"Examples of finite p-divisible sets of MHS" (arXiv:0806.4947).
-/
namespace OMA.R_oeis_a089026_R1

open OMA.S_oeis_a089026

private theorem sum_inverse_squares_mod_prime (p : ℕ) [Fact p.Prime] (hp : 3 < p) :
    ∑ i ∈ Finset.Icc 1 (p - 1), ((i : ZMod p)⁻¹)^2 = 0 := by
  have interval : Finset.Icc 1 (p - 1) = (Finset.range p).erase 0 := by
    ext i
    simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
    omega
  rw [interval, Finset.sum_erase _ (by simp)]
  calc
    _ = ∑ x : ZMod p, (x⁻¹)^2 := by
      apply Finset.sum_bij' (s := Finset.range p) (t := Finset.univ)
        (fun (i : ℕ) _ => (i : ZMod p)) (fun (x : ZMod p) _ => x.val)
      · simp
      · exact fun x _ => Finset.mem_range.mpr x.val_lt
      · exact fun i hi => ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
      · exact fun x _ => ZMod.natCast_zmod_val x
      · intros; rfl
    _ = ∑ x : ZMod p, x^2 := Equiv.sum_comp (Equiv.inv (ZMod p)) (fun x => x^2)
    _ = 0 := FiniteField.sum_pow_lt_card_sub_one _ _ (by rw [ZMod.card]; omega)

/-- The prime case of the Eldar–Ordowski conjecture, for every prime above three. -/
theorem prime_case (p : ℕ) (hp : p.Prime) (hlt : 3 < p) :
    a p = Nat.gcd p (wolstenholme (p - 1)) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let s := Finset.Icc 1 (p - 1)
  let D := (p - 1).factorial
  let A := ∑ i ∈ s, (D / i)^2
  let H := ∑ i ∈ s, (1 : ℚ) / (i : ℚ)^2
  have cancel (i : ℕ) (hi : i ∈ s) : D / i * i = D :=
    Nat.div_mul_cancel (Nat.dvd_factorial (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2)
  have hD : (D : ZMod p) ≠ 0 := by
    intro h
    have := hp.dvd_factorial.mp ((ZMod.natCast_eq_zero_iff D p).mp h)
    omega
  have hA : (A : ZMod p) = 0 := by
    calc
      (A : ZMod p) = ∑ i ∈ s, ((D / i : ℕ) : ZMod p)^2 := by simp [A]
      _ = ∑ i ∈ s, (D : ZMod p)^2 * ((i : ZMod p)⁻¹)^2 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hc : ((D / i : ℕ) : ZMod p) * (i : ZMod p) = D := by
          simpa only [Nat.cast_mul] using congrArg (fun m : ℕ => (m : ZMod p)) (cancel i hi)
        have hn : (i : ZMod p) ≠ 0 := by
          intro hz
          exact hD (by simpa [hz] using hc.symm)
        rw [← mul_pow, ← hc]
        simp [hn]
      _ = 0 := by rw [← Finset.mul_sum, sum_inverse_squares_mod_prime p hlt, mul_zero]
  have hclear : H * (D : ℚ)^2 = A := by
    dsimp only [H, A]
    rw [Finset.sum_mul, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hiq : (i : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Finset.mem_Icc.mp hi).1)
    have hc : ((D / i : ℕ) : ℚ) * (i : ℚ) = D := by exact_mod_cast cancel i hi
    push_cast
    field_simp [hiq]
    nlinarith only [congrArg (fun z : ℚ => z^2) hc]
  have hcross : H.num * (D : ℤ)^2 = (A : ℤ) * H.den := by
    have h : (H.num : ℚ) * (D : ℚ)^2 = (A : ℚ) * H.den := by
      rw [← Rat.mul_den_eq_num, ← hclear]
      ring
    exact_mod_cast h
  have hc : (H.num : ZMod p) * (D : ZMod p)^2 = (A : ZMod p) * H.den := by
    simpa only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] using
      congrArg (fun m : ℤ => (m : ZMod p)) hcross
  rw [hA, zero_mul] at hc
  have hn := (mul_eq_zero.mp hc).resolve_right (pow_ne_zero _ hD)
  have hd : (p : ℤ) ∣ H.num := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hn
  have hd' : p ∣ H.num.natAbs := Int.natAbs_dvd_natAbs.mpr hd
  exact (if_pos hp : a p = p).trans (Nat.gcd_eq_left hd').symm


private theorem block_and_parent :
    (∀ {p t : ℕ}, p.Prime → 3 < p → 0 < t →
      (p ∣ wolstenholme (t*p - 1) ↔ p^3 ∣ wolstenholme (t-1))) ∧
    (∀ {p : ℕ}, p.Prime → ∀ m : ℕ, p ∣ wolstenholme m → p^2 ∣ wolstenholme (m/p)) := by
  /- Rationals admitting a denominator prime to p. -/
  let localIntegers {p : ℕ} (hp : p.Prime) : AddSubgroup ℚ := {
    carrier := {x | ∃ a : ℤ, ∃ b : ℕ, ¬p ∣ b ∧ x * b = a}
    zero_mem' := ⟨0, 1, hp.not_dvd_one, by simp⟩
    add_mem' := by
      rintro x y ⟨a,b,hb,hx⟩ ⟨c,d,hd,hy⟩
      refine ⟨a*d+c*b, b*d, fun h => (hp.dvd_mul.mp h).elim hb hd, ?_⟩
      push_cast
      linear_combination (d : ℚ)*hx + (b : ℚ)*hy
    neg_mem' := by
      rintro x ⟨a,b,hb,hx⟩
      exact ⟨-a,b,hb,by simp [hx]⟩ }

  have local_div_power_iff {p e : ℕ} (hp : p.Prime) (he : e ≠ 0) (x : ℚ) :
      x / (p : ℚ)^e ∈ localIntegers hp ↔ p^e ∣ x.num.natAbs := by
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    constructor
    · rintro ⟨a,b,hb,h⟩
      have cross : x.num * (b : ℤ) = (p : ℤ)^e * (a * x.den) := by
        have hc : (x.num : ℚ) * (b : ℚ) = (p : ℚ)^e * ((a : ℚ) * x.den) := by
          rw [← Rat.mul_den_eq_num]
          field_simp [pn] at h
          linear_combination (x.den : ℚ) * h
        exact_mod_cast hc
      have dv : ((p^e : ℕ) : ℤ) ∣ x.num * (b : ℤ) := ⟨_, by simpa using cross⟩
      have hd := Int.natCast_dvd.mp dv
      exact ((hp.coprime_iff_not_dvd.mpr hb).pow_left e).dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using hd)
    · intro hd
      have hden : ¬p ∣ x.den := fun h =>
        Nat.not_coprime_of_dvd_of_dvd hp.one_lt ((dvd_pow_self p he).trans hd) h x.reduced
      obtain ⟨a, ha⟩ := Int.natCast_dvd.mpr hd
      refine ⟨a, x.den, hden, ?_⟩
      have hv := congrArg (fun z : ℤ => (z : ℚ)) ha
      push_cast at hv
      rw [← Rat.mul_den_eq_num] at hv
      field_simp [pn]
      linear_combination hv

  let term (k : ℕ) : ℚ := 1 / (k : ℚ)^2
  let prefixSum (n : ℕ) : ℚ := ∑ i ∈ Finset.range n, term i

  have split_zero {n : ℕ} (hn : 0 < n) (f : ℕ → ℚ) :
      ∑ i ∈ Finset.range n, f i = (∑ i ∈ Finset.Icc 1 (n-1), f i) + f 0 := by
    have h : Finset.Icc 1 (n-1) = (Finset.range n).erase 0 := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    rw [h, Finset.sum_erase_add _ _ (Finset.mem_range.mpr hn)]

  have prefix_num {n : ℕ} (hn : 0 < n) :
      (prefixSum n).num.natAbs = wolstenholme (n-1) := by
    simp [prefixSum, split_zero hn, term, wolstenholme]

  have term_shift {p : ℕ} (hp : p.Prime) (t j : ℕ) (hj : j ∈ Finset.Icc 1 (p-1)) :
      (term (t*p+j) - term j) / p ∈ localIntegers hp := by
    obtain ⟨hpos,hlt⟩ := Finset.mem_Icc.mp hj
    have hjp : ¬p ∣ j := Nat.not_dvd_of_pos_of_lt hpos (by omega)
    have hkp : ¬p ∣ t*p+j := fun h => hjp ((Nat.dvd_add_right (dvd_mul_left p t)).mp h)
    have hden : ¬p ∣ (t*p+j)^2 * j^2 := fun h =>
      (hp.dvd_mul.mp h).elim (fun h' => hkp (hp.dvd_of_dvd_pow h')) (fun h' => hjp (hp.dvd_of_dvd_pow h'))
    refine ⟨-(t : ℤ) * (2*j+t*p), (t*p+j)^2 * j^2, hden, ?_⟩
    have hjq : (j : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hpos
    have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hkq : (t : ℚ)*p+j ≠ 0 := by positivity
    simp only [term, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Int.cast_mul, Int.cast_neg,
      Int.cast_natCast, Int.cast_add, Int.cast_ofNat]
    field_simp
    ring

  have block_difference {p : ℕ} (hp : p.Prime) (hlt : 3 < p) (t : ℕ) :
      (prefixSum (t*p) - prefixSum t / (p : ℚ)^2) / p ∈ localIntegers hp := by
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hprime : prefixSum p / p ∈ localIntegers hp := by
      have hd := prime_case p hp hlt
      simp only [a, if_pos hp] at hd
      have hdv : p ∣ wolstenholme (p - 1) := dvd_trans (dvd_of_eq hd) (Nat.gcd_dvd_right _ _)
      simpa [prefix_num hp.pos] using
        (local_div_power_iff (e := 1) hp (by decide) (prefixSum p)).mpr (by simpa [prefix_num hp.pos] using hdv)
    induction t with
    | zero => simp [prefixSum]
    | succ t ih =>
      have hsum := (localIntegers hp).sum_mem (term_shift hp t)
      convert (localIntegers hp).add_mem ((localIntegers hp).add_mem ih hsum) hprime using 1
      dsimp only [prefixSum]
      rw [Nat.succ_mul, Finset.sum_range_add, Finset.sum_range_succ, ← Finset.sum_div,
        Finset.sum_sub_distrib, split_zero hp.pos (fun j => term (t*p+j)), split_zero hp.pos term]
      simp only [term, Nat.cast_mul, mul_pow, Nat.cast_zero, zero_pow (by decide : 2 ≠ 0),
        div_zero, add_zero, div_mul_eq_div_div]
      ring

  /- A prime dividing n = t*p detects a failure precisely at a cube divisor
  of the earlier reduced numerator. The equivalence also holds for t = 1. -/
  have prime_divides_iff_cube {p t : ℕ} (hp : p.Prime) (hlt : 3 < p) (ht : 0 < t) :
      p ∣ wolstenholme (t*p - 1) ↔ p^3 ∣ wolstenholme (t-1) := by
    have htp := Nat.mul_pos ht hp.pos
    rw [← prefix_num htp, ← prefix_num ht]
    have left := local_div_power_iff (e := 1) hp (by decide) (prefixSum (t*p))
    simp only [pow_one] at left
    rw [← left, ← local_div_power_iff hp (by decide : 3 ≠ 0)]
    have hb := block_difference hp hlt t
    constructor
    · intro h
      convert (localIntegers hp).sub_mem h hb using 1; ring
    · intro h
      convert (localIntegers hp).add_mem h hb using 1; ring


  have prefix_succ (m : ℕ) : prefixSum (m+1) = prefixSum m + term m :=
    Finset.sum_range_succ _ _

  -- Strip all multiples of p; the remaining summands have denominators prime to p.
  have strip_multiples {p : ℕ} (hp : p.Prime) (m : ℕ) :
      prefixSum (m+1) - prefixSum (m/p+1) / (p : ℚ)^2 ∈ localIntegers hp := by
    induction m with
    | zero => simp [prefixSum, term]
    | succ m ih =>
      by_cases h : p ∣ m+1
      · have hfactor : (m/p+1)*p = m+1 := by
          rw [← Nat.succ_div_of_dvd h, Nat.div_mul_cancel h]
        have hterm : term (m+1) = term (m/p+1) / (p : ℚ)^2 := by
          change 1/((m+1 : ℕ) : ℚ)^2 = _
          rw [← hfactor]
          simp [term, Nat.cast_mul, mul_pow, div_mul_eq_div_div]
        rw [Nat.succ_div_of_dvd h, prefix_succ (m+1), prefix_succ (m/p+1), hterm]
        convert ih using 1; ring
      · have hm : (m+1 : ℚ) ≠ 0 := by positivity
        have hu : term (m+1) ∈ localIntegers hp := by
          refine ⟨1,(m+1)^2, fun h' => h (hp.dvd_of_dvd_pow h'), ?_⟩
          simp [term, hm]
        rw [Nat.succ_div_of_not_dvd h, prefix_succ (m+1)]
        convert (localIntegers hp).add_mem ih hu using 1; ring

  have mul_nat_local {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : x ∈ localIntegers hp) (n : ℕ) :
      (n : ℚ)*x ∈ localIntegers hp := by simpa [nsmul_eq_mul] using (localIntegers hp).nsmul_mem hx n

  have parent_square {p : ℕ} (hp : p.Prime) (m : ℕ) (h : p ∣ wolstenholme m) :
      p^2 ∣ wolstenholme (m/p) := by
    have iff_mem (j : ℕ) : prefixSum (j+1) / (p : ℚ) ∈ localIntegers hp ↔ p ∣ wolstenholme j := by
      simpa only [pow_one, prefix_num (Nat.succ_pos j), Nat.succ_sub_one] using
        local_div_power_iff (e := 1) hp (by decide) (prefixSum (j+1))
    have pn : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hloc := mul_nat_local hp ((iff_mem m).mpr h) p
    have hdiff := (localIntegers hp).sub_mem hloc (strip_multiples hp m)
    have hs := (local_div_power_iff (e := 2) hp (by decide) (prefixSum (m/p+1))).mp
    simp only [prefix_num (Nat.succ_pos (m/p)), Nat.succ_sub_one] at hs
    apply hs
    convert hdiff using 1
    field_simp; ring
  exact ⟨prime_divides_iff_cube, parent_square⟩

private theorem small_primes {p : ℕ} (hp : p.Prime) (hp3 : p ≤ 3) (m : ℕ) (hm : 0 < m) :
    ¬ p ∣ wolstenholme m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases hs : m < p
    · have hp2 := hp.two_le
      have two : Finset.Icc 1 2 = ({1,2} : Finset ℕ) := by ext x; simp; omega
      interval_cases p <;> interval_cases m <;> norm_num [wolstenholme, two]
    · exact fun h => ih (m/p) (Nat.div_lt_self hm hp.one_lt)
        (Nat.div_pos (by omega) hp.pos) ((dvd_pow_self p (by decide : 2 ≠ 0)).trans (block_and_parent.2 hp m h))

/-- A finite sufficient test for excluding one prime at all positive indices.
Only a first digit whose numerator is divisible by p² needs its children inspected. -/
theorem no_cube_of_two_digit_check {p : ℕ} (hp : p.Prime)
    (first : ∀ r, 0 < r → r < p → ¬p^3 ∣ wolstenholme r)
    (children : ∀ r, 0 < r → r < p → p^2 ∣ wolstenholme r →
      ∀ j < p, ¬p^2 ∣ wolstenholme (r*p+j)) :
    ∀ m, 0 < m → ¬p^3 ∣ wolstenholme m := by
  have one_digit (m : ℕ) (hm : 0 < m) (hs : p^2 ∣ wolstenholme m) : m < p := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      by_contra! hle
      have hd := block_and_parent.2 hp m ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hs)
      have hr := Nat.div_pos hle hp.pos
      have hlt := ih (m/p) (Nat.div_lt_self hm hp.one_lt) hr hd
      have excluded := children (m/p) hr hlt hd (m%p) (Nat.mod_lt _ hp.pos)
      exact excluded (by simpa [Nat.div_add_mod, Nat.mul_comm] using hs)
  intro m hm hcube
  exact first m hm (one_digit m hm ((pow_dvd_pow p (by decide : 2 ≤ 3)).trans hcube)) hcube

/-- The exact conjecture on the site is equivalent to cube-freeness of
every positive-index reduced numerator. -/
theorem conjecture_iff_no_prime_cube :
    (∀ n : ℕ, 3 < n → a n = Nat.gcd n (wolstenholme (n-1))) ↔
      ∀ m : ℕ, 0 < m → ∀ p : ℕ, p.Prime → ¬ p^3 ∣ wolstenholme m := by
  constructor
  · intro hall m hm p hp hcube
    by_cases hlt : 3 < p
    · have hn : ¬ ((m+1)*p).Prime := Nat.not_prime_mul (by omega) hp.ne_one
      have hg := hall ((m+1)*p) (by nlinarith)
      rw [a, if_neg hn] at hg
      have hd := (block_and_parent.1 (t := m+1) hp hlt (by omega)).mpr (by simpa using hcube)
      exact hp.not_dvd_one (hg.symm ▸ Nat.dvd_gcd (dvd_mul_left p (m+1)) hd)
    · exact small_primes hp (by omega) m hm ((dvd_pow_self p (by decide : 3 ≠ 0)).trans hcube)
  · intro hc n hn
    by_cases hprime : n.Prime
    · exact prime_case n hprime hn
    · rw [a, if_neg hprime, eq_comm]
      by_contra hne
      obtain ⟨p, hp, hg⟩ := Nat.exists_prime_and_dvd hne
      have hpn := hg.trans (Nat.gcd_dvd_left n _)
      have hnum := hg.trans (Nat.gcd_dvd_right n _)
      by_cases hlt : 3 < p
      · obtain ⟨t, ht⟩ := hpn
        have he : n = t*p := ht.trans (Nat.mul_comm p t)
        have ht0 : t ≠ 0 := by rintro rfl; simp_all
        have ht1 : t ≠ 1 := by rintro rfl; simp_all
        rw [he] at hnum
        exact hc (t-1) (by omega) p hp ((block_and_parent.1 hp hlt (by omega)).mp hnum)
      · exact small_primes hp (by omega) (n-1) (by omega) hnum

/-- Excluding a cube for each possible first base-p digit. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ r : ℕ, 0 < r → r < p → ¬p^3 ∣ wolstenholme r

/-- Only prefixes reaching order two can produce a cube when another digit is appended. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 3 < p → ∀ r : ℕ, 0 < r → p^2 ∣ wolstenholme r →
    ∀ j : ℕ, j < p → ¬p^3 ∣ wolstenholme (r*p+j)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a089026.main := by
  intro hfirst hnext
  apply conjecture_iff_no_prime_cube.mpr
  intro m hm p hp hcube
  have hd := (dvd_pow_self p (by decide : 3 ≠ 0)).trans hcube
  by_cases hlt : 3 < p
  · by_cases hshort : m < p
    · exact hfirst p hp hlt m hm hshort hcube
    · have hr := Nat.div_pos (Nat.le_of_not_gt hshort) hp.pos
      have hchild := hnext p hp hlt (m/p) hr (block_and_parent.2 hp m hd) (m%p) (Nat.mod_lt _ hp.pos)
      exact hchild (by simpa [Nat.div_add_mod, Nat.mul_comm] using hcube)
  · exact small_primes hp (by omega) m hm hd

end OMA.R_oeis_a089026_R1
