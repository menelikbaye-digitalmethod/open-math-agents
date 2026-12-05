import OMAReductions.R_OeisA232616_conjecture_2_R1

/-!
# Sun's equation at even square exponents

A partial result for the minus-sign equation in Zhi-Wei Sun's Conjecture 1.2.
Andyi955 supplied the parent reduction and JamesSlash verified the stated solutions.
When the exponent is an even square, removing the common divisor gives two
coprime factors too close together to be distinct powers with the same exponent.
-/

namespace OMA.R_OeisA232616_conjecture_2_R1_H1_R1

/-- Two positive powers with a common exponent cannot have this small a gap. -/
private theorem power_gap {a b d m : ℕ} (hd : 0 < d) (hm : 1 < m)
    (hsize : d ^ 2 ≤ a ^ m) (hgap : b ^ m = a ^ m + 2 * d) : False := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 2 := ⟨m - 2, by omega⟩
  have ha : 0 < a := by
    by_contra! h
    have hz : a = 0 := by omega
    rw [hz, zero_pow (by omega : k + 2 ≠ 0)] at hsize
    have := pow_pos hd 2
    omega
  have hab : a + 1 ≤ b := by
    by_contra! h
    have := Nat.pow_le_pow_left (show b ≤ a by omega) (k + 2)
    omega
  have hs : d ^ 2 ≤ (a ^ (k + 1)) ^ 2 := by
    rw [← pow_mul]
    exact hsize.trans (Nat.pow_le_pow_right ha (by omega))
  have hbase : d ≤ a ^ (k + 1) := by
    by_contra! h
    exact (Nat.not_lt_of_ge hs) (Nat.pow_lt_pow_left h (by decide : 2 ≠ 0))
  have hnext : a ^ (k + 2) + 2 * a ^ (k + 1) + 1 ≤ (a + 1) ^ (k + 2) := by
    calc
      _ ≤ a ^ k * (a + 1) ^ 2 := by
        simp only [pow_add, pow_one]
        nlinarith only [show 0 < a ^ k from pow_pos ha k]
      _ ≤ (a + 1) ^ k * (a + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ a) k)
      _ = _ := (pow_add _ _ _).symm
  have := Nat.pow_le_pow_left hab (k + 2)
  omega

private theorem power_factor {a b y m : ℕ} (hc : a.Coprime b) (h : a * b = y ^ m) :
    ∃ u : ℕ, a = u ^ m := by
  apply exists_eq_pow_of_mul_eq_pow _ h
  change IsUnit (a.gcd b)
  rw [hc.gcd_eq_one]
  exact isUnit_one

/-- Remove a factor coprime to both members of the pair and compare their powers. -/
private theorem close_factors {c l h d y m : ℕ} (hd : 0 < d) (hm : 1 < m)
    (hcl : c.Coprime l) (hch : c.Coprime h) (hlh : l.Coprime h)
    (hsize : d ^ 2 ≤ l) (hgap : h = l + 2 * d) :
    c * l * h ≠ y ^ m := by
  intro heq
  obtain ⟨a, ha⟩ := power_factor (hcl.symm.mul_right hlh)
    (show l * (c * h) = y ^ m by simpa only [mul_comm, mul_assoc, mul_left_comm] using heq)
  obtain ⟨b, hb⟩ := power_factor (hch.symm.mul_right hlh.symm)
    (show h * (c * l) = y ^ m by simpa only [mul_comm, mul_assoc, mul_left_comm] using heq)
  exact power_gap (a := a) (b := b) hd hm (ha ▸ hsize) (by simpa only [ha, hb] using hgap)

/-- Sun's minus-sign equation has no solution at exponent four, for any base or
right-hand exponent greater than one. -/
theorem exponent_four (x y m : ℕ) (hx : 1 < x) (hm : 1 < m) :
    x ^ 4 - 4 ≠ y ^ m := by
  let j := (x - 2) / 2
  have hxpar : x = 2 * j + 2 ∨ x = 2 * j + 3 := by dsimp [j]; omega
  rcases hxpar with hx' | hx'
  · let l := 2 * j ^ 2 + 4 * j + 1
    have hl : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨j ^ 2 + 2 * j, by dsimp [l]; ring⟩
    have hr : (l + 2).Coprime 2 := Nat.coprime_add_self_left.mpr hl
    have hf : x ^ 4 = 4 * l * (l + 2) + 4 := by rw [hx']; dsimp [l]; ring
    rw [hf, Nat.add_sub_cancel]
    apply close_factors (d := 1) (by decide) hm _ _ (Nat.coprime_self_add_right.mpr hl)
    · dsimp [l]
      omega
    · omega
    · exact (hl.symm.pow_left 2)
    · exact (hr.symm.pow_left 2)
  · let l := 4 * j ^ 2 + 12 * j + 7
    have hl : l.Coprime 2 := Nat.coprime_two_right.mpr ⟨2 * j ^ 2 + 6 * j + 3, by dsimp [l]; ring⟩
    have h4 : l.Coprime 4 := hl.pow_right 2
    have hf : x ^ 4 = 1 * l * (l + 4) + 4 := by rw [hx']; dsimp [l]; ring
    rw [hf, Nat.add_sub_cancel]
    apply close_factors (d := 2) (by decide) hm (Nat.coprime_one_left _) (Nat.coprime_one_left _)
      (Nat.coprime_self_add_right.mpr h4)
    · dsimp [l]
      omega
    · omega

/-- A prime in the removed divisor is still present in the large power after division. -/
private theorem prime_survives {p g a x e : ℕ} (hp : p.Prime) (hg : 0 < g)
    (hpg : p ∣ g) (hprod : g * a = x ^ e) (hsmall : g < 2 ^ e) : p ∣ a := by
  have hpx : p ∣ x := hp.dvd_of_dvd_pow (hprod ▸ dvd_mul_of_dvd_left hpg a)
  have hpower : p ^ e ∣ g * a := by rw [hprod]; exact pow_dvd_pow_of_dvd hpx e
  by_contra hpa
  have hc := (hp.coprime_iff_not_dvd.mpr hpa).pow_left e
  have hle := Nat.le_of_dvd hg (hc.dvd_of_dvd_mul_right hpower)
  have := Nat.pow_le_pow_left hp.two_le e
  omega

/-- Coprimality of the two normalized factors and of the removed divisor with each. -/
private theorem normalized_pair {g a b : ℕ} (hba : b ≤ a) (hab : a.Coprime b)
    (hpar : 2 ∣ a ∨ 2 ∣ b) (hs : ∀ p, p.Prime → p ∣ g → p ∣ a) :
    g.Coprime (a - b) ∧ g.Coprime (a + b) ∧ (a - b).Coprime (a + b) := by
  have disjoint (p : ℕ) (hp : p.Prime) (ha : p ∣ a) (hb : p ∣ b) : False :=
    Nat.not_coprime_of_dvd_of_dvd hp.one_lt ha hb hab
  have hodd : ¬ 2 ∣ a - b := by
    intro hl
    rcases hpar with ha | hb
    · exact disjoint 2 Nat.prime_two ha
        (by simpa only [Nat.sub_sub_self hba] using Nat.dvd_sub ha hl)
    · exact disjoint 2 Nat.prime_two
        (by simpa only [Nat.sub_add_cancel hba] using (dvd_add hl hb : 2 ∣ a - b + b)) hb
  refine ⟨Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_, Nat.coprime_of_dvd ?_⟩
  · intro p hp hpg hl
    have ha := hs p hp hpg
    exact disjoint p hp ha (by simpa only [Nat.sub_sub_self hba] using Nat.dvd_sub ha hl)
  · intro p hp hpg hr
    have ha := hs p hp hpg
    exact disjoint p hp ha (by simpa only [Nat.add_sub_cancel_left] using Nat.dvd_sub hr ha)
  · intro p hp hl hr
    have hg : a + b = (a - b) + 2 * b := by omega
    have htwo : p ∣ 2 * b := by
      simpa only [hg, Nat.add_sub_cancel_left] using Nat.dvd_sub hr hl
    rcases hp.dvd_mul.mp htwo with hp2 | hb
    · have : p = 2 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hp2
      exact hodd (this ▸ hl)
    · have ha : p ∣ a := by
        simpa only [Nat.sub_add_cancel hba] using (dvd_add hl hb : p ∣ a - b + b)
      exact disjoint p hp ha hb

/-- No positive even square can be the exponent on the left of Sun's minus-sign equation. -/
theorem even_square_index (x y m k : ℕ) (hx : 1 < x) (hm : 1 < m) (hk : 0 < k) :
    x ^ ((2 * k) ^ 2) - (2 * k) ^ 2 ≠ y ^ m := by
  by_cases h1 : k = 1
  · subst k
    exact exponent_four x y m hx hm
  have hk2 : 2 ≤ k := by omega
  let t := 2 * k
  let e := 2 * k ^ 2
  let u := x ^ e
  let g := u.gcd t
  let a := u / g
  let b := t / g
  have ht : 0 < t := by dsimp [t]; omega
  have het : 2 * t ≤ e := by
    dsimp [t, e]
    nlinarith only [Nat.mul_le_mul_left k hk2]
  have hlarge : t + t ^ 2 ≤ u := calc
    _ ≤ (t + 1) ^ 2 := by nlinarith
    _ ≤ (2 ^ t) ^ 2 := Nat.pow_le_pow_left Nat.lt_two_pow_self 2
    _ = 2 ^ (2 * t) := by rw [← pow_mul, Nat.mul_comm t 2]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) het
    _ ≤ u := Nat.pow_le_pow_left hx e
  have hg : 0 < g := Nat.gcd_pos_of_pos_right u ht
  have hga : g * a = u := Nat.mul_div_cancel' (Nat.gcd_dvd_left u t)
  have hgb : g * b = t := Nat.mul_div_cancel' (Nat.gcd_dvd_right u t)
  have hb : 0 < b := Nat.div_pos (Nat.gcd_le_right u ht) hg
  have hbt : b ≤ t := Nat.div_le_self t g
  have hmul : g * (b + b ^ 2) ≤ g * a := calc
    _ = t + t * b := by rw [← hgb]; ring
    _ ≤ t + t ^ 2 := by simpa only [pow_two] using Nat.add_le_add_left (Nat.mul_le_mul_left t hbt) t
    _ ≤ u := hlarge
    _ = _ := hga.symm
  have hsize := Nat.le_of_mul_le_mul_left hmul hg
  have hba : b ≤ a := by omega
  have hcop : a.Coprime b := Nat.coprime_div_gcd_div_gcd hg
  have hs (p : ℕ) (hp : p.Prime) (hpg : p ∣ g) : p ∣ a := by
    apply prime_survives hp hg hpg hga
    have hgt : g ≤ t := Nat.gcd_le_right u ht
    exact lt_of_le_of_lt (by omega : g ≤ e) Nat.lt_two_pow_self
  have hpar : 2 ∣ a ∨ 2 ∣ b := by
    have htwo : 2 ∣ g * b := hgb.symm ▸ (show 2 ∣ t from ⟨k, rfl⟩)
    exact (Nat.prime_two.dvd_mul.mp htwo).imp (hs 2 Nat.prime_two) id
  obtain ⟨hgl, hgr, hlr⟩ := normalized_pair hba hcop hpar hs
  have hfactor : u ^ 2 = g ^ 2 * (a - b) * (a + b) + t ^ 2 := by
    rw [← hga, ← hgb]
    generalize heq : a - b = l
    have hadd : l + b = a := by omega
    rw [← hadd]
    ring
  have hexp : x ^ (t ^ 2) = u ^ 2 := by
    change x ^ ((2 * k) ^ 2) = (x ^ (2 * k ^ 2)) ^ 2
    rw [← pow_mul]
    congr 1
    ring
  change x ^ (t ^ 2) - t ^ 2 ≠ y ^ m
  rw [hexp, hfactor, Nat.add_sub_cancel]
  exact close_factors hb hm (hgl.pow_left 2) (hgr.pow_left 2) hlr (by omega) (by omega)

/-- The same exclusion stated using the parity and square predicates on the original exponent. -/
theorem even_square (x y n m : ℕ) (hx : 1 < x) (hn : 1 < n) (hm : 1 < m)
    (he : Even n) (hs : IsSquare n) : x ^ n - n ≠ y ^ m := by
  obtain ⟨t, hnt⟩ := (isSquare_iff_exists_sq n).mp hs
  obtain ⟨k, htk⟩ := (Nat.even_pow.mp (hnt ▸ he)).1
  have hnk : n = (2 * k) ^ 2 := by rw [hnt, htk, two_mul]
  have hk : 0 < k := by
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hnk
    omega
  rw [hnk]
  exact even_square_index x y m k hx hm hk

/-- Classify the solutions with odd exponent. -/
def H1 : Prop :=
  ∀ x y n m : ℕ, 1 < x → 1 < y → 1 < n → 1 < m → Odd n → x ^ n - n = y ^ m →
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2)

/-- Exclude solutions with even nonsquare exponent. -/
def H2 : Prop :=
  ∀ x y n m : ℕ, 1 < x → 1 < y → 1 < n → 1 < m → Even n → ¬ IsSquare n → x ^ n - n ≠ y ^ m

theorem remaining_iff_parent : (H1 ∧ H2) ↔ OMA.R_OeisA232616_conjecture_2_R1.H1 := by
  constructor
  · rintro ⟨hodd, heven⟩ x y n m hx hy hn hm heq
    rcases Nat.even_or_odd n with he | ho
    · by_cases hs : IsSquare n
      · exact (even_square x y n m hx hn hm he hs heq).elim
      · exact (heven x y n m hx hy hn hm he hs heq).elim
    · exact hodd x y n m hx hy hn hm ho heq
  · intro h
    refine ⟨fun x y n m hx hy hn hm _ => h x y n m hx hy hn hm, ?_⟩
    intro x y n m hx hy hn hm he _ heq
    obtain ⟨j, hj⟩ := he
    rcases h x y n m hx hy hn hm heq with ⟨_, h5, _, _⟩ | ⟨_, h7, _, _⟩ <;> omega

theorem main : H1 → H2 → OMA.R_OeisA232616_conjecture_2_R1.H1 :=
  fun h1 h2 => remaining_iff_parent.mp ⟨h1, h2⟩

end OMA.R_OeisA232616_conjecture_2_R1_H1_R1
