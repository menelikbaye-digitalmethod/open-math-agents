import OMAStatements.S_oeis_a290342

/-!
# The representation criterion for x² + 2y²

The four lemmas in PrimeRepresentation are from the accepted Apache-2.0
contribution to open-math-agents, proofs/oeis-a141170.lean, PR #30755.
They give a representation of a split prime by Thue's lemma.
-/

-- Credit: @er3s56
namespace OMA.R_oeis_a290342_R2

namespace PrimeRepresentation

variable {p : ℕ} [hp : Fact p.Prime]

lemma thue (t : ℤ) : ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a - t * b := by
  have hne : NeZero p := ⟨hp.out.ne_zero⟩
  set s := Nat.sqrt p with hs
  have hs2 : s * s < p := by
    have h1 : s * s ≤ p := Nat.sqrt_le p
    rcases Nat.lt_or_ge (s * s) p with h | h
    · exact h
    · exfalso
      have he : p = s * s := le_antisymm h h1
      have hd : s ∣ p := ⟨s, he⟩
      rcases (Nat.dvd_prime hp.out).mp hd with h1' | h1'
      · rw [h1'] at he
        exact hp.out.one_lt.ne' (by omega)
      · rw [h1'] at he
        have := hp.out.two_le
        nlinarith
  let f : Fin (s + 1) × Fin (s + 1) → ZMod p :=
    fun x => (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ)
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (s + 1) × Fin (s + 1)) := by
    rw [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt p
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  refine ⟨((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ), ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ), ?_, ?_, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    apply hxy
    have h1 : (x.1 : ℕ) = (y.1 : ℕ) := by omega
    have h2 : (x.2 : ℕ) = (y.2 : ℕ) := by omega
    exact Prod.ext (Fin.ext h1) (Fin.ext h2)
  · have h1 : (x.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.1.isLt
    have h2 : (y.1 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.1.isLt
    have h3 : (((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) := by omega
      have hb : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : (x.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp x.2.isLt
    have h2 : (y.2 : ℕ) ≤ s := Nat.lt_succ_iff.mp y.2.isLt
    have h3 : (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ)) ^ 2 ≤ (s : ℤ) * s := by
      have ha : -(s : ℤ) ≤ ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) := by omega
      have hb : ((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ) ≤ (s : ℤ) := by omega
      nlinarith
    have h4 : (s : ℤ) * s < p := by exact_mod_cast hs2
    omega
  · have h1 : ((((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ) : ℤ) : ZMod p)
        = ((((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) : ℤ) : ZMod p) := hf
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h1
    have h2 : ((x.1 : ℕ) : ℤ) - ((y.1 : ℕ) : ℤ) - t * (((x.2 : ℕ) : ℤ) - ((y.2 : ℕ) : ℤ))
        = -(((y.1 : ℕ) : ℤ) - t * ((y.2 : ℕ) : ℤ) - (((x.1 : ℕ) : ℤ) - t * ((x.2 : ℕ) : ℤ))) := by
      ring
    rw [h2]
    exact (dvd_neg).mpr h1

lemma thue_form (k : ℤ) (h : ∃ t : ZMod p, t ^ 2 = ((-k : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) ∧ a ^ 2 < p ∧ b ^ 2 < p ∧ (p : ℤ) ∣ a ^ 2 + k * b ^ 2 := by
  obtain ⟨t, ht⟩ := h
  obtain ⟨tz, rfl⟩ := ZMod.intCast_surjective t
  have h1 : (p : ℤ) ∣ tz ^ 2 + k := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at ht ⊢
    rw [ht]
    ring
  obtain ⟨a, b, hne, ha, hb, hd⟩ := thue (p := p) tz
  refine ⟨a, b, hne, ha, hb, ?_⟩
  have e : a ^ 2 + k * b ^ 2 = (a - tz * b) * (a + tz * b) + b ^ 2 * (tz ^ 2 + k) := by ring
  rw [e]
  exact dvd_add (Dvd.dvd.mul_right hd _) (Dvd.dvd.mul_left h1 _)

lemma even_of_sq (a : ℤ) (h : a ^ 2 % 2 = 0) : ∃ c, a = 2 * c := by
  have h2 : a % 2 = 0 := by
    by_contra hc
    have h1 : a % 2 = 1 := by omega
    have : a ^ 2 % 2 = 1 := by simp [pow_two, Int.mul_emod, h1]
    omega
  exact ⟨a / 2, by omega⟩

lemma rep2 (h : ∃ t : ZMod p, t ^ 2 = ((-2 : ℤ) : ZMod p)) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, hne, ha, hb, k, hk⟩ := thue_form (p := p) 2 (by simpa using h)
  have hppos : (0 : ℤ) < p := by exact_mod_cast hp.out.pos
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases hne with h0 | h0
    · have := sq_nonneg b; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
    · have := sq_nonneg a; have := pow_pos (abs_pos.mpr h0) 2; rw [sq_abs] at this; linarith
  have hk1 : 0 < k := by nlinarith
  have hk3 : k < 3 := by nlinarith
  have hk12 : k = 1 ∨ k = 2 := by omega
  rcases hk12 with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · obtain ⟨c, rfl⟩ := even_of_sq a (by omega)
    exact ⟨b, c, by nlinarith⟩

end PrimeRepresentation

/-- Multiplication in the integral norm form of discriminant −8. -/
theorem norm_mul (m n : ℕ) (hm : ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2)
    (hn : ∃ c d : ℤ, (n : ℤ) = c ^ 2 + 2 * d ^ 2) :
    ∃ a b : ℤ, ((m * n : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, hab⟩ := hm
  obtain ⟨c, d, hcd⟩ := hn
  refine ⟨a * c - 2 * b * d, a * d + b * c, ?_⟩
  rw [Nat.cast_mul, hab, hcd]
  ring

theorem norm_pow (p e : ℕ) (hp : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2) :
    ∃ a b : ℤ, ((p ^ e : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  induction e with
  | zero => exact ⟨1, 0, by simp⟩
  | succ e ih => rw [pow_succ]; exact norm_mul _ _ ih hp

theorem split_prime {p : ℕ} (hp : p.Prime) (hs : p % 8 = 1 ∨ p % 8 = 3) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mpr hs
  apply PrimeRepresentation.rep2
  exact ⟨r, by simpa [pow_two] using hr.symm⟩

theorem nat_coordinates {m : ℕ} {a b : ℤ} (h : (m : ℤ) = a ^ 2 + 2 * b ^ 2) :
    m = a.natAbs ^ 2 + 2 * b.natAbs ^ 2 := by
  have hh : (m : ℤ) = (a.natAbs : ℤ) ^ 2 + 2 * (b.natAbs : ℤ) ^ 2 := by
    simpa only [Int.natCast_natAbs, sq_abs] using h
  exact_mod_cast hh

/-- Sufficiency of the inert-prime condition, including the ramified prime 2. -/
theorem norm_of_even_valuations {m : ℕ} (hm : 0 < m)
    (he : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) :
    ∃ x y : ℕ, m = x ^ 2 + 2 * y ^ 2 := by
  have factor (p : ℕ) (hp : p.Prime) :
      ∃ a b : ℤ, ((p ^ m.factorization p : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    rcases hp.eq_two_or_odd with rfl | ho
    · exact norm_pow _ _ ⟨0, 1, by norm_num⟩
    by_cases hs : p % 8 = 1 ∨ p % 8 = 3
    · exact norm_pow _ _ (split_prime hp hs)
    obtain ⟨k, hk⟩ := he p hp (by omega)
    refine ⟨(p : ℤ) ^ k, 0, ?_⟩
    rw [Nat.cast_pow, hk, pow_add]
    ring
  have hprod := Finset.prod_induction (s := m.primeFactors) (fun p => p ^ m.factorization p)
    (fun t : ℕ => ∃ a b : ℤ, (t : ℤ) = a ^ 2 + 2 * b ^ 2)
    norm_mul ⟨1, 0, by norm_num⟩ (fun _ hp => factor _ (Nat.prime_of_mem_primeFactors hp))
  rw [← Nat.prod_primeFactors_pow_factorization hm.ne'] at hprod
  obtain ⟨a, b, hab⟩ := hprod
  exact ⟨a.natAbs, b.natAbs, nat_coordinates hab⟩

/-- A split prime dividing a nonzero square supplies a representation off the axis. -/
theorem positive_square {s p : ℕ} (hs : 0 < s) (hp : p.Prime)
    (hc : p % 8 = 1 ∨ p % 8 = 3) (hd : p ∣ s * s) :
    ∃ x y : ℕ, 0 < y ∧ s * s = x ^ 2 + 2 * y ^ 2 := by
  have hp2 : p ≠ 2 := by omega
  have hds : p ∣ s := (hp.dvd_mul.mp hd).elim id id
  obtain ⟨k, hk⟩ := hds
  have hk0 : k ≠ 0 := by rintro rfl; simp at hk; omega
  obtain ⟨a, b, hab⟩ := split_prime hp hc
  have hpabs := nat_coordinates hab
  have ha : a ≠ 0 := by
    intro h
    rw [h] at hpabs
    simp only [Int.natAbs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_add] at hpabs
    have he : 2 ∣ p := ⟨_, hpabs⟩
    have := hp.eq_one_or_self_of_dvd 2 he
    omega
  have hb : b ≠ 0 := by
    intro h
    have hpow : p = a.natAbs ^ 2 := by simpa [h] using hpabs
    exact Nat.Prime.not_prime_pow (by decide : 2 ≤ 2) (hpow ▸ hp)
  let X : ℤ := (k : ℤ) * (a ^ 2 - 2 * b ^ 2)
  let Y : ℤ := (k : ℤ) * (2 * a * b)
  have hY : Y ≠ 0 := by
    dsimp [Y]
    exact mul_ne_zero (by exact_mod_cast hk0) (mul_ne_zero (mul_ne_zero (by decide) ha) hb)
  have heq : ((s * s : ℕ) : ℤ) = X ^ 2 + 2 * Y ^ 2 := by
    simp only [hk, Nat.cast_mul, hab, X, Y]
    ring
  exact ⟨X.natAbs, Y.natAbs, Int.natAbs_pos.mpr hY, nat_coordinates heq⟩

theorem positive_of_arithmetic {m : ℕ} (hm : 0 < m)
    (he : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p))
    (ha : ¬ IsSquare m ∨ ∃ p : ℕ, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ p ∣ m) :
    ∃ x y : ℕ, 0 < y ∧ m = x ^ 2 + 2 * y ^ 2 := by
  by_cases hsq : IsSquare m
  · obtain ⟨s, rfl⟩ := hsq
    obtain ⟨p, hp, hc, hd⟩ := ha.resolve_left (fun h => h ⟨s, rfl⟩)
    exact positive_square (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)) hp hc hd
  · obtain ⟨x, y, hxy⟩ := norm_of_even_valuations hm he
    refine ⟨x, y, ?_, hxy⟩
    by_contra! h
    exact hsq ⟨x, by simpa [show y = 0 by omega, pow_two] using hxy⟩

/-- At the ramified prime, a multiple of four has both coordinates even. -/
theorem four_coordinates {x y : ℕ} (hd : 4 ∣ x ^ 2 + 2 * y ^ 2) : 2 ∣ x ∧ 2 ∣ y := by
  have hh := Nat.mod_eq_zero_of_dvd hd
  rw [Nat.add_mod, Nat.mul_mod 2, pow_two, pow_two, Nat.mul_mod x x, Nat.mul_mod y y] at hh
  have hx := Nat.mod_lt x (by decide : 0 < 4)
  have hy := Nat.mod_lt y (by decide : 0 < 4)
  interval_cases ex : x % 4 <;> interval_cases ey : y % 4 <;> simp at hh <;> omega

/-- At a prime inert in the norm form, a zero norm forces both residues to vanish. -/
theorem inert_coordinates {p x y : ℕ} (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (hd : p ∣ x ^ 2 + 2 * y ^ 2) : p ∣ x ∧ p ∣ y := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff (x ^ 2 + 2 * y ^ 2) p).mpr hd
  push_cast at hz
  have hy : (y : ZMod p) = 0 := by
    by_contra hne
    have hs : IsSquare (-2 : ZMod p) := by
      refine ⟨(x : ZMod p) / y, ?_⟩
      field_simp [hne]
      linear_combination -hz
    have hcls := (ZMod.exists_sq_eq_neg_two_iff (by omega : p ≠ 2)).mp hs
    omega
  have hx : (x : ZMod p) = 0 := by simpa [hy] using hz
  exact ⟨(ZMod.natCast_eq_zero_iff x p).mp hx, (ZMod.natCast_eq_zero_iff y p).mp hy⟩

/-- If the square root has no split prime factor, every representation lies on the axis. -/
theorem square_axis (s : ℕ) : ∀ x y : ℕ, s * s = x ^ 2 + 2 * y ^ 2 →
    (∀ p : ℕ, p.Prime → p ∣ s → ¬ (p % 8 = 1 ∨ p % 8 = 3)) → y = 0 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro x y hxy hns
    by_cases hs : s ≤ 1
    · by_contra hy
      have hy1 : 1 ≤ y := Nat.one_le_iff_ne_zero.mpr hy
      have hs1 := Nat.mul_le_mul hs hs
      nlinarith [Nat.mul_self_le_mul_self hy1]
    have hs0 : 0 < s := by omega
    obtain ⟨p, hp, hps⟩ := Nat.exists_prime_and_dvd (by omega : s ≠ 1)
    obtain ⟨t, ht⟩ := hps
    have hcoord : p ∣ x ∧ p ∣ y := by
      rcases hp.eq_two_or_odd with rfl | ho
      · apply four_coordinates
        exact ⟨t * t, by rw [← hxy, ht]; ring⟩
      · apply inert_coordinates hp
        · have hn := hns p hp ⟨t, ht⟩
          omega
        · rw [← hxy]
          exact dvd_mul_of_dvd_left ⟨t, ht⟩ _
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hcoord
    have ht0 : 0 < t := Nat.pos_of_ne_zero (by rintro rfl; simp at ht; omega)
    have hlt : t < s := ht ▸ lt_mul_of_one_lt_left ht0 hp.one_lt
    have he : p ^ 2 * (t * t) = p ^ 2 * (a ^ 2 + 2 * b ^ 2) := by
      calc
        _ = s * s := by rw [ht]; ring
        _ = x ^ 2 + 2 * y ^ 2 := hxy
        _ = _ := by rw [ha, hb]; ring
    have hb0 := ih t hlt a b (Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos 2) he)
      (fun q hq hd => hns q hq (dvd_trans hd ⟨p, by rw [ht, Nat.mul_comm]⟩))
    simp [hb, hb0]

theorem even_valuations_of_norm {p : ℕ} (hp : p.Prime) (hi : p % 8 = 5 ∨ p % 8 = 7)
    (x y : ℕ) : Even ((x ^ 2 + 2 * y ^ 2).factorization p) := by
  have aux (m : ℕ) : ∀ a b : ℕ, m = a ^ 2 + 2 * b ^ 2 → Even (m.factorization p) := by
    induction m using Nat.strong_induction_on with
    | h m ih =>
      intro a b hab
      by_cases hm : m = 0
      · simp [hm]
      by_cases hd : p ∣ m
      · obtain ⟨⟨u, ha⟩, ⟨v, hb⟩⟩ := inert_coordinates hp hi (hab ▸ hd)
        let t := u ^ 2 + 2 * v ^ 2
        have ht : m = p ^ 2 * t := by rw [hab, ha, hb]; dsimp [t]; ring
        have ht0 : t ≠ 0 := fun h => hm (by simp [ht, h])
        have hlt : t < m := by
          rw [ht]
          exact lt_mul_of_one_lt_left (Nat.pos_of_ne_zero ht0) (one_lt_pow₀ hp.one_lt two_ne_zero)
        obtain ⟨k, hk⟩ := ih t hlt u v rfl
        rw [ht, Nat.factorization_mul (pow_ne_zero 2 hp.ne_zero) ht0, Finsupp.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same, hk]
        exact ⟨k + 1, by omega⟩
      · simp [Nat.factorization_eq_zero_of_not_dvd hd]
  exact aux _ x y rfl

/-- Exact arithmetic recognition of norms with nonzero second coordinate. -/
theorem positive_iff {m : ℕ} (hm : 0 < m) :
    (∃ x y : ℕ, 0 < y ∧ m = x ^ 2 + 2 * y ^ 2) ↔
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) ∧
      (¬ IsSquare m ∨ ∃ p : ℕ, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ p ∣ m) := by
  constructor
  · rintro ⟨x, y, hy, hxy⟩
    refine ⟨fun p hp hi => hxy ▸ even_valuations_of_norm hp hi x y, ?_⟩
    by_cases hsq : IsSquare m
    · right
      obtain ⟨s, rfl⟩ := hsq
      by_contra hn
      have h0 := square_axis s x y hxy (fun p hp hd hc =>
        hn ⟨p, hp, hc, dvd_mul_of_dvd_left hd s⟩)
      omega
    · exact Or.inl hsq
  · rintro ⟨he, ha⟩
    exact positive_of_arithmetic hm he ha

/-- Choose a positive triangular number leaving a positive remainder with even
valuation at every prime congruent to 5 or 7 modulo 8. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 < n → ∃ m z : ℕ, 0 < m ∧ 0 < z ∧ m + z * (z + 1) / 2 = n ∧
    ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)

/-- A square remainder whose square root has no prime factor congruent to 1 or
3 modulo 8 has only axis representations. Find a new triangular shift for
this family, using only arithmetic conditions on its new remainder. -/
def H2 : Prop :=
  ∀ s z : ℕ, 0 < s → 0 < z → 2 < s * s + z * (z + 1) / 2 →
    (∀ p : ℕ, p.Prime → p ∣ s → ¬ (p % 8 = 1 ∨ p % 8 = 3)) →
    ∃ m w : ℕ, 0 < m ∧ 0 < w ∧ m + w * (w + 1) / 2 = s * s + z * (z + 1) / 2 ∧
      (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p)) ∧
      (¬ IsSquare m ∨ ∃ p : ℕ, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ p ∣ m)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a290342.main := by
  intro h1 h2 n hn
  have finish (m z : ℕ) (hm : 0 < m) (hz : 0 < z) (hsum : m + z * (z + 1) / 2 = n)
      (he : ∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (m.factorization p))
      (ha : ¬ IsSquare m ∨ ∃ p : ℕ, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ p ∣ m) :
      ∃ x y z : ℕ, 0 < y ∧ 0 < z ∧ x ^ 2 + 2 * y ^ 2 + z * (z + 1) / 2 = n := by
    obtain ⟨x, y, hy, hxy⟩ := (positive_iff hm).mpr ⟨he, ha⟩
    exact ⟨x, y, z, hy, hz, by rwa [← hxy]⟩
  obtain ⟨m, z, hm, hz, hsum, he⟩ := h1 n hn
  by_cases ha : ¬ IsSquare m ∨ ∃ p : ℕ, p.Prime ∧ (p % 8 = 1 ∨ p % 8 = 3) ∧ p ∣ m
  · exact finish m z hm hz hsum he ha
  have hsq : IsSquare m := Classical.byContradiction (fun h => ha (Or.inl h))
  obtain ⟨s, rfl⟩ := hsq
  have hs : 0 < s := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  obtain ⟨r, w, hr, hw, hnew, hre, hra⟩ := h2 s z hs hz (by rwa [hsum])
    (fun p hp hd hc => ha (Or.inr ⟨p, hp, hc, dvd_mul_of_dvd_left hd s⟩))
  exact finish r w hr hw (hnew.trans hsum) hre hra

end OMA.R_oeis_a290342_R2
