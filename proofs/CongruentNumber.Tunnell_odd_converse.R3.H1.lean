import OMAReductions.R_CongruentNumber_Tunnell_odd_converse_R3

/-!
# Proof of `CongruentNumber.Tunnell_odd_converse.R3.H1`

For a prime `p ≡ 3 (mod 8)`, every solution of `p = 2x² + y² + c z²` (`c = 8` or `32`) has
`x ≠ 0` and `y ≠ 0` (look modulo 8). Folding the three sign symmetries shows that the
number of solutions is `4 N + 8 M_c`, where `N` is the number of positive solutions of
`p = 2x² + y²`. So `2 |A p| - |B p| ≡ 4 N (mod 8)`, and `N = 1`: existence by Thue's
pigeonhole argument with a square root of `-2` modulo `p`, uniqueness by the classical
identity `(ad - bc)(ad + bc) = p (a² - c²)`.

The symmetric-sum folding `sum_Icc_neg` and the bridge from `ncard` to a finite sum are
adapted from the merged file `proofs/CongruentNumber.Tunnell_odd_converse.R1.H1.lean`.
-/

section

private def wt (k : ℕ) : ℕ := if k = 0 then 1 else 2

private lemma sum_Icc_neg (M : ℕ) (f : ℕ → ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ)) M, f x.natAbs = ∑ k ∈ Finset.range (M + 1), wt k * f k := by
  induction M with
  | zero => simp [wt]
  | succ M ih =>
    have hsplit : Finset.Icc (-((M + 1 : ℕ) : ℤ)) (M + 1 : ℕ) =
        insert ((M + 1 : ℕ) : ℤ) (insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      push_cast
      omega
    have hmem1 : -((M + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(M : ℤ)) M := by
      simp only [Finset.mem_Icc]; push_cast; omega
    have hmem2 : ((M + 1 : ℕ) : ℤ) ∉ insert (-((M + 1 : ℕ) : ℤ)) (Finset.Icc (-(M : ℤ)) M) := by
      simp only [Finset.mem_insert, Finset.mem_Icc]; push_cast; omega
    rw [hsplit, Finset.sum_insert hmem2, Finset.sum_insert hmem1, Finset.sum_range_succ, ih]
    have h1 : (((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := Int.natAbs_natCast (M + 1)
    have h2 : (-((M + 1 : ℕ) : ℤ)).natAbs = M + 1 := by rw [Int.natAbs_neg]; exact h1
    rw [h1, h2]
    simp only [wt, Nat.succ_ne_zero, ↓reduceIte]
    ring

private lemma ncard_quad (a b c X Y Z n : ℕ)
    (hX : n < a * (X + 1) ^ 2) (hY : n < b * (Y + 1) ^ 2) (hZ : n < c * (Z + 1) ^ 2) :
    ({p : ℤ × ℤ × ℤ | (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}).ncard =
      ∑ x ∈ Finset.range (X + 1), wt x * ∑ y ∈ Finset.range (Y + 1), wt y *
        ∑ z ∈ Finset.range (Z + 1), wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0) := by
  let box : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(X : ℤ)) X ×ˢ (Finset.Icc (-(Y : ℤ)) Y ×ˢ Finset.Icc (-(Z : ℤ)) Z)
  let F : Finset (ℤ × ℤ × ℤ) :=
    box.filter (fun p => (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2)
  have hSF : ({p : ℤ × ℤ × ℤ |
      (n : ℤ) = (a : ℤ) * p.1 ^ 2 + (b : ℤ) * p.2.1 ^ 2 + (c : ℤ) * p.2.2 ^ 2}) =
      (F : Set (ℤ × ℤ × ℤ)) := by
    ext ⟨x, y, z⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, F, box, Finset.mem_filter, Finset.mem_product,
      Finset.mem_Icc]
    constructor
    · intro heq
      have ha0 : (0 : ℤ) ≤ a := Nat.cast_nonneg a
      have hb0 : (0 : ℤ) ≤ b := Nat.cast_nonneg b
      have hc0 : (0 : ℤ) ≤ c := Nat.cast_nonneg c
      have hX' : (n : ℤ) < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by exact_mod_cast hX
      have hY' : (n : ℤ) < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by exact_mod_cast hY
      have hZ' : (n : ℤ) < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by exact_mod_cast hZ
      have hx2 : (a : ℤ) * x ^ 2 < (a : ℤ) * ((X : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg y, sq_nonneg z]
      have hy2 : (b : ℤ) * y ^ 2 < (b : ℤ) * ((Y : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg z]
      have hz2 : (c : ℤ) * z ^ 2 < (c : ℤ) * ((Z : ℤ) + 1) ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      have hxsq : x ^ 2 < ((X : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hx2 ha0
      have hysq : y ^ 2 < ((Y : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hy2 hb0
      have hzsq : z ^ 2 < ((Z : ℤ) + 1) ^ 2 := lt_of_mul_lt_mul_left hz2 hc0
      have hx1 : -((X : ℤ) + 1) < x := by nlinarith
      have hx2' : x < (X : ℤ) + 1 := by nlinarith
      have hy1 : -((Y : ℤ) + 1) < y := by nlinarith
      have hy2' : y < (Y : ℤ) + 1 := by nlinarith
      have hz1 : -((Z : ℤ) + 1) < z := by nlinarith
      have hz2' : z < (Z : ℤ) + 1 := by nlinarith
      refine ⟨⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, heq⟩
    · exact fun h => h.2
  rw [hSF, Set.ncard_coe_finset]
  dsimp only [F, box]
  rw [Finset.card_filter, Finset.sum_product]
  simp only [Finset.sum_product]
  have hcast : ∀ x y z : ℤ,
      ((n : ℤ) = (a : ℤ) * x ^ 2 + (b : ℤ) * y ^ 2 + (c : ℤ) * z ^ 2) ↔
      (n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2) := by
    intro x y z
    rw [← Int.natAbs_sq x, ← Int.natAbs_sq y, ← Int.natAbs_sq z]
    exact_mod_cast Iff.rfl
  simp_rw [hcast]
  have hz : ∀ x y : ℤ,
      ∑ z ∈ Finset.Icc (-(Z : ℤ)) Z,
        (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z.natAbs ^ 2 then (1 : ℕ) else 0) =
      ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x y
    exact sum_Icc_neg Z (fun z => if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0)
  simp_rw [hz]
  have hy : ∀ x : ℤ,
      ∑ y ∈ Finset.Icc (-(Y : ℤ)) Y,
        ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y.natAbs ^ 2 + c * z ^ 2 then 1 else 0) =
      ∑ y ∈ Finset.range (Y + 1),
        wt y * ∑ z ∈ Finset.range (Z + 1),
          wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0) := by
    intro x
    exact sum_Icc_neg Y (fun y =>
      ∑ z ∈ Finset.range (Z + 1), wt z * (if n = a * x.natAbs ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))
  simp_rw [hy]
  rw [sum_Icc_neg X (fun x =>
    ∑ y ∈ Finset.range (Y + 1),
      wt y * ∑ z ∈ Finset.range (Z + 1),
        wt z * (if n = a * x ^ 2 + b * y ^ 2 + c * z ^ 2 then 1 else 0))]


private lemma fold (N : ℕ) (g : ℕ → ℕ → ℕ → ℕ) (h0 : ∀ y z, g 0 y z = 0)
    (h0' : ∀ x z, g x 0 z = 0) :
    ∑ x ∈ Finset.range (N + 1), wt x * ∑ y ∈ Finset.range (N + 1), wt y *
      ∑ z ∈ Finset.range (N + 1), wt z * g x y z =
    4 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, g (x + 1) (y + 1) 0 +
      8 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ∑ z ∈ Finset.range N,
        g (x + 1) (y + 1) (z + 1) := by
  have rhs : 4 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, g (x + 1) (y + 1) 0 +
      8 * ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N, ∑ z ∈ Finset.range N,
        g (x + 1) (y + 1) (z + 1) =
      ∑ x ∈ Finset.range N, ∑ y ∈ Finset.range N,
        (4 * g (x + 1) (y + 1) 0 + 8 * ∑ z ∈ Finset.range N, g (x + 1) (y + 1) (z + 1)) := by
    simp only [Finset.sum_add_distrib, Finset.mul_sum]
  rw [rhs, Finset.sum_range_succ']
  simp only [h0, mul_zero, Finset.sum_const_zero, add_zero]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_range_succ']
  simp only [h0', mul_zero, Finset.sum_const_zero, add_zero, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_range_succ']
  simp only [wt, Nat.succ_ne_zero, if_false, if_true]
  rw [add_comm]
  congr 1
  · ring
  · exact Finset.sum_congr rfl fun z _ => by ring


private lemma int_sq_mod8 (x : ℤ) : x ^ 2 % 8 = 0 ∨ x ^ 2 % 8 = 1 ∨ x ^ 2 % 8 = 4 := by
  have h : x ^ 2 % 8 = ((x % 8) * (x % 8)) % 8 := by rw [sq, Int.mul_emod]
  have : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨ x % 8 = 4 ∨ x % 8 = 5 ∨
      x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases this with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 <;> rw [h, h8] <;> norm_num

/-- With `p ≡ 3 (mod 8)`, both coordinates of a representation `p = 2x² + y²` are nonzero. -/
private lemma ne_zero_of_rep {p : ℕ} (h8 : p % 8 = 3) {x y : ℤ}
    (h : (p : ℤ) = 2 * x ^ 2 + y ^ 2) : x ≠ 0 ∧ y ≠ 0 := by
  have hx := int_sq_mod8 x
  have hy := int_sq_mod8 y
  constructor
  · rintro rfl
    simp at h
    omega
  · rintro rfl
    simp at h
    omega

/-- Existence by Thue's pigeonhole argument. -/
private lemma exists_rep {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) :
    ∃ x y : ℤ, (p : ℤ) = 2 * x ^ 2 + y ^ 2 := by
  have := Fact.mk hp
  obtain ⟨r, hr⟩ : IsSquare (-2 : ZMod p) :=
    (ZMod.exists_sq_eq_neg_two_iff (by omega)).2 (Or.inr h8)
  set m := Nat.sqrt p with hm
  have hm1 : m * m ≤ p := Nat.sqrt_le p
  have hm2 : p < (m + 1) * (m + 1) := Nat.lt_succ_sqrt p
  have hm3 : m * m ≠ p := by
    intro h
    have hd : m ∣ p := ⟨m, h.symm⟩
    rcases (Nat.dvd_prime hp).1 hd with h1 | h1
    · have : p = 1 := by rw [← h, h1]
      have := hp.two_le; omega
    · have e : p * p = p := by rw [h1] at h; exact h
      have := hp.two_le
      nlinarith
  let f : Fin (m + 1) × Fin (m + 1) → ZMod p := fun uv => (uv.1.val : ZMod p) + r * (uv.2.val : ZMod p)
  obtain ⟨⟨u1, v1⟩, ⟨u2, v2⟩, hne, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact hm2)
  set a : ℤ := (u1.val : ℤ) - u2.val with ha
  set b : ℤ := (v1.val : ℤ) - v2.val with hb
  have hab : (a : ZMod p) = -r * (b : ZMod p) := by
    simp only [f] at hf
    rw [ha, hb]
    push_cast
    linear_combination hf
  have hdiv : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hab]
    linear_combination (-(b : ZMod p) ^ 2) * hr
  have hu1 := u1.isLt
  have hu2 := u2.isLt
  have hv1 := v1.isLt
  have hv2 := v2.isLt
  have ha1 : a ≤ m := by rw [ha]; omega
  have ha2 : -(m : ℤ) ≤ a := by rw [ha]; omega
  have hb1 : b ≤ m := by rw [hb]; omega
  have hb2 : -(m : ℤ) ≤ b := by rw [hb]; omega
  have hmm : (m : ℤ) * m < p := by
    have : m * m < p := lt_of_le_of_ne hm1 hm3
    exact_mod_cast this
  have hasq : a ^ 2 ≤ (m : ℤ) * m := by nlinarith
  have hbsq : b ^ 2 ≤ (m : ℤ) * m := by nlinarith
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    rcases eq_or_ne a 0 with h0 | h0
    · have hb0 : b ≠ 0 := by
        intro hb0
        apply hne
        have e1 : u1.val = u2.val := by rw [ha] at h0; omega
        have e2 : v1.val = v2.val := by rw [hb] at hb0; omega
        rw [Fin.ext e1, Fin.ext e2]
      have := pow_pos (abs_pos.2 hb0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg a]
    · have := pow_pos (abs_pos.2 h0) 2
      rw [sq_abs] at this
      nlinarith [sq_nonneg b]
  obtain ⟨k, hk⟩ := hdiv
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hk1 : 0 < k := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hk2 : k < 3 := by
    by_contra hcon
    push Not at hcon
    nlinarith
  have hk3 : k = 1 ∨ k = 2 := by omega
  rcases hk3 with rfl | rfl
  · exact ⟨b, a, by linarith⟩
  · -- a is even
    have hae : Even a := by
      have h2 : Even (a ^ 2) := ⟨(p : ℤ) - b ^ 2, by linarith⟩
      exact (Int.even_pow.1 h2).1
    obtain ⟨c, hc⟩ := hae
    rw [hc] at hk
    have e : (c + c) ^ 2 = 4 * c ^ 2 := by ring
    exact ⟨c, b, by linarith⟩

/-- Uniqueness of the positive representation. -/
private lemma rep_unique {p : ℕ} (hp : p.Prime) {a b c d : ℤ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h1 : (p : ℤ) = 2 * a ^ 2 + b ^ 2)
    (h2 : (p : ℤ) = 2 * c ^ 2 + d ^ 2) : a = c ∧ b = d := by
  have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have key : (a * d - b * c) * (a * d + b * c) = (p : ℤ) * (a ^ 2 - c ^ 2) := by
    have e1 : b ^ 2 = (p : ℤ) - 2 * a ^ 2 := by linarith
    have e2 : d ^ 2 = (p : ℤ) - 2 * c ^ 2 := by linarith
    have : (a * d - b * c) * (a * d + b * c) = a ^ 2 * d ^ 2 - b ^ 2 * c ^ 2 := by ring
    rw [this, e1, e2]; ring
  have id1 : (p : ℤ) ^ 2 = (2 * a * c + b * d) ^ 2 + 2 * (a * d - b * c) ^ 2 := by
    rw [sq (p : ℤ)]; nth_rewrite 1 [h1]; rw [h2]; ring
  have id2 : (p : ℤ) ^ 2 = (2 * a * c - b * d) ^ 2 + 2 * (a * d + b * c) ^ 2 := by
    rw [sq (p : ℤ)]; nth_rewrite 1 [h1]; rw [h2]; ring
  have hdvd : (p : ℤ) ∣ (a * d - b * c) * (a * d + b * c) := ⟨_, key⟩
  rcases hpr.dvd_or_dvd hdvd with ⟨t, ht⟩ | ⟨t, ht⟩
  · have ht0 : t = 0 := by
      by_contra hne
      have : 1 ≤ t ^ 2 := by
        have := pow_pos (abs_pos.2 hne) 2
        rw [sq_abs] at this; omega
      rw [ht] at id1
      nlinarith [sq_nonneg (2 * a * c + b * d)]
    rw [ht0, mul_zero] at ht
    have had : a * d = b * c := by linarith
    have hbd2 : b ^ 2 = d ^ 2 := by
      have e : (p : ℤ) * b ^ 2 = (p : ℤ) * d ^ 2 := by
        calc (p : ℤ) * b ^ 2 = (2 * c ^ 2 + d ^ 2) * b ^ 2 := by rw [← h2]
          _ = 2 * (b * c) ^ 2 + b ^ 2 * d ^ 2 := by ring
          _ = 2 * (a * d) ^ 2 + b ^ 2 * d ^ 2 := by rw [had]
          _ = (2 * a ^ 2 + b ^ 2) * d ^ 2 := by ring
          _ = (p : ℤ) * d ^ 2 := by rw [← h1]
      exact mul_left_cancel₀ hp0.ne' e
    have hbd : b = d := by nlinarith
    subst hbd
    have hac2 : a ^ 2 = c ^ 2 := by linarith
    exact ⟨by nlinarith, rfl⟩
  · exfalso
    have hpos : 0 < a * d + b * c := by positivity
    have ht1 : 1 ≤ t := by
      by_contra hcon
      push Not at hcon
      nlinarith
    rw [ht] at id2
    have e1 : (p : ℤ) ≤ p * t := by nlinarith
    have e2 : (p : ℤ) ^ 2 ≤ (p * t) ^ 2 := pow_le_pow_left₀ hp0.le e1 2
    nlinarith [sq_nonneg (2 * a * c - b * d)]


private lemma nat_sq_mod8 (y : ℕ) : y ^ 2 % 8 = 0 ∨ y ^ 2 % 8 = 1 ∨ y ^ 2 % 8 = 4 := by
  have h : y ^ 2 % 8 = ((y % 8) * (y % 8)) % 8 := by rw [sq, Nat.mul_mod]
  have : y % 8 = 0 ∨ y % 8 = 1 ∨ y % 8 = 2 ∨ y % 8 = 3 ∨ y % 8 = 4 ∨ y % 8 = 5 ∨
      y % 8 = 6 ∨ y % 8 = 7 := by omega
  rcases this with h8 | h8 | h8 | h8 | h8 | h8 | h8 | h8 <;> rw [h, h8] <;> norm_num

private lemma no_x_zero {p c : ℕ} (h8 : p % 8 = 3) (hc : c = 8 ∨ c = 32) (y z : ℕ) :
    ¬ p = 2 * 0 ^ 2 + 1 * y ^ 2 + c * z ^ 2 := by
  intro h
  have hy := nat_sq_mod8 y
  generalize y ^ 2 = Y at h hy
  generalize z ^ 2 = Z at h
  rcases hc with rfl | rfl <;> omega

private lemma no_y_zero {p c : ℕ} (h8 : p % 8 = 3) (hc : c = 8 ∨ c = 32) (x z : ℕ) :
    ¬ p = 2 * x ^ 2 + 1 * 0 ^ 2 + c * z ^ 2 := by
  intro h
  generalize x ^ 2 = X at h
  generalize z ^ 2 = Z at h
  rcases hc with rfl | rfl <;> omega

private lemma rep_unique_nat {p : ℕ} (hp : p.Prime) {a b c d : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hd : 0 < d) (h1 : p = 2 * a ^ 2 + b ^ 2) (h2 : p = 2 * c ^ 2 + d ^ 2) :
    a = c ∧ b = d := by
  have := rep_unique hp (a := a) (b := b) (c := c) (d := d) (by exact_mod_cast ha)
    (by exact_mod_cast hb) (by exact_mod_cast hc) (by exact_mod_cast hd)
    (by exact_mod_cast h1) (by exact_mod_cast h2)
  exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- Exactly one positive solution of `p = 2x² + y²`. -/
private lemma count_N0 {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) (c : ℕ) :
    ∑ x ∈ Finset.range p, ∑ y ∈ Finset.range p,
      (if p = 2 * (x + 1) ^ 2 + 1 * (y + 1) ^ 2 + c * 0 ^ 2 then 1 else 0) = 1 := by
  obtain ⟨x0, y0, h⟩ := exists_rep hp h8
  obtain ⟨hx0, hy0⟩ := ne_zero_of_rep h8 h
  set a := x0.natAbs with ha
  set b := y0.natAbs with hb
  have hapos : 0 < a := Int.natAbs_pos.2 hx0
  have hbpos : 0 < b := Int.natAbs_pos.2 hy0
  have hab : p = 2 * a ^ 2 + b ^ 2 := by
    have : (p : ℤ) = 2 * (a : ℤ) ^ 2 + (b : ℤ) ^ 2 := by
      rw [ha, hb, Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]; exact h
    exact_mod_cast this
  have hale : a ≤ a ^ 2 := by nlinarith
  have hblt : b ≤ b ^ 2 := by nlinarith
  simp only [zero_pow (two_ne_zero), mul_zero, add_zero, one_mul]
  rw [Finset.sum_eq_single (a - 1)]
  · rw [Finset.sum_eq_single (b - 1)]
    · rw [if_pos]
      rw [Nat.sub_add_cancel hapos, Nat.sub_add_cancel hbpos]; exact hab
    · intro y _ hy
      rw [if_neg]
      intro hc
      rw [Nat.sub_add_cancel hapos] at hc
      have := (rep_unique_nat hp hapos hbpos hapos (Nat.succ_pos y) hab hc).2
      omega
    · intro hn
      exfalso; apply hn
      rw [Finset.mem_range]; omega
  · intro x _ hx
    apply Finset.sum_eq_zero
    intro y _
    rw [if_neg]
    intro hc
    have := (rep_unique_nat hp hapos hbpos (Nat.succ_pos x) (Nat.succ_pos y) hab hc).1
    omega
  · intro hn
    exfalso; apply hn
    rw [Finset.mem_range]; omega

private lemma ncard_form {p c : ℕ} (hp : p.Prime) (h8 : p % 8 = 3) (hc : c = 8 ∨ c = 32) :
    ∃ M : ℕ, ({q : ℤ × ℤ × ℤ | (p : ℤ) = ((2 : ℕ) : ℤ) * q.1 ^ 2 + ((1 : ℕ) : ℤ) * q.2.1 ^ 2 +
      (c : ℤ) * q.2.2 ^ 2}).ncard = 4 + 8 * M := by
  have hc8 : 8 ≤ c := by omega
  rw [ncard_quad 2 1 c p p p p (by nlinarith) (by nlinarith) (by nlinarith)]
  have e := fold p (fun x y z => if p = 2 * x ^ 2 + 1 * y ^ 2 + c * z ^ 2 then 1 else 0)
    (fun y z => if_neg (no_x_zero h8 hc y z)) (fun x z => if_neg (no_y_zero h8 hc x z))
  beta_reduce at e
  rw [e, count_N0 hp h8 c]
  exact ⟨_, rfl⟩

theorem OMA.solution : OMA.R_CongruentNumber_Tunnell_odd_converse_R3.H1 := by
  intro p hp h8
  obtain ⟨MA, hMA⟩ := ncard_form hp h8 (c := 32) (Or.inr rfl)
  obtain ⟨MB, hMB⟩ := ncard_form hp h8 (c := 8) (Or.inl rfl)
  have hA : (CongruentNumber.A p).ncard = 4 + 8 * MA := by
    rw [← hMA]
    congr 1
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.A, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]
  have hB : (CongruentNumber.B p).ncard = 4 + 8 * MB := by
    rw [← hMB]
    congr 1
    ext ⟨x, y, z⟩
    simp only [CongruentNumber.B, Set.mem_ofPred_eq, Nat.cast_ofNat, Nat.cast_one, one_mul]
  rw [hA, hB]
  push_cast
  omega

end
