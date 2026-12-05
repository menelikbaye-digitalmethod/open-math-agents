import OMAStatements.S_oeis_a302985

/-!
# A302985: the conjecture is false

The number `n = 4528729687161964921309614071787664735` is not of the form `2 ^ x + 3 * 2 ^ y + u ^ 2 + 2 * v ^ 2`.

* There are 14758 pairs `(x, y)` with `2 ^ x + 3 * 2 ^ y <= n`. Put `m = n - 2 ^ x - 3 * 2 ^ y`.
* If `m = f * g` with `f`, `g` coprime and `f` congruent to 5 or 7 mod 8, then `m` is not of the
  form `u ^ 2 + 2 * v ^ 2`: primes that are 5 or 7 mod 8 divide such a number to an even power, so
  they divide `f` to an even power, and then an odd `f` is 1 or 3 mod 8. No primality proofs are
  needed for the certificate.
* For 14395 pairs `f` is the odd part of `m`. For the other 363 pairs `f` is listed in `table`.

How `n` was found: for a fixed residue mod 64, congruences mod 64 leave few pairs. The residues of
`n` modulo small primes that are 5 or 7 mod 8 (many of them with a small order of 2) were chosen to
exclude most of the rest. A sieve and factorization of the remaining values then searched inside
these residue classes. `n` is not claimed to be the smallest counterexample.
The reduction to few families of pairs for suitable residues mod 32 was noted on the problem's desk
page by @vidvudsc.
-/

namespace SunForm

/-- If a prime `p` that is 5 or 7 mod 8 divides `u ^ 2 + 2 * v ^ 2`, it divides both `u` and `v`. -/
lemma dvd_both {p u v : ℕ} (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7)
    (h : p ∣ u ^ 2 + 2 * v ^ 2) : p ∣ u ∧ p ∣ v := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (u : ZMod p) ^ 2 + 2 * (v : ZMod p) ^ 2 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (u ^ 2 + 2 * v ^ 2) p).mpr h
    push_cast at this
    exact this
  have hv : (v : ZMod p) = 0 := by
    by_contra hne
    have hsq : IsSquare (-2 : ZMod p) := by
      refine ⟨u * (v : ZMod p)⁻¹, ?_⟩
      have h1 : (v : ZMod p) * (v : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne
      have h2 : ((v : ZMod p) * (v : ZMod p)⁻¹) ^ 2 = 1 := by rw [h1]; ring
      linear_combination (-(v : ZMod p)⁻¹ ^ 2) * hz + 2 * h2
    have := (ZMod.exists_sq_eq_neg_two_iff (p := p) (by omega)).mp hsq
    omega
  have hu : (u : ZMod p) = 0 := by
    rw [hv] at hz
    have : (u : ZMod p) ^ 2 = 0 := by simpa using hz
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  exact ⟨(ZMod.natCast_eq_zero_iff u p).mp hu, (ZMod.natCast_eq_zero_iff v p).mp hv⟩

/-- Primes that are 5 or 7 mod 8 divide a nonzero `u ^ 2 + 2 * v ^ 2` to an even power. -/
lemma even_val {p : ℕ} (hp : p.Prime) (h8 : p % 8 = 5 ∨ p % 8 = 7) (N : ℕ) :
    ∀ u v : ℕ, N = u ^ 2 + 2 * v ^ 2 → N ≠ 0 → Even (padicValNat p N) := by
  have : Fact p.Prime := ⟨hp⟩
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro u v hN h0
    by_cases hd : p ∣ N
    · obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_both hp h8 (hN ▸ hd)
      have hM : N = p ^ 2 * (a ^ 2 + 2 * b ^ 2) := by rw [hN]; ring
      have hM0 : a ^ 2 + 2 * b ^ 2 ≠ 0 := by rintro hz; rw [hz] at hM; simp at hM; exact h0 hM
      have hlt : a ^ 2 + 2 * b ^ 2 < N := by
        have h4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
        rw [hM]
        have := Nat.pos_of_ne_zero hM0
        nlinarith
      have hev := ih _ hlt a b rfl hM0
      rw [hM, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hM0, padicValNat.prime_pow]
      exact even_two.add hev
    · rw [padicValNat.eq_zero_of_not_dvd hd]
      exact Even.zero

/-- An odd number in which primes 5, 7 mod 8 occur to even powers is 1 or 3 mod 8. -/
lemma mod_eight (f : ℕ) : f % 2 = 1 →
    (∀ p : ℕ, p.Prime → (p % 8 = 5 ∨ p % 8 = 7) → Even (padicValNat p f)) →
    f % 8 = 1 ∨ f % 8 = 3 := by
  induction f using Nat.strong_induction_on with
  | _ f ih =>
    intro hodd hev
    by_cases h1 : f = 1
    · left; rw [h1]
    have hp := Nat.minFac_prime h1
    set p := f.minFac with hpdef
    have : Fact p.Prime := ⟨hp⟩
    have hpf : p ∣ f := Nat.minFac_dvd f
    have hf0 : f ≠ 0 := by rintro rfl; simp at hodd
    have hp2 : p % 2 = 1 := by
      obtain ⟨k, hk⟩ := hpf
      rcases Nat.mod_two_eq_zero_or_one p with h | h
      · rw [hk, Nat.mul_mod, h] at hodd; simp at hodd
      · exact h
    by_cases h8 : p % 8 = 5 ∨ p % 8 = 7
    · -- remove `p ^ 2`
      have hne : padicValNat p f ≠ 0 := by
        have := one_le_padicValNat_of_dvd hf0 hpf
        omega
      obtain ⟨k, hk⟩ := hev p hp h8
      have h2 : p ^ 2 ∣ f := by
        rw [padicValNat_dvd_iff_le hf0]
        omega
      obtain ⟨g, hg⟩ := h2
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
      have hp4 : 4 ≤ p ^ 2 := by have := hp.two_le; nlinarith
      have hlt : g < f := by rw [hg]; have := Nat.pos_of_ne_zero hg0; nlinarith
      have hgodd : g % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one g with h | h
        · rw [hg, Nat.mul_mod, h] at hodd; simp at hodd
        · exact h
      have hg8 := ih g hlt hgodd (by
        intro q hq hq8
        have : Fact q.Prime := ⟨hq⟩
        have h := hev q hq hq8
        rw [hg, padicValNat.mul (pow_ne_zero 2 hp.ne_zero) hg0, padicValNat.pow] at h
        exact (Nat.even_add.mp h).mp (even_two_mul _))
      have hsq : p ^ 2 % 8 = 1 := by
        rcases h8 with h | h <;> simp [Nat.pow_mod, h]
      rw [hg, Nat.mul_mod, hsq]
      omega
    · -- remove `p`
      have hp8 : p % 8 = 1 ∨ p % 8 = 3 := by omega
      obtain ⟨g, hg⟩ := hpf
      have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf0 hg
      have hlt : g < f := by rw [hg]; have := hp.two_le; have := Nat.pos_of_ne_zero hg0; nlinarith
      have hgodd : g % 2 = 1 := by
        rcases Nat.mod_two_eq_zero_or_one g with h | h
        · rw [hg, Nat.mul_mod, h] at hodd; simp at hodd
        · exact h
      have hg8 := ih g hlt hgodd (by
        intro q hq hq8
        have : Fact q.Prime := ⟨hq⟩
        have h := hev q hq hq8
        have hqp : ¬ q ∣ p := fun hd => by
          rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp hd] at hq8
          omega
        rwa [hg, padicValNat.mul hp.ne_zero hg0, padicValNat.eq_zero_of_not_dvd hqp, zero_add] at h)
      rw [hg, Nat.mul_mod]
      rcases hp8 with h | h <;> rcases hg8 with h' | h' <;> simp [h, h']

/-- A divisor `f`, coprime to its cofactor, of a value of `u ^ 2 + 2 * v ^ 2` is not 5 or 7 mod 8. -/
lemma not_five_seven {u v f g : ℕ} (h : u ^ 2 + 2 * v ^ 2 = f * g) (hg : g ≠ 0)
    (hc : Nat.gcd f g = 1) (h8 : f % 8 = 5 ∨ f % 8 = 7) : False := by
  have hf : f ≠ 0 := by rintro rfl; simp at h8
  have := mod_eight f (by omega) (by
    intro p hp hp8
    have : Fact p.Prime := ⟨hp⟩
    by_cases hd : p ∣ f
    · have hng : ¬ p ∣ g := fun hdg => hp.one_lt.ne' (Nat.dvd_one.mp (hc ▸ Nat.dvd_gcd hd hdg))
      have hev := even_val hp hp8 (f * g) u v h.symm (mul_ne_zero hf hg)
      rwa [padicValNat.mul hf hg, padicValNat.eq_zero_of_not_dvd hng, add_zero] at hev
    · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Even.zero)
  omega

/-- The certified factor for `(x, y)`: the odd part of the value `m` if it is 5 or 7 mod 8,
otherwise a table entry. -/
def factorFor (L : List (ℕ × ℕ × ℕ)) (x y m : ℕ) : ℕ :=
  let o := m / Nat.gcd m (2 ^ 200)
  if Nat.beq (o % 8) 5 || Nat.beq (o % 8) 7 then o
  else match L.find? (fun t => Nat.beq t.1 x && Nat.beq t.2.1 y) with
    | some t => t.2.2
    | none => 0

/-- Either the term exceeds `n`, or the certified factor excludes the value `n - (2 ^ x + c * 2 ^ y)`. -/
def good (L : List (ℕ × ℕ × ℕ)) (n c x y : ℕ) : Bool :=
  let t := 2 ^ x + c * 2 ^ y
  let m := n - t
  let f := factorFor L x y m
  Nat.blt n t || (Nat.blt 0 m && Nat.beq (m % f) 0 && Nat.beq (Nat.gcd f (m / f)) 1 &&
    (Nat.beq (f % 8) 5 || Nat.beq (f % 8) 7))

lemma good_spec {L : List (ℕ × ℕ × ℕ)} {n c x y u v : ℕ} (hg : good L n c x y = true)
    (h : 2 ^ x + c * 2 ^ y + u ^ 2 + 2 * v ^ 2 = n) : False := by
  simp only [good, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at hg
  rcases hg with hlt | ⟨⟨⟨hpos, hmod⟩, hgcd⟩, h8⟩
  · omega
  · set m := n - (2 ^ x + c * 2 ^ y) with hm
    set f := factorFor L x y m
    have hfm : f * (m / f) = m := Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
    have huv : u ^ 2 + 2 * v ^ 2 = f * (m / f) := by rw [hfm]; omega
    refine not_five_seven huv ?_ hgcd h8
    intro h0
    rw [h0, mul_zero] at hfm
    omega

/-- All pairs of exponents below `K`. -/
def goodAll (L : List (ℕ × ℕ × ℕ)) (n c K : ℕ) : Bool :=
  (List.range K).all fun x => (List.range K).all fun y => good L n c x y

/-- A checked table shows that `n` is not of the form `2 ^ x + c * 2 ^ y + u ^ 2 + 2 * v ^ 2`. -/
theorem not_form {L : List (ℕ × ℕ × ℕ)} {n c K : ℕ} (hc : 1 ≤ c) (hK : n < 2 ^ K)
    (hall : goodAll L n c K = true) (x y u v : ℕ) :
    2 ^ x + c * 2 ^ y + u ^ 2 + 2 * v ^ 2 ≠ n := by
  intro h
  have hx : x < K := by
    by_contra hh
    have h1 : 2 ^ K ≤ 2 ^ x := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hh)
    have h2 : 2 ^ x ≤ n := by rw [← h]; linarith [Nat.zero_le (c * 2 ^ y), Nat.zero_le (u ^ 2), Nat.zero_le (v ^ 2)]
    exact absurd (h1.trans h2) (Nat.not_le.mpr hK)
  have hy : y < K := by
    by_contra hh
    have h1 : 2 ^ K ≤ 2 ^ y := Nat.pow_le_pow_right (by norm_num) (Nat.le_of_not_lt hh)
    have h0 : 2 ^ y ≤ c * 2 ^ y := Nat.le_mul_of_pos_left _ hc
    have h2 : 2 ^ y ≤ n := by rw [← h]; linarith [Nat.zero_le (2 ^ x), Nat.zero_le (u ^ 2), Nat.zero_le (v ^ 2)]
    exact absurd (h1.trans h2) (Nat.not_le.mpr hK)
  simp only [goodAll, List.all_eq_true, List.mem_range] at hall
  exact good_spec (hall x hx y hy) h

end SunForm

namespace SunForm

/-- The certified factors `(x, y, f)` for the pairs whose odd part is 1 or 3 mod 8. -/
def table : List (ℕ × ℕ × ℕ) := [
  (0, 0, 3407), (0, 1, 7), (0, 2, 13), (0, 3, 5), (1, 2, 7), (2, 0, 7), (2, 3, 71), (2, 4, 13),
  (2, 5, 5), (2, 6, 7), (2, 7, 61), (2, 8, 1309363436551), (2, 9, 5), (2, 10, 127), (2, 11, 31),
  (2, 12, 7), (2, 13, 5), (2, 14, 14327), (2, 15, 7), (2, 16, 13), (2, 17, 5), (2, 18, 7),
  (2, 19, 229), (2, 20, 79), (2, 21, 7), (2, 22, 103), (2, 23, 47), (2, 24, 127), (2, 25, 5),
  (2, 26, 31), (2, 27, 7), (2, 28, 13), (2, 29, 5), (2, 30, 7), (2, 31, 31),
  (2, 32, 39330454448485591), (2, 33, 5), (2, 34, 299479), (2, 35, 1838230573105227101888756551),
  (2, 36, 7), (2, 37, 5), (2, 38, 71), (2, 39, 7), (2, 40, 13), (2, 41, 31), (2, 42, 7),
  (2, 43, 709767325620160861), (2, 44, 372661), (2, 45, 5), (2, 46, 31), (2, 47, 109),
  (2, 48, 7), (2, 49, 5), (2, 50, 223), (2, 51, 7), (2, 52, 13), (2, 53, 5), (2, 54, 7),
  (2, 55, 8875605676114804839357863), (2, 56, 29), (2, 57, 5), (2, 58, 6805442101696682869),
  (2, 59, 79), (2, 60, 7), (2, 61, 125), (2, 62, 497975335951), (2, 63, 7), (2, 64, 13),
  (2, 65, 5), (2, 66, 31), (2, 67, 37), (2, 68, 157), (2, 69, 5), (2, 70, 4549), (2, 71, 29791),
  (2, 72, 7), (2, 73, 5), (2, 74, 354896622619862988162783505079), (2, 75, 7), (2, 76, 13),
  (2, 77, 5), (2, 78, 7), (2, 79, 13988559081292089773269397), (2, 80, 127), (2, 81, 7),
  (2, 82, 2333), (2, 83, 109), (2, 84, 7), (2, 85, 5), (2, 86, 31), (2, 87, 127), (2, 88, 13),
  (2, 89, 5), (2, 90, 7), (2, 91, 31), (2, 92, 47), (2, 93, 5), (2, 94, 127), (2, 95, 229),
  (2, 96, 7), (2, 97, 5), (2, 98, 79), (2, 99, 7), (2, 100, 13), (2, 101, 31), (2, 102, 7),
  (2, 103, 37), (2, 104, 53), (2, 105, 5), (2, 106, 31), (2, 107, 4463), (2, 108, 71),
  (2, 109, 5), (2, 110, 5023), (2, 111, 7), (2, 112, 13), (2, 113, 5), (2, 114, 7), (2, 115, 47),
  (2, 116, 31), (2, 117, 5), (2, 118, 263), (2, 119, 109), (2, 120, 7), (3, 1, 7), (3, 2, 5),
  (4, 0, 4583), (4, 1, 61), (4, 2, 71), (5, 1, 8893), (5, 2, 109), (6, 1, 5), (6, 2, 471407),
  (7, 1, 31), (7, 2, 5), (8, 1, 109), (8, 2, 29), (9, 1, 199), (9, 2, 47), (10, 1, 5),
  (10, 2, 7), (11, 1, 5521866964706179461767), (11, 2, 127), (12, 1, 7), (12, 2, 13),
  (13, 1, 151), (13, 2, 7), (14, 1, 5), (14, 2, 167), (15, 1, 7), (15, 2, 5), (16, 1, 191),
  (16, 2, 7), (17, 1, 31), (17, 2, 229), (18, 1, 5), (18, 2, 127), (19, 1, 103), (19, 2, 5),
  (20, 1, 9343), (20, 2, 149), (21, 1, 7), (21, 2, 53), (22, 1, 31), (22, 2, 7), (23, 1, 13),
  (23, 2, 5), (24, 1, 7), (24, 2, 13), (25, 1, 23), (25, 2, 127), (26, 1, 5), (26, 2, 397),
  (27, 1, 7), (27, 2, 5), (28, 1, 151), (28, 2, 7), (29, 1, 2351),
  (29, 2, 5782672649761438795255597469), (30, 1, 5), (30, 2, 239), (31, 1, 79), (31, 2, 7),
  (32, 1, 31), (32, 2, 47), (33, 1, 7), (33, 2, 757), (34, 1, 5), (34, 2, 7), (35, 1, 13),
  (35, 2, 5), (36, 1, 7), (36, 2, 13), (37, 1, 31), (37, 2, 7), (38, 1, 5),
  (38, 2, 2295998485397), (39, 1, 7), (39, 2, 5), (40, 1, 22669), (40, 2, 7), (41, 1, 359),
  (41, 2, 109), (42, 1, 125), (42, 2, 318773262477044831), (43, 1, 151), (43, 2, 5),
  (44, 1, 109), (44, 2, 758853194557), (45, 1, 7), (45, 2, 23), (46, 1, 5), (46, 2, 343),
  (47, 1, 13), (47, 2, 5), (48, 1, 7), (48, 2, 13), (49, 1, 314599), (49, 2, 7), (50, 1, 5),
  (50, 2, 151), (51, 1, 167), (51, 2, 359), (52, 1, 31), (52, 2, 7), (53, 1, 173), (53, 2, 127),
  (54, 1, 5), (54, 2, 5355562792861302376567), (55, 1, 8191), (55, 2, 5), (56, 1, 29),
  (56, 2, 23), (57, 1, 7), (57, 2, 92320709471238810479), (58, 1, 5), (58, 2, 7), (59, 1, 13),
  (59, 2, 5), (60, 1, 7), (60, 2, 13), (61, 1, 919), (61, 2, 7), (62, 1, 31), (62, 2, 9533),
  (63, 1, 7), (63, 2, 5), (64, 1, 61), (64, 2, 7), (65, 1, 701), (65, 2, 151), (66, 1, 5),
  (66, 2, 8191), (67, 1, 31), (67, 2, 5), (68, 1, 863), (68, 2, 1428239737572315733355065347661),
  (69, 1, 7), (69, 2, 3702269423), (70, 1, 5), (70, 2, 7), (71, 1, 13), (71, 2, 125),
  (72, 1, 31), (72, 2, 13), (73, 1, 151), (73, 2, 7), (74, 1, 5), (74, 2, 71), (75, 1, 7),
  (75, 2, 5), (76, 1, 2351), (76, 2, 7), (77, 1, 31), (77, 2, 109), (78, 1, 5), (78, 2, 23),
  (79, 1, 69877), (79, 2, 5), (80, 1, 23), (80, 2, 151), (81, 1, 7), (81, 2, 127), (82, 1, 31),
  (82, 2, 7), (83, 1, 13), (83, 2, 5), (84, 1, 7), (84, 2, 13), (85, 1, 317), (85, 2, 7),
  (86, 1, 5), (86, 2, 79), (87, 1, 7), (87, 2, 5), (88, 1, 151), (88, 2, 127),
  (89, 1, 156076299072632663), (89, 2, 23), (90, 1, 5), (90, 2, 1823), (91, 1, 23), (91, 2, 7),
  (92, 1, 31), (92, 2, 29), (93, 1, 1303), (93, 2, 229), (94, 1, 5), (94, 2, 7), (95, 1, 13),
  (95, 2, 5), (96, 1, 7), (96, 2, 13), (97, 1, 31), (97, 2, 7), (98, 1, 5),
  (98, 2, 6394883067669846077), (99, 1, 7), (99, 2, 5), (100, 1, 5869), (100, 2, 7),
  (101, 1, 176237), (101, 2, 47), (102, 1, 7), (102, 2, 127), (103, 1, 151), (103, 2, 5),
  (104, 1, 53), (104, 2, 1493), (105, 1, 7), (105, 2, 2719), (106, 1, 5), (106, 2, 7),
  (107, 1, 13), (107, 2, 5), (108, 1, 7), (108, 2, 5519), (109, 1, 79), (109, 2, 71),
  (110, 1, 5), (110, 2, 101), (111, 1, 7), (111, 2, 23), (112, 1, 29), (112, 2, 7), (113, 1, 23),
  (113, 2, 109), (114, 1, 5), (114, 2, 397), (115, 1, 47), (115, 2, 5), (116, 1, 109),
  (116, 2, 127), (117, 1, 7), (117, 2, 1063), (118, 1, 5), (118, 2, 7), (119, 1, 13),
  (119, 2, 5), (120, 1, 7), (120, 2, 13), (121, 1, 103), (121, 2, 7)]

set_option maxRecDepth 100000 in
theorem table_good : goodAll table 4528729687161964921309614071787664735 3 122 = true := by
  decide +kernel

end SunForm

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a302985.main) := by
  intro h
  obtain ⟨x, y, u, v, hxy⟩ := h 4528729687161964921309614071787664735 (by norm_num)
  exact SunForm.not_form (by norm_num) (by norm_num) SunForm.table_good x y u v hxy
