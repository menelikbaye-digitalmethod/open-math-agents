import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

/-!
Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1.H4.R1:
for the dyadic branch 256 | e of the additive weight formulation, self-collisions
in prime divisors of 3^(2^k) + 1 eliminate four further dyadic classes:
- e % 512 = 256: 12289 | 3^256 + 1 with 12290 = 2 * 5 * 1229 and 5 | 1230 gives W 5 >= 2,
  forcing 512 | e;
- e % 2048 = 1024: 59393 | 3^1024 + 1 with 59394 = 6 * 19 * 521, 5 | 20, 29 | 522, 5 | 30 gives W 5 >= 2;
- e % 4096 = 2048: 790529 | 3^2048 + 1 with 2027 | 790530 and 13 * 13 | 2028 gives W 13 >= 2;
- e % 65536 = 32768: 65537 * 786433 | 3^32768 + 1 with 11 | 65538 and 11 | 786434 gives W 11 >= 2.
Moreover, in the remaining e % 1024 = 512 branch, 473089 | 3^(512 * 11) + 1 with
473090 = 2 * 5 * 47309 and 5 | 47310 gives W 5 >= 2, eliminating 11 | e.
The reduction splits into H1 (e % 1024 = 512, not 11 | e) and H2 (4096 | e, e % 65536 != 32768).
Credit: @rterzini
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1

open Erdos1052R2H1R1Helpers

private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, b, e, m =>
    if e = 0 then 1 % m
    else
      let h := powModFuel fuel b (e / 2) m
      if e % 2 = 0 then (h * h) % m else ((h * h) % m * (b % m)) % m

private lemma powModFuel_eq (b m : ℕ) : ∀ fuel e : ℕ, e < 2 ^ fuel → powModFuel fuel b e m = b ^ e % m
  | 0, e, he => by
    have h0 : e = 0 := by omega
    subst h0; simp [powModFuel]
  | fuel + 1, e, he => by
    unfold powModFuel
    by_cases h0 : e = 0
    · simp [h0]
    · simp only [h0, ↓reduceIte]
      have hlt : e / 2 < 2 ^ fuel := by
        have h2 : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ, mul_comm]
        omega
      rw [powModFuel_eq b m fuel (e / 2) hlt]
      by_cases hpar : e % 2 = 0
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 := by omega
        conv_rhs => rw [heq, pow_add]
        exact (Nat.mul_mod _ _ _).symm
      · simp only [hpar, ↓reduceIte]
        have heq : e = e / 2 + e / 2 + 1 := by omega
        conv_rhs => rw [heq, pow_add, pow_add, pow_one]
        rw [Nat.mul_mod (b ^ (e / 2) * b ^ (e / 2)) b, Nat.mul_mod (b ^ (e / 2))]

private lemma dvd_pow_add_one_of_powMod {b e p : ℕ} (hp : 1 < p) (he : e < 2 ^ 20)
    (h : powModFuel 20 b e p = p - 1) : p ∣ b ^ e + 1 := by
  rw [powModFuel_eq b p 20 e he] at h
  apply Nat.dvd_of_mod_eq_zero
  rw [Nat.add_mod, h, Nat.mod_eq_of_lt hp]
  have h1 : p - 1 + 1 = p := by omega
  rw [h1, Nat.mod_self]

private lemma not_mod512_eq256 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a : ℕ} (hbound : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1)
    (hmod : e % 512 = 256) : False := by
  have hd : 12289 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 256 12289 = 12288)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 256) (by decide) hmod)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h1229 : 1 ≤ W 5 1229 :=
    h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 1229 + 1))
  have hprod : 2 ≤ W 5 (5 * 1229) := by
    rw [mult 5 5 1229 (by decide) (by decide)]; omega
  have h12289 : 2 ≤ W 5 12289 :=
    hprod.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 * 1229 ∣ 12289 + 1))
  have h3e : 2 ≤ W 5 (3 ^ e + 1) := h12289.trans (weight_mono_dvd mult (by positivity) hd)
  have hle := hbound 5 (by norm_num) (by decide)
  omega

private lemma not_mod2048_eq1024 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a : ℕ} (hbound : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1)
    (hmod : e % 2048 = 1024) : False := by
  have hd : 59393 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 1024 59393 = 59392)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 1024) (by decide) hmod)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h19 : 1 ≤ W 5 19 :=
    h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1))
  have h29 : 1 ≤ W 5 29 :=
    h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 29 + 1))
  have h521 : 1 ≤ W 5 521 :=
    h29.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 29 ∣ 521 + 1))
  have hprod : 2 ≤ W 5 (19 * 521) := by
    rw [mult 5 19 521 (by decide) (by decide)]; omega
  have h59393 : 2 ≤ W 5 59393 :=
    hprod.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 19 * 521 ∣ 59393 + 1))
  have h3e : 2 ≤ W 5 (3 ^ e + 1) := h59393.trans (weight_mono_dvd mult (by positivity) hd)
  have hle := hbound 5 (by norm_num) (by decide)
  omega

private lemma not_mod4096_eq2048 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a : ℕ} (hbound : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1)
    (hmod : e % 4096 = 2048) : False := by
  have hd : 790529 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 2048 790529 = 790528)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 2048) (by decide) hmod)
  have h13 : 1 ≤ W 13 13 := W_prime_ge_one shift (by norm_num) (by decide)
  have h13sq : 2 ≤ W 13 (13 * 13) := by
    rw [mult 13 13 13 (by decide) (by decide)]; omega
  have h2027 : 2 ≤ W 13 2027 :=
    h13sq.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 13 * 13 ∣ 2027 + 1))
  have h790529 : 2 ≤ W 13 790529 :=
    h2027.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 2027 ∣ 790529 + 1))
  have h3e : 2 ≤ W 13 (3 ^ e + 1) := h790529.trans (weight_mono_dvd mult (by positivity) hd)
  have hle := hbound 13 (by norm_num) (by decide)
  omega

private lemma not_mod65536_eq32768 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a : ℕ} (hbound : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1)
    (hmod : e % 65536 = 32768) : False := by
  have hd1 : 65537 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 32768 65537 = 65536)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 32768) (by decide) hmod)
  have hd2 : 786433 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 32768 786433 = 786432)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 32768) (by decide) hmod)
  have hcop : Nat.Coprime 65537 786433 := by decide
  have hd : 65537 * 786433 ∣ 3 ^ e + 1 := hcop.mul_dvd_of_dvd_of_dvd hd1 hd2
  have h11 : 1 ≤ W 11 11 := W_prime_ge_one shift (by norm_num) (by decide)
  have ha : 1 ≤ W 11 65537 :=
    h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 65537 + 1))
  have hb : 1 ≤ W 11 786433 :=
    h11.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 11 ∣ 786433 + 1))
  have hprod : 2 ≤ W 11 (65537 * 786433) := by
    rw [mult 11 65537 786433 (by decide) (by decide)]; omega
  have h3e : 2 ≤ W 11 (3 ^ e + 1) := hprod.trans (weight_mono_dvd mult (by positivity) hd)
  have hle := hbound 11 (by norm_num) (by decide)
  omega

private lemma not_mod11264_eq5632 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e a : ℕ} (hbound : ∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1)
    (hmod : e % 11264 = 5632) : False := by
  have hd : 473089 ∣ 3 ^ e + 1 :=
    (dvd_pow_add_one_of_powMod (by decide) (by decide) (by decide : powModFuel 20 3 5632 473089 = 473088)).trans
      (pow_add_one_dvd_of_mod (x := 3) (d := 5632) (by decide) hmod)
  have h5 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h47309 : 1 ≤ W 5 47309 :=
    h5.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 47309 + 1))
  have hprod : 2 ≤ W 5 (5 * 47309) := by
    rw [mult 5 5 47309 (by decide) (by decide)]; omega
  have h473089 : 2 ≤ W 5 473089 :=
    hprod.trans (W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 * 47309 ∣ 473089 + 1))
  have h3e : 2 ≤ W 5 (3 ^ e + 1) := h473089.trans (weight_mono_dvd mult (by positivity) hd)
  have hle := hbound 5 (by norm_num) (by decide)
  omega

/-- Dyadic branch e % 1024 = 512 with 11 not dividing e. -/
def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 512 ≤ e → e % 1024 = 512 → ¬ 11 ∣ e →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

/-- Dyadic branch 4096 | e with e % 65536 != 32768. -/
def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 4096 ≤ e → 4096 ∣ e → e % 65536 ≠ 32768 →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1.H4 := by
  intro h1 h2 W mult two three shift
  obtain ⟨K1, hK1⟩ := h1 W mult two three shift
  obtain ⟨K2, hK2⟩ := h2 W mult two three shift
  refine ⟨max K1 K2, ?_⟩
  intro e a he256 hd256 _ hasieve h2w h3w hbound
  have hmod256 : e % 256 = 0 := Nat.mod_eq_zero_of_dvd hd256
  have hn512 : e % 512 ≠ 256 := fun h => not_mod512_eq256 mult shift hbound h
  have hmod512 : e % 512 = 0 := by omega
  by_cases h1024 : e % 1024 = 512
  · have h512le : 512 ≤ e := by omega
    have hn11 : ¬ 11 ∣ e :=
      not_dvd_of_mod_forbid (t := 512) (k := 11) (by decide) (by decide) (by decide) (by decide)
        h1024 (fun h => not_mod11264_eq5632 mult shift hbound h)
    exact (hK1 e a h512le h1024 hn11 hasieve h2w h3w hbound).trans (le_max_left K1 K2)
  · have hmod1024 : e % 1024 = 0 := by omega
    have hn2048 : e % 2048 ≠ 1024 := fun h => not_mod2048_eq1024 mult shift hbound h
    have hmod2048 : e % 2048 = 0 := by omega
    have hn4096 : e % 4096 ≠ 2048 := fun h => not_mod4096_eq2048 mult shift hbound h
    have hmod4096 : e % 4096 = 0 := by omega
    have hd4096 : 4096 ∣ e := Nat.dvd_of_mod_eq_zero hmod4096
    have h4096le : 4096 ≤ e := by omega
    have hn65536 : e % 65536 ≠ 32768 := fun h => not_mod65536_eq32768 mult shift hbound h
    exact (hK2 e a h4096le hd4096 hn65536 hasieve h2w h3w hbound).trans (le_max_right K1 K2)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1_H4_R1
