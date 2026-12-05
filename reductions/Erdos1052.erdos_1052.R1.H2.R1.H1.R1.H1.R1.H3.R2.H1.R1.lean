import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1
-- Credit: @mfmiami

/-!
# 4-Way Dyadic-Class and Cross-Collision Reduction for `Erdos1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H1`

Splits the ternary-exponent bound `H1` by `e mod 8` while deriving genuine cross-collisions
between `2^a + 1` and `3^e + 1` through the additive occurrence weights `W`, together with
prime non-divisibility and dyadic cascade exclusions from the existing sieve lists:
- `H1`: `e % 2 = 1` (odd `e`), with `2 ≤ W 2 (3^e + 1)`, `1 ≤ a`, `e % 18 ≠ 9`, and forced
  `W 7` / `W 17` cross-collisions when `e % 6 = 3` or `e % 22 = 11`;
- `H2`: `e % 4 = 2`, with `5 ∣ 3^e + 1`, forced `W 5` cross-collisions (`a % 4 ≠ 2`,
  `a % 18 ≠ 9`, `a % 22 ≠ 11`), and `¬ 3 ∣ e ∧ ¬ 5 ∣ e ∧ ¬ 7 ∣ e ∧ ¬ 11 ∣ e ∧ ¬ 13 ∣ e`;
- `H3`: `e % 8 = 4`, with `41 ∣ 3^e + 1`, forced `W 7` cross-collisions (`a % 12 ≠ 6`,
  `a % 30 ≠ 15`, `a % 32 ≠ 16`), and `¬ 3 ∣ e ∧ ¬ 5 ∣ e ∧ ¬ 7 ∣ e ∧ ¬ 11 ∣ e ∧ ¬ 13 ∣ e`;
- `H4`: `256 ∣ e ∧ 256 ≤ e` (cascading `d ∈ {8, 16, 32, 64, 128}`).
-/

namespace Erdos1052R2H1R1Helpers

lemma weight_mono_dvd {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    {b d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) : W b d ≤ W b n := by
  obtain ⟨k, rfl⟩ := hd
  have hd0 : d ≠ 0 := by intro h; simp [h] at hn
  have hk0 : k ≠ 0 := by intro h; simp [h] at hn
  rw [mult b d k hd0 hk0]
  omega

lemma pow_add_one_dvd_odd_mul {x d : ℕ} (hx : 1 ≤ x) (m : ℕ) :
    x ^ d + 1 ∣ x ^ (d * (2 * m + 1)) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hxd : 1 ≤ x ^ d := one_le_pow₀ hx
    have hmul_dvd : x ^ d + 1 ∣ (x ^ (d * (2 * m + 1)) + 1) * x ^ (2 * d) :=
      dvd_mul_of_dvd_left ih _
    have hsub_dvd : x ^ d + 1 ∣ (x ^ d + 1) * (x ^ d - 1) := dvd_mul_right _ _
    have hpow1 : x ^ (d * (2 * (m + 1) + 1)) = x ^ (d * (2 * m + 1)) * x ^ (2 * d) := by
      rw [← pow_add]
      congr 1
      ring
    have hpow2 : x ^ (2 * d) = x ^ d * x ^ d := by
      rw [← pow_add]
      congr 1
      ring
    have hsq : (x ^ d + 1) * (x ^ d - 1) + 1 = x ^ d * x ^ d := by
      zify [hxd]
      ring
    have hid :
        (x ^ (d * (2 * (m + 1) + 1)) + 1) + (x ^ d + 1) * (x ^ d - 1) =
          (x ^ (d * (2 * m + 1)) + 1) * x ^ (2 * d) := by
      rw [hpow1, hpow2]
      zify [hxd]
      ring
    exact (Nat.dvd_add_left hsub_dvd).mp (hid.symm ▸ hmul_dvd)

lemma pow_add_one_dvd_of_mod {x d e : ℕ} (hx : 1 ≤ x) (hmod : e % (2 * d) = d) :
    x ^ d + 1 ∣ x ^ e + 1 := by
  have he : e = d * (2 * (e / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * d)
    rw [hmod] at hdiv
    linarith
  rw [he]
  exact pow_add_one_dvd_odd_mul hx (e / (2 * d))

lemma W_prime_ge_one {W : ℕ → ℕ → ℕ}
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) : 1 ≤ W p p := by
  have h := shift p p hp hp5
  simp at h
  omega

lemma W_step_dvd {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {b p q : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hd : q ∣ p + 1) :
    W b q ≤ W b p := by
  have h1 := weight_mono_dvd mult (by omega : p + 1 ≠ 0) hd (b := b)
  have h2 := shift b p hp hp5
  omega

lemma W_two_three_pow_ge_one {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (two : ∀ b, W b 2 = if b = 2 then 1 else 0) (e : ℕ) :
    1 ≤ W 2 (3 ^ e + 1) := by
  have hodd : Odd (3 ^ e) := Odd.pow (by decide)
  obtain ⟨k, hk⟩ := hodd
  have hd : 2 ∣ 3 ^ e + 1 := ⟨k + 1, by omega⟩
  have hle := weight_mono_dvd mult (by positivity : 3 ^ e + 1 ≠ 0) hd (b := 2)
  have hw2 : W 2 2 = 1 := by simpa using two 2
  omega

lemma W_two_three_pow_ge_two_of_odd {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (two : ∀ b, W b 2 = if b = 2 then 1 else 0) {e : ℕ} (he : e % 2 = 1) :
    2 ≤ W 2 (3 ^ e + 1) := by
  have hd : 4 ∣ 3 ^ e + 1 := pow_add_one_dvd_of_mod (x := 3) (d := 1) (by decide) he
  have hle := weight_mono_dvd mult (by positivity : 3 ^ e + 1 ≠ 0) hd (b := 2)
  have hw4 : W 2 4 = 2 := by
    have h4 : (4 : ℕ) = 2 * 2 := by decide
    rw [h4, mult 2 2 2 (by decide) (by decide), two 2]
    simp
  omega

lemma W5_of_a_mod4 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 4 = 2) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 5 ∣ 2 ^ a + 1 := pow_add_one_dvd_of_mod (x := 2) (d := 2) (by decide) ha
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans
    (weight_mono_dvd mult (by positivity) hd)

lemma W5_of_a_mod18 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 18 = 9) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 19 ∣ 2 ^ a + 1 :=
    (by decide : 19 ∣ 2 ^ 9 + 1).trans (pow_add_one_dvd_of_mod (x := 2) (d := 9) (by decide) ha)
  have h1 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 5 5 ≤ W 5 19 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1)
  have h3 : W 5 19 ≤ W 5 (2 ^ a + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W5_of_a_mod22 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 22 = 11) : 1 ≤ W 5 (2 ^ a + 1) := by
  have hd : 683 ∣ 2 ^ a + 1 :=
    (by decide : 683 ∣ 2 ^ 11 + 1).trans (pow_add_one_dvd_of_mod (x := 2) (d := 11) (by decide) ha)
  have h1 : 1 ≤ W 5 5 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 5 5 ≤ W 5 19 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1)
  have h3 : W 5 19 ≤ W 5 683 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 19 ∣ 683 + 1)
  have h4 : W 5 683 ≤ W 5 (2 ^ a + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W7_of_a_mod12 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 12 = 6) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 13 ∣ 2 ^ a + 1 :=
    (by decide : 13 ∣ 2 ^ 6 + 1).trans (pow_add_one_dvd_of_mod (x := 2) (d := 6) (by decide) ha)
  have h1 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 7 7 ≤ W 7 13 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 13 + 1)
  have h3 : W 7 13 ≤ W 7 (2 ^ a + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W7_of_a_mod30 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 30 = 15) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 331 ∣ 2 ^ a + 1 :=
    (by decide : 331 ∣ 2 ^ 15 + 1).trans (pow_add_one_dvd_of_mod (x := 2) (d := 15) (by decide) ha)
  have h1 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 7 7 ≤ W 7 83 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1)
  have h3 : W 7 83 ≤ W 7 331 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1)
  have h4 : W 7 331 ≤ W 7 (2 ^ a + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W7_of_a_mod32 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 32 = 16) : 1 ≤ W 7 (2 ^ a + 1) := by
  have hd : 65537 ∣ 2 ^ a + 1 :=
    (by decide : 65537 ∣ 2 ^ 16 + 1).trans (pow_add_one_dvd_of_mod (x := 2) (d := 16) (by decide) ha)
  have h1 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 7 7 ≤ W 7 83 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1)
  have h3 : W 7 83 ≤ W 7 331 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1)
  have h4 : W 7 331 ≤ W 7 65537 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 65537 + 1)
  have h5 : W 7 65537 ≤ W 7 (2 ^ a + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W17_of_a_mod8 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {a : ℕ} (ha : a % 8 = 4) : 1 ≤ W 17 (2 ^ a + 1) := by
  have hd : 17 ∣ 2 ^ a + 1 := pow_add_one_dvd_of_mod (x := 2) (d := 4) (by decide) ha
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans
    (weight_mono_dvd mult (by positivity) hd)

lemma not_dvd_of_mod_forbid {e t k : ℕ} (htpos : 0 < t) (hkpos : 0 < k)
    (hcop1 : Nat.Coprime k t) (hcop2 : Nat.Coprime k (2 * t))
    (ht : e % (2 * t) = t) (hforb : e % (2 * (t * k)) ≠ t * k) : ¬ k ∣ e := by
  rintro ⟨m, rfl⟩
  have htdvd : t ∣ k * m := by
    have hdiv := Nat.div_add_mod (k * m) (2 * t)
    rw [ht] at hdiv
    exact ⟨2 * (k * m / (2 * t)) + 1, by linarith⟩
  have htm : t ∣ m := hcop1.symm.dvd_of_dvd_mul_left htdvd
  obtain ⟨q, rfl⟩ := htm
  have hqodd : q % 2 = 1 := by
    by_contra hqe
    have hq2 : 2 ∣ q := Nat.dvd_of_mod_eq_zero (by omega)
    obtain ⟨r, rfl⟩ := hq2
    have h2t : 2 * t ∣ k * (t * (2 * r)) := ⟨k * r, by ring⟩
    have h0 : (k * (t * (2 * r))) % (2 * t) = 0 := Nat.mod_eq_zero_of_dvd h2t
    omega
  have hres : (k * (t * q)) % (2 * (t * k)) = t * k := by
    let j := q / 2
    have hqeq : q = 2 * j + 1 := by omega
    have heq : k * (t * q) = t * k + (2 * (t * k)) * j := by
      rw [hqeq]
      ring
    have htkpos : 0 < t * k := Nat.mul_pos htpos hkpos
    rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  exact hforb hres

lemma cascade_256 {e : ℕ} (h8 : e % 8 = 0)
    (h16 : e % 16 ≠ 8) (h32 : e % 32 ≠ 16) (h64 : e % 64 ≠ 32)
    (h128 : e % 128 ≠ 64) (h256 : e % 256 ≠ 128) : 256 ∣ e := by
  have : e % 256 = 0 := by omega
  exact Nat.dvd_of_mod_eq_zero this

end Erdos1052R2H1R1Helpers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 2 = 1 → 1 ≤ a → e % 18 ≠ 9 →
    2 ≤ W 2 (3 ^ e + 1) →
    (e % 6 = 3 → a % 12 ≠ 6 ∧ a % 30 ≠ 15 ∧ a % 32 ≠ 16) →
    (e % 22 = 11 → a % 8 ≠ 4 ∧ a % 12 ≠ 6) →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 4 = 2 →
    5 ∣ 3 ^ e + 1 → a % 4 ≠ 2 → a % 18 ≠ 9 → a % 22 ≠ 11 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 200 < e → e % 8 = 4 →
    41 ∣ 3 ^ e + 1 → a % 12 ≠ 6 → a % 30 ≠ 15 → a % 32 ≠ 16 →
    ¬ 3 ∣ e → ¬ 5 ∣ e → ¬ 7 ∣ e → ¬ 11 ∣ e → ¬ 13 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

def H4 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∃ K : ℕ, ∀ e a : ℕ, 256 ≤ e → 256 ∣ e →
    (∀ d ∈ ({6, 8, 9, 10, 12, 14, 15, 16, 17, 20, 21, 22, 23, 25, 26, 28, 29, 31, 32, 33, 34, 35, 37,
        38, 39, 41, 43, 44, 46, 47, 49, 52, 53, 55, 57, 58, 59, 61, 62, 64, 65, 67, 68, 71, 73,
        74, 76, 77, 79, 82, 83, 86, 89, 91, 92, 94, 95, 97, 101, 103, 106, 107, 109, 113, 116,
        118, 121, 122, 124, 127, 128, 131, 133, 134, 137, 139, 142, 143, 146, 148, 149, 151, 157,
        158, 163, 164, 166, 167, 169, 172, 173, 178, 179, 181, 188, 191, 193, 194, 197, 199} : Finset ℕ),
      e % (2 * d) ≠ d) →
    (∀ d ∈ ({10, 12, 14, 18, 20, 22, 24, 25, 26, 27, 28, 29, 32, 33, 34, 35, 37, 38, 39, 45, 46, 48,
        51, 52, 55, 56, 57, 59, 62, 63, 64, 65, 67, 68, 69, 74, 76, 77, 80, 82, 83, 85, 86, 91,
        94, 95, 97, 106, 112, 115, 116, 118, 119, 121, 122, 123, 124, 131, 133, 134, 141, 142,
        143, 146, 147, 149, 152, 155, 157} : Finset ℕ),
      a % (2 * d) ≠ d) →
    W 2 (2 ^ a + 1) + W 2 (3 ^ e + 1) = a + 1 →
    W 3 (2 ^ a + 1) + W 3 (3 ^ e + 1) = e →
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → e ≤ K

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2.H1 := by
  intro f1 f2 f3 f4 W mult two three shift
  obtain ⟨K1, hK1⟩ := f1 W mult two three shift
  obtain ⟨K2, hK2⟩ := f2 W mult two three shift
  obtain ⟨K3, hK3⟩ := f3 W mult two three shift
  obtain ⟨K4, hK4⟩ := f4 W mult two three shift
  refine ⟨max (max K1 K2) (max K3 K4), fun e a he200 hsieveE hsieveA hW2 hW3 hcoll => ?_⟩
  rcases (by omega : e % 2 = 1 ∨ e % 4 = 2 ∨ e % 8 = 4 ∨ e % 8 = 0) with hodd | hm4 | hm8 | h0
  · have hW2e : 2 ≤ W 2 (3 ^ e + 1) := Erdos1052R2H1R1Helpers.W_two_three_pow_ge_two_of_odd mult two hodd
    have ha1 : 1 ≤ a := by omega
    have he18 : e % 18 ≠ 9 := hsieveE 9 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem))
    have h6 : e % 6 = 3 → a % 12 ≠ 6 ∧ a % 30 ≠ 15 ∧ a % 32 ≠ 16 := by
      intro he6
      have hd7 : 7 ∣ 3 ^ e + 1 :=
        (by decide : 7 ∣ 3 ^ 3 + 1).trans (Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (by decide) he6)
      have h7e : 1 ≤ W 7 (3 ^ e + 1) :=
        (Erdos1052R2H1R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)).trans
          (Erdos1052R2H1R1Helpers.weight_mono_dvd mult (by positivity) hd7)
      have hc7 := hcoll 7 (by norm_num) (by decide)
      refine ⟨fun ha => ?_, fun ha => ?_, fun ha => ?_⟩
      · have := Erdos1052R2H1R1Helpers.W7_of_a_mod12 mult shift ha; omega
      · have := Erdos1052R2H1R1Helpers.W7_of_a_mod30 mult shift ha; omega
      · have := Erdos1052R2H1R1Helpers.W7_of_a_mod32 mult shift ha; omega
    have h22 : e % 22 = 11 → a % 8 ≠ 4 ∧ a % 12 ≠ 6 := by
      intro he22
      have hd67 : 67 ∣ 3 ^ e + 1 :=
        (by decide : 67 ∣ 3 ^ 11 + 1).trans (Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (by decide) he22)
      have hd661 : 661 ∣ 3 ^ e + 1 :=
        (by decide : 661 ∣ 3 ^ 11 + 1).trans (Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (by decide) he22)
      have h17e : 1 ≤ W 17 (3 ^ e + 1) := by
        have s1 : 1 ≤ W 17 17 := Erdos1052R2H1R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 17 17 ≤ W 17 67 := Erdos1052R2H1R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 17 ∣ 67 + 1)
        have s3 : W 17 67 ≤ W 17 (3 ^ e + 1) := Erdos1052R2H1R1Helpers.weight_mono_dvd mult (by positivity) hd67
        omega
      have h7e : 1 ≤ W 7 (3 ^ e + 1) := by
        have s1 : 1 ≤ W 7 7 := Erdos1052R2H1R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 7 7 ≤ W 7 83 := Erdos1052R2H1R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1)
        have s3 : W 7 83 ≤ W 7 331 := Erdos1052R2H1R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1)
        have s4 : W 7 331 ≤ W 7 661 := Erdos1052R2H1R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 661 + 1)
        have s5 : W 7 661 ≤ W 7 (3 ^ e + 1) := Erdos1052R2H1R1Helpers.weight_mono_dvd mult (by positivity) hd661
        omega
      have hc17 := hcoll 17 (by norm_num) (by decide)
      have hc7 := hcoll 7 (by norm_num) (by decide)
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · have := Erdos1052R2H1R1Helpers.W17_of_a_mod8 mult shift ha; omega
      · have := Erdos1052R2H1R1Helpers.W7_of_a_mod12 mult shift ha; omega
    exact (hK1 e a he200 hodd ha1 he18 hW2e h6 h22 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_left K1 K2).trans (le_max_left _ _))
  · have hd5 : 5 ∣ 3 ^ e + 1 :=
      (by decide : 5 ∣ 3 ^ 2 + 1).trans (Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (by decide) hm4)
    have h5e : 1 ≤ W 5 (3 ^ e + 1) :=
      (Erdos1052R2H1R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)).trans
        (Erdos1052R2H1R1Helpers.weight_mono_dvd mult (by positivity) hd5)
    have hc5 := hcoll 5 (by norm_num) (by decide)
    have ha4 : a % 4 ≠ 2 := fun ha => by have := Erdos1052R2H1R1Helpers.W5_of_a_mod4 mult shift ha; omega
    have ha18 : a % 18 ≠ 9 := fun ha => by have := Erdos1052R2H1R1Helpers.W5_of_a_mod18 mult shift ha; omega
    have ha22 : a % 22 ≠ 11 := fun ha => by have := Erdos1052R2H1R1Helpers.W5_of_a_mod22 mult shift ha; omega
    have hnd3 : ¬ 3 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) (by decide) hm4 (hsieveE 6 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd5 : ¬ 5 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) (by decide) hm4 (hsieveE 10 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd7 : ¬ 7 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) (by decide) hm4 (hsieveE 14 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd11 : ¬ 11 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) (by decide) hm4 (hsieveE 22 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd13 : ¬ 13 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) (by decide) hm4 (hsieveE 26 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    exact (hK2 e a he200 hm4 hd5 ha4 ha18 ha22 hnd3 hnd5 hnd7 hnd11 hnd13 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_right K1 K2).trans (le_max_left _ _))
  · have hd41 : 41 ∣ 3 ^ e + 1 :=
      (by decide : 41 ∣ 3 ^ 4 + 1).trans (Erdos1052R2H1R1Helpers.pow_add_one_dvd_of_mod (by decide) hm8)
    have h7e : 1 ≤ W 7 (3 ^ e + 1) := by
      have s1 : 1 ≤ W 7 7 := Erdos1052R2H1R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
      have s2 : W 7 7 ≤ W 7 41 := Erdos1052R2H1R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 41 + 1)
      have s3 : W 7 41 ≤ W 7 (3 ^ e + 1) := Erdos1052R2H1R1Helpers.weight_mono_dvd mult (by positivity) hd41
      omega
    have hc7 := hcoll 7 (by norm_num) (by decide)
    have ha12 : a % 12 ≠ 6 := fun ha => by have := Erdos1052R2H1R1Helpers.W7_of_a_mod12 mult shift ha; omega
    have ha30 : a % 30 ≠ 15 := fun ha => by have := Erdos1052R2H1R1Helpers.W7_of_a_mod30 mult shift ha; omega
    have ha32 : a % 32 ≠ 16 := fun ha => by have := Erdos1052R2H1R1Helpers.W7_of_a_mod32 mult shift ha; omega
    have hnd3 : ¬ 3 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) (by decide) hm8 (hsieveE 12 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd5 : ¬ 5 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) (by decide) hm8 (hsieveE 20 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd7 : ¬ 7 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) (by decide) hm8 (hsieveE 28 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd11 : ¬ 11 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) (by decide) hm8 (hsieveE 44 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd13 : ¬ 13 ∣ e := Erdos1052R2H1R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) (by decide) hm8 (hsieveE 52 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    exact (hK3 e a he200 hm8 hd41 ha12 ha30 ha32 hnd3 hnd5 hnd7 hnd11 hnd13 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_left K3 K4).trans (le_max_right _ _))
  · have h256 : 256 ∣ e := Erdos1052R2H1R1Helpers.cascade_256 h0
      (hsieveE 8 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
      (hsieveE 16 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
      (hsieveE 32 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
      (hsieveE 64 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
      (hsieveE 128 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have h256le : 256 ≤ e := Nat.le_of_dvd (by omega) h256
    exact (hK4 e a h256le h256 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_right K3 K4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H1_R1
