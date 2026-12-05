import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2
-- Credit: @mfmiami

/-!
# 4-Way Dyadic-Class and Cross-Collision Reduction for `Erdos1052.R1.H2.R1.H1.R1.H1.R1.H3.R2.H2`

Splits the fixed-`e` binary-exponent bound `H2` by `a mod 8` while proving genuine
cross-collisions between `2^a + 1` and `3^e + 1` through the additive occurrence weights `W`,
prime non-divisibility on `a`, and the dyadic cascade `8 ∣ a → a % 16 = 8 ∨ a % 32 = 16 ∨ 128 ∣ a`:
- `H1`: `a % 2 = 1` (odd `a`), with `3 ∣ 2^a + 1`, `1 ≤ W 3 (2^a + 1)`, `W 3 (3^e + 1) < e`,
  and forced cross-collisions when `a % 18 = 9`, `a % 22 = 11`, or `a % 30 = 15`;
- `H2`: `a % 4 = 2`, with `5 ∣ 2^a + 1`, forced `W 5` cross-collision `e % 4 ≠ 2`,
  and `¬ 5 ∣ a ∧ ¬ 7 ∣ a ∧ ¬ 9 ∣ a ∧ ¬ 11 ∣ a ∧ ¬ 13 ∣ a`;
- `H3`: `a % 8 = 4`, with `17 ∣ 2^a + 1`, forced `W 17` cross-collision `e % 22 ≠ 11`,
  and `¬ 3 ∣ a ∧ ¬ 5 ∣ a ∧ ¬ 7 ∣ a ∧ ¬ 13 ∣ a`;
- `H4`: `8 ∣ a` with `a % 16 = 8 ∨ a % 32 = 16 ∨ 128 ∣ a`, plus forced `W 7` cross-collisions
  and non-divisibility (`¬ 3 ∣ a ∧ ¬ 5 ∣ a ∧ ¬ 7 ∣ a`) when `a % 32 = 16`, and `¬ 3 ∣ a ∧ ¬ 7 ∣ a`
  when `a % 16 = 8`.
-/

namespace Erdos1052R2H2R1Helpers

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

lemma W5_of_e_mod4 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 4 = 2) : 1 ≤ W 5 (3 ^ e + 1) := by
  have hd : 5 ∣ 3 ^ e + 1 :=
    (by decide : 5 ∣ 3 ^ 2 + 1).trans (pow_add_one_dvd_of_mod (x := 3) (d := 2) (by decide) he)
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans
    (weight_mono_dvd mult (by positivity) hd)

lemma W7_of_e_mod6 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 6 = 3) : 1 ≤ W 7 (3 ^ e + 1) := by
  have hd : 7 ∣ 3 ^ e + 1 :=
    (by decide : 7 ∣ 3 ^ 3 + 1).trans (pow_add_one_dvd_of_mod (x := 3) (d := 3) (by decide) he)
  exact (W_prime_ge_one shift (by norm_num) (by decide)).trans
    (weight_mono_dvd mult (by positivity) hd)

lemma W7_of_e_mod8 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 8 = 4) : 1 ≤ W 7 (3 ^ e + 1) := by
  have hd : 41 ∣ 3 ^ e + 1 :=
    (by decide : 41 ∣ 3 ^ 4 + 1).trans (pow_add_one_dvd_of_mod (x := 3) (d := 4) (by decide) he)
  have h1 : 1 ≤ W 7 7 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 7 7 ≤ W 7 41 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 41 + 1)
  have h3 : W 7 41 ≤ W 7 (3 ^ e + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma W17_of_e_mod22 {W : ℕ → ℕ → ℕ}
    (mult : ∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y)
    (shift : ∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0)
    {e : ℕ} (he : e % 22 = 11) : 1 ≤ W 17 (3 ^ e + 1) := by
  have hd : 67 ∣ 3 ^ e + 1 :=
    (by decide : 67 ∣ 3 ^ 11 + 1).trans (pow_add_one_dvd_of_mod (x := 3) (d := 11) (by decide) he)
  have h1 : 1 ≤ W 17 17 := W_prime_ge_one shift (by norm_num) (by decide)
  have h2 : W 17 17 ≤ W 17 67 := W_step_dvd mult shift (by norm_num) (by decide) (by decide : 17 ∣ 67 + 1)
  have h3 : W 17 67 ≤ W 17 (3 ^ e + 1) := weight_mono_dvd mult (by positivity) hd
  omega

lemma not_dvd_of_mod_forbid {a t k : ℕ} (htpos : 0 < t) (hkpos : 0 < k)
    (hcop1 : Nat.Coprime k t)
    (ht : a % (2 * t) = t) (hforb : a % (2 * (t * k)) ≠ t * k) : ¬ k ∣ a := by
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

lemma cascade_128 {a : ℕ} (h8 : a % 8 = 0) (h64 : a % 64 ≠ 32) (h128 : a % 128 ≠ 64) :
    a % 16 = 8 ∨ a % 32 = 16 ∨ 128 ∣ a := by
  by_cases h16 : a % 16 = 8
  · exact Or.inl h16
  · by_cases h32 : a % 32 = 16
    · exact Or.inr (Or.inl h32)
    · exact Or.inr (Or.inr (Nat.dvd_of_mod_eq_zero (by omega)))

end Erdos1052R2H2R1Helpers

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1

def H1 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 2 = 1 →
    3 ∣ 2 ^ a + 1 → 1 ≤ W 3 (2 ^ a + 1) → W 3 (3 ^ e + 1) < e →
    (a % 18 = 9 → e % 4 ≠ 2) →
    (a % 22 = 11 → e % 4 ≠ 2) →
    (a % 30 = 15 → e % 6 ≠ 3 ∧ e % 8 ≠ 4) →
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
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

def H2 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 4 = 2 →
    5 ∣ 2 ^ a + 1 → e % 4 ≠ 2 →
    ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 9 ∣ a → ¬ 11 ∣ a → ¬ 13 ∣ a →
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
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

def H3 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → a % 8 = 4 →
    17 ∣ 2 ^ a + 1 → e % 22 ≠ 11 →
    ¬ 3 ∣ a → ¬ 5 ∣ a → ¬ 7 ∣ a → ¬ 13 ∣ a →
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
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

def H4 : Prop :=
  ∀ W : ℕ → ℕ → ℕ,
    (∀ b x y, x ≠ 0 → y ≠ 0 → W b (x * y) = W b x + W b y) →
    (∀ b, W b 2 = if b = 2 then 1 else 0) →
    (∀ b, W b 3 = if b = 3 then 1 else 0) →
    (∀ b p, p.Prime → 5 ≤ p → W b p = W b (p + 1) + if b = p then 1 else 0) →
    ∀ e : ℕ, ∃ B : ℕ, ∀ a : ℕ, 200 < e → 8 ∣ a →
    (a % 16 = 8 ∨ a % 32 = 16 ∨ 128 ∣ a) →
    (a % 16 = 8 → ¬ 3 ∣ a ∧ ¬ 7 ∣ a) →
    (a % 32 = 16 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 ∧ ¬ 3 ∣ a ∧ ¬ 5 ∣ a ∧ ¬ 7 ∣ a) →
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
    (∀ p, p.Prime → 5 ≤ p → W p (2 ^ a + 1) + W p (3 ^ e + 1) ≤ 1) → a ≤ B

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro f1 f2 f3 f4 W mult two three shift e
  obtain ⟨B1, hB1⟩ := f1 W mult two three shift e
  obtain ⟨B2, hB2⟩ := f2 W mult two three shift e
  obtain ⟨B3, hB3⟩ := f3 W mult two three shift e
  obtain ⟨B4, hB4⟩ := f4 W mult two three shift e
  refine ⟨max (max B1 B2) (max B3 B4), fun a he200 hsieveE hsieveA hW2 hW3 hcoll => ?_⟩
  rcases (by omega : a % 2 = 1 ∨ a % 4 = 2 ∨ a % 8 = 4 ∨ a % 8 = 0) with hodd | hm4 | hm8 | h0
  · have hd3 : 3 ∣ 2 ^ a + 1 :=
      Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (x := 2) (d := 1) (by decide) hodd
    have hW3a : 1 ≤ W 3 (2 ^ a + 1) := by
      have h1 := Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity : 2 ^ a + 1 ≠ 0) hd3 (b := 3)
      have h3 : W 3 3 = 1 := by simpa using three 3
      omega
    have hW3lt : W 3 (3 ^ e + 1) < e := by omega
    have ha18 : a % 18 = 9 → e % 4 ≠ 2 := by
      intro ha he4
      have hd19 : 19 ∣ 2 ^ a + 1 :=
        (by decide : 19 ∣ 2 ^ 9 + 1).trans (Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (by decide) ha)
      have h5a : 1 ≤ W 5 (2 ^ a + 1) := by
        have s1 : 1 ≤ W 5 5 := Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 5 5 ≤ W 5 19 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1)
        have s3 : W 5 19 ≤ W 5 (2 ^ a + 1) := Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd19
        omega
      have h5e := Erdos1052R2H2R1Helpers.W5_of_e_mod4 mult shift he4
      have hc5 := hcoll 5 (by norm_num) (by decide)
      omega
    have ha22 : a % 22 = 11 → e % 4 ≠ 2 := by
      intro ha he4
      have hd683 : 683 ∣ 2 ^ a + 1 :=
        (by decide : 683 ∣ 2 ^ 11 + 1).trans (Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (by decide) ha)
      have h5a : 1 ≤ W 5 (2 ^ a + 1) := by
        have s1 : 1 ≤ W 5 5 := Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 5 5 ≤ W 5 19 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 5 ∣ 19 + 1)
        have s3 : W 5 19 ≤ W 5 683 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 19 ∣ 683 + 1)
        have s4 : W 5 683 ≤ W 5 (2 ^ a + 1) := Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd683
        omega
      have h5e := Erdos1052R2H2R1Helpers.W5_of_e_mod4 mult shift he4
      have hc5 := hcoll 5 (by norm_num) (by decide)
      omega
    have ha30 : a % 30 = 15 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 := by
      intro ha
      have hd331 : 331 ∣ 2 ^ a + 1 :=
        (by decide : 331 ∣ 2 ^ 15 + 1).trans (Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (by decide) ha)
      have h7a : 1 ≤ W 7 (2 ^ a + 1) := by
        have s1 : 1 ≤ W 7 7 := Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 7 7 ≤ W 7 83 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1)
        have s3 : W 7 83 ≤ W 7 331 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1)
        have s4 : W 7 331 ≤ W 7 (2 ^ a + 1) := Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd331
        omega
      have hc7 := hcoll 7 (by norm_num) (by decide)
      refine ⟨fun he => ?_, fun he => ?_⟩
      · have := Erdos1052R2H2R1Helpers.W7_of_e_mod6 mult shift he; omega
      · have := Erdos1052R2H2R1Helpers.W7_of_e_mod8 mult shift he; omega
    exact (hB1 a he200 hodd hd3 hW3a hW3lt ha18 ha22 ha30 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_left B1 B2).trans (le_max_left _ _))
  · have hd5 : 5 ∣ 2 ^ a + 1 :=
      Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (x := 2) (d := 2) (by decide) hm4
    have h5a : 1 ≤ W 5 (2 ^ a + 1) :=
      (Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)).trans
        (Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd5)
    have hc5 := hcoll 5 (by norm_num) (by decide)
    have he4 : e % 4 ≠ 2 := fun he => by have := Erdos1052R2H2R1Helpers.W5_of_e_mod4 mult shift he; omega
    have hnd5 : ¬ 5 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) hm4 (hsieveA 10 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd7 : ¬ 7 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) hm4 (hsieveA 14 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd9 : ¬ 9 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) hm4 (hsieveA 18 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd11 : ¬ 11 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) hm4 (hsieveA 22 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd13 : ¬ 13 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 2) (by decide) (by decide) (by decide) hm4 (hsieveA 26 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    exact (hB2 a he200 hm4 hd5 he4 hnd5 hnd7 hnd9 hnd11 hnd13 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_right B1 B2).trans (le_max_left _ _))
  · have hd17 : 17 ∣ 2 ^ a + 1 :=
      Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (x := 2) (d := 4) (by decide) hm8
    have h17a : 1 ≤ W 17 (2 ^ a + 1) :=
      (Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)).trans
        (Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd17)
    have hc17 := hcoll 17 (by norm_num) (by decide)
    have he22 : e % 22 ≠ 11 := fun he => by have := Erdos1052R2H2R1Helpers.W17_of_e_mod22 mult shift he; omega
    have hnd3 : ¬ 3 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) hm8 (hsieveA 12 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd5 : ¬ 5 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) hm8 (hsieveA 20 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd7 : ¬ 7 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) hm8 (hsieveA 28 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have hnd13 : ¬ 13 ∣ a := Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 4) (by decide) (by decide) (by decide) hm8 (hsieveA 52 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    exact (hB3 a he200 hm8 hd17 he22 hnd3 hnd5 hnd7 hnd13 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_left B3 B4).trans (le_max_right _ _))
  · have h8dvd : 8 ∣ a := Nat.dvd_of_mod_eq_zero h0
    have hcas := Erdos1052R2H2R1Helpers.cascade_128 h0
      (hsieveA 32 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
      (hsieveA 64 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))
    have h16 : a % 16 = 8 → ¬ 3 ∣ a ∧ ¬ 7 ∣ a := fun hm16 =>
      ⟨Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 8) (by decide) (by decide) (by decide) hm16 (hsieveA 24 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem))),
       Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 8) (by decide) (by decide) (by decide) hm16 (hsieveA 56 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))⟩
    have h32 : a % 32 = 16 → e % 6 ≠ 3 ∧ e % 8 ≠ 4 ∧ ¬ 3 ∣ a ∧ ¬ 5 ∣ a ∧ ¬ 7 ∣ a := by
      intro hm32
      have hd65537 : 65537 ∣ 2 ^ a + 1 :=
        Erdos1052R2H2R1Helpers.pow_add_one_dvd_of_mod (x := 2) (d := 16) (by decide) hm32
      have h7a : 1 ≤ W 7 (2 ^ a + 1) := by
        have s1 : 1 ≤ W 7 7 := Erdos1052R2H2R1Helpers.W_prime_ge_one shift (by norm_num) (by decide)
        have s2 : W 7 7 ≤ W 7 83 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 7 ∣ 83 + 1)
        have s3 : W 7 83 ≤ W 7 331 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 83 ∣ 331 + 1)
        have s4 : W 7 331 ≤ W 7 65537 := Erdos1052R2H2R1Helpers.W_step_dvd mult shift (by norm_num) (by decide) (by decide : 331 ∣ 65537 + 1)
        have s5 : W 7 65537 ≤ W 7 (2 ^ a + 1) := Erdos1052R2H2R1Helpers.weight_mono_dvd mult (by positivity) hd65537
        omega
      have hc7 := hcoll 7 (by norm_num) (by decide)
      refine ⟨fun he => ?_, fun he => ?_,
        Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 16) (by decide) (by decide) (by decide) hm32 (hsieveA 48 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem))),
        Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 16) (by decide) (by decide) (by decide) hm32 (hsieveA 80 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem))),
        Erdos1052R2H2R1Helpers.not_dvd_of_mod_forbid (t := 16) (by decide) (by decide) (by decide) hm32 (hsieveA 112 (by repeat (first | exact Finset.mem_insert_self _ _ | apply Finset.mem_insert_of_mem)))⟩
      · have := Erdos1052R2H2R1Helpers.W7_of_e_mod6 mult shift he; omega
      · have := Erdos1052R2H2R1Helpers.W7_of_e_mod8 mult shift he; omega
    exact (hB4 a he200 h8dvd hcas h16 h32 hsieveE hsieveA hW2 hW3 hcoll).trans
      ((le_max_right B3 B4).trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H3_R2_H2_R1
