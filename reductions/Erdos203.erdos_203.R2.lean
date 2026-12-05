import FormalConjectures.ErdosProblems.«203»

-- Reduction Erdos203.erdos_203.R2
-- Credit: @sntntHb (thanks to @LDJAI for task-board notes on Filaseta-Finch-Kozek hybrid power coverings)

namespace OMA.R_Erdos203_erdos_203_R2

def H1 : Prop :=
  ∃ (D n : ℕ) (p a b alpha beta r : Fin n → ℕ),
    1 ≤ D ∧
    (∀ i, (p i).Prime) ∧
    (∀ i, ¬ p i ∣ 6) ∧
    Function.Injective p ∧
    (∀ i, 0 < a i) ∧
    (∀ i, 0 < b i) ∧
    (∀ i, p i ∣ 2 ^ alpha i * 3 ^ beta i * r i ^ D + 1) ∧
    (∀ i, ∀ k : ℕ, k ≡ alpha i [MOD a i] → 2 ^ k ≡ 2 ^ alpha i [MOD p i]) ∧
    (∀ i, ∀ l : ℕ, l ≡ beta i [MOD b i] → 3 ^ l ≡ 3 ^ beta i [MOD p i]) ∧
    (∀ k l : ℕ, 1 ≤ k →
      (∃ d : ℕ, Odd d ∧ 3 ≤ d ∧ d ∣ D ∧ d ∣ k ∧ d ∣ l) ∨
      (4 ∣ D ∧ k % 4 = 2 ∧ 4 ∣ l) ∨
      (∃ i : Fin n, k ≡ alpha i [MOD a i] ∧ l ≡ beta i [MOD b i]))

def H2 : Prop :=
  ∀ (D n : ℕ) (p alpha beta r : Fin n → ℕ),
    1 ≤ D →
    (∀ i, (p i).Prime) →
    (∀ i, ¬ p i ∣ 6) →
    Function.Injective p →
    (∀ i, p i ∣ 2 ^ alpha i * 3 ^ beta i * r i ^ D + 1) →
    ∃ x : ℕ, 5 ≤ x ∧ x.Coprime 6 ∧
      (∀ i, p i < x ^ D) ∧
      (∀ i, p i ∣ 2 ^ alpha i * 3 ^ beta i * x ^ D + 1)

lemma odd_pow_add_one_dvd (x t : ℕ) : x + 1 ∣ x ^ (2 * t + 1) + 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨q, hq⟩
    have hz : ((x ^ (2 * (t + 1) + 1) + 1 : ℕ) : ℤ) =
        (x + 1 : ℤ) * ((x : ℤ) ^ 2 * q - ((x : ℤ) - 1)) := by
      have hqz : ((x ^ (2 * t + 1) + 1 : ℕ) : ℤ) = ((x + 1 : ℕ) : ℤ) * q := by exact_mod_cast hq
      push_cast at hqz ⊢
      linear_combination (x : ℤ) ^ 2 * hqz
    exact Int.ofNat_dvd.1 ⟨(x : ℤ) ^ 2 * q - ((x : ℤ) - 1), hz⟩

lemma not_prime_of_proper_dvd {N d : ℕ} (hd1 : 1 < d) (hdN : d < N) (hdvd : d ∣ N) :
    ¬ N.Prime := fun hp => by
  rcases hp.eq_one_or_self_of_dvd d hdvd with rfl | rfl <;> omega

theorem main : H1 → H2 → type_of% @Erdos203.erdos_203 := by
  rintro ⟨D, n, p, a, b, alpha, beta, r, hD, hp, hp6, hinj, _, _, hrdiv, hper2, hper3, hcov⟩ h2
  obtain ⟨x, hx5, hx6, hxgt, hxdiv⟩ := h2 D n p alpha beta r hD hp hp6 hinj hrdiv
  have hm6 : (x ^ D).Coprime 6 := hx6.pow_left D
  have hxD5 : 5 ≤ x ^ D := by
    calc 5 ≤ x ^ 1 := by simpa using hx5
      _ ≤ x ^ D := Nat.pow_le_pow_right (by omega) hD
  refine ⟨x ^ D, hm6, fun k l => ?_⟩
  by_cases hk0 : k = 0
  · subst hk0
    have hodd_xD : Odd (x ^ D) :=
      Nat.odd_iff.2 (by
        have h2cop : (x ^ D).Coprime 2 := hm6.coprime_dvd_right (by decide : 2 ∣ 6)
        exact Nat.coprime_two_right.1 h2cop |> Nat.odd_iff.1)
    have hodd_3 : Odd (3 ^ l) := Odd.pow (by decide)
    rcases hodd_3.mul hodd_xD with ⟨u, hu⟩
    refine not_prime_of_proper_dvd (d := 2) (by decide) ?_ ⟨u + 1, by simp [hu]; ring⟩
    have : 1 ≤ 3 ^ l := Nat.one_le_pow _ _ (by decide)
    nlinarith
  rcases hcov k l (by omega) with ⟨d, hdodd, hd3, hdD, hdk, hdl⟩ | ⟨hd4D, hk4, hl4⟩ | ⟨i, hki, hli⟩
  · rcases hdodd with ⟨t, rfl⟩
    let y : ℕ := 2 ^ (k / (2 * t + 1)) * 3 ^ (l / (2 * t + 1)) * x ^ (D / (2 * t + 1))
    have hy_pow : y ^ (2 * t + 1) = 2 ^ k * 3 ^ l * x ^ D := by
      simp only [y, mul_pow, ← pow_mul, Nat.div_mul_cancel hdk,
        Nat.div_mul_cancel hdl, Nat.div_mul_cancel hdD]
    have hy2 : 2 ≤ y := by
      have h1 : 1 ≤ 2 ^ (k / (2 * t + 1)) * 3 ^ (l / (2 * t + 1)) :=
        Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
      have hD_div : 1 ≤ D / (2 * t + 1) := Nat.div_pos (Nat.le_of_dvd hD hdD) (by omega)
      have hx_pow : 5 ≤ x ^ (D / (2 * t + 1)) := by
        calc 5 ≤ x ^ 1 := by simpa using hx5
          _ ≤ x ^ (D / (2 * t + 1)) := Nat.pow_le_pow_right (by omega) hD_div
      dsimp only [y]; nlinarith
    have hy_lt : y + 1 < y ^ (2 * t + 1) + 1 := by
      have h3 : y ^ 3 ≤ y ^ (2 * t + 1) := Nat.pow_le_pow_right (by omega) hd3
      have hy_sq : 4 ≤ y ^ 2 := by nlinarith
      have hy_lin : y + 2 ≤ y * y ^ 2 := by nlinarith
      have hy_cube : y * y ^ 2 = y ^ 3 := by ring
      omega
    rw [← hy_pow]
    exact not_prime_of_proper_dvd (by omega) hy_lt (odd_pow_add_one_dvd y t)
  · let y : ℕ := 2 ^ (k / 4) * 3 ^ (l / 4) * x ^ (D / 4)
    have hk_eq : k = 4 * (k / 4) + 2 := by omega
    have hy_eq : 2 ^ k * 3 ^ l * x ^ D + 1 = 4 * y ^ 4 + 1 := by
      have h2k : 2 ^ k = 4 * (2 ^ (k / 4)) ^ 4 := by
        conv_lhs => rw [hk_eq]
        rw [pow_add, mul_comm 4, pow_mul]; ring
      have h3l : 3 ^ l = (3 ^ (l / 4)) ^ 4 := by rw [← pow_mul, Nat.div_mul_cancel hl4]
      have hxD : x ^ D = (x ^ (D / 4)) ^ 4 := by rw [← pow_mul, Nat.div_mul_cancel hd4D]
      simp only [y, mul_pow, h2k, h3l, hxD]; ring
    have hy2 : 2 ≤ y := by
      have h1 : 1 ≤ 2 ^ (k / 4) * 3 ^ (l / 4) :=
        Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
      have hD4 : 1 ≤ D / 4 := Nat.div_pos (Nat.le_of_dvd hD hd4D) (by decide)
      have hx_pow : 5 ≤ x ^ (D / 4) := by
        calc 5 ≤ x ^ 1 := by simpa using hx5
          _ ≤ x ^ (D / 4) := Nat.pow_le_pow_right (by omega) hD4
      dsimp only [y]; nlinarith
    have hsub : 2 * y + 2 ≤ 2 * y ^ 2 := by nlinarith
    have hfac : 4 * y ^ 4 + 1 = (2 * y ^ 2 - 2 * y + 1) * (2 * y ^ 2 + 2 * y + 1) := by
      zify [show 2 * y ≤ 2 * y ^ 2 by omega]; ring
    rw [hy_eq]
    have hlt4 : 2 * y ^ 2 - 2 * y + 1 < 4 * y ^ 4 + 1 := by
      have : 2 * y ^ 2 < 4 * y ^ 4 := by nlinarith
      omega
    exact not_prime_of_proper_dvd (d := 2 * y ^ 2 - 2 * y + 1) (by omega) hlt4
      ⟨2 * y ^ 2 + 2 * y + 1, hfac⟩
  · have hm : 2 ^ k * 3 ^ l * x ^ D + 1 ≡ 2 ^ alpha i * 3 ^ beta i * x ^ D + 1 [MOD p i] :=
      (((hper2 i k hki).mul (hper3 i l hli)).mul_right (x ^ D)).add_right 1
    have hdvd : p i ∣ 2 ^ k * 3 ^ l * x ^ D + 1 :=
      (Nat.ModEq.dvd_iff hm (dvd_refl _)).2 (hxdiv i)
    have h1 : 1 ≤ 2 ^ k * 3 ^ l :=
      Nat.mul_le_mul (Nat.one_le_pow _ _ (by decide)) (Nat.one_le_pow _ _ (by decide))
    have hgt : p i < 2 ^ k * 3 ^ l * x ^ D + 1 :=
      lt_of_lt_of_le (hxgt i) (by nlinarith)
    exact not_prime_of_proper_dvd (hp i).one_lt hgt hdvd

end OMA.R_Erdos203_erdos_203_R2
