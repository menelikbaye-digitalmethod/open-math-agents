import OMAStatements.S_oeis_a365688
import Mathlib

namespace OMA.P_oeis_a365688

/-- An odd prime dividing u^4 + y^4 but not u is 1 mod 8. -/
lemma prime_one_mod8 (q : ℕ) (hq : q.Prime) (hq2 : q ≠ 2) (u y : ℕ)
    (hd : q ∣ u ^ 4 + y ^ 4) (hu : ¬ q ∣ u) : q % 8 = 1 := by
  have : Fact q.Prime := Fact.mk hq
  have h0 : ((u : ZMod q)) ^ 4 + (y : ZMod q) ^ 4 = 0 := by
    have := (ZMod.natCast_eq_zero_iff (u ^ 4 + y ^ 4) q).mpr hd
    push_cast at this
    exact this
  have hu0 : (u : ZMod q) ≠ 0 := fun h => hu ((ZMod.natCast_eq_zero_iff u q).mp h)
  have hy0 : (y : ZMod q) ≠ 0 := by
    intro h
    rw [h] at h0
    simp at h0
    exact hu0 h0
  have h1 : (u : ZMod q) ^ 4 = -(y : ZMod q) ^ 4 := eq_neg_of_add_eq_zero_left h0
  have hz4 : ((u : ZMod q) / y) ^ 4 = -1 := by
    rw [div_pow, h1, neg_div, div_self (pow_ne_zero 4 hy0)]
  have hne : (-1 : ZMod q) ≠ 1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod q) = 0 := by
      push_cast
      have : (1 : ZMod q) + 1 = 0 := by
        nth_rewrite 1 [← h]
        ring
      rw [← this]; ring
    have := (ZMod.natCast_eq_zero_iff 2 q).mp h2
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp this)
  have hz0 : ((u : ZMod q) / y) ≠ 0 := div_ne_zero hu0 hy0
  have : Fact (Nat.Prime 2) := Fact.mk Nat.prime_two
  have hord : orderOf ((u : ZMod q) / y) = 2 ^ (2 + 1) := by
    apply orderOf_eq_prime_pow
    · have : (2 : ℕ) ^ 2 = 4 := by norm_num
      rw [this, hz4]; exact hne
    · have : (2 : ℕ) ^ (2 + 1) = 4 * 2 := by norm_num
      rw [this, pow_mul, hz4]; norm_num
  have hdvd : orderOf ((u : ZMod q) / y) ∣ q - 1 :=
    orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one hz0)
  rw [hord] at hdvd
  have := hq.two_le
  obtain ⟨c, hc⟩ := hdvd
  omega

/-- Key lemma: an odd factor A of u^4 + y^4 whose cofactor shares no prime with A, u, y
is 1 mod 8. -/
lemma key : ∀ A : ℕ, Odd A → ∀ B u y : ℕ, A * B = u ^ 4 + y ^ 4 →
    (∀ q : ℕ, q.Prime → q ∣ A → q ∣ B → q ∣ u → q ∣ y → False) → A % 8 = 1 := by
  intro A
  induction A using Nat.strong_induction_on with
  | _ A ih =>
  intro hA B u y h hc
  by_cases hA1 : A = 1
  · simp [hA1]
  obtain ⟨q, hq, hqA⟩ := Nat.exists_prime_and_dvd hA1
  have hq2 : q ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hA) (even_iff_two_dvd.mpr hqA)
  have hApos : 0 < A := hA.pos
  have hqodd : q % 2 = 1 := by
    rcases hq.eq_two_or_odd with h2 | h2
    · exact absurd h2 hq2
    · exact h2
  obtain ⟨A', rfl⟩ := hqA
  have hA'pos : 0 < A' := Nat.pos_of_mul_pos_left hApos |> fun _ => by
    rcases Nat.eq_zero_or_pos A' with h0 | h0
    · rw [h0] at hApos; simp at hApos
    · exact h0
  have hd : q ∣ u ^ 4 + y ^ 4 := ⟨A' * B, by rw [← h]; ring⟩
  by_cases hu : q ∣ u
  · have hy : q ∣ y := by
      have : q ∣ y ^ 4 := (Nat.dvd_add_right (dvd_pow hu (by norm_num))).mp hd
      exact hq.dvd_of_dvd_pow this
    have hB : ¬ q ∣ B := fun hB => hc q hq (dvd_mul_right _ _) hB hu hy
    obtain ⟨u', rfl⟩ := hu
    obtain ⟨y', rfl⟩ := hy
    have h4 : q ^ 4 ∣ q * A' * B := ⟨u' ^ 4 + y' ^ 4, by rw [h]; ring⟩
    have h4' : q ^ 4 ∣ q * A' :=
      (Nat.Coprime.pow_left 4 ((Nat.Prime.coprime_iff_not_dvd hq).mpr hB)).dvd_of_dvd_mul_right h4
    obtain ⟨A'', hA''⟩ := h4'
    have hq4 : 1 < q ^ 4 := Nat.one_lt_pow (by norm_num) hq.one_lt
    have hA''pos : 0 < A'' := by
      rcases Nat.eq_zero_or_pos A'' with h0 | h0
      · rw [hA'', h0] at hApos; simp at hApos
      · exact h0
    have hEq : A'' * B = u' ^ 4 + y' ^ 4 := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos 4)
      rw [← mul_assoc, ← hA'', h]; ring
    have hlt : A'' < q * A' := by rw [hA'']; nlinarith
    have hodd : Odd A'' := by
      rw [hA''] at hA
      exact (Nat.odd_mul.mp hA).2
    have hr := ih A'' hlt hodd B u' y' hEq
      (fun p hp h1 h2 h3 h4 => hc p hp (hA'' ▸ Dvd.dvd.mul_left h1 _) h2
        (Dvd.dvd.mul_left h3 _) (Dvd.dvd.mul_left h4 _))
    have hq8 : q ^ 4 % 8 = 1 := by
      have h8 : q % 8 = 1 ∨ q % 8 = 3 ∨ q % 8 = 5 ∨ q % 8 = 7 := by omega
      rw [Nat.pow_mod]
      rcases h8 with h8 | h8 | h8 | h8 <;> rw [h8]
    rw [hA'', Nat.mul_mod, hq8, hr]
  · have hq8 : q % 8 = 1 := prime_one_mod8 q hq hq2 u y hd hu
    have hlt : A' < q * A' := by have := hq.two_le; nlinarith
    have hodd : Odd A' := (Nat.odd_mul.mp hA).2
    have hr := ih A' hlt hodd (B * q) u y (by rw [← h]; ring)
      (fun p hp h1 h2 h3 h4 => by
        rcases (hp.dvd_mul).mp h2 with hB | hpq
        · exact hc p hp (Dvd.dvd.mul_left h1 _) hB h3 h4
        · have := (Nat.prime_dvd_prime_iff_eq hp hq).mp hpq
          exact hu (this ▸ h3))
    rw [Nat.mul_mod, hq8, hr]

lemma pow4_mod16 (x : ℕ) : (x % 2 = 0 ∧ x ^ 4 % 16 = 0) ∨ (x % 2 = 1 ∧ x ^ 4 % 16 = 1) := by
  have h1 : x ^ 4 % 16 = (x % 16) ^ 4 % 16 := Nat.pow_mod _ _ _
  have h2 : x % 2 = x % 16 % 2 := by omega
  have h3 := Nat.mod_lt x (show 16 > 0 by norm_num)
  rw [h1, h2]
  generalize x % 16 = r at h3
  interval_cases r <;> simp

lemma sq_mod16 (k : ℕ) : (k % 8 = 1 ∧ k ^ 2 % 16 = 1) ∨ (k % 8 = 7 ∧ k ^ 2 % 16 = 1) ∨
    k ^ 2 % 16 = 0 ∨ k ^ 2 % 16 = 4 ∨ k ^ 2 % 16 = 9 := by
  have h1 : k ^ 2 % 16 = (k % 16) ^ 2 % 16 := Nat.pow_mod _ _ _
  have h2 : k % 8 = k % 16 % 8 := by omega
  have h3 := Nat.mod_lt k (show 16 > 0 by norm_num)
  rw [h1, h2]
  generalize k % 16 = r at h3
  interval_cases r <;> simp

lemma sq_mod8_even (x : ℕ) (hx : x % 2 = 0) :
    (x % 4 = 0 ∧ x ^ 2 % 8 = 0) ∨ (x % 4 = 2 ∧ x ^ 2 % 8 = 4) := by
  have h1 : x ^ 2 % 8 = (x % 8) ^ 2 % 8 := Nat.pow_mod _ _ _
  have h2 : x % 4 = x % 8 % 4 := by omega
  have h4 : x % 8 % 2 = 0 := by omega
  have h3 := Nat.mod_lt x (show 8 > 0 by norm_num)
  rw [h1, h2]
  generalize x % 8 = r at h3 h4
  interval_cases r <;> simp at h4 ⊢

lemma pow4_mod5 (x : ℕ) : (x % 5 = 0 ∧ x ^ 4 % 5 = 0) ∨ (x % 5 ≠ 0 ∧ x ^ 4 % 5 = 1) := by
  have h1 : x ^ 4 % 5 = (x % 5) ^ 4 % 5 := Nat.pow_mod _ _ _
  have h3 := Nat.mod_lt x (show 5 > 0 by norm_num)
  rw [h1]
  generalize x % 5 = r at h3
  interval_cases r <;> simp

lemma sq_mod5 (k : ℕ) : ((k % 5 = 1 ∨ k % 5 = 4) ∧ k ^ 2 % 5 = 1) ∨ k ^ 2 % 5 = 0 ∨
    k ^ 2 % 5 = 4 := by
  have h1 : k ^ 2 % 5 = (k % 5) ^ 2 % 5 := Nat.pow_mod _ _ _
  have h3 := Nat.mod_lt k (show 5 > 0 by norm_num)
  rw [h1]
  generalize k % 5 = r at h3
  interval_cases r <;> simp

/-- Core: u odd, x and y even, no common prime: then k is 1 mod 8 and 4 divides x. -/
lemma core (k u x y : ℕ) (hu : u % 2 = 1) (hx : x % 2 = 0) (hy : y % 2 = 0)
    (h : k ^ 2 = u ^ 4 + x ^ 4 + y ^ 4)
    (hc : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ x → q ∣ y → False) : k % 8 = 1 ∧ x % 4 = 0 := by
  have hupos : 0 < u ^ 4 := by
    have : 0 < u := by omega
    positivity
  have hlt : x ^ 2 < k := by
    by_contra hcon
    have h1 : k ≤ x ^ 2 := by omega
    have h2 : k ^ 2 ≤ (x ^ 2) ^ 2 := Nat.pow_le_pow_left h1 2
    have h3 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    omega
  obtain ⟨A, hA⟩ : ∃ A, k = A + x ^ 2 := ⟨k - x ^ 2, by omega⟩
  have hAB : A * (A + 2 * x ^ 2) = u ^ 4 + y ^ 4 := by
    have h1 : A * (A + 2 * x ^ 2) + x ^ 4 = k ^ 2 := by rw [hA]; ring
    omega
  have hk := sq_mod16 k
  have hu4 := pow4_mod16 u
  have hx4 := pow4_mod16 x
  have hy4 := pow4_mod16 y
  have hx2 := sq_mod8_even x hx
  have hk8 : k % 8 = 1 ∨ k % 8 = 7 := by omega
  have hAodd : A % 2 = 1 := by omega
  have hA8 : A % 8 = 1 := by
    apply key A (Nat.odd_iff.mpr hAodd) (A + 2 * x ^ 2) u y hAB
    intro q hq h1 h2 h3 h4
    have hq2 : ¬ q ∣ 2 := by
      intro h5
      have := (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h5
      rw [this] at h1
      omega
    have h5 : q ∣ 2 * x ^ 2 := (Nat.dvd_add_right h1).mp h2
    rcases (hq.dvd_mul).mp h5 with h6 | h6
    · exact hq2 h6
    · exact hc q hq h3 (hq.dvd_of_dvd_pow h6) h4
  omega

theorem main' : ∀ k u v w : ℕ, 0 < u → 0 < v → 0 < w → Nat.gcd (Nat.gcd u v) w = 1 →
    k ^ 2 = u ^ 4 + v ^ 4 + w ^ 4 →
    k % 8 = 1 ∧ (k % 40 = 1 ∨ k % 40 = 9) ∧
      ((Odd u ∧ 4 ∣ v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ Odd v ∧ 4 ∣ w) ∨ (4 ∣ u ∧ 4 ∣ v ∧ Odd w)) := by
  intro k u v w _ _ _ hg h
  have hc : ∀ q : ℕ, q.Prime → q ∣ u → q ∣ v → q ∣ w → False := by
    intro q hq h1 h2 h3
    have := Nat.dvd_gcd (Nat.dvd_gcd h1 h2) h3
    rw [hg] at this
    exact hq.not_dvd_one this
  have h2 : ¬ (u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 0) := by
    rintro ⟨a, b, c⟩
    exact hc 2 Nat.prime_two (Nat.dvd_of_mod_eq_zero a) (Nat.dvd_of_mod_eq_zero b)
      (Nat.dvd_of_mod_eq_zero c)
  have h5 : ¬ (u % 5 = 0 ∧ v % 5 = 0 ∧ w % 5 = 0) := by
    rintro ⟨a, b, c⟩
    exact hc 5 (by norm_num) (Nat.dvd_of_mod_eq_zero a) (Nat.dvd_of_mod_eq_zero b)
      (Nat.dvd_of_mod_eq_zero c)
  have hk5' : k % 5 = 1 ∨ k % 5 = 4 := by
    have hk5 := sq_mod5 k
    have hu5 := pow4_mod5 u
    have hv5 := pow4_mod5 v
    have hw5 := pow4_mod5 w
    clear hc hg h2
    omega
  have hpar : (u % 2 = 1 ∧ v % 2 = 0 ∧ w % 2 = 0) ∨ (u % 2 = 0 ∧ v % 2 = 1 ∧ w % 2 = 0) ∨
      (u % 2 = 0 ∧ v % 2 = 0 ∧ w % 2 = 1) := by
    have hk := sq_mod16 k
    have hu4 := pow4_mod16 u
    have hv4 := pow4_mod16 v
    have hw4 := pow4_mod16 w
    clear hc hg h5 hk5'
    omega
  clear h2 h5
  rcases hpar with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
  · have r1 := core k u v w a b c h hc
    have r2 := core k u w v a c b (by omega) (fun q hq h1 h2 h3 => hc q hq h1 h3 h2)
    refine ⟨r1.1, by omega, Or.inl ⟨Nat.odd_iff.mpr a, Nat.dvd_of_mod_eq_zero r1.2,
      Nat.dvd_of_mod_eq_zero r2.2⟩⟩
  · have r1 := core k v u w b a c (by omega) (fun q hq h1 h2 h3 => hc q hq h2 h1 h3)
    have r2 := core k v w u b c a (by omega) (fun q hq h1 h2 h3 => hc q hq h3 h1 h2)
    refine ⟨r1.1, by omega, Or.inr (Or.inl ⟨Nat.dvd_of_mod_eq_zero r1.2, Nat.odd_iff.mpr b,
      Nat.dvd_of_mod_eq_zero r2.2⟩)⟩
  · have r1 := core k w u v c a b (by omega) (fun q hq h1 h2 h3 => hc q hq h2 h3 h1)
    have r2 := core k w v u c b a (by omega) (fun q hq h1 h2 h3 => hc q hq h3 h2 h1)
    refine ⟨r1.1, by omega, Or.inr (Or.inr ⟨Nat.dvd_of_mod_eq_zero r1.2,
      Nat.dvd_of_mod_eq_zero r2.2, Nat.odd_iff.mpr c⟩)⟩

end OMA.P_oeis_a365688

theorem OMA.solution : type_of% @OMA.S_oeis_a365688.main := OMA.P_oeis_a365688.main'
