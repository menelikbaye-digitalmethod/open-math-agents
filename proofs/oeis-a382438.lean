import OMAStatements.S_oeis_a382438
import Mathlib

theorem OMA.red {k : ℕ}
    (H : ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p ∣ k) → ∀ p ∈ (m % k).primeFactors, p ∣ k)
    {n u : ℕ} (hn : n ∣ k) (hk : 0 < k) (hu : 0 < u)
    (hreg : ∀ p : ℕ, p.Prime → p ∣ u → p ∣ k)
    {p : ℕ} (hp : p.Prime) (hpr : p ∣ u % n) (hne : u % n ≠ 0) : p ∣ k := by
  obtain ⟨c, rfl⟩ := hn
  have hc : 0 < c := Nat.pos_of_mul_pos_left hk
  have hmod : (c * u) % (n * c) = c * (u % n) := by
    rw [mul_comm n c, Nat.mul_mod_mul_left]
  refine H (c * u) (Nat.mul_pos hc hu) ?_ p ?_
  · intro p' hp'
    rw [Nat.mem_primeFactors] at hp'
    obtain ⟨hp'1, hp'2, _⟩ := hp'
    rcases (Nat.Prime.dvd_mul hp'1).1 hp'2 with h | h
    · exact Dvd.dvd.mul_left h n
    · exact hreg p' hp'1 h
  · rw [Nat.mem_primeFactors, hmod]
    exact ⟨hp, Dvd.dvd.mul_left hpr c, Nat.mul_ne_zero hc.ne' hne⟩

theorem OMA.f1 {k : ℕ}
    (R : ∀ n u p : ℕ, n ∣ k → 0 < u → (∀ p' : ℕ, p'.Prime → p' ∣ u → p' ∣ k) → p.Prime →
      p ∣ u % n → u % n ≠ 0 → p ∣ k)
    {p : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hmin : ∀ p' : ℕ, p'.Prime → p' ∣ k → p ≤ p')
    {u : ℕ} (hu : 0 < u) (hreg : ∀ p' : ℕ, p'.Prime → p' ∣ u → p' ∣ k) (hpu : ¬ p ∣ u) :
    u % p = 1 := by
  by_contra h
  have hne : u % p ≠ 0 := fun h0 => hpu (Nat.dvd_of_mod_eq_zero h0)
  obtain ⟨p', hp', hdvd⟩ := Nat.exists_prime_and_dvd h
  have h0 := R p u p' hpk hu hreg hp' hdvd hne
  have h1 := hmin p' hp' h0
  have h2 : p' ≤ u % p := Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hdvd
  have h3 : u % p < p := Nat.mod_lt _ hp.pos
  omega

theorem OMA.f3 {k : ℕ}
    (R : ∀ n u p : ℕ, n ∣ k → 0 < u → (∀ p' : ℕ, p'.Prime → p' ∣ u → p' ∣ k) → p.Prime →
      p ∣ u % n → u % n ≠ 0 → p ∣ k)
    {p n : ℕ} (hp : p.Prime) (hpk : p ∣ k) (hnk : n ∣ k) (hn : 1 < n) (hpn : ¬ p ∣ n)
    (hcov : ∀ p' : ℕ, p'.Prime → p' ∣ k → p' = p ∨ p' ∣ n) (i : ℕ) :
    ∃ g, p ^ i % n = p ^ g := by
  have hne : p ^ i % n ≠ 0 := by
    intro h0
    have h1 : n ∣ p ^ i := Nat.dvd_of_mod_eq_zero h0
    obtain ⟨p', hp', hp'n⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    have h2 : p' ∣ p := hp'.dvd_of_dvd_pow (dvd_trans hp'n h1)
    have h3 : p' = p := (Nat.prime_dvd_prime_iff_eq hp' hp).1 h2
    exact hpn (h3 ▸ hp'n)
  refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd hne ?_⟩
  intro d hd hdvd
  have hregp : ∀ p' : ℕ, p'.Prime → p' ∣ p ^ i → p' ∣ k := by
    intro p' hp' h
    have h2 : p' ∣ p := hp'.dvd_of_dvd_pow h
    rw [(Nat.prime_dvd_prime_iff_eq hp' hp).1 h2]
    exact hpk
  have h1 : d ∣ k := R n (p ^ i) d hnk (Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)) hregp hd hdvd hne
  rcases hcov d hd h1 with h | h
  · exact h
  · have h2 : d ∣ p ^ i := (Nat.dvd_mod_iff h).1 hdvd
    exact (Nat.prime_dvd_prime_iff_eq hd hp).1 (hd.dvd_of_dvd_pow h2)

theorem OMA.f4 {p n : ℕ} (hp : p.Prime) (hn : 1 < n) (hn1 : n % p = 1)
    (hpow : ∀ i : ℕ, ∃ g, p ^ i % n = p ^ g) : ∃ f, (p - 1) * n + 1 = p ^ f := by
  have hex : ∃ f, n < p ^ f := ⟨n, Nat.lt_pow_self hp.one_lt⟩
  obtain ⟨f, hf, hmin⟩ : ∃ f, n < p ^ f ∧ ∀ m < f, ¬ n < p ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have hf0 : f ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hf
    omega
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hle : p ^ f' ≤ n := not_lt.1 (hmin f' (by omega))
  obtain ⟨g, hg⟩ := hpow (f' + 1)
  obtain ⟨c, hdm⟩ : ∃ c, n * c + p ^ g = p ^ (f' + 1) :=
    ⟨_, by rw [← hg]; exact Nat.div_add_mod _ _⟩
  have hgn : p ^ g < n := by rw [← hg]; exact Nat.mod_lt _ (by omega)
  have hps : p ^ (f' + 1) = p * p ^ f' := pow_succ' p f'
  have hp2 := hp.two_le
  obtain ⟨j, hj⟩ : ∃ j, n = p * j + 1 := ⟨n / p, by have := Nat.div_add_mod n p; omega⟩
  have hc1 : 1 ≤ c := by
    by_contra hc
    have hc0 : c = 0 := by omega
    rw [hc0, Nat.mul_zero, Nat.zero_add] at hdm
    omega
  have hpn' : p * p ^ f' ≤ p * n := Nat.mul_le_mul_left p hle
  have hg0 : g = 0 := by
    by_contra hg0
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have hpg : p ∣ p ^ (g' + 1) := dvd_pow_self p (by omega)
    have h1 : p ∣ n * c := by
      have h2 : p ∣ n * c + p ^ (g' + 1) := by rw [hdm]; exact dvd_pow_self p (by omega)
      exact (Nat.dvd_add_iff_left hpg).2 h2
    have h3 : p ∣ c := by
      rcases (Nat.Prime.dvd_mul hp).1 h1 with h | h
      · exfalso
        have := Nat.mod_eq_zero_of_dvd h
        omega
      · exact h
    obtain ⟨c', rfl⟩ := h3
    have hc' : 1 ≤ c' := by
      rcases Nat.eq_zero_or_pos c' with h | h
      · subst h; simp at hc1
      · exact h
    have h4 : n * p ≤ n * (p * c') := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right p hc')
    have h5 : 0 < p ^ (g' + 1) := Nat.pos_of_ne_zero (pow_ne_zero _ hp.ne_zero)
    nlinarith
  subst hg0
  rw [pow_zero] at hdm
  have h1 : p ∣ c + 1 := by
    have h2 : p ∣ n * c + 1 := by rw [hdm]; exact dvd_pow_self p (by omega)
    have h3 : n * c + 1 = p * (j * c) + (c + 1) := by rw [hj]; ring
    rw [h3] at h2
    exact (Nat.dvd_add_right (dvd_mul_right p _)).1 h2
  obtain ⟨d, hd⟩ := h1
  have hd1 : d = 1 := by
    rcases Nat.lt_or_ge d 2 with h | h
    · interval_cases d
      · omega
      · rfl
    · exfalso
      have h5 : p * 2 ≤ p * d := Nat.mul_le_mul_left p h
      have h6 : p ≤ c := by omega
      have h7 : n * p ≤ n * c := Nat.mul_le_mul_left n h6
      nlinarith
  subst hd1
  refine ⟨f' + 1, ?_⟩
  have hc : c = p - 1 := by omega
  rw [← hdm, hc, mul_comm]

theorem OMA.lemA {p q w w' e f : ℕ} (hp : p.Prime) (hq : q.Prime) (hw : w = q * w')
    (hqw' : q ∣ w') (hw'0 : 0 < w')
    (he : (p - 1) * w' + 1 = p ^ e) (hf : (p - 1) * w + 1 = p ^ f) : False := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hqle : q ≤ w' := Nat.le_of_dvd hw'0 hqw'
  obtain ⟨x, hx⟩ : ∃ x, x = (p - 1) * w' := ⟨_, rfl⟩
  have hxw : w' ≤ x := by rw [hx]; exact Nat.le_mul_of_pos_left _ (by omega)
  have he' : x + 1 = p ^ e := by rw [hx]; exact he
  have hf' : q * x + 1 = p ^ f := by rw [← hf, hw, hx]; ring
  have hqx : 2 * x ≤ q * x := Nat.mul_le_mul_right x hq2
  have hef : e < f := by
    by_contra h
    have h1 : p ^ f ≤ p ^ e := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  obtain ⟨t, rfl⟩ : ∃ t, f = e + (t + 1) := ⟨f - e - 1, by omega⟩
  obtain ⟨Y, hY⟩ : ∃ Y, Y = p ^ (t + 1) := ⟨_, rfl⟩
  have hY2 : 2 ≤ Y := by
    rw [hY]
    calc 2 ≤ p := hp2
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hmul : q * x + 1 = (x + 1) * Y := by rw [hf', pow_add, ← he', ← hY]
  have hdiv : x ∣ Y - 1 := by
    have h1 : x * q = x * Y + (Y - 1) := by
      have h2 : (x + 1) * Y = x * Y + Y := by ring
      have h3 : q * x = x * q := mul_comm _ _
      omega
    exact (Nat.dvd_add_right (Dvd.intro _ rfl)).1 (Dvd.intro q h1)
  have hYx : x + 1 ≤ Y := by
    have h1 := Nat.le_of_dvd (by omega) hdiv
    omega
  have h1 : (x + 1) * (x + 1) ≤ (x + 1) * Y := Nat.mul_le_mul_left _ hYx
  have h2 : q * x ≤ x * x := Nat.mul_le_mul_right x (by omega)
  nlinarith

theorem OMA.b2 {p w f : ℕ} (hp : 2 ≤ p) (hw1 : 1 < w) (hwm : w % p = 1)
    (hf : (p - 1) * w + 1 = p ^ f) : w % p ^ 2 = p + 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, p = s + 1 := ⟨p - 1, by omega⟩
  rw [Nat.add_sub_cancel] at hf
  have hs : 1 ≤ s := by omega
  have hf2 : 2 ≤ f := by
    by_contra h
    have h1 : f = 0 ∨ f = 1 := by omega
    rcases h1 with rfl | rfl
    · rw [pow_zero] at hf
      have : 1 ≤ s * w := Nat.mul_pos hs (by omega)
      omega
    · rw [pow_one] at hf
      have : s * 2 ≤ s * w := Nat.mul_le_mul_left s hw1
      omega
  obtain ⟨f', rfl⟩ : ∃ f', f = f' + 2 := ⟨f - 2, by omega⟩
  obtain ⟨P, hP⟩ : ∃ P, P = (s + 1) ^ f' := ⟨_, rfl⟩
  have hf' : s * w + 1 = (s + 1) ^ 2 * P := by rw [hf, hP, pow_add]; ring
  have key : w + (s + 1) ^ 2 * ((s + 2) * P) = (s + 2) + (s + 1) ^ 2 * w := by
    have hz : (s : ℤ) * w + 1 = (s + 1) ^ 2 * P := by exact_mod_cast hf'
    have hz2 : (w : ℤ) + (s + 1) ^ 2 * ((s + 2) * P) = (s + 2) + (s + 1) ^ 2 * w := by
      linear_combination (-(s : ℤ) - 2) * hz
    exact_mod_cast hz2
  have hlt : s + 2 < (s + 1) ^ 2 := by nlinarith
  calc w % (s + 1) ^ 2 = (w + (s + 1) ^ 2 * ((s + 2) * P)) % (s + 1) ^ 2 := by
        rw [Nat.add_mul_mod_self_left]
    _ = ((s + 2) + (s + 1) ^ 2 * w) % (s + 1) ^ 2 := by rw [key]
    _ = (s + 2) % (s + 1) ^ 2 := by rw [Nat.add_mul_mod_self_left]
    _ = s + 2 := Nat.mod_eq_of_lt hlt

theorem OMA.pow3_mod8 (x : ℕ) : 3 ^ x % 8 = 1 ∨ 3 ^ x % 8 = 3 := by
  induction x with
  | zero => left; rfl
  | succ n ih => rw [pow_succ]; omega

theorem OMA.b4 {z f : ℕ} (hz : 0 < z) (hz3 : ¬ 3 ∣ z) (hf : 3 * z + 1 = 2 ^ f) (hf2 : 2 ≤ f)
    (h4 : ∀ i : ℕ, ∃ g, 3 ^ i % (4 * z) = 3 ^ g)
    (h2 : ∀ i : ℕ, ∃ g, 3 ^ i % (2 * z) = 3 ^ g) : z = 1 := by
  have hex : ∃ e, 4 * z < 3 ^ e := ⟨4 * z, Nat.lt_pow_self (by norm_num)⟩
  obtain ⟨e, he, hmin⟩ : ∃ e, 4 * z < 3 ^ e ∧ ∀ m < e, ¬ 4 * z < 3 ^ m :=
    ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
  have he2 : 2 ≤ e := by
    by_contra h
    have h1 : e = 0 ∨ e = 1 := by omega
    rcases h1 with rfl | rfl
    · rw [pow_zero] at he; omega
    · rw [pow_one] at he; omega
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 2 := ⟨e - 2, by omega⟩
  have hle : 3 ^ (e' + 1) ≤ 4 * z := not_lt.1 (hmin (e' + 1) (by omega))
  obtain ⟨g, hg⟩ := h4 (e' + 2)
  obtain ⟨c, hc⟩ : ∃ c, 4 * z * c + 3 ^ g = 3 ^ (e' + 2) :=
    ⟨_, by rw [← hg]; exact Nat.div_add_mod _ _⟩
  have hgn : 3 ^ g < 4 * z := by rw [← hg]; exact Nat.mod_lt _ (by omega)
  have hps : 3 ^ (e' + 2) = 3 * 3 ^ (e' + 1) := pow_succ' 3 (e' + 1)
  have hgpos : 0 < 3 ^ g := Nat.pos_of_ne_zero (pow_ne_zero _ (by norm_num))
  have hc12 : c = 1 ∨ c = 2 := by
    have h1 : 1 ≤ c := by
      by_contra h
      have hc0 : c = 0 := by omega
      rw [hc0, Nat.mul_zero, Nat.zero_add] at hc
      omega
    have h2 : c ≤ 2 := by
      by_contra h
      have h3 : 4 * z * 3 ≤ 4 * z * c := Nat.mul_le_mul_left _ (by omega)
      omega
    omega
  have hg0 : g = 0 := by
    by_contra hg0
    obtain ⟨g', rfl⟩ : ∃ g', g = g' + 1 := ⟨g - 1, by omega⟩
    have h3g : 3 ^ (g' + 1) = 3 * 3 ^ g' := pow_succ' 3 g'
    rcases hc12 with rfl | rfl <;> omega
  subst hg0
  rw [pow_zero] at hc
  rcases hc12 with rfl | rfl
  · exfalso
    have h8 : 3 ^ (e' + 3) + 1 = 2 ^ (f + 2) := by
      have e1 : 3 ^ (e' + 3) = 3 * 3 ^ (e' + 2) := pow_succ' 3 (e' + 2)
      have e2 : 2 ^ (f + 2) = 4 * 2 ^ f := by rw [pow_add]; ring
      omega
    obtain ⟨f', rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have h2f : 2 ^ (f' + 1 + 2) = 8 * 2 ^ f' := by rw [pow_add, pow_add]; ring
    rcases OMA.pow3_mod8 (e' + 3) with h | h <;> omega
  · obtain ⟨h', hh'⟩ := h2 (e' + 1)
    have hX : 3 * 3 ^ (e' + 1) = 8 * z + 1 := by omega
    have hmod : 3 ^ (e' + 1) % (2 * z) = 3 ^ (e' + 1) - 2 * z := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [hmod] at hh'
    have hh0 : h' = 0 := by
      by_contra hh0
      obtain ⟨h'', rfl⟩ : ∃ h'', h' = h'' + 1 := ⟨h' - 1, by omega⟩
      have e1 : 3 ^ (h'' + 1) = 3 * 3 ^ h'' := pow_succ' 3 h''
      have e2 : 3 ^ (e' + 1) = 3 * 3 ^ e' := pow_succ' 3 e'
      omega
    subst hh0
    rw [pow_zero] at hh'
    omega

theorem OMA.core {k : ℕ} (hk1 : 1 < k) (hpp : ¬ IsPrimePow k) (hsq : ¬ Squarefree k)
    (R : ∀ n u p : ℕ, n ∣ k → 0 < u → (∀ p' : ℕ, p'.Prime → p' ∣ u → p' ∣ k) → p.Prime →
      p ∣ u % n → u % n ≠ 0 → p ∣ k) : k = 12 ∨ k = 24 := by
  have hp : (k.minFac).Prime := Nat.minFac_prime (by omega)
  have hmin : ∀ p' : ℕ, p'.Prime → p' ∣ k → k.minFac ≤ p' :=
    fun p' hp' h => Nat.minFac_le_of_dvd hp'.two_le h
  have hpk : k.minFac ∣ k := Nat.minFac_dvd k
  generalize k.minFac = p at hp hmin hpk
  obtain ⟨a, w, hpw, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : k ≠ 0) p hp.ne_one
  have ha : 1 ≤ a := by
    by_contra h
    have h0 : a = 0 := by omega
    rw [h0, pow_zero, one_mul] at hpk
    exact hpw hpk
  have hw0 : 0 < w := by
    rcases Nat.eq_zero_or_pos w with h | h
    · rw [h, Nat.mul_zero] at hk1; omega
    · exact h
  have hw1 : 1 < w := by
    by_contra h
    have h1 : w = 1 := by omega
    rw [h1, mul_one] at hpp
    exact hpp ⟨p, a, hp.prime, ha, rfl⟩
  have hregw : ∀ p' : ℕ, p'.Prime → p' ∣ w → p' ∣ p ^ a * w := fun p' _ h => Dvd.dvd.mul_left h _
  have hw_mod : w % p = 1 := OMA.f1 R hp hpk hmin hw0 hregw hpw
  have hcovw : ∀ p' : ℕ, p'.Prime → p' ∣ p ^ a * w → p' = p ∨ p' ∣ w := by
    intro p' hp' h
    rcases (Nat.Prime.dvd_mul hp').1 h with h | h
    · left; exact (Nat.prime_dvd_prime_iff_eq hp' hp).1 (hp'.dvd_of_dvd_pow h)
    · right; exact h
  have hpoww := OMA.f3 R hp hpk (Dvd.intro_left _ rfl : w ∣ p ^ a * w) hw1 hpw hcovw
  obtain ⟨f, hf⟩ := OMA.f4 hp hw1 hw_mod hpoww
  have hsqw : Squarefree w := by
    rw [Nat.squarefree_iff_prime_squarefree]
    rintro q hq ⟨t, ht⟩
    have hq2 := hq.two_le
    have ht0 : 0 < t := by
      rcases Nat.eq_zero_or_pos t with h | h
      · rw [h, Nat.mul_zero] at ht; omega
      · exact h
    have hw'0 : 0 < q * t := Nat.mul_pos (by omega) ht0
    have hw'1 : 1 < q * t := by
      have : q * 1 ≤ q * t := Nat.mul_le_mul_left q ht0
      omega
    have hww' : w = q * (q * t) := by rw [ht]; ring
    have hw'w : q * t ∣ w := ⟨q, by rw [ht]; ring⟩
    have hw'k : q * t ∣ p ^ a * w := Dvd.dvd.mul_left hw'w _
    have hpw' : ¬ p ∣ q * t := fun h => hpw (dvd_trans h hw'w)
    have hreg' : ∀ p' : ℕ, p'.Prime → p' ∣ q * t → p' ∣ p ^ a * w :=
      fun p' _ h => dvd_trans h hw'k
    have hmod' : (q * t) % p = 1 := OMA.f1 R hp hpk hmin hw'0 hreg' hpw'
    have hcov' : ∀ p' : ℕ, p'.Prime → p' ∣ p ^ a * w → p' = p ∨ p' ∣ q * t := by
      intro p' hp' h
      rcases hcovw p' hp' h with h | h
      · left; exact h
      · right
        rw [hww'] at h
        rcases (Nat.Prime.dvd_mul hp').1 h with h | h
        · exact Dvd.dvd.mul_right h t
        · exact h
    have hpow' := OMA.f3 R hp hpk hw'k hw'1 hpw' hcov'
    obtain ⟨e, he⟩ := OMA.f4 hp hw'1 hmod' hpow'
    exact OMA.lemA hp hq hww' (Dvd.intro _ rfl) hw'0 he hf
  have ha2 : 2 ≤ a := by
    by_contra h
    have h1 : a = 1 := by omega
    apply hsq
    rw [h1, pow_one, Nat.squarefree_mul_iff]
    exact ⟨(Nat.Prime.coprime_iff_not_dvd hp).2 hpw, hp.squarefree, hsqw⟩
  have h2k : p ^ 2 ∣ p ^ a * w := Dvd.dvd.mul_right (pow_dvd_pow p ha2) w
  have hwp2 : w % p ^ 2 = p + 1 := OMA.b2 hp.two_le hw1 hw_mod hf
  have hp_eq : p = 2 := by
    by_contra hne
    have hodd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h | h
      · exact absurd h hne
      · exact h
    have h2 : 2 ∣ w % p ^ 2 := by rw [hwp2]; omega
    have h3 := R (p ^ 2) w 2 h2k hw0 hregw Nat.prime_two h2 (by rw [hwp2]; omega)
    have h4 := hmin 2 Nat.prime_two h3
    have h5 := hp.two_le
    omega
  subst hp_eq
  have h3k : 3 ∣ 2 ^ a * w :=
    R (2 ^ 2) w 3 h2k hw0 hregw Nat.prime_three (by rw [hwp2]) (by rw [hwp2]; omega)
  have h3w : 3 ∣ w := by
    rcases (Nat.Prime.dvd_mul Nat.prime_three).1 h3k with h | h
    · exfalso
      have := Nat.prime_three.dvd_of_dvd_pow h
      omega
    · exact h
  obtain ⟨z, rfl⟩ := h3w
  have hz0 : 0 < z := by omega
  have hz3 : ¬ 3 ∣ z := by
    intro h
    have h9 : 3 * 3 ∣ 3 * z := Nat.mul_dvd_mul_left 3 h
    have h1 := hsqw 3 h9
    rw [Nat.isUnit_iff] at h1
    omega
  have hz2 : ¬ 2 ∣ z := by omega
  have hf' : 3 * z + 1 = 2 ^ f := by
    rw [← hf]; omega
  have hf2 : 2 ≤ f := by
    by_contra h
    have h1 : f = 0 ∨ f = 1 := by omega
    rcases h1 with rfl | rfl
    · rw [pow_zero] at hf'; omega
    · rw [pow_one] at hf'; omega
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  have h4k : 4 * z ∣ 2 ^ (a' + 2) * (3 * z) := ⟨2 ^ a' * 3, by ring⟩
  have h2k' : 2 * z ∣ 2 ^ (a' + 2) * (3 * z) := ⟨2 ^ a' * 6, by ring⟩
  have h3k' : 3 ∣ 2 ^ (a' + 2) * (3 * z) := ⟨2 ^ (a' + 2) * z, by ring⟩
  have hcov3 : ∀ n : ℕ, 2 * z ∣ n → ∀ p' : ℕ, p'.Prime → p' ∣ 2 ^ (a' + 2) * (3 * z) →
      p' = 3 ∨ p' ∣ n := by
    intro n hn p' hp' h
    rcases (Nat.Prime.dvd_mul hp').1 h with h | h
    · right
      have h2 : p' ∣ 2 := hp'.dvd_of_dvd_pow h
      exact dvd_trans (dvd_trans h2 (Dvd.intro _ rfl)) hn
    · rcases (Nat.Prime.dvd_mul hp').1 h with h | h
      · left; exact (Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).1 h
      · right; exact dvd_trans (dvd_trans h (Dvd.intro_left _ rfl)) hn
  have hpow4 := OMA.f3 R Nat.prime_three h3k' h4k (by omega) (by omega)
    (hcov3 (4 * z) ⟨2, by ring⟩)
  have hpow2 := OMA.f3 R Nat.prime_three h3k' h2k' (by omega) (by omega)
    (hcov3 (2 * z) (dvd_refl _))
  have hz1 : z = 1 := OMA.b4 hz0 hz3 hf' hf2 hpow4 hpow2
  subst hz1
  have ha' : a' ≤ 1 := by
    by_contra h
    obtain ⟨a'', rfl⟩ : ∃ a'', a' = a'' + 2 := ⟨a' - 2, by omega⟩
    have h16 : 16 ∣ 2 ^ (a'' + 2 + 2) * (3 * 1) := ⟨2 ^ a'' * 3, by ring⟩
    have h11p : Nat.Prime 11 := by norm_num
    have hreg27 : ∀ p' : ℕ, p'.Prime → p' ∣ 27 → p' ∣ 2 ^ (a'' + 2 + 2) * (3 * 1) := by
      intro p' hp' h
      have h27 : p' ∣ 3 ^ 3 := h
      rw [(Nat.prime_dvd_prime_iff_eq hp' Nat.prime_three).1 (hp'.dvd_of_dvd_pow h27)]
      exact h3k'
    have h11 := R 16 27 11 h16 (by norm_num) hreg27 h11p (by norm_num) (by norm_num)
    rcases (Nat.Prime.dvd_mul h11p).1 h11 with h | h
    · have := h11p.dvd_of_dvd_pow h
      omega
    · omega
  have h01 : a' = 0 ∨ a' = 1 := by omega
  rcases h01 with rfl | rfl
  · left; norm_num
  · right; norm_num

theorem OMA.p23 {p a b : ℕ} (hp : p.Prime) (h : p ∣ 2 ^ a * 3 ^ b) : p = 2 ∨ p = 3 := by
  rcases (Nat.Prime.dvd_mul hp).1 h with h | h
  · left; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 (hp.dvd_of_dvd_pow h)
  · right; exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 (hp.dvd_of_dvd_pow h)

theorem OMA.res24 : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3) →
    (m % 24 = 0 ∨ m % 24 = 1 ∨ m % 24 = 2 ∨ m % 24 = 3 ∨ m % 24 = 4 ∨ m % 24 = 6 ∨
      m % 24 = 8 ∨ m % 24 = 9 ∨ m % 24 = 12 ∨ m % 24 = 16 ∨ m % 24 = 18) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm hreg
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hm) with h1 | h1
    · omega
    · have hp := Nat.minFac_prime (by omega : m ≠ 1)
      obtain ⟨m', hm'⟩ := Nat.minFac_dvd m
      have hm'0 : 0 < m' := by
        rcases Nat.eq_zero_or_pos m' with h | h
        · rw [h, Nat.mul_zero] at hm'; omega
        · exact h
      have hp2 := hp.two_le
      have hlt : m' < m := by
        have h2 : 2 * m' ≤ m.minFac * m' := Nat.mul_le_mul_right m' hp2
        omega
      have hreg' : ∀ p : ℕ, p.Prime → p ∣ m' → p = 2 ∨ p = 3 := by
        intro p hp' h
        apply hreg p hp'
        rw [hm']
        exact Dvd.dvd.mul_left h _
      have ih' := ih m' hlt hm'0 hreg'
      rcases hreg _ hp (Nat.minFac_dvd m) with h | h <;> rw [h] at hm' <;> omega

theorem OMA.cl24 : ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p ∣ 24) →
    ∀ p ∈ (m % 24).primeFactors, p ∣ 24 := by
  intro m hm hreg p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hreg' : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p' hp' h
    have h24 : p' ∣ 24 := hreg p' (Nat.mem_primeFactors.2 ⟨hp', h, by omega⟩)
    exact OMA.p23 (a := 3) (b := 1) hp' h24
  have hdvd : (m % 24) ∣ 2 ^ 4 * 3 ^ 2 := by
    rcases OMA.res24 m hm hreg' with h | h | h | h | h | h | h | h | h | h | h
    · exact absurd h hp3
    all_goals rw [h]; norm_num
  rcases OMA.p23 hp1 (dvd_trans hp2 hdvd) with rfl | rfl <;> norm_num

theorem OMA.cl12 : ∀ m : ℕ, 0 < m → (∀ p ∈ m.primeFactors, p ∣ 12) →
    ∀ p ∈ (m % 12).primeFactors, p ∣ 12 := by
  intro m hm hreg p hp
  rw [Nat.mem_primeFactors] at hp
  obtain ⟨hp1, hp2, hp3⟩ := hp
  have hreg' : ∀ p : ℕ, p.Prime → p ∣ m → p = 2 ∨ p = 3 := by
    intro p' hp' h
    have h12 : p' ∣ 12 := hreg p' (Nat.mem_primeFactors.2 ⟨hp', h, by omega⟩)
    exact OMA.p23 (a := 2) (b := 1) hp' h12
  have h12 : m % 12 = 1 ∨ m % 12 = 2 ∨ m % 12 = 3 ∨ m % 12 = 4 ∨ m % 12 = 6 ∨
      m % 12 = 8 ∨ m % 12 = 9 := by
    have := OMA.res24 m hm hreg'
    omega
  have hdvd : (m % 12) ∣ 2 ^ 4 * 3 ^ 2 := by
    rcases h12 with h | h | h | h | h | h | h
    all_goals rw [h]; norm_num
  rcases OMA.p23 hp1 (dvd_trans hp2 hdvd) with rfl | rfl <;> norm_num

theorem OMA.npp {k : ℕ} (h2 : 2 ∣ k) (h3 : 3 ∣ k) : ¬ IsPrimePow k := by
  intro h
  rw [isPrimePow_iff_unique_prime_dvd] at h
  obtain ⟨p, _, huniq⟩ := h
  have e2 := huniq 2 ⟨Nat.prime_two, h2⟩
  have e3 := huniq 3 ⟨Nat.prime_three, h3⟩
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a382438.main := by
  intro k
  constructor
  · rintro ⟨⟨hk1, hpp, H⟩, hsq⟩
    exact OMA.core hk1 hpp hsq
      (fun n u p hn hu hreg hp hpr hne => OMA.red H hn (by omega) hu hreg hp hpr hne)
  · rintro (rfl | rfl)
    · exact ⟨⟨by norm_num, OMA.npp (by norm_num) (by norm_num), OMA.cl12⟩, by decide⟩
    · exact ⟨⟨by norm_num, OMA.npp (by norm_num) (by norm_num), OMA.cl24⟩, by decide⟩
