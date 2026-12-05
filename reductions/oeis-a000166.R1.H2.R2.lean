import OMAReductions.R_oeis_a000166_R1
import Mathlib

namespace OMA.R_oeis_a000166_R1_H2_R2

open Finset

def H1 : Prop := ∀ b a : ℕ, b % 2 = 1 → 10000 < 3 * b ^ 2 + 1 →
  ¬ 3 ∣ b → ¬ 11 ∣ b → ¬ 23 ∣ b → ¬ 29 ∣ b → ¬ 31 ∣ b →
  numDerangements (3 * b ^ 2 + 1) ≠ a ^ 2

def H2 : Prop := ∀ b a : ℕ, b % 2 = 1 → 10000 < 11 * b ^ 2 + 1 →
  ¬ 5 ∣ b → ¬ 7 ∣ b → ¬ 13 ∣ b → ¬ 19 ∣ b → ¬ 9 ∣ b →
  ¬ (b % 11 = 3 ∨ b % 11 = 8 ∨ b % 11 = 4 ∨ b % 11 = 7) →
  ¬ (b % 27 = 3 ∨ b % 27 = 24 ∨ b % 27 = 6 ∨ b % 27 = 21) →
  numDerangements (11 * b ^ 2 + 1) ≠ a ^ 2

def H3 : Prop := ∀ s b a : ℕ, Squarefree s →
  (∀ p ∈ s.primeFactors, p ∣ numDerangements p + numDerangements (p - 1)) →
  (∃ p ∈ s.primeFactors, p ≠ 3 ∧ p ≠ 11) → (s % 8 = 3 ∨ s % 8 = 5) → b % 2 = 1 →
  10000 < s * b ^ 2 + 1 → numDerangements (s * b ^ 2 + 1) ≠ a ^ 2
theorem U_zero : ((-1:ℤ)^(0) * (numDerangements (0) : ℤ)) = 1 := by simp

theorem U_succ (n : ℕ) : ((-1:ℤ)^(n+1) * (numDerangements (n+1) : ℤ)) = -((n:ℤ)+1) * ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) + 1 := by
  have hsq : ((-1:ℤ)^n)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  rw [pow_succ, numDerangements_succ]
  linear_combination hsq

theorem U_rec (n : ℕ) :
    ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) = (Nat.rec (motive := fun _ => ℤ) 1 (fun k r => -((k:ℤ)+1) * r + 1) n : ℤ) := by
  induction n with
  | zero => simp
  | succ n ih => rw [U_succ, ih]

theorem U_odd (n : ℕ) (h : n % 2 = 1) : ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) = -(numDerangements (n) : ℤ) := by
  have : Odd n := Nat.odd_iff.mpr h
  rw [this.neg_one_pow]; ring

theorem U_even (n : ℕ) (h : n % 2 = 0) : ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) = (numDerangements (n) : ℤ) := by
  have : Even n := Nat.even_iff.mpr h
  rw [this.neg_one_pow]; ring

theorem u_period (m d : ℕ) : ∃ c : ℤ, ((-1:ℤ)^(m+d) * (numDerangements (m+d) : ℤ)) = ((-1:ℤ)^(d) * (numDerangements (d) : ℤ)) + (m:ℤ) * c := by
  induction d with
  | zero =>
    cases m with
    | zero => exact ⟨0, by simp⟩
    | succ m => exact ⟨-((-1:ℤ)^(m) * (numDerangements (m) : ℤ)), by simp only [Nat.add_zero]; rw [U_succ, U_zero]; push_cast; ring⟩
  | succ d ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨-(((-1:ℤ)^(m+d) * (numDerangements (m+d) : ℤ))) - ((d:ℤ)+1) * c, ?_⟩
    have e1 : ((-1:ℤ)^(m+(d+1)) * (numDerangements (m+(d+1)) : ℤ)) = -(((m+d:ℕ):ℤ)+1) * ((-1:ℤ)^(m+d) * (numDerangements (m+d) : ℤ)) + 1 := U_succ (m+d)
    have e2 : ((-1:ℤ)^(d+1) * (numDerangements (d+1) : ℤ)) = -((d:ℤ)+1) * ((-1:ℤ)^(d) * (numDerangements (d) : ℤ)) + 1 := U_succ d
    have e3 : ((m+d:ℕ):ℤ) = (m:ℤ)+(d:ℤ) := by simp
    rw [e1, e2, e3]; grind

theorem small_root (m : Nat) (hm : 0 < m) (x c : Nat) (h : m ∣ x*x + c) :
    ∃ y, 2*y ≤ m ∧ m ∣ y*y + c := by
  obtain ⟨t, ht⟩ := h
  have hx : x = m * (x/m) + x % m := (Nat.div_add_mod x m).symm
  have hl := Nat.mod_lt x hm
  generalize x / m = q at hx
  generalize x % m = r at hx hl
  have h1 : m ∣ r*r + c := by
    have : m ∣ m * (m*q*q + 2*q*r) + (r*r + c) := ⟨t, by rw [← ht, hx]; grind⟩
    exact (Nat.dvd_add_right (Nat.dvd_mul_right m _)).mp this
  by_cases hr : 2*r ≤ m
  · exact ⟨r, hr, h1⟩
  · refine ⟨m - r, by omega, ?_⟩
    obtain ⟨s, hs⟩ : ∃ s, m = r + s := ⟨m - r, by omega⟩
    have e : m - r = s := by omega
    rw [e]
    obtain ⟨w, hw⟩ := h1
    have : m ∣ m * (2*r) + (s*s + c) := by
      refine ⟨w + m, ?_⟩
      have : m*(w+m) = (r*r+c) + m*m := by rw [hw]; grind
      rw [this, hs]; grind
    exact (Nat.dvd_add_right (Nat.dvd_mul_right m _)).mp this

theorem mod_mul (a b k : Nat) : (a*b) % k = ((a%k)*(b%k)) % k := Nat.mul_mod a b k

theorem no_neg_one (m : Nat) : m % 4 = 3 → ∀ x, ¬ m ∣ x*x + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm x hx
    obtain ⟨y, hy, t, ht⟩ := small_root m (by omega) x 1 hx
    have hlt : t < m := by
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [← ht]
      have : (2*y)*(2*y) ≤ m*m := Nat.mul_le_mul hy hy
      have : 3*3 ≤ m*m := Nat.mul_le_mul (by omega) (by omega)
      grind
    have key : ((m%4)*(t%4))%4 = ((y%4)*(y%4)+1)%4 := by
      rw [← mod_mul, ← ht]
      have := mod_mul y y 4
      omega
    rw [hm] at key
    have hy4 : y%4 < 4 := Nat.mod_lt _ (by omega)
    have ht4 : t%4 < 4 := Nat.mod_lt _ (by omega)
    have c : t % 4 = 3 ∨ t % 4 = 2 := by
      have : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
      rcases this with h|h|h|h <;> rw [h] at key <;> omega
    rcases c with c | c
    · exact ih t hlt c y ⟨m, by rw [ht, Nat.mul_comm]⟩
    ·
      obtain ⟨s, hs⟩ : ∃ s, t = 2*s := ⟨t/2, by omega⟩
      have hyo : y % 2 = 1 := by
        have : y%4=0 ∨ y%4=1 ∨ y%4=2 ∨ y%4=3 := by omega
        rw [c] at key
        rcases this with h|h|h|h <;> rw [h] at key <;> omega
      obtain ⟨z, hz⟩ : ∃ z, y = 2*z+1 := ⟨y/2, by omega⟩
      have e : m*s = 2*(z*z+z) + 1 := by
        have : y*y+1 = 2*(m*s) := by rw [ht, hs]; grind
        rw [hz] at this; grind
      have ev : (z*z+z) % 2 = 0 := by
        rw [Nat.add_mod, mod_mul]
        rcases Nat.mod_two_eq_zero_or_one z with h|h <;> rw [h]
      have : (m*s)%4 = 1 := by omega
      rw [mod_mul, hm] at this
      have hs3 : s % 4 = 3 := by omega
      exact ih s (by omega) hs3 y ⟨2*m, by rw [ht, hs]; grind⟩

theorem no_neg_two (m : Nat) : (m % 8 = 5 ∨ m % 8 = 7) → ∀ x, ¬ m ∣ x*x + 2 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro hm x hx
    obtain ⟨y, hy, t, ht⟩ := small_root m (by omega) x 2 hx
    have hlt : t < m := by
      apply Nat.lt_of_mul_lt_mul_left (a := m)
      rw [← ht]
      have : (2*y)*(2*y) ≤ m*m := Nat.mul_le_mul hy hy
      have : 5*5 ≤ m*m := Nat.mul_le_mul (by omega) (by omega)
      grind
    rcases Nat.mod_two_eq_zero_or_one y with h2 | h2
    · obtain ⟨z, hz⟩ : ∃ z, y = 2*z := ⟨y/2, by omega⟩
      have e0 : m*t = 2*(2*(z*z)+1) := by rw [← ht, hz]; grind
      have tev : t % 2 = 0 := by
        have : (m*t)%2 = 0 := by omega
        rw [mod_mul] at this
        have hm2 : m % 2 = 1 := by omega
        rw [hm2] at this; omega
      obtain ⟨s, hs⟩ : ∃ s, t = 2*s := ⟨t/2, by omega⟩
      have e : m*s = 2*(z*z)+1 := by
        have : m*t = 2*(m*s) := by rw [hs]; grind
        omega
      have sq : (z*z)%4 = 0 ∨ (z*z)%4 = 1 := by
        rw [mod_mul]
        have : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega
        rcases this with h|h|h|h <;> rw [h] <;> simp
      have k : (m*s)%8 = 1 ∨ (m*s)%8 = 3 := by omega
      rw [mod_mul] at k
      have hs' : s%8 = 5 ∨ s%8 = 7 := by
        rcases hm with h|h <;> rw [h] at k <;> omega
      exact ih s (by omega) hs' y ⟨2*m, by rw [ht, hs]; grind⟩
    · have sq : (y*y)%8 = 1 := by
        rw [mod_mul]
        have : y%8=1 ∨ y%8=3 ∨ y%8=5 ∨ y%8=7 := by omega
        rcases this with h|h|h|h <;> rw [h]
      have k : (m*t)%8 = 3 := by omega
      rw [mod_mul] at k
      have ht' : t%8 = 5 ∨ t%8 = 7 := by
        rcases hm with h|h <;> rw [h] at k <;> omega
      exact ih t hlt ht' y ⟨m, by rw [ht, Nat.mul_comm]⟩

theorem D_odd (n : ℕ) (h : n % 2 = 1) : (numDerangements (n) : ℤ) = - ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) := by
  rw [U_odd n h]; ring

theorem D_even (n : ℕ) (h : n % 2 = 0) : (numDerangements (n) : ℤ) = ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) := by
  rw [U_even n h]

theorem to_nat (m r c : Nat) (w : Int) (h : (r:Int)*r + c = m * w) : m ∣ r*r + c := by
  have : (m:Int) ∣ ((r*r+c : Nat) : Int) := ⟨w, by simpa using h⟩
  exact Int.natCast_dvd_natCast.mp this

theorem odd_not_square (n r : Nat) (hn : 3 ≤ n) (ho : n % 2 = 1) : numDerangements (n) ≠ r*r := by
  intro h
  have hD := D_odd n ho
  have hr : (numDerangements (n) : Int) = (r:Int)*r := by rw [h]; simp
  by_cases h4 : n % 4 = 3
  · obtain ⟨c, hc⟩ := u_period n 0
    rw [Nat.add_zero] at hc
    have u0 : ((-1:ℤ)^(0) * (numDerangements (0) : ℤ)) = 1 := U_zero
    exact no_neg_one n h4 r (to_nat n r 1 (-c) (by rw [u0] at hc; grind))
  · obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n-2, by omega⟩
    obtain ⟨c, hc⟩ := u_period m 2
    rw [← hm] at hc
    have u2 : ((-1:ℤ)^(2) * (numDerangements (2) : ℤ)) = 1 := by simp [numDerangements_add_two]
    exact no_neg_one m (by omega) r (to_nat m r 1 (-c) (by rw [u2] at hc; grind))

theorem even_not_square (n r : Nat) (hn : 8 ≤ n) (h8 : n % 8 = 0 ∨ n % 8 = 2) : numDerangements (n) ≠ r*r := by
  intro h
  have hD := D_even n (by omega)
  have hr : (numDerangements (n) : Int) = (r:Int)*r := by rw [h]; simp
  obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n-3, by omega⟩
  obtain ⟨c, hc⟩ := u_period m 3
  rw [← hm] at hc
  have u3 : ((-1:ℤ)^(3) * (numDerangements (3) : ℤ)) = -2 := by simp [numDerangements_add_two]
  exact no_neg_two m (by omega) r (to_nat m r 2 c (by rw [u3] at hc; grind))

theorem even_power_restricts (n a j : Nat) (hn : 2 < n) (h : numDerangements (n) = a ^ (2*j)) :
    n % 8 = 4 ∨ n % 8 = 6 := by
  have hs : numDerangements (n) = (a^j)*(a^j) := by rw [h, ← Nat.pow_add]; congr 1; omega
  by_cases ho : n % 2 = 1
  · exact absurd hs (odd_not_square n _ (by omega) ho)
  · by_cases h8 : n % 8 = 0 ∨ n % 8 = 2
    · exact absurd hs (even_not_square n _ (by omega) h8)
    · omega

theorem coprime_of (p a : ℕ) (hp : p.Prime) (h : ¬ p ∣ a) : Nat.Coprime p a :=
  (Nat.Prime.coprime_iff_not_dvd hp).mpr h

theorem split_pow (p : Nat) (hp : 2 ≤ p) (a : Nat) : 0 < a → ∃ s w, a = p^s * w ∧ ¬ p ∣ w := by
  induction a using Nat.strongRecOn with
  | ind a ih =>
    intro ha
    by_cases h : p ∣ a
    · obtain ⟨b, hb⟩ := h
      have hb0 : 0 < b := by
        rcases Nat.eq_zero_or_pos b with z | z
        · subst z; omega
        · exact z
      have : b < a := by
        rw [hb]; have := Nat.mul_le_mul_right b hp; omega
      obtain ⟨s, w, e, hw⟩ := ih b this hb0
      exact ⟨s+1, w, by rw [hb, e, Nat.pow_succ]; grind, hw⟩
    · exact ⟨0, a, by simp, h⟩

theorem uniq_pow (p : Nat) (hp : 2 ≤ p) (i j x y : Nat) (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : p^i * x = p^j * y) : i = j := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => rfl
    | succ j => exact absurd ⟨p^j*y, by rw [Nat.pow_succ] at h; grind⟩ hx
  | succ i ih =>
    cases j with
    | zero => exact absurd ⟨p^i*x, by rw [Nat.pow_succ] at h; grind⟩ hy
    | succ j =>
      have : p^i*x = p^j*y := by
        apply Nat.eq_of_mul_eq_mul_left (show 0 < p by omega)
        rw [Nat.pow_succ, Nat.pow_succ] at h; grind
      rw [ih j this]

theorem prime_pow_not_dvd (p w k : ℕ) (hp : p.Prime) (h : ¬ p ∣ w) : ¬ p ∣ w^k := by
  intro hd
  exact h (hp.dvd_of_dvd_pow hd)

theorem E_signed (m : ℕ) : ((numDerangements (m+1) + numDerangements (m) : ℕ):ℤ) = ((-1:ℤ)^(m+1) * (numDerangements (m+1) : ℤ)) - ((-1:ℤ)^(m) * (numDerangements (m) : ℤ)) ∨
    ((numDerangements (m+1) + numDerangements (m) : ℕ):ℤ) = -(((-1:ℤ)^(m+1) * (numDerangements (m+1) : ℤ)) - ((-1:ℤ)^(m) * (numDerangements (m) : ℤ))) := by
  by_cases h : m % 2 = 0
  · right; rw [U_even m h, U_odd (m+1) (by omega)]; push_cast; ring
  · left; rw [U_odd m (by omega), U_even (m+1) (by omega)]; push_cast; ring

theorem dvd_E_iff (p m : Nat) : p ∣ numDerangements (m+1) + numDerangements (m) ↔ (p:Int) ∣ ((-1:ℤ)^(m+1) * (numDerangements (m+1) : ℤ)) - ((-1:ℤ)^(m) * (numDerangements (m) : ℤ)) := by
  rw [← Int.natCast_dvd_natCast]
  rcases E_signed m with h | h
  · rw [h]
  · rw [h]; exact Int.dvd_neg

theorem good_E (p t : Nat) (hg : p.Prime ∧ ¬ p ∣ numDerangements (p) + numDerangements (p-1)) (ht : 1 ≤ t) : ¬ p ∣ numDerangements (p*t) + numDerangements (p*t-1) := by
  have hp := hg.1.two_le
  obtain ⟨q, rfl⟩ : ∃ q, p = q+1 := ⟨p-1, by omega⟩
  obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩
  have e : (q+1)*(s+1) = ((q+1)*s + q) + 1 := by grind
  rw [e, Nat.add_sub_cancel, dvd_E_iff]
  have hb := hg.2
  rw [Nat.add_sub_cancel, dvd_E_iff] at hb
  intro hd; apply hb
  obtain ⟨c1, h1⟩ := u_period ((q+1)*s) q
  obtain ⟨c2, h2⟩ := u_period ((q+1)*s) (q+1)
  obtain ⟨w, hw⟩ := hd
  refine ⟨w - (s:Int)*c2 + (s:Int)*c1, ?_⟩
  have e2 : (q+1)*s + q + 1 = (q+1)*s + (q+1) := by omega
  rw [e2] at hw
  have e3 : (((q+1)*s : Nat):Int) = ((q+1:Nat):Int) * (s:Int) := by simp
  rw [e3] at h1 h2
  grind

theorem good_prime_exponent (n a k p v w : Nat) (hn : 3 ≤ n) (hk : 1 ≤ k) (hg : p.Prime ∧ ¬ p ∣ numDerangements (p) + numDerangements (p-1))
    (hv : 1 ≤ v) (hnw : n - 1 = p^v * w) (hw : ¬ p ∣ w) (h : numDerangements (n) = a^k) : k ∣ v := by
  have hp := hg.1
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  have hm : m + 1 = p^v*w := by omega
  have hD : numDerangements (m+2) = (m+1) * (numDerangements (m+1) + numDerangements (m)) := by rw [numDerangements_add_two]; ring
  have hE : ¬ p ∣ numDerangements (m+1) + numDerangements (m) := by
    obtain ⟨t, ht⟩ : ∃ t, m+1 = p*t := by
      obtain ⟨v', rfl⟩ : ∃ v', v = v'+1 := ⟨v-1, by omega⟩
      exact ⟨p^v'*w, by rw [hm, Nat.pow_succ]; grind⟩
    have t1 : 1 ≤ t := by
      rcases Nat.eq_zero_or_pos t with z | z
      · subst z; omega
      · exact z
    have := good_E p t hg t1
    rw [← ht, Nat.add_sub_cancel] at this; exact this
  have hwE : ¬ p ∣ w * (numDerangements (m+1) + numDerangements (m)) := by
    intro hd
    exact hE ((coprime_of p w hp hw).dvd_of_dvd_mul_left hd)
  have ha : 0 < a := by
    rcases Nat.eq_zero_or_pos a with z | z
    · exfalso
      rw [z, Nat.zero_pow (by omega), hD] at h
      rcases Nat.mul_eq_zero.mp h with h | h
      · omega
      · exact hE (h ▸ Nat.dvd_zero p)
    · exact z
  obtain ⟨s, x, hax, hx⟩ := split_pow p hp.two_le a ha
  have e : p^v * (w * (numDerangements (m+1) + numDerangements (m))) = p^(s*k) * x^k := by
    rw [← Nat.mul_assoc, ← hm, ← hD, h, hax, Nat.mul_pow, Nat.pow_mul]
  have := uniq_pow p hp.two_le v (s*k) _ _ hwE (prime_pow_not_dvd p x k hp hx) e
  exact ⟨s, by rw [this, Nat.mul_comm]⟩

theorem u_class (n m d : Nat) (hd : d ≤ n) (hm : m ∣ n - d) : ∃ c : Int, ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) = ((-1:ℤ)^(d) * (numDerangements (d) : ℤ)) + (m:Int) * c := by
  obtain ⟨s, hs⟩ := hm
  obtain ⟨c, hc⟩ := u_period (m*s) d
  have e : m*s + d = n := by omega
  rw [e] at hc
  refine ⟨s * c, ?_⟩
  rw [hc]; simp; grind

theorem D_eq_mul (n : ℕ) (hn : 2 ≤ n) : numDerangements (n) = (n-1) * (numDerangements ((n)-1) + numDerangements ((n)-2)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m+2 := ⟨n-2, by omega⟩
  rw [numDerangements_add_two, show m+2-1 = m+1 from rfl, show m+2-2 = m from rfl]
  ring

theorem step1 (n a p : ℕ) (hn : 3 ≤ n) (h : numDerangements n = a^2) (hp : p.Prime)
    (hg : ¬ p ∣ numDerangements (p) + numDerangements (p-1)) : Even ((n-1).factorization p) := by
  by_cases hd : p ∣ n-1
  · have hn0 : n - 1 ≠ 0 := by omega
    have e : n - 1 = p ^ (n-1).factorization p * ((n-1) / p ^ (n-1).factorization p) :=
      (Nat.ordProj_mul_ordCompl_eq_self (n-1) p).symm
    have hw := Nat.not_dvd_ordCompl hp hn0
    have hv : 1 ≤ (n-1).factorization p := (hp.dvd_iff_one_le_factorization hn0).mp hd
    have := good_prime_exponent n a 2 p _ _ hn (by norm_num) ⟨hp, hg⟩ hv e hw
      h
    exact even_iff_two_dvd.mpr this
  · rw [Nat.factorization_eq_zero_of_not_dvd hd]; exact ⟨0, rfl⟩

theorem E_mod (n m : ℕ) (hn : 2 ≤ n) (hm : m ∣ n - 1) (hm0 : 1 ≤ m) :
    ∃ c : ℤ, (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = (1 - ((-1:ℤ)^(m-1) * (numDerangements (m-1) : ℤ))) + m * c ∨ (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = -(1 - ((-1:ℤ)^(m-1) * (numDerangements (m-1) : ℤ))) + m * c := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n-2, by omega⟩
  have hk : (numDerangements ((k+2)-1) + numDerangements ((k+2)-2)) = numDerangements (k+1) + numDerangements (k) := by simp
  obtain ⟨c1, h1⟩ := u_class (k+1) m 0 (by omega) (by simpa using hm)
  obtain ⟨t, ht⟩ := hm
  have ht1 : 1 ≤ t := by rcases Nat.eq_zero_or_pos t with z | z <;> [simp [z] at ht; exact z]
  obtain ⟨c2, h2⟩ := u_class k m (m-1) (by
    have : m * 1 ≤ m * t := Nat.mul_le_mul_left m ht1
    omega) ⟨t-1, by
      have : m * t = m * (t-1) + m := by
        obtain ⟨s, rfl⟩ : ∃ s, t = s+1 := ⟨t-1, by omega⟩; simp; ring
      omega⟩
  have u0 : ((-1:ℤ)^(0) * (numDerangements (0) : ℤ)) = 1 := U_zero
  rw [hk]
  rcases E_signed k with h | h
  · exact ⟨c1 - c2, Or.inl (by rw [h, h1, h2, u0]; ring)⟩
  · exact ⟨-(c1 - c2), Or.inr (by rw [h, h1, h2, u0]; ring)⟩

theorem v3_E (n : ℕ) (hn : 2 ≤ n) (h27 : 27 ∣ n - 1) : 9 ∣ (numDerangements ((n)-1) + numDerangements ((n)-2)) ∧ ¬ 27 ∣ (numDerangements ((n)-1) + numDerangements ((n)-2)) := by
  obtain ⟨c, hc⟩ := E_mod n 27 hn h27 (by norm_num)
  have hv : (1 - ((-1:ℤ)^(26) * (numDerangements (26) : ℤ))) % 27 = 18 := by rw [U_rec]; decide +kernel
  obtain ⟨q, hq⟩ : ∃ q, 1 - ((-1:ℤ)^(26) * (numDerangements (26) : ℤ)) = 27 * q + 18 := ⟨(1 - ((-1:ℤ)^(26) * (numDerangements (26) : ℤ))) / 27, by omega⟩
  simp only [show (27:ℕ) - 1 = 26 by norm_num, hq, Nat.cast_ofNat] at hc
  push_cast at hc
  constructor
  · rw [← Int.natCast_dvd_natCast]; push_cast
    rcases hc with h | h
    · exact ⟨3*q+2+3*c, by rw [h]; ring⟩
    · exact ⟨-3*q-2+3*c, by rw [h]; ring⟩
  · rw [← Int.natCast_dvd_natCast]; push_cast
    rintro ⟨w, hw⟩
    rcases hc with h | h <;> rw [h] at hw <;> omega

theorem v11_E (n : ℕ) (hn : 2 ≤ n) (h121 : 121 ∣ n - 1) : 11 ∣ (numDerangements ((n)-1) + numDerangements ((n)-2)) ∧ ¬ 121 ∣ (numDerangements ((n)-1) + numDerangements ((n)-2)) := by
  obtain ⟨c, hc⟩ := E_mod n 121 hn h121 (by norm_num)
  have hv : (1 - ((-1:ℤ)^(120) * (numDerangements (120) : ℤ))) % 121 = 110 := by rw [U_rec]; decide +kernel
  obtain ⟨q, hq⟩ : ∃ q, 1 - ((-1:ℤ)^(120) * (numDerangements (120) : ℤ)) = 121 * q + 110 := ⟨(1 - ((-1:ℤ)^(120) * (numDerangements (120) : ℤ))) / 121, by omega⟩
  simp only [show (121:ℕ) - 1 = 120 by norm_num, hq, Nat.cast_ofNat] at hc
  push_cast at hc
  constructor
  · rw [← Int.natCast_dvd_natCast]; push_cast
    rcases hc with h | h
    · exact ⟨11*q+10+11*c, by rw [h]; ring⟩
    · exact ⟨-11*q-10+11*c, by rw [h]; ring⟩
  · rw [← Int.natCast_dvd_natCast]; push_cast
    rintro ⟨w, hw⟩
    rcases hc with h | h <;> rw [h] at hw <;> omega

theorem D_pos : ∀ m, 1 ≤ numDerangements (m+2) := by
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [numDerangements_add_two]
    have : 1 ≤ numDerangements (m) + numDerangements (m+1) := by
      rcases m with _ | m
      · simp
      · have := ih m (by omega)
        show 1 ≤ numDerangements (m+1) + numDerangements (m+2)
        omega
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))

theorem val_even (n a p : ℕ) (hn : 3 ≤ n) (h : numDerangements n = a^2) :
    Even ((n-1).factorization p + ((numDerangements ((n)-1) + numDerangements ((n)-2))).factorization p) := by
  have hD := D_eq_mul n (by omega)
  rw [h] at hD
  have hE0 : (numDerangements ((n)-1) + numDerangements ((n)-2)) ≠ 0 := by
    intro h0
    have hpos := D_pos (n-2)
    rw [show n - 2 + 2 = n by omega, D_eq_mul n (by omega), h0, mul_zero] at hpos
    omega
  have := congrArg (fun z => z.factorization p) hD
  rw [Nat.factorization_mul (by omega) hE0, Nat.factorization_pow] at this
  simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
  rw [← this]; exact ⟨a.factorization p, by ring⟩

theorem fact_eq (p k m : ℕ) (hp : p.Prime) (hm : m ≠ 0) (h1 : p^k ∣ m) (h2 : ¬ p^(k+1) ∣ m) :
    m.factorization p = k := by
  have a := (hp.pow_dvd_iff_le_factorization hm).mp h1
  have b : ¬ k+1 ≤ m.factorization p := fun h => h2 ((hp.pow_dvd_iff_le_factorization hm).mpr h)
  omega

theorem E_ne_zero (n : ℕ) (hn : 2 ≤ n) : (numDerangements ((n)-1) + numDerangements ((n)-2)) ≠ 0 := by
  intro h0
  have hpos := D_pos (n-2)
  rw [show n - 2 + 2 = n by omega, D_eq_mul n hn, h0, mul_zero] at hpos
  omega

theorem step3 (n a b : ℕ) (hn : 3 ≤ n) (h : numDerangements n = a^2) (hb : n - 1 = 3 * b^2) :
    ¬ 3 ∣ b ∧ ¬ 11 ∣ b := by
  have hb0 : b ≠ 0 := by rintro rfl; omega
  have hE := E_ne_zero n (by omega)
  have p3 : Nat.Prime 3 := by norm_num
  have p11 : Nat.Prime 11 := by norm_num
  have f3 : (n-1).factorization 3 = 1 + 2 * b.factorization 3 := by
    rw [hb, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hb0), Nat.factorization_pow]
    simp [p3.factorization_self]
  have f11 : (n-1).factorization 11 = 2 * b.factorization 11 := by
    rw [hb, Nat.factorization_mul (by norm_num) (pow_ne_zero 2 hb0), Nat.factorization_pow]
    simp [Nat.factorization_eq_zero_of_not_dvd (show ¬ 11 ∣ 3 by norm_num)]
  constructor
  · intro h3
    have h27 : 27 ∣ n - 1 := by
      obtain ⟨c, rfl⟩ := h3; exact ⟨c^2, by rw [hb]; ring⟩
    obtain ⟨e1, e2⟩ := v3_E n (by omega) h27
    have fE : ((numDerangements ((n)-1) + numDerangements ((n)-2))).factorization 3 = 2 := fact_eq 3 2 _ p3 hE e1 e2
    have hev := val_even n a 3 hn h
    rw [f3, fE] at hev
    obtain ⟨r, hr⟩ := hev
    omega
  · intro h11
    have h121 : 121 ∣ n - 1 := by
      obtain ⟨c, rfl⟩ := h11; exact ⟨3*c^2, by rw [hb]; ring⟩
    obtain ⟨e1, e2⟩ := v11_E n (by omega) h121
    have fE : ((numDerangements ((n)-1) + numDerangements ((n)-2))).factorization 11 = 1 := fact_eq 11 1 _ p11 hE (by simpa using e1) e2
    have hev := val_even n a 11 hn h
    rw [f11, fE] at hev
    obtain ⟨r, hr⟩ := hev
    omega

theorem sq_unit (q : ℕ) [hq : Fact q.Prime] :
    ∀ y x z : ℕ, y ≠ 0 → x * y^2 = z^2 → ¬ q ∣ x → IsSquare ((x : ℕ) : ZMod q) := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
    intro x z hy h hx
    by_cases hqy : q ∣ y
    · obtain ⟨y', rfl⟩ := hqy
      have hq0 : q ≠ 0 := hq.out.ne_zero
      have hz : q ∣ z := by
        apply hq.out.dvd_of_dvd_pow (n := 2)
        rw [← h]; exact Dvd.dvd.mul_left (dvd_pow (dvd_mul_right q y') (by norm_num)) _
      obtain ⟨z', rfl⟩ := hz
      have h' : x * y'^2 = z'^2 := by
        have : q^2 * (x * y'^2) = q^2 * z'^2 := by rw [← mul_pow, ← h]; ring
        exact Nat.eq_of_mul_eq_mul_left (by positivity) this
      have hy' : y' ≠ 0 := by rintro rfl; simp at hy
      have hlt : y' < q * y' := by
        have := hq.out.two_le
        have : 0 < y' := Nat.pos_of_ne_zero hy'
        nlinarith
      exact ih y' hlt x z' hy' h' hx
    · have hy0 : ((y : ℕ) : ZMod q) ≠ 0 := by
        rw [Ne, ZMod.natCast_eq_zero_iff]; exact hqy
      refine ⟨(z : ZMod q) * (y : ZMod q)⁻¹, ?_⟩
      have hc : ((x : ℕ) : ZMod q) * (y : ZMod q)^2 = (z : ZMod q)^2 := by exact_mod_cast congrArg (fun t : ℕ => (t : ZMod q)) h
      field_simp
      linear_combination hc

theorem odd_val (q : ℕ) (hq : q.Prime) : ∀ k z w : ℕ, ¬ q ∣ w → q^(2*k+1) * w ≠ z^2 := by
  intro k
  induction k with
  | zero =>
    intro z w hw h
    have hz : q ∣ z := hq.dvd_of_dvd_pow (n := 2) (by rw [← h]; simp)
    obtain ⟨z', rfl⟩ := hz
    have : q * w = q * (q * z'^2) := by rw [show q^(2*0+1) * w = q * w by ring] at h; rw [h]; ring
    have := Nat.eq_of_mul_eq_mul_left hq.pos this
    exact hw ⟨z'^2, this⟩
  | succ k ih =>
    intro z w hw h
    have hz : q ∣ z := hq.dvd_of_dvd_pow (n := 2) (by
      rw [← h]; exact Dvd.dvd.mul_right (dvd_pow_self q (by omega)) _)
    obtain ⟨z', rfl⟩ := hz
    have : q^2 * (q^(2*k+1) * w) = q^2 * z'^2 := by rw [← mul_pow, ← h]; ring
    exact ih z' w hw (Nat.eq_of_mul_eq_mul_left (by have := hq.pos; positivity) this)

theorem E_int (n : ℕ) (hn : 2 ≤ n) (he : n % 2 = 0) :
    (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = ((-1:ℤ)^(n-2) * (numDerangements (n-2) : ℤ)) - ((-1:ℤ)^(n-1) * (numDerangements (n-1) : ℤ)) := by
  have h1 := D_odd (n-1) (by omega)
  have h2 := D_even (n-2) (by omega)
  push_cast; linear_combination h1 + h2

theorem ucong (n d m : ℕ) (w : ℤ) (hd : d ≤ n) (h : (n:ℤ) - d = m * w) :
    ∃ c : ℤ, ((-1:ℤ)^(n) * (numDerangements (n) : ℤ)) = ((-1:ℤ)^(d) * (numDerangements (d) : ℤ)) + m * c := by
  apply u_class n m d hd
  have : ((n - d : ℕ) : ℤ) = m * w := by push_cast [Nat.cast_sub hd]; exact h
  exact Int.natCast_dvd_natCast.mp ⟨w, this⟩

theorem fam_D (s b : ℕ) (hb : 1 ≤ b) (hs : 1 ≤ s) :
    numDerangements (s*b^2+1) = s * b^2 * (numDerangements ((s*b^2+1)-1) + numDerangements ((s*b^2+1)-2)) := by
  rw [D_eq_mul _ (by nlinarith)]; simp

theorem fam_even (s b : ℕ) (hs : s % 2 = 1) (hb : b % 2 = 1) : (s*b^2+1) % 2 = 0 := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hb, hs]

theorem prime_div_b (s b q a : ℕ) [Fact q.Prime] (hs : s % 2 = 1) (hb : b % 2 = 1)
    (hqb : q ∣ b) (hqs : ¬ q ∣ s) (hE : ¬ (q:ℤ) ∣ ((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1)
    (h : numDerangements (s*b^2+1) = a^2) :
    IsSquare ((((s:ℤ) * (((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1)) : ℤ) : ZMod q) := by
  have hqp : q.Prime := Fact.out
  have hb1 : 1 ≤ b := by omega
  have hs1 : 1 ≤ s := by omega
  set n := s*b^2+1 with hn
  have hD := fam_D s b hb1 hs1
  rw [h, ← hn] at hD
  have he := fam_even s b hs hb
  have hqb' : q ≤ b := Nat.le_of_dvd hb1 hqb
  have hsb : b ≤ s * b^2 := by nlinarith

  have hEi := E_int n (by omega) he
  obtain ⟨t, ht⟩ := hqb
  obtain ⟨c1, hc1⟩ := ucong (n-1) 0 q (s * q * t^2) (by omega) (by
    rw [show n - 1 = s * b^2 by omega, ht]; push_cast; ring)
  obtain ⟨c2, hc2⟩ := ucong (n-2) (q-1) q ((s:ℤ) * q * t^2 - 1) (by omega) (by
    have hq1 : 1 ≤ q := hqp.one_le
    have e1 : ((n - 2 : ℕ) : ℤ) = ((s * b^2 : ℕ) : ℤ) - 1 := by
      rw [show n - 2 = s * b^2 - 1 by omega, Nat.cast_sub (by omega)]; simp
    rw [e1, Nat.cast_sub hq1, ht]; push_cast; ring)
  have hu0 : ((-1:ℤ)^(0) * (numDerangements (0) : ℤ)) = 1 := U_zero
  have hEq : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = (((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1) + q * (c2 - c1) := by
    rw [hEi, hc1, hc2, hu0]; ring
  have hEz : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ZMod q) = (((((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1) : ℤ) : ZMod q) := by
    have := congrArg (fun z : ℤ => (z : ZMod q)) hEq
    push_cast at this ⊢; rw [this]; simp
  have hx : ¬ q ∣ s * (numDerangements ((n)-1) + numDerangements ((n)-2)) := by
    intro hd
    rcases (Nat.Prime.dvd_mul hqp).mp hd with h1 | h1
    · exact hqs h1
    · apply hE
      have : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h1
      rw [hEz] at this
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  have hsq := sq_unit q b (s * (numDerangements ((n)-1) + numDerangements ((n)-2))) a (by omega) (by rw [hD]; ring) hx
  have : (((s * (numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ)) : ZMod q) = ((((s:ℤ) * (((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1)) : ℤ) : ZMod q) := by
    push_cast at hEz ⊢; linear_combination (s : ZMod q) * hEz
  rwa [this] at hsq

theorem not_dvd_b (s b q a : ℕ) [Fact q.Prime] (hs : s % 2 = 1) (hb : b % 2 = 1)
    (hqs : ¬ q ∣ s) (hns : ¬ IsSquare ((((s:ℤ) * (((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1)) : ℤ) : ZMod q))
    (h : numDerangements (s*b^2+1) = a^2) : ¬ q ∣ b := by
  intro hqb
  apply hns
  refine prime_div_b s b q a hs hb hqb hqs ?_ h
  intro hd
  apply hns
  have : (((((-1:ℤ)^(q-1) * (numDerangements (q-1) : ℤ)) - 1) : ℤ) : ZMod q) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hd
  refine ⟨0, ?_⟩; push_cast at this ⊢; rw [this]; simp

theorem ns_11_5 : ¬ IsSquare ((((11:ℤ) * (((-1:ℤ)^(5-1) * (numDerangements (5-1) : ℤ)) - 1)) : ℤ) : ZMod 5) := by simp only [U_rec]; decide +kernel

theorem ns_11_7 : ¬ IsSquare ((((11:ℤ) * (((-1:ℤ)^(7-1) * (numDerangements (7-1) : ℤ)) - 1)) : ℤ) : ZMod 7) := by simp only [U_rec]; decide +kernel

theorem ns_11_13 : ¬ IsSquare ((((11:ℤ) * (((-1:ℤ)^(13-1) * (numDerangements (13-1) : ℤ)) - 1)) : ℤ) : ZMod 13) := by simp only [U_rec]; decide +kernel

theorem ns_11_19 : ¬ IsSquare ((((11:ℤ) * (((-1:ℤ)^(19-1) * (numDerangements (19-1) : ℤ)) - 1)) : ℤ) : ZMod 19) := by simp only [U_rec]; decide +kernel

theorem ns_3_23 : ¬ IsSquare ((((3:ℤ) * (((-1:ℤ)^(23-1) * (numDerangements (23-1) : ℤ)) - 1)) : ℤ) : ZMod 23) := by simp only [U_rec]; decide +kernel

theorem ns_3_29 : ¬ IsSquare ((((3:ℤ) * (((-1:ℤ)^(29-1) * (numDerangements (29-1) : ℤ)) - 1)) : ℤ) : ZMod 29) := by simp only [U_rec]; decide +kernel

theorem ns_3_31 : ¬ IsSquare ((((3:ℤ) * (((-1:ℤ)^(31-1) * (numDerangements (31-1) : ℤ)) - 1)) : ℤ) : ZMod 31) := by simp only [U_rec]; decide +kernel

theorem fam11_small_primes (b a : ℕ) (hb : b % 2 = 1) (h : numDerangements (11*b^2+1) = a^2) :
    ¬ 5 ∣ b ∧ ¬ 7 ∣ b ∧ ¬ 13 ∣ b ∧ ¬ 19 ∣ b := by
  haveI : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 13) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 19) := ⟨by norm_num⟩
  exact ⟨not_dvd_b 11 b 5 a (by norm_num) hb (by norm_num) ns_11_5 h,
   not_dvd_b 11 b 7 a (by norm_num) hb (by norm_num) ns_11_7 h,
   not_dvd_b 11 b 13 a (by norm_num) hb (by norm_num) ns_11_13 h,
   not_dvd_b 11 b 19 a (by norm_num) hb (by norm_num) ns_11_19 h⟩

theorem fam3_small_primes (b a : ℕ) (hb : b % 2 = 1) (h : numDerangements (3*b^2+1) = a^2) :
    ¬ 23 ∣ b ∧ ¬ 29 ∣ b ∧ ¬ 31 ∣ b := by
  haveI : Fact (Nat.Prime 23) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 29) := ⟨by norm_num⟩
  haveI : Fact (Nat.Prime 31) := ⟨by norm_num⟩
  exact ⟨not_dvd_b 3 b 23 a (by norm_num) hb (by norm_num) ns_3_23 h,
   not_dvd_b 3 b 29 a (by norm_num) hb (by norm_num) ns_3_29 h,
   not_dvd_b 3 b 31 a (by norm_num) hb (by norm_num) ns_3_31 h⟩

theorem v99 : (((-1:ℤ)^(99-1) * (numDerangements (99-1) : ℤ)) - ((-1:ℤ)^(99) * (numDerangements (99) : ℤ))) % 121 = 11 * 7 := by
  simp only [U_rec]; decide +kernel

theorem v55 : (((-1:ℤ)^(55-1) * (numDerangements (55-1) : ℤ)) - ((-1:ℤ)^(55) * (numDerangements (55) : ℤ))) % 121 = 11 * 8 := by
  simp only [U_rec]; decide +kernel

theorem v18 : (((-1:ℤ)^(18-1) * (numDerangements (18-1) : ℤ)) - ((-1:ℤ)^(18) * (numDerangements (18) : ℤ))) % 81 = 27 * 2 := by
  simp only [U_rec]; decide +kernel

theorem v72 : (((-1:ℤ)^(72-1) * (numDerangements (72-1) : ℤ)) - ((-1:ℤ)^(72) * (numDerangements (72) : ℤ))) % 81 = 27 * 1 := by
  simp only [U_rec]; decide +kernel

theorem fam11_mod11 (b a : ℕ) (hb : b % 2 = 1)
    (hc : b % 11 = 3 ∨ b % 11 = 8 ∨ b % 11 = 4 ∨ b % 11 = 7)
    (h : numDerangements (11*b^2+1) = a^2) : False := by
  have hb1 : 1 ≤ b := by omega
  set n := 11*b^2+1 with hn
  have hD := fam_D 11 b hb1 (by norm_num)
  rw [h, ← hn] at hD
  have he := fam_even 11 b (by norm_num) hb
  have hEi := E_int n (by omega) he
  set k := b / 11 with hk
  obtain ⟨r, e0, hr, hrb, hw, hv⟩ : ∃ r e0 : ℕ, 2 ≤ r ∧ r ≤ n - 1 ∧
      (∃ w : ℤ, ((n - 1 : ℕ) : ℤ) - r = 121 * w) ∧
      ((((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ))) % 121 = 11 * e0 ∧ (e0 = 7 ∨ e0 = 8)) := by
    have hn1 : n - 1 = 11 * b^2 := by omega
    rcases hc with h3 | h3 | h3 | h3
    · refine ⟨99, 7, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨11 * k^2 + 6 * k, ?_⟩, ?_⟩
      · rw [hn1, show b = 11 * k + 3 by omega]; push_cast; ring
      · exact ⟨v99, by norm_num⟩
    · refine ⟨99, 7, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨11 * k^2 + 16 * k + 5, ?_⟩, ?_⟩
      · rw [hn1, show b = 11 * k + 8 by omega]; push_cast; ring
      · exact ⟨v99, by norm_num⟩
    · refine ⟨55, 8, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨11 * k^2 + 8 * k + 1, ?_⟩, ?_⟩
      · rw [hn1, show b = 11 * k + 4 by omega]; push_cast; ring
      · exact ⟨v55, by norm_num⟩
    · refine ⟨55, 8, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨11 * k^2 + 14 * k + 4, ?_⟩, ?_⟩
      · rw [hn1, show b = 11 * k + 7 by omega]; push_cast; ring
      · exact ⟨v55, by norm_num⟩
  obtain ⟨hv, he0⟩ := hv
  obtain ⟨w, hw⟩ := hw
  obtain ⟨c1, hc1⟩ := ucong (n-1) r 121 w hrb hw
  obtain ⟨c2, hc2⟩ := ucong (n-2) (r-1) 121 w (by omega) (by
    have : ((n - 2 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - 1 := by omega
    have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push_cast; linarith)
  obtain ⟨q, hq⟩ : ∃ q, ((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ)) = 121 * q + 11 * e0 := ⟨(((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ))) / 121, by omega⟩
  have hEq : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = 11 * (11 * (q + c2 - c1) + e0) := by
    rw [hEi, hc1, hc2]; push_cast; linarith
  set e := (numDerangements ((n)-1) + numDerangements ((n)-2)) / 11 with hedef
  have hE11 : (numDerangements ((n)-1) + numDerangements ((n)-2)) = 11 * e := by omega
  have he11 : e % 11 = e0 := by omega
  have hsq := @sq_unit 11 ⟨by norm_num⟩ (11 * b) e a (by omega) (by rw [hD, hE11]; ring) (by omega)
  have : ((e : ℕ) : ZMod 11) = ((e0 : ℕ) : ZMod 11) := by
    rw [ZMod.natCast_eq_natCast_iff']; omega
  rw [this] at hsq
  rcases he0 with rfl | rfl <;> revert hsq <;> decide

theorem fam11_nine (b a : ℕ) (hb : b % 2 = 1) (h9 : 9 ∣ b)
    (h : numDerangements (11*b^2+1) = a^2) : False := by
  have hb1 : 1 ≤ b := by omega
  set n := 11*b^2+1 with hn
  have hD := fam_D 11 b hb1 (by norm_num)
  rw [h, ← hn] at hD
  have he := fam_even 11 b (by norm_num) hb
  have hEi := E_int n (by omega) he
  obtain ⟨k, rfl⟩ := h9
  have hk : 1 ≤ k := by omega
  obtain ⟨c1, hc1⟩ := ucong (n-1) 0 27 (33 * k^2) (by omega) (by
    rw [show n - 1 = 11 * (9*k)^2 by omega]; push_cast; ring)
  obtain ⟨c2, hc2⟩ := ucong (n-2) 26 27 (33 * k^2 - 1) (by
    have : 81 ≤ 11 * (9 * k)^2 := by nlinarith
    omega) (by
    rw [show n - 2 = 11 * (9*k)^2 - 1 by omega]
    push_cast [Nat.cast_sub (show 1 ≤ 11 * (9*k)^2 by nlinarith)]; ring)
  have hv : (((-1:ℤ)^(26) * (numDerangements (26) : ℤ)) - 1) % 27 = 9 := by rw [U_rec]; decide +kernel
  obtain ⟨q, hq⟩ : ∃ q, ((-1:ℤ)^(26) * (numDerangements (26) : ℤ)) - 1 = 27 * q + 9 := ⟨(((-1:ℤ)^(26) * (numDerangements (26) : ℤ)) - 1) / 27, by omega⟩
  have hu0 : ((-1:ℤ)^(0) * (numDerangements (0) : ℤ)) = 1 := U_zero
  have hEq : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = 9 * (3 * (q + c2 - c1) + 1) := by
    rw [hEi, hc1, hc2, hu0]; push_cast; linarith
  set e := (numDerangements ((n)-1) + numDerangements ((n)-2)) / 9 with hedef
  have hE9 : (numDerangements ((n)-1) + numDerangements ((n)-2)) = 9 * e := by omega
  have he3 : e % 3 = 1 := by omega
  have hsq := sq_unit 3 (3 * (9 * k)) (11 * e) a (by omega) (by rw [hD, hE9]; ring) (by omega)
  have : ((11 * e : ℕ) : ZMod 3) = ((2 : ℕ) : ZMod 3) := by
    rw [ZMod.natCast_eq_natCast_iff']; omega
  rw [this] at hsq
  revert hsq; decide

theorem fam11_three (b a : ℕ) (hb : b % 2 = 1)
    (hc : b % 27 = 3 ∨ b % 27 = 24 ∨ b % 27 = 6 ∨ b % 27 = 21)
    (h : numDerangements (11*b^2+1) = a^2) : False := by
  have hb1 : 1 ≤ b := by omega
  set n := 11*b^2+1 with hn
  have hD := fam_D 11 b hb1 (by norm_num)
  rw [h, ← hn] at hD
  have he := fam_even 11 b (by norm_num) hb
  have hEi := E_int n (by omega) he
  set k := b / 27 with hk
  obtain ⟨c, hc3⟩ : ∃ c, b = 3 * c := ⟨b / 3, by omega⟩
  have hc3' : ¬ 3 ∣ c := by omega
  obtain ⟨r, e0, hr, hrb, hw, hv⟩ : ∃ r e0 : ℕ, 2 ≤ r ∧ r ≤ n - 1 ∧
      (∃ w : ℤ, ((n - 1 : ℕ) : ℤ) - r = 81 * w) ∧
      ((((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ))) % 81 = 27 * e0 ∧ (e0 = 1 ∨ e0 = 2)) := by
    have hn1 : n - 1 = 11 * b^2 := by omega
    rcases hc with h3 | h3 | h3 | h3
    · refine ⟨18, 2, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨99 * k^2 + 22 * k + 1, ?_⟩, ?_⟩
      · rw [hn1, show b = 27 * k + 3 by omega]; push_cast; ring
      · exact ⟨v18, by norm_num⟩
    · refine ⟨18, 2, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨99 * k^2 + 176 * k + 78, ?_⟩, ?_⟩
      · rw [hn1, show b = 27 * k + 24 by omega]; push_cast; ring
      · exact ⟨v18, by norm_num⟩
    · refine ⟨72, 1, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨99 * k^2 + 44 * k + 4, ?_⟩, ?_⟩
      · rw [hn1, show b = 27 * k + 6 by omega]; push_cast; ring
      · exact ⟨v72, by norm_num⟩
    · refine ⟨72, 1, by norm_num, by rw [hn1]; have : 3 ≤ b := (by omega); nlinarith, ⟨99 * k^2 + 154 * k + 59, ?_⟩, ?_⟩
      · rw [hn1, show b = 27 * k + 21 by omega]; push_cast; ring
      · exact ⟨v72, by norm_num⟩
  obtain ⟨hv, he0⟩ := hv
  obtain ⟨w, hw⟩ := hw
  obtain ⟨c1, hc1⟩ := ucong (n-1) r 81 w hrb hw
  obtain ⟨c2, hc2⟩ := ucong (n-2) (r-1) 81 w (by omega) (by
    have : ((n - 2 : ℕ) : ℤ) = ((n - 1 : ℕ) : ℤ) - 1 := by omega
    have : ((r - 1 : ℕ) : ℤ) = (r : ℤ) - 1 := by omega
    push_cast; linarith)
  obtain ⟨q, hq⟩ : ∃ q, ((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ)) = 81 * q + 27 * e0 := ⟨(((-1:ℤ)^(r-1) * (numDerangements (r-1) : ℤ)) - ((-1:ℤ)^(r) * (numDerangements (r) : ℤ))) / 81, by omega⟩
  have hEq : (((numDerangements ((n)-1) + numDerangements ((n)-2)) : ℕ) : ℤ) = 27 * (3 * (q + c2 - c1) + e0) := by
    rw [hEi, hc1, hc2]; push_cast; linarith
  set e := (numDerangements ((n)-1) + numDerangements ((n)-2)) / 27 with hedef
  have hE27 : (numDerangements ((n)-1) + numDerangements ((n)-2)) = 27 * e := by omega
  have he3 : ¬ 3 ∣ e := by omega
  have hw3 : ¬ 3 ∣ 11 * c^2 * e := by
    intro hd
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp hd with h1 | h1
    · rcases (Nat.Prime.dvd_mul (by norm_num)).mp h1 with h2 | h2
      · omega
      · exact hc3' ((Nat.prime_three).dvd_of_dvd_pow h2)
    · exact he3 h1
  exact odd_val 3 Nat.prime_three 2 a (11 * c^2 * e) hw3 (by rw [hD, hE27, hc3]; ring)

theorem reduction (n a : ℕ) (hn : 3 ≤ n) (h : numDerangements n = a^2) :
    ∃ s b, n - 1 = s * b^2 ∧ Squarefree s ∧
      (∀ p ∈ s.primeFactors, p ∣ numDerangements (p) + numDerangements (p-1)) ∧
      b % 2 = 1 ∧ (s % 8 = 3 ∨ s % 8 = 5) := by
  have hD : numDerangements (n) = a^(2*1) := by simpa using h
  have h8 := even_power_restricts n a 1 (by omega) hD
  obtain ⟨s, b, hsb, hsq⟩ := Nat.sq_mul_squarefree (n-1)
  have hs0 : s ≠ 0 := by rintro rfl; simp at hsb; omega
  have hb0 : b ≠ 0 := by rintro rfl; simp at hsb; omega
  have hbad : ∀ p ∈ s.primeFactors, p ∣ numDerangements (p) + numDerangements (p-1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hps := Nat.dvd_of_mem_primeFactors hp
    by_contra hnot
    have hev := step1 n a p hn h hpp hnot
    rw [← hsb, Nat.factorization_mul (pow_ne_zero 2 hb0) hs0, Nat.factorization_pow] at hev
    have h1 : s.factorization p = 1 := by
      have := hsq.natFactorization_le_one p
      have := (hpp.dvd_iff_one_le_factorization hs0).mp hps
      omega
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h1] at hev
    exact Nat.not_even_iff_odd.mpr ⟨b.factorization p, by ring⟩ hev
  have hbo : b % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one b with h0 | h1
    · exfalso
      have : (n-1) % 2 = (b^2 * s) % 2 := by rw [hsb]
      rw [Nat.mul_mod, Nat.pow_mod, h0] at this
      omega
    · exact h1
  have hb8 : b^2 % 8 = 1 := by
    rw [Nat.pow_mod]
    have : b%8=1 ∨ b%8=3 ∨ b%8=5 ∨ b%8=7 := by omega
    rcases this with h|h|h|h <;> rw [h]
  have hmod : (n-1) % 8 = s % 8 := by rw [← hsb, Nat.mul_mod, hb8]; simp
  exact ⟨s, b, by rw [← hsb]; ring, hsq, hbad, hbo, by omega⟩

theorem s_cases (s : ℕ) (hsq : Squarefree s) (h8 : s % 8 = 3 ∨ s % 8 = 5) :
    s = 3 ∨ s = 11 ∨ ∃ p ∈ s.primeFactors, p ≠ 3 ∧ p ≠ 11 := by
  by_cases hex : ∃ p ∈ s.primeFactors, p ≠ 3 ∧ p ≠ 11
  · exact Or.inr (Or.inr hex)
  push Not at hex
  have hpf : s.primeFactors ⊆ {3, 11} := by
    intro p hp
    by_cases h3 : p = 3
    · simp [h3]
    · simp [hex p hp h3]
  have hs33 : s ∣ 33 := by
    rw [← Nat.prod_primeFactors_of_squarefree hsq]
    have : (33:ℕ) = ∏ p ∈ ({3, 11} : Finset ℕ), p := by decide
    rw [this]
    exact Finset.prod_dvd_prod_of_subset _ _ _ hpf
  have hle : s ≤ 33 := Nat.le_of_dvd (by norm_num) hs33
  interval_cases s <;> omega

theorem main : H1 → H2 → H3 → OMA.R_oeis_a000166_R1.H2 := by
  intro h3 h11 hnew n a hn _ _ _ _ _ hsq
  obtain ⟨s, b, hsb, hsqf, hbad, hb, h8⟩ := reduction n a (by omega) hsq
  have hnn : n = s * b^2 + 1 := by omega
  rw [hnn] at hsq hn
  rcases s_cases s hsqf h8 with rfl | rfl | hp
  · have ⟨h3b, h11b⟩ := step3 (3 * b^2 + 1) a b (by omega) hsq (by omega)
    have ⟨a23, a29, a31⟩ := fam3_small_primes b a hb hsq
    exact h3 b a hb hn h3b h11b a23 a29 a31 hsq
  · have ⟨a5, a7, a13, a19⟩ := fam11_small_primes b a hb hsq
    have a9 : ¬ 9 ∣ b := fun h9 => fam11_nine b a hb h9 hsq
    have m11 := fun hc => fam11_mod11 b a hb hc hsq
    have m27 := fun hc => fam11_three b a hb hc hsq
    exact h11 b a hb hn a5 a7 a13 a19 a9 m11 m27 hsq
  · exact hnew s b a hsqf hbad hp h8 hb hn hsq

end OMA.R_oeis_a000166_R1_H2_R2
