import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Port of proofs/Erdos1052.erdos_1052.R3.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1.lean by its author onto the identical hypothesis statement of this step.

/-!
# Unitary perfect numbers with eight or nine distinct prime factors

The unitary parts `q = p ^ e` of a unitary perfect number are pairwise coprime prime powers at
least `2` with `∏ (1 + q) = 2 ∏ q`. A kernel-evaluated search over the remaining parts (a finite
set `S`, with chosen product `P` and running denominator `D`, invariant
`(∏ (1 + x)) D = 2 P ∏ x`) shows that no such set of eight or nine parts exists. Pruning rules:
the smallest remaining part bounds the ratio; an even part is a power of `2`; the reduced
denominator of the ratio divides the product of the remaining parts and is coprime to the
chosen ones; with two parts left and no even part chosen, the odd part is solved from the
power of `2`; and a pivot on a prime dividing the reduced denominator (some remaining part is a
power of that prime, and every remaining part is at most an explicit bound `W`).
-/

namespace OMA.Helpers

/-- The search invariant for the remaining parts `S`. -/
structure q2 (S : Finset ℕ) (P m D : ℕ) : Prop where
  hP : 0 < P
  hD : 0 < D
  hm : 1 ≤ m
  ge : ∀ x ∈ S, m ≤ x
  cop : ∀ x ∈ S, Nat.Coprime x P
  pw : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → Nat.Coprime x y
  pp : ∀ x ∈ S, IsPrimePow x
  eq : (∏ x ∈ S, (1 + x)) * D = 2 * P * ∏ x ∈ S, x

theorem q11 (S : Finset ℕ) (P m D : ℕ) (h : q2 S P m D) : ∀ x ∈ S, 1 ≤ x :=
  fun x hx => le_trans h.hm (h.ge x hx)

theorem q9 (S : Finset ℕ) (h1 : ∀ x ∈ S, 1 ≤ x) : 0 < ∏ x ∈ S, x :=
  Finset.prod_pos (fun x hx => h1 x hx)

theorem q62 (S : Finset ℕ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x) :
    ∏ x ∈ S, x < ∏ x ∈ S, (1 + x) :=
  Finset.prod_lt_prod_of_nonempty (fun x hx => h1 x hx) (fun x _ => by omega) hS

theorem q23 (S : Finset ℕ) (hS : S.Nonempty) (h1 : ∀ x ∈ S, 1 ≤ x) (N D : ℕ)
    (hD : 0 < D) (h : (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x) : D < N := by
  have h2 := q62 S hS h1
  have h3 := q9 S h1
  by_contra hc
  rw [not_lt] at hc
  have h4 : N * ∏ x ∈ S, x ≤ D * ∏ x ∈ S, x := Nat.mul_le_mul_right _ hc
  have h5 : D * ∏ x ∈ S, x < (∏ x ∈ S, (1 + x)) * D := by
    rw [mul_comm _ D]; exact Nat.mul_lt_mul_of_pos_left h2 hD
  omega

theorem q24 (S : Finset ℕ) (x : ℕ) (hx : x ∈ S) (N D : ℕ)
    (h : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y) :
    (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1)) = N * x * ∏ y ∈ S.erase x, y := by
  rw [← Finset.mul_prod_erase S (fun y => 1 + y) hx,
    ← Finset.mul_prod_erase S (fun y => y) hx] at h
  calc (∏ y ∈ S.erase x, (1 + y)) * (D * (x + 1))
      = ((1 + x) * ∏ y ∈ S.erase x, (1 + y)) * D := by ring
    _ = N * (x * ∏ y ∈ S.erase x, y) := h
    _ = N * x * ∏ y ∈ S.erase x, y := by ring

theorem q45 (S : Finset ℕ) (P m D x m' : ℕ) (h : q2 S P m D) (hx : x ∈ S)
    (hm' : 1 ≤ m') (hge : ∀ y ∈ S.erase x, m' ≤ y) :
    q2 (S.erase x) (P * x) m' (D * (x + 1)) where
  hP := Nat.mul_pos h.hP (q11 S P m D h x hx)
  hD := Nat.mul_pos h.hD (by omega)
  hm := hm'
  ge := hge
  cop := fun y hy => Nat.Coprime.mul_right (h.cop y (Finset.mem_of_mem_erase hy))
    (h.pw y (Finset.mem_of_mem_erase hy) x hx (Finset.ne_of_mem_erase hy))
  pw := fun y hy z hz hyz => h.pw y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
  pp := fun y hy => h.pp y (Finset.mem_of_mem_erase hy)
  eq := by
    have := q24 S x hx (2 * P) D h.eq
    rw [this]; ring

/-- The reduced denominator divides the product of the remaining parts. -/
theorem q47 (D N A B : ℕ) (hD : 0 < D) (h : A * D = N * B) : D / Nat.gcd D N ∣ B := by
  have hg : 0 < Nat.gcd D N := Nat.gcd_pos_of_pos_left N hD
  have h1 : Nat.Coprime (D / Nat.gcd D N) (N / Nat.gcd D N) := Nat.coprime_div_gcd_div_gcd hg
  obtain ⟨a, ha⟩ := Nat.gcd_dvd_left D N
  obtain ⟨b, hb⟩ := Nat.gcd_dvd_right D N
  have hda : D / Nat.gcd D N = a :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact ha)
  have hdb : N / Nat.gcd D N = b :=
    Nat.div_eq_of_eq_mul_left hg (by rw [Nat.mul_comm]; exact hb)
  rw [hda, hdb] at h1
  rw [hda]
  have h2 : Nat.gcd D N * (b * B) = Nat.gcd D N * (a * A) := by
    calc Nat.gcd D N * (b * B) = (Nat.gcd D N * b) * B := by ring
      _ = N * B := by rw [← hb]
      _ = A * D := h.symm
      _ = A * (Nat.gcd D N * a) := by rw [← ha]
      _ = Nat.gcd D N * (a * A) := by ring
  have h3 : b * B = a * A := Nat.eq_of_mul_eq_mul_left hg h2
  exact h1.dvd_of_dvd_mul_left ⟨A, h3⟩

/-- Valuation rule: the reduced denominator is coprime to the chosen parts. -/
theorem q80 (D N P A B : ℕ) (hD : 0 < D) (h : A * D = N * B)
    (hc : Nat.Coprime B P) : Nat.gcd (D / Nat.gcd D N) P = 1 :=
  Nat.Coprime.coprime_dvd_left (q47 D N A B hD h) hc

def q57 (P D : ℕ) : Bool := Nat.beq (Nat.gcd (D / Nat.gcd D (2 * P)) P) 1

/-- Child test: choose the part `x`, new lower bound `m'`. -/
def q27 (g : ℕ → ℕ → ℕ → Bool) (P D x m' : ℕ) : Bool :=
  cond (Nat.beq (Nat.gcd x P) 1 && Nat.blt ((x + 1) * D) (2 * P * x)
      && q57 (P * x) (D * (x + 1)))
    (g (P * x) m' (D * (x + 1))) true

theorem q12 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → q2 S P m D → S.card = j → False)
    (S : Finset ℕ) (P m D x m' : ℕ) (h : q2 S P m D) (hx : x ∈ S) (hc : S.card = j + 1)
    (hj : 1 ≤ j) (hm' : 1 ≤ m') (hge : ∀ y ∈ S.erase x, m' ≤ y)
    (hb : q27 g P D x m' = true) : False := by
  have hi := q45 S P m D x m' h hx hm' hge
  have hcard : (S.erase x).card = j := by rw [Finset.card_erase_of_mem hx, hc]; rfl
  have hne : (S.erase x).Nonempty := by rw [← Finset.card_pos, hcard]; omega
  have hlt := q23 _ hne (q11 _ _ _ _ hi) _ _ hi.hD hi.eq
  have hc1 : Nat.gcd x P = 1 := h.cop x hx
  have hgv : q57 (P * x) (D * (x + 1)) = true := by
    unfold q57
    rw [q80 (D * (x + 1)) (2 * (P * x)) (P * x) _ _ hi.hD hi.eq
      (Nat.Coprime.prod_left (fun y hy => hi.cop y hy))]
    rfl
  have e1 : Nat.beq (Nat.gcd x P) 1 = true := by rw [hc1]; rfl
  have e2 : Nat.blt ((x + 1) * D) (2 * P * x) = true := by
    rw [Nat.blt_eq]
    calc (x + 1) * D = D * (x + 1) := by ring
      _ < 2 * (P * x) := hlt
      _ = 2 * P * x := by ring
  unfold q27 at hb
  rw [e1, e2, hgv] at hb
  exact hg _ _ _ _ hb hi hcard

/-- The smallest remaining part bounds the ratio. -/
theorem q22 (S : Finset ℕ) (P m D x : ℕ) (h : q2 S P m D) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x ≤ y) : 2 * P * x ^ S.card ≤ (x + 1) ^ S.card * D := by
  have h1 : ∏ y ∈ S, ((1 + y) * x) ≤ ∏ y ∈ S, ((1 + x) * y) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun y hy => by
      have := hmin y hy; nlinarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h1
  have hB := q9 S (q11 S P m D h)
  apply Nat.le_of_mul_le_mul_right _ hB
  calc 2 * P * x ^ S.card * ∏ y ∈ S, y = x ^ S.card * (2 * P * ∏ y ∈ S, y) := by ring
    _ = x ^ S.card * ((∏ y ∈ S, (1 + y)) * D) := by rw [h.eq]
    _ = ((∏ y ∈ S, (1 + y)) * x ^ S.card) * D := by ring
    _ ≤ ((1 + x) ^ S.card * ∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ h1
    _ = (x + 1) ^ S.card * D * ∏ y ∈ S, y := by ring

theorem q69 (k q x : ℕ) (h : q ≤ x) :
    (x + 1) ^ k * q ^ k ≤ (q + 1) ^ k * x ^ k := by
  rw [← mul_pow, ← mul_pow]
  exact Nat.pow_le_pow_left (by nlinarith) k

theorem q36 (k N D q x : ℕ) (hq : 1 ≤ q) (hqx : q ≤ x)
    (hc : (q + 1) ^ k * D < N * q ^ k) (hx : N * x ^ k ≤ (x + 1) ^ k * D) : False := by
  have h1 := q69 k q x hqx
  have hxk : 0 < x ^ k := Nat.pow_pos (by omega)
  have e1 : N * x ^ k * q ^ k ≤ (x + 1) ^ k * D * q ^ k := Nat.mul_le_mul_right _ hx
  have e2 : (x + 1) ^ k * D * q ^ k ≤ (q + 1) ^ k * D * x ^ k := by
    calc (x + 1) ^ k * D * q ^ k = ((x + 1) ^ k * q ^ k) * D := by ring
      _ ≤ ((q + 1) ^ k * x ^ k) * D := Nat.mul_le_mul_right _ h1
      _ = (q + 1) ^ k * D * x ^ k := by ring
  have e3 : (q + 1) ^ k * D * x ^ k < N * q ^ k * x ^ k :=
    Nat.mul_lt_mul_of_pos_right hc hxk
  have e4 : N * x ^ k * q ^ k = N * q ^ k * x ^ k := by ring
  omega

theorem q3 {a b : ℕ} (h : ¬ a < b) : Nat.blt a b = false := by
  cases hh : Nat.blt a b
  · rfl
  · rw [Nat.blt_eq] at hh; exact absurd hh h

theorem q13 {a b : ℕ} (h : a < b) : Nat.blt a b = true := by
  rw [Nat.blt_eq]; exact h

theorem q4 {a b : ℕ} (h : a ≠ b) : Nat.beq a b = false := by
  cases hh : Nat.beq a b
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hh) h

theorem q1 {a b : ℕ} (h : a = b) : Nat.beq a b = true := by
  rw [h]; exact Nat.beq_refl b

/-- Loop over odd candidates `q, q + 2, ...` until the ratio bound fails. -/
def q56 (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih q => cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && ih (q + 2))) fuel

theorem q55 (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel q,
    q56 k N D f fuel q = true → 1 ≤ q →
    ∀ x, q ≤ x → x % 2 = q % 2 → N * x ^ k ≤ (x + 1) ^ k * D → f x = true := by
  intro fuel
  induction fuel with
  | zero => intro q h; exact absurd h (by simp [q56])
  | succ fuel ih =>
    intro q h hq x hqx hpar hx
    change cond (Nat.blt ((q + 1) ^ k * D) (N * q ^ k)) true (f q && q56 k N D f fuel (q + 2))
      = true at h
    by_cases hc : (q + 1) ^ k * D < N * q ^ k
    · exact absurd (q36 k N D q x hq hqx hc hx) id
    · rw [q3 hc, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hqx with rfl | hlt
      · exact h.1
      · exact ih (q + 2) h.2 (by omega) x (by omega) (by omega) hx

/-- Loop over powers of two `T, 2 T, ...` until the ratio bound fails. -/
def q51 (k N D : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt ((T + 1) ^ k * D) (N * T ^ k)) true (f T && ih (2 * T))) fuel

theorem q50 (k N D : ℕ) (f : ℕ → Bool) : ∀ fuel i,
    q51 k N D f fuel (2 ^ i) = true →
    ∀ b, i ≤ b → N * (2 ^ b) ^ k ≤ (2 ^ b + 1) ^ k * D → f (2 ^ b) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [q51])
  | succ fuel ih =>
    intro i h b hib hx
    change cond (Nat.blt ((2 ^ i + 1) ^ k * D) (N * (2 ^ i) ^ k)) true
      (f (2 ^ i) && q51 k N D f fuel (2 * 2 ^ i)) = true at h
    by_cases hc : (2 ^ i + 1) ^ k * D < N * (2 ^ i) ^ k
    · exact absurd (q36 k N D (2 ^ i) (2 ^ b) (Nat.one_le_two_pow)
        (Nat.pow_le_pow_right (by omega) hib) hc hx) id
    · rw [q3 hc, cond_false, Bool.and_eq_true] at h
      rcases Nat.eq_or_lt_of_le hib with rfl | hlt
      · exact h.1
      · rw [← pow_succ'] at h
        exact ih (i + 1) h.2 b hlt hx

/-- A prime dividing a prime power fixes its base. -/
theorem q10 (y r : ℕ) (hy : IsPrimePow y) (hr : r.Prime) (hd : r ∣ y) :
    ∃ e, 1 ≤ e ∧ y = r ^ e := by
  obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff y).1 hy
  have h1 : r ∣ p := hr.dvd_of_dvd_pow hd
  have h2 : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).1 h1
  exact ⟨k, hk, by rw [h2]⟩

/-- The plain level: the smallest remaining part is odd, or it is the power of `2`. -/
def q16 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  q56 j (2 * P) D (fun x => q27 g P D x (x + 1)) 100000 (m + (1 - m % 2)) &&
  cond (Nat.beq (P % 2) 1)
    (q51 j (2 * P) D (fun T => cond (Nat.ble m T) (q27 g P D T (T + 1)) true) 100000 2) true

theorem q14 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → q2 S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : q2 S P m D) (hc : S.card = j + 1)
    (hL : q16 (j + 1) g P m D = true) : False := by
  have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
  have hx : S.min' hne ∈ S := Finset.min'_mem S hne
  have hmin : ∀ y ∈ S, S.min' hne ≤ y := fun y hy => Finset.min'_le S y hy
  have hb := q22 S P m D _ h hx hmin
  rw [hc] at hb
  have hge : ∀ y ∈ S.erase (S.min' hne), S.min' hne + 1 ≤ y := fun y hy =>
    lt_of_le_of_ne (hmin y (Finset.mem_of_mem_erase hy)) (Finset.ne_of_mem_erase hy).symm
  have hmx := h.ge _ hx
  unfold q16 at hL
  rw [Bool.and_eq_true] at hL
  rcases Nat.mod_two_eq_zero_or_one (S.min' hne) with he | ho
  · -- the smallest part is even: it is a power of two and `P` is odd
    have hP : P % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one P with h0 | h1
      · have h2 : 2 ∣ Nat.gcd (S.min' hne) P :=
          Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero he) (Nat.dvd_of_mod_eq_zero h0)
        rw [h.cop _ hx] at h2
        exact absurd h2 (by norm_num)
      · exact h1
    obtain ⟨b, hb1, hbx⟩ := q10 _ 2 (h.pp _ hx) Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
    have h2 := hL.2
    rw [q1 hP, cond_true] at h2
    have hf := q50 (j + 1) (2 * P) D _ 100000 1 h2 b hb1 (by rw [← hbx]; exact hb)
    rw [← hbx, Nat.ble_eq_true_of_le hmx, cond_true] at hf
    exact q12 j g hg S P m D _ _ h hx hc hj (by omega) hge hf
  · have hf := q55 (j + 1) (2 * P) D _ 100000 _ hL.1 (by omega) _ (by omega) (by omega) hb
    exact q12 j g hg S P m D _ _ h hx hc hj (by omega) hge hf

/- ### One part left -/

def q59 (P m N D : ℕ) : Bool :=
  cond (Nat.blt D N && Nat.beq (D % (N - D)) 0 && Nat.ble m (D / (N - D)))
    (!(Nat.beq (Nat.gcd (D / (N - D)) P) 1)) true

theorem q58 (P m N D : ℕ) (hL : q59 P m N D = true)
    (hD : 0 < D) (e : ℕ) (hme : m ≤ e) (h : (1 + e) * D = N * e)
    (hc : Nat.Coprime e P) : False := by
  have hND : D < N := by nlinarith
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_lt hND
  have hs : D + s + 1 - D = s + 1 := by omega
  have hDe : D = (s + 1) * e := by nlinarith
  have hdiv : D / (s + 1) = e := by rw [hDe]; exact Nat.mul_div_cancel_left e (by omega)
  have hmod : D % (s + 1) = 0 := by rw [hDe]; exact Nat.mul_mod_right _ _
  have hc' : Nat.gcd e P = 1 := hc
  unfold q59 at hL
  rw [hs, hdiv, hmod, q13 hND, Nat.ble_eq_true_of_le hme, hc'] at hL
  simp at hL

/- ### Two parts left, no even part chosen -/

def q18 (P m N D T : ℕ) : Bool :=
  cond (Nat.blt (D * (1 + T)) (N * T) && Nat.beq (D * (1 + T) % (N * T - D * (1 + T))) 0)
    (!(!(Nat.beq (D * (1 + T) / (N * T - D * (1 + T))) T)
      && Nat.ble m (D * (1 + T) / (N * T - D * (1 + T))) && Nat.ble m T
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T))) T) 1
      && Nat.beq (Nat.gcd (D * (1 + T) / (N * T - D * (1 + T)) * T) P) 1)) true

theorem q38 (P m N D T z : ℕ) (hT : q18 P m N D T = true) (hD : 0 < D)
    (h : (1 + T) * (1 + z) * D = N * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hz0 : 0 < z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; omega
    · exact hz
  have hA : 0 < D * (1 + T) := Nat.mul_pos hD (by omega)
  have hlt : D * (1 + T) < N * T := by
    have h1 : D * (1 + T) * z < D * (1 + T) * (1 + z) := Nat.mul_lt_mul_of_pos_left (by omega) hA
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [h2] at h1
    exact Nat.lt_of_mul_lt_mul_right h1
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hlt
  have hsub : N * T - D * (1 + T) = s + 1 := by omega
  have hAz : D * (1 + T) = (s + 1) * z := by
    have h2 : D * (1 + T) * (1 + z) = N * T * z := by rw [← h]; ring
    rw [hs] at h2
    nlinarith
  have hdiv : D * (1 + T) / (s + 1) = z := by
    rw [hAz]; exact Nat.mul_div_cancel_left z (by omega)
  have hmod : D * (1 + T) % (s + 1) = 0 := by rw [hAz]; exact Nat.mul_mod_right _ _
  have hc1' : Nat.gcd z T = 1 := hc1
  have hc2' : Nat.gcd (z * T) P = 1 := hc2
  have hne : Nat.beq z T = false := q4 hzT
  unfold q18 at hT
  rw [hsub, hdiv, hmod, q13 hlt, Nat.ble_eq_true_of_le hmz,
    Nat.ble_eq_true_of_le hmT, hc1', hc2', hne] at hT
  simp at hT

/-- Loop over `T = 2 ^ i` while `T * A ≤ B` (beyond that the odd part would be below its bound). -/
def q31 (P m N D A B : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih T => cond (Nat.blt B (T * A)) true (q18 P m N D T && ih (2 * T))) fuel

theorem q37 (P m N D A B : ℕ) : ∀ fuel i,
    q31 P m N D A B fuel (2 ^ i) = true →
    ∀ b, i ≤ b → 2 ^ b * A ≤ B → q18 P m N D (2 ^ b) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [q31])
  | succ fuel ih =>
    intro i h b hib hb
    change cond (Nat.blt B (2 ^ i * A)) true
      (q18 P m N D (2 ^ i) && q31 P m N D A B fuel (2 * 2 ^ i)) = true at h
    have hpow : 2 ^ i ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) hib
    have hc : ¬ B < 2 ^ i * A := by
      intro hc
      have := Nat.mul_le_mul_right A hpow
      omega
    rw [q3 hc, cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hib with rfl | hlt
    · exact h.1
    · rw [← pow_succ'] at h
      exact ih (i + 1) h.2 b hlt hb

def q26 (a b : ℕ) : ℕ := cond (Nat.ble a b) b a

theorem q71 (a b z : ℕ) (ha : a ≤ z) (hb : b ≤ z) : q26 a b ≤ z := by
  unfold q26
  cases h : Nat.ble a b
  · exact ha
  · exact hb

def q49 (P m D : ℕ) : Bool :=
  cond (Nat.blt D (2 * P))
    (q31 P m (2 * P) D
      (2 * P * q26 m (D / (2 * P - D) + 1) - D * (q26 m (D / (2 * P - D) + 1) + 1))
      (D * (q26 m (D / (2 * P - D) + 1) + 1)) 1000 2) true

theorem q28 (P m D T z b : ℕ) (hL : q49 P m D = true) (hD : 0 < D)
    (hb1 : 1 ≤ b) (hTb : T = 2 ^ b)
    (h : (1 + T) * (1 + z) * D = 2 * P * T * z) (hzT : z ≠ T) (hmz : m ≤ z) (hmT : m ≤ T)
    (hc1 : Nat.Coprime z T) (hc2 : Nat.Coprime (z * T) P) : False := by
  have hT1 : 1 ≤ T := by rw [hTb]; exact Nat.one_le_two_pow
  have hz0 : 1 ≤ z := by
    rcases Nat.eq_zero_or_pos z with rfl | hz
    · simp at h; nlinarith
    · exact hz
  -- `(N - D) z > D`
  have hNz : D * (1 + z) < 2 * P * z := by
    have h1 : D * T * (1 + z) < (1 + T) * (1 + z) * D := by nlinarith
    rw [h] at h1
    have h2 : D * (1 + z) * T < 2 * P * z * T := by
      calc D * (1 + z) * T = D * T * (1 + z) := by ring
        _ < 2 * P * T * z := h1
        _ = 2 * P * z * T := by ring
    exact Nat.lt_of_mul_lt_mul_right h2
  have hND : D < 2 * P := by nlinarith
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_lt hND
  have hsub : 2 * P - D = s + 1 := by omega
  have hcc : D / (2 * P - D) + 1 ≤ z := by
    rw [hsub]
    have : D / (s + 1) < z := by
      rw [Nat.div_lt_iff_lt_mul (by omega)]
      nlinarith
    omega
  have hmm := q71 m (D / (2 * P - D) + 1) z hmz hcc
  set mm := q26 m (D / (2 * P - D) + 1) with hmmdef
  -- `T (N mm - D (mm + 1)) ≤ D (mm + 1)`
  have hK : D * (1 + T) < 2 * P * T := by nlinarith
  obtain ⟨K, hKe⟩ := Nat.exists_eq_add_of_lt hK
  have hzK : D * (1 + T) = (K + 1) * z := by nlinarith
  have hkey : 2 * P * mm * T ≤ D * (1 + T) * (1 + mm) := by
    have h3 : (K + 1) * mm ≤ (K + 1) * z := Nat.mul_le_mul_left _ hmm
    nlinarith
  have hAB : 2 ^ b * (2 * P * mm - D * (mm + 1)) ≤ D * (mm + 1) := by
    rw [← hTb, Nat.mul_sub]
    have e1 : T * (2 * P * mm) = 2 * P * mm * T := by ring
    have e2 : T * (D * (mm + 1)) + D * (mm + 1) = D * (1 + T) * (1 + mm) := by ring
    omega
  unfold q49 at hL
  rw [q13 hND, cond_true] at hL
  rw [show (2 : ℕ) = 2 ^ 1 from rfl] at hL
  have hw := q37 P m (2 * P) D _ _ 1000 1 hL b hb1 hAB
  rw [← hTb] at hw
  exact q38 P m (2 * P) D T z hw hD h hzT hmz hmT hc1 hc2

theorem q48 (S : Finset ℕ) (P m D : ℕ) (h : q2 S P m D) (hc : S.card = 2)
    (hP : P % 2 = 1) (hL : q49 P m D = true) : False := by
  obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hc
  have heq := h.eq
  rw [Finset.prod_pair huv, Finset.prod_pair huv] at heq
  have hu : u ∈ ({u, v} : Finset ℕ) := Finset.mem_insert_self u {v}
  have hv : v ∈ ({u, v} : Finset ℕ) := Finset.mem_insert_of_mem (Finset.mem_singleton_self v)
  have cuv := h.pw u hu v hv huv
  rcases Nat.mod_two_eq_zero_or_one u with he | ho
  · obtain ⟨b, hb1, hbx⟩ := q10 u 2 (h.pp u hu) Nat.prime_two (Nat.dvd_of_mod_eq_zero he)
    exact q28 P m D u v b hL h.hD hb1 hbx (by rw [heq]; ring) huv.symm (h.ge v hv)
      (h.ge u hu) cuv.symm (Nat.Coprime.mul_left (h.cop v hv) (h.cop u hu))
  · rcases Nat.mod_two_eq_zero_or_one v with he2 | ho2
    · obtain ⟨b, hb1, hbx⟩ := q10 v 2 (h.pp v hv) Nat.prime_two
        (Nat.dvd_of_mod_eq_zero he2)
      exact q28 P m D v u b hL h.hD hb1 hbx (by rw [show (1 + v) * (1 + u) * D = (1 + u) * (1 + v) * D by ring, heq]; ring)
        huv (h.ge u hu) (h.ge v hv) cuv (Nat.Coprime.mul_left (h.cop u hu) (h.cop v hv))
    · exfalso
      obtain ⟨a, ha'⟩ : ∃ a, u = 2 * a + 1 := ⟨u / 2, by omega⟩
      obtain ⟨c, hc'⟩ : ∃ c, v = 2 * c + 1 := ⟨v / 2, by omega⟩
      obtain ⟨e, he'⟩ : ∃ e, P = 2 * e + 1 := ⟨P / 2, by omega⟩
      rw [ha', hc', he'] at heq
      have h3 : (2 * e + 1) * ((2 * a + 1) * (2 * c + 1)) = 2 * ((a + 1) * (c + 1) * D) := by
        nlinarith
      have h4 := congrArg (· % 2) h3
      simp [Nat.mul_mod, Nat.add_mod] at h4

/- ### Pivot on a prime of the reduced denominator -/

def q6 (p : ℕ) (fuel : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun C => C)
    (fun _ ih C => cond (Nat.beq (C % p) 0 && Nat.blt 0 C) (ih (C / p)) C) fuel

theorem q39 (p : ℕ) : ∀ fuel C, q6 p fuel C ∣ C := by
  intro fuel
  induction fuel with
  | zero => intro C; exact dvd_rfl
  | succ fuel ih =>
    intro C
    change cond (Nat.beq (C % p) 0 && Nat.blt 0 C) (q6 p fuel (C / p)) C ∣ C
    by_cases hc : C % p = 0
    · rw [q1 hc, Bool.true_and]
      cases Nat.blt 0 C
      · exact dvd_rfl
      · exact dvd_trans (ih (C / p)) (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hc))
    · rw [q4 hc, Bool.false_and]
      exact dvd_rfl

/-- Trial division by a list: last divisor found and the cofactor. -/
def q5 (L : List ℕ) : ℕ → ℕ → ℕ × ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → ℕ × ℕ) (fun r C => (r, C))
    (fun p _ ih r C => cond (Nat.beq (C % p) 0) (ih p (q6 p 200 C)) (ih r C)) L

theorem q52 (E : ℕ) : ∀ (L : List ℕ) (r C : ℕ), (∀ p ∈ L, p.Prime) → C ∣ E →
    (r = 0 ∨ (r.Prime ∧ r ∣ E)) →
    (q5 L r C).2 ∣ E ∧ ((q5 L r C).1 = 0 ∨ ((q5 L r C).1.Prime ∧ (q5 L r C).1 ∣ E)) := by
  intro L
  induction L with
  | nil => intro r C _ hC hr; exact ⟨hC, hr⟩
  | cons p L ih =>
    intro r C hL hC hr
    change (cond (Nat.beq (C % p) 0) (q5 L p (q6 p 200 C)) (q5 L r C)).2 ∣ E ∧
      ((cond (Nat.beq (C % p) 0) (q5 L p (q6 p 200 C)) (q5 L r C)).1 = 0 ∨
       ((cond (Nat.beq (C % p) 0) (q5 L p (q6 p 200 C)) (q5 L r C)).1.Prime ∧
        (cond (Nat.beq (C % p) 0) (q5 L p (q6 p 200 C)) (q5 L r C)).1 ∣ E))
    have hL' : ∀ q ∈ L, q.Prime := fun q hq => hL q (List.mem_cons_of_mem p hq)
    by_cases hc : C % p = 0
    · rw [q1 hc, cond_true]
      exact ih p _ hL' (dvd_trans (q39 p 200 C) hC)
        (Or.inr ⟨hL p List.mem_cons_self, dvd_trans (Nat.dvd_of_mod_eq_zero hc) hC⟩)
    · rw [q4 hc, cond_false]
      exact ih r C hL' hC hr

/-- Trial-division primality test for small numbers. -/
def q32 (C : ℕ) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih d => cond (Nat.blt C (d * d)) true (cond (Nat.beq (C % d) 0) false (ih (d + 1)))) fuel

def q33 (C : ℕ) : Bool := Nat.ble 2 C && q32 C 100 2

theorem q43 (C : ℕ) (hC : 2 ≤ C) : ∀ fuel d, q32 C fuel d = true → 2 ≤ d →
    (∀ e, 2 ≤ e → e < d → C % e ≠ 0) → C.Prime := by
  intro fuel
  induction fuel with
  | zero => intro d h; exact absurd h (by simp [q32])
  | succ fuel ih =>
    intro d h hd hlow
    change cond (Nat.blt C (d * d)) true (cond (Nat.beq (C % d) 0) false (q32 C fuel (d + 1)))
      = true at h
    by_cases hc : C < d * d
    · by_contra hnp
      have hq := Nat.minFac_prime (show C ≠ 1 by omega)
      have hqd := Nat.minFac_dvd C
      have hq2 := hq.two_le
      by_cases hqd' : C.minFac < d
      · exact hlow _ hq2 hqd' (Nat.mod_eq_zero_of_dvd hqd)
      · have hsq := Nat.minFac_sq_le_self (show 0 < C by omega) hnp
        have : d * d ≤ C.minFac * C.minFac := Nat.mul_le_mul (by omega) (by omega)
        rw [pow_two] at hsq
        omega
    · rw [q3 hc, cond_false] at h
      by_cases hm : C % d = 0
      · rw [q1 hm, cond_true] at h; exact absurd h (by simp)
      · rw [q4 hm, cond_false] at h
        refine ih (d + 1) h (by omega) (fun e he1 he2 => ?_)
        rcases Nat.lt_or_ge e d with hl | hl
        · exact hlow e he1 hl
        · have : e = d := by omega
          rw [this]; exact hm

theorem q19 (C : ℕ) (h : q33 C = true) : C.Prime := by
  unfold q33 at h
  rw [Bool.and_eq_true, Nat.ble_eq] at h
  exact q43 C h.1 100 2 h.2 le_rfl (fun e he1 he2 => by omega)

def q46 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
  73, 79, 83, 89, 97]

theorem q73 : q46.all q33 = true := by decide +kernel

theorem q67 : ∀ p ∈ q46, p.Prime := fun p hp =>
  q19 p (List.all_eq_true.1 q73 p hp)

/-- Choice of the pivot prime from a trial-division result (`0`: none). -/
def q63 (rc : ℕ × ℕ) : ℕ := cond (Nat.blt rc.2 9604 && q33 rc.2) rc.2 rc.1

def q7 (D N : ℕ) : ℕ := q63 (q5 q46 0 (D / Nat.gcd D N))

theorem q41 (D N : ℕ) :
    q7 D N = 0 ∨ ((q7 D N).Prime ∧ q7 D N ∣ D / Nat.gcd D N) := by
  have h := q52 (D / Nat.gcd D N) q46 0 (D / Nat.gcd D N) q67 dvd_rfl
    (Or.inl rfl)
  unfold q7 q63
  cases hc : (Nat.blt (q5 q46 0 (D / Nat.gcd D N)).2 9604 &&
      q33 (q5 q46 0 (D / Nat.gcd D N)).2)
  · exact h.2
  · rw [Bool.and_eq_true] at hc
    exact Or.inr ⟨q19 _ hc.2, h.1⟩

/-- Loop over powers `y = r ^ e` up to the bound `LIM`. -/
def q34 (r LIM : ℕ) (f : ℕ → Bool) (fuel : ℕ) : ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → Bool) (fun _ => false)
    (fun _ ih y => cond (Nat.blt LIM y) true (f y && ih (y * r))) fuel

theorem q54 (r LIM : ℕ) (f : ℕ → Bool) (hr : 1 ≤ r) : ∀ fuel i,
    q34 r LIM f fuel (r ^ i) = true →
    ∀ e, i ≤ e → r ^ e ≤ LIM → f (r ^ e) = true := by
  intro fuel
  induction fuel with
  | zero => intro i h; exact absurd h (by simp [q34])
  | succ fuel ih =>
    intro i h e hie he
    change cond (Nat.blt LIM (r ^ i)) true (f (r ^ i) && q34 r LIM f fuel (r ^ i * r)) = true at h
    have hpow : r ^ i ≤ r ^ e := Nat.pow_le_pow_right hr hie
    rw [q3 (by omega), cond_false, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le hie with rfl | hlt
    · exact h.1
    · rw [← pow_succ] at h
      exact ih (i + 1) h.2 e hlt he

/-- Upper bound for every remaining part: `q25 i D` for `i + 1` parts. -/
def q25 (i : ℕ) : ℕ → ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ) (fun D => D)
    (fun i ih D => ih (D * (1 + (2 ^ (i + 2) - 1) * D))) i

theorem q68 : ∀ i D D', D ≤ D' → q25 i D ≤ q25 i D' := by
  intro i
  induction i with
  | zero => intro D D' h; exact h
  | succ i ih =>
    intro D D' h
    exact ih _ _ (Nat.mul_le_mul h (Nat.add_le_add_left (Nat.mul_le_mul_left _ h) 1))

theorem q79 : ∀ i D, D ≤ q25 i D := by
  intro i
  induction i with
  | zero => intro D; exact le_rfl
  | succ i ih =>
    intro D
    have h1 : D ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := Nat.le_mul_of_pos_right D (by omega)
    exact le_trans h1 (ih _)

theorem q76 (x : ℕ) (hx : 1 ≤ x) : ∀ n, (x + 1) ^ n * x ≤ x ^ (n + 1) + (2 ^ n - 1) * x ^ n := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have e : 2 ^ (n + 1) - 1 = 2 * (2 ^ n - 1) + 1 := by rw [pow_succ]; omega
    rw [e]
    have h3 : (2 ^ n - 1) * x ^ n ≤ (2 ^ n - 1) * x ^ (n + 1) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hx (by omega))
    calc (x + 1) ^ (n + 1) * x = (x + 1) * ((x + 1) ^ n * x) := by ring
      _ ≤ (x + 1) * (x ^ (n + 1) + (2 ^ n - 1) * x ^ n) := Nat.mul_le_mul_left _ ih
      _ = x ^ (n + 2) + x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) + (2 ^ n - 1) * x ^ n := by ring
      _ ≤ x ^ (n + 2) + x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) + (2 ^ n - 1) * x ^ (n + 1) := by
          omega
      _ = x ^ (n + 1 + 1) + (2 * (2 ^ n - 1) + 1) * x ^ (n + 1) := by ring

theorem q22' (S : Finset ℕ) (N D x : ℕ) (h1 : ∀ y ∈ S, 1 ≤ y)
    (heq : (∏ y ∈ S, (1 + y)) * D = N * ∏ y ∈ S, y) (hx : x ∈ S)
    (hmin : ∀ y ∈ S, x ≤ y) : N * x ^ S.card ≤ (x + 1) ^ S.card * D := by
  have h2 : ∏ y ∈ S, ((1 + y) * x) ≤ ∏ y ∈ S, ((1 + x) * y) :=
    Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun y hy => by
      have := hmin y hy; nlinarith)
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const] at h2
  have hB := q9 S h1
  apply Nat.le_of_mul_le_mul_right _ hB
  calc N * x ^ S.card * ∏ y ∈ S, y = x ^ S.card * (N * ∏ y ∈ S, y) := by ring
    _ = x ^ S.card * ((∏ y ∈ S, (1 + y)) * D) := by rw [heq]
    _ = ((∏ y ∈ S, (1 + y)) * x ^ S.card) * D := by ring
    _ ≤ ((1 + x) ^ S.card * ∏ y ∈ S, y) * D := Nat.mul_le_mul_right _ h2
    _ = (x + 1) ^ S.card * D * ∏ y ∈ S, y := by ring

theorem q66 : ∀ (i : ℕ) (S : Finset ℕ) (N D : ℕ), 0 < D → (∀ x ∈ S, 1 ≤ x) →
    (∏ x ∈ S, (1 + x)) * D = N * ∏ x ∈ S, x → S.card = i + 1 → ∀ y ∈ S, y ≤ q25 i D := by
  intro i
  induction i with
  | zero =>
    intro S N D hD h1 heq hc y hy
    obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc
    rw [Finset.mem_singleton] at hy
    subst hy
    rw [Finset.prod_singleton, Finset.prod_singleton] at heq
    have he := h1 y (Finset.mem_singleton_self y)
    have hND : D < N := by nlinarith
    show y ≤ D
    nlinarith
  | succ i ih =>
    intro S N D hD h1 heq hc y hy
    have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
    have hx : S.min' hne ∈ S := Finset.min'_mem S hne
    have hmin : ∀ y ∈ S, S.min' hne ≤ y := fun y hy => Finset.min'_le S y hy
    set x := S.min' hne with hxdef
    have hx1 := h1 x hx
    have hND := q23 S hne h1 N D hD heq
    have hb := q22' S N D x h1 heq hx hmin
    rw [hc] at hb
    -- `x ≤ (2 ^ (i + 2) - 1) D`
    have hcv := q76 x hx1 (i + 2)
    have hxb : x ≤ (2 ^ (i + 2) - 1) * D := by
      have hp : 0 < x ^ (i + 2) := Nat.pow_pos (by omega)
      have e1 : (D + 1) * x ^ (i + 2) * x ≤ (x + 1) ^ (i + 2) * D * x := by
        have : (D + 1) * x ^ (i + 2) ≤ N * x ^ (i + 2) := Nat.mul_le_mul_right _ hND
        exact Nat.mul_le_mul_right _ (le_trans this hb)
      have e2 : (x + 1) ^ (i + 2) * D * x ≤ (x ^ (i + 2 + 1) + (2 ^ (i + 2) - 1) * x ^ (i + 2)) * D := by
        calc (x + 1) ^ (i + 2) * D * x = ((x + 1) ^ (i + 2) * x) * D := by ring
          _ ≤ _ := Nat.mul_le_mul_right _ hcv
      have e3 : x ^ (i + 2) * x ≤ (2 ^ (i + 2) - 1) * D * x ^ (i + 2) := by
        have e4 : (D + 1) * x ^ (i + 2) * x = D * (x ^ (i + 2) * x) + x ^ (i + 2) * x := by ring
        have e5 : (x ^ (i + 2 + 1) + (2 ^ (i + 2) - 1) * x ^ (i + 2)) * D
            = D * (x ^ (i + 2) * x) + (2 ^ (i + 2) - 1) * D * x ^ (i + 2) := by ring
        omega
      rw [mul_comm (x ^ (i + 2)) x] at e3
      exact Nat.le_of_mul_le_mul_right e3 hp
    have hD' : D * (x + 1) ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := Nat.mul_le_mul_left _ (by omega)
    by_cases hyx : y = x
    · rw [hyx]
      calc x ≤ (2 ^ (i + 2) - 1) * D := hxb
        _ ≤ D * (1 + (2 ^ (i + 2) - 1) * D) := by nlinarith
        _ ≤ q25 i (D * (1 + (2 ^ (i + 2) - 1) * D)) := q79 _ _
    · have hcard : (S.erase x).card = i + 1 := by rw [Finset.card_erase_of_mem hx, hc]; rfl
      have := ih (S.erase x) (N * x) (D * (x + 1)) (Nat.mul_pos hD (by omega))
        (fun z hz => h1 z (Finset.mem_of_mem_erase hz)) (q24 S x hx N D heq) hcard y
        (Finset.mem_erase.2 ⟨hyx, hy⟩)
      exact le_trans this (q68 i _ _ hD')

/-- Pivot node: pivot on a prime of the reduced denominator if one is known, else the plain level. -/
def q53 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  cond (Nat.beq (q7 D (2 * P)) 0) (q16 j g P m D)
    (q34 (q7 D (2 * P)) (q25 (j - 1) D)
      (fun y => cond (Nat.ble m y) (q27 g P D y m) true) 2000 (q7 D (2 * P)))

theorem q42 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → q2 S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : q2 S P m D) (hc : S.card = j + 1)
    (hL : q53 (j + 1) g P m D = true) : False := by
  unfold q53 at hL
  rcases q41 D (2 * P) with h0 | ⟨hr, hrd⟩
  · rw [h0] at hL
    exact q14 j g hg hj S P m D h hc hL
  · rw [q4 hr.ne_zero, cond_false] at hL
    set r := q7 D (2 * P)
    have hE := q47 D (2 * P) _ _ h.hD h.eq
    obtain ⟨y, hy, hry⟩ := (Prime.dvd_finsetProd_iff hr.prime (fun x => x)).1 (dvd_trans hrd hE)
    obtain ⟨e, he1, hye⟩ := q10 y r (h.pp y hy) hr hry
    have hW := q66 j S (2 * P) D h.hD (q11 S P m D h) h.eq hc y hy
    rw [show j + 1 - 1 = j by omega] at hL
    have hL' : q34 r (q25 j D) (fun y => cond (Nat.ble m y) (q27 g P D y m) true) 2000
        (r ^ 1) = true := by rw [pow_one]; exact hL
    have hf := q54 r (q25 j D) _ hr.one_lt.le 2000 1 hL' e he1 (by rw [← hye]; exact hW)
    rw [← hye, Nat.ble_eq_true_of_le (h.ge y hy), cond_true] at hf
    exact q12 j g hg S P m D y m h hy hc hj h.hm
      (fun z hz => h.ge z (Finset.mem_of_mem_erase hz)) hf

/- ### The search -/

def q21 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool) (P m D : ℕ) : Bool :=
  cond (Nat.blt ((m + 1) ^ j * D) (2 * P * m ^ j)) true
    (cond (Nat.beq (P % 2) 1 && Nat.beq j 2) (q49 P m D)
      (cond ((Nat.beq (P % 2) 0 && Nat.beq j 2) || (Nat.beq (P % 2) 1 && Nat.beq j 3))
        (q53 j g P m D) (q16 j g P m D)))

theorem q35 (j : ℕ) (g : ℕ → ℕ → ℕ → Bool)
    (hg : ∀ P m D (S : Finset ℕ), g P m D = true → q2 S P m D → S.card = j → False)
    (hj : 1 ≤ j) (S : Finset ℕ) (P m D : ℕ) (h : q2 S P m D) (hc : S.card = j + 1)
    (hL : q21 (j + 1) g P m D = true) : False := by
  unfold q21 at hL
  have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
  by_cases hf : (m + 1) ^ (j + 1) * D < 2 * P * m ^ (j + 1)
  · have hx : S.min' hne ∈ S := Finset.min'_mem S hne
    have hb := q22 S P m D _ h hx (fun y hy => Finset.min'_le S y hy)
    rw [hc] at hb
    exact q36 (j + 1) (2 * P) D m _ h.hm (h.ge _ hx) hf hb
  · rw [q3 hf, cond_false] at hL
    by_cases htw : P % 2 = 1 ∧ j + 1 = 2
    · rw [q1 htw.1, q1 htw.2, Bool.and_self, cond_true] at hL
      exact q48 S P m D h (by rw [hc, htw.2]) htw.1 hL
    · have e1 : (Nat.beq (P % 2) 1 && Nat.beq (j + 1) 2) = false := by
        cases h1 : Nat.beq (P % 2) 1 <;> cases h2 : Nat.beq (j + 1) 2 <;> try rfl
        exact absurd ⟨Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2⟩ htw
      rw [e1, cond_false] at hL
      cases hq : ((Nat.beq (P % 2) 0 && Nat.beq (j + 1) 2) || (Nat.beq (P % 2) 1 && Nat.beq (j + 1) 3))
      · rw [hq, cond_false] at hL
        exact q14 j g hg hj S P m D h hc hL
      · rw [hq, cond_true] at hL
        exact q42 j g hg hj S P m D h hc hL

def q17 (j : ℕ) : ℕ → ℕ → ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool) (fun P _ D => !(Nat.beq D (2 * P)))
    (fun i ih P m D => cond (Nat.beq i 0) (q59 P m (2 * P) D) (q21 (i + 1) ih P m D)) j

theorem q44 : ∀ j P m D (S : Finset ℕ), q17 j P m D = true → q2 S P m D →
    S.card = j → False := by
  intro j
  induction j with
  | zero =>
    intro P m D S hL h hc
    rw [Finset.card_eq_zero] at hc
    subst hc
    have heq := h.eq
    rw [Finset.prod_empty, Finset.prod_empty] at heq
    change (!(Nat.beq D (2 * P))) = true at hL
    rw [q1 (by omega)] at hL
    exact absurd hL (by simp)
  | succ i ih =>
    intro P m D S hL h hc
    change cond (Nat.beq i 0) (q59 P m (2 * P) D) (q21 (i + 1) (q17 i) P m D) = true
      at hL
    by_cases hi : i = 0
    · subst hi
      rw [q1 rfl, cond_true] at hL
      obtain ⟨e, rfl⟩ := Finset.card_eq_one.1 hc
      have heq := h.eq
      rw [Finset.prod_singleton, Finset.prod_singleton] at heq
      have he := Finset.mem_singleton_self e
      exact q58 P m (2 * P) D hL h.hD e (h.ge e he) heq (h.cop e he)
    · rw [q4 hi, cond_false] at hL
      exact q35 i (q17 i) ih (by omega) S P m D h hc hL

/- ### From a unitary perfect number to its parts -/

theorem q60 (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = (∑ i ∈ Erdos1052.properUnitaryDivisors n, i) + n := by
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_insert,
      Erdos1052.properUnitaryDivisors, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hd, -⟩, hc⟩
      rcases (Nat.le_of_dvd hn hd).lt_or_eq with h | h
      · right; exact ⟨⟨Nat.pos_of_dvd_of_pos hd hn, h⟩, hd, hc⟩
      · left; exact h
    · rintro (rfl | ⟨⟨_, _⟩, hd, hc⟩)
      · refine ⟨⟨dvd_rfl, hn.ne'⟩, ?_⟩
        rw [Nat.div_self hn]; exact Nat.coprime_one_right _
      · exact ⟨⟨hd, hn.ne'⟩, hc⟩
  rw [hset, Finset.sum_insert, add_comm]
  simp [Erdos1052.properUnitaryDivisors]

theorem q8 (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    pow_ne_zero _ (Nat.mem_primeFactors.1 (hT hp)).1.ne_zero

theorem q61 (n : ℕ) (hn : 0 < n) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p) ∈ n.divisors.filter (fun d => d.Coprime (n / d)) := by
  have hn' : (∏ p ∈ n.primeFactors \ T, p ^ n.factorization p)
      * (∏ p ∈ T, p ^ n.factorization p) = n := by
    rw [Finset.prod_sdiff hT]
    exact (Nat.prod_primeFactors_pow_factorization hn.ne').symm
  have hd0 : 0 < ∏ p ∈ T, p ^ n.factorization p :=
    Nat.pos_of_ne_zero (q8 n T hT)
  have hdiv : n / (∏ p ∈ T, p ^ n.factorization p)
      = ∏ p ∈ n.primeFactors \ T, p ^ n.factorization p := by
    exact Nat.div_eq_of_eq_mul_left hd0 hn'.symm
  simp only [Finset.mem_filter, Nat.mem_divisors]
  refine ⟨⟨Dvd.intro_left _ hn', hn.ne'⟩, ?_⟩
  rw [hdiv]
  apply Nat.Coprime.prod_left
  intro p hp
  apply Nat.Coprime.prod_right
  intro q hq
  rw [Finset.mem_sdiff] at hq
  have hpP := (Nat.mem_primeFactors.1 (hT hp)).1
  have hqP := (Nat.mem_primeFactors.1 hq.1).1
  apply Nat.Coprime.pow
  rw [Nat.coprime_primes hpP hqP]
  rintro rfl
  exact hq.2 hp

theorem q15 (n p : ℕ) (hp : p ∈ n.primeFactors) : n.factorization p ≠ 0 := by
  have h := Nat.mem_primeFactors.1 hp
  exact (Nat.Prime.factorization_pos_of_dvd h.1 h.2.2 h.2.1).ne'

theorem q64 (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (∏ p ∈ T, p ^ n.factorization p).primeFactors = T := by
  ext p
  rw [Nat.mem_primeFactors]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (Prime.dvd_finsetProd_iff hp.prime _).1 hdvd
    have hqP := (Nat.mem_primeFactors.1 (hT hq)).1
    rw [(Nat.prime_dvd_prime_iff_eq hp hqP).1 (hp.dvd_of_dvd_pow hpq)]
    exact hq
  · intro hp
    have hpP := Nat.mem_primeFactors.1 (hT hp)
    refine ⟨hpP.1, ?_, q8 n T hT⟩
    exact dvd_trans (dvd_pow_self p (q15 n p (hT hp)))
      (Finset.dvd_prod_of_mem _ hp)

theorem q40 (n : ℕ) (hn : 0 < n) (d : ℕ)
    (hd : d ∈ n.divisors.filter (fun d => d.Coprime (n / d))) :
    ∏ p ∈ d.primeFactors, p ^ n.factorization p = d := by
  simp only [Finset.mem_filter, Nat.mem_divisors] at hd
  obtain ⟨⟨hd, -⟩, hc⟩ := hd
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hn.ne' hd
  have hq0 : n / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hn hd) (Nat.pos_of_ne_zero hd0)).ne'
  conv_rhs => rw [Nat.prod_primeFactors_pow_factorization hd0]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' := Nat.mem_primeFactors.1 hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have hz : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    have := Nat.dvd_gcd hp'.2.1 h
    rw [Nat.Coprime.gcd_eq_one hc] at this
    exact hp'.1.not_dvd_one this
  have h2 : n.factorization p = d.factorization p := by
    conv_lhs => rw [hnd]
    rw [Nat.factorization_mul hd0 hq0, Finsupp.add_apply, hz, add_zero]
  rw [h2]

theorem q30 (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [Finset.prod_one_add]
  symm
  apply Finset.sum_nbij' (fun T => ∏ p ∈ T, p ^ n.factorization p) (fun d => d.primeFactors)
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact q61 n hn T hT
  · intro d hd
    simp only [Finset.mem_filter, Nat.mem_divisors] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono hd.1.1 hn.ne'
  · intro T hT
    rw [Finset.mem_powerset] at hT
    exact q64 n T hT
  · intro d hd
    exact q40 n hn d hd
  · intro T _
    rfl

theorem q65 (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  rw [← q30 n h.2, q60 n h.2, h.1]
  ring

theorem q29 (n p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p ^ n.factorization p := by
  have h1 := Nat.one_lt_pow (q15 n p hp) (Nat.mem_primeFactors.1 hp).1.one_lt
  omega

theorem q20 (n p q : ℕ) (hp : p ∈ n.primeFactors) (hq : q ∈ n.primeFactors)
    (hne : p ≠ q) : Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q) :=
  Nat.coprime_pow_primes _ _ (Nat.mem_primeFactors.1 hp).1 (Nat.mem_primeFactors.1 hq).1 hne

/-- A unitary perfect number with `k` distinct prime factors gives a set of `k` parts. -/
theorem q70 (n : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) :
    ∃ S : Finset ℕ, q2 S 1 2 1 ∧ S.card = n.primeFactors.card := by
  have hf := q65 n hn
  have hnp := (Nat.prod_primeFactors_pow_factorization hn.2.ne').symm
  have hinj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    by_contra hne
    have hcop := q20 n p q hp hq hne
    simp only at hpq
    rw [hpq, Nat.coprime_self] at hcop
    have := q29 n q hq
    omega
  refine ⟨n.primeFactors.image (fun p => p ^ n.factorization p), ⟨by norm_num, by norm_num,
    by norm_num, ?_, ?_, ?_, ?_, ?_⟩, Finset.card_image_of_injOn hinj⟩
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact q29 n p hp
  · intro x _
    exact Nat.coprime_one_right x
  · intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hy
    exact q20 n p q hp hq (fun h => hxy (by rw [h]))
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact (isPrimePow_nat_iff _).2 ⟨p, n.factorization p, (Nat.mem_primeFactors.1 hp).1,
      Nat.pos_of_ne_zero (q15 n p hp), rfl⟩
  · rw [Finset.prod_image hinj, Finset.prod_image hinj, hf]
    rw [hnp]
    ring

theorem q74 (k : ℕ) (hk : q17 k 1 2 1 = true) :
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ k := by
  intro n hn hc
  obtain ⟨S, hS, hcard⟩ := q70 n hn
  exact q44 k 1 2 1 S hk hS (by rw [hcard, hc])

theorem q78 : q17 8 1 2 1 = true := by decide +kernel

theorem q77 : q17 9 1 2 1 = true := by decide +kernel

theorem q72 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 8 :=
  q74 8 q78

theorem q75 : ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≠ 9 :=
  q74 9 q77

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R3_H2_R1_H2_R3_H3_R1_H2_R1_H2_R1_H2_R1.H1 := fun n hn h8 h9 => by
  rcases (show n.primeFactors.card = 8 \/ n.primeFactors.card = 9 by omega) with h | h
  · exact OMA.Helpers.q72 n hn h
  · exact OMA.Helpers.q75 n hn h
-- Re-run after the statement or reduction merged upstream.
