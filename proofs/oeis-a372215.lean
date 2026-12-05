import OMAStatements.S_oeis_a372215

/-!
# Proof of OEIS A372215 supercongruences

Let `G ∈ ℤ⟦X⟧` satisfy `G = 1 + 3*X*G + X*G^2`, and `A G n = ∑_{j ≤ n} [x^j] G^n`.
1. Setting `H = (1 + X) * G(X / (1 + X))` gives `A G n = [x^n] H^n` and
   `X * H^2 - (1 - X - 2*X^2) * H + (1 + X)^3 = 0`.
2. Let `y ∈ ℤ⟦X⟧` satisfy `y = X * (1 + y)^3` and `y_neg(X) = y(-X)`. Then
   `(1 + y) * (1 + y_neg)` is even in `X`, defining `F ∈ ℤ⟦X⟧` with `F(0) = 1`
   and `H(X * F^3) = F`.
3. By Lagrange inversion on `y = X * (1 + y)^3` and `x = u * F(u)^3`:
   - `u * F'(u) / F(u) = ∑_{m ≥ 1} C(6m - 1, 2m - 1) u^m`,
   - `A G n = [x^n] H^n = -(1/2) * [u^n] F(u)^(-2n)` for `n ≥ 1`.
4. Combining Dwork-type `p`-adic expansion of `F^(-2pM) / F(u^p)^(-2M)` with
   Kazandzidis's supercongruence and Kummer's carry theorem yields
   `p^(3*k) ∣ A G (n * p^k) - A G (n * p^(k - 1))` for all primes `p ≥ 5`.
-/

namespace OeisA372215

/-! ### Section 1: Formal logarithmic derivative, truncated exponential, and p-adic integrality -/

section Theta

open PowerSeries Finset

variable {R : Type*} [CommRing R]

noncomputable def theta (A : R⟦X⟧) : R⟦X⟧ := mk fun n => (n : R) * coeff n A

@[simp] theorem coeff_theta (A : R⟦X⟧) (n : ℕ) : coeff n (theta A) = n * coeff n A := by
  simp [theta]

theorem theta_add (A B : R⟦X⟧) : theta (A + B) = theta A + theta B := by
  ext n; simp [mul_add]

theorem theta_sub (A B : R⟦X⟧) : theta (A - B) = theta A - theta B := by
  ext n; simp [mul_sub]

theorem theta_smul (c : R) (A : R⟦X⟧) : theta (c • A) = c • theta A := by
  ext n; simp; ring

theorem theta_sum {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧) :
    theta (∑ i ∈ s, f i) = ∑ i ∈ s, theta (f i) := by
  ext n; simp [Finset.mul_sum]

theorem theta_C (c : R) : theta (C c) = 0 := by
  ext n; simp only [coeff_theta, coeff_C, map_zero]; split_ifs with h <;> simp [h]

theorem theta_one : theta (1 : R⟦X⟧) = 0 := by
  simpa using theta_C (R := R) 1

theorem theta_X : theta (X : R⟦X⟧) = X := by
  ext n; simp only [coeff_theta, coeff_X]; split_ifs with h <;> simp [h]

theorem theta_mul (A B : R⟦X⟧) : theta (A * B) = theta A * B + A * theta B := by
  ext n
  simp only [coeff_theta, map_add, coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  rw [← hx]; push_cast; ring

theorem theta_pow (A : R⟦X⟧) (n : ℕ) :
    theta (A ^ (n + 1)) = ((n + 1 : ℕ) : R⟦X⟧) * A ^ n * theta A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, theta_mul, ih]; push_cast; ring

theorem X_dvd_theta (A : R⟦X⟧) : X ∣ theta A := by
  rw [← pow_one X, X_pow_dvd_iff]
  intro m hm
  obtain rfl : m = 0 := by omega
  simp

theorem coeff_mul_eq_of_X_pow_dvd {n : ℕ} (A : R⟦X⟧) {B B' : R⟦X⟧}
    (h : X ^ (n + 1) ∣ B - B') : coeff n (A * B) = coeff n (A * B') := by
  have h2 : X ^ (n + 1) ∣ A * B - A * B' := by
    rw [← mul_sub]; exact Dvd.dvd.mul_left h A
  have h3 := (X_pow_dvd_iff.mp h2) n (Nat.lt_succ_self n)
  rw [map_sub, sub_eq_zero] at h3
  exact h3

theorem coeff_eq_zero_of_X_pow_dvd {n k : ℕ} {A : R⟦X⟧} (h : X ^ k ∣ A) (hn : n < k) :
    coeff n A = 0 :=
  (X_pow_dvd_iff.mp h) n hn

theorem X_pow_succ_dvd_of {n : ℕ} {A : R⟦X⟧} (h : X ^ n ∣ A) (h0 : coeff n A = 0) :
    X ^ (n + 1) ∣ A := by
  rw [X_pow_dvd_iff]
  intro m hm
  rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hm) with hm' | rfl
  · exact coeff_eq_zero_of_X_pow_dvd h hm'
  · exact h0

theorem X_pow_dvd_of_theta {D K Rr : ℚ⟦X⟧} {T : ℕ} (hD : theta D = K * D + Rr) (hK : X ∣ K)
    (hD0 : constantCoeff D = 0) (hR : X ^ (T + 1) ∣ Rr) : ∀ m ≤ T + 1, X ^ m ∣ D := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm1 : X ^ m ∣ D := ih (by omega)
    refine X_pow_succ_dvd_of hm1 ?_
    rcases Nat.eq_zero_or_pos m with rfl | hmpos
    · simpa [coeff_zero_eq_constantCoeff_apply] using hD0
    · have hKD : X ^ (m + 1) ∣ K * D := by
        rw [show m + 1 = 1 + m by ring, pow_add, pow_one]
        exact mul_dvd_mul hK hm1
      have hRm : coeff m Rr = 0 := coeff_eq_zero_of_X_pow_dvd hR (by omega)
      have hc := congrArg (coeff m) hD
      rw [coeff_theta, map_add, coeff_eq_zero_of_X_pow_dvd hKD (by omega), hRm, add_zero] at hc
      have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hmpos.ne'
      exact mul_left_cancel₀ hm0 (by simpa using hc)

theorem theta_expand {R : Type*} [CommRing R] (A : R⟦X⟧) :
    ∀ (p : ℕ) (hp : p ≠ 0), theta (expand p hp A) = (p : R⟦X⟧) * expand p hp (theta A) := by
  intro p hp
  ext n
  rw [coeff_theta, coeff_expand, ← map_natCast (C (R := R)), coeff_C_mul, coeff_expand]
  split_ifs with h
  · rw [coeff_theta]
    obtain ⟨m, rfl⟩ := h
    rw [Nat.mul_div_cancel_left m (Nat.pos_of_ne_zero hp)]
    push_cast; ring
  · ring

theorem coeff_p_mul_expand_mul {R : Type*} [CommRing R] (A B : R⟦X⟧) (N : ℕ) :
    ∀ (p : ℕ) (hp : p ≠ 0), coeff (p * N) (expand p hp A * B) =
      ∑ x ∈ antidiagonal N, coeff x.1 A * coeff (p * x.2) B := by
  intro p hp
  rw [coeff_mul]
  let f : ℕ × ℕ → R := fun x => coeff x.1 (expand p hp A) * coeff x.2 B
  have hzero : ∀ x ∈ antidiagonal (p * N),
      x ∉ (antidiagonal N).image (fun y => (p * y.1, p * y.2)) → f x = 0 := by
    intro x hx hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    dsimp only [f]
    rw [coeff_expand]
    split_ifs with hdiv
    · exfalso; apply hnot
      rw [Finset.mem_image]
      obtain ⟨a, ha⟩ := hdiv
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      have ha_le : p * a ≤ p * N := by omega
      have haN : a ≤ N := Nat.le_of_mul_le_mul_left ha_le hp0
      have hb' : x.2 = p * (N - a) := by
        rw [Nat.mul_sub_left_distrib]; omega
      refine ⟨(a, N - a), ?_, by ext <;> simp [ha, hb']⟩
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega
    · ring
  rw [← Finset.sum_subset (fun y hy => ?_) hzero]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun y _ => ?_
      dsimp only [f]
      rw [coeff_expand]
      rw [if_pos (dvd_mul_right p y.1), Nat.mul_div_cancel_left y.1 (Nat.pos_of_ne_zero hp)]
    · intro x _ y _ hxy
      have h1 : p * x.1 = p * y.1 := congrArg Prod.fst hxy
      have h2 : p * x.2 = p * y.2 := congrArg Prod.snd hxy
      have hp0 : 0 < p := Nat.pos_of_ne_zero hp
      exact Prod.ext (Nat.mul_left_cancel hp0 h1) (Nat.mul_left_cancel hp0 h2)
  · rw [Finset.mem_image] at hy
    obtain ⟨y, hy', rfl⟩ := hy
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hy' ⊢
    calc p * y.1 + p * y.2 = p * (y.1 + y.2) := by ring
      _ = p * N := by rw [hy']

def HasLD (u : ℚ⟦X⟧ˣ) (L : ℚ⟦X⟧) : Prop := theta (u : ℚ⟦X⟧) = L * u

theorem HasLD.congr {u : ℚ⟦X⟧ˣ} {L M : ℚ⟦X⟧} (hu : HasLD u L) (h : L = M) : HasLD u M :=
  h ▸ hu

theorem HasLD.mul {u v : ℚ⟦X⟧ˣ} {L M : ℚ⟦X⟧} (hu : HasLD u L) (hv : HasLD v M) :
    HasLD (u * v) (L + M) := by
  unfold HasLD at hu hv ⊢
  rw [Units.val_mul, theta_mul, hu, hv]; ring

theorem HasLD.inv {u : ℚ⟦X⟧ˣ} {L : ℚ⟦X⟧} (hu : HasLD u L) : HasLD u⁻¹ (-L) := by
  unfold HasLD at hu ⊢
  have h1 : theta ((u : ℚ⟦X⟧) * ((u⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) = 0 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, theta_one]
  rw [theta_mul, hu] at h1
  have h2 : (u : ℚ⟦X⟧) * (theta ((u⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) + L * ((u⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) = 0 := by
    linear_combination h1
  have h3 := congrArg (((u⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * ·) h2
  simp only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul, mul_zero] at h3
  linear_combination h3

theorem HasLD.pow {u : ℚ⟦X⟧ˣ} {L : ℚ⟦X⟧} (hu : HasLD u L) (n : ℕ) :
    HasLD (u ^ n) ((n : ℚ⟦X⟧) * L) := by
  induction n with
  | zero => simp [HasLD, theta_one]
  | succ n ih =>
    rw [pow_succ]
    refine (ih.mul hu).congr ?_
    push_cast; ring

theorem HasLD.zpow {u : ℚ⟦X⟧ˣ} {L : ℚ⟦X⟧} (hu : HasLD u L) (k : ℤ) :
    HasLD (u ^ k) ((k : ℚ⟦X⟧) * L) := by
  cases k with
  | ofNat n => simpa using hu.pow n
  | negSucc n =>
    rw [zpow_negSucc, pow_succ]
    refine (((hu.pow n).mul hu).inv).congr ?_
    push_cast; ring

noncomputable def exU (p : ℕ) (hp : p ≠ 0) : ℚ⟦X⟧ˣ →* ℚ⟦X⟧ˣ :=
  Units.map (expand p hp).toRingHom.toMonoidHom

@[simp] theorem val_exU (p : ℕ) (hp : p ≠ 0) (u : ℚ⟦X⟧ˣ) :
    ((exU p hp u : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = expand p hp u := rfl

theorem HasLD.expand (p : ℕ) (hp : p ≠ 0) {u : ℚ⟦X⟧ˣ} {L : ℚ⟦X⟧} (hu : HasLD u L) :
    HasLD (exU p hp u) ((p : ℚ⟦X⟧) * PowerSeries.expand p hp L) := by
  unfold HasLD at hu ⊢
  rw [val_exU, theta_expand _ p hp, hu, map_mul]; ring

noncomputable def expTrunc (c : ℚ) (Z : ℚ⟦X⟧) (T : ℕ) : ℚ⟦X⟧ :=
  ∑ t ∈ range (T + 1), C (c ^ t / t.factorial) * Z ^ t

theorem theta_C_mul (a : ℚ) (A : ℚ⟦X⟧) : theta (C a * A) = C a * theta A := by
  rw [theta_mul, theta_C, zero_mul, zero_add]

theorem theta_expTrunc (c : ℚ) (Z : ℚ⟦X⟧) (T : ℕ) :
    theta (expTrunc c Z T) = C c * theta Z * expTrunc c Z T -
      C (c ^ (T + 1) / T.factorial) * Z ^ T * theta Z := by
  unfold expTrunc
  rw [theta_sum, Finset.mul_sum, Finset.sum_range_succ']
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, theta_C, add_zero]
  have h1 : ∀ t ∈ range T, theta (C (c ^ (t + 1) / (t + 1).factorial) * Z ^ (t + 1)) =
      C c * theta Z * (C (c ^ t / t.factorial) * Z ^ t) := by
    intro t _
    rw [theta_C_mul, theta_pow, ← map_natCast (C (R := ℚ))]
    have htf : ((t + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (t + 1)
    have ht1 : ((t + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero t
    have hid : c ^ (t + 1) / ((t + 1).factorial : ℚ) * ((t + 1 : ℕ) : ℚ) =
        c * (c ^ t / (t.factorial : ℚ)) := by
      rw [Nat.factorial_succ, pow_succ]
      push_cast; field_simp
    calc C (c ^ (t + 1) / ↑(t + 1).factorial) * (C ↑(t + 1) * Z ^ t * theta Z)
        = (C (c ^ (t + 1) / ↑(t + 1).factorial) * C ↑(t + 1)) * Z ^ t * theta Z := by ring
      _ = C (c ^ (t + 1) / ↑(t + 1).factorial * ↑(t + 1)) * Z ^ t * theta Z := by
          rw [← map_mul]
      _ = C (c * (c ^ t / ↑t.factorial)) * Z ^ t * theta Z := by rw [hid]
      _ = C c * theta Z * (C (c ^ t / ↑t.factorial) * Z ^ t) := by rw [map_mul]; ring
  rw [Finset.sum_congr rfl h1]
  have hid2 : C c * theta Z * (C (c ^ T / (T.factorial : ℚ)) * Z ^ T) =
      C (c ^ (T + 1) / (T.factorial : ℚ)) * Z ^ T * theta Z := by
    calc C c * theta Z * (C (c ^ T / ↑T.factorial) * Z ^ T)
        = (C c * C (c ^ T / ↑T.factorial)) * Z ^ T * theta Z := by ring
      _ = C (c * (c ^ T / ↑T.factorial)) * Z ^ T * theta Z := by rw [← map_mul]
      _ = C (c ^ (T + 1) / ↑T.factorial) * Z ^ T * theta Z := by
          rw [pow_succ, mul_div_assoc']; congr 2; ring
  conv_rhs => rw [Finset.sum_range_succ, hid2]
  ring

theorem constantCoeff_expTrunc (c : ℚ) {Z : ℚ⟦X⟧} (hZ : X ∣ Z) (T : ℕ) :
    constantCoeff (expTrunc c Z T) = 1 := by
  unfold expTrunc
  rw [map_sum, Finset.sum_range_succ']
  have hZ0 : constantCoeff Z = 0 := by
    obtain ⟨Q, rfl⟩ := hZ; simp
  simp [hZ0]

theorem X_pow_dvd_sub_expTrunc {c : ℚ} {Z : ℚ⟦X⟧} (E_u : ℚ⟦X⟧ˣ) (T : ℕ) (hZ : X ∣ Z)
    (hE : HasLD E_u (C c * theta Z)) (hE0 : constantCoeff (E_u : ℚ⟦X⟧) = 1) :
    X ^ (T + 1) ∣ (E_u : ℚ⟦X⟧) - expTrunc c Z T := by
  have hdiff : theta ((E_u : ℚ⟦X⟧) - expTrunc c Z T) =
      (C c * theta Z) * ((E_u : ℚ⟦X⟧) - expTrunc c Z T) +
        C (c ^ (T + 1) / T.factorial) * Z ^ T * theta Z := by
    rw [theta_sub, hE, theta_expTrunc]; ring
  have hK : X ∣ C c * theta Z := Dvd.dvd.mul_left (X_dvd_theta Z) _
  have hD0 : constantCoeff ((E_u : ℚ⟦X⟧) - expTrunc c Z T) = 0 := by
    rw [map_sub, hE0, constantCoeff_expTrunc c hZ T, sub_self]
  have hR : X ^ (T + 1) ∣ C (c ^ (T + 1) / T.factorial) * Z ^ T * theta Z := by
    have hZT : X ^ T ∣ Z ^ T := pow_dvd_pow_of_dvd hZ T
    have hth : X ^ (T + 1) ∣ Z ^ T * theta Z := by
      rw [pow_succ]; exact mul_dvd_mul hZT (X_dvd_theta Z)
    rw [mul_assoc]
    exact dvd_mul_of_dvd_right hth _
  exact X_pow_dvd_of_theta hdiff hK hD0 hR (T + 1) le_rfl

section Norm

variable (p : ℕ) [hp : Fact p.Prime]

theorem mul_le_one_of_le {a b : ℚ} (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 := by
  nlinarith

def PI (p : ℕ) (A : ℚ⟦X⟧) : Prop := ∀ n, padicNorm p (coeff n A) ≤ 1

theorem PI_add {A B : ℚ⟦X⟧} (hA : PI p A) (hB : PI p B) : PI p (A + B) := fun n => by
  rw [map_add]; exact padicNorm.nonarchimedean.trans (max_le (hA n) (hB n))

theorem PI_neg {p : ℕ} {A : ℚ⟦X⟧} (hA : PI p A) : PI p (-A) := fun n => by
  rw [map_neg, padicNorm.neg]; exact hA n

theorem PI_sub {A B : ℚ⟦X⟧} (hA : PI p A) (hB : PI p B) : PI p (A - B) := by
  rw [sub_eq_add_neg]; exact PI_add p hA (PI_neg hB)

theorem PI_mul {A B : ℚ⟦X⟧} (hA : PI p A) (hB : PI p B) : PI p (A * B) := fun n => by
  rw [coeff_mul]
  refine padicNorm.sum_le' (fun x _ => ?_) zero_le_one
  rw [padicNorm.mul]
  exact mul_le_one_of_le (hA _) (padicNorm.nonneg _) (hB _)

theorem PI_one {p : ℕ} : PI p (1 : ℚ⟦X⟧) := fun n => by
  rw [coeff_one]; split_ifs <;> simp

theorem PI_pow {A : ℚ⟦X⟧} (hA : PI p A) (n : ℕ) : PI p (A ^ n) := by
  induction n with
  | zero => simpa using PI_one
  | succ n ih => rw [pow_succ]; exact PI_mul p ih hA

theorem PI_map_int (A : ℤ⟦X⟧) : PI p (map (Int.castRingHom ℚ) A) := fun n => by
  rw [coeff_map]; exact padicNorm.of_int _

theorem padicNorm_p_pos : 0 < padicNorm p (p : ℚ) := by
  rw [padicNorm.padicNorm_p_of_prime]; exact inv_pos.mpr (by exact_mod_cast hp.out.pos)

theorem padicNorm_p_le_one : padicNorm p (p : ℚ) ≤ 1 := by
  exact_mod_cast padicNorm.of_nat (p := p) p

theorem padicNorm_pow (x : ℚ) (n : ℕ) : padicNorm p (x ^ n) = padicNorm p x ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, padicNorm.mul, ih, pow_succ]

theorem padicNorm_nat_eq (n : ℕ) (hn : n ≠ 0) :
    padicNorm p (n : ℚ) = padicNorm p (p : ℚ) ^ padicValNat p n := by
  have h := Nat.ordProj_mul_ordCompl_eq_self n p
  rw [Nat.factorization_def n hp.out] at h
  have hc : ¬ p ∣ n / p ^ padicValNat p n := by
    have := Nat.not_dvd_ordCompl hp.out hn
    rwa [Nat.factorization_def n hp.out] at this
  conv_lhs => rw [← h]
  push_cast
  rw [padicNorm.mul, padicNorm_pow, (padicNorm.nat_eq_one_iff _).mpr hc, mul_one]

theorem padicNorm_inv_nat_eq {n : ℕ} (hn : n ≠ 0) :
    padicNorm p ((n : ℚ)⁻¹) = padicNorm p (p : ℚ) ^ (-((padicValNat p n : ℕ) : ℤ)) := by
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  have hmul : padicNorm p (n : ℚ) * padicNorm p ((n : ℚ)⁻¹) = 1 := by
    rw [← padicNorm.mul, mul_inv_cancel₀ hn0, padicNorm.one]
  rw [padicNorm_nat_eq p n hn] at hmul
  have hp0 : padicNorm p (p : ℚ) ≠ 0 := (padicNorm_p_pos p).ne'
  rw [zpow_neg, zpow_natCast]
  exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)

theorem padicNorm_int_le_of_dvd {z : ℤ} {e : ℕ} (h : (p : ℤ) ^ e ∣ z) :
    padicNorm p (z : ℚ) ≤ padicNorm p (p : ℚ) ^ e := by
  obtain ⟨w, rfl⟩ := h
  push_cast
  rw [padicNorm.mul, padicNorm_pow]
  exact mul_le_of_le_one_right (pow_nonneg (padicNorm.nonneg _) e) (padicNorm.of_int w)

theorem padicValNat_factorial_add_three_le (h5 : 5 ≤ p) (t : ℕ) :
    padicValNat p (t + 3).factorial ≤ t := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p (n := t + 3) (by omega)
  have h4 : 4 * padicValNat p (t + 3).factorial ≤ (p - 1) * padicValNat p (t + 3).factorial :=
    Nat.mul_le_mul_right _ (by omega)
  omega

theorem norm_pow_div_factorial_three (h5 : 5 ≤ p) {c : ℚ} (hc : padicNorm p c ≤ padicNorm p p)
    (t : ℕ) : padicNorm p (c ^ (t + 3) / (t + 3).factorial) ≤ padicNorm p c ^ 3 := by
  have hf : padicNorm p (p : ℚ) ^ t ≤ padicNorm p ((t + 3).factorial : ℚ) := by
    rw [padicNorm_nat_eq _ _ (Nat.factorial_ne_zero _)]
    exact pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p)
      (padicValNat_factorial_add_three_le p h5 t)
  have hfpos : 0 < padicNorm p ((t + 3).factorial : ℚ) := by
    have : ((t + 3).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
    exact lt_of_le_of_ne (padicNorm.nonneg _) (padicNorm.nonzero this).symm
  rw [padicNorm.div, padicNorm_pow, div_le_iff₀ hfpos, pow_add]
  have h1 : padicNorm p c ^ t ≤ padicNorm p p ^ t :=
    pow_le_pow_left₀ (padicNorm.nonneg _) hc t
  calc padicNorm p c ^ t * padicNorm p c ^ 3 ≤ padicNorm p p ^ t * padicNorm p c ^ 3 :=
        mul_le_mul_of_nonneg_right h1 (pow_nonneg (padicNorm.nonneg _) 3)
    _ ≤ padicNorm p ((t + 3).factorial : ℚ) * padicNorm p c ^ 3 :=
        mul_le_mul_of_nonneg_right hf (pow_nonneg (padicNorm.nonneg _) 3)
    _ = _ := by ring

theorem padicNorm_two (h5 : 5 ≤ p) : padicNorm p (2 : ℚ) = 1 := by
  have := (padicNorm.nat_eq_one_iff (p := p) 2).2 (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

theorem padicNorm_three (h5 : 5 ≤ p) : padicNorm p (3 : ℚ) = 1 := by
  have := (padicNorm.nat_eq_one_iff (p := p) 3).2 (fun h => by
    have := Nat.le_of_dvd (by norm_num) h; omega)
  simpa using this

end Norm

end Theta

/-! ### Section 2: Jacobsthal-Kazandzidis supercongruence and Kummer carry bounds -/

section Jacobsthal

open Finset

variable {p : ℕ} [hp : Fact p.Prime]

def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

lemma D.nat_padicValNat {n : ℕ} (_hn : n ≠ 0) : D p (padicValNat p n) (n : ℚ) := by
  have hdv : p ^ padicValNat p n ∣ n := pow_padicValNat_dvd
  obtain ⟨w, hw⟩ := hdv
  refine ⟨w, 1, hp.out.not_dvd_one, ?_⟩
  have : (n : ℚ) = (p : ℚ) ^ padicValNat p n * ((w : ℤ) : ℚ) := by
    exact_mod_cast hw
  rw [this, Nat.cast_one, mul_one]

lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

lemma D.pow0 {x : ℚ} (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ]; exact ih.mul0 hx

lemma D.two : D p 0 (2 : ℚ) := by simpa using D.nat (p := p) 2

lemma D.three : D p 0 (3 : ℚ) := by simpa using D.nat (p := p) 3

omit hp in
lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

lemma D.prod {ι : Type*} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p 0 (f i)) :
    D p 0 (∏ i ∈ s, f i) :=
  Finset.prod_induction f (D p 0) (fun _ _ ha hb => (ha.mul hb).le (by omega)) D.one h

lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

lemma D.cancel {e c : ℕ} {x : ℚ} (h : D p (e + c) ((p : ℚ) ^ c * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hpc : ((p : ℚ) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply mul_left_cancel₀ hpc
  rw [pow_add] at h
  linear_combination h

lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1

lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, h⟩ := h
  have h2 : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast h
  have hc : IsCoprime ((p : ℤ) ^ e) (b : ℤ) := by
    have h3 : Nat.Coprime (p ^ e) b :=
      Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hb)
    simpa using Nat.isCoprime_iff_coprime.mpr h3
  exact hc.dvd_of_dvd_mul_right ⟨a, h2⟩

omit hp in
lemma D.congr {e : ℕ} {x y : ℚ} (hx : D p e x) (h : x = y) : D p e y := h ▸ hx

def U (p L : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => ¬ p ∣ i)

lemma mem_U {p L i : ℕ} : i ∈ U p L ↔ i < L ∧ ¬ p ∣ i := by simp [U]

omit hp in
lemma sum_U_blocks {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) (t : ℕ) :
    ∑ i ∈ U p (t * q), f i = ∑ h ∈ Finset.range t, ∑ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_one_mul,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p ∣ t * q + x ↔ p ∣ x := Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)
    simp only [h1]

lemma prod_range_mul_split {M : Type*} [CommMonoid M] (m n : ℕ) (hm : 0 < m)
    (f : ℕ → M) :
    ∏ k ∈ Finset.range (m * n), f k =
      (∏ k ∈ (Finset.range (m * n)).filter (fun k => ¬ m ∣ k), f k) *
        ∏ c ∈ Finset.range n, f (m * c) := by
  rw [← Finset.prod_filter_mul_prod_filter_not (Finset.range (m * n)) (fun k => m ∣ k), mul_comm]
  congr 1
  have h1 : (Finset.range (m * n)).filter (fun k => m ∣ k) =
      (Finset.range n).image (fun c => m * c) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, c, rfl⟩
      exact ⟨c, lt_of_mul_lt_mul_left hk (Nat.zero_le m), rfl⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨by nlinarith, dvd_mul_right m c⟩
  rw [h1, Finset.prod_image]
  intro x _ y _ h
  exact Nat.eq_of_mul_eq_mul_left hm h

def Gp (n : ℚ) (m : ℕ) : ℚ := ∏ i ∈ Finset.range m, (1 - n / (i : ℚ))

omit hp in
lemma choose_mul_eq (n k : ℕ) :
    (n.choose (k + 1) : ℚ) * ((k : ℚ) + 1) = (n : ℚ) * (-1) ^ k * Gp n (k + 1) := by
  induction k with
  | zero => simp [Gp]
  | succ k ih =>
    have h1 : (n.choose (k + 1 + 1) : ℚ) * ((k : ℚ) + 1 + 1) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by
      rcases le_or_gt (k + 1) n with h | h
      · have h2 := congrArg (Nat.cast (R := ℚ)) (Nat.choose_succ_right_eq n (k + 1))
        push_cast [Nat.cast_sub h] at h2
        linarith
      · rw [Nat.choose_eq_zero_of_lt (by omega : n < k + 1 + 1), Nat.choose_eq_zero_of_lt h]
        simp
    have hG : Gp n (k + 1 + 1) = Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1)) := by
      unfold Gp; rw [Finset.prod_range_succ]; push_cast; ring
    have hk : ((k : ℚ) + 1) ≠ 0 := by positivity
    have h3 : (n : ℚ) * (-1) ^ (k + 1) * (Gp n (k + 1) * (1 - (n : ℚ) / ((k : ℚ) + 1))) =
        ((n : ℚ) * (-1) ^ k * Gp n (k + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) := by
      field_simp; ring
    have h4 : ((n.choose (k + 1) : ℚ) * ((k : ℚ) + 1)) * (((n : ℚ) - ((k : ℚ) + 1)) / ((k : ℚ) + 1)) =
        (n.choose (k + 1) : ℚ) * ((n : ℚ) - ((k : ℚ) + 1)) := by field_simp
    push_cast; rw [hG, h3, ← ih, h4, ← h1]

omit hp in
lemma choose_mul_eq' (n k : ℕ) (hk : 1 ≤ k) :
    (n.choose k : ℚ) * (k : ℚ) = -((n : ℚ) * (-1) ^ k * Gp n k) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h := choose_mul_eq n k'
  push_cast; rw [h, pow_succ]; ring

def R (p : ℕ) (x : ℚ) (L : ℕ) : ℚ := ∏ i ∈ U p L, (1 - x / (i : ℚ))

omit hp in
lemma Gp_split (hp0 : 0 < p) (x : ℚ) (j : ℕ) :
    Gp x (p * j) = R p x (p * j) * Gp (x / p) j := by
  unfold Gp R U
  rw [prod_range_mul_split p j hp0]
  congr 1
  refine Finset.prod_congr rfl fun c _ => ?_
  push_cast; rw [div_div]

lemma choose_ratio (hp2 : p ≠ 2) (n j : ℕ) :
    ((p * n).choose (p * j) : ℚ) = (n.choose j : ℚ) * R p ((p * n : ℕ) : ℚ) (p * j) := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [R, U]
  have hp0 : 0 < p := hp.out.pos
  have hodd : Odd p := hp.out.odd_of_ne_two hp2
  have h1 := choose_mul_eq' (p * n) (p * j) (by nlinarith)
  have h2 := choose_mul_eq' n j hj
  have h3 := Gp_split hp0 ((p * n : ℕ) : ℚ) j
  have h4 : ((p * n : ℕ) : ℚ) / (p : ℚ) = (n : ℚ) := by push_cast; field_simp
  have h5 : (-1 : ℚ) ^ (p * j) = (-1) ^ j := by rw [pow_mul, hodd.neg_one_pow]
  rw [h3, h4, h5] at h1
  have hpj : ((p * j : ℕ) : ℚ) ≠ 0 := by
    have : 0 < p * j := Nat.mul_pos hp0 hj; positivity
  apply mul_right_cancel₀ hpj
  rw [h1]; push_cast
  have h6 : (n : ℚ) * (-1) ^ j * Gp n j = -((n.choose j : ℚ) * (j : ℚ)) := by rw [h2]; ring
  linear_combination (-(p : ℚ) * R p ((p : ℚ) * (n : ℚ)) (p * j)) * h6

lemma exp1_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (4 * s) (v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ - (u⁻¹ - a * u⁻¹ ^ 2 + a ^ 2 * u⁻¹ ^ 3 - a ^ 3 * u⁻¹ ^ 4) =
      a ^ 4 * u⁻¹ ^ 4 * v⁻¹ := by subst h; field_simp; ring
  rw [h1]
  exact (((ha.pow 4).mul0 (hu.pow0 4)).mul0 hv).le (by omega)

lemma exp2_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3)) := by
  have h1 : v⁻¹ ^ 2 - (u⁻¹ ^ 2 - 2 * a * u⁻¹ ^ 3) =
      a ^ 2 * ((3 * u + 2 * a) * u⁻¹ ^ 3 * v⁻¹ ^ 2) := by subst h; field_simp; ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (3 * u + 2 * a) := (D.three.mul0 hu').add (D.two.mul0 ha0)
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 3)).mul0 (hv.pow0 2))).le (by omega)

lemma exp3_D {s : ℕ} {u v a : ℚ} (hu0 : u ≠ 0) (hv0 : v ≠ 0) (h : v = u + a)
    (hu : D p 0 u⁻¹) (hu' : D p 0 u) (hv : D p 0 v⁻¹) (ha : D p s a) :
    D p (2 * s) (v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4)) := by
  have h1 : v⁻¹ ^ 3 - (u⁻¹ ^ 3 - 3 * a * u⁻¹ ^ 4) =
      a ^ 2 * ((2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) * u⁻¹ ^ 4 * v⁻¹ ^ 3) := by
    subst h; field_simp; ring
  rw [h1]
  have ha0 : D p 0 a := ha.le (Nat.zero_le _)
  have h2 : D p 0 (2 * (3 * u ^ 2) + 2 * (2 * (2 * (u * a))) + 3 * a ^ 2) :=
    ((D.two.mul0 (D.three.mul0 (hu'.pow0 2))).add
      (D.two.mul0 (D.two.mul0 (D.two.mul0 (hu'.mul0 ha0))))).add (D.three.mul0 (ha0.pow0 2))
  exact ((ha.pow 2).mul0 ((h2.mul0 (hu.pow0 4)).mul0 (hv.pow0 3))).le (by omega)

lemma prod_expand2 {ι : Type*} [DecidableEq ι] (hp2 : ¬ p ∣ 2) (s : Finset ι)
    (a : ι → ℚ) (x : ℚ) (hx : D p 0 x) (ha : ∀ i ∈ s, D p 0 (a i)) :
    ∃ W : ℚ, D p 0 W ∧ ∏ i ∈ s, (1 - x * a i) =
      1 - x * (∑ i ∈ s, a i) + x ^ 2 * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) +
        x ^ 3 * W := by
  induction s using Finset.induction_on with
  | empty => exact ⟨0, D.zero 0, by simp⟩
  | insert b s hb ih =>
    obtain ⟨W, hW, hprod⟩ := ih (fun i hi => ha i (Finset.mem_insert_of_mem hi))
    have hab := ha b (Finset.mem_insert_self b s)
    have hS1 : D p 0 (∑ i ∈ s, a i) := D.sum s a fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hS2 : D p 0 (∑ i ∈ s, a i ^ 2) :=
      D.sum s _ fun i hi => (ha i (Finset.mem_insert_of_mem hi)).pow0 2
    have h2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
    have hE : D p 0 (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) := by
      rw [div_eq_mul_inv]; exact ((hS1.pow0 2).sub hS2).mul0 h2
    refine ⟨W - a b * (((∑ i ∈ s, a i) ^ 2 - ∑ i ∈ s, a i ^ 2) / 2) - x * a b * W, ?_, ?_⟩
    · exact (hW.sub (hab.mul0 hE)).sub ((hx.mul0 hab).mul0 hW)
    · rw [Finset.prod_insert hb, Finset.sum_insert hb, Finset.sum_insert hb, hprod]; ring

omit hp in
lemma sum_U_reflect {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f u = ∑ u ∈ U p q, f (q - u) := by
  symm
  have hmem : ∀ u ∈ U p q, q - u ∈ U p q := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hu0 : u ≠ 0 := by rintro rfl; exact hnd (dvd_zero p)
    refine mem_U.mpr ⟨by omega, ?_⟩
    intro hd
    have h1 : q - u + u = q := Nat.sub_add_cancel (le_of_lt hlt)
    have h2 : p ∣ q - u + u := by rw [h1]; exact hpq
    exact hnd ((Nat.dvd_add_right hd).mp h2)
  have hinv : ∀ u ∈ U p q, q - (q - u) = u := by
    intro u hu; obtain ⟨hlt, _⟩ := mem_U.mp hu; omega
  exact Finset.sum_nbij' (fun u => q - u) (fun u => q - u) hmem hmem hinv hinv (fun _ _ => rfl)

omit hp in
lemma sum_U_double {q : ℕ} (hp' : p.Prime) (hp2 : ¬ p ∣ 2) (hpq : p ∣ q)
    (hq : Nat.Coprime q 2) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f (2 * u % q) = ∑ u ∈ U p q, f u := by
  have hinj : Set.InjOn (fun u => 2 * u % q) (U p q : Set ℕ) := by
    intro u hu v hv h
    have hu' := mem_U.mp (Finset.mem_coe.mp hu)
    have hv' := mem_U.mp (Finset.mem_coe.mp hv)
    have hmod : 2 * u ≡ 2 * v [MOD q] := h
    have heq : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime hq hmod
    exact heq.eq_of_lt_of_lt hu'.1 hv'.1
  have hmap : ∀ u ∈ U p q, 2 * u % q ∈ U p q := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hq0 : 0 < q := lt_of_le_of_lt (Nat.zero_le u) hlt
    refine mem_U.mpr ⟨Nat.mod_lt _ hq0, ?_⟩
    intro hd
    have h1 : p ∣ 2 * u - 2 * u % q := by
      have : q ∣ 2 * u - 2 * u % q := by
        rw [← Nat.modEq_iff_dvd' (Nat.mod_le _ _)]
        exact Nat.mod_modEq (2 * u) q
      exact dvd_trans hpq this
    have h2 : p ∣ 2 * u := by
      have hle : 2 * u % q ≤ 2 * u := Nat.mod_le _ _
      have heq : (2 * u - 2 * u % q) + 2 * u % q = 2 * u := Nat.sub_add_cancel hle
      rw [← heq]
      exact dvd_add h1 hd
    rcases (Nat.Prime.dvd_mul hp').mp h2 with h3 | h3
    · exact hp2 h3
    · exact hnd h3
  have hcard : (U p q).image (fun u => 2 * u % q) = U p q := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨u, hu, rfl⟩ := hx
      exact hmap u hu
    · rw [Finset.card_image_of_injOn hinj]
  conv_rhs => rw [← hcard]
  rw [Finset.sum_image hinj]

def sg (p q k : ℕ) : ℚ := ∑ u ∈ U p q, ((u : ℚ)⁻¹) ^ k

lemma sg_D0 (q k : ℕ) : D p 0 (sg p q k) :=
  D.sum _ _ fun _ hu => (D.inv (mem_U.mp hu).2).pow0 k

lemma shift_sums {s : ℕ} (a : ℚ) (ha : D p s a) (w : ℕ → ℚ)
    (hw : ∀ u ∈ U p (p ^ s), w u = (u : ℚ) + a ∧ w u ≠ 0 ∧ D p 0 (w u)⁻¹) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (w u)⁻¹ -
      (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (w u)⁻¹ ^ 2 - (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (w u)⁻¹ ^ 3 - (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4)) := by
  have h1 : ∑ u ∈ U p (p ^ s), (w u)⁻¹ -
      (sg p (p ^ s) 1 - a * sg p (p ^ s) 2 + a ^ 2 * sg p (p ^ s) 3 - a ^ 3 * sg p (p ^ s) 4) =
      ∑ u ∈ U p (p ^ s), ((w u)⁻¹ - ((u : ℚ)⁻¹ - a * (u : ℚ)⁻¹ ^ 2 +
        a ^ 2 * (u : ℚ)⁻¹ ^ 3 - a ^ 3 * (u : ℚ)⁻¹ ^ 4)) := by
    unfold sg; simp only [Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, pow_one]
  have h2 : ∑ u ∈ U p (p ^ s), (w u)⁻¹ ^ 2 - (sg p (p ^ s) 2 - 2 * a * sg p (p ^ s) 3) =
      ∑ u ∈ U p (p ^ s), ((w u)⁻¹ ^ 2 - ((u : ℚ)⁻¹ ^ 2 - 2 * a * (u : ℚ)⁻¹ ^ 3)) := by
    unfold sg; simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  have h3 : ∑ u ∈ U p (p ^ s), (w u)⁻¹ ^ 3 - (sg p (p ^ s) 3 - 3 * a * sg p (p ^ s) 4) =
      ∑ u ∈ U p (p ^ s), ((w u)⁻¹ ^ 3 - ((u : ℚ)⁻¹ ^ 3 - 3 * a * (u : ℚ)⁻¹ ^ 4)) := by
    unfold sg; simp only [Finset.mul_sum, Finset.sum_sub_distrib]
  refine ⟨?_, ?_, ?_⟩
  · rw [h1]; refine D.sum _ _ fun u hu => ?_
    obtain ⟨hw1, hw2, hw3⟩ := hw u hu
    have hu0 : (u : ℚ) ≠ 0 := by
      intro h0; apply (mem_U.mp hu).2
      have : u = 0 := by exact_mod_cast h0
      rw [this]; exact dvd_zero p
    exact exp1_D hu0 hw2 hw1 (D.inv (mem_U.mp hu).2) hw3 ha
  · rw [h2]; refine D.sum _ _ fun u hu => ?_
    obtain ⟨hw1, hw2, hw3⟩ := hw u hu
    have hu0 : (u : ℚ) ≠ 0 := by
      intro h0; apply (mem_U.mp hu).2
      have : u = 0 := by exact_mod_cast h0
      rw [this]; exact dvd_zero p
    exact exp2_D hu0 hw2 hw1 (D.inv (mem_U.mp hu).2) (D.nat u) hw3 ha
  · rw [h3]; refine D.sum _ _ fun u hu => ?_
    obtain ⟨hw1, hw2, hw3⟩ := hw u hu
    have hu0 : (u : ℚ) ≠ 0 := by
      intro h0; apply (mem_U.mp hu).2
      have : u = 0 := by exact_mod_cast h0
      rw [this]; exact dvd_zero p
    exact exp3_D hu0 hw2 hw1 (D.inv (mem_U.mp hu).2) (D.nat u) hw3 ha

lemma refl_sums {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2 +
      (p : ℚ) ^ (2 * s) * sg p (p ^ s) 3 + (p : ℚ) ^ (3 * s) * sg p (p ^ s) 4) ∧
    D p (2 * s) (2 * sg p (p ^ s) 3 + 3 * (p : ℚ) ^ s * sg p (p ^ s) 4) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have href : ∀ k, sg p (p ^ s) k = ∑ u ∈ U p (p ^ s), (((p ^ s - u : ℕ) : ℚ)⁻¹) ^ k := by
    intro k; unfold sg; exact sum_U_reflect hpq (fun u => ((u : ℚ)⁻¹) ^ k)
  obtain ⟨h1', _, h3'⟩ := shift_sums (-((p : ℚ) ^ s)) (D.ppow s).neg
    (fun u => (u : ℚ) + -((p : ℚ) ^ s)) (by
      intro u hu
      obtain ⟨hlt, hnd⟩ := mem_U.mp hu
      have hw : ¬ p ∣ p ^ s - u := by
        intro hd
        have heq : (p ^ s - u) + u = p ^ s := Nat.sub_add_cancel (le_of_lt hlt)
        exact hnd ((Nat.dvd_add_right hd).mp (heq.symm ▸ hpq))
      have hneg : (u : ℚ) + -((p : ℚ) ^ s) = -((p ^ s - u : ℕ) : ℚ) := by
        rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
      have hw0 : (u : ℚ) + -((p : ℚ) ^ s) ≠ 0 := by
        rw [hneg]; intro h0
        have : p ^ s - u = 0 := by exact_mod_cast (neg_eq_zero.mp h0)
        omega
      refine ⟨rfl, hw0, ?_⟩
      rw [hneg, inv_neg]; exact (D.inv hw).neg)
  have hsum1 : ∑ u ∈ U p (p ^ s), ((u : ℚ) + -((p : ℚ) ^ s))⁻¹ = -sg p (p ^ s) 1 := by
    rw [href 1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hlt, _⟩ := mem_U.mp hu
    have hneg : (u : ℚ) + -((p : ℚ) ^ s) = -((p ^ s - u : ℕ) : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
    rw [hneg, inv_neg, pow_one]
  have hsum3 : ∑ u ∈ U p (p ^ s), ((u : ℚ) + -((p : ℚ) ^ s))⁻¹ ^ 3 = -sg p (p ^ s) 3 := by
    rw [href 3, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun u hu => ?_
    obtain ⟨hlt, _⟩ := mem_U.mp hu
    have hneg : (u : ℚ) + -((p : ℚ) ^ s) = -((p ^ s - u : ℕ) : ℚ) := by
      rw [Nat.cast_sub (le_of_lt hlt)]; push_cast; ring
    rw [hneg, inv_neg, neg_pow]; ring
  rw [hsum1] at h1'
  rw [hsum3] at h3'
  refine ⟨h1'.neg.congr ?_, h3'.neg.congr (by ring)⟩
  rw [show 2 * s = s * 2 by ring, show 3 * s = s * 3 by ring, pow_mul, pow_mul]; ring

lemma sg2 (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) : D p s (sg p (p ^ s) 2) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hq : Nat.Coprime (p ^ s) 2 :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp2)
  have hdbl : sg p (p ^ s) 2 = ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 := by
    unfold sg; exact (sum_U_double hp.out hp2 hpq hq (fun u => ((u : ℚ)⁻¹) ^ 2)).symm
  have hsum : ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 -
      ∑ u ∈ U p (p ^ s), ((2 * u : ℚ)⁻¹) ^ 2 =
      ∑ u ∈ U p (p ^ s), ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 - ((2 * u : ℚ)⁻¹) ^ 2) := by
    rw [Finset.sum_sub_distrib]
  have hterm : D p s (∑ u ∈ U p (p ^ s),
      ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 - ((2 * u : ℚ)⁻¹) ^ 2)) := by
    refine D.sum _ _ fun u hu => ?_
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hr : 2 * u % p ^ s = 2 * u ∨ 2 * u % p ^ s = 2 * u - p ^ s := by
      rcases lt_or_ge (2 * u) (p ^ s) with h | h
      · left; exact Nat.mod_eq_of_lt h
      · right
        have hlt2 : 2 * u - p ^ s < p ^ s := by omega
        have heq : 2 * u = (2 * u - p ^ s) + p ^ s := by omega
        conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rcases hr with hr | hr
    · rw [hr]; exact (D.zero s).congr (by push_cast; ring)
    · have hu0 : u ≠ 0 := by rintro rfl; exact hnd (dvd_zero p)
      have hge : p ^ s ≤ 2 * u := by
        by_contra! hlt2
        have : 2 * u % p ^ s = 2 * u := Nat.mod_eq_of_lt hlt2
        omega
      have hnd2 : ¬ p ∣ 2 * u := fun hd => by
        rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
        · exact hp2 h1
        · exact hnd h1
      have hndm : ¬ p ∣ 2 * u % p ^ s := by
        rw [hr]; intro hd
        have heq : (2 * u - p ^ s) + p ^ s = 2 * u := Nat.sub_add_cancel hge
        rw [← heq] at hnd2
        exact hnd2 (dvd_add hd hpq)
      have hm0 : ((2 * u % p ^ s : ℕ) : ℚ) ≠ 0 := by
        intro h0; apply hndm
        have : 2 * u % p ^ s = 0 := by exact_mod_cast h0
        rw [this]; exact dvd_zero p
      have h2u0 : (2 * u : ℚ) ≠ 0 := by positivity
      have hd1 : D p 0 ((2 * u : ℚ)⁻¹) := by simpa [Nat.cast_mul] using D.inv (p := p) hnd2
      have hd2 : D p 0 (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) := D.inv hndm
      have hdiff : (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 - ((2 * u : ℚ)⁻¹) ^ 2 =
          (p : ℚ) ^ s * (4 * (u : ℚ) - (p : ℚ) ^ s) *
            ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 * ((2 * u : ℚ)⁻¹) ^ 2) := by
        have hm0' : (2 * (u : ℚ) - (p : ℚ) ^ s) ≠ 0 := by
          simpa [hr, Nat.cast_sub hge] using hm0
        rw [hr, Nat.cast_sub hge]; push_cast; field_simp; ring
      rw [hdiff]
      have hlin : D p 0 (4 * (u : ℚ) - (p : ℚ) ^ s) :=
        ((D.nat 4).mul0 (D.nat u)).sub ((D.ppow s).le (Nat.zero_le _))
      exact ((D.ppow s).mul0 hlin).mul0 ((hd2.pow0 2).mul0 (hd1.pow0 2))
  have hquarter : ∑ u ∈ U p (p ^ s), ((2 * u : ℚ)⁻¹) ^ 2 = ((4 : ℚ)⁻¹) * sg p (p ^ s) 2 := by
    unfold sg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [← hdbl, hquarter] at hsum
  have h34 : D p s (((3 : ℕ) : ℚ) * sg p (p ^ s) 2) := by
    have h4 : D p 0 ((4 : ℚ)) := D.nat 4
    exact (h4.mul0' hterm).congr (by rw [← hsum]; push_cast; ring)
  exact D.ucancel (fun h => by have := Nat.le_of_dvd (by norm_num) h; omega) h34

def Eps (p ε : ℕ) : Prop := (ε = 0 ∧ ¬ p ∣ 15) ∨ (ε = 1 ∧ p = 5)

omit hp in
lemma Eps.le_one {ε : ℕ} (h : Eps p ε) : ε ≤ 1 := by
  rcases h with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> omega

lemma sg4 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s ((p : ℚ) ^ ε * sg p (p ^ s) 4) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hq : Nat.Coprime (p ^ s) 2 :=
    Nat.Coprime.pow_left s ((Nat.Prime.coprime_iff_not_dvd hp.out).mpr hp2)
  have hdbl : sg p (p ^ s) 4 = ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 4 := by
    unfold sg; exact (sum_U_double hp.out hp2 hpq hq (fun u => ((u : ℚ)⁻¹) ^ 4)).symm
  have hsum : ∑ u ∈ U p (p ^ s), (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 4 -
      ∑ u ∈ U p (p ^ s), ((2 * u : ℚ)⁻¹) ^ 4 =
      ∑ u ∈ U p (p ^ s), ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 4 - ((2 * u : ℚ)⁻¹) ^ 4) := by
    rw [Finset.sum_sub_distrib]
  have hterm : D p s (∑ u ∈ U p (p ^ s),
      ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 4 - ((2 * u : ℚ)⁻¹) ^ 4)) := by
    refine D.sum _ _ fun u hu => ?_
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hr : 2 * u % p ^ s = 2 * u ∨ 2 * u % p ^ s = 2 * u - p ^ s := by
      rcases lt_or_ge (2 * u) (p ^ s) with h | h
      · left; exact Nat.mod_eq_of_lt h
      · right
        have hlt2 : 2 * u - p ^ s < p ^ s := by omega
        have heq : 2 * u = (2 * u - p ^ s) + p ^ s := by omega
        conv_lhs => rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
    rcases hr with hr | hr
    · rw [hr]; exact (D.zero s).congr (by push_cast; ring)
    · have hu0 : u ≠ 0 := by rintro rfl; exact hnd (dvd_zero p)
      have hge : p ^ s ≤ 2 * u := by
        by_contra! hlt2
        have : 2 * u % p ^ s = 2 * u := Nat.mod_eq_of_lt hlt2
        omega
      have hnd2 : ¬ p ∣ 2 * u := fun hd => by
        rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
        · exact hp2 h1
        · exact hnd h1
      have hndm : ¬ p ∣ 2 * u % p ^ s := by
        rw [hr]; intro hd
        have heq : (2 * u - p ^ s) + p ^ s = 2 * u := Nat.sub_add_cancel hge
        rw [← heq] at hnd2
        exact hnd2 (dvd_add hd hpq)
      have hm0 : ((2 * u % p ^ s : ℕ) : ℚ) ≠ 0 := by
        intro h0; apply hndm
        have : 2 * u % p ^ s = 0 := by exact_mod_cast h0
        rw [this]; exact dvd_zero p
      have h2u0 : (2 * u : ℚ) ≠ 0 := by positivity
      have hd1 : D p 0 ((2 * u : ℚ)⁻¹) := by simpa [Nat.cast_mul] using D.inv (p := p) hnd2
      have hd2 : D p 0 (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) := D.inv hndm
      have hdiff : (((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 4 - ((2 * u : ℚ)⁻¹) ^ 4 =
          (p : ℚ) ^ s * (4 * (u : ℚ) - (p : ℚ) ^ s) *
            (((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 + ((2 * u : ℚ)⁻¹) ^ 2) *
              ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 * ((2 * u : ℚ)⁻¹) ^ 2)) := by
        have hm0' : (2 * (u : ℚ) - (p : ℚ) ^ s) ≠ 0 := by
          simpa [hr, Nat.cast_sub hge] using hm0
        rw [hr, Nat.cast_sub hge]; push_cast; field_simp; ring
      rw [hdiff]
      have hlin : D p 0 (4 * (u : ℚ) - (p : ℚ) ^ s) :=
        ((D.nat 4).mul0 (D.nat u)).sub ((D.ppow s).le (Nat.zero_le _))
      have hsq : D p 0 (((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 + ((2 * u : ℚ)⁻¹) ^ 2) *
          ((((2 * u % p ^ s : ℕ) : ℚ)⁻¹) ^ 2 * ((2 * u : ℚ)⁻¹) ^ 2)) :=
        ((hd2.pow0 2).add (hd1.pow0 2)).mul0 ((hd2.pow0 2).mul0 (hd1.pow0 2))
      exact ((D.ppow s).mul0 hlin).mul0 hsq
  have h16th : ∑ u ∈ U p (p ^ s), ((2 * u : ℚ)⁻¹) ^ 4 = ((16 : ℚ)⁻¹) * sg p (p ^ s) 4 := by
    unfold sg; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => by ring
  rw [← hdbl, h16th] at hsum
  have h15 : D p s (((15 : ℕ) : ℚ) * sg p (p ^ s) 4) := by
    have h16 : D p 0 ((16 : ℚ)) := D.nat 16
    exact (h16.mul0' hterm).congr (by rw [← hsum]; push_cast; ring)
  rcases hε with ⟨rfl, h15nd⟩ | ⟨rfl, rfl⟩
  · simpa using D.ucancel h15nd h15
  · have h3 : ¬ (5 : ℕ) ∣ 3 := by decide
    have h5d : D 5 s (((3 : ℕ) : ℚ) * ((5 : ℚ) * sg 5 (5 ^ s) 4)) :=
      h15.congr (by push_cast; ring)
    exact (D.ucancel h3 h5d).congr (by push_cast; ring)

lemma sg3 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p s (sg p (p ^ s) 3) ∧ D p (2 * s) ((p : ℚ) ^ ε * sg p (p ^ s) 3) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨_, h3⟩ := refl_sums (p := p) hs
  have h4 := sg4 h5 hε hs
  have hσ4 : D p 0 (sg p (p ^ s) 4) := sg_D0 _ _
  constructor
  · have h6 : D p s (((2 : ℕ) : ℚ) * sg p (p ^ s) 3) := by
      have h7 := (h3.le (by omega : s ≤ 2 * s)).sub (D.three.mul0' ((D.ppow s).mul0 hσ4))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6
  · have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * ((p : ℚ) ^ ε * sg p (p ^ s) 3)) := by
      have h7 := (((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h3).sub
        (D.three.mul0' (((D.ppow s).mul h4).le (by omega : 2 * s ≤ s + s)))
      exact h7.congr (by push_cast; ring)
    exact D.ucancel hp2 h6

lemma sg1 (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) :
    D p (4 * s) ((p : ℚ) ^ ε * (2 * sg p (p ^ s) 1 + (p : ℚ) ^ s * sg p (p ^ s) 2)) := by
  obtain ⟨h1, _⟩ := refl_sums (p := p) hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have h7 := ((((D.ppow (p := p) ε).le (Nat.zero_le _)).mul0' h1).sub
    ((((D.ppow s).pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s))).sub
    ((((D.ppow s).pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))
  exact h7.congr (by rw [show 2 * s = s * 2 by ring, show 3 * s = s * 3 by ring, pow_mul, pow_mul]; ring)

lemma trans_sums {s : ℕ} (hs : 1 ≤ s) (h : ℕ) :
    D p (4 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ -
      (sg p (p ^ s) 1 - ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 2 +
        ((h : ℚ) * (p : ℚ) ^ s) ^ 2 * sg p (p ^ s) 3 -
        ((h : ℚ) * (p : ℚ) ^ s) ^ 3 * sg p (p ^ s) 4)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 -
      (sg p (p ^ s) 2 - 2 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 3)) ∧
    D p (2 * s) (∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 3 -
      (sg p (p ^ s) 3 - 3 * ((h : ℚ) * (p : ℚ) ^ s) * sg p (p ^ s) 4)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  apply shift_sums ((h : ℚ) * (p : ℚ) ^ s) ((D.nat h).mul0' (D.ppow s))
    (fun u => ((h * p ^ s + u : ℕ) : ℚ))
  intro u hu
  obtain ⟨_, hnd⟩ := mem_U.mp hu
  have hw : ¬ p ∣ h * p ^ s + u :=
    fun hd => hnd ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq h)).mp hd)
  refine ⟨by push_cast; ring, ?_, D.inv hw⟩
  intro h0
  have h1 : h * p ^ s + u = 0 := by exact_mod_cast h0
  apply hw; rw [h1]; exact dvd_zero p

lemma hs1_blocks (h5 : 5 ≤ p) {ε : ℕ} (hε : Eps p ε) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (4 * s) ((p : ℚ) ^ ε *
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2)) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have h1 := sg1 h5 hε hs
  obtain ⟨_, h3⟩ := sg3 h5 hε hs
  have h4 := sg4 h5 hε hs
  have hb : sg p (t * p ^ s) 1 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ := by
    unfold sg; rw [sum_U_blocks hpq]; simp only [pow_one]
  rw [hb]; clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨hT, _, _⟩ := trans_sums (p := p) hs t
    have hpe : D p 0 ((p : ℚ) ^ ε) := (D.ppow ε).le (Nat.zero_le _)
    have htq : D p s ((t : ℚ) * (p : ℚ) ^ s) := (D.nat t).mul0' (D.ppow s)
    have h7 := ih.add ((((D.two.mul0' (hpe.mul0' hT)).add h1).add
      (D.two.mul0' (((htq.pow 2).mul h3).le (by omega : 4 * s ≤ s * 2 + 2 * s)))).sub
      (D.two.mul0' (((htq.pow 3).mul h4).le (by omega : 4 * s ≤ s * 3 + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]; push_cast; ring

lemma hs2_blocks (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) :
    D p (2 * s) (sg p (t * p ^ s) 2 - (t : ℚ) * sg p (p ^ s) 2) := by
  have hpq : p ∣ p ^ s := dvd_pow_self p (by omega)
  have hε : Eps p (if p = 5 then 1 else 0) := by
    by_cases h : p = 5
    · right; simp [h]
    · left; refine ⟨by simp [h], ?_⟩
      intro hd
      have h15 : (15 : ℕ) = 3 * 5 := by norm_num
      rw [h15] at hd
      rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1 <;>
        exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)
  obtain ⟨h3, _⟩ := sg3 h5 hε hs
  have hb : sg p (t * p ^ s) 2 =
      ∑ h ∈ Finset.range t, ∑ u ∈ U p (p ^ s), (((h * p ^ s + u : ℕ) : ℚ))⁻¹ ^ 2 := by
    unfold sg; rw [sum_U_blocks hpq]
  rw [hb]; clear hb
  induction t with
  | zero => exact (D.zero _).congr (by simp)
  | succ t ih =>
    obtain ⟨_, hT, _⟩ := trans_sums (p := p) hs t
    have h7 := ih.add (hT.sub (D.two.mul0' (((D.nat t).mul0' ((D.ppow s).mul h3)).le
      (by omega : 2 * s ≤ s + s))))
    refine h7.congr ?_
    rw [Finset.sum_range_succ]; push_cast; ring

lemma exists_eps (h5 : 5 ≤ p) : ∃ ε, Eps p ε := by
  by_cases h : p = 5
  · exact ⟨1, Or.inr ⟨rfl, h⟩⟩
  · refine ⟨0, Or.inl ⟨rfl, ?_⟩⟩
    intro hd
    have h15 : (15 : ℕ) = 3 * 5 := by norm_num
    rw [h15] at hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1 <;>
      exact absurd (Nat.le_of_dvd (by norm_num) h1) (by omega)

lemma S1_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p (2 * s) (sg p (t * p ^ s) 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨ε, hε⟩ := exists_eps (p := p) h5
  have hε1 := hε.le_one
  have h1 := hs1_blocks h5 hε hs t
  have h2 : D p (4 * s - ε)
      (2 * sg p (t * p ^ s) 1 + (p : ℚ) ^ s * (t : ℚ) ^ 2 * sg p (p ^ s) 2) := by
    apply D.cancel (c := ε)
    rw [show 4 * s - ε + ε = 4 * s by omega]
    exact h1
  have h6 : D p (2 * s) (((2 : ℕ) : ℚ) * sg p (t * p ^ s) 1) := by
    have h7 := (h2.le (by omega : 2 * s ≤ 4 * s - ε)).sub
      ((((D.ppow s).mul0 ((D.nat t).pow0 2)).mul (sg2 h5 hs)).le (by omega : 2 * s ≤ s + s))
    exact h7.congr (by push_cast; ring)
  exact D.ucancel hp2 h6

lemma S2_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (t : ℕ) : D p s (sg p (t * p ^ s) 2) := by
  have h := (hs2_blocks h5 hs t).le (by omega : s ≤ 2 * s)
  exact (h.add ((D.nat t).mul0' (sg2 h5 hs))).congr (by ring)

lemma R_D (h5 : 5 ≤ p) {s : ℕ} (hs : 1 ≤ s) (A t : ℕ) :
    D p (3 * s) (R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) - 1) := by
  have hp2 : ¬ p ∣ 2 := Nat.not_dvd_of_pos_of_lt (by norm_num) (by omega)
  obtain ⟨W, hW, hprod⟩ := prod_expand2 hp2 (U p (t * p ^ s)) (fun i => (A : ℚ) * ((i : ℚ)⁻¹))
    ((p : ℚ) ^ s) ((D.ppow s).le (Nat.zero_le _))
    (fun i hi => (D.nat A).mul0 (D.inv (mem_U.mp hi).2))
  have hR : R p ((A : ℚ) * (p : ℚ) ^ s) (t * p ^ s) =
      ∏ i ∈ U p (t * p ^ s), (1 - (p : ℚ) ^ s * ((A : ℚ) * ((i : ℚ)⁻¹))) := by
    unfold R; refine Finset.prod_congr rfl fun i _ => ?_; rw [div_eq_mul_inv]; ring
  have h1 : ∑ i ∈ U p (t * p ^ s), (A : ℚ) * ((i : ℚ)⁻¹) = (A : ℚ) * sg p (t * p ^ s) 1 := by
    unfold sg; rw [Finset.mul_sum]; simp only [pow_one]
  have h2 : ∑ i ∈ U p (t * p ^ s), ((A : ℚ) * ((i : ℚ)⁻¹)) ^ 2 =
      (A : ℚ) ^ 2 * sg p (t * p ^ s) 2 := by
    unfold sg; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [hR, hprod, h1, h2]
  have hS1 := S1_D h5 hs t
  have hS2 := S2_D h5 hs t
  have hi2 : D p 0 ((2 : ℚ)⁻¹) := by simpa using D.inv (p := p) hp2
  have e1 : D p (3 * s) ((p : ℚ) ^ s * ((A : ℚ) * sg p (t * p ^ s) 1)) :=
    ((D.ppow s).mul ((D.nat A).mul0' hS1)).le (by omega)
  have e2 : D p (3 * s) (((p : ℚ) ^ s) ^ 2 *
      (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2)) := by
    have hin : D p s (((A : ℚ) * sg p (t * p ^ s) 1) ^ 2 - (A : ℚ) ^ 2 * sg p (t * p ^ s) 2) :=
      ((((D.nat A).mul0' hS1).pow 2).le (by omega)).sub (((D.nat A).pow0 2).mul0' hS2)
    exact (((D.ppow s).pow 2).mul hin).le (by omega)
  have e3 : D p (3 * s) (((p : ℚ) ^ s) ^ 3 * W) :=
    (((D.ppow s).pow 3).mul0 hW).le (by omega)
  exact ((e1.neg.add (e2.mul0 hi2)).add e3).congr (by ring)

theorem jacobsthal_strong {q : ℕ} (hq : q.Prime) (h5 : 5 ≤ q) (a b r : ℕ) (hr : 1 ≤ r)
    (hb_le : b ≤ a) :
    (q : ℤ) ^ (3 * r + padicValNat q ((a * q ^ (r - 1)).choose (b * q ^ (r - 1)))) ∣
      (Nat.choose (a * q ^ r) (b * q ^ r) : ℤ) -
        (Nat.choose (a * q ^ (r - 1)) (b * q ^ (r - 1)) : ℤ) := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : q ≠ 2 := by omega
  have hc := choose_ratio (p := q) hq2 (a * q ^ (r - 1)) (b * q ^ (r - 1))
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hc ⊢
  have e1 : q * (a * q ^ k) = a * q ^ (k + 1) := by ring
  have e2 : q * (b * q ^ k) = b * q ^ (k + 1) := by ring
  rw [e1, e2] at hc
  have e3 : ((a * q ^ (k + 1) : ℕ) : ℚ) = (a : ℚ) * (q : ℚ) ^ (k + 1) := by push_cast; ring
  rw [e3] at hc
  apply D.dvd (e := 3 * (k + 1) + padicValNat q ((a * q ^ k).choose (b * q ^ k)))
  have hR := R_D (p := q) h5 (by omega : 1 ≤ k + 1) a b
  have hch_pos : (a * q ^ k).choose (b * q ^ k) ≠ 0 :=
    Nat.ne_of_gt (Nat.choose_pos (Nat.mul_le_mul_right _ hb_le))
  have hch_D := D.nat_padicValNat (p := q) hch_pos
  have hmul := (hch_D.mul hR).congr (by
    rw [mul_sub, mul_one, ← hc])
  simpa [add_comm] using hmul

theorem kummer_carry_add (h5 : 5 ≤ p) {i j r : ℕ} (hr : 1 ≤ r)
    (hi : ¬ p ∣ i) (hj : ¬ p ∣ j) (hij : p ^ r ∣ i + j) :
    r ≤ padicValNat p ((6 * i).choose (2 * i)) + padicValNat p ((6 * j).choose (2 * j)) := by
  set B := max (Nat.log p (6 * i)) (Nat.log p (6 * j)) + r + 1
  have hlog_i : Nat.log p (4 * i + 2 * i) < B := by
    rw [show 4 * i + 2 * i = 6 * i by ring]
    have := le_max_left (Nat.log p (6 * i)) (Nat.log p (6 * j))
    omega
  have hlog_j : Nat.log p (4 * j + 2 * j) < B := by
    rw [show 4 * j + 2 * j = 6 * j by ring]
    have := le_max_right (Nat.log p (6 * i)) (Nat.log p (6 * j))
    omega
  have hvi := padicValNat_choose' (p := p) (n := 4 * i) (k := 2 * i) (b := B) hlog_i
  have hvj := padicValNat_choose' (p := p) (n := 4 * j) (k := 2 * j) (b := B) hlog_j
  rw [show 4 * i + 2 * i = 6 * i by ring] at hvi
  rw [show 4 * j + 2 * j = 6 * j by ring] at hvj
  rw [hvi, hvj]
  have hsub : Finset.Ico 1 (r + 1) ⊆
      {t ∈ Finset.Ico 1 B | p ^ t ≤ (2 * i) % p ^ t + (4 * i) % p ^ t} ∪
      {t ∈ Finset.Ico 1 B | p ^ t ≤ (2 * j) % p ^ t + (4 * j) % p ^ t} := by
    intro t ht
    rw [Finset.mem_Ico] at ht
    have htB : t ∈ Finset.Ico 1 B := Finset.mem_Ico.mpr ⟨ht.1, by omega⟩
    have hpt_dvd : p ^ t ∣ i + j := dvd_trans (Nat.pow_dvd_pow p (by omega)) hij
    have hpt_pos : 0 < p ^ t := pow_pos hp.out.pos t
    have hnot_dvd : ∀ c, c = 2 ∨ c = 4 → ∀ x, ¬ p ∣ x → ¬ p ^ t ∣ c * x := by
      intro c hc x hx hd
      have h1 : p ∣ c * x := dvd_trans (dvd_pow_self p (by omega)) hd
      rcases (Nat.Prime.dvd_mul hp.out).mp h1 with h2 | h2
      · rcases hc with rfl | rfl <;> exact absurd (Nat.le_of_dvd (by norm_num) h2) (by omega)
      · exact hx h2
    have hmod_eq : ∀ c, c = 2 ∨ c = 4 → (c * i) % p ^ t + (c * j) % p ^ t = p ^ t := by
      intro c hc
      have hdvd : p ^ t ∣ c * i + c * j := by
        rw [← mul_add]; exact dvd_mul_of_dvd_right hpt_dvd c
      have h1 := Nat.mod_lt (c * i) hpt_pos
      have h2 := Nat.mod_lt (c * j) hpt_pos
      have hne1 : (c * i) % p ^ t ≠ 0 := fun h0 =>
        hnot_dvd c hc i hi (Nat.dvd_of_mod_eq_zero h0)
      have hne2 : (c * j) % p ^ t ≠ 0 := fun h0 =>
        hnot_dvd c hc j hj (Nat.dvd_of_mod_eq_zero h0)
      have hsum_mod : ((c * i) % p ^ t + (c * j) % p ^ t) % p ^ t = 0 := by
        rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
        exact Nat.dvd_iff_mod_eq_zero.mp hdvd
      obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hsum_mod
      rcases q with _ | _ | q
      · exfalso; simp at hq; exact hne1 hq.1
      · simpa using hq
      · nlinarith
    have h2eq := hmod_eq 2 (Or.inl rfl)
    have h4eq := hmod_eq 4 (Or.inr rfl)
    rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    by_cases hcase : p ^ t ≤ (2 * i) % p ^ t + (4 * i) % p ^ t
    · left; exact ⟨htB, hcase⟩
    · right; exact ⟨htB, by omega⟩
  calc r = (Finset.Ico 1 (r + 1)).card := by simp
    _ ≤ ({t ∈ Finset.Ico 1 B | p ^ t ≤ (2 * i) % p ^ t + (4 * i) % p ^ t} ∪
          {t ∈ Finset.Ico 1 B | p ^ t ≤ (2 * j) % p ^ t + (4 * j) % p ^ t}).card :=
        Finset.card_le_card hsub
    _ ≤ _ := Finset.card_union_le _ _

private lemma choose_pow_dvd (h5 : 5 ≤ p) (n' a : ℕ) :
    p ^ padicValNat p ((6 * n').choose (2 * n')) ∣
      (6 * (p ^ a * n')).choose (2 * (p ^ a * n')) := by
  have h1 : p ^ padicValNat p ((6 * n').choose (2 * n')) ∣ (6 * n').choose (2 * n') :=
    pow_padicValNat_dvd
  have hdvd_k : ∀ r : ℕ, ((p : ℤ) ^ padicValNat p ((6 * n').choose (2 * n'))) ∣
      ((6 * (p ^ r * n')).choose (2 * (p ^ r * n')) : ℤ) := by
    intro r
    induction r with
    | zero => simpa using Int.ofNat_dvd.mpr h1
    | succ r ih =>
      have hkaz := jacobsthal_strong hp.out h5 (6 * n') (2 * n') (r + 1) (by omega) (by omega)
      have hle_v : padicValNat p ((6 * n').choose (2 * n')) ≤
          padicValNat p ((6 * (p ^ r * n')).choose (2 * (p ^ r * n'))) :=
        (padicValNat_dvd_iff_le (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp
          (Int.ofNat_dvd.mp ih)
      have heq_idx : (6 * (p ^ r * n')).choose (2 * (p ^ r * n')) =
          (6 * n' * p ^ r).choose (2 * n' * p ^ r) := by congr 1 <;> ring
      have hd1 : (p : ℤ) ^ padicValNat p ((6 * n').choose (2 * n')) ∣
          (p : ℤ) ^ (3 * (r + 1) + padicValNat p ((6 * n' * p ^ r).choose (2 * n' * p ^ r))) :=
        Int.ofNat_dvd.mpr (Nat.pow_dvd_pow p (by rw [← heq_idx]; omega))
      simp only [Nat.add_sub_cancel] at hkaz
      have hsub : ((6 * n' * p ^ (r + 1)).choose (2 * n' * p ^ (r + 1)) : ℤ) -
          ((6 * n' * p ^ r).choose (2 * n' * p ^ r) : ℤ) =
          ((6 * (p ^ (r + 1) * n')).choose (2 * (p ^ (r + 1) * n')) : ℤ) -
          ((6 * (p ^ r * n')).choose (2 * (p ^ r * n')) : ℤ) := by
        congr 2 <;> ring
      rw [hsub] at hkaz
      have hd2 := dvd_trans hd1 hkaz
      have hadd := Int.dvd_add ih hd2
      simpa [sub_eq_add_neg, add_assoc] using hadd
  exact Int.ofNat_dvd.mp (hdvd_k a)

lemma kummer_carry_general {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p)
    {i j s : ℕ} (hi : 0 < i) (hj : 0 < j)
    (hij : p ^ s ∣ i + j) (hjs : padicValNat p j < s) :
    s - padicValNat p j ≤
      padicValNat p ((6 * i).choose (2 * i)) + padicValNat p ((6 * j).choose (2 * j)) := by
  set a := padicValNat p j
  have hpa_j : p ^ a ∣ j := pow_padicValNat_dvd
  have hpa_s : p ^ a ∣ p ^ s := Nat.pow_dvd_pow p hjs.le
  have hpa_i : p ^ a ∣ i := by
    have h1 : p ^ a ∣ i + j := dvd_trans hpa_s hij
    exact (Nat.dvd_add_left hpa_j).mp h1
  obtain ⟨i', hi'⟩ := hpa_i
  obtain ⟨j', hj'⟩ := hpa_j
  have hpi' : ¬ p ∣ i' := by
    intro hpi
    have hpa1_i : p ^ (a + 1) ∣ i := by
      rcases hpi with ⟨w, rfl⟩; refine ⟨w, ?_⟩; rw [hi', pow_succ']; ring
    have hpa1_j : p ^ (a + 1) ∣ j := by
      have h1 : p ^ (a + 1) ∣ i + j := dvd_trans (Nat.pow_dvd_pow p hjs) hij
      exact (Nat.dvd_add_right hpa1_i).mp h1
    have := (padicValNat_dvd_iff_le hj.ne').mp hpa1_j
    omega
  have hpj' : ¬ p ∣ j' := by
    intro hpj
    have hpa1_j : p ^ (a + 1) ∣ j := by
      rcases hpj with ⟨w, rfl⟩; refine ⟨w, ?_⟩; rw [hj', pow_succ']; ring
    have := (padicValNat_dvd_iff_le hj.ne').mp hpa1_j
    omega
  have hsum' : p ^ (s - a) ∣ i' + j' := by
    obtain ⟨w, hw⟩ := hij
    have hpa0 : 0 < p ^ a := pow_pos hp.out.pos a
    have hsp : p ^ s = p ^ a * p ^ (s - a) := by rw [← pow_add, Nat.add_sub_cancel' hjs.le]
    refine ⟨w, ?_⟩
    apply Nat.mul_left_cancel hpa0
    calc p ^ a * (i' + j') = i + j := by rw [mul_add, ← hi', ← hj']
      _ = p ^ s * w := hw
      _ = p ^ a * (p ^ (s - a) * w) := by rw [hsp]; ring
  have hk := kummer_carry_add h5 (by omega : 1 ≤ s - a) hpi' hpj' hsum'
  have hch_i : p ^ padicValNat p ((6 * i').choose (2 * i')) ∣ (6 * i).choose (2 * i) := by
    rw [hi']; exact choose_pow_dvd h5 i' a
  have hch_j : p ^ padicValNat p ((6 * j').choose (2 * j')) ∣ (6 * j).choose (2 * j) := by
    rw [hj']; exact choose_pow_dvd h5 j' a
  have hle_i : padicValNat p ((6 * i').choose (2 * i')) ≤ padicValNat p ((6 * i).choose (2 * i)) :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp hch_i
  have hle_j : padicValNat p ((6 * j').choose (2 * j')) ≤ padicValNat p ((6 * j).choose (2 * j)) :=
    (padicValNat_dvd_iff_le (Nat.ne_of_gt (Nat.choose_pos (by omega)))).mp hch_j
  omega

end Jacobsthal

/-! ### Section 3: Algebraic transformation, Lagrange inversion, and `A G n` identity -/

section Algebra

open PowerSeries Finset

lemma trunc_eq {R : Type*} [CommRing R] (A : R⟦X⟧) (N : ℕ) :
    ∃ Rr : R⟦X⟧, A = (∑ i ∈ range (N + 1), C (coeff i A) * X ^ i) + X ^ (N + 1) * Rr := by
  refine ⟨PowerSeries.mk fun k => coeff (k + (N + 1)) A, ?_⟩
  ext n
  rw [map_add, map_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < N + 1
  · have hzero : coeff n (X ^ (N + 1) * PowerSeries.mk fun k => coeff (k + (N + 1)) A) = 0 :=
      (X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hn
    rw [hzero, add_zero, Finset.sum_eq_single n]
    · simp
    · intro i _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (mem_range.mpr hn)
  · have hge : N + 1 ≤ n := by omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hge
    have hc : coeff (N + 1 + k) (X ^ (N + 1) * PowerSeries.mk fun m => coeff (m + (N + 1)) A) =
        coeff (k + (N + 1)) A := by
      rw [coeff_mul]
      have hsingle : ∀ x ∈ antidiagonal (N + 1 + k),
          x ≠ (N + 1, k) → coeff x.1 (X ^ (N + 1) : R⟦X⟧) *
            coeff x.2 (PowerSeries.mk fun m => coeff (m + (N + 1)) A) = 0 := by
        intro x hx hne
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        rw [coeff_X_pow]
        split_ifs with h1
        · exfalso; apply hne; ext <;> [exact h1; omega]
        · ring
      rw [Finset.sum_eq_single (N + 1, k) (fun x hx hne => hsingle x hx hne) (by
        intro hnot; exfalso; apply hnot
        rw [Finset.HasAntidiagonal.mem_antidiagonal])]
      simp [coeff_X_pow]
    have hsum0 : (∑ i ∈ range (N + 1), if N + 1 + k = i then coeff i A else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [mem_range] at hi
      simp [show N + 1 + k ≠ i by omega]
    rw [hsum0, zero_add, hc, add_comm k (N + 1)]

lemma coeff_X_pow_mul_add {R : Type*} [CommRing R] (k n : ℕ) (f : R⟦X⟧) :
    coeff (k + n) (X ^ k * f) = coeff n f := by
  rw [coeff_mul]
  have hsingle : ∀ x ∈ antidiagonal (k + n),
      x ≠ (k, n) → coeff x.1 (X ^ k : R⟦X⟧) * coeff x.2 f = 0 := by
    intro x hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [coeff_X_pow]
    split_ifs with h1
    · exfalso; apply hne; ext <;> [exact h1; omega]
    · ring
  rw [Finset.sum_eq_single (k, n) (fun x hx hne => hsingle x hx hne) (by
    intro hnot; exfalso; apply hnot
    rw [Finset.HasAntidiagonal.mem_antidiagonal])]
  simp [coeff_X_pow]

lemma coeff_X_pow_mul_eq_zero {R : Type*} [CommRing R] {k n : ℕ} (hn : n < k) (f : R⟦X⟧) :
    coeff n (X ^ k * f) = 0 :=
  (X_pow_dvd_iff.mp (dvd_mul_right _ _)) n hn

lemma coeff_X_pow_mul_sub {R : Type*} [CommRing R] {m k : ℕ} (hm : m ≤ k) (f : R⟦X⟧) :
    coeff k (X ^ m * f) = coeff (k - m) f := by
  conv_lhs => rw [show k = m + (k - m) by omega]
  exact coeff_X_pow_mul_add m (k - m) f

lemma coeff_one_add_X_pow_eq {R : Type*} [CommRing R] (n m : ℕ) :
    coeff m ((1 + X : R⟦X⟧) ^ n) = (n.choose m : R) := by
  rw [add_comm (1 : R⟦X⟧) X, add_pow, map_sum]
  have hterm : ∀ i ∈ range (n + 1),
      coeff m (X ^ i * (1 : R⟦X⟧) ^ (n - i) * ((n.choose i : ℕ) : R⟦X⟧)) =
        if i = m then (n.choose i : R) else 0 := by
    intro i _
    have hnat : ((n.choose i : ℕ) : R⟦X⟧) = C ((n.choose i : ℕ) : R) := by
      rw [← map_natCast (C (R := R))]
    rw [one_pow, mul_one, hnat, mul_comm (X ^ i), coeff_C_mul]
    by_cases him : i = m
    · subst him; rw [if_pos rfl, coeff_X_pow, if_pos rfl, mul_one]
    · rw [if_neg him, coeff_X_pow, if_neg (Ne.symm him), mul_zero]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmn : m ≤ n
  · rw [Finset.sum_eq_single m (fun i _ him => if_neg him) (by
      intro hnot; exfalso; exact hnot (mem_range.mpr (by omega)))]
    simp
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m), Nat.cast_zero]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [if_neg (by omega)]

lemma invOfUnit_unique {R : Type*} [Ring R] (φ ψ : R⟦X⟧) (u : Rˣ)
    (h : constantCoeff φ = u) (hmul : φ * ψ = 1) : ψ = φ.invOfUnit u := by
  calc ψ = 1 * ψ := (one_mul _).symm
    _ = (φ.invOfUnit u * φ) * ψ := by rw [invOfUnit_mul _ _ h]
    _ = φ.invOfUnit u * (φ * ψ) := mul_assoc _ _ _
    _ = φ.invOfUnit u := by rw [hmul, mul_one]

lemma cc_X {R : Type*} [CommRing R] : constantCoeff (X : R⟦X⟧) = 0 :=
  PowerSeries.constantCoeff_X

lemma cc_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (A : R⟦X⟧) :
    constantCoeff (PowerSeries.map f A) = f (constantCoeff A) := by
  rw [← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, coeff_map]

lemma subst_C_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (_ha : HasSubst a) (c : R) :
    subst a (C c) = C c :=
  PowerSeries.subst_C c

lemma subst_add_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) (f g : R⟦X⟧) :
    subst a (f + g) = subst a f + subst a g :=
  PowerSeries.subst_add ha f g

lemma subst_neg_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) (f : R⟦X⟧) :
    subst a (-f) = -subst a f := by
  have hm1 : (-1 : R⟦X⟧) = C (-1 : R) := by rw [map_neg, map_one]
  rw [← neg_one_mul f, PowerSeries.subst_mul ha, hm1, PowerSeries.subst_C]
  change C (-1 : R) * subst a f = -subst a f
  rw [← hm1, neg_one_mul]

lemma subst_sub_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) (f g : R⟦X⟧) :
    subst a (f - g) = subst a f - subst a g := by
  rw [sub_eq_add_neg, PowerSeries.subst_add ha, subst_neg_eq ha, ← sub_eq_add_neg]

lemma subst_mul_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) (f g : R⟦X⟧) :
    subst a (f * g) = subst a f * subst a g :=
  PowerSeries.subst_mul ha f g

lemma subst_pow_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a) (f : R⟦X⟧) (n : ℕ) :
    subst a (f ^ n) = (subst a f) ^ n :=
  PowerSeries.subst_pow ha f n

lemma subst_one_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (_ha : HasSubst a) :
    subst a (1 : R⟦X⟧) = 1 := by
  simpa using PowerSeries.subst_C (a := a) (1 : R)

lemma subst_sum_eq {R ι : Type*} [CommRing R] {a : R⟦X⟧} (ha : HasSubst a)
    (s : Finset ι) (f : ι → R⟦X⟧) :
    subst a (∑ i ∈ s, f i) = ∑ i ∈ s, subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using PowerSeries.subst_C (a := a) (0 : R)
  | insert x s hx ih =>
    rw [Finset.sum_insert hx, Finset.sum_insert hx, PowerSeries.subst_add ha, ih]

lemma subst_ofNat_eq {R : Type*} [CommRing R] {a : R⟦X⟧} (_ha : HasSubst a) (n : ℕ) :
    subst a (n : R⟦X⟧) = n := by
  rw [← map_natCast (C (R := R)), PowerSeries.subst_C]
  simp

lemma subst_X_self {R : Type*} [CommRing R] (f : R⟦X⟧) : subst (X : R⟦X⟧) f = f := by
  have hs : HasSubst (X : R⟦X⟧) := HasSubst.of_constantCoeff_zero cc_X
  ext n
  obtain ⟨Rr, hR⟩ := trunc_eq f n
  have heq : subst (X : R⟦X⟧) f =
      (∑ i ∈ range (n + 1), C (coeff i f) * X ^ i) + X ^ (n + 1) * subst (X : R⟦X⟧) Rr := by
    conv_lhs => rw [hR]
    rw [subst_add_eq hs, subst_sum_eq hs, subst_mul_eq hs, subst_pow_eq hs, subst_X hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_mul_eq hs, subst_C_eq hs, subst_pow_eq hs, subst_X hs]
  rw [heq, map_add, coeff_X_pow_mul_eq_zero (Nat.lt_succ_self n), add_zero]
  conv_rhs => rw [hR, map_add, coeff_X_pow_mul_eq_zero (Nat.lt_succ_self n), add_zero]

lemma subst_neg_X_coeff {R : Type*} [CommRing R] (A : R⟦X⟧) (n : ℕ) :
    coeff n (subst (-X : R⟦X⟧) A) = (-1 : R) ^ n * coeff n A := by
  have h0 : constantCoeff (-X : R⟦X⟧) = 0 := by rw [map_neg, cc_X, neg_zero]
  have hs : HasSubst (-X : R⟦X⟧) := HasSubst.of_constantCoeff_zero h0
  obtain ⟨Rr, hR⟩ := trunc_eq A n
  have heq : subst (-X : R⟦X⟧) A =
      (∑ i ∈ range (n + 1), C (coeff i A) * (-X : R⟦X⟧) ^ i) +
        (-X : R⟦X⟧) ^ (n + 1) * subst (-X : R⟦X⟧) Rr := by
    conv_lhs => rw [hR]
    rw [subst_add_eq hs, subst_sum_eq hs, subst_mul_eq hs, subst_pow_eq hs, subst_X hs]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_mul_eq hs, subst_C_eq hs, subst_pow_eq hs, subst_X hs]
  have hnegX_pow : ∀ k : ℕ, (-X : R⟦X⟧) ^ k = C ((-1 : R) ^ k) * X ^ k := by
    intro k
    rw [neg_eq_neg_one_mul, mul_pow, show (-1 : R⟦X⟧) = C (-1 : R) by rw [map_neg, map_one],
      ← map_pow]
  have hrem : coeff n ((-X : R⟦X⟧) ^ (n + 1) * subst (-X : R⟦X⟧) Rr) = 0 := by
    rw [hnegX_pow, mul_assoc, coeff_C_mul, coeff_X_pow_mul_eq_zero (Nat.lt_succ_self n), mul_zero]
  rw [heq, map_add, hrem, add_zero, map_sum]
  have hterm : ∀ i ∈ range (n + 1),
      coeff n (C (coeff i A) * (-X : R⟦X⟧) ^ i) =
        if i = n then (-1 : R) ^ n * coeff n A else 0 := by
    intro i _
    rw [hnegX_pow i, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_X_pow]
    by_cases hin : i = n
    · subst hin; rw [if_pos rfl, if_pos rfl, mul_one, mul_comm]
    · rw [if_neg hin, if_neg (Ne.symm hin), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single n (fun i _ hne => if_neg hne)
    (fun hnot => absurd (mem_range.mpr (Nat.lt_succ_self n)) hnot)]
  simp

lemma expand_two_injective {R : Type*} [CommRing R] {A B : R⟦X⟧}
    (h : expand 2 (by decide) A = expand 2 (by decide) B) : A = B := by
  ext m
  have hm := congrArg (coeff (2 * m)) h
  rw [coeff_expand, coeff_expand, if_pos (dvd_mul_right 2 m), if_pos (dvd_mul_right 2 m),
    Nat.mul_div_cancel_left m (by decide)] at hm
  exact hm

noncomputable def yDen : ℤ⟦X⟧ := (1 + X : ℤ⟦X⟧) ^ 3

lemma yDen_const : constantCoeff yDen = 1 := by simp [yDen, cc_X]

noncomputable def Zy : ℤ⟦X⟧ := X * yDen.invOfUnit 1

lemma Zy_const : constantCoeff Zy = 0 := by simp [Zy, cc_X]

lemma Zy_coeff_one : coeff 1 Zy = 1 := by
  rw [Zy, show (1 : ℕ) = 1 + 0 by rfl, ← pow_one (X : ℤ⟦X⟧), coeff_X_pow_mul_add]
  simp [constantCoeff_invOfUnit]

noncomputable def ySer : ℤ⟦X⟧ := Zy.substInvOfIsUnit (by rw [Zy_coeff_one]; exact isUnit_one)

lemma ySer_const : constantCoeff ySer = 0 := constantCoeff_substInvOfIsUnit _ _

lemma ySer_hs : HasSubst ySer := HasSubst.of_constantCoeff_zero ySer_const

lemma ySer_eq : ySer = X * (1 + ySer) ^ 3 := by
  have h1 : Zy * yDen = X := by
    rw [Zy, mul_assoc, invOfUnit_mul _ _ yDen_const, mul_one]
  have h2 := congrArg (subst ySer) h1
  have hZy : subst ySer Zy = X := subst_substInvOfIsUnit_right Zy Zy_const _
  rw [subst_mul_eq ySer_hs, hZy, subst_X ySer_hs] at h2
  have hyDen : subst ySer yDen = (1 + ySer) ^ 3 := by
    dsimp only [yDen]
    rw [subst_pow_eq ySer_hs, subst_add_eq ySer_hs, subst_one_eq ySer_hs, subst_X ySer_hs]
  rw [hyDen] at h2
  exact h2.symm

noncomputable def yNeg : ℤ⟦X⟧ := subst (-X : ℤ⟦X⟧) ySer

lemma negX_hs : HasSubst (-X : ℤ⟦X⟧) :=
  HasSubst.of_constantCoeff_zero (by rw [map_neg]; exact neg_eq_zero.mpr PowerSeries.constantCoeff_X)

lemma yNeg_eq : yNeg = (-X : ℤ⟦X⟧) * (1 + yNeg) ^ 3 := by
  have h := congrArg (subst (-X : ℤ⟦X⟧)) ySer_eq
  rw [subst_mul_eq negX_hs, subst_X negX_hs, subst_pow_eq negX_hs, subst_add_eq negX_hs,
    subst_one_eq negX_hs] at h
  exact h

lemma yNeg_const : constantCoeff yNeg = 0 := by
  rw [yNeg_eq]; simp

lemma subst_negX_yNeg : subst (-X : ℤ⟦X⟧) yNeg = ySer := by
  rw [yNeg, subst_comp_subst_apply negX_hs negX_hs]
  have hX : subst (-X : ℤ⟦X⟧) (-X : ℤ⟦X⟧) = X := by
    rw [subst_neg_eq negX_hs, subst_X negX_hs, neg_neg]
  rw [hX]
  exact subst_X_self ySer

noncomputable def Fv : ℤ⟦X⟧ := (1 + ySer) * (1 + yNeg)
noncomputable def Sv : ℤ⟦X⟧ := (1 + ySer) + (1 + yNeg)

lemma subst_negX_Fv : subst (-X : ℤ⟦X⟧) Fv = Fv := by
  dsimp only [Fv]
  rw [subst_mul_eq negX_hs, subst_add_eq negX_hs, subst_add_eq negX_hs,
    subst_one_eq negX_hs, ← yNeg, subst_negX_yNeg, mul_comm]

lemma subst_negX_Sv : subst (-X : ℤ⟦X⟧) Sv = Sv := by
  dsimp only [Sv]
  rw [subst_add_eq negX_hs, subst_add_eq negX_hs, subst_add_eq negX_hs,
    subst_one_eq negX_hs, ← yNeg, subst_negX_yNeg, add_comm]

lemma coeff_odd_zero_of_subst_neg {A : ℤ⟦X⟧} (h : subst (-X : ℤ⟦X⟧) A = A) (m : ℕ) :
    coeff (2 * m + 1) A = 0 := by
  have hc := congrArg (coeff (2 * m + 1)) h
  rw [subst_neg_X_coeff, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hc
  omega

noncomputable def F : ℤ⟦X⟧ := PowerSeries.mk fun m => coeff (2 * m) Fv
noncomputable def S : ℤ⟦X⟧ := PowerSeries.mk fun m => coeff (2 * m) Sv

lemma expand_two_F : expand 2 (by decide) F = Fv := by
  ext n
  rw [coeff_expand]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
    simp [F]
  · rw [if_neg hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact (coeff_odd_zero_of_subst_neg subst_negX_Fv m).symm

lemma expand_two_S : expand 2 (by decide) S = Sv := by
  ext n
  rw [coeff_expand]
  by_cases hn : 2 ∣ n
  · obtain ⟨m, rfl⟩ := hn
    rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
    simp [S]
  · rw [if_neg hn]
    obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
    exact (coeff_odd_zero_of_subst_neg subst_negX_Sv m).symm

lemma F_const : constantCoeff F = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply]
  simp [F, Fv, ySer_const, yNeg_const]

noncomputable def FU : ℤ⟦X⟧ˣ :=
  Units.mk F (F.invOfUnit 1) (mul_invOfUnit F 1 F_const) (invOfUnit_mul F 1 F_const)

@[simp] lemma val_FU : (FU : ℤ⟦X⟧) = F := rfl

lemma XF3_eq : X * F ^ 3 = S - F - 1 := by
  have h1 : (1 + ySer) - 1 = X * (1 + ySer) ^ 3 := by
    rw [add_sub_cancel_left]; exact ySer_eq
  have h2 : (1 + yNeg) - 1 = (-X : ℤ⟦X⟧) * (1 + yNeg) ^ 3 := by
    rw [add_sub_cancel_left]; exact yNeg_eq
  have hFv : X ^ 2 * Fv ^ 3 = Sv - Fv - 1 := by
    dsimp only [Fv, Sv]
    linear_combination (1 + yNeg - 1) * h1 + (X * (1 + ySer) ^ 3) * h2
  apply expand_two_injective
  rw [map_mul, map_pow, expand_X, expand_two_F, map_sub, map_sub, map_one, expand_two_S,
    expand_two_F, hFv]

lemma S_F_rel : S * (S ^ 2 - 3 * F) = F * (S ^ 2 - 2 * F) := by
  have h1 : (1 + ySer) - 1 = X * (1 + ySer) ^ 3 := by
    rw [add_sub_cancel_left]; exact ySer_eq
  have h2 : (1 + yNeg) - 1 = (-X : ℤ⟦X⟧) * (1 + yNeg) ^ 3 := by
    rw [add_sub_cancel_left]; exact yNeg_eq
  have hSv : Sv * (Sv ^ 2 - 3 * Fv) = Fv * (Sv ^ 2 - 2 * Fv) := by
    dsimp only [Fv, Sv]
    linear_combination -((1 + yNeg) ^ 3 * h1 + (1 + ySer) ^ 3 * h2)
  apply expand_two_injective
  simp only [map_mul, map_sub, map_pow, map_ofNat, expand_two_S, expand_two_F, hSv]

noncomputable def xU : ℤ⟦X⟧ := X * F ^ 3

lemma xU_const : constantCoeff xU = 0 := by simp [xU, cc_X]

lemma F_quad_eq : xU * F ^ 2 - (1 - xU - 2 * xU ^ 2) * F + (1 + xU) ^ 3 = 0 := by
  have hS : S = F + 1 + xU := by
    dsimp only [xU]
    linear_combination -XF3_eq
  have hrel := S_F_rel
  rw [hS] at hrel
  linear_combination hrel

noncomputable def ιQ : ℤ →+* ℚ := Int.castRingHom ℚ

noncomputable def ιU : ℤ⟦X⟧ˣ →* ℚ⟦X⟧ˣ :=
  Units.map (PowerSeries.map ιQ).toMonoidHom

lemma val_ιU (u : ℤ⟦X⟧ˣ) : ((ιU u : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.map ιQ (u : ℤ⟦X⟧) := rfl

noncomputable def yq : ℚ⟦X⟧ := PowerSeries.map ιQ ySer
noncomputable def yNegq : ℚ⟦X⟧ := PowerSeries.map ιQ yNeg
noncomputable def Fq : ℚ⟦X⟧ := PowerSeries.map ιQ F
noncomputable def Zq : ℚ⟦X⟧ := PowerSeries.map ιQ Zy

lemma yq_const : constantCoeff yq = 0 := by rw [yq, cc_map, ySer_const, map_zero]

lemma yq_eq : yq = X * (1 + yq) ^ 3 := by
  have h := congrArg (PowerSeries.map ιQ) ySer_eq
  simpa [yq, ιQ] using h

lemma yNegq_eq : yNegq = (-X : ℚ⟦X⟧) * (1 + yNegq) ^ 3 := by
  have h := congrArg (PowerSeries.map ιQ) yNeg_eq
  simpa [yNegq, ιQ] using h

lemma Zq_eq : Zq * (1 + X : ℚ⟦X⟧) ^ 3 = X := by
  have h1 : Zy * yDen = X := by
    rw [Zy, mul_assoc, invOfUnit_mul _ _ yDen_const, mul_one]
  have h2 := congrArg (PowerSeries.map ιQ) h1
  simpa [Zq, yDen, ιQ] using h2

lemma Zq_const : constantCoeff Zq = 0 := by rw [Zq, cc_map, Zy_const, map_zero]

lemma Zq_hs : HasSubst Zq := HasSubst.of_constantCoeff_zero Zq_const

lemma map_subst_of_const_zero {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {a : R⟦X⟧} (ha0 : constantCoeff a = 0) (b : R⟦X⟧) :
    PowerSeries.map f (subst a b) = subst (PowerSeries.map f a) (PowerSeries.map f b) := by
  have ha : HasSubst a := HasSubst.of_constantCoeff_zero ha0
  have ha'0 : constantCoeff (PowerSeries.map f a) = 0 := by rw [cc_map, ha0, map_zero]
  have ha' : HasSubst (PowerSeries.map f a) := HasSubst.of_constantCoeff_zero ha'0
  have hXa : X ∣ a := X_dvd_iff.mpr ha0
  have hXfa : X ∣ PowerSeries.map f a := X_dvd_iff.mpr ha'0
  ext m
  obtain ⟨Rr, hR⟩ := trunc_eq b m
  have hb1 : subst a b =
      (∑ i ∈ range (m + 1), C (coeff i b) * a ^ i) + a ^ (m + 1) * subst a Rr := by
    conv_lhs => rw [hR]
    rw [subst_add_eq ha, subst_sum_eq ha, subst_mul_eq ha, subst_pow_eq ha, subst_X ha]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_mul_eq ha, subst_C_eq ha, subst_pow_eq ha, subst_X ha]
  have hb2 : subst (PowerSeries.map f a) (PowerSeries.map f b) =
      (∑ i ∈ range (m + 1), C (f (coeff i b)) * (PowerSeries.map f a) ^ i) +
        (PowerSeries.map f a) ^ (m + 1) * subst (PowerSeries.map f a) (PowerSeries.map f Rr) := by
    have hR' : PowerSeries.map f b =
        (∑ i ∈ range (m + 1), C (f (coeff i b)) * X ^ i) + X ^ (m + 1) * PowerSeries.map f Rr := by
      have := congrArg (PowerSeries.map f) hR
      simpa [map_add, map_sum, map_mul, map_pow] using this
    conv_lhs => rw [hR']
    rw [subst_add_eq ha', subst_sum_eq ha', subst_mul_eq ha', subst_pow_eq ha', subst_X ha']
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [subst_mul_eq ha', subst_C_eq ha', subst_pow_eq ha', subst_X ha']
  have hd1 : X ^ (m + 1) ∣ a ^ (m + 1) * subst a Rr :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXa _) _
  have hd2 : X ^ (m + 1) ∣ (PowerSeries.map f a) ^ (m + 1) *
      subst (PowerSeries.map f a) (PowerSeries.map f Rr) :=
    dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXfa _) _
  have hc1 := coeff_eq_zero_of_X_pow_dvd hd1 (Nat.lt_succ_self m)
  have hc2 := coeff_eq_zero_of_X_pow_dvd hd2 (Nat.lt_succ_self m)
  rw [coeff_map, hb1, map_add, hc1, add_zero, map_sum, hb2, map_add, hc2, add_zero, map_sum]
  simp only [map_sum, map_mul, coeff_C_mul, ← map_pow, coeff_map]

lemma subst_Zq_yq : subst Zq yq = X := by
  have h1 : subst Zy ySer = X := subst_substInvOfIsUnit_left Zy Zy_const _
  have h2 := congrArg (PowerSeries.map ιQ) h1
  rw [map_subst_of_const_zero ιQ Zy_const ySer] at h2
  simpa [Zq, yq, ιQ] using h2

lemma coeff_yq_pow {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    coeff k (yq ^ j) = ((j : ℚ) / (k : ℚ)) * ((3 * k).choose (k - j) : ℚ) := by
  have hk1 : 1 ≤ k := le_trans hj hjk
  obtain ⟨Rr, hR⟩ := trunc_eq (yq ^ j) k
  have hsub : X ^ j =
      (∑ m ∈ range (k + 1), C (coeff m (yq ^ j)) * Zq ^ m) + Zq ^ (k + 1) * subst Zq Rr := by
    have h := congrArg (subst Zq) hR
    have hL : subst Zq (yq ^ j) = X ^ j := by
      rw [subst_pow_eq Zq_hs, subst_Zq_yq]
    have hRHS : subst Zq
        ((∑ m ∈ range (k + 1), C (coeff m (yq ^ j)) * X ^ m) + X ^ (k + 1) * Rr) =
        (∑ m ∈ range (k + 1), C (coeff m (yq ^ j)) * Zq ^ m) + Zq ^ (k + 1) * subst Zq Rr := by
      rw [subst_add_eq Zq_hs, subst_sum_eq Zq_hs, subst_mul_eq Zq_hs, subst_pow_eq Zq_hs, subst_X Zq_hs]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [subst_mul_eq Zq_hs, subst_C_eq Zq_hs, subst_pow_eq Zq_hs, subst_X Zq_hs]
    rw [hL, hRHS] at h
    exact h
  set U1 := (1 + X : ℚ⟦X⟧).invOfUnit 1
  have hU1 : (1 + X : ℚ⟦X⟧) * U1 = 1 := mul_invOfUnit (1 + X : ℚ⟦X⟧) 1 (by simp [cc_X])
  have hZq_U1 : ∀ m ≤ k, Zq ^ m * (U1 * (1 + X : ℚ⟦X⟧) ^ (3 * k)) =
      if m = k then X ^ k * U1 else X ^ m * (1 + X : ℚ⟦X⟧) ^ (3 * (k - m) - 1) := by
    intro m hm
    have h3k : (1 + X : ℚ⟦X⟧) ^ (3 * k) =
        (1 + X : ℚ⟦X⟧) ^ (3 * m) * (1 + X : ℚ⟦X⟧) ^ (3 * (k - m)) := by
      rw [← pow_add]; congr 1; omega
    have hpow : Zq ^ m * (1 + X : ℚ⟦X⟧) ^ (3 * m) = X ^ m := by
      rw [pow_mul (1 + X : ℚ⟦X⟧) 3 m, ← mul_pow, Zq_eq]
    calc Zq ^ m * (U1 * (1 + X : ℚ⟦X⟧) ^ (3 * k))
        = U1 * ((Zq ^ m * (1 + X : ℚ⟦X⟧) ^ (3 * m)) * (1 + X : ℚ⟦X⟧) ^ (3 * (k - m))) := by
          rw [h3k]; ring
      _ = U1 * (X ^ m * (1 + X : ℚ⟦X⟧) ^ (3 * (k - m))) := by rw [hpow]
      _ = if m = k then X ^ k * U1 else X ^ m * (1 + X : ℚ⟦X⟧) ^ (3 * (k - m) - 1) := by
          by_cases hmk : m = k
          · subst hmk; simp [mul_comm]
          · rw [if_neg hmk]
            have hr : 1 ≤ 3 * (k - m) := by omega
            obtain ⟨t, ht⟩ : ∃ t, 3 * (k - m) = 1 + t := ⟨3 * (k - m) - 1, by omega⟩
            have ht' : 3 * (k - m) - 1 = t := by omega
            rw [ht', ht, pow_add, pow_one]
            calc U1 * (X ^ m * ((1 + X) * (1 + X) ^ t))
                = X ^ m * (((1 + X) * U1) * (1 + X) ^ t) := by ring
              _ = X ^ m * (1 + X) ^ t := by rw [hU1, one_mul]
  set P : ℚ⟦X⟧ := U1 * (1 + X : ℚ⟦X⟧) ^ (3 * k) * (1 - 2 * X : ℚ⟦X⟧)
  have hcoeff_poly : ∀ r : ℕ, 1 ≤ r →
      coeff r ((1 + X : ℚ⟦X⟧) ^ (3 * r - 1) * (1 - 2 * X : ℚ⟦X⟧)) = 0 := by
    intro r hr
    rw [mul_sub, mul_one, map_sub, coeff_one_add_X_pow_eq]
    have h2 : coeff r ((1 + X : ℚ⟦X⟧) ^ (3 * r - 1) * (2 * X : ℚ⟦X⟧)) =
        2 * (((3 * r - 1).choose (r - 1)) : ℚ) := by
      rw [show (1 + X : ℚ⟦X⟧) ^ (3 * r - 1) * (2 * X : ℚ⟦X⟧) =
          C (2 : ℚ) * (X ^ 1 * (1 + X : ℚ⟦X⟧) ^ (3 * r - 1)) by
            simp only [map_ofNat, pow_one]; ring]
      rw [coeff_C_mul, coeff_X_pow_mul_sub hr, coeff_one_add_X_pow_eq]
    rw [h2]
    have hch : (2 * r) * (3 * r - 1).choose r = (2 * r) * (2 * (3 * r - 1).choose (r - 1)) := by
      have h1 := Nat.choose_succ_right_eq (3 * r - 1) (r - 1)
      rw [show r - 1 + 1 = r by omega, show 3 * r - 1 - (r - 1) = 2 * r by omega] at h1
      linarith
    have hr0 : (2 * r : ℚ) ≠ 0 := by positivity
    have hchQ : ((3 * r - 1).choose r : ℚ) = 2 * ((3 * r - 1).choose (r - 1) : ℚ) := by
      have hq : ((2 * r : ℕ) : ℚ) * ((3 * r - 1).choose r : ℚ) =
          ((2 * r : ℕ) : ℚ) * (2 * ((3 * r - 1).choose (r - 1) : ℚ)) := by exact_mod_cast hch
      exact mul_left_cancel₀ (by push_cast; exact hr0) hq
    linarith
  have hRHS_m : ∀ m ∈ range (k + 1), coeff k (C (coeff m (yq ^ j)) * Zq ^ m * P) =
      if m = k then coeff k (yq ^ j) else 0 := by
    intro m hm
    rw [mem_range] at hm
    have hmk' : m ≤ k := by omega
    have hZqm : C (coeff m (yq ^ j)) * Zq ^ m * P =
        C (coeff m (yq ^ j)) * ((Zq ^ m * (U1 * (1 + X : ℚ⟦X⟧) ^ (3 * k))) *
          (1 - 2 * X : ℚ⟦X⟧)) := by
      dsimp only [P]; ring
    rw [hZqm, hZq_U1 m hmk']
    by_cases hmk : m = k
    · subst hmk; rw [if_pos rfl, if_pos rfl]
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_sub (le_refl m), Nat.sub_self]
      have hc0 : coeff 0 (U1 * (1 - 2 * X : ℚ⟦X⟧)) = 1 := by
        rw [coeff_zero_eq_constantCoeff_apply]
        simp [U1, constantCoeff_invOfUnit, cc_X]
      rw [hc0, mul_one]
    · rw [if_neg hmk, if_neg hmk]
      rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul_sub hmk',
        hcoeff_poly (k - m) (by omega), mul_zero]
  have hX_Zq : X ∣ Zq := X_dvd_iff.mpr Zq_const
  have hrem : coeff k (Zq ^ (k + 1) * subst Zq Rr * P) = 0 := by
    have hd : X ^ (k + 1) ∣ Zq ^ (k + 1) * subst Zq Rr * P :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_Zq _) _) _
    exact coeff_eq_zero_of_X_pow_dvd hd (Nat.lt_succ_self k)
  have hmulP := congrArg (fun S => coeff k (S * P)) hsub
  rw [add_mul, Finset.sum_mul, map_add, hrem, add_zero, map_sum,
    Finset.sum_congr rfl hRHS_m,
    Finset.sum_eq_single k (fun m _ hmk => if_neg hmk)
      (fun hnot => absurd (mem_range.mpr (Nat.lt_succ_self k)) hnot),
    if_pos rfl] at hmulP
  rw [← hmulP]
  have hLP : X ^ j * P = X ^ j * ((1 + X : ℚ⟦X⟧) ^ (3 * k - 1) * (1 - 2 * X : ℚ⟦X⟧)) := by
    have h0 := hZq_U1 0 (Nat.zero_le k)
    rw [if_neg (by omega : (0 : ℕ) ≠ k), pow_zero, one_mul, pow_zero, one_mul, Nat.sub_zero] at h0
    calc X ^ j * P = X ^ j * ((U1 * (1 + X) ^ (3 * k)) * (1 - 2 * X)) := by
          dsimp only [P]
      _ = X ^ j * ((1 + X) ^ (3 * k - 1) * (1 - 2 * X)) := by rw [h0]
  rw [hLP, coeff_X_pow_mul_sub hjk]
  by_cases hjk_eq : j = k
  · subst hjk_eq
    have hc0 : coeff 0 ((1 + X : ℚ⟦X⟧) ^ (3 * j - 1) * (1 - 2 * X : ℚ⟦X⟧)) = 1 := by
      rw [coeff_zero_eq_constantCoeff_apply]; simp [cc_X]
    rw [Nat.sub_self, hc0]
    have hj0 : (j : ℚ) ≠ 0 := by positivity
    rw [div_self hj0, one_mul, Nat.choose_zero_right, Nat.cast_one]
  · set r := k - j
    have hr1 : 1 ≤ r := by omega
    rw [mul_sub, mul_one, map_sub, coeff_one_add_X_pow_eq]
    have h2 : coeff r ((1 + X : ℚ⟦X⟧) ^ (3 * k - 1) * (2 * X : ℚ⟦X⟧)) =
        2 * (((3 * k - 1).choose (r - 1)) : ℚ) := by
      rw [show (1 + X : ℚ⟦X⟧) ^ (3 * k - 1) * (2 * X : ℚ⟦X⟧) =
          C (2 : ℚ) * (X ^ 1 * (1 + X : ℚ⟦X⟧) ^ (3 * k - 1)) by
            simp only [map_ofNat, pow_one]; ring]
      rw [coeff_C_mul, coeff_X_pow_mul_sub hr1, coeff_one_add_X_pow_eq]
    rw [h2]
    have hid1 : (3 * k) * (3 * k - 1).choose r = (3 * k - r) * (3 * k).choose r := by
      have h4 := Nat.add_one_mul_choose_eq (3 * k - 1) (3 * k - 1 - r)
      rw [show 3 * k - 1 + 1 = 3 * k by omega, show 3 * k - 1 - r + 1 = 3 * k - r by omega,
        Nat.choose_symm (by omega : r ≤ 3 * k - 1),
        Nat.choose_symm (by omega : r ≤ 3 * k)] at h4
      linarith
    have hid2 : (3 * k) * (3 * k - 1).choose (r - 1) = r * (3 * k).choose r := by
      have h := Nat.add_one_mul_choose_eq (3 * k - 1) (r - 1)
      rw [show 3 * k - 1 + 1 = 3 * k by omega, show r - 1 + 1 = r by omega] at h
      linarith
    have hid1Q : (3 * (k : ℚ)) * ((3 * k - 1).choose r : ℚ) =
        (3 * (k : ℚ) - (r : ℚ)) * ((3 * k).choose r : ℚ) := by
      have := congrArg (Nat.cast (R := ℚ)) hid1
      push_cast [Nat.cast_sub (by omega : r ≤ 3 * k)] at this
      exact this
    have hid2Q : (3 * (k : ℚ)) * ((3 * k - 1).choose (r - 1) : ℚ) =
        (r : ℚ) * ((3 * k).choose r : ℚ) := by
      exact_mod_cast hid2
    have hr_val : (r : ℚ) = (k : ℚ) - (j : ℚ) := by rw [Nat.cast_sub hjk]
    apply mul_left_cancel₀ (show (3 * (k : ℚ)) ≠ 0 by positivity)
    calc (3 * (k : ℚ)) * (((3 * k - 1).choose r : ℚ) - 2 * ((3 * k - 1).choose (r - 1) : ℚ))
        = (3 * (k : ℚ)) * ((3 * k - 1).choose r : ℚ) -
            2 * ((3 * (k : ℚ)) * ((3 * k - 1).choose (r - 1) : ℚ)) := by ring
      _ = (3 * (k : ℚ) - (r : ℚ)) * ((3 * k).choose r : ℚ) -
            2 * ((r : ℚ) * ((3 * k).choose r : ℚ)) := by rw [hid1Q, hid2Q]
      _ = 3 * (j : ℚ) * ((3 * k).choose r : ℚ) := by rw [hr_val]; ring
      _ = (3 * (k : ℚ)) * (((j : ℚ) / (k : ℚ)) * ((3 * k).choose r : ℚ)) := by field_simp

noncomputable def My : ℚ⟦X⟧ := yq * (1 - 2 * yq : ℚ⟦X⟧).invOfUnit 1

lemma My_const : constantCoeff My = 0 := by simp [My, yq_const]

lemma My_coeff {k : ℕ} (hk : 1 ≤ k) :
    coeff k My = ((3 * k - 1).choose (k - 1) : ℚ) := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set U2 := (1 - 2 * yq : ℚ⟦X⟧).invOfUnit 1
  set S_k : ℚ⟦X⟧ := ∑ j ∈ range (k' + 1), (2 : ℚ⟦X⟧) ^ j * yq ^ (j + 1)
  have hgeom : (1 - 2 * yq : ℚ⟦X⟧) * S_k = yq - (2 : ℚ⟦X⟧) ^ (k' + 1) * yq ^ (k' + 1 + 1) := by
    rw [Finset.mul_sum]
    have hterm : ∀ j ∈ range (k' + 1), (1 - 2 * yq : ℚ⟦X⟧) * ((2 : ℚ⟦X⟧) ^ j * yq ^ (j + 1)) =
        (2 : ℚ⟦X⟧) ^ j * yq ^ (j + 1) - (2 : ℚ⟦X⟧) ^ (j + 1) * yq ^ (j + 1 + 1) := by
      intro j _; rw [pow_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl hterm,
      Finset.sum_range_sub' (fun j => (2 : ℚ⟦X⟧) ^ j * yq ^ (j + 1)) (k' + 1)]
    simp
  have hdiff : My - S_k = (2 : ℚ⟦X⟧) ^ (k' + 1) * yq ^ (k' + 1 + 1) * U2 := by
    calc My - S_k = My - 1 * S_k := by rw [one_mul]
      _ = yq * U2 - (U2 * (1 - 2 * yq)) * S_k := by
          rw [My, invOfUnit_mul _ 1 (by simp [yq_const])]
      _ = (yq - (1 - 2 * yq) * S_k) * U2 := by ring
      _ = (2 : ℚ⟦X⟧) ^ (k' + 1) * yq ^ (k' + 1 + 1) * U2 := by rw [hgeom]; ring
  have hXy : X ∣ yq := X_dvd_iff.mpr yq_const
  have hrem : coeff (k' + 1) (My - S_k) = 0 := by
    rw [hdiff]
    have hdvd : X ^ (k' + 1 + 1) ∣ (2 : ℚ⟦X⟧) ^ (k' + 1) * yq ^ (k' + 1 + 1) * U2 :=
      dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hXy (k' + 1 + 1)) _) _
    exact coeff_eq_zero_of_X_pow_dvd hdvd (Nat.lt_succ_self (k' + 1))
  rw [map_sub, sub_eq_zero] at hrem
  rw [hrem, map_sum]
  have hstep : ∀ j ∈ range (k' + 1), coeff (k' + 1) ((2 : ℚ⟦X⟧) ^ j * yq ^ (j + 1)) =
      (2 : ℚ) ^ j * (((j + 1 : ℕ) : ℚ) / ((k' + 1 : ℕ) : ℚ)) *
        ((3 * (k' + 1)).choose (k' + 1 - (j + 1)) : ℚ) := by
    intro j hj
    rw [mem_range] at hj
    have h2 : (2 : ℚ⟦X⟧) ^ j = C ((2 : ℚ) ^ j) := by simp [map_pow, map_ofNat]
    rw [h2, coeff_C_mul, coeff_yq_pow (by omega) (by omega), mul_assoc]
  rw [Finset.sum_congr rfl hstep]
  have hrefl := Finset.sum_range_reflect
    (fun m => (2 : ℚ) ^ (k' - m) * (((k' + 1 - m : ℕ) : ℚ) / ((k' + 1 : ℕ) : ℚ)) *
      ((3 * (k' + 1)).choose m : ℚ)) (k' + 1)
  have hsum_eq : ∑ j ∈ range (k' + 1),
      (2 : ℚ) ^ j * (((j + 1 : ℕ) : ℚ) / ((k' + 1 : ℕ) : ℚ)) *
        ((3 * (k' + 1)).choose (k' + 1 - (j + 1)) : ℚ) =
      ((k' + 1 : ℕ) : ℚ)⁻¹ * ∑ m ∈ range (k' + 1),
        (2 : ℚ) ^ (k' - m) * ((k' + 1 - m : ℕ) : ℚ) * ((3 * (k' + 1)).choose m : ℚ) := by
    have h1 : ∀ j ∈ range (k' + 1),
        (2 : ℚ) ^ j * (((j + 1 : ℕ) : ℚ) / ((k' + 1 : ℕ) : ℚ)) *
          ((3 * (k' + 1)).choose (k' + 1 - (j + 1)) : ℚ) =
        (2 : ℚ) ^ (k' - (k' - j)) *
          (((k' + 1 - (k' - j) : ℕ) : ℚ) / ((k' + 1 : ℕ) : ℚ)) *
          ((3 * (k' + 1)).choose (k' - j) : ℚ) := by
      intro j hj; rw [mem_range] at hj
      rw [show k' - (k' - j) = j by omega, show k' + 1 - (k' - j) = j + 1 by omega,
        show k' + 1 - (j + 1) = k' - j by omega]
    simp only [Nat.add_sub_cancel] at hrefl
    rw [Finset.sum_congr rfl h1, hrefl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    ring
  rw [hsum_eq]
  set f : ℕ → ℚ := fun m =>
    ((k' + 1 : ℕ) : ℚ) * ((3 * (k' + 1) - 1).choose m : ℚ) * (2 : ℚ) ^ (k' - m)
  have htele : ∀ m ∈ range k',
      (2 : ℚ) ^ (k' - (m + 1)) * ((k' + 1 - (m + 1) : ℕ) : ℚ) *
          ((3 * (k' + 1)).choose (m + 1) : ℚ) =
        f (m + 1) - f m := by
    intro m hm
    rw [mem_range] at hm
    have hidA : (m + 1) * (3 * (k' + 1)).choose (m + 1) =
        (3 * (k' + 1)) * (3 * (k' + 1) - 1).choose m := by
      have h := Nat.add_one_mul_choose_eq (3 * (k' + 1) - 1) m
      rw [show 3 * (k' + 1) - 1 + 1 = 3 * (k' + 1) by omega] at h
      linarith
    have hidB : (m + 1) * (3 * (k' + 1) - 1).choose (m + 1) =
        (3 * (k' + 1) - 1 - m) * (3 * (k' + 1) - 1).choose m := by
      have h := Nat.choose_succ_right_eq (3 * (k' + 1) - 1) m
      linarith
    set A : ℚ := ((3 * (k' + 1) - 1).choose m : ℚ)
    set B : ℚ := ((3 * (k' + 1) - 1).choose (m + 1) : ℚ)
    set C3 : ℚ := ((3 * (k' + 1)).choose (m + 1) : ℚ)
    set P2 : ℚ := (2 : ℚ) ^ (k' - (m + 1))
    set km1 : ℚ := ((k' + 1 - (m + 1) : ℕ) : ℚ)
    set m1 : ℚ := ((m + 1 : ℕ) : ℚ)
    have hidAQ : m1 * C3 = 3 * ((k' + 1 : ℕ) : ℚ) * A := by
      dsimp only [m1, C3, A]; exact_mod_cast hidA
    have hidBQ : m1 * B = (3 * ((k' + 1 : ℕ) : ℚ) - 1 - (m : ℚ)) * A := by
      have := congrArg (Nat.cast (R := ℚ)) hidB
      push_cast [Nat.cast_sub (by omega : m ≤ 3 * (k' + 1) - 1),
        Nat.cast_sub (by omega : 1 ≤ 3 * (k' + 1))] at this
      dsimp only [m1, B, A]
      push_cast; linarith
    have hpow2 : (2 : ℚ) ^ (k' - m) = 2 * P2 := by
      dsimp only [P2]; rw [show k' - m = (k' - (m + 1)) + 1 by omega, pow_succ']
    have hkm1 : km1 = ((k' + 1 : ℕ) : ℚ) - m1 := by
      dsimp only [km1, m1]; rw [Nat.cast_sub (by omega)]
    have hm1_val : m1 = (m : ℚ) + 1 := by dsimp only [m1]; push_cast; ring
    have hf_m1 : f (m + 1) = ((k' + 1 : ℕ) : ℚ) * B * P2 := rfl
    have hf_m : f m = ((k' + 1 : ℕ) : ℚ) * A * (2 * P2) := by dsimp only [f]; rw [hpow2]
    have hm1_ne : 3 * m1 ≠ 0 := by dsimp only [m1]; positivity
    apply mul_left_cancel₀ hm1_ne
    rw [hf_m1, hf_m, hkm1]
    have hsub1 : 3 * m1 * (P2 * (((k' + 1 : ℕ) : ℚ) - m1) * C3) =
        3 * P2 * (((k' + 1 : ℕ) : ℚ) - m1) * (3 * ((k' + 1 : ℕ) : ℚ) * A) := by
      rw [← hidAQ]; ring
    have hsub2 : 3 * m1 * (((k' + 1 : ℕ) : ℚ) * B * P2 -
          ((k' + 1 : ℕ) : ℚ) * A * (2 * P2)) =
        3 * ((k' + 1 : ℕ) : ℚ) * P2 * (m1 * B - 2 * m1 * A) := by ring
    rw [hsub1, hsub2, hidBQ, hm1_val]
    ring
  rw [Finset.sum_range_succ', Finset.sum_congr rfl htele, Finset.sum_range_sub f k']
  have hf0 : (2 : ℚ) ^ (k' - 0) * ((k' + 1 - 0 : ℕ) : ℚ) * ((3 * (k' + 1)).choose 0 : ℚ) = f 0 := by
    simp [f]; ring
  rw [hf0]
  have hfk : f k' = ((k' + 1 : ℕ) : ℚ) * ((3 * (k' + 1) - 1).choose k' : ℚ) := by simp [f]
  rw [show f k' - f 0 + f 0 = f k' by ring, hfk]
  have hk0 : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  field_simp

lemma theta_one_add_yq : theta (1 + yq) = My * (1 + yq) := by
  have hyq := congrArg theta yq_eq
  rw [theta_mul, theta_X, show (1 + yq : ℚ⟦X⟧) ^ 3 = (1 + yq : ℚ⟦X⟧) ^ (2 + 1) by rfl,
    theta_pow, theta_add, theta_one, zero_add] at hyq
  have hyq' : theta yq = X * (1 + yq) ^ 3 + X * (3 * (1 + yq) ^ 2 * theta yq) := by
    simpa [show ((2 + 1 : ℕ) : ℚ⟦X⟧) = 3 by push_cast; norm_num] using hyq
  have hmul : (1 + yq : ℚ⟦X⟧) * theta yq = yq * (1 + yq) + 3 * yq * theta yq := by
    calc (1 + yq) * theta yq
        = (1 + yq) * (X * (1 + yq) ^ 3 + X * (3 * (1 + yq) ^ 2 * theta yq)) := by rw [← hyq']
      _ = (X * (1 + yq) ^ 3) * (1 + yq) + 3 * (X * (1 + yq) ^ 3) * theta yq := by ring
      _ = yq * (1 + yq) + 3 * yq * theta yq := by rw [← yq_eq]
  have h12 : (1 - 2 * yq : ℚ⟦X⟧) * theta (1 + yq) = yq * (1 + yq) := by
    rw [theta_add, theta_one, zero_add]
    linear_combination hmul
  have hU : (1 - 2 * yq : ℚ⟦X⟧).invOfUnit 1 * (1 - 2 * yq : ℚ⟦X⟧) = 1 :=
    invOfUnit_mul _ 1 (by simp [yq_const])
  calc theta (1 + yq) = 1 * theta (1 + yq) := (one_mul _).symm
    _ = (1 - 2 * yq : ℚ⟦X⟧).invOfUnit 1 * ((1 - 2 * yq : ℚ⟦X⟧) * theta (1 + yq)) := by
        rw [← mul_assoc, hU]
    _ = (1 - 2 * yq : ℚ⟦X⟧).invOfUnit 1 * (yq * (1 + yq)) := by rw [h12]
    _ = My * (1 + yq) := by rw [My]; ring

noncomputable def L_F : ℚ⟦X⟧ :=
  PowerSeries.mk fun m => if m = 0 then 0 else ((6 * m - 1).choose (2 * m - 1) : ℚ)

@[simp] lemma coeff_L_F (m : ℕ) :
    coeff m L_F = if m = 0 then 0 else ((6 * m - 1).choose (2 * m - 1) : ℚ) := by
  simp [L_F]

lemma HasLD_FU : HasLD (ιU FU) L_F := by
  unfold HasLD
  rw [val_ιU, val_FU]
  set MyNeg : ℚ⟦X⟧ := subst (-X : ℚ⟦X⟧) My
  have hyNegq_sub : yNegq = subst (-X : ℚ⟦X⟧) yq := by
    have hyNeg_def : yNeg = subst (-X : ℤ⟦X⟧) ySer := rfl
    have h := congrArg (PowerSeries.map ιQ) hyNeg_def
    rw [map_subst_of_const_zero ιQ (by simp)] at h
    simpa [yNegq, yq, ιQ] using h
  have hNeg_hs : HasSubst (-X : ℚ⟦X⟧) :=
    HasSubst.of_constantCoeff_zero (by rw [map_neg]; exact neg_eq_zero.mpr PowerSeries.constantCoeff_X)
  have htheta_neg : ∀ A : ℚ⟦X⟧, theta (subst (-X : ℚ⟦X⟧) A) = subst (-X : ℚ⟦X⟧) (theta A) := by
    intro A; ext n
    rw [coeff_theta, subst_neg_X_coeff, subst_neg_X_coeff, coeff_theta]; ring
  have htheta_yNegq : theta (1 + yNegq) = MyNeg * (1 + yNegq) := by
    have h1 : subst (-X : ℚ⟦X⟧) (1 + yq) = 1 + yNegq := by
      rw [subst_add_eq hNeg_hs, subst_one_eq hNeg_hs, ← hyNegq_sub]
    have h2 := congrArg (subst (-X : ℚ⟦X⟧)) theta_one_add_yq
    rw [← htheta_neg (1 + yq), h1, subst_mul_eq hNeg_hs, h1] at h2
    exact h2
  have hFvq : PowerSeries.map ιQ Fv = (1 + yq) * (1 + yNegq) := by
    simp [Fv, yq, yNegq, ιQ]
  have htheta_Fvq : theta (PowerSeries.map ιQ Fv) = (My + MyNeg) * PowerSeries.map ιQ Fv := by
    rw [hFvq, theta_mul, theta_one_add_yq, htheta_yNegq]; ring
  have hMy_symm : subst (-X : ℚ⟦X⟧) (My + MyNeg) = My + MyNeg := by
    have hMy_inv : subst (-X : ℚ⟦X⟧) MyNeg = My := by
      rw [show MyNeg = subst (-X : ℚ⟦X⟧) My from rfl,
        subst_comp_subst_apply hNeg_hs hNeg_hs]
      have hX : subst (-X : ℚ⟦X⟧) (-X : ℚ⟦X⟧) = X := by
        rw [subst_neg_eq hNeg_hs, subst_X hNeg_hs, neg_neg]
      rw [hX]
      exact subst_X_self My
    rw [subst_add_eq hNeg_hs, show subst (-X : ℚ⟦X⟧) My = MyNeg from rfl, hMy_inv, add_comm]
  have hMy_even : My + MyNeg = expand 2 (by decide) (2 * L_F) := by
    ext n
    rw [coeff_expand]
    by_cases hn : 2 ∣ n
    · obtain ⟨m, rfl⟩ := hn
      rw [if_pos (dvd_mul_right 2 m), Nat.mul_div_cancel_left m (by decide)]
      rw [map_add, show (2 : ℚ⟦X⟧) * L_F = C 2 * L_F by simp [map_ofNat], coeff_C_mul]
      have hcNeg : coeff (2 * m) MyNeg = coeff (2 * m) My := by
        rw [show MyNeg = subst (-X : ℚ⟦X⟧) My from rfl, subst_neg_X_coeff]
        simp [pow_mul]
      rw [hcNeg]
      by_cases hm0 : m = 0
      · subst hm0; simp [My, yq_const]
      · have h2m : 1 ≤ 2 * m := by omega
        rw [My_coeff h2m, coeff_L_F, if_neg hm0]
        ring
    · rw [if_neg hn]
      obtain ⟨m, rfl⟩ : ∃ m, n = 2 * m + 1 := ⟨n / 2, by omega⟩
      have hc := congrArg (coeff (2 * m + 1)) hMy_symm
      rw [subst_neg_X_coeff, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one] at hc
      linarith
  have hmap_exp : PowerSeries.map ιQ Fv = expand 2 (by decide) Fq := by
    rw [← expand_two_F]
    ext n
    rw [coeff_map, coeff_expand, coeff_expand]
    split_ifs <;> simp [Fq, coeff_map]
  rw [hmap_exp, theta_expand Fq 2 (by decide), hMy_even, ← map_mul] at htheta_Fvq
  have hcancel : (2 : ℚ⟦X⟧) * expand 2 (by decide) (theta Fq) =
      (2 : ℚ⟦X⟧) * expand 2 (by decide) (L_F * Fq) := by
    calc (2 : ℚ⟦X⟧) * expand 2 (by decide) (theta Fq)
        = expand 2 (by decide) (2 * L_F * Fq) := htheta_Fvq
      _ = expand 2 (by decide) (2 * (L_F * Fq)) := by ring_nf
      _ = (2 : ℚ⟦X⟧) * expand 2 (by decide) (L_F * Fq) := by rw [map_mul, map_ofNat]
  have hinj : expand 2 (by decide) (theta Fq) = expand 2 (by decide) (L_F * Fq) := by
    have hc := congrArg (C (2 : ℚ)⁻¹ * ·) hcancel
    have hc2 : C (2 : ℚ)⁻¹ * (2 : ℚ⟦X⟧) = 1 := by
      rw [show (2 : ℚ⟦X⟧) = C (2 : ℚ) from rfl, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
    simpa only [← mul_assoc, hc2, one_mul] using hc
  exact expand_two_injective hinj

theorem A_eq_coeff_GF_pow (G : ℤ⟦X⟧) (hG : G = 1 + 3 * X * G + X * G ^ 2)
    (n : ℕ) (hn : 1 ≤ n) :
    ((∑ j ∈ range (n + 1), coeff j (G ^ n) : ℤ) : ℚ) =
      -(1 / 2 : ℚ) * coeff n (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) := by
  set T : ℤ⟦X⟧ := X * (1 + X : ℤ⟦X⟧).invOfUnit 1
  have hT_const : constantCoeff T = 0 := by simp [T]
  have hT_hs : HasSubst T := HasSubst.of_constantCoeff_zero hT_const
  have hT_mul : (1 + X : ℤ⟦X⟧) * T = X := by
    calc (1 + X : ℤ⟦X⟧) * T
        = X * ((1 + X : ℤ⟦X⟧) * (1 + X : ℤ⟦X⟧).invOfUnit 1) := by dsimp only [T]; ring
      _ = X := by rw [mul_invOfUnit (1 + X : ℤ⟦X⟧) 1 (by simp), mul_one]
  set H : ℤ⟦X⟧ := (1 + X : ℤ⟦X⟧) * subst T G
  have hA_H : ∑ j ∈ range (n + 1), coeff j (G ^ n) = coeff n (H ^ n) := by
    obtain ⟨Rr, hR⟩ := trunc_eq (G ^ n) n
    have hsub := congrArg (fun S => (1 + X : ℤ⟦X⟧) ^ n * subst T S) hR
    have hL : (1 + X : ℤ⟦X⟧) ^ n * subst T (G ^ n) = H ^ n := by
      rw [subst_pow_eq hT_hs, ← mul_pow]
    have hRHS : (1 + X : ℤ⟦X⟧) ^ n * subst T
        ((∑ j ∈ range (n + 1), C (coeff j (G ^ n)) * X ^ j) + X ^ (n + 1) * Rr) =
        (∑ j ∈ range (n + 1), C (coeff j (G ^ n)) * (X ^ j * (1 + X : ℤ⟦X⟧) ^ (n - j))) +
          (1 + X : ℤ⟦X⟧) ^ n * (T ^ (n + 1) * subst T Rr) := by
      rw [subst_add_eq hT_hs, subst_sum_eq hT_hs, subst_mul_eq hT_hs, subst_pow_eq hT_hs,
        subst_X hT_hs, mul_add, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [mem_range] at hj
      rw [subst_mul_eq hT_hs, subst_C_eq hT_hs, subst_pow_eq hT_hs, subst_X hT_hs]
      have h1X : (1 + X : ℤ⟦X⟧) ^ n = (1 + X : ℤ⟦X⟧) ^ j * (1 + X : ℤ⟦X⟧) ^ (n - j) := by
        rw [← pow_add]; congr 1; omega
      calc (1 + X : ℤ⟦X⟧) ^ n * (C (coeff j (G ^ n)) * T ^ j)
          = C (coeff j (G ^ n)) * (((1 + X : ℤ⟦X⟧) ^ j * T ^ j) * (1 + X : ℤ⟦X⟧) ^ (n - j)) := by
            rw [h1X]; ring
        _ = C (coeff j (G ^ n)) * (X ^ j * (1 + X : ℤ⟦X⟧) ^ (n - j)) := by
            rw [← mul_pow, hT_mul]
    rw [hL, hRHS] at hsub
    have hXT : X ∣ T := X_dvd_iff.mpr hT_const
    have hrem : coeff n ((1 + X : ℤ⟦X⟧) ^ n * (T ^ (n + 1) * subst T Rr)) = 0 :=
      coeff_eq_zero_of_X_pow_dvd
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hXT (n + 1)) _) _)
        (Nat.lt_succ_self n)
    rw [hsub, map_add, hrem, add_zero, map_sum]
    symm
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    rw [coeff_C_mul, coeff_X_pow_mul_sub (by omega : j ≤ n), coeff_one_add_X_pow_eq,
      Nat.choose_self, Nat.cast_one, mul_one]
  have hH_const : constantCoeff H = 1 := by
    have hG0 : constantCoeff G = 1 := by
      have hc := congrArg constantCoeff hG
      simpa using hc
    obtain ⟨Rr, hR⟩ := trunc_eq G 0
    have hsG : constantCoeff (subst T G) = 1 := by
      have hs := congrArg (subst T) hR
      rw [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
        subst_add_eq hT_hs, subst_C_eq hT_hs, subst_mul_eq hT_hs, subst_X hT_hs] at hs
      have := congrArg constantCoeff hs
      simpa [hT_const, coeff_zero_eq_constantCoeff_apply, hG0] using this
    simp [H, hsG]
  have hH_eq : X * H ^ 2 - (1 - X - 2 * X ^ 2) * H + (1 + X : ℤ⟦X⟧) ^ 3 = 0 := by
    have hs := congrArg (subst T) hG
    rw [subst_add_eq hT_hs, subst_add_eq hT_hs, subst_one_eq hT_hs,
      subst_mul_eq hT_hs, subst_mul_eq hT_hs, subst_X hT_hs,
      subst_mul_eq hT_hs, subst_pow_eq hT_hs, subst_X hT_hs,
      show (3 : ℤ⟦X⟧) = ((3 : ℕ) : ℤ⟦X⟧) from rfl, subst_ofNat_eq hT_hs] at hs
    have hmul := congrArg ((1 + X : ℤ⟦X⟧) ^ 3 * ·) hs
    have heq : (1 + X : ℤ⟦X⟧) ^ 3 * subst T G = (1 + X : ℤ⟦X⟧) ^ 2 * H := by
      dsimp only [H]; ring
    have heq2 : (1 + X : ℤ⟦X⟧) ^ 3 * (3 * T * subst T G) = 3 * X * (1 + X : ℤ⟦X⟧) * H := by
      calc (1 + X : ℤ⟦X⟧) ^ 3 * (3 * T * subst T G)
          = 3 * ((1 + X : ℤ⟦X⟧) * T) * (1 + X : ℤ⟦X⟧) * ((1 + X : ℤ⟦X⟧) * subst T G) := by ring
        _ = 3 * X * (1 + X : ℤ⟦X⟧) * H := by rw [hT_mul]
    have heq3 : (1 + X : ℤ⟦X⟧) ^ 3 * (T * subst T G ^ 2) = X * H ^ 2 := by
      calc (1 + X : ℤ⟦X⟧) ^ 3 * (T * subst T G ^ 2)
          = ((1 + X : ℤ⟦X⟧) * T) * ((1 + X : ℤ⟦X⟧) * subst T G) ^ 2 := by ring
        _ = X * H ^ 2 := by rw [hT_mul]
    rw [heq, mul_add, mul_add, mul_one] at hmul
    rw [show (1 + X : ℤ⟦X⟧) ^ 3 * (((3 : ℕ) : ℤ⟦X⟧) * T * subst T G) =
        3 * X * (1 + X : ℤ⟦X⟧) * H by push_cast; exact heq2, heq3] at hmul
    linear_combination -hmul
  have hxU_hs : HasSubst xU := HasSubst.of_constantCoeff_zero xU_const
  have hH_subst_xU : subst xU H = F := by
    have hzero : subst xU (0 : ℤ⟦X⟧) = 0 := by
      rw [← map_zero (C (R := ℤ)), subst_C_eq hxU_hs, map_zero]
    have hsub := congrArg (subst xU) hH_eq
    simp only [subst_add_eq hxU_hs, subst_sub_eq hxU_hs, subst_mul_eq hxU_hs, subst_pow_eq hxU_hs,
      subst_one_eq hxU_hs, subst_X hxU_hs, hzero] at hsub
    have hsub2 : subst xU (2 : ℤ⟦X⟧) = 2 := by
      have h2 : (2 : ℤ⟦X⟧) = ((2 : ℕ) : ℤ⟦X⟧) := rfl
      rw [h2, subst_ofNat_eq hxU_hs]
    rw [hsub2] at hsub
    set Hx := subst xU H
    have hHx_const : constantCoeff Hx = 1 := by
      obtain ⟨Rr, hR⟩ := trunc_eq H 0
      have hs := congrArg (subst xU) hR
      rw [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, pow_one,
        subst_add_eq hxU_hs, subst_C_eq hxU_hs, subst_mul_eq hxU_hs X Rr, subst_X hxU_hs] at hs
      have := congrArg constantCoeff hs
      simpa [Hx, xU_const, coeff_zero_eq_constantCoeff_apply, hH_const] using this
    have hdiff_eq : ((1 - xU - 2 * xU ^ 2) - xU * (Hx + F)) * (Hx - F) = 0 := by
      push_cast at hsub
      linear_combination -hsub + F_quad_eq
    set M := (1 - xU - 2 * xU ^ 2) - xU * (Hx + F)
    have hM0 : constantCoeff M = 1 := by simp [M, xU_const]
    have hfin := congrArg (M.invOfUnit 1 * ·) hdiff_eq
    rw [← mul_assoc, invOfUnit_mul M 1 hM0, one_mul, mul_zero] at hfin
    exact sub_eq_zero.mp hfin
  set Hq : ℚ⟦X⟧ := PowerSeries.map ιQ H
  set xUq : ℚ⟦X⟧ := PowerSeries.map ιQ xU
  have hxUq_const : constantCoeff xUq = 0 := by dsimp only [xUq]; rw [cc_map, xU_const, map_zero]
  have hxUq_hs : HasSubst xUq := HasSubst.of_constantCoeff_zero hxUq_const
  have hxUq_eq : xUq = X * (((ιU FU : ℚ⟦X⟧ˣ) ^ 3 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    simp [xUq, xU, val_ιU, val_FU]
  have hHq_sub : subst xUq Hq = Fq := by
    have h := congrArg (PowerSeries.map ιQ) hH_subst_xU
    rw [map_subst_of_const_zero ιQ xU_const H] at h
    simpa [Hq, xUq, Fq, ιQ] using h
  obtain ⟨Rr, hR⟩ := trunc_eq (Hq ^ n) n
  have hsHq := congrArg (subst xUq) hR
  have hsL : subst xUq (Hq ^ n) = Fq ^ n := by
    rw [subst_pow_eq hxUq_hs, hHq_sub]
  have hsR : subst xUq
      ((∑ k ∈ range (n + 1), C (coeff k (Hq ^ n)) * X ^ k) + X ^ (n + 1) * Rr) =
      (∑ k ∈ range (n + 1), C (coeff k (Hq ^ n)) * xUq ^ k) + xUq ^ (n + 1) * subst xUq Rr := by
    rw [subst_add_eq hxUq_hs, subst_sum_eq hxUq_hs, subst_mul_eq hxUq_hs, subst_pow_eq hxUq_hs,
      subst_X hxUq_hs]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [subst_mul_eq hxUq_hs, subst_C_eq hxUq_hs, subst_pow_eq hxUq_hs, subst_X hxUq_hs]
  rw [hsL, hsR] at hsHq
  set GF : ℚ⟦X⟧ˣ := (ιU FU)⁻¹
  have hGF_LD : HasLD GF (-L_F) := HasLD_FU.inv
  set Mult : ℚ⟦X⟧ := ((GF ^ (3 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F)
  have hprod := congrArg (fun S => coeff n (S * Mult)) hsHq
  have hxUq_GF : ∀ k ≤ n, xUq ^ k * ((GF ^ (3 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      X ^ k * ((GF ^ (3 * (n - k)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    intro k hk
    have hGF_FU : (((ιU FU : ℚ⟦X⟧ˣ) ^ (3 * k) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        ((GF ^ (3 * k) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
      rw [← Units.val_mul, show (ιU FU) ^ (3 * k) * GF ^ (3 * k) = 1 by
        dsimp only [GF]; rw [← mul_pow, mul_inv_cancel, one_pow]]
      simp
    have hpow : (GF ^ (3 * n) : ℚ⟦X⟧ˣ) = GF ^ (3 * k) * GF ^ (3 * (n - k)) := by
      rw [← pow_add]; congr 1; omega
    have h3k_comm : (((ιU FU : ℚ⟦X⟧ˣ) ^ 3 : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) ^ k =
        (((ιU FU : ℚ⟦X⟧ˣ) ^ (3 * k) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul]
    rw [hxUq_eq, mul_pow, h3k_comm, hpow, Units.val_mul, mul_assoc,
      ← mul_assoc (((ιU FU : ℚ⟦X⟧ˣ) ^ (3 * k) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧), hGF_FU, one_mul]
  have hrem : coeff n (xUq ^ (n + 1) * subst xUq Rr * Mult) = 0 := by
    have hX_xUq : X ∣ xUq := X_dvd_iff.mpr hxUq_const
    exact coeff_eq_zero_of_X_pow_dvd
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hX_xUq (n + 1)) _) _)
      (Nat.lt_succ_self n)
  have hterm : ∀ k ∈ range (n + 1),
      coeff n (C (coeff k (Hq ^ n)) * xUq ^ k * Mult) =
        if k = n then coeff n (Hq ^ n) else 0 := by
    intro k hk
    rw [mem_range] at hk
    have hkn : k ≤ n := by omega
    have hrewrite : C (coeff k (Hq ^ n)) * xUq ^ k * Mult =
        C (coeff k (Hq ^ n)) * ((xUq ^ k * ((GF ^ (3 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) * (1 + 3 * L_F)) := by
      dsimp only [Mult]; ring
    rw [hrewrite, hxUq_GF k hkn, mul_assoc, coeff_C_mul, coeff_X_pow_mul_sub hkn]
    by_cases hkn_eq : k = n
    · subst hkn_eq
      rw [if_pos rfl, Nat.sub_self, pow_zero, Units.val_one, one_mul,
        show coeff 0 (1 + 3 * L_F) = 1 by
          rw [map_add, coeff_zero_eq_constantCoeff_apply, map_one,
            show (3 : ℚ⟦X⟧) * L_F = C (3 : ℚ) * L_F from rfl,
            coeff_C_mul, coeff_L_F, if_pos rfl, mul_zero, add_zero],
        mul_one]
    · rw [if_neg hkn_eq]
      set r := n - k
      have hr : 1 ≤ r := by omega
      have hrLD : HasLD (GF ^ (3 * r)) (((3 * r : ℕ) : ℚ⟦X⟧) * (-L_F)) := hGF_LD.pow (3 * r)
      have hrel : (r : ℚ⟦X⟧) * (((GF ^ (3 * r) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F)) =
          (r : ℚ⟦X⟧) * ((GF ^ (3 * r) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) -
            theta ((GF ^ (3 * r) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
        unfold HasLD at hrLD
        rw [hrLD]; push_cast; ring
      have hc := congrArg (coeff r) hrel
      rw [← map_natCast (C (R := ℚ)), coeff_C_mul, map_sub, coeff_C_mul, coeff_theta, sub_self] at hc
      have hr0 : (r : ℚ) ≠ 0 := by positivity
      have hc0 : coeff r (((GF ^ (3 * r) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F)) = 0 :=
        mul_left_cancel₀ hr0 (by simpa using hc)
      rw [hc0, mul_zero]
  rw [add_mul, Finset.sum_mul, map_add, hrem, add_zero, map_sum,
    Finset.sum_congr rfl hterm,
    Finset.sum_eq_single n (fun k _ hkn => if_neg hkn)
      (fun hnot => absurd (mem_range.mpr (Nat.lt_succ_self n)) hnot),
    if_pos rfl] at hprod
  have hLHS_pow : Fq ^ n * ((GF ^ (3 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    have hFq : Fq = ((ιU FU : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by simp [Fq, val_ιU, val_FU]
    have hGF_FU : (((ιU FU : ℚ⟦X⟧ˣ) ^ n : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
        ((GF ^ n : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
      rw [← Units.val_mul, show (ιU FU) ^ n * GF ^ n = 1 by
        dsimp only [GF]; rw [← mul_pow, mul_inv_cancel, one_pow]]
      simp
    have h3n : (GF ^ (3 * n) : ℚ⟦X⟧ˣ) = GF ^ n * GF ^ (2 * n) := by
      rw [← pow_add]; congr 1; omega
    rw [hFq, ← Units.val_pow_eq_pow_val, h3n, Units.val_mul, ← mul_assoc, hGF_FU, one_mul]
  have hLHS_LD : HasLD (GF ^ (2 * n)) (((2 * n : ℕ) : ℚ⟦X⟧) * (-L_F)) := hGF_LD.pow (2 * n)
  have hLHS_rel : ((2 * n : ℕ) : ℚ⟦X⟧) * (((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F)) =
      ((2 * n : ℕ) : ℚ⟦X⟧) * ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) -
        3 * theta ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    unfold HasLD at hLHS_LD
    rw [hLHS_LD]; push_cast; ring
  have hLHS_c := congrArg (coeff n) hLHS_rel
  rw [← map_natCast (C (R := ℚ)), coeff_C_mul, map_sub, coeff_C_mul,
    show (3 : ℚ⟦X⟧) = C (3 : ℚ) from rfl, coeff_C_mul, coeff_theta] at hLHS_c
  rw [show C (3 : ℚ) = (3 : ℚ⟦X⟧) from rfl] at hLHS_c
  have hLHS_mul : Fq ^ n * Mult = (Fq ^ n * ((GF ^ (3 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) * (1 + 3 * L_F) := by
    dsimp only [Mult]; ring
  rw [hLHS_mul, hLHS_pow] at hprod
  have hLHS_val : coeff n (((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F)) =
      -(1 / 2 : ℚ) * coeff n ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    have hn0 : (n : ℚ) ≠ 0 := by positivity
    apply mul_left_cancel₀ (show (2 * (n : ℚ)) ≠ 0 by positivity)
    calc (2 * (n : ℚ)) * coeff n (((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (1 + 3 * L_F))
        = ((2 * n : ℕ) : ℚ) * coeff n ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) -
            3 * ((n : ℚ) * coeff n ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) := by
          simpa using hLHS_c
      _ = (2 * (n : ℚ)) * (-(1 / 2 : ℚ) * coeff n ((GF ^ (2 * n) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) := by
          push_cast; ring
  have hH_A : ((∑ j ∈ range (n + 1), coeff j (G ^ n) : ℤ) : ℚ) = coeff n (Hq ^ n) := by
    rw [hA_H]; dsimp only [Hq]; rw [← map_pow, coeff_map]; rfl
  rw [hH_A, ← hprod, hLHS_val]

end Algebra

/-! ### Section 4: p-adic supercongruence for `F^(-2pM)` vs `F^(-2M)` -/

section Supercong

open PowerSeries Finset

lemma padicValNat_add_eq_min {p : ℕ} [hp : Fact p.Prime] {a b : ℕ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hlt : padicValNat p a < padicValNat p b) :
    padicValNat p (a + b) = padicValNat p a := by
  have h1 : p ^ padicValNat p a ∣ a + b :=
    dvd_add pow_padicValNat_dvd (dvd_trans (Nat.pow_dvd_pow p hlt.le) pow_padicValNat_dvd)
  have h2 : ¬ p ^ (padicValNat p a + 1) ∣ a + b := by
    intro hd
    have hpb : p ^ (padicValNat p a + 1) ∣ b :=
      dvd_trans (Nat.pow_dvd_pow p hlt) pow_padicValNat_dvd
    have hpa : p ^ (padicValNat p a + 1) ∣ a := (Nat.dvd_add_left hpb).mp hd
    have := (padicValNat_dvd_iff_le ha).mp hpa
    omega
  have hge := (padicValNat_dvd_iff_le (by omega : a + b ≠ 0)).mp h1
  by_contra hne
  have hgt : padicValNat p a + 1 ≤ padicValNat p (a + b) := by omega
  exact h2 (dvd_trans (Nat.pow_dvd_pow p hgt) pow_padicValNat_dvd)

lemma padicValNat_sub_eq_min {p : ℕ} [hp : Fact p.Prime] {M m : ℕ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hmM : m < M) (hlt : padicValNat p m < padicValNat p M) :
    padicValNat p (M - m) = padicValNat p m := by
  have h1 : p ^ padicValNat p m ∣ M - m := by
    have hpm : p ^ padicValNat p m ∣ m := pow_padicValNat_dvd
    have hpM : p ^ padicValNat p m ∣ M := dvd_trans (Nat.pow_dvd_pow p hlt.le) pow_padicValNat_dvd
    exact Nat.dvd_sub hpM hpm
  have h2 : ¬ p ^ (padicValNat p m + 1) ∣ M - m := by
    intro hd
    have hpM : p ^ (padicValNat p m + 1) ∣ M :=
      dvd_trans (Nat.pow_dvd_pow p hlt) pow_padicValNat_dvd
    have heq : (M - m) + m = M := Nat.sub_add_cancel hmM.le
    have hpm : p ^ (padicValNat p m + 1) ∣ m :=
      (Nat.dvd_add_right hd).mp (heq.symm ▸ hpM)
    have := (padicValNat_dvd_iff_le hm).mp hpm
    omega
  have hge := (padicValNat_dvd_iff_le (by omega : M - m ≠ 0)).mp h1
  by_contra hne
  have hgt : padicValNat p m + 1 ≤ padicValNat p (M - m) := by omega
  exact h2 (dvd_trans (Nat.pow_dvd_pow p hgt) pow_padicValNat_dvd)

lemma padicValNat_sub_eq_of_lt {p : ℕ} [hp : Fact p.Prime] {M m : ℕ}
    (hM : M ≠ 0) (hm : m ≠ 0) (hmM : m < M) (hlt : padicValNat p M < padicValNat p m) :
    padicValNat p (M - m) = padicValNat p M := by
  have h1 : p ^ padicValNat p M ∣ M - m := by
    have hpM : p ^ padicValNat p M ∣ M := pow_padicValNat_dvd
    have hpm : p ^ padicValNat p M ∣ m := dvd_trans (Nat.pow_dvd_pow p hlt.le) pow_padicValNat_dvd
    exact Nat.dvd_sub hpM hpm
  have h2 : ¬ p ^ (padicValNat p M + 1) ∣ M - m := by
    intro hd
    have hpm : p ^ (padicValNat p M + 1) ∣ m :=
      dvd_trans (Nat.pow_dvd_pow p hlt) pow_padicValNat_dvd
    have heq : (M - m) + m = M := Nat.sub_add_cancel hmM.le
    have hpM : p ^ (padicValNat p M + 1) ∣ M := by
      have hsum : p ^ (padicValNat p M + 1) ∣ (M - m) + m := dvd_add hd hpm
      rwa [heq] at hsum
    have := (padicValNat_dvd_iff_le hM).mp hpM
    omega
  have hge := (padicValNat_dvd_iff_le (by omega : M - m ≠ 0)).mp h1
  by_contra hne
  have hgt : padicValNat p M + 1 ≤ padicValNat p (M - m) := by omega
  exact h2 (dvd_trans (Nat.pow_dvd_pow p hgt) pow_padicValNat_dvd)

lemma coeff_L_F_mul_three {m : ℕ} (hm : 1 ≤ m) :
    3 * coeff m L_F = ((6 * m).choose (2 * m) : ℚ) := by
  rw [coeff_L_F, if_neg (by omega)]
  have hid : (6 * m) * (6 * m - 1).choose (2 * m - 1) =
      (6 * m).choose (2 * m) * (2 * m) := by
    have h := Nat.add_one_mul_choose_eq (6 * m - 1) (2 * m - 1)
    rw [show 6 * m - 1 + 1 = 6 * m by omega, show 2 * m - 1 + 1 = 2 * m by omega] at h
    exact h
  have hidQ : (6 * (m : ℚ)) * ((6 * m - 1).choose (2 * m - 1) : ℚ) =
      ((6 * m).choose (2 * m) : ℚ) * (2 * (m : ℚ)) := by
    exact_mod_cast hid
  apply mul_left_cancel₀ (show (2 * (m : ℚ)) ≠ 0 by positivity)
  linarith

lemma padicNorm_coeff_L_F {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) (m : ℕ) :
    padicNorm p (coeff m L_F) =
      if m = 0 then 0 else padicNorm p (p : ℚ) ^ padicValNat p ((6 * m).choose (2 * m)) := by
  by_cases hm : m = 0
  · subst hm; simp [coeff_L_F]
  · rw [if_neg hm]
    have hm1 : 1 ≤ m := by omega
    have h3 : padicNorm p (3 * coeff m L_F) = padicNorm p (((6 * m).choose (2 * m) : ℕ) : ℚ) := by
      rw [coeff_L_F_mul_three hm1]
    rw [padicNorm.mul, padicNorm_three p h5, one_mul] at h3
    rw [h3, padicNorm_nat_eq p _ (Nat.ne_of_gt (Nat.choose_pos (by omega)))]

lemma padicNorm_GF_pow (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    PI p (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ n : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) := by
  have h1 : (((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.map ιQ ((FU⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    rw [← map_inv, val_ιU]
  rw [Units.val_pow_eq_pow_val, h1]
  exact PI_pow p (PI_map_int p _) n

lemma constantCoeff_GF_pow (n : ℕ) :
    constantCoeff (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ n : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) = 1 := by
  have h1 : (((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = PowerSeries.map ιQ ((FU⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) := by
    rw [← map_inv, val_ιU]
  have hFU0 : constantCoeff ((FU⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
    have hmul : (FU : ℤ⟦X⟧) * ((FU⁻¹ : ℤ⟦X⟧ˣ) : ℤ⟦X⟧) = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hc := congrArg constantCoeff hmul
    rw [map_mul, val_FU, F_const, one_mul, map_one] at hc
    exact hc
  rw [Units.val_pow_eq_pow_val, map_pow, h1, cc_map, hFU0, map_one, one_pow]

noncomputable def Vof (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => if n = 0 ∨ p ∣ n then 0 else coeff n L_F / (n : ℚ)

noncomputable def WR (p : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n =>
    if n ≠ 0 ∧ p ∣ n then (coeff n L_F - coeff (n / p) L_F) / (n : ℚ) else 0

noncomputable def Zp (p : ℕ) : ℚ⟦X⟧ := Vof p + WR p

lemma coeff_Vof (p n : ℕ) :
    coeff n (Vof p) = if n = 0 ∨ p ∣ n then 0 else coeff n L_F / (n : ℚ) := by
  simp [Vof]

lemma coeff_WR (p n : ℕ) :
    coeff n (WR p) = if n ≠ 0 ∧ p ∣ n then (coeff n L_F - coeff (n / p) L_F) / (n : ℚ) else 0 := by
  simp [WR]

lemma X_dvd_Vof (p : ℕ) : X ∣ Vof p := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_Vof]
  simp

lemma X_dvd_WR (p : ℕ) : X ∣ WR p := by
  rw [X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, coeff_WR]
  simp

lemma X_dvd_Zp (p : ℕ) : X ∣ Zp p := by
  rw [Zp]; exact dvd_add (X_dvd_Vof p) (X_dvd_WR p)

lemma theta_Zp (p : ℕ) (hp0 : p ≠ 0) :
    theta (Zp p) = L_F - expand p hp0 L_F := by
  ext n
  rw [Zp, theta_add, map_add, coeff_theta, coeff_theta, coeff_Vof, coeff_WR, map_sub, coeff_expand]
  by_cases hn0 : n = 0
  · subst hn0; simp [coeff_L_F]
  · by_cases hpn : p ∣ n
    · rw [if_pos (Or.inr hpn), if_pos ⟨hn0, hpn⟩, if_pos hpn, mul_zero, zero_add]
      have hnQ : (n : ℚ) ≠ 0 := by positivity
      field_simp
    · rw [if_neg (not_or.mpr ⟨hn0, hpn⟩), if_neg (fun h => hpn h.2), if_neg hpn]
      simp only [mul_zero, add_zero, sub_zero]
      have hnQ : (n : ℚ) ≠ 0 := by positivity
      field_simp

lemma norm_coeff_Vof_le (p : ℕ) [hp : Fact p.Prime] (n : ℕ) :
    padicNorm p (coeff n (Vof p)) ≤ 1 := by
  rw [coeff_Vof]
  split_ifs with h
  · simp
  · push Not at h
    have hn0 : n ≠ 0 := h.1
    have hnd : ¬ p ∣ n := h.2
    rw [padicNorm.div, (padicNorm.nat_eq_one_iff n).mpr hnd, div_one, coeff_L_F]
    split_ifs
    · simp
    · exact padicNorm.of_nat _

lemma norm_coeff_WR_exact {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    padicNorm p (coeff (p * j) (WR p)) ≤
      padicNorm p (p : ℚ) ^ (2 * (padicValNat p j + 1) + padicValNat p ((6 * j).choose (2 * j))) := by
  have hp0 : p ≠ 0 := hp.out.ne_zero
  have hj0 : j ≠ 0 := by omega
  have hpj0 : p * j ≠ 0 := Nat.mul_ne_zero hp0 hj0
  rw [coeff_WR, if_pos ⟨hpj0, dvd_mul_right p j⟩, Nat.mul_div_cancel_left j hp.out.pos]
  set v := padicValNat p j
  have hpa : p ^ v ∣ j := pow_padicValNat_dvd
  obtain ⟨j', hj'⟩ := hpa
  have eA : 6 * (p * j) = 6 * j' * p ^ (v + 1) := by rw [hj']; ring
  have eB : 2 * (p * j) = 2 * j' * p ^ (v + 1) := by rw [hj']; ring
  have eC : 6 * j = 6 * j' * p ^ v := by rw [hj']; ring
  have eD : 2 * j = 2 * j' * p ^ v := by rw [hj']; ring
  have hkaz := jacobsthal_strong hp.out h5 (6 * j') (2 * j') (v + 1) (by omega) (by omega)
  simp only [Nat.add_sub_cancel] at hkaz
  rw [← eA, ← eB, ← eC, ← eD] at hkaz
  have hdvd_diff : padicNorm p (coeff (p * j) L_F - coeff j L_F) ≤
      padicNorm p (p : ℚ) ^ (3 * (v + 1) + padicValNat p ((6 * j).choose (2 * j))) := by
    have h3 : 3 * (coeff (p * j) L_F - coeff j L_F) =
        ((((6 * (p * j)).choose (2 * (p * j)) : ℤ) - ((6 * j).choose (2 * j) : ℤ) : ℤ) : ℚ) := by
      rw [mul_sub, coeff_L_F_mul_three (by omega), coeff_L_F_mul_three hj]
      push_cast; ring
    have hnorm3 : padicNorm p (3 * (coeff (p * j) L_F - coeff j L_F)) =
        padicNorm p (coeff (p * j) L_F - coeff j L_F) := by
      rw [padicNorm.mul, padicNorm_three p h5, one_mul]
    rw [← hnorm3, h3]
    exact padicNorm_int_le_of_dvd p hkaz
  have hpv : padicValNat p (p * j) = v + 1 := by
    rw [padicValNat.mul hp0 hj0, padicValNat.self hp.out.one_lt, add_comm]
  rw [div_eq_mul_inv, padicNorm.mul, padicNorm_inv_nat_eq p hpj0, hpv]
  have hle := mul_le_mul_of_nonneg_right hdvd_diff (zpow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (-((v + 1 : ℕ) : ℤ)))
  refine hle.trans_eq ?_
  have hppos : padicNorm p (p : ℚ) ≠ 0 := (padicNorm_p_pos p).ne'
  rw [← zpow_natCast (padicNorm p (p : ℚ)), ← zpow_natCast (padicNorm p (p : ℚ)),
    ← zpow_add₀ hppos]
  congr 1
  omega

lemma PI_WR {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) : PI p (WR p) := by
  intro n
  by_cases hn : n ≠ 0 ∧ p ∣ n
  · obtain ⟨j, rfl⟩ := hn.2
    have hj : 1 ≤ j := Nat.pos_of_ne_zero (by rintro rfl; simp at hn)
    exact (norm_coeff_WR_exact h5 hj).trans (pow_le_one₀ (padicNorm.nonneg _) (padicNorm_p_le_one p))
  · rw [coeff_WR, if_neg hn, padicNorm.zero]; exact zero_le_one

lemma PI_Zp {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) : PI p (Zp p) :=
  PI_add p (norm_coeff_Vof_le p) (PI_WR h5)

noncomputable def L2 (p M i : ℕ) : ℕ :=
  if i = 0 ∨ M ≤ i then 0
  else if padicValNat p M ≤ padicValNat p i then 0
  else max (padicValNat p M - padicValNat p i)
    (2 * (padicValNat p M - padicValNat p i) -
      padicValNat p ((6 * (M - i)).choose (2 * (M - i))))

lemma L2_step_bound {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {M i m : ℕ}
    (hi1 : 1 ≤ i) (hiM : i < M) (his : padicValNat p i < padicValNat p M) (hm : m < i) :
    L2 p M i ≤ (padicValNat p M - padicValNat p i) +
      padicValNat p ((6 * (i - m)).choose (2 * (i - m))) + L2 p M m := by
  set s := padicValNat p M
  set a := padicValNat p i
  set k' := i - m
  have hk' : 0 < k' := by omega
  have hMi : 0 < M - i := by omega
  have hM0 : M ≠ 0 := by omega
  have hi0 : i ≠ 0 := by omega
  have hL2i : L2 p M i = max (s - a)
      (2 * (s - a) - padicValNat p ((6 * (M - i)).choose (2 * (M - i)))) := by
    unfold L2; rw [if_neg (by omega), if_neg (by omega)]
  rw [hL2i]
  refine max_le (by omega) ?_
  by_cases hm0 : m = 0
  · subst hm0
    have hk'i : k' = i := by dsimp only [k']; omega
    rw [hk'i]
    have hkc := kummer_carry_general (p := p) h5 hMi hi1
      (by rw [Nat.sub_add_cancel hiM.le]; exact pow_padicValNat_dvd) his
    omega
  · by_cases hms : s ≤ padicValNat p m
    · have hvk : padicValNat p k' = a := by
        dsimp only [k']
        exact padicValNat_sub_eq_of_lt (p := p) hi0 hm0 hm (by omega)
      have hsum_dvd : p ^ s ∣ (M - i) + k' := by
        have h1 : (M - i) + k' = M - m := by omega
        rw [h1]
        have hpM : p ^ s ∣ M := pow_padicValNat_dvd
        have hpm : p ^ s ∣ m := dvd_trans (Nat.pow_dvd_pow p hms) pow_padicValNat_dvd
        exact Nat.dvd_sub hpM hpm
      have hkc := kummer_carry_general (p := p) h5 hMi hk' hsum_dvd (by rw [hvk]; exact his)
      rw [hvk] at hkc
      omega
    · have hbm_lt : padicValNat p m < s := by omega
      have hL2m : L2 p M m = max (s - padicValNat p m)
          (2 * (s - padicValNat p m) - padicValNat p ((6 * (M - m)).choose (2 * (M - m)))) := by
        unfold L2; rw [if_neg (by omega), if_neg (by omega)]
      have hL2m_ge : s - padicValNat p m ≤ L2 p M m := by
        rw [hL2m]; exact le_max_left _ _
      by_cases hba : padicValNat p m ≤ a
      · omega
      · have hab : a < padicValNat p m := by omega
        have hvk : padicValNat p k' = a := by
          dsimp only [k']
          exact padicValNat_sub_eq_of_lt (p := p) hi0 hm0 hm hab
        have hsum_dvd : p ^ padicValNat p m ∣ (M - i) + k' := by
          have h1 : (M - i) + k' = M - m := by omega
          rw [h1]
          have hpM : p ^ padicValNat p m ∣ M :=
            dvd_trans (Nat.pow_dvd_pow p hbm_lt.le) pow_padicValNat_dvd
          exact Nat.dvd_sub hpM pow_padicValNat_dvd
        have hkc := kummer_carry_general (p := p) h5 hMi hk' hsum_dvd (by rw [hvk]; exact hab)
        rw [hvk] at hkc
        omega

lemma norm_coeff_GF_pow_le {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {M : ℕ} (hM : 1 ≤ M) :
    ∀ i : ℕ, padicNorm p (coeff i (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))) ≤
      padicNorm p (p : ℚ) ^ L2 p M i := by
  set GF : ℚ⟦X⟧ˣ := (ιU FU)⁻¹
  have hGF_LD : HasLD GF (-L_F) := HasLD_FU.inv
  have hpow_LD : HasLD (GF ^ (2 * M)) (((2 * M : ℕ) : ℚ⟦X⟧) * (-L_F)) := hGF_LD.pow (2 * M)
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi_triv : i = 0 ∨ M ≤ i ∨ padicValNat p M ≤ padicValNat p i
    · have hL : L2 p M i = 0 := by
        unfold L2
        rcases hi_triv with h | h | h
        · rw [if_pos (Or.inl h)]
        · rw [if_pos (Or.inr h)]
        · split_ifs <;> simp
      rw [hL, pow_zero]
      exact padicNorm_GF_pow p (2 * M) i
    · push Not at hi_triv
      obtain ⟨hi0, hiM, his⟩ := hi_triv
      have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
      have hc := congrArg (coeff i) hpow_LD
      rw [coeff_theta, ← map_natCast (C (R := ℚ)), show (-L_F) = -1 * L_F by ring,
        show C ((2 * M : ℕ) : ℚ) * (-1 * L_F) * ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
          C (-(2 * (M : ℚ))) * (L_F * ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) by
            push_cast; simp only [map_neg, map_mul, map_ofNat]; ring,
        coeff_C_mul, coeff_mul] at hc
      have hiQ : (i : ℚ) ≠ 0 := by positivity
      have hsum_eq : coeff i ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
          ∑ x ∈ antidiagonal i,
            (-(2 * (M : ℚ)) / (i : ℚ)) * (coeff x.1 L_F * coeff x.2 ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) := by
        rw [← Finset.mul_sum]
        apply mul_left_cancel₀ hiQ
        rw [hc]
        field_simp
      rw [hsum_eq]
      refine padicNorm.sum_le' (fun x hx => ?_) (pow_nonneg (padicNorm.nonneg _) _)
      rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
      by_cases hx1 : x.1 = 0
      · rw [hx1, coeff_L_F, if_pos rfl, zero_mul, mul_zero, padicNorm.zero]
        exact pow_nonneg (padicNorm.nonneg _) _
      · have hx1_pos : 1 ≤ x.1 := Nat.pos_of_ne_zero hx1
        have hx2_lt : x.2 < i := by omega
        have hx1_eq : x.1 = i - x.2 := by omega
        have hnorm_M : padicNorm p (-(2 * (M : ℚ)) / (i : ℚ)) =
            padicNorm p (p : ℚ) ^ (padicValNat p M - padicValNat p i) := by
          rw [div_eq_mul_inv, padicNorm.mul, padicNorm.neg, padicNorm.mul, padicNorm_two p h5,
            one_mul, padicNorm_nat_eq p M (by omega), padicNorm_inv_nat_eq p hi0]
          have hppos : padicNorm p (p : ℚ) ≠ 0 := (padicNorm_p_pos p).ne'
          rw [← zpow_natCast (padicNorm p (p : ℚ)), ← zpow_add₀ hppos,
            ← zpow_natCast (padicNorm p (p : ℚ))]
          congr 1; omega
        have hnorm_L := padicNorm_coeff_L_F (p := p) h5 x.1
        rw [if_neg hx1, hx1_eq] at hnorm_L
        have hnorm_ih := ih x.2 hx2_lt
        rw [hx1_eq, padicNorm.mul, padicNorm.mul, hnorm_M, hnorm_L, ← mul_assoc]
        have hle := mul_le_mul_of_nonneg_left hnorm_ih
          (mul_nonneg (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (padicValNat p M - padicValNat p i))
            (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (padicValNat p ((6 * (i - x.2)).choose (2 * (i - x.2))))))
        refine hle.trans ?_
        rw [← pow_add, ← pow_add]
        exact pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p)
          (L2_step_bound h5 hi1 hiM his hx2_lt)

lemma norm_coeff_Vof_sq {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {j : ℕ} (_hj : 1 ≤ j) :
    padicNorm p (coeff (p * j) (Vof p ^ 2)) ≤ padicNorm p (p : ℚ) ^ (padicValNat p j + 1) := by
  rw [sq, coeff_mul]
  refine padicNorm.sum_le' (fun x hx => ?_) (pow_nonneg (padicNorm.nonneg _) _)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases ha : x.1 = 0 ∨ p ∣ x.1
  · rw [coeff_Vof, if_pos ha, zero_mul, padicNorm.zero]
    exact pow_nonneg (padicNorm.nonneg _) _
  · by_cases hb : x.2 = 0 ∨ p ∣ x.2
    · rw [coeff_Vof p x.2, if_pos hb, mul_zero, padicNorm.zero]
      exact pow_nonneg (padicNorm.nonneg _) _
    · push Not at ha hb
      have hkc := kummer_carry_add (p := p) h5 (by omega : 1 ≤ padicValNat p j + 1) ha.2 hb.2
        (by rw [hx, mul_comm p j, pow_add, pow_one]; exact mul_dvd_mul_right pow_padicValNat_dvd p)
      have ha_norm : padicNorm p (coeff x.1 (Vof p)) =
          padicNorm p (p : ℚ) ^ padicValNat p ((6 * x.1).choose (2 * x.1)) := by
        rw [coeff_Vof, if_neg (not_or.mpr ha), div_eq_mul_inv, padicNorm.mul,
          padicNorm_inv_nat_eq p ha.1, padicValNat.eq_zero_of_not_dvd ha.2,
          Nat.cast_zero, neg_zero, zpow_zero, mul_one,
          padicNorm_coeff_L_F h5, if_neg ha.1]
      have hb_norm : padicNorm p (coeff x.2 (Vof p)) =
          padicNorm p (p : ℚ) ^ padicValNat p ((6 * x.2).choose (2 * x.2)) := by
        rw [coeff_Vof, if_neg (not_or.mpr hb), div_eq_mul_inv, padicNorm.mul,
          padicNorm_inv_nat_eq p hb.1, padicValNat.eq_zero_of_not_dvd hb.2,
          Nat.cast_zero, neg_zero, zpow_zero, mul_one,
          padicNorm_coeff_L_F h5, if_neg hb.1]
      rw [padicNorm.mul, ha_norm, hb_norm, ← pow_add]
      exact pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p) hkc

lemma coeff_Vof_mul_WR {p : ℕ} (j : ℕ) :
    coeff (p * j) (Vof p * WR p) = 0 := by
  rw [coeff_mul]
  refine Finset.sum_eq_zero fun x hx => ?_
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases ha : x.1 = 0 ∨ p ∣ x.1
  · rw [coeff_Vof, if_pos ha, zero_mul]
  · by_cases hb : x.2 ≠ 0 ∧ p ∣ x.2
    · exfalso; apply ha; right
      have hsum : p ∣ x.1 + x.2 := by rw [hx]; exact dvd_mul_right p j
      exact (Nat.dvd_add_left hb.2).mp hsum
    · rw [coeff_WR, if_neg hb, mul_zero]

lemma norm_coeff_WR_sq {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {j : ℕ} (_hj : 1 ≤ j) :
    padicNorm p (coeff (p * j) (WR p ^ 2)) ≤ padicNorm p (p : ℚ) ^ (padicValNat p j + 1) := by
  have hp0 : 0 < p := hp.out.pos
  rw [sq, coeff_mul]
  refine padicNorm.sum_le' (fun x hx => ?_) (pow_nonneg (padicNorm.nonneg _) _)
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
  by_cases ha : x.1 ≠ 0 ∧ p ∣ x.1
  · by_cases hb : x.2 ≠ 0 ∧ p ∣ x.2
    · obtain ⟨a', ha'⟩ := ha.2
      obtain ⟨b', hb'⟩ := hb.2
      have ha'1 : 1 ≤ a' := Nat.pos_of_ne_zero (by rintro rfl; simp [ha'] at ha)
      have hb'1 : 1 ≤ b' := Nat.pos_of_ne_zero (by rintro rfl; simp [hb'] at hb)
      have hj_eq : a' + b' = j :=
        Nat.mul_left_cancel hp0 (by rw [mul_add, ← ha', ← hb']; exact hx)
      have hna := norm_coeff_WR_exact h5 ha'1
      have hnb := norm_coeff_WR_exact h5 hb'1
      rw [← ha'] at hna; rw [← hb'] at hnb
      have hle := mul_le_mul hna hnb (padicNorm.nonneg _) (pow_nonneg (padicNorm.nonneg _) _)
      rw [← padicNorm.mul, ← pow_add] at hle
      refine hle.trans (pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p) ?_)
      set va := padicValNat p a'
      set vb := padicValNat p b'
      set vj := padicValNat p j
      by_cases hvis : vj ≤ va
      · omega
      · by_cases hvjb : vj ≤ vb
        · omega
        · by_cases hvab : va < vb
          · have hlt : vj < vj := by
              have := padicValNat_add_eq_min (by omega : a' ≠ 0) (by omega : b' ≠ 0) hvab
              rw [hj_eq] at this; omega
            omega
          · by_cases hvba : vb < va
            · have hlt : vj < vj := by
                have := padicValNat_add_eq_min (by omega : b' ≠ 0) (by omega : a' ≠ 0) hvba
                rw [add_comm, hj_eq] at this; omega
              omega
            · have hkc := kummer_carry_general (p := p) h5 hb'1 ha'1
                (by rw [add_comm, hj_eq]; exact pow_padicValNat_dvd) (by omega)
              omega
    · rw [coeff_WR p x.2, if_neg hb, mul_zero, padicNorm.zero]
      exact pow_nonneg (padicNorm.nonneg _) _
  · rw [coeff_WR p x.1, if_neg ha, zero_mul, padicNorm.zero]
    exact pow_nonneg (padicNorm.nonneg _) _

lemma norm_coeff_Zp_sq {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {j : ℕ} (hj : 1 ≤ j) :
    padicNorm p (coeff (p * j) (Zp p ^ 2)) ≤ padicNorm p (p : ℚ) ^ (padicValNat p j + 1) := by
  have hsq : Zp p ^ 2 = Vof p ^ 2 + 2 * (Vof p * WR p) + WR p ^ 2 := by rw [Zp]; ring
  rw [hsq, map_add, map_add, show (2 : ℚ⟦X⟧) * (Vof p * WR p) = C 2 * (Vof p * WR p) from rfl,
    coeff_C_mul, coeff_Vof_mul_WR, mul_zero, add_zero]
  exact padicNorm.nonarchimedean.trans (max_le (norm_coeff_Vof_sq h5 hj) (norm_coeff_WR_sq h5 hj))

theorem supercong_coeff_GF {p : ℕ} [hp : Fact p.Prime] (h5 : 5 ≤ p) {M : ℕ} (hM : 1 ≤ M) :
    padicNorm p (coeff (p * M) (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ (2 * (p * M)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)) -
        coeff M (((((ιU FU)⁻¹ : ℚ⟦X⟧ˣ) ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧))) ≤
      padicNorm p (p : ℚ) ^ (3 * (padicValNat p M + 1)) := by
  set hp0 : p ≠ 0 := hp.out.ne_zero
  set s := padicValNat p M
  set GF : ℚ⟦X⟧ˣ := (ιU FU)⁻¹
  set E_u : ℚ⟦X⟧ˣ := GF ^ (2 * (p * M)) * (exU p hp0 GF)⁻¹ ^ (2 * M)
  set c : ℚ := -2 * (p : ℚ) * (M : ℚ)
  have hEu_LD : HasLD E_u (C c * theta (Zp p)) := by
    have h1 := HasLD_FU.inv.pow (2 * (p * M))
    have h2 := ((HasLD_FU.inv.expand p hp0).inv).pow (2 * M)
    refine (h1.mul h2).congr ?_
    rw [theta_Zp p hp0]
    push_cast
    dsimp only [c]
    simp only [map_neg, map_mul, map_natCast, map_ofNat]
    ring
  have hEu_const : constantCoeff (E_u : ℚ⟦X⟧) = 1 := by
    have hGF0 := constantCoeff_GF_pow (2 * (p * M))
    have hex0 : constantCoeff (((exU p hp0 GF)⁻¹ ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
      have hmul : (((exU p hp0 GF) ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) *
          (((exU p hp0 GF)⁻¹ ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
        rw [← Units.val_mul, ← mul_pow, mul_inv_cancel, one_pow, Units.val_one]
      have hc := congrArg constantCoeff hmul
      have hx : constantCoeff (((exU p hp0 GF) ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) = 1 := by
        rw [Units.val_pow_eq_pow_val, map_pow, val_exU, ← coeff_zero_eq_constantCoeff_apply,
          coeff_expand, if_pos (dvd_zero p), Nat.zero_div, coeff_zero_eq_constantCoeff_apply]
        have := constantCoeff_GF_pow 1
        simp only [pow_one] at this
        rw [this, one_pow]
      rw [map_mul, hx, one_mul, map_one] at hc
      exact hc
    rw [Units.val_mul, map_mul, hGF0, hex0, mul_one]
  have hdvd := X_pow_dvd_sub_expTrunc E_u (p * M) (X_dvd_Zp p) hEu_LD hEu_const
  have hGF_eq : ((GF ^ (2 * (p * M)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      expand p hp0 ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * (E_u : ℚ⟦X⟧) := by
    have h1 : expand p hp0 ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
        (((exU p hp0 GF) ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_exU, map_pow]
    rw [h1, ← Units.val_mul]
    congr 1
    dsimp only [E_u]
    rw [mul_comm ((exU p hp0 GF) ^ (2 * M)) _, mul_assoc, ← mul_pow, inv_mul_cancel, one_pow,
      mul_one]
  have hcoeff_eq : coeff (p * M) ((GF ^ (2 * (p * M)) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      coeff (p * M) (expand p hp0 ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) * expTrunc c (Zp p) (p * M)) := by
    rw [hGF_eq]
    exact coeff_mul_eq_of_X_pow_dvd _ hdvd
  rw [hcoeff_eq]
  have hpM2 : 3 ≤ p * M + 1 := by nlinarith [hp.out.pos]
  have hsplit : expTrunc c (Zp p) (p * M) =
      1 + C c * Zp p + C (c ^ 2 / 2) * Zp p ^ 2 +
        ∑ t ∈ Finset.Ico 3 (p * M + 1), C (c ^ t / t.factorial) * Zp p ^ t := by
    unfold expTrunc
    rw [← Finset.sum_range_add_sum_Ico (fun t => C (c ^ t / t.factorial) * Zp p ^ t) hpM2,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, map_one, one_mul,
      pow_one, Nat.factorial_one, add_assoc]
    ring_nf
  set Base := expand p hp0 ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧)
  have hBase_PI : PI p Base := by
    intro n; dsimp only [Base]; rw [coeff_expand]
    split_ifs
    · exact padicNorm_GF_pow p (2 * M) _
    · simp
  have h0_eq : coeff (p * M) (Base * 1) = coeff M ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) := by
    rw [mul_one, coeff_expand, if_pos (dvd_mul_right p M), Nat.mul_div_cancel_left M hp.out.pos]
  rw [hsplit, mul_add, mul_add, mul_add, map_add, map_add, map_add, h0_eq,
    show coeff M ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) + coeff (p * M) (Base * (C c * Zp p)) +
        coeff (p * M) (Base * (C (c ^ 2 / 2) * Zp p ^ 2)) +
        coeff (p * M) (Base * ∑ t ∈ Finset.Ico 3 (p * M + 1), C (c ^ t / t.factorial) * Zp p ^ t) -
        coeff M ((GF ^ (2 * M) : ℚ⟦X⟧ˣ) : ℚ⟦X⟧) =
      coeff (p * M) (Base * (C c * Zp p)) +
        coeff (p * M) (Base * (C (c ^ 2 / 2) * Zp p ^ 2)) +
        coeff (p * M) (Base * ∑ t ∈ Finset.Ico 3 (p * M + 1), C (c ^ t / t.factorial) * Zp p ^ t) by
      ring]
  have hc_norm : padicNorm p c = padicNorm p (p : ℚ) ^ (s + 1) := by
    dsimp only [c]
    rw [show -2 * (p : ℚ) * (M : ℚ) = -(2 * ((p : ℚ) * (M : ℚ))) by ring, padicNorm.neg,
      padicNorm.mul, padicNorm_two p h5, one_mul, padicNorm.mul, padicNorm_nat_eq p p hp0,
      padicValNat.self hp.out.one_lt, pow_one, padicNorm_nat_eq p M (by omega : M ≠ 0),
      ← pow_succ']
  have hc_le : padicNorm p c ≤ padicNorm p (p : ℚ) := by
    rw [hc_norm]
    calc padicNorm p (p : ℚ) ^ (s + 1) ≤ padicNorm p (p : ℚ) ^ 1 :=
          pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p) (by omega)
      _ = padicNorm p (p : ℚ) := pow_one _
  have ht1 : padicNorm p (coeff (p * M) (Base * (C c * Zp p))) ≤
      padicNorm p (p : ℚ) ^ (3 * (s + 1)) := by
    dsimp only [Base]
    rw [coeff_p_mul_expand_mul _ _ M p hp0]
    refine padicNorm.sum_le' (fun x hx => ?_) (pow_nonneg (padicNorm.nonneg _) _)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, mul_zero, coeff_C_mul, coeff_zero_eq_constantCoeff_apply,
        X_dvd_iff.mp (X_dvd_Zp p), mul_zero, mul_zero, padicNorm.zero]
      exact pow_nonneg (padicNorm.nonneg _) _
    · have hj : 1 ≤ x.2 := Nat.pos_of_ne_zero hx2
      have hx1 : x.1 = M - x.2 := by omega
      have hZp_eq : coeff (p * x.2) (Zp p) = coeff (p * x.2) (WR p) := by
        rw [Zp, map_add, coeff_Vof, if_pos (Or.inr (dvd_mul_right p x.2)), zero_add]
      rw [coeff_C_mul, hZp_eq, padicNorm.mul, padicNorm.mul, hx1, hc_norm]
      have hle := mul_le_mul (norm_coeff_GF_pow_le h5 hM (M - x.2))
        (mul_le_mul_of_nonneg_left (norm_coeff_WR_exact h5 hj) (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (s + 1)))
        (mul_nonneg (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (s + 1)) (padicNorm.nonneg (p := p) (coeff (p * x.2) (WR p))))
        (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (L2 p M (M - x.2)))
      refine hle.trans ?_
      rw [← pow_add, ← pow_add]
      refine pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p) ?_
      set v := padicValNat p x.2
      by_cases hvs : s ≤ v
      · omega
      · have hMj : M - x.2 ≠ 0 := fun h0 => hvs (by change s ≤ padicValNat p x.2; rw [show x.2 = M by omega])
        have hvm : padicValNat p (M - x.2) = v :=
          padicValNat_sub_eq_min (by omega : M ≠ 0) hx2 (by omega) (by omega)
        have hL2 : L2 p M (M - x.2) = max (s - v)
            (2 * (s - v) - padicValNat p ((6 * x.2).choose (2 * x.2))) := by
          unfold L2
          rw [if_neg (by omega), if_neg (by rw [hvm]; omega), hvm,
            show M - (M - x.2) = x.2 by omega]
        have hge : 2 * (s - v) - padicValNat p ((6 * x.2).choose (2 * x.2)) ≤ L2 p M (M - x.2) := by
          rw [hL2]; exact le_max_right _ _
        omega
  have ht2 : padicNorm p (coeff (p * M) (Base * (C (c ^ 2 / 2) * Zp p ^ 2))) ≤
      padicNorm p (p : ℚ) ^ (3 * (s + 1)) := by
    dsimp only [Base]
    rw [coeff_p_mul_expand_mul _ _ M p hp0]
    refine padicNorm.sum_le' (fun x hx => ?_) (pow_nonneg (padicNorm.nonneg _) _)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    by_cases hx2 : x.2 = 0
    · rw [hx2, mul_zero, coeff_C_mul]
      have hZ2 : X ^ 2 ∣ Zp p ^ 2 := pow_dvd_pow_of_dvd (X_dvd_Zp p) 2
      rw [coeff_eq_zero_of_X_pow_dvd hZ2 (by omega), mul_zero, mul_zero, padicNorm.zero]
      exact pow_nonneg (padicNorm.nonneg _) _
    · have hj : 1 ≤ x.2 := Nat.pos_of_ne_zero hx2
      have hx1 : x.1 = M - x.2 := by omega
      have hc2_norm : padicNorm p (c ^ 2 / 2) = padicNorm p (p : ℚ) ^ (2 * (s + 1)) := by
        rw [padicNorm.div, padicNorm_pow, padicNorm_two p h5, div_one, hc_norm, ← pow_mul, mul_comm 2]
      rw [coeff_C_mul, padicNorm.mul, padicNorm.mul, hx1, hc2_norm]
      have hle := mul_le_mul (norm_coeff_GF_pow_le h5 hM (M - x.2))
        (mul_le_mul_of_nonneg_left (norm_coeff_Zp_sq h5 hj) (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (2 * (s + 1))))
        (mul_nonneg (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (2 * (s + 1))) (padicNorm.nonneg (p := p) (coeff (p * x.2) (Zp p ^ 2))))
        (pow_nonneg (padicNorm.nonneg (p := p) (p : ℚ)) (L2 p M (M - x.2)))
      refine hle.trans ?_
      rw [← pow_add, ← pow_add]
      refine pow_le_pow_of_le_one (padicNorm.nonneg _) (padicNorm_p_le_one p) ?_
      set v := padicValNat p x.2
      by_cases hvs : s ≤ v
      · omega
      · have hMj : M - x.2 ≠ 0 := fun h0 => hvs (by change s ≤ padicValNat p x.2; rw [show x.2 = M by omega])
        have hvm : padicValNat p (M - x.2) = v :=
          padicValNat_sub_eq_min (by omega : M ≠ 0) hx2 (by omega) (by omega)
        have hL2 : s - v ≤ L2 p M (M - x.2) := by
          unfold L2
          rw [if_neg (by omega), if_neg (by rw [hvm]; omega), hvm]
          exact le_max_left _ _
        omega
  have ht3 : padicNorm p (coeff (p * M)
      (Base * ∑ t ∈ Finset.Ico 3 (p * M + 1), C (c ^ t / t.factorial) * Zp p ^ t)) ≤
      padicNorm p (p : ℚ) ^ (3 * (s + 1)) := by
    rw [Finset.mul_sum, map_sum]
    refine padicNorm.sum_le' (fun t ht => ?_) (pow_nonneg (padicNorm.nonneg _) _)
    rw [Finset.mem_Ico] at ht
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 3 := ⟨t - 3, by omega⟩
    have hPI_t : PI p (Base * Zp p ^ (t' + 3)) := PI_mul p hBase_PI (PI_pow p (PI_Zp h5) _)
    have hre : Base * (C (c ^ (t' + 3) / (t' + 3).factorial) * Zp p ^ (t' + 3)) =
        C (c ^ (t' + 3) / (t' + 3).factorial) * (Base * Zp p ^ (t' + 3)) := by ring
    rw [hre, coeff_C_mul, padicNorm.mul]
    have h1 := mul_le_mul (norm_pow_div_factorial_three p h5 hc_le t') (hPI_t (p * M))
      (padicNorm.nonneg _) (pow_nonneg (padicNorm.nonneg _) _)
    refine h1.trans ?_
    rw [mul_one, hc_norm, ← pow_mul, mul_comm 3]
  exact padicNorm.nonarchimedean.trans
    (max_le (padicNorm.nonarchimedean.trans (max_le ht1 ht2)) ht3)

end Supercong

end OeisA372215

theorem OMA.solution : type_of% @OMA.S_oeis_a372215.main := by
  intro G hG p hp h5 n k hn hk
  have : Fact p.Prime := ⟨hp⟩
  set M := n * p ^ (k - 1)
  have hM : 1 ≤ M := Nat.mul_pos hn (pow_pos hp.pos _)
  have hpk : p ^ (k - 1) ∣ M := dvd_mul_left _ _
  have hk_le : k - 1 ≤ padicValNat p M := (padicValNat_dvd_iff_le (by omega : M ≠ 0)).mp hpk
  have h3k_le : 3 * k ≤ 3 * (padicValNat p M + 1) := by omega
  have hpM_eq : n * p ^ k = p * M := by
    rw [show k = (k - 1) + 1 by omega, pow_succ]; ring
  have hAn1 := OeisA372215.A_eq_coeff_GF_pow G hG (p * M) (Nat.mul_pos hp.pos hM)
  have hAn0 := OeisA372215.A_eq_coeff_GF_pow G hG M hM
  have hA_diff : ((OMA.S_oeis_a372215.A G (n * p ^ k) -
      OMA.S_oeis_a372215.A G (n * p ^ (k - 1)) : ℤ) : ℚ) =
      -(1 / 2 : ℚ) * (PowerSeries.coeff (p * M)
          (((((OeisA372215.ιU OeisA372215.FU)⁻¹ : (PowerSeries ℚ)ˣ) ^
              (2 * (p * M)) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ)) -
        PowerSeries.coeff M
          (((((OeisA372215.ιU OeisA372215.FU)⁻¹ : (PowerSeries ℚ)ˣ) ^
              (2 * M) : (PowerSeries ℚ)ˣ) : PowerSeries ℚ))) := by
    unfold OMA.S_oeis_a372215.A
    rw [Int.cast_sub, hpM_eq, hAn1, hAn0]
    ring
  have hnorm_half : padicNorm p (-(1 / 2 : ℚ)) = 1 := by
    rw [padicNorm.neg, padicNorm.div, padicNorm.one, OeisA372215.padicNorm_two p h5, div_one]
  have hnorm_le : padicNorm p ((OMA.S_oeis_a372215.A G (n * p ^ k) -
      OMA.S_oeis_a372215.A G (n * p ^ (k - 1)) : ℤ) : ℚ) ≤
      (p : ℚ) ^ (-(3 * k : ℤ)) := by
    rw [hA_diff, padicNorm.mul, hnorm_half, one_mul]
    calc padicNorm p _ ≤ padicNorm p (p : ℚ) ^ (3 * (padicValNat p M + 1)) :=
          OeisA372215.supercong_coeff_GF h5 hM
      _ ≤ padicNorm p (p : ℚ) ^ (3 * k) :=
          pow_le_pow_of_le_one (padicNorm.nonneg _) (OeisA372215.padicNorm_p_le_one p) h3k_le
      _ = (p : ℚ) ^ (-(3 * k : ℤ)) := by
          rw [padicNorm.padicNorm_p_of_prime, inv_pow, ← zpow_natCast, ← zpow_neg]; norm_cast
  have hdvd := (padicNorm.dvd_iff_norm_le (p := p) (n := 3 * k)).mpr hnorm_le
  exact_mod_cast hdvd
