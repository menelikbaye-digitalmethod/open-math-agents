import OMAReductions.R_oeis_a284760_R2
import Mathlib

-- Step oeis-a284760.R2.H1: hypothesis H1 of reduction oeis-a284760.R2
-- Credit: @sebastianbachmaier
-- H1 := ∀ {p v e t : ℕ}, p.Prime → 7 ≤ p → 0 < v → 2 < e → 2 < t →   v < e → v < t → Even e → Even t → ¬ p ∣ e → ¬ p ∣ e+1 → ¬ p ∣ t+1 → ¬ p-1 ∣ t →   e ≡ t [MOD (p^v).totient] → p^v ∣ (bernoulli e).num.natAbs →   p^v ∣ (bernoulli t).num.natAbs

/-- Multiplication by a unit modulo `N` permutes the residues `0, ..., N-1`. -/
theorem kum_perm (N a : ℕ) (hN : 0 < N) (ha : Nat.Coprime a N) (f : ℕ → ℤ) :
    ∑ j ∈ Finset.range N, f ((j * a) % N) = ∑ j ∈ Finset.range N, f j := by
  have hinj : Set.InjOn (fun j : ℕ => (j * a) % N) (Finset.range N : Set ℕ) := by
    intro x hx y hy hxy
    have hx' : x < N := Finset.mem_range.mp (Finset.mem_coe.mp hx)
    have hy' : y < N := Finset.mem_range.mp (Finset.mem_coe.mp hy)
    have h1 : x * a ≡ y * a [MOD N] := hxy
    have h2 : x ≡ y [MOD N] := Nat.ModEq.cancel_right_of_coprime (Nat.Coprime.symm ha) h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hx' hy'
  have himg : (Finset.range N).image (fun j : ℕ => (j * a) % N) = Finset.range N := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
      rw [← hj]
      exact Finset.mem_range.mpr (Nat.mod_lt _ hN)
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ j ∈ Finset.range N, f ((j * a) % N)
      = ∑ x ∈ (Finset.range N).image (fun j : ℕ => (j * a) % N), f x :=
        (Finset.sum_image hinj).symm
    _ = ∑ j ∈ Finset.range N, f j := by rw [himg]

/-- First order expansion of `(N q + r)^(n+1)` modulo `N^2`. -/
theorem kum_taylor (N q r : ℤ) (n : ℕ) :
    ∃ c : ℤ, (N * q + r) ^ (n + 1)
      = r ^ (n + 1) + ((n : ℤ) + 1) * N * q * r ^ n + N ^ 2 * c := by
  induction n with
  | zero => exact ⟨0, by ring⟩
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * r + ((k : ℤ) + 1) * q ^ 2 * r ^ k + N * q * c, ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    linear_combination (N * q + r) * hc

/-- The congruence for one term, with `X = N q + r`. -/
theorem kum_term_int (N q r X : ℤ) (m : ℕ) (hX : X = N * q + r) :
    N ^ 2 ∣ X ^ (m + 1) - r ^ (m + 1) - ((m : ℤ) + 1) * N * q * X ^ m := by
  subst hX
  obtain ⟨c, hc⟩ := kum_taylor N q r m
  obtain ⟨d, hd⟩ : N ∣ (N * q + r) ^ m - r ^ m := by
    have h := sub_dvd_pow_sub_pow (N * q + r) r m
    have h2 : N ∣ N * q + r - r := ⟨q, by ring⟩
    exact dvd_trans h2 h
  refine ⟨c - ((m : ℤ) + 1) * q * d, ?_⟩
  linear_combination hc - ((m : ℤ) + 1) * N * q * hd

/-- The Voronoi type congruence with exponent `m + 1`. -/
theorem kum_voronoi_succ (N a m : ℕ) (hN : 0 < N) (ha : Nat.Coprime a N) :
    ((N : ℤ) ^ 2) ∣ ((a : ℤ) ^ (m + 1) - 1) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (m + 1))
      - ((m : ℤ) + 1) * (N : ℤ) * (a : ℤ) ^ m *
        (∑ j ∈ Finset.range N, (j : ℤ) ^ m * ((j * a / N : ℕ) : ℤ)) := by
  have hperm : ∑ j ∈ Finset.range N, (((j * a) % N : ℕ) : ℤ) ^ (m + 1)
      = ∑ j ∈ Finset.range N, (j : ℤ) ^ (m + 1) :=
    kum_perm N a hN ha (fun x => (x : ℤ) ^ (m + 1))
  have hdvd : ((N : ℤ) ^ 2) ∣ ∑ j ∈ Finset.range N,
      (((j : ℤ) * (a : ℤ)) ^ (m + 1) - (((j * a) % N : ℕ) : ℤ) ^ (m + 1)
        - ((m : ℤ) + 1) * (N : ℤ) * ((j * a / N : ℕ) : ℤ) * ((j : ℤ) * (a : ℤ)) ^ m) := by
    apply Finset.dvd_sum
    intro j _
    have h := Nat.div_add_mod (j * a) N
    have h' : ((N * (j * a / N) + j * a % N : ℕ) : ℤ) = ((j * a : ℕ) : ℤ) := by rw [h]
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul] at h'
    exact kum_term_int (N : ℤ) ((j * a / N : ℕ) : ℤ) (((j * a) % N : ℕ) : ℤ)
      ((j : ℤ) * (a : ℤ)) m h'.symm
  have e2 : ∑ j ∈ Finset.range N, ((j : ℤ) * (a : ℤ)) ^ (m + 1)
      = (a : ℤ) ^ (m + 1) * ∑ j ∈ Finset.range N, (j : ℤ) ^ (m + 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have e3 : ∑ j ∈ Finset.range N,
        ((m : ℤ) + 1) * (N : ℤ) * ((j * a / N : ℕ) : ℤ) * ((j : ℤ) * (a : ℤ)) ^ m
      = ((m : ℤ) + 1) * (N : ℤ) * (a : ℤ) ^ m *
        ∑ j ∈ Finset.range N, (j : ℤ) ^ m * ((j * a / N : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun j _ => by ring)
  have hsum : ((a : ℤ) ^ (m + 1) - 1) * (∑ j ∈ Finset.range N, (j : ℤ) ^ (m + 1))
      - ((m : ℤ) + 1) * (N : ℤ) * (a : ℤ) ^ m *
        (∑ j ∈ Finset.range N, (j : ℤ) ^ m * ((j * a / N : ℕ) : ℤ))
      = ∑ j ∈ Finset.range N,
      (((j : ℤ) * (a : ℤ)) ^ (m + 1) - (((j * a) % N : ℕ) : ℤ) ^ (m + 1)
        - ((m : ℤ) + 1) * (N : ℤ) * ((j * a / N : ℕ) : ℤ) * ((j : ℤ) * (a : ℤ)) ^ m) := by
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hperm, e2, e3]
    ring
  rw [hsum]
  exact hdvd

theorem kum_voronoi (N a n : ℕ) (hN : 0 < N) (ha : Nat.Coprime a N) (hn : 0 < n) :
    ((N : ℤ) ^ 2) ∣ ((a : ℤ) ^ n - 1) * (∑ j ∈ Finset.range N, (j : ℤ) ^ n)
      - (n : ℤ) * (N : ℤ) * (a : ℤ) ^ (n - 1) *
        (∑ j ∈ Finset.range N, (j : ℤ) ^ (n - 1) * ((j * a / N : ℕ) : ℤ)) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := kum_voronoi_succ N a m hN ha
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
  exact h

/-- A natural number prime to `p` whose class generates the units modulo `p`:
its `t`-th power is not `1` modulo `p` unless `p - 1` divides `t`. -/
lemma kum_exists_base {p t : ℕ} (hp : p.Prime) (hpt : ¬ (p - 1) ∣ t) :
    ∃ a : ℕ, Nat.Coprime a p ∧ ¬ (p : ℤ) ∣ (a : ℤ) ^ t - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  refine ⟨(g : ZMod p).val, ZMod.val_coe_unit_coprime g, fun hdvd => hpt ?_⟩
  have h0 : ((((g : ZMod p).val : ℤ) ^ t - 1 : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hdvd
  have h1 : (g : ZMod p) ^ t = 1 := by
    have h2 := h0
    simp only [Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one,
      ZMod.natCast_zmod_val] at h2
    exact sub_eq_zero.mp h2
  have h3 : g ^ t = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, h1, Units.val_one])
  rw [← hord]
  exact orderOf_dvd_of_pow_eq_one h3

/-- Euler: exponents congruent modulo the totient give congruent powers of a unit. -/
lemma kum_pow_modEq_aux {N j a b : ℕ} (hj : Nat.Coprime j N) (hab : a ≤ b) (h1 : 1 ≤ a)
    (hmod : a ≡ b [MOD N.totient]) : j ^ (a - 1) ≡ j ^ (b - 1) [MOD N] := by
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hab).mp hmod
  have hb : b - 1 = (a - 1) + N.totient * k := by omega
  have h := ((Nat.ModEq.pow_totient hj).pow k).mul_left (j ^ (a - 1))
  rw [one_pow, mul_one, ← pow_mul, ← pow_add, ← hb] at h
  exact h.symm

/-- The powers `j ^ (e - 1)` and `j ^ (t - 1)` agree modulo `p ^ v` for every `j`. -/
lemma kum_pow_modEq {p v e t : ℕ} (hp : p.Prime) (hve : v < e) (hvt : v < t)
    (hmod : e ≡ t [MOD (p ^ v).totient]) (j : ℕ) :
    j ^ (e - 1) ≡ j ^ (t - 1) [MOD p ^ v] := by
  by_cases hj : p ∣ j
  · have h1 : ∀ n : ℕ, v < n → p ^ v ∣ j ^ (n - 1) := fun n hn =>
      (pow_dvd_pow_of_dvd hj v).trans (pow_dvd_pow j (by omega))
    exact (Nat.modEq_zero_iff_dvd.2 (h1 e hve)).trans (Nat.modEq_zero_iff_dvd.2 (h1 t hvt)).symm
  · have hc : Nat.Coprime j (p ^ v) :=
      Nat.Coprime.pow_right v (hp.coprime_iff_not_dvd.2 hj).symm
    rcases le_total e t with h | h
    · exact kum_pow_modEq_aux hc h (by omega) hmod
    · exact (kum_pow_modEq_aux hc h (by omega) hmod.symm).symm

/-- The transfer step for an abstract modulus `N`. -/
lemma kum_transfer_aux {N e t a : ℕ} (hN : 0 < N) (he : 0 < e) (ht : 0 < t)
    (haN : Nat.Coprime a N) (heN : Nat.Coprime e N)
    (hcong : ∀ j : ℕ, j ^ (e - 1) ≡ j ^ (t - 1) [MOD N])
    (hcop : IsCoprime ((N : ℤ) ^ 2) ((a : ℤ) ^ t - 1))
    (h : N ^ 2 ∣ ∑ j ∈ Finset.range N, j ^ e) :
    N ^ 2 ∣ ∑ j ∈ Finset.range N, j ^ t := by
  have hN0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have hZ : (N : ℤ) ^ 2 ∣ ∑ j ∈ Finset.range N, (j : ℤ) ^ e := by
    have h1 := Int.natCast_dvd_natCast.mpr h
    push_cast at h1
    exact h1
  have hVe := kum_voronoi N a e hN haN he
  have hVt := kum_voronoi N a t hN haN ht
  -- the two weighted sums agree modulo `N`
  have h4 : (N : ℤ) ∣
      (∑ j ∈ Finset.range N, (j : ℤ) ^ (t - 1) * ((j * a / N : ℕ) : ℤ))
        - ∑ j ∈ Finset.range N, (j : ℤ) ^ (e - 1) * ((j * a / N : ℕ) : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.dvd_sum (fun j _ => ?_)
    have hj := Nat.modEq_iff_dvd.mp (hcong j)
    push_cast at hj
    rw [← sub_mul]
    exact Dvd.dvd.mul_right hj _
  set Se : ℤ := ∑ j ∈ Finset.range N, (j : ℤ) ^ e with hSe
  set St : ℤ := ∑ j ∈ Finset.range N, (j : ℤ) ^ t with hSt
  set Ee : ℤ := ∑ j ∈ Finset.range N, (j : ℤ) ^ (e - 1) * ((j * a / N : ℕ) : ℤ) with hEe
  set Et : ℤ := ∑ j ∈ Finset.range N, (j : ℤ) ^ (t - 1) * ((j * a / N : ℕ) : ℤ) with hEt
  have h1 : (N : ℤ) ^ 2 ∣ (e : ℤ) * (N : ℤ) * (a : ℤ) ^ (e - 1) * Ee := by
    have h := dvd_sub (Dvd.dvd.mul_left hZ ((a : ℤ) ^ e - 1)) hVe
    rwa [sub_sub_cancel] at h
  have h2 : (N : ℤ) ∣ ((e : ℤ) * (a : ℤ) ^ (e - 1)) * Ee := by
    have h1' : (N : ℤ) * (N : ℤ) ∣ (N : ℤ) * (((e : ℤ) * (a : ℤ) ^ (e - 1)) * Ee) := by
      have hr : (N : ℤ) * (((e : ℤ) * (a : ℤ) ^ (e - 1)) * Ee)
          = (e : ℤ) * (N : ℤ) * (a : ℤ) ^ (e - 1) * Ee := by ring
      rw [hr, ← sq]
      exact h1
    exact (mul_dvd_mul_iff_left hN0).mp h1'
  have hcop1 : IsCoprime (N : ℤ) ((e : ℤ) * (a : ℤ) ^ (e - 1)) :=
    IsCoprime.mul_right (Nat.isCoprime_iff_coprime.2 heN.symm)
      (IsCoprime.pow_right (Nat.isCoprime_iff_coprime.2 haN.symm))
  have h3 : (N : ℤ) ∣ Ee := hcop1.dvd_of_dvd_mul_left h2
  have h5 : (N : ℤ) ∣ Et := by
    have h := dvd_add h4 h3
    rwa [sub_add_cancel] at h
  have h6 : (N : ℤ) ^ 2 ∣ (t : ℤ) * (N : ℤ) * (a : ℤ) ^ (t - 1) * Et := by
    have hr : (t : ℤ) * (N : ℤ) * (a : ℤ) ^ (t - 1) * Et
        = ((N : ℤ) * Et) * ((t : ℤ) * (a : ℤ) ^ (t - 1)) := by ring
    rw [hr, sq]
    exact Dvd.dvd.mul_right (mul_dvd_mul_left _ h5) _
  have h7 : (N : ℤ) ^ 2 ∣ St * ((a : ℤ) ^ t - 1) := by
    have h := dvd_add hVt h6
    rwa [sub_add_cancel, mul_comm] at h
  have h8 : (N : ℤ) ^ 2 ∣ St := hcop.dvd_of_dvd_mul_right h7
  refine Int.natCast_dvd_natCast.mp ?_
  push_cast
  exact h8

theorem kum_transfer {p v e t : ℕ} (hp : p.Prime) (hv : 0 < v) (hve : v < e) (hvt : v < t)
    (hpe : ¬ p ∣ e) (hpt : ¬ (p - 1) ∣ t) (hmod : e ≡ t [MOD (p ^ v).totient])
    (h : (p ^ v) ^ 2 ∣ ∑ j ∈ Finset.range (p ^ v), j ^ e) :
    (p ^ v) ^ 2 ∣ ∑ j ∈ Finset.range (p ^ v), j ^ t := by
  obtain ⟨a, hap, hat⟩ := kum_exists_base hp hpt
  have hpZ : _root_.Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hcop : IsCoprime (((p ^ v : ℕ) : ℤ) ^ 2) ((a : ℤ) ^ t - 1) := by
    rw [Nat.cast_pow]
    exact ((hpZ.coprime_iff_not_dvd.2 hat).pow_left).pow_left
  exact kum_transfer_aux (pow_pos hp.pos v) (by omega) (by omega)
    (Nat.Coprime.pow_right v hap)
    (Nat.Coprime.pow_right v (hp.coprime_iff_not_dvd.2 hpe).symm)
    (kum_pow_modEq hp hve hvt hmod) hcop h

/-- A rational number that can be written with a denominator prime to `p`. -/
def kum_PInt (p : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (a : ℚ)

lemma kum_PInt_int {p : ℕ} (hp : p.Prime) (a : ℤ) : kum_PInt p (a : ℚ) :=
  ⟨a, 1, hp.not_dvd_one, by simp⟩

lemma kum_PInt_nat {p : ℕ} (hp : p.Prime) (a : ℕ) : kum_PInt p (a : ℚ) :=
  ⟨(a : ℤ), 1, hp.not_dvd_one, by simp⟩

lemma kum_PInt_zero {p : ℕ} (hp : p.Prime) : kum_PInt p 0 :=
  ⟨0, 1, hp.not_dvd_one, by simp⟩

lemma kum_PInt_one {p : ℕ} (hp : p.Prime) : kum_PInt p 1 :=
  ⟨1, 1, hp.not_dvd_one, by simp⟩

lemma kum_PInt_add {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : kum_PInt p x) (hy : kum_PInt p y) :
    kum_PInt p (x + y) := by
  obtain ⟨a, b, hb, hab⟩ := hx
  obtain ⟨c, d, hd, hcd⟩ := hy
  refine ⟨a * d + c * b, b * d, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.1 h with h | h
    · exact hb h
    · exact hd h
  · push_cast
    rw [← hab, ← hcd]
    ring

lemma kum_PInt_mul {p : ℕ} (hp : p.Prime) {x y : ℚ} (hx : kum_PInt p x) (hy : kum_PInt p y) :
    kum_PInt p (x * y) := by
  obtain ⟨a, b, hb, hab⟩ := hx
  obtain ⟨c, d, hd, hcd⟩ := hy
  refine ⟨a * c, b * d, ?_, ?_⟩
  · intro h
    rcases hp.dvd_mul.1 h with h | h
    · exact hb h
    · exact hd h
  · push_cast
    rw [← hab, ← hcd]
    ring

lemma kum_PInt_neg {p : ℕ} {x : ℚ} (hx : kum_PInt p x) : kum_PInt p (-x) := by
  obtain ⟨a, b, hb, hab⟩ := hx
  refine ⟨-a, b, hb, ?_⟩
  push_cast
  rw [← hab]
  ring

lemma kum_PInt_pow {p : ℕ} (hp : p.Prime) {x : ℚ} (hx : kum_PInt p x) (k : ℕ) :
    kum_PInt p (x ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero]
    exact kum_PInt_one hp
  | succ k ih =>
    rw [pow_succ]
    exact kum_PInt_mul hp ih hx

lemma kum_PInt_sum {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (f : ℕ → ℚ)
    (h : ∀ i ∈ s, kum_PInt p (f i)) : kum_PInt p (∑ i ∈ s, f i) :=
  Finset.sum_induction f (kum_PInt p) (fun _ _ hx hy => kum_PInt_add hp hx hy)
    (kum_PInt_zero hp) h

lemma kum_PInt_one_div {p m : ℕ} (hm : ¬ p ∣ m) : kum_PInt p (1 / (m : ℚ)) := by
  have hm0 : (m : ℚ) ≠ 0 := by
    intro h
    apply hm
    have hm' : m = 0 := by exact_mod_cast h
    rw [hm']
    exact dvd_zero p
  exact ⟨1, m, hm, by rw [one_div, inv_mul_cancel₀ hm0, Int.cast_one]⟩

/-- `p` times a sum of reciprocals of primes is `p`-integral. -/
lemma kum_PInt_p_mul_sum_inv {p : ℕ} (hp : p.Prime) (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime) :
    kum_PInt p ((p : ℚ) * ∑ q ∈ s, (1 : ℚ) / (q : ℚ)) := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  rw [Finset.mul_sum]
  refine kum_PInt_sum hp _ _ fun q hq => ?_
  by_cases hqp : q = p
  · rw [hqp, mul_one_div_cancel hp0]
    exact kum_PInt_one hp
  · refine kum_PInt_mul hp (kum_PInt_nat hp p) (kum_PInt_one_div ?_)
    intro h
    exact hqp ((Nat.prime_dvd_prime_iff_eq hp (hs q hq)).1 h).symm

/-- `p * B_i` is `p`-integral for every index `i` (von Staudt and Clausen). -/
lemma kum_p_mul_bernoulli {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (i : ℕ) :
    kum_PInt p ((p : ℚ) * bernoulli i) := by
  obtain ⟨k, hk | hk⟩ := Nat.even_or_odd' i
  · subst hk
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    rw [eq_sub_of_add_eq hz.symm, mul_sub, sub_eq_add_neg]
    exact kum_PInt_add hp (kum_PInt_mul hp (kum_PInt_nat hp p) (kum_PInt_int hp z))
      (kum_PInt_neg (kum_PInt_p_mul_sum_inv hp _ fun q hq => (Finset.mem_filter.1 hq).2.1))
  · subst hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · show kum_PInt p ((p : ℚ) * bernoulli 1)
      rw [bernoulli_one]
      refine ⟨-(p : ℤ), 2, ?_, ?_⟩
      · intro h
        have hle := Nat.le_of_dvd (by norm_num) h
        omega
      · push_cast
        ring
    · rw [bernoulli_eq_zero_of_odd (⟨k, rfl⟩ : Odd (2 * k + 1)) (by omega), mul_zero]
      exact kum_PInt_zero hp

lemma kum_term_identity (B C N P Q d : ℚ) (k : ℕ) (hN : N = P * Q) :
    B * C * N ^ (k + 3) / d = N ^ 2 * ((P * B) * (Q * C * N ^ k * (1 / d))) := by
  subst hN
  ring

/-- Faulhaber: the power sum up to `p ^ v` is `p ^ v * B_n` plus `(p ^ v) ^ 2` times a
`p`-integral rational. -/
lemma kum_faulhaber_split {p v n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hv : 0 < v) (hn : 4 ≤ n)
    (hev : Even n) (hn1 : ¬ p ∣ n + 1) :
    ∃ r : ℚ, kum_PInt p r ∧
      (∑ j ∈ Finset.range (p ^ v), (j : ℚ) ^ n) =
        (p : ℚ) ^ v * bernoulli n + ((p : ℚ) ^ v) ^ 2 * r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hodd : Odd (m + 1) := by
    rcases hev with ⟨c, hc⟩
    exact ⟨c - 1, by omega⟩
  have hd : ((m + 2 + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 2)
  have hpv : (p : ℚ) ^ v = (p : ℚ) * (p : ℚ) ^ (v - 1) := by
    obtain ⟨w, rfl⟩ : ∃ w, v = w + 1 := ⟨v - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  refine ⟨∑ i ∈ Finset.range (m + 1), ((p : ℚ) * bernoulli i) *
      ((p : ℚ) ^ (v - 1) * (((m + 2 + 1).choose i : ℕ) : ℚ) * ((p : ℚ) ^ v) ^ (m - i) *
        (1 / ((m + 2 + 1 : ℕ) : ℚ))), ?_, ?_⟩
  · refine kum_PInt_sum hp _ _ fun i _ => ?_
    refine kum_PInt_mul hp (kum_p_mul_bernoulli hp hp3 i) ?_
    refine kum_PInt_mul hp (kum_PInt_mul hp (kum_PInt_mul hp ?_ (kum_PInt_nat hp _)) ?_)
      (kum_PInt_one_div hn1)
    · exact kum_PInt_pow hp (kum_PInt_nat hp p) _
    · exact kum_PInt_pow hp (kum_PInt_pow hp (kum_PInt_nat hp p) v) _
  · have h1 : bernoulli (m + 1) = 0 := bernoulli_eq_zero_of_odd hodd (by omega)
    have h2 : (m + 2 + 1).choose (m + 2) = m + 2 + 1 := Nat.choose_succ_self_right (m + 2)
    have h3 : m + 2 + 1 - (m + 2) = 1 := by omega
    have hd' : ((m + 2 : ℕ) : ℚ) + 1 = ((m + 2 + 1 : ℕ) : ℚ) := (Nat.cast_succ (m + 2)).symm
    have hNc : ((p ^ v : ℕ) : ℚ) = (p : ℚ) ^ v := Nat.cast_pow p v
    have hsum : (∑ i ∈ Finset.range (m + 1), bernoulli i * (((m + 2 + 1).choose i : ℕ) : ℚ) *
          ((p : ℚ) ^ v) ^ (m + 2 + 1 - i) / ((m + 2 + 1 : ℕ) : ℚ)) =
        ((p : ℚ) ^ v) ^ 2 * ∑ i ∈ Finset.range (m + 1), ((p : ℚ) * bernoulli i) *
          ((p : ℚ) ^ (v - 1) * (((m + 2 + 1).choose i : ℕ) : ℚ) * ((p : ℚ) ^ v) ^ (m - i) *
            (1 / ((m + 2 + 1 : ℕ) : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have he : m + 2 + 1 - i = (m - i) + 3 := by
        have hi' := Finset.mem_range.1 hi
        omega
      rw [he]
      exact kum_term_identity _ _ _ _ _ _ _ hpv
    have hlast : bernoulli (m + 2) * ((m + 2 + 1 : ℕ) : ℚ) * ((p : ℚ) ^ v) ^ 1 /
        ((m + 2 + 1 : ℕ) : ℚ) = (p : ℚ) ^ v * bernoulli (m + 2) := by
      rw [div_eq_iff hd]
      ring
    have hF := sum_range_pow (p ^ v) (m + 2)
    rw [hNc, hd', Finset.sum_range_succ, Finset.sum_range_succ, hsum, h1, h2, h3] at hF
    rw [hF]
    linear_combination hlast

/-- For a natural number `S`: `S / p ^ w` is `p`-integral exactly when `p ^ w` divides `S`. -/
lemma kum_PInt_natCast_div_iff {p : ℕ} (hp : p.Prime) (S w : ℕ) :
    kum_PInt p ((S : ℚ) / (p : ℚ) ^ w) ↔ p ^ w ∣ S := by
  have hp0 : (p : ℚ) ^ w ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  constructor
  · rintro ⟨a, b, hb, h⟩
    rw [div_mul_eq_mul_div, div_eq_iff hp0] at h
    have h2 : (S : ℤ) * (b : ℤ) = a * (p : ℤ) ^ w := by exact_mod_cast h
    have h3 : p ^ w ∣ S * b := by
      refine Int.natCast_dvd_natCast.1 ⟨a, ?_⟩
      push_cast
      linear_combination h2
    exact (Nat.Coprime.pow_left w ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)).dvd_of_dvd_mul_right h3
  · rintro ⟨c, rfl⟩
    refine ⟨(c : ℤ), 1, hp.not_dvd_one, ?_⟩
    rw [Nat.cast_one, mul_one, div_eq_iff hp0]
    push_cast
    ring

/-- For `v ≥ 1`: `p ^ v` divides the numerator of `x` exactly when `x / p ^ v` is
`p`-integral. -/
lemma kum_num_dvd_iff {p v : ℕ} (hp : p.Prime) (hv : 0 < v) (x : ℚ) :
    p ^ v ∣ x.num.natAbs ↔ kum_PInt p (x / (p : ℚ) ^ v) := by
  have hp0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hx : x * (x.den : ℚ) = (x.num : ℚ) := Rat.mul_den_eq_num x
  constructor
  · intro h
    have hden : ¬ p ∣ x.den := by
      intro hdvd
      have h1 : p ∣ x.num.natAbs := dvd_trans (dvd_pow_self p hv.ne') h
      have h2 : p ∣ Nat.gcd x.num.natAbs x.den := Nat.dvd_gcd h1 hdvd
      have h3 : Nat.gcd x.num.natAbs x.den = 1 := x.reduced
      rw [h3] at h2
      exact hp.not_dvd_one h2
    obtain ⟨c, hc⟩ := Int.natCast_dvd.2 h
    refine ⟨c, x.den, hden, ?_⟩
    rw [div_mul_eq_mul_div, hx, hc, div_eq_iff hp0]
    push_cast
    ring
  · rintro ⟨a, b, hb, h⟩
    rw [div_mul_eq_mul_div, div_eq_iff hp0] at h
    have h2 : (x.num : ℚ) * (b : ℚ) = (a : ℚ) * (p : ℚ) ^ v * (x.den : ℚ) := by
      linear_combination (x.den : ℚ) * h - (b : ℚ) * hx
    have h3 : x.num * (b : ℤ) = a * (p : ℤ) ^ v * (x.den : ℤ) := by exact_mod_cast h2
    have h4 : ((p ^ v : ℕ) : ℤ) ∣ x.num * (b : ℤ) := by
      refine ⟨a * (x.den : ℤ), ?_⟩
      push_cast
      linear_combination h3
    have h5 : p ^ v ∣ x.num.natAbs * b := by
      have h6 := Int.natCast_dvd.1 h4
      rwa [Int.natAbs_mul, Int.natAbs_natCast] at h6
    exact (Nat.Coprime.pow_left v ((Nat.Prime.coprime_iff_not_dvd hp).2 hb)).dvd_of_dvd_mul_right h5

theorem kum_bernoulli_iff {p v n : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hv : 0 < v) (hn : 4 ≤ n)
    (hev : Even n) (hn1 : ¬ p ∣ n + 1) :
    p ^ v ∣ (bernoulli n).num.natAbs ↔ (p ^ v) ^ 2 ∣ ∑ j ∈ Finset.range (p ^ v), j ^ n := by
  obtain ⟨r, hr, hsplit⟩ := kum_faulhaber_split hp hp3 hv hn hev hn1
  have hp0 : (p : ℚ) ^ v ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hinv : (p : ℚ) ^ v * ((p : ℚ) ^ v)⁻¹ = 1 := mul_inv_cancel₀ hp0
  have hcast : ((∑ j ∈ Finset.range (p ^ v), j ^ n : ℕ) : ℚ) =
      ∑ j ∈ Finset.range (p ^ v), (j : ℚ) ^ n := by
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun j _ => Nat.cast_pow j n
  have hq : ((∑ j ∈ Finset.range (p ^ v), j ^ n : ℕ) : ℚ) / (p : ℚ) ^ (v * 2) =
      bernoulli n / (p : ℚ) ^ v + r := by
    rw [hcast, hsplit, pow_mul, div_eq_iff (pow_ne_zero 2 hp0)]
    linear_combination (-((p : ℚ) ^ v * bernoulli n)) * hinv
  have e1 := kum_num_dvd_iff hp hv (bernoulli n)
  have e2 := kum_PInt_natCast_div_iff hp (∑ j ∈ Finset.range (p ^ v), j ^ n) (v * 2)
  rw [hq, pow_mul] at e2
  have e3 : kum_PInt p (bernoulli n / (p : ℚ) ^ v) ↔
      kum_PInt p (bernoulli n / (p : ℚ) ^ v + r) := by
    constructor
    · intro h
      exact kum_PInt_add hp h hr
    · intro h
      have h' := kum_PInt_add hp h (kum_PInt_neg hr)
      rwa [add_neg_cancel_right] at h'
  exact e1.trans (e3.trans e2)

theorem OMA.solution : OMA.R_oeis_a284760_R2.H1 := by
  intro p v e t hp h7 hv he ht hve hvt hee het hpe hpe1 hpt1 hpt hmod hdiv
  have he4 : 4 ≤ e := by
    obtain ⟨k, hk⟩ := hee
    omega
  have ht4 : 4 ≤ t := by
    obtain ⟨k, hk⟩ := het
    omega
  have hp3 : 3 ≤ p := by omega
  have hSe : (p ^ v) ^ 2 ∣ ∑ j ∈ Finset.range (p ^ v), j ^ e :=
    (kum_bernoulli_iff hp hp3 hv he4 hee hpe1).1 hdiv
  have hSt : (p ^ v) ^ 2 ∣ ∑ j ∈ Finset.range (p ^ v), j ^ t :=
    kum_transfer hp hv hve hvt hpe hpt hmod hSe
  exact (kum_bernoulli_iff hp hp3 hv ht4 het hpt1).2 hSt
