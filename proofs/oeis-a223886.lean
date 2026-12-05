import OMAStatements.S_oeis_a223886

namespace OMA.P_oeis_a223886

open Finset Nat

private lemma prod_add_sq_zero {ι R : Type*} [DecidableEq ι] [CommRing R]
    (s : Finset ι) (a : ι → R) {M : R} (hM : M ^ 2 = 0) :
    ∏ i ∈ s, (a i + M) = (∏ i ∈ s, a i) + M * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
  induction s using Finset.induction with
  | empty => simp
  | insert x s hx ih =>
    rw [prod_insert hx, ih, sum_insert hx, erase_insert hx, prod_insert hx]
    have hsum : ∑ i ∈ s, ∏ j ∈ (insert x s).erase i, a j =
        a x * ∑ i ∈ s, ∏ j ∈ s.erase i, a j := by
      rw [mul_sum]
      refine sum_congr rfl fun i hi => ?_
      have hne : x ≠ i := fun h => hx (h ▸ hi)
      rw [erase_insert_of_ne hne, prod_insert (fun h => hx (mem_of_mem_erase h))]
    rw [hsum]
    linear_combination (∑ i ∈ s, ∏ j ∈ s.erase i, a j) * hM

private lemma sum_Ico_pair {R : Type*} [AddCommMonoid R] {p : ℕ} (hp : Odd p) (f : ℕ → R) :
    ∑ r ∈ Ico 1 p, f r = ∑ r ∈ Ico 1 (p / 2 + 1), (f r + f (p - r)) := by
  have hm : 2 * (p / 2) + 1 = p := by obtain ⟨k, rfl⟩ := hp; omega
  rw [← sum_Ico_consecutive f (show 1 ≤ p / 2 + 1 by omega) (show p / 2 + 1 ≤ p by omega),
    sum_add_distrib]
  congr 1
  refine sum_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [mem_Ico] at hr ⊢; omega
  · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
  · intro r hr; simp only [mem_Ico] at hr
    exact ⟨p - r, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; simp only [mem_Ico] at hr; rw [Nat.sub_sub_self (by omega)]

private lemma prod_Ico_pair {R : Type*} [CommMonoid R] {p : ℕ} (hp : Odd p) (f : ℕ → R) :
    ∏ r ∈ Ico 1 p, f r = ∏ r ∈ Ico 1 (p / 2 + 1), (f r * f (p - r)) := by
  have hm : 2 * (p / 2) + 1 = p := by obtain ⟨k, rfl⟩ := hp; omega
  rw [← prod_Ico_consecutive f (show 1 ≤ p / 2 + 1 by omega) (show p / 2 + 1 ≤ p by omega),
    prod_mul_distrib]
  congr 1
  refine prod_bij (fun r _ => p - r) ?_ ?_ ?_ ?_
  · intro r hr; simp only [mem_Ico] at hr ⊢; omega
  · intro a ha b hb h; simp only [mem_Ico] at ha hb; omega
  · intro r hr; simp only [mem_Ico] at hr
    exact ⟨p - r, mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro r hr; simp only [mem_Ico] at hr; rw [Nat.sub_sub_self (by omega)]

private lemma sum_sq_zmod_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    ∑ x : ZMod p, x ^ 2 = 0 := by
  have h2 : (2 : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
  have h3 : (3 : ZMod p) ≠ 0 := fun h => by
    have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)); omega
  have hmul : ∑ x : ZMod p, (2 * x) ^ 2 = ∑ x : ZMod p, x ^ 2 :=
    Fintype.sum_equiv (Equiv.mulLeft₀ (2 : ZMod p) h2) _ _ fun _ => rfl
  have h4 : (4 : ZMod p) * ∑ x : ZMod p, x ^ 2 = ∑ x : ZMod p, x ^ 2 := by
    conv_rhs => rw [← hmul]
    rw [mul_sum]; refine sum_congr rfl fun x _ => by ring
  exact (mul_eq_zero.mp (by linear_combination h4 : (3 : ZMod p) * ∑ x : ZMod p, x ^ 2 = 0)).resolve_left h3

private lemma prod_shift_mod_p3 {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (t : ℕ) :
    ∏ r ∈ Ico 1 p, ((t * p + r : ℕ) : ZMod (p ^ 3)) =
      ∏ r ∈ Ico 1 p, (r : ZMod (p ^ 3)) := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  set m := p / 2
  have hm : 2 * m + 1 = p := by obtain ⟨k, rfl⟩ := hodd; omega
  let a : ℕ → ℕ := fun r => r * (p - r)
  let M : ZMod (p ^ 3) := (t : ZMod (p ^ 3)) * ((t : ZMod (p ^ 3)) + 1) * (p : ZMod (p ^ 3)) ^ 2
  have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow]; exact ZMod.natCast_self (p ^ 3)
  have hM2 : M ^ 2 = 0 := by
    change ((t : ZMod (p ^ 3)) * ((t : ZMod (p ^ 3)) + 1) * (p : ZMod (p ^ 3)) ^ 2) ^ 2 = 0
    linear_combination ((t : ZMod (p ^ 3)) * ((t : ZMod (p ^ 3)) + 1)) ^ 2 * (p : ZMod (p ^ 3)) * hp3
  have hpair_eq : ∀ r ∈ Ico 1 (m + 1),
      ((t * p + r : ℕ) : ZMod (p ^ 3)) * ((t * p + (p - r) : ℕ) : ZMod (p ^ 3)) =
        (a r : ZMod (p ^ 3)) + M := fun r hr => by
    have hle : r ≤ p := by simp only [mem_Ico] at hr; omega
    have hnat : (t * p + r) * (t * p + (p - r)) = a r + t * (t + 1) * p ^ 2 := by
      have hsub : r + (p - r) = p := by omega
      simp only [a]; zify [hle] at hsub ⊢; linear_combination (t * p : ℤ) * hsub
    have hc := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hnat
    push_cast [M] at hc ⊢; exact hc
  rw [prod_Ico_pair hodd (fun r => ((t * p + r : ℕ) : ZMod (p ^ 3))),
    prod_Ico_pair hodd (fun r => (r : ZMod (p ^ 3))),
    prod_congr rfl hpair_eq, prod_add_sq_zero _ (fun r => (a r : ZMod (p ^ 3))) hM2]
  have hS_dvd : p ∣ ∑ r ∈ Ico 1 (m + 1), ∏ j ∈ (Ico 1 (m + 1)).erase r, a j := by
    rw [← ZMod.natCast_eq_zero_iff]
    let P : ZMod p := ∏ j ∈ Ico 1 (m + 1), (a j : ZMod p)
    have ha_cast : ∀ r ∈ Ico 1 (m + 1), (a r : ZMod p) = -((r : ZMod p) ^ 2) := fun r hr => by
      have hle : r ≤ p := by simp only [mem_Ico] at hr; omega
      have hpr : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
      simp only [a, Nat.cast_mul, hpr]; ring
    have hr_ne : ∀ r ∈ Ico 1 (m + 1), (r : ZMod p) ≠ 0 := fun r hr h => by
      simp only [mem_Ico] at hr
      have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff r p).mp h); omega
    have hterm : ∀ r ∈ Ico 1 (m + 1),
        (∏ j ∈ (Ico 1 (m + 1)).erase r, (a j : ZMod p)) = -P * ((r : ZMod p)⁻¹ ^ 2) := fun r hr => by
      have hne : (a r : ZMod p) ≠ 0 := by
        rw [ha_cast r hr]; exact neg_ne_zero.mpr (pow_ne_zero 2 (hr_ne r hr))
      have hP : P = (a r : ZMod p) * ∏ j ∈ (Ico 1 (m + 1)).erase r, (a j : ZMod p) :=
        (mul_prod_erase _ _ hr).symm
      have hinv : (a r : ZMod p)⁻¹ = -((r : ZMod p)⁻¹ ^ 2) := by
        rw [ha_cast r hr, inv_neg, inv_pow]
      calc ∏ j ∈ (Ico 1 (m + 1)).erase r, (a j : ZMod p)
          = P * (a r : ZMod p)⁻¹ := by rw [hP, mul_comm (a r : ZMod p), mul_assoc, mul_inv_cancel₀ hne, mul_one]
        _ = -P * ((r : ZMod p)⁻¹ ^ 2) := by rw [hinv]; ring
    have hsum_inv : ∑ r ∈ Ico 1 (m + 1), (r : ZMod p)⁻¹ ^ 2 = 0 := by
      have h2ne : (2 : ZMod p) ≠ 0 := fun h => by
        have := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)); omega
      have h2sum : (2 : ZMod p) * ∑ r ∈ Ico 1 (m + 1), (r : ZMod p)⁻¹ ^ 2 =
          ∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ ^ 2 := by
        rw [sum_Ico_pair hodd (fun r => (r : ZMod p)⁻¹ ^ 2), mul_sum]
        refine sum_congr rfl fun r hr => ?_
        have hle : r ≤ p := by simp only [mem_Ico] at hr; omega
        have hpr : ((p - r : ℕ) : ZMod p) = -(r : ZMod p) := by
          rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
        rw [hpr, inv_neg, neg_sq, two_mul]
      have hall : ∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ ^ 2 = ∑ x : ZMod p, x⁻¹ ^ 2 := by
        have h0 : ∑ r ∈ range p, (r : ZMod p)⁻¹ ^ 2 = ∑ r ∈ Ico 1 p, (r : ZMod p)⁻¹ ^ 2 := by
          rw [show range p = insert 0 (Ico 1 p) by ext x; simp only [mem_range, mem_insert, mem_Ico]; omega,
            sum_insert (by simp)]
          simp
        rw [← h0]
        refine sum_bij (fun r _ => (r : ZMod p)) (fun _ _ => mem_univ _) ?_ ?_ (fun _ _ => rfl)
        · intro r1 hr1 r2 hr2 heq
          have h1 := ZMod.val_natCast_of_lt (mem_range.mp hr1)
          have h2 := ZMod.val_natCast_of_lt (mem_range.mp hr2)
          rw [← h1, ← h2, heq]
        · intro x _
          exact ⟨x.val, mem_range.mpr (ZMod.val_lt x), ZMod.natCast_zmod_val x⟩
      have hinv_eq : ∑ x : ZMod p, x⁻¹ ^ 2 = ∑ x : ZMod p, x ^ 2 :=
        Fintype.sum_equiv (Function.Involutive.toPerm (fun x : ZMod p => x⁻¹) inv_inv) _ _ fun _ => rfl
      rw [hall, hinv_eq, sum_sq_zmod_eq_zero hp5] at h2sum
      exact (mul_eq_zero.mp h2sum).resolve_left h2ne
    push_cast
    rw [sum_congr rfl hterm, ← mul_sum, hsum_inv, mul_zero]
  obtain ⟨q, hq⟩ := hS_dvd
  have hzero : M * ∑ r ∈ Ico 1 (m + 1), ∏ j ∈ (Ico 1 (m + 1)).erase r, (a j : ZMod (p ^ 3)) = 0 := by
    have hcast := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hq
    push_cast at hcast
    rw [hcast]
    change (t : ZMod (p ^ 3)) * ((t : ZMod (p ^ 3)) + 1) * (p : ZMod (p ^ 3)) ^ 2 *
      ((p : ZMod (p ^ 3)) * (q : ZMod (p ^ 3))) = 0
    linear_combination (t : ZMod (p ^ 3)) * ((t : ZMod (p ^ 3)) + 1) * (q : ZMod (p ^ 3)) * hp3
  rw [hzero, add_zero]
  refine prod_congr rfl fun r _ => by simp [a]

private lemma factorial_block_prod (p : ℕ) (hp : 1 ≤ p) (s b : ℕ) :
    (∏ q ∈ range b, ((s + q + 1) * p * ∏ m ∈ Ico 1 p, ((s + q) * p + m))) *
      factorial (s * p) = factorial ((s + b) * p) := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [prod_range_succ, mul_assoc, mul_comm _ (factorial (s * p)), ← mul_assoc, ih, mul_comm]
    have hstep : ∀ n : ℕ, (∏ m ∈ Ico 1 (n + 1), ((s + b) * p + m)) *
        factorial ((s + b) * p) = factorial ((s + b) * p + n) := by
      intro n
      induction n with
      | zero => simp
      | succ m ihm =>
        rw [prod_Ico_succ_top (by omega), mul_comm _ ((s + b) * p + (m + 1)), mul_assoc, ihm,
          show (s + b) * p + (m + 1) = (s + b) * p + m + 1 by omega, ← factorial_succ]
    have h1 := hstep (p - 1)
    rw [show p - 1 + 1 = p by omega] at h1
    rw [mul_assoc, h1, show (s + b + 1) * p = (s + b) * p + (p - 1) + 1 by
      have : (s + b + 1) * p = (s + b) * p + p := by ring
      omega, ← factorial_succ]
    congr 1
    have : (s + (b + 1)) * p = (s + b) * p + p := by ring
    omega

private lemma choose_mul_p_identity (p a b : ℕ) (hp : 1 ≤ p) (hba : b ≤ a) :
    choose (a * p) (b * p) * (∏ q ∈ range b, ∏ m ∈ Ico 1 p, (q * p + m)) =
    choose a b * (∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((a - b + q) * p + m)) := by
  have h1 := factorial_block_prod p hp (a - b) b
  rw [show a - b + b = a by omega] at h1
  have h2 := factorial_block_prod p hp 0 b
  simp only [zero_add, zero_mul, factorial_zero, mul_one] at h2
  have hfac_a : (∏ q ∈ range b, (a - b + q + 1)) * factorial (a - b) = factorial a := by
    simpa only [Nat.ascFactorial_eq_prod_range, show a - b + b = a by omega,
      Nat.add_right_comm, mul_comm] using Nat.factorial_mul_ascFactorial (a - b) b
  have h1' : (∏ q ∈ range b, (a - b + q + 1)) * p ^ b *
      (∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((a - b + q) * p + m)) *
      factorial ((a - b) * p) = factorial (a * p) := by
    rw [← h1]; congr 1; rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range]
  have h2' : factorial b * p ^ b *
      (∏ q ∈ range b, ∏ m ∈ Ico 1 p, (q * p + m)) = factorial (b * p) := by
    rw [← h2, prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
      Nat.factorial_eq_prod_range_add_one]
  have hch_ap := choose_mul_factorial_mul_factorial (mul_le_mul_right p hba)
  rw [← Nat.sub_mul] at hch_ap
  have hch_a := choose_mul_factorial_mul_factorial hba
  have hpos : 0 < factorial b * p ^ b * factorial ((a - b) * p) * factorial (a - b) := by positivity
  apply eq_of_mul_eq_mul_right hpos
  linear_combination
    (choose (a * p) (b * p) * factorial ((a - b) * p) * factorial (a - b)) * h2' +
    factorial (a - b) * hch_ap - factorial (a - b) * h1' +
    (p ^ b * (∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((a - b + q) * p + m)) * factorial ((a - b) * p)) * hfac_a -
    (p ^ b * (∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((a - b + q) * p + m)) * factorial ((a - b) * p)) * hch_a

private lemma ljunggren_dvd {p : ℕ} (hp : Nat.Prime p) (hp5 : 5 ≤ p) (a b : ℕ) (hba : b ≤ a) :
    p ^ 3 ∣ (choose (a * p) (b * p) - choose a b) := by
  let _ : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hid := choose_mul_p_identity p a b (by omega) hba
  have hle : choose a b ≤ choose (a * p) (b * p) := by
    have hple : (∏ q ∈ range b, ∏ m ∈ Ico 1 p, (q * p + m)) ≤
        ∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((a - b + q) * p + m) :=
      prod_le_prod' fun q _ => prod_le_prod' fun m _ => by
        have := mul_le_mul_right p (show q ≤ a - b + q by omega); omega
    have hpos : 0 < ∏ q ∈ range b, ∏ m ∈ Ico 1 p, (q * p + m) :=
      prod_pos fun _ _ => prod_pos fun m hm => by simp only [mem_Ico] at hm; omega
    exact le_of_mul_le_mul_right (by rw [hid]; exact mul_le_mul_left _ hple) hpos
  have hP : ∀ c : ℕ,
      ((∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((c + q) * p + m) : ℕ) : ZMod (p ^ 3)) =
        (∏ m ∈ Ico 1 p, (m : ZMod (p ^ 3))) ^ b := fun c => by
    simp only [Nat.cast_prod]
    rw [prod_congr rfl fun q _ => prod_shift_mod_p3 hp hp5 (c + q), prod_const, card_range]
  have hunit : IsUnit ((∏ m ∈ Ico 1 p, (m : ZMod (p ^ 3))) ^ b) :=
    IsUnit.pow b (prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one fun m hm => by
      simp only [mem_Ico] at hm
      exact (ZMod.isUnit_iff_coprime m (p ^ 3)).mpr
        ((hp.coprime_iff_not_dvd.mpr fun hd => by have := le_of_dvd (by omega) hd; omega).symm.pow_right 3))
  have hcast := congr_arg (Nat.cast (R := ZMod (p ^ 3))) hid
  rw [Nat.cast_mul, Nat.cast_mul, hP (a - b), show (∏ q ∈ range b, ∏ m ∈ Ico 1 p, (q * p + m) : ℕ) =
    ∏ q ∈ range b, ∏ m ∈ Ico 1 p, ((0 + q) * p + m) by simp, hP 0] at hcast
  have heq : (choose (a * p) (b * p) : ZMod (p ^ 3)) = (choose a b : ZMod (p ^ 3)) :=
    hunit.mul_right_cancel hcast
  exact (ZMod.natCast_eq_zero_iff _ _).mp (by rw [Nat.cast_sub hle, heq, sub_self])

private lemma k_dvd_choose_mul (k m : ℕ) (hk : 0 < k) (hm : 0 < m) :
    k ∣ choose (m * k) m := by
  have h := add_one_mul_choose_eq (m * k - 1) (m - 1)
  rw [show m * k - 1 + 1 = m * k by have := mul_pos hm hk; omega, show m - 1 + 1 = m by omega] at h
  exact ⟨choose (m * k - 1) (m - 1), mul_left_cancel₀ hm.ne' (by linarith)⟩

private theorem main_proved : type_of% @OMA.S_oeis_a223886.main := by
  intro k j hk hj
  refine ⟨max 3 k, fun p hp hNp => ?_⟩
  have hp3 : 3 < p := lt_of_le_of_lt (le_max_left 3 k) hNp
  have hkp : k < p := lt_of_le_of_lt (le_max_right 3 k) hNp
  have hp5 : 5 ≤ p := by
    by_contra hlt
    have hp4 : p = 4 := by omega
    subst hp4
    exact absurd hp (by decide)
  rw [mul_comm k j]
  have hp3_dvd := ljunggren_dvd hp hp5 (j * k) j (Nat.le_mul_of_pos_right j hk)
  have hk_dvd : k ∣ (choose (j * k * p) (j * p) - choose (j * k) j) :=
    dvd_sub (by rw [show j * k * p = (j * p) * k by ring]; exact k_dvd_choose_mul k (j * p) hk (mul_pos hj (by omega)))
      (k_dvd_choose_mul k j hk hj)
  have hcop : Nat.Coprime k (p ^ 3) :=
    (hp.coprime_iff_not_dvd.mpr fun hd => by have := le_of_dvd hk hd; omega).symm.pow_right 3
  exact hcop.mul_dvd_of_dvd_of_dvd hk_dvd hp3_dvd

end OMA.P_oeis_a223886

theorem OMA.solution : type_of% @OMA.S_oeis_a223886.main :=
  OMA.P_oeis_a223886.main_proved
