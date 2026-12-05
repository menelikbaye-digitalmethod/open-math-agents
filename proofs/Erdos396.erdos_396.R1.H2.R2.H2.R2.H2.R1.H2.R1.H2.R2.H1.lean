import OMAReductions.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2
import Mathlib

-- Step Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2.H1: hypothesis H1 of reduction Erdos396.erdos_396.R1.H2.R2.H2.R2.H2.R1.H2.R1.H2.R2
-- Credit: @futurum-dev

/-! Multiplying by p prepends a zero digit, so by Legendre in digit-sum form v_p C(2pq, pq) = v_p C(2q, q);
iterate v times, then apply Kummer: v_p C(2u, u) is the number of carry positions in [1, log_p(2u)]. -/

theorem shift_central_aux (p q : ℕ) (hp : p.Prime) :
    (p * q).centralBinom.factorization p = q.centralBinom.factorization p := by
  haveI := Fact.mk hp
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  have hd : ∀ m : ℕ, 0 < m → (Nat.digits p (p * m)).sum = (Nat.digits p m).sum := by
    intro m hm
    have h := Nat.digits_base_pow_mul (b := p) (k := 1) (m := m) hp.one_lt hm
    rw [pow_one] at h
    rw [h]
    simp
  have h1 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := p * q)
    (n := p * (2 * q)) (Nat.mul_le_mul_left p (by omega))
  have h2 := sub_one_mul_padicValNat_choose_eq_sub_sum_digits (p := p) (k := q) (n := 2 * q)
    (by omega)
  have e1 : p * (2 * q) - p * q = p * q := by
    rw [← Nat.mul_sub]
    congr 1
    omega
  have e2 : 2 * q - q = q := by omega
  rw [e1, hd q hq, hd (2 * q) (by omega)] at h1
  rw [e2] at h2
  have h3 : (p - 1) * padicValNat p ((p * (2 * q)).choose (p * q))
      = (p - 1) * padicValNat p ((2 * q).choose q) := by rw [h1, h2]
  have h4 := Nat.eq_of_mul_eq_mul_left (Nat.sub_pos_of_lt hp.one_lt) h3
  rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp, Nat.centralBinom_eq_two_mul_choose,
    Nat.centralBinom_eq_two_mul_choose, show 2 * (p * q) = p * (2 * q) by ring]
  exact h4

theorem kummer_central_aux (p n : ℕ) (hp : p.Prime) : n.centralBinom.factorization p =
    ((Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j))).card := by
  have key := Nat.factorization_choose' (p := p) (n := n) (k := n)
    (b := Nat.log p (n + n) + 1) hp (by omega)
  rw [Nat.centralBinom_eq_two_mul_choose, show 2 * n = n + n from two_mul n, key]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> exact ⟨⟨h1, by omega⟩, by omega⟩

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R1_H2_R2_H2_R2_H2_R1_H2_R1_H2_R2.H1 := by
  intro p v u hp
  rw [← kummer_central_aux p u hp]
  induction v with
  | zero => simp
  | succ v ih => rw [pow_succ', mul_assoc, shift_central_aux p _ hp, ih]
