import OMAStatements.S_mo_34826
import Mathlib

namespace OMA

theorem m34826_dilate_one {R : Type*} [CommRing R] (x : LaurentPolynomial R) :
    S_mo_34826.dilate 1 x = x := by
  unfold S_mo_34826.dilate
  rw [one_smul, AddMonoidAlgebra.mapDomainRingHom_id]
  rfl

theorem m34826_weight_one {R : Type*} [CommRing R] :
    (S_mo_34826.weight 1 : LaurentPolynomial R) = 1 := by
  unfold S_mo_34826.weight
  simp

theorem m34826_step_congr {R : Type*} [CommRing R] (P Q : ℕ → LaurentPolynomial R)
    (h : ∀ j, 0 < j → P j = Q j) (n : ℕ) :
    S_mo_34826.step P n = S_mo_34826.step Q n := by
  unfold S_mo_34826.step
  apply Finset.sum_congr rfl
  intro d hd
  have hd' := Finset.mem_of_mem_erase hd
  rw [Nat.mem_divisors] at hd'
  obtain ⟨hdn, hn⟩ := hd'
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn)
  have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdn) hdpos
  rw [h _ hq]

theorem m34826_step_add {R : Type*} [CommRing R] (P Q : ℕ → LaurentPolynomial R) :
    S_mo_34826.step (P + Q) = S_mo_34826.step P + S_mo_34826.step Q := by
  funext n
  simp only [S_mo_34826.step, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]

theorem m34826_iter_add {R : Type*} [CommRing R] (k : ℕ) (P Q : ℕ → LaurentPolynomial R) :
    (S_mo_34826.step (R := R))^[k] (P + Q) =
      (S_mo_34826.step (R := R))^[k] P + (S_mo_34826.step (R := R))^[k] Q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.iterate_succ_apply', ih, m34826_step_add]

theorem m34826_iter_congr {R : Type*} [CommRing R] (P Q : ℕ → LaurentPolynomial R)
    (h : ∀ j, 0 < j → P j = Q j) (k : ℕ) :
    ∀ n, 0 < n → (S_mo_34826.step (R := R))^[k] P n = (S_mo_34826.step (R := R))^[k] Q n := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro n _
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact m34826_step_congr _ _ ih n

theorem m34826_iter_vanish {R : Type*} [CommRing R] (P : ℕ → LaurentPolynomial R) (k : ℕ) :
    ∀ n, 0 < n → n < 2 ^ k → (S_mo_34826.step (R := R))^[k] P n = 0 := by
  induction k with
  | zero =>
    intro n hn h
    simp at h
    omega
  | succ k ih =>
    intro n hn hlt
    rw [Function.iterate_succ_apply', S_mo_34826.step]
    apply Finset.sum_eq_zero
    intro d hd
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    obtain ⟨hd1, hdn, _⟩ := hd
    have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn
    have hd2 : 2 ≤ d := by omega
    have hq : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn hdn) hdpos
    have h1 : n / d * d ≤ n := Nat.div_mul_le_self n d
    have h2 : n / d * 2 ≤ n / d * d := Nat.mul_le_mul_left _ hd2
    have h3 : n / d * 2 ≤ n := le_trans h2 h1
    have hq2 : n / d < 2 ^ k := by
      rw [pow_succ] at hlt
      omega
    rw [ih (n / d) hq hq2, map_zero, mul_zero]

theorem m34826_telescope {R : Type*} [CommRing R] (a : ℕ → LaurentPolynomial R) (N : ℕ) :
    ∑ k ∈ Finset.range N, (-1 : LaurentPolynomial R) ^ k * (a k + a (k + 1)) =
      a 0 - (-1) ^ N * a N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_34826.main := by
  intro R _ F L hFL n hn
  have hagree : ∀ j, 0 < j → (fun j => Polynomial.toLaurent (L j)) j =
      ((fun j => Polynomial.toLaurent (F j)) +
        OMA.S_mo_34826.step (fun j => Polynomial.toLaurent (F j))) j := by
    intro j hj
    show Polynomial.toLaurent (L j) = _
    rw [← hFL j hj, ← Finset.insert_erase (Nat.one_mem_divisors.mpr (Nat.pos_iff_ne_zero.mp hj)),
      Finset.sum_insert (Finset.notMem_erase 1 _)]
    simp only [Pi.add_apply, Nat.div_one, OMA.m34826_weight_one, OMA.m34826_dilate_one, one_mul]
    rfl
  have hB : ∀ k, (OMA.S_mo_34826.step (R := R))^[k] (fun j => Polynomial.toLaurent (L j)) n =
      (OMA.S_mo_34826.step (R := R))^[k] (fun j => Polynomial.toLaurent (F j)) n +
      (OMA.S_mo_34826.step (R := R))^[k + 1] (fun j => Polynomial.toLaurent (F j)) n := by
    intro k
    rw [OMA.m34826_iter_congr _ _ hagree k n hn, OMA.m34826_iter_add, Pi.add_apply,
      Function.iterate_succ_apply]
  have hsum : ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k *
        (OMA.S_mo_34826.step (R := R))^[k] (fun j => Polynomial.toLaurent (L j)) n =
      ∑ k ∈ Finset.range n, (-1 : LaurentPolynomial R) ^ k *
        ((OMA.S_mo_34826.step (R := R))^[k] (fun j => Polynomial.toLaurent (F j)) n +
        (OMA.S_mo_34826.step (R := R))^[k + 1] (fun j => Polynomial.toLaurent (F j)) n) :=
    Finset.sum_congr rfl (fun k _ => by rw [hB k])
  have htel := OMA.m34826_telescope
    (fun k => (OMA.S_mo_34826.step (R := R))^[k] (fun j => Polynomial.toLaurent (F j)) n) n
  rw [hsum, htel, OMA.m34826_iter_vanish _ n n hn Nat.lt_two_pow_self, mul_zero, sub_zero]
  rfl
