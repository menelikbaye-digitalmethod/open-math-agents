import OMAStatements.S_oeis_a347599

namespace OMA.GenocchiProof
open Finset OMA.S_oeis_a347599

-- Rows before d are free. From d onward, parity specifies which images lie below the diagonal.
def board (n d p : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  univ.filter fun s => ∀ i : Fin n, d ≤ i.val →
    ((s i).val < i.val ↔ (i.val + p) % 2 = 0)

def insertAt {n : ℕ} (a : Fin (n+1)) :
    Fin (n+1) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin (n+1)) :=
  Equiv.Perm.decomposeFin.symm.trans (Equiv.mulRight (Equiv.swap 0 a))

lemma insert_at {n : ℕ} (a b : Fin (n+1)) (s : Equiv.Perm (Fin n)) :
    insertAt a (b,s) a = b := by
  change Equiv.Perm.decomposeFin.symm (b,s) (Equiv.swap 0 a a) = b
  simp

lemma insert_lt {n : ℕ} {a b : Fin (n+1)} (hb : b < a)
    (s : Equiv.Perm (Fin n)) (i : Fin n) (hi : a.val ≤ i.val) :
    (insertAt a (b,s) i.succ).val < i.succ.val ↔ (s i).val < i.val := by
  change (Equiv.Perm.decomposeFin.symm (b,s) (Equiv.swap 0 a i.succ)).val < _ ↔ _
  rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (by
    intro e
    have := congrArg Fin.val e
    simp at this
    omega), Equiv.Perm.decomposeFin_symm_apply_succ]
  by_cases h : (s i).succ = b
  · rw [h, Equiv.swap_apply_right]
    have := congrArg Fin.val h
    change b.val < a.val at hb
    simp at this ⊢
    omega
  · rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) h]
    simp

-- Fix a row with image below the diagonal. Removing that row and its image flips the parity
-- of each later row and preserves its comparison with the diagonal.
lemma delete_count {n : ℕ} (a : Fin (n+1)) (p : ℕ) :
    ((board (n+1) (a.val+1) p).filter fun s => s a < a).card =
      a.val * (board n a.val (p+1)).card := by
  rw [← Fin.card_Iio a, ← card_product]
  symm
  apply card_equiv (insertAt a)
  rintro ⟨b,s⟩
  simp only [Fin.card_Iio, mem_product, mem_Iio, board, mem_filter, mem_univ, true_and, insert_at]
  constructor
  · rintro ⟨hb,H⟩
    refine ⟨?_,hb⟩
    intro j
    refine Fin.cases (by simp) (fun i hi => ?_) j
    have hi' : a.val ≤ i.val := by simpa using hi
    rw [insert_lt hb s i hi', H i hi']
    simp [Nat.add_comm, Nat.add_left_comm]
  · rintro ⟨H,hb⟩
    refine ⟨hb, fun i hi => ?_⟩
    have hh := H i.succ (by simpa using hi)
    rw [insert_lt hb s i hi] at hh
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh

lemma board_step {n d p : ℕ} (h : d < n) :
    board n d p = (board n (d+1) p).filter fun s =>
      ((s ⟨d,h⟩).val < d ↔ (d+p)%2 = 0) := by
  ext s
  simp only [board, mem_filter, mem_univ, true_and]
  constructor
  · intro H
    exact ⟨fun i hi => H i (by omega), H ⟨d,h⟩ (by simp)⟩
  · rintro ⟨H,hd⟩ i hi
    by_cases he : i.val = d
    · obtain rfl : i = ⟨d,h⟩ := Fin.ext he
      exact hd
    · exact H i (by omega)

def count (r d : ℕ) := (board (d+2*r) d d).card

lemma count_zero (d : ℕ) : count 0 d = d.factorial := by
  simp [count, board, fun (i : Fin d) => Nat.not_le_of_lt i.isLt, Fintype.card_perm]

-- Split on the second row of the pair. Counting its two possible inequalities together
-- leaves that row free and increases the number of initial free rows by one.
lemma count_succ (r d : ℕ) :
    count (r+1) d + d^2 * count r d = d * count r (d+1) := by
  let n := d+2*r
  have hd : d < n+1 := by dsimp [n]; omega
  have hd' : d < n+2 := by omega
  have h₁ := delete_count (n := n+1) ⟨d,hd'⟩ d
  have h₂ := delete_count (n := n) ⟨d,hd⟩ (d+1)
  simp only at h₁ h₂
  have eq₁ : board (n+2) d d =
      (board (n+2) (d+1) d).filter (fun s => s ⟨d,hd'⟩ < ⟨d,hd'⟩) := by
    rw [board_step hd']
    apply filter_congr
    intro s _
    change (_ ↔ _) ↔ (s ⟨d,hd'⟩).val < d
    have : (d+d)%2 = 0 := by omega
    simp [this]
  have eq₂ : board (n+1) d (d+1) =
      (board (n+1) (d+1) (d+1)).filter (fun s => ¬s ⟨d,hd⟩ < ⟨d,hd⟩) := by
    rw [board_step hd]
    apply filter_congr
    intro s _
    change (_ ↔ _) ↔ ¬ (s ⟨d,hd⟩).val < d
    have : (d+(d+1))%2 ≠ 0 := by omega
    simp [this]
  have eq₃ : board n d (d+1+1) = board n d d := by
    have h (i : Fin n) : (i.val + (d+1+1)) % 2 = (i.val + d) % 2 := by omega
    simp only [board, h]
  have split := card_filter_add_card_filter_not (s := board (n+1) (d+1) (d+1))
    (fun s => s (⟨d,hd⟩ : Fin (n+1)) < ⟨d,hd⟩)
  rw [← eq₂, h₂, eq₃] at split
  unfold count
  rw [show d+2*(r+1) = n+2 by dsimp [n]; omega, eq₁, h₁,
    show d+1+2*r = n+1 by dsimp [n]; omega, ← split]
  change d * _ + d^2 * (board n d d).card = d * (d * _ + _)
  ring

lemma floor_outside (x m : ℤ) (hm : 0 < m) :
    x.fdiv m ≠ 0 ↔ x < 0 ∨ m ≤ x := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hm.le]
  constructor
  · intro h
    by_contra! H
    exact h (Int.ediv_eq_zero_of_lt H.1 H.2)
  · rintro (h|h)
    · exact ne_of_lt (Int.ediv_neg_of_neg_of_pos h hm)
    · intro hz
      have hh : x / m < 1 := by omega
      rw [Int.ediv_lt_iff_lt_mul hm, one_mul] at hh
      omega

lemma even_board_empty (r : ℕ) (hr : 0 < r) : P (2*r) = 0 := by
  unfold P
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro s hs
  have H := (mem_filter.mp hs).2 (⟨r-1,by omega⟩ : Fin (2*r))
  rw [floor_outside _ _ (by positivity)] at H
  have hh := (s (⟨r-1,by omega⟩ : Fin (2*r))).isLt
  simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one] at H
  omega

-- Row zero represents the final, unrestricted row. Even positive rows represent the
-- first half of the original rows and odd rows represent the second half.
def reorder (r : ℕ) : Equiv.Perm (Fin (2*r+1)) where
  toFun i := ⟨if i.val = 0 then 2*r else if i.val%2 = 0 then i.val/2-1 else r+i.val/2,
    by have := i.isLt; split_ifs <;> omega⟩
  invFun j := ⟨if j.val = 2*r then 0 else if j.val < r then 2*(j.val+1) else 2*(j.val-r)+1,
    by have := j.isLt; split_ifs <;> omega⟩
  left_inv i := by apply Fin.ext; dsimp; split_ifs <;> omega
  right_inv i := by
    have := i.isLt
    apply Fin.ext
    dsimp
    by_cases h : i.val = 2*r <;> by_cases h' : i.val < r <;>
      simp only [h, h', if_true, if_false] <;> split_ifs <;> try omega
    all_goals contradiction

lemma reordered_entry (r : ℕ) (s : Equiv.Perm (Fin (2*r+1))) (i : Fin (2*r+1)) :
    (Int.fdiv (2 * (((reorder r i).val : ℤ) + 1) - (((s (reorder r i)).val : ℤ)+1))
      (2*r+1) ≠ 0) ↔
    (1 ≤ i.val → ((s (reorder r i)).val < i.val ↔ (i.val+1)%2 = 0)) := by
  rw [floor_outside _ _ (by positivity)]
  generalize he : s (reorder r i) = b
  have hb := b.isLt
  have hi := i.isLt
  change (_ * ((↑(if i.val = 0 then 2*r else if i.val%2 = 0 then i.val/2-1 else r+i.val/2) : ℤ)+1) - _ < _ ∨ _) ↔ _
  simp only [reorder, Equiv.coe_fn_mk]
  split_ifs <;> omega

lemma odd_board_count (r : ℕ) : P (2*r+1) = count r 1 := by
  unfold count
  rw [Nat.add_comm 1]
  apply card_equiv (Equiv.mulRight (reorder r))
  intro s
  simp only [board, mem_filter, mem_univ, true_and]
  change (∀ j, _) ↔ ∀ i, 1 ≤ i.val → ((s (reorder r i)).val < i.val ↔ _)
  rw [← (reorder r).forall_congr_right]
  push_cast
  exact forall_congr' (reordered_entry r s)

noncomputable def series : PowerSeries ℚ :=
  2 * PowerSeries.X * (PowerSeries.exp ℚ + 1)⁻¹

lemma series_eq : series * (PowerSeries.exp ℚ + 1) = 2 * PowerSeries.X := by
  rw [series, mul_assoc, PowerSeries.inv_mul_cancel, mul_one]
  norm_num

lemma series_neg : PowerSeries.evalNegHom series = series - 2 * PowerSeries.X := by
  let E := PowerSeries.exp ℚ
  have h : series * (E+1) = 2*PowerSeries.X := series_eq
  have h' := congrArg PowerSeries.evalNegHom h
  simp only [map_mul, map_add, map_one, map_ofNat, PowerSeries.evalNegHom_X] at h'
  have he : E * PowerSeries.evalNegHom E = 1 :=
    PowerSeries.exp_mul_exp_neg_eq_one
  have h'' : PowerSeries.evalNegHom series * (E+1) = -(2*PowerSeries.X)*E := by
    calc
      _ = (PowerSeries.evalNegHom series * (PowerSeries.evalNegHom E+1)) * E := by
        rw [mul_assoc, add_mul, one_mul, mul_comm _ E, he]
        ring
      _ = _ := by rw [h']; ring
  apply mul_right_cancel₀ (b := E+1) ?_
  · rw [h'', sub_mul, h]
    ring
  · intro H
    have := congrArg PowerSeries.constantCoeff H
    norm_num [E] at this

lemma G_odd (r : ℕ) : G (2*r+3) = 0 := by
  have h := congrArg (PowerSeries.coeff (2*r+3)) series_neg
  change PowerSeries.coeff _ (PowerSeries.rescale (-1 : ℚ) series) = _ at h
  rw [PowerSeries.coeff_rescale, map_sub, two_mul (PowerSeries.X : PowerSeries ℚ), map_add, PowerSeries.coeff_X] at h
  simp only [show 2*r+3 ≠ 1 by omega, if_false, add_zero, sub_zero] at h
  rw [pow_add, pow_mul] at h
  norm_num at h
  change _ * PowerSeries.coeff _ series = 0
  rw [show PowerSeries.coeff (2*r+3) series = 0 by linarith]
  ring

-- Coefficient comparison after multiplying the generating series by exp(X) + 1.
lemma moment_binomial (n : ℕ) :
    (∑ i ∈ range (n+1), (n.choose i : ℚ) * G i) + G n = if n = 1 then 2 else 0 := by
  have hh := congrArg (PowerSeries.coeff n) series_eq
  rw [mul_add, mul_one, map_add, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, two_mul, map_add, PowerSeries.coeff_X] at hh
  have hsum : (∑ i ∈ range (n+1), (n.choose i : ℚ) * G i) =
      n.factorial * (∑ i ∈ range (n+1), PowerSeries.coeff i series *
        PowerSeries.coeff (n-i) (PowerSeries.exp ℚ)) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have hfac : (n.choose i : ℚ) * i.factorial * (n-i).factorial = n.factorial := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial (mem_range_succ_iff.mp hi)
    change _ * ((i.factorial : ℚ) * PowerSeries.coeff i series) = _
    rw [PowerSeries.coeff_exp]
    change _ = _ * (_ * (1 / ((n-i).factorial : ℚ)))
    field_simp
    linear_combination PowerSeries.coeff i series * hfac
  rw [hsum]
  change _ + (n.factorial : ℚ) * PowerSeries.coeff n series = _
  rw [← mul_add, hh]
  split_ifs with h
  · subst n
    norm_num
  · ring

open Polynomial

-- The linear functional with moments G(n) turns a unit shift into a binomial sum.
noncomputable def moment : ℚ[X] →ₗ[ℚ] ℚ := (basisMonomials ℚ).constr ℚ G

lemma moment_X (n : ℕ) : moment (X^n) = G n := by
  simpa [coe_basisMonomials, ← C_mul_X_pow_eq_monomial, moment] using
    (basisMonomials ℚ).constr_basis ℚ G n

lemma moment_C_mul (a : ℚ) (p : ℚ[X]) : moment (C a * p) = a * moment p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_mul]

lemma moment_shift_pow (n : ℕ) :
    moment ((X+1)^n) + moment (X^n) = 2 * (X^n : ℚ[X]).coeff 1 := by
  rw [add_pow, map_sum, moment_X, coeff_X_pow]
  simp only [one_pow, mul_one]
  have conv (i : ℕ) :
      moment (X ^ i * (n.choose i : ℚ[X])) = (n.choose i : ℚ) * G i := by
    rw [mul_comm, ← map_natCast C, moment_C_mul, moment_X]
  simp_rw [conv]
  rw [moment_binomial]
  split_ifs <;> first | rfl | omega | ring

lemma moment_shift (p : ℚ[X]) :
    moment (p.comp (X+1)) + moment p = 2 * p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, map_add, map_add, coeff_add]
    linarith
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      moment_C_mul, moment_C_mul, coeff_C_mul]
    linear_combination a * moment_shift_pow n


-- Paired roots at the integers from 1 to k and their negatives give a polynomial
-- whose unit shift cancels all but the two endpoint factors.
noncomputable def central : ℕ → ℚ[X]
  | 0 => 1
  | k+1 => central k * (X + C (k+1 : ℚ)) * (C (k+1 : ℚ) - X)

lemma central_eval (k : ℕ) : (central k).eval 0 = (k.factorial : ℚ)^2 := by
  induction k with
  | zero => simp [central]
  | succ k ih =>
    simp [central, ih, Nat.factorial_succ]
    ring

lemma central_shift (k : ℕ) :
    (X * central k * (X - C (k+1 : ℚ))).comp (X+1) =
      X * central k * (X + C (k+1 : ℚ)) := by
  induction k with
  | zero =>
    simp [central, mul_comp, sub_comp]
    ring
  | succ k ih =>
    let D : ℚ[X] := C (k+1 : ℚ)
    have hD : C (↑(k+1) + 1 : ℚ) = D+1 := by simp [D]
    rw [hD, central]
    change (X * (central k * (X + D) * (D-X)) * (X - (D+1))).comp (X+1) =
      X * (central k * (X + D) * (D-X)) * (X+(D+1))
    rw [show X * (central k * (X+D) * (D-X)) * (X-(D+1)) =
      (X * central k * (X-D)) * (X+D) * ((D+1)-X) by ring]
    simp only [mul_comp, ih, add_comp, sub_comp, X_comp, D, C_comp, one_comp]
    ring

lemma central_moment (k : ℕ) :
    -moment (X^2 * central k) = k.factorial * ((k+1).factorial : ℚ) := by
  let D : ℚ[X] := C (k+1 : ℚ)
  let q := X * central k * (X-D)
  have h := moment_shift q
  have he : q.comp (X+1) + q = (2 : ℚ) • (X^2 * central k) := by
    dsimp only [q, D]
    rw [central_shift, two_smul]
    ring
  rw [← map_add, he, map_smul, smul_eq_mul] at h
  have hc : q.coeff 1 = -(k+1 : ℚ) * (k.factorial : ℚ)^2 := by
    dsimp only [q, D]
    rw [mul_assoc, coeff_X_mul _ 0, coeff_zero_eq_eval_zero]
    simp [central_eval]
    ring
  rw [hc] at h
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
  linarith only [h]

noncomputable def M (r k : ℕ) : ℚ :=
  -moment ((-(X^2))^r * (X^2 * central k))

lemma M_succ (r k : ℕ) :
    M (r+1) k + (k+1 : ℚ)^2 * M r k = M r (k+1) := by
  unfold M
  rw [show (k+1 : ℚ)^2 * -moment ((-(X^2))^r * (X^2 * central k)) =
    -moment (C ((k+1 : ℚ)^2) * ((-(X^2))^r * (X^2 * central k))) by rw [moment_C_mul]; ring]
  rw [← neg_add, ← map_add]
  congr 2
  rw [central, pow_succ, map_pow]
  ring


-- The polynomial moments and the permutation counts satisfy the same two-term recurrence
-- after the counts are multiplied by k!.
lemma M_count (r k : ℕ) : M r k = k.factorial * (count r (k+1) : ℚ) := by
  induction r generalizing k with
  | zero => simpa [M, count_zero] using central_moment k
  | succ r ih =>
    have h₁ := M_succ r k
    rw [ih k, ih (k+1), Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one] at h₁
    have h₂ := congrArg (Nat.cast : ℕ → ℚ) (count_succ r (k+1))
    push_cast at h₂
    linear_combination h₁ - (k.factorial : ℚ) * h₂

lemma even_G_count (r : ℕ) : |G (2*r+2)| = count r 1 := by
  have h := M_count r 0
  have hpoly : (-(X^2) : ℚ[X])^r * (X^2 * central 0) =
      C ((-1 : ℚ)^r) * X^(2*r+2) := by
    rw [central, mul_one, pow_add, pow_mul, map_pow]
    simp only [map_neg, map_one]
    rw [← mul_assoc, ← mul_pow]
    ring
  simp only [M, hpoly, moment_C_mul, moment_X, Nat.factorial_zero, Nat.cast_one, one_mul,
    Nat.zero_add] at h
  have hh := congrArg abs h
  simpa [abs_mul, abs_pow] using hh

end OMA.GenocchiProof

theorem OMA.solution : type_of% @OMA.S_oeis_a347599.main := by
  intro n hn
  obtain ⟨r, hr | hr⟩ : ∃ r : ℕ, n = 2*r+2 ∨ n = 2*r+3 := by
    exact ⟨(n-2)/2, by omega⟩
  · subst n
    rw [show 2*r+2-1 = 2*r+1 by omega, GenocchiProof.odd_board_count,
      GenocchiProof.even_G_count]
  · subst n
    rw [show 2*r+3-1 = 2*(r+1) by omega, GenocchiProof.even_board_empty _ (by omega),
      GenocchiProof.G_odd]
    simp

