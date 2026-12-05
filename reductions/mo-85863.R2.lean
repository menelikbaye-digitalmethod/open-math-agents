import OMAStatements.S_mo_85863

/-!
# Zudilin's coefficient question after removing the stable Gaussian blocks

At every fixed n the proof below verifies all t and all coefficients for
k ≥ (128(n+1)²)^(n+1). It also proves the entire n=3 row. The two remaining
parameter regimes have different effective lengths in the finite transfer.
For k<n one can use its k+1 terms, and for k≥n the second inequality compares
the mass of the unsigned partition rectangles to the combined signed terms.
The Gaussian coefficient counts strict subsets after adding the staircase.
An explicit box provides enough different middle partitions; removing the
largest element bounds each signed cost with one fewer free parameter.

The one-step transfer, earlier edge bounds and row-two proof below use the
formalization by masmt555 in lefttosolve2/open-math-agents PR 138036, under
the project's Apache License 2.0. The original question and recurrence are
due to Wadim Zudilin (MathOverflow 85863). This file imports only the original
problem statement.
-/

noncomputable section
namespace OMA.R_mo_85863_R2
open Finset Polynomial OMA.S_mo_85863

/-- The finite transfer has k+1 terms in the short-order regime. -/
def H1 : Prop := ∀ n k i : ℕ, 4 ≤ n → k < n →
    n+5*k < i → i+2*k < n*(n+4*k) →
    0 ≤ (∑ s ∈ range (k+1), qbinom k s*X^((n-s)*(k-s))*
      (∏ a ∈ range s,(1-X^(k+1+a)))*U (n-s) (k+s) 0).coeff i

/-- For the remaining long transfers, the terminal rectangles must absorb the combined
contribution of the signed terms. All parameters and degrees are bounded at fixed n. -/
def H2 : Prop := ∀ n k i : ℕ, 4 ≤ n → n ≤ k → k < (128*(n+1)^2)^(n+1) →
    n+5*k < i → i+2*k < n*(n+4*k) →
    let W (s : ℕ) := X^((k+k)*s)*qbinom (k+(n-s)) k
    let J (s v : ℕ) :=
      let h := k+(n-s)
      let m := v+1
      let b := s-2*m
      X^((b+m)^2+m^2)*qbinom (b+(2*h+2*m)) b*qbinom (m+h) m*
        (∏ a ∈ range m, (1-X^(h+a+1)))
    (-(∑ s ∈ range (n+1), W s*(∑ v ∈ range (s/2), J s v)).coeff i) ≤
      (∑ s ∈ range (n+1), W s*(X^(s^2)*qbinom (s+2*(k+(n-s))) s)).coeff i

namespace Previous
theorem poch_end (m : ℕ) : qPoch (m+1) = qPoch m * (1-X^(m+1)) := by
  unfold qPoch
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (a:=1) (b:=m) (by omega),
    Finset.prod_insert (by simp)]
  exact mul_comm _ _

theorem qzero {n m : ℕ} (h : n < m) : qbinom n m = 0 := by
  induction n generalizing m with
  | zero => cases m with | zero => omega | succ m => rfl
  | succ n ih =>
    cases m with
    | zero => omega
    | succ m => simp [qbinom, ih (show n < m by omega), ih (show n < m+1 by omega)]

theorem diag (n : ℕ) : qbinom n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [qbinom, ih, qzero (show n<n+1 by omega)]

theorem pos_zero (i : ℕ) : 0 ≤ (0 : ℤ[X]).coeff i := by simp
theorem pos_one (i : ℕ) : 0 ≤ (1 : ℤ[X]).coeff i := by
  simp [coeff_one]; split <;> positivity
theorem pos_x (n i : ℕ) : 0 ≤ (X^n : ℤ[X]).coeff i := by
  rw [coeff_X_pow]; split <;> positivity
theorem pos_add {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p+q).coeff i := by
  rw [coeff_add]; exact add_nonneg (hp i) (hq i)
theorem pos_mul {p q : ℤ[X]} (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i)
    (i : ℕ) : 0 ≤ (p*q).coeff i := by
  rw [coeff_mul]; exact sum_nonneg fun z _ => mul_nonneg (hp _) (hq _)
theorem pos_sum (s : Finset ℕ) (f : ℕ → ℤ[X]) (hf : ∀ j ∈ s, ∀ i, 0 ≤ (f j).coeff i)
    (i : ℕ) : 0 ≤ (∑ j ∈ s, f j).coeff i := by
  rw [finsetSum_coeff]; exact sum_nonneg fun j hj => hf j hj i
theorem pos_q (n m : ℕ) : ∀ i, 0 ≤ (qbinom n m).coeff i := by
  induction n generalizing m with
  | zero => cases m with | zero => exact pos_one | succ m => exact pos_zero
  | succ n ih => cases m with
    | zero => exact pos_one
    | succ m => exact pos_add (ih m) (pos_mul (pos_x _) (ih _))

theorem q_cancel (n m : ℕ) : qbinom n m * qPoch m =
    ∏ i ∈ range m, (1-X^(n-i)) := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have tail_start (n m : ℕ) : tail (n+1) (m+1) = tail n m * (1-X^(n+1)) := by
    simp [tail, prod_range_succ', Nat.succ_sub_succ_eq_sub]
  have tail_zero {n m : ℕ} (h : n < m) : tail n m = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_range.mpr h)
    simp
  have cancel (n m : ℕ) : qbinom n m * qPoch m = tail n m := by
    induction n generalizing m with
    | zero =>
      cases m with
      | zero => simp [qbinom, qPoch, tail]
      | succ m => rw [qzero (by omega), zero_mul, tail_zero (by omega)]
    | succ n ih =>
      cases m with
      | zero => simp [qbinom, qPoch, tail]
      | succ m =>
        by_cases h : m ≤ n
        · change (qbinom n m + X^(m+1)*qbinom n (m+1)) * qPoch (m+1) = _
          rw [add_mul, mul_assoc, ih (m+1), poch_end, ← mul_assoc, ih m,
            tail_end, tail_start]
          have hx : (X : ℤ[X])^(n+1) = X^(m+1)*X^(n-m) := by
            rw [← pow_add]; congr 1; omega
          rw [hx]; ring
        · rw [qzero (by omega), zero_mul, tail_zero (by omega)]
  exact cancel n m

/-- The nonnegative lower edge of the complete three-parameter family. -/
theorem lower_edge (N K T I : ℕ) (hi : I ≤ N+3*K+2*T) : 0 ≤ (U N K T).coeff I := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have tail_congr {h n m : ℕ} (hn : h ≤ n-m+1) (hm : m ≤ n) :
      (X^h : ℤ[X]) ∣ tail n m - 1 := by
    induction m with
    | zero => simp [tail]
    | succ m ih =>
      rw [tail_end]
      have ha := ih (by omega) (by omega)
      have hb : (X^h : ℤ[X]) ∣ X^(n-m) := pow_dvd_pow _ (by omega)
      have heq : tail n m * (1-X^(n-m)) - 1 = (tail n m-1) - X^(n-m)*tail n m := by ring
      rw [heq]
      exact dvd_sub ha (dvd_mul_of_dvd_left hb _)
  let Pos (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i
  let weight (k t j : ℕ) := j^2+(k+t)*j
  let block (n k j m : ℕ) : ℤ[X] :=
    qbinom (n+k-j) k * qbinom (2*n+2*k-j-m) (j-m) * qbinom (n-j) m
  let weightTerm (n k t j m : ℕ) : ℤ[X] :=
    X^(weight k t j+weight k t m) * block n k j m
  let positiveModel (n k t : ℕ) : ℤ[X] :=
    ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), weightTerm n k t j m
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  have expanded (n k t : ℕ) : U n k t =
      ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), weightTerm n k t j m * tail (n+k-j) m := by
    unfold U
    apply sum_congr rfl; intro j hj
    rw [mul_sum]; apply sum_congr rfl; intro m hm
    rw [← cancel]
    unfold weightTerm weight block
    rw [pow_add]; ring
  have model_pos (n k t : ℕ) : Pos (positiveModel n k t) := by
    unfold positiveModel
    apply pos_sum; intro j _
    apply pos_sum; intro m _
    exact pos_mul (pos_x _) (pos_mul (pos_mul (pos_q _ _) (pos_q _ _)) (pos_q _ _))
  have weight_bound {n k t j m : ℕ} (hj : j ≤ n) (hmj : m ≤ j) (hmn : m ≤ n-j)
      (hm : 0 < m) :
      n+3*k+2*t+1 ≤ (weight k t j+weight k t m) + ((n+k-j)-m+1) := by
    have hj1 : 1 ≤ j := by omega
    have hm1 : 1 ≤ m := by omega
    have ha := Nat.mul_le_mul_left (k+t) hj1
    have hb := Nat.mul_le_mul_left (k+t) hm1
    have hc := Nat.mul_le_mul_left j hj1
    have hd := Nat.mul_le_mul_left m hm1
    simp only [Nat.mul_one] at ha hb hc hd
    unfold weight; simp only [pow_two]
    omega
  have low_congr (n k t : ℕ) :
      (X^(n+3*k+2*t+1) : ℤ[X]) ∣ U n k t - positiveModel n k t := by
    rw [expanded]; unfold positiveModel
    rw [← sum_sub_distrib]; apply Finset.dvd_sum; intro j hj
    rw [← sum_sub_distrib]; apply Finset.dvd_sum; intro m hm
    have hjn : j ≤ n := by simpa using hj
    have hmj : m ≤ j := by simpa using hm
    by_cases hmn : m ≤ n-j
    · cases m with
      | zero => simp [tail]
      | succ m =>
        let a := weight k t j + weight k t (m+1)
        let b := n+k-j-(m+1)+1
        have h : (X^(n+3*k+2*t+1) : ℤ[X]) ∣ X^(a+b) :=
          pow_dvd_pow _ (weight_bound hjn hmj hmn (by omega))
        have ht : (X^b : ℤ[X]) ∣ tail (n+k-j) (m+1) - 1 := tail_congr (by rfl) (by omega)
        obtain ⟨z,hz⟩ := ht
        apply dvd_trans h
        refine ⟨block n k j (m+1)*z, ?_⟩
        change (X^a * block n k j (m+1)) * _ - X^a * block n k j (m+1) = _
        rw [← mul_sub_one, hz, pow_add]; ring
    · simp [weightTerm, block, qzero (show n-j < m by omega)]
  have low_equal {n k t i : ℕ} (hi : i ≤ n+3*k+2*t) :
      (U n k t).coeff i = (positiveModel n k t).coeff i := by
    have h := X_pow_dvd_iff.mp (low_congr n k t) i (by omega)
    simpa [coeff_sub, sub_eq_zero] using h
  have low_positive {n k t i : ℕ} (hi : i ≤ n+3*k+2*t) : 0 ≤ (U n k t).coeff i := by
    rw [low_equal hi]; exact model_pos _ _ _ _
  exact low_positive hi

theorem q_monic {a b : ℕ} (hab : b ≤ a) : (qbinom a b).IsMonicOfDegree (b*(a-b)) := by
  induction a generalizing b with
  | zero =>
    have hb : b=0 := by omega
    subst b
    simp [qbinom,isMonicOfDegree_zero_iff]
  | succ a ih =>
    cases b with
    | zero => simp [qbinom,isMonicOfDegree_zero_iff]
    | succ b =>
      change (qbinom a b + X^(b+1)*qbinom a (b+1)).IsMonicOfDegree _
      by_cases he : b=a
      · subst b
        rw [qzero (n := a) (m := a+1) (by omega),mul_zero,add_zero]
        simpa using ih (le_refl a)
      · have hb : b+1 ≤ a := by omega
        obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le hb
        have h := (isMonicOfDegree_X_pow ℤ (b+1)).mul (ih hb)
        have heq : b+1+(b+1)*(a-(b+1))=(b+1)*(a+1-(b+1)) := by
          rw [show a-(b+1)=r by omega,show a+1-(b+1)=r+1 by omega];ring
        rw [← heq]
        apply h.add_left
        rw [(ih (show b ≤ a by omega)).natDegree_eq,show a-b=r+1 by omega,
          show a-(b+1)=r by omega]
        nlinarith

theorem poch_bound (m : ℕ) : (qPoch m).natDegree ≤ m^2 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [poch_end]
    apply natDegree_mul_le.trans
    have he : ((1:ℤ[X])-X^(m+1)).natDegree ≤ m+1 := by simpa using natDegree_sub_le (1:ℤ[X]) (X^(m+1))
    nlinarith

theorem term_below (n k j m : ℕ) (hj : j < n) (hmj : m ≤ j) :
    (X^(j^2+(k+k)*j) * qbinom (n+k-j) k *
    (X^(m^2+(k+k)*m) * qbinom (2*n+2*k-j-m) (j-m) *
      qbinom (n+k-j) m * qbinom (n-j) m * qPoch m)).natDegree + 2*k < n*(n+4*k) := by
  by_cases hm : m ≤ n-j
  · let r := n-j
    have hn : n=j+r := by dsimp [r];omega
    have hmr : m ≤ r := hm
    have hr : 1 ≤ r := by dsimp [r];omega
    obtain ⟨b,hb⟩ := Nat.exists_eq_add_of_le hmj
    obtain ⟨c,hc⟩ := Nat.exists_eq_add_of_le hmr
    have d₁ := (q_monic (a:=n+k-j) (b:=k) (by omega)).natDegree_eq
    have d₂ := (q_monic (a:=2*n+2*k-j-m) (b:=j-m) (by omega)).natDegree_eq
    have d₃ := (q_monic (a:=n+k-j) (b:=m) (by omega)).natDegree_eq
    have d₄ := (q_monic (a:=n-j) (b:=m) hm).natDegree_eq
    have hbnd := natDegree_mul_le_of_le
      (natDegree_mul_le_of_le (natDegree_X_pow (R:=ℤ) (j^2+(k+k)*j)).le d₁.le)
      (natDegree_mul_le_of_le
        (natDegree_mul_le_of_le
          (natDegree_mul_le_of_le
            (natDegree_mul_le_of_le (natDegree_X_pow (R:=ℤ) (m^2+(k+k)*m)).le d₂.le) d₃.le)
          d₄.le) (poch_bound m))
    refine lt_of_le_of_lt (Nat.add_le_add_right hbnd (2*k)) ?_
    rw [show n+k-j-k=r by omega,show 2*n+2*k-j-m-(j-m)=2*r+2*k by omega,
      show n+k-j-m=c+k by omega,show n-j-m=c by omega,show j-m=b by omega]
    have hkr := Nat.mul_le_mul_left k hr
    have hkm := Nat.mul_le_mul_left k hmr
    have hrr : 1 ≤ r^2 := by nlinarith
    rw [hn,hb,hc]
    rw [hc] at hkr hkm hrr
    nlinarith
  · rw [qzero (show n-j < m by omega)]
    simp
    have h := Nat.mul_le_mul_right (n+4*k) (show 1 ≤ n by omega)
    nlinarith

theorem last_inner (n k : ℕ) :
    (∑ m ∈ range (n+1), X^(m^2+(k+k)*m) * qbinom (2*n+2*k-n-m) (n-m) *
      qbinom (n+k-n) m * qbinom (n-n) m * qPoch m) = qbinom (n+2*k) n := by
  rw [Finset.sum_eq_single 0]
  · simp [qbinom,qPoch,show 2*n+2*k-n=n+2*k by omega]
  · intro m hm hm₀
    rw [qzero (show n-n < m by omega)]
    simp
  · simp

theorem top_coeff (n k i : ℕ) (hi : n*(n+4*k) ≤ i+2*k) :
    (U n k k).coeff i = (X^(n^2+2*k*n) * qbinom (n+2*k) n).coeff i := by
  unfold U
  rw [finsetSum_coeff, Finset.sum_eq_single n]
  · rw [last_inner,show n+k-n=k by omega]
    have h : qbinom k k = 1 := isMonicOfDegree_zero_iff.mp (by simpa using q_monic (le_refl k))
    simp [h,two_mul]
  · intro j hj hjn
    rw [Finset.mul_sum,finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro m hm
    apply coeff_eq_zero_of_natDegree_lt
    have h := term_below n k j m (by have := Finset.mem_range.mp hj;omega)
                       (by have := Finset.mem_range.mp hm;omega)
    omega
  · simp

theorem upper_edge (N K I : ℕ) (hi : N*(N+4*K) ≤ I+2*K) : 0 ≤ (U N K K).coeff I := by
  rw [top_coeff N K I hi]
  exact pos_mul (pos_x _) (pos_q _ _) I

/-- In the second row the single signed block is absorbed by the final Gaussian. -/
theorem row_two (K I : ℕ) : 0 ≤ (U 2 K K).coeff I := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  let weight (k t j : ℕ) := j^2+(k+t)*j
  let block (n k j m : ℕ) : ℤ[X] :=
    qbinom (n+k-j) k * qbinom (2*n+2*k-j-m) (j-m) * qbinom (n-j) m
  let weightTerm (n k t j m : ℕ) : ℤ[X] :=
    X^(weight k t j+weight k t m) * block n k j m
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  have expanded (n k t : ℕ) : U n k t =
      ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), weightTerm n k t j m * tail (n+k-j) m := by
    unfold U
    apply sum_congr rfl; intro j hj
    rw [mul_sum]; apply sum_congr rfl; intro m hm
    rw [← cancel]
    unfold weightTerm weight block
    rw [pow_add]; ring
  let Pos (p : ℤ[X]) : Prop := ∀ i, 0 ≤ p.coeff i
  let geom (n : ℕ) : ℤ[X] := ∑ i ∈ range (n+1), X^i
  have geom_coeff (n d : ℕ) : (geom n).coeff d = if d ≤ n then 1 else 0 := by
    simp [geom, finsetSum_coeff, coeff_X_pow]
  have upper_one (n : ℕ) : qbinom (n+1) n = geom n := by
    induction n with
    | zero => simp [qbinom, geom]
    | succ n ih => rw [qbinom, ih, diag]; simp [geom, sum_range_succ]
  have lower_one (n : ℕ) : qbinom (n+1) 1 = geom n := by
    induction n with
    | zero => simp [qbinom, geom]
    | succ n ih =>
      rw [qbinom, ih]; change 1 + X^1 * geom n = geom (n+1)
      ext i
      rw [coeff_add, coeff_X_pow_mul', geom_coeff, geom_coeff, coeff_one]
      split_ifs <;> simp_all <;> omega
  have subgeom {a b c : ℕ} (h : a+c ≤ b) : Pos (geom b - X^a * geom c) := by
    intro i; rw [coeff_sub, coeff_X_pow_mul', geom_coeff, geom_coeff]
    split_ifs <;> simp_all <;> omega
  have pair_dom {k : ℕ} (hk : 0 < k) :
      Pos (qbinom (2*k+2) 2 - X^(k-1)*qbinom (k+1) k) := by
    rw [qbinom, lower_one, upper_one]
    rw [add_sub_right_comm]
    exact pos_add (subgeom (by omega)) (pos_mul (pos_x _) (pos_q _ _))
  have two_formula (k : ℕ) : U 2 k k = qbinom (2+k) k +
      X^(1+2*k)*qbinom (k+1) k * qbinom (2*k+3) 1 +
      X^(2+4*k)*qbinom (k+1) k * (1-X^(k+1)) +
      X^(4+4*k)*qbinom (2*k+2) 2 := by
    rw [expanded]
    simp only [sum_range_succ, sum_range_zero, zero_add, weightTerm, block, weight]
    simp only [Nat.reducePow, Nat.mul_zero, Nat.sub_zero, Nat.reduceSub,
      Nat.add_zero, Nat.reduceMul, qbinom.eq_1, tail_end, pow_zero, one_mul, mul_one]
    have hk1 : (2+k-1)=k+1 := by omega
    have hk2 : (2+k-2)=k := by omega
    have ht1 : 4+2*k-1=2*k+3 := by omega
    have ht2 : 4+2*k-2=2*k+2 := by omega
    simp [hk1, hk2, ht1, ht2, diag, tail, qzero, show k+k=2*k by omega] <;> ring_nf
  have two_positive (k : ℕ) : Pos (U 2 k k) := by
    rw [two_formula]
    by_cases h : k=0
    · subst k
      norm_num [qbinom]
      convert (pos_add (pos_add (pos_add (pos_add pos_one (pos_x 1)) (pos_x 2)) (pos_x 2)) (pos_x 4)) using 1 <;> ring
    · have hneg : 2+4*k+(k+1) = 4+4*k+(k-1) := by omega
      have halg : X^(2+4*k)*qbinom (k+1) k*(1-X^(k+1)) +
          X^(4+4*k)*qbinom (2*k+2) 2 =
          X^(2+4*k)*qbinom (k+1) k + X^(4+4*k)*(qbinom (2*k+2) 2 - X^(k-1)*qbinom (k+1) k) := by
        have hx : (X : ℤ[X])^(2+4*k)*X^(k+1)=X^(4+4*k)*X^(k-1) := by rw [← pow_add,← pow_add,hneg]
        linear_combination -qbinom (k+1) k * hx
      rw [add_assoc (_+_), halg]
      exact pos_add (pos_add (pos_q _ _) (pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)))
        (pos_add (pos_mul (pos_x _) (pos_q _ _)) (pos_mul (pos_x _) (pair_dom (by omega))))
  exact two_positive K I

theorem poch_ne (m : ℕ) : qPoch m ≠ 0 := by
  induction m with
  | zero => simp [qPoch]
  | succ m ih =>
    rw [poch_end]; apply mul_ne_zero ih
    intro h; have hh := congrArg (fun p : ℤ[X] => p.coeff 0) h
    simp [coeff_sub, coeff_X_pow] at hh

theorem lower_ratio (N k : ℕ) : (1-X^(k+1))*qbinom N (k+1) = (1-X^(N-k))*qbinom N k := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  apply mul_right_cancel₀ (poch_ne k)
  calc
      _ = qbinom N (k+1)*qPoch (k+1) := by rw [poch_end]; ring
      _ = tail N (k+1) := cancel _ _
      _ = _ := by rw [tail_end, mul_assoc, cancel]; ring

theorem upper_ratio (d m : ℕ) : (1-X^(d+1))*qbinom d m = (1-X^(d+1-m))*qbinom (d+1) m := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  have tail_end (n m : ℕ) : tail n (m+1) = tail n m * (1-X^(n-m)) := by
    simp [tail, prod_range_succ]
  have tail_start (n m : ℕ) : tail (n+1) (m+1) = tail n m * (1-X^(n+1)) := by
    simp [tail, prod_range_succ', Nat.succ_sub_succ_eq_sub]
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  apply mul_right_cancel₀ (poch_ne m)
  rw [mul_assoc, mul_assoc, cancel, cancel]
  cases m with
  | zero => simp [tail]
  | succ m => rw [tail_end, tail_start, Nat.add_sub_add_right]; ring

/-- The first-order recurrence follows from the defining Gaussian double sum. -/
theorem one_step (N K T : ℕ) : U (N+1) K (T+1) =
    X^(N+1)*U (N+1) K T + (1-X^(K+1))*U N (K+1) T := by
  let tail (n m : ℕ) : ℤ[X] := ∏ i ∈ range m, (1 - X ^ (n-i))
  let weight (k t j : ℕ) := j^2+(k+t)*j
  let block (n k j m : ℕ) : ℤ[X] :=
    qbinom (n+k-j) k * qbinom (2*n+2*k-j-m) (j-m) * qbinom (n-j) m
  let weightTerm (n k t j m : ℕ) : ℤ[X] :=
    X^(weight k t j+weight k t m) * block n k j m
  have cancel (n m : ℕ) : qbinom n m*qPoch m=tail n m := q_cancel n m
  have expanded (n k t : ℕ) : U n k t =
      ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), weightTerm n k t j m * tail (n+k-j) m := by
    unfold U
    apply sum_congr rfl; intro j hj
    rw [mul_sum]; apply sum_congr rfl; intro m hm
    rw [← cancel]
    unfold weightTerm weight block
    rw [pow_add]; ring
  let entry (n k t j m : ℕ) : ℤ[X] := weightTerm n k t j m * tail (n+k-j) m
  have entry_step (n k t j m : ℕ) (hj : j ≤ n+1) :
      entry (n+1) k (t+1) j m =
      X^(n+1)*entry (n+1) k t j m + (1-X^(k+1))*entry n (k+1) t j m := by
    let N := n+1+k-j
    let d := n+1-j
    have hK : n+(k+1)-j=N := by dsimp [N]; omega
    have hA : 2*n+2*(k+1)-j-m=2*(n+1)+2*k-j-m := by omega
    have hD : n-j=d-1 := by dsimp [d]; omega
    have hdN : N-k=d := by dsimp [N,d]; omega
    have ht : weight k (t+1) j+weight k (t+1) m=weight k t j+weight k t m+(j+m) := by unfold weight;ring
    have ht' : weight (k+1) t j+weight (k+1) t m=weight k t j+weight k t m+(j+m) := by unfold weight;ring
    unfold entry weightTerm block
    rw [hK, hA, hD, ht, ht', pow_add]
    change _ * (qbinom N k * _ * qbinom d m) * tail N m =
      _ * (_ * (qbinom N k * _ * qbinom d m) * tail N m) +
      _ * (_ * (qbinom N (k+1) * _ * qbinom (d-1) m) * tail N m)
    have hr := lower_ratio N k
    rw [hdN] at hr
    by_cases hm : d < m
    · rw [qzero hm, qzero (show d-1 < m by omega)]; ring
    · have hm' : m ≤ d := by omega
      have hw : (X : ℤ[X])^(n+1)=X^(j+m)*X^(d-m) := by
        rw [← pow_add]; congr 1; dsimp [d] at *; omega
      rw [hw]
      have rat : (1-X^(k+1))*qbinom N (k+1)*qbinom (d-1) m =
          qbinom N k*((1-X^(d-m))*qbinom d m) := by
        rw [hr]
        by_cases hd : d=0
        · simp [hd, show m=0 by omega]
        · obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero hd
          rw [hb, Nat.succ_sub_one, mul_right_comm (1-X^(b+1)), upper_ratio]; ring
      linear_combination
        -(X^(weight k t j+weight k t m)*X^(j+m)*qbinom (2*(n+1)+2*k-j-m) (j-m)*tail N m) * rat
  have last_entry (n k t m : ℕ) : entry n (k+1) t (n+1) m=0 := by
    simp [entry, weightTerm, block, qzero (show n+(k+1)-(n+1) < k+1 by omega)]
  have transfer_step (n k t : ℕ) : U (n+1) k (t+1) =
      X^(n+1)*U (n+1) k t + (1-X^(k+1))*U n (k+1) t := by
    have hx (a b c : ℕ) : U a b c = ∑ j ∈ range (a+1), ∑ m ∈ range (j+1), entry a b c j m := expanded a b c
    simp only [hx]
    have he : (∑ j ∈ range (n+1+1), ∑ m ∈ range (j+1), entry n (k+1) t j m) =
      ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), entry n (k+1) t j m := by
      rw [sum_range_succ]; simp [last_entry]
    rw [← he, mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro j hj
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl; intro m _
    exact entry_step _ _ _ _ _ (by simpa using hj)
  exact transfer_step N K T

theorem base_row (k t : ℕ) : U 0 k t=1 := by
  simp [U,qPoch,qbinom.eq_1,diag]

/-- The explicit Gaussian transfer from zero to any nonnegative time. -/
theorem transfer (N K T : ℕ) : U N K T = ∑ s ∈ range (T+1), if s ≤ N then
    qbinom T s * X^((N-s)*(T-s)) * (∏ a ∈ range s, (1-X^(K+1+a))) * U (N-s) (K+s) 0 else 0 := by
  let rise (k s : ℕ) : ℤ[X] := ∏ a ∈ range s, (1-X^(k+1+a))
  have rise_start (k s : ℕ) : rise k (s+1)=(1-X^(k+1))*rise (k+1) s := by
    unfold rise; rw [prod_range_succ']
    simp only [Nat.add_zero]; rw [mul_comm]; congr 1
    apply prod_congr rfl; intro i _; rw [show k+1+(i+1)=k+1+1+i by omega]
  let col (F : ℕ → ℕ → ℤ[X]) (n k t s : ℕ) : ℤ[X] := if s ≤ n then
    qbinom t s * X^((n-s)*(t-s))*rise k s*F (n-s) (k+s) else 0
  have col_zero (F : ℕ → ℕ → ℤ[X]) (n k t : ℕ) : col F n k t 0=X^(n*t)*F n k := by
    simp [col,rise,qbinom]
  have col_out (F : ℕ → ℕ → ℤ[X]) {n k t s : ℕ} (h : t<s) : col F n k t s=0 := by
    simp [col, qzero h]
  have col_add (F : ℕ → ℕ → ℤ[X]) (n k t s : ℕ) (hs : s ≤ t) :
      col F (n+1) k (t+1) (s+1) =
      X^(n+1)*col F (n+1) k t (s+1)+(1-X^(k+1))*col F n (k+1) t s := by
    by_cases hn : s ≤ n
    · simp only [col, Nat.add_le_add_iff_right, hn, if_true, Nat.add_sub_add_right,
        rise_start, qbinom.eq_3, show k+(s+1)=k+1+s by omega]
      by_cases he : s=t
      · subst s
        rw [qzero (show t < t+1 by omega)]; simp; ring
      · have hpow : (X:ℤ[X])^(n+1)*X^((n-s)*(t-(s+1))) =
            X^(s+1)*X^((n-s)*(t-s)) := by
          rw [← pow_add, ← pow_add]
          congr 1
          rw [show t-s=(t-(s+1))+1 by omega, Nat.mul_add, Nat.mul_one]
          omega
        linear_combination
          -(qbinom t (s+1)*((1-X^(k+1))*rise (k+1) s)*F (n-s) (k+1+s))*hpow
    · simp [col, hn]
  have closed (n k t : ℕ) : U n k t =
      ∑ s ∈ range (t+1), col (fun a b => U a b 0) n k t s := by
    induction t generalizing n k with
    | zero => simp [col_zero]
    | succ t ih =>
      cases n with
      | zero =>
        rw [sum_range_succ']; simp [col, rise, base_row, qbinom.eq_1]
      | succ n =>
        let F := fun a b => U a b 0
        rw [one_step, ih (n+1) k, ih n (k+1)]
        change X^(n+1)*(∑ s ∈ range (t+1), col F (n+1) k t s) +
          (1-X^(k+1))*(∑ s ∈ range (t+1), col F n (k+1) t s) =
          ∑ s ∈ range (t+1+1), col F (n+1) k (t+1) s
        conv_rhs => rw [sum_range_succ']
        have he (s : ℕ) (hs : s ∈ range (t+1)) := col_add F n k t s (by simpa using hs)
        rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, ← mul_sum]
        have hz : (∑ s ∈ range (t+1), col F (n+1) k t (s+1)) + col F (n+1) k t 0 =
            ∑ s ∈ range (t+1), col F (n+1) k t s := by
          rw [← sum_range_succ',sum_range_succ, col_out F (n:=n+1) (k:=k) (t:=t) (s:=t+1) (by omega),add_zero]
        have h0 : col F (n+1) k (t+1) 0 = X^(n+1)*col F (n+1) k t 0 := by
          simp only [col_zero, Nat.mul_succ, pow_add];ring
        rw [← hz, h0];ring
  exact closed N K T

end Previous
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
private theorem proven : (∀ n k t i : ℕ, (128*(n+1)^2)^(n+1) ≤ k → 0 ≤ (U n k t).coeff i) ∧
    (∀ k i : ℕ, 0 ≤ (U 3 k k).coeff i) ∧
    ∀ n k : ℕ,
      let W (s : ℕ) := X^((k+k)*s)*qbinom (k+(n-s)) k
      let P (s : ℕ) := X^(s^2)*qbinom (s+2*(k+(n-s))) s
      let J (s v : ℕ) :=
        let h := k+(n-s)
        let m := v+1
        let b := s-2*m
        X^((b+m)^2+m^2)*qbinom (b+(2*h+2*m)) b*qbinom (m+h) m*
          (∏ a ∈ range m, (1-X^(h+a+1)))
      U n k k = (∑ s ∈ range (n+1), W s*P s)+
        ∑ s ∈ range (n+1), W s*(∑ v ∈ range (s/2), J s v) := by
  classical
  let q : ℤ[X] := X
  let fac : ℕ → ℤ[X] := Nat.rec 1 (fun j a => a*(1-q^(j+1)))
  have fac0 : fac 0=1 := rfl
  have facS (j : ℕ) : fac (j+1)=fac j*(1-q^(j+1)) := rfl
  have fac_ne (n : ℕ) : fac n ≠ 0 := by
    induction n with
    | zero => simp [fac0,facS]
    | succ n ih =>
      apply mul_ne_zero ih
      intro h
      have := congrArg (Polynomial.eval (0:ℤ)) h
      simp [q] at this
  have gauss_vanish {n k : ℕ} (h : n < k) : qbinom n k = 0 := by
    induction n generalizing k with
    | zero => cases k <;> simp_all [qbinom]
    | succ n ih =>
      cases k with
      | zero => omega
      | succ k => simp only [qbinom,ih (show n<k by omega),ih (show n<k+1 by omega),mul_zero,add_zero]
  have gauss_diag (n : ℕ) : qbinom n n = 1 := by
    induction n with
    | zero => rfl
    | succ n ih => simp [qbinom,ih,gauss_vanish (Nat.lt_succ_self n)]
  have gauss_fac (a b : ℕ) : qbinom (a+b) a * fac a * fac b = fac (a+b) := by
    induction a generalizing b with
    | zero => simp [qbinom,fac0,facS]
    | succ a ih =>
      induction b with
      | zero => simp [gauss_diag,fac0,facS]
      | succ b hright =>
        have hleft := ih (b+1)
        have hsum : a+1+b = a+(b+1) := by omega
        rw [hsum] at hright
        rw [show a+1+(b+1)=a+(b+1)+1 by omega]
        change (qbinom (a+(b+1)) a + q^(a+1) * qbinom (a+(b+1)) (a+1)) *
          (fac a*(1-q^(a+1))) * (fac b*(1-q^(b+1))) =
          fac (a+(b+1)) * (1-q^(a+(b+1)+1))
        change qbinom (a+(b+1)) a * fac a * (fac b*(1-q^(b+1))) = _ at hleft
        change qbinom (a+(b+1)) (a+1) * (fac a*(1-q^(a+1))) * fac b = _ at hright
        rw [show q^(a+(b+1)+1)=q^(a+1)*q^(b+1) by rw [←pow_add]; congr 1; omega]
        linear_combination (1-q^(a+1))*hleft + q^(a+1)*(1-q^(b+1))*hright
  have gauss_coeff (n k i : ℕ) : 0 ≤ (qbinom n k).coeff i := by
    induction n generalizing k i with
    | zero => cases k <;> simp [qbinom,coeff_one] <;> split_ifs <;> decide
    | succ n ih =>
      cases k with
      | zero => simp [qbinom,coeff_one]; split_ifs <;> decide
      | succ k =>
        rw [qbinom,coeff_add,coeff_X_pow_mul']
        split_ifs <;> apply add_nonneg (ih _ _) <;> first | exact ih _ _ | exact le_rfl
  let factor (N j m : ℕ) : ℤ[X] :=
    qbinom (2*N-j-m) (j-m) * qbinom (N-j) m * qPoch m
  let position (n k j m : ℕ) : ℤ[X] :=
    qbinom (n+k-j) k * qbinom (n-j) m
  let atom (n k t j m : ℕ) : ℤ[X] :=
    q^(j^2 + m^2 + (k+t)*(j+m)) * position n k j m * factor (n+k) j m
  have atoms (n k t : ℕ) :
      U n k t = ∑ j ∈ range (n+1), ∑ m ∈ range (j+1), atom n k t j m := by
    unfold U
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro m _
    unfold atom position factor
    rw [show j^2 + m^2 + (k+t)*(j+m) = (j^2+(k+t)*j)+(m^2+(k+t)*m) by ring,pow_add]
    rw [show 2*(n+k)=2*n+2*k by omega]
    ring
  have atom_above {n k t j m : ℕ} (h : n<j+m) : atom n k t j m=0 := by
    by_cases h₁ : j≤n
    · have z := gauss_vanish (show n - j < m by omega)
      simp only [atom,position,z,mul_zero,zero_mul]
    · by_cases h₂ : k=0
      · subst k
        by_cases hz : m=0
        · subst m
          have z := gauss_vanish (show 2*(n+0)-j-0 < j-0 by omega)
          simp only [atom,factor,z,zero_mul,mul_zero]
        · have z := gauss_vanish (show n - j < m by omega)
          simp only [atom,position,z,mul_zero,zero_mul]
      · have z := gauss_vanish (show n + k - j < k by omega)
        simp only [atom,position,z,zero_mul,mul_zero]
  let shiftedFac (h : ℕ) : ℕ → ℤ[X] := Nat.rec 1 (fun j a => a*(1-q^(h+j+1)))
  have shift0 (h : ℕ) : shiftedFac h 0=1 := rfl
  have shiftS (h j : ℕ) : shiftedFac h (j+1)=shiftedFac h j*(1-q^(h+j+1)) := rfl
  have fac_shift (h m : ℕ) : fac h * shiftedFac h m = fac (h+m) := by
    induction m with
    | zero => simp [shift0,shiftS]
    | succ m ih =>
      rw [shiftS,←mul_assoc,ih,show h+(m+1)=h+m+1 by omega,facS]
  have position_cancel (r k m : ℕ) :
      qbinom (k+(m+r)) k * qbinom (m+r) m * qPoch m =
        qbinom (k+r) k * shiftedFac (k+r) m := by
    have poch (v : ℕ) : qPoch v = fac v := by
      induction v with
      | zero => simp [qPoch,fac0,facS]
      | succ v ih =>
        unfold qPoch at *
        rw [Finset.prod_Icc_succ_top (by omega),ih,facS]
    rw [poch]
    apply (mul_left_inj' (mul_ne_zero (fac_ne k) (fac_ne r))).mp
    calc
      _ = qbinom (k+(m+r)) k * fac k * (qbinom (m+r) m * fac m * fac r) := by ring
      _ = fac (k+(m+r)) := by rw [gauss_fac,gauss_fac]
      _ = fac (k+r) * shiftedFac (k+r) m := by rw [fac_shift]; congr 1; omega
      _ = _ := by rw [←gauss_fac k r]; ring
  have stable_atom (r k t b m : ℕ) :
      atom (r+b+2*m) k t (b+m) m =
        q^((k+t)*(b+2*m)) * qbinom (k+r) k *
        (q^((b+m)^2+m^2) * qbinom (2*(k+r)+b+2*m) b *
        qbinom ((k+r)+m) m * shiftedFac (k+r) m) := by
    unfold atom position factor
    rw [show r+b+2*m+k-(b+m)=k+(m+r) by omega,
      show r+b+2*m-(b+m)=m+r by omega,
      show 2*(r+b+2*m+k)-(b+m)-m=2*(k+r)+b+2*m by omega,
      show b+m-m=b by omega,show b+m+m=b+2*m by omega,
      show k+r+m=k+(m+r) by omega,pow_add]
    linear_combination
      (q^((k+t)*(b+2*m))*q^((b+m)^2+m^2)*qbinom (2*(k+r)+b+2*m) b *
        qbinom (k+(m+r)) m) * (position_cancel r k m)
  have stable_degrees (b h m : ℕ) :
      2*((b+2*m)^2+2*h*(b+2*m))+m =
        2*((b+m)^2+m^2+b*(2*h+2*m)+2*h*m)+m*(m+1)+4*h*m+3*m^2 := by ring
  let packed (d cap rank : ℕ) := {v : (Fin d → ℕ) × ℕ //
      StrictMono v.1 ∧ (∀ i, v.1 i ≤ v.2) ∧ v.2 ≤ cap ∧ (∑i,v.1 i)+v.2=rank}
  have pack_middle (d cap rank base width : ℕ)
      (lower : (d+1)*(base+d*width) ≤ rank) (upper : rank ≤ cap+d*base) :
      Nonempty ((Fin d → Fin width) ↪ packed d cap rank) := by
    let part (u : Fin d → Fin width) (i : Fin d) := base+i.val*width+(u i).val
    have below (u : Fin d → Fin width) (i : Fin d) : part u i ≤ base+d*width := by
      have step := Nat.mul_le_mul_right width (show i.val+1 ≤ d from i.isLt)
      have v := (u i).isLt
      dsimp only [part]
      rw [Nat.add_mul,one_mul] at step
      omega
    have bounds (u : Fin d → Fin width) :
        d*base ≤ ∑i,part u i ∧ (∑i,part u i) ≤ d*(base+d*width) := by
      constructor
      · calc d*base = ∑_i : Fin d,base := by simp
             _ ≤ ∑i,part u i := sum_le_sum (fun i _ => by dsimp only [part]; omega)
      · calc (∑i,part u i) ≤ ∑_i : Fin d,(base+d*width) := sum_le_sum (fun i _ => below u i)
             _ = _ := by simp
    let pack (u : Fin d → Fin width) : packed d cap rank :=
      ⟨(part u,rank-∑i,part u i),by
        obtain ⟨lo,hi⟩ := bounds u
        have floor := lower
        rw [Nat.add_mul,one_mul] at floor
        refine ⟨?_,?_,?_,?_⟩
        · intro i j ij
          have step := Nat.mul_le_mul_right width (show i.val+1 ≤ j.val from ij)
          rw [Nat.add_mul,one_mul] at step
          have ui := (u i).isLt
          change base+i.val*width+(u i).val < base+j.val*width+(u j).val
          omega
        · intro i
          have p := below u i
          change part u i ≤ rank-∑i,part u i
          omega
        · change rank-∑i,part u i ≤ cap
          omega
        · change (∑i,part u i)+(rank-∑i,part u i)=rank
          omega⟩
    refine ⟨⟨pack,?_⟩⟩
    intro u v eq
    funext i
    apply Fin.ext
    have same := congrArg (fun z : packed d cap rank => z.val.1 i) eq
    change base+i.val*width+(u i).val = base+i.val*width+(v i).val at same
    omega
  let rect (w r : ℕ) : ℤ[X] := qbinom (r+w) r
  have rectEq (w r : ℕ) : rect w r=qbinom (r+w) r := rfl
  have rect_zero (w : ℕ) : rect w 0=1 := by simp [rect,qbinom]
  have zero_rect (r : ℕ) : rect 0 r=1 := by simp [rect,gauss_diag]
  have rect_swap (w r : ℕ) : rect w r=rect r w := by
    apply (mul_left_inj' (mul_ne_zero (fac_ne r) (fac_ne w))).mp
    unfold rect
    calc
      _ = fac (r+w) := by rw [←mul_assoc,gauss_fac]
      _ = qbinom (w+r) w*fac w*fac r := by rw [gauss_fac,Nat.add_comm r w]
      _ = _ := by ring
  have rect_first (w r : ℕ) : rect (w+1) (r+1)=rect (w+1) r+q^(r+1)*rect w (r+1) := by
    unfold rect
    rw [show r+1+(w+1)=(r+1+w)+1 by omega,qbinom,show r+1+w=r+(w+1) by omega]
  have rect_last (w r : ℕ) : rect (w+1) (r+1)=rect w (r+1)+q^(w+1)*rect (w+1) r := by
    simpa only [rect_swap] using rect_first r w
  have split_three (w v : ℕ) :
      let z := q^(w+1)
      rect (w+1+v) 1 = rect w 1 + z*rect v 1 ∧
      rect (w+1+v) 2 = rect w 2 + z*rect w 1*rect v 1 + z^2*rect v 2 ∧
      rect (w+1+v) 3 = rect w 3 + z*rect w 2*rect v 1 + z^2*rect w 1*rect v 2 +
        z^3*rect v 3 := by
    dsimp only
    induction v with
    | zero =>
      simp only [Nat.add_zero,zero_rect,mul_one]
      rw [rect_last w 2,rect_last w 1,rect_last w 0,rect_zero]
      constructor
      · ring
      constructor <;> ring
    | succ v ih =>
      obtain ⟨i1,i2,i3⟩ := ih
      have power : q^(w+1+v+1)=q^(w+1)*q^(v+1) := by rw [←pow_add]; congr 1
      rw [show w+1+(v+1)=(w+1+v)+1 by omega,rect_last (w+1+v) 2,
        rect_last (w+1+v) 1,rect_last (w+1+v) 0,rect_zero,
        rect_last v 2,rect_last v 1,rect_last v 0,rect_zero,i1,i2,i3,power]
      constructor
      · ring
      constructor <;> ring
  let nn (p : ℤ[X]) := ∀ i, 0 ≤ p.coeff i
  have nn_add {p f : ℤ[X]} (a : nn p) (b : nn f) : nn (p+f) := by
    intro i
    simpa only [coeff_add] using add_nonneg (a i) (b i)
  have nn_mul {p f : ℤ[X]} (a : nn p) (b : nn f) : nn (p*f) := by
    intro i
    rw [coeff_mul]
    exact sum_nonneg (fun ij _ => mul_nonneg (a _) (b _))
  have nn_rect (w r : ℕ) : nn (rect w r) := gauss_coeff _ _
  have nn_pow (i : ℕ) : nn (q^i) := by
    intro d
    simp [q,coeff_X_pow]
    split <;> decide
  have line_mul (w : ℕ) : (1-q)*rect w 1=1-q^(w+1) := by
    induction w with
    | zero => simp [zero_rect,rect_zero]
    | succ w h =>
      rw [rect_last w 0,rect_zero,mul_one,mul_add,h,pow_succ q (w+1)]
      ring
  have line_cross (w v : ℕ) : (1-q^(v+1))*rect w 1=(1-q^(w+1))*rect v 1 := by
    rw [←line_mul,←line_mul]
    ring
  have rect2_cover (w : ℕ) : nn (rect w 2-q^w*rect w 1) := by
    cases w with
    | zero => simp [zero_rect,rect_zero,nn]
    | succ w =>
      rw [rect_last w 1]
      simpa only [add_sub_cancel_right] using nn_rect w 2
  have rect3_cover (w : ℕ) :
      nn (rect (2*(w+1)) 3-q^(2*w+1)*(rect (w+1) 1)^2) := by
    obtain ⟨_,_,split⟩ := split_three w (w+1)
    change rect (w+1+(w+1)) 3 = _ at split
    rw [show 2*(w+1)=w+1+(w+1) by omega,split]
    let z := q^(w+1)
    let g := q^w
    have zi : q^(2*w+1)=z*g := by dsimp [z,g]; rw [←pow_add]; congr 1; omega
    have split_line : rect (w+1) 1=rect w 1+z := by rw [rect_last w 0,rect_zero,mul_one]
    have wide : rect (w+1) 2=rect (w+1) 1+q^2*rect w 2 := rect_first w 1
    have lo : nn (rect w 1-g) := by
      cases w with
      | zero => simp [zero_rect,rect_zero,nn,g]
      | succ w =>
        change nn (rect (w+1) 1-q^(w+1))
        rw [rect_last w 0,rect_zero,mul_one,add_sub_cancel_right]
        exact nn_rect _ _
    have zob : nn z := nn_pow _
    change nn (rect w 3+z*rect w 2*rect (w+1) 1+z^2*rect w 1*rect (w+1) 2+
      z^3*rect (w+1) 3-_ )
    rw [zi]
    have ident : rect w 3+z*rect w 2*rect (w+1) 1+z^2*rect w 1*rect (w+1) 2+
        z^3*rect (w+1) 3-z*g*rect (w+1) 1^2 =
      rect w 3+z*(rect w 2-g*rect w 1)*rect (w+1) 1+
        z^2*(rect w 1-g)*rect (w+1) 1+z^2*rect w 1*(q^2*rect w 2)+
        z^3*rect (w+1) 3 := by
      rw [wide,split_line]
      ring
    rw [ident]
    have z2 : nn (z^2) := by simpa only [pow_two] using (nn_mul zob zob)
    have z3 : nn (z^3) := by simpa only [pow_succ z 2] using (nn_mul z2 zob)
    exact nn_add (nn_add (nn_add (nn_add (nn_rect w 3) (nn_mul (nn_mul zob (rect2_cover w))
      (nn_rect (w+1) 1))) (nn_mul (nn_mul z2 lo) (nn_rect (w+1) 1)))
      (nn_mul (nn_mul z2 (nn_rect w 1)) (nn_mul (nn_pow 2) (nn_rect w 2))))
      (nn_mul z3 (nn_rect (w+1) 3))
  have line_window (a b : ℕ) : nn (rect (a+b+1) 1-q^a*rect b 1) := by
    cases a with
    | zero =>
      simp only [Nat.zero_add,pow_zero,one_mul,rect_last b 0,rect_zero,mul_one,add_sub_cancel_left]
      exact nn_pow _
    | succ a =>
      obtain ⟨split,_,_⟩ := split_three a (b+1)
      rw [show a+1+b+1=a+1+(b+1) by omega,split,rect_last b 0,rect_zero,mul_one]
      rw [show rect a 1 + q^(a+1)*(rect b 1+q^(b+1))-q^(a+1)*rect b 1=
          rect a 1+q^(a+1)*q^(b+1) by ring]
      exact nn_add (nn_rect _ _) (nn_mul (nn_pow _) (nn_pow _))
  have block_two (w : ℕ) : nn (q^4*rect (2*(w+1)) 2+
      q^2*rect (w+1) 1*(1-q^(w+2))) := by
    have win := line_window w (w+1)
    rw [show w+(w+1)+1=2*(w+1) by omega] at win
    have hp : rect (2*(w+1)) 2=rect (2*(w+1)) 1+q^2*rect (2*w+1) 2 := by
      rw [show 2*(w+1)=(2*w+1)+1 by omega]
      exact rect_first (2*w+1) 1
    have exp : q^2*q^(w+2)=q^4*q^w := by rw [←pow_add,←pow_add]; congr 1; omega
    have eqn : q^4*rect (2*(w+1)) 2+q^2*rect (w+1) 1*(1-q^(w+2))=
      q^4*((rect (2*(w+1)) 1-q^w*rect (w+1) 1)+q^2*rect (2*w+1) 2)+
        q^2*rect (w+1) 1 := by rw [hp]; linear_combination -(rect (w+1) 1)*exp
    rw [eqn]
    exact nn_add (nn_mul (nn_pow _) (nn_add win (nn_mul (nn_pow _) (nn_rect _ _))))
      (nn_mul (nn_pow _) (nn_rect _ _))
  have block_three (w : ℕ) : nn (q^9*rect (2*(w+1)) 3+
      q^5*rect (2*(w+1)+2) 1*rect (w+1) 1*(1-q^(w+2))) := by
    have cross := line_cross (2*(w+1)+2) (w+1)
    have exp : q^5*q^(2*(w+1)+2+1)=q^9*q^(2*w+1) := by rw [←pow_add,←pow_add]; congr 1; omega
    have eqn : q^9*rect (2*(w+1)) 3+q^5*rect (2*(w+1)+2) 1*rect (w+1) 1*(1-q^(w+2)) =
        q^9*(rect (2*(w+1)) 3-q^(2*w+1)*rect (w+1) 1^2)+q^5*rect (w+1) 1^2 := by
      linear_combination q^5*rect (w+1) 1*cross -rect (w+1) 1^2*exp
    rw [eqn,pow_two (rect (w+1) 1)]
    have cover := rect3_cover w
    rw [pow_two (rect (w+1) 1)] at cover
    exact nn_add (nn_mul (nn_pow _) cover) (nn_mul (nn_pow _) (nn_mul (nn_rect _ _) (nn_rect _ _)))
  have row_three (w t : ℕ) : nn (U 3 (w+1) t) := by
    let k := w+1
    change nn (U 3 k t)
    have gzero (i : ℕ) : qbinom i 0=1 := by simp [qbinom]
    have a00 := stable_atom 3 k t 0 0
    have a10 := stable_atom 2 k t 1 0
    have a20 := stable_atom 1 k t 2 0
    have a11 := stable_atom 1 k t 0 1
    have a30 := stable_atom 0 k t 3 0
    have a21 := stable_atom 0 k t 1 1
    simp only [Nat.reduceAdd,Nat.reducePow,Nat.add_zero,Nat.zero_add,Nat.mul_zero,
      pow_zero,pow_one,shift0,shiftS,gzero,mul_one,one_mul] at a00 a10 a20 a11 a30 a21
    have grouped : U 3 k t = qbinom (k+3) k+
        q^(k+t)*qbinom (k+2) k*(q*rect (2*(k+2)) 1)+
        q^((k+t)*2)*qbinom (k+1) k*
          (q^4*rect (2*(k+1)) 2+q^2*rect (k+1) 1*(1-q^(k+2)))+
        q^((k+t)*3)*qbinom k k*(q^9*rect (2*k) 3+
          q^5*rect (2*k+2) 1*rect k 1*(1-q^(k+1))) := by
      rw [atoms]
      simp only [sum_range_succ,sum_range_zero,zero_add]
      rw [atom_above (show 3<2+2 by decide),atom_above (show 3<3+1 by decide),
        atom_above (show 3<3+2 by decide),atom_above (show 3<3+3 by decide),
        a00,a10,a20,a11,a30,a21]
      unfold rect
      simp only [Nat.add_comm 1 (2*(k+2)),Nat.add_comm 2 (2*(k+1)),Nat.add_comm 1 (k+1),
        Nat.add_comm 3 (2*k),Nat.add_comm 1 (2*k+2),Nat.add_comm 1 k]
      ring
    rw [grouped]
    have qpos : nn q := by simpa using nn_pow 1
    exact nn_add (nn_add (nn_add (gauss_coeff _ _) (nn_mul (nn_mul (nn_pow _) (gauss_coeff _ _))
      (nn_mul qpos (nn_rect _ _)))) (nn_mul (nn_mul (nn_pow _) (gauss_coeff _ _))
        (block_two k))) (nn_mul (nn_mul (nn_pow _) (gauss_coeff _ _)) (block_three w))
  have three_zero : nn (U 3 0 0) := by
    have eqn : U 3 0 0 = q^0+q^1+q^2+q^2+q^3+q^3+q^4+q^5+q^5+q^6+q^6+q^7+q^9 := by
      norm_num [U,qbinom,qPoch,sum_range_succ,q]
      ring
    rw [eqn]
    repeat' apply nn_add
    all_goals apply nn_pow
  have original_three (k i : ℕ) : 0 ≤ (U 3 k k).coeff i := by
    cases k with
    | zero => exact three_zero i
    | succ w => exact row_three w (w+1) i
  let ranks (n r : ℕ) : ℤ[X] := ∑ s ∈ (range n).powersetCard r, q^(∑i ∈ s,i)
  have ranksEq (n r : ℕ) : ranks n r=∑ s ∈ (range n).powersetCard r, q^(∑i ∈ s,i) := rfl
  have ranks_step (n r : ℕ) : ranks (n+1) (r+1)=ranks n (r+1)+q^n*ranks n r := by
    classical
    unfold ranks
    rw [range_add_one,powersetCard_succ_insert (notMem_range_self)]
    have outside {s : Finset ℕ} {k : ℕ} (hs : s ∈ (range n).powersetCard k) : n ∉ s :=
      fun h => notMem_range_self ((mem_powersetCard.mp hs).1 h)
    have dis : Disjoint ((range n).powersetCard (r+1)) (((range n).powersetCard r).image (insert n)) := by
      rw [Finset.disjoint_left]
      rintro _ hs hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact outside hs (mem_insert_self _ _)
    rw [sum_union dis,sum_image,mul_sum]
    · congr 1
      apply sum_congr rfl
      intro s hs
      rw [sum_insert (outside hs),pow_add]
    · intro a ha b hb eq
      simpa only [erase_insert (outside ha),erase_insert (outside hb)]
        using congrArg (fun z : Finset ℕ => z.erase n) eq
  have ranks_rect (w r : ℕ) : ranks (w+r) r=q^(r.choose 2)*rect w r := by
    induction w generalizing r with
    | zero =>
      have all := powersetCard_self (range r)
      rw [card_range] at all
      simp only [Nat.zero_add,ranks,all,sum_singleton,zero_rect,mul_one,sum_range_id,Nat.choose_two_right]
    | succ w iw =>
      induction r with
      | zero => simp [zero_rect,rect_zero,ranks]
      | succ r ir =>
        rw [show w+1+(r+1)=(w+(r+1))+1 by omega,ranks_step,iw,
          show w+(r+1)=w+1+r by omega,ir,rect_last w r,mul_add]
        have step : (r+1).choose 2=r.choose 2+r := by
          rw [Nat.choose_succ_succ,Nat.choose_one_right]; exact Nat.add_comm _ _
        rw [show q^(w+1+r)*(q^(r.choose 2)*rect (w+1) r)=
            q^((r+1).choose 2)*(q^(w+1)*rect (w+1) r) by
          rw [←mul_assoc,←mul_assoc,←pow_add,←pow_add,step]; congr 2; omega]
  let rankSets (w r d : ℕ) : Finset (Finset ℕ) :=
    ((range (w+r)).powersetCard r).filter (fun s => (∑i ∈ s,i)=d+r.choose 2)
  have rankSetsEq (w r d : ℕ) : rankSets w r d=((range (w+r)).powersetCard r).filter (fun s => (∑i ∈ s,i)=d+r.choose 2) := rfl
  have coeff_rect (w r d : ℕ) :
      (qbinom (r+w) r).coeff d = ((rankSets w r d).card : ℤ) := by
    classical
    have h := congrArg (fun p : ℤ[X] => p.coeff (d+r.choose 2)) (ranks_rect w r)
    change ((∑ s ∈ (range (w+r)).powersetCard r, q^(∑i ∈ s,i)) : ℤ[X]).coeff (d+r.choose 2)=
      (q^(r.choose 2)*rect w r).coeff (d+r.choose 2) at h
    rw [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel] at h
    rw [finsetSum_coeff] at h
    change (rect w r).coeff d=_
    rw [←h]
    simp [q,coeff_X_pow,rankSets,Finset.sum_boole,eq_comm]
  have stairs (r : ℕ) : (∑i : Fin r,i.val)=r.choose 2 := by
    induction r with
    | zero => simp
    | succ r h =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc,Fin.val_last,h,Nat.choose_succ_succ,Nat.choose_one_right]
      exact Nat.add_comm _ _
  let padded {e cap d : ℕ} (p : packed e cap d) (i : Fin (e+1)) : ℕ :=
    if hi : i.val < e then p.val.1 ⟨i.val,hi⟩ else p.val.2
  have padded_mono {e cap d : ℕ} (p : packed e cap d) : Monotone (padded p) := by
    intro i j hij
    have le : i.val ≤ j.val := hij
    by_cases hj : j.val < e
    · have hi : i.val < e := by omega
      simpa only [padded,dif_pos hi,dif_pos hj] using p.property.1.monotone
        (show (⟨i.val,hi⟩ : Fin e) ≤ ⟨j.val,hj⟩ from le)
    · by_cases hi : i.val < e
      · simpa only [padded,dif_pos hi,dif_neg hj] using p.property.2.1 ⟨i.val,hi⟩
      · simp only [padded,dif_neg hi,dif_neg hj,le_refl]
  let indexed {e cap d : ℕ} (p : packed e cap d) (i : Fin (e+1)) : ℕ := padded p i+i.val
  have indexed_strict {e cap d : ℕ} (p : packed e cap d) : StrictMono (indexed p) := by
    intro i j hij
    exact Nat.add_lt_add_of_le_of_lt (padded_mono p hij.le) hij
  have indexed_mem {e cap d : ℕ} (p : packed e cap d) :
      univ.image (indexed p) ∈ rankSets cap (e+1) d := by
    rw [rankSetsEq,mem_filter,mem_powersetCard]
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro n hn
      obtain ⟨i,_,rfl⟩ := mem_image.mp hn
      have bd : padded p i ≤ cap := by
        unfold padded
        split
        · exact (p.property.2.1 _).trans p.property.2.2.1
        · exact p.property.2.2.1
      exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt bd i.isLt)
    · rw [card_image_of_injective _ (indexed_strict p).injective,card_univ,Fintype.card_fin]
    · rw [sum_image (fun _ _ _ _ h => (indexed_strict p).injective h)]
      simp only [indexed,sum_add_distrib,stairs]
      congr 1
      rw [Fin.sum_univ_castSucc]
      simpa [padded] using p.property.2.2.2
  let rankEmbed (e cap d : ℕ) : packed e cap d ↪ {s // s ∈ rankSets cap (e+1) d} := {
    toFun p := ⟨univ.image (indexed p),indexed_mem p⟩
    inj' := by
      intro u v h
      have same := congrArg Subtype.val h
      change univ.image (indexed u)=univ.image (indexed v) at same
      let s := univ.image (indexed v)
      have scard : s.card=e+1 := by
        rw [show s=univ.image (indexed v) by rfl,card_image_of_injective _ (indexed_strict v).injective]
        simp
      have equality : indexed u=indexed v :=
        (s.orderEmbOfFin_unique scard (fun i => by dsimp only [s]; rw [←same]; exact mem_image_of_mem _ (mem_univ i))
          (indexed_strict u)).trans
        (s.orderEmbOfFin_unique scard (fun i => mem_image_of_mem _ (mem_univ i)) (indexed_strict v)).symm
      apply Subtype.ext
      apply Prod.ext
      · funext i
        have hi := congrFun equality i.castSucc
        simpa [indexed,padded,i.isLt] using hi
      · have hi := congrFun equality (Fin.last e)
        simpa [indexed,padded] using hi
  }
  have box_coeff (e cap d base width : ℕ)
      (lower : (e+1)*(base+e*width) ≤ d) (upper : d ≤ cap+e*base) :
      (width^e : ℕ) ≤ (qbinom (e+1+cap) (e+1)).coeff d := by
    obtain ⟨box⟩ := pack_middle e cap d base width lower upper
    have le := Fintype.card_le_of_embedding (box.trans (rankEmbed e cap d))
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at le
    rw [coeff_rect]
    exact_mod_cast le
  have rect_degree (w r : ℕ) : (rect w r).natDegree ≤ w*r := by
    induction w generalizing r with
    | zero => simp [zero_rect,rect_zero]
    | succ w iw =>
      induction r with
      | zero => simp [zero_rect,rect_zero]
      | succ r ir =>
        rw [rect_first]
        apply (natDegree_add_le _ _).trans
        refine max_le ?_ ?_
        · exact ir.trans (Nat.mul_le_mul_left _ (by omega))
        · apply (natDegree_mul_le).trans
          rw [natDegree_X_pow]
          have h := Nat.add_le_add_left (iw (r+1)) (r+1)
          rw [show (w+1)*(r+1)=(r+1)+w*(r+1) by ring]
          exact h
  have rect_reflect (w r : ℕ) : (rect w r).reflect (w*r)=rect w r := by
    induction w generalizing r with
    | zero => simp [zero_rect,rect_zero]
    | succ w iw =>
      induction r with
      | zero => simp [zero_rect,rect_zero]
      | succ r ir =>
        have left := reflect_mul (1 : ℤ[X]) (rect (w+1) r)
          (F := w+1) (by simp) (rect_degree _ _)
        simp only [one_mul,reflect_one,ir] at left
        have right := reflect_mul (q^(r+1)) (rect w (r+1))
          (F := r+1) (by simp [zero_rect,rect_zero,q]) (rect_degree _ _)
        simp only [q,reflect_monomial,revAt_le (le_refl _),Nat.sub_self,pow_zero,one_mul,iw] at right
        conv_lhs => rw [rect_first,reflect_add]
        rw [show (w+1)*(r+1)=w+1+(w+1)*r by ring,left,
          show w+1+(w+1)*r=r+1+w*(r+1) by ring,right,rect_last,add_comm]
  have complement_coeff (w r d : ℕ) (hd : d ≤ w*r) :
      (rect w r).coeff d=(rect w r).coeff (w*r-d) := by
    have h := congrArg (fun p : ℤ[X] => p.coeff d) (rect_reflect w r)
    simpa only [coeff_reflect,revAt_le hd] using h.symm
  have lower_half (e h m : ℕ) (big : 16*(e+1)^2 ≤ h)
      (lo : h ≤ 2*m) (hi : m ≤ (e+1)*h) :
      ((h/(8*(e+1)^2))^e : ℕ) ≤ (rect (2*h) (e+1)).coeff m := by
    let s := e+1
    let a := m/s
    let L := h/(8*s^2)
    have spos : 0<s := Nat.succ_pos _
    have mul_lo : L*(8*s^2) ≤ h := Nat.div_mul_le_self _ _
    have esL : e*L ≤ a := by
      apply (Nat.le_div_iff_mul_le spos).mpr
      dsimp only [s] at mul_lo ⊢
      nlinarith
    have a_le : a ≤ h := by
      exact Nat.le_of_mul_le_mul_right ((Nat.div_mul_le_self m s).trans
        (by simpa only [s,Nat.mul_comm h] using hi : m ≤ h*s)) spos
    have m_lt : m < (a+1)*s := Nat.lt_of_not_ge
      (fun wrong => Nat.not_succ_le_self a ((Nat.le_div_iff_mul_le spos).mpr wrong))
    have bound : a+e*(e*L)+e ≤ 2*h := by
      dsimp only [s] at mul_lo
      nlinarith
    have hlow : s*(a-e*L+e*L) ≤ m := by
      rw [Nat.sub_add_cancel esL,Nat.mul_comm]
      exact Nat.div_mul_le_self _ _
    have hupp : m ≤ 2*h+e*(a-e*L) := by
      have eq : e*(a-e*L)+e*(e*L)=e*a := by rw [←Nat.mul_add,Nat.sub_add_cancel esL]
      dsimp only [s] at m_lt
      nlinarith
    exact box_coeff e (2*h) m (a-e*L) L hlow hupp
  have middle_gaussian (e h d : ℕ) (big : 16*(e+1)^2 ≤ h)
      (lo : h < d) (hi : d+2*h < (e+1)^2+2*h*(e+1)) :
      ((h/(8*(e+1)^2))^e : ℕ) ≤
        (q^((e+1)^2)*rect (2*h) (e+1)).coeff d := by
    have sq : (e+1)^2 ≤ d := by omega
    rw [coeff_X_pow_mul',if_pos sq]
    let n := d-(e+1)^2
    have nd : n+(e+1)^2=d := Nat.sub_add_cancel sq
    by_cases small : n ≤ (e+1)*h
    · exact lower_half e h n big (by omega) small
    · have nle : n ≤ (2*h)*(e+1) := by omega
      change (_ : ℤ) ≤ (rect (2*h) (e+1)).coeff n
      rw [complement_coeff _ _ _ nle]
      apply lower_half e h _ big
      · omega
      · rw [show 2*h*(e+1)=2*((e+1)*h) by ring]
        omega
  let eraseOne (w r d : ℕ) :
      {s // s ∈ rankSets w (r+1) d} ↪ {s // s ∈ (range (w+(r+1))).powersetCard r} := by
    classical
    let src := {s // s ∈ rankSets w (r+1) d}
    have spec (x : src) := (mem_filter.mp x.property)
    have shape (x : src) := mem_powersetCard.mp (spec x).1
    have ne (x : src) : x.val.Nonempty := card_pos.mp (by rw [(shape x).2]; omega)
    let key (x : src) := x.val.max' (ne x)
    have inside (x : src) : key x ∈ x.val := max'_mem _ _
    let rest (x : src) := x.val.erase (key x)
    have rest_ok (x : src) : rest x ∈ (range (w+(r+1))).powersetCard r := by
      rw [mem_powersetCard]
      exact ⟨(erase_subset _ _).trans (shape x).1,by
        dsimp only [rest]; rw [card_erase_of_mem (inside x),(shape x).2]; omega⟩
    refine ⟨fun x => ⟨rest x,rest_ok x⟩,?_⟩
    intro x y eq
    have same := congrArg Subtype.val eq
    change rest x=rest y at same
    have total (v : src) : (∑i ∈ rest v,i)+key v = d+(r+1).choose 2 :=
      (sum_erase_add _ _ (inside v)).trans (spec v).2
    have c1 := total x
    have c2 := total y
    rw [same] at c1
    have keys : key x=key y := by omega
    apply Subtype.ext
    calc
      x.val = insert (key x) (rest x) := (insert_erase (inside x)).symm
      _ = insert (key y) (rest y) := by rw [same,keys]
      _ = y.val := insert_erase (inside y)
  have gaussian_upper (w r d : ℕ) : (rect w (r+1)).coeff d ≤ ((w+(r+1))^r : ℕ) := by
    change (qbinom (r+1+w) (r+1)).coeff d ≤ _
    rw [coeff_rect]
    have h := Fintype.card_le_of_embedding (eraseOne w r d)
    simp only [Fintype.card_coe,card_powersetCard,card_range] at h
    exact_mod_cast h.trans (Nat.choose_le_pow _ _)
  let capped (f : ℤ[X]) (bound : ℤ) : Prop := ∀ d, |f.coeff d| ≤ bound
  have cap_shift {f : ℤ[X]} {bound : ℤ} (h : capped f bound) (e : ℕ) :
      capped (q^e*f) bound := by
    intro d
    rw [coeff_X_pow_mul']
    split
    · exact h _
    · simpa only [abs_zero] using (abs_nonneg _).trans (h 0)
  have cap_gauss_mul {f : ℤ[X]} {bound : ℤ} (h : capped f bound) (w r : ℕ) :
      capped (rect w r*f) (((w+r).choose r : ℤ)*bound) := by
    classical
    intro d
    have shift_eq : (q^(r.choose 2)*(rect w r*f)).coeff (d+r.choose 2)=(rect w r*f).coeff d := by
      rw [coeff_X_pow_mul',if_pos (by omega),Nat.add_sub_cancel]
    rw [←shift_eq,←mul_assoc,←ranks_rect,ranksEq,sum_mul,finsetSum_coeff]
    calc
      _ ≤ ∑ s ∈ (range (w+r)).powersetCard r, |(q^(∑i ∈ s,i)*f).coeff (d+r.choose 2)| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s ∈ (range (w+r)).powersetCard r,bound :=
        sum_le_sum (fun s _ => cap_shift h _ _)
      _ = _ := by simp
  have cap_difference {f : ℤ[X]} {bound : ℤ} (h : capped f bound) (e : ℕ) :
      capped (f*(1-q^e)) (2*bound) := by
    intro d
    rw [mul_sub,mul_one,mul_comm f,coeff_sub]
    calc
      _ ≤ |f.coeff d|+|(q^e*f).coeff d| := abs_sub _ _
      _ ≤ bound+bound := add_le_add (h _) (cap_shift h _ _)
      _ = _ := by ring
  have cap_shiftedFac {f : ℤ[X]} {bound : ℤ} (h : capped f bound) (y m : ℕ) :
      capped (f*shiftedFac y m) (2^m*bound) := by
    induction m with
    | zero => simpa [shift0,shiftS] using h
    | succ m ih =>
      rw [shiftS,←mul_assoc,pow_succ]
      convert cap_difference ih (y+m+1) using 1 <;> ring
  have signed_gaussian (b h v : ℕ) :
      let m := v+1
      let f := q^((b+m)^2+m^2)*rect (2*h+2*m) b*rect h m*shiftedFac h m
      capped f (2^m*((2*h+2*m+b).choose b : ℤ)*(h+m)^v) := by
    dsimp only
    have hg : capped (rect h (v+1)) (((h+(v+1))^v : ℕ) : ℤ) := by
      intro d
      rw [abs_of_nonneg (nn_rect _ _ _)]
      exact gaussian_upper _ _ _
    have both := cap_gauss_mul hg (2*h+2*(v+1)) b
    have shift := cap_shift both ((b+(v+1))^2+(v+1)^2)
    have signed := cap_shiftedFac shift h (v+1)
    rw [←mul_assoc] at signed
    convert signed using 1 <;> simp only [Nat.cast_pow,Nat.cast_add,mul_assoc] <;> rfl
  let blockTerm (b h m : ℕ) : ℤ[X] :=
    q^((b+m)^2+m^2)*rect (2*h+2*m) b*rect h m*shiftedFac h m
  have blockTermEq (b h m : ℕ) : blockTerm b h m=q^((b+m)^2+m^2)*rect (2*h+2*m) b*rect h m*shiftedFac h m := rfl
  let block (s h : ℕ) : ℤ[X] := ∑ m ∈ range (s/2+1), blockTerm (s-2*m) h m
  have blockEq (s h : ℕ) : block s h=∑ m ∈ range (s/2+1),blockTerm (s-2*m) h m := rfl
  have regroup_one (r k t b m : ℕ) :
      atom (r+b+2*m) k t (b+m) m=q^((k+t)*(b+2*m))*qbinom (k+r) k*
        blockTerm b (k+r) m := by
    rw [stable_atom,blockTermEq,rectEq,rectEq]
    rw [show b+(2*(k+r)+2*m)=2*(k+r)+b+2*m by omega,
      show m+(k+r)=(k+r)+m by omega]
  have grouped (n k t : ℕ) : U n k t =
      ∑ s ∈ range (n+1), q^((k+t)*s)*qbinom (k+(n-s)) k*block s (k+(n-s)) := by
    classical
    let outer : Finset (Σ _ : ℕ, ℕ) := (range (n+1)).sigma (fun j => range (j+1))
    let valid := outer.filter (fun a => a.1+a.2≤n)
    let dest : Finset (Σ _ : ℕ, ℕ) := (range (n+1)).sigma (fun s => range (s/2+1))
    let A := fun p : (Σ _ : ℕ, ℕ) => atom n k t p.1 p.2
    let B := fun p : (Σ _ : ℕ, ℕ) => q^((k+t)*p.1)*qbinom (k+(n-p.1)) k*
      blockTerm (p.1-2*p.2) (k+(n-p.1)) p.2
    have first : U n k t=∑p ∈ valid,A p := by
      rw [atoms,Finset.sum_sigma',show valid=outer.filter (fun a => a.1+a.2≤n) by rfl,sum_filter]
      apply sum_congr rfl
      intro p hp
      by_cases good : p.1+p.2≤n
      · simp only [if_pos good,A]
      · simp only [if_neg good,atom_above (by omega : n<p.1+p.2)]
    have second : (∑p ∈ valid,A p)=∑p ∈ dest,B p := by
      refine sum_bij' (fun p _ => ⟨p.1+p.2,p.2⟩)
        (fun p _ => ⟨p.1-p.2,p.2⟩) ?_ ?_ ?_ ?_ ?_
      · rintro ⟨j,m⟩ hp
        simp only [valid,outer,mem_filter,mem_sigma,mem_range] at hp
        simp only [dest,mem_sigma,mem_range]
        constructor <;> omega
      · rintro ⟨s,m⟩ hp
        simp only [dest,mem_sigma,mem_range] at hp
        simp only [valid,outer,mem_filter,mem_sigma,mem_range]
        refine ⟨⟨?_,?_⟩,?_⟩ <;> omega
      · rintro ⟨j,m⟩ hp
        simp
      · rintro ⟨s,m⟩ hp
        simp only [dest,mem_sigma,mem_range] at hp
        have hm : m ≤ s := by omega
        simp only [Nat.sub_add_cancel hm]
      · rintro ⟨j,m⟩ hp
        simp only [valid,outer,mem_filter,mem_sigma,mem_range] at hp
        let r := n-(j+m)
        let b := j-m
        have h := regroup_one r k t b m
        have en : r+b+2*m=n := by dsimp [r,b]; omega
        have ej : b+m=j := by dsimp [b]; omega
        have es : b+2*m=j+m := by dsimp [b]; omega
        have eb : j+m-2*m=b := by dsimp [b]; omega
        rw [en,ej,es] at h
        simpa only [A,B,eb] using h
    rw [first,second]
    dsimp only [dest,B,block]
    simp only [mul_sum,Finset.sum_sigma']
  have low_shift (f : ℤ[X]) (h m d : ℕ) (hd : d ≤ h) :
      (f*shiftedFac h m).coeff d=f.coeff d := by
    induction m with
    | zero => simp [shift0,shiftS]
    | succ m ih =>
      rw [shiftS,←mul_assoc,mul_sub,mul_one,mul_comm _ (q^_),coeff_sub,coeff_X_pow_mul',
        if_neg (by omega),sub_zero,ih]
  have low_term (b h m d : ℕ) (hd : d ≤ h) : 0 ≤ (blockTerm b h m).coeff d := by
    unfold blockTerm
    rw [low_shift _ _ _ _ hd]
    exact nn_mul (nn_mul (nn_pow _) (nn_rect _ _)) (nn_rect _ _) _
  have dm {f g : ℤ[X]} {a b : ℕ} (hf : f.natDegree ≤ a) (hg : g.natDegree ≤ b) :
      (f*g).natDegree ≤ a+b := natDegree_mul_le.trans (Nat.add_le_add hf hg)
  have facDegree (h m : ℕ) : (shiftedFac h m).natDegree ≤ m*(h+m) := by
    induction m with
    | zero => simp [shift0,shiftS]
    | succ m ih =>
      rw [shiftS]
      have p : (1-q^(h+m+1)).natDegree ≤ h+m+1 := (natDegree_sub_le _ _).trans (by simp [q])
      have e := dm ih p
      exact e.trans (by nlinarith)
  have term_degree (b h m : ℕ) : (blockTerm b h m).natDegree+2*h*m+m^2 ≤ (b+2*m)^2+2*h*(b+2*m) := by
    have p : (q^((b+m)^2+m^2)).natDegree ≤ (b+m)^2+m^2 := by simp [q]
    have deg := dm (dm (dm p (rect_degree (2*h+2*m) b)) (rect_degree h m)) (facDegree h m)
    unfold blockTerm
    have hdegree : ((b+m)^2+m^2+(2*h+2*m)*b+h*m+m*(h+m))+2*h*m+m^2 =
        (b+2*m)^2+2*h*(b+2*m) := by ring
    exact (Nat.add_le_add_right (Nat.add_le_add_right deg _) _).trans hdegree.le
  have uniform_signed (s h v : ℕ) (hv : v < s/2) (big : 16*s^2 ≤ h) :
      capped (blockTerm (s-2*(v+1)) h (v+1)) (((2^s*(4*h)^(s-2) : ℕ)) : ℤ) := by
    let b := s-2*(v+1)
    have bs : b+2*(v+1)=s := by dsimp [b]; omega
    have sh : s ≤ h := by nlinarith
    have hbase : 2*h+2*(v+1)+b ≤ 4*h := by omega
    have vbase : h+(v+1) ≤ 4*h := by omega
    have cp : (2*h+2*(v+1)+b).choose b ≤ (4*h)^b :=
      (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hbase _)
    have pb : ((2*h+2*(v+1)+b).choose b)*(h+(v+1))^v ≤ (4*h)^(s-2) := by
      calc
        _ ≤ (4*h)^b*(4*h)^v := Nat.mul_le_mul cp (Nat.pow_le_pow_left vbase _)
        _ = (4*h)^(b+v) := (pow_add _ _ _).symm
        _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)
    intro d
    have raw := signed_gaussian b h v d
    apply raw.trans
    have hn : 2^(v+1)*((2*h+2*(v+1)+b).choose b)*(h+(v+1))^v ≤ 2^s*(4*h)^(s-2) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (by omega)) pb
    exact_mod_cast hn
  have large_count (s h : ℕ) (hs : 2 ≤ s) (big : 16*s^2 ≤ h)
      (enough : s*2^s*(64*s^2)^(s-2) ≤ h/(8*s^2)) :
      s*(2^s*(4*h)^(s-2)) ≤ (h/(8*s^2))^(s-1) := by
    let L := h/(8*s^2)
    have pos : 0 < 8*s^2 := by positivity
    have Lpos : 1 ≤ L := (Nat.le_div_iff_mul_le pos).mpr (by nlinarith)
    have upper : h < (L+1)*(8*s^2) := Nat.lt_of_not_ge
      (fun wrong => Nat.not_succ_le_self L ((Nat.le_div_iff_mul_le pos).mpr wrong))
    have rescale : 4*h ≤ 64*s^2*L := by nlinarith [Nat.mul_le_mul_right (8*s^2) Lpos]
    calc
      _ ≤ s*(2^s*(64*s^2*L)^(s-2)) :=
        Nat.mul_le_mul_left s (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left rescale _))
      _ = (s*2^s*(64*s^2)^(s-2))*L^(s-2) := by rw [mul_pow]; ring
      _ ≤ L*L^(s-2) := Nat.mul_le_mul_right _ enough
      _ = _ := by change L*L^(s-2)=L^(s-1); rw [show s-1=(s-2)+1 by omega,pow_succ]; ring
  have zero_term (s h : ℕ) : blockTerm s h 0=q^(s^2)*rect (2*h) s := by
    simp [zero_rect,rect_zero,blockTerm,shift0,shiftS]
  have block_pos (s h : ℕ) (big : 16*s^2 ≤ h)
      (enough : s*2^s*(64*s^2)^(s-2) ≤ h/(8*s^2)) : nn (block s h) := by
    intro d
    by_cases small : s < 2
    · have half : s/2=0 := by omega
      simp only [block,half,sum_range_succ,sum_range_zero,zero_add,Nat.mul_zero,Nat.sub_zero,zero_term]
      exact nn_mul (nn_pow _) (nn_rect _ _) _
    by_cases low : d ≤ h
    · rw [blockEq,finsetSum_coeff]
      exact sum_nonneg (fun m _ => low_term _ _ _ _ low)
    by_cases high : s^2+2*h*s ≤ d+2*h
    · rw [blockEq,finsetSum_coeff]
      apply sum_nonneg
      intro m hm
      have mm := mem_range.mp hm
      by_cases mz : m=0
      · subst m
        rw [Nat.mul_zero,Nat.sub_zero,zero_term]
        exact nn_mul (nn_pow _) (nn_rect _ _) _
      · have deg := term_degree (s-2*m) h m
        rw [Nat.sub_add_cancel (by omega)] at deg
        have z : (blockTerm (s-2*m) h m).natDegree < d := by
          have hm1 : 1 ≤ m := by omega
          have hscale := Nat.mul_le_mul_left (2*h) hm1
          have hm2 : 0 < m^2 := by positivity
          omega
        rw [coeff_eq_zero_of_natDegree_lt z]
    · have mid := middle_gaussian (s-1) h d (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using big)
          (by omega) (by simpa only [Nat.sub_add_cancel (by omega : 1 ≤ s)] using Nat.lt_of_not_ge high)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ s)] at mid
      let C := 2^s*(4*h)^(s-2)
      have middle : ((s*C : ℕ) : ℤ) ≤ (blockTerm s h 0).coeff d := by
        rw [zero_term]
        have c := large_count s h (by omega) big enough
        exact (Nat.cast_le.mpr c).trans mid
      have rest : -((s*C : ℕ) : ℤ) ≤ ∑v ∈ range (s/2),(blockTerm (s-2*(v+1)) h (v+1)).coeff d := by
        calc
          _ ≤ -(((s/2)*C : ℕ) : ℤ) := by exact neg_le_neg (by exact_mod_cast Nat.mul_le_mul_right C (Nat.div_le_self s 2))
          _ = ∑_v ∈ range (s/2),-(C : ℤ) := by simp
          _ ≤ _ := sum_le_sum (fun v hv => (abs_le.mp (uniform_signed s h v (mem_range.mp hv) big d)).1)
      rw [blockEq,sum_range_succ',coeff_add,finsetSum_coeff,Nat.mul_zero,Nat.sub_zero]
      omega
  let cutoff (n : ℕ) := (128*(n+1)^2)^(n+1)
  have sufficient (n s h : ℕ) (hs : 2 ≤ s) (sn : s ≤ n) (hk : cutoff n ≤ h) :
      16*s^2 ≤ h ∧ s*2^s*(64*s^2)^(s-2) ≤ h/(8*s^2) := by
    have spos : 0 < s := by omega
    have core : (128*s^2)^s ≤ h := by
      refine (Nat.pow_le_pow_left (Nat.mul_le_mul_left 128 (Nat.pow_le_pow_left (by omega : s ≤ n+1) 2)) s).trans ?_
      exact (Nat.pow_le_pow_right (by positivity) (by omega : s ≤ n+1)).trans hk
    have pos : 0 < 8*s^2 := by positivity
    constructor
    · have first : (128*s^2)^1 ≤ (128*s^2)^s := Nat.pow_le_pow_right (by positivity) (by omega)
      rw [pow_one] at first
      omega
    · apply (Nat.le_div_iff_mul_le pos).mpr
      apply le_trans _ core
      have size : s*(8*s^2) ≤ (64*s^2)^2 := by
        nlinarith [Nat.mul_le_mul (by omega : 1 ≤ s) (by omega : 1 ≤ s),Nat.mul_le_mul_left
          (8*s^3) (by omega : 1 ≤ s)]
      calc
        _ = (2^s*(64*s^2)^(s-2))*(s*(8*s^2)) := by ring
        _ ≤ (2^s*(64*s^2)^(s-2))*(64*s^2)^2 := Nat.mul_le_mul_left _ size
        _ = 2^s*(64*s^2)^s := by rw [Nat.mul_assoc,←pow_add,Nat.sub_add_cancel hs]
        _ = _ := by rw [←mul_pow]; congr 1; ring
  have stable_all (n k t : ℕ) (hk : cutoff n ≤ k) : nn (U n k t) := by
    rw [grouped]
    intro d
    rw [finsetSum_coeff]
    apply sum_nonneg
    intro s hs
    have sn : s ≤ n := by have := mem_range.mp hs; omega
    have pos : nn (block s (k+(n-s))) := by
      by_cases small : s < 2
      · have half : s/2=0 := by omega
        simp only [block,half,sum_range_succ,sum_range_zero,zero_add,Nat.mul_zero,Nat.sub_zero,zero_term]
        exact nn_mul (nn_pow _) (nn_rect _ _)
      · obtain ⟨big,enough⟩ := sufficient n s (k+(n-s)) (by omega) sn (by omega)
        exact block_pos _ _ big enough
    exact nn_mul (nn_mul (nn_pow _) (gauss_coeff _ _)) pos _
  have stable_original (n k i : ℕ) (hk : (128*(n+1)^2)^(n+1) ≤ k) :
      0 ≤ (U n k k).coeff i := stable_all n k k hk i
  have fac_prod (h m : ℕ) : shiftedFac h m=∏ a ∈ range m,(1-q^(h+a+1)) := by
    induction m with
    | zero => simp [shift0,shiftS]
    | succ m ih => rw [shiftS,prod_range_succ,ih]
  refine ⟨fun n k t i hk => stable_all n k t hk i, original_three, ?_⟩
  intro n k
  dsimp only
  rw [grouped,←sum_add_distrib]
  apply sum_congr rfl
  intro s hs
  rw [blockEq,sum_range_succ',Nat.mul_zero,Nat.sub_zero,zero_term,add_comm,mul_add]
  simp only [rect,blockTerm,fac_prod,q]
  exact add_comm _ _

theorem main : H1 → H2 → type_of% @OMA.S_mo_85863.main := by
  intro small large n k i
  by_cases hlo : i ≤ n+5*k
  · exact Previous.lower_edge n k k i (by omega)
  by_cases hhi : n*(n+4*k) ≤ i+2*k
  · exact Previous.upper_edge n k i hhi
  by_cases hn : n < 4
  · interval_cases n
    · simp at hhi
    · simp at hhi; omega
    · exact Previous.row_two _ _
    · exact proven.2.1 _ _
  by_cases hk : (128*(n+1)^2)^(n+1) ≤ k
  · exact proven.1 n k k i hk
  by_cases short : k < n
  · have eqn := Previous.transfer n k k
    have pure : (∑ s ∈ range (k+1), if s ≤ n then
          qbinom k s*X^((n-s)*(k-s))*(∏ a ∈ range s,(1-X^(k+1+a)))*U (n-s) (k+s) 0 else 0) =
        ∑ s ∈ range (k+1),
          qbinom k s*X^((n-s)*(k-s))*(∏ a ∈ range s,(1-X^(k+1+a)))*U (n-s) (k+s) 0 := by
      apply sum_congr rfl
      intro s hs
      have := mem_range.mp hs
      rw [if_pos (by omega)]
    rw [eqn,pure]
    exact small n k i (by omega) short (by omega) (by omega)
  · have eqn := proven.2.2 n k
    have bound := large n k i (by omega) (by omega) (by omega) (by omega) (by omega)
    dsimp only at eqn bound
    rw [eqn,coeff_add]
    omega

end OMA.R_mo_85863_R2
end
