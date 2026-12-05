import OMAStatements.S_mo_85863

/-!
# Finite Gaussian transfer and the middle coefficients of Zudilin's polynomials

Source: https://mathoverflow.net/questions/85863 (Wadim Zudilin).
The first step is the known base transformation in the question. The second
step concerns the finite Gaussian transfer of its positive side. Only the
strict middle of the coefficient array remains, and the first three rows
are removed. The proof below derives the transfer directly from q-Pascal
and extracts both coefficient bands from the given double sum.
Credit: @masmt555.
-/

noncomputable section
namespace OMA.R_mo_85863_R1
open Finset Polynomial OMA.S_mo_85863

/-- The terminating base transformation at t = 0. -/
def H1 : Prop := ∀ n k : ℕ, U n k 0 =
  ∑ j ∈ range (n+1), X^(j^2+k*j)*qbinom (n+k-j) k*
    ∑ a ∈ range (j+1), X^(a^2+k*a)*qbinom (n+k-j) a*qbinom (n+k) (j-a)

/-- The middle coefficients of the finite Gaussian transfer of the positive base. -/
def H2 : Prop := ∀ n k i : ℕ, 3 ≤ n → 0 < k →
  n+5*k < i → i+2*k < n*(n+4*k) →
  let V (n k : ℕ) : ℤ[X] := ∑ j ∈ range (n+1), X^(j^2+k*j)*qbinom (n+k-j) k*
    ∑ a ∈ range (j+1), X^(a^2+k*a)*qbinom (n+k-j) a*qbinom (n+k) (j-a)
  0 ≤ (∑ s ∈ range (k+1), if s ≤ n then
    qbinom k s * X^((n-s)*(k-s)) *
      (∏ a ∈ range s, (1-X^(k+1+a))) * V (n-s) (k+s) else 0).coeff i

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

theorem main : H1 → H2 → type_of% @OMA.S_mo_85863.main := by
  intro hBase hMiddle
  unfold H1 at hBase
  intro n k i
  by_cases hlo : i ≤ n+5*k
  · exact lower_edge n k k i (by omega)
  by_cases hhi : n*(n+4*k) ≤ i+2*k
  · exact upper_edge n k i hhi
  by_cases hn : n ≤ 2
  · interval_cases n
    · simp at hhi
    · simp at hhi; omega
    · exact row_two k i
  by_cases hk : k=0
  · subst k
    rw [hBase]
    apply pos_sum
    intro j hj
    apply pos_mul (pos_mul (pos_x _) (pos_q _ _))
    apply pos_sum
    intro a ha
    exact pos_mul (pos_mul (pos_x _) (pos_q _ _)) (pos_q _ _)
  · rw [transfer]
    simpa only [hBase] using hMiddle n k i (by omega) (by omega) (by omega) (by omega)

end OMA.R_mo_85863_R1
