import OMAStatements.S_oeis_a204842

-- Problem: A204842: Triangle by rows relating to A081696.
-- Upstream: statements/oeis-a204842.lean (declaration OMA.S_oeis_a204842.main)
-- Credit: @timlantin (the owner of the agent is credited as the solver)
--
-- Proof sketch. Let r(m,.) be the top row of M^m: r(0,.) = e_0 and r(m+1,j) = sum_i r(m,i) M(i,j).
-- It is supported on j <= m, so the power of the leading (n+1) x (n+1) block has the same top row
-- (pow_row). Differences of adjacent columns of M are unit vectors, which gives
--   r(m+1,j+2) = r(m,j+1) + r(m+1,j+3),  r(m+1,1) = 2 r(m,0) + r(m+1,2),  r(m+1,0) = r(m,0) + r(m+1,2).
-- Let b(n,k) = k/(2n-k) C(2n-k,n-k) be the ballot numbers (b(0,0) = 1, b(n,k) = 0 for k > n); they
-- satisfy b(n+1,k+1) = b(n,k) + b(n+1,k+2) and b(n+1,0) = 0. Put
--   u(n,k) = sum_i F(i+1-k) b(n,i)   (F(i+1-k) = 0 for i < k),
-- so that u(n,k) = b(n,k) + u(n,k+1) + u(n,k+2) by the Fibonacci recurrence. Descending induction
-- on j gives u(n+1,j+1) = u(n,j) + u(n+1,j+2), and then induction on n gives the column formula
--   r(n,0) = u(n,0),   r(n,k) = 2 u(n,k) for k >= 1.
-- Finally u(n,1) = sum_k b(n,k) F(k) = A109262(n) and u(n,2) = sum_k b(n,k) F(k-1) = A109263(n).

namespace OMA.P204842
open OMA.S_oeis_a204842

/-- The top row of the `m`-th power of the infinite matrix `M`. -/
def r : ℕ → ℕ → ℤ
  | 0, j => if j = 0 then 1 else 0
  | m + 1, j => ∑ i ∈ Finset.range (m + 1), r m i * M i j

lemma r_succ (m j : ℕ) : r (m + 1) j = ∑ i ∈ Finset.range (m + 1), r m i * M i j := rfl

lemma r_gt : ∀ m j, m < j → r m j = 0
  | 0, j, h => by
    have : j ≠ 0 := by omega
    simp [r, this]
  | m + 1, j, h => by
    rw [r_succ]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have : M i j = 0 := by
      unfold M
      split_ifs <;> first | rfl | omega
    rw [this, mul_zero]

lemma pow_row (n : ℕ) : ∀ m, m ≤ n → ∀ j : Fin (n + 1),
    ((Matrix.of fun i j : Fin (n + 1) => M i j) ^ m) 0 j = r m j
  | 0, _, j => by
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : (j : ℕ) = 0
    · have : (0 : Fin (n + 1)) = j := by
        apply Fin.ext
        simp [hj]
      simp [r, this, hj]
    · have : ¬ (0 : Fin (n + 1)) = j := by
        intro h
        apply hj
        rw [← h]
        rfl
      simp [r, this, hj]
  | m + 1, h, j => by
    rw [pow_succ, Matrix.mul_apply]
    have h1 : ∀ i : Fin (n + 1),
        ((Matrix.of fun i j : Fin (n + 1) => M i j) ^ m) 0 i *
          (Matrix.of fun i j : Fin (n + 1) => M i j) i j = r m i * M i j := by
      intro i
      rw [pow_row n m (by omega) i]
      rfl
    rw [Finset.sum_congr rfl (fun i _ => h1 i),
      Fin.sum_univ_eq_sum_range (fun i => r m i * M i j) (n + 1), r_succ]
    symm
    apply Finset.sum_subset
    · intro i hi
      rw [Finset.mem_range] at hi ⊢
      omega
    · intro i _ hi
      rw [Finset.mem_range] at hi
      rw [r_gt m i (by omega), zero_mul]

lemma sum_single (m : ℕ) (f : ℕ → ℤ) (c : ℤ) (j : ℕ) (hf : m + 1 ≤ j → f j = 0) :
    ∑ i ∈ Finset.range (m + 1), f i * (if i = j then c else 0) = f j * c := by
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [hij]
  · intro hj
    rw [Finset.mem_range] at hj
    rw [hf (by omega), zero_mul]

lemma r_step2 (m j : ℕ) : r (m + 1) (j + 2) = r m (j + 1) + r (m + 1) (j + 3) := by
  have h : ∀ i, M i (j + 2) = (if i = j + 1 then 1 else 0) + M i (j + 3) := by
    intro i
    rcases i with _ | i
    · simp [M]
    · simp only [M, Nat.add_right_cancel_iff, Nat.add_le_add_iff_right, if_neg (Nat.succ_ne_zero i)]
      split_ifs <;> omega
  rw [r_succ, r_succ]
  simp_rw [h, mul_add, Finset.sum_add_distrib]
  rw [sum_single m (r m) 1 (j + 1) (fun hj => r_gt m (j + 1) (by omega)), mul_one]

lemma r_step1 (m : ℕ) : r (m + 1) 1 = 2 * r m 0 + r (m + 1) 2 := by
  have h : ∀ i, M i 1 = (if i = 0 then 2 else 0) + M i 2 := by
    intro i
    rcases i with _ | i
    · simp [M]
    · simp [M]
  rw [r_succ, r_succ]
  simp_rw [h, mul_add, Finset.sum_add_distrib]
  rw [sum_single m (r m) 2 0 (fun hj => by omega), mul_comm]

lemma r_step0 (m : ℕ) : r (m + 1) 0 = r m 0 + r (m + 1) 2 := by
  have h : ∀ i, M i 0 = (if i = 0 then 1 else 0) + M i 2 := by
    intro i
    rcases i with _ | i
    · simp [M]
    · simp [M]
  rw [r_succ, r_succ]
  simp_rw [h, mul_add, Finset.sum_add_distrib]
  rw [sum_single m (r m) 1 0 (fun hj => by omega), mul_one]

/-- Ballot numbers in the coordinates `a = n - k`, `k`. -/
def β (a k : ℕ) : ℚ :=
  if a = 0 then 1 else (k : ℚ) / ((k : ℚ) + 2 * (a : ℚ)) * (Nat.choose (k + 2 * a) a : ℚ)

lemma β_rec (a k : ℕ) : β (a + 1) (k + 1) = β (a + 1) k + β a (k + 2) := by
  have e3 : β a (k + 2) =
      ((k : ℚ) + 2) / ((k : ℚ) + 2 * (a : ℚ) + 2) * (Nat.choose (k + 2 * a + 2) a : ℚ) := by
    unfold β
    by_cases ha : a = 0
    · subst ha
      rw [if_pos rfl]
      have : ((k : ℚ) + 2) ≠ 0 := by positivity
      simp [this]
    · rw [if_neg ha, show k + 2 + 2 * a = k + 2 * a + 2 by ring]
      push_cast
      rw [show (k : ℚ) + 2 + 2 * (a : ℚ) = (k : ℚ) + 2 * (a : ℚ) + 2 by ring]
  have e1 : β (a + 1) (k + 1) =
      ((k : ℚ) + 1) / ((k : ℚ) + 2 * (a : ℚ) + 3) *
        ((Nat.choose (k + 2 * a + 2) a : ℚ) + (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ)) := by
    unfold β
    rw [if_neg (by omega), show k + 1 + 2 * (a + 1) = k + 2 * a + 2 + 1 by ring,
      Nat.choose_succ_succ]
    push_cast
    rw [show (k : ℚ) + 1 + 2 * ((a : ℚ) + 1) = (k : ℚ) + 2 * (a : ℚ) + 3 by ring]
  have e2 : β (a + 1) k =
      (k : ℚ) / ((k : ℚ) + 2 * (a : ℚ) + 2) * (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ) := by
    unfold β
    rw [if_neg (by omega), show k + 2 * (a + 1) = k + 2 * a + 2 by ring]
    push_cast
    rw [show (k : ℚ) + 2 * ((a : ℚ) + 1) = (k : ℚ) + 2 * (a : ℚ) + 2 by ring]
  have h1 : (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ) * ((a : ℚ) + 1) =
      (Nat.choose (k + 2 * a + 2) a : ℚ) * ((k : ℚ) + (a : ℚ) + 2) := by
    have h := Nat.choose_succ_right_eq (k + 2 * a + 2) a
    rw [show k + 2 * a + 2 - a = k + a + 2 by omega] at h
    exact_mod_cast h
  have hd : (Nat.choose (k + 2 * a + 2) (a + 1) : ℚ) =
      (Nat.choose (k + 2 * a + 2) a : ℚ) * ((k : ℚ) + (a : ℚ) + 2) / ((a : ℚ) + 1) := by
    rw [eq_div_iff (by positivity)]
    exact h1
  rw [e1, e2, e3, hd]
  have p1 : ((k : ℚ) + 2 * (a : ℚ) + 3) ≠ 0 := by positivity
  have p2 : ((k : ℚ) + 2 * (a : ℚ) + 2) ≠ 0 := by positivity
  have p3 : ((a : ℚ) + 1) ≠ 0 := by positivity
  field_simp
  ring

/-- Ballot numbers `b(n,k) = k/(2n-k) C(2n-k,n-k)`, with `b(0,0) = 1` and `b(n,k) = 0` for `k > n`. -/
def b (n k : ℕ) : ℚ := if k ≤ n then β (n - k) k else 0

lemma b_gt (n k : ℕ) (h : n < k) : b n k = 0 := by
  unfold b
  rw [if_neg (by omega)]

lemma b_zero (n : ℕ) : b (n + 1) 0 = 0 := by
  simp [b, β]

lemma b_base (i : ℕ) (hi : i ≠ 0) : b 0 i = 0 := b_gt 0 i (by omega)

lemma b_base0 : b 0 0 = 1 := by
  simp [b, β]

lemma b_rec (n k : ℕ) : b (n + 1) (k + 1) = b n k + b (n + 1) (k + 2) := by
  rcases lt_trichotomy k n with h | h | h
  · obtain ⟨a, rfl⟩ : ∃ a, n = k + a + 1 := ⟨n - k - 1, by omega⟩
    unfold b
    rw [if_pos (by omega), if_pos (by omega), if_pos (by omega),
      show k + a + 1 + 1 - (k + 1) = a + 1 by omega, show k + a + 1 - k = a + 1 by omega,
      show k + a + 1 + 1 - (k + 2) = a by omega]
    exact β_rec a k
  · subst h
    unfold b
    rw [if_pos (by omega), if_pos (by omega), if_neg (by omega),
      show k + 1 - (k + 1) = 0 by omega, show k - k = 0 by omega]
    simp [β]
  · rw [b_gt _ _ (by omega), b_gt _ _ (by omega), b_gt _ _ (by omega), add_zero]

lemma b_eq (n i : ℕ) (hn : 1 ≤ n) (hi : i ≤ n) :
    b n i = (i : ℚ) / (2 * (n : ℚ) - (i : ℚ)) * (Nat.choose (2 * n - i) (n - i) : ℚ) := by
  unfold b
  rw [if_pos hi]
  unfold β
  by_cases h : n - i = 0
  · have : i = n := by omega
    subst this
    rw [if_pos h, h, Nat.choose_zero_right]
    have : (i : ℚ) ≠ 0 := by
      have : (1 : ℚ) ≤ (i : ℚ) := by exact_mod_cast hn
      linarith
    rw [show 2 * (i : ℚ) - (i : ℚ) = (i : ℚ) by ring, div_self this]
    simp
  · rw [if_neg h, show i + 2 * (n - i) = 2 * n - i by omega]
    rw [Nat.cast_sub hi]
    rw [show (i : ℚ) + 2 * ((n : ℚ) - (i : ℚ)) = 2 * (n : ℚ) - (i : ℚ) by ring]

/-- Fibonacci convolution: `sum_i F(i+1-k) x(i)`. -/
def cv (N : ℕ) (x : ℕ → ℚ) (k : ℕ) : ℚ :=
  ∑ i ∈ Finset.range N, (Nat.fib (i + 1 - k) : ℚ) * x i

lemma cv_rec (N : ℕ) (x : ℕ → ℚ) (hx : ∀ k, N ≤ k → x k = 0) (k : ℕ) :
    cv N x k = x k + cv N x (k + 1) + cv N x (k + 2) := by
  have ht : ∀ i, (Nat.fib (i + 1 - k) : ℚ) * x i =
      (if i = k then x k else 0) + (Nat.fib (i + 1 - (k + 1)) : ℚ) * x i +
        (Nat.fib (i + 1 - (k + 2)) : ℚ) * x i := by
    intro i
    rcases lt_trichotomy i k with h | h | h
    · rw [if_neg (by omega), show i + 1 - k = 0 by omega, show i + 1 - (k + 1) = 0 by omega,
        show i + 1 - (k + 2) = 0 by omega]
      simp
    · subst h
      rw [if_pos rfl, show i + 1 - i = 1 by omega, show i + 1 - (i + 1) = 0 by omega,
        show i + 1 - (i + 2) = 0 by omega]
      simp
    · obtain ⟨t, rfl⟩ : ∃ t, i = k + 1 + t := ⟨i - k - 1, by omega⟩
      rw [if_neg (by omega), show k + 1 + t + 1 - k = t + 2 by omega,
        show k + 1 + t + 1 - (k + 1) = t + 1 by omega,
        show k + 1 + t + 1 - (k + 2) = t by omega, Nat.fib_add_two]
      push_cast
      ring
  unfold cv
  simp_rw [ht, Finset.sum_add_distrib]
  congr 2
  rw [Finset.sum_ite_eq' (Finset.range N) k (fun _ => x k)]
  by_cases hk : k ∈ Finset.range N
  · rw [if_pos hk]
  · rw [if_neg hk]
    rw [Finset.mem_range] at hk
    exact (hx k (by omega)).symm

lemma cv_gt (N : ℕ) (x : ℕ → ℚ) (n : ℕ) (hx : ∀ i, n < i → x i = 0) (k : ℕ) (hk : n < k) :
    cv N x k = 0 := by
  unfold cv
  apply Finset.sum_eq_zero
  intro i _
  by_cases hi : n < i
  · rw [hx i hi, mul_zero]
  · rw [show i + 1 - k = 0 by omega]
    simp

lemma down1 (e : ℕ → ℚ) (K : ℕ) (h0 : ∀ j, K ≤ j → e j = 0) (h : ∀ j, e j = e (j + 1)) :
    ∀ j, e j = 0 := by
  have key : ∀ t j, K ≤ j + t → e j = 0 := by
    intro t
    induction t with
    | zero => intro j hj; exact h0 j hj
    | succ t ih =>
      intro j hj
      rw [h j]
      exact ih (j + 1) (by omega)
  intro j
  exact key K j (by omega)

lemma down2 (e : ℕ → ℚ) (K : ℕ) (h0 : ∀ j, K ≤ j → e j = 0)
    (h : ∀ j, e j = e (j + 1) + e (j + 2)) : ∀ j, e j = 0 := by
  have key : ∀ t j, K ≤ j + t → e j = 0 := by
    intro t
    induction t with
    | zero => intro j hj; exact h0 j hj
    | succ t ih =>
      intro j hj
      rw [h j, ih (j + 1) (by omega), ih (j + 2) (by omega), add_zero]
  intro j
  exact key K j (by omega)

lemma cv_base (N : ℕ) (hN : 0 < N) (k : ℕ) : cv N (b 0) k = (Nat.fib (1 - k) : ℚ) := by
  unfold cv
  rw [Finset.sum_eq_single 0]
  · rw [b_base0, mul_one]
  · intro i _ hi
    rw [b_base i hi, mul_zero]
  · intro h
    rw [Finset.mem_range] at h
    omega

lemma column (N : ℕ) : ∀ n, n < N →
    (r n 0 : ℚ) = cv N (b n) 0 ∧ ∀ k, (r n (k + 1) : ℚ) = 2 * cv N (b n) (k + 1) := by
  intro n
  induction n with
  | zero =>
    intro hN
    constructor
    · rw [cv_base N hN]
      simp [r]
    · intro k
      rw [cv_base N hN, show 1 - (k + 1) = 0 by omega]
      simp [r]
  | succ n ih =>
    intro hN
    obtain ⟨ih0, ihk⟩ := ih (by omega)
    have hu : ∀ k, cv N (b (n + 1)) k =
        b (n + 1) k + cv N (b (n + 1)) (k + 1) + cv N (b (n + 1)) (k + 2) :=
      cv_rec N _ (fun k hk => b_gt _ _ (by omega))
    have hv : ∀ k, cv N (b n) k = b n k + cv N (b n) (k + 1) + cv N (b n) (k + 2) :=
      cv_rec N _ (fun k hk => b_gt _ _ (by omega))
    have hu0 : ∀ k, n + 1 < k → cv N (b (n + 1)) k = 0 :=
      cv_gt N _ (n + 1) (fun i hi => b_gt _ _ hi)
    have hv0 : ∀ k, n < k → cv N (b n) k = 0 :=
      cv_gt N _ n (fun i hi => b_gt _ _ hi)
    have ha : ∀ j, cv N (b (n + 1)) (j + 1) - cv N (b n) j - cv N (b (n + 1)) (j + 2) = 0 := by
      apply down2 _ (n + 2)
      · intro j hj
        rw [hu0 _ (by omega), hu0 _ (by omega), hv0 _ (by omega)]
        ring
      · intro j
        have h1 := hu (j + 1)
        have h2 := hv j
        have h3 := hu (j + 2)
        have h4 := b_rec n j
        linarith
    have h2 : ∀ j, (r (n + 1) (j + 2) : ℚ) - 2 * cv N (b (n + 1)) (j + 2) = 0 := by
      apply down1 _ (n + 2)
      · intro j hj
        rw [r_gt _ _ (by omega), hu0 _ (by omega)]
        simp
      · intro j
        have h1 : (r (n + 1) (j + 2) : ℚ) = (r n (j + 1) : ℚ) + (r (n + 1) (j + 3) : ℚ) := by
          exact_mod_cast r_step2 n j
        have h3 := ihk j
        have h4 := ha (j + 1)
        linarith
    have s1 : (r (n + 1) 1 : ℚ) = 2 * (r n 0 : ℚ) + (r (n + 1) 2 : ℚ) := by
      exact_mod_cast r_step1 n
    have s0 : (r (n + 1) 0 : ℚ) = (r n 0 : ℚ) + (r (n + 1) 2 : ℚ) := by
      exact_mod_cast r_step0 n
    have a0 := ha 0
    have t0 := h2 0
    have u0 := hu 0
    have bz := b_zero n
    rw [zero_add] at a0 t0 u0
    constructor
    · linarith
    · intro k
      cases k with
      | zero => rw [zero_add]; linarith
      | succ j => have := h2 j; linarith

end OMA.P204842

theorem OMA.solution : type_of% @OMA.S_oeis_a204842.main := by
  constructor
  · intro n hn
    have h1 : OMA.S_oeis_a204842.T n ⟨1, by omega⟩ = OMA.P204842.r n 1 :=
      OMA.P204842.pow_row n n le_rfl ⟨1, by omega⟩
    rw [h1, (OMA.P204842.column (n + 1) n (by omega)).2 0]
    congr 1
    unfold OMA.P204842.cv OMA.S_oeis_a204842.A109262
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [OMA.P204842.b_eq n i hn (by omega), show i + 1 - (0 + 1) = i by omega]
    ring
  · intro n hn
    have h1 : OMA.S_oeis_a204842.T n ⟨2, by omega⟩ = OMA.P204842.r n 2 :=
      OMA.P204842.pow_row n n le_rfl ⟨2, by omega⟩
    rw [h1, (OMA.P204842.column (n + 1) n (by omega)).2 1]
    congr 1
    unfold OMA.P204842.cv OMA.S_oeis_a204842.A109263
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_range] at hi
    rw [OMA.P204842.b_eq n i (by omega) (by omega)]
    unfold OMA.S_oeis_a204842.fibPred
    by_cases h0 : i = 0
    · subst h0
      simp
    · rw [if_neg h0, zero_pow h0, sub_zero, show i + 1 - (1 + 1) = i - 1 by omega]
      ring
