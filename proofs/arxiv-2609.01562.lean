import OMAStatements.S_arxiv_2609_01562
import Mathlib

/-!
Proof of the conjecture of arXiv:2609.01562 (J. Gil, Z. Liang, A. Odetola, M. Weiner, Points of maximal
traffic on a grid with obstruction): for `n ≥ 496` and an obstruction `B = (b, n-b)` on the antidiagonal,
every point of maximal traffic is `(1,1)` or `(n-1,n-1)`.

Notation.  `C(n,k) = n.choose k`, `B = (b, n-b)`, `N(A)` = number of `B`-avoiding paths through `A = (x,y)`.
It suffices to show `N(A) < N(1,1)` for every inner point `A` other than `(1,1)`, `(n-1,n-1)` (`main_lt`).
* `N(A) ≤ T(A) := C(x+y,x) * C(2n-x-y,n-x)` for every `A`.
* `N(1,1) = 2 C(2n-2,n-1) - 2 C(n-2,b-1) C(n,b)`.
* For every inner `A` with `2 ≤ x+y ≤ 2n-2`, `A ≠ (1,1), (n-1,n-1)`:
  `T(A) ≤ 6 C(2n-4,n-2) < N(1,1)`                         (`T_bound`, `gen_gap`).
* The four boundary points `(1,0),(0,1),(n,n-1),(n-1,n)` have explicit values, and
  `N(boundary) < N(1,1)` follows from the KEY inequality
  `f n b := C(n,b)^2 * b * (n+1-2b) < G n := (n-1) * C(2n-2,n-1)`     (`keyZ`, `keyZ'`).
* KEY for `496 ≤ n < 6002`: a kernel-checked walk along the ridge `b*(n)` (`stair`), sound because
  `b ↦ f n b` is unimodal (`f_le_of_pk`).
* KEY for `n ≥ 6000`: `C(n,b) ≤ C(n,n/2) * exp(-(..))` (`gauss_real`), `x e^{-x} ≤ 1/e`,
  and the central estimate `2 n C(n,n/2)^4 ≤ 41 C(2n-2,n-1)^2` (`central_bound`).
-/

/-- `f n b = C(n,b)^2 * b * (n+1-2b)` (natural subtraction: it is `0` when `2b ≥ n+1`). -/
def OMA.f (n b : ℕ) : ℕ := (n.choose b) ^ 2 * b * (n + 1 - 2 * b)

/-- `G n = (n-1) * C(2n-2,n-1)`. -/
def OMA.G (n : ℕ) : ℕ := (n - 1) * (2 * n - 2).choose (n - 1)

/-- Peak certificate at `(n,b)`; with `j = n - 2b` it says `2b ≤ n`,
`2 n j^2 + j ≤ n^2 + n j + n` (so `f n (b+1) ≤ f n b`) and
`n^2 + n (j+2) + n < 2 n (j+2)^2 + (j+2)` (so `f n (b-1) ≤ f n b`). -/
def OMA.pk (n b : ℕ) : Bool :=
  decide (2 * b ≤ n) &&
  (decide (2 * n * (n - 2 * b) ^ 2 + (n - 2 * b) ≤ n ^ 2 + n * (n - 2 * b) + n) &&
   decide (n ^ 2 + n * (n - 2 * b + 2) + n < 2 * n * (n - 2 * b + 2) ^ 2 + (n - 2 * b + 2)))

/-- `stair k n b c g`: walk `k` steps `n, n+1, ...` along the ridge, carrying `c = C(n,b)` and
`g = C(2n-2,n-1)`; at every `n ≥ 496` check the peak certificate and `c^2 b (n+1-2b) < (n-1) g`. -/
def OMA.stair : ℕ → ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _, _ => true
  | k + 1, n, b, c, g =>
    (decide (n < 496) || (OMA.pk n b && decide (c ^ 2 * b * (n + 1 - 2 * b) < (n - 1) * g))) &&
    (if OMA.pk (n + 1) b then
        OMA.stair k (n + 1) b (c * (n + 1) / (n + 1 - b)) (g * (2 * (2 * n - 1)) / n)
     else
        OMA.stair k (n + 1) (b + 1) (c * (n + 1) / (b + 1)) (g * (2 * (2 * n - 1)) / n))

/-- The kernel evaluates the walk from `n = 2` (where `C(2,1) = 2`, `C(2,1) = 2`) up to `n = 6001`. -/
theorem OMA.stair_ok : OMA.stair 6000 2 1 2 2 = true := by decide +kernel

/-! ## Unimodality in `b` and soundness of the walk -/

/- Why: `C(n,b+1) (b+1) = C(n,b) (n-b)` (`Nat.choose_succ_right_eq`), and
`n + 1 - 2 (b+1) = n - 1 - 2 b` also for truncated subtraction.  No hypotheses needed. -/
theorem OMA.f_succ_mul (n b : ℕ) :
    OMA.f n (b + 1) * ((b + 1) * b * (n + 1 - 2 * b)) =
      OMA.f n b * ((n - b) ^ 2 * (n - 1 - 2 * b)) := by
  unfold OMA.f
  have h := Nat.choose_succ_right_eq n b
  have e : n + 1 - 2 * (b + 1) = n - 1 - 2 * b := by omega
  rw [e]
  generalize n.choose (b + 1) = u at h ⊢
  generalize n.choose b = v at h ⊢
  generalize n - b = w at h ⊢
  generalize n + 1 - 2 * b = p
  generalize n - 1 - 2 * b = q
  have e2 : u ^ 2 * (b + 1) * q * ((b + 1) * b * p) = (u * (b + 1)) ^ 2 * (q * b * p) := by ring
  rw [e2, h]
  ring

/-! ### Helpers for `f_right`, `f_left` -/

/-- `g(j) = 2 n j^2 + j - n j` is increasing: the right-hand certificate passes from `j + d` down to `j`. -/
theorem OMA.p3_cert_right_mono (n j d : ℕ)
    (hP : 2 * n * (j + d) ^ 2 + (j + d) ≤ n ^ 2 + n * (j + d) + n) :
    2 * n * j ^ 2 + j ≤ n ^ 2 + n * j + n := by
  have h1 : n * d ≤ n * (d * d) := Nat.mul_le_mul_left n (Nat.le_mul_self d)
  have h2 : 0 ≤ n * j * d := Nat.zero_le _
  have h3 : 0 ≤ n * (d * d) := Nat.zero_le _
  linarith [h1, h2, h3, Nat.zero_le d]

/-- The left-hand certificate passes from `j` up to `j + d`. -/
theorem OMA.p3_cert_left_mono (n j d : ℕ)
    (hP : n ^ 2 + n * j + n < 2 * n * j ^ 2 + j) :
    n ^ 2 + n * (j + d) + n < 2 * n * (j + d) ^ 2 + (j + d) := by
  have h1 : n * d ≤ n * (d * d) := Nat.mul_le_mul_left n (Nat.le_mul_self d)
  have h2 : 0 ≤ n * j * d := Nat.zero_le _
  have h3 : 0 ≤ n * (d * d) := Nat.zero_le _
  linarith [h1, h2, h3, Nat.zero_le d]

/-- One step to the right of the peak: with `n = 2 b + j`, the certificate gives `f n (b+1) ≤ f n b`. -/
theorem OMA.p3_step_right (b j : ℕ) (hb : 1 ≤ b)
    (hP : 2 * (2 * b + j) * j ^ 2 + j ≤ (2 * b + j) ^ 2 + (2 * b + j) * j + (2 * b + j)) :
    OMA.f (2 * b + j) (b + 1) ≤ OMA.f (2 * b + j) b := by
  have h := OMA.f_succ_mul (2 * b + j) b
  have e1 : 2 * b + j + 1 - 2 * b = j + 1 := by omega
  have e2 : 2 * b + j - b = b + j := by omega
  have e3 : 2 * b + j - 1 - 2 * b = j - 1 := by omega
  rw [e1, e2, e3] at h
  have hKL : (b + j) ^ 2 * (j - 1) ≤ (b + 1) * b * (j + 1) := by
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      rw [Nat.zero_sub, Nat.mul_zero]
      exact Nat.zero_le _
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have e4 : i + 1 - 1 = i := by omega
      rw [e4]
      linarith [hP]
  have hK : 0 < (b + 1) * b * (j + 1) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hK
  rw [h]
  exact Nat.mul_le_mul_left _ hKL

/-- One step on the left of the peak: with `n = 2 b + j`, `j ≥ 2`, the certificate gives `f n b ≤ f n (b+1)`. -/
theorem OMA.p3_step_left (b j : ℕ) (hj : 2 ≤ j)
    (hP : (2 * b + j) ^ 2 + (2 * b + j) * j + (2 * b + j) < 2 * (2 * b + j) * j ^ 2 + j) :
    OMA.f (2 * b + j) b ≤ OMA.f (2 * b + j) (b + 1) := by
  have h := OMA.f_succ_mul (2 * b + j) b
  have e1 : 2 * b + j + 1 - 2 * b = j + 1 := by omega
  have e2 : 2 * b + j - b = b + j := by omega
  have e3 : 2 * b + j - 1 - 2 * b = j - 1 := by omega
  rw [e1, e2, e3] at h
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 2 := ⟨j - 2, by omega⟩
  have e4 : i + 2 - 1 = i + 1 := by omega
  rw [e4] at h
  have hKL : (b + 1) * b * (i + 2 + 1) ≤ (b + (i + 2)) ^ 2 * (i + 1) := by
    linarith [hP]
  have hL : 0 < (b + (i + 2)) ^ 2 * (i + 1) := by positivity
  apply Nat.le_of_mul_le_mul_right _ hL
  rw [← h]
  exact Nat.mul_le_mul_left _ hKL

/- Why: put `j' = n - 2b'` for `b' ≥ b`; `g(j) = 2 n j^2 - n j - n + j` is increasing in `j ≥ 0`, so
the hypothesis (which is `g(n-2b) ≤ n^2`) also holds at every `b' ≥ b` with `2b' ≤ n`.  With `n = 2b'+j'`,
`2 * (b'(b'+1)(n+1-2b') - (n-b')^2 (n-1-2b')) = n^2 + n j' + n - 2 n j'^2 - j'` (an identity in ℤ),
so by `f_succ_mul`, `f n (b'+1) ≤ f n b'`.  When `2b' ≥ n-1` the value `f n (b'+1)` is `0`. Induct on `b'`. -/
theorem OMA.f_right (n b : ℕ) (hb : 1 ≤ b) (h2 : 2 * b ≤ n)
    (hP : 2 * n * (n - 2 * b) ^ 2 + (n - 2 * b) ≤ n ^ 2 + n * (n - 2 * b) + n) :
    ∀ b' : ℕ, b ≤ b' → OMA.f n b' ≤ OMA.f n b := by
  intro b' hbb
  induction b', hbb using Nat.le_induction with
  | base => exact Nat.le_refl _
  | succ c hbc ih =>
    rcases Nat.lt_or_ge n (2 * c) with hlt | hge
    · have h0 : OMA.f n (c + 1) = 0 := by
        unfold OMA.f
        have e : n + 1 - 2 * (c + 1) = 0 := by omega
        rw [e, Nat.mul_zero]
      rw [h0]
      exact Nat.zero_le _
    · have e : n - 2 * b = n - 2 * c + 2 * (c - b) := by omega
      rw [e] at hP
      have hP' := OMA.p3_cert_right_mono n (n - 2 * c) (2 * (c - b)) hP
      obtain ⟨j, rfl⟩ : ∃ j, n = 2 * c + j := ⟨n - 2 * c, by omega⟩
      rw [Nat.add_sub_cancel_left] at hP'
      exact Nat.le_trans (OMA.p3_step_right c j (by omega) hP') ih

/- Why: same computation; the hypothesis is `g(j+2) > n^2` with `j = n-2b`, hence `g(n-2b'') > n^2` for all
`b'' ≤ b-1`, which gives `f n b'' ≤ f n (b''+1)` (for `b'' = 0`, `f n 0 = 0`).  Induct downwards from `b`. -/
theorem OMA.f_left (n b : ℕ) (h2 : 2 * b ≤ n)
    (hP : n ^ 2 + n * (n - 2 * b + 2) + n < 2 * n * (n - 2 * b + 2) ^ 2 + (n - 2 * b + 2)) :
    ∀ b' : ℕ, b' ≤ b → OMA.f n b' ≤ OMA.f n b := by
  have key : ∀ k b' : ℕ, b' + k = b → OMA.f n b' ≤ OMA.f n b := by
    intro k
    induction k with
    | zero =>
      intro b' h
      have hb : b' = b := by omega
      exact Nat.le_of_eq (congrArg (OMA.f n) hb)
    | succ k ih =>
      intro b' h
      have h1 := ih (b' + 1) (by omega)
      have hP' := OMA.p3_cert_left_mono n (n - 2 * b + 2) (2 * k) hP
      have e : n - 2 * b + 2 + 2 * k = n - 2 * b' := by omega
      rw [e] at hP'
      obtain ⟨j, rfl⟩ : ∃ j, n = 2 * b' + j := ⟨n - 2 * b', by omega⟩
      rw [Nat.add_sub_cancel_left] at hP'
      exact Nat.le_trans (OMA.p3_step_left b' j (by omega) hP') h1
  intro b' hb'
  exact key (b - b') b' (by omega)

/- Why: `pk` unfolds to the hypotheses of `f_right` and `f_left`; `b = 0` is impossible for `n ≥ 2`
because the first inequality would read `2 n^3 + n ≤ 2 n^2 + n`. -/
theorem OMA.f_le_of_pk (n b : ℕ) (hn : 2 ≤ n) (h : OMA.pk n b = true) :
    ∀ b' : ℕ, OMA.f n b' ≤ OMA.f n b := by
  unfold OMA.pk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, hP1, hP2⟩ := h
  have hb : 1 ≤ b := by
    by_contra hb0
    have hb0' : b = 0 := by omega
    subst hb0'
    simp only [Nat.mul_zero, Nat.sub_zero] at hP1
    nlinarith [Nat.mul_le_mul_right (n ^ 2) hn, pow_pos (show 0 < n by omega) 2]
  intro b'
  rcases le_total b b' with hbb | hbb
  · exact OMA.f_right n b hb h2 hP1 b' hbb
  · exact OMA.f_left n b h2 hP2 b' hbb

/- Why: `C(n,b) (n+1) = C(n+1,b) (n+1-b)` (`Nat.choose_mul_succ_eq`), and `n+1-b > 0`. -/
theorem OMA.choose_up (n b : ℕ) (h : b ≤ n) :
    n.choose b * (n + 1) / (n + 1 - b) = (n + 1).choose b := by
  rw [Nat.choose_mul_succ_eq]
  exact Nat.mul_div_cancel _ (by omega)

/- Why: `(n+1) C(n,b) = C(n+1,b+1) (b+1)` (`Nat.succ_mul_choose_eq`). -/
theorem OMA.choose_up_succ (n b : ℕ) :
    n.choose b * (n + 1) / (b + 1) = (n + 1).choose (b + 1) := by
  rw [Nat.mul_comm, Nat.add_one_mul_choose_eq]
  exact Nat.mul_div_cancel _ (Nat.succ_pos b)

/- Why: `n C(2n,n) = 2 (2n-1) C(2n-2,n-1)` (`Nat.succ_mul_centralBinom_succ` with `n-1`). -/
theorem OMA.central_up (n : ℕ) (h : 1 ≤ n) :
    (2 * n - 2).choose (n - 1) * (2 * (2 * n - 1)) / n = (2 * (n + 1) - 2).choose (n + 1 - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h1 := Nat.succ_mul_centralBinom_succ m
  simp only [Nat.centralBinom] at h1
  have e1 : 2 * (m + 1) - 2 = 2 * m := by omega
  have e2 : m + 1 - 1 = m := by omega
  have e3 : 2 * (m + 1 + 1) - 2 = 2 * (m + 1) := by omega
  have e4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have e5 : m + 1 + 1 - 1 = m + 1 := by omega
  rw [e1, e2, e3, e4, e5]
  apply Nat.div_eq_of_eq_mul_left (by omega)
  linarith [h1]

/- Why: induction on `k` (generalising `n b`).  Unfold one step of `stair`.  For `n' = n` use the first
conjunct with `f_le_of_pk`: `f n b' ≤ f n b < G n`.  For `n' > n` apply the induction hypothesis to the
recursive call, after rewriting its arguments with `choose_up` / `choose_up_succ` / `central_up`. -/
theorem OMA.stair_sound (k : ℕ) : ∀ n b : ℕ, 1 ≤ n → b ≤ n →
    OMA.stair k n b (n.choose b) ((2 * n - 2).choose (n - 1)) = true →
    ∀ n' : ℕ, n ≤ n' → n' < n + k → 496 ≤ n' → ∀ b' : ℕ, OMA.f n' b' < OMA.G n' := by
  induction k with
  | zero =>
    intro n b _ _ _ n' h1 h2
    omega
  | succ k ih =>
    intro n b hn hb h n' h1 h2 h496 b'
    rw [OMA.stair] at h
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
    obtain ⟨hchk, hrec⟩ := h
    by_cases hnn : n' = n
    · subst hnn
      rcases hchk with hlt | ⟨hpk, hineq⟩
      · omega
      · have hle := OMA.f_le_of_pk n' b (by omega) hpk b'
        have hlt : OMA.f n' b < OMA.G n' := hineq
        exact lt_of_le_of_lt hle hlt
    · have hrec' : ∀ n'' : ℕ, n + 1 ≤ n'' → n'' < n + 1 + k → 496 ≤ n'' →
          ∀ b'' : ℕ, OMA.f n'' b'' < OMA.G n'' := by
        split_ifs at hrec with hp
        · rw [OMA.choose_up n b hb, OMA.central_up n hn] at hrec
          exact ih (n + 1) b (by omega) (by omega) hrec
        · rw [OMA.choose_up_succ n b, OMA.central_up n hn] at hrec
          exact ih (n + 1) (b + 1) (by omega) (by omega) hrec
      exact hrec' n' (by omega) (by omega) h496 b'

/-! ## Central binomial coefficients and the bound on `T` -/

/-! ### Helpers for `central_ind` -/

/-- The polynomial inequality behind the induction step (`t = m - 1 ≥ 7`). -/
theorem OMA.p3_poly (t : ℕ) (ht : 7 ≤ t) :
    (t + 3) * (2 * t + 3) ^ 6 * (2 * t + 2) ^ 2 ≤ (4 * t + 5) ^ 2 * (4 * t + 3) ^ 2 * (t + 2) ^ 5 := by
  obtain ⟨s, rfl⟩ : ∃ s, t = s + 7 := ⟨t - 7, by omega⟩
  have e : (4 * (s + 7) + 5) ^ 2 * (4 * (s + 7) + 3) ^ 2 * (s + 7 + 2) ^ 5 =
      (s + 7 + 3) * (2 * (s + 7) + 3) ^ 6 * (2 * (s + 7) + 2) ^ 2 +
        (32 * s ^ 7 + 1632 * s ^ 6 + 34769 * s ^ 5 + 396893 * s ^ 4 + 2572326 * s ^ 3 +
          9096178 * s ^ 2 + 14564005 * s + 4314281) := by
    ring
  rw [e]
  exact Nat.le_add_right _ _

/-- Induction step for `central_ind`, written with `m = t + 1`. -/
theorem OMA.p3_central_step (t : ℕ) (ht : 7 ≤ t)
    (ih : 4 * (t + 2) * (Nat.centralBinom (t + 1)) ^ 4 ≤ 41 * (Nat.centralBinom (2 * t + 1)) ^ 2) :
    4 * (t + 3) * (Nat.centralBinom (t + 2)) ^ 4 ≤ 41 * (Nat.centralBinom (2 * t + 3)) ^ 2 := by
  have h1 : (t + 2) * Nat.centralBinom (t + 2) = 2 * (2 * t + 3) * Nat.centralBinom (t + 1) := by
    have h := Nat.succ_mul_centralBinom_succ (t + 1)
    have e : 2 * (t + 1) + 1 = 2 * t + 3 := by ring
    rw [e] at h
    exact h
  have h2 : (2 * t + 2) * Nat.centralBinom (2 * t + 2) =
      2 * (4 * t + 3) * Nat.centralBinom (2 * t + 1) := by
    have h := Nat.succ_mul_centralBinom_succ (2 * t + 1)
    have e : 2 * (2 * t + 1) + 1 = 4 * t + 3 := by ring
    rw [e] at h
    exact h
  have h3 : (2 * t + 3) * Nat.centralBinom (2 * t + 3) =
      2 * (4 * t + 5) * Nat.centralBinom (2 * t + 2) := by
    have h := Nat.succ_mul_centralBinom_succ (2 * t + 2)
    have e : 2 * (2 * t + 2) + 1 = 4 * t + 5 := by ring
    rw [e] at h
    exact h
  have hpoly := OMA.p3_poly t ht
  generalize Nat.centralBinom (t + 1) = a at h1 ih
  generalize Nat.centralBinom (t + 2) = A at h1 ⊢
  generalize Nat.centralBinom (2 * t + 1) = d at h2 ih
  generalize Nat.centralBinom (2 * t + 2) = e at h2 h3
  generalize Nat.centralBinom (2 * t + 3) = D at h3 ⊢
  have hpos : 0 < (t + 2) ^ 4 * ((2 * t + 2) * (2 * t + 3)) ^ 2 := by positivity
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc 4 * (t + 3) * A ^ 4 * ((t + 2) ^ 4 * ((2 * t + 2) * (2 * t + 3)) ^ 2)
      = 4 * (t + 3) * ((t + 2) * A) ^ 4 * ((2 * t + 2) * (2 * t + 3)) ^ 2 := by ring
    _ = 4 * (t + 3) * (2 * (2 * t + 3) * a) ^ 4 * ((2 * t + 2) * (2 * t + 3)) ^ 2 := by rw [h1]
    _ = 16 * ((t + 3) * (2 * t + 3) ^ 6 * (2 * t + 2) ^ 2) * (4 * a ^ 4) := by ring
    _ ≤ 16 * ((4 * t + 5) ^ 2 * (4 * t + 3) ^ 2 * (t + 2) ^ 5) * (4 * a ^ 4) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpoly)
    _ = 16 * ((4 * t + 5) ^ 2 * (4 * t + 3) ^ 2 * (t + 2) ^ 4) * (4 * (t + 2) * a ^ 4) := by ring
    _ ≤ 16 * ((4 * t + 5) ^ 2 * (4 * t + 3) ^ 2 * (t + 2) ^ 4) * (41 * d ^ 2) :=
        Nat.mul_le_mul_left _ ih
    _ = 41 * (2 * (4 * t + 5) * (2 * (4 * t + 3) * d)) ^ 2 * (t + 2) ^ 4 := by ring
    _ = 41 * (2 * (4 * t + 5) * ((2 * t + 2) * e)) ^ 2 * (t + 2) ^ 4 := by rw [h2]
    _ = 41 * ((2 * t + 2) * (2 * (4 * t + 5) * e)) ^ 2 * (t + 2) ^ 4 := by ring
    _ = 41 * ((2 * t + 2) * ((2 * t + 3) * D)) ^ 2 * (t + 2) ^ 4 := by rw [h3]
    _ = 41 * D ^ 2 * ((t + 2) ^ 4 * ((2 * t + 2) * (2 * t + 3)) ^ 2) := by ring

/-- Base case `m = 14`: `C(28,14) = 40116600`, `C(54,27) = 1946939425648112`. -/
theorem OMA.p3_central_base :
    4 * (14 + 1) * (Nat.centralBinom 14) ^ 4 ≤ 41 * (Nat.centralBinom (2 * 14 - 1)) ^ 2 := by
  rw [Nat.centralBinom, Nat.centralBinom, Nat.choose_eq_descFactorial_div_factorial,
    Nat.choose_eq_descFactorial_div_factorial]
  decide +kernel

/- Why: with `u m = 4 (m+1) cB(m)^4` and `v m = 41 cB(2m-1)^2`, the recurrences
`(m+1) cB(m+1) = 2 (2m+1) cB(m)` (`Nat.succ_mul_centralBinom_succ`) give
`u(m+1)/u(m) = 16 (2m+1)^4 (m+2) / (m+1)^5` and `v(m+1)/v(m) = 4 (16m^2-1)^2 / (m^2 (2m+1)^2)`, and
`4 m^2 (m+2) (2m+1)^6 ≤ (16 m^2 - 1)^2 (m+1)^5` for `m ≥ 8`
(difference `32m^7 - 160m^6 - 559m^5 - 587m^4 - 250m^3 - 30m^2 + 5m + 1`).  So `u/v` decreases; base case
`m = 14`: `4 * 15 * C(28,14)^4 ≤ 41 * C(54,27)^2` (numbers: `C(28,14) = 40116600`,
`C(54,27) = 1946939425648112`). -/
theorem OMA.central_ind (m : ℕ) (hm : 14 ≤ m) :
    4 * (m + 1) * (Nat.centralBinom m) ^ 4 ≤ 41 * (Nat.centralBinom (2 * m - 1)) ^ 2 := by
  induction m, hm using Nat.le_induction with
  | base => exact OMA.p3_central_base
  | succ k hk ih =>
    obtain ⟨t, rfl⟩ : ∃ t, k = t + 1 := ⟨k - 1, by omega⟩
    have e1 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
    have e2 : 2 * (t + 1 + 1) - 1 = 2 * t + 3 := by omega
    rw [e1] at ih
    rw [e2]
    exact OMA.p3_central_step t (by omega) ih

/- Why: `n = 2m`: this is `central_ind m` weakened (`2n = 4m ≤ 4(m+1)`).  `n = 2m+1`: `2 C(2m+1,m) = cB(m+1)`,
use `central_ind (m+1)` and `(2m+1) cB(2m+1) = 2 (4m+1) cB(2m)`; it remains
`(4m+1)^2 ≤ 8 (2m+1) (m+2)`. -/
theorem OMA.central_bound (n : ℕ) (hn : 28 ≤ n) :
    2 * n * (n.choose (n / 2)) ^ 4 ≤ 41 * ((2 * n - 2).choose (n - 1)) ^ 2 := by
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · have hm : 14 ≤ m := by omega
    have e1 : 2 * m / 2 = m := by omega
    have e2 : 2 * (2 * m) - 2 = 2 * (2 * m - 1) := by omega
    rw [e1, e2]
    have h := OMA.central_ind m hm
    rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h
    refine le_trans ?_ h
    apply Nat.mul_le_mul_right
    omega
  · have hm : 14 ≤ m := by omega
    have e1 : (2 * m + 1) / 2 = m := by omega
    have e2 : 2 * (2 * m + 1) - 2 = 2 * (2 * m) := by omega
    have e3 : 2 * m + 1 - 1 = 2 * m := by omega
    rw [e1, e2, e3]
    have h := OMA.central_ind (m + 1) (by omega)
    have e4 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [e4] at h
    have h2 := Nat.succ_mul_centralBinom_succ (2 * m)
    have h3 : Nat.centralBinom (m + 1) = 2 * (2 * m + 1).choose m := by
      rw [Nat.centralBinom_eq_two_mul_choose]
      have e5 : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
      rw [e5, Nat.choose_succ_succ', Nat.choose_symm_half]
      ring
    rw [h3] at h
    rw [← Nat.centralBinom_eq_two_mul_choose]
    generalize (2 * m + 1).choose m = a at h ⊢
    generalize Nat.centralBinom (2 * m + 1) = d at h h2
    generalize Nat.centralBinom (2 * m) = e at h2 ⊢
    have hpoly : (4 * m + 1) ^ 2 ≤ 8 * (m + 2) * (2 * m + 1) := by nlinarith
    refine Nat.le_of_mul_le_mul_left (c := 32 * (m + 2) * (2 * m + 1) ^ 2) ?_ (by positivity)
    calc 32 * (m + 2) * (2 * m + 1) ^ 2 * (2 * (2 * m + 1) * a ^ 4)
        = (4 * (m + 1 + 1) * (2 * a) ^ 4) * (2 * m + 1) ^ 3 := by ring
      _ ≤ (41 * d ^ 2) * (2 * m + 1) ^ 3 := Nat.mul_le_mul_right _ h
      _ = 41 * (2 * m + 1) * ((2 * m + 1) * d) ^ 2 := by ring
      _ = 41 * (2 * m + 1) * (2 * (2 * (2 * m) + 1) * e) ^ 2 := by rw [h2]
      _ = 41 * (2 * m + 1) * 4 * e ^ 2 * (4 * m + 1) ^ 2 := by ring
      _ ≤ 41 * (2 * m + 1) * 4 * e ^ 2 * (8 * (m + 2) * (2 * m + 1)) := Nat.mul_le_mul_left _ hpoly
      _ = 32 * (m + 2) * (2 * m + 1) ^ 2 * (41 * e ^ 2) := by ring

/- Why: `(k+1) cB(k+1) = 2(2k+1) cB(k)` and `(n-k) cB(n-k) = 2(2n-2k-1) cB(n-k-1)`; then the claim is
`(2k+1)(n-k) ≤ (k+1)(2n-2k-1)`, i.e. `2k+1 ≤ n`. -/
theorem OMA.diag_step (n k : ℕ) (h : 2 * k + 1 ≤ n) :
    Nat.centralBinom (k + 1) * Nat.centralBinom (n - k - 1) ≤
      Nat.centralBinom k * Nat.centralBinom (n - k) := by
  obtain ⟨d, hd⟩ : ∃ d, n - k = d + 1 := ⟨n - k - 1, by omega⟩
  have hkd : k ≤ d := by omega
  have e : n - k - 1 = d := by omega
  rw [e, hd]
  have h1 := Nat.succ_mul_centralBinom_succ k
  have h2 := Nat.succ_mul_centralBinom_succ d
  have hpos : 0 < (k + 1) * (2 * (2 * d + 1)) := by positivity
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  calc (k + 1) * (2 * (2 * d + 1)) * (Nat.centralBinom (k + 1) * Nat.centralBinom d)
      = ((k + 1) * Nat.centralBinom (k + 1)) * (2 * (2 * d + 1) * Nat.centralBinom d) := by ring
    _ = (2 * (2 * k + 1) * Nat.centralBinom k) * ((d + 1) * Nat.centralBinom (d + 1)) := by
        rw [h1, h2]
    _ = (2 * ((2 * k + 1) * (d + 1))) * (Nat.centralBinom k * Nat.centralBinom (d + 1)) := by ring
    _ ≤ (2 * ((k + 1) * (2 * d + 1))) * (Nat.centralBinom k * Nat.centralBinom (d + 1)) := by
        apply Nat.mul_le_mul_right
        nlinarith
    _ = (k + 1) * (2 * (2 * d + 1)) * (Nat.centralBinom k * Nat.centralBinom (d + 1)) := by ring

theorem OMA.p2_diag_half (n : ℕ) : ∀ k : ℕ, 2 ≤ k → 2 * k ≤ n →
    Nat.centralBinom k * Nat.centralBinom (n - k) ≤ 6 * Nat.centralBinom (n - 2) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    intro _
    have e : Nat.centralBinom 2 = 6 := by decide
    rw [e]
  | succ k hk ih =>
    intro h
    have h1 := OMA.diag_step n k (by omega)
    have e : n - (k + 1) = n - k - 1 := by omega
    rw [e]
    exact le_trans h1 (ih (by omega))

/- Why: `cB 2 = 6`.  If `2k ≤ n` descend from `k` to `2` with `diag_step`; if `2k > n` replace `k` by `n-k`
(the product is symmetric) and do the same. -/
theorem OMA.diag_le (n k : ℕ) (h2 : 2 ≤ k) (hk : k + 2 ≤ n) :
    Nat.centralBinom k * Nat.centralBinom (n - k) ≤ 6 * Nat.centralBinom (n - 2) := by
  rcases Nat.le_total (2 * k) n with h | h
  · exact OMA.p2_diag_half n k h2 h
  · have h1 := OMA.p2_diag_half n (n - k) (by omega) (by omega)
    have e : n - (n - k) = k := by omega
    rw [e, Nat.mul_comm] at h1
    exact h1

theorem OMA.p2_two_mul_odd (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  rw [Nat.centralBinom_eq_two_mul_choose]
  have e : 2 * (m + 1) = 2 * m + 1 + 1 := by ring
  rw [e, Nat.choose_succ_succ', Nat.choose_symm_half]
  ring

theorem OMA.p2_odd_le (m : ℕ) :
    (2 * m + 1).choose m ≤ 2 * Nat.centralBinom m := by
  rw [← Nat.choose_symm_half, Nat.choose_succ_succ', Nat.centralBinom_eq_two_mul_choose]
  have := Nat.choose_le_centralBinom (m + 1) m
  rw [Nat.centralBinom_eq_two_mul_choose] at this
  omega

theorem OMA.p2_cB_succ_le (m : ℕ) : Nat.centralBinom (m + 1) ≤ 4 * Nat.centralBinom m := by
  have h1 := Nat.succ_mul_centralBinom_succ m
  have hpos : 0 < m + 1 := Nat.succ_pos m
  refine Nat.le_of_mul_le_mul_left ?_ hpos
  rw [h1]
  have h4 : 2 * (2 * m + 1) ≤ (m + 1) * 4 := by omega
  calc 2 * (2 * m + 1) * Nat.centralBinom m ≤ (m + 1) * 4 * Nat.centralBinom m :=
        Nat.mul_le_mul_right _ h4
    _ = (m + 1) * (4 * Nat.centralBinom m) := by ring

/- Why: `s = 2k`: the left side is `cB(k) cB(n-k)` with `2 ≤ k ≤ n-2`, use `diag_le`.
`s = 2k+1` (`1 ≤ k ≤ n-2`): `C(2k+1,k) ≤ 2 cB(k)` and `2 C(2n-2k-1,n-k-1) = cB(n-k)`, so the left side is
`≤ cB(k) cB(n-k)`, fine if `k ≥ 2`; for `k = 1` it is `3 C(2n-3,n-2) ≤ 6 C(2n-4,n-2)` by Pascal. -/
theorem OMA.mid_le (n s : ℕ) (h3 : 3 ≤ s) (hs : s + 3 ≤ 2 * n) :
    s.choose (s / 2) * (2 * n - s).choose ((2 * n - s) / 2) ≤ 6 * (2 * n - 4).choose (n - 2) := by
  have e0 : 2 * n - 4 = 2 * (n - 2) := by omega
  rw [e0, ← Nat.centralBinom_eq_two_mul_choose (n - 2)]
  obtain ⟨k, hk⟩ := Nat.even_or_odd' s
  rcases hk with hk | hk
  · subst hk
    have e1 : 2 * k / 2 = k := by omega
    have e2 : 2 * n - 2 * k = 2 * (n - k) := by omega
    have e3 : 2 * (n - k) / 2 = n - k := by omega
    rw [e1, e2, e3, ← Nat.centralBinom_eq_two_mul_choose k,
      ← Nat.centralBinom_eq_two_mul_choose (n - k)]
    exact OMA.diag_le n k (by omega) (by omega)
  · subst hk
    have e1 : (2 * k + 1) / 2 = k := by omega
    obtain ⟨m, hm⟩ : ∃ m, n - k = m + 1 := ⟨n - k - 1, by omega⟩
    have e2 : 2 * n - (2 * k + 1) = 2 * m + 1 := by omega
    have e3 : (2 * m + 1) / 2 = m := by omega
    rw [e1, e2, e3]
    have hA := OMA.p2_odd_le k
    have hB := OMA.p2_two_mul_odd m
    rcases Nat.lt_or_ge k 2 with hk2 | hk2
    · have hk1 : k = 1 := by omega
      subst hk1
      have hm2 : n - 2 = m := by omega
      have hC := OMA.p2_odd_le m
      have e4 : (2 * 1 + 1).choose 1 = 3 := by decide
      rw [e4, hm2]
      omega
    · have hD := OMA.diag_le n k hk2 (by omega)
      rw [hm, ← hB] at hD
      calc (2 * k + 1).choose k * (2 * m + 1).choose m
          ≤ 2 * Nat.centralBinom k * (2 * m + 1).choose m := Nat.mul_le_mul_right _ hA
        _ = Nat.centralBinom k * (2 * (2 * m + 1).choose m) := by ring
        _ ≤ 6 * Nat.centralBinom (n - 2) := hD

/- Why: `C(2n-2,n-2) ≤ C(2n-2,n-1)` and `(n-1) C(2n-2,n-1) = 2 (2n-3) C(2n-4,n-2) ≤ 4 (n-1) C(2n-4,n-2)`. -/
theorem OMA.edge_le (n : ℕ) (hn : 2 ≤ n) :
    (2 * n - 2).choose (n - 2) ≤ 6 * (2 * n - 4).choose (n - 2) := by
  obtain ⟨m, hm⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  subst hm
  have e1 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : 2 * (m + 2) - 4 = 2 * m := by omega
  rw [e1, e2, e3, ← Nat.centralBinom_eq_two_mul_choose m]
  have h1 := Nat.choose_le_centralBinom m (m + 1)
  have h2 := OMA.p2_cB_succ_le m
  omega

/- Why: put `s = x+y`, so `n-x+(n-y) = 2n-s`.  If `3 ≤ s ≤ 2n-3`: both factors are at most the middle
coefficient (`Nat.choose_le_middle`), then `mid_le`.  If `s = 2`: `(x,y)` is `(2,0)` or `(0,2)` and the product is
`C(2n-2,n-2)` resp. `C(2n-2,n)`; if `s = 2n-2`: `(x,y)` is `(n,n-2)` or `(n-2,n)`; use `edge_le`
(and `Nat.choose_symm`). -/
theorem OMA.T_bound (n x y : ℕ) (hn : 4 ≤ n) (hx : x ≤ n) (hy : y ≤ n) (h2 : 2 ≤ x + y)
    (h3 : x + y + 2 ≤ 2 * n) (h11 : (x, y) ≠ (1, 1)) (hnn : (x, y) ≠ (n - 1, n - 1)) :
    (x + y).choose x * (n - x + (n - y)).choose (n - x) ≤ 6 * (2 * n - 4).choose (n - 2) := by
  have hE := OMA.edge_le n (by omega)
  have hS : (2 * n - 2).choose n = (2 * n - 2).choose (n - 2) :=
    Nat.choose_symm_of_eq_add (by omega)
  by_cases hs2 : x + y = 2
  · have hc : (x = 2 ∧ y = 0) ∨ (x = 0 ∧ y = 2) := by
      by_cases hx1 : x = 1
      · exfalso
        apply h11
        have hy1 : y = 1 := by omega
        rw [hx1, hy1]
      · omega
    rcases hc with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · rw [hx', hy']
      have a1 : (2 + 0).choose 2 = 1 := by decide
      have a2 : n - 2 + (n - 0) = 2 * n - 2 := by omega
      rw [a1, a2, Nat.one_mul]
      exact hE
    · rw [hx', hy']
      have a1 : (0 + 2).choose 0 = 1 := by decide
      have a2 : n - 0 + (n - 2) = 2 * n - 2 := by omega
      have a3 : n - 0 = n := by omega
      rw [a1, a2, a3, Nat.one_mul, hS]
      exact hE
  by_cases hs3 : x + y + 2 = 2 * n
  · have hc : (x = n ∧ y = n - 2) ∨ (x = n - 2 ∧ y = n) := by
      by_cases hx1 : x = n - 1
      · exfalso
        apply hnn
        have hy1 : y = n - 1 := by omega
        rw [hx1, hy1]
      · omega
    rcases hc with ⟨hx', hy'⟩ | ⟨hx', hy'⟩
    · rw [hx', hy']
      have a1 : n + (n - 2) = 2 * n - 2 := by omega
      have a2 : n - n = 0 := by omega
      rw [a1, a2, Nat.choose_zero_right, Nat.mul_one, hS]
      exact hE
    · rw [hx', hy']
      have a1 : n - 2 + n = 2 * n - 2 := by omega
      have a2 : n - (n - 2) = 2 := by omega
      have a3 : n - n = 0 := by omega
      have a4 : (2 + 0).choose 2 = 1 := by decide
      rw [a1, a2, a3, a4, Nat.mul_one]
      exact hE
  · have es : n - x + (n - y) = 2 * n - (x + y) := by omega
    have hM := OMA.mid_le n (x + y) (by omega) (by omega)
    have hL := Nat.choose_le_middle x (x + y)
    have hR := Nat.choose_le_middle (n - x) (2 * n - (x + y))
    rw [es]
    exact le_trans (Nat.mul_le_mul hL hR) hM

/-! ## The analytic tail -/

/- One step of the downward induction for `gauss_real`, in real variables:
`a' (k+1) = a L`, `0 < L ≤ D`, `L = (k+1) + t`. -/
theorem OMA.p4_step (a a' M K L D t P Q : ℝ) (ha' : 0 ≤ a') (hL : 0 < L) (hLD : L ≤ D)
    (ht : 0 ≤ t) (hKL : K + t = L) (hrec : a' * K = a * L) (hPQ : P - t = Q)
    (ih : a' * Real.exp (Q / D) ≤ M) :
    a * Real.exp (P / D) ≤ M := by
  have hD : 0 < D := lt_of_lt_of_le hL hLD
  have ha : a = a' * (K / L) := by
    field_simp
    linarith
  have h1 : K / L = 1 - t / L := by
    field_simp
    linarith
  have h2 : 1 - t / L ≤ Real.exp (-(t / L)) := by
    have := Real.add_one_le_exp (-(t / L))
    linarith
  have h3 : Real.exp (-(t / L)) ≤ Real.exp (-(t / D)) := by
    apply Real.exp_le_exp.mpr
    have : t / D ≤ t / L := div_le_div_of_nonneg_left ht hL hLD
    linarith
  have h4 : K / L ≤ Real.exp (-(t / D)) := by
    rw [h1]
    exact le_trans h2 h3
  have h5 : Real.exp (-(t / D)) * Real.exp (P / D) = Real.exp (Q / D) := by
    rw [← Real.exp_add]
    congr 1
    rw [← hPQ]
    ring
  calc a * Real.exp (P / D) = a' * (K / L) * Real.exp (P / D) := by rw [ha]
    _ ≤ a' * Real.exp (-(t / D)) * Real.exp (P / D) := by
        apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
        exact mul_le_mul_of_nonneg_left h4 ha'
    _ = a' * (Real.exp (-(t / D)) * Real.exp (P / D)) := by ring
    _ = a' * Real.exp (Q / D) := by rw [h5]
    _ ≤ M := ih

theorem OMA.p4_gauss_aux (n b : ℕ) (d : ℕ) : ∀ k : ℕ, k + d = n / 2 → b ≤ k →
    (n.choose k : ℝ) *
        Real.exp ((((n / 2 - k : ℕ) : ℝ) * ((n - k - n / 2 : ℕ) : ℝ)) / ((n - b : ℕ) : ℝ)) ≤
      (n.choose (n / 2) : ℝ) := by
  induction d with
  | zero =>
    intro k hk hbk
    have hk' : n / 2 - k = 0 := by omega
    have hk2 : k = n / 2 := by omega
    rw [hk']
    simp [hk2]
  | succ d ih =>
    intro k hk hbk
    have ih' := ih (k + 1) (by omega) (by omega)
    obtain ⟨q, hq⟩ : ∃ q, n - (k + 1) - n / 2 = q := ⟨_, rfl⟩
    have e1 : n / 2 - (k + 1) = d := by omega
    have e2 : n / 2 - k = d + 1 := by omega
    have e3 : n - k - n / 2 = q + 1 := by omega
    have e4 : n - k = k + d + q + 2 := by omega
    have e5 : k + d + q + 2 ≤ n - b := by omega
    rw [hq, e1] at ih'
    rw [e2, e3]
    have hch := Nat.choose_succ_right_eq n k
    rw [e4] at hch
    have hchR : (n.choose (k + 1) : ℝ) * ((k : ℝ) + 1) =
        (n.choose k : ℝ) * ((k : ℝ) + d + q + 2) := by exact_mod_cast hch
    have hLD : (k : ℝ) + d + q + 2 ≤ ((n - b : ℕ) : ℝ) := by exact_mod_cast e5
    refine OMA.p4_step (n.choose k : ℝ) (n.choose (k + 1) : ℝ) _ ((k : ℝ) + 1)
      ((k : ℝ) + d + q + 2) _ ((d : ℝ) + q + 1) _ ((d : ℝ) * (q : ℝ)) (Nat.cast_nonneg _)
      (by positivity) hLD (by positivity) (by ring) hchR ?_ ih'
    push_cast
    ring

/- Why: let `c = n/2`, `D = n-b`.  For `b ≤ k ≤ c` show by downward induction on `k`
`C(n,k) * exp((c-k)(n-k-c)/D) ≤ C(n,c)`.  Step `k+1 → k` (`b ≤ k < c`): `C(n,k) (n-k) = C(n,k+1) (k+1)`,
`(k+1)/(n-k) = 1 - (n-2k-1)/(n-k) ≤ exp(-(n-2k-1)/(n-k)) ≤ exp(-(n-2k-1)/D)` (`Real.add_one_le_exp`, `n-k ≤ D`),
and `(c-k)(n-k-c) = (c-k-1)(n-k-1-c) + (n-2k-1)`. -/
theorem OMA.gauss_real (n b : ℕ) (h : 2 * b ≤ n) :
    (n.choose b : ℝ) *
        Real.exp ((((n / 2 - b : ℕ) : ℝ) * ((n - b - n / 2 : ℕ) : ℝ)) / ((n - b : ℕ) : ℝ)) ≤
      (n.choose (n / 2) : ℝ) := by
  exact OMA.p4_gauss_aux n b (n / 2 - b) b (by omega) (le_refl b)

/- From `a * exp X ≤ M` with `X ≥ 0`: `2.718 * 4X * a^4 ≤ exp(4X) * a^4 ≤ M^4`, using
`e * y ≤ exp y` (from `1 + (y-1) ≤ exp (y-1)`) and `e > 2.718`. -/
theorem OMA.p4_real_step (a M X : ℝ) (ha : 0 ≤ a) (hX0 : 0 ≤ X) (hX : a * Real.exp X ≤ M) :
    2718 * (4 * X) * a ^ 4 ≤ 1000 * M ^ 4 := by
  have h1 : a ^ 4 * Real.exp (4 * X) ≤ M ^ 4 := by
    have h : (a * Real.exp X) ^ 4 ≤ M ^ 4 :=
      pow_le_pow_left₀ (mul_nonneg ha (Real.exp_pos X).le) hX 4
    have e : Real.exp (4 * X) = Real.exp X ^ 4 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [e]
    rw [mul_pow] at h
    exact h
  have h2 : Real.exp 1 * (4 * X) ≤ Real.exp (4 * X) := by
    have h := Real.add_one_le_exp (4 * X - 1)
    have e : Real.exp (4 * X - 1) = Real.exp (4 * X) / Real.exp 1 := Real.exp_sub _ _
    rw [e] at h
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    rw [le_div_iff₀ he] at h
    linarith
  have h3 : (2.718 : ℝ) ≤ Real.exp 1 := by
    have h := Real.exp_one_gt_d9
    linarith
  have h4 : (2.718 : ℝ) * (4 * X) ≤ Real.exp (4 * X) := by
    have h : (2.718 : ℝ) * (4 * X) ≤ Real.exp 1 * (4 * X) :=
      mul_le_mul_of_nonneg_right h3 (by linarith)
    linarith
  have h5 : (2.718 : ℝ) * (4 * X) * a ^ 4 ≤ Real.exp (4 * X) * a ^ 4 :=
    mul_le_mul_of_nonneg_right h4 (by positivity)
  linarith

/- The natural-number form of the Gaussian bound, before the parity bookkeeping. -/
theorem OMA.p4_gauss_nat_aux (n b : ℕ) (h : 2 * b ≤ n) :
    2718 * (4 * ((n / 2 - b) * (n - b - n / 2))) * (n.choose b) ^ 4 ≤
      1000 * (n - b) * (n.choose (n / 2)) ^ 4 := by
  by_cases hD : n - b = 0
  · have hp : n / 2 - b = 0 := by omega
    rw [hp]
    simp
  · have hg := OMA.gauss_real n b h
    have hDpos : (0 : ℝ) < ((n - b : ℕ) : ℝ) := by
      have : 0 < n - b := Nat.pos_of_ne_zero hD
      exact_mod_cast this
    have hX0 : (0 : ℝ) ≤ (((n / 2 - b : ℕ) : ℝ) * ((n - b - n / 2 : ℕ) : ℝ)) / ((n - b : ℕ) : ℝ) := by
      positivity
    have hs := OMA.p4_real_step _ _ _ (Nat.cast_nonneg (n.choose b)) hX0 hg
    have hR : (2718 : ℝ) * (4 * (((n / 2 - b : ℕ) : ℝ) * ((n - b - n / 2 : ℕ) : ℝ))) *
        (n.choose b : ℝ) ^ 4 ≤ 1000 * ((n - b : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) ^ 4 := by
      have e : (2718 : ℝ) * (4 * (((n / 2 - b : ℕ) : ℝ) * ((n - b - n / 2 : ℕ) : ℝ))) *
          (n.choose b : ℝ) ^ 4 =
          ((n - b : ℕ) : ℝ) * (2718 * (4 * ((((n / 2 - b : ℕ) : ℝ) * ((n - b - n / 2 : ℕ) : ℝ)) /
            ((n - b : ℕ) : ℝ))) * (n.choose b : ℝ) ^ 4) := by
        field_simp
      rw [e]
      have := mul_le_mul_of_nonneg_left hs hDpos.le
      linarith
    exact_mod_cast hR

/- `(n-2b)^2 - 1 ≤ 4 (n/2 - b)(n - b - n/2)`: equality up to the parity of `n`. -/
theorem OMA.p4_parity (n b : ℕ) (h : 2 * b ≤ n) :
    (n - 2 * b) ^ 2 - 1 ≤ 4 * ((n / 2 - b) * (n - b - n / 2)) := by
  obtain ⟨u, hu⟩ : ∃ u, n / 2 - b = u := ⟨_, rfl⟩
  have hc : (n - b - n / 2 = u ∧ n - 2 * b = 2 * u) ∨
      (n - b - n / 2 = u + 1 ∧ n - 2 * b = 2 * u + 1) := by omega
  rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · rw [hu, e1, e2]
    have e : (2 * u) ^ 2 = 4 * (u * u) := by ring
    omega
  · rw [hu, e1, e2]
    have e : (2 * u + 1) ^ 2 = 4 * (u * (u + 1)) + 1 := by ring
    omega

/- Why: from `gauss_real`, with `X = (c-b)(n-b-c)/(n-b)`: `C(n,b)^4 exp(4X) ≤ C(n,c)^4`, and
`exp(4X) ≥ e * 4X ≥ 2.718 * 4X` (`Real.add_one_le_exp (4X-1)`, `Real.exp_one_gt_d9`).  Finally
`4 (c-b)(n-b-c) ≥ (n-2b)^2 - 1` (equal to `j^2` for even `n`, `j^2-1` for odd `n`). -/
theorem OMA.gauss_nat (n b : ℕ) (h : 2 * b ≤ n) :
    5436 * ((n - 2 * b) ^ 2 - 1) * (n.choose b) ^ 4 ≤
      1000 * (2 * n - 2 * b) * (n.choose (n / 2)) ^ 4 := by
  have h1 := OMA.p4_gauss_nat_aux n b h
  have h2 := OMA.p4_parity n b h
  have e : 2 * n - 2 * b = 2 * (n - b) := by omega
  rw [e]
  calc 5436 * ((n - 2 * b) ^ 2 - 1) * (n.choose b) ^ 4
      ≤ 5436 * (4 * ((n / 2 - b) * (n - b - n / 2))) * (n.choose b) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    _ = 2 * (2718 * (4 * ((n / 2 - b) * (n - b - n / 2))) * (n.choose b) ^ 4) := by ring
    _ ≤ 2 * (1000 * (n - b) * (n.choose (n / 2)) ^ 4) := Nat.mul_le_mul_left _ h1
    _ = 1000 * (2 * (n - b)) * (n.choose (n / 2)) ^ 4 := by ring

/- The final polynomial contradiction for `tail_large` (`n = 2b+m+1`, `j = m+1`):
`8 (b+m+1) b^2 ≤ (2b+m+1) (2b+m)^2` and `5125 (m+2) < 5436 m` for `m ≥ 33`. -/
theorem OMA.p4_poly (b m : ℕ) (hm : 33 ≤ m) :
    41000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2 <
      5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * (2 * b + m) ^ 2 := by
  have hA : 8 * (b + m + 1) * b ^ 2 ≤ (2 * b + m + 1) * (2 * b + m) ^ 2 := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have e : (2 * b + (k + 1) + 1) * (2 * b + (k + 1)) ^ 2 =
        8 * (b + (k + 1) + 1) * b ^ 2 +
          (4 * b ^ 2 * k + 6 * b * (k + 1) ^ 2 + (k + 1) ^ 3 + 4 * b * (k + 1) + (k + 1) ^ 2) := by
      ring
    rw [e]
    exact Nat.le_add_right _ _
  have hB : 5125 * (m + 2) < 5436 * m := by omega
  have hC : 0 < (2 * b + m + 1) * (2 * b + m) ^ 2 * (2 * (m + 2)) :=
    Nat.mul_pos (Nat.mul_pos (by omega) (pow_pos (by omega) 2)) (by omega)
  calc 41000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2
      = (5125 * (m + 2)) * (8 * (b + m + 1) * b ^ 2) * (2 * (m + 2)) := by ring
    _ ≤ (5125 * (m + 2)) * ((2 * b + m + 1) * (2 * b + m) ^ 2) * (2 * (m + 2)) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hA)
    _ = (5125 * (m + 2)) * ((2 * b + m + 1) * (2 * b + m) ^ 2 * (2 * (m + 2))) := by ring
    _ < (5436 * m) * ((2 * b + m + 1) * (2 * b + m) ^ 2 * (2 * (m + 2))) :=
        mul_lt_mul_of_pos_right hB hC
    _ = 5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * (2 * b + m) ^ 2 := by ring

/- The chain for `tail_large` in abstract naturals: `a = C(n,b)`, `c = C(n,n/2)`, `g = C(2n-2,n-1)`,
`n = 2b+m+1`. -/
theorem OMA.p4_chain (b m a c g : ℕ) (hm : 33 ≤ m) (hg : 0 < g)
    (h1 : 5436 * (m * (m + 2)) * a ^ 4 ≤ 1000 * (2 * (b + m + 1)) * c ^ 4)
    (h2 : 2 * (2 * b + m + 1) * c ^ 4 ≤ 41 * g ^ 2) :
    a ^ 2 * b * (m + 2) < (2 * b + m) * g := by
  by_contra hcon
  have hcon' : (2 * b + m) * g ≤ a ^ 2 * b * (m + 2) := not_lt.mp hcon
  have hsq : ((2 * b + m) * g) ^ 2 ≤ (a ^ 2 * b * (m + 2)) ^ 2 := Nat.pow_le_pow_left hcon' 2
  have key : 5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * (2 * b + m) ^ 2 * g ^ 2 ≤
      41000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2 * g ^ 2 := by
    calc 5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * (2 * b + m) ^ 2 * g ^ 2
        = 5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * ((2 * b + m) * g) ^ 2 := by ring
      _ ≤ 5436 * (m * (m + 2)) * (2 * (2 * b + m + 1)) * (a ^ 2 * b * (m + 2)) ^ 2 :=
          Nat.mul_le_mul_left _ hsq
      _ = (5436 * (m * (m + 2)) * a ^ 4) * ((2 * (2 * b + m + 1)) * b ^ 2 * (m + 2) ^ 2) := by ring
      _ ≤ (1000 * (2 * (b + m + 1)) * c ^ 4) * ((2 * (2 * b + m + 1)) * b ^ 2 * (m + 2) ^ 2) :=
          Nat.mul_le_mul_right _ h1
      _ = (2 * (2 * b + m + 1) * c ^ 4) * (1000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2) := by ring
      _ ≤ (41 * g ^ 2) * (1000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2) :=
          Nat.mul_le_mul_right _ h2
      _ = 41000 * (2 * (b + m + 1)) * b ^ 2 * (m + 2) ^ 2 * g ^ 2 := by ring
  have key2 := Nat.le_of_mul_le_mul_right key (pow_pos hg 2)
  exact absurd key2 (not_le.mpr (OMA.p4_poly b m hm))

/- Why (`j = n-2b ≥ 34`): if not, `(n-1)^2 g^2 ≤ C(n,b)^4 b^2 (j+1)^2` with `g = C(2n-2,n-1)`.  Multiply by
`5436 (j^2-1) * 2n`, use `gauss_nat` and `central_bound`, cancel `g^2 > 0`:
`5436 (j-1) n (n-1)^2 ≤ 41000 (n-b) b^2 (j+1)`.  But `8 (n-b) b^2 = (n+j)(n-j)^2 ≤ n (n-1)^2` and
`5125 (j+1) < 5436 (j-1)` for `j ≥ 34`. -/
theorem OMA.tail_large (n b : ℕ) (hn : 6000 ≤ n) (hb : 1 ≤ b) (hj : 34 + 2 * b ≤ n) :
    OMA.f n b < OMA.G n := by
  obtain ⟨m, hm⟩ : ∃ m, n = 2 * b + m + 1 := ⟨n - 2 * b - 1, by omega⟩
  have hm33 : 33 ≤ m := by omega
  have _ := hb
  have h1 := OMA.gauss_nat n b (by omega)
  have h2 := OMA.central_bound n (by omega)
  have hg : 0 < (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
  have e1 : n + 1 - 2 * b = m + 2 := by omega
  have e2 : n - 1 = 2 * b + m := by omega
  have e3 : (n - 2 * b) ^ 2 - 1 = m * (m + 2) := by
    have e : n - 2 * b = m + 1 := by omega
    rw [e]
    have e' : (m + 1) ^ 2 = m * (m + 2) + 1 := by ring
    omega
  have e4 : 2 * n - 2 * b = 2 * (b + m + 1) := by omega
  have e5 : 2 * n = 2 * (2 * b + m + 1) := by omega
  unfold OMA.f OMA.G
  generalize (2 * n - 2).choose (n - 1) = g at h2 hg ⊢
  generalize n.choose (n / 2) = c at h1 h2
  generalize n.choose b = a at h1 ⊢
  rw [e1, e2]
  rw [e3, e4] at h1
  rw [e5] at h2
  exact OMA.p4_chain b m a c g hm33 hg h1 h2

/- Why (`j = n-2b ≤ 33`): `C(n,b) ≤ C(n,n/2)` (`Nat.choose_le_middle`).  If not, then
`2n (n-1)^2 g^2 ≤ 2n C(n,n/2)^4 b^2 (j+1)^2 ≤ 41 g^2 b^2 (j+1)^2`, so `2 n (n-1)^2 ≤ 41 b^2 34^2 ≤ 11849 n^2`,
false for `n ≥ 5927`. -/
theorem OMA.tail_small (n b : ℕ) (hn : 6000 ≤ n) (hb : 2 * b ≤ n) (hj : n < 34 + 2 * b) :
    OMA.f n b < OMA.G n := by
  unfold OMA.f OMA.G
  have hcb := OMA.central_bound n (by omega)
  have h2 : n.choose b ≤ n.choose (n / 2) := Nat.choose_le_middle _ _
  have hg : 0 < (2 * n - 2).choose (n - 1) := Nat.choose_pos (by omega)
  have ht : n + 1 - 2 * b ≤ 34 := by omega
  generalize n.choose (n / 2) = c at hcb h2
  generalize (2 * n - 2).choose (n - 1) = g at hcb hg ⊢
  generalize n.choose b = a at h2 ⊢
  generalize n + 1 - 2 * b = t at ht ⊢
  by_contra hcon
  rw [not_lt] at hcon
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have e : m + 1 - 1 = m := by omega
  rw [e] at hcon
  have h3 : (m * g) ^ 2 ≤ (a ^ 2 * b * t) ^ 2 := Nat.pow_le_pow_left hcon 2
  have h4 : a ^ 4 ≤ c ^ 4 := Nat.pow_le_pow_left h2 4
  have h5 : (2 * b * t) ^ 2 ≤ ((m + 1) * 34) ^ 2 := Nat.pow_le_pow_left (Nat.mul_le_mul hb ht) 2
  have h6 : g ^ 2 * (8 * (m + 1) * m ^ 2) ≤ g ^ 2 * (41 * 1156 * (m + 1) ^ 2) := by
    calc g ^ 2 * (8 * (m + 1) * m ^ 2) = 8 * (m + 1) * (m * g) ^ 2 := by ring
      _ ≤ 8 * (m + 1) * (a ^ 2 * b * t) ^ 2 := Nat.mul_le_mul_left _ h3
      _ = a ^ 4 * (2 * (m + 1) * (2 * b * t) ^ 2) := by ring
      _ ≤ c ^ 4 * (2 * (m + 1) * (2 * b * t) ^ 2) := Nat.mul_le_mul_right _ h4
      _ = (2 * (m + 1) * c ^ 4) * (2 * b * t) ^ 2 := by ring
      _ ≤ (41 * g ^ 2) * (2 * b * t) ^ 2 := Nat.mul_le_mul_right _ hcb
      _ ≤ (41 * g ^ 2) * ((m + 1) * 34) ^ 2 := Nat.mul_le_mul_left _ h5
      _ = g ^ 2 * (41 * 1156 * (m + 1) ^ 2) := by ring
  have h7 := Nat.le_of_mul_le_mul_left h6 (by positivity)
  have h8 : (m + 1) * (8 * m ^ 2) ≤ (m + 1) * (47396 * (m + 1)) := by
    calc (m + 1) * (8 * m ^ 2) = 8 * (m + 1) * m ^ 2 := by ring
      _ ≤ 41 * 1156 * (m + 1) ^ 2 := h7
      _ = (m + 1) * (47396 * (m + 1)) := by ring
  have h9 := Nat.le_of_mul_le_mul_left h8 (by omega)
  have h10 : 5999 * m ≤ m * m := Nat.mul_le_mul_right m (by omega)
  nlinarith

/-! ## The statement side -/

/- Why: unfold `N`, `paths`: `paths (0,0) (1,1) = C(2,1) = 2`, `paths (1,1) (n,n) = C(2n-2,n-1)`,
`paths (1,1) B = C(n-2,b-1)`, `paths B (n,n) = C(n,n-b) = C(n,b)`, `paths B (1,1) = 0`. -/
theorem OMA.N_one_one (n b : ℕ) (hn : 3 ≤ n) (hb : 0 < b) (hbn : b < n) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (1, 1) =
      2 * ((2 * n - 2).choose (n - 1) : ℤ) - 2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  have e1 : n - 1 + (n - 1) = 2 * n - 2 := by omega
  have e2 : b - 1 + (n - b - 1) = n - 2 := by omega
  have e3 : n - b + (n - (n - b)) = n := by omega
  have c1 : 1 ≤ b ∧ 1 ≤ n - b := by omega
  have c3 : b ≤ n := by omega
  have c4 : 1 ≤ n := by omega
  have c5 : ¬ (b ≤ 1 ∧ n ≤ 1 + b) := by omega
  simp [OMA.S_arxiv_2609_01562.N, OMA.S_arxiv_2609_01562.paths, e1, e2, e3, c1, c3, c4, c5,
    Nat.choose_symm c3]

/- Why: `paths (0,0) (1,0) = 1`, `paths (1,0) (n,n) = C(2n-1,n-1)`, `paths (1,0) B = C(n-1,b-1)`,
`paths B (n,n) = C(n,b)`, `paths B (1,0) = 0`. -/
theorem OMA.N_one_zero (n b : ℕ) (hn : 3 ≤ n) (hb : 0 < b) (hbn : b < n) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (1, 0) =
      ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  have e1 : n - 1 + n = 2 * n - 1 := by omega
  have e2 : b - 1 + (n - b) = n - 1 := by omega
  have e3 : n - b + (n - (n - b)) = n := by omega
  have c1 : 1 ≤ b := by omega
  have c3 : b ≤ n := by omega
  have c4 : 1 ≤ n := by omega
  simp [OMA.S_arxiv_2609_01562.N, OMA.S_arxiv_2609_01562.paths, e1, e2, e3, c1, c3, c4,
    Nat.choose_symm c3]
  intro _ h0
  omega

/- Why: `paths (0,0) (0,1) = 1`, `paths (0,1) (n,n) = C(2n-1,n) = C(2n-1,n-1)`, `paths (0,1) B = C(n-1,b)`. -/
theorem OMA.N_zero_one (n b : ℕ) (hn : 3 ≤ n) (hb : 0 < b) (hbn : b < n) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (0, 1) =
      ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose b : ℤ) * (n.choose b : ℤ) := by
  have e1 : n + (n - 1) = 2 * n - 1 := by omega
  have e2 : b + (n - b - 1) = n - 1 := by omega
  have e3 : n - b + (n - (n - b)) = n := by omega
  have e4 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have c1 : 1 ≤ n - b := by omega
  have c3 : b ≤ n := by omega
  have c4 : 1 ≤ n := by omega
  simp [OMA.S_arxiv_2609_01562.N, OMA.S_arxiv_2609_01562.paths, e1, e2, e3, e4, c1, c3, c4,
    Nat.choose_symm c3]
  intro h0 _
  omega

/- Why: `paths (0,0) (n,n-1) = C(2n-1,n)`, `paths (n,n-1) (n,n) = 1`, `paths (n,n-1) B = 0`,
`paths (0,0) B = C(n,b)`, `paths B (n,n-1) = C(n-1,n-b) = C(n-1,b-1)`. -/
theorem OMA.N_last_x (n b : ℕ) (hn : 3 ≤ n) (hb : 0 < b) (hbn : b < n) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (n, n - 1) =
      ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  have e1 : n + (n - 1) = 2 * n - 1 := by omega
  have e2 : n - b + (n - 1 - (n - b)) = n - 1 := by omega
  have e3 : b + (n - b) = n := by omega
  have e4 : (2 * n - 1).choose n = (2 * n - 1).choose (n - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have e5 : (n - 1).choose (n - b) = (n - 1).choose (b - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have e6 : n - (n - 1) = 1 := by omega
  have c1 : n - b ≤ n - 1 := by omega
  have c3 : b ≤ n := by omega
  have c5 : ¬ (n ≤ b) := by omega
  simp [OMA.S_arxiv_2609_01562.N, OMA.S_arxiv_2609_01562.paths, e1, e2, e3, e4, e5, e6, c1, c3, c5]
  ring

/- Why: `paths (0,0) (n-1,n) = C(2n-1,n-1)`, `paths (n-1,n) (n,n) = 1`, `paths (n-1,n) B = 0`,
`paths B (n-1,n) = C(n-1,n-1-b) = C(n-1,b)`. -/
theorem OMA.N_last_y (n b : ℕ) (hn : 3 ≤ n) (hb : 0 < b) (hbn : b < n) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (n - 1, n) =
      ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose b : ℤ) * (n.choose b : ℤ) := by
  have e1 : n - 1 + n = 2 * n - 1 := by omega
  have e2 : n - 1 - b + (n - (n - b)) = n - 1 := by omega
  have e3 : b + (n - b) = n := by omega
  have e5 : (n - 1).choose (n - 1 - b) = (n - 1).choose b :=
    Nat.choose_symm (by omega)
  have e6 : n - (n - 1) = 1 := by omega
  have c1 : b ≤ n - 1 := by omega
  have c3 : b ≤ n := by omega
  have c6 : ¬ (n ≤ b + 1 ∧ n ≤ n - b) := by omega
  simp [OMA.S_arxiv_2609_01562.N, OMA.S_arxiv_2609_01562.paths, e1, e2, e3, e5, e6, c1, c3, c6]
  ring

/- Why: in ℤ, `n (n-1) * (RHS - LHS) = (n-1) C(2n-2,n-1) - C(n,b)^2 b (n+1-2b)`:
`n (2 C(2n-2,n-1) - C(2n-1,n-1)) = C(2n-2,n-1)` and
`n (n-1) (2 C(n-2,b-1) - C(n-1,b-1)) = C(n,b) b (n+1-2b)` (for `1 ≤ b ≤ n-1`; for `2b > n+1` the last factor is
negative in ℤ and the claim is only easier). -/
theorem OMA.keyZ (n b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) (hbn : b < n) (h : OMA.f n b < OMA.G n) :
    ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose (b - 1) : ℤ) * (n.choose b : ℤ) <
      2 * ((2 * n - 2).choose (n - 1) : ℤ) - 2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hk : k ≤ m := by omega
  unfold OMA.f OMA.G at h
  have e1 : 2 * (m + 2) - 1 = 2 * m + 3 := by omega
  have e2 : m + 2 - 1 = m + 1 := by omega
  have e3 : k + 1 - 1 = k := by omega
  have e4 : 2 * (m + 2) - 2 = 2 * m + 2 := by omega
  have e5 : m + 2 - 2 = m := by omega
  rw [e1, e2, e3, e4, e5]
  rw [e2, e4] at h
  have F1 : (2 * m + 3).choose (m + 1) = (2 * m + 2).choose m + (2 * m + 2).choose (m + 1) :=
    Nat.choose_succ_succ' (2 * m + 2) m
  have F2 : (2 * m + 2).choose (m + 1) * (m + 1) = (2 * m + 2).choose m * (m + 2) := by
    have h0 := Nat.choose_succ_right_eq (2 * m + 2) m
    have e : 2 * m + 2 - m = m + 2 := by omega
    rw [e] at h0
    exact h0
  have F3 : m.choose k * (m + 1) = (m + 1).choose k * (m + 1 - k) := Nat.choose_mul_succ_eq m k
  have F4 : (m + 1 + 1) * (m + 1).choose k = (m + 2).choose (k + 1) * (k + 1) :=
    Nat.add_one_mul_choose_eq (m + 1) k
  have hP : 0 < (2 * m + 2).choose (m + 1) := Nat.choose_pos (by omega)
  generalize (2 * m + 3).choose (m + 1) = c3 at F1 ⊢
  generalize (2 * m + 2).choose (m + 1) = P at F1 F2 hP h ⊢
  generalize (2 * m + 2).choose m = Q at F1 F2
  generalize (m + 2).choose (k + 1) = A at F4 h ⊢
  generalize (m + 1).choose k = u at F3 F4 ⊢
  generalize m.choose k = v at F3 ⊢
  have F1' : (c3 : ℤ) = (Q : ℤ) + (P : ℤ) := by exact_mod_cast F1
  have F2' : (P : ℤ) * ((m : ℤ) + 1) = (Q : ℤ) * ((m : ℤ) + 2) := by exact_mod_cast F2
  have F3' : (v : ℤ) * ((m : ℤ) + 1) = (u : ℤ) * ((m : ℤ) + 1 - (k : ℤ)) := by
    have e : ((m + 1 - k : ℕ) : ℤ) = (m : ℤ) + 1 - (k : ℤ) := by
      rw [Nat.cast_sub (by omega)]
      push_cast
      ring
    rw [← e]
    exact_mod_cast F3
  have F4' : ((m : ℤ) + 2) * (u : ℤ) = (A : ℤ) * ((k : ℤ) + 1) := by
    have h0 : (((m + 1 + 1) * u : ℕ) : ℤ) = ((A * (k + 1) : ℕ) : ℤ) := by rw [F4]
    push_cast at h0
    linarith
  have hI : ((m : ℤ) + 2) * ((m : ℤ) + 1) *
      ((2 * (P : ℤ) - 2 * (v : ℤ) * (A : ℤ)) - ((c3 : ℤ) - (u : ℤ) * (A : ℤ))) =
      ((m : ℤ) + 1) * (P : ℤ) - (A : ℤ) ^ 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1 - 2 * (k : ℤ)) := by
    linear_combination (-(((m : ℤ) + 2) * ((m : ℤ) + 1))) * F1' + ((m : ℤ) + 1) * F2'
      + (-2 * ((m : ℤ) + 2) * (A : ℤ)) * F3' + (-(((m : ℤ) + 1 - 2 * (k : ℤ)) * (A : ℤ))) * F4'
  have hpos : (0 : ℤ) <
      ((m : ℤ) + 1) * (P : ℤ) - (A : ℤ) ^ 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1 - 2 * (k : ℤ)) := by
    by_cases hc : 2 * k ≤ m + 1
    · have e : ((m + 2 + 1 - 2 * (k + 1) : ℕ) : ℤ) = (m : ℤ) + 1 - 2 * (k : ℤ) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        ring
      have h0 : ((A ^ 2 * (k + 1) * (m + 2 + 1 - 2 * (k + 1)) : ℕ) : ℤ) < (((m + 1) * P : ℕ) : ℤ) := by
        exact_mod_cast h
      rw [Nat.cast_mul, e] at h0
      push_cast at h0
      linarith
    · have h1 : (0 : ℤ) < ((m : ℤ) + 1) * (P : ℤ) := by positivity
      have h2 : (A : ℤ) ^ 2 * ((k : ℤ) + 1) * ((m : ℤ) + 1 - 2 * (k : ℤ)) ≤ 0 := by
        apply mul_nonpos_of_nonneg_of_nonpos
        · positivity
        · have : (m : ℤ) + 1 < 2 * (k : ℤ) := by exact_mod_cast (not_le.mp hc)
          linarith
      linarith
  rw [← hI] at hpos
  have hmm : (0 : ℤ) < ((m : ℤ) + 2) * ((m : ℤ) + 1) := by positivity
  by_contra hcon
  have hle : (2 * (P : ℤ) - 2 * (v : ℤ) * (A : ℤ)) - ((c3 : ℤ) - (u : ℤ) * (A : ℤ)) ≤ 0 := by
    linarith [not_lt.mp hcon]
  have hfin := mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmm) hle
  linarith

/- Why: `keyZ` at `n - b`, with `C(n-1,n-b-1) = C(n-1,b)`, `C(n,n-b) = C(n,b)`, `C(n-2,n-b-1) = C(n-2,b-1)`. -/
theorem OMA.keyZ' (n b : ℕ) (hn : 2 ≤ n) (hb : 0 < b) (hbn : b < n)
    (h : OMA.f n (n - b) < OMA.G n) :
    ((2 * n - 1).choose (n - 1) : ℤ) - ((n - 1).choose b : ℤ) * (n.choose b : ℤ) <
      2 * ((2 * n - 2).choose (n - 1) : ℤ) - 2 * ((n - 2).choose (b - 1) : ℤ) * (n.choose b : ℤ) := by
  have h0 := OMA.keyZ n (n - b) hn (by omega) (by omega) h
  have e1 : (n - 1).choose (n - b - 1) = (n - 1).choose b :=
    Nat.choose_symm_of_eq_add (by omega)
  have e2 : (n - 2).choose (n - b - 1) = (n - 2).choose (b - 1) :=
    Nat.choose_symm_of_eq_add (by omega)
  have e3 : n.choose (n - b) = n.choose b := Nat.choose_symm (by omega)
  rw [e1, e2, e3] at h0
  exact h0

/- Why: `C(n-2,b-1) ≤ C(n,b) ≤ C(n,n/2) =: c`, and `central_bound` with `n ≥ 496` gives
`992 c^4 ≤ 41 g^2`, hence `49 c^2 < 10 g` where `g = C(2n-2,n-1)`; also
`(n-1) g = 2 (2n-3) C(2n-4,n-2)`, so `3 C(2n-4,n-2) = 3 (n-1) g / (2 (2n-3))`, and
`3 (n-1) / (2 (2n-3)) + 10/49 < 1`. -/
theorem OMA.gen_gap (n b : ℕ) (hn : 496 ≤ n) (hb : 0 < b) (hbn : b < n) :
    3 * (2 * n - 4).choose (n - 2) + (n - 2).choose (b - 1) * n.choose b <
      (2 * n - 2).choose (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hcb := OMA.central_bound (m + 2) (by omega)
  have e1 : 2 * (m + 2) - 4 = 2 * m := by omega
  have e2 : m + 2 - 2 = m := by omega
  have e3 : k + 1 - 1 = k := by omega
  have e4 : 2 * (m + 2) - 2 = 2 * (m + 1) := by omega
  have e5 : m + 2 - 1 = m + 1 := by omega
  rw [e1, e2, e3, e4, e5]
  rw [e4, e5] at hcb
  have h1 : m.choose k ≤ (m + 2).choose (k + 1) := by
    calc m.choose k ≤ (m + 1).choose k := Nat.choose_le_succ m k
      _ ≤ (m + 1).choose k + (m + 1).choose (k + 1) := Nat.le_add_right _ _
      _ = (m + 2).choose (k + 1) := (Nat.choose_succ_succ' (m + 1) k).symm
  have h2 : (m + 2).choose (k + 1) ≤ (m + 2).choose ((m + 2) / 2) := Nat.choose_le_middle _ _
  have h3 := Nat.succ_mul_centralBinom_succ m
  rw [Nat.centralBinom_eq_two_mul_choose, Nat.centralBinom_eq_two_mul_choose] at h3
  have hg : 0 < (2 * (m + 1)).choose (m + 1) := Nat.choose_pos (by omega)
  generalize (m + 2).choose ((m + 2) / 2) = c at hcb h2
  generalize (2 * (m + 1)).choose (m + 1) = g at hcb h3 hg ⊢
  generalize (2 * m).choose m = h at h3 ⊢
  generalize (m + 2).choose (k + 1) = A at h1 h2 ⊢
  generalize m.choose k = v at h1 ⊢
  have h5 : 49 * c ^ 2 < 10 * g := by
    by_contra hcon
    rw [not_lt] at hcon
    have h6 : (10 * g) ^ 2 ≤ (49 * c ^ 2) ^ 2 := Nat.pow_le_pow_left hcon 2
    have h7 : 992 * c ^ 4 ≤ 41 * g ^ 2 :=
      le_trans (Nat.mul_le_mul_right _ (by omega)) hcb
    have h8 : 0 < g ^ 2 := by positivity
    have h6' : 100 * g ^ 2 ≤ 2401 * c ^ 4 := by
      calc 100 * g ^ 2 = (10 * g) ^ 2 := by ring
        _ ≤ (49 * c ^ 2) ^ 2 := h6
        _ = 2401 * c ^ 4 := by ring
    omega
  have h9 : v * A ≤ c ^ 2 := by
    calc v * A ≤ c * c := Nat.mul_le_mul (le_trans h1 h2) h2
      _ = c ^ 2 := by ring
  by_contra hcon
  rw [not_lt] at hcon
  have h10 : 39 * g < 147 * h := by
    generalize v * A = p at h9 hcon
    generalize c ^ 2 = q at h5 h9
    omega
  have h11 : g * (39 * (4 * m + 2)) < g * (147 * (m + 1)) := by
    calc g * (39 * (4 * m + 2)) = (39 * g) * (4 * m + 2) := by ring
      _ < (147 * h) * (4 * m + 2) := Nat.mul_lt_mul_of_pos_right h10 (by omega)
      _ = 147 * (2 * (2 * m + 1) * h) := by ring
      _ = 147 * ((m + 1) * g) := by rw [h3]
      _ = g * (147 * (m + 1)) := by ring
  have h12 := Nat.lt_of_mul_lt_mul_left h11
  omega

/-! ## Assembly -/

theorem OMA.paths_nonneg (P Q : ℕ × ℕ) : 0 ≤ OMA.S_arxiv_2609_01562.paths P Q := by
  unfold OMA.S_arxiv_2609_01562.paths
  split_ifs
  · exact Int.natCast_nonneg _
  · exact le_refl _

theorem OMA.N_le_T (n : ℕ) (B A : ℕ × ℕ) :
    OMA.S_arxiv_2609_01562.N n B A ≤
      OMA.S_arxiv_2609_01562.paths (0, 0) A * OMA.S_arxiv_2609_01562.paths A (n, n) := by
  unfold OMA.S_arxiv_2609_01562.N
  have h1 := OMA.paths_nonneg (0, 0) A
  have h2 := OMA.paths_nonneg A B
  have h3 := OMA.paths_nonneg B (n, n)
  have h4 := OMA.paths_nonneg (0, 0) B
  have h5 := OMA.paths_nonneg B A
  have h6 := OMA.paths_nonneg A (n, n)
  have h7 : 0 ≤ OMA.S_arxiv_2609_01562.paths (0, 0) A * OMA.S_arxiv_2609_01562.paths A B *
      OMA.S_arxiv_2609_01562.paths B (n, n) := mul_nonneg (mul_nonneg h1 h2) h3
  have h8 : 0 ≤ OMA.S_arxiv_2609_01562.paths (0, 0) B * OMA.S_arxiv_2609_01562.paths B A *
      OMA.S_arxiv_2609_01562.paths A (n, n) := mul_nonneg (mul_nonneg h4 h5) h6
  linarith

theorem OMA.T_eq (n x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) :
    OMA.S_arxiv_2609_01562.paths (0, 0) (x, y) * OMA.S_arxiv_2609_01562.paths (x, y) (n, n) =
      (((x + y).choose x * (n - x + (n - y)).choose (n - x) : ℕ) : ℤ) := by
  simp [OMA.S_arxiv_2609_01562.paths, hx, hy]

theorem OMA.G_pos (n : ℕ) (hn : 2 ≤ n) : 0 < OMA.G n := by
  unfold OMA.G
  apply Nat.mul_pos (by omega)
  exact Nat.choose_pos (by omega)

theorem OMA.tail (n b : ℕ) (hn : 6000 ≤ n) : OMA.f n b < OMA.G n := by
  by_cases h1 : 2 * b ≤ n
  · by_cases h2 : n < 34 + 2 * b
    · exact OMA.tail_small n b hn h1 h2
    · by_cases h3 : b = 0
      · subst h3
        have : OMA.f n 0 = 0 := by simp [OMA.f]
        rw [this]
        exact OMA.G_pos n (by omega)
      · exact OMA.tail_large n b hn (by omega) (by omega)
  · have : OMA.f n b = 0 := by
      unfold OMA.f
      rw [Nat.sub_eq_zero_of_le (by omega), Nat.mul_zero]
    rw [this]
    exact OMA.G_pos n (by omega)

/-- The KEY inequality. -/
theorem OMA.key (n b : ℕ) (hn : 496 ≤ n) : OMA.f n b < OMA.G n := by
  by_cases h : n < 6002
  · have h0 : OMA.stair 6000 2 1 ((2 : ℕ).choose 1) ((2 * 2 - 2).choose (2 - 1)) = true := by
      have e1 : (2 : ℕ).choose 1 = 2 := by decide
      rw [e1]
      exact OMA.stair_ok
    exact OMA.stair_sound 6000 2 1 (by omega) (by omega) h0 n (by omega) (by omega) hn b
  · exact OMA.tail n b (by omega)

theorem OMA.main_lt (n b x y : ℕ) (hn : 496 ≤ n) (hb : 0 < b) (hbn : b < n) (hx : x ≤ n) (hy : y ≤ n)
    (h00 : (x, y) ≠ (0, 0)) (hnn : (x, y) ≠ (n, n)) (h11 : (x, y) ≠ (1, 1))
    (hn1 : (x, y) ≠ (n - 1, n - 1)) :
    OMA.S_arxiv_2609_01562.N n (b, n - b) (x, y) < OMA.S_arxiv_2609_01562.N n (b, n - b) (1, 1) := by
  rw [OMA.N_one_one n b (by omega) hb hbn]
  by_cases hs1 : x + y = 1
  · have hc : (x = 1 ∧ y = 0) ∨ (x = 0 ∧ y = 1) := by omega
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, OMA.N_one_zero n b (by omega) hb hbn]
      exact OMA.keyZ n b (by omega) hb hbn (OMA.key n b hn)
    · rw [e1, e2, OMA.N_zero_one n b (by omega) hb hbn]
      exact OMA.keyZ' n b (by omega) hb hbn (OMA.key n (n - b) hn)
  by_cases hs2 : x + y + 1 = 2 * n
  · have hc : (x = n ∧ y = n - 1) ∨ (x = n - 1 ∧ y = n) := by omega
    rcases hc with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1, e2, OMA.N_last_x n b (by omega) hb hbn]
      exact OMA.keyZ n b (by omega) hb hbn (OMA.key n b hn)
    · rw [e1, e2, OMA.N_last_y n b (by omega) hb hbn]
      exact OMA.keyZ' n b (by omega) hb hbn (OMA.key n (n - b) hn)
  have hs0 : x + y ≠ 0 := by
    intro h0
    apply h00
    have hx0 : x = 0 := by omega
    have hy0 : y = 0 := by omega
    rw [hx0, hy0]
  have hs3 : x + y ≠ 2 * n := by
    intro h0
    apply hnn
    have hx0 : x = n := by omega
    have hy0 : y = n := by omega
    rw [hx0, hy0]
  have h1 := OMA.N_le_T n (b, n - b) (x, y)
  rw [OMA.T_eq n x y hx hy] at h1
  have h3 := OMA.T_bound n x y (by omega) hx hy (by omega) (by omega) h11 hn1
  have h4 := OMA.gen_gap n b hn hb hbn
  have h3' : (((x + y).choose x * (n - x + (n - y)).choose (n - x) : ℕ) : ℤ) ≤
      ((6 * (2 * n - 4).choose (n - 2) : ℕ) : ℤ) := by exact_mod_cast h3
  have h4' : ((3 * (2 * n - 4).choose (n - 2) + (n - 2).choose (b - 1) * n.choose b : ℕ) : ℤ) <
      (((2 * n - 2).choose (n - 1) : ℕ) : ℤ) := by exact_mod_cast h4
  push_cast at h3' h4'
  push_cast at h1
  linarith

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_01562.main := by
  intro n b hn hb hbn A hA hmax
  obtain ⟨x, y⟩ := A
  obtain ⟨hx, hy, h00, hnn⟩ := hA
  by_contra hcon
  have h11 : (x, y) ≠ (1, 1) := fun h => hcon (Or.inl h)
  have hn1 : (x, y) ≠ (n - 1, n - 1) := fun h => hcon (Or.inr h)
  have hin : OMA.S_arxiv_2609_01562.Inner n (1, 1) := by
    refine ⟨by simp; omega, by simp; omega, ?_, ?_⟩
    · intro h
      simp at h
    · intro h
      simp only [Prod.mk.injEq] at h
      omega
  have h1 := hmax (1, 1) hin
  have h2 := OMA.main_lt n b x y hn hb hbn hx hy h00 hnn h11 hn1
  exact absurd h1 (not_le.mpr h2)
