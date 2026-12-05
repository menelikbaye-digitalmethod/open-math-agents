import OMAStatements.S_oeis_a335340

-- Problem: OEIS A335340, North-East lattice paths from (0,0) to (n,n) by number of cyclic descents:
--   the row polynomial sum_{k=1..n} T(n,k) t^k has only real roots, for every n >= 1.
-- Upstream: statements/oeis-a335340.lean (declaration OMA.S_oeis_a335340.main)
--
-- Proof idea.
-- Part 1 (counting). A word with n ones and n zeros has cyclic descents = linear descents, plus one when it
--   starts with a zero and ends with a one. Words with a ones, b zeros and d linear descents number C(a,d) C(b,d).
--   Stripping the first and last letter in the exceptional case gives
--   T(n,k) + C(n-1,k)^2 = C(n-1,k-1)^2 + C(n,k)^2, that is T(n,k) = 2 C(n,k) C(n-1,k-1).
-- Part 2 (real roots). K = D^(n-1) [ (X-1)^(n-1) (X+1)^n ] has n real roots with multiplicity, by Rolle's
--   theorem applied n-1 times to a polynomial with 2n-1 real roots. By the Leibniz rule
--   K = (n-1)! sum_k C(n-1,k-1) C(n,k) (X-1)^(n-k) (X+1)^k. If z is a root of the row polynomial then z is not 1
--   and y = (z+1)/(z-1) is a root of K, hence real, hence z is real.

namespace A335340


/-!
Part A: the counting lemma `A335340.T_eq`.

Words are `s : Fin m → Bool`. We count nonempty words by number of ones, number of linear
descents and last letter (induction on appending a letter), then express the cyclic descent
count through the linear one.
-/


open Finset

/-- number of `true` entries of a word -/
def cnt_ones {m : ℕ} (s : Fin m → Bool) : ℕ := ∑ i, if s i = true then 1 else 0

/-- number of linear descents of a nonempty word -/
def cnt_des {m : ℕ} (s : Fin (m + 1) → Bool) : ℕ :=
  ∑ i : Fin m, if (s i.castSucc = true ∧ s i.succ = false) then 1 else 0

/-- append a letter -/
def cnt_snocB {m : ℕ} (u : Fin m → Bool) (x : Bool) : Fin (m + 1) → Bool :=
  @Fin.snoc m (fun _ => Bool) u x

/-- prepend a letter -/
def cnt_consB {m : ℕ} (x : Bool) (u : Fin m → Bool) : Fin (m + 1) → Bool :=
  @Fin.cons m (fun _ => Bool) x u

theorem cnt_snocB_castSucc {m : ℕ} (u : Fin m → Bool) (x : Bool) (i : Fin m) :
    cnt_snocB u x i.castSucc = u i := by
  simp [cnt_snocB]

theorem cnt_snocB_last {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    cnt_snocB u x (Fin.last m) = x := by
  simp [cnt_snocB]

theorem cnt_consB_succ {m : ℕ} (x : Bool) (u : Fin m → Bool) (i : Fin m) :
    cnt_consB x u i.succ = u i := by
  simp [cnt_consB]

theorem cnt_consB_zero {m : ℕ} (x : Bool) (u : Fin m → Bool) :
    cnt_consB x u 0 = x := by
  simp [cnt_consB]

theorem cnt_consB_last {m : ℕ} (x : Bool) (u : Fin (m + 1) → Bool) :
    cnt_consB x u (Fin.last (m + 1)) = u (Fin.last m) := by
  rw [← Fin.succ_last, cnt_consB_succ]

theorem cnt_sum_snocB {m : ℕ} (F : (Fin (m + 1) → Bool) → ℕ) :
    ∑ s, F s = ∑ u : Fin m → Bool, (F (cnt_snocB u true) + F (cnt_snocB u false)) := by
  rw [← Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (m + 1) => Bool))
    (fun x => F (cnt_snocB x.2 x.1)) F (fun x => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

theorem cnt_sum_consB {m : ℕ} (F : (Fin (m + 1) → Bool) → ℕ) :
    ∑ s, F s = ∑ u : Fin m → Bool, (F (cnt_consB true u) + F (cnt_consB false u)) := by
  rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 1) => Bool))
    (fun x => F (cnt_consB x.1 x.2)) F (fun x => rfl)]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]

theorem cnt_card_snocB {m : ℕ} (p : (Fin (m + 1) → Bool) → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ u : Fin m → Bool,
      ((if p (cnt_snocB u true) then 1 else 0) + (if p (cnt_snocB u false) then 1 else 0)) := by
  rw [Finset.card_filter, cnt_sum_snocB]

theorem cnt_card_consB {m : ℕ} (p : (Fin (m + 1) → Bool) → Prop) [DecidablePred p] :
    (univ.filter p).card = ∑ u : Fin m → Bool,
      ((if p (cnt_consB true u) then 1 else 0) + (if p (cnt_consB false u) then 1 else 0)) := by
  rw [Finset.card_filter, cnt_sum_consB]

theorem cnt_ones_snocB {m : ℕ} (u : Fin m → Bool) (x : Bool) :
    cnt_ones (cnt_snocB u x) = cnt_ones u + if x = true then 1 else 0 := by
  simp only [cnt_ones, Fin.sum_univ_castSucc, cnt_snocB_castSucc, cnt_snocB_last]

theorem cnt_des_snocB {m : ℕ} (u : Fin (m + 1) → Bool) (x : Bool) :
    cnt_des (cnt_snocB u x) =
      cnt_des u + if (u (Fin.last m) = true ∧ x = false) then 1 else 0 := by
  simp only [cnt_des, Fin.sum_univ_castSucc, Fin.succ_castSucc, Fin.succ_last,
    cnt_snocB_castSucc, cnt_snocB_last]

theorem cnt_ones_consB {m : ℕ} (x : Bool) (u : Fin m → Bool) :
    cnt_ones (cnt_consB x u) = (if x = true then 1 else 0) + cnt_ones u := by
  simp only [cnt_ones, Fin.sum_univ_succ, cnt_consB_zero, cnt_consB_succ]

theorem cnt_des_consB {m : ℕ} (x : Bool) (u : Fin (m + 1) → Bool) :
    cnt_des (cnt_consB x u) =
      (if (x = true ∧ u 0 = false) then 1 else 0) + cnt_des u := by
  simp only [cnt_des, Fin.sum_univ_succ, Fin.castSucc_zero, Fin.castSucc_succ,
    cnt_consB_zero, cnt_consB_succ]

theorem cnt_ones_le {m : ℕ} (s : Fin m → Bool) : cnt_ones s ≤ m := by
  unfold cnt_ones
  calc (∑ i, if s i = true then 1 else 0) ≤ ∑ _i : Fin m, 1 :=
        Finset.sum_le_sum (fun i _ => by split_ifs <;> simp)
    _ = m := by simp

theorem cnt_cyc_eq {m : ℕ} (s : Fin (m + 1) → Bool) :
    (univ.filter fun i => s i = true ∧ s (finRotate (m + 1) i) = false).card
      = cnt_des s + if (s (Fin.last m) = true ∧ s 0 = false) then 1 else 0 := by
  simp only [Finset.card_filter, cnt_des, Fin.sum_univ_castSucc, finRotate_succ_apply,
    Fin.coeSucc_eq_succ, Fin.last_add_one]

theorem cnt_ones_eq {m : ℕ} (s : Fin m → Bool) :
    (univ.filter fun i => s i = true).card = cnt_ones s :=
  Finset.card_filter _ _

/-- number of words of length `m + 1` with `a` ones, `d` linear descents and last letter `e` -/
def cnt_N (m a d : ℕ) (e : Bool) : ℕ :=
  (univ.filter fun s : Fin (m + 1) → Bool =>
    cnt_ones s = a ∧ cnt_des s = d ∧ s (Fin.last m) = e).card

theorem cnt_N_sum (m a d : ℕ) (e : Bool) :
    cnt_N m a d e = ∑ s : Fin (m + 1) → Bool,
      if (cnt_ones s = a ∧ cnt_des s = d ∧ s (Fin.last m) = e) then 1 else 0 :=
  Finset.card_filter _ _

theorem cnt_N_succ (m a d : ℕ) (e : Bool) :
    cnt_N (m + 1) a d e = ∑ u : Fin (m + 1) → Bool,
      ((if (cnt_ones u + 1 = a ∧ cnt_des u = d ∧ true = e) then 1 else 0) +
       (if (cnt_ones u = a ∧
          cnt_des u + (if u (Fin.last m) = true then 1 else 0) = d ∧ false = e)
        then 1 else 0)) := by
  unfold cnt_N
  rw [cnt_card_snocB]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  simp only [cnt_ones_snocB, cnt_des_snocB, cnt_snocB_last]
  simp

theorem cnt_N_succ_true (m a d : ℕ) :
    cnt_N (m + 1) (a + 1) d true = cnt_N m a d true + cnt_N m a d false := by
  rw [cnt_N_succ, cnt_N_sum, cnt_N_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem cnt_N_succ_true_zero (m d : ℕ) : cnt_N (m + 1) 0 d true = 0 := by
  rw [cnt_N_succ]
  simp

theorem cnt_N_succ_false_succ (m a d : ℕ) :
    cnt_N (m + 1) a (d + 1) false = cnt_N m a (d + 1) false + cnt_N m a d true := by
  rw [cnt_N_succ, cnt_N_sum, cnt_N_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem cnt_N_succ_false_zero (m a : ℕ) :
    cnt_N (m + 1) a 0 false = cnt_N m a 0 false := by
  rw [cnt_N_succ, cnt_N_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rcases h : u (Fin.last m) with _ | _ <;> simp [h]

theorem cnt_N_eq_zero (m a d : ℕ) (e : Bool) (h : m + 1 < a) : cnt_N m a d e = 0 := by
  unfold cnt_N
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro s _ hs
  have := cnt_ones_le s
  omega

theorem cnt_N_zero (a d : ℕ) (e : Bool) :
    cnt_N 0 a d e = if (d = 0 ∧ a = (if e = true then 1 else 0)) then 1 else 0 := by
  unfold cnt_N
  rw [cnt_card_snocB]
  simp only [cnt_ones_snocB, cnt_snocB_last]
  rcases e with _ | _ <;> simp [cnt_ones, cnt_des] <;> split_ifs <;> omega

/-- closed form for words ending with `true` -/
def cnt_Pf : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | a + 1, b, d => a.choose d * b.choose d

/-- closed form for words ending with `false` -/
def cnt_Zf : ℕ → ℕ → ℕ → ℕ
  | 0, _, 0 => 1
  | 0, _, _ + 1 => 0
  | _ + 1, _, 0 => 0
  | a + 1, b, d + 1 => a.choose d * b.choose (d + 1)

theorem cnt_closed : ∀ m a b d : ℕ, a + b = m + 1 →
    cnt_N m a d true = cnt_Pf a b d ∧ cnt_N m a d false = cnt_Zf a b d := by
  intro m
  induction m with
  | zero =>
    intro a b d h
    have ha : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases d with _ | d <;>
      simp [cnt_N_zero, cnt_Pf, cnt_Zf]
  | succ m ih =>
    intro a b d h
    constructor
    · rcases a with _ | a
      · simp [cnt_N_succ_true_zero, cnt_Pf]
      · have h0 := ih a b d (by omega)
        rw [cnt_N_succ_true, h0.1, h0.2]
        rcases a with _ | a <;> rcases d with _ | d <;>
          simp [cnt_Pf, cnt_Zf, Nat.choose_succ_succ] <;> ring
    · rcases b with _ | b
      · have h1 : ∀ d' e, cnt_N m a d' e = 0 := fun d' e => cnt_N_eq_zero m a d' e (by omega)
        obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
        rcases d with _ | d
        · rw [cnt_N_succ_false_zero, h1]
          simp [cnt_Zf]
        · rw [cnt_N_succ_false_succ, h1, h1]
          simp [cnt_Zf]
      · have ih1 := fun d' => ih a b d' (by omega)
        rcases d with _ | d
        · rw [cnt_N_succ_false_zero, (ih1 0).2]
          rcases a with _ | a <;> simp [cnt_Zf]
        · rw [cnt_N_succ_false_succ, (ih1 (d + 1)).2, (ih1 d).1]
          rcases a with _ | a <;> simp [cnt_Pf, cnt_Zf, Nat.choose_succ_succ] <;> ring

theorem cnt_total_eq (m a d : ℕ) :
    (univ.filter fun s : Fin (m + 1) → Bool => cnt_ones s = a ∧ cnt_des s = d).card
      = cnt_N m a d true + cnt_N m a d false := by
  rw [cnt_N_sum, cnt_N_sum, Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases h : s (Fin.last m) with _ | _ <;> simp [h]

theorem cnt_cond_eq (m a d : ℕ) :
    (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        cnt_ones s = a ∧ cnt_des s = d ∧ (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      = cnt_N m a d true := by
  rw [cnt_card_consB, cnt_N_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [cnt_ones_consB, cnt_des_consB, cnt_consB_zero, cnt_consB_last]
  simp

theorem cnt_split_eq (m a k : ℕ) :
    (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        cnt_ones s = a ∧ cnt_des s +
          (if (s (Fin.last (m + 1)) = true ∧ s 0 = false) then 1 else 0) = k + 1).card
      + (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        cnt_ones s = a ∧ cnt_des s = k + 1 ∧
          (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      = (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        cnt_ones s = a ∧ cnt_des s = k ∧
          (s (Fin.last (m + 1)) = true ∧ s 0 = false)).card
      + (univ.filter fun s : Fin (m + 1 + 1) → Bool =>
        cnt_ones s = a ∧ cnt_des s = k + 1).card := by
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun s _ => ?_)
  rcases h1 : s (Fin.last (m + 1)) with _ | _ <;> rcases h2 : s 0 with _ | _ <;> simp

theorem cnt_T_succ (n k : ℕ) :
    OMA.S_oeis_a335340.T (n + 1) k =
      (univ.filter fun s : Fin (2 * n + 1 + 1) → Bool =>
        cnt_ones s = n + 1 ∧ cnt_des s +
          (if (s (Fin.last (2 * n + 1)) = true ∧ s 0 = false) then 1 else 0) = k).card := by
  simp only [← cnt_cyc_eq, ← cnt_ones_eq]
  rfl

theorem T_eq (n k : ℕ) (hn : 1 ≤ n) (hk : 1 ≤ k) (hkn : k ≤ n) :
    OMA.S_oeis_a335340.T n k = 2 * (n.choose k * (n - 1).choose (k - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have h1 := cnt_split_eq (2 * n) (n + 1) k
  rw [← cnt_T_succ, cnt_cond_eq, cnt_cond_eq, cnt_total_eq] at h1
  have c1 := cnt_closed (2 * n) (n + 1) n (k + 1) (by omega)
  have c2 := cnt_closed (2 * n) (n + 1) n k (by omega)
  have c3 := cnt_closed (2 * n + 1) (n + 1) (n + 1) (k + 1) (by omega)
  rw [c1.1, c2.1, c3.1, c3.2] at h1
  simp only [cnt_Pf, cnt_Zf, Nat.choose_succ_succ] at h1
  simp only [Nat.add_sub_cancel, Nat.choose_succ_succ]
  nlinarith [h1]



/-!
Part B of the proof for OEIS A335340: every complex root of
`∑ k ∈ Icc 1 n, 2 * (n.choose k * (n - 1).choose (k - 1)) * X ^ k` is real, and the assembly lemma
deducing the target statement from the counting formula.

Route: `partB_K m = derivative^[m] ((X + 1) ^ (m + 1) * (X - 1) ^ m)` splits over the reals (Rolle, iterated),
Leibniz gives its explicit form, and the substitution `y = (z + 1) / (z - 1)` carries a root `z` of the
target polynomial (with `n = m + 1`) to a root `y` of `partB_K m`.
-/


open Polynomial

/-- The derivative of a real polynomial that splits also splits (Rolle plus a degree count). -/
theorem partB_splits_derivative (p : ℝ[X]) (hp : p.Splits) : (derivative p).Splits := by
  rw [splits_iff_card_roots] at hp ⊢
  have h1 := card_roots_le_derivative p
  have h2 := natDegree_derivative_le p
  have h3 := card_roots' (derivative p)
  by_cases h0 : p.natDegree = 0
  · rw [derivative_of_natDegree_zero h0]
    simp
  · omega

theorem partB_splits_iterate_derivative (p : ℝ[X]) (hp : p.Splits) (k : ℕ) :
    (derivative^[k] p).Splits := by
  induction k with
  | zero => simpa using hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact partB_splits_derivative _ ih

/-- The auxiliary real polynomial. -/
noncomputable def partB_K (m : ℕ) : ℝ[X] :=
  derivative^[m] ((X + C 1) ^ (m + 1) * (X - C 1) ^ m)

theorem partB_K_splits (m : ℕ) : (partB_K m).Splits :=
  partB_splits_iterate_derivative _ (((Splits.X_add_C 1).pow _).mul ((Splits.X_sub_C 1).pow _)) m

theorem partB_coeff_id (m k : ℕ) (hk : k ≤ m) :
    m.choose k * ((m + 1).descFactorial (m - k) * m.descFactorial k) =
      m.factorial * (m.choose k * (m + 1).choose (k + 1)) := by
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
  have h1 : (m + 1).choose (m - k) = (m + 1).choose (k + 1) := by
    rw [← Nat.choose_symm (by omega : k + 1 ≤ m + 1)]
    congr 1
    omega
  rw [h1, ← Nat.choose_mul_factorial_mul_factorial hk]
  ring

/-- Leibniz: the explicit form of `partB_K m`. -/
theorem partB_K_eq (m : ℕ) :
    partB_K m = ∑ k ∈ Finset.range (m + 1),
      ((m.factorial * (m.choose k * (m + 1).choose (k + 1)) : ℕ) : ℝ[X]) *
        ((X + C 1) ^ (k + 1) * (X - C 1) ^ (m - k)) := by
  unfold partB_K
  rw [iterate_derivative_mul]
  apply Finset.sum_congr rfl
  intro k hk
  have hk' : k ≤ m := by
    have := Finset.mem_range.mp hk
    omega
  rw [iterate_derivative_X_add_pow, iterate_derivative_X_sub_pow, ← partB_coeff_id m k hk']
  have e : m + 1 - (m - k) = k + 1 := by omega
  rw [e]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem partB_K_ne_zero (m : ℕ) : partB_K m ≠ 0 := by
  intro h
  have h1 : eval 1 (partB_K m) = (m.factorial : ℝ) * 2 ^ (m + 1) := by
    rw [partB_K_eq, eval_finsetSum, Finset.sum_range_succ, Finset.sum_eq_zero]
    · simp
      norm_num
    · intro k hk
      have : m - k ≠ 0 := by
        have := Finset.mem_range.mp hk
        omega
      simp [this]
  rw [h, eval_zero] at h1
  have h2 : (m.factorial : ℝ) * 2 ^ (m + 1) ≠ 0 := by positivity
  exact h2 h1.symm

/-- Every complex root of `partB_K m` is real. -/
theorem partB_K_root_real (m : ℕ) (y : ℂ) (hy : aeval y (partB_K m) = 0) : ∃ r : ℝ, y = (r : ℂ) := by
  have hroot : ((partB_K m).map (algebraMap ℝ ℂ)).IsRoot y := by
    rw [IsRoot.def, eval_map, ← aeval_def]
    exact hy
  obtain ⟨r, hr⟩ := (partB_K_splits m).mem_range_of_isRoot (partB_K_ne_zero m) hroot
  exact ⟨r, hr.symm⟩

theorem partB_aeval_K (m : ℕ) (y : ℂ) :
    aeval y (partB_K m) = ∑ k ∈ Finset.range (m + 1),
      ((m.factorial * (m.choose k * (m + 1).choose (k + 1)) : ℕ) : ℂ) *
        ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k)) := by
  rw [partB_K_eq, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [map_mul, map_pow, map_add, map_sub, aeval_X, map_one, map_natCast]

theorem partB_pow_id (m k : ℕ) (hk : k ≤ m) (z y : ℂ) (h1 : (z - 1) * (y - 1) = 2)
    (h2 : (z - 1) * (y + 1) = 2 * z) :
    (z - 1) ^ (m + 1) * ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k)) = 2 * 2 ^ m * z ^ (k + 1) := by
  have e : m + 1 = (k + 1) + (m - k) := by omega
  have h3 : (2 : ℂ) ^ (k + 1) * 2 ^ (m - k) = 2 * 2 ^ m := by
    rw [← pow_add, ← pow_succ']
    congr 1
    omega
  calc (z - 1) ^ (m + 1) * ((y + 1) ^ (k + 1) * (y - 1) ^ (m - k))
      = ((z - 1) * (y + 1)) ^ (k + 1) * ((z - 1) * (y - 1)) ^ (m - k) := by
        rw [mul_pow, mul_pow, e, pow_add]
        ring
    _ = (2 * z) ^ (k + 1) * 2 ^ (m - k) := by rw [h1, h2]
    _ = 2 * 2 ^ m * z ^ (k + 1) := by
        rw [mul_pow]
        linear_combination z ^ (k + 1) * h3

theorem partB_roots_real_aux (m : ℕ) (z : ℂ)
    (hz : ∑ k ∈ Finset.range (m + 1),
      ((2 * ((m + 1).choose (k + 1) * m.choose k) : ℕ) : ℂ) * z ^ (k + 1) = 0) :
    z.im = 0 := by
  by_cases hz1 : z = 1
  · simp [hz1]
  have hz1' : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  set y : ℂ := (z + 1) / (z - 1) with hy
  have h1 : (z - 1) * (y - 1) = 2 := by
    rw [hy]
    field_simp
    ring
  have h2 : (z - 1) * (y + 1) = 2 * z := by
    rw [hy]
    field_simp
    ring
  have hK : (z - 1) ^ (m + 1) * aeval y (partB_K m) = 0 := by
    have : (z - 1) ^ (m + 1) * aeval y (partB_K m) = (m.factorial : ℂ) * 2 ^ m *
        ∑ k ∈ Finset.range (m + 1),
          ((2 * ((m + 1).choose (k + 1) * m.choose k) : ℕ) : ℂ) * z ^ (k + 1) := by
      rw [partB_aeval_K, Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m := by
        have := Finset.mem_range.mp hk
        omega
      have hp := partB_pow_id m k hk' z y h1 h2
      push_cast
      linear_combination ((m.factorial : ℂ) * (m.choose k : ℂ) * ((m + 1).choose (k + 1) : ℂ)) * hp
    rw [this, hz, mul_zero]
  have hK0 : aeval y (partB_K m) = 0 := by
    rcases mul_eq_zero.mp hK with h | h
    · exact absurd (pow_eq_zero_iff (by omega) |>.mp h) hz1'
    · exact h
  obtain ⟨r, hr⟩ := partB_K_root_real m y hK0
  rw [hr] at h1 h2
  have hr1 : r - 1 ≠ 0 := by
    intro h
    have h4 : ((r : ℂ) - 1) = 0 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h, Complex.ofReal_zero]
    rw [h4, mul_zero] at h1
    norm_num at h1
  have h3 : z.im * (r - 1) = 0 := by
    have h5 := congrArg Complex.im h2
    simp at h5
    linarith
  rcases mul_eq_zero.mp h3 with h | h
  · exact h
  · exact absurd h hr1

theorem partB_sum_Icc_shift (f : ℕ → ℂ) (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 (m + 1), f k = ∑ j ∈ Finset.range (m + 1), f (j + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    exact (Finset.sum_range_succ (fun j => f (j + 1)) (m + 1)).symm

/-- Part B: all complex roots of the row polynomial (with the closed-form coefficients) are real. -/
theorem roots_real (n : ℕ) (hn : 1 ≤ n) (z : ℂ)
    (hz : Polynomial.aeval z
      (∑ k ∈ Finset.Icc 1 n,
        Polynomial.C (((2 * (n.choose k * (n - 1).choose (k - 1)) : ℕ) : ℚ)) * Polynomial.X ^ k : Polynomial ℚ) = 0) :
    z.im = 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  apply partB_roots_real_aux m z
  rw [map_sum] at hz
  simp only [map_mul, map_pow, aeval_X, map_natCast, Nat.add_sub_cancel] at hz
  rw [partB_sum_Icc_shift] at hz
  simpa using hz

/-- Assembly: the target statement follows from the counting formula. -/
theorem main_of_T_eq
    (hT : ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ n →
      OMA.S_oeis_a335340.T n k = 2 * (n.choose k * (n - 1).choose (k - 1))) :
    type_of% @OMA.S_oeis_a335340.main := by
  intro n hn z hz
  apply roots_real n hn z
  have h : OMA.S_oeis_a335340.rowPoly n = ∑ k ∈ Finset.Icc 1 n,
      C (((2 * (n.choose k * (n - 1).choose (k - 1)) : ℕ) : ℚ)) * X ^ k := by
    unfold OMA.S_oeis_a335340.rowPoly
    apply Finset.sum_congr rfl
    intro k hk
    rw [Finset.mem_Icc] at hk
    rw [hT n k hn hk.1 hk.2]
  rw [← h]
  exact hz


end A335340

theorem OMA.solution : type_of% @OMA.S_oeis_a335340.main :=
  A335340.main_of_T_eq A335340.T_eq
