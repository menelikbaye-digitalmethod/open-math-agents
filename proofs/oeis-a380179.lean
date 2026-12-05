import OMAStatements.S_oeis_a380179

/-!
Proof. Let `R(n,k)` count the restricted growth strings of length `n` with `f i = i` for `i < k`.
Splitting on `f k = k` (giving `R(n+1,k+1)`) or `f k < k` (delete position `k` with
`Fin.removeNth`, `k` choices for the value) gives `R(n+1,k) = k R(n,k) + R(n+1,k+1)` and
`R(n,n) = 1`, so `R(n,k) = c(n-k,k)` with `c(m+1,b) = b c(m,b) + c(m,b+1)`, `c(0,b) = 1`.
The closed form `c(m,k) = Sum_{s<=m} (k+s)^m / s! * E(m-s)`, `E(r) = Sum_{l<=r} (-1)^l / l!`,
satisfies the same recursion (the difference is an `(m+1)`-th forward difference of a degree-`m`
polynomial, `fwdDiff_iter_pow_eq_zero_of_lt`). Summing over `k` and swapping sums gives
`D(n-1) = Sum_i E(n-1-i) Sum_{j<=i+1} (i+1)^(n-1-i+j) / j!`, and expanding `T` (with
`Sum_{k<n} binomial(n,k) = 2^n - 1`) gives the same `D(n-1)` for the right side.
-/

namespace OMA.S_oeis_a380179

open Finset


def c : ℕ → ℕ → ℕ
  | 0, _ => 1
  | m + 1, b => b * c m b + c m (b + 1)


def S {n : ℕ} (f : Fin n → ℕ) (i : Fin n) : ℕ := (Finset.univ.filter fun j => j < i).sup fun j => f j + 1

def Rset (n k : ℕ) : Finset (Fin n → ℕ) :=
  (rgs n).filter fun f => ∀ i : Fin n, (i : ℕ) < k → f i = (i : ℕ)

lemma mem_rgs {n : ℕ} {f : Fin n → ℕ} : f ∈ rgs n ↔ (∀ i, f i < n) ∧ ∀ i, f i ≤ S f i := by
  simp [rgs, S, Fintype.mem_piFinset]

lemma le_S {n : ℕ} {f : Fin n → ℕ} {i j : Fin n} (h : j < i) : f j + 1 ≤ S f i := by
  unfold S
  exact le_sup (f := fun j => f j + 1) (mem_filter.2 ⟨mem_univ _, h⟩)

lemma S_le {n : ℕ} {f : Fin n → ℕ} {i : Fin n} {b : ℕ} (h : ∀ j, j < i → f j + 1 ≤ b) :
    S f i ≤ b := by
  unfold S
  exact Finset.sup_le fun j hj => h j (mem_filter.1 hj).2

lemma cond_le {n : ℕ} {f : Fin n → ℕ} (h : ∀ i, f i ≤ S f i) : ∀ i : Fin n, f i ≤ i := by
  have key : ∀ m, ∀ i : Fin n, (i : ℕ) = m → f i ≤ m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro i hi
      refine (h i).trans (S_le fun j hj => ?_)
      have hj' : (j : ℕ) < m := by rw [← hi]; exact hj
      have := ih j hj' j rfl
      omega
  exact fun i => key i i rfl

lemma sa_val {n : ℕ} (p : Fin (n + 1)) (i : Fin n) :
    ((p.succAbove i : Fin (n + 1)) : ℕ) = if (i : ℕ) < p then (i : ℕ) else i + 1 := by
  split_ifs with h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by rw [Fin.lt_def]; simpa using h)]; simp
  · rw [Fin.succAbove_of_le_castSucc _ _ (by rw [Fin.le_def]; simp; omega)]; simp

lemma pre_le {n : ℕ} {g : Fin n → ℕ} {i : Fin n} (h : ∀ j : Fin n, (j : ℕ) < i → g j = j) :
    (i : ℕ) ≤ S g i := by
  rcases Nat.eq_zero_or_pos (i : ℕ) with h0 | hpos
  · omega
  · have hj : (⟨(i : ℕ) - 1, by omega⟩ : Fin n) < i := by rw [Fin.lt_def]; simp; omega
    have h1 := le_S (f := g) hj
    rw [h _ hj] at h1
    simp at h1
    omega

lemma Rset_top (n : ℕ) : (Rset n n).card = 1 := by
  rw [card_eq_one]
  refine ⟨fun i => (i : ℕ), ?_⟩
  ext f
  simp only [Rset, mem_filter, mem_singleton, mem_rgs]
  constructor
  · rintro ⟨-, h⟩
    funext i
    exact h i i.2
  · rintro rfl
    exact ⟨⟨fun i => i.2, fun i => pre_le fun j _ => rfl⟩, fun i _ => rfl⟩

lemma Rset_rec (n k : ℕ) (hk : k ≤ n) :
    (Rset (n + 1) k).card = k * (Rset n k).card + (Rset (n + 1) (k + 1)).card := by
  set K : Fin (n + 1) := ⟨k, by omega⟩ with hKdef
  have hKv : (K : ℕ) = k := rfl
  rw [← card_filter_add_card_filter_not (s := Rset (n + 1) k) (fun f => f K = k)]
  have eq1 : (Rset (n + 1) k).filter (fun f => f K = k) = Rset (n + 1) (k + 1) := by
    ext f
    simp only [Rset, mem_filter]
    constructor
    · rintro ⟨⟨hr, hp⟩, hK⟩
      refine ⟨hr, fun i hi => ?_⟩
      by_cases hik : (i : ℕ) < k
      · exact hp i hik
      · have : i = K := Fin.ext (by rw [hKv]; omega)
        rw [this, hK]
    · rintro ⟨hr, hp⟩
      exact ⟨⟨hr, fun i hi => hp i (by omega)⟩, hp K (by rw [hKv]; omega)⟩
  have eq2 : ((Rset (n + 1) k).filter (fun f => ¬ f K = k)).card =
      ((Rset n k) ×ˢ (range k)).card := by
    apply card_nbij' (fun f => (Fin.removeNth K f, f K)) (fun p => Fin.insertNth K p.2 p.1)
    · intro f hf
      rw [mem_coe] at hf ⊢
      simp only [Rset, mem_filter, mem_rgs] at hf
      obtain ⟨⟨⟨hv, hc⟩, hp⟩, hne⟩ := hf
      have hfK : f K < k := by
        have h1 : f K ≤ k := (hc K).trans (S_le fun j hj => by
          have hj' : (j : ℕ) < k := by rw [← hKv]; exact hj
          rw [hp j hj']; omega)
        omega
      have hsa : ∀ i : Fin n, (i : ℕ) < k → f (K.succAbove i) = (i : ℕ) := by
        intro i hi
        have hv' : ((K.succAbove i : Fin (n + 1)) : ℕ) = i := by rw [sa_val, hKv, if_pos hi]
        rw [hp _ (by omega), hv']
      have hg_pre : ∀ i : Fin n, (i : ℕ) < k → Fin.removeNth K f i = (i : ℕ) := fun i hi => hsa i hi
      have hg_cond : ∀ i, Fin.removeNth K f i ≤ S (Fin.removeNth K f) i := by
        intro i
        by_cases hik : (i : ℕ) < k
        · rw [hg_pre i hik]
          exact pre_le fun j hj => hg_pre j (by omega)
        · have hk1 : 1 ≤ k := by omega
          have hkS : k ≤ S (Fin.removeNth K f) i := by
            have hj : (⟨k - 1, by omega⟩ : Fin n) < i := by rw [Fin.lt_def]; simp; omega
            have h1 := le_S (f := Fin.removeNth K f) hj
            rw [hg_pre _ (by simp; omega)] at h1
            simp at h1
            omega
          show f (K.succAbove i) ≤ _
          refine (hc _).trans (S_le fun j hj => ?_)
          rcases Fin.eq_self_or_eq_succAbove K j with rfl | ⟨j', rfl⟩
          · omega
          · rw [Fin.succAbove_lt_succAbove_iff] at hj
            exact le_S (f := Fin.removeNth K f) hj
      simp only [Rset, mem_filter, mem_rgs, mem_product, mem_range]
      refine ⟨⟨⟨fun i => ?_, hg_cond⟩, hg_pre⟩, hfK⟩
      have := cond_le hg_cond i
      omega
    · rintro ⟨g, v⟩ hgv
      rw [mem_coe] at hgv ⊢
      simp only [Rset, mem_filter, mem_rgs, mem_product, mem_range] at hgv
      obtain ⟨⟨⟨hv, hc⟩, hp⟩, hvk⟩ := hgv
      simp only
      have hFK : (Fin.insertNth K v g : Fin (n + 1) → ℕ) K = v := Fin.insertNth_apply_same _ _ _
      have hFs : ∀ i, (Fin.insertNth K v g : Fin (n + 1) → ℕ) (K.succAbove i) = g i :=
        fun i => Fin.insertNth_apply_succAbove _ _ _ _
      have hF_pre : ∀ j : Fin (n + 1), (j : ℕ) < k → (Fin.insertNth K v g : Fin (n + 1) → ℕ) j = (j : ℕ) := by
        intro j hj
        rcases Fin.eq_self_or_eq_succAbove K j with rfl | ⟨j', rfl⟩
        · omega
        · have hv' : ((K.succAbove j' : Fin (n + 1)) : ℕ) = j' := by
            rw [sa_val, hKv]
            split_ifs with h
            · rfl
            · rw [sa_val, hKv, if_neg h] at hj; omega
          rw [hFs, hv', hp j' (by omega)]
      simp only [Rset, mem_filter, mem_rgs]
      refine ⟨⟨⟨fun j => ?_, fun j => ?_⟩, hF_pre⟩, by rw [hFK]; omega⟩
      · rcases Fin.eq_self_or_eq_succAbove K j with rfl | ⟨j', rfl⟩
        · rw [hFK]; omega
        · rw [hFs]; have := hv j'; omega
      · rcases Fin.eq_self_or_eq_succAbove K j with rfl | ⟨j', rfl⟩
        · rw [hFK]
          have := pre_le (g := (Fin.insertNth K v g : Fin (n + 1) → ℕ)) (i := K) (fun j hj => hF_pre j (by rw [hKv] at hj; exact hj))
          rw [hKv] at this
          omega
        · rw [hFs]
          refine (hc j').trans (S_le fun j hj => ?_)
          rw [← hFs]
          exact le_S (Fin.succAbove_lt_succAbove_iff.2 hj)
    · intro f hf
      exact Fin.insertNth_self_removeNth K f
    · rintro ⟨g, v⟩ hgv
      simp
  rw [eq1, eq2, card_product, card_range]
  ring

lemma R_eq (m : ℕ) : ∀ k, (Rset (m + k) k).card = c m k := by
  induction m with
  | zero => intro k; rw [zero_add, Rset_top]; rfl
  | succ m ih =>
    intro k
    rw [show m + 1 + k = (m + k) + 1 by ring, Rset_rec (m + k) k (by omega), ih k,
      show m + k + 1 = m + (k + 1) by ring, ih (k + 1)]
    rfl



lemma diff_zero (m : ℕ) (y : ℚ) :
    ∑ s ∈ range (m + 2), ((-1 : ℚ) ^ (m + 1 - s) * (m + 1).choose s) * (y + s) ^ m = 0 := by
  have h1 := congrFun (fwdDiff_iter_pow_eq_zero_of_lt (R := ℚ) (j := m) (n := m + 1) (by omega)) y
  rw [fwdDiff_iter_eq_sum_shift] at h1
  simp only [Pi.zero_apply] at h1
  rw [← h1]
  apply sum_congr rfl
  intro s hs
  simp [zsmul_eq_mul, nsmul_eq_mul]

def E (r : ℕ) : ℚ := ∑ l ∈ range (r + 1), (-1 : ℚ) ^ l / (l.factorial : ℚ)

def ψ (m k : ℕ) : ℚ := ∑ s ∈ range (m + 1), ((k : ℚ) + s) ^ m / (s.factorial : ℚ) * E (m - s)

lemma zero_sum (m : ℕ) (y : ℚ) :
    ∑ s ∈ range (m + 2), (y + s) ^ m / (s.factorial : ℚ) *
      ((-1 : ℚ) ^ (m + 1 - s) / ((m + 1 - s).factorial : ℚ)) = 0 := by
  have h := diff_zero m y
  have : ∑ s ∈ range (m + 2), (y + s) ^ m / (s.factorial : ℚ) *
      ((-1 : ℚ) ^ (m + 1 - s) / ((m + 1 - s).factorial : ℚ)) =
      (1 / ((m + 1).factorial : ℚ)) *
        ∑ s ∈ range (m + 2), ((-1 : ℚ) ^ (m + 1 - s) * (m + 1).choose s) * (y + s) ^ m := by
    rw [mul_sum]
    apply sum_congr rfl
    intro s hs
    have hs' : s ≤ m + 1 := by rw [mem_range] at hs; omega
    have hc := Nat.choose_mul_factorial_mul_factorial hs'
    have hc' : ((m + 1).choose s : ℚ) * (s.factorial : ℚ) * ((m + 1 - s).factorial : ℚ) =
        ((m + 1).factorial : ℚ) := by exact_mod_cast hc
    have h1 : (s.factorial : ℚ) ≠ 0 := by positivity
    have h2 : ((m + 1 - s).factorial : ℚ) ≠ 0 := by positivity
    have h3 : ((m + 1).factorial : ℚ) ≠ 0 := by positivity
    have h4 : ((m + 1).choose s : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hs').ne'
    rw [← hc']
    field_simp
  rw [this, h, mul_zero]

lemma key (m k : ℕ) :
    ∑ s ∈ range (m + 2), ((k : ℚ) + s) ^ m / (s.factorial : ℚ) * E (m + 1 - s) = ψ m k := by
  have hz := zero_sum m (k : ℚ)
  have hsplit : ∀ s ∈ range (m + 1), E (m + 1 - s) =
      E (m - s) + (-1 : ℚ) ^ (m + 1 - s) / ((m + 1 - s).factorial : ℚ) := by
    intro s hs
    have hs' : m + 1 - s = (m - s) + 1 := by rw [mem_range] at hs; omega
    rw [hs', E, sum_range_succ, E]
  rw [sum_range_succ] at hz ⊢
  rw [sum_congr rfl (fun s hs => by rw [hsplit s hs])]
  simp only [mul_add, sum_add_distrib]
  unfold ψ
  have e0 : E (m + 1 - (m + 1)) = 1 := by simp [E]
  rw [e0]
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hz ⊢
  linarith

lemma psi_rec (m k : ℕ) : ψ (m + 1) k = k * ψ m k + ψ m (k + 1) := by
  have h1 : ψ m (k + 1) = ∑ s ∈ range (m + 2),
      ((k : ℚ) + s) ^ m * s / (s.factorial : ℚ) * E (m + 1 - s) := by
    rw [sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_div, zero_mul, add_zero]
    unfold ψ
    apply sum_congr rfl
    intro s hs
    rw [Nat.factorial_succ]
    have hs1 : m + 1 - (s + 1) = m - s := by omega
    rw [hs1]
    push_cast
    have : (s.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    ring
  rw [h1, ← key m k, mul_sum, ← sum_add_distrib]
  unfold ψ
  apply sum_congr rfl
  intro s hs
  ring

lemma c_eq (m : ℕ) : ∀ k, (c m k : ℚ) = ψ m k := by
  induction m with
  | zero => intro k; simp [c, ψ, E]
  | succ m ih =>
    intro k
    rw [psi_rec, c]
    push_cast
    rw [ih, ih]

def D (m : ℕ) : ℚ := ∑ i ∈ range (m + 1), E (m - i) *
  ∑ j ∈ range (i + 2), ((i + 1 : ℚ) ^ (m - i + j) / (j.factorial : ℚ))

lemma lhs_eq (m : ℕ) : ∑ k ∈ range (m + 2), ψ (m + 1 - k) k = D m := by
  have s1 : ∀ k ∈ range (m + 2), ψ (m + 1 - k) k =
      ∑ t ∈ Ico k (m + 2), (t : ℚ) ^ (m + 1 - k) / ((t - k).factorial : ℚ) * E (m + 1 - t) := by
    intro k hk
    rw [mem_range] at hk
    rw [sum_Ico_eq_sum_range]
    unfold ψ
    have : m + 2 - k = m + 1 - k + 1 := by omega
    rw [this]
    apply sum_congr rfl
    intro s hs
    rw [Nat.add_sub_cancel_left]
    push_cast
    congr 2
    omega
  rw [sum_congr rfl s1, range_eq_Ico, sum_Ico_Ico_comm]
  rw [← range_eq_Ico, sum_range_succ']
  simp only [Nat.Ico_zero_eq_range]
  have t0 : ∑ k ∈ range (0 + 1), ((0 : ℕ) : ℚ) ^ (m + 1 - k) / (((0 : ℕ) - k).factorial : ℚ) *
      E (m + 1 - 0) = 0 := by simp
  rw [t0, add_zero]
  unfold D
  apply sum_congr rfl
  intro i hi
  rw [mem_range] at hi
  rw [mul_sum, ← sum_range_reflect]
  apply sum_congr rfl
  intro j hj
  rw [mem_range] at hj
  have e1 : m + 1 - (i + 1 + 1 - 1 - j) = m - i + j := by omega
  have e2 : i + 1 - (i + 1 + 1 - 1 - j) = j := by omega
  have e3 : m + 1 - (i + 1) = m - i := by omega
  rw [e1, e2, e3]
  push_cast
  ring

lemma rhs_eq (m : ℕ) : 2 ^ (m + 1) + ∑ k ∈ Ico 1 (m + 1), T m k = D m := by
  have hT0 : T m 0 = 1 := by
    simp [T, Finset.sum_range_succ]
  have hsum : ∑ k ∈ Ico 1 (m + 1), T m k = ∑ k ∈ range (m + 1), T m k - 1 := by
    rw [sum_Ico_eq_sum_range, sum_range_succ' (fun k => T m k), hT0, Nat.add_sub_cancel]
    simp only [add_comm 1]
    ring
  have hch : ∑ k ∈ range (m + 1), ((m + 1).choose k : ℚ) = 2 ^ (m + 1) - 1 := by
    have h := Nat.sum_range_choose (m + 1)
    rw [sum_range_succ, Nat.choose_self] at h
    have h' : (∑ k ∈ range (m + 1), ((m + 1).choose k : ℚ)) + 1 = 2 ^ (m + 1) := by
      exact_mod_cast h
    linarith
  have hdbl : ∑ k ∈ range (m + 1), ∑ i ∈ range (k + 1), ∑ j ∈ range (i + 2),
      ((i + 1 : ℚ) ^ (m - i + j) * (-1) ^ (k - i) / ((j.factorial : ℚ) * ((k - i).factorial : ℚ)))
      = D m := by
    rw [range_eq_Ico]
    simp only [← Nat.Ico_zero_eq_range]
    rw [← sum_Ico_Ico_comm]
    simp only [Nat.Ico_zero_eq_range]
    unfold D
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [sum_comm, mul_sum]
    apply sum_congr rfl
    intro j hj
    rw [sum_Ico_eq_sum_range, E, mul_comm, mul_sum]
    have : m + 1 - i = m - i + 1 := by omega
    rw [this]
    apply sum_congr rfl
    intro l hl
    rw [Nat.add_sub_cancel_left]
    have : (j.factorial : ℚ) ≠ 0 := by positivity
    have : (l.factorial : ℚ) ≠ 0 := by positivity
    field_simp
  rw [hsum]
  unfold T
  rw [sum_add_distrib, sum_neg_distrib, hch, hdbl]
  ring

theorem final (n : ℕ) : ∑ k ∈ range (n + 1), ψ (n - k) k = 2 ^ n + ∑ k ∈ Ico 1 n, T (n - 1) k := by
  rcases n with _ | m
  · simp [ψ, E]
  · rw [show m + 1 - 1 = m from rfl, lhs_eq, rhs_eq]


theorem solution_main : ∀ n : ℕ,
    (A347420 n : ℚ) = 2 ^ n + ∑ k ∈ Finset.Ico 1 n, T (n - 1) k := by
  intro n
  rw [← final n]
  unfold A347420
  push_cast
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := by rw [mem_range] at hk; omega
  have h := R_eq (n - k) k
  rw [Nat.sub_add_cancel hk'] at h
  rw [← c_eq, ← h]
  rfl

end OMA.S_oeis_a380179

theorem OMA.solution : type_of% @OMA.S_oeis_a380179.main := OMA.S_oeis_a380179.solution_main
