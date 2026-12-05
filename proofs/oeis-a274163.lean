import OMAStatements.S_oeis_a274163
import Mathlib

/-!
OEIS A274163. With `x = k * i` and `y = x ^ 2 = -k ^ 2`, every element of the tree is
`A(y) + x * B(y)` for a pair `(A, B)` of polynomials with natural coefficients: adding `1` sends
`(A, B)` to `(A + 1, B)` and multiplying by `x` sends it to `(y * B, A)`. In generation `n` all
coefficients are at most `n`, so for `k > n` the pair is determined by the value and the value is
real exactly when `B = 0`. The pairs with `B = 0` and the pairs with `A = 0` are counted by
`e (n + 2) = e (n + 1) + z (n + 1)` and `z (n + 2) = e (n + 1)`, which gives the Fibonacci numbers.
-/

namespace OMA.A274163

open OMA.S_oeis_a274163 Polynomial

open Classical in
noncomputable def Q : ℕ → Finset (ℕ[X] × ℕ[X])
  | 0 => {(0, 0)}
  | 1 => {(1, 0)}
  | (n + 2) =>
    (Q (n + 1)).image (fun q => (q.1 + 1, q.2)) ∪ (Q (n + 1)).image (fun q => (X * q.2, q.1))

open Classical in
lemma Q_zero : Q 0 = {(0, 0)} := rfl

open Classical in
lemma Q_one : Q 1 = {(1, 0)} := rfl

open Classical in
lemma Q_succ_succ (n : ℕ) : Q (n + 2) =
    (Q (n + 1)).image (fun q => (q.1 + 1, q.2)) ∪ (Q (n + 1)).image (fun q => (X * q.2, q.1)) :=
  rfl

noncomputable def ev (k : ℕ) (A : ℕ[X]) : ℤ := (A.map (Nat.castRingHom ℤ)).eval (-(k : ℤ) ^ 2)

noncomputable def val (k : ℕ) (q : ℕ[X] × ℕ[X]) : GaussianInt := ⟨ev k q.1, k * ev k q.2⟩

lemma val_f1 (k : ℕ) (q : ℕ[X] × ℕ[X]) : val k (q.1 + 1, q.2) = val k q + 1 := by
  apply Zsqrtd.ext
  · simp [val, ev, Zsqrtd.re_add, Zsqrtd.re_one]
  · simp [val, ev, Zsqrtd.im_add, Zsqrtd.im_one]

lemma val_f2 (k : ℕ) (q : ℕ[X] × ℕ[X]) :
    val k (X * q.2, q.1) = (⟨0, (k : ℤ)⟩ : GaussianInt) * val k q := by
  apply Zsqrtd.ext
  · simp [val, ev, Zsqrtd.re_mul]
    ring
  · simp [val, ev, Zsqrtd.im_mul]

lemma gen_eq (k n : ℕ) : gen ⟨0, (k : ℤ)⟩ n = (Q n).image (val k) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [Q_zero, Finset.image_singleton]
    show ({0} : Finset GaussianInt) = _
    congr 1
    apply Zsqrtd.ext <;> simp [val, ev, Zsqrtd.re_zero, Zsqrtd.im_zero]
  | one =>
    rw [Q_one, Finset.image_singleton]
    show ({1} : Finset GaussianInt) = _
    congr 1
    apply Zsqrtd.ext <;> simp [val, ev, Zsqrtd.re_one, Zsqrtd.im_one]
  | more n _ ih =>
    show (gen ⟨0, (k : ℤ)⟩ (n + 1)).image (fun p => p + 1) ∪
      (gen ⟨0, (k : ℤ)⟩ (n + 1)).image (fun p => ⟨0, (k : ℤ)⟩ * p) = _
    rw [Q_succ_succ, ih, Finset.image_union, Finset.image_image, Finset.image_image,
      Finset.image_image, Finset.image_image]
    congr 1
    · apply Finset.image_congr
      intro q _
      exact (val_f1 k q).symm
    · apply Finset.image_congr
      intro q _
      exact (val_f2 k q).symm

lemma coeff_le (n : ℕ) :
    ∀ q ∈ Q n, (∀ j, q.1.coeff j ≤ n) ∧ (∀ j, q.2.coeff j ≤ n) := by
  classical
  induction n using Nat.twoStepInduction with
  | zero =>
    intro q hq
    rw [Q_zero, Finset.mem_singleton] at hq
    subst hq
    simp
  | one =>
    intro q hq
    rw [Q_one, Finset.mem_singleton] at hq
    subst hq
    refine ⟨fun j => ?_, fun j => by simp⟩
    show (1 : ℕ[X]).coeff j ≤ 1
    rw [Polynomial.coeff_one]
    split_ifs <;> omega
  | more n _ ih =>
    intro q hq
    rw [Q_succ_succ, Finset.mem_union, Finset.mem_image, Finset.mem_image] at hq
    rcases hq with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨h1, h2⟩ := ih p hp
      refine ⟨fun j => ?_, fun j => (h2 j).trans (by omega)⟩
      show (p.1 + 1).coeff j ≤ n + 2
      rw [Polynomial.coeff_add, Polynomial.coeff_one]
      have := h1 j
      split_ifs <;> omega
    · obtain ⟨h1, h2⟩ := ih p hp
      refine ⟨fun j => ?_, fun j => (h1 j).trans (by omega)⟩
      show (X * p.2).coeff j ≤ n + 2
      rcases j with _ | j
      · rw [Polynomial.coeff_X_mul_zero]
        omega
      · rw [Polynomial.coeff_X_mul]
        exact (h2 j).trans (by omega)

lemma eval_zero_imp (y : ℤ) : ∀ (d : ℕ) (q : ℤ[X]), q.natDegree ≤ d →
    (∀ j, |q.coeff j| < |y|) → q.eval y = 0 → q = 0 := by
  intro d
  induction d with
  | zero =>
    intro q hd _ h0
    rw [Polynomial.eq_C_of_natDegree_le_zero hd] at h0 ⊢
    rw [Polynomial.eval_C] at h0
    rw [h0, map_zero]
  | succ d ih =>
    intro q hd hq h0
    have hdecomp := Polynomial.divX_mul_X_add q
    have hy : y ≠ 0 := by
      intro hy0
      have h := hq 0
      rw [hy0, abs_zero] at h
      exact absurd h (not_lt.mpr (abs_nonneg _))
    have h1 : q.divX.eval y * y + q.coeff 0 = 0 := by
      have h := congrArg (Polynomial.eval y) hdecomp
      rw [h0] at h
      simpa using h
    have hc0 : q.coeff 0 = 0 := by
      by_contra hne
      have hle : |y| ≤ |q.coeff 0| := by
        have e : q.coeff 0 = y * -(q.divX.eval y) := by linear_combination h1
        have ht : q.divX.eval y ≠ 0 := by
          intro ht
          rw [ht] at e
          simp at e
          exact hne e
        rw [e, abs_mul, abs_neg]
        have h1' : 1 ≤ |q.divX.eval y| := Int.one_le_abs ht
        nlinarith [abs_nonneg y]
      exact absurd (hq 0) (not_lt.mpr hle)
    have h2 : q.divX.eval y = 0 := by
      rw [hc0, add_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_right hy
    have hdiv : q.divX = 0 :=
      ih q.divX (by rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one]; omega)
        (fun j => by rw [Polynomial.coeff_divX]; exact hq (j + 1)) h2
    rw [← hdecomp, hdiv, hc0]
    simp

lemma ev_inj (k n : ℕ) (hk : n < k) (A B : ℕ[X]) (hA : ∀ j, A.coeff j ≤ n)
    (hB : ∀ j, B.coeff j ≤ n) (h : ev k A = ev k B) : A = B := by
  have hnk : (n : ℤ) < k := by exact_mod_cast hk
  have hkk : (n : ℤ) < |(-(k : ℤ) ^ 2)| := by
    rw [abs_neg, abs_pow, Nat.abs_cast]
    nlinarith [Int.natCast_nonneg n]
  have hq := eval_zero_imp (-(k : ℤ) ^ 2) _
    (A.map (Nat.castRingHom ℤ) - B.map (Nat.castRingHom ℤ)) le_rfl ?_ ?_
  · exact Polynomial.map_injective _ Nat.cast_injective (sub_eq_zero.mp hq)
  · intro j
    rw [Polynomial.coeff_sub, Polynomial.coeff_map, Polynomial.coeff_map]
    have h1 : ((A.coeff j : ℕ) : ℤ) ≤ n := by exact_mod_cast hA j
    have h2 : ((B.coeff j : ℕ) : ℤ) ≤ n := by exact_mod_cast hB j
    simp only [eq_natCast]
    rw [abs_lt]
    constructor <;> linarith [Int.natCast_nonneg (A.coeff j), Int.natCast_nonneg (B.coeff j)]
  · rw [Polynomial.eval_sub]
    unfold ev at h
    linarith

lemma val_im (k n : ℕ) (hk : n < k) (q : ℕ[X] × ℕ[X]) (hq : q ∈ Q n) :
    (val k q).im = 0 ↔ q.2 = 0 := by
  have hk0 : (k : ℤ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  constructor
  · intro h
    have h' : (k : ℤ) * ev k q.2 = 0 := h
    have h0 : ev k q.2 = ev k 0 := by
      rw [(mul_eq_zero.mp h').resolve_left hk0]
      simp [ev]
    exact ev_inj k n hk q.2 0 (coeff_le n q hq).2 (fun j => by simp) h0
  · intro h
    show (k : ℤ) * ev k q.2 = 0
    rw [h]
    simp [ev]

lemma val_injOn (k n : ℕ) (hk : n < k) : Set.InjOn (val k) (Q n : Set (ℕ[X] × ℕ[X])) := by
  intro q1 h1 q2 h2 h
  have hk0 : (k : ℤ) ≠ 0 := by
    have : 0 < k := by omega
    exact_mod_cast this.ne'
  have hre : ev k q1.1 = ev k q2.1 := congrArg Zsqrtd.re h
  have him : (k : ℤ) * ev k q1.2 = k * ev k q2.2 := congrArg Zsqrtd.im h
  exact Prod.ext (ev_inj k n hk _ _ (coeff_le n q1 h1).1 (coeff_le n q2 h2).1 hre)
    (ev_inj k n hk _ _ (coeff_le n q1 h1).2 (coeff_le n q2 h2).2 (mul_left_cancel₀ hk0 him))

lemma s_eq (k n : ℕ) (hk : n < k) :
    s k n = ((Q n).filter (fun q => q.2 = 0)).card := by
  classical
  unfold s
  rw [gen_eq, Finset.filter_image, Finset.card_image_of_injOn]
  · congr 1
    apply Finset.filter_congr
    intro q hq
    exact val_im k n hk q hq
  · exact (val_injOn k n hk).mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))

lemma cnt (m : ℕ) :
    ((Q (m + 1)).filter (fun q => q.2 = 0)).card = Nat.fib (m + 1) ∧
      ((Q (m + 1)).filter (fun q => q.1 = 0)).card = Nat.fib m := by
  classical
  induction m with
  | zero =>
    rw [Q_one]
    constructor
    · rw [Finset.filter_singleton, if_pos rfl]
      simp
    · rw [Finset.filter_singleton, if_neg (by simp)]
      simp
  | succ m ih =>
    obtain ⟨he, hz⟩ := ih
    have hf1 : Function.Injective (fun q : ℕ[X] × ℕ[X] => (q.1 + 1, q.2)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      refine Prod.ext ?_ h.2
      ext j
      have := congrArg (fun p : ℕ[X] => p.coeff j) h.1
      simpa [Polynomial.coeff_add] using this
    have hXc : ∀ a b : ℕ[X], X * a = X * b → a = b := by
      intro a b h
      ext j
      have := congrArg (fun p : ℕ[X] => p.coeff (j + 1)) h
      simpa [Polynomial.coeff_X_mul] using this
    have hf2 : Function.Injective (fun q : ℕ[X] × ℕ[X] => (X * q.2, q.1)) := by
      intro a b h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2 (hXc _ _ h.1)
    have hne : ∀ a : ℕ[X], a + 1 ≠ 0 := by
      intro a h
      have := congrArg (fun p : ℕ[X] => p.coeff 0) h
      simp at this
    constructor
    · rw [Q_succ_succ, Finset.filter_union, Finset.filter_image, Finset.filter_image,
        Finset.card_union_of_disjoint, Finset.card_image_of_injective _ hf1,
        Finset.card_image_of_injective _ hf2]
      · show ((Q (m + 1)).filter (fun q => q.2 = 0)).card +
          ((Q (m + 1)).filter (fun q => q.1 = 0)).card = Nat.fib (m + 1 + 1)
        rw [he, hz, Nat.fib_add_two, add_comm]
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        rw [Finset.mem_image] at hx1 hx2
        obtain ⟨a, _, rfl⟩ := hx1
        obtain ⟨b, _, hb⟩ := hx2
        have h1 : X * b.2 = a.1 + 1 := congrArg Prod.fst hb
        have := congrArg (fun p : ℕ[X] => p.coeff 0) h1
        simp at this
    · rw [Q_succ_succ, Finset.filter_union, Finset.filter_image, Finset.filter_image]
      have e1 : (Q (m + 1)).filter (fun a => (fun q : ℕ[X] × ℕ[X] => q.1 = 0) (a.1 + 1, a.2)) = ∅ := by
        apply Finset.filter_false_of_mem
        intro a _
        exact hne a.1
      have e2 : (Q (m + 1)).filter (fun a => (fun q : ℕ[X] × ℕ[X] => q.1 = 0) (X * a.2, a.1)) =
          (Q (m + 1)).filter (fun q => q.2 = 0) := by
        apply Finset.filter_congr
        intro a _
        constructor
        · intro h
          exact hXc _ _ (by simpa using h)
        · intro h
          show X * a.2 = 0
          rw [h, mul_zero]
      rw [e1, e2, Finset.image_empty, Finset.empty_union, Finset.card_image_of_injective _ hf2, he]

end OMA.A274163

open OMA.S_oeis_a274163 OMA.A274163 in
theorem OMA.solution : type_of% @OMA.S_oeis_a274163.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hev : ∀ᶠ k : ℕ in Filter.atTop, s k (m + 1) = Nat.fib (m + 1) := by
    rw [Filter.eventually_atTop]
    exact ⟨m + 2, fun k hk => by rw [s_eq k (m + 1) (by omega), (cnt m).1]⟩
  exact tendsto_const_nhds.congr' (hev.mono fun k hk => hk.symm)
