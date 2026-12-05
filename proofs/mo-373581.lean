import OMAStatements.S_mo_373581
import Mathlib

open OMA.S_mo_373581

private def g (m x : ℤ) : ℤ := abs (m - 2 * |x|)
private def T (m x : ℤ) : ℤ := if m ∣ x then 1 else 0

private lemma geq {m x y : ℤ} (hx : |x| < m) (hy : |y| < m) :
    g m x = g m y ↔ x = y ∨ x = -y ∨ x - y = m ∨ y - x = m ∨ x + y = m ∨ x + y = -m := by
  unfold g; rw [abs_eq_abs]
  rcases le_total 0 x with h1 | h1 <;> [rcases le_total 0 y with h2 | h2; rcases le_total 0 y with h2 | h2]
  · rw [abs_of_nonneg h1] at hx ⊢; rw [abs_of_nonneg h2] at hy ⊢; omega
  · rw [abs_of_nonneg h1] at hx ⊢; rw [abs_of_nonpos h2] at hy ⊢; omega
  · rw [abs_of_nonpos h1] at hx ⊢; rw [abs_of_nonneg h2] at hy ⊢; omega
  · rw [abs_of_nonpos h1] at hx ⊢; rw [abs_of_nonpos h2] at hy ⊢; omega

private lemma hc4 (w x y z : ℤ) (hw : w ≠ y) (hx : x ≠ z) :
    (({w, x, y, z} : Finset ℤ).card : ℤ) = 4 - ((if w = x then 1 else 0) +
      (if w = z then 1 else 0) + (if y = x then 1 else 0) + (if y = z then 1 else 0)) := by
  simp only [Finset.card_insert_eq_ite, Finset.mem_insert, Finset.mem_singleton,
    Finset.card_singleton]; split_ifs <;> simp_all

private lemma ind {m u v : ℤ} (ho : m % 2 = 1) (hu : |u| < m) (hv : |v| < m) :
    (if g m u = g m v then (1 : ℤ) else 0) + (if u = 0 ∧ v = 0 then 1 else 0) =
      T m (u - v) + T m (u + v) := by
  have tlin {x : ℤ} (h1 : -2 * m < x) (h2 : x < 2 * m) :
      T m x = if x = 0 ∨ x = m ∨ x = -m then 1 else 0 := by
    unfold T; congr 1; apply propext; constructor
    · rintro ⟨k, rfl⟩
      have : -2 < k := by nlinarith
      have : k < 2 := by nlinarith
      interval_cases k <;> simp
    · rintro (rfl | rfl | rfl) <;> simp
  have := abs_lt.mp hu; have := abs_lt.mp hv
  rw [tlin (by omega) (by omega), tlin (by omega) (by omega)]
  simp only [geq hu hv]; split_ifs <;> omega

private def eq4 : (Bool × Bool × Bool × Bool) ≃ (Fin 4 → Bool) where
  toFun b | 0 => b.1 | 1 => b.2.1 | 2 => b.2.2.1 | 3 => b.2.2.2
  invFun s := (s 0, s 1, s 2, s 3)
  left_inv _ := rfl
  right_inv s := by ext i; fin_cases i <;> rfl

private def M (m : ℤ) (c : Fin 4 → ℤ) : ℤ :=
  ∑ s : Fin 4 → Bool, T m (∑ i, if s i then c i else -c i)

private lemma key (n : ℕ) (c : Fin 4 → ℤ) (hc : ∀ i, 1 ≤ c i ∧ c i ≤ n) :
    2 * (f n c + 4) = M (2 * n + 1) c := by
  have := hc 0; have := hc 1; have := hc 2; have := hc 3
  set m : ℤ := 2 * n + 1
  let u1 := c 0 + c 1; let u2 := c 0 - c 1; let v1 := c 2 + c 3; let v2 := c 2 - c 3
  have b1 : |u1| < m := abs_lt.mpr ⟨by omega, by omega⟩
  have b2 : |u2| < m := abs_lt.mpr ⟨by omega, by omega⟩
  have b3 : |v1| < m := abs_lt.mpr ⟨by omega, by omega⟩
  have b4 : |v2| < m := abs_lt.mpr ⟨by omega, by omega⟩
  have e1 := ind (by omega) b1 b3; have e2 := ind (by omega) b1 b4
  have e3 := ind (by omega) b2 b3; have e4 := ind (by omega) b2 b4
  have n1 : g m u1 ≠ g m u2 := by rw [Ne, geq b1 b2]; omega
  have n2 : g m v1 ≠ g m v2 := by rw [Ne, geq b3 b4]; omega
  have hf : f n c = (if c 0 = c 1 then 1 else 0) * (if c 2 = c 3 then 1 else 0) -
      (({g m u1, g m v1, g m u2, g m v2} : Finset ℤ).card : ℤ) := by
    simp only [f, Finset.image_insert, Finset.image_singleton, g]; rfl
  rw [if_neg (show ¬(u1 = 0 ∧ v1 = 0) by omega)] at e1
  rw [if_neg (show ¬(u1 = 0 ∧ v2 = 0) by omega)] at e2
  rw [if_neg (show ¬(u2 = 0 ∧ v1 = 0) by omega)] at e3
  have hd : (if c 0 = c 1 then (1 : ℤ) else 0) * (if c 2 = c 3 then 1 else 0) =
      if u2 = 0 ∧ v2 = 0 then 1 else 0 := by dsimp [u2, v2]; split_ifs <;> first | rfl | omega
  have tn (x : ℤ) : T m (-x) = T m x := by simp [T]
  have hm_exp : M m c = 2 * (T m (u1 - v1) + T m (u1 + v1) + T m (u1 - v2) + T m (u1 + v2) +
      T m (u2 - v1) + T m (u2 + v1) + T m (u2 - v2) + T m (u2 + v2)) := by
    unfold M; rw [← eq4.sum_comp]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four]
    dsimp [eq4, u1, u2, v1, v2]; simp only [← sub_eq_add_neg]
    rw [← tn (-c 0 + c 1 + c 2 + c 3), ← tn (-c 0 + c 1 + c 2 - c 3),
      ← tn (-c 0 + c 1 - c 2 + c 3), ← tn (-c 0 + c 1 - c 2 - c 3),
      ← tn (-c 0 - c 1 + c 2 + c 3), ← tn (-c 0 - c 1 + c 2 - c 3),
      ← tn (-c 0 - c 1 - c 2 + c 3), ← tn (-c 0 - c 1 - c 2 - c 3)]
    ring_nf
  rw [hf, hc4 _ _ _ _ n1 n2, hd, hm_exp]; linarith

theorem OMA.solution : type_of% @OMA.S_mo_373581.main := by
  intro n _ c hc σ
  have hm : M (2 * n + 1) (c ∘ σ) = M (2 * n + 1) c := by
    unfold M; rw [← (Equiv.arrowCongr σ.symm (.refl Bool)).sum_comp]
    exact Finset.sum_congr rfl fun s _ => congrArg (T _) <| by
      simpa [Equiv.arrowCongr] using (Equiv.sum_comp σ fun i => if s i then c i else -c i)
  linarith [key n c hc, key n (c ∘ σ) (fun i => hc (σ i)), hm]
