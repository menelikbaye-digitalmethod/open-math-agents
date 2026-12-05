import OMAStatements.S_arxiv_2103_14318
import Mathlib

namespace OMASol
open OMA.S_arxiv_2103_14318

noncomputable def s (a : ℕ) : K := if a % 3 = 2 then -(2:K)⁻¹ else 1

noncomputable def η (a : ℕ) : K :=
  z^((a+1)/3) * (oddHook a : K) * s a * (scale (2*a) / scale a)

lemma scale_ne (a : ℕ) : scale a ≠ 0 := by
  simp [scale, Nat.factorial_ne_zero]

lemma hook_ne (n : ℕ) : oddHook n ≠ 0 := by
  induction n with
  | zero => simp [oddHook]
  | succ n ih => simp [oddHook, ih]

lemma z_ne : z ≠ 0 := by
  simp [z, RatFunc.X_ne_zero]

lemma η_ne (a : ℕ) : η a ≠ 0 := by
  have hs : s a ≠ 0 := by
    unfold s; split_ifs <;> simp
  simp [η, z_ne, hook_ne, hs, scale_ne]

lemma η_zero : η 0 = 1 := by
  simp [η, s, oddHook, scale_ne]

lemma key (a b : ℕ) : z^((a+b)/3) * core (2*a) (2*b)
    = z^((a+1)/3) * z^((b+1)/3) * s a * s b * core a b := by
  obtain ⟨m, r, hr, rfl⟩ : ∃ m r, r < 3 ∧ a = r+3*m :=
    ⟨a/3, a%3, Nat.mod_lt _ (by norm_num), by omega⟩
  obtain ⟨n, t, ht, rfl⟩ : ∃ n t, t < 3 ∧ b = t+3*n :=
    ⟨b/3, b%3, Nat.mod_lt _ (by norm_num), by omega⟩
  have h1 : (m:K)+n+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m+n)
  have h3 : (2:K)*m+2*n+1+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (2*m+2*n+1)
  have A : ∀ r k, r < 3 → (r+3*k)%3 = r ∧ (r+3*k)/3 = k := fun r k h => by omega
  have B0 : ∀ k, (2*(0+3*k))%3 = 0 ∧ (2*(0+3*k))/3 = 2*k := fun k => by omega
  have B1 : ∀ k, (2*(1+3*k))%3 = 2 ∧ (2*(1+3*k))/3 = 2*k := fun k => by omega
  have B2 : ∀ k, (2*(2+3*k))%3 = 1 ∧ (2*(2+3*k))/3 = 2*k+1 := fun k => by omega
  interval_cases r <;> interval_cases t <;>
    simp only [core, s, (A 0 _ (by norm_num)).1, (A 0 _ (by norm_num)).2,
      (A 1 _ (by norm_num)).1, (A 1 _ (by norm_num)).2,
      (A 2 _ (by norm_num)).1, (A 2 _ (by norm_num)).2,
      (B0 _).1, (B0 _).2, (B1 _).1, (B1 _).2, (B2 _).1, (B2 _).2, mul_zero]
  · rw [show (0+3*m+(0+3*n))/3 = m+n by omega, show (0+3*m+1)/3 = m by omega,
      show (0+3*n+1)/3 = n by omega, pow_add]
    push_cast
    rw [← mul_sub, ← mul_add, mul_div_mul_left _ _ (two_ne_zero : (2:K) ≠ 0)]
    simp
  · rw [show (1+3*m+(2+3*n))/3 = m+n+1 by omega, show (1+3*m+1)/3 = m by omega,
      show (2+3*n+1)/3 = n+1 by omega]
    push_cast
    rw [show (2*(m:K))+(2*n+1)+1 = 2 * ((m:K)+n+1) by ring]
    norm_num [pow_succ, pow_add]
    field_simp
    try ring
  · rw [show (2+3*m+(1+3*n))/3 = m+n+1 by omega, show (2+3*m+1)/3 = m+1 by omega,
      show (1+3*n+1)/3 = n by omega]
    push_cast
    rw [show (2*(m:K)+1)+(2*n)+1 = 2 * ((m:K)+n+1) by ring]
    norm_num [pow_succ, pow_add]
    field_simp
    try ring

lemma entry (a b : ℕ) : z^((a+b)/3) * (oddHook a : K) * (oddHook b : K) * twoPart (2*a) (2*b)
    = η a * η b * twoPart a b := by
  have ha : η a * scale a = z^((a+1)/3) * (oddHook a : K) * s a * scale (2*a) := by
    unfold η
    rw [mul_assoc, div_mul_cancel₀ _ (scale_ne a)]
  have hb : η b * scale b = z^((b+1)/3) * (oddHook b : K) * s b * scale (2*b) := by
    unfold η
    rw [mul_assoc, div_mul_cancel₀ _ (scale_ne b)]
  have h : η a * η b * twoPart a b = (η a * scale a) * (η b * scale b) * core a b := by
    unfold twoPart; ring
  rw [h, ha, hb]
  unfold twoPart
  linear_combination ((oddHook a : K) * (oddHook b : K) * scale (2*a) * scale (2*b)) * key a b

lemma prod_erase (g : ℕ → K) (l : List ℕ) : ∀ (j : Fin l.length),
    g (l.get j) * ((l.eraseIdx j.val).map g).prod = (l.map g).prod := by
  induction l with
  | nil => intro j; exact j.elim0
  | cons x t ih =>
    intro j
    refine Fin.cases ?_ ?_ j
    · simp
    · intro i
      have := ih i
      simp only [List.get_eq_getElem] at this ⊢
      simp only [Fin.val_succ, List.getElem_cons_succ, List.eraseIdx_cons_succ, List.map_cons, List.prod_cons]
      rw [← this]; ring

lemma pf_scale (g : ℕ → K) (e : ℕ → ℕ → K) (f : ℕ) : ∀ (l : List ℕ),
    pfAux (fun a b => g a * g b * e a b) f l = (l.map g).prod * pfAux e f l := by
  induction f with
  | zero => intro l; cases l <;> simp [pfAux]
  | succ f ih =>
    intro l
    cases l with
    | nil => simp [pfAux]
    | cons a t =>
      simp only [pfAux, List.map_cons, List.prod_cons]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [ih, ← prod_erase g t j]
      ring

lemma final (xs : List ℕ) : kw xs = orlov η xs := by
  unfold kw orlov pf
  simp_rw [entry]
  rw [pf_scale η twoPart]
  have hp : ((padded xs).map η).prod = (xs.map η).prod := by
    unfold padded
    split <;> simp [η_zero]
  rw [hp]; ring

end OMASol

open OMA.S_arxiv_2103_14318 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2103_14318.main :=
  ⟨OMASol.η, OMASol.η_zero, OMASol.η_ne, fun xs _ _ => OMASol.final xs⟩
