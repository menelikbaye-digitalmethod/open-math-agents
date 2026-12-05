import OMAStatements.S_arxiv_2203_14950

-- (1) Swapping the two indices turns the term at exponent a into the term at 2 - a.
-- (2) Each term at θa + (1-θ)b is the product of the a-term to the power θ and the b-term to
-- the power 1 - θ; Hölder's inequality with exponents 1/θ and 1/(1-θ) bounds the sum.
-- (3) b lies between a and 2 - a; interpolate the bound at a with the bound at 2 - a from (1).

namespace OMA.P_arxiv_2203_14950

open OMA.S_arxiv_2203_14950

theorem gap_pos (P : ℤ → ℝ) (hP : StrictMono P) (i : ℤ) : 0 < gap P i :=
  lt_min (sub_pos.2 (hP (sub_one_lt i))) (sub_pos.2 (hP (lt_add_one i)))

theorem term_swap {n : ℕ} (P : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) (ij : Fin n × Fin n) :
    term P t a ij.swap = term P t (2 - a) ij := by
  obtain ⟨i, j⟩ := ij
  simp only [term, Prod.swap, sub_sub_cancel]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg (Ne.symm h), if_neg h]; ring

theorem sum_eq {n : ℕ} (P : ℤ → ℝ) (t : Fin n → ℝ) (a : ℝ) :
    (∑ ij, term P t a ij) = ∑ ij, term P t (2 - a) ij :=
  Fintype.sum_equiv (Equiv.prodComm _ _) _ _ (fun ij => by
    rw [← term_swap]; rfl)

theorem term_nonneg {n : ℕ} (P : ℤ → ℝ) (hP : StrictMono P) (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (a : ℝ) (ij : Fin n × Fin n) : 0 ≤ term P t a ij := by
  obtain ⟨i, j⟩ := ij
  simp only [term]
  split_ifs
  · exact le_refl _
  · exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (gap_pos P hP _).le _)
      (Real.rpow_nonneg (gap_pos P hP _).le _))
      (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _))

theorem key (G H K a b θ : ℝ) (hG : 0 < G) (hH : 0 < H) (hK : 0 ≤ K) (hθ : 0 < θ)
    (hθ1 : θ < 1) :
    G ^ (2 - (θ * a + (1 - θ) * b)) * H ^ (θ * a + (1 - θ) * b) * K =
      (G ^ (2 - a) * H ^ a * K) ^ θ * (G ^ (2 - b) * H ^ b * K) ^ (1 - θ) := by
  have e1 : ∀ c s : ℝ, (G ^ (2 - c) * H ^ c * K) ^ s =
      G ^ ((2 - c) * s) * H ^ (c * s) * K ^ s := by
    intro c s
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg hH.le _)) hK,
      Real.mul_rpow (Real.rpow_nonneg hG.le _) (Real.rpow_nonneg hH.le _),
      ← Real.rpow_mul hG.le, ← Real.rpow_mul hH.le]
  rw [e1, e1]
  have eG : G ^ ((2 - a) * θ) * G ^ ((2 - b) * (1 - θ)) = G ^ (2 - (θ * a + (1 - θ) * b)) := by
    rw [← Real.rpow_add hG]; congr 1; ring
  have eH : H ^ (a * θ) * H ^ (b * (1 - θ)) = H ^ (θ * a + (1 - θ) * b) := by
    rw [← Real.rpow_add hH]; congr 1; ring
  have eK : K ^ θ * K ^ (1 - θ) = K := by
    rw [← Real.rpow_add' hK (by ring_nf; norm_num)]; simp
  calc _ = (G ^ ((2 - a) * θ) * G ^ ((2 - b) * (1 - θ))) *
        (H ^ (a * θ) * H ^ (b * (1 - θ))) * (K ^ θ * K ^ (1 - θ)) := by
          rw [eG, eH, eK]
    _ = _ := by ring

theorem term_interp {n : ℕ} (P : ℤ → ℝ) (hP : StrictMono P) (t : Fin n → ℝ)
    (ht : ∀ i, 0 ≤ t i) (a b θ : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (ij : Fin n × Fin n) :
    term P t (θ * a + (1 - θ) * b) ij = (term P t a ij) ^ θ * (term P t b ij) ^ (1 - θ) := by
  obtain ⟨i, j⟩ := ij
  simp only [term]
  split_ifs
  · rw [Real.zero_rpow hθ.ne', zero_mul]
  · exact key _ _ _ a b θ (gap_pos P hP _) (gap_pos P hP _)
      (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _)) hθ hθ1

theorem part1 (n : ℕ) (a C : ℝ) : bound n a C ↔ bound n (2 - a) C := by
  constructor
  · intro h P hP t ht
    have e := sum_eq P t (2 - a)
    rw [sub_sub_cancel] at e
    rw [e]
    exact h P hP t ht
  · intro h P hP t ht
    rw [sum_eq P t a]
    exact h P hP t ht

theorem part2 (n : ℕ) (a b θ C D : ℝ) (hθ : 0 < θ) (hθ1 : θ < 1) (hC : 0 ≤ C) (hD : 0 ≤ D)
    (h1 : bound n a C) (h2 : bound n b D) :
    bound n (θ * a + (1 - θ) * b) (C ^ θ * D ^ (1 - θ)) := by
  intro P hP t ht
  have hX := h1 P hP t ht
  have hY := h2 P hP t ht
  set S := ∑ i, (t i) ^ 2 with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  set X := ∑ ij, term P t a ij with hXd
  set Y := ∑ ij, term P t b ij with hYd
  have hX0 : 0 ≤ X := Finset.sum_nonneg (fun ij _ => term_nonneg P hP t ht a ij)
  have hY0 : 0 ≤ Y := Finset.sum_nonneg (fun ij _ => term_nonneg P hP t ht b ij)
  have hθ' : 0 < 1 - θ := by linarith
  have hH := Real.inner_le_Lp_mul_Lq_of_nonneg (s := Finset.univ)
    (f := fun ij => (term P t a ij) ^ θ) (g := fun ij => (term P t b ij) ^ (1 - θ))
    (Real.HolderConjugate.inv_one_sub_inv hθ hθ1)
    (fun ij _ => Real.rpow_nonneg (term_nonneg P hP t ht a ij) _)
    (fun ij _ => Real.rpow_nonneg (term_nonneg P hP t ht b ij) _)
  simp only [one_div, inv_inv] at hH
  have ea : ∀ ij, ((term P t a ij) ^ θ) ^ θ⁻¹ = term P t a ij := fun ij =>
    Real.rpow_rpow_inv (term_nonneg P hP t ht a ij) hθ.ne'
  have eb : ∀ ij, ((term P t b ij) ^ (1 - θ)) ^ (1 - θ)⁻¹ = term P t b ij := fun ij =>
    Real.rpow_rpow_inv (term_nonneg P hP t ht b ij) hθ'.ne'
  simp only [ea, eb] at hH
  rw [Finset.sum_congr rfl (fun ij _ => term_interp P hP t ht a b θ hθ hθ1 ij)]
  refine le_trans hH ?_
  calc X ^ θ * Y ^ (1 - θ) ≤ (C * S) ^ θ * (D * S) ^ (1 - θ) :=
        mul_le_mul (Real.rpow_le_rpow hX0 hX hθ.le) (Real.rpow_le_rpow hY0 hY hθ'.le)
          (Real.rpow_nonneg hY0 _) (Real.rpow_nonneg (mul_nonneg hC hS0) _)
    _ = C ^ θ * D ^ (1 - θ) * (S ^ θ * S ^ (1 - θ)) := by
        rw [Real.mul_rpow hC hS0, Real.mul_rpow hD hS0]; ring
    _ = C ^ θ * D ^ (1 - θ) * S := by
        rw [← Real.rpow_add' hS0 (by ring_nf; norm_num)]; simp

theorem part3 (n : ℕ) (a b C : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hC : 0 ≤ C)
    (h : bound n a C) : bound n b C := by
  rcases eq_or_lt_of_le hab with e | hlt
  · rw [← e]; exact h
  have ha1 : a < 1 := lt_of_lt_of_le hlt hb
  have h2 := (part1 n a C).1 h
  have hden : 0 < 2 - 2 * a := by linarith
  set θ := (2 - a - b) / (2 - 2 * a) with hθd
  have hθ : 0 < θ := div_pos (by linarith) hden
  have hθ1 : θ < 1 := by rw [div_lt_one hden]; linarith
  have h3 := part2 n a (2 - a) θ C C hθ hθ1 hC hC h h2
  have e1 : θ * a + (1 - θ) * (2 - a) = b := by
    have hm : θ * (2 - 2 * a) = 2 - a - b := div_mul_cancel₀ _ hden.ne'
    linear_combination -hm
  have e2 : C ^ θ * C ^ (1 - θ) = C := by
    rw [← Real.rpow_add' hC (by ring_nf; norm_num)]; simp
  rw [e1, e2] at h3
  exact h3

end OMA.P_arxiv_2203_14950

open OMA.P_arxiv_2203_14950 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14950.main := by
  intro n
  exact ⟨fun a C => part1 n a C,
    fun a b θ C D hθ hθ1 hC hD h1 h2 => part2 n a b θ C D hθ hθ1 hC hD h1 h2,
    fun a b C ha hab hb hC h => part3 n a b C ha hab hb hC h⟩
