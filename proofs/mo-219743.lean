import OMAStatements.S_mo_219743

namespace GaloisCup

open OMA.S_mo_219743

lemma cup_three {k L : Type} [Field k] [Field L] [Algebra k L]
    (r : Fin 3 → L) (a b c d : L ≃ₐ[k] L) :
    cup r ![a,b,c,d] =
      sign (r 0) (a⁻¹ * b) * sign (r 1) (b⁻¹ * c) * sign (r 2) (c⁻¹ * d) := by
  rw [cup, Fin.prod_univ_three]
  rfl

lemma coboundary_three {G : Type} (f : (Fin 3 → G) → ZMod 2) (a b c d : G) :
    coboundary f ![a,b,c,d] =
      f ![b,c,d] + f ![a,c,d] + f ![a,b,d] + f ![a,b,c] := by
  rw [coboundary, Fin.sum_univ_four]
  have h₀ : ![a,b,c,d] ∘ (0 : Fin 4).succAbove = ![b,c,d] := by
    funext i
    fin_cases i <;> rfl
  have h₁ : ![a,b,c,d] ∘ (1 : Fin 4).succAbove = ![a,c,d] := by
    funext i
    fin_cases i <;> rfl
  have h₂ : ![a,b,c,d] ∘ (2 : Fin 4).succAbove = ![a,b,d] := by
    funext i
    fin_cases i <;> rfl
  have h₃ : ![a,b,c,d] ∘ (3 : Fin 4).succAbove = ![a,b,c] := by
    funext i
    fin_cases i <;> rfl
  rw [h₀, h₁, h₂, h₃]

lemma add_self (x : ZMod 2) : x + x = 0 := by
  rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]

end GaloisCup

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_219743.main) := by
  open OMA.S_mo_219743 GaloisCup in
  intro h
  let _ : IsAlgClosure ℝ ℂ := ⟨inferInstance, inferInstance⟩
  obtain ⟨f, _, hinv, hδ⟩ :=
    h ℝ (by norm_num) ℂ 2 (fun _ => -1) (by norm_num [Fin.prod_univ_three])
      (fun _ => Complex.I) (by intro i; simp [Complex.I_sq])
  let s := Complex.conjAe
  have hs₂ : s * s = 1 := by
    ext x
    exact Complex.conj_conj x
  have hsInv : s⁻¹ = s := by
    calc
      s⁻¹ = s⁻¹ * (s * s) := by rw [hs₂, mul_one]
      _ = s := by rw [← mul_assoc, inv_mul_cancel, one_mul]
  have hs : sign (k := ℝ) Complex.I s = 1 := by
    unfold sign
    apply if_neg
    change (starRingEnd ℂ) Complex.I ≠ Complex.I
    rw [Complex.conj_I]
    intro he
    have := congrArg Complex.im he
    norm_num at this
  have h₁ : f ![s,1,s] = f ![1,s,1] := by
    have he : (fun i => s * (![1,s,1] : Fin 3 → ℂ ≃ₐ[ℝ] ℂ) i) = ![s,1,s] := by
      funext i
      fin_cases i <;> simp [hs₂]
    simpa only [he] using hinv s ![1,s,1]
  have h₂ : f ![s,s,s] = f ![1,1,1] := by
    have he : (fun i => s * (![1,1,1] : Fin 3 → ℂ ≃ₐ[ℝ] ℂ) i) = ![s,s,s] := by
      funext i
      fin_cases i <;> simp
    simpa only [he] using hinv s ![1,1,1]
  have hA := hδ ![1,s,1,s]
  rw [coboundary_three, cup_three] at hA
  simp only [inv_one, one_mul, mul_one, hsInv, hs, h₁] at hA
  have hB := hδ ![1,1,1,s]
  rw [coboundary_three, cup_three] at hB
  simp only [inv_one, one_mul] at hB
  have hid : sign (k := ℝ) Complex.I 1 = 0 := by simp [sign]
  rw [hid, zero_mul, zero_mul, GaloisCup.add_self, zero_add] at hB
  have hC := hδ ![1,s,s,s]
  rw [coboundary_three, cup_three, h₂] at hC
  simp only [inv_one, one_mul, inv_mul_cancel, hs, hid, mul_zero] at hC
  have hCancel (a b : ZMod 2) (hab : a + b = 0) : a = b := by
    calc
      a = (a + b) + b := by rw [add_assoc, GaloisCup.add_self, add_zero]
      _ = b := by rw [hab, zero_add]
  have hB' : f ![1,1,s] = f ![1,1,1] := hCancel _ _ hB
  have hC' : f ![1,1,1] = f ![1,s,s] := by
    apply hCancel
    calc
      _ = f ![1,1,1] + (f ![1,s,s] + f ![1,s,s]) + f ![1,s,s] := by
        rw [GaloisCup.add_self, add_zero]
      _ = 0 := by rw [← add_assoc]; exact hC
  rw [hB', hC'] at hA
  rw [add_assoc (f ![1,s,1]), GaloisCup.add_self, add_zero, GaloisCup.add_self] at hA
  exact zero_ne_one hA
