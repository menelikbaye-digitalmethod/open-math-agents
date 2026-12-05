import OMAStatements.S_oeis_a317800

/-!
# From the divided commutator to the parity of A317800

For the mod-two reduction F of the series, the source identity writes F = S + S²
with S its odd part. A vector field H preserved by F then gives XS = H. The
equation H + H² = X² fixes its support exactly, giving the two dyadic families.

The two remaining lemmas concern integrality and the divided commutator.
Their mathematical proofs are at
https://github.com/diptobiswas/open-math-agents/blob/5809146514834b940134dd9e77b83fd53c323bac/research/A317800.md
Source: https://oeis.org/A317800. Credit: @diptobiswas.
-/

namespace OMA.R_oeis_a317800_R1
open PowerSeries OMA.S_oeis_a317800

private theorem square_coeff (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  have h : (frobenius (ZMod 2) 2) = RingHom.id _ := by
    ext a
    exact ZMod.pow_card a
  have hsq := MvPowerSeries.map_frobenius_expand (f := f) 2 (by decide)
  rw [h, MvPowerSeries.map_id, RingHom.id_apply] at hsq
  change (PowerSeries.expand 2 (by decide) f) = f^2 at hsq
  rw [← hsq, coeff_expand]

private theorem power_even {n : ℕ} (h : ∃ j : ℕ, n = 2^(j+1)) : 2 ∣ n := by
  obtain ⟨j,rfl⟩ := h
  simp [pow_succ]

open Classical in
private theorem support (H : PowerSeries (ZMod 2)) (h₀ : H.constantCoeff = 0)
    (h : H + H^2 = X^2) (n : ℕ) :
    coeff n H = if ∃ j : ℕ, n = 2^(j+1) then 1 else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hc := congrArg (coeff (R := ZMod 2) n) h
    simp only [map_add, square_coeff, coeff_X_pow] at hc
    by_cases hn : n = 0
    · subst n
      have no : ¬∃ j : ℕ, 0=2^(j+1) := by rintro ⟨j,hj⟩; exact (Nat.ne_of_gt (by positivity : 0<2^(j+1))) hj.symm
      simpa [coeff_zero_eq_constantCoeff,no] using h₀
    by_cases hn₂ : n = 2
    · subst n
      have hone := ih 1 (by decide)
      have no : ¬∃ j : ℕ, 1 = 2^(j+1) := by
        intro hex
        have := power_even hex
        omega
      have yes : ∃ j : ℕ, 2 = 2^(j+1) := ⟨0,rfl⟩
      simpa [no,yes] using (show coeff 2 H = 1 by simpa [hone,no] using hc)
    by_cases hd : 2 ∣ n
    · obtain ⟨m, hm⟩ := ‹2 ∣ n›
      have hlt : m < n := by omega
      have div : n/2=m := by omega
      have iff : (∃ j : ℕ, n = 2^(j+1)) ↔ ∃ j : ℕ, m = 2^(j+1) := by
        constructor
        · rintro ⟨j,hj⟩
          cases j with
          | zero => simp at hj; omega
          | succ j => exact ⟨j, by rw [pow_succ] at hj; omega⟩
        · rintro ⟨j,hj⟩
          exact ⟨j+1,by rw [pow_succ]; omega⟩
      simp only [if_pos hd, div, if_neg hn₂] at hc
      rw [iff, ← ih m hlt]
      exact CharTwo.add_eq_zero.mp hc
    · have no : ¬∃ j : ℕ, n=2^(j+1) := fun e => hd (power_even e)
      simpa [no,hd,hn₂,Ne.symm hn₂] using hc



private theorem dyadic_odd_part {F S H : PowerSeries (ZMod 2)}
    (f₀ : F.constantCoeff = 0) (s₀ : S.constantCoeff = 0) (sn : S ≠ 0)
    (hs : F = S + S^2) (hd : X * derivative (ZMod 2) F = S)
    (h₀ : H.constantCoeff = 0) (he : H + H^2 = X^2)
    (hc : subst F H = derivative (ZMod 2) F * H) : X*S = H := by
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hf : HasSubst F := HasSubst.of_constantCoeff_zero' f₀
  have hsub := congrArg (subst F) he
  simp only [subst_add hf, subst_pow hf, subst_X hf] at hsub
  let D : PowerSeries (ZMod 2) := subst F H + S^2
  have hid : D + D^2 = 0 := by
    have e := hsub.trans (congrArg (fun z => z^2) hs)
    rw [CharTwo.add_sq] at e
    dsimp [D]
    rw [CharTwo.add_sq]
    calc
      _ = (subst F H + (subst F H)^2) + (S^2 + (S^2)^2) := by ring
      _ = 0 := by rw [e, CharTwo.add_self_eq_zero]
  have hz : D * (D+1) = 0 := by linear_combination hid
  have d₀ : D.constantCoeff = 0 := by
    have hsub₀ : constantCoeff (subst F H) = 0 :=
      constantCoeff_subst_eq_zero f₀ H h₀
    simp [D,hsub₀,s₀]
  have dz : D = 0 := by
    rcases mul_eq_zero.mp hz with h|h
    · exact h
    · have e := congrArg (constantCoeff (R := ZMod 2)) h
      simp [d₀] at e
  have e : subst F H = S^2 := CharTwo.add_eq_zero.mp dz
  rw [hc] at e
  apply mul_left_cancel₀ sn
  calc
    S*(X*S) = X*S^2 := by ring
    _ = X*(derivative (ZMod 2) F * H) := by rw [e]
    _ = S*H := by rw [← mul_assoc,hd]

private theorem adjacent_support (n : ℕ) (hn : 1 ≤ n) :
    OddPos n ↔ (∃ j : ℕ, n+1 = 2^(j+1)) ∨ ∃ j : ℕ, n+2 = 2^(j+1) := by
  constructor
  · rintro (rfl|⟨k,hk,h|h⟩)
    · exact Or.inl ⟨0,rfl⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      left
      exact ⟨j,by change n = 2^(j+1) - _ at h; omega⟩
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      right
      exact ⟨j,by change n = 2^(j+1) - _ at h; omega⟩
  · rintro (⟨j,h⟩|⟨j,h⟩)
    · cases j with
      | zero => left; simp at h; omega
      | succ j => change n+_ = 2^(j+2) at h; exact Or.inr ⟨j+2,by omega,Or.inl (by omega)⟩
    · cases j with
      | zero => simp at h; omega
      | succ j => change n+_ = 2^(j+2) at h; exact Or.inr ⟨j+2,by omega,Or.inr (by omega)⟩

open Classical in
private theorem parity_from_series {F S H : PowerSeries (ZMod 2)}
    (hF : F = S + S^2) (hS : X*S = H)
    (h₀ : H.constantCoeff = 0) (he : H + H^2 = X^2) (n : ℕ) (hn : 1 ≤ n) :
    coeff n F = if OddPos n then 1 else 0 := by
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hseries : X*(X*F) = X*H + H + X^2 := by
    have hh : H + X^2 = H^2 := by rw [← he, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
    rw [add_assoc,hh,← hS,hF]
    ring
  have heq := congrArg (coeff (R := ZMod 2) (n+2)) hseries
  simp only [map_add,coeff_succ_X_mul, coeff_X_pow, if_neg (show n+2≠2 by omega),
    add_zero] at heq
  rw [heq,support H h₀ he,support H h₀ he,adjacent_support n hn]
  by_cases h : ∃ j : ℕ, n+1=2^(j+1)
  · have k : ¬ ∃ j : ℕ, n+2=2^(j+1) := by
      intro k
      have := power_even h
      have := power_even k
      omega
    simp [h,k]
  · simp [h]


/-- Rational solutions admit an integral lift. -/
def H1 : Prop := ∀ A : PowerSeries ℚ, IsSol A →
    ∃ L : PowerSeries ℤ, map (Int.castRingHom ℚ) L = A

/-- The divided commutator of a solution with its second iterate in characteristic two. -/
def H2 : Prop := ∀ L : PowerSeries ℤ, IsSol (map (Int.castRingHom ℚ) L) →
    let F := map (Int.castRingHom (ZMod 2)) L
    ∃ H : PowerSeries (ZMod 2), H.constantCoeff = 0 ∧ H + H^2 = X^2 ∧
      subst F H = derivative (ZMod 2) F * H

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a317800.main := by
  intro integrate commute A ha n hn
  obtain ⟨L,rfl⟩ := integrate A ha
  let F := map (Int.castRingHom (ZMod 2)) L
  obtain ⟨H,h₀,he,hc⟩ := commute L ha
  obtain ⟨a₀,a₁,evenEq,_⟩ := ha
  let U : PowerSeries ℤ := mk fun k => if Even k then 0 else coeff k L
  let V : PowerSeries ℤ := L-U
  let S := map (Int.castRingHom (ZMod 2)) U
  have hu : map (Int.castRingHom ℚ) U = oddPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [U,oddPart,hk]
  have hv : map (Int.castRingHom ℚ) V = evenPart (map (Int.castRingHom ℚ) L) := by
    ext k
    by_cases hk : Even k <;> simp [V,U,evenPart,hk]
  have ez : V = U^2*(1+2*V) := by
    apply map_injective (Int.castRingHom ℚ) (Int.cast_injective)
    simpa only [map_mul,map_pow,map_add,map_one,map_ofNat,hu,hv] using evenEq
  have e2 := congrArg (map (Int.castRingHom (ZMod 2))) ez
  let _ : CharP (MvPowerSeries Unit (ZMod 2)) 2 := charP_of_injective_ringHom MvPowerSeries.C_injective 2
  have hs : F = S + S^2 := by
    simp only [V,map_sub,map_mul,map_pow,map_add,map_one,map_ofNat] at e2
    change F-S = S^2*(1+2*(F-S)) at e2
    have zero2 : (2 : PowerSeries (ZMod 2)) = 0 := CharTwo.two_eq_zero
    rw [zero2,zero_mul,add_zero,mul_one] at e2
    linear_combination e2
  have iz₀ : coeff 0 L = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,coeff_map] at a₀
    change ((coeff 0 L : ℤ) : ℚ) = 0 at a₀
    exact_mod_cast a₀
  have iz₁ : coeff 1 L = 1 := by
    rw [coeff_map] at a₁
    change ((coeff 1 L : ℤ) : ℚ) = 1 at a₁
    exact_mod_cast a₁
  have f₀ : F.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [F,iz₀]
  have s₀ : S.constantCoeff = 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [S,U]
  have sn : S ≠ 0 := by
    intro h
    have e := congrArg (coeff (R := ZMod 2) 1) h
    simp [S,U,iz₁] at e
  have hd : X * derivative (ZMod 2) F = S := by
    ext k
    cases k with
    | zero => simpa [coeff_zero_eq_constantCoeff] using s₀.symm
    | succ k =>
      rw [coeff_succ_X_mul,coeff_derivative]
      by_cases hk : Even (k+1)
      · obtain ⟨j,hj⟩ := ‹Even (k+1)›
        have hz : (k : ZMod 2)+1=0 := by
          rw [← Nat.cast_one (R := ZMod 2),← Nat.cast_add,hj,Nat.cast_add,CharTwo.add_self_eq_zero]
        simp [S,U,hk,hz]
      · obtain ⟨j,hj⟩ := (Nat.not_even_iff_odd.mp hk)
        have ho : (k : ZMod 2)+1=1 := by
          rw [← Nat.cast_one (R := ZMod 2),← Nat.cast_add,hj]
          simp [Nat.cast_add,Nat.cast_mul,CharTwo.two_eq_zero]
        simp [S,U,F,hk,ho]
  have hS := dyadic_odd_part f₀ s₀ sn hs hd h₀ he hc
  have parity := parity_from_series hs hS h₀ he n hn
  let b : ℤ := if OddPos n then 1 else 0
  have cast : ((coeff n L : ℤ) : ZMod 2) = (b : ZMod 2) := by
    simpa [F,b,apply_ite] using parity
  obtain ⟨z,hz⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ 2).mp cast.symm
  refine ⟨z,?_⟩
  rw [coeff_map]
  change ((coeff n L : ℤ) : ℚ) = _
  change coeff n L - b = 2*z at hz
  have hh : coeff n L = 2*z+b := by linarith only [hz]
  by_cases h : OddPos n
  · simp [b,h] at hh ⊢
    exact_mod_cast hh
  · simp [b,h] at hh ⊢
    exact_mod_cast hh

end OMA.R_oeis_a317800_R1
