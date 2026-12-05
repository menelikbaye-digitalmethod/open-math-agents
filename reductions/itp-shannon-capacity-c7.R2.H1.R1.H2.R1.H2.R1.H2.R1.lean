import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Extract simultaneous radius-one-seventh rows within any independent code. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 ∣ n → 101 ∣ n → 2000 ≤ n → ∀ C : Finset (Fin n → Fin 7),
    (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
    ∃ D ⊆ C, (let dist := fun (x y : Fin n → Fin 7) =>
    (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/200000 → ∀ t : Option (Fin n → Bool),
        (if t.isSome then 2^(n/101) else 2^(n/2000)) <
          (D.filter (fun y => (∀ i ∈ F, x i=y i) ∧
            match t with
            | none => dist x y ≤ n/200
            | some p => (∀ z, let f : Fin 7 := if p z then 2 else 3
                              x z-y z ≠ f ∧ x z-y z ≠ -f) ∧ dist x y ≤ n/7)).card) ∧ (C.card:ℝ) ≤ D.card + 40000000000*(6635/2000:ℝ)^n

/-- It suffices to bound separated balanced cores with the tightened rows. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j ≥ J, ∀ D : Finset (Fin (7*j.factorial) → Fin 7),
      let n := 7*j.factorial
      (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) →
      (∀ x ∈ D, ∀ s, (univ.filter (fun i => x i=s)).card=j.factorial) →
      (∀ x ∈ D, ∑ i, x i = 0) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → (n/(Nat.log2 n+1)) ≤
        (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card) →
      (let dist := fun (x y : Fin n → Fin 7) =>
    (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
  ∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/200000 → ∀ t : Option (Fin n → Bool),
        (if t.isSome then 2^(n/101) else 2^(n/2000)) <
          (D.filter (fun y => (∀ i ∈ F, x i=y i) ∧
            match t with
            | none => dist x y ≤ n/200
            | some p => (∀ z, let f : Fin 7 := if p z then 2 else 3
                              x z-y z ≠ f ∧ x z-y z ≠ -f) ∧ dist x y ≤ n/7)).card) → (D.card:ℝ) ≤ b^n

lemma sharper_below_theta : (6635/2000 : ℝ) < lovaszThetaOddCycle 7 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have cp : 0<c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have triple : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul, Real.cos_two_mul] at triple
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by dsimp [c]; linear_combination triple
  have cubic := (mul_eq_zero.mp product).resolve_left (by linarith)
  have lower := Real.cos_le_cos_of_nonneg_of_le_pi (x:=x) (y:=Real.pi/6)
    (by dsimp [x]; positivity) (by linarith [Real.pi_pos]) (by dsimp [x]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at lower
  change Real.sqrt 3/2 ≤ c at lower
  have lo : 4/5 ≤ c := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg 3]
  have bound : (90095/100000 : ℝ) < c := by
    by_contra! bad
    have coeff : 0 ≤ 8*(c^2+c*(90095/100000)+(90095/100000)^2)-4*(c+90095/100000)-4 := by
      nlinarith only [sq_nonneg (c-4/5),lo]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) coeff,cubic]
  change 6635/2000 < 7*c/(1+c)
  rw [lt_div_iff₀ (by linarith)]; linarith

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1.H2 := by
  rintro extract ⟨b,bp,bt,bound⟩
  let a := max b (6635/2000:ℝ)
  let e := (a+lovaszThetaOddCycle 7)/2
  have ap : 0<a := bp.trans_le (le_max_left _ _)
  have at' : a<lovaszThetaOddCycle 7 := max_lt bt sharper_below_theta
  have ae : a<e := by dsimp [e]; linarith
  have et : e<lovaszThetaOddCycle 7 := by dsimp [e]; linarith
  obtain ⟨N,hN⟩ := OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1.absorb_poly ap ae
  refine ⟨e,ap.trans ae,et,fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := bound (max J (max 40000000000 N))
  have jj := (le_max_right J _).trans hj
  have big := (le_max_left 40000000000 _).trans jj
  have late := (le_max_right 40000000000 _).trans jj
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro C
  dsimp only
  intro ind bal chk sep _
  let n := 7*j.factorial
  have jn : j ≤ n := by dsimp [n]; have := Nat.self_le_factorial j; omega
  have dv (v : ℕ) (hv : 0<v) (vj : v≤j) : v∣n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hv vj) 7
  obtain ⟨D,sub,good,sz⟩ := extract n (dv _ (by decide) (by omega)) (dv _ (by decide) (by omega))
    (by omega) C ind
  have hb := H D (fun _ hx _ hy => ind (sub hx) (sub hy))
    (fun x hx => bal x (sub hx)) (fun x hx => chk x (sub hx))
    (fun x hx y hy => sep x (sub hx) y (sub hy)) good
  have ha : (D.card:ℝ) ≤ a^n := hb.trans (pow_le_pow_left₀ bp.le (le_max_left _ _) n)
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6635/2000) (le_max_right b _) n
  have h₁ := hN n (late.trans jn)
  have huge : (40000000000:ℝ) ≤ n := by exact_mod_cast big.trans jn
  have c₁ := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤40000000000)
  have c₂ := mul_le_mul_of_nonneg_right
    (show (40000000000:ℝ) ≤ 98*(n:ℝ)^2 by nlinarith [sq_nonneg ((n:ℝ)-1)]) (pow_nonneg ap.le n)
  have loss : (C.card:ℝ) ≤ (1+98*(n:ℝ)^2)*a^n := sz.trans ((add_le_add ha (c₁.trans c₂)).trans_eq (by ring))
  exact loss.trans h₁
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1
