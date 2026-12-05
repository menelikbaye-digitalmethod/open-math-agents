import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Simultaneously prune typed, ordinary and deficient frozen rows. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 ∣ n → 101 ∣ n → 2000 ≤ n → ∀ C : Finset (Fin n → Fin 7),
    (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
    ∃ D ⊆ C,
      let d := fun (x y : Fin n → Fin 7) =>
        (univ.filter fun i => x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)).card
      let h := fun (p : Fin n → Bool) (x y : Fin n → Fin 7) =>
        (univ.filter fun i => let v : Fin 7 := if p i then 2 else 3
                              x i-y i = v ∨ x i-y i = -v).card
      (∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 →
        let S := D.filter fun y => ∀ i ∈ F, x i=y i
        ⌊(3317/1000 : ℝ)^n⌋₊ < S.card ∧
        2^(n/2000) < (S.filter fun y => d x y ≤ n/200).card ∧
        (∀ p : Fin n → Bool, ∀ rq ∈ [(7,101),(21,2000),(25,8000),(27,40000)],
          2^(n/rq.2) < (S.filter fun y => h p x y=0 ∧ d x y ≤ n/rq.1).card) ∧
        ∀ A : Finset ((Fin n → Fin 7) × (Fin n → Bool)), A.card ≤ 2^(n/200) →
          S.card ≤ 2*(S.filter fun y => ∀ a ∈ A,
            (2*n/5 < d a.1 y ∧ 4*d a.1 y < 3*n) ∧
            (n/8 < h a.2 a.1 y ∧ 5*h a.2 a.1 y < 3*n)).card) ∧
      (C.card:ℝ) ≤ D.card + 120000000000*(6635/2000:ℝ)^n

/-- Bound only separated balanced codes with close rows and dispersed frozen fibers. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j ≥ J, ∀ D : Finset (Fin (7*j.factorial) → Fin 7),
      let n := 7*j.factorial
      let d := fun (x y : Fin n → Fin 7) =>
        (univ.filter fun i => x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)).card
      let h := fun (p : Fin n → Bool) (x y : Fin n → Fin 7) =>
        (univ.filter fun i => let v : Fin 7 := if p i then 2 else 3
                              x i-y i = v ∨ x i-y i = -v).card
      (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) →
      (∀ x ∈ D, ∀ s, (univ.filter (fun i => x i=s)).card=j.factorial) →
      (∀ x ∈ D, ∑ i, x i = 0) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → n/(Nat.log2 n+1) ≤ d x y) →
      (∀ x ∈ D, ∀ F : Finset (Fin n), F.card ≤ 2+n/100000 →
        let S := D.filter fun y => ∀ i ∈ F, x i=y i
        ⌊(3317/1000 : ℝ)^n⌋₊ < S.card ∧
        2^(n/2000) < (S.filter fun y => d x y ≤ n/200).card ∧
        (∀ p : Fin n → Bool, ∀ rq ∈ [(7,101),(21,2000),(25,8000),(27,40000)],
          2^(n/rq.2) < (S.filter fun y => h p x y=0 ∧ d x y ≤ n/rq.1).card) ∧
        ∀ A : Finset ((Fin n → Fin 7) × (Fin n → Bool)), A.card ≤ 2^(n/200) →
          S.card ≤ 2*(S.filter fun y => ∀ a ∈ A,
            (2*n/5 < d a.1 y ∧ 4*d a.1 y < 3*n) ∧
            (n/8 < h a.2 a.1 y ∧ 5*h a.2 a.1 y < 3*n)).card) → (D.card:ℝ) ≤ b^n

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro extract ⟨b,bp,bt,bound⟩
  let a := max b (6635/2000:ℝ)
  let e := (a+lovaszThetaOddCycle 7)/2
  have ap : 0<a := bp.trans_le (le_max_left _ _)
  have at' : a<lovaszThetaOddCycle 7 := max_lt bt OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.sharper_below_theta
  have ae : a<e := by dsimp [e]; linarith
  have et : e<lovaszThetaOddCycle 7 := by dsimp [e]; linarith
  obtain ⟨N,hN⟩ := OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1.absorb_poly ap ae
  refine ⟨e,ap.trans ae,et,fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := bound (max J (max 120000000000 N))
  have jj := (le_max_right J _).trans hj
  have big := (le_max_left 120000000000 _).trans jj
  have late := (le_max_right 120000000000 _).trans jj
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro C
  dsimp only
  intro ind bal chk sep _
  let n := 7*j.factorial
  have jn : j ≤ n := by dsimp [n]; have := Nat.self_le_factorial j; omega
  have dv (v : ℕ) (hv : 0<v) (vj : v≤j) : v∣n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hv vj) 7
  obtain ⟨D,sub,rows,sz⟩ := extract n (dv _ (by decide) (by omega)) (dv _ (by decide) (by omega))
    (by omega) C ind
  have hb := H D (fun _ hx _ hy => ind (sub hx) (sub hy))
    (fun x hx => bal x (sub hx)) (fun x hx => chk x (sub hx))
    (fun x hx y hy => sep x (sub hx) y (sub hy)) rows
  have ha : (D.card:ℝ) ≤ a^n := hb.trans (pow_le_pow_left₀ bp.le (le_max_left _ _) n)
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6635/2000) (le_max_right b _) n
  have h₁ := hN n (late.trans jn)
  have huge : (120000000000:ℝ) ≤ n := by exact_mod_cast big.trans jn
  have c₁ := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤120000000000)
  have c₂ := mul_le_mul_of_nonneg_right
    (show (120000000000:ℝ) ≤ 98*(n:ℝ)^2 by nlinarith [sq_nonneg ((n:ℝ)-1)]) (pow_nonneg ap.le n)
  have loss : (C.card:ℝ) ≤ (1+98*(n:ℝ)^2)*a^n := sz.trans ((add_le_add ha (c₁.trans c₂)).trans_eq (by ring))
  exact loss.trans h₁
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1
