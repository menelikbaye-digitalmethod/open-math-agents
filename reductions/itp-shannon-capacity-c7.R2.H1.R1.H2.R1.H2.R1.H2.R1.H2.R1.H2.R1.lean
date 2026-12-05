import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators

/-- Simultaneously extract the preceding local rows and the two rooted kernel
bounds at every frozen mask. The hereditary core may use any two tilts. -/
def H1 : Prop :=
  ∀ n : ℕ, 200000 ∣ n → 101 ∣ n → 2000 ≤ n → ∀ C : Finset (Fin n → Fin 7),
    (strongPow (cycleGraph 7) n).IsIndepSet (C : Set _) →
    let I := Fin n
    let W := I → Fin 7
    let P := I → Bool
    let m := (3317/1000:ℝ)^n
    let K (t : I → ℝ) (x a : W) := ∏ i, ((if a i=x i then 1-2*t i else 0) +
      (if a i=x i+1 then t i else 0) + (if a i=x i-1 then t i else 0))
    let hot (t : I → ℝ) (S : Finset W) (M : ℝ) (x : W) :=
      1 ≤ 2*∑ a, if M/(8*7^n) ≤ ∑ y∈S, K t y a then K t x a else 0
    let core (S : Finset W) (M : ℝ) := ∀ t : Bool → I → ℝ,
      (∀ b i, 0 ≤ t b i ∧ t b i ≤ 1/2) → ∃ E ⊆ S, M ≤ 2*(E.card:ℝ) ∧
        ∀ x ∈ E, ∀ b, hot (t b) E M x
    let t (b : Bool) (_ : I) := if b then 1/(2*(1+Real.cos (Real.pi/7))) else (1/3:ℝ)
    let fiber (D : Finset W) (x : W) (F : Finset I) := D.filter fun y => ∀ i∈F, x i=y i
    let rooted (D : Finset W) := ∀ x ∈ D, ∀ F : Finset I, F.card ≤ 2+n/100000 →
      ∀ b, hot (t b) (fiber D x F) m x
    let d (x y : W) := #{i | x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)}
    let h (p : P) (x y : W) := #{i | let v : Fin 7 := if p i then 2 else 3
      x i-y i = v ∨ x i-y i = -v}
    ∃ D ⊆ C,
    (∀ x ∈ D, ∀ F : Finset I, F.card ≤ 2+n/100000 →
      let S := fiber D x F
      ⌊m⌋₊ < S.card ∧
      2^(n/2000) < #{y ∈ S | d x y ≤ n/200} ∧
      (∀ p : P, ∀ rq ∈ [(7,101),(21,2000),(25,8000),(27,40000)],
        2^(n/rq.2) < #{y ∈ S | h p x y=0 ∧ d x y ≤ n/rq.1}) ∧
      ∀ A : Finset (W × P), A.card ≤ 2^(n/200) →
        S.card ≤ 2*#{y ∈ S | ∀ a ∈ A,
          (2*n/5 < d a.1 y ∧ 4*d a.1 y < 3*n) ∧
          (n/8 < h a.2 a.1 y ∧ 5*h a.2 a.1 y < 3*n)}) ∧ rooted D ∧
    (∀ S ⊆ D, ∀ M : ℝ, 0 ≤ M → M ≤ S.card → core S M) ∧
    (C.card:ℝ) ≤ D.card + 125000000000*(6635/2000:ℝ)^n

/-- Bound the full parent class with rooted kernel bounds in every occupied fiber,
hereditary two-tilt cores and a whole-code core at the midpoint between the parent loss base and theta. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle 7 ∧ ∀ J : ℕ, ∃ j ≥ J,
    ∀ D : Finset (Fin (7*j.factorial) → Fin 7),
    let n := 7*j.factorial
    let I := Fin n
    let W := I → Fin 7
    let P := I → Bool
    let m := (3317/1000:ℝ)^n
    let K (t : I → ℝ) (x a : W) := ∏ i, ((if a i=x i then 1-2*t i else 0) +
      (if a i=x i+1 then t i else 0) + (if a i=x i-1 then t i else 0))
    let hot (t : I → ℝ) (S : Finset W) (M : ℝ) (x : W) :=
      1 ≤ 2*∑ a, if M/(8*7^n) ≤ ∑ y∈S, K t y a then K t x a else 0
    let core (S : Finset W) (M : ℝ) := ∀ t : Bool → I → ℝ,
      (∀ b i, 0 ≤ t b i ∧ t b i ≤ 1/2) → ∃ E ⊆ S, M ≤ 2*(E.card:ℝ) ∧
        ∀ x ∈ E, ∀ b, hot (t b) E M x
    let t (b : Bool) (_ : I) := if b then 1/(2*(1+Real.cos (Real.pi/7))) else (1/3:ℝ)
    let fiber (D : Finset W) (x : W) (F : Finset I) := D.filter fun y => ∀ i∈F, x i=y i
    let rooted (D : Finset W) := ∀ x ∈ D, ∀ F : Finset I, F.card ≤ 2+n/100000 →
      ∀ b, hot (t b) (fiber D x F) m x
    let d (x y : W) := #{i | x i ≠ y i ∧ ¬(cycleGraph 7).Adj (x i) (y i)}
    let h (p : P) (x y : W) := #{i | let v : Fin 7 := if p i then 2 else 3
      x i-y i = v ∨ x i-y i = -v}
    (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) →
    (∀ x ∈ D, ∀ s, #{i | x i=s}=j.factorial) →
    (∀ x ∈ D, ∑ i, x i = 0) →
    (∀ x ∈ D, ∀ y ∈ D, x ≠ y → n/(Nat.log2 n+1) ≤ d x y) →
    (∀ x ∈ D, ∀ F : Finset I, F.card ≤ 2+n/100000 →
      let S := fiber D x F
      ⌊m⌋₊ < S.card ∧
      2^(n/2000) < #{y ∈ S | d x y ≤ n/200} ∧
      (∀ p : P, ∀ rq ∈ [(7,101),(21,2000),(25,8000),(27,40000)],
        2^(n/rq.2) < #{y ∈ S | h p x y=0 ∧ d x y ≤ n/rq.1}) ∧
      ∀ A : Finset (W × P), A.card ≤ 2^(n/200) →
        S.card ≤ 2*#{y ∈ S | ∀ a ∈ A,
          (2*n/5 < d a.1 y ∧ 4*d a.1 y < 3*n) ∧
          (n/8 < h a.2 a.1 y ∧ 5*h a.2 a.1 y < 3*n)}) →
    rooted D →
    (core D (((6635/2000 + lovaszThetaOddCycle 7)/2:ℝ)^n) ∧ ∀ S ⊆ D, core S (S.card:ℝ)) → (D.card:ℝ) ≤ b^n

theorem main : H1 → H2 →
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  rintro extract ⟨b,hb,hθ,hbound⟩
  let c : ℝ := (6635/2000 + lovaszThetaOddCycle 7)/2
  have prior : (6635/2000:ℝ) < lovaszThetaOddCycle 7 :=
    OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1.sharper_below_theta
  have sc : (6635/2000:ℝ) < c := by dsimp [c]; linarith
  have cp : 0 < c := by dsimp [c]; linarith
  have ct : c < lovaszThetaOddCycle 7 := by dsimp [c]; linarith
  let a := max b c
  let e := (a+lovaszThetaOddCycle 7)/2
  have ap : 0 < a := hb.trans_le (le_max_left _ _)
  have at' : a < lovaszThetaOddCycle 7 := max_lt hθ ct
  have ae : a < e := by dsimp [e]; linarith
  have et : e < lovaszThetaOddCycle 7 := by dsimp [e]; linarith
  obtain ⟨N,hN⟩ := OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1.absorb_poly ap ae
  refine ⟨e,ap.trans ae,et,fun J => ?_⟩
  obtain ⟨j,hj,H⟩ := hbound (max J (max 125000000000 N))
  have jj := (le_max_right J _).trans hj
  have big := (le_max_left 125000000000 _).trans jj
  have late := (le_max_right 125000000000 _).trans jj
  refine ⟨j,(le_max_left _ _).trans hj,?_⟩
  intro C
  dsimp only
  intro ind bal chk sep _
  let n := 7*j.factorial
  have jn : j ≤ n := by dsimp [n]; have := Nat.self_le_factorial j; omega
  have dv (v : ℕ) (hv : 0<v) (vj : v≤j) : v∣n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial hv vj) 7
  obtain ⟨D,sub,rows,rooted,cores,size⟩ := extract n (dv _ (by decide) (by omega))
    (dv _ (by decide) (by omega)) (by omega) C ind
  have ha : (D.card:ℝ) ≤ a^n := by
    by_cases mid : c^n ≤ D.card
    · have bound := H D (fun _ hx _ hy => ind (sub hx) (sub hy))
        (fun x hx => bal x (sub hx)) (fun x hx => chk x (sub hx))
        (fun x hx y hy => sep x (sub hx) y (sub hy)) rows rooted
        ⟨cores D Subset.rfl _ (pow_nonneg cp.le n) mid,
          fun S s => cores S s _ (by positivity) le_rfl⟩
      exact bound.trans (pow_le_pow_left₀ hb.le (le_max_left _ _) n)
    · exact (le_of_not_ge mid).trans (pow_le_pow_left₀ cp.le (le_max_right _ _) n)
  have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6635/2000)
    (sc.le.trans (le_max_right b c)) n
  have huge : (125000000000:ℝ) ≤ n := by exact_mod_cast big.trans jn
  have l₁ := mul_le_mul_of_nonneg_left hc (by norm_num : (0:ℝ)≤125000000000)
  have l₂ := mul_le_mul_of_nonneg_right
    (show (125000000000:ℝ) ≤ 98*(n:ℝ)^2 by nlinarith [sq_nonneg ((n:ℝ)-1)]) (pow_nonneg ap.le n)
  have bound : (C.card:ℝ) ≤ (1+98*(n:ℝ)^2)*a^n :=
    size.trans ((add_le_add ha (l₁.trans l₂)).trans_eq (by ring))
  exact bound.trans (hN n (late.trans jn))
end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
