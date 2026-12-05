import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2

/-!
Approximate one dense color class by a function of cyclic coordinates. Each coordinate
has a cost equal to the number of changes of its profile over one turn of the circle.
Simultaneous approximation of the frequencies gives a shift whose total cost is small.
The absence of four-term progressions forces every shift to change a positive fraction
of the class, giving an explicit bound on the ambient prime.
-/

open Finset Real

namespace OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1

/-- Structural input: a dense color class admits a cyclic coordinate model with controlled
rank and total variation and at most one error per twelve times the number of colors. -/
def H1 : Prop :=
  ∃ (K : ℝ) (D : ℕ), 1 ≤ K ∧ 0 < D ∧ ∀ (p q : ℕ) [Fact p.Prime] (g : ZMod p → ℕ),
    (∀ x, g x < q) →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → g (a+(i : ZMod p)*d) = g a) →
    ∃ s m : ℕ, ∃ (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      let A := univ.filter (fun x => g x = s)
      let V := ∑ i, hammingDist (f i) (fun x => f i (x+1))
      p ≤ q*A.card ∧
      12*q*hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i*x))) ≤ p ∧
      (m : ℝ)+1 ≤ K*(2+log (q : ℝ))^D ∧
      log ((12*q*(V+1) : ℕ) : ℝ) ≤ K*(2+log (q : ℝ))^D

/-- Finite Bohr estimate for a dense set containing no four-term progression.
The cyclic profiles and the decoding function are arbitrary. -/
def H2 : Prop :=
  ∀ (p m q : ℕ) [Fact p.Prime], 0 < q → ∀ A : Finset (ZMod p), p ≤ q*A.card →
    (¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a+(i : ZMod p)*d ∈ A) →
    ∀ (ξ : Fin m → ZMod p) (f : Fin m → ZMod p → ℕ) (F : (Fin m → ℕ) → ℕ),
      12*q*hammingDist (fun x : ZMod p => if x ∈ A then 1 else 0)
        (fun x => F (fun i => f i (ξ i*x))) ≤ p →
      p ≤ (12*q*((∑ i, hammingDist (f i) (fun x => f i (x+1)))+1))^(m+1)

theorem main : H1 → H2 → OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2.H1 := by
  classical
  rintro ⟨K,D,hK,hD,model⟩ bound
  let n := D+D
  let ε := (n : ℝ)⁻¹
  have hn : 0 < n := by dsimp [n]; omega
  have he : 0 < ε := by dsimp [ε]; positivity
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  let C := (K*K)^ε
  have hC : 0 < C := Real.rpow_pos_of_pos (mul_pos hKpos hKpos) _
  refine ⟨exp 2,C⁻¹,ε,exp_pos _,inv_pos.mpr hC,he,?_⟩
  intro p q prime g hq hfree
  let _ : Fact p.Prime := ⟨prime⟩
  have hqp : 0 < q := (Nat.zero_le _).trans_lt (hq 0)
  obtain ⟨s,m,ξ,f,F,hdense,herr,hrank,hvar⟩ := model p q g hq hfree
  let A := univ.filter (fun x : ZMod p => g x = s)
  let Q := 12*q*((∑ i, hammingDist (f i) (fun x => f i (x+1)))+1)
  have hA : ¬ ∃ a d : ZMod p, d ≠ 0 ∧ ∀ i : ℕ, i < 4 → a+(i : ZMod p)*d ∈ A := by
    rintro ⟨a,d,hd,hits⟩
    apply hfree
    have ha : g a = s := by simpa [A] using hits 0 (by decide)
    exact ⟨a,d,hd,fun i hi => (mem_filter.mp (hits i hi)).2.trans ha.symm⟩
  have hsize : p ≤ Q^(m+1) := bound p m q hqp A hdense hA ξ f F herr
  let x := 2 + log (q : ℝ)
  have hx : 0 ≤ x := by
    have := log_nonneg (by exact_mod_cast hqp : 1 ≤ (q : ℝ))
    dsimp [x]
    linarith
  have hlogp : 0 ≤ log (p : ℝ) := log_nonneg (by exact_mod_cast prime.one_le)
  have hlog : log (p : ℝ) ≤ ((m : ℝ)+1)*log (Q : ℝ) := by
    have h := log_le_log (by exact_mod_cast prime.pos : (0:ℝ) < p)
        (by exact_mod_cast hsize : (p : ℝ) ≤ (Q : ℝ)^(m+1))
    simpa only [Real.log_pow,Nat.cast_add,Nat.cast_one] using h
  change log (Q : ℝ) ≤ K*x^D at hvar
  change (m : ℝ)+1 ≤ K*x^D at hrank
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hgrowth : log (p : ℝ) ≤ (K*K)*x^n := calc
    _ ≤ ((m : ℝ)+1)*log (Q : ℝ) := hlog
    _ ≤ (K*x^D)*(K*x^D) := mul_le_mul hrank hvar (log_nonneg (by exact_mod_cast hQ)) (by positivity)
    _ = _ := by simp only [n,pow_add]; ring
  have hpow : (log (p : ℝ))^ε ≤ C*x := calc
    _ ≤ ((K*K)*x^n)^ε := rpow_le_rpow hlogp hgrowth he.le
    _ = C*x := by rw [mul_rpow (mul_pos hKpos hKpos).le (pow_nonneg hx _),
        pow_rpow_inv_natCast hx hn.ne']
  have hscaled : C⁻¹*(log (p : ℝ))^ε ≤ x := by
    calc
      _ ≤ C⁻¹*(C*x) := mul_le_mul_of_nonneg_left hpow (inv_pos.mpr hC).le
      _ = x := by rw [← mul_assoc,inv_mul_cancel₀ hC.ne',one_mul]
  calc
    _ ≤ exp x := exp_le_exp.mpr hscaled
    _ = _ := by rw [show x = 2+log (q:ℝ) from rfl,exp_add,exp_log (by exact_mod_cast hqp)]

end OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1

