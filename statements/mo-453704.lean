import Mathlib
/-! # Connecting the higher energies of GP and KdV via a Riccati equation
https://mathoverflow.net/questions/453704 -/
namespace OMA.S_mo_453704
open PowerSeries Asymptotics Filter
abbrev P := PowerSeries ℂ
abbrev Mat := Matrix (Fin 2) (Fin 2) P
noncomputable def dx (f : ℝ → P) (x : ℝ) : P := mk fun n => deriv (fun z => coeff n (f z)) x
noncomputable def flipM : Mat := !![0,1;1,0]
/- Along negative real Y set t=1/Y and s=t sqrt(1-e²Y²/2). The matrix equation is multiplied by 4 t s. -/
noncomputable def forcing (u v e : ℂ) (s : P) : Mat :=
  !![4*X*s*C (-u-e^2*v/2), C Complex.I*(4*X^2*C (v-e^2*v/2)-C (e^2*(u+v)));
     -C Complex.I*(4*X^2*C (-u-e^2*v/2)+C (e^2*(u+v))), 4*X*s*C (v-e^2*v/2)]
noncomputable def solves (u v : ℝ → ℝ) (e : ℝ) (s : P) (M : ℝ → Mat) : Prop :=
  s^2 = X^2-C ((e:ℂ)^2/2) ∧ coeff 0 s = -(Complex.I*(e:ℂ)/Real.sqrt 2) ∧
  ∀ x, (∀ i j, coeff 0 (M x i j) = 0) ∧
    (-(4*X*s : P) • (Matrix.of fun i j => dx (fun z => M z i j) x) : Mat) + (4*s) • M x -
    (2*X*s : P) • ((M x)^2+(flipM*M x)^2) + forcing (u x) (v x) e s = (0 : Mat)
noncomputable def scalarSol (w : ℝ → ℝ) (f : ℝ → P) : Prop := ∀ x,
  coeff 0 (f x) = 0 ∧ -X*dx f x + f x-X*(f x)^2-X*C (w x : ℂ) = 0
theorem main : ∀ u v : SchwartzMap ℝ ℝ, ∃ (M : ℝ → ℝ → Mat) (s : ℝ → P) (f g : ℝ → P),
  (∀ e > 0, solves u v e (s e) (M e)) ∧ scalarSol u f ∧ scalarSol (fun x => -v x) g ∧
  ∀ n x, (fun e => coeff n (M e x 0 0)-coeff n (f x)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun e : ℝ => e^2) ∧
    (fun e => coeff n (M e x 1 1)-coeff n (g x)) =O[nhdsWithin 0 (Set.Ioi 0)] (fun e : ℝ => e^2) := by sorry
end OMA.S_mo_453704
