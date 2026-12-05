import Mathlib

/-!
# Pieces of a scalar piecewise-linear network
Source: https://mathoverflow.net/questions/333932
Credit: @kieranhiett-maker

For the source's ReLU example the following deterministic normal form
holds for every realization of the parameters. It gives at most three
pieces and computes the law by pushing forward the Gaussian inputs.
At depth one the chance of a kink is the Cauchy mass of the input
interval, so even the mean is not determined by interval length alone.
-/
namespace OMA.S_mo_333932
noncomputable section

def clip (u v x : ℝ) := max u (min v x)
def relu (x : ℝ) := max 0 x

structure State where
  lo : ℝ
  hi : ℝ
  slope : ℝ
  bias : ℝ

def State.value (s : State) (x : ℝ) := clip s.lo s.hi (s.slope*x+s.bias)

def State.step (s : State) (p : ℝ × ℝ) : State :=
  let u := relu (p.1*s.lo+p.2)
  let v := relu (p.1*s.hi+p.2)
  ⟨min u v, max u v, p.1*s.slope, p.1*s.bias+p.2⟩

def initial (l r : ℝ) : State := ⟨l,r,1,0⟩

def network (layers : List (ℝ × ℝ)) (x : ℝ) :=
  layers.foldl (fun y p => relu (p.1*y+p.2)) x

noncomputable def oneLayerMean (s l r : ℝ) : ℝ :=
  1 + (Real.arctan (r/s) - Real.arctan (l/s)) / Real.pi

theorem main :
    (∀ (l r x : ℝ) (layers : List (ℝ × ℝ)), l ≤ x → x ≤ r →
      network layers x = (layers.foldl State.step (initial l r)).value x) ∧
    (∀ s : ℝ, 0 < s → oneLayerMean s 1 2 < oneLayerMean s 0 1) := by
  sorry

end
end OMA.S_mo_333932
