import OMAStatements.S_mo_514729
import Mathlib

-- Credit: @manolosake

namespace EntropyRegular
open OMA.S_mo_514729 Set
open scoped BigOperators ContDiff

private lemma atom_zero : ((∀ x : ℝ, (fun _ => 0) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun _ => 0) x) := Or.inl (fun _ => rfl)

private lemma atom_add {f g : ℝ → ℝ} (hf : ((∀ x : ℝ, f x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < f x)) (hg : ((∀ x : ℝ, g x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < g x)) :
    ((∀ x : ℝ, (fun x => f x + g x) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun x => f x + g x) x) := by
  rcases hf with hf | hf <;> rcases hg with hg | hg
  · exact Or.inl (fun x => by simp [hf x, hg x])
  · exact Or.inr (fun x hx => by simpa [hf x] using hg x hx)
  · exact Or.inr (fun x hx => by simpa [hg x] using hf x hx)
  · exact Or.inr (fun x hx => add_pos (hf x hx) (hg x hx))

private lemma atom_mul {f g : ℝ → ℝ} (hf : ((∀ x : ℝ, f x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < f x)) (hg : ((∀ x : ℝ, g x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < g x)) :
    ((∀ x : ℝ, (fun x => f x * g x) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun x => f x * g x) x) := by
  rcases hf with hf | hf
  · exact Or.inl (fun x => by simp [hf x])
  rcases hg with hg | hg
  · exact Or.inl (fun x => by simp [hg x])
  exact Or.inr (fun x hx => mul_pos (hf x hx) (hg x hx))

lemma mass_zero_or_positive (a : ℕ → ℕ) (n i : ℕ) :
    (∀ p, mass a p n i = 0) ∨ ∀ p ∈ Ioo (0 : ℝ) 1, 0 < mass a p n i := by
  change ((∀ x : ℝ, (fun p => mass a p n i) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => mass a p n i) x)
  have hp : ((∀ x : ℝ, (fun p => p) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => p) x) := Or.inr (fun _ hx => hx.1)
  have hq : ((∀ x : ℝ, (fun p => 1-p) x = (0:ℝ)) ∨ ∀ x ∈ Ioo (0:ℝ) 1, (0:ℝ) < (fun p => 1-p) x) := Or.inr (fun _ hx => sub_pos.mpr hx.2)
  induction n generalizing i with
  | zero =>
    by_cases hi : i=0
    · simpa [mass,hi] using hp
    by_cases hj : i=1
    · simpa [mass,hi,hj] using hq
    simpa [mass,hi,hj] using atom_zero
  | succ n ih =>
    simp only [mass]
    apply atom_add
    · apply atom_mul hp
      split <;> first | apply ih | exact atom_zero
    · apply atom_mul hq
      split <;> first | apply ih | exact atom_zero

lemma mass_smooth (a : ℕ → ℕ) (n i : ℕ) (k : ℕ∞ω) :
    ContDiff ℝ k (fun p => mass a p n i) := by
  induction n generalizing i with
  | zero =>
    by_cases hi : i=0 <;> by_cases hj : i=1 <;> simp [mass,hi,hj] <;> fun_prop
  | succ n ih =>
    simp only [mass]
    split <;> split <;> fun_prop (disch := first | apply ih | assumption)

lemma continuous_entropy (a : ℕ → ℕ) (n : ℕ) : Continuous (entropy a n) := by
  unfold entropy
  apply Continuous.neg
  apply continuous_finsetSum
  intro i _
  exact Real.continuous_mul_log.comp (mass_smooth a n i 1).continuous

lemma smooth_entropy_at (a : ℕ → ℕ) (n : ℕ) (k : ℕ∞ω) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ k (entropy a n) p := by
  unfold entropy
  apply ContDiffAt.neg
  apply ContDiffAt.sum
  intro i _
  rcases mass_zero_or_positive a n i with empty | pos
  · simpa only [empty, zero_mul] using (contDiffAt_const (c := (0:ℝ)) : ContDiffAt ℝ k (fun _ : ℝ => (0:ℝ)) p)
  · have smooth := (mass_smooth a n i k).contDiffAt (x := p)
    exact smooth.mul (smooth.log (pos p hp).ne')

/-- The finite recursive definition, including holes in its support, allows the
usual second-derivative criterion all the way to the closed interval. -/
lemma of_curvature (a : ℕ → ℕ) (n : ℕ)
    (h : ∀ p ∈ Ioo (0:ℝ) 1, deriv (deriv (entropy a n)) p ≤ 0) :
    ConcaveOn ℝ (Icc (0:ℝ) 1) (entropy a n) := by
  apply concaveOn_of_deriv2_nonpos (convex_Icc _ _) (continuous_entropy a n).continuousOn
  · rw [interior_Icc]
    exact fun x hx => ((smooth_entropy_at a n 1 hx).differentiableAt_one).differentiableWithinAt
  · rw [interior_Icc]
    intro x hx
    exact (((smooth_entropy_at a n 2 hx).derivWithin (m:=1) (by norm_num)).differentiableAt_one).differentiableWithinAt
  · rw [interior_Icc]
    exact h

end EntropyRegular

namespace EntropyHessian
open OMA.S_mo_514729 Set
open scoped BigOperators Topology ContDiff

/-- A twice smooth probability atom contributes one Fisher term and one logarithmic term. -/
lemma positive_atom_second (f : ℝ → ℝ) (smooth : ContDiff ℝ 2 f) {p : ℝ} (pos : 0 < f p) :
    deriv (deriv (fun x => f x * Real.log (f x))) p =
      deriv (deriv f) p * (1 + Real.log (f p)) + (deriv f p)^2 / f p := by
  have df (x : ℝ) : HasDerivAt f (deriv f x) x :=
    (smooth.contDiffAt.differentiableAt (by decide)).hasDerivAt
  have ddf : HasDerivAt (deriv f) (deriv (deriv f) p) p :=
    ((smooth.contDiffAt (x:=p)).derivWithin (m:=1) (by norm_num)).differentiableAt_one.hasDerivAt
  have first : deriv (fun x => f x * Real.log (f x)) =ᶠ[𝓝 p]
      fun x => deriv f x * (1 + Real.log (f x)) := by
    filter_upwards [smooth.continuous.continuousAt.eventually_ne pos.ne'] with x hx
    calc
      _ = deriv f x * Real.log (f x) + f x * (deriv f x / f x) := ((df x).mul ((df x).log hx)).deriv
      _ = _ := by
        field_simp
        ring
  rw [first.deriv_eq]
  have last := ddf.mul ((hasDerivAt_const p (1:ℝ)).add ((df p).log pos.ne'))
  calc
    _ = deriv (deriv f) p * (1 + Real.log (f p)) + deriv f p * (0 + deriv f p / f p) := last.deriv
    _ = _ := by ring

/-- Exact contribution of every attained atom, with zero atoms evaluated by the field convention. -/
lemma atom_second (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    let f := fun x => mass a x n i
    deriv (deriv (fun x => f x * Real.log (f x))) p =
      deriv (deriv f) p * (1 + Real.log (f p)) + (deriv f p)^2 / f p := by
  rcases EntropyRegular.mass_zero_or_positive a n i with empty | pos
  · simp [empty,deriv_const]
  · exact positive_atom_second _ (EntropyRegular.mass_smooth a n i 2) (pos p hp)

private lemma smooth_mass_log (a : ℕ → ℕ) (n i : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    ContDiffAt ℝ 2 (fun x => mass a x n i * Real.log (mass a x n i)) p := by
  rcases EntropyRegular.mass_zero_or_positive a n i with empty | pos
  · simpa only [empty,zero_mul] using
      (contDiffAt_const (c:=(0:ℝ)) : ContDiffAt ℝ 2 (fun _ : ℝ => (0:ℝ)) p)
  · have reg := (EntropyRegular.mass_smooth a n i 2).contDiffAt (x:=p)
    exact reg.mul (reg.log (pos p hp).ne')

lemma entropy_second (a : ℕ → ℕ) (n : ℕ) {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (entropy a n)) p = -(∑ i ∈ Finset.range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * (1 + Real.log (f p)) + (deriv f p)^2 / f p) := by
  let T (i : ℕ) (x : ℝ) := mass a x n i * Real.log (mass a x n i)
  have hT (i : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : ContDiffAt ℝ 2 (T i) x :=
    smooth_mass_log a n i hx
  have step : deriv (entropy a n) =ᶠ[𝓝 p] fun x => -(∑ i ∈ Finset.range (a n), deriv (T i) x) := by
    filter_upwards [isOpen_Ioo.mem_nhds hp] with x hx
    have h := HasDerivAt.fun_sum (u:=Finset.range (a n))
      (fun i _ => ((hT i hx).differentiableAt (by decide)).hasDerivAt)
    exact h.neg.deriv
  rw [step.deriv_eq]
  have h := HasDerivAt.fun_sum (u:=Finset.range (a n)) (fun i _ =>
    (((hT i hp).derivWithin (m:=1) (by norm_num)).differentiableAt_one).hasDerivAt)
  calc
    _ = -(∑ i ∈ Finset.range (a n), deriv (deriv (T i)) p) := h.neg.deriv
    _ = _ := congrArg Neg.neg (Finset.sum_congr rfl fun i _ => atom_second a n i hp)

end EntropyHessian

namespace EntropyMass
open OMA.S_mo_514729 Set
open scoped BigOperators ContDiff

private lemma pad_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (a+d), (if i < a then f i else 0) = ∑ i ∈ Finset.range a, f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range a, if i < a then f i else 0) = ∑ i ∈ Finset.range a,f i :=
    Finset.sum_congr rfl fun i hi => if_pos (Finset.mem_range.mp hi)
  simp [front]

private lemma slide_sum (a d : ℕ) (f : ℕ → ℝ) :
    ∑ i ∈ Finset.range (d+a), (if d ≤ i ∧ i < d + a then f (i-d) else 0) = ∑ i ∈ Finset.range a,f i := by
  rw [Finset.sum_range_add]
  have front : (∑ i ∈ Finset.range d, if d ≤ i ∧ i < d + a then f (i-d) else 0)=0 :=
    Finset.sum_eq_zero fun i hi => if_neg fun h => (Nat.not_le_of_gt (Finset.mem_range.mp hi)) h.1
  rw [front,zero_add]
  apply Finset.sum_congr rfl
  intro i hi
  have h := Finset.mem_range.mp hi
  simp [h]

lemma total (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), mass a p n i = 1 := by
  induction n with
  | zero => simp [start,Finset.sum_range_succ,mass]
  | succ n ih =>
    let d := a (n+1)-a n
    have len : a n+d=a (n+1) := Nat.add_sub_of_le (inc.monotone (Nat.le_succ n))
    have L := pad_sum (a n) d (mass a p n)
    have R := slide_sum (a n) d (mass a p n)
    rw [len] at L
    rw [Nat.add_comm d (a n),len] at R
    simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum]
    change p*(∑ i ∈ Finset.range (a (n+1)), if i < a n then mass a p n i else 0) +
      (1-p)*(∑ i ∈ Finset.range (a (n+1)), if d ≤ i ∧ i < a (n+1) then mass a p n (i-d) else 0)=1
    rw [L,R,ih]
    ring

lemma second_total (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ) (p : ℝ) :
    ∑ i ∈ Finset.range (a n), deriv (deriv (fun x => mass a x n i)) p = 0 := by
  let f (i : ℕ) (x : ℝ) := mass a x n i
  have reg (i : ℕ) (x : ℝ) : ContDiffAt ℝ 2 (f i) x := (EntropyRegular.mass_smooth a n i 2).contDiffAt
  have first (x : ℝ) : ∑ i ∈ Finset.range (a n), deriv (f i) x = 0 := by
    have ds := HasDerivAt.fun_sum (u:=Finset.range (a n)) (fun i _ => ((reg i x).differentiableAt (by decide)).hasDerivAt)
    have eqone : (fun t => ∑ i ∈ Finset.range (a n), f i t) = fun _ => (1:ℝ) := funext (total a inc start n)
    rw [eqone] at ds
    exact ds.unique (hasDerivAt_const x 1)
  have ds := HasDerivAt.fun_sum (u:=Finset.range (a n)) (fun i _ =>
    (((reg i p).derivWithin (m:=1) (by norm_num)).differentiableAt_one).hasDerivAt)
  rw [show (fun x => ∑ i ∈ Finset.range (a n), deriv (f i) x) = fun _ => (0:ℝ) from funext first] at ds
  exact ds.unique (hasDerivAt_const p 0)

lemma fisher_identity (a : ℕ → ℕ) (inc : StrictMono a) (start : a 0=2) (n : ℕ)
    {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) :
    deriv (deriv (entropy a n)) p = -(∑ i ∈ Finset.range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p)^2 / f p) := by
  rw [EntropyHessian.entropy_second a n hp]
  congr 1
  calc
    _ = (∑ i ∈ Finset.range (a n), deriv (deriv (fun x => mass a x n i)) p) + (∑ i ∈ Finset.range (a n),
        let f := fun x => mass a x n i
        deriv (deriv f) p * Real.log (f p) + (deriv f p)^2 / f p) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      dsimp
      ring
    _ = _ := by rw [second_total a inc start n p, zero_add]

end EntropyMass

namespace OMA.R_mo_514729_R1
open OMA.S_mo_514729 Set

/-- Positive curvature score for the two explicit small-bias regions, in any dimension. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ, ∀ p ∈ Ioo (0:ℝ) 1,
    (p ≤ (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) ∨ 1 - (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) ≤ p) → 0 < (∑ i ∈ Finset.range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p)^2 / f p)

/-- Finite mass inequality on the remaining interval for arbitrary positive integer weights. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, StrictMono a → a 0 = 2 → ∀ n : ℕ, ∀ p ∈ Ioo (0:ℝ) 1,
    (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) < p → p < 1 - (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) → 0 ≤ (∑ i ∈ Finset.range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p)^2 / f p)

theorem main : H1 → H2 → type_of% @OMA.S_mo_514729.main := by
  intro edge middle a inc start n
  apply EntropyRegular.of_curvature
  intro p hp
  rw [EntropyMass.fisher_identity a inc start n hp,neg_nonpos]
  change 0 ≤ (∑ i ∈ Finset.range (a n),
      let f := fun x => mass a x n i
      deriv (deriv f) p * Real.log (f p) + (deriv f p)^2 / f p)
  by_cases h : p ≤ (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) ∨ 1 - (1 / (32 * ((n+1 : ℕ) : ℝ) * Real.log (2 * ((n+1 : ℕ) : ℝ)))) ≤ p
  · exact (edge a inc start n p hp h).le
  · push_neg at h
    exact middle a inc start n p hp h.1 h.2

end OMA.R_mo_514729_R1
