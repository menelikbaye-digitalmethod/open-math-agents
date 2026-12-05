import OMAStatements.S_wpc_smale_6_central_configurations

-- Credit: @perturbedmuffin
-- Normalize the mutual distances by one edge. The real projection lemma is a
-- one-dimensional consequence of quantifier elimination for real closed fields.
-- The remaining obstruction concerns intervals in the planar distance equations.

namespace OMA.R_wpc_smale_6_central_configurations_R2

open OMA.S_wpc_smale_6_central_configurations

/-- An infinite projection of the positive central-configuration locus onto one
normalized edge length contains an interval. Positive auxiliary edge lengths
turn the Newtonian equations into real polynomial equalities and inequalities. -/
def H1 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x y : Fin n, x ≠ y → ∀ i j : Fin n,
      let S : Set ℝ := {t | ∃ q, IsCentralConfiguration m q ∧
        ‖q i - q j‖ / ‖q x - q y‖ = t}
      S.Infinite → ∃ l r : ℝ, l < r ∧ Set.Ioo l r ⊆ S

/-- Every interval contains an edge ratio excluded by the homogeneous symmetric
Albouy–Chenciner equations for planar, collision-free distance arrays. The
reference edge eliminates the central multiplier. Planar realizability is
retained because the distance equations alone allow higher-dimensional shapes. -/
def H2 : Prop :=
  ∀ (n : ℕ) (m : Fin n → ℝ), (∀ i, 0 < m i) →
    ∀ x y : Fin n, x ≠ y → ∀ i j : Fin n, ∀ l r : ℝ, l < r →
      ∃ t ∈ Set.Ioo l r, ∀ p : Fin n → ℂ, Function.Injective p →
        let d := fun u v => ‖p u - p v‖ / ‖p x - p y‖
        let U := fun u v => ∑ k ∈ Finset.univ.erase u,
          m k / d k u ^ 3 * (d k v ^ 2 - d k u ^ 2 - d u v ^ 2)
        d i j = t → ¬ ∀ u v,
          (U u v + U v u) * d x y ^ 2 = (U x y + U y x) * d u v ^ 2

open Finset


theorem central_distance_equations {n : ℕ} {m : Fin n → ℝ} {q : Fin n → ℂ}
    (hc : IsCentralConfiguration m q) (s : ℝ) (hs : s ≠ 0) :
    let d (i j : Fin n) := ‖q i - q j‖ / s
    let U (i j : Fin n) := ∑ k ∈ univ.erase i, (m k / d k i ^ 3) *
      (d k j ^ 2 - d k i ^ 2 - d i j ^ 2)
    ∀ i j a b, (U i j + U j i) * d a b ^ 2 = (U a b + U b a) * d i j ^ 2 := by
  classical
  obtain ⟨hinj,l,hl⟩ := hc
  let d (i j : Fin n) := ‖q i - q j‖ / s
  let U (i j : Fin n) := ∑ k ∈ univ.erase i, (m k / d k i ^ 3) *
    (d k j ^ 2 - d k i ^ 2 - d i j ^ 2)
  let F (i : Fin n) := ∑ k ∈ univ.erase i,
    (m k / ‖q k - q i‖ ^ 3) • (q k - q i)
  have pol (k i j : Fin n) : ‖q k - q j‖ ^ 2 - ‖q k - q i‖ ^ 2 - ‖q i - q j‖ ^ 2 =
      2 * inner ℝ (q k - q i) (q i - q j) := by
    have h := norm_add_sq_real (q k - q i) (q i - q j)
    rw [sub_add_sub_cancel] at h
    linarith
  have hU (i j : Fin n) : U i j = (s * 2) * inner ℝ (F i) (q i - q j) := by
    unfold U F d
    rw [sum_inner, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have hki : ‖q k - q i‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr
      (fun h => (Finset.mem_erase.mp hk).1 (hinj h)))
    calc
      _ = s * (m k / ‖q k - q i‖ ^ 3) *
          (‖q k - q j‖^2 - ‖q k - q i‖^2 - ‖q i - q j‖^2) := by
            field_simp [hs,hki]
      _ = _ := by rw [pol,real_inner_smul_left]; ring
  have heq (i j : Fin n) : U i j + U j i = (s*2*l) * ‖q i-q j‖^2 := by
    have hf : F i - F j = l • (q i - q j) := by
      rw [show F i = _ from hl i, show F j = _ from hl j, ← smul_sub]
      congr 1
      abel
    rw [hU,hU,show q j-q i = -(q i-q j) by abel,inner_neg_right]
    calc
      _ = (s*2)*inner ℝ (F i-F j) (q i-q j) := by rw [inner_sub_left]; ring
      _ = _ := by rw [hf,real_inner_smul_left,real_inner_self_eq_norm_sq]; ring
  change ∀ i j a b, (U i j + U j i)*d a b^2 = (U a b + U b a)*d i j^2
  intro i j a b
  rw [heq,heq]
  dsimp [d]
  ring


open scoped ComplexConjugate

lemma normalized_rigidity {ι : Type*} {f g : ι → ℂ} {x y : ι}
    (hfx : f x = 0) (hgx : g x = 0) (hfy : f y = 1) (hgy : g y = 1)
    (hd : ∀ i j, ‖f i - f j‖ = ‖g i - g j‖) :
    (∀ i, g i = f i) ∨ (∀ i, g i = conj (f i)) := by
  have hsq (i j : ι) :
      ((f i).re-(f j).re)^2 + ((f i).im-(f j).im)^2 =
      ((g i).re-(g j).re)^2 + ((g i).im-(g j).im)^2 := by
    have hh : ‖f i - f j‖^2 = ‖g i - g j‖^2 := congrArg (fun r : ℝ => r^2) (hd i j)
    rw [Complex.sq_norm, Complex.sq_norm] at hh
    simpa only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, pow_two] using hh
  have h0 (i : ι) : (f i).re^2 + (f i).im^2 = (g i).re^2 + (g i).im^2 := by
    simpa [hfx,hgx] using hsq i x
  have hreal (i : ι) : (g i).re = (f i).re := by
    have h1 := hsq i y
    simp only [hfy,hgy,Complex.one_re,Complex.one_im,sub_zero] at h1
    nlinarith only [h0 i, h1]
  have him (i : ι) : (g i).im^2 = (f i).im^2 := by
    have h := h0 i
    rw [hreal i] at h
    linarith
  have hprod (i j : ι) : (g i).im*(g j).im = (f i).im*(f j).im := by
    have h := hsq i j
    rw [hreal i, hreal j] at h
    nlinarith only [h, him i, him j]
  by_cases h : ∀ i, (g i).im = (f i).im
  · exact Or.inl (fun i => Complex.ext (hreal i) (h i))
  push Not at h
  obtain ⟨j, hj⟩ := h
  obtain ha | ha := sq_eq_sq_iff_eq_or_eq_neg.mp (him j)
  · exact False.elim (hj ha)
  have hne : (f j).im ≠ 0 := fun e => hj (by simp [e,ha])
  right
  intro i
  apply Complex.ext
  · exact hreal i
  · change (g i).im = -(f i).im
    apply mul_right_cancel₀ hne
    have h := hprod i j
    rw [ha] at h
    linarith

lemma similarity_of_normalized_distances {ι : Type*} {p q : ι → ℂ} {x y : ι}
    (hp : p y ≠ p x) (hq : q y ≠ q x)
    (h : ∀ i j, ‖p i-p j‖/‖p y-p x‖ = ‖q i-q j‖/‖q y-q x‖) :
    (∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a*p i+b) ∨
    (∃ a b : ℂ, a ≠ 0 ∧ ∀ i, q i = a*conj (p i)+b) := by
  let f := fun i => (p i-p x)/(p y-p x)
  let g := fun i => (q i-q x)/(q y-q x)
  have hp' : p y-p x ≠ 0 := sub_ne_zero.mpr hp
  have hq' : q y-q x ≠ 0 := sub_ne_zero.mpr hq
  have hd (i j : ι) : ‖f i - f j‖ = ‖g i-g j‖ := by
    simpa only [f,g,← sub_div,sub_sub_sub_cancel_right,norm_div] using h i j
  rcases normalized_rigidity (f := f) (g := g) (x := x) (y := y)
    (by simp [f]) (by simp [g]) (by simp [f,hp']) (by simp [g,hq']) hd with h | h
  · let a := (q y-q x)/(p y-p x)
    refine Or.inl ⟨a, q x-a*p x, div_ne_zero hq' hp', ?_⟩
    intro i
    have ht := h i
    change (q i-q x)/(q y-q x) = (p i-p x)/(p y-p x) at ht
    change q i = (q y-q x)/(p y-p x)*p i + (q x - (q y-q x)/(p y-p x)*p x)
    field_simp [hp',hq'] at ht ⊢
    linear_combination ht
  · let a := (q y-q x)/conj (p y-p x)
    have hc : conj (p y-p x) ≠ 0 := (map_ne_zero _).mpr hp'
    refine Or.inr ⟨a, q x-a*conj (p x), div_ne_zero hq' hc, ?_⟩
    intro i
    have ht := h i
    change (q i-q x)/(q y-q x) = conj ((p i-p x)/(p y-p x)) at ht
    rw [map_div₀] at ht
    change q i = (q y-q x)/conj (p y-p x)*conj (p i) +
      (q x - (q y-q x)/conj (p y-p x)*conj (p x))
    field_simp [hc,hq'] at ht ⊢
    simp only [map_sub] at ht ⊢
    linear_combination ht



theorem main : H1 → H2 → type_of% @OMA.S_wpc_smale_6_central_configurations.main := by
  classical
  intro hproj hforce n m hm
  rcases n with _ | n
  · refine ⟨{0}, fun q _ => ⟨0, by simp, 1, 0, one_ne_zero, ?_⟩⟩
    exact fun i => i.elim0
  rcases n with _ | n
  · refine ⟨{0}, fun q _ => ⟨0, by simp, 1, q 0, one_ne_zero, ?_⟩⟩
    intro i
    have hi : i = 0 := Fin.ext (by have := i.isLt; omega)
    simp [hi]
  let x : Fin (n+2) := 0
  let y : Fin (n+2) := 1
  have hxy : x ≠ y := by dsimp [x,y]; exact Fin.zero_ne_one
  let code := fun (q : Fin (n+2) → ℂ) (e : Fin (n+2) × Fin (n+2)) =>
    ‖q e.1 - q e.2‖ / ‖q x - q y‖
  let V := fun e : Fin (n+2) × Fin (n+2) =>
    {t : ℝ | ∃ q, IsCentralConfiguration m q ∧ code q e = t}
  have hV (e) : (V e).Finite := by
    by_contra hinf
    obtain ⟨l,r,hl,hinterval⟩ := hproj _ m hm x y hxy e.1 e.2 hinf
    obtain ⟨t,ht,hbad⟩ := hforce _ m hm x y hxy e.1 e.2 l r hl
    obtain ⟨p,hp,hval⟩ := hinterval ht
    have hne : ‖p x - p y‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hp.1.ne hxy))
    exact hbad p hp.1 hval (fun u v => central_distance_equations hp _ hne u v x y)
  let C := {q | IsCentralConfiguration m q}
  let D := code '' C
  have hD : D.Finite := (Set.Finite.pi' hV).subset (by
    rintro _ ⟨q,hq,rfl⟩ e
    exact ⟨q,hq,rfl⟩)
  let := hD.fintype
  have rep_exists (s : D) : ∃ q ∈ C, code q = s.val := s.property
  let rep := fun s : D => Classical.choose (rep_exists s)
  have rep_spec (s : D) : rep s ∈ C ∧ code (rep s) = s.val :=
    Classical.choose_spec (rep_exists s)
  refine ⟨(Finset.univ.image rep) ∪
    (Finset.univ.image fun s : D => fun i => star (rep s i)), ?_⟩
  intro q hq
  let s : D := ⟨code q, q, hq, rfl⟩
  obtain ⟨hp,he⟩ := rep_spec s
  have hpinj : Function.Injective (rep s) := hp.1
  have hnorm (i j) :
      ‖rep s i - rep s j‖ / ‖rep s x - rep s y‖ =
      ‖q i - q j‖ / ‖q x - q y‖ := congrFun he (i,j)
  obtain h | h := similarity_of_normalized_distances (p := rep s) (q := q)
    (x := x) (y := y) (hpinj.ne hxy.symm) (hq.1.ne hxy.symm) (fun i j => by
      simpa only [norm_sub_rev (rep s y) (rep s x), norm_sub_rev (q y) (q x)] using hnorm i j)
  · exact ⟨rep s, Finset.mem_union_left _ (Finset.mem_image.mpr ⟨s,by simp,rfl⟩), h⟩
  · exact ⟨_, Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s,by simp,rfl⟩), h⟩

end OMA.R_wpc_smale_6_central_configurations_R2
