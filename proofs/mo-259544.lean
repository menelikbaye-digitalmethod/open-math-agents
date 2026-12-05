import OMAStatements.S_mo_259544

open OMA.S_mo_259544 Set Filter Asymptotics
open scoped Topology Classical

noncomputable section

private def global (f : ℝ → ℝ) : B :=
  if h : Differentiable ℝ f then input univ isOpen_univ f h.differentiableOn
  else input univ isOpen_univ (fun _ => 0) (differentiableOn_const 0)

private lemma global_eq {f : ℝ → ℝ} (h : Differentiable ℝ f) :
    global f = input univ isOpen_univ f h.differentiableOn := by simp [global, h]

private lemma input_eq {U V : Set ℝ} {hU : IsOpen U} {hV : IsOpen V}
    {f g : ℝ → ℝ} {hf : DifferentiableOn ℝ f U} {hg : DifferentiableOn ℝ g V}
    (h : U = V) (e : EqOn f g V) : input U hU f hf = input V hV g hg := by
  subst V
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ U
  · simp [input, onDomain, hx, e hx]
  · simp [input, onDomain, hx]

private lemma input_global {U : Set ℝ} {hU : IsOpen U} {f : ℝ → ℝ}
    {hf : DifferentiableOn ℝ f U} (h : U = univ) (d : Differentiable ℝ f) :
    input U hU f hf = global f := by
  rw [global_eq d]
  exact input_eq h (fun _ _ => rfl)

/-- Splitting a function at a flat zero preserves differentiability. -/
private lemma diffRight {f : ℝ → ℝ} (df : Differentiable ℝ f) (v : f 0 = 0)
    (d : HasDerivAt f 0 0) : Differentiable ℝ (fun x => if 0 < x then f x else 0) := by
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · apply (differentiableAt_const (c := (0 : ℝ))).congr_of_eventuallyEq
    filter_upwards [gt_mem_nhds hx] with t ht
    simp [not_lt.mpr ht.le]
  · apply HasDerivAt.differentiableAt (f' := 0)
    rw [hasDerivAt_iff_isLittleO] at d ⊢
    simp [v] at d ⊢
    apply IsBigO.trans_isLittleO _ d
    apply isBigO_of_le
    intro t
    split <;> simp
  · apply (df x).congr_of_eventuallyEq
    filter_upwards [lt_mem_nhds hx] with t ht
    simp [ht]

/-- A differentiable majorant of the absolute value with the same flat zero. -/
private lemma flatMajorant {f : ℝ → ℝ} (df : Differentiable ℝ f) (v : f 0 = 0)
    (d : HasDerivAt f 0 0) :
    ∃ m : ℝ → ℝ, Differentiable ℝ m ∧ m 0 = 0 ∧ HasDerivAt m 0 0 ∧ ∀ t, |f t| ≤ m t := by
  let m := fun t : ℝ => Real.sqrt (f t ^ 2 + (t ^ 2) ^ 2)
  have mv : m 0 = 0 := by simp [m, v]
  have bound (t : ℝ) : m t ≤ |f t| + t ^ 2 := by
    apply (Real.sqrt_le_iff).2
    constructor
    · positivity
    · nlinarith [sq_abs (f t), mul_nonneg (abs_nonneg (f t)) (sq_nonneg t)]
  have md : HasDerivAt m 0 0 := by
    have ds : HasDerivAt (fun t : ℝ => t ^ 2) 0 0 := by
      simpa using (hasDerivAt_pow 2 (0 : ℝ))
    rw [hasDerivAt_iff_isLittleO] at d ds ⊢
    simp [v, mv] at d ds ⊢
    apply IsBigO.trans_isLittleO _ (d.abs_left.add ds)
    apply isBigO_of_le
    intro t
    simp only [Real.norm_eq_abs, Pi.add_apply]
    rw [abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (by positivity : 0 ≤ |f t| + t ^ 2)]
    exact bound t
  refine ⟨m, ?_, mv, md, ?_⟩
  · intro t
    by_cases ht : t = 0
    · simpa [ht] using md.differentiableAt
    · exact (((df t).pow 2).add (((differentiableAt_id (𝕜 := ℝ) (x := t)).pow 2).pow 2)).sqrt
        (by change f t ^ 2 + (t ^ 2) ^ 2 ≠ 0; positivity)
  · intro t
    exact Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg (t ^ 2)))

/-- For a nonnegative function flat at zero, the left piece composed with itself
vanishes, as does the right piece composed with its negative. The chain rule then
kills each piece at zero. Subtracting a differentiable majorant removes the sign
condition. This replaces the smooth Taylor factorization in the related answer
https://mathoverflow.net/a/44778 linked from MathOverflow 259544. -/
private lemma killFlat (L : (ℝ → ℝ) → ℝ)
    (add : ∀ f g, Differentiable ℝ f → Differentiable ℝ g →
      L (fun x => f x + g x) = L f + L g)
    (smul : ∀ (c : ℝ) f, Differentiable ℝ f → L (fun x => c * f x) = c * L f)
    (chain : ∀ f g, Differentiable ℝ f → Differentiable ℝ g → g 0 = 0 →
      L (f ∘ g) = L f * L g)
    (zero : L (fun _ => 0) = 0)
    (f : ℝ → ℝ) (df : Differentiable ℝ f) (v : f 0 = 0) (d : HasDerivAt f 0 0) :
    L f = 0 := by
  have nonneg (g : ℝ → ℝ) (dg : Differentiable ℝ g) (gv : g 0 = 0)
      (gd : HasDerivAt g 0 0) (pos : ∀ t, 0 ≤ g t) : L g = 0 := by
    let r := fun t : ℝ => if 0 < t then g t else 0
    let l := fun t => g t - r t
    have dr : Differentiable ℝ r := diffRight dg gv gd
    have dl : Differentiable ℝ l := dg.sub dr
    have rp (x : ℝ) : 0 ≤ r x := by dsimp [r]; split <;> simp [pos]
    have lp (x : ℝ) : 0 ≤ l x := by dsimp [l, r]; split <;> simp [pos]
    have lz (x : ℝ) (hx : 0 ≤ x) : l x = 0 := by
      rcases hx.eq_or_lt with h | h
      · simp [← h, l, r, gv]
      · simp [l, r, h]
    have LL := chain l l dl dl (lz 0 le_rfl)
    have ll : l ∘ l = fun _ => 0 := funext fun t => lz _ (lp t)
    rw [ll, zero] at LL
    have RR := chain r (fun t => (-1 : ℝ) * r t) dr (dr.const_mul _) (by simp [r])
    have rr : r ∘ (fun t => (-1 : ℝ) * r t) = fun _ => 0 := by
      funext x
      change (if 0 < -1 * r x then _ else _) = _
      rw [if_neg (by linarith [rp x])]
    rw [rr, zero, smul _ _ dr] at RR
    have sum := add l r dl dr
    have eq : (fun x => l x + r x) = g := by funext t; simp [l]
    rw [eq] at sum
    have : L l = 0 := by nlinarith
    have : L r = 0 := by nlinarith
    linarith
  obtain ⟨m, dm, mv, md, mb⟩ := flatMajorant df v d
  have mh := nonneg m dm mv md (fun t => (abs_nonneg _).trans (mb t))
  have sumDeriv : HasDerivAt (fun t => f t + m t) ((0 : ℝ) + 0) 0 := d.add md
  rw [add_zero] at sumDeriv
  have sh := nonneg (fun t => f t + m t) (df.add dm) (by simp [v, mv])
    sumDeriv (fun t => by linarith [neg_le_abs (f t), mb t])
  rw [add _ _ df dm, mh, add_zero] at sh
  exact sh

theorem OMA.solution : type_of% @OMA.S_mo_259544.main := by
  intro T nz scaleLaw addLaw mulLaw compLaw
  classical
  let A (f : ℝ → ℝ) := T (global f)
  have sc (c : ℝ) {f : ℝ → ℝ} (df : Differentiable ℝ f) (x : ℝ) :
      A (fun t => c * f t) x = (A f x).map (c * ·) := by
    have h := congrFun (scaleLaw univ isOpen_univ f df.differentiableOn c) x
    simpa only [A, global_eq df, global_eq (df.const_mul c), scale] using h
  have ad {f g : ℝ → ℝ} (df : Differentiable ℝ f) (dg : Differentiable ℝ g) (x : ℝ) :
      A (fun t => f t + g t) x = (A f x).bind (fun u => (A g x).map (u + ·)) := by
    have h := congrFun (addLaw univ univ isOpen_univ isOpen_univ f g
      df.differentiableOn dg.differentiableOn) x
    rw [input_global (f := fun t => f t + g t) (inter_self _) (df.add dg)] at h
    simpa only [A, global_eq df, global_eq dg, combine] using h
  have chainU {U : Set ℝ} (hU : IsOpen U) (f g : ℝ → ℝ) (df : DifferentiableOn ℝ f U)
      (dg : Differentiable ℝ g) (rangeG : MapsTo g univ U) (x : ℝ) :
      A (f ∘ g) x = (T (input U hU f df) (g x)).bind (fun a => (A g x).map (a * ·)) := by
    have h := congrFun (compLaw U univ hU isOpen_univ f g df dg.differentiableOn rangeG) x
    have dfg := differentiableOn_univ.mp (df.comp dg.differentiableOn rangeG)
    simpa [A, global_eq dfg, global_eq dg, combine, compose, onDomain] using h
  have comp {f g : ℝ → ℝ} (df : Differentiable ℝ f) (dg : Differentiable ℝ g) (x : ℝ) :
      A (f ∘ g) x = (A f (g x)).bind (fun a => (A g x).map (a * ·)) := by
    simpa only [A, global_eq df] using chainU isOpen_univ f g df.differentiableOn dg
      (fun _ _ => mem_univ _) x
  have off {U : Set ℝ} (hU : IsOpen U) (f : ℝ → ℝ) (df : DifferentiableOn ℝ f U)
      {x : ℝ} (hx : x ∉ U) : T (input U hU f df) x = none := by
    have h := congrFun (mulLaw U univ hU isOpen_univ f (fun _ => 1) df
      (differentiableOn_const 1)) x
    rw [input_eq (hV := hU) (hg := df) (inter_univ U) (show EqOn (fun t => f t * 1) f U from fun _ _ => mul_one _)] at h
    cases e : T (input U hU f df) x with
    | none => rfl
    | some b => simp [combine, onDomain, hx, e] at h
  obtain ⟨⟨F, U, f, hU, df, rfl⟩, x, a, ha, ha0⟩ := nz
  change T (input U hU f df) x = some a at ha
  have hx : x ∈ U := by by_contra hn; rw [off hU f df hn] at ha; contradiction
  have hi := congrFun (compLaw univ U isOpen_univ hU id f
    differentiable_id.differentiableOn df (fun _ _ => mem_univ _)) x
  change T (input U hU f df) x = _ at hi
  rw [ha] at hi
  -- Composing with the identity at a nonzero output forces its value there to be one.
  have witness : A id (f x) = some 1 := by
    simp only [combine, compose, onDomain, if_pos hx, Option.bind_some, ha,
      ← global_eq differentiable_id] at hi
    change some a = (A id (f x)).bind (fun u => (some a).map (u * ·)) at hi
    cases e : A id (f x) with
    | none => simp [e] at hi
    | some b =>
      simp [e] at hi
      congr 1
      exact (mul_right_cancel₀ ha0 (by simpa using hi.symm : b * a = 1 * a))
  have definedAtWitness (g : ℝ → ℝ) (dg : Differentiable ℝ g) :
      (A g (f x)).isSome := by
    have z := sc 0 differentiable_id (f x)
    have h := sc 0 dg (f x)
    simp [witness] at z
    simp only [zero_mul] at h
    rw [z] at h
    cases e : A g (f x) with
    | some => rfl
    | none => simp [e] at h
  have defined (g : ℝ → ℝ) (dg : Differentiable ℝ g) (y : ℝ) : (A g y).isSome := by
    let k := fun _ : ℝ => y
    have dk : Differentiable ℝ k := differentiable_const _
    have h := comp dg dk (f x)
    have hsome := definedAtWitness (g ∘ k) (dg.comp dk)
    rw [h] at hsome
    cases e : A g y with
    | some => rfl
    | none => simp [k, e] at hsome
  let L (g : ℝ → ℝ) (y : ℝ) := (A g y).getD 0
  have value {g : ℝ → ℝ} (dg : Differentiable ℝ g) (y : ℝ) : A g y = some (L g y) := by
    have h := defined g dg y
    cases e : A g y with
    | some => simp [L, e]
    | none => simp [e] at h
  have ladd {g k : ℝ → ℝ} (dg : Differentiable ℝ g) (dk : Differentiable ℝ k) (y : ℝ) :
      L (fun t => g t + k t) y = L g y + L k y := by
    simpa only [value (g := fun t => g t + k t) (dg.add dk), value dg, value dk, Option.bind_some, Option.map_some,
      Option.some.injEq] using ad dg dk y
  have lscale (c : ℝ) {g : ℝ → ℝ} (dg : Differentiable ℝ g) (y : ℝ) :
      L (fun t => c * g t) y = c * L g y := by
    simpa only [value (dg.const_mul c), value dg, Option.map_some, Option.some.injEq] using sc c dg y
  have lcomp {g k : ℝ → ℝ} (dg : Differentiable ℝ g) (dk : Differentiable ℝ k) (y : ℝ) :
      L (g ∘ k) y = L g (k y) * L k y := by
    simpa only [value (dg.comp dk), value dg, value dk, Option.bind_some, Option.map_some,
      Option.some.injEq] using comp dg dk y
  have one (y : ℝ) : L (fun _ => 1) y = 0 := by
    have d1 : Differentiable ℝ (fun _ : ℝ => (1 : ℝ)) := differentiable_const _
    have h := congrFun (mulLaw univ univ isOpen_univ isOpen_univ _ _
      d1.differentiableOn d1.differentiableOn) y
    simp only [mul_one] at h
    rw [input_global (inter_self _) d1, ← global_eq d1] at h
    have v1 := value d1 y
    change T (global (fun _ => 1)) y = some _ at v1
    simp [combine, onDomain, v1] at h
    linarith
  have lc (c y : ℝ) : L (fun _ => c) y = 0 := by
    simpa only [mul_one, one, mul_zero] using lscale c (differentiable_const (1 : ℝ)) y
  have shift (c y : ℝ) : L (fun t => t + c) y = L id y := by
    simpa only [id_eq, lc, add_zero] using ladd differentiable_id (differentiable_const c) y
  have idAtZero : L id 0 = 1 := by
    let b := f x
    have h1 : L id b = 1 := by simp [L, b, witness]
    let k := fun t : ℝ => t + (-b)
    have dk : Differentiable ℝ k := differentiable_id.add_const _
    have h := lcomp differentiable_id dk b
    simpa [k, shift, h1] using h.symm
  have atZero (g : ℝ → ℝ) (dg : Differentiable ℝ g) (b : ℝ) (hg : HasDerivAt g b 0) :
      A g 0 = some b := by
    let p := fun t : ℝ => (-b) * t + (-g 0)
    have dp : Differentiable ℝ p := (differentiable_id.const_mul _).add_const _
    have dp0 : HasDerivAt p (-b) 0 := by
      simpa [p] using ((hasDerivAt_id (0 : ℝ)).const_mul (-b)).add_const (-g 0)
    have hsum : HasDerivAt (fun t => g t + p t) (b + -b) 0 := hg.add dp0
    rw [add_neg_cancel] at hsum
    have flat := killFlat (fun k => L k 0) (fun _ _ da db => ladd da db 0)
      (fun c _ da => lscale c da 0) (fun _ _ da db e => by simpa only [e] using lcomp da db 0)
      (lc 0 0) _ (dg.add dp) (by simp [p]) hsum
    have hp := ladd (differentiable_id.const_mul (-b)) (differentiable_const (-g 0)) 0
    change L p 0 = L (fun t => -b * id t) 0 + L (fun _ => -g 0) 0 at hp
    rw [lscale _ differentiable_id, lc, idAtZero, mul_one, add_zero] at hp
    change L (fun t => g t + p t) 0 = 0 at flat
    rw [ladd dg dp, hp] at flat
    rw [value dg]
    congr 1
    linarith
  intro V hV g dg
  funext y
  by_cases hy : y ∈ V
  · obtain ⟨r, hr, ball⟩ := Metric.isOpen_iff.mp hV y hy
    -- This curve stays inside the domain and has nonzero derivative at the origin.
    let k := fun t : ℝ => y + (r / 2) * Real.sin t
    have dk : Differentiable ℝ k := (Real.differentiable_sin.const_mul _).const_add _
    have k0 : k 0 = y := by simp [k]
    have dk0 : HasDerivAt k (r / 2) 0 := by
      simpa [k] using ((Real.hasDerivAt_sin 0).const_mul (r / 2)).const_add y
    have rangeK : MapsTo k univ V := by
      intro t _
      apply ball
      simp only [Metric.mem_ball, Real.dist_eq, k, add_sub_cancel_left, abs_mul,
        abs_of_pos (by positivity : 0 < r / 2)]
      nlinarith [Real.abs_sin_le_one t, mul_nonneg hr.le (sub_nonneg.mpr (Real.abs_sin_le_one t))]
    have dcomp := differentiableOn_univ.mp (dg.comp dk.differentiableOn rangeK)
    have dg' := (dg y hy).differentiableAt (hV.mem_nhds hy)
    have atK : HasDerivAt g (deriv g y) (k 0) := k0 ▸ dg'.hasDerivAt
    have h := chainU hV g k dg dk rangeK 0
    rw [atZero _ dcomp _ (atK.comp 0 dk0), atZero _ dk _ dk0, k0] at h
    simp only [onDomain, if_pos hy]
    cases e : T (input V hV g dg) y with
    | none => simp [e] at h
    | some c =>
      simp only [e, Option.bind_some, Option.map_some, Option.some.injEq] at h
      exact congrArg some (mul_right_cancel₀ (by positivity : r / 2 ≠ 0) h.symm)
  · simpa only [onDomain, if_neg hy] using off hV g dg hy
