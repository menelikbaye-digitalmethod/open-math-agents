import OMAStatements.S_oeis_a004081

-- Credit: @JohannesDav
namespace OMA.R_oeis_a004081_R1

open OMA.S_oeis_a004081
open scoped Classical

/-- The harmonic exponential endpoints are nonintegral, and their integer
parts advance by one or two. -/
private def EndpointFacts : Prop :=
  ∀ m : ℕ, 1 ≤ m →
    let E := fun k => Real.exp (harmonicReal k)
    (⌊E m⌋ : ℝ) < E m ∧
    (⌊E (m+1)⌋ = ⌊E m⌋ + 1 ∨ ⌊E (m+1)⌋ = ⌊E m⌋ + 2)

/-- A uniform midpoint expansion of the harmonic exponential. -/
def H1 : Prop :=
  let c := Real.exp eulerGamma
  16/9 < c ∧ c < 9/5 ∧ ∀ m : ℕ, 1 ≤ m →
    let t : ℝ := m + 1/2
    |Real.exp (harmonicReal m) - c * (t + 1/(24*t))| ≤ 1/(4*(m:ℝ)^2)

/-- An inhomogeneous rational-approximation bound on the Euler constant
exponential. Only odd numerators and even denominators are relevant. -/
def H2 : Prop :=
  let c := Real.exp eulerGamma
  ∀ n : ℕ, 1 ≤ n → ∀ j : ℤ,
    1/8 < |(n:ℝ)^2 * ((n:ℝ)/(2-c) - 1/2 + c/(24*n) - j)|

theorem good_iff (h : EndpointFacts) {m : ℕ} (hm : 1 ≤ m) :
    isGood m ↔ ⌊Real.exp (harmonicReal (m+1))⌋ = ⌊Real.exp (harmonicReal m)⌋ + 1 := by
  let E := fun k => Real.exp (harmonicReal k)
  have hs : {k : ℤ | E m < (k:ℝ) ∧ (k:ℝ) < E (m+1)} =
      (Finset.Ioc ⌊E m⌋ ⌊E (m+1)⌋ : Finset ℤ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
    have he := (h (m+1) (by omega)).1
    change (⌊E (m+1)⌋ : ℝ) < E (m+1) at he
    constructor
    · exact fun hk => ⟨hk.1, hk.2.le⟩
    · rintro ⟨hlo, hhi⟩
      exact ⟨hlo, lt_of_le_of_lt (by exact_mod_cast (Int.le_floor.mpr hhi)) he⟩
  change (1 ≤ m ∧ {k : ℤ | E m < (k:ℝ) ∧ (k:ℝ) < E (m+1)}.ncard = 1) ↔ _
  rw [hs, Set.ncard_coe_finset, Int.card_Ioc]
  change _ ↔ ⌊E (m+1)⌋ = ⌊E m⌋ + 1
  omega

theorem count_eq (h : EndpointFacts) {m : ℕ} (hm : 1 ≤ m) :
    (Nat.count isGood m : ℤ) = 2*m - ⌊Real.exp (harmonicReal m)⌋ := by
  classical
  induction m, hm using Nat.le_induction with
  | base =>
    have hz : ¬ isGood 0 := fun hz => (by have := hz.1; omega)
    have hf : ⌊Real.exp 1⌋ = 2 := Int.floor_eq_iff.mpr
      ⟨by have := Real.exp_one_gt_d9; norm_num at *; linarith,
       by have := Real.exp_one_lt_d9; norm_num at *; linarith⟩
    simp [Nat.count_succ, hz, harmonicReal, hf]
  | succ m hm ih =>
    rw [Nat.count_succ]
    have step := (h m hm).2
    by_cases g : isGood m
    · rw [if_pos g]
      have := (good_iff h hm).mp g
      push_cast
      omega
    · rw [if_neg g]
      have := (good_iff h hm).not.mp g
      dsimp only at step
      push_cast
      omega

theorem approx {c b n t E : ℝ}
    (hc : 16/9 < c) (hc' : c < 9/5) (hb : b = 2-c) (hn : 1 ≤ n)
    (ht : 4*n ≤ t) (hoff : |t-n/b| ≤ 2)
    (he : |E - c*(t + 1/(24*t))| ≤ 1/(64*n^2)) :
    |E - (c*t + b*c/(24*n))| < b/(8*n^2) := by
  have bn : 0 < b := by linarith
  have nn : 0 < n := by linarith
  have tn : 0 < t := by linarith
  have cpos : 0 ≤ c := by linarith
  have hbt : |n-b*t| ≤ 2*b := by
    calc
      |n-b*t| = |t-n/b| *b := by
        rw [← abs_of_pos bn, ← abs_mul]
        rw [abs_of_pos bn, sub_mul, div_mul_cancel₀ _ bn.ne', mul_comm t b, abs_sub_comm]
      _ ≤ 2*b := mul_le_mul_of_nonneg_right hoff bn.le
  have hnum : c * |n-b*t| ≤ 4/5 := by
    calc
      _ ≤ (9/5 : ℝ) * (2*(2/9)) := mul_le_mul hc'.le (by linarith) (abs_nonneg _) (by norm_num)
      _ = _ := by norm_num
  have hrec : |c/(24*t) - b*c/(24*n)| ≤ 1/(120*n^2) := by
    have hident : c/(24*t)-b*c/(24*n) = c*(n-b*t)/(24*t*n) := by
      field_simp
    rw [hident, abs_div, abs_mul, abs_of_nonneg cpos, abs_of_pos (by positivity : 0 < 24*t*n)]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have ht' := mul_le_mul_of_nonneg_right ht nn.le
    nlinarith [mul_le_mul_of_nonneg_right hnum (sq_nonneg n)]
  calc
    |E - (c*t + b*c/(24*n))| =
        |(E-c*(t+1/(24*t))) + (c/(24*t)-b*c/(24*n))| := by
          congr 1
          ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ 1/(64*n^2) + 1/(120*n^2) := add_le_add he hrec
    _ < b/(8*n^2) := by
      field_simp
      nlinarith [mul_pos (show 0 < b-1/5 by linarith) (sq_pos_of_pos nn)]


theorem rank_at (h : EndpointFacts) {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    (left : 2*(m:ℝ)+1-n ≤ Real.exp (harmonicReal m))
    (right : Real.exp (harmonicReal (m+1)) < 2*((m:ℝ)+1)+1-n) :
    a n = m := by
  classical
  have hl : 2*(m:ℤ)+1-n ≤ ⌊Real.exp (harmonicReal m)⌋ := Int.le_floor.mpr (by exact_mod_cast left)
  have hr : ⌊Real.exp (harmonicReal (m+1))⌋ < 2*((m:ℤ)+1)+1-n :=
    Int.floor_lt.mpr (by exact_mod_cast right)
  have c0 := count_eq h hm
  have c1 := count_eq h (m := m+1) (by omega)
  push_cast at c1
  have hstep := Nat.count_succ isGood m
  by_cases hg : isGood m
  · rw [if_pos hg] at hstep
    have hc : n-1 = Nat.count isGood m := by omega
    exact (congrArg (Nat.nth isGood) hc).trans (Nat.nth_count hg)
  · rw [if_neg hg] at hstep
    omega

private theorem exp_pade {y : ℝ} (hy : 0 < y) :
    (2-y)*Real.exp y < 2+y := by
  let f := fun x : ℝ => (2+x) - (2-x)*Real.exp x
  have h : StrictMonoOn f (Set.Ici 0) := by
    apply strictMonoOn_of_deriv_pos (convex_Ici _)
    · dsimp [f]; fun_prop
    · intro x hx
      rw [interior_Ici] at hx
      have hx' : 0 < x := hx
      have hd := ((hasDerivAt_const x (2:ℝ)).add (hasDerivAt_id x)).sub
        (((hasDerivAt_const x (2:ℝ)).sub (hasDerivAt_id x)).mul (Real.hasDerivAt_exp x))
      change 0 < deriv (fun x : ℝ => (2+x)-(2-x)*Real.exp x) x
      change 0 < deriv ((fun _ : ℝ => (2:ℝ)) + id - ((fun _ : ℝ => (2:ℝ)) - id) * Real.exp) x
      rw [hd.deriv]
      have he := Real.add_one_lt_exp (neg_ne_zero.mpr hx'.ne')
      rw [Real.exp_neg, ← one_div, lt_div_iff₀ (Real.exp_pos x)] at he
      dsimp at *
      nlinarith
  have hh := h (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy.le) hy
  simpa [f] using hh

private theorem step (m : ℕ) : harmonicReal (m+1) = harmonicReal m + 1/((m:ℝ)+1) := by
  simp [harmonicReal, Finset.sum_Icc_succ_top]

theorem bounds_and_gap (m : ℕ) :
    (m:ℝ)+1 ≤ Real.exp (harmonicReal m) ∧ Real.exp (harmonicReal m) ≤ 2*m+1 ∧
    1 < Real.exp (harmonicReal (m+1)) - Real.exp (harmonicReal m) ∧
    Real.exp (harmonicReal (m+1)) - Real.exp (harmonicReal m) < 2 := by
  have advance (k : ℕ) (lo : (k:ℝ)+1 ≤ Real.exp (harmonicReal k))
      (hi : Real.exp (harmonicReal k) ≤ 2*k+1) :
      1 < Real.exp (harmonicReal (k+1)) - Real.exp (harmonicReal k) ∧
      Real.exp (harmonicReal (k+1)) - Real.exp (harmonicReal k) < 2 := by
    let y : ℝ := 1/((k:ℝ)+1)
    have hy : 0 < y := by dsimp [y]; positivity
    have eq : y*((k:ℝ)+1) = 1 := by dsimp [y]; field_simp
    have a := Real.add_one_lt_exp hy.ne'
    have b := exp_pade hy
    have c := mul_lt_mul_of_pos_right b (show (0:ℝ)<k+1 by positivity)
    have d := mul_lt_mul_of_pos_left a (show (0:ℝ)<k+1 by positivity)
    have e := mul_le_mul_of_nonneg_right lo (show 0 ≤ Real.exp y-1 by linarith)
    have f := mul_le_mul_of_nonneg_right hi (show 0 ≤ Real.exp y-1 by linarith)
    rw [step, Real.exp_add]
    change 1 < _ * Real.exp y - _ ∧ _ * Real.exp y - _ < 2
    constructor <;> nlinarith [congrArg (fun z : ℝ => z * Real.exp y) eq]
  have bounds : ∀ k : ℕ, (k:ℝ)+1 ≤ Real.exp (harmonicReal k) ∧
      Real.exp (harmonicReal k) ≤ 2*k+1 := by
    intro k
    induction k with
    | zero => simp [harmonicReal]
    | succ k ih =>
      have g := advance k ih.1 ih.2
      push_cast
      constructor <;> linarith [ih.1, ih.2, g.1, g.2]
  exact ⟨(bounds m).1, (bounds m).2, advance m (bounds m).1 (bounds m).2⟩

theorem floor_gap (m : ℕ) :
    ⌊Real.exp (harmonicReal (m+1))⌋ = ⌊Real.exp (harmonicReal m)⌋+1 ∨
    ⌊Real.exp (harmonicReal (m+1))⌋ = ⌊Real.exp (harmonicReal m)⌋+2 := by
  obtain ⟨_, _, hlo, hhi⟩ := bounds_and_gap m
  have h := Int.floor_le (Real.exp (harmonicReal m))
  have h' := Int.lt_floor_add_one (Real.exp (harmonicReal m))
  have l : ⌊Real.exp (harmonicReal m)⌋+1 ≤ ⌊Real.exp (harmonicReal (m+1))⌋ := by
    apply Int.le_floor.mpr
    push_cast
    linarith
  have u : ⌊Real.exp (harmonicReal (m+1))⌋ < ⌊Real.exp (harmonicReal m)⌋+3 := by
    apply Int.floor_lt.mpr
    push_cast
    linarith
  omega


private noncomputable def D (k : ℕ) : ℝ := 2*(k:ℝ)+1-Real.exp (harmonicReal k)
private noncomputable def Fval (n : ℕ) : ℝ :=
  (n:ℝ)/(2-Real.exp eulerGamma) - 1/2 + Real.exp eulerGamma/(24*n)

private theorem cross (expansion : H1) (separation : H2) (n : ℕ) (hn : 1 ≤ n) :
    let m := ⌊Fval n⌋₊
    1 ≤ m ∧ 0 ≤ Fval n ∧ D m < n ∧ (n:ℝ) < D (m+1) := by
  let c := Real.exp eulerGamma
  let b := 2-c
  let x := (n:ℝ)/b
  let F := x - 1/2 + c/(24*n)
  let m := ⌊F⌋₊
  obtain ⟨hc, hc', hE⟩ := expansion
  change 16/9 < c at hc
  change c < 9/5 at hc'
  have bn : 0 < b := by dsimp [b]; linarith
  have nn : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have npos : (0:ℝ) < n := by linarith
  have nx : 9/2*(n:ℝ) ≤ x := by
    apply (le_div_iff₀ bn).mpr
    dsimp [b]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc.le) npos.le]
  have hcor : 0 < c/(24*n) ∧ c/(24*n) < 1/2 := by
    constructor
    · exact div_pos (by linarith) (by positivity)
    · apply (div_lt_iff₀ (by positivity)).mpr
      linarith
  have hF : 4*(n:ℝ) ≤ F := by dsimp [F]; linarith
  have hm4 : 4*n ≤ m := Nat.le_floor (by exact_mod_cast hF)
  have hm := Nat.floor_le (show 0 ≤ F by linarith)
  have hm' := Nat.lt_floor_add_one F
  change (m:ℝ) ≤ F at hm
  change F < (m:ℝ)+1 at hm'
  have bx : b*x = n := by dsimp [x]; field_simp
  have boundary (k : ℕ) (hk : m ≤ k) (hk' : k ≤ m+1) :
      |(2*(k:ℝ)+1-Real.exp (harmonicReal k)-n) - b*((k:ℝ)-F)| < b/(8*(n:ℝ)^2) := by
    have hkn : 4*(n:ℝ) ≤ k := by exact_mod_cast hm4.trans hk
    have hklo : (m:ℝ) ≤ k := by exact_mod_cast hk
    have hkhi : (k:ℝ) ≤ m+1 := by exact_mod_cast hk'
    have he := hE k (by omega)
    change |Real.exp (harmonicReal k) - c*((k:ℝ)+1/2+1/(24*((k:ℝ)+1/2)))| ≤ _ at he
    have he' := approx hc hc' (show b = 2-c from rfl) nn
      (t := (k:ℝ)+1/2) (E := Real.exp (harmonicReal k)) (by linarith)
      (by change |(k:ℝ)+1/2-x| ≤ 2; rw [abs_le]; dsimp [F] at hm hm'; constructor <;> linarith)
      (he.trans (by apply one_div_le_one_div_of_le (by positivity); nlinarith [sq_nonneg ((k:ℝ)-4*n), mul_nonneg (sub_nonneg.mpr hkn) npos.le]))
    rw [← abs_neg]
    convert he' using 2
    dsimp [F]
    have : b+c=2 := by dsimp [b]; ring
    linear_combination (norm := ring_nf) ((k:ℝ)+1/2)*this - bx
  have dist (k : ℕ) :
      1/(8*(n:ℝ)^2) < |F-(k:ℝ)| := by
    have h := separation n hn (k:ℤ)
    change 1/8 < |(n:ℝ)^2 * (F - ((k:ℤ):ℝ))| at h
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)] at h
    push_cast at h
    apply (div_lt_iff₀ (by positivity)).mpr
    linarith
  have d0 := dist m
  rw [abs_of_nonneg (sub_nonneg.mpr hm)] at d0
  have d1 := dist (m+1)
  push_cast at d1
  rw [abs_of_neg (by linarith)] at d1
  have l := (abs_lt.mp (boundary m le_rfl (by omega))).2
  have u := (abs_lt.mp (boundary (m+1) (by omega) le_rfl)).1
  push_cast at u
  have hl := mul_lt_mul_of_pos_left d0 bn
  have hu := mul_lt_mul_of_pos_left d1 bn
  have idiv : b*(1/(8*(n:ℝ)^2)) = b/(8*(n:ℝ)^2) := by ring
  rw [idiv] at hl hu
  change 1 ≤ m ∧ 0 ≤ F ∧ 2*(m:ℝ)+1-Real.exp (harmonicReal m) < n ∧
    (n:ℝ) < 2*((m+1:ℕ):ℝ)+1-Real.exp (harmonicReal (m+1))
  push_cast
  exact ⟨by omega, by linarith, by linarith, by linarith⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a004081.main := by
  intro expansion separation
  have inc : StrictMono D := by
    apply strictMono_nat_of_lt_succ
    intro k
    have h := (bounds_and_gap k).2.2.2
    simp only [D, Nat.cast_add, Nat.cast_one]
    linarith
  have counts : EndpointFacts := by
    intro k hk
    refine ⟨?_, floor_gap k⟩
    apply lt_of_le_of_ne (Int.floor_le _)
    intro he
    let z : ℤ := 2*k+1-⌊Real.exp (harmonicReal k)⌋
    have hz : (z:ℝ) = D k := by
      dsimp [z,D]
      push_cast
      rw [he]
    have pos := inc (show 0 < k by omega)
    have hz0 : D 0 = 0 := by norm_num [D,harmonicReal]
    have zp : 0 < z := by exact_mod_cast (show (0:ℝ) < z by linarith)
    have natcast : (z.toNat:ℝ) = D k := by
      rw [← hz]
      exact_mod_cast Int.toNat_of_nonneg zp.le
    obtain ⟨_, _, lo, hi⟩ := cross expansion separation z.toNat (by omega)
    rw [natcast] at lo hi
    have hlow := inc.lt_iff_lt.mp lo
    have hhigh := inc.lt_iff_lt.mp hi
    omega
  intro n hn
  obtain ⟨hm, hF, lo, hi⟩ := cross expansion separation n hn
  let m := ⌊Fval n⌋₊
  change D m < n at lo
  change (n:ℝ) < D (m+1) at hi
  simp only [D, Nat.cast_add, Nat.cast_one] at lo hi
  have result := rank_at counts hn (m := m) hm (by linarith) (by linarith)
  change (a n : ℤ) = ⌊Fval n⌋
  rw [result]
  exact Int.natCast_floor_eq_floor hF

end OMA.R_oeis_a004081_R1
