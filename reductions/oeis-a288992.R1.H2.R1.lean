import OMAReductions.R_oeis_a288992_R1

/-!
# Parity discrepancy for the A288991 pair substitution

An aligned input of length 2m containing c ones has output length 4m−c.
If o ones occupy the first member of each aligned pair, its output has
m−o ones. H1 states these exact finite-prefix identities. H2 asks whether
the difference in one counts between the two parities is sublinear.
Together they give the sharper limit (1 + √17)/4 for Kimberling's A288992.
-/

open Filter
open scoped Topology BigOperators
namespace OMA.R_oeis_a288992_R1_H2_R1
open OMA.S_oeis_a288992

/-- Both substitution identities on every complete aligned input prefix. -/
def H1 : Prop :=
  let C := fun n => Nat.count (fun i => A288991 (i+1) ≠ 0) n
  let O := fun m => Nat.count (fun i => A288991 (2*i+1) ≠ 0) m
  ∀ m : ℕ, ∃ l : ℕ, l+C (2*m)=4*m ∧ C l+O m=m

/-- Among the first 2m positions, the excess of ones at odd positions over
half the total number of ones is sublinear in m. -/
def H2 : Prop :=
  let C := fun n => Nat.count (fun i => A288991 (i+1) ≠ 0) n
  let O := fun m => Nat.count (fun i => A288991 (2*i+1) ≠ 0) m
  Tendsto (fun m : ℕ => ((O m:ℝ) - (C (2*m):ℝ)/2)/m) atTop (𝓝 0)

/-- Every index is within bounded distance of the endpoint of a shorter substituted
prefix. This abstract error estimate propagates sublinear forcing to every index. -/
theorem contract_prefix (E D : ℕ → ℝ) (K : ℝ) (hK : 0 ≤ K) (h0 : E 0 = 0)
    (rec : ∀ n : ℕ, 0 < n → ∃ j < n, |E n| ≤ |E j|/2 + |D j| + K)
    (small : ∀ ε : ℝ, 0 < ε → ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, |D j| ≤ ε*(j:ℝ) + B) :
    Tendsto (fun n : ℕ => E n / n) atTop (𝓝 0) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨B, hB, forcing⟩ := small (ε/4) (by positivity)
  let M := 2*(B+K)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have bound (n : ℕ) : |E n| ≤ ε/2*(n:ℝ)+M := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n.eq_zero_or_pos with rfl | hn
      · simpa [h0] using hM
      obtain ⟨j,hj,hr⟩ := rec n hn
      have middle := ih j hj
      have force := forcing j
      have hj' : (j:ℝ) ≤ n := by exact_mod_cast hj.le
      dsimp [M] at middle ⊢
      nlinarith [mul_nonneg hε.le (sub_nonneg.mpr hj')]
  obtain ⟨N,hN⟩ := exists_nat_gt (2*M/ε)
  refine ⟨N+1, fun n hn => ?_⟩
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have c : (N:ℝ)<n := by exact_mod_cast (show N<n by omega)
  have smallM : 2*M < (n:ℝ)*ε := (div_lt_iff₀ hε).mp (hN.trans c)
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos npos, div_lt_iff₀ npos]
  linarith [bound n]

lemma forcing_of_limit (g : ℕ → ℝ)
    (lim : Tendsto (fun m : ℕ => g m / m) atTop (𝓝 0)) (ε : ℝ) (hε : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ j : ℕ, |g j| ≤ ε*(j:ℝ) + B := by
  obtain ⟨N,hN⟩ := Metric.tendsto_atTop.mp lim ε hε
  let B := ∑ k ∈ Finset.range (N+1), |g k|
  have hB : 0 ≤ B := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  refine ⟨B,hB,fun j => ?_⟩
  by_cases hj : j ≤ N
  · have ix : j ∈ Finset.range (N+1) := Finset.mem_range.mpr (by omega)
    have small : |g j| ≤ B := Finset.single_le_sum (f:=fun t => |g t|) (fun _ _ => abs_nonneg _) ix
    linarith [mul_nonneg hε.le (Nat.cast_nonneg (α:=ℝ) j)]
  · have hj' : (0:ℝ)<j := by exact_mod_cast (show 0<j by omega)
    have c := hN j (by omega)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hj', div_lt_iff₀ hj'] at c
    linarith


lemma density_core (C O L : ℕ → ℕ) (h0 : C 0 = 0)
    (recurrence : ∀ m : ℕ, L m+C (2*m)=4*m ∧ C (L m)+O m=m ∧ 2*m≤L m)
    (endpoint : ∀ n : ℕ, 0<n → ∃ m, 2*m<n ∧ L m≤n ∧ n≤L m+3)
    (C_lipschitz : ∀ {i j : ℕ}, i≤j → C i≤C j ∧ C j+i≤C i+j)
    (lim : Tendsto (fun m : ℕ => ((O m:ℝ) - (C (2*m):ℝ)/2)/m) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => (C n : ℝ)/n) atTop (𝓝 ((5-Real.sqrt 17)/4)) := by
  let spread := fun m : ℕ => (O m:ℝ) - (C (2*m):ℝ)/2
  let p := (5-Real.sqrt 17)/4
  let E := fun n : ℕ => (C n:ℝ)-p*n
  have sq := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have ns := Real.sqrt_nonneg (17:ℝ)
  have hp0 : 0 ≤ p := by dsimp [p]; nlinarith
  have hp1 : p ≤ 1/2 := by dsimp [p]; nlinarith
  have char : 2*p^2-5*p+1=0 := by dsimp [p]; nlinarith
  have gap (m : ℕ) : E (L m)=(p-1/2)*E (2*m)-spread m := by
    obtain ⟨hl,hc,_⟩ := recurrence m
    have hlen : (L m:ℝ)+(C (2*m):ℝ)=4*(m:ℝ) := by exact_mod_cast hl
    have hcnt : (C (L m):ℝ)+(O m:ℝ)=(m:ℝ) := by exact_mod_cast hc
    dsimp [E,spread]
    push_cast
    nlinarith [congrArg (fun x : ℝ => x*(m:ℝ)) char,
      congrArg (fun x : ℝ => p*x) hlen]
  have hlim : Tendsto (fun n : ℕ => E n/n) atTop (𝓝 0) := by
    apply contract_prefix E (fun j => spread (j/2)) 3 (by norm_num) (by simp [E,h0])
    · intro n hn
      obtain ⟨m,hshort,hm,ht⟩ := endpoint n hn
      refine ⟨2*m,by omega,?_⟩
      have cc := C_lipschitz hm
      have ca : (C (L m) : ℝ) ≤ C n := by exact_mod_cast cc.1
      have cb : (C n : ℝ) + (L m:ℝ) ≤ C (L m) + (n:ℝ) := by exact_mod_cast cc.2
      have la : (L m:ℝ) ≤ n := by exact_mod_cast hm
      have lb : (n:ℝ) ≤ L m+3 := by exact_mod_cast ht
      have small : |E n-E (L m)|≤3 := by
        apply abs_le.mpr
        dsimp [E]
        constructor <;> nlinarith [mul_nonneg hp0 (sub_nonneg.mpr la),
          mul_nonneg (show 0≤1-p by linarith) (sub_nonneg.mpr la)]
      have coeff : |p-1/2| ≤ 1/2 := by rw [abs_of_nonpos (by linarith)]; linarith
      have decomp := abs_add_le (E n-E (L m)) (E (L m))
      rw [sub_add_cancel] at decomp
      have gb := abs_sub ((p-1/2)*E (2*m)) (spread m)
      rw [abs_mul] at gb
      rw [gap m] at small decomp
      simp only [Nat.mul_div_cancel_left _ (by omega : 0<2)]
      nlinarith [mul_le_mul_of_nonneg_right coeff (abs_nonneg (E (2*m)))]
    · intro ε hε
      obtain ⟨B,hB,h⟩ := forcing_of_limit spread lim ε hε
      refine ⟨B,hB,fun j => (h _).trans ?_⟩
      have hj : ((j/2:ℕ):ℝ)≤j := by exact_mod_cast Nat.div_le_self j 2
      exact add_le_add_left (mul_le_mul_of_nonneg_left hj hε.le) _
  have final := hlim.add (tendsto_const_nhds (x:=p))
  rw [zero_add] at final
  apply (final.congr' ?_)
  filter_upwards [eventually_ge_atTop 1] with n hn
  have ne : (n:ℝ)≠0 := by exact_mod_cast (show n≠0 by omega)
  dsimp [E]
  field_simp
  ring


theorem exact_limit (counts : H1) (balance : H2) :
    Tendsto (fun n : ℕ => (a n : ℝ)/n) atTop (𝓝 ((1+Real.sqrt 17)/4)) := by
  let first := fun (i : ℕ) => A288991 (i+1) ≠ 0
  let C := Nat.count first
  let O := Nat.count (fun i => A288991 (2*i+1) ≠ 0)
  let Z := fun (k : ℕ) => 1≤k ∧ A288991 k=0
  let L := fun m => 4*m-C (2*m)
  have C_lipschitz {i j : ℕ} (h : i≤j) : C i ≤ C j ∧ C j+i≤C i+j := by
    induction j,h using Nat.le_induction with
    | base => simp
    | succ j _ ih => dsimp [C] at ih ⊢; rw [Nat.count_succ]; split_ifs <;> omega
  have h0 : C 0=0 := rfl
  have recurrence (m : ℕ) : L m+C (2*m)=4*m ∧ C (L m)+O m=m ∧ 2*m≤L m := by
    obtain ⟨l,hl,hc⟩ := counts m
    change l+C (2*m) = _ at hl
    change C l+O m=m at hc
    have len : L m=l := by dsimp [L]; omega
    rw [len]
    have ub := Nat.count_le first (n:=2*m)
    change C (2*m) ≤ 2*m at ub
    omega
  have spacing (m : ℕ) : L m+2 ≤ L (m+1) ∧ L (m+1) ≤ L m+4 := by
    have left := (recurrence m).1
    have right := (recurrence (m+1)).1
    have middle := C_lipschitz (i:=2*m) (j:=2*(m+1)) (by omega)
    omega
  have initial : L 0=0 := by simp [L]
  have strict (m : ℕ) (hm : 0 < m) : 2*m<L m := by
    have Afirst : A288991 1 = 0 := by decide
    have firstcount : C 1 = 0 := by simp [C,first,Nat.count_succ,Afirst]
    have h := C_lipschitz (i:=1) (j:=2*m) (by omega)
    have row := (recurrence m).1
    omega
  have pick (n : ℕ) : ∃ m, L m ≤ n ∧ n < L (m+1) := by
    induction n with
    | zero => exact ⟨0,initial.le,by have := (spacing 0).1; omega⟩
    | succ n ih =>
      obtain ⟨m,hm,hu⟩ := ih
      by_cases z : n+1 < L (m+1)
      · exact ⟨m,by omega,z⟩
      · exact ⟨m+1,by omega, by have := (spacing (m+1)).1; omega⟩
  have endpoint (n : ℕ) (hn : 0<n) : ∃ m, 2*m<n ∧ L m≤n ∧ n≤L m+3 := by
    obtain ⟨m,hm,hfirst⟩ := pick n
    exact ⟨m,by rcases m.eq_zero_or_pos with rfl|hp; omega; have := strict m hp; omega,
      hm,by have := (spacing m).2; omega⟩
  have density := density_core C O L h0 recurrence endpoint (fun h => C_lipschitz h) balance
  have counted (n : ℕ) : C n+Nat.count Z (n+1)=n := by
    induction n with
    | zero => decide
    | succ n ih =>
      change Nat.count first (n+1) + Nat.count Z (n+1+1) = n+1
      rw [Nat.count_succ,Nat.count_succ Z]
      change C n + _ + _ = n+1
      by_cases hz : A288991 (n+1)=0
      · have hh : Z (n+1) := ⟨by omega,hz⟩
        have h' : ¬first n := by simpa [first] using hz
        rw [if_neg h',if_pos hh]; omega
      · have hh : ¬Z (n+1) := fun q => hz q.2
        have h' : first n := hz
        rw [if_pos h',if_neg hh]; omega
  have infinitely : (Set.ofPred Z).Infinite := by
    intro h
    let m := h.toFinset.card+1
    have bound := Nat.count_le_card h (L m+1)
    have xx := counted (L m)
    have yy := recurrence m
    dsimp [m] at *
    omega
  let p := (5-Real.sqrt 17)/4
  have id (n : ℕ) (hn : 1 ≤ n) : C (a n) + n = a n := by
    have h := counted (a n)
    have hc : Nat.count Z (a n+1) = n-1+1 := Nat.count_nth_succ_of_infinite infinitely (n-1)
    omega
  have inc : Tendsto a atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro b
    refine ⟨b+1,fun n hn => ?_⟩
    have := id n (by omega); omega
  have q := density.comp inc
  have denom : 1-p ≠ 0 := by
    dsimp [p]; nlinarith [Real.sq_sqrt (show (0:ℝ)≤17 by norm_num),Real.sqrt_nonneg (17:ℝ)]
  have hlim : Tendsto (fun n : ℕ => (1-(C (a n):ℝ)/(a n:ℝ))⁻¹) atTop (𝓝 (1-p)⁻¹) :=
    ((tendsto_const_nhds (x:=1)).sub q).inv₀ denom
  have heq : (1-p)⁻¹ = (1+Real.sqrt 17)/4 := by
    rw [inv_eq_one_div,div_eq_iff denom]
    dsimp [p]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]
  rw [← heq]
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have count : (C (a n):ℝ)+n=a n := by exact_mod_cast id n hn
  have npos : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  have apos : (0:ℝ)<a n := by have := id n hn; exact_mod_cast (show 0<a n by omega)
  have rat : 1-(C (a n):ℝ)/(a n:ℝ) = (n:ℝ)/(a n:ℝ) := by
    field_simp
    linarith
  rw [rat, inv_div]


theorem main : H1 → H2 → OMA.R_oeis_a288992_R1.H2 := by
  intro counts balance
  refine ⟨(1+Real.sqrt 17)/4, ?_, ?_, exact_limit counts balance⟩
  all_goals nlinarith [Real.sq_sqrt (show (0:ℝ)≤17 by norm_num),Real.sqrt_nonneg (17:ℝ)]

end OMA.R_oeis_a288992_R1_H2_R1
