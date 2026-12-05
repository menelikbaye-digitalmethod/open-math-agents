import OMAStatements.S_mse_2689843

/-! An integer run criterion for Graham's specific orbit, starting at 2.
An unreduced integer pair evolves by (a,b) ↦ (a²-b²,ab). Nonzero denominators
are essential: the polynomial map itself admits spurious points at infinity.
Away from zero the squared real coordinate falls by at most two in one step,
and it falls by at least one whenever the squared numerator exceeds the
squared denominator. Thus the remaining purely integer run condition is
equivalent to unboundedness. The separate denominator condition is proved
here by parity. Source: https://math.stackexchange.com/questions/2689843. -/

namespace OMA.R_mse_2689843_R1
open OMA.S_mse_2689843

def H1 : Prop :=
  let T := fun q : ℤ × ℤ => (q.1^2-q.2^2,q.1*q.2)
  ∀ n : ℕ, (T^[n] (2,1)).2 ≠ 0

def H2 : Prop :=
  let T := fun q : ℤ × ℤ => (q.1^2-q.2^2,q.1*q.2)
  ∀ L : ℕ, ∃ n : ℕ, ∀ j < L, (T^[n+j] (2,1)).2^2 < (T^[n+j] (2,1)).1^2

theorem denominators_nonzero : H1 := by
  let T := fun q : ℤ × ℤ => (q.1^2-q.2^2,q.1*q.2)
  have inv (n : ℕ) : let q := T^[n] (2,1)
      q.1 ≠ 0 ∧ q.2 ≠ 0 ∧ ((Even q.1 ∧ Odd q.2) ∨ (Odd q.1 ∧ Even q.2)) := by
    induction n with
    | zero =>
      change (2:ℤ)≠0 ∧ (1:ℤ)≠0 ∧ ((Even (2:ℤ) ∧ Odd (1:ℤ)) ∨ _)
      exact ⟨by decide,by decide,Or.inl ⟨by decide,by decide⟩⟩
    | succ n ih =>
      let q := T^[n] (2,1)
      obtain ⟨ha,hb,hpar⟩ := ih
      have hodd : Odd (q.1^2-q.2^2) := by
        rcases hpar with ⟨ae,bo⟩|⟨ao,be⟩
        · exact (ae.pow_of_ne_zero (by decide : (2:ℕ)≠0)).sub_odd bo.pow
        · exact ao.pow.sub_even (be.pow_of_ne_zero (by decide : (2:ℕ)≠0))
      have heven : Even (q.1*q.2) := by
        rcases hpar with ⟨ae,_⟩|⟨_,be⟩
        · exact ae.mul_right _
        · exact be.mul_left _
      rw [Function.iterate_succ_apply']
      have hnum : q.1^2-q.2^2 ≠ 0 := fun h => Int.not_odd_zero (h ▸ hodd)
      exact ⟨hnum,mul_ne_zero ha hb,Or.inr ⟨hodd,heven⟩⟩
  exact fun n => (inv n).2.1

private theorem run_real_iff (h1 : H1) :
    H2 ↔ ∀ L : ℕ, ∃ n : ℕ, ∀ j < L, 1 < (x (n+j))^2 := by
  let T := fun q : ℤ × ℤ => (q.1^2-q.2^2,q.1*q.2)
  change (∀ n : ℕ, (T^[n] (2,1)).2 ≠ 0) at h1
  have shadow (n : ℕ) : x n=((T^[n] (2,1)).1 : ℝ)/(T^[n] (2,1)).2 := by
    induction n with
    | zero => norm_num [x]
    | succ n ih =>
      let q := T^[n] (2,1)
      have hb : (q.2 : ℝ)≠0 := by exact_mod_cast h1 n
      have hab := h1 (n+1)
      rw [Function.iterate_succ_apply'] at hab
      have han : q.1≠0 := left_ne_zero_of_mul hab
      have ha : (q.1 : ℝ)≠0 := by exact_mod_cast han
      rw [x,ih,Function.iterate_succ_apply']
      change (q.1:ℝ)/q.2 - 1/((q.1:ℝ)/q.2) = ((q.1^2-q.2^2:ℤ):ℝ)/((q.1*q.2:ℤ):ℝ)
      push_cast
      field_simp
  have transfer (n : ℕ) :
      (T^[n] (2,1)).2^2 < (T^[n] (2,1)).1^2 ↔ 1 < (x n)^2 := by
    let q := T^[n] (2,1)
    have hb : (q.2 : ℝ)≠0 := by exact_mod_cast h1 n
    rw [shadow,div_pow,lt_div_iff₀ (sq_pos_of_ne_zero hb),one_mul]
    exact_mod_cast Iff.rfl
  change (∀ L : ℕ, ∃ n : ℕ, ∀ j < L, (T^[n+j] (2,1)).2^2 < (T^[n+j] (2,1)).1^2) ↔ _
  simp_rw [transfer]

private theorem oneStep (u : ℝ) (hu : u≠0) :
    (u-1/u)^2 = u^2-2+1/u^2 := by field_simp; ring

private theorem slowFall (n j : ℕ) : (x n)^2-2*j ≤ (x (n+j))^2 := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hs : (x (n+j))^2-2 ≤ (x (n+j+1))^2 := by
      rw [x]
      by_cases hz : x (n+j)=0
      · simp [hz]
      · rw [oneStep _ hz]
        linarith [one_div_nonneg.mpr (sq_nonneg (x (n+j)))]
    push_cast
    rw [← Nat.add_assoc]
    linarith

private theorem runs_iff :
    (∀ B : ℝ, ∃ n : ℕ, B < |x n|) ↔ ∀ L : ℕ, ∃ n : ℕ, ∀ j < L, 1 < (x (n+j))^2 := by
  constructor
  · intro hu L
    obtain ⟨n,hn⟩ := hu (2*L+2)
    refine ⟨n,fun j hj => ?_⟩
    have hj' : (j : ℝ)<L := by exact_mod_cast hj
    have hlarge : (2*(L:ℝ)+2)^2 < (x n)^2 := by
      rw [← sq_abs (x n)]
      exact (sq_lt_sq₀ (by positivity) (abs_nonneg _)).2 hn
    nlinarith [slowFall n j, sq_nonneg (L:ℝ)]
  · intro hr B
    obtain ⟨L,hL⟩ := exists_nat_gt (B^2)
    obtain ⟨n,hn⟩ := hr L
    have drop (k : ℕ) (hk : k≤L) : (x (n+k))^2+k ≤ (x n)^2 := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k<L := by omega
        have hprev := ih (by omega)
        have hs := hn k hk'
        have hz : x (n+k)≠0 := by intro h; rw [h] at hs; norm_num at hs
        have hinv : 1/(x (n+k))^2 ≤ 1 := (div_le_iff₀ (sq_pos_of_ne_zero hz)).2 (by linarith)
        rw [show n+(k+1)=n+k+1 by omega,x,oneStep _ hz]
        push_cast
        linarith
    have hs : B^2 < (x n)^2 := by nlinarith [drop L le_rfl,sq_nonneg (x (n+L))]
    exact ⟨n,(le_abs_self B).trans_lt (sq_lt_sq.mp hs)⟩

theorem unbounded_iff_runs : (∀ B : ℝ, ∃ n : ℕ, B < |x n|) ↔ H2 :=
  runs_iff.trans (run_real_iff denominators_nonzero).symm

theorem main : H1 → H2 → type_of% @OMA.S_mse_2689843.main := by
  intro h1 h2
  exact runs_iff.mpr ((run_real_iff h1).mp h2)

end OMA.R_mse_2689843_R1
