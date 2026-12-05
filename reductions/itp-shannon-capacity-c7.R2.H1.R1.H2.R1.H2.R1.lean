import OMAReductions.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1

-- Credit: @Acelogic
namespace OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1
open Finset SimpleGraph OMA.S_itp_shannon_capacity_c7 Classical
open scoped BigOperators Topology

/-- A balanced seed can be amplified into a frozen core of any prescribed minimum far distance, with an explicit tilted packing cost. -/
def H1 : Prop :=
  ∀ m l n h k : ℕ, n = h*m → 20000 ∣ n → 3 ∣ n → 20000 ≤ n →
    ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ C : Finset (Fin m → Fin 7),
    (strongPow (cycleGraph 7) m).IsIndepSet (C : Set _) →
    (∀ x ∈ C, ∀ s, (univ.filter (fun i => x i=s)).card=l) →
    ∃ D : Finset (Fin n → Fin 7), let dist := fun (x y : Fin n → Fin 7) =>
      (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
      (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) ∧
      (∀ x ∈ D, ∀ s, (univ.filter (fun i => x i=s)).card=h*l) ∧
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → k ≤ dist x y) ∧
      (∀ x ∈ D, ∀ i j : Fin n, ∀ t : Option (Fin n → Bool),
        (if t.isSome then 2^(n/20000) else 2^(n/2000)) <
          (D.filter (fun y => x i=y i ∧ x j=y j ∧
            match t with
            | none => dist x y ≤ n/200
            | some p => (∀ z, let f : Fin 7 := if p z then 2 else 3
                              x z-y z ≠ f ∧ x z-y z ≠ -f) ∧ dist x y ≤ n/3)).card) ∧
      (C.card:ℝ)^h ≤ (t⁻¹)^k*(1+C.card*t)^h*(D.card + 98*(n:ℝ)^2*(3317/1000:ℝ)^n)

/-- Bound only the cores separated in at least n/(1+floor(log2 n)) coordinates with every ordinary and prescribed row populated in every frozen two-coordinate fiber. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ b < lovaszThetaOddCycle 7 ∧
    ∀ J : ℕ, ∃ j ≥ J, ∀ D : Finset (Fin (7*j.factorial) → Fin 7),
      let n := 7*j.factorial
      let dist := fun (x y : Fin n → Fin 7) =>
      (univ.filter (fun i => x i≠y i ∧ ¬(cycleGraph 7).Adj (x i) (y i))).card
      (strongPow (cycleGraph 7) n).IsIndepSet (D : Set _) →
      (∀ x ∈ D, ∀ s, (univ.filter (fun i => x i=s)).card=j.factorial) →
      (∀ x ∈ D, ∑ i, x i = 0) →
      (∀ x ∈ D, ∀ y ∈ D, x ≠ y → (n/(Nat.log2 n+1)) ≤ dist x y) →
      (∀ x ∈ D, ∀ i j : Fin n, ∀ t : Option (Fin n → Bool),
        (if t.isSome then 2^(n/20000) else 2^(n/2000)) <
          (D.filter (fun y => x i=y i ∧ x j=y j ∧
            match t with
            | none => dist x y ≤ n/200
            | some p => (∀ z, let f : Fin 7 := if p z then 2 else 3
                              x z-y z ≠ f ∧ x z-y z ≠ -f) ∧ dist x y ≤ n/3)).card) →
      (D.card:ℝ) ≤ b^n

lemma trial_below_theta : (3317/1000 : ℝ) < lovaszThetaOddCycle 7 := by
  let x := Real.pi / 7
  let c := Real.cos x
  have cp : 0<c := Real.cos_pos_of_mem_Ioo ⟨by dsimp [x]; linarith [Real.pi_pos],
    by dsimp [x]; linarith [Real.pi_pos]⟩
  have triple : Real.cos (3*x) = -Real.cos (2*(2*x)) := by
    rw [show 3*x=Real.pi-2*(2*x) by dsimp [x]; ring, Real.cos_pi_sub]
  rw [Real.cos_three_mul, Real.cos_two_mul, Real.cos_two_mul] at triple
  have product : (c+1)*(8*c^3-4*c^2-4*c+1)=0 := by dsimp [c]; linear_combination triple
  have cubic := (mul_eq_zero.mp product).resolve_left (by linarith)
  have lower := Real.cos_le_cos_of_nonneg_of_le_pi (x:=x) (y:=Real.pi/6)
    (by dsimp [x]; positivity) (by linarith [Real.pi_pos]) (by dsimp [x]; linarith [Real.pi_pos])
  rw [Real.cos_pi_div_six] at lower
  change Real.sqrt 3/2 ≤ c at lower
  have lo : 4/5 ≤ c := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3), Real.sqrt_nonneg 3]
  have bound : (9009/10000 : ℝ) < c := by
    by_contra! bad
    have coeff : 0 ≤ 8*(c^2+c*(9009/10000)+(9009/10000)^2)-4*(c+9009/10000)-4 := by
      nlinarith only [sq_nonneg (c-4/5),lo]
    nlinarith only [mul_nonneg (sub_nonneg.mpr bad) coeff,cubic]
  change 3317/1000 < 7*c/(1+c)
  rw [lt_div_iff₀ (by linarith)]; linarith

lemma absorb_log_distance {p e d : ℝ}
    (hp : 0≤p) (he : 0<e) (ed : e<d) :
    ∃ N : ℕ, ∀ n≥N, p^(n/(Nat.log2 n+1))*e^n ≤ d^n := by
  let r := d/e
  have hr : 1<r := (one_lt_div he).mpr ed
  obtain ⟨c,hc⟩ := pow_unbounded_of_one_lt p hr
  let N := 2^c
  have hn (n : ℕ) (h : N≤n) : c*(n/(Nat.log2 n+1))≤n := by
    have np : n≠0 := Nat.ne_of_gt ((Nat.pow_pos (by decide : 0<2)).trans_le h)
    have lc : c≤Nat.log2 n := (Nat.le_log2 np).mpr h
    exact (Nat.mul_le_mul_right _ (Nat.le_succ_of_le lc)).trans (Nat.mul_div_le n _)
  refine ⟨N,fun n h => ?_⟩
  have bd : p^(n/(Nat.log2 n+1)) ≤ r^n := calc
    _ ≤ (r^c)^(n/(Nat.log2 n+1)) := pow_le_pow_left₀ hp hc.le _
    _ = r^(c*(n/(Nat.log2 n+1))) := (pow_mul ..).symm
    _ ≤ r^n := pow_le_pow_right₀ hr.le (hn n h)
  dsimp [r] at bd
  rw [div_pow] at bd
  exact (le_div_iff₀ (pow_pos he _)).mp bd

lemma absorb_poly {a e : ℝ} (ha : 0<a) (ae : a<e) :
    ∃ N : ℕ, ∀ n≥N, (1+98*(n:ℝ)^2)*a^n ≤ e^n := by
  let r := e/a
  have hr : 1<r := (one_lt_div ha).mpr ae
  obtain ⟨N,late⟩ := Filter.eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 hr).eventually
      (gt_mem_nhds (by norm_num : (0:ℝ)<1/99)))
  refine ⟨max 1 N,fun n hn => ?_⟩
  have h := late n ((le_max_right _ _).trans hn)
  change (n:ℝ)^2/r^n < 1/99 at h
  have hi := (div_lt_div_iff₀ (pow_pos (lt_trans zero_lt_one hr) _) (by norm_num : 0<(99:ℝ))).mp h
  have one : (1:ℝ) ≤ n := by exact_mod_cast (le_max_left _ _).trans hn
  have small : 1+98*(n:ℝ)^2 ≤ r^n := by nlinarith [sq_nonneg ((n:ℝ)-1)]
  dsimp [r] at small
  rw [div_pow] at small
  exact (le_div_iff₀ (pow_pos ha _)).mp small

theorem main : H1 → H2 → OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1.H2 := by
  rintro amplify ⟨b,bp,bt,H⟩
  let a := max b (3317/1000 : ℝ)
  let e := (a+lovaszThetaOddCycle 7)/2
  let d := (e+lovaszThetaOddCycle 7)/2
  have ap : 0<a := bp.trans_le (le_max_left _ _)
  have at' : a<lovaszThetaOddCycle 7 := max_lt bt trial_below_theta
  have ae : a<e := by dsimp [e]; linarith
  have et : e<lovaszThetaOddCycle 7 := by dsimp [e]; linarith
  have ed : e<d := by dsimp [d]; linarith
  have dt : d<lovaszThetaOddCycle 7 := by dsimp [d]; linarith
  have dp := ap.trans (ae.trans ed)
  refine ⟨d,dp,dt,fun J => ⟨J,le_rfl,?_⟩⟩
  intro C ind bal _ _ _
  let m := 7*J.factorial
  let M := (C.card:ℝ)
  by_contra! bad
  change d^m < M at bad
  have dm := pow_pos dp m
  have mp := dm.trans bad
  let t := min 1 ((M-d^m)/(2*M*d^m))
  have ht : 0<t := lt_min zero_lt_one (div_pos (sub_pos.mpr bad) (by positivity))
  have ht1 : t≤1 := min_le_left .. 
  have tc : t*(2*M*d^m)≤M-d^m := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
  have strict : (1+M*t)*d^m < M := by nlinarith
  obtain ⟨N0,late0⟩ := absorb_poly ap ae
  obtain ⟨N1,late1⟩ := absorb_log_distance (inv_pos.mpr ht).le (ap.trans ae) ed
  let cutoff := max J.factorial (max 20000 (max N0 N1))
  obtain ⟨j,hj,use⟩ := H cutoff
  have j0 := (le_max_left J.factorial _).trans hj
  have j1 := (le_max_right J.factorial _).trans hj
  have big := (le_max_left 20000 _).trans j1
  have large := (le_max_right 20000 _).trans j1
  obtain ⟨h,hh⟩ := Nat.dvd_factorial (Nat.factorial_pos J) j0
  have hp : h≠0 := by intro zero; simp [zero,Nat.factorial_ne_zero] at hh
  let n := 7*j.factorial
  have len : n=h*m := by dsimp [n,m]; rw [hh]; ring
  have jn : j≤n := by have := Nat.self_le_factorial j; dsimp [n]; omega
  have dv (c : ℕ) (cp : 0<c) (cj : c≤j) : c∣n :=
    dvd_mul_of_dvd_right (Nat.dvd_factorial cp cj) 7
  obtain ⟨D,di,dbal,sep,rows,size⟩ := amplify m J.factorial n h (n/(Nat.log2 n+1)) len
    (dv 20000 (by decide) big) (dv 3 (by decide) (by omega)) (big.trans jn) t ht ht1 C ind bal
  have balD (x) (hx : x∈D) (s) : (univ.filter (fun i => x i=s)).card=j.factorial := by
    rw [dbal x hx,hh]; ring
  have bound := use D di balD (fun x hx => OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1.checksum_balanced x (balD x hx)) sep rows
  let U := (D.card:ℝ)+98*(n:ℝ)^2*(3317/1000:ℝ)^n
  have poly : U ≤ (1+98*(n:ℝ)^2)*a^n := calc
    U ≤ a^n+98*(n:ℝ)^2*a^n := by
      apply add_le_add (bound.trans (pow_le_pow_left₀ bp.le (le_max_left _ _) _))
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (le_max_right _ _) _) (by positivity)
    _ = _ := by ring
  have Pc := poly.trans (late0 n (((le_max_left _ _).trans large).trans jn))
  have lifted : t⁻¹^(n/(Nat.log2 n+1))*U ≤ d^n := (mul_le_mul_of_nonneg_left Pc
    (pow_nonneg (inv_pos.mpr ht).le _)).trans (late1 n (((le_max_right _ _).trans large).trans jn))
  have whole : M^h ≤ ((1+M*t)*d^m)^h := calc
    M^h ≤ (t⁻¹)^(n/(Nat.log2 n+1))*(1+M*t)^h*U := size
    _ = (1+M*t)^h*(t⁻¹^(n/(Nat.log2 n+1))*U) := by ring
    _ ≤ (1+M*t)^h*d^n := mul_le_mul_of_nonneg_left lifted (by positivity)
    _ = _ := by rw [len,Nat.mul_comm h m,pow_mul,mul_pow]
  exact (not_lt_of_ge whole) (pow_lt_pow_left₀ strict (by positivity) hp)

end OMA.R_itp_shannon_capacity_c7_R2_H1_R1_H2_R1_H2_R1
