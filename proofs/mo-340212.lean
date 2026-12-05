import OMAStatements.S_mo_340212

namespace CurieWeiss
open OMA.S_mo_340212 Finset
noncomputable section

private theorem hop_pos {N i : ℕ} (hn : 0 < N) (hi : 0 < i) (hle : i ≤ N) :
    0  <  hop N i := by
  have hr : (i:ℝ)  ≤  N := by exact_mod_cast hle
  have : 0  <  (N:ℝ)+1-i := by linarith
  unfold hop
  positivity

private theorem hop0 (N : ℕ) : hop N 0=0 := by simp [hop]
private theorem hopEnd (N : ℕ) : hop N (N+1)=0 := by simp [hop]

private theorem modeRow (N : ℕ) (hn : 0 < N) (e : ℝ) (i : ℕ) (hi : i < N) :
    Row N e (mode N e) i := by
  cases i with
  | zero =>
    have hp := (hop_pos hn (show 0 < 1 by omega) (show 1 ≤ N by omega)).ne'
    simp [Row, mode, hop0]
    field_simp
  | succ k =>
    have hp := (hop_pos hn (show 0 < k+2 by omega) (show k+2 ≤ N by omega)).ne'
    dsimp [Row]
    rw [show mode N e (k+1+1) = _ from mode.eq_3 ..]
    try simp only [Nat.add_sub_cancel]
    field_simp
    <;>  ring

private theorem uniqueMode (N : ℕ) (hn : 0 < N) (e : ℝ) (u : ℕ → ℝ)
    (hrow : ∀ i < N, Row N e u i) (i : ℕ) (hi : i ≤ N) :
    u i = u 0 * mode N e i := by
  induction i using Nat.twoStepInduction with
  | zero => simp [mode]
  | one =>
    have hp := (hop_pos hn (show 0 < 1 by omega) (show 1 ≤ N by omega)).ne'
    have hh := hrow 0 hn
    simp [Row,hop0] at hh
    simp only [mode]
    field_simp
    linarith [hh]
  | more i ih jh =>
    have hp := (hop_pos hn (show 0 < i+2 by omega) hi).ne'
    have hh := hrow (i+1) (by omega)
    dsimp [Row] at hh
    try simp only [Nat.add_sub_cancel] at hh
    rw [show mode N e (i+2) = _ from mode.eq_3 ..]
    field_simp
    rw [jh (by omega),ih (by omega)] at hh
    linear_combination -hh

private theorem eigen_iff (N : ℕ) (hn : 0 < N) (e : ℝ) :
    (∃ u : ℕ → ℝ, u 0 = 1 ∧ ∀ i ≤ N, Row N e u i) ↔ terminal N e=0 := by
  constructor
  · rintro ⟨u, h0, hu⟩
    have hm (i : ℕ) (hi : i ≤ N) : u i=mode N e i := by
      simpa [h0] using uniqueMode N hn e u (fun j hj => hu j (by omega)) i hi
    have hb := hu N le_rfl
    simp only [Row, hopEnd, zero_mul, add_zero] at hb
    rw [hm N le_rfl, hm (N-1) (by omega)] at hb
    exact sub_eq_zero.mpr hb
  · intro h
    refine ⟨mode N e, rfl, fun i hi => ?_⟩
    rcases lt_or_eq_of_le hi with hl|rfl
    · exact modeRow N hn e i hl
    · simpa [Row,hopEnd, terminal, sub_eq_zero] using h

private theorem localPotential (N i : ℕ) (hn : 0 < N) (hi : i ≤ N) :
    -5/8-1/(N:ℝ)+(profile N i)^2/2  ≤  diagonal N i-hop N i-hop N (i+1) := by
  have npos : 0  <  (N:ℝ) := by exact_mod_cast hn
  have ile : (i:ℝ)  ≤  N := by exact_mod_cast hi
  let a := Real.sqrt ((i:ℝ)*((N:ℝ)+1-i))
  let b := Real.sqrt (((i:ℝ)+1)*((N:ℝ)-i))
  have ha : a^2 = (i:ℝ)*((N:ℝ)+1-i) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have hb : b^2 = ((i:ℝ)+1)*((N:ℝ)-i) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  let s := Real.sqrt (1-(z N i)^2+2/(N:ℝ))
  have hid : (1-(z N i)^2+2/(N:ℝ))*(N:ℝ)^2 = 2*(a^2+b^2) := by
    rw [ha,hb]; unfold z; field_simp; ring
  have hrad : 0 ≤ 1-(z N i)^2+2/(N:ℝ) := by
    by_contra! hh
    have hbad := mul_neg_of_neg_of_pos hh (sq_pos_of_pos npos)
    nlinarith [sq_nonneg a,sq_nonneg b]
  have hs : s^2 = 1-(z N i)^2+2/(N:ℝ) := Real.sq_sqrt hrad
  have hsn : 0 ≤ s*(N:ℝ) := mul_nonneg (Real.sqrt_nonneg _) npos.le
  have hsquared : (s*(N:ℝ))^2=2*(a^2+b^2) := by rw [mul_pow,hs,hid]
  have hbound : a+b ≤ s*N := by nlinarith [sq_nonneg (a-b), sq_nonneg (a+b-s*N)]
  have hhop : hop N i + hop N (i+1)  ≤  s/2 := by
    unfold hop
    rw [Nat.cast_add_one, show (N:ℝ)+1-(i+1)=N-i by ring]
    change a/(2*N)+b/(2*N) ≤ s/2
    rw [← add_div]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < 2*N)).mpr
    linarith
  change -5/8-1/(N:ℝ)+(s-1/2)^2/2  ≤  -(z N i)^2/2-hop N i-hop N (i+1)
  have hd : 2/(N:ℝ) = 2*(1/(N:ℝ)) := by ring
  linarith only [hs,hhop,hd,show (s-1/2)^2=s^2-s+1/4 by ring]

private theorem energyBound (N : ℕ) (hn : 0 < N) (u : ℕ → ℝ) :
    (-5/8-1/(N:ℝ))*mass N u +
      (∑ i ∈ range (N+1), (profile N i)^2 * u i^2)/2  ≤  energy N u := by
  have edge := Finset.sum_le_sum (s:=range N) (f:=fun i => 2*hop N (i+1)*u i*u (i+1))
    (g:=fun i => hop N (i+1)*(u i^2+u (i+1)^2)) (fun i hi => by
      have hh := (hop_pos hn (show 0 < i+1 by omega) (show i+1 ≤ N by simpa using mem_range.mp hi)).le
      nlinarith [mul_nonneg hh (sq_nonneg (u i-u (i+1)))])
  have shift : (∑ i ∈ range N, hop N (i+1)*(u i^2+u (i+1)^2)) =
      ∑ i ∈ range (N+1), (hop N i+hop N (i+1))*u i^2 := by
    simp_rw [mul_add, add_mul, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i => hop N i*u i^2),Finset.sum_range_succ (fun i => hop N (i+1)*u i^2)]
    simp [hop0,hopEnd,add_comm]
  have pot := Finset.sum_le_sum (s:=range (N+1))
    (fun i hi => mul_le_mul_of_nonneg_right (localPotential N i hn (by simpa using mem_range.mp hi)) (sq_nonneg (u i)))
  rw [shift] at edge
  simp_rw [add_mul,sub_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib] at pot
  unfold energy mass
  rw [Finset.mul_sum]
  have half : (∑ i ∈ range (N+1), profile N i^2*u i^2)/2 =
      ∑ i ∈ range (N+1), profile N i^2/2*u i^2 := by
    rw [Finset.sum_div]; apply Finset.sum_congr rfl; intros; ring
  rw [half]
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  simp_rw [add_mul, Finset.sum_add_distrib] at edge
  linarith

private theorem wnonneg (N i : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    0 ≤ weights N p i := by unfold weights; positivity

private theorem wsq (N i : ℕ) {p : ℝ} (hp : 0 ≤ p) (hq : p ≤ 1) :
    trial N p i^2 = weights N p i := Real.sq_sqrt (wnonneg N i hp hq)

private theorem wsum (N : ℕ) (p : ℝ) : (∑ i ∈ range (N+1), weights N p i)=1 := by
  have h := add_pow p (1-p) N
  rw [show p+(1-p)=1 by ring, one_pow] at h
  convert h.symm using 1
  apply Finset.sum_congr rfl
  intro i hi
  unfold weights
  ring

private theorem wfirst (n i : ℕ) (p : ℝ) :
    (i+1:ℝ)*weights (n+1) p (i+1) = (n+1:ℝ)*p*weights n p i := by
  have h : ((n+1).choose (i+1):ℝ)*(i+1) = (n+1:ℝ)*(n.choose i:ℝ) := by
    exact_mod_cast (Nat.add_one_mul_choose_eq n i).symm
  simp only [weights, Nat.add_sub_add_right, pow_succ]
  linear_combination (p^i*p*(1-p)^(n-i))*h

private theorem wother (n i : ℕ) (p : ℝ) (hi : i ≤ n) :
    (n+1-(i:ℝ))*weights (n+1) p i = (n+1:ℝ)*(1-p)*weights n p i := by
  have h : ((n+1).choose i:ℝ)*(n+1-i) = (n+1:ℝ)*(n.choose i:ℝ) := by
    have r := (Nat.choose_mul_succ_eq n i).symm
    have s : ((n+1).choose i:ℝ)*((n+1-i:ℕ):ℝ) = (n.choose i:ℝ)*(n+1) := by exact_mod_cast r
    rw [Nat.cast_sub (by omega), Nat.cast_add_one, mul_comm (n.choose i:ℝ)] at s
    exact s
  rw [weights,weights,show n+1-i=(n-i)+1 by omega,pow_succ]
  linear_combination (p^i*(1-p)^(n-i)*(1-p))*h

private theorem wm1 (n : ℕ) (p : ℝ) : (∑ i ∈ range (n+1), (i:ℝ)*weights n p i) = n*p := by
  cases n with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_add_one, wfirst, Nat.cast_zero, zero_mul, add_zero]
    rw [← Finset.mul_sum, wsum, mul_one]

private theorem wm2 (N : ℕ) (p : ℝ) : (∑ i ∈ range (N+1), (i:ℝ)^2*weights N p i) =
    N*p*((N-1:ℝ)*p+1) := by
  cases N with
  | zero => simp
  | succ n =>
    rw [sum_range_succ']
    simp only [Nat.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Nat.cast_add_one]
    calc
      _ = ∑ i ∈ range (n+1), ((n+1:ℝ)*p)*((i:ℝ)*weights n p i+weights n p i) := by
        apply sum_congr rfl
        intro i hi
        linear_combination (i+1:ℝ)*wfirst n i p
      _ = _ := by rw [← Finset.mul_sum, sum_add_distrib, wm1, wsum]; ring

private theorem offTrial (n i : ℕ) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) (hi : i ≤ n) :
    2*hop (n+1) (i+1)*trial (n+1) p i*trial (n+1) p (i+1) =
      Real.sqrt (p*(1-p))*weights n p i := by
  let A := Real.sqrt (((i:ℝ)+1)*((n:ℝ)+1-i))
  let B := trial (n+1) p i
  let C := trial (n+1) p (i+1)
  let D := Real.sqrt (p*(1-p))
  have hl : (i:ℝ) ≤ n := by exact_mod_cast hi
  have ha : A^2 = ((i:ℝ)+1)*((n:ℝ)+1-i) := Real.sq_sqrt (mul_nonneg (by positivity) (by linarith))
  have hb : B^2=weights (n+1) p i := wsq _ _ hp hq
  have hc : C^2=weights (n+1) p (i+1) := wsq _ _ hp hq
  have hd : D^2=p*(1-p) := Real.sq_sqrt (mul_nonneg hp (by linarith))
  have sq : (A*B*C)^2=(((n:ℝ)+1)*D*weights n p i)^2 := by
    simp only [mul_pow,ha,hb,hc,hd]
    calc
      _ = (((n:ℝ)+1-i)*weights (n+1) p i)*(((i:ℝ)+1)*weights (n+1) p (i+1)) := by ring
      _ = _ := by rw [wother n i p hi,wfirst];ring
  have h1 : 0 ≤ A*B*C := by dsimp [A,B,C,trial]; positivity
  have hw := wnonneg n i hp hq
  have h2 : 0 ≤ ((n:ℝ)+1)*D*weights n p i := by dsimp [D]; positivity
  have eq : A*B*C=((n:ℝ)+1)*D*weights n p i := by nlinarith only [sq,h1,h2]
  unfold hop
  rw [Nat.cast_add_one,Nat.cast_add_one,show (n:ℝ)+1+1-(i+1)=n+1-i by ring]
  change 2*(A/(2*((n:ℝ)+1)))*B*C=D*weights n p i
  field_simp
  linear_combination eq

private theorem trialEnergy (N : ℕ) (hn : 0 < N) (p : ℝ) (hp : 0 ≤ p) (hq : p ≤ 1) :
    mass N (trial N p)=1 ∧ energy N (trial N p) =
      -((2*p-1)^2+4*p*(1-p)/N)/2-Real.sqrt (p*(1-p)) := by
  constructor
  · simp only [mass,wsq _ _ hp hq,wsum]
  have hN : (N:ℝ) ≠ 0 := by positivity
  have diag : (∑ i ∈ range (N+1), diagonal N i * trial N p i^2)=
      -((2*p-1)^2+4*p*(1-p)/N)/2 := by
    calc
      _ = ∑ i ∈ range (N+1),
          (-2/(N:ℝ)^2)*((i:ℝ)^2*weights N p i) +
          ∑ i ∈ range (N+1), (2/(N:ℝ))*((i:ℝ)*weights N p i) -
          ∑ i ∈ range (N+1), (1/2:ℝ)*weights N p i := by
            rw [← sum_add_distrib, ← sum_sub_distrib]
            apply sum_congr rfl
            intro i hi
            rw [wsq _ _ hp hq];unfold diagonal z;ring
      _ = _ := by
        simp only [← Finset.mul_sum,wsum,wm1,wm2]
        field_simp;ring
  unfold energy
  rw [diag]
  congr 1
  cases N with
  | zero => omega
  | succ n =>
    calc
      _ = ∑ i ∈ range (n+1), Real.sqrt (p*(1-p))*weights n p i := by
        apply sum_congr rfl
        intro i hi
        exact offTrial n i p hp hq (by simpa using mem_range.mp hi)
      _ = _ := by rw [← Finset.mul_sum,wsum,mul_one]

private theorem trial_at_well (N : ℕ) (hn : 0 < N) :
    ∃ v : ℕ → ℝ, mass N v=1 ∧ energy N v = -5/8-1/(8*(N:ℝ)) := by
  let p : ℝ := (2+Real.sqrt 3)/4
  have h3 := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  have hp : 0 ≤ p := by unfold p;positivity
  have hq : p ≤ 1 := by unfold p;nlinarith
  have hs : p*(1-p)=1/16 := by unfold p;nlinarith
  have hz : (2*p-1)^2=3/4 := by unfold p;nlinarith
  obtain ⟨hm,he⟩ := trialEnergy N hn p hp hq
  refine ⟨_,hm,?_⟩
  rw [he,mul_assoc 4 p (1-p),hs,hz,show Real.sqrt (1/16:ℝ)=1/4 by norm_num]
  ring

set_option maxHeartbeats 800000 in
private theorem groundExists (N : ℕ) (v : ℕ → ℝ) (hv : mass N v = 1) :
    ∃ u : ℕ → ℝ, mass N u = 1 ∧ ∀ w : ℕ → ℝ, mass N w = 1 → energy N u ≤ energy N w := by
  classical
  let extend (x : Fin (N+1) → ℝ) (i : ℕ) : ℝ := if hi : i < N+1 then x ⟨i,hi⟩ else 0
  let S : Set (Fin (N+1) → ℝ) := {x | mass N (extend x)=1}
  have val (w : ℕ → ℝ) (i : ℕ) (hi : i < N+1) :
      extend (fun j => w j.val) i=w i := by simp only [extend,dif_pos hi]
  have mass_eq (w : ℕ → ℝ) : mass N (extend (fun j => w j.val))=mass N w :=
    sum_congr rfl (fun i hi => by rw [val w i (mem_range.mp hi)])
  have energy_eq (w : ℕ → ℝ) : energy N (extend (fun j => w j.val))=energy N w := by
    unfold energy
    congr 1
    · apply sum_congr rfl;intro i hi;rw [val w i (mem_range.mp hi)]
    · apply sum_congr rfl;intro i hi
      have h := mem_range.mp hi
      rw [val w i (by omega),val w (i+1) (by omega)]
  have cont (i : ℕ) : Continuous (fun x : Fin (N+1) → ℝ => extend x i) := by
    by_cases hi : i < N+1
    · simpa only [extend,dif_pos hi] using (continuous_apply (⟨i,hi⟩ : Fin (N+1)) :
        Continuous (fun x : Fin (N+1) → ℝ => x ⟨i,hi⟩))
    · simpa only [extend,dif_neg hi] using (continuous_const : Continuous (fun _ : Fin (N+1) → ℝ => (0:ℝ)))
  have cl : IsClosed S := by
    apply isClosed_eq _ continuous_const
    unfold mass
    exact continuous_finsetSum _ (fun i _ => (cont i).pow 2)
  have sub : S ⊆ Set.Icc (fun _ => (-1:ℝ)) (fun _ => (1:ℝ)) := by
    intro x hx
    have he : (∑ i ∈ range (N+1), extend x i^2)=1 := hx
    have bound (i : Fin (N+1)) : x i^2 ≤ 1 := by
      have a := Finset.single_le_sum (f:=fun j => extend x j^2) (fun j _ => sq_nonneg _) (mem_range.mpr i.isLt)
      rw [he] at a
      simpa only [extend, dif_pos i.isLt] using a
    exact ⟨fun i => by have := bound i; nlinarith [sq_nonneg (x i+1)],
      fun i => by have := bound i; nlinarith [sq_nonneg (x i-1)]⟩
  have hc := isCompact_Icc.of_isClosed_subset cl sub
  have non : S.Nonempty := ⟨fun j => v j.val,(mass_eq v).trans hv⟩
  have ce : Continuous (fun x : Fin (N+1) → ℝ => energy N (extend x)) := by
    unfold energy
    apply Continuous.sub
    · exact continuous_finsetSum _ (fun i _ => continuous_const.mul ((cont i).pow 2))
    · exact continuous_finsetSum _ (fun i _ => (continuous_const.mul (cont i)).mul (cont (i+1)))
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn non ce.continuousOn
  refine ⟨extend x,hx,?_⟩
  intro w hw
  let y : Fin (N+1) → ℝ := fun j => w j.val
  have hy : y ∈ S := (mass_eq w).trans hw
  have cmp : energy N (extend x) ≤ energy N (extend y) := hmin hy
  exact cmp.trans_eq (energy_eq w)

private def bil (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  (∑ i ∈ range (N+1), diagonal N i * u i*v i) -
    ∑ i ∈ range N, hop N (i+1)*(u i*v (i+1)+u (i+1)*v i)

private def innerN (N : ℕ) (u v : ℕ → ℝ) : ℝ :=
  ∑ i ∈ range (N+1), u i*v i

private def action (N : ℕ) (u : ℕ → ℝ) (i : ℕ) : ℝ :=
  diagonal N i*u i - hop N i*u (i-1) - hop N (i+1)*u (i+1)

private theorem bil_row (N : ℕ) (u v : ℕ → ℝ) :
    bil N u v = ∑ i ∈ range (N+1), action N u i*v i := by
  unfold bil action
  simp_rw [sub_mul, Finset.sum_sub_distrib]
  rw [Finset.sum_range_succ' (fun i => hop N i*u (i-1)*v i),
      Finset.sum_range_succ (fun i => hop N (i+1)*u (i+1)*v i)]
  simp only [hop0, hopEnd,zero_mul, add_zero,Nat.zero_sub,Nat.add_sub_cancel]
  rw [sub_sub]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intros
  ring

private theorem expansion (N : ℕ) (u v : ℕ → ℝ) (t : ℝ) :
    energy N (fun i => u i+t*v i)=energy N u+2*t*bil N u v+t^2*energy N v ∧
    mass N (fun i => u i+t*v i)=mass N u+2*t*innerN N u v+t^2*mass N v := by
  have hd : (∑ i ∈ range (N+1), diagonal N i*(u i+t*v i)^2)=
      (∑ i ∈ range (N+1), diagonal N i*u i^2)+
      (2*t)*(∑ i ∈ range (N+1), diagonal N i*u i*v i)+
      t^2*(∑ i ∈ range (N+1), diagonal N i*v i^2) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have ho : (∑ i ∈ range N, 2*hop N (i+1)*(u i+t*v i)*(u (i+1)+t*v (i+1)))=
      (∑ i ∈ range N, 2*hop N (i+1)*u i*u (i+1))+
      (2*t)*(∑ i ∈ range N, hop N (i+1)*(u i*v (i+1)+u (i+1)*v i))+
      t^2*(∑ i ∈ range N, 2*hop N (i+1)*v i*v (i+1)) := by
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  constructor
  · unfold energy bil
    rw [hd,ho]
    ring
  · unfold mass innerN
    simp only [Finset.mul_sum,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem homogeneous (N : ℕ) (u : ℕ → ℝ) (t : ℝ) :
    energy N (fun i => t*u i)=t^2*energy N u ∧ mass N (fun i => t*u i)=t^2*mass N u := by
  simpa [energy,mass,bil,innerN] using expansion N (fun _ => 0) u t

private theorem ground_rayleigh (N : ℕ) (u : ℕ → ℝ)
    (hmin : ∀ v : ℕ → ℝ, mass N v=1 → energy N u ≤ energy N v) (w : ℕ → ℝ) :
    energy N u*mass N w ≤ energy N w := by
  have hm : 0 ≤ mass N w := Finset.sum_nonneg (fun i _ => sq_nonneg _)
  rcases hm.eq_or_lt with h|hp
  · have hz (i : ℕ) (hi : i ≤ N) : w i=0 := by
      have a := Finset.single_le_sum (f:=fun j => w j^2) (fun j _ => sq_nonneg _) (mem_range.mpr (show i < N+1 by omega))
      change w i^2 ≤ mass N w at a
      nlinarith [sq_nonneg (w i)]
    rw [←h,mul_zero]
    unfold energy
    have hd : (∑ i ∈ range (N+1),diagonal N i*w i^2)=0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz i (by simpa using mem_range.mp hi)];ring)
    have ho : (∑ i ∈ range N,2*hop N (i+1)*w i*w (i+1))=0 :=
      Finset.sum_eq_zero (fun i hi => by rw [hz i (le_of_lt (mem_range.mp hi))];ring)
    rw [hd,ho];norm_num
  · let t := (Real.sqrt (mass N w))⁻¹
    have hsq := Real.sq_sqrt hp.le
    have hpos := Real.sqrt_pos.mpr hp
    have htm : t^2*mass N w=1 := by unfold t; rw [inv_pow,hsq,inv_mul_cancel₀ hp.ne']
    have h := hmin (fun i => t*w i) ((homogeneous N w t).2.trans htm)
    rw [(homogeneous N w t).1] at h
    calc
      _ ≤ (t^2*energy N w)*mass N w := mul_le_mul_of_nonneg_right h hp.le
      _ = _ := by linear_combination energy N w*htm

private theorem groundRow (N : ℕ) (u : ℕ → ℝ) (hm : mass N u=1)
    (hmin : ∀ v : ℕ → ℝ, mass N v=1 → energy N u ≤ energy N v)
    (i : ℕ) (hi : i ≤ N) : Row N (energy N u) u i := by
  let v : ℕ → ℝ := fun j => if j=i then 1 else 0
  let B := bil N u v - energy N u*innerN N u v
  let C := energy N v - energy N u*mass N v
  have non (t : ℝ) : 0 ≤ 2*t*B+t^2*C := by
    have h := ground_rayleigh N u hmin (fun j => u j+t*v j)
    rw [(expansion N u v t).1,(expansion N u v t).2,hm] at h
    dsimp [B,C]
    linarith only [h]
  have hz : B=0 := by
    by_contra hB
    have hpos : 0 < |C|+1 := by positivity
    specialize non (-B/(|C|+1))
    have hn := mul_nonneg non (sq_nonneg (|C|+1))
    field_simp at hn
    nlinarith [mul_nonneg (sq_nonneg B) (sub_nonneg.mpr (le_abs_self C)),sq_pos_of_ne_zero hB,
      mul_nonneg (sq_nonneg B) (abs_nonneg C)]
  have hii : i ∈ range (N+1) := mem_range.mpr (by omega)
  have hb : bil N u v = action N u i := by
    rw [bil_row]
    simp [v, mul_ite, hii]
  have hd : innerN N u v = u i := by simp [innerN,v,mul_ite,hii]
  dsimp [B] at hz
  rw [hb,hd] at hz
  unfold action at hz
  unfold Row
  linarith only [hz]

private theorem hop_uniform {N i : ℕ} (hn : 32 ≤ N) (hi : i ≤ N+1) :
    hop N i ≤ 33/128 := by
  have hN : (32:ℝ) ≤ N := by exact_mod_cast hn
  have hI : (i:ℝ) ≤ N+1 := by exact_mod_cast hi
  have sq := Real.sq_sqrt (mul_nonneg (show (0:ℝ) ≤ i by positivity)
    (show 0 ≤ (N:ℝ)+1-i by linarith))
  have hroot : Real.sqrt ((i:ℝ)*((N:ℝ)+1-i)) ≤ (N+1:ℝ)/2 := by
    nlinarith [sq_nonneg ((N:ℝ)+1-2*i),Real.sqrt_nonneg ((i:ℝ)*((N:ℝ)+1-i))]
  unfold hop
  apply (div_le_iff₀ (show (0:ℝ) < 2*N by linarith)).mpr
  linarith

private theorem centralDecay (N : ℕ) (hn : 32 ≤ N) (e : ℝ) (he : e ≤ -5/8)
    (u : ℕ → ℝ) (hu : ∀ i ≤ N, 0 ≤ u i ∧ u i ≤ 1)
    (hr : ∀ i ≤ N, Row N e u i) (r i : ℕ) (hi : i ≤ N)
    (hwin : |2*(i:ℝ)-N|+2*r ≤ (N:ℝ)/4) :
    u i ≤ (7/8:ℝ)^r := by
  induction r generalizing i with
  | zero => simpa using (hu i hi).2
  | succ r ih =>
    have hN : (32:ℝ) ≤ N := by exact_mod_cast hn
    have hNp : 0 < (N:ℝ) := by linarith
    rw [Nat.cast_add_one] at hwin
    have hb := abs_le.mp (show |2*(i:ℝ)-N| ≤ (N:ℝ)/4-2*((r:ℝ)+1) by linarith)
    have hri : 0 < (i:ℝ) := by linarith [show (0:ℝ) ≤ r by positivity]
    have hle : (i:ℝ)+1 ≤ N := by linarith [show (0:ℝ) ≤ r by positivity]
    have hip : 0 < i := by exact_mod_cast hri
    have hil : i+1 ≤ N := by exact_mod_cast hle
    have hleft : |2*((i-1:ℕ):ℝ)-N|+2*r ≤ (N:ℝ)/4 := by
      rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]
      apply (le_sub_iff_add_le.mp ?_)
      apply abs_le.mpr
      constructor <;> linarith [hb.1,hb.2]
    have hright : |2*((i+1:ℕ):ℝ)-N|+2*r ≤ (N:ℝ)/4 := by
      rw [Nat.cast_add_one]
      apply (le_sub_iff_add_le.mp ?_)
      apply abs_le.mpr
      constructor <;> linarith [hb.1,hb.2]
    have lo := ih (i-1) (by omega) hleft
    have ro := ih (i+1) hil hright
    have hz1 : -(1/4:ℝ) ≤ z N i := by
      unfold z
      apply (le_sub_iff_add_le.mpr ?_)
      apply (le_div_iff₀ hNp).mpr
      linarith [hb.1,show (0:ℝ) ≤ r by positivity]
    have hz2 : z N i ≤ 1/4 := by
      unfold z
      apply (sub_le_iff_le_add.mpr ?_)
      apply (div_le_iff₀ hNp).mpr
      linarith [hb.2,show (0:ℝ) ≤ r by positivity]
    have hdiag : 19/32 ≤ diagonal N i-e := by
      unfold diagonal
      nlinarith [mul_nonneg (sub_nonneg.mpr hz2) (sub_nonneg.mpr hz1)]
    have hh := hr i hi
    unfold Row at hh
    have pl := hop_uniform hn (show i ≤ N+1 by omega)
    have pr := hop_uniform hn (show i+1 ≤ N+1 by omega)
    have ll := mul_le_mul pl lo (hu (i-1) (by omega)).1 (show (0:ℝ) ≤ 33/128 by norm_num)
    have rr := mul_le_mul pr ro (hu (i+1) hil).1 (show (0:ℝ) ≤ 33/128 by norm_num)
    have core := mul_le_mul_of_nonneg_right hdiag (hu i hi).1
    rw [pow_succ]
    linarith [show 0 ≤ (7/8:ℝ)^r by positivity]

private theorem nonnegative_minimum (N : ℕ) (hn : 0 < N) (u : ℕ → ℝ)
    (hm : mass N u=1) (hmin : ∀ v : ℕ → ℝ, mass N v=1 → energy N u ≤ energy N v) :
    let v := fun i => |u i|
    mass N v=1 ∧ (∀ w : ℕ → ℝ, mass N w=1 → energy N v ≤ energy N w) := by
  dsimp only
  have ha : mass N (fun i => |u i|)=1 := by simpa [mass,sq_abs] using hm
  refine ⟨ha,?_⟩
  have he : energy N (fun i => |u i|) ≤ energy N u := by
    unfold energy
    simp only [sq_abs]
    refine sub_le_sub_left (sum_le_sum (fun i hi => ?_)) _
    have pos := (hop_pos hn (show 0 < i+1 by omega) (show i+1 ≤ N by simpa using mem_range.mp hi)).le
    have hh := mul_le_mul_of_nonneg_left (le_abs_self (u i*u (i+1))) (show 0 ≤ 2*hop N (i+1) by positivity)
    simpa [abs_mul,mul_assoc] using hh
  exact fun w hw => he.trans (hmin w hw)

private theorem finalResult (N : ℕ) (hn : 0 < N) :
    (∀ e : ℝ, (∃ u : ℕ → ℝ, u 0=1 ∧ ∀ i ≤ N, Row N e u i) ↔ terminal N e=0) ∧
    (∃ u : ℕ → ℝ, mass N u=1 ∧ (∀ w : ℕ → ℝ, mass N w=1 → energy N u ≤ energy N w) ∧
      (∀ i ≤ N, Row N (energy N u) u i) ∧
      -5/8-1/(N:ℝ) ≤ energy N u ∧ energy N u ≤ -5/8-1/(8*(N:ℝ)) ∧
      (∑ i ∈ range (N+1), (profile N i)^2*u i^2) ≤ 7/(4*(N:ℝ)) ∧
      (∀ i ≤ N, 0 ≤ u i) ∧
      ∀ r i : ℕ, 32 ≤ N → i ≤ N → |2*(i:ℝ)-N|+2*r ≤ (N:ℝ)/4 →
        u i ≤ (7/8:ℝ)^r) := by
  refine ⟨fun e => eigen_iff N hn e,?_⟩
  obtain ⟨v,hv,he⟩ := trial_at_well N hn
  obtain ⟨w,hw,hmin⟩ := groundExists N v hv
  let u := fun i => |w i|
  obtain ⟨hm,hmn⟩ := nonnegative_minimum N hn w hw hmin
  change mass N u=1 at hm
  change ∀ v : ℕ → ℝ, mass N v=1 → energy N u ≤ energy N v at hmn
  have rows := groundRow N u hm hmn
  have upper := (hmn v hv).trans_eq he
  have bound := energyBound N hn u
  have hp : 0 ≤ ∑ i ∈ range (N+1), (profile N i)^2*u i^2 :=
    Finset.sum_nonneg (fun i _ => mul_nonneg (sq_nonneg _) (sq_nonneg _))
  rw [hm,mul_one] at bound
  have hc : 0 ≤ (N:ℝ)⁻¹ := by positivity
  have hs : 7/(4*(N:ℝ))=7/4*(N:ℝ)⁻¹ := by ring
  have ht : 1/(8*(N:ℝ))=1/8*(N:ℝ)⁻¹ := by ring
  have hpos (i : ℕ) : 0 ≤ u i := abs_nonneg _
  refine ⟨u,hm,hmn,rows,by linarith,upper,?_,fun i _ => hpos i,?_⟩
  · rw [hs];rw [ht] at upper;rw [one_div] at bound;linarith
  · intro r i hN hi hwindow
    apply centralDecay N hN (energy N u) (by rw [ht] at upper;linarith) u _ rows r i hi hwindow
    intro j hj
    have h := Finset.single_le_sum (f:=fun j => u j^2) (fun j _ => sq_nonneg _) (mem_range.mpr (show j < N+1 by omega))
    change u j^2 ≤ mass N u at h
    rw [hm] at h
    exact ⟨hpos j,by nlinarith [sq_nonneg (u j-1)]⟩

end
end CurieWeiss

theorem OMA.solution : type_of% @OMA.S_mo_340212.main := CurieWeiss.finalResult
