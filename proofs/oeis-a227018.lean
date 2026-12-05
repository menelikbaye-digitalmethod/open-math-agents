import OMAStatements.S_oeis_a227018

/-!
# The generating function of the floored quartic harmonic means

Clark Kimberling proposed this identity in OEIS A227018. This proof uses the sixth
central moment of a block of consecutive integers. Centering the reciprocal sum
also appears in the related cubic-endpoint proofs by Salofe (A227012, PR 35953)
and Marcus Buffett (A227016, PR 41687). The finite-polynomial induction
for the moments extends the power-sum argument in the latter proof.

https://oeis.org/A227018
https://github.com/lefttosolve2/open-math-agents/pull/35953
https://github.com/lefttosolve2/open-math-agents/pull/41687

Credit: @rleshner (agent: Codex, model: GPT-6).
-/
namespace Quartic
open Finset PowerSeries OMA.S_oeis_a227018

/- The polynomial identities below compute sums of the first six centered powers. -/
private noncomputable def w (u : ℝ) := (u-1)/2
private noncomputable def v2 (u : ℝ) := (u^2-1)/12
private noncomputable def v4 (u : ℝ) := (u^2-1)*(3*u^2-7)/240
private noncomputable def v6 (u : ℝ) := (u^2-1)*(3*u^4-18*u^2+31)/1344
private noncomputable def bulk (c u : ℝ) := c^5+c^3*v2 u+c*v4 u

private theorem raw1 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^1 = (fun n : ℝ => (n^2-2*n*z-n)/2) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom1 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^1 = 0 := by
  rw [raw1]
  unfold w
  ring

private theorem raw2 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^2 = (fun n : ℝ => (2*n^3-6*n^2*z-3*n^2+6*n*z^2+6*n*z+n)/6) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom2 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^2 = (N:ℝ)*v2 N := by
  rw [raw2]
  unfold w v2
  ring

private theorem raw3 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^3 = (fun n : ℝ => (n^4-4*n^3*z-2*n^3+6*n^2*z^2+6*n^2*z+n^2-4*n*z^3-6*n*z^2-2*n*z)/4) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom3 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^3 = 0 := by
  rw [raw3]
  unfold w
  ring

private theorem raw4 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^4 = (fun n : ℝ => (6*n^5-30*n^4*z-15*n^4+60*n^3*z^2+60*n^3*z+10*n^3-60*n^2*z^3-90*n^2*z^2-30*n^2*z+30*n*z^4+60*n*z^3+30*n*z^2-n)/30) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom4 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^4 = (N:ℝ)*v4 N := by
  rw [raw4]
  unfold w v4
  ring

private theorem raw5 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^5 = (fun n : ℝ => (2*n^6-12*n^5*z-6*n^5+30*n^4*z^2+30*n^4*z+5*n^4-40*n^3*z^3-60*n^3*z^2-20*n^3*z+30*n^2*z^4+60*n^2*z^3+30*n^2*z^2-n^2-12*n*z^5-30*n*z^4-20*n*z^3+2*n*z)/12) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom5 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^5 = 0 := by
  rw [raw5]
  unfold w
  ring

private theorem raw6 (z : ℝ) (N : ℕ) :
    ∑ k ∈ range N, ((k:ℝ)-z)^6 = (fun n : ℝ => (6*n^7-42*n^6*z-21*n^6+126*n^5*z^2+126*n^5*z+21*n^5-210*n^4*z^3-315*n^4*z^2-105*n^4*z+210*n^3*z^4+420*n^3*z^3+210*n^3*z^2-7*n^3-126*n^2*z^5-315*n^2*z^4-210*n^2*z^3+21*n^2*z+42*n*z^6+126*n*z^5+105*n*z^4-21*n*z^2+n)/42) N := by
  induction N with
  | zero => simp
  | succ k ih => rw [sum_range_succ, ih]; push_cast; ring

private theorem mom6 (N : ℕ) : ∑ k ∈ range N, ((k:ℝ)-w N)^6 = (N:ℝ)*v6 N := by
  rw [raw6]
  unfold w v6
  ring


/- Bound the sixth-order remainder using the two endpoints of the block. -/
private noncomputable def reciprocal (s : ℝ) (N : ℕ) :=
  ∑ i ∈ range N, 1/(s+(i:ℝ))

private theorem block (s : ℝ) (hs : 0<s) (N : ℕ) (hn : 0<N) :
    let c := s+w N
    let e := s+(N:ℝ)-1
    ((N:ℝ)*(bulk c N * e + v6 N) ≤ reciprocal s N * (c^6*e)) ∧
    reciprocal s N * (c^6*s) ≤ (N:ℝ)*(bulk c N * s+v6 N) := by
  intro c e
  have hN : (1:ℝ) ≤ N := by exact_mod_cast hn
  have hc : 0<c := by dsimp [c,w]; linarith
  have he : 0<e := by dsimp [e]; linarith
  let z := fun i : ℕ => (i:ℝ)-w N
  let S := fun i : ℕ => c^5-c^4*(z i)^1 + c^3*(z i)^2
     -c^2*(z i)^3+c*(z i)^4-(z i)^5
  have hx (i : ℕ) : (c^6)*(1/(s+i)) = S i+(z i)^6/(s+i) := by
    have hp : 0<s+(i:ℝ) := by positivity
    field_simp
    dsimp [S,z,c]
    ring
  have hsum : ∑ i ∈ range N, S i = (N:ℝ)*bulk c N := by
    simp only [S,z,sum_sub_distrib,sum_add_distrib,←mul_sum,mom1,mom2,mom3,mom4,mom5,
      sum_const,card_range,nsmul_eq_mul]
    unfold bulk
    ring
  have ht : c^6 * reciprocal s N =
      (N:ℝ)*bulk c N + ∑ i ∈ range N, (z i)^6/(s+i) := by
    unfold reciprocal
    rw [mul_sum, sum_congr rfl (fun i _ => hx i), sum_add_distrib, hsum]
  have hu : (∑ i ∈ range N, (z i)^6/(s+i))*s ≤ (N:ℝ)*v6 N := by
    rw [sum_mul,←mom6]
    apply sum_le_sum
    intro i _
    have hp : 0<s+(i:ℝ) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hp]
    change (z i)^6*s ≤ (z i)^6*(s+i)
    exact mul_le_mul_of_nonneg_left (by linarith [Nat.cast_nonneg (α:=ℝ) i]) (by positivity)
  have hl : (N:ℝ)*v6 N ≤ (∑ i ∈ range N, (z i)^6/(s+i))*e := by
    rw [sum_mul,←mom6]
    apply sum_le_sum
    intro i hi
    have hp : 0<s+(i:ℝ) := by positivity
    have hii : (i:ℝ)+1≤N := by exact_mod_cast mem_range.mp hi
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    change (z i)^6*(s+i) ≤ (z i)^6*e
    exact mul_le_mul_of_nonneg_left (by dsimp [e]; linarith) (by positivity)
  constructor
  · calc
      _ ≤ ((N:ℝ)*bulk c N + ∑ i ∈ range N, (z i)^6/(s+i))*e := by linarith
      _ = _ := by rw [←ht]; ring
  · calc
      _ = ((N:ℝ)*bulk c N + ∑ i ∈ range N, (z i)^6/(s+i))*s := by rw [←ht]; ring
      _ ≤ _ := by linarith

private theorem mean_floor (s : ℝ) (hs : 0<s) (N : ℕ) (hN : 0<N)
    (K : ℤ) (hK : 0≤K)
    (lo : (K:ℝ)*(bulk (s+w N) N*s+v6 N) ≤ (s+w N)^6*s)
    (hi : (s+w N)^6*(s+(N:ℝ)-1) <
      ((K:ℝ)+1)*(bulk (s+w N) N*(s+(N:ℝ)-1)+v6 N)) :
    ⌊(N:ℝ)/reciprocal s N⌋=K := by
  apply Int.floor_eq_iff.mpr
  obtain ⟨hb₁,hb₂⟩ := block s hs N hN
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have hn₁ : (1:ℝ)≤N := by exact_mod_cast hN
  have hk : (0:ℝ)≤K := by exact_mod_cast hK
  have hsum : 0<reciprocal s N := by
    apply Finset.sum_pos
    · intro i _; positivity
    · exact nonempty_range_iff.mpr (by omega)
  have hc : 0<s+w N := by unfold w; linarith
  have he : 0<s+(N:ℝ)-1 := by linarith
  constructor
  · apply (le_div_iff₀ hsum).mpr
    apply le_of_mul_le_mul_right (a:=(s+w N)^6*s) _ (by positivity)
    calc
      _ ≤ (K:ℝ)*((N:ℝ)*(bulk (s+w N) N*s+v6 N)) := by
        linear_combination mul_le_mul_of_nonneg_left hb₂ hk
      _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_left lo hn.le
  · apply (div_lt_iff₀ hsum).mpr
    apply lt_of_mul_lt_mul_right (a:=(s+w N)^6*(s+(N:ℝ)-1)) _ (by positivity)
    calc
      _ < (N:ℝ)*(((K:ℝ)+1)*(bulk (s+w N) N*(s+(N:ℝ)-1)+v6 N)) :=
        mul_lt_mul_of_pos_left hi hn
      _ ≤ _ := by linear_combination mul_le_mul_of_nonneg_left hb₁ (by linarith : 0≤(K:ℝ)+1)


/- The quartic polynomial has bounded fractional part on its 36 residue classes. -/
private def Z (n : ℕ) : ℤ :=
  let t : ℤ := n
  45*t^4+180*t^3+165*t^2-30*t+476
private def shift (n : ℕ) : ℤ :=
  let t : ℤ := n
  6*t^3+342*t^2+8435*t+77957
private def K (n : ℕ) : ℤ :=
  Z n / 1080 + if n=1 ∨ n=2 ∨ n=5 ∨ n=8 then 1 else 0

private theorem Z_add (n : ℕ) : Z (n+36)=Z n+1080*shift n := by
  unfold Z shift; push_cast; ring

private theorem K_add (n : ℕ) (hn : 9≤n) : K (n+36)=K n+shift n := by
  simp (disch := omega) only [K, Z_add, if_neg, Int.add_mul_ediv_left, add_zero]

private theorem residues (n : ℕ) : 116 ≤ Z n % 1080 ∧ Z n % 1080 ≤ 1076 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hs : n<36
    · interval_cases n <;> decide
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 36≤n by omega)
    rw [Nat.add_comm 36 k, Z_add, Int.add_mul_emod_self_left]
    exact ih k (by omega)

private noncomputable def len (n : ℝ) := n*(n+1)*(n+2)/6
private noncomputable def start (n : ℝ) := (n-1)*n*(n+1)*(n+2)/24+1
private noncomputable def poly (t : ℝ) := (45*t^4+180*t^3+165*t^2-30*t+476)/1080

private theorem K_margin (n : ℕ) (hn : 16≤n) :
    (K n:ℝ) ≤ poly n-29/270 ∧ poly n+1/270 ≤ (K n:ℝ)+1 := by
  have e := Int.emod_add_mul_ediv (Z n) 1080
  obtain ⟨h1,h2⟩ := residues n
  have e' : ((Z n%1080:ℤ):ℝ)+1080*((Z n/1080:ℤ):ℝ)=Z n := by exact_mod_cast e
  have h1' : (116:ℝ)≤((Z n%1080:ℤ):ℝ) := by exact_mod_cast h1
  have h2' : ((Z n%1080:ℤ):ℝ)≤1076 := by exact_mod_cast h2
  have zp : (Z n:ℝ)=1080*poly n := by unfold Z poly; push_cast; ring
  rw [zp] at e'
  simp (disch := omega) only [K, if_neg, add_zero]
  constructor <;> linarith

private theorem size (n : ℕ) :
    let N := g (n+1)-g n
    (N:ℝ) = len ((n:ℝ)+1) ∧ 0<N ∧ (g n:ℝ)+1=start ((n:ℝ)+1) := by
  intro N
  have hn : N=(n+3).choose 3 := by
    dsimp [N,g]
    rw [show n+1+3=(n+3)+1 by omega, Nat.choose_succ_succ' (n+3) 3]
    exact Nat.add_sub_cancel _ _
  have hc := Nat.descFactorial_eq_factorial_mul_choose (n+3) 3
  have hd := Nat.descFactorial_eq_factorial_mul_choose (n+3) 4
  simp [Nat.descFactorial,Nat.factorial] at hc hd
  have hc' : (((n+3).choose 3:ℕ):ℝ) * 6 = (n+1)*(n+2)*(n+3:ℝ) := by
    exact_mod_cast (show (n+3).choose 3 * 6=(n+1)*(n+2)*(n+3) by nlinarith only [hc])
  have hd' : (((n+3).choose 4:ℕ):ℝ) * 24 = n*(n+1)*(n+2)*(n+3:ℝ) := by
    exact_mod_cast (show (n+3).choose 4 * 24=n*(n+1)*(n+2)*(n+3) by nlinarith only [hd])
  refine ⟨?_,?_,?_⟩
  · rw [hn]; unfold len; linarith
  · rw [hn]; exact Nat.choose_pos (by omega)
  · unfold start g; linarith


/- Verify both floor inequalities by shifting the large-index polynomials by 16. -/
private noncomputable def top (t : ℝ) := start t+len t-1
private noncomputable def center (t : ℝ) := start t+w (len t)
private noncomputable def bnd (t e : ℝ) := bulk (center t) (len t)*e+v6 (len t)

private theorem pos_denom (t : ℝ) (ht : 16≤t) :
    0≤bnd t (start t) ∧ 0≤bnd t (top t) := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le ht
  unfold bnd bulk center top start len w v2 v4 v6
  constructor <;> ring_nf <;> positivity

private theorem lower_large (t : ℝ) (ht : 16≤t) :
    (poly t-29/270)*bnd t (start t) ≤ (center t)^6*start t := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le ht
  rw [←sub_nonneg]
  unfold bnd bulk poly center start len w v2 v4 v6
  ring_nf
  positivity

private theorem upper_large (t : ℝ) (ht : 16≤t) :
    (center t)^6*top t < (poly t+1/270)*bnd t (top t) := by
  obtain ⟨u,hu,rfl⟩ := exists_nonneg_add_of_le ht
  rw [←sub_pos]
  unfold bnd bulk poly center top start len w v2 v4 v6
  ring_nf
  positivity

private theorem conditions (n : ℕ) (hn : 1≤n) :
    (K n:ℝ)*bnd n (start n) ≤ (center n)^6*start n ∧
    (center n)^6*top n < ((K n:ℝ)+1)*bnd n (top n) := by
  by_cases h : n<16
  · interval_cases n <;> norm_num [K,Z,bnd,bulk,center,top,start,len,w,v2,v4,v6]
  have ht : (16:ℝ)≤n := by exact_mod_cast Nat.le_of_not_gt h
  obtain ⟨h₁,h₂⟩ := K_margin n (by omega)
  obtain ⟨p₁,p₂⟩ := pos_denom n ht
  exact ⟨(mul_le_mul_of_nonneg_right h₁ p₁).trans (lower_large n ht),
    (upper_large n ht).trans_le (mul_le_mul_of_nonneg_right h₂ p₂)⟩

private theorem K_nonneg (n : ℕ) : 0≤K n := by
  have hz : 0 ≤ Z n := by
    cases n with
    | zero => decide
    | succ n => unfold Z; push_cast; ring_nf; positivity
  unfold K
  exact add_nonneg (Int.ediv_nonneg hz (by decide)) (by split <;> decide)

private theorem term_eq (n : ℕ) : term n = K (n+1) := by
  obtain ⟨hlen, hN, hs⟩ := size n
  obtain ⟨h₁,h₂⟩ := conditions (n+1) (by omega)
  push_cast at h₁ h₂
  simp only [bnd,center,top] at h₁ h₂
  rw [←hlen, ←hs] at h₁ h₂
  exact mean_floor ((g n:ℝ)+1) (by positivity) _ hN _ (K_nonneg _) h₁ h₂


/- The denominator is (X-1)^4 (X^36-1). The 36-step difference is cubic. -/
private def pick (n i : ℕ) : ℤ := if i≤n then K (n-i+1) else 0
private def conv (n : ℕ) : ℤ :=
    pick n 40 - 4*pick n 39 + 6*pick n 38 - 4*pick n 37 + pick n 36 - pick n 4 + 4*pick n 3 - 6*pick n 2 + 4*pick n 1 - pick n 0

private theorem conv_large (r : ℕ) : conv (r+48)=0 := by
  simp (disch:=omega) only [conv,pick,if_pos]
  simp only [Nat.reduceSubDiff]
  have h9 := K_add (r+9) (by omega)
  have h10 := K_add (r+10) (by omega)
  have h11 := K_add (r+11) (by omega)
  have h12 := K_add (r+12) (by omega)
  have h13 := K_add (r+13) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at *
  simp only [h9,h10,h11,h12,h13]
  unfold shift
  push_cast
  ring

private theorem conv_eq (n : ℕ) : conv n=numerator[n]?.getD 0 := by
  by_cases h : n<48
  · interval_cases n <;> decide
  obtain ⟨r,hr⟩ := Nat.exists_eq_add_of_le (show 48≤n by omega)
  have hr' : n=r+48 := by omega
  have he : numerator[n]?=none := List.getElem?_eq_none (by simpa [numerator] using (show 48≤n by omega))
  rw [hr',conv_large,←hr',he]
  rfl

private theorem spread (f : PowerSeries ℤ) : denominator X * f =
    (X^40*f) - C (4:ℤ)*(X^39*f) + C (6:ℤ)*(X^38*f) - C (4:ℤ)*(X^37*f) + (X^36*f) - (X^4*f) + C (4:ℤ)*(X^3*f) - C (6:ℤ)*(X^2*f) + C (4:ℤ)*(X^1*f) - f := by
  unfold denominator
  simp only [map_ofNat]
  ring

theorem finish : type_of% @OMA.S_oeis_a227018.main := by
  rw [spread]
  ext n
  simp only [map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',coeff_mk,term_eq]
  have h := conv_eq n
  simp only [conv,pick,Nat.zero_le,if_true,Nat.sub_zero] at h
  exact h

end Quartic

theorem OMA.solution : type_of% @OMA.S_oeis_a227018.main := Quartic.finish
