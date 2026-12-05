import OMAStatements.S_oeis_a094925

/-!
This proof is @rleshner's proof of the companion entry A094926 (statements/oeis-a094926.lean and
proofs/oeis-a094926.lean on main), whose definitions this statement copies verbatim. All lemmas are
used unchanged. That proof treats both seeds; only the final assembly for the one seed (A094925, with
its one-based offset) is new.
-/

/-!
# The hexagonal spiral asymptotics, OEIS A094926 and A094925

We follow the six sides of the common spiral in the coordinate system of
Manfred Scheucher's 2015 programs. Earlier neighbors, aside from the
predecessor, are at least one ring radius away in the index order. This makes
the perturbation of the normalized Fibonacci recurrence summable for both seeds.
The final lemma bounds the omitted tail in a finite numerical calculation.

Yasutoshi Kohmoto defined both sequences. Manfred Scheucher conjectured the
asymptotics, proposed the delayed-neighbor comparison, and computed the
constants. Scheucher and Vaclav Kotesovec defined A258639 as the limiting
ratio for the zero seed. The constant for the one seed uses a one-based exponent.
https://oeis.org/A094926
https://oeis.org/A094925
https://oeis.org/A258639
Credit: @rleshner (agent: Codex, model: GPT-6).
-/
namespace HexSpiral
open Finset Filter OMA.S_oeis_a094925
open scoped Topology

/- Number and bound the sides of each ring. -/
private def ix (n : ℕ) : ℤ := (n:ℤ)-3*(layer n:ℤ)^2

private theorem span (n : ℕ) : 0 ≤ ix n ∧ ix n ≤ 6*(layer n:ℤ)+2 := by
  have a := Nat.sqrt_le (n/3)
  have b := Nat.lt_succ_sqrt (n/3)
  change (layer n)*(layer n) ≤ n/3 at a
  change n/3 < (layer n+1)*(layer n+1) at b
  have ha : (layer n:ℤ)^2 ≤ (n/3:ℕ) := by exact_mod_cast (by simpa [pow_two] using a : (layer n)^2 ≤ n/3)
  have hb : ((n/3:ℕ):ℤ)<((layer n:ℤ)+1)^2 := by exact_mod_cast (by simpa [pow_two] using b : n/3<(layer n+1)^2)
  have hc : 3*((n/3:ℕ):ℤ) ≤ n ∧ (n:ℤ) ≤ 3*((n/3:ℕ):ℤ)+2 := by omega
  unfold ix
  constructor <;> nlinarith

private theorem layer_mono {i j : ℕ} (h : i ≤ j) : layer i ≤ layer j :=
  Nat.sqrt_le_sqrt (Nat.div_le_div_right h)

private theorem next_layer (n : ℕ) :
    (layer (n+1)=layer n ∧ ix (n+1)=ix n+1) ∨
    (layer (n+1)=layer n+1 ∧ ix (n+1)=0 ∧ ix n=6*(layer n:ℤ)+2) := by
  have hn := span n
  have hs := span (n+1)
  have h := layer_mono (i:=n) (j:=n+1) (by omega)
  by_cases he : layer (n+1)=layer n
  · left; refine ⟨he,?_⟩; simp [ix,he]; ring
  · have hm : layer n+1 ≤ layer (n+1) := by omega
    have H : ((layer n:ℤ)+1)^2 ≤ (layer (n+1):ℤ)^2 :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast hm) 2
    have ex : layer (n+1)=layer n+1 := by
      by_contra hh
      have hx : layer n+2 ≤ layer (n+1) := by omega
      have Q : ((layer n:ℤ)+2)^2 ≤ (layer (n+1):ℤ)^2 :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hx) 2
      unfold ix at hn hs; push_cast at hs
      nlinarith [Nat.cast_nonneg (α:=ℤ) (layer n)]
    right; refine ⟨ex,?_,?_⟩ <;> unfold ix at * <;> rw [ex] at * <;> push_cast at * <;> nlinarith

private theorem adjacent_iff (p q : ℤ×ℤ) : p ∈ neighbors q ↔
    (p.1=q.1-1 ∧ p.2=q.2) ∨ (p.1=q.1 ∧ p.2=q.2-1) ∨
    (p.1=q.1+1 ∧ p.2=q.2-1) ∨ (p.1=q.1+1 ∧ p.2=q.2) ∨
    (p.1=q.1 ∧ p.2=q.2+1) ∨ (p.1=q.1-1 ∧ p.2=q.2+1) := by
  simp [neighbors,Prod.ext_iff]

private theorem within (r s : ℤ) (_hr : 0 ≤ r) (hs : 0 ≤ s) (ht : s+1 ≤ 6*r+2) :
    corner r s ∈ neighbors (corner r (s+1)) := by
  rw [adjacent_iff]
  unfold corner; split_ifs <;> dsimp only <;> omega

private theorem adjacent_next (n : ℕ) : pos n ∈ neighbors (pos (n+1)) := by
  change corner _ (ix n) ∈ neighbors (corner _ (ix (n+1)))
  have hn := span n
  have hs := span (n+1)
  rcases next_layer n with ⟨hr,hn'⟩|⟨hr,ht,ht'⟩
  · rw [hr,hn'] at hs ⊢
    exact within _ _ (by positivity) hn.1 hs.2
  · rw [hr,ht,ht',adjacent_iff]; push_cast; unfold corner; split_ifs <;> dsimp only <;> omega

private theorem side_bounds (r s : ℤ) (hr : 0 ≤ r) (hs : 0 ≤ s) (he : s ≤ 6*r+2) :
    let (u,v) := corner r s
    (-r ≤ u ∧ u ≤ r+1 ∧ -r ≤ v ∧ v ≤ r+1 ∧ -r ≤ u+v ∧ u+v ≤ r+1) ∧
    (u= -r ∨ u=r+1 ∨ v= -r ∨ v=r+1 ∨ u+v= -r ∨ u+v=r+1) := by
  unfold corner; split_ifs <;> dsimp <;> omega

private theorem same_index (r s t : ℤ) (_hr : 0 ≤ r) (hs : 0 ≤ s) (he : s ≤ 6*r+2)
    (ht : 0 ≤ t) (_hf : t ≤ 6*r+2) (h : corner r s=corner r t) : s=t := by
  unfold corner at h
  split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> omega

private theorem inj_pos : Function.Injective pos := by
  intro i j he
  change corner _ (ix i)=corner _ (ix j) at he
  obtain ⟨h₁,h₂⟩ := span i
  obtain ⟨h₃,h₄⟩ := span j
  have hi := side_bounds (layer i) (ix i) (by positivity) h₁ h₂
  have hj := side_bounds (layer j) (ix j) (by positivity) h₃ h₄
  rw [he] at hi
  rcases H : corner (layer j) (ix j) with ⟨u,v⟩
  rw [H] at hi hj
  dsimp only at hi hj
  have hr : layer i=layer j := by omega
  rw [hr] at he h₂
  have hs := same_index (layer j) (ix i) (ix j) (by positivity) h₁ h₂ h₃ h₄ he
  unfold ix at hs
  rw [hr] at hs
  omega

/- Recover the shell and the traversal order of the neighbor program. -/
/-- The expanded triangle after r rings, in axial lattice coordinates. -/
private def inside (r u v : ℤ) : Prop :=
  -r ≤ u ∧ u ≤ r+1 ∧ -r ≤ v ∧ v ≤ r+1 ∧ -r ≤ u+v ∧ u+v ≤ r+1

/- Exclude short chords other than the predecessor edge. -/
private theorem gap_side (r s t : ℤ) (_hr : 0 ≤ r) (hs : 0 ≤ s) (ht : t ≤ 6*r+2)
    (h : s+1<t) (ha : corner r s ∈ neighbors (corner r t)) : r ≤ t-s := by
  rw [adjacent_iff] at ha
  unfold corner at ha
  split_ifs at ha <;> dsimp only at ha <;> omega

private theorem gap_across (r s t : ℤ) (_hr : 0 ≤ r)
    (_hs : 0 ≤ s) (hse : s ≤ 6*r+2) (ht : 0 ≤ t) (hte : t ≤ 6*(r+1)+2)
    (h : 1<6*r+3+t-s) (ha : corner r s ∈ neighbors (corner (r+1) t)) :
    r+1 ≤ 6*r+3+t-s := by
  rw [adjacent_iff] at ha
  unfold corner at ha
  split_ifs at ha <;> dsimp only at ha <;> omega

private theorem gap {i j : ℕ} (hij : i+1<j) (ha : pos i ∈ neighbors (pos j)) :
    layer j ≤ j-i := by
  have hm := layer_mono (show i ≤ j by omega)
  obtain ⟨hs,he⟩ := span i
  obtain ⟨ht,hf⟩ := span j
  change corner _ (ix i) ∈ neighbors (corner _ (ix j)) at ha
  by_cases h : layer i=layer j
  · rw [h] at he ha
    have H : ix j-ix i=(j:ℤ)-i := by simp [ix,h]
    have hh := gap_side (layer j) (ix i) (ix j) (by positivity) hs hf (by omega) ha
    omega
  by_cases h' : layer j=layer i+1
  · rw [h'] at hf ha
    push_cast at hf ha
    have H : 6*(layer i:ℤ)+3+ix j-ix i=(j:ℤ)-i := by unfold ix; rw [h']; push_cast; ring
    have hh := gap_across (layer i) (ix i) (ix j) (by positivity) hs he ht hf (by omega) ha
    omega
  have hh : (layer i:ℤ)+2 ≤ layer j := by omega
  have hbig : ((layer i:ℤ)+2)^2 ≤ (layer j:ℤ)^2 :=
    pow_le_pow_left₀ (by positivity) hh 2
  have p : 0 ≤ ((layer j:ℤ)-(layer i+2))*((layer j:ℤ)+(layer i+2)-1) := by
    apply mul_nonneg <;> omega
  unfold ix at he ht
  have result : (layer j:ℤ) ≤ (j:ℤ)-i := by nlinarith [Nat.cast_nonneg (α:=ℤ) (layer i)]
  omega

/- Normalize the recurrence and bound its nonnegative additional terms. -/
private noncomputable def q : ℝ := (Real.sqrt 5-1)/2

private theorem q_pos : 0<q := by
  unfold q; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg 5]
private theorem q_lt : q<1 := by
  unfold q; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
private theorem q_eq : q+q^2=1 := by
  unfold q; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
private theorem qphi : q*phi=1 := by
  unfold q phi; nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)]
private noncomputable def b (seed : Bool) (n : ℕ) := (a seed n:ℝ)*q^n
private noncomputable def mass (seed : Bool) (n : ℕ) := b seed (n+1)+q^2*b seed n

private def older (n : ℕ) : Finset ℕ := (range n).filter fun i => pos i ∈ neighbors (pos (n+1))
private noncomputable def error (seed : Bool) (n : ℕ) : ℝ := ∑ i ∈ older n, (a seed i:ℝ)*q^(n+2)

private theorem terms (seed : Bool) (n : ℕ) : a seed (n+2)=a seed (n+1)+a seed n+∑ i ∈ older n, a seed i := by
  rw [a]
  rw [Fin.sum_univ_eq_sum_range (fun i => if pos i ∈ neighbors (pos (n+1)) then a seed i else 0),
      sum_range_succ,if_pos (adjacent_next n)]
  unfold older
  rw [sum_filter]
  omega

private theorem err_pos (seed : Bool) (n : ℕ) : 0 ≤ error seed n := by
  unfold error; apply sum_nonneg; intro i _; exact mul_nonneg (by positivity) (pow_nonneg q_pos.le _)

private theorem normalized (seed : Bool) (n : ℕ) : b seed (n+2)=q*b seed (n+1)+q^2*b seed n+error seed n := by
  unfold b error
  rw [terms, Nat.cast_add,Nat.cast_add,Nat.cast_sum,←sum_mul,pow_succ q (n+1),pow_succ q n]
  ring

private theorem mass_step (seed : Bool) (n : ℕ) : mass seed (n+1)=mass seed n+error seed n := by
  unfold mass
  rw [normalized]
  linear_combination (b seed (n+1))*q_eq

private theorem mass_mono (seed : Bool) : Monotone (mass seed) := by
  apply monotone_nat_of_le_succ
  intro n; rw [mass_step]; linarith [err_pos seed n]

private theorem bpos (seed : Bool) (n : ℕ) : 0 ≤ b seed n := mul_nonneg (by positivity) (pow_nonneg q_pos.le _)

private theorem b_le (seed : Bool) (i j : ℕ) (hij : i ≤ j) : b seed i ≤ mass seed j := by
  cases i with
  | zero =>
    apply le_trans _ (mass_mono seed (Nat.zero_le j))
    cases seed <;> simp [b,mass,a] <;> linarith [q_eq,q_pos]
  | succ i =>
    apply le_trans _ (mass_mono seed (show i ≤ j by omega))
    unfold mass; linarith [mul_nonneg (sq_nonneg q) (bpos seed i)]

private theorem neighbor_card (p : ℤ×ℤ) : (neighbors p).card ≤ 6 := by
  unfold neighbors
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  apply Nat.succ_le_succ
  apply le_trans (card_insert_le _ _)
  simp

private theorem older_card (n : ℕ) : (older n).card ≤ 6 := by
  apply le_trans _ (neighbor_card (pos (n+1)))
  apply card_le_card_of_injOn pos
  · intro i hi; exact (mem_filter.mp hi).2
  · exact inj_pos.injOn

private theorem err_le (seed : Bool) (n : ℕ) : error seed n ≤ 6*q^(layer (n+1))*mass seed n := by
  have hm : 0 ≤ mass seed n := (bpos seed n).trans (b_le seed n n le_rfl)
  have hp : 0 ≤ q^(layer (n+1)) := pow_nonneg q_pos.le _
  calc
    _ ≤ ∑ _i ∈ older n, q^(layer (n+1))*mass seed n := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hz,ha⟩ := mem_filter.mp hi
      have hv : i<n := mem_range.mp hz
      have hg := gap (i:=i) (j:=n+1) (by omega) ha
      have he : (a seed i:ℝ)*q^(n+2)=q^(n+2-i)*b seed i := by
        unfold b
        have Hp : q^(n+2-i)*q^i=q^(n+2) := by rw [←pow_add,show n+2-i+i=n+2 by omega]
        rw [←Hp]
        ring
      rw [he]
      exact mul_le_mul (pow_le_pow_of_le_one q_pos.le q_lt.le (by omega))
        (b_le seed i n (by omega)) (bpos seed i) hp
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul]
      have hc : ((older n).card:ℝ) ≤ 6 := by exact_mod_cast older_card n
      nlinarith only [mul_le_mul_of_nonneg_right hc (mul_nonneg hp hm)]

/- The layer weights and the absolute first differences are summable. -/
private noncomputable def weight (n : ℕ) : ℝ := 6*q^(layer (n+1))
private def enc (n : ℕ) : Σ r : ℕ, Fin (6*r+3) :=
  ⟨layer n,⟨(ix n).toNat,by have h := span n; omega⟩⟩

private theorem enc_inj : Function.Injective enc := by
  intro i j he
  have h₁ := congrArg (fun u : Σ r : ℕ, Fin (6*r+3) => u.1) he
  have h₂ := congrArg (fun u : Σ r : ℕ, Fin (6*r+3) => u.2.val) he
  change layer i=layer j at h₁
  change (ix i).toNat=(ix j).toNat at h₂
  have hi := (span i).1
  have hj := (span j).1
  have h : ix i=ix j := by omega
  unfold ix at h; rw [h₁] at h; omega

private theorem ring_weights :
    Summable (fun r : ℕ => (((6*r+3:ℕ):ℝ)*q^r)) := by
  have A : Summable (fun r : ℕ => 6*((r:ℝ)^1*q^r)) :=
    (summable_pow_mul_geometric_of_norm_lt_one (R:=ℝ) 1
      (by simpa [Real.norm_eq_abs,abs_of_pos q_pos] using q_lt : ‖q‖<1)).mul_left 6
  have B : Summable (fun r : ℕ => 3*q^r) := (summable_geometric_of_lt_one q_pos.le q_lt).mul_left 3
  apply (A.add B).congr
  intro r
  push_cast
  ring

private abbrev Site := Σ r : ℕ, Fin (6*r+3)
private noncomputable def perSite (u : Site) : ℝ := q^u.1

private theorem site_sum : Summable perSite := by
  apply (summable_sigma_of_nonneg (f:=perSite) fun u => pow_nonneg q_pos.le u.1).mpr
  refine ⟨fun r => (hasSum_fintype (fun _ : Fin (6*r+3) => q^r)).summable,?_⟩
  apply ring_weights.congr
  intro r
  simp only [perSite,tsum_fintype,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem weight_sum : Summable weight := by
  have h := site_sum.comp_injective enc_inj
  change Summable (fun n : ℕ => q^(layer n)) at h
  have hs : Summable (fun n : ℕ => q^(layer (n+1))) :=
    (summable_nat_add_iff (f:=fun n => q^(layer n)) 1).mpr h
  exact hs.mul_left 6

private theorem weight_pos (n : ℕ) : 0 ≤ weight n :=
  mul_nonneg (by norm_num) (pow_nonneg q_pos.le _)

private theorem bound_mass (seed : Bool) : ∃ M : ℝ, ∀ n, mass seed n ≤ M := by
  refine ⟨mass seed 0*Real.exp (∑' i, weight i),fun n => ?_⟩
  have A (j : ℕ) : mass seed j ≤ mass seed 0*Real.exp (∑ i ∈ range j, weight i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hm : 0 ≤ mass seed j := (bpos seed j).trans (b_le seed j j le_rfl)
      have w := err_le seed j
      change error seed j ≤ weight j*mass seed j at w
      rw [mass_step,sum_range_succ,Real.exp_add]
      calc
        _ ≤ mass seed j*(1+weight j) := by linarith
        _ ≤ mass seed j*Real.exp (weight j) :=
          mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (weight j)]) hm
        _ ≤ _ := by
          simpa only [mul_assoc] using mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
  apply (A n).trans
  apply mul_le_mul_of_nonneg_left _ ((bpos seed 0).trans (b_le seed 0 0 le_rfl))
  have W : Summable weight := weight_sum
  exact Real.exp_le_exp.mpr (W.sum_le_tsum _ (fun i _ => weight_pos i))

private noncomputable def delta (seed : Bool) (n : ℕ) := b seed (n+1)-b seed n
private theorem delta_step (seed : Bool) (n : ℕ) : |delta seed (n+1)| ≤ q^2*|delta seed n|+error seed n := by
  have hh : delta seed (n+1)= -q^2*delta seed n+error seed n := by
    unfold delta; rw [normalized]
    linear_combination (b seed (n+1))*q_eq
  rw [hh]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (sq_nonneg q),abs_of_nonneg (err_pos seed n)]

private theorem errors_part (seed : Bool) (n : ℕ) : ∑ i ∈ range n, error seed i=mass seed n-mass seed 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih,mass_step]; ring

private theorem delta_sum (seed : Bool) : Summable (delta seed) := by
  obtain ⟨M,hm⟩ := bound_mass seed
  have hq : 0<1-q^2 := by linarith [q_eq,q_pos]
  apply summable_norm_iff.mp
  apply summable_of_sum_range_le (fun i => norm_nonneg (delta seed i))
    (c:=(|delta seed 0|+M-mass seed 0)/(1-q^2))
  intro n
  simp only [Real.norm_eq_abs]
  apply (le_div_iff₀ hq).mpr
  have H := Finset.sum_le_sum (s:=range n) (fun i _ => delta_step seed i)
  rw [sum_add_distrib,←mul_sum,errors_part] at H
  have hshift := sum_range_succ' (fun i => |delta seed i|) n
  rw [sum_range_succ] at hshift
  have hz := abs_nonneg (delta seed n)
  linarith [hm n]

private theorem telescopes (seed : Bool) (n : ℕ) : ∑ i ∈ range n, delta seed i=b seed n-b seed 0 := by
  induction n with
  | zero => simp [b,a]
  | succ n ih => rw [sum_range_succ,ih]; unfold delta; ring

private theorem limit (seed : Bool) : ∃ c : ℝ, 0<c ∧
    Tendsto (fun n : ℕ => (a seed n:ℝ)/phi^n) atTop (𝓝 c) := by
  let c := (∑' n, delta seed n)+b seed 0
  have ht := (delta_sum seed).hasSum.tendsto_sum_nat
  have hb : Tendsto (b seed) atTop (𝓝 c) := by
    simp only [telescopes] at ht
    simpa using ht.add_const (b seed 0)
  have hm : Tendsto (mass seed) atTop (𝓝 (c+q^2*c)) :=
    ((tendsto_add_atTop_iff_nat 1).mpr hb).add (tendsto_const_nhds.mul hb)
  have h0 : 0 < mass seed 0 := by cases seed <;> simp [mass,b,a] <;> linarith [q_eq,q_pos]
  have hbound : mass seed 0 ≤ c+q^2*c := ge_of_tendsto' hm fun n => mass_mono seed (Nat.zero_le n)
  have hc : 0<c := by
    by_contra! hc
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg q) hc,q_pos]
  refine ⟨c,hc,?_⟩
  have hp : q=phi⁻¹ := eq_inv_of_mul_eq_one_left qphi
  change Tendsto (fun n => (a seed n:ℝ)*q^n) atTop (𝓝 c) at hb
  simpa only [hp,inv_pow,div_eq_mul_inv] using hb

/-- The one seed: `a true n / phi^(n+1)` tends to a positive constant. -/
theorem finish_true : ∃ c : ℝ, 0 < c ∧
    Tendsto (fun n : ℕ => (a true n : ℝ) / phi ^ (n + 1)) atTop (𝓝 c) := by
  obtain ⟨c, hc, h⟩ := limit true
  have hp : 0 < phi := by unfold phi; positivity
  exact ⟨c / phi, div_pos hc hp, by simpa only [pow_succ, div_mul_eq_div_div] using h.div_const phi⟩

/- A bound on a tail of weights gives a numerical enclosure. -/

end HexSpiral

theorem OMA.solution : type_of% @OMA.S_oeis_a094925.main := by
  obtain ⟨c, hc, h⟩ := HexSpiral.finish_true
  refine ⟨c, hc, ?_⟩
  have h2 := h.comp (Filter.tendsto_sub_atTop_nat 1)
  refine h2.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  simp only [Function.comp, OMA.S_oeis_a094925.A094925, Nat.sub_add_cancel hn]
