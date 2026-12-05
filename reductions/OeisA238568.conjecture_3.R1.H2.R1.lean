import OMAReductions.R_OeisA238568_conjecture_3_R1

-- Reduction OeisA238568.conjecture_3.R1.H2.R1 of step OeisA238568.conjecture_3.R1.H2
-- Credit: @git-xuan

open Finset Real
namespace OMA.R_OeisA238568_conjecture_3_R1_H2_R1



theorem rank_iff {t j : ℕ} :
    Nat.primeCounting t=j+1 ↔ (Nat.nth Nat.Prime j)≤t ∧ t<(Nat.nth Nat.Prime (j+1)) := by
  have lo := Nat.count_le_iff_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime (a:=t+1) (b:=j)
  have hi := Nat.count_le_iff_le_nth (p:=Nat.Prime) Nat.infinite_setOfPred_prime (a:=t+1) (b:=j+1)
  change Nat.count Nat.Prime (t+1)=j+1 ↔ _
  omega

theorem edge_lt (j : ℕ) : (Nat.nth Nat.Prime j-1) < (Nat.nth Nat.Prime (j+1)-1) := by
  have le := Nat.add_two_le_nth_prime j
  have lt := Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.lt_succ_self j)
  have lo : 1≤(Nat.nth Nat.Prime j) := by change j+2≤(Nat.nth Nat.Prime j) at le; omega
  change (Nat.nth Nat.Prime j)<(Nat.nth Nat.Prime (j+1)) at lt
  have a := Nat.sub_add_cancel lo
  have b := Nat.sub_add_cancel (lo.trans lt.le)
  omega

theorem hit_iff {n j : ℕ} (hn : 0<n) :
    (Nat.nth Nat.Prime j-1)/n < (Nat.nth Nat.Prime (j+1)-1)/n ↔ ∃ k, Nat.primeCounting (k*n)=j+1 := by
  have p0 := Nat.add_two_le_nth_prime j
  have p1 := Nat.add_two_le_nth_prime (j+1)
  change j+2≤(Nat.nth Nat.Prime j) at p0
  change j+1+2≤(Nat.nth Nat.Prime (j+1)) at p1
  constructor
  · intro h
    let k := (Nat.nth Nat.Prime j-1)/n+1
    have L : (Nat.nth Nat.Prime j-1)<k*n := (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
    have R : k*n≤(Nat.nth Nat.Prime (j+1)-1) := (Nat.le_div_iff_mul_le hn).mp h
    exact ⟨k,rank_iff.mpr (by omega)⟩
  · rintro ⟨k,H⟩
    obtain ⟨lo,hi⟩ := rank_iff.mp H
    have a : (Nat.nth Nat.Prime j-1)/n<k := (Nat.div_lt_iff_lt_mul hn).mpr (by omega)
    have b : k≤(Nat.nth Nat.Prime (j+1)-1)/n := (Nat.le_div_iff_mul_le hn).mpr (by omega)
    omega

/-- Exact discrete integral. The right endpoints' remainders are the only rounding loss. -/
theorem mass_identity (s : Finset ℕ) (n : ℕ) :
    n * ∑ j ∈ s, ((Nat.nth Nat.Prime (j+1)-1)/n-(Nat.nth Nat.Prime j-1)/n) + ∑ j ∈ s, (Nat.nth Nat.Prime (j+1)-1)%n =
    (∑ j ∈ s, ((Nat.nth Nat.Prime (j+1)-1)-(Nat.nth Nat.Prime j-1))) + ∑ j ∈ s, (Nat.nth Nat.Prime j-1)%n := by
  rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have le := (edge_lt j).le
  have d := Nat.div_le_div_right (c:=n) le
  have e1 := Nat.mod_add_div ((Nat.nth Nat.Prime j-1)) n
  have e2 := Nat.mod_add_div ((Nat.nth Nat.Prime (j+1)-1)) n
  have cancel := Nat.sub_add_cancel le
  have md := Nat.mul_le_mul_left n d
  have mc := Nat.sub_add_cancel md
  rw [Nat.mul_sub]
  omega

theorem witness_of_mass {n : ℕ} (hn : 1<n) (s : Finset ℕ)
    (valid : ∀ j ∈ s, n≤(Nat.nth Nat.Prime j) ∧ (Nat.nth Nat.Prime (j+1))≤n*(n-1)+1 ∧ (n^2+j).Prime)
    (bias : (∑ j ∈ s, (Nat.nth Nat.Prime (j+1)-1)%n) <
      (∑ j ∈ s, ((Nat.nth Nat.Prime (j+1)-1)-(Nat.nth Nat.Prime j-1))) + ∑ j ∈ s, (Nat.nth Nat.Prime j-1)%n) :
    ∃ k : ℕ, 0<k ∧ k<n ∧ Nat.Prime (n^2+Nat.primeCounting (k*n)-1) := by
  have ex : ∃ j ∈ s, (Nat.nth Nat.Prime j-1)/n < (Nat.nth Nat.Prime (j+1)-1)/n := by
    by_contra! none
    have zero : (∑ j ∈ s, ((Nat.nth Nat.Prime (j+1)-1)/n-(Nat.nth Nat.Prime j-1)/n))=0 :=
      sum_eq_zero fun j hj => Nat.sub_eq_zero_of_le (none j hj)
    have eq := mass_identity s n
    rw [zero,mul_zero,zero_add] at eq
    omega
  obtain ⟨j,hj,hit⟩ := ex
  obtain ⟨k,rank⟩ := (hit_iff (by omega : 0<n)).mp hit
  obtain ⟨lo,hi⟩ := rank_iff.mp rank
  obtain ⟨minP,maxP,pr⟩ := valid j hj
  have pos : 0<k := by
    by_contra! hh
    have eq : k=0 := by omega
    rw [eq,zero_mul] at lo
    omega
  have cap : k*n≤(n-1)*n := by rw [Nat.mul_comm (n-1)]; omega
  have kn := Nat.le_of_mul_le_mul_right cap (by omega : 0<n)
  exact ⟨k,pos,by omega,by rw [rank,show n^2+(j+1)-1=n^2+j by omega]; exact pr⟩




private theorem logs {N : ℝ} (hn : 100≤N) :
    4≤log (N^2+N) ∧ log (N^2+N)≤N/4 := by
  have hlog : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have lmax : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have positive : 0<N^2+N := by positivity
  have a := Real.log_le_log (by norm_num : (0:ℝ)<2^8) (show (2:ℝ)^8≤N^2+N by nlinarith)
  rw [Real.log_pow] at a
  have b := Real.log_le_log positive (show N^2+N≤(N+1)^2 by nlinarith)
  rw [Real.log_pow] at b
  have c := Real.log_le_sub_one_of_pos (show 0<(N+1)/16 by positivity)
  rw [Real.log_div (by linarith) (by norm_num),show (16:ℝ)=2^4 by norm_num,Real.log_pow] at c
  constructor <;> norm_num at * <;> linarith

/-- If a prime lies in Dusart's interval after n²+n, its offset is an interior prime index. -/
theorem room {n q : ℕ} (hn : 100<n) (hq : n^2+n<q)
    (top : (q:ℝ)≤(n^2+n : ℕ)*(1+1/(2*Real.log (n^2+n : ℕ)^2))) :
    q-n^2+2≤Nat.primeCounting (n*(n-1)) := by
  let r := n*(n-1)
  let N : ℝ := n
  let X := N^2+N
  let L := Real.log X
  have nn : (100:ℝ)≤N := by dsimp [N]; exact_mod_cast hn.le
  have xcast : (↑(n^2+n) : ℝ)=X := by push_cast; rfl
  have rcast : (r:ℝ)=N^2-N := by
    dsimp [r,N]
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
    ring
  obtain ⟨lmin,lmax⟩ := logs nn
  change 4≤L at lmin
  change L≤N/4 at lmax
  have lh : 0<L := by linarith
  have xx : 0<X := by dsimp [X]; positivity
  have rr : (1:ℝ)<r := by rw [rcast]; nlinarith
  have lR := Real.log_pos rr
  have Xr : (r:ℝ)+1≤X := by rw [rcast]; dsimp [X]; nlinarith
  have logsmall : Real.log (r:ℝ)≤L := Real.log_le_log (by linarith) (by linarith)
  have logsmall' : Real.log ((r:ℝ)+1)≤L := Real.log_le_log (by linarith) Xr
  have ch := (div_le_iff₀ lR).mp (Chebyshev.pi_ge r)
  have hlog : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have HC : (r:ℝ) ≤ 2*L*((Nat.primeCounting r:ℝ)+1) := by
    nlinarith [mul_le_mul_of_nonneg_left hlog (by positivity : (0:ℝ)≤r),
      mul_le_mul_of_nonneg_left logsmall (by positivity : (0:ℝ)≤Nat.primeCounting r)]
  have size : 2*(N+3)*L+X/4≤(r:ℝ) := by
    rw [rcast]; dsimp only [X]
    nlinarith [mul_nonneg (by linarith : 0≤N+3) (sub_nonneg.mpr lmax)]
  have rel : 2*L*(X/(2*L^2))≤X/4 := by
    calc
      _ = X/L := by field_simp <;> ring
      _ ≤ X/4 := by apply (div_le_div_iff₀ lh (by norm_num : (0:ℝ)<4)).mpr; nlinarith [mul_nonneg xx.le (sub_nonneg.mpr lmin)]
  have cnt : N+2+X/(2*L^2) ≤ (Nat.primeCounting r:ℝ) := by
    apply le_of_mul_le_mul_left (a:=2*L) _ (by positivity)
    linarith only [show 2*L*(N+2+X/(2*L^2))=2*(N+3)*L+2*L*(X/(2*L^2))-2*L by ring,
      rel,size,HC,show 2*L*((Nat.primeCounting r:ℝ)+1)=2*L*(Nat.primeCounting r:ℝ)+2*L by ring]
  rw [xcast] at top
  have cap : (q:ℝ) ≤ X + X/(2*L^2) := by
    simpa only [mul_add,mul_one,mul_one_div] using top
  have natB : q+2 ≤ n^2+Nat.primeCounting r := by
    have h : (q:ℝ)+2 ≤ (n:ℝ)^2+Nat.primeCounting r := by dsimp [X,N] at cap cnt; linarith
    exact_mod_cast h
  change q-n^2+2≤Nat.primeCounting r
  omega

/-- The integer-input case of Dusart's short-interval theorem, thesis Theorem 1.9. -/
def H1 : Prop :=
  ∀ x : ℕ, 3275≤x → ∃ q : ℕ, q.Prime ∧ x<q ∧
    (q:ℝ)≤(x:ℝ)*(1+1/(2*Real.log (x:ℝ)^2))

/-- Over complete prime gaps selected by their shifted zero-based indices, the endpoint
remainders lose at most half the total length of the selected gaps. -/
def H2 : Prop :=
  ∀ n : ℕ, 100<n →
    let s := (Finset.range (Nat.primeCounting (n*(n-1))+1)).filter (fun j =>
      n≤(Nat.nth Nat.Prime j) ∧ (Nat.nth Nat.Prime (j+1))≤n*(n-1)+1 ∧ (n^2+j).Prime)
    2*(∑ j ∈ s, (Nat.nth Nat.Prime (j+1)-1)%n) ≤
      2*(∑ j ∈ s, (Nat.nth Nat.Prime j-1)%n) + ∑ j ∈ s, ((Nat.nth Nat.Prime (j+1)-1)-(Nat.nth Nat.Prime j-1))

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R1.H2 := by
  intro short drift n hn
  obtain ⟨q,qp,hq,upper⟩ := short (n^2+n) (by nlinarith)
  let j := q-n^2
  have cap := room hn hq upper
  let r := n*(n-1)
  change j+2≤Nat.primeCounting r at cap
  let s := (Finset.range (Nat.primeCounting r+1)).filter (fun j =>
    n≤(Nat.nth Nat.Prime j) ∧ (Nat.nth Nat.Prime (j+1))≤r+1 ∧ (n^2+j).Prime)
  have good (u : ℕ) (hu : u ∈ s) : n≤(Nat.nth Nat.Prime u) ∧ (Nat.nth Nat.Prime (u+1))≤n*(n-1)+1 ∧ (n^2+u).Prime :=
    (Finset.mem_filter.mp hu).2
  have sj : j ∈ s := by
    have jp := Nat.add_two_le_nth_prime j
    change j+2≤(Nat.nth Nat.Prime j) at jp
    have upr := Nat.nth_lt_of_lt_count (p:=Nat.Prime) (n:=r+1) (k:=j+1)
      (show j+1<Nat.primeCounting r by omega)
    change (Nat.nth Nat.Prime (j+1))<r+1 at upr
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),?_,upr.le,?_⟩
    · have jlo : n ≤ j := by dsimp [j]; omega
      exact jlo.trans (by omega)
    · rwa [show n^2+j=q by dsimp [j]; omega]
  have one : 0<(∑ u ∈ s, ((Nat.nth Nat.Prime (u+1)-1)-(Nat.nth Nat.Prime u-1))) := by
    have le := Finset.single_le_sum (f:=fun u => (Nat.nth Nat.Prime (u+1)-1)-(Nat.nth Nat.Prime u-1))
      (fun _ _ => Nat.zero_le _) sj
    exact lt_of_lt_of_le (Nat.sub_pos_of_lt (edge_lt j)) le
  have d := drift n hn
  change 2*(∑ u ∈ s,(Nat.nth Nat.Prime (u+1)-1)%n)≤2*(∑ u ∈ s,(Nat.nth Nat.Prime u-1)%n)+∑ u ∈ s,((Nat.nth Nat.Prime (u+1)-1)-(Nat.nth Nat.Prime u-1)) at d
  exact witness_of_mass (by omega) s good (by omega)
end OMA.R_OeisA238568_conjecture_3_R1_H2_R1
