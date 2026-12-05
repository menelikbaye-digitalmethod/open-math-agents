import OMAReductions.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1
import Mathlib

open Finset
namespace AnchorScale
private theorem square_scale_aux (x c : ℕ) : x^2*c ≤ (x*(c+1))^2 := by
  rw [mul_pow]
  exact Nat.mul_le_mul_left _ (by nlinarith only [Nat.zero_le (c^2)] : c≤(c+1)^2)


set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem parameters (s C:ℕ) :
    ∃K N:ℕ,∀ t b:ℕ, N≤t → b^2≤C*t →
    ∃q m:ℕ,0<q ∧ 0 < m ∧ t≤K*q^8 ∧
      ∀ M D A A':ℕ, M*q^4≤3*t → D*m≤6*t*(32*b*q^4+128*q^8) →
        A≤A'+t*(2*m)+D*t+M*t → t^2≤2*s*A → t^2≤4*s*A' := by
  let U:=64*(s+1)
  let L:=1000*U^2
  let H:=(L*(C+1))^2
  let Q:=3*U
  let N:=H*Q^8
  have up : 0<U := by dsimp [U]; positivity
  have lp : 0<L := by dsimp [L]; positivity
  have hp : 0<H := by dsimp [H]; positivity
  have qp : 0<Q := by dsimp [Q]; positivity
  refine ⟨256*H,N,?_⟩
  intro t b ht ratio
  have base : H*Q^8≤t := ht
  have Qle : Q≤Q^8 := by simpa using (Nat.pow_le_pow_right qp (by decide:1≤8))
  have Qt : Q≤t := by have hh:=Nat.mul_le_mul_right (Q^8) (show 1≤H from hp); omega
  let q:=Nat.findGreatest (fun j=>H*j^8≤t) t
  have large : Q≤q := Nat.le_findGreatest Qt base
  have qpos : 0<q := qp.trans_le large
  have tpos : 0<t := qp.trans_le Qt
  have admiss : H*q^8≤t := Nat.findGreatest_spec (P:=fun j=>H*j^8≤t) Qt base
  have upper : t≤H*(q+1)^8 := by
    by_cases h:q+1≤t
    · have hn : ¬H*(q+1)^8≤t := Nat.findGreatest_is_greatest (P:=fun j=>H*j^8≤t) (by change q<q+1; omega) h
      omega
    · have qe : q+1≤(q+1)^8 := by simpa using (Nat.pow_le_pow_right (by omega:0<q+1) (by decide:1≤8))
      have hh:=Nat.mul_le_mul_right ((q+1)^8) (show 1≤H from hp)
      omega
  have window:t≤256*H*q^8 := calc
    t ≤ H*(q+1)^8 := upper
    _ ≤ H*(2*q)^8 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 8)
    _ = _ := by ring
  let m:=t/U+1
  have mp : 0 < m := Nat.zero_lt_succ _
  have tlo : t≤U*m := by
    have h:=Nat.mod_lt t up
    have e:=Nat.mod_add_div t U
    dsimp [m]; rw [Nat.mul_add,mul_one];omega
  have Ule : U≤t := (show U≤Q by change U≤3*U;omega).trans Qt
  have mlo : m*U≤2*t := by
    have h:=Nat.div_mul_le_self t U
    dsimp [m]; rw [Nat.add_mul,one_mul];omega
  have ll : L^2*C≤H := square_scale_aux L C
  have hb : L*(b*q^4)≤t := by
    apply le_of_pow_le_pow_left₀ (n:=2) (by decide) (Nat.zero_le _)
    calc (L*(b*q^4))^2 = L^2 * b^2 * q^8 := by ring
         _ ≤ L^2*(C*t)*q^8 := by gcongr
         _ = (L^2*C*q^8)*t := by ring
         _ ≤ (H*q^8)*t := by gcongr
         _ ≤ t^2 := by rw [pow_two];gcongr
  have lh : L≤H := by
    have h1:=Nat.mul_le_mul_left L (by omega:1≤L)
    have h2:=Nat.mul_le_mul_left L (show 1≤C+1 by omega)
    change _≤(L*(C+1))^2
    apply le_trans (show L≤L^2 by nlinarith only [h1])
    exact Nat.pow_le_pow_left (by omega) _
  have hq8 : L*q^8≤t := (Nat.mul_le_mul_right _ lh).trans admiss
  have err : L*(32*b*q^4+128*q^8)≤160*t := by
    calc _ = 32*(L*(b*q^4))+128*(L*q^8) := by ring
         _ ≤ 32*t+128*t := by gcongr
         _ = _ := by ring
  have q4 : 3*U≤q^4 := large.trans (by simpa using (Nat.pow_le_pow_right qpos (by decide:1≤4)))
  refine ⟨q,m,qpos,mp,window,?_⟩
  intro M D A F hM hD rem dense
  have hMt : M*U≤t := by
    apply Nat.le_of_mul_le_mul_left (a:=M*U) (b:=t) (c:=3) _ (by decide:0<3)
    calc 3*(M*U) = M*(3*U) := by ring
         _ ≤ M*q^4 := by gcongr
         _ ≤ _ := hM
  have hDt : D*U≤t := by
    apply Nat.le_of_mul_le_mul_right (a:=D*U) (b:=t) (c:=m*L) _ (Nat.mul_pos mp lp)
    calc D*U*(m*L) = U*((D*m)*L) := by ring
         _ ≤ U*((6*t*(32*b*q^4+128*q^8))*L) := by gcongr
         _ = (6*U*t)*(L*(32*b*q^4+128*q^8)) := by ring
         _ ≤ (6*U*t)*(160*t) := by gcongr
         _ = (960*U*t)*t := by ring
         _ ≤ (960*U*t)*(U*m) := by gcongr
         _ = 960*(U^2*m*t) := by ring
         _ ≤ 1000*(U^2*m*t) := Nat.mul_le_mul_right _ (by decide:960≤1000)
         _ = t*(m*L) := by change _=t*(m*(1000*U^2));ring
  have small : 4*s*(2*m+D+M)≤t := by
    have tot : U*(2*m+D+M)≤6*t := by nlinarith only [mlo,hDt,hMt]
    have u:6*(4*s)≤U := by dsimp [U];omega
    have heavy := Nat.mul_le_mul_right (2*m+D+M) u
    nlinarith only [tot,heavy]
  have loss : 4*s*A≤4*s*F+t^2 := calc
    _ ≤ 4*s*(F+t*(2*m)+D*t+M*t) := Nat.mul_le_mul_left _ rem
    _ = 4*s*F+(4*s*(2*m+D+M))*t := by ring
    _ ≤ 4*s*F+t^2 := by rw [pow_two]; gcongr
  nlinarith only [loss,dense]

end AnchorScale

/-!
# Two rounds of secant intersections

The finite extraction and the remaining incidence estimate use the family of original
four-point lines. In the restricted configurations, a first set G generates M and
two different M-secants from that family recover each retained point. At fixed s, C
and K, the inequalities imply |G| = O(t^(3/8)) and |M| = O(sqrt(t)), where t = |T|.

PR 72328 supplies the parent and its pair-count estimates. PRs 49069 and 80030 study
disjoint anchor roles. PR 50810 studies algebraic dependence after deleting anchors.
The present restriction concerns the size of a seed for two successive rounds.
-/
namespace OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
open EuclideanGeometry Finset
open scoped Classical
/-- Finite two-round extraction, with explicit costs for the seed, intermediate marks, failures and discarded lines. -/
def H1 : Prop :=

  let generated (G : Finset ℝ²) (x : ℝ²) := ∃a∈G,∃b∈G,∃c∈G,∃d∈G,
    a≠b ∧ c≠d ∧ line[ℝ,a,b]≠line[ℝ,c,d] ∧ x∈line[ℝ,a,b] ∧ x∈line[ℝ,c,d]
  let secant (M : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    ∃y∈M,∃z∈M,y≠z ∧ y∈L ∧ z∈L
  let recovered (A : Finset (AffineSubspace ℝ ℝ²)) (M : Finset ℝ²) (x : ℝ²) :=
    ∃L∈A,∃K∈A,L≠K ∧ x∈L ∧ x∈K ∧ secant M L ∧ secant M K
  ∀ (T B : Finset ℝ²) (A : Finset (AffineSubspace ℝ ℝ²)) (q m : ℕ),
    0 < q → 0 < m → B.Nonempty → NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T →
    (∀x∈T \ B, generated B x) →
    (∀L∈A,L∈linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²)) →
    (∀L∈A,∀b∈B,b∉L) →
    ∃G⊆B,∃M⊆T \ B,∃A'⊆A,∃D : Finset ℝ²,
      G.card*q ≤ 3*B.card ∧ M.card*q^4 ≤ 3*T.card ∧
      D.card*m ≤ 6*T.card*(32*B.card*q^4+128*q^8) ∧
      A.card ≤ A'.card+T.card*(2*m)+D.card*T.card+M.card*T.card ∧
      (∀z∈M,generated G z) ∧ (∀L∈A',∀x∈T,x∈L → x∉M ∧ recovered A M x)

/-- Sparsity for two successive secant intersections with a seed of order at most t^(3/8). -/
def H2 : Prop :=

  let generated (G : Finset ℝ²) (x : ℝ²) := ∃a∈G,∃b∈G,∃c∈G,∃d∈G,
    a≠b ∧ c≠d ∧ line[ℝ,a,b]≠line[ℝ,c,d] ∧ x∈line[ℝ,a,b] ∧ x∈line[ℝ,c,d]
  let secant (M : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) :=
    ∃y∈M,∃z∈M,y≠z ∧ y∈L ∧ z∈L
  let recovered (A : Finset (AffineSubspace ℝ ℝ²)) (M : Finset ℝ²) (x : ℝ²) :=
    ∃L∈A,∃K∈A,L≠K ∧ x∈L ∧ x∈K ∧ secant M L ∧ secant M K
  ∀ s C K : ℕ, 8 ≤ s → 5 ≤ C → ∃ N : ℕ, ∀ T B : Finset ℝ², N ≤ T.card →
    NonCollinearFor 5 (T : Set ℝ²) → B ⊆ T → 4 * T.card < B.card ^ 2 → B.card ^ 2 ≤ C * T.card →
    (∀ p ∈ T, p ∈ B ∨ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, ∃ d ∈ B,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d]) →
    (∀ G ⊆ B,
      let U := T.filter fun p => ¬ (p ∈ G ∨ ∃ a ∈ G, ∃ b ∈ G, ∃ c ∈ G, ∃ d ∈ G,
        a ≠ b ∧ c ≠ d ∧ line[ℝ, a, b] ≠ line[ℝ, c, d] ∧
        p ∈ line[ℝ, a, b] ∧ p ∈ line[ℝ, c, d])
      (∀ L ∈ linesWithPointsFor 4 (T : Set ℝ²),
        3 ≤ ((T.filter fun p => p ∈ L).filter (fun p => p ∉ U)).card →
        ∃ a ∈ G, ∃ b ∈ G, a ≠ b ∧ line[ℝ, a, b] = L) →
      T.card ^ 2 ≤ s * U.card ^ 2) →
    ∀ A : Finset (AffineSubspace ℝ ℝ²),
      (∀ L ∈ A, L ∈ linesWithPointsFor 4 ((T \ B : Finset ℝ²) : Set ℝ²) ∧ ∀ b ∈ B, b ∉ L) →
      T.card ^ 2 ≤ 4 * s * (linesWithPointsFor 2 ((T \ B : Finset ℝ²) : Set ℝ²)).ncard →
      6 * T.card ^ 2 ≤ s * ((T \ B).card * ((T \ B).card - 1)) →
      ∀ (G M : Finset ℝ²) (A' : Finset (AffineSubspace ℝ ℝ²)) (q : ℕ),
      0 < q → T.card ≤ K*q^8 → G⊆B → M⊆T \ B → A'⊆A →
      G.card*q ≤ 3*B.card → M.card*q^4 ≤ 3*T.card →
      (∀z∈M,generated G z) → (∀L∈A',∀x∈T,x∈L → x∉M ∧ recovered A M x) →
      4*s*A'.card < T.card^2

theorem main : H1 → H2 → OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1.H2 := by
  classical
  intro ext sparse s C hs hC
  obtain ⟨K,N,params⟩:=AnchorScale.parameters s C
  obtain ⟨n,sparse_at⟩:=sparse s C K hs hC
  refine ⟨max N n,?_⟩
  intro T B hT nc sub lower upper gen hered A rich mel pairs
  by_contra! dense
  obtain ⟨q,m,hq,hm,range,close⟩:=params T.card B.card ((le_max_left ..).trans hT) upper
  have bpos : B.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    have hzero : B.card = 0 := Nat.eq_zero_of_le_zero hz
    rw [hzero] at lower
    simpa using lower
  obtain ⟨G,hGB,M,hM,A',hA,D,cg,cm,cd,loss,first,second⟩:=
    ext T B A q m hq hm bpos nc sub (fun x hx=>(gen x (mem_sdiff.mp hx).1).resolve_left (mem_sdiff.mp hx).2)
      (fun L h=>(rich L h).1) (fun L h=>(rich L h).2)
  have retained:= close M.card D.card A.card A'.card cm cd loss dense
  have small:=sparse_at T B ((le_max_right ..).trans hT) nc sub lower upper gen hered A rich mel pairs
    G M A' q hq range hGB hM hA cg cm first second
  omega
end OMA.R_Erdos101_erdos_101_R3_H2_R2_H2_R3_H2_R2_H2_R1_H2_R2_H2_R1_H2_R1
