import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The first two new ordinary primes in the 4111 branch and the cost of an isolated factor of the binary seed. -/


/- Finite and geometric envelopes for the pure 257-adic leaves. -/

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (fiber_bound zleaf_bound two_pow_mul_pow_of_odd_primes_eq)

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

private theorem truncated_fiber {u d : ℕ} (hu : 0 < u) (hd : 3 ≤ 2^d*u)
    (Q S : Finset ℕ) (β : ℕ → ℚ) (hprime : ∀ p∈Q, p.Prime)
    (hshape : ∀ p∈Q, ∃ k : ℕ, 1≤k ∧ p+1=2^k*u)
    (hb : ∀ p∈Q, 0 ≤ β p ∧ β p ≤ ((p : ℚ)+1)/((p : ℚ)-1))
    (h1 : ∀ p∈S, 1≤β p)
    (table : ∀ k : Fin (d+1), 1≤k.val → (2^k.val*u-1).Prime → 2^k.val*u-1∈S) :
    ∏ p∈Q, β p ≤ (∏ p∈S, β p)*((2^d*u : ℕ) : ℚ)/(((2^d*u : ℕ) : ℚ)-2) := by
  classical
  let X := Q.filter (fun p => p<2^d*u)
  let Y := Q.filter (fun p => ¬p<2^d*u)
  have hx : X ⊆ S := by
    intro q hq
    obtain ⟨hqQ,hl⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,hk,qe⟩ := hshape q hqQ
    have hle : k ≤ d := by
      by_contra! bad
      have hp : 2^d < (2:ℕ)^k := Nat.pow_lt_pow_right (by decide) bad
      have := Nat.mul_lt_mul_of_pos_right hp hu
      omega
    have eq : 2^k*u-1=q := by omega
    simpa only [eq] using table ⟨k,by omega⟩ hk (eq.symm ▸ hprime q hqQ)
  have small := Finset.prod_le_prod_of_subset_of_one_le (f := β) hx
    (fun p hp => (h1 p (hx hp)).trans' (by norm_num)) (fun p hp _ => h1 p hp)
  have big : ∏ p∈Y, β p ≤ ((2^d*u : ℕ) : ℚ)/(((2^d*u : ℕ) : ℚ)-2) := by
    refine (Finset.prod_le_prod (g := fun p : ℕ => ((p:ℚ)+1)/((p:ℚ)-1))
      (fun p hp => (hb p (Finset.mem_filter.mp hp).1).1)
      (fun p hp => (hb p (Finset.mem_filter.mp hp).1).2)).trans (fiber_bound hd Y ?_)
    intro q hq
    obtain ⟨hqQ,hge⟩ := Finset.mem_filter.mp hq
    obtain ⟨k,hk,qe⟩ := hshape q hqQ
    have hh : d<k := by
      by_contra! bad
      have := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) bad)
      omega
    refine ⟨k-d,by omega,?_⟩
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hh.le, qe]
  rw [← Finset.prod_filter_mul_prod_filter_not Q (fun p => p<2^d*u), mul_div_assoc]
  exact mul_le_mul small big (Finset.prod_nonneg (fun p hp => (hb p (Finset.mem_filter.mp hp).1).1))
    (Finset.prod_nonneg (fun p hp => le_trans (by norm_num) (h1 p hp)))

private theorem prime_table {n : ℕ} {S W : Finset ℕ} (hp : n.Prime)
    (hc : n∈S ∨ n<2 ∨ ∃b∈W, 1<b ∧ b<n ∧ b∣n) : n∈S := by
  rcases hc with h | lo | ⟨b,_,lo,hi,db⟩
  · exact h
  · exact (not_lt_of_ge hp.two_le lo).elim
  · have := (Nat.dvd_prime hp).mp db
    omega

private theorem small_0 : ∀ k : Fin 27, 1≤k.val → (2^k.val*1-1).Prime →
    2^k.val*1-1∈({3,7,31,127,8191,131071,524287} : Finset ℕ) := by
  have cert : ∀k:Fin 27, 1≤k.val →
      2^k.val*1-1∈({3,7,31,127,8191,131071,524287}:Finset ℕ) ∨ 2^k.val*1-1<2 ∨
      ∃b∈({3,7,23,47,31}:Finset ℕ), 1<b ∧ b<2^k.val*1-1 ∧ b∣2^k.val*1-1 := by decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

private theorem small_1 : ∀ k : Fin 16, 1≤k.val → (2^k.val*257-1).Prime →
    2^k.val*257-1∈({4111,16447,263167} : Finset ℕ) := by
  have cert : ∀k:Fin 16, 1≤k.val →
      2^k.val*257-1∈({4111,16447,263167}:Finset ℕ) ∨ 2^k.val*257-1<2 ∨
      ∃b∈({3,13,11,29}:Finset ℕ), 1<b ∧ b<2^k.val*257-1 ∧ b∣2^k.val*257-1 := by decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

private theorem small_2 : ∀ k : Fin 13, 1≤k.val → (2^k.val*66049-1).Prime →
    2^k.val*66049-1∈({528391,2113567} : Finset ℕ) := by
  have cert : ∀k:Fin 13, 1≤k.val →
      2^k.val*66049-1∈({528391,2113567}:Finset ℕ) ∨ 2^k.val*66049-1<2 ∨
      ∃b∈({7,3,41,743}:Finset ℕ), 1<b ∧ b<2^k.val*66049-1 ∧ b∣2^k.val*66049-1 := by decide +kernel
  exact fun k hk hp => prime_table hp (cert k hk)

/-- Explicit treatment of the three lowest 257-adic fibers of the pure leaves. -/
theorem leaf_envelope (L : Finset ℕ) (β : ℕ → ℚ) (hp : ∀p∈L, p.Prime ∧ p≠2)
    (pure : ∀p∈L, ∀r : ℕ, r.Prime → r≠2 → r∣p+1 → r=257)
    (hb : ∀p∈L, 0≤β p ∧ β p≤((p : ℚ)+1)/((p : ℚ)-1))
    (h1 : ∀ p∈({3,7,31,127,8191,131071,524287,4111,16447,263167,528391,2113567}:Finset ℕ), 1≤β p) :
    ∏ p∈L, β p ≤
      ((∏ p∈({3,7,31,127,8191,131071,524287}:Finset ℕ), β p) * 67108864/67108862) *
      (((∏ p∈({4111,16447,263167}:Finset ℕ), β p) * 8421376/8421374) *
       (((∏ p∈({528391,2113567}:Finset ℕ), β p) * 270536704/270536702) * (16974593/16974590))) := by
  classical
  have forms (p : ℕ) (h : p∈L) : ∃ k j : ℕ, 1≤k ∧ p+1=2^k*257^j := by
    obtain ⟨k,j,eq⟩ := two_pow_mul_pow_of_odd_primes_eq (z:=257) (M:=p+1) (by omega) (pure p h)
    refine ⟨k,j,?_,eq⟩
    by_contra! bad
    have hk : k=0 := by omega
    rw [hk,pow_zero,one_mul] at eq
    have oddp := (hp p h).1.odd_of_ne_two (hp p h).2
    obtain ⟨x,hx⟩ := oddp
    obtain ⟨y,hy⟩ := Odd.pow (by decide : Odd (257:ℕ)) (n:=j)
    omega
  choose! K J hKJ using forms
  let f := fun p => min 3 (J p)
  let Q := fun j : ℕ => L.filter (fun p => f p=j)
  have inL {j p} (h : p∈Q j) : p∈L := (Finset.mem_filter.mp h).1
  have one {S : Finset ℕ} (hs : S ⊆ {3,7,31,127,8191,131071,524287,4111,16447,263167,528391,2113567}) :
      ∀p∈S, 1≤β p := fun p h => h1 p (hs h)
  have low {j u d : ℕ} (hj : j<3) (hu : 257^j=u) (hd : 3≤2^d*u)
      (S : Finset ℕ) (hs : S ⊆ {3,7,31,127,8191,131071,524287,4111,16447,263167,528391,2113567})
      (table : ∀k : Fin (d+1), 1≤k.val → (2^k.val*u-1).Prime → 2^k.val*u-1∈S) :=
    truncated_fiber (d:=d) (u:=u) (hu ▸ (by positivity : 0<(257:ℕ)^j)) hd (Q j) S β
      (fun p h => (hp p (inL h)).1) (by
        intro p h
        have hg := (Finset.mem_filter.mp h).2
        change min 3 (J p) = j at hg
        have eq : J p=j := by omega
        exact ⟨K p,(hKJ p (inL h)).1, by simpa [eq,hu] using (hKJ p (inL h)).2⟩)
      (fun p h => hb p (inL h)) (one hs) table
  have a0 := low (j:=0) (u:=1) (d:=26) (by decide) (by decide) (by decide) _ (by decide) small_0
  have a1 := low (j:=1) (u:=257) (d:=15) (by decide) (by decide) (by decide) _ (by decide) small_1
  have a2 := low (j:=2) (u:=66049) (d:=12) (by decide) (by decide) (by decide) _ (by decide) small_2
  have a3 : ∏p∈Q 3, β p ≤ (16974593/16974590:ℚ) := by
    refine (Finset.prod_le_prod (g:=fun p:ℕ=>((p:ℚ)+1)/((p:ℚ)-1))
      (fun p h=>(hb p (inL h)).1) (fun p h=>(hb p (inL h)).2)).trans ?_
    have H := zleaf_bound (z:=257) (by decide) 3 (by decide) (Q 3) (by
      intro p h
      have hg := (Finset.mem_filter.mp h).2
      change min 3 (J p)=3 at hg
      exact ⟨K p,J p,(hKJ p (inL h)).1,by omega,(hKJ p (inL h)).2⟩)
    norm_num at H ⊢
    exact H
  have split := Finset.prod_fiberwise_of_maps_to (s:=L) (t:=({0,1,2,3}:Finset ℕ)) (g:=f)
    (by intro p h; simp only [Finset.mem_insert,Finset.mem_singleton]; dsimp [f]; omega) β
  change ∏j∈({0,1,2,3}:Finset ℕ), (∏p∈Q j, β p) = _ at split
  simp only [Finset.prod_insert (show (0:ℕ)∉({1,2,3}:Finset ℕ) by decide),
    Finset.prod_insert (show (1:ℕ)∉({2,3}:Finset ℕ) by decide),
    Finset.prod_insert (show (2:ℕ)∉({3}:Finset ℕ) by decide),Finset.prod_singleton] at split
  rw [← split]
  have nn (j : ℕ) : 0 ≤ ∏p∈Q j, β p := Finset.prod_nonneg (fun p h=>(hb p (inL h)).1)
  norm_num1 at a0 a1 a2
  exact mul_le_mul a0 (mul_le_mul a1 (mul_le_mul a2 a3 (nn 3) ((nn 2).trans a2))
    (mul_nonneg (nn 2) (nn 3)) ((nn 1).trans a1)) (mul_nonneg (nn 1) (mul_nonneg (nn 2) (nn 3))) ((nn 0).trans a0)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts two_mul_le)
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

theorem support_cover {a e M G : ℕ} {P : Finset ℕ}
    (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (T C R : Finset ℕ) (D : Set ℕ) (Z W V : Finset ℕ) (hT : T ⊆ P) (hTC : T ⊆ C)
    (hZ : ∀p∈Z, p∉P) (hgap : ∀p∈P, p∉T → G≤p)
    (h2 : 2∈R) (hz : 257∈R)
    (occupied : ∀r∈C, r∉R → ∃q∈T, r∣q+1)
    (h1 : 1∈D) (closed : ∀v∈D, ∀r∈R, v*r≤M → v*r∈D)
    (sq : ∀r∈V, r.Prime ∧ r≠2 ∧ r≠257)
    (table : ∀v∈D, let p:=v-1; p∈C ∨ p<G ∨ p∈Z ∨
      (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ (∃r∈V, r*r∣v)) :
    ∀p∈P, p<M → p∈C := by
  classical
  have only : ∀r:ℕ, r.Prime → r∣257^e → r∈({257}:Finset ℕ) := by
    intro r hr h
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h))
  obtain ⟨reach,_,uniq,_,_,square,_,_⟩ := facts hP only E
  intro p
  induction p using Nat.strong_induction_on with
  | h p ih =>
    intro hPp hpM
    by_cases inT : p∈T
    · exact hTC inT
    have omegaR (r : ℕ) (hr : r.Prime) (hdr : r∣p+1) : r∈R := by
      by_cases eq2 : r=2
      · exact eq2 ▸ h2
      by_cases eq257 : r=257
      · exact eq257 ▸ hz
      have hrz : r∉({257}:Finset ℕ) := by simpa using eq257
      have hrP := reach r hr eq2 hrz p hPp hdr
      have half := two_mul_le hr eq2 (hP p hPp).1 (hP p hPp).2 hdr
      have hrC := ih r (by have:=hr.two_le; omega) hrP (by have:=hr.two_le; omega)
      by_contra bad
      obtain ⟨q,hq,hqr⟩ := occupied r hrC bad
      exact inT ((uniq r hr eq2 hrz p hPp q (hT hq) hdr hqr).symm ▸ hq)
    have smooth : ∀v : ℕ, v∣p+1 → v∈D := by
      intro v
      induction v using Nat.strong_induction_on with
      | h v ihv =>
        intro dv
        by_cases hv1 : v=1
        · exact hv1 ▸ h1
        have hv0 := Nat.pos_of_dvd_of_pos dv (show 0<p+1 by omega)
        have prime := Nat.minFac_prime hv1
        obtain ⟨u,eq⟩ := Nat.minFac_dvd v
        have ru := prime.two_le
        have du : u∣v := ⟨v.minFac,by simpa [Nat.mul_comm] using eq⟩
        have hu0 := Nat.pos_of_dvd_of_pos du hv0
        have uv : u<v := by
          calc u = 1*u := by simp
               _ < v.minFac*u := Nat.mul_lt_mul_of_pos_right (by omega) hu0
               _ = v := eq.symm
        have hu := ihv u uv (du.trans dv)
        have hr := omegaR _ prime ((Nat.minFac_dvd v).trans dv)
        have prod : u*v.minFac=v := by simpa [Nat.mul_comm] using eq.symm
        have bound := Nat.le_of_dvd (show 0<p+1 by omega) dv
        exact prod ▸ closed u hu _ hr (by omega)
    obtain hh | lo | bad | ⟨b,_,lb,ub,db⟩ | ⟨r,hr,dr⟩ := table (p+1) (smooth (p+1) dvd_rfl)
    · simpa using hh
    · have := hgap p hPp inT; omega
    · exact (hZ p (by simpa using bad) hPp).elim
    · have := (Nat.dvd_prime (hP p hPp).1).mp (by simpa using db)
      omega
    · obtain ⟨prime,n2,nz⟩ := sq r hr
      exact (square r prime n2 (by simpa using nz) p hPp dr).elim

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen facts B_anti one_add_le_B two_mul_le)

theorem finite_forest {a e M : ℕ} {P : Finset ℕ} (hP : ∀ p∈P, p.Prime ∧ p≠2)
    (hzP : 257∉P) (ha : 24≤a) (he : 4≤e) (hM : 2≤M)
    (E : (2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (T C : Finset ℕ) (hTC : T ⊆ C) (hT : T ⊆ P) (β : ℕ → ℚ) (small : ∀p∈P, p<M → p∈C)
    (within : ∀p∈C, 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1))
    (outside : ∀p : ℕ, p∉C → M≤p → β p=((p:ℚ)+1)/((p:ℚ)-1))
    (edges : ∀c∈C, ∀p∈C, c∣p+1 → (∀r∈T, r∣p+1 → c≤r) → (1+1/(c:ℚ))*β p≤β c)
    (far : ∀c∈C, (∃p∈T,c∣p+1) ∨
      (1+1/(c:ℚ))*(((max M (2*c-1):ℕ):ℚ)+1)/(((max M (2*c-1):ℕ):ℚ)-1)≤β c)
    (hone : ∀p∈({3,7,31,127,8191,131071,524287,4111,16447,263167,528391,2113567}:Finset ℕ), 1≤β p)
    (num : (1+1/(2:ℚ)^24)*((1+(257:ℚ)^4)/257^4)*
      (((∏ p∈({3,7,31,127,8191,131071,524287}:Finset ℕ), β p) * 67108864/67108862) *
      (((∏ p∈({4111,16447,263167}:Finset ℕ), β p) * 8421376/8421374) *
       (((∏ p∈({528391,2113567}:Finset ℕ), β p) * 270536704/270536702) * (16974593/16974590)))) < 2) : False := by
  classical
  have only : ∀r:ℕ, r.Prime → r∣257^e → r∈({257}:Finset ℕ) := by
    intro r hr h
    exact Finset.mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq hr (by norm_num)).mp (hr.dvd_of_dvd_pow h))
  have βP (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ)≤β p ∧ β p≤((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h : p∈C
    · exact within p h
    · rw [outside p h (by by_contra! hon; exact h (small p hp hon))]
      exact ⟨one_add_le_B (hP p hp).1.two_le,le_rfl⟩
  have uniq := (facts hP only E).2.2.1
  obtain ⟨L,sub,pure,hL⟩ := master_gen hP only (by positivity) E β βP (by
    intro p hp c hc div minc special
    have inC : c∈C := by
      by_contra fail
      exact special (outside c fail (by by_contra! lo; exact fail (small c hc lo)))
    by_cases pin : p∈C
    · apply edges c inC p pin div
      intro r rt rd
      apply minc r (hP r (hT rt)).1 (hP r (hT rt)).2 ?_ rd
      simpa using (show r≠257 from fun e => hzP (e ▸ hT rt))
    · rcases far c inC with ⟨q,hq,qd⟩ | bd
      · have cz : c∉({257}:Finset ℕ) := by simpa using (show c≠257 from fun e => hzP (e ▸ hc))
        obtain rfl := uniq c (hP c hc).1 (hP c hc).2 cz p hp q (hT hq) div qd
        exact (pin (hTC hq)).elim
      · have loM : M≤p := by by_contra! lo; exact pin (small p hp lo)
        have lo2 := two_mul_le (hP c hc).1 (hP c hc).2 (hP p hp).1 (hP p hp).2 div
        have lo : max M (2*c-1) ≤ p := by omega
        have up := (βP p hp).2.trans (B_anti (a:=max M (2*c-1)) (by omega) lo)
        rw [mul_div_assoc] at bd
        exact (mul_le_mul_of_nonneg_left up (by positivity)).trans bd)
  have limit := leaf_envelope L β (fun p h => hP p (sub h))
    (fun p h r hr h2 hdr=>Finset.mem_singleton.mp (pure p h r hr h2 hdr))
    (fun p h=>⟨(show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (βP p (sub h)).1,(βP p (sub h)).2⟩) hone
  have small2 : (1 + 1/(2:ℚ)^a) ≤ 1+1/(2:ℚ)^24 := by
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) ha)) _
  have g : (257:ℚ)^4 ≤ 257^e := pow_le_pow_right₀ (by norm_num) he
  have z : ((1+257^e:ℕ):ℚ)/(257^e:ℕ) ≤ (1+(257:ℚ)^4)/257^4 := by
    push_cast
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  have bnn := Finset.prod_nonneg (s:=L) (f:=β) (fun p h => (show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (βP p (sub h)).1)
  exact (not_lt_of_ge (hL.trans (mul_le_mul (mul_le_mul small2 z (by positivity) (by positivity)) limit bnn (by positivity)))) num

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem forbid_two {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529≤p)
    (banned : ∀p∈({7927,8191} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,8221,16447,19531,32887,37657,131071,156217,228223,263071,263167,312397,524287,528391}
  let R : Finset ℕ := {2,19,257,991,1783,4111,8221,16447,19531,32887,37657,131071,156217,228223,263071,263167,312397,524287,528391}
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,156248,219488,312512,526304,622592,624853]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,37657,46208,65792,131072,131548,262142,271016,312496,438976,625024]:List ℕ) else if i=3 then ([3964,16442,37658,65776,156199,357751,509374,624872]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,75314,92416,131584,156217,262144,263096,524284,542032,624992]:List ℕ) else if i=5 then ([991,16444,156218,253696,312397]:List ℕ) else if i=6 then ([7928,32884,75316,131552,312398]:List ℕ) else if i=7 then ([31712,131536,263167,301264,524287,526208]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,16447,19456,92777,114112,132098,150628,184832,263168,312434,524288,526192]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,78124,109744,156256,263152,311296,526142,643663]:List ℕ) else if i=10 then ([1982,8221,18829,32888,254687,312436,507392,624794]:List ℕ) else if i=11 then ([8222,78109,126848,526144]:List ℕ) else if i=12 then ([15856,65768,150632,263104,624796]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,39062,54872,78128,131576,155648,263071,371089,456446,458231,521284]:List ℕ) else if i=14 then ([4111,63424,263072,526334,528391,602528]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,19531,27436,39064,65788,77824,228223,260642,371108,456448,528392,602512,624986]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,32894,38912,130321,185554,228224,264196,301256,312493,369664,526336,624868]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := {2,3,5,7,11,13,17,19,31,37,41,67,71,107,167,317,461}
  let V : Finset ℕ := {19}
  let Z : Finset ℕ := {7927,8191}
  let β := fun p : ℕ => if p=3 then 23027232896/13671680469 else
    if p=5 then 5756808224/4557226823 else
    if p=7 then 183501062144/159755871777 else
    if p=19 then 14392020560/13671680469 else
    if p=31 then 716801024/693699009 else
    if p=223 then 160563429376/159755871777 else
    if p=991 then 694400992/693699009 else
    if p=1783 then 159846628352/159755871777 else
    if p=4111 then 184217863168/184149436929 else
    if p=8221 then 184173063104/184149436929 else
    if p=16447 then 11513616448/11512883553 else
    if p=19531 then 13672419532/13671680469 else
    if p=32887 then 23021632888/23020867113 else
    if p=37657 then 26360637658/26359862343 else
    if p=131071 then 91750531072/91749568929 else
    if p=156217 then 109352756218/109351743783 else
    if p=228223 then 159757028224/159755871777 else
    if p=263071 then 184150663072/184149436929 else
    if p=263167 then 184217863168/184216636833 else
    if p=312397 then 218678912398/218677587603 else
    if p=524287 then 262144/262143 else
    if p=528391 then 264196/264195 else
    if p<700000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤700000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤700000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤700000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤700000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤700000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤700000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤700000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤700000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤700000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤700000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤700000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤700000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤700000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤700000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤700000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤700000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤700000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤700000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<3529 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=700000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=700000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<700000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 8221 (by decide)),if_neg (gt 16447 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 37657 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263071 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 312397 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

theorem forced_two {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) ⊆ P)
    (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111} : Finset ℕ) → 3529≤p) : 7927∈P ∨ 8191∈P := by
  by_contra! h
  apply forbid_two hP hzP ha he E core gap
  intro p hp
  simp only [Finset.mem_insert,Finset.mem_singleton] at hp
  rcases hp with rfl | rfl <;> tauto

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem no8221 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,7927,8221} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,7927,8221} : Finset ℕ) → 28073≤p)
    (banned : ∀p∈({8191} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,8221}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,8221,131071,228223,263071,263167,312397,524287,528391,1048573,1052287,2104567,2113567,2509861}
  let R : Finset ℕ := {2,19,257,1783,7927,8221,131071,228223,263071,263167,312397,524287,528391,1048573,1052287,2104567,2113567,2509861}
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,131071,135508,219488,312512,622592,1052284,1287326,1825784,1832924,2085136,2104567,2968864]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,46208,65792,131072,262142,271016,438976,625024,1245184,2104568,2490349,2574652]:List ℕ) else if i=3 then ([16442,31708,156199,301226,1249588,2112797,2861647]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,92416,131584,262144,524284,542032,877952,1052287,1250048,2490368]:List ℕ) else if i=5 then ([7927,312397,1052288,2029312,2105336,2113564]:List ℕ) else if i=6 then ([32884,63416,312398,602452,2499176,2967781]:List ℕ) else if i=7 then ([131536,253664,263167,524287,1249592,2409808]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,19456,92777,114112,132098,184832,263168,524288,1048568,1084064,1254931,1755904,2104574,2113567,2500096]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,67754,109744,156256,311296,526142,643663,912892,916462,1042568,1484432,1825792,2097146,2113568,2957312]:List ℕ) else if i=10 then ([8221,15854,150613,624794,2037239,2104576]:List ℕ) else if i=11 then ([526144,1014656,1052668,1056782,2097148]:List ℕ) else if i=12 then ([65768,126832,624796,1204904]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,54872,78128,155648,263071,456446,458231,521284,742216,912896,1048573,1056784,1478656,2105344]:List ℕ) else if i=14 then ([263072,507328,526334,528391,1048574,2499184]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,27436,39064,77824,228223,260642,371108,456448,528392,739328,1052672,2097152,2476099,2509861]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,38912,130321,185554,228224,264196,369664,526336,1048576,1762763,2097136,2168128,2509862]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,71,107,163,167,317}
  let V : Finset ℕ := {19}
  let Z : Finset ℕ := {8191}
  let β := fun p : ℕ => if p=3 then 1578432526144/937190687603 else
    if p=5 then 1183824394608/937190687603 else
    if p=7 then 786432262144/684668771777 else
    if p=19 then 986520328840/937190687603 else
    if p=31 then 24576008192/23780992073 else
    if p=223 then 688128229376/684668771777 else
    if p=991 then 23808007936/23780992073 else
    if p=1783 then 685056228352/684668771777 else
    if p=4111 then 1052672/1052283 else
    if p=7927 then 23784007928/23780992073 else
    if p=8221 then 1052416/1052283 else
    if p=131071 then 393216131072/393212868929 else
    if p=228223 then 684672228224/684668771777 else
    if p=263071 then 1052288/1052283 else
    if p=263167 then 789504263168/789500736833 else
    if p=312397 then 937194312398/937190687603 else
    if p=524287 then 3145729048576/3145717951427 else
    if p=528391 then 1585176528392/1585172471609 else
    if p=1048573 then 3145723048574/3145717951427 else
    if p=1052287 then 3156865052288/3156859947713 else
    if p=2104567 then 1052284/1052283 else
    if p=2113567 then 1056784/1056783 else
    if p=2509861 then 1254931/1254930 else
    if p<3000000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤3000000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤3000000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤3000000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤3000000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤3000000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤3000000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤3000000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤3000000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤3000000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤3000000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤3000000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤3000000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤3000000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤3000000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤3000000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤3000000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤3000000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤3000000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<28073 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=3000000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=3000000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<3000000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 8221 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 228223 (by decide)),if_neg (gt 263071 (by decide)),if_neg (gt 263167 (by decide)),if_neg (gt 312397 (by decide)),if_neg (gt 524287 (by decide)),if_neg (gt 528391 (by decide)),if_neg (gt 1048573 (by decide)),if_neg (gt 1052287 (by decide)),if_neg (gt 2104567 (by decide)),if_neg (gt 2113567 (by decide)),if_neg (gt 2509861 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths
set_option maxRecDepth 8000 in
set_option maxHeartbeats 6000000 in
theorem take16447 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111,7927} : Finset ℕ) ⊆ P) (gap : ∀p∈P, p∉({3,5,7,19,31,223,991,1783,4111,7927} : Finset ℕ) → 6359≤p)
    (banned : ∀p∈({8191,8221,16447} : Finset ℕ), p∉P) : False := by
  let T : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927}
  let C : Finset ℕ := {3,5,7,19,31,223,991,1783,4111,7927,19531,32887,131071,156217,228223}
  let R : Finset ℕ := {2,19,257,1783,4111,7927,19531,32887,131071,156217,228223}
  let bs := fun i : ℕ => if i=0 then ([]:List ℕ) else if i=1 then ([1,256,2432,14264,23104,32896,65536,65774,131071,135508,156248,219488]:List ℕ) else if i=2 then ([2,19,257,512,4864,28528,46208,65792,131072,131548]:List ℕ) else if i=3 then ([31708,65776]:List ℕ) else if i=4 then ([4,38,361,514,1024,4883,9728,57056,66049,92416,131584,156217]:List ℕ) else if i=5 then ([7927,16444,156218]:List ℕ) else if i=6 then ([63416,131552]:List ℕ) else if i=7 then ([]:List ℕ) else if i=8 then ([8,76,722,1028,2048,6859,9766,19456,92777,114112,132098,184832]:List ℕ) else if i=9 then ([128,1216,7132,11552,16448,32768,32887,67754,78124,109744,156256]:List ℕ) else if i=10 then ([15854,32888,150613]:List ℕ) else if i=11 then ([8222,78109]:List ℕ) else if i=12 then ([126832]:List ℕ) else if i=13 then ([64,608,3566,5776,8224,16384,33877,39062,54872,78128,155648]:List ℕ) else if i=14 then ([4111]:List ℕ) else if i=15 then ([32,304,1783,2888,4112,8192,19531,27436,39064,77824,228223]:List ℕ) else if i=16 then ([16,152,1444,2056,4096,13718,19532,38912,130321,185554,228224]:List ℕ) else []
  let D : Set ℕ := fun v => ∃i:ℕ, i<17 ∧ v∈bs i
  let W : Finset ℕ := {2,3,5,7,11,17,37,71,83,167,317}
  let V : Finset ℕ := {19}
  let Z : Finset ℕ := {8191,8221,16447}
  let β := fun p : ℕ => if p=3 then 8224032896/4882730469 else
    if p=5 then 2056008224/1627576823 else
    if p=7 then 131072/114111 else
    if p=19 then 5140020560/4882730469 else
    if p=31 then 2048008192/1981742073 else
    if p=223 then 114688/114111 else
    if p=991 then 1984007936/1981742073 else
    if p=1783 then 114176/114111 else
    if p=4111 then 8224032896/8221717113 else
    if p=7927 then 1982007928/1981742073 else
    if p=19531 then 4883019532/4882730469 else
    if p=32887 then 8222032888/8221717113 else
    if p=131071 then 65536/65535 else
    if p=156217 then 78109/78108 else
    if p=228223 then 114112/114111 else
    if p<250000 then 1 else ((p:ℚ)+1)/((p:ℚ)-1)
  have tc : T⊆C := by dsimp only [T,C]; decide +kernel
  have edge0 : ∀r∈R, ∀v∈bs 0, v*r≤250000 → v*r∈bs ((0*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class0 : ∀v∈bs 0, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge1 : ∀r∈R, ∀v∈bs 1, v*r≤250000 → v*r∈bs ((1*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class1 : ∀v∈bs 1, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge2 : ∀r∈R, ∀v∈bs 2, v*r≤250000 → v*r∈bs ((2*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class2 : ∀v∈bs 2, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge3 : ∀r∈R, ∀v∈bs 3, v*r≤250000 → v*r∈bs ((3*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class3 : ∀v∈bs 3, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge4 : ∀r∈R, ∀v∈bs 4, v*r≤250000 → v*r∈bs ((4*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class4 : ∀v∈bs 4, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge5 : ∀r∈R, ∀v∈bs 5, v*r≤250000 → v*r∈bs ((5*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class5 : ∀v∈bs 5, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge6 : ∀r∈R, ∀v∈bs 6, v*r≤250000 → v*r∈bs ((6*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class6 : ∀v∈bs 6, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge7 : ∀r∈R, ∀v∈bs 7, v*r≤250000 → v*r∈bs ((7*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class7 : ∀v∈bs 7, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge8 : ∀r∈R, ∀v∈bs 8, v*r≤250000 → v*r∈bs ((8*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class8 : ∀v∈bs 8, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge9 : ∀r∈R, ∀v∈bs 9, v*r≤250000 → v*r∈bs ((9*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class9 : ∀v∈bs 9, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge10 : ∀r∈R, ∀v∈bs 10, v*r≤250000 → v*r∈bs ((10*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class10 : ∀v∈bs 10, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge11 : ∀r∈R, ∀v∈bs 11, v*r≤250000 → v*r∈bs ((11*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class11 : ∀v∈bs 11, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge12 : ∀r∈R, ∀v∈bs 12, v*r≤250000 → v*r∈bs ((12*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class12 : ∀v∈bs 12, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge13 : ∀r∈R, ∀v∈bs 13, v*r≤250000 → v*r∈bs ((13*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class13 : ∀v∈bs 13, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge14 : ∀r∈R, ∀v∈bs 14, v*r≤250000 → v*r∈bs ((14*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class14 : ∀v∈bs 14, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge15 : ∀r∈R, ∀v∈bs 15, v*r≤250000 → v*r∈bs ((15*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class15 : ∀v∈bs 15, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have edge16 : ∀r∈R, ∀v∈bs 16, v*r≤250000 → v*r∈bs ((16*r)%17) := by
    intro r hr
    simp only [R,Finset.mem_insert,Finset.mem_singleton] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> dsimp only [bs] <;> decide +kernel
  have class16 : ∀v∈bs 16, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by dsimp only [bs,C,Z,W,V]; decide +kernel
  have cc : ∀v∈D, ∀r∈R, v*r≤250000 → v*r∈D := by
    rintro v ⟨i,hi,hv⟩ r hr hle
    refine ⟨(i*r)%17,by omega,?_⟩
    interval_cases i <;> first | exact edge0 r hr v hv hle | exact edge1 r hr v hv hle | exact edge2 r hr v hv hle | exact edge3 r hr v hv hle | exact edge4 r hr v hv hle | exact edge5 r hr v hv hle | exact edge6 r hr v hv hle | exact edge7 r hr v hv hle | exact edge8 r hr v hv hle | exact edge9 r hr v hv hle | exact edge10 r hr v hv hle | exact edge11 r hr v hv hle | exact edge12 r hr v hv hle | exact edge13 r hr v hv hle | exact edge14 r hr v hv hle | exact edge15 r hr v hv hle | exact edge16 r hr v hv hle
  have classified : ∀v∈D, let p:=v-1; p∈C ∨ p<6359 ∨ p∈Z ∨ (∃b∈W, 1<b ∧ b<p ∧ b∣p) ∨ ∃r∈V, r*r∣v := by
    rintro v ⟨i,hi,hv⟩
    interval_cases i <;> first | exact class0 v hv | exact class1 v hv | exact class2 v hv | exact class3 v hv | exact class4 v hv | exact class5 v hv | exact class6 v hv | exact class7 v hv | exact class8 v hv | exact class9 v hv | exact class10 v hv | exact class11 v hv | exact class12 v hv | exact class13 v hv | exact class14 v hv | exact class15 v hv | exact class16 v hv
  have cov := support_cover (M:=250000) hP E T C R D Z W V core tc banned gap
    (by dsimp only [R]; decide +kernel) (by dsimp only [R]; decide +kernel)
    (by dsimp only [C,R,T]; decide +kernel) (by exact ⟨1,by decide,by dsimp only [bs]; decide +kernel⟩)
    cc (by dsimp only [V]; decide +kernel)
    classified
  apply finite_forest (M:=250000) hP hzP ha he (by decide) E T C tc core β cov
  · dsimp only [C,β]; decide +kernel
  · intro p h low
    have gt (x : ℕ) (h : x<250000) : ¬p=x := by omega
    dsimp only [β]
    simp only [if_neg (gt 3 (by decide)),if_neg (gt 5 (by decide)),if_neg (gt 7 (by decide)),if_neg (gt 19 (by decide)),if_neg (gt 31 (by decide)),if_neg (gt 223 (by decide)),if_neg (gt 991 (by decide)),if_neg (gt 1783 (by decide)),if_neg (gt 4111 (by decide)),if_neg (gt 7927 (by decide)),if_neg (gt 19531 (by decide)),if_neg (gt 32887 (by decide)),if_neg (gt 131071 (by decide)),if_neg (gt 156217 (by decide)),if_neg (gt 228223 (by decide)),if_neg (Nat.not_lt.mpr low)]
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [C,T,β]; decide +kernel
  · dsimp only [β]; decide +kernel
  · dsimp only [β]; decide +kernel
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths

theorem without8191 {a e : ℕ} {P : Finset ℕ} (hP : ∀p∈P, p.Prime ∧ p≠2) (hzP : 257∉P)
    (ha : 24≤a) (he : 4≤e) (E:(2^a+1)*(1+257^e)*∏p∈P,(p+1)=2^(a+1)*257^e*∏p∈P,p)
    (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ⊆ P) (h7927 : 7927∈P) (h8191 : 8191∉P) :
    8221∉P ∧ 16447∈P := by
  have h8221 : 8221∉P := by
    intro yes8221
    have all : ({3,5,7,19,31,223,991,1783,4111,7927,8221}:Finset ℕ) ⊆ P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927,8221}:Finset ℕ) ⊆ (insert 8221 (insert 7927 {3,5,7,19,31,223,991,1783,4111}))).trans (Finset.insert_subset_iff.mpr ⟨yes8221,(Finset.insert_subset_iff.mpr ⟨h7927,core⟩)⟩)
    apply no8221 hP hzP ha he E all
    · intro q hq hnot
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=4415226380288/2207691830359) hP E all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hnot
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      subst q
      assumption
  have h16447 : 16447∈P := by
    by_contra missing
    have all : ({3,5,7,19,31,223,991,1783,4111,7927}:Finset ℕ) ⊆ P := (by decide +kernel : ({3,5,7,19,31,223,991,1783,4111,7927}:Finset ℕ) ⊆ (insert 7927 {3,5,7,19,31,223,991,1783,4111})).trans (Finset.insert_subset_iff.mpr ⟨h7927,core⟩)
    apply take16447 hP hzP ha he E all
    · intro q hq hnot
      exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1.min_outside_subset (R:=2207613190144/1103980186669) hP E all (by decide +kernel) (by norm_num) (by decide) (by norm_num) hq hnot
    · intro q hq
      simp only [Finset.mem_insert,Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl <;> assumption
  exact ⟨h8221,h16447⟩
end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths


/-! Isolating the binary cyclotomic layers in the 257-support case. -/
namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers
open Finset Polynomial ArithmeticFunction
open scoped ArithmeticFunction.Moebius

private theorem gap {h m c : ℕ}
    (low : (9961/10000:ℚ)*2^m < 2^h*(257/256:ℚ)^c)
    (high : 2^h*(257/256:ℚ)^c < (9964/10000:ℚ)*2^m) : 888 ≤ c := by
  by_contra! tiny
  have mono {u v : ℕ} (hh : u≤v) : (257/256:ℚ)^u ≤ (257/256:ℚ)^v :=
    pow_le_pow_right₀ (by norm_num) hh
  have one : 1≤(257/256:ℚ)^c := one_le_pow₀ (by norm_num)
  have lt : h < m := by
    by_contra! rev
    have mh := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) rev
    have ch := mul_le_mul_of_nonneg_left one (by positivity : (0:ℚ)≤2^h)
    nlinarith only [high,mh,ch,show (0:ℚ)<2^m by positivity]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le lt.le
  rw [hj,pow_add] at low high
  have ab : (9961/10000:ℚ)*2^j < (257/256:ℚ)^c :=
    (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^h)).mp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using low)
  have ba : (257/256:ℚ)^c < (9964/10000:ℚ)*2^j :=
    (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^h)).mp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using high)
  have miss (v k : ℕ) (a : (257/256:ℚ)^k ≤ (9961/10000:ℚ)*2^v)
      (b : (9964/10000:ℚ)*2^v ≤ (257/256:ℚ)^(k+1)) : j≠v := by
    rintro rfl
    by_cases ck : c≤k
    · exact ab.not_ge ((mono ck).trans a)
    · exact ba.not_ge (b.trans (mono (by omega)))
  have jpos : 0<j := by omega
  have j5 : j≤5 := by
    by_contra! rev
    have cc := (mono (show c≤887 by omega)).trans (show (257/256:ℚ)^887≤32 by decide +kernel)
    have large := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 6≤j by omega)
    norm_num at large
    linarith
  interval_cases j
  · exact miss 1 176 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 2 354 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 3 532 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 4 710 (by decide +kernel) (by decide +kernel) rfl
  · exact ab.not_ge ((mono (by omega : c≤887)).trans (by decide +kernel))

/-- The prime-index quotient  (256^r+1)/257  without a prescribed terminal
needs at least 888 units of 257. -/

private theorem split_sources {X Y M : ℕ} (T : Finset ℕ) (pr : ∀ p ∈ T, p.Prime ∧ 2 < p)
    (bal : X*Y*(∏ p ∈ T,(p+1)) = M*(∏ p ∈ T,p)) :
    ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
      X*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ Y*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
  classical
  induction T using Finset.strongInductionOn generalizing X Y with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with rfl | hn
    · exact ⟨∅,Subset.rfl,∅,Subset.rfl,X,Y,by simpa using bal,by simp,by simp⟩
    let q := T.max' hn
    let D := T.erase q
    have hq : q ∈ T := T.max'_mem hn
    have pq := (pr q hq).1
    have small : D ⊂ T := Finset.erase_ssubset hq
    have unspent : ¬q ∣ ∏ p ∈ T,(p+1) := by
      intro hit
      obtain ⟨p,hp,dv⟩ := pq.prime.exists_mem_finset_dvd hit
      have upper : p ≤ q := T.le_max' p hp
      have low := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.two_mul_le pq (by have := (pr q hq).2; omega)
        (pr p hp).1 (by have := (pr p hp).2; omega) dv
      have := pq.two_le
      omega
    have qright : q ∣ M*(∏ p ∈ T,p) := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun p : ℕ => p) hq) _
    have parent : q ∣ X*Y := (pq.dvd_mul.mp (bal.symm ▸ qright)).resolve_right unspent
    have peel (c b : ℕ) (equation : (q*c)*b*(∏ p ∈ T,(p+1))=M*(∏ p ∈ T,p)) :
        ∃ A ⊆ T, ∃ C ⊆ T, ∃ j k : ℕ, j*k=M ∧
          (q*c)*(∏ p ∈ A,(p+1))=j*(∏ p ∈ A,p) ∧ b*(∏ p ∈ C,(p+1))=k*(∏ p ∈ C,p) := by
      have next : (c*(q+1))*b*(∏ p ∈ D,(p+1))=M*(∏ p ∈ D,p) := by
        apply Nat.eq_of_mul_eq_mul_left pq.pos
        calc _ = (q*c)*b*(∏ p ∈ T,(p+1)) := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p+1) hq]; dsimp [D]; ring
             _ = _ := equation
             _ = _ := by rw [←Finset.mul_prod_erase T (fun p : ℕ => p) hq]; dsimp [D]; ring
      obtain ⟨A,aD,C,cD,j,k,cost,left,right⟩ := ih D small (fun p hp => pr p (small.le hp)) next
      have fresh : q ∉ A := by intro hit; exact (Finset.notMem_erase q T) (aD hit)
      refine ⟨insert q A,Finset.insert_subset_iff.mpr ⟨hq,aD.trans small.le⟩,C,cD.trans small.le,j,k,cost,?_,right⟩
      rw [Finset.prod_insert fresh,Finset.prod_insert fresh]
      linear_combination q*left
    rcases pq.dvd_mul.mp parent with ⟨c,eq⟩ | ⟨c,eq⟩
    · subst X
      exact peel c Y bal
    · subst Y
      obtain ⟨C,cT,A,aT,k,j,cost,right,left⟩ := peel c X (by simpa only [Nat.mul_comm X (q*c)] using bal)
      exact ⟨A,aT,C,cT,j,k,by simpa only [Nat.mul_comm] using cost,left,right⟩

private theorem residual_setup {a e : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p)) :
    let R := P\({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
    (2^a+1)*(1+257^e)*275951648768*(∏p∈R,(p+1)) =
      2^(a+1)*257^e*138014931877*(∏p∈R,p) ∧
    ∀T⊆R, (∏q∈T,(1+1/(q:ℚ)))≤138014931877/137975824384 := by
  classical
  let K : Finset ℕ := {3,5,7,19,31,223,991,1783,4111}
  let R := P\K
  change _*(∏p∈R,(p+1)) = _*(∏p∈R,p) ∧ _
  have hk : K⊆P := core
  constructor
  · have e₁ := Finset.prod_sdiff (f:=fun p : ℕ => p+1) hk
    have e₂ := Finset.prod_sdiff (f:=fun p : ℕ => p) hk
    change (∏p∈R,(p+1))*(∏p∈K,(p+1))= _ at e₁
    change (∏p∈R,p)*(∏p∈K,p)= _ at e₂
    rw [←e₁,←e₂] at bal
    have k₁ : (∏p∈K,(p+1))=725865*275951648768 := by decide +kernel
    have k₂ : (∏p∈K,p)=725865*138014931877 := by decide +kernel
    rw [k₁,k₂] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<725865)
    linear_combination bal
  · intro T hT
    have h := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.balance_q pr
      (show 0<257^e by positivity) bal
    have z : 1≤ (↑(1+257^e:ℕ):ℚ)/(↑(257^e:ℕ):ℚ) := by
      apply (le_div_iff₀ (by positivity)).mpr; push_cast; linarith
    let f := fun p:ℕ => 1+1/(p:ℚ)
    have fone (p:ℕ) : 1≤f p := by dsimp [f]; linarith [show (0:ℚ) ≤ 1/(p:ℚ) by positivity]
    have term := one_le_mul_of_one_le_of_one_le (show (1:ℚ)≤1+1/(2:ℚ)^a by
      linarith [show (0:ℚ) ≤ 1/(2:ℚ)^a by positivity]) z
    have tot : (∏p∈P,f p)≤2 :=
      (le_mul_of_one_le_left (Finset.prod_nonneg fun q _ => zero_le_one.trans (fone q)) term).trans h.le
    have dis : Disjoint K T :=
      Finset.disjoint_left.mpr (fun p hp ht => (Finset.mem_sdiff.mp (hT ht)).2 hp)
    have subi : K∪T⊆P := Finset.union_subset hk (fun p hp => (Finset.mem_sdiff.mp (hT hp)).1)
    have both := (Finset.prod_le_prod_of_subset_of_one_le (f:=f) subi
      (fun p _ => zero_le_one.trans (fone p)) (fun p _ _ => fone p)).trans tot
    rw [Finset.prod_union dis] at both
    have val : (∏p∈K,f p)=(275951648768/138014931877:ℚ) := by decide +kernel
    rw [val] at both
    change (∏q∈T,f q)≤_
    linarith only [both]

private theorem cost_factors {x y a e D : ℕ} (positive : 0<D) (cost : x*y=2^a*257^e*D) :
    ∃i c t v, c≤e ∧ D=t*v ∧ x=2^i*257^c*t ∧ y=2^(a-i)*257^(e-c)*v := by
  obtain ⟨l,t,hl,ht,xt⟩ := exists_dvd_and_dvd_of_dvd_mul (show x∣(2^a*257^e)*D from
    cost ▸ dvd_mul_right _ _)
  obtain ⟨u,w,hu,hw,lw⟩ := exists_dvd_and_dvd_of_dvd_mul hl
  obtain ⟨i,ia,ui⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hu
  obtain ⟨c,ce,wc⟩ := (Nat.dvd_prime_pow (show Nat.Prime 257 by norm_num)).mp hw
  obtain ⟨v,dv⟩ := ht
  have xx : x=2^i*257^c*t := by rw [xt,lw,ui,wc]
  refine ⟨i,c,t,v,ce,dv,xx,?_⟩
  by_cases zero : t=0
  · subst t
    simp only [Nat.mul_zero] at xx
    subst x
    simp_all
  · apply Nat.eq_of_mul_eq_mul_left (show 0<x by rw [xx]; positivity)
    rw [cost,xx,dv]
    calc _ = (2^i*2^(a-i)) * (257^c*257^(e-c))*(t*v) := by
                rw [←pow_add,←pow_add,show i+(a-i)=a by omega,show c+(e-c)=e by omega]
         _ = _ := by ring

private theorem all_blocks {u : ℕ} (ou : Odd u) :
    (∏d∈u.divisors,((Polynomial.cyclotomic d ℤ).eval (-256)).natAbs)=256^u+1 := by
  have E := congrArg (Polynomial.eval (-256 : ℤ)) (Polynomial.prod_cyclotomic_eq_X_pow_sub_one ou.pos ℤ)
  simp only [Polynomial.eval_prod,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_one,ou.neg_pow] at E
  have abs := congrArg Int.natAbs E
  change Int.natAbsHom (∏i∈u.divisors,(Polynomial.cyclotomic i ℤ).eval (-256)) = _ at abs
  rw [map_prod] at abs
  change (∏i∈u.divisors,((Polynomial.cyclotomic i ℤ).eval (-256)).natAbs)=_ at abs
  rw [abs,show -(256:ℤ)^u-1 = -((256:ℤ)^u+1) by ring,Int.natAbs_neg]
  exact_mod_cast Int.natAbs_natCast (256^u+1)

set_option maxRecDepth 2400 in
set_option maxHeartbeats 3000000 in
private theorem gap_pair {h m c : ℕ}
    (low : (9961/10000:ℚ)*2^m < 2^h*(257/256:ℚ)^c)
    (high : 2^h*(257/256:ℚ)^c < (9962636/10000000:ℚ)*2^m) : 5155 ≤ c := by
  by_contra! tiny
  have mono {u v : ℕ} (hh : u≤v) : (257/256:ℚ)^u ≤ (257/256:ℚ)^v :=
    pow_le_pow_right₀ (by norm_num) hh
  have one : 1≤(257/256:ℚ)^c := one_le_pow₀ (by norm_num)
  have lt : h < m := by
    by_contra! rev
    have mh := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) rev
    have ch := mul_le_mul_of_nonneg_left one (by positivity : (0:ℚ)≤2^h)
    nlinarith only [high,mh,ch,show (0:ℚ)<2^m by positivity]
  obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le lt.le
  rw [hj,pow_add] at low high
  have ab : (9961/10000:ℚ)*2^j < (257/256:ℚ)^c :=
    (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^h)).mp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using low)
  have ba : (257/256:ℚ)^c < (9962636/10000000:ℚ)*2^j :=
    (mul_lt_mul_iff_right₀ (by positivity : (0:ℚ)<2^h)).mp (by simpa only [mul_comm,mul_left_comm,mul_assoc] using high)
  have miss (v k : ℕ) (a : (257/256:ℚ)^k ≤ (9961/10000:ℚ)*2^v)
      (b : (9962636/10000000:ℚ)*2^v ≤ (257/256:ℚ)^(k+1)) : j≠v := by
    rintro rfl
    by_cases ck : c≤k
    · exact ab.not_ge ((mono ck).trans a)
    · exact ba.not_ge (b.trans (mono (by omega)))
  have jpos : 0<j := by omega
  have jMax : j≤29 := by
    by_contra! rev
    have cc := (mono (show c≤5154 by omega)).trans (show (257/256:ℚ)^5154≤2^29 by decide +kernel)
    have large := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) (show 30≤j by omega)
    norm_num at cc large
    linarith
  interval_cases j
  · exact miss 1 176 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 2 354 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 3 532 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 4 710 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 5 887 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 6 1065 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 7 1243 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 8 1421 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 9 1599 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 10 1776 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 11 1954 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 12 2132 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 13 2310 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 14 2488 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 15 2665 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 16 2843 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 17 3021 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 18 3199 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 19 3377 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 20 3554 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 21 3732 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 22 3910 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 23 4088 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 24 4266 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 25 4443 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 26 4621 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 27 4799 (by decide +kernel) (by decide +kernel) rfl
  · exact miss 28 4977 (by decide +kernel) (by decide +kernel) rfl
  · exact ab.not_ge ((mono (by omega : c≤5154)).trans (by decide +kernel))

private theorem pair_setup {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (first : 7927∈P) (second : s∈P) (fresh : s∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
    (ne : 7927≠s) (cap : s≤228223) :
    let A := (P\({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))\{7927,s}
    (2^a+1)*(1+257^e)*275951648768*(8*(s+1))*(∏p∈A,(p+1)) =
      2^(a+1)*257^e*(139268347*7927*s)*(∏p∈A,p) ∧
    ∀T⊆A, (∏q∈T,(1+1/(q:ℚ)))≤141308844723589/141287244169216 := by
  classical
  let K : Finset ℕ := {3,5,7,19,31,223,991,1783,4111}
  let R := P\K
  let B : Finset ℕ := {7927,s}
  let A:=R\B
  change _*(∏p∈A,(p+1)) = _*(∏p∈A,p) ∧ _
  have firstR : 7927∈R := Finset.mem_sdiff.mpr ⟨first,by decide⟩
  have secondR : s∈R := Finset.mem_sdiff.mpr ⟨second,fresh⟩
  have sub : B⊆R := Finset.insert_subset_iff.mpr ⟨firstR,Finset.singleton_subset_iff.mpr secondR⟩
  obtain ⟨eq,mass⟩ := residual_setup pr core bal
  change _*(∏p∈R,(p+1))=_*(∏p∈R,p) at eq
  have nr : 7927∉({s}:Finset ℕ) := by simpa using ne
  constructor
  · have e₁ := Finset.prod_sdiff (f:=fun p:ℕ => p+1) sub
    have e₂ := Finset.prod_sdiff (f:=fun p:ℕ => p) sub
    change (∏p∈A,(p+1))*(∏p∈B,(p+1))= _ at e₁
    change (∏p∈A,p)*(∏p∈B,p)= _ at e₂
    rw [←e₁,←e₂] at eq
    dsimp only [B] at eq
    rw [Finset.prod_insert nr,Finset.prod_insert nr,Finset.prod_singleton,Finset.prod_singleton] at eq
    apply Nat.eq_of_mul_eq_mul_left (show 0<991 by decide)
    convert eq using 1 <;> ring
  · intro T hT
    let f := fun p:ℕ => 1+1/(p:ℚ)
    have d : Disjoint T B := Finset.disjoint_left.mpr (fun _ ht hb => (Finset.mem_sdiff.mp (hT ht)).2 hb)
    have total := mass (T∪B) (Finset.union_subset (fun q hq => (Finset.mem_sdiff.mp (hT hq)).1) sub)
    change (∏q∈T∪B,f q)≤_ at total
    rw [Finset.prod_union d] at total
    dsimp only [B] at total
    rw [Finset.prod_insert nr,Finset.prod_singleton] at total
    have splus : 0<(s:ℚ) := by exact_mod_cast (pr s second).1.pos
    have low : (1+1/228223:ℚ)≤f s := by
      apply add_le_add_right
      exact one_div_le_one_div_of_le splus (by exact_mod_cast cap)
    have pos : (0:ℚ)≤(∏q∈T,f q)*f 7927 := by
      apply mul_nonneg (Finset.prod_nonneg (fun q _ => by dsimp [f]; positivity))
      norm_num [f]
    have prodBound := mul_le_mul_of_nonneg_left low pos
    rw [←mul_assoc] at total
    change (∏q∈T,f q)≤_
    have c : f 7927=(7928/7927:ℚ) := by norm_num [f]
    rw [c] at prodBound total
    linarith only [prodBound,total]

private theorem mersenne_setup {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (first : 8191∈P) (second : s∈P) (fresh : s∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
    (ne : 8191≠s) (cap : s≤156217) :
    let A := (P\({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))\{8191,s}
    (2^a+1)*(1+257^e)*275951648768*(8192*(s+1))*(∏p∈A,(p+1)) =
      2^(a+1)*257^e*(138014931877*8191*s)*(∏p∈A,p) ∧
    ∀T⊆A, (∏q∈T,(1+1/(q:ℚ)))≤2260946140896991/2260595906707456 := by
  classical
  let K : Finset ℕ := {3,5,7,19,31,223,991,1783,4111}
  let R := P\K
  let B : Finset ℕ := {8191,s}
  let A:=R\B
  change _*(∏p∈A,(p+1)) = _*(∏p∈A,p) ∧ _
  have firstR : 8191∈R := Finset.mem_sdiff.mpr ⟨first,by decide⟩
  have secondR : s∈R := Finset.mem_sdiff.mpr ⟨second,fresh⟩
  have sub : B⊆R := Finset.insert_subset_iff.mpr ⟨firstR,Finset.singleton_subset_iff.mpr secondR⟩
  obtain ⟨eq,mass⟩ := residual_setup pr core bal
  change _*(∏p∈R,(p+1))=_*(∏p∈R,p) at eq
  have nr : 8191∉({s}:Finset ℕ) := by simpa using ne
  constructor
  · have e₁ := Finset.prod_sdiff (f:=fun p:ℕ => p+1) sub
    have e₂ := Finset.prod_sdiff (f:=fun p:ℕ => p) sub
    change (∏p∈A,(p+1))*(∏p∈B,(p+1))= _ at e₁
    change (∏p∈A,p)*(∏p∈B,p)= _ at e₂
    rw [←e₁,←e₂] at eq
    dsimp only [B] at eq
    rw [Finset.prod_insert nr,Finset.prod_insert nr,Finset.prod_singleton,Finset.prod_singleton] at eq
    convert eq using 1 <;> ring
  · intro T hT
    let f := fun p:ℕ => 1+1/(p:ℚ)
    have d : Disjoint T B := Finset.disjoint_left.mpr (fun _ ht hb => (Finset.mem_sdiff.mp (hT ht)).2 hb)
    have total := mass (T∪B) (Finset.union_subset (fun q hq => (Finset.mem_sdiff.mp (hT hq)).1) sub)
    change (∏q∈T∪B,f q)≤_ at total
    rw [Finset.prod_union d] at total
    dsimp only [B] at total
    rw [Finset.prod_insert nr,Finset.prod_singleton] at total
    have splus : 0<(s:ℚ) := by exact_mod_cast (pr s second).1.pos
    have low : (1+1/156217:ℚ)≤f s := by
      apply add_le_add_right
      exact one_div_le_one_div_of_le splus (by exact_mod_cast cap)
    have pos : (0:ℚ)≤(∏q∈T,f q)*f 8191 := by
      apply mul_nonneg (Finset.prod_nonneg (fun q _ => by dsimp [f]; positivity))
      norm_num [f]
    have prodBound := mul_le_mul_of_nonneg_left low pos
    rw [←mul_assoc] at total
    change (∏q∈T,f q)≤_
    have c : f 8191=(8192/8191:ℚ) := by norm_num [f]
    rw [c] at prodBound total
    linarith only [prodBound,total]

private theorem quadruple_tail (L : Finset ℕ) (a : ℕ) (ha : 4 ≤ a)
    (minimum : ∀ q ∈ L, a ≤ q) (gap : ∀ q ∈ L, ∀ s ∈ L, q < s → 4*q+3 ≤ s) :
    (∏ q ∈ L, ((q:ℚ)+1)/((q:ℚ)-1)) ≤ ((a:ℚ)+1)/((a:ℚ)-2) := by
  induction L using Finset.strongInductionOn generalizing a with
  | _ L ih =>
    have ha' : (4:ℚ) ≤ a := by exact_mod_cast ha
    rcases L.eq_empty_or_nonempty with rfl | hn
    · simp only [prod_empty,le_div_iff₀ (by linarith : (0:ℚ) < a-2)]
      linarith
    let m := L.min' hn
    have hm := L.min'_mem hn
    have ham := minimum m hm
    have hm' : (a:ℚ) ≤ m := by exact_mod_cast ham
    have big : 4 ≤ 4*m+3 := by omega
    have tail := ih (L.erase m) (Finset.erase_ssubset hm) (4*m+3) big
      (fun q h => gap m hm q (mem_of_mem_erase h)
        (lt_of_le_of_ne (L.min'_le _ (mem_of_mem_erase h)) (ne_of_mem_erase h).symm))
      (fun q hq s hs => gap q (mem_of_mem_erase hq) s (mem_of_mem_erase hs))
    rw [←Finset.mul_prod_erase L _ hm]
    have positive : (0:ℚ) ≤ ((m:ℚ)+1)/(m-1) := div_nonneg (by linarith) (by linarith)
    calc
      _ ≤ ((m:ℚ)+1)/(m-1) * ((((4*m+3:ℕ):ℚ)+1)/(((4*m+3:ℕ):ℚ)-2)) :=
        mul_le_mul_of_nonneg_left tail positive
      _ ≤ ((m:ℚ)+1)/(m-2) := by
        push_cast
        rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos (by linarith) (by linarith)) (by linarith)]
        nlinarith [sq_nonneg (m:ℚ)]
      _ ≤ ((a:ℚ)+1)/(a-2) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        nlinarith

private theorem nat_abs_prod (S : Finset ℕ) (f : ℕ → ℤ) :
    (∏d∈S,f d).natAbs=∏d∈S,(f d).natAbs := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S old ih => rw [Finset.prod_insert old,Finset.prod_insert old,Int.natAbs_mul,ih]

/-- Möbius inversion after division by the leading monomial. -/

private theorem normalized_cyclotomic {B s : ℕ} (b8 : 8≤B) (os : Odd s) :
    (((cyclotomic s ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^s.totient =
      ∏ i ∈ s.divisors,(1+1/(B:ℚ)^i)^(μ (s/i)) := by
  let f := fun d : ℕ => (((cyclotomic d ℤ).eval (-(B:ℤ))).natAbs : ℚ)/(B:ℚ)^d.totient
  let g := fun d : ℕ => 1+1/(B:ℚ)^d
  have bp : 0<(B:ℚ) := by exact_mod_cast (by omega : 0<B)
  have pos {d : ℕ} (hd : 0<d) : (cyclotomic d ℤ).eval (-(B:ℤ))≠0 := by
    by_cases big : 2<d
    · exact (cyclotomic_pos big (-(B:ℤ))).ne'
    interval_cases d <;> norm_num [cyclotomic_one,cyclotomic_two] <;> omega
  have nf (d : ℕ) (hd : 0<d) : f d ≠ 0 := by
    exact div_ne_zero (Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (pos hd))) (pow_ne_zero _ bp.ne')
  have ng (d : ℕ) (_ : 0<d) : g d≠0 := by dsimp [g]; positivity
  have fac (d : ℕ) (hd : 0<d) (od : Odd d) : (∏i∈d.divisors,f i)=g d := by
    have val := congrArg (Polynomial.eval (-(B:ℤ))) (prod_cyclotomic_eq_X_pow_sub_one hd ℤ)
    simp only [eval_prod,eval_sub,eval_pow,eval_X,eval_one,od.neg_pow] at val
    have abs : (∏i∈d.divisors,((cyclotomic i ℤ).eval (-(B:ℤ))).natAbs)=B^d+1 := by
      rw [←nat_abs_prod,val,show -(B:ℤ)^d-1 = -((B:ℤ)^d+1) by ring,Int.natAbs_neg]
      exact_mod_cast (Int.natAbs_natCast (B^d+1))
    dsimp only [f,g]
    rw [Finset.prod_div_distrib,←Nat.cast_prod,abs,Finset.prod_pow_eq_pow_sum,Nat.sum_totient]
    push_cast
    field_simp
  have inv := (prod_eq_iff_prod_pow_moebius_eq_on_of_nonzero (R:=ℚ) (s:={d : ℕ | Odd d})
    (fun _ _ hd ho => ho.of_dvd_nat hd) nf ng).mp fac s os.pos os
  rw [Nat.prod_divisorsAntidiagonal' (fun a b => g b^(μ a))] at inv
  exact inv.symm

/-- The aggregate omitted factors are controlled by the first remaining power B³. -/

private theorem product_tail (B : ℕ) (b8 : 8≤B) (E : Finset ℕ) (large : ∀ d∈E,3≤d) :
    (∏d∈E,(1+1/(B:ℚ)^d)) ≤ (((B:ℚ)^3+1)/((B:ℚ)^3-2)) := by
  classical
  let V := E.image (fun d => B^d)
  have inj := Nat.pow_right_injective (by omega : 2≤B)
  have low {d : ℕ} (dh : d∈E) := Nat.pow_le_pow_right (by omega : 0<B) (large d dh)
  have min (q : ℕ) (h : q∈V) : B^3≤q := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp h
    exact low dh
  have bp3 : 4≤B^3 := by nlinarith only [b8,Nat.mul_le_mul b8 b8,Nat.mul_le_mul (Nat.mul_le_mul b8 b8) b8]
  have gap (q : ℕ) (hq : q∈V) (r : ℕ) (hr : r∈V) (qr : q<r) : 4*q+3≤r := by
    obtain ⟨d,dh,rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨e,eh,rfl⟩ := Finset.mem_image.mp hr
    have de : d<e := (Nat.pow_lt_pow_iff_right (by omega : 1<B)).mp qr
    have h := Nat.pow_le_pow_right (by omega : 0<B) (show d+1≤e by omega)
    rw [pow_succ] at h
    have hq : 4≤B^d := bp3.trans (low dh)
    nlinarith only [Nat.mul_le_mul_right (B^d) b8,h,hq]
  have cut := quadruple_tail V (B^3) bp3 min gap
  rw [Finset.prod_image (fun _ _ _ _ eq => inj eq)] at cut
  push_cast at cut
  apply le_trans _ cut
  apply Finset.prod_le_prod (fun d _ => by positivity)
  intro d dh
  have en : 4≤(B:ℚ)^d := by exact_mod_cast bp3.trans (low dh)
  rw [le_div_iff₀ (by linarith)]
  field_simp
  nlinarith

private theorem negative_window {s : ℕ} (odd : Odd s) (neg : μ s = -1) :
    let X:=((cyclotomic s ℤ).eval (-256)).natAbs
    (9961/10000:ℚ)*(2:ℚ)^(8*s.totient) < X ∧ (X:ℚ)<(9961092/10000000:ℚ)*(2:ℚ)^(8*s.totient) := by
  classical
  intro X
  let B:ℕ:=256
  let b:ℚ:=256
  let M:ℕ:=256^s.totient
  have b8 : 8≤B := by decide
  let G := fun d : ℕ => 1+1/b^d
  let E := s.divisors.erase 1
  let H := (b^3+1)/(b^3-2)
  have bp : (8:ℚ)≤b := by norm_num [b]
  have pos : 0<b := by linarith
  have hpos : 0<H := by
    apply div_pos (by positivity)
    nlinarith only [bp,show 0≤(b-8)^3 by positivity,show 0≤(b-8)^2 by positivity]
  have gge (d : ℕ) : 1≤G d := le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/b^d)
  have gpo (d : ℕ) : 0<G d := zero_lt_one.trans_le (gge d)
  have all (d : ℕ) (hd : d∈E) : 3≤d := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hd
    have od := odd.of_dvd_nat (Nat.dvd_of_mem_divisors mem)
    obtain ⟨t,e⟩ := od
    omega
  have above : (∏d∈E,G d)≤H := product_tail B b8 E all
  have lower : H⁻¹≤(∏d∈E,G d)⁻¹ := (inv_le_inv₀ hpos (Finset.prod_pos (fun d _ => gpo d))).mpr above
  have squeeze (d : ℕ) : (G d)⁻¹ ≤ (G d)^(μ (s/d)) ∧ (G d)^(μ (s/d))≤G d := by
    have gg := gge d
    have below : (G d)⁻¹ ≤ 1 := (inv_le_one₀ (gpo d)).mpr gg
    by_cases nz : μ (s/d)=0
    · rw [nz,zpow_zero]; exact ⟨below,gg⟩
    rcases (moebius_ne_zero_iff_eq_or.mp nz) with e|e
    · rw [e,zpow_one]; exact ⟨below.trans gg,le_rfl⟩
    · rw [e,zpow_neg_one]; exact ⟨le_rfl,below.trans gg⟩
  let V := ∏d∈E,(G d)^(μ (s/d))
  have bounds : H⁻¹≤V ∧ V≤H := by
    constructor
    · apply lower.trans
      rw [←Finset.prod_inv_distrib]
      exact Finset.prod_le_prod (fun d _ => (inv_pos.mpr (gpo d)).le) (fun d _ => (squeeze d).1)
    · exact (Finset.prod_le_prod (fun d _ => (zpow_pos (gpo d) _).le) (fun d _ => (squeeze d).2)).trans above
  have expression : (X:ℚ)/(M:ℚ)=(1+1/b)^(μ s)*V := by
    have t := normalized_cyclotomic b8 odd
    rw [←Finset.mul_prod_erase s.divisors _ (Nat.one_mem_divisors.mpr odd.pos.ne')] at t
    change (X:ℚ)/b^s.totient = (1+1/b^1)^(μ (s/1))*V at t
    simpa only [M,b,Nat.cast_pow,Nat.cast_ofNat,pow_one,Nat.div_one] using t
  rw [neg,zpow_neg_one] at expression
  have l : (9961/10000:ℚ)<(1+1/b)⁻¹*H⁻¹ := by norm_num [b,H]
  have u : (1+1/b)⁻¹*H<(9961092/10000000:ℚ) := by norm_num [b,H]
  have p : 0<(1+1/b)⁻¹ := by positivity
  have ll := l.trans_le (mul_le_mul_of_nonneg_left bounds.1 p.le)
  have uu := (mul_le_mul_of_nonneg_left bounds.2 p.le).trans_lt u
  rw [←expression] at ll uu
  have Mp : (0:ℚ)<M := by dsimp [M]; positivity
  have q : (M:ℚ)=(2:ℚ)^(8*s.totient) := by simp only [M,Nat.cast_pow,Nat.cast_ofNat,pow_mul]; norm_num
  exact ⟨q ▸ (lt_div_iff₀ Mp).mp ll,q ▸ (div_lt_iff₀ Mp).mp uu⟩

private theorem mobius_count {u : ℕ} (one : u≠1) (nz : u≠0) :
    2*(u.divisors.filter (fun d => μ d = -1)).card=2^u.primeFactors.card := by
  classical
  let neg := u.divisors.filter (fun d => μ d = -1)
  let pos := u.divisors.filter (fun d => μ d = 1)
  have sx : (∑d∈u.divisors, μ d) = 0 := by
    rw [← ArithmeticFunction.coe_mul_zeta_apply,ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply,if_neg one]
  have cert (d : ℕ) : μ d = (if μ d=1 then 1 else 0)-(if μ d= -1 then 1 else 0) := by
    by_cases zd : μ d=0
    · simp [zd]
    rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp zd with xd|xd <;> simp [xd]
  calc
    2*neg.card=pos.card+neg.card := by
      have s : (∑d∈u.divisors, μ d)=((pos.card:ℤ)-(neg.card:ℤ)) := by
        calc
          _ = ∑d∈u.divisors,((if μ d=1 then 1 else 0)-(if μ d= -1 then 1 else 0):ℤ) :=
            Finset.sum_congr rfl (fun d _ => cert d)
          _ = _ := by simp [pos,neg,Finset.sum_sub_distrib]
      omega
    _ = (u.divisors.filter Squarefree).card := by
      have dis : Disjoint pos neg := Finset.disjoint_left.mpr (fun p hpp hpn => by
        have h₁ := (Finset.mem_filter.mp hpp).2
        have h₂ := (Finset.mem_filter.mp hpn).2
        omega)
      have union : pos∪neg=u.divisors.filter Squarefree := by
        ext d
        simp only [pos,neg,Finset.mem_union,Finset.mem_filter]
        constructor
        · rintro (⟨hd,z⟩|⟨hd,z⟩) <;> exact ⟨hd,ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp (by omega)⟩
        · rintro ⟨hd,sq⟩
          rcases ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr sq) with z|z
          · exact Or.inl ⟨hd,z⟩
          · exact Or.inr ⟨hd,z⟩
      rw [←union,Finset.card_union_of_disjoint dis]
    _ = _ := by simpa [Nat.factors_eq] using (Nat.sum_divisors_filter_squarefree nz (f:=fun _ => (1:ℕ)))

private theorem window_floor_pair {X i c m : ℕ} {T : Finset ℕ}
    (xl : (9961/10000:ℚ)*(2:ℚ)^m<X) (xu : (X:ℚ)<(9961092/10000000:ℚ)*(2:ℚ)^m)
    (pr : ∀q∈T,q.Prime) (mass : (∏q∈T,(1+1/(q:ℚ)))≤2260946140896991/2260595906707456)
    (bal : X*(∏q∈T,(q+1))=2^i*257^c*(∏q∈T,q)) : 5155≤c := by
  let F:=∏q∈T,(1+1/(q:ℚ))
  change F≤_ at mass
  have lower : (1:ℚ)≤F :=
    Finset.one_le_prod (fun q _ => le_add_of_nonneg_right (one_div_nonneg.mpr (Nat.cast_nonneg q)))
  have den : 0 < ∏q∈T,(q:ℚ) := Finset.prod_pos (fun q hq => by exact_mod_cast (pr q hq).pos)
  have ratios : F*(∏q∈T,(q:ℚ))=∏q∈T,((q:ℚ)+1) := by
    dsimp only [F]
    rw [←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro q hq
    have n : (q:ℚ)≠0 := by exact_mod_cast (pr q hq).ne_zero
    field_simp [n]
  have eq : (X:ℚ)*F=(2:ℚ)^i*257^c := by
    apply mul_right_cancel₀ den.ne'
    rw [mul_assoc,ratios]
    have cast := congrArg (Nat.cast : ℕ → ℚ) bal
    push_cast at cast
    exact cast
  have hl := xl.trans_le (le_mul_of_one_le_right (by positivity : (0:ℚ)≤X) lower)
  have hu : (X:ℚ)*F<(9962636/10000000:ℚ)*(2:ℚ)^m := by
    apply (mul_le_mul_of_nonneg_left mass (Nat.cast_nonneg X)).trans_lt
    linarith only [xu,show (0:ℚ)<(2:ℚ)^m by positivity]
  have split : (2:ℚ)^i*257^c=2^(i+8*c)*(257/256:ℚ)^c := by
    rw [pow_add,pow_mul,show (2:ℚ)^8=256 by norm_num,mul_assoc,←mul_pow]
    norm_num
  rw [eq,split] at hl hu
  exact gap_pair hl hu

private theorem list_windows_pair (xs : List ℕ) {Y a e D : ℕ} {R : Finset ℕ} (positive : 0<D)
    (pr : ∀q∈R,q.Prime ∧ 2<q)
    (mass : ∀T⊆R,(∏q∈T,(1+1/(q:ℚ)))≤2260946140896991/2260595906707456)
    (of_layer : ∀X∈xs,∃ m:ℕ,(9961/10000:ℚ)*(2:ℚ)^m<X ∧ (X:ℚ)<(9961092/10000000:ℚ)*(2:ℚ)^m)
    (bal : (xs.prod*Y)*(∏q∈R,(q+1))=2^a*257^e*D*(∏q∈R,q)) :
    5155*xs.length ≤ e+5155*D.primeFactorsList.length := by
  induction xs generalizing R a e D with
  | nil => simp
  | cons X xs ih =>
    obtain ⟨m,hl,hu⟩ := of_layer X (by simp)
    have eq : X*(xs.prod*Y)*(∏q∈R,(q+1))=(2^a*257^e*D)*(∏q∈R,q) := by
      simpa only [List.prod_cons,mul_assoc] using bal
    obtain ⟨A,AR,B,BR,x,y,xy,ex,ey⟩ := split_sources R pr eq
    obtain ⟨i,c,t,v,ce,dv,xx,yy⟩ := cost_factors positive xy
    have tp : 0<t := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have vp : 0<v := by by_contra! z; have := Nat.eq_zero_of_le_zero z; simp_all
    have count : D.primeFactorsList.length=t.primeFactorsList.length+v.primeFactorsList.length := by
      rw [dv]
      simpa using (Nat.perm_primeFactorsList_mul tp.ne' vp.ne').length_eq
    have step : 5155≤c+5155*t.primeFactorsList.length := by
      by_cases t1 : t=1
      · rw [xx,t1,mul_one] at ex
        exact (window_floor_pair hl hu (fun q hq => (pr q (AR hq)).1) (mass A AR) ex).trans
          (Nat.le_add_right _ _)
      · have ne : t.primeFactorsList≠[] := fun h => ((Nat.primeFactorsList_eq_nil t).mp h).elim tp.ne' t1
        have len := List.length_pos_iff.mpr ne
        omega
    rw [yy] at ey
    have other := ih vp (fun q hq => pr q (BR hq)) (fun T hT => mass T (hT.trans BR))
      (fun W hW => of_layer W (List.mem_cons_of_mem _ hW)) ey
    simp only [List.length_cons]
    omega

/-- The 7927 branch consumes the 991 boundary, leaving five ordinary factors after the second prime. -/

theorem pair_exponential_count {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : a%16=8) (first : 7927∈P) (second : s∈P)
    (fresh : s∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) (ne : 7927≠s) (cap : s≤228223) :
    5155*2^(a/8).primeFactors.card ≤ 2*(e+25775) := by
  classical
  let u := a/8
  have ou : Odd u := ⟨u/2,by dsimp [u]; omega⟩
  let f := fun d:ℕ => ((Polynomial.cyclotomic d ℤ).eval (-256)).natAbs
  by_cases unit : u=1
  · have small : (a/8).primeFactors.card=0 := by change u.primeFactors.card=0; simp [unit]
    rw [small]; omega
  let I:=u.divisors.filter (fun d => μ d= -1)
  let xs:=I.toList.map f
  have sub : I⊆u.divisors := Finset.filter_subset _ _
  have dv := Finset.prod_dvd_prod_of_subset _ _ f sub
  have total : (∏d∈u.divisors,f d)=2^a+1 := by
    rw [show a=8*u by dsimp [u];omega,pow_mul]; exact all_blocks ou
  rw [total] at dv
  have listEq : xs.prod=∏d∈I,f d := I.prod_map_toList f
  obtain ⟨Y,y⟩ := listEq ▸ dv
  have data : ∀X∈xs,∃ m:ℕ,(9961/10000:ℚ)*(2:ℚ)^m<X ∧ (X:ℚ)<(9961092/10000000:ℚ)*(2:ℚ)^m := by
    intro X hX
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hX
    obtain ⟨mem,neg⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hd)
    exact ⟨8*d.totient, negative_window (ou.of_dvd_nat (Nat.dvd_of_mem_divisors mem)) neg⟩
  obtain ⟨eq,mass⟩ := pair_setup pr core bal first second fresh ne cap
  let R := (P\({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))\{7927,s}
  have lb : (xs.prod*(Y*(1+257^e)*275951648768*(8*(s+1))))*(∏q∈R,(q+1))=
      2^(a+1)*257^e*(139268347*7927*s)*(∏q∈R,q) := by
    rw [y] at eq
    simpa only [mul_assoc] using eq
  have s0 := (pr s second).1.pos
  have got := list_windows_pair xs (show 0<139268347*7927*s by positivity) (fun q (hq:q∈R) => by
    have pp := pr q (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
    exact ⟨pp.1,lt_of_le_of_ne pp.1.two_le (Ne.symm pp.2)⟩) (fun T hh => (mass T hh).trans (by decide +kernel)) data lb
  have len : xs.length=I.card := by simp [xs]
  have nt : (139268347:ℕ).primeFactorsList.length=3 := by decide +kernel
  have one := Nat.primeFactorsList_prime (pr s second).1
  have two := Nat.primeFactorsList_prime (show Nat.Prime 7927 by norm_num)
  have c₁ := (Nat.perm_primeFactorsList_mul (show 139268347≠0 by decide) (show 7927≠0 by decide)).length_eq
  have c₂ := (Nat.perm_primeFactorsList_mul (show 139268347*7927≠0 by decide) s0.ne').length_eq
  simp only [List.length_append,nt,one,two,List.length_cons,List.length_nil] at c₁ c₂
  rw [len,c₂,c₁] at got
  have cnt := mobius_count unit ou.pos.ne'
  change 2*I.card=2^u.primeFactors.card at cnt
  change _*2^u.primeFactors.card≤_
  omega

theorem mersenne_exponential_count {a e s : ℕ} {P : Finset ℕ}
    (pr : ∀p∈P,p.Prime ∧ p≠2) (core : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P)
    (bal : (2^a+1)*(1+257^e)*(∏p∈P,(p+1))=2^(a+1)*257^e*(∏p∈P,p))
    (ha : a%16=8) (first : 8191∈P) (second : s∈P)
    (fresh : s∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) (ne : 8191≠s) (cap : s≤156217) :
    5155*2^(a/8).primeFactors.card ≤ 2*(e+30930) := by
  classical
  let u := a/8
  have ou : Odd u := ⟨u/2,by dsimp [u]; omega⟩
  let f := fun d:ℕ => ((Polynomial.cyclotomic d ℤ).eval (-256)).natAbs
  by_cases unit : u=1
  · have small : (a/8).primeFactors.card=0 := by change u.primeFactors.card=0; simp [unit]
    rw [small]; omega
  let I:=u.divisors.filter (fun d => μ d= -1)
  let xs:=I.toList.map f
  have sub : I⊆u.divisors := Finset.filter_subset _ _
  have dv := Finset.prod_dvd_prod_of_subset _ _ f sub
  have total : (∏d∈u.divisors,f d)=2^a+1 := by
    rw [show a=8*u by dsimp [u];omega,pow_mul]; exact all_blocks ou
  rw [total] at dv
  have listEq : xs.prod=∏d∈I,f d := I.prod_map_toList f
  obtain ⟨Y,y⟩ := listEq ▸ dv
  have data : ∀X∈xs,∃ m:ℕ,(9961/10000:ℚ)*(2:ℚ)^m<X ∧ (X:ℚ)<(9961092/10000000:ℚ)*(2:ℚ)^m := by
    intro X hX
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hX
    obtain ⟨mem,neg⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hd)
    exact ⟨8*d.totient, negative_window (ou.of_dvd_nat (Nat.dvd_of_mem_divisors mem)) neg⟩
  obtain ⟨eq,mass⟩ := mersenne_setup pr core bal first second fresh ne cap
  let R := (P\({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))\{8191,s}
  have lb : (xs.prod*(Y*(1+257^e)*275951648768*(8192*(s+1))))*(∏q∈R,(q+1))=
      2^(a+1)*257^e*(138014931877*8191*s)*(∏q∈R,q) := by
    rw [y] at eq
    simpa only [mul_assoc] using eq
  have s0 := (pr s second).1.pos
  have got := list_windows_pair xs (show 0<138014931877*8191*s by positivity) (fun q (hq:q∈R) => by
    have pp := pr q (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
    exact ⟨pp.1,lt_of_le_of_ne pp.1.two_le (Ne.symm pp.2)⟩) mass data lb
  have len : xs.length=I.card := by simp [xs]
  have nt : (138014931877:ℕ).primeFactorsList.length=4 := by decide +kernel
  have one := Nat.primeFactorsList_prime (pr s second).1
  have two := Nat.primeFactorsList_prime (show Nat.Prime 8191 by norm_num)
  have c₁ := (Nat.perm_primeFactorsList_mul (show 138014931877≠0 by decide) (show 8191≠0 by decide)).length_eq
  have c₂ := (Nat.perm_primeFactorsList_mul (show 138014931877*8191≠0 by decide) s0.ne').length_eq
  simp only [List.length_append,nt,one,two,List.length_cons,List.length_nil] at c₁ c₂
  rw [len,c₂,c₁] at got
  have cnt := mobius_count unit ou.pos.ne'
  change 2*I.card=2^u.primeFactors.card at cnt
  change _*2^u.primeFactors.card≤_
  omega

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers


open private OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.weighted_bound from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts prime_dvd_prime_pow B_anti one_add_le_B two_mul_le kernel_balance_one)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1 (simple_of_unique_repeated)


namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1

private theorem next_below {a e : ℕ} {P K : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : K ⊆ P) (nz : 257 ∉ K) (β : ℕ → ℚ)
    (outside : ∀ p, 182000 ≤ p → β p = (((p:ℚ)+1)/((p:ℚ)-1)))
    (within : ∀ c ∈ K, (1+1/(c:ℚ)) ≤ β c ∧ β c ≤ (((c:ℚ)+1)/((c:ℚ)-1)))
    (edges : ∀ c ∈ K, ∀ p ∈ K, c ∣ p+1 →
      (∀ r ∈ K, r ∣ p+1 → c ≤ r) → (1+1/(c:ℚ)) * β p ≤ β c)
    (above : ∀ c ∈ K, (∃ s ∈ K, c ∣ s+1) ∨ (1+1/(c:ℚ)) * (((182000:ℚ)+1)/((182000:ℚ)-1)) ≤ β c)
    (base : 1 ≤ β 3 ∧ 1 ≤ β 7 ∧ 1 ≤ β 31 ∧ 1 ≤ β 127)
    (misc : 1 ≤ β 8191 ∧ 1 ≤ β 4111 ∧ 1 ≤ β 16447)
    (num : (1+1/(2:ℚ)^24)*(((1+(257:ℕ)^2:ℕ):ℚ)/((257^2:ℕ):ℚ))*
      ((β 3*β 7*β 31*β 127*(β 8191*(32768/32767)))*
      ((66049/66046:ℚ)*(β 4111*β 16447)*(131584/131582))) < 2) :
    ∃ p ∈ P, p ∉ K ∧ p < 182000 := by
  classical
  by_contra! allLarge
  have uniq := (facts pr (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) bal).2.2.1
  apply OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.weighted_bound pr ha he bal β
  · intro p hp
    by_cases h : p ∈ K
    · exact within p h
    · rw [show β p = ((p:ℚ)+1)/((p:ℚ)-1) from outside p (allLarge p hp h)]
      exact ⟨one_add_le_B (pr p hp).1.two_le, le_rfl⟩
  · intro p hp c hc hd least hne
    by_cases h : c ∈ K
    · by_cases h' : p ∈ K
      · exact edges c h p h' hd (fun r hr hrd => least r (pr r (sub hr)).1 (pr r (sub hr)).2
            (fun z => nz (Finset.mem_singleton.mp z ▸ hr)) hrd)
      · rcases above c h with ⟨s,hs,hsd⟩ | bound
        · have ec := uniq c (pr c hc).1 (pr c hc).2 (fun z => nz (Finset.mem_singleton.mp z ▸ h))
              p hp s (sub hs) hd hsd
          exact (h' (ec ▸ hs)).elim
        · have high := allLarge p hp h'
          have wp : β p ≤ (((182000:ℚ)+1)/((182000:ℚ)-1)) := (outside p high).le.trans (B_anti (by decide : 2 ≤ 182000) high)
          exact (mul_le_mul_of_nonneg_left wp (by positivity)).trans bound
    · exact (hne (outside c (allLarge c hc h))).elim
  · exact base
  · exact misc.1
  · exact misc.2.1
  · exact misc.2.2
  · exact num

/-- The successor of the least unused prime can only have the factors 2, 257 and
the ordinary primes without a supplier in the retained finite set. -/
private theorem next_shape {a e : ℕ} {P K U : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P, (q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : K ⊆ P) (un : U ⊆ K) (nz : 257 ∉ K)
    (occupied : ∀ q ∈ K, q ∉ U → ∃ s ∈ K, q ∣ s+1)
    {p : ℕ} (hp : p ∈ P) (ho : p ∉ K) (least : ∀ q ∈ P, q ∉ K → p ≤ q) (hi : p < 182000) :
    ∃ k : Fin 18, ∃ j : Fin 3, ∃ V ∈ U.powerset,
      p+1 = 2^k.val*(257^j.val*(∏ q ∈ V,q)) := by
  classical
  obtain ⟨close, _, uniq, _, _, sq, _⟩ := facts pr (prime_dvd_prime_pow (by norm_num : Nat.Prime 257)) bal
  let f := (p+1).factorization
  have nr {q : ℕ} (hq : q ∈ K) : q ∉ ({257} : Finset ℕ) := fun zz => nz (Finset.mem_singleton.mp zz ▸ hq)
  have supp : (p+1).primeFactors ⊆ insert 2 (insert 257 U) := by
    intro q hq
    obtain ⟨prime,div,_⟩ := Nat.mem_primeFactors.mp hq
    by_cases t : q = 2 ∨ q = 257
    · rcases t with rfl | rfl <;> simp
    have nt : q ≠ 2 := fun z => t (Or.inl z)
    have nj : q ∉ ({257}:Finset ℕ) := fun z => t (Or.inr (Finset.mem_singleton.mp z))
    have qP := close q prime nt nj p hp div
    have qK : q ∈ K := by
      by_contra nk
      have small := least q qP nk
      have grow := two_mul_le prime nt (pr p hp).1 (pr p hp).2 div
      have := prime.two_le
      omega
    have qU : q ∈ U := by
      by_contra nu
      obtain ⟨s,hs,ds⟩ := occupied q qK nu
      have eq := uniq q prime nt nj p hp s (sub hs) div ds
      exact ho (eq ▸ hs)
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem qU)
  have cap (q : ℕ) (hq : q ∈ U) : f q < 2 := by
    by_contra! high
    have pq := (pr q (sub (un hq))).1
    have hd := (pq.pow_dvd_iff_le_factorization (Nat.succ_ne_zero p)).mpr high
    exact sq q pq (pr q (sub (un hq))).2 (nr (un hq)) p hp (by simpa [pow_two] using hd)
  let V := U.filter (fun q => f q = 1)
  have cancel : (∏ q ∈ U,q^(f q)) = ∏ q ∈ V,q := by
    change _ = ∏ q ∈ U.filter (fun q => f q = 1),q
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro q hq
    by_cases h : f q = 1
    · simp [h]
    · have z : f q = 0 := by have := cap q hq; omega
      simp [z]
  have h2U : 2 ∉ U := fun h => (pr 2 (sub (un h))).2 rfl
  have h257U : 257 ∉ U := fun h => nz (un h)
  have identity : p+1 = 2^(f 2)*(257^(f 257)*(∏ q ∈ V,q)) := by
    calc p+1 = ∏ q ∈ (p+1).primeFactors,q^(f q) := Nat.prod_primeFactors_pow_factorization (Nat.succ_ne_zero p)
         _ = ∏ q ∈ insert 2 (insert 257 U), q^(f q) := by
           apply Finset.prod_subset supp
           intro q _ hn
           have z : f q = 0 := Finsupp.notMem_support_iff.mp (by simpa [f] using hn)
           simp [z]
         _ = _ := by simp [Finset.prod_insert, h2U, h257U, cancel]
  have bound (q d : ℕ) (pos : 0 < q) (big : 182000 < q^d) : f q < d := by
    by_contra! h
    have qr := Nat.pow_le_pow_right pos h
    have dv : q^(f q) ∣ p+1 := Nat.ordProj_dvd _ _
    have := Nat.le_of_dvd (Nat.succ_pos p) dv
    omega
  exact ⟨⟨_,bound 2 18 (by decide) (by decide)⟩,⟨_,bound 257 3 (by decide) (by decide)⟩,V,
    Finset.mem_powerset.mpr (Finset.filter_subset _ _),identity⟩


private theorem next_choice {a e first : ℕ} {P K U options divisors : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : K ⊆ P) (un : U ⊆ K) (nz : 257 ∉ K)
    (occupied : ∀ q ∈ K, q ∉ U → ∃ s ∈ K, q ∣ s+1)
    (existsLow : ∃ q ∈ P, q ∉ K ∧ q < 182000)
    (lower : ∀ q ∈ P, q ∉ K → first < q)
    (tab : ∀ k : Fin 18, ∀ j : Fin 3, ∀ V ∈ U.powerset,
      let x := 2^k.val*(257^j.val*(∏ q ∈ V,q))-1
      first < x → x < 182000 → x ∈ options ∨ ∃ d ∈ divisors, 1 < d ∧ d < x ∧ d ∣ x) :
    ∃ p ∈ options, p ∈ P ∧ p ∉ K ∧ ∀ q ∈ P, q ∉ K → p ≤ q := by
  classical
  obtain ⟨q,hq,ho,hi⟩ := existsLow
  let R := P \ K
  have rq : q ∈ R := Finset.mem_sdiff.mpr ⟨hq,ho⟩
  let p := R.min' ⟨q,rq⟩
  have pm : p ∈ R := R.min'_mem _
  obtain ⟨hp,outside⟩ := Finset.mem_sdiff.mp pm
  have least (s : ℕ) (hs : s ∈ P) (no : s ∉ K) : p ≤ s :=
    R.min'_le s (Finset.mem_sdiff.mpr ⟨hs,no⟩)
  have up := (least q hq ho).trans_lt hi
  obtain ⟨k,j,V,hV,eq⟩ := next_shape pr bal sub un nz occupied hp outside least up
  have row := tab k j V hV
  dsimp only at row
  rw [← eq,Nat.add_sub_cancel] at row
  refine ⟨p,?_,hp,outside,least⟩
  rcases row (lower p hp outside) up with h | ⟨d,_,gt,lt,div⟩
  · exact h
  · rcases (Nat.dvd_prime (pr p hp).1).mp div with h | h <;> omega

-- Given first residual prime 7927, classify the least prime remaining after its removal.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2200000 in
theorem next_after_7927 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ⊆ P)
    (lower : ∀ q ∈ P, q ∉ (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) → 7927 < q)
    (hit : 8191∈P ∨ 16447∈P) :
    ∃ p ∈ ({8191,8221,16447,19531,32887,131071,156217} : Finset ℕ), p ∈ P ∧ p ∉ (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ∧
        ∀ q ∈ P, q ∉ (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) → p ≤ q := by
  classical
  have low : ∃ p ∈ P, p ∉ (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ∧ p < 182000 := by
    rcases hit with p|p
    · exact ⟨8191,p,by decide,by decide⟩
    · exact ⟨16447,p,by decide,by decide⟩
  apply next_choice (U := ({19,1783,4111,7927} : Finset ℕ)) (divisors := ({2,3,5,7,11,17,71,83,167,317} : Finset ℕ))
    pr bal sub (by decide) (by decide) (by decide +kernel) low lower
  decide +kernel

-- Given first residual prime 8191, classify the least prime remaining after its removal.
set_option maxRecDepth 16000 in
set_option maxHeartbeats 2200000 in
theorem next_after_8191 {a e : ℕ} {P : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2) (ha : 24 ≤ a) (he : 2 ≤ e)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ⊆ P)
    (lower : ∀ q ∈ P, q ∉ (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) → 8191 < q) :
    ∃ p ∈ ({8221,16381,16447,19531,32887,37657,131071,156217} : Finset ℕ), p ∈ P ∧ p ∉ (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ∧
        ∀ q ∈ P, q ∉ (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) → p ≤ q := by
  classical
  let β (x : ℕ) : ℚ :=
      if x=3 then (306528/181999 : ℚ) else
      if x=5 then (229896/181999 : ℚ) else
      if x=7 then (372738048/324504217 : ℚ) else
      if x=19 then (191580/181999 : ℚ) else
      if x=31 then (186369024/180361009 : ℚ) else
      if x=223 then (326145792/324504217 : ℚ) else
      if x=991 then (180544992/180361009 : ℚ) else
      if x=1783 then (324689784/324504217 : ℚ) else
      if x=4111 then (748388112/748197889 : ℚ) else
      if x=8191 then (1490952192/1490753809 : ℚ) else
      if x∈({127,8191,16447}:Finset ℕ) then 1 else ((x:ℚ)+1)/((x:ℚ)-1)
  have low : ∃ p ∈ P, p ∉ (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ∧ p < 182000 := by
    apply next_below pr ha he bal sub (by decide) β
    · intro x hx
      have hh : x ∉ ({127,8191,16447}:Finset ℕ) := by
        simp only [Finset.mem_insert,Finset.mem_singleton]; omega
      simp only [β, if_neg (show x ≠ 3 by omega), if_neg (show x ≠ 5 by omega), if_neg (show x ≠ 7 by omega), if_neg (show x ≠ 19 by omega), if_neg (show x ≠ 31 by omega), if_neg (show x ≠ 223 by omega), if_neg (show x ≠ 991 by omega), if_neg (show x ≠ 1783 by omega), if_neg (show x ≠ 4111 by omega), if_neg (show x ≠ 8191 by omega), if_neg hh]
    all_goals decide +kernel
  apply next_choice (U := ({19,991,1783,4111,8191} : Finset ℕ)) (divisors := ({2,3,5,7,11,13,17,19,71,167,317} : Finset ℕ))
    pr bal sub (by decide) (by decide) (by decide +kernel) low lower
  decide +kernel



/-- Cancel the eleven ordinary primes common to a branch and retain the precise
abundancy required of every later prime, including both prime-power corrections. -/
theorem residual_ratio {a e r s : ℕ} {P : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (hc : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ⊆ P) (hr : r ∈ P) (hs : s ∈ P)
    (rnew : r ∉ ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) (snew : s ∉ insert r ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) :
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*
      (∏ q ∈ P \ insert s (insert r ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)), (1+1/(q:ℚ))) =
        (138014931877/137975824384:ℚ)/((1+1/(r:ℚ))*(1+1/(s:ℚ))) := by
  classical
  let w (q : ℕ) : ℚ := 1+1/(q:ℚ)
  let K := ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
  have fixed : (∏ q ∈ K,w q) = 275951648768/138014931877 := by decide +kernel
  have sub : insert s (insert r K) ⊆ P := Finset.insert_subset hs (Finset.insert_subset hr hc)
  have decomp := Finset.prod_sdiff (f := w) sub
  rw [Finset.prod_insert snew,Finset.prod_insert rnew,fixed] at decomp
  have whole := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1.balance_q pr (by positivity : 0 < 257^e) bal
  have cor : (((1+257^e:ℕ):ℚ)/((257^e:ℕ):ℚ)) = 1+1/(257:ℚ)^e := by
    push_cast
    field_simp <;> ring
  rw [cor] at whole
  change (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P,w q) = 2 at whole
  rw [← decomp] at whole
  have pos1 : 0 < w r := by dsimp [w]; positivity
  have pos2 : 0 < w s := by dsimp [w]; positivity
  change _ = _ / (w r * w s)
  apply (eq_div_iff (mul_pos pos1 pos2).ne').mpr
  change (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ insert s (insert r K),w q)*(w r*w s) = _
  linear_combination (138014931877/275951648768:ℚ)*whole

private theorem first_from_hit {a e : ℕ} {P C : Finset ℕ}
    (pr : ∀ q ∈ P, q.Prime ∧ q ≠ 2)
    (bal : (2^a+1)*(1+257^e)*(∏ q ∈ P,(q+1)) = 2^(a+1)*257^e*(∏ q ∈ P,q))
    (sub : ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ⊆ P) (gap : ∀ q ∈ P, q ∉ ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 3529 ≤ q)
    (hit : ∃ r ∈ C, r ∈ P) (bound : ∀ r ∈ C, r ≤ 16447 ∧ r ∉ ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
    (down : ∀ r ∈ C, ∀ p ∈ ({7927,8191,8221,16447}:Finset ℕ), p ≤ r → p ∈ C) :
    ∃ r ∈ C, r ∈ P ∧ r ∉ ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ∧ ∀ p ∈ P,p ∉ ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → r ≤ p := by
  classical
  obtain ⟨r,hr,hP⟩ := hit
  let K := ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
  let U := ({19,991,1783,4111}:Finset ℕ)
  let R := P \ K
  have mem : r ∈ R := Finset.mem_sdiff.mpr ⟨hP,(bound r hr).2⟩
  let p := R.min' ⟨r,mem⟩
  have pm : p ∈ R := R.min'_mem _
  obtain ⟨hp,ho⟩ := Finset.mem_sdiff.mp pm
  have least (q : ℕ) (hq : q ∈ P) (hq' : q ∉ K) : p ≤ q :=
    R.min'_le _ (Finset.mem_sdiff.mpr ⟨hq,hq'⟩)
  have prle := least r hP (bound r hr).2
  have hi := prle.trans (bound r hr).1
  obtain ⟨k,j,V,hV,eq⟩ := next_shape (U:=U) pr bal sub (by decide)
    (by decide) (by decide +kernel) hp ho least (by omega)
  have tab : ∀ k : Fin 18, ∀ j : Fin 3, ∀ V ∈ U.powerset,
      let x := 2^k.val*(257^j.val*(∏ q ∈ V,q))-1
      3529 ≤ x → x ≤ 16447 → x ≠ 4111 → x ∈ ({7927,8191,8221,16447}:Finset ℕ) ∨
        ∃ d ∈ ({2,3,5,7,17,19,71,167}:Finset ℕ), 1<d ∧ d<x ∧ d∣x := by decide +kernel
  have entry := tab k j V hV
  dsimp only at entry
  rw [←eq,Nat.add_sub_cancel] at entry
  rcases entry (gap p hp ho) hi (fun z => ho (z ▸ (by decide : 4111 ∈ K))) with v|⟨d,_,hg,hl,hd⟩
  · exact ⟨p,down r hr p v prle,hp,ho,least⟩
  · rcases (Nat.dvd_prime (pr p hp).1).mp hd with h|h <;> omega



private theorem four_of_period {e : ℕ} (he : 2≤e) (period : e%32=0) : 4≤e := by omega

private theorem member {n q : ℕ} (hn : n ≠ 0) :
    q ∈ (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ)) ↔ q.Prime ∧ q∣n ∧ q≠2 ∧ q≠257 := by
  simp only [Finset.mem_filter,Finset.mem_erase,Finset.mem_singleton,Nat.mem_primeFactors]
  tauto

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8000 in
private theorem ground {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (rep : ∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257)
    (s5 : 5∣n) (s19 : 19∣n) (s7 : 7∣n) (s31 : 31∣n) (s223 : 223∣n)
    (s991 : 991∣n) (s1783 : 1783∣n) (s4111 : 4111∣n)
    (bound : ∀ q : ℕ, q.Prime → q∣n → q∈({2,257,3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ∨ 3529≤q) :
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    (∀ q∈P,q.Prime ∧ q≠2) ∧ 2≤e ∧
    ((2^a+1)*(1+257^e)*(∏q∈P,(q+1))=2^(a+1)*257^e*(∏q∈P,q)) ∧
    ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)⊆P ∧ (∀q∈P,q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 3529≤q) := by
  dsimp only
  have nz := h.2.ne'
  obtain ⟨hd,simple⟩ := simple_of_unique_repeated nz rep
  have z : Nat.Prime 257 := by norm_num
  have zm : 257∈n.primeFactors := Nat.mem_primeFactors.mpr ⟨z,hd,nz⟩
  obtain ⟨pr,bal⟩ := kernel_balance_one h zm (by decide) simple
  rw [Nat.factorization_def n Nat.prime_two] at bal
  have me {q : ℕ} (pq : q.Prime) (n2 : q≠2) (n257 : q≠257) (dv : q∣n) :
      q ∈ (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ)) := (member nz).mpr ⟨pq,dv,n2,n257⟩
  have h5 := me (by norm_num) (by decide) (by decide) s5
  have h3 := (facts pr (prime_dvd_prime_pow z) bal).1 3 Nat.prime_three
    (by decide) (by decide) 5 h5 (by decide)
  refine ⟨pr,(z.pow_dvd_iff_le_factorization nz).mp ((rep _).mpr rfl).2.2,bal,?_,?_⟩
  · intro q hq
    simp only [Finset.mem_insert,Finset.mem_singleton] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact h3
    · exact h5
    · exact me (by norm_num) (by decide) (by decide) s7
    · exact me (by norm_num) (by decide) (by decide) s19
    · exact me (by norm_num) (by decide) (by decide) s31
    · exact me (by norm_num) (by decide) (by decide) s223
    · exact me (by norm_num) (by decide) (by decide) s991
    · exact me (by norm_num) (by decide) (by decide) s1783
    · exact me (by norm_num) (by decide) (by decide) s4111
  · intro q hq ho
    obtain ⟨pq,dv,q2,q257⟩ := (member nz).mp hq
    rcases bound q pq dv with small|large
    · rcases Finset.mem_insert.mp small with t|other
      · exact (q2 t).elim
      rcases Finset.mem_insert.mp other with t|old
      · exact (q257 t).elim
      · exact (ho old).elim
    · exact large

private theorem original_gap {n r : ℕ} (nz : n ≠ 0) (lo : 3529≤r)
    (least : ∀ q ∈ (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ)), q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → r≤q) :
    ∀ q : ℕ, q.Prime → q∣n → q∈({2,257,3,5,7,19,31,223,991,1783,4111}:Finset ℕ) ∨ 3529≤q := by
  intro q pq dv
  by_cases hk : q∈({2,257,3,5,7,19,31,223,991,1783,4111}:Finset ℕ)
  · exact Or.inl hk
  right
  have nf : q≠2 ∧ q≠257 ∧ q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) := by
    simpa only [Finset.mem_insert,Finset.mem_singleton,not_or] using hk
  exact lo.trans (least q ((member nz).mpr ⟨pq,dv,nf.1,nf.2.1⟩) nf.2.2)


/-- Bound the binary exponent when 7927 is first outside the nine forced ordinary primes. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let K := (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%32=0 → a%16=8 → 24≤a → ¬607∣n → K⊆P →
    (∀ d∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬d∣a) → (∀ q∈P, q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 7927≤q) →
    ∀ s∈({8191,16447}:Finset ℕ), s∈P → s∉K → (∀ q∈P,q∉K → s≤q) →
    (s=16447 → 8191∉P ∧ 8221∉P) → (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ insert s K,(1+1/(q:ℚ))) = (138014931877/137975824384:ℚ)/((1+1/(7927:ℚ))*(1+1/(s:ℚ))) →
    5155*2^(a/8).primeFactors.card ≤ 2*(e+25775) → a≤A


/-- Bound the binary exponent when 8191 is first outside the nine forced ordinary primes. -/
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ,
    let a := padicValNat 2 n
    let e := n.factorization 257
    let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
    let K := (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))
    Erdos1052.IsUnitaryPerfect n → (∀ q, q.Prime ∧ q≠2 ∧ q^2∣n ↔ q=257) →
    e%32=0 → a%16=8 → 24≤a → ¬607∣n → K⊆P →
    (∀ d∈({3,7,29,31,37,43,53,67,103,113}:Finset ℕ), ¬d∣a) → (∀ q∈P, q∉({3,5,7,19,31,223,991,1783,4111}:Finset ℕ) → 8191≤q) →
    ∀ s∈({8221,16381,16447,19531,32887,37657,131071,156217}:Finset ℕ), s∈P → s∉K → (∀ q∈P,q∉K → s≤q) →
    (1+1/(2:ℚ)^a)*(1+1/(257:ℚ)^e)*(∏ q ∈ P \ insert s K,(1+1/(q:ℚ))) = (138014931877/137975824384:ℚ)/((1+1/(8191:ℚ))*(1+1/(s:ℚ))) →
    5155*2^(a/8).primeFactors.card ≤ 2*(e+30930) → a≤A


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨B1,h1⟩ ⟨B2,h2⟩
  refine ⟨max B1 (B2),?_⟩
  intro n h rep em am large d5 d19 d7 d31 d223 no607 d991 d1783 d4111 initial sieve
  let P := (n.primeFactors.erase 2).filter (fun q => q ∉ ({257}:Finset ℕ))
  obtain ⟨pr,he,bal,core,gap⟩ := ground h rep d5 d19 d7 d31 d223 d991 d1783 d4111 initial
  have zP : 257∉P := by simp [P]
  have e4 := four_of_period he em
  have forced := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths.forced_two pr zP large e4 bal core gap
  have hit : ∃ r ∈ ({7927,8191}:Finset ℕ), r ∈ P := by
    rcases forced with hd|hd
    · exact ⟨7927,by decide,hd⟩
    · exact ⟨8191,by decide,hd⟩
  obtain ⟨r,hs,rp,rnew,least⟩ := first_from_hit pr bal core gap hit (by decide) (by decide)
  simp only [Finset.mem_insert,Finset.mem_singleton] at hs
  rcases hs with rfl|rfl
  · have sub : (insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ⊆ P := Finset.insert_subset rp core
    have lower (q : ℕ) (hq : q∈P) (ho : q∉(insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))) : 7927<q := by
      rw [Finset.mem_insert,not_or] at ho
      exact lt_of_le_of_ne (least q hq ho.2) (Ne.symm ho.1)
    have deepShape (missing : 8191∉P) := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.PrimePaths.without8191 pr zP large e4 bal core rp missing
    have hitSmall : 8191∈P ∨ 16447∈P := by
      by_cases p : 8191∈P
      · exact Or.inl p
      · exact Or.inr ((deepShape p).2)
    obtain ⟨s,choice,sp,sout,second⟩ := next_after_7927 pr large he bal sub lower hitSmall
    have rr := residual_ratio (r:=7927) (s:=s) pr bal core rp sp rnew sout
    have outside (q : ℕ) (qq : q∈({8191,16447}:Finset ℕ)) : q∉(insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) := (by decide : ∀ j∈({8191,16447}:Finset ℕ),j∉(insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))) q qq
    have least8191 (yes : 8191∈P) : s≤8191 := second _ yes (outside _ (by decide))
    have newChoice : s∈({8191,16447}:Finset ℕ) := by
      by_cases yes : 8191∈P
      · exact (by decide : ∀ v∈({8191,8221,16447,19531,32887,131071,156217}:Finset ℕ), v≤8191 → v∈({8191,16447}:Finset ℕ)) s choice (least8191 yes)
      · obtain ⟨no8221,yes16447⟩ := deepShape yes
        have lim := second _ yes16447 (outside _ (by decide))
        have n1 : s≠8191 := fun h => yes (h ▸ sp)
        have n2 : s≠8221 := fun h => no8221 (h ▸ sp)
        exact (by decide : ∀ v∈({8191,8221,16447,19531,32887,131071,156217}:Finset ℕ), v≤16447 → v≠8191 → v≠8221 → v∈({8191,16447}:Finset ℕ)) s choice lim n1 n2
    have shape (eq : s=16447) : 8191∉P ∧ 8221∉P := by
      have no8 : 8191∉P := fun yes => (by decide : ¬16447≤8191) (eq ▸ least8191 yes)
      obtain ⟨no82,_⟩ := deepShape no8
      exact ⟨no8,no82⟩
    have pairExp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.pair_exponential_count pr core bal am rp sp (fun sc => sout (Finset.mem_insert_of_mem sc)) (fun eq => sout (eq ▸ Finset.mem_insert_self _ _)) ((by decide : ∀ p ∈ ({8191,8221,16447,19531,32887,131071,156217}:Finset ℕ), p≤228223) s choice)
    have hb := h1 n h rep em am large no607 sub sieve least s newChoice sp sout second shape rr pairExp
    exact hb.trans (le_max_left B1 _)
  · have sub : (insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) ⊆ P := Finset.insert_subset rp core
    have lower (q : ℕ) (hq : q∈P) (ho : q∉(insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ))) : 8191<q := by
      rw [Finset.mem_insert,not_or] at ho
      exact lt_of_le_of_ne (least q hq ho.2) (Ne.symm ho.1)
    obtain ⟨s,choice,sp,sout,second⟩ := next_after_8191 pr large he bal sub lower
    have rr := residual_ratio (r:=8191) (s:=s) pr bal core rp sp rnew sout
    have pairExp := OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.BinaryLayers.mersenne_exponential_count pr core bal am rp sp (fun sc => sout (Finset.mem_insert_of_mem sc)) (fun eq => sout (eq ▸ Finset.mem_insert_self _ _)) ((by decide : ∀ p ∈ ({8221,16381,16447,19531,32887,37657,131071,156217}:Finset ℕ), p≤156217) s choice)
    have hb := h2 n h rep em am large no607 sub sieve least s choice sp sout second rr pairExp
    exact hb.trans ((le_refl B2).trans (le_max_right B1 _))


set_option maxHeartbeats 1800000 in
set_option maxRecDepth 12000 in
theorem steps_necessary : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1.H1 → H1 ∧ H2 := by
  rintro ⟨A,hA⟩
  refine ⟨?_ ,?_ ⟩
  · refine ⟨A,?_⟩
    intro n
    dsimp only
    intro h rep em am large no607 sub sieve least s _ _ _ _ _ _ _
    have dv {q : ℕ} (hq : q ∈ insert 7927 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) : q∣n := ((member h.2.ne').mp (sub hq)).2.1
    exact hA n h rep em am large (dv (by decide)) (dv (by decide)) (dv (by decide))
      (dv (by decide)) (dv (by decide)) no607 (dv (by decide)) (dv (by decide))
      (dv (by decide)) (original_gap h.2.ne' (by decide : 3529≤7927) least) sieve
  · refine ⟨A,?_⟩
    intro n
    dsimp only
    intro h rep em am large no607 sub sieve least s _ _ _ _ _ _
    have dv {q : ℕ} (hq : q ∈ insert 8191 ({3,5,7,19,31,223,991,1783,4111}:Finset ℕ)) : q∣n := ((member h.2.ne').mp (sub hq)).2.1
    exact hA n h rep em am large (dv (by decide)) (dv (by decide)) (dv (by decide))
      (dv (by decide)) (dv (by decide)) no607 (dv (by decide)) (dv (by decide))
      (dv (by decide)) (original_gap h.2.ne' (by decide : 3529≤8191) least) sieve

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
