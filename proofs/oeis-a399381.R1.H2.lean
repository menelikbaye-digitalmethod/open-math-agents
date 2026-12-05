import OMAReductions.R_oeis_a399381_R1
import Mathlib

/-!
# Long initial runs of squarefree failures for A399381 and A399382

Aidan Markey posed the common-mean problem. The previously published proof at
https://github.com/Mapika/open-math-agents/tree/78f1e96f9a9384b319057341fe886be71254de62/research/squarefree-multiplier-means
uses square-divisor incidences. This formal argument splits primes at the integer square root
of the sample size. Small primes use a single residue class and Chebyshev's bound already
formalized in mathlib. Large primes are counted by products, with factorization multiplicity
bounded by the elementary divisor estimate. This gives a uniform estimate in both signs.
-/

namespace SquarefreeSieve
open Finset

def val (s : Bool) (n k : ℕ) := if s then k*n+1 else k*n-1

private theorem same_residue (s : Bool) {n x y m : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hy : 0 < y) (hx' : m ∣ val s n x) (hy' : m ∣ val s n y) : x ≡ y [MOD m] := by
  have I : 1≤x*n := Nat.mul_pos hx hn
  have J : 1≤y*n := Nat.mul_pos hy hn
  rw [←ZMod.natCast_eq_natCast_iff]
  have h₁ := (ZMod.natCast_eq_zero_iff _ m).mpr hx'
  have h₂ := (ZMod.natCast_eq_zero_iff _ m).mpr hy'
  cases s
  · simp only [val,Bool.false_eq_true,ite_false,Nat.cast_sub I,Nat.cast_sub J,Nat.cast_one,Nat.cast_mul] at h₁ h₂
    linear_combination (y : ZMod m) * h₁ - (x : ZMod m) * h₂
  · simp only [val,ite_true,Nat.cast_add,Nat.cast_one,Nat.cast_mul] at h₁ h₂
    linear_combination (x : ZMod m) * h₂ - (y : ZMod m) * h₁

theorem one_fiber (s : Bool) (n a L m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    (((Ioc a (a+L)).filter (fun x => m ∣ val s n x)).card : ℚ) ≤ L/(m:ℚ)+1 := by
  classical
  let B := (Ioc a (a+L)).filter fun x => m ∣ val s n x
  by_cases h : B.Nonempty
  · obtain ⟨v,hv⟩ := h
    have hv' := mem_filter.mp hv
    let C := (Ioc a (a+L)).filter fun x => x ≡ v [MOD m]
    have sub : B ⊆ C := by
      intro x hx
      have hx' := mem_filter.mp hx
      exact mem_filter.mpr ⟨hx'.1, same_residue s hn (by have := (mem_Ioc.mp hx'.1).1; omega)
        (by have := (mem_Ioc.mp hv'.1).1; omega) hx'.2 hv'.2⟩
    apply le_trans (Nat.cast_le.mpr (card_le_card sub))
    have hc := Nat.Ioc_filter_modEq_card a (a+L) hm v
    change (C.card : ℤ) = _ at hc
    have hp : 0 < (m:ℚ) := by exact_mod_cast hm
    have z₁ := Int.floor_le (((a:ℚ)+L-v)/m)
    have z₂ := Int.lt_floor_add_one (((a:ℚ)-v)/m)
    rw [max_eq_left (sub_nonneg.mpr (Int.floor_mono (by push_cast; exact div_le_div_of_nonneg_right (by linarith [Nat.cast_nonneg (α:=ℚ) L]) hp.le)))] at hc
    have hcr := congrArg (fun x : ℤ => (x:ℚ)) hc
    push_cast at hcr
    change (C.card : ℚ) ≤ _
    rw [hcr]
    linarith [show ((a:ℚ)+L-v)/m-((a:ℚ)-v)/m=L/m by ring]
  · have z := Finset.not_nonempty_iff_eq_empty.mp h
    change (B.card:ℚ) ≤ _
    rw [z]; simp; positivity

private theorem mass_all (u : ℕ) :
    (∑ i ∈ range u, (1:ℚ)/(i+2:ℕ)^2) ≤ 3/4 := by
  have hh : ∀ k : ℕ, (∑ i ∈ range k, (1:ℚ)/(i+3:ℕ)^2) ≤ 1/2 - 1/(k+2:ℕ) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [sum_range_succ]
      push_cast at *
      have h : (1:ℚ)/(k+3:ℚ)^2 ≤ 1/(k+2:ℚ)-1/(k+3:ℚ) := by
        field_simp; nlinarith only [Nat.cast_nonneg (α:=ℚ) k]
      rw [show (k:ℚ)+1+2=k+3 by ring]; linarith
  cases u with
  | zero => norm_num
  | succ k =>
    rw [sum_range_succ']
    have h := hh k
    push_cast at *
    have hz : 0 ≤ (1:ℚ)/((k:ℚ)+2) := by positivity
    norm_num only [Nat.cast_ofNat, add_assoc, one_add_one_eq_two] at *
    norm_num at ⊢
    simp only [one_div] at h hz; linarith


private theorem prime_mass (T : ℕ) : (∑ p ∈ T.primesLE, 1 / (p:ℚ)^2) ≤ 3/4 := by
  have sub : T.primesLE ⊆ Ico 2 (T+1) := by
    intro p hp
    obtain ⟨hpt,hp⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hp.two_le, by omega⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)^2) sub (by intros; positivity))
  rw [sum_Ico_eq_sum_range]
  simpa [Nat.add_comm] using mass_all (T+1-2)

open Classical in
/-- Multipliers in the indicated interval obstructed by a prime above the cutoff. -/
noncomputable def large (s : Bool) (n a L T : ℕ) : Finset ℕ :=
  (Ioc a (a+L)).filter fun k => ∃ p : ℕ, p.Prime ∧ T < p ∧ p^2 ∣ val s n k

open Classical in
theorem many_large (s : Bool) (n a L T : ℕ) (hn : 0 < n)
    (fail : ∀ k ∈ Ioc a (a+L), ¬Squarefree (val s n k)) :
    (L:ℚ)/4 ≤ (large s n a L T).card + (T.primeCounting:ℚ) := by
  let B (p : ℕ) := (Ioc a (a+L)).filter fun x => p^2 ∣ val s n x
  have cover : Ioc a (a+L) ⊆ large s n a L T ∪ T.primesLE.biUnion B := by
    intro x hx
    have h := fail x hx
    rw [Nat.squarefree_iff_prime_squarefree] at h
    push Not at h
    obtain ⟨p,hp,hd⟩ := h
    have hdd : p^2 ∣ val s n x := by simpa only [pow_two] using hd
    by_cases hpt : p ≤ T
    · exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨p,Nat.mem_primesLE.mpr ⟨hpt,hp⟩,mem_filter.mpr ⟨hx,hdd⟩⟩))
    · exact mem_union.mpr (.inl (mem_filter.mpr ⟨hx,p,hp,by omega,hdd⟩))
  have cardBound := (card_le_card cover).trans (card_union_le _ _)
  have hb : (L:ℚ) ≤ ((large s n a L T).card:ℚ) + ∑ p ∈ T.primesLE, ((B p).card:ℚ) := by
    have h := cardBound.trans (Nat.add_le_add_left (card_biUnion_le (s:=T.primesLE) (t:=B)) _)
    simpa using (Nat.cast_le (α:=ℚ)).mpr h
  have hf : (∑ p ∈ T.primesLE, ((B p).card:ℚ)) ≤
      ∑ p ∈ T.primesLE, ((L:ℚ)*(1/(p:ℚ)^2)+1) := by
    apply sum_le_sum; intro p hp
    have h := one_fiber s n a L (p^2) hn (pow_pos (Nat.mem_primesLE.mp hp).2.pos _)
    simpa [B,div_eq_mul_inv] using h
  rw [sum_add_distrib,←mul_sum] at hf
  simp only [sum_const,nsmul_eq_mul,mul_one,Nat.primesLE_card_eq_primeCounting] at hf
  have h := mul_le_mul_of_nonneg_left (prime_mass T) (Nat.cast_nonneg (α:=ℚ) L)
  linarith

end SquarefreeSieve

namespace SquarefreeSieve
open Filter Finset

noncomputable def threshold (L : ℕ) : ℕ := ⌊(L:ℝ)*Real.log L/64⌋₊

theorem cutoff_small : ∀ᶠ L : ℕ in atTop, 8*(threshold L).primeCounting ≤ L := by
  have lg : Tendsto (fun L : ℕ => Real.log (L:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have xge : ∀ᶠ L : ℕ in atTop, (L:ℝ) ≤ L*Real.log L/64 := by
    filter_upwards [lg.eventually_ge_atTop 64] with L hL
    nlinarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg (α:=ℝ) L)]
  have xlim : Tendsto (fun L : ℕ => (L:ℝ)*Real.log L/64) atTop atTop :=
    tendsto_atTop_mono' _ xge tendsto_natCast_atTop_atTop
  have pc := xlim.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : 0<(1:ℝ)))
  filter_upwards [xge,lg.eventually_ge_atTop 64,pc,eventually_ge_atTop 2] with L hx hl h hL
  let x := (L:ℝ)*Real.log L/64
  have hlp : 0<(L:ℝ) := by exact_mod_cast (by omega : 0<L)
  have hℓ : Real.log (L:ℝ) ≤ Real.log x := Real.log_le_log hlp hx
  have hlpos : 0 < Real.log (L:ℝ) := by linarith
  have hxpos : 0 < Real.log x := lt_of_lt_of_le hlpos hℓ
  have hlog : Real.log 4 + 1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  change ((threshold L).primeCounting:ℝ) ≤ (Real.log 4+1)*x/Real.log x at h
  have h' := (le_div_iff₀ hxpos).mp h
  have h'' := mul_le_mul_of_nonneg_right hlog (le_trans hlp.le hx)
  change _ ≤ 4*x at h''
  have H : (8:ℝ)*(threshold L).primeCounting ≤ L := by
    by_contra! neg
    have bad := mul_lt_mul_of_pos_right neg hlpos
    have A := mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg (α:=ℝ) (threshold L).primeCounting)
    dsimp [x] at h'' h' A
    nlinarith only [bad,h'',h',A,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hlpos.le]
  exact_mod_cast H

open Classical in
theorem positive_fraction : ∀ᶠ L : ℕ in atTop, ∀ s n a, 0<n →
    (∀ k ∈ Ioc a (a+L), ¬Squarefree (val s n k)) →
    L ≤ 8*(large s n a L (threshold L)).card := by
  filter_upwards [cutoff_small] with L hL
  intro s n a hn hf
  have h := many_large s n a L (threshold L) hn hf
  have h' : (8:ℚ)*(threshold L).primeCounting ≤ L := by exact_mod_cast hL
  have hh : (L:ℚ) ≤ 8*(large s n a L (threshold L)).card := by linarith
  exact_mod_cast hh

end SquarefreeSieve

namespace SquarefreeSieve
open Finset Filter

open Classical in
noncomputable def failed (s : Bool) (N K : ℕ) := (Ioc 0 N).filter fun n =>
  ∀ k ∈ Icc 1 K, ¬Squarefree (val s n k)

def tailPrimes (T N K : ℕ) := ((N*K+1).sqrt.primesLE).filter (T < ·)

private theorem prime_set {s n k L N T p} (hL : 0 < L) (hn : n ∈ Ioc 0 N)
    (hk : k ∈ Ioc L (L+L)) (hp : p.Prime) (hT : T < p) (hd : p^2 ∣ val s n k) :
    p ∈ tailPrimes T N (L+L) := by
  have H := Nat.mul_le_mul (mem_Ioc.mp hk).2 (mem_Ioc.mp hn).2
  have klo : 2 ≤ k := by have := (mem_Ioc.mp hk).1; omega
  have mult : 2≤k*n := by simpa using Nat.mul_le_mul klo (mem_Ioc.mp hn).1
  have above : val s n k ≤ N*(L+L)+1 := by
    rw [Nat.mul_comm N]
    cases s <;> simp [val] <;> omega
  have positive : 0<val s n k := by cases s <;> simp [val]; omega
  exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨Nat.le_sqrt'.mpr ((Nat.le_of_dvd positive hd).trans above),hp⟩,hT⟩

def hit (s : Bool) (n k p : ℕ) : ℚ := if p^2 ∣ val s n k then 1 else 0

def incidences (s : Bool) (L N : ℕ) (P : Finset ℕ) : ℚ :=
  ∑ k ∈ Ioc L (L+L), ∑ p ∈ P, ∑ n ∈ Ioc 0 N, hit s n k p

open Classical in
theorem charge (s : Bool) {L N T : ℕ} (hL : 0 < L) (hT : 8*T.primeCounting ≤ L) :
    ((failed s N (L+L)).card:ℚ)*L ≤ 8*incidences s L N (tailPrimes T N (L+L)) := by
  let I := Ioc L (L+L)
  let J := Ioc 0 N
  let P := tailPrimes T N (L+L)
  let E := hit s
  have enonneg (n k p : ℕ) : 0≤E n k p := by simp [E,hit]; split <;> norm_num
  have low (n : ℕ) (hn : n∈J) :
      (if n∈failed s N (L+L) then (L:ℚ) else 0) ≤ 8*∑ k ∈ I, ∑ p ∈ P, E n k p := by
    split_ifs with good
    · simp only [failed,mem_filter] at good
      have hf := good.2
      have h := many_large s n L L T (mem_Ioc.mp hn).1 (fun k hk => hf k
          (mem_Icc.mpr ⟨by have := (mem_Ioc.mp hk).1; omega,(mem_Ioc.mp hk).2⟩))
      have h' : (8:ℚ)*T.primeCounting ≤ L := by exact_mod_cast hT
      have le : ((large s n L L T).card:ℚ) ≤ ∑ k ∈ I, ∑ p ∈ P, E n k p := by
        simp only [large,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]
        apply sum_le_sum; intro k hk; split_ifs with hh
        · obtain ⟨p,hp,ht,hd⟩ := hh
          have hp' := prime_set hL hn hk hp ht hd
          simpa [E,hit,hd] using (single_le_sum (f:=E n k) (fun q _ => enonneg n k q) hp')
        · exact sum_nonneg (fun q _ => enonneg n k q)
      linarith
    · exact mul_nonneg (by norm_num) (sum_nonneg (fun k _ => sum_nonneg (fun p _ => enonneg n k p)))
  have h := sum_le_sum low
  have rhs : (∑ n ∈ J, 8*∑ k ∈ I, ∑ p ∈ P, E n k p) =
      8*∑ k ∈ I, ∑ p ∈ P, ∑ n ∈ J, E n k p := by
    rw [←mul_sum, sum_comm (s:=J) (t:=I)]
    congr 1; apply sum_congr rfl; intro k _; rw [sum_comm]
  rw [rhs] at h
  have lhs : (∑ n ∈ J, if n ∈ failed s N (L+L) then (L:ℚ) else 0) =
      (failed s N (L+L)).card*(L:ℚ) := by
    rw [←sum_filter]
    have eq : J.filter (· ∈ failed s N (L+L)) = failed s N (L+L) := by
      ext n; simp [failed,J]
    simp [eq]
  rw [lhs] at h
  exact h

theorem fiber_upper (s : Bool) {k N p : ℕ} (hk : 0 < k) (hp : 0 < p) :
    (∑ n ∈ Ioc 0 N, hit s n k p) ≤ (N:ℚ)*(1/(p:ℚ)^2)+1 := by
  have x := one_fiber s k 0 N (p^2) hk (pow_pos hp _)
  simp only [zero_add,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,Nat.cast_pow] at x
  have hc (n : ℕ) : val s k n = val s n k := by simp only [val,Nat.mul_comm]
  simpa only [hit, hc, one_div, div_eq_mul_inv,one_mul] using x

theorem small_prime_count (s : Bool) {L N : ℕ} (P : Finset ℕ)
    (hp : ∀ p ∈ P, 0 < p ∧ p^2 ≤ N) :
    incidences s L N P ≤ (L:ℚ)*(2*N)*(∑ p ∈ P, 1/(p:ℚ)^2) := by
  have ub (k : ℕ) (hk : k ∈ Ioc L (L+L)) (p : ℕ) (h : p ∈ P) :
      (∑ n ∈ Ioc 0 N, hit s n k p) ≤ (2*(N:ℚ))*(1/(p:ℚ)^2) := by
    obtain ⟨pos,lim⟩ := hp p h
    have x := fiber_upper s (N:=N) (by have := (mem_Ioc.mp hk).1; omega : 0<k) pos
    have hh : (1:ℚ) ≤ N/(p:ℚ)^2 := (le_div_iff₀ (by positivity)).mpr (by simpa using (Nat.cast_le (α:=ℚ)).mpr lim)
    simp only [mul_one_div] at x ⊢
    linarith [show (2*(N:ℚ))/(p:ℚ)^2=2*(N/(p:ℚ)^2) by ring]
  apply (sum_le_sum (fun k hk => sum_le_sum (ub k hk))).trans
  simp [←mul_sum]; ring_nf; rfl

end SquarefreeSieve

namespace SquarefreeSieve
open Finset

private theorem by_product (s : Bool) {L N d D : ℕ} (hL : 0 < L)
    (bound : ∀ m, 0 < m → m ≤ (L+L)*N → m.divisors.card ≤ D) :
    (∑ k ∈ Ioc L (L+L), ∑ n ∈ Ioc 0 N, hit s n k d) ≤
        (D:ℚ)*(((L+L)*N+1:ℕ):ℚ)/(d:ℚ)^2 := by
  classical
  let S := ((Ioc L (L+L)) ×ˢ (Ioc 0 N)).filter (fun z : ℕ×ℕ => d^2 ∣ val s z.2 z.1)
  let q (z : ℕ×ℕ) := val s z.2 z.1 / d^2
  let U := (L+L)*N+1
  have mems {z : ℕ×ℕ} (hz : z∈S) :
      0 < z.1 ∧ 0 < z.2 ∧ z.1*z.2≤(L+L)*N ∧ 1 < z.1*z.2 ∧
      0 < val s z.2 z.1 ∧ val s z.2 z.1 ≤ U ∧ q z * d^2 = val s z.2 z.1 := by
    obtain ⟨hz,hd⟩ := mem_filter.mp hz
    obtain ⟨hk,hn⟩ := mem_product.mp hz
    have hlo : 2 ≤ z.1 := by have := (mem_Ioc.mp hk).1; omega
    have hm : 2 ≤ z.1*z.2 := by simpa using Nat.mul_le_mul hlo (mem_Ioc.mp hn).1
    have hmax := Nat.mul_le_mul (mem_Ioc.mp hk).2 (mem_Ioc.mp hn).2
    refine ⟨by omega,(mem_Ioc.mp hn).1,hmax,hm,?_,?_,Nat.div_mul_cancel hd⟩ <;>
      cases s <;> simp only [U,val,Bool.false_eq_true,ite_false,ite_true] <;> omega
  have hmap : (S : Set (ℕ×ℕ)).MapsTo q (Icc 1 (U/d^2)) := by
    intro z hz
    obtain ⟨_,_,_,_,hpos,hupper,hq⟩ := mems hz
    apply mem_Icc.mpr
    exact ⟨by
      by_contra! no
      have hzero : q z = 0 := by omega
      rw [hzero,zero_mul] at hq
      omega,
      Nat.div_le_div_right hupper⟩
  have fiber (j : ℕ) : ((S.filter (q ·=j)).card) ≤ D := by
    let B := S.filter (q ·=j)
    change B.card ≤ D
    by_cases ne : B.Nonempty
    · obtain ⟨v,hv⟩ := ne
      have v₁ := (mem_filter.mp hv).1
      have v₂ := (mem_filter.mp hv).2
      obtain ⟨vk,vn,vb,vm,_,_,vq⟩ := mems v₁
      have same {z : ℕ×ℕ} (hz : z∈B) : z.1*z.2 = v.1*v.2 := by
        obtain ⟨hs,hj⟩ := mem_filter.mp hz
        obtain ⟨_,_,_,hm,_,_,hq⟩ := mems hs
        rw [hj] at hq; rw [v₂] at vq
        cases s <;> simp only [val,Bool.false_eq_true,ite_false,ite_true] at hq vq <;> omega
      apply le_trans ?_ (bound _ (by omega) vb)
      apply card_le_card_of_injOn (s:=B) (t:=(v.1*v.2).divisors) Prod.fst
      · intro z hz
        rw [←same hz]
        exact Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,by have := (mems (mem_filter.mp hz).1).2.2.2.1; omega⟩
      · intro z hz w hw he
        have hz' := same hz
        have hw' := same hw
        change z.1=w.1 at he
        have hzp := (mems (mem_filter.mp hz).1).1
        exact Prod.ext he (Nat.eq_of_mul_eq_mul_left hzp (by rw [hz',he, hw']))
    · rw [not_nonempty_iff_eq_empty.mp ne]; simp
  have ixs : S.card ≤ (U/d^2)*D := by
    rw [card_eq_sum_card_fiberwise hmap]
    simpa using sum_le_sum (s:=Icc 1 (U/d^2)) (fun j _ => fiber j)
  have eq : (S.card:ℚ) = ∑ k ∈ Ioc L (L+L), ∑ n ∈ Ioc 0 N, hit s n k d := by
    simp only [S,card_filter,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,Nat.cast_one,sum_product,hit]
  rw [←eq]
  have hi := (Nat.cast_le (α:=ℚ)).mpr ixs
  by_cases hdp : 0 < d
  · have hd' : (0:ℚ)<d := by exact_mod_cast hdp
    have mul := (Nat.cast_le (α:=ℚ)).mpr (Nat.div_mul_le_self U (d^2))
    push_cast at hi mul
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ ≤ ((U / d^2:ℕ):ℚ)*D * (d:ℚ)^2 := mul_le_mul_of_nonneg_right hi (by positivity)
      _ = ((U / d^2:ℕ):ℚ)*(d:ℚ)^2*D := by ring
      _ ≤ (U:ℚ)*D := mul_le_mul_of_nonneg_right mul (by positivity)
      _ = _ := by simp [U,mul_comm]
  · have hz : d=0 := by omega
    subst d; simpa using hi

theorem large_prime_count (s : Bool) {L N D : ℕ} (hL : 0 < L) (P : Finset ℕ)
    (bound : ∀ m, 0 < m → m ≤ (L+L)*N → m.divisors.card ≤ D) :
    incidences s L N P ≤ (D:ℚ)*(((L+L)*N+1:ℕ):ℚ)*(∑ p ∈ P, 1/(p:ℚ)^2) := by
  unfold incidences; rw [sum_comm, mul_sum]
  apply sum_le_sum; intro p _
  simpa only [one_div,div_eq_mul_inv,one_mul] using by_product (d:=p) s hL bound

end SquarefreeSieve

namespace SquarefreeSieve
open Filter Finset
open scoped Topology

private theorem prime_count_upper : ∀ᶠ u : ℕ in atTop,
    ((2*u).primeCounting:ℝ) ≤ 8*u/Real.log u := by
  have tr : Tendsto (fun u : ℕ => (2:ℝ)*u) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  have pc := tr.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : 0<(1:ℝ)))
  filter_upwards [pc,eventually_ge_atTop 2] with u h hu
  have hp : (1:ℝ)<u := by exact_mod_cast hu
  have hx : (0:ℝ)<u := by linarith
  have lg := Real.log_le_log hx (by linarith : (u:ℝ) ≤ 2*u)
  have hlg := Real.log_pos hp
  have hbig : 0 < Real.log (2*(u:ℝ)) := lt_of_lt_of_le hlg lg
  have floor : ⌊2*(u:ℝ)⌋₊=2*u := by exact_mod_cast Nat.floor_natCast (2*u) (R:=ℝ)
  rw [floor] at h
  have a := (le_div_iff₀ hbig).mp h
  have b := mul_le_mul_of_nonneg_left lg (Nat.cast_nonneg (α:=ℝ) ((2*u).primeCounting))
  apply (le_div_iff₀ hlg).mpr
  have h4 : Real.log 4+1 ≤ 4 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<4)]
  nlinarith only [a,b,mul_le_mul_of_nonneg_right h4 (by positivity : (0:ℝ)≤2*u)]

theorem prime_tail : ∀ᶠ T : ℕ in atTop, ∀ P : Finset ℕ,
    (∀ p ∈ P, p.Prime ∧ T < p) → (∑ p ∈ P, 1/(p:ℝ)^2) ≤ 16/(T*Real.log T) := by
  obtain ⟨T₀,hT₀⟩ := eventually_atTop.1 prime_count_upper
  filter_upwards [eventually_ge_atTop T₀,eventually_ge_atTop 2] with T hT₀' hT
  have hT1 : 1 < (T:ℝ) := by exact_mod_cast hT
  have lpos : 0 < Real.log (T:ℝ) := Real.log_pos hT1
  have shell (u : ℕ) (hu : T≤u) (P : Finset ℕ)
      (hP : ∀ p∈P, p.Prime ∧ u<p ∧ p≤2*u) :
      (∑ p∈P, 1/(p:ℝ)^2) ≤ 8/((u:ℝ)*Real.log T) := by
    have u0 : (0:ℝ)<u := by exact_mod_cast (by omega : 0<u)
    have ulo : 0<Real.log (u:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1<u))
    have card : P.card ≤ (2*u).primeCounting := by
      rw [←Nat.primesLE_card_eq_primeCounting]; apply card_le_card
      intro p hp; obtain ⟨pr,_,ub⟩ := hP p hp; exact Nat.mem_primesLE.mpr ⟨ub,pr⟩
    have H := hT₀ u (hT₀'.trans hu)
    have logle := Real.log_le_log (by linarith : 0<(T:ℝ)) (Nat.cast_le.mpr hu)
    calc
      _ ≤ ∑ _ ∈ P, 1/(u:ℝ)^2 := by
        apply sum_le_sum; intro p hp
        have := (Nat.cast_lt (α:=ℝ)).mpr (hP p hp).2.1
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
      _ = (P.card:ℝ)/(u:ℝ)^2 := by simp [div_eq_mul_inv]
      _ ≤ (8*u/Real.log u)/(u:ℝ)^2 := by
        apply div_le_div_of_nonneg_right ((Nat.cast_le.mpr card).trans H) (by positivity)
      _ = 8/((u:ℝ)*Real.log u) := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr)
  have go (j : ℕ) : ∀ u ≥ T, ∀ P : Finset ℕ, (∀ p∈P, p.Prime ∧ u<p ∧ p≤2^j*u) →
      (∑ p∈P, 1/(p:ℝ)^2) ≤ 16/((u:ℝ)*Real.log T) := by
    induction j with
    | zero =>
      intro u hu P hP
      have h : P=∅ := eq_empty_iff_forall_notMem.mpr (fun p hp => by have hx := (hP p hp).2; simp only [pow_zero,one_mul] at hx; omega)
      rw [h]; simp; positivity
    | succ j ih =>
      intro u hu P hP
      let A := P.filter (· ≤ 2*u)
      let B := P.filter (¬ · ≤ 2*u)
      have a := shell u hu A (fun p hp => by
        obtain ⟨h,h'⟩ := mem_filter.mp hp; exact ⟨(hP p h).1,(hP p h).2.1,h'⟩)
      have b := ih (2*u) (by omega) B (fun p hp => by
        obtain ⟨h,h'⟩ := mem_filter.mp hp
        refine ⟨(hP p h).1,by omega,?_⟩
        simpa only [pow_succ,Nat.mul_assoc] using (hP p h).2.2)
      rw [←sum_filter_add_sum_filter_not P (fun p => p ≤ 2*u)]
      have u0 : (0:ℝ)<u := by exact_mod_cast (by omega : 0<u)
      have he : (16:ℝ)/((2*(u:ℝ))*Real.log T)=8/(u*Real.log T) := by ring
      push_cast at b
      rw [he] at b
      dsimp [A,B] at a b
      exact (add_le_add a b).trans_eq (by ring)
  intro P hP
  apply go (P.sup id) T le_rfl P
  intro p hp
  have z : p ≤ P.sup id := le_sup (f:=id) hp
  obtain ⟨pr,lt⟩ := hP p hp
  refine ⟨pr,lt,z.trans ?_⟩
  exact (Nat.le_of_lt ((P.sup id).lt_two_pow_self)).trans (Nat.le_mul_of_pos_right _ (by omega))
end SquarefreeSieve

namespace SquarefreeSieve
open Filter Finset

private theorem ordinary_tail {P : Finset ℕ} {Y : ℕ} (hY : 0 < Y) (hP : ∀ p∈P,Y<p) :
    (∑ p∈P, 1/(p:ℚ)^2) ≤ 1/(Y:ℚ) := by
  let R := P.sup id
  have sub : P ⊆ Ico (Y+1) (Y+1+R) := by
    intro p hp
    have z : p ≤ R := le_sup (f:=id) hp
    have := hP p hp; exact mem_Ico.mpr ⟨by omega,by omega⟩
  apply (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => 1/(p:ℚ)^2) sub (by intros; positivity)).trans
  rw [sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel_left,Nat.cast_add,Nat.cast_one]
  have aux (r : ℕ) : (∑ i ∈ range r, 1/((Y:ℚ)+1+i)^2) ≤ 1/(Y:ℚ) - 1/((Y:ℚ)+r) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [sum_range_succ]; push_cast
      have h : (0:ℚ)<Y+r := by positivity
      have e : 1/((Y:ℚ)+1+r)^2 ≤ 1/(Y+r)-1/(Y+(r+1)) := by field_simp; nlinarith
      linarith
  exact (aux R).trans (sub_le_self _ (by positivity))

theorem split_estimate (s : Bool) {N L T D : ℕ} (hL : 0 < L) (hN : 0 < N.sqrt)
    (hT : 8*T.primeCounting ≤ L) (bound : ∀ m, 0 < m → m≤(L+L)*N → m.divisors.card ≤ D)
    (hpTail : ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ T < p) →
      (∑ p∈P, 1/(p:ℝ)^2) ≤ 16/(T*Real.log T)) :
    ((failed s N (L+L)).card:ℝ)*L ≤
      8*((L:ℝ)*(2*N)*(16/(T*Real.log T)) +
         (D:ℝ)*(((L+L)*N+1:ℕ):ℝ)/(N.sqrt:ℝ)) := by
  let P := tailPrimes T N (L+L)
  let A := P.filter (· ≤ N.sqrt)
  let B := P.filter (¬ · ≤ N.sqrt)
  have decomp : incidences s L N P = incidences s L N A + incidences s L N B := by
    unfold incidences; rw [←sum_add_distrib]
    apply sum_congr rfl; intro k _
    exact (sum_filter_add_sum_filter_not P (· ≤ N.sqrt) _).symm
  have ca := charge s (N:=N) hL hT
  change _ ≤ 8*incidences s L N P at ca
  rw [decomp] at ca
  have lower := small_prime_count s (L:=L) (N:=N) A (fun p hp => by
    obtain ⟨hp,h⟩ := mem_filter.mp hp
    have pp := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
    exact ⟨pp.pos,Nat.le_sqrt'.mp h⟩)
  have upper := large_prime_count s hL B bound
  have tail := ordinary_tail (P:=B) hN (fun p hp => Nat.lt_of_not_ge (mem_filter.mp hp).2)
  have aq := ca.trans (mul_le_mul_of_nonneg_left (add_le_add lower
      (upper.trans (mul_le_mul_of_nonneg_left tail (by positivity)))) (by norm_num))
  have ar : ((failed s N (L+L)).card:ℝ)*L ≤
      8*((L:ℝ)*(2*N)*(∑ p∈A, 1/(p:ℝ)^2) +
         (D:ℝ)*(((L+L)*N+1:ℕ):ℝ)*(1/(N.sqrt:ℝ))) := by
    have aqR := (Rat.cast_le (K:=ℝ)).mpr aq
    push_cast at aqR ⊢
    exact aqR
  have t := hpTail A (fun p hp => by
    have m := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨(Nat.mem_primesLE.mp m.1).2,m.2⟩)
  exact ar.trans (by rw [mul_one_div]; gcongr)
end SquarefreeSieve

open Finset
namespace SquarefreeSieve

private theorem successor_le_pow_two (e : ℕ) : e+1 ≤ 2^e := by
  induction e with
  | zero => decide
  | succ e ih => rw [pow_succ]; omega

private theorem prime_term_bound (p e s : ℕ) (hs : 0 < s) (hp : 2 ≤ p) :
    (e+1)^s ≤ (if p < 2^s then s^s else 1)*p^e := by
  split_ifs with h
  · have hr := Nat.mod_lt e hs
    have he := Nat.mod_add_div e s
    have hq : e+1 ≤ s*(e/s+1) := by rw [Nat.mul_add]; omega
    have hpow : (2^(e/s))^s ≤ p^e := by
      rw [←pow_mul]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_mul_le_self e s)).trans
        (Nat.pow_le_pow_left hp e)
    calc
      (e+1)^s ≤ (s * 2^(e/s))^s := Nat.pow_le_pow_left
        (hq.trans (Nat.mul_le_mul_left s (successor_le_pow_two _))) s
      _ = s^s * (2^(e/s))^s := mul_pow ..
      _ ≤ _ := Nat.mul_le_mul_left _ hpow
  · rw [one_mul]
    calc
      (e+1)^s ≤ (2^e)^s := Nat.pow_le_pow_left (successor_le_pow_two _) s
      _ = (2^s)^e := by rw [←pow_mul, ←pow_mul, Nat.mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) e

theorem divisor_power_bound (m s : ℕ) (hm : 0 < m) (hs : 0 < s) :
    m.divisors.card ^ s ≤ (s^s)^(2^s) * m := by
  have hprod : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
    Nat.prod_factorization_pow_eq_self hm.ne'
  have hcard : (m.primeFactors.filter (· < 2^s)).card ≤ 2^s := by
    conv_rhs => rw [←Finset.card_range (2^s)]
    exact Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2
  rw [Nat.card_divisors hm.ne', ←Finset.prod_pow]
  calc
    _ ≤ ∏ p ∈ m.primeFactors, ((if p < 2^s then s^s else 1)*p^m.factorization p) :=
      Finset.prod_le_prod' fun p hp => prime_term_bound _ _ _ hs (Nat.prime_of_mem_primeFactors hp).two_le
    _ = (s^s)^(m.primeFactors.filter (· < 2^s)).card * m := by
      rw [Finset.prod_mul_distrib, hprod, ←Finset.prod_filter, Finset.prod_const]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (Nat.pow_pos hs) hcard)
end SquarefreeSieve

namespace SquarefreeSieve
open Finset Filter

private theorem divisor_exists (s : ℕ) (hs : 0 < s) : ∃ c : ℕ, 0 < c ∧ ∀ m, 0 < m → m.divisors.card^s ≤ c*m :=
  ⟨(s^s)^(2^s), Nat.pow_pos (Nat.pow_pos hs),fun m hm => divisor_power_bound m s hm hs⟩

private theorem divisor_bound_real : ∃ B : ℝ, 0 < B ∧ ∀ m N : ℕ,
    0 < m → m ≤ 2*N^2 → (m.divisors.card:ℝ) ≤ B*(N:ℝ)^(1/50:ℝ) := by
  obtain ⟨c,hc,hbound⟩ := divisor_exists 100 (by decide)
  refine ⟨(2*(c:ℝ))^((100:ℝ)⁻¹),by positivity,?_⟩
  intro m N hm hN
  have H : (m.divisors.card:ℝ)^100 ≤ (2*c:ℝ)*(N:ℝ)^2 := by
    have x : (m.divisors.card:ℝ)^100 ≤ c*m := by exact_mod_cast hbound m hm
    have y : (m:ℝ) ≤ 2*(N:ℝ)^2 := by exact_mod_cast hN
    nlinarith only [x,mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α:=ℝ) c)]
  have h := Real.rpow_le_rpow (by positivity) H (by norm_num : (0:ℝ)≤(100:ℝ)⁻¹)
  have re : ((m.divisors.card:ℝ)^100)^((100:ℝ)⁻¹)=(m.divisors.card:ℝ) := by
    convert Real.pow_rpow_inv_natCast (Nat.cast_nonneg (α:=ℝ) m.divisors.card) (by decide : (100:ℕ)≠0) using 1; norm_num
  rw [re,
    Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast_mul (by positivity)] at h
  convert h using 2; norm_num

private theorem threshold_lower : ∀ᶠ L : ℕ in atTop,
    L ≤ threshold L ∧ (L:ℝ)*Real.log L/128 ≤ threshold L := by
  have lg : Tendsto (fun L : ℕ => Real.log (L:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [lg.eventually_ge_atTop 128,eventually_ge_atTop 2] with L hl hL
  have lx : (2:ℝ) ≤ L := by exact_mod_cast hL
  have large := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) L)
  have first : L ≤ threshold L := Nat.le_floor (by linarith)
  have fl := Nat.lt_floor_add_one ((L:ℝ)*Real.log L/64)
  change (L:ℝ)*Real.log L/64 < threshold L + 1 at fl
  exact ⟨first,by linarith⟩

theorem uniform_failures : ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℕ in atTop, ∀ N : ℕ, L ≤ N → ∀ s : Bool,
    ((failed s N (L+L)).card:ℝ)/(N:ℝ) ≤
      32768/((L:ℝ)*(Real.log L)^2) + C*(N:ℝ)^(-(12/25:ℝ)) := by
  obtain ⟨B,hB,divBound⟩ := divisor_bound_real
  refine ⟨48*B,by positivity,?_⟩
  have tlim : Tendsto threshold atTop atTop :=
    tendsto_atTop_mono' _ (threshold_lower.mono fun x hx => hx.1) tendsto_id
  filter_upwards [threshold_lower,cutoff_small,tlim.eventually prime_tail,eventually_ge_atTop 2] with L tl tc tail hL
  intro N hN s
  have lp : 0 < L := by omega
  have np : 0 < N := by omega
  have lpos : (0:ℝ)<L := by exact_mod_cast lp
  have npos : (0:ℝ)<N := by exact_mod_cast np
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast (by omega : 1≤N)
  have M : 0 < N.sqrt := Nat.sqrt_pos.mpr np
  let D := ⌊B*(N:ℝ)^(1/50:ℝ)⌋₊
  have ub (m : ℕ) (hm : 0 < m) (hb : m≤(L+L)*N) : m.divisors.card ≤ D := by
    apply Nat.le_floor
    apply divBound m N hm
    have : L*N≤N*N := Nat.mul_le_mul_right N hN
    nlinarith
  have h := split_estimate s lp M tc ub tail
  have logL : 0 < Real.log (L:ℝ) := Real.log_pos (by exact_mod_cast hL)
  have lg := Real.log_le_log lpos (Nat.cast_le.mpr tl.1)
  have tpos : 0 < ((threshold L):ℝ) := lpos.trans_le (Nat.cast_le.mpr tl.1)
  have b1 : (16:ℝ)/((threshold L)*Real.log (threshold L)) ≤
      2048/((L:ℝ)*(Real.log L)^2) := by
    apply (div_le_div_iff₀ (mul_pos tpos (logL.trans_le lg))
      (by positivity)).mpr
    have ta := mul_le_mul tl.2 lg logL.le tpos.le
    nlinarith only [ta]
  have Dbound : (D:ℝ) ≤ B*(N:ℝ)^(1/50:ℝ) := Nat.floor_le (by positivity)
  have z := @Real.real_sqrt_lt_nat_sqrt_succ N
  have ns1 : (1:ℝ) ≤ N.sqrt := by exact_mod_cast M
  have sr : 0 < Real.sqrt (N:ℝ) := Real.sqrt_pos.mpr npos
  have sqrt_bound : (1:ℝ)/N.sqrt ≤ 2 / Real.sqrt N := by
    apply (div_le_div_iff₀ (by positivity) sr).mpr; linarith
  have numerator : (((L+L)*N+1:ℕ):ℝ) ≤ 3*(L:ℝ)*N := by
    push_cast; nlinarith [mul_le_mul (by exact_mod_cast (show 1≤L by omega) : (1:ℝ)≤L) n1 (by norm_num) lpos.le]
  have poweq : ((N:ℝ)^(1/50:ℝ))/Real.sqrt N = (N:ℝ)^(-(12/25:ℝ)) := by
    rw [Real.sqrt_eq_rpow,←Real.rpow_sub npos]; norm_num
  have b2 : (D:ℝ)*(((L+L)*N+1:ℕ):ℝ)/N.sqrt ≤
      6*B*(L:ℝ)*N*((N:ℝ)^(1/50:ℝ)/Real.sqrt N) := by
    calc
      _ = (D:ℝ)*(((L+L)*N+1:ℕ):ℝ)*(1/N.sqrt) := by ring
      _ ≤ (B*(N:ℝ)^(1/50:ℝ))*(3*(L:ℝ)*N)*(2/Real.sqrt N) := by gcongr
      _ = _ := by ring
  rw [poweq] at b2
  have hh := add_le_add (mul_le_mul_of_nonneg_left b1 (by positivity : (0:ℝ)≤L*(2*N))) b2
  have bound := h.trans (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ)≤8))
  apply (div_le_iff₀ npos).mpr
  apply le_of_mul_le_mul_right (a:= (L:ℝ)) ?_ lpos
  convert bound using 1; ring

end SquarefreeSieve


namespace SquarefreeSieve
open Filter Finset
open scoped Topology Classical

private noncomputable def major (t : ℕ) : ℝ := 393216 / ((t : ℝ) * (Real.log t)^2)

private theorem major_summable : Summable major := by
  apply (summable_condensed_iff_of_eventually_nonneg _ _).mp
  · apply ((Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
      (393216 / (Real.log 2)^2)).congr
    intro n
    simp only [major, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
    by_cases hn : n=0
    · simp [hn]
    · field_simp [hn, Real.log_ne_zero_of_pos_of_ne_one (by norm_num : (0:ℝ)<2) (by norm_num : (2:ℝ)≠1)]
  · filter_upwards with n
    unfold major
    positivity
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have h : (1:ℝ) ≤ n := by exact_mod_cast (show 1≤n by omega)
    have pos : 0 < (n:ℝ) := by linarith
    have h2 : 0 < Real.log (n:ℝ) := Real.log_pos (by exact_mod_cast hn : (1:ℝ) < n)
    have hl := Real.log_le_log pos (show (n:ℝ) ≤ (n+1:ℕ) by exact_mod_cast Nat.le_succ n)
    unfold major
    gcongr
    omega

private theorem half_bound {t L : ℕ} (hL : 3 ≤ L) (ht : t / 2 = L) :
    32768 / ((L:ℝ)*(Real.log L)^2) ≤ major t := by
  have h3 : (3:ℝ) ≤ L := by exact_mod_cast hL
  have htn : (t:ℝ) ≤ 3*(L:ℝ) := by exact_mod_cast (show t ≤ 3*L by omega)
  have hLt : (L:ℝ) ≤ t := by exact_mod_cast (show L≤t by omega)
  have pos : 0 < (L:ℝ) := by linarith
  have hp : 0 < (t:ℝ) := pos.trans_le hLt
  have hl := Real.log_pos (by linarith : (1:ℝ)<L)
  have htlog := Real.log_pos (by linarith : (1:ℝ)<t)
  have hlog := Real.log_le_log hp (show (t:ℝ) ≤ (L:ℝ)^2 by nlinarith [mul_nonneg (show 0≤(L:ℝ)-3 by linarith) pos.le])
  rw [Real.log_pow] at hlog
  push_cast at hlog
  have sqle : (Real.log (t:ℝ))^2 ≤ (2*Real.log L)^2 := by gcongr
  have hprod := mul_le_mul htn sqle (sq_nonneg _) (by positivity)
  unfold major
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [hprod]

private theorem cutoff_bound (N : ℕ) : ((Nat.nthRoot 50 (N^23) : ℕ):ℝ) ≤ (N:ℝ)^(23/50:ℝ) := by
  apply (Real.rpow_le_rpow_iff (by positivity) (by positivity) (by norm_num : (0:ℝ)<50)).mp
  rw [←Real.rpow_mul (by positivity)]
  norm_num
  exact_mod_cast (Nat.pow_nthRoot_le (n:=50) (a:=N^23) (.inl (by decide)))

private theorem sum_switch (s : Bool) (N A T : ℕ) :
    (∑ n ∈ Icc 1 N, (((Ico A T).filter fun t =>
      ∀ k ∈ Icc 1 t, ¬ Squarefree (val s n k)).card : ℝ)) / (N:ℝ) =
    ∑ t ∈ Ico A T, ((failed s N t).card:ℝ)/(N:ℝ) := by
  classical
  rw [←sum_div, show Icc 1 N = Ioc 0 N from Icc_succ_left_eq_Ioc 0 N]
  congr 1
  simp only [failed, card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [sum_comm]

theorem averaged_tail : OMA.R_oeis_a399381_R1.H2 := by
  classical
  intro ε hε
  obtain ⟨C,hC,huniform⟩ := uniform_failures
  obtain ⟨U,hU⟩ := eventually_atTop.mp huniform
  have hs := major_summable.hasSum.tendsto_sum_nat
  have hhalf : 0 < ε/4 := by positivity
  obtain ⟨V,hV⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp hs) (ε/4) hhalf)
  let A := max V (2*(max U 3))
  refine ⟨A,fun s => ?_⟩
  have lim : Tendsto (fun N : ℕ => C*(N:ℝ)^(-(1/50:ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x:=C)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/50)).comp tendsto_natCast_atTop_atTop)
  filter_upwards [lim.eventually_lt_const (show 0 < ε/2 by positivity),eventually_ge_atTop 1] with N hsmall hN
  let T := Nat.nthRoot 50 (N^23)
  have sw := sum_switch s N A T
  simp only [val] at sw
  convert_to (∑ t ∈ Ico A T, ((failed s N t).card:ℝ)/(N:ℝ)) < ε
  · rw [←sw]; congr 1
    apply sum_congr rfl
    intro n _; congr 2; ext t; simp [T]

  by_cases ha : A ≤ T
  swap
  · simpa [Ico_eq_empty_of_le (by omega : T ≤ A)] using hε
  have n1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have npos : 0 < (N:ℝ) := by linarith
  have tN : T ≤ N := by
    have := (cutoff_bound N).trans (Real.rpow_le_self_of_one_le n1 (by norm_num))
    exact_mod_cast this
  have point {t : ℕ} (ht : t ∈ Ico A T) : ((failed s N t).card : ℝ)/(N:ℝ) ≤
      major t + C*(N:ℝ)^(-(12/25:ℝ)) := by
    obtain ⟨lo,hi⟩ := mem_Ico.mp ht
    have lU : U ≤ t/2 := by dsimp [A] at lo; omega
    have l3 : 3 ≤ t/2 := by dsimp [A] at lo; omega
    have sub : failed s N t ⊆ failed s N (t/2+t/2) := by
      intro n hn
      simp only [failed, mem_filter] at hn ⊢
      exact ⟨hn.1,fun k hk => hn.2 k (mem_Icc.mpr
        ⟨(mem_Icc.mp hk).1,by have := (mem_Icc.mp hk).2; omega⟩)⟩
    calc
      _ ≤ ((failed s N (t/2+t/2)).card:ℝ)/(N:ℝ)  := by gcongr
      _ ≤ _ := (hU _ lU N (by omega) s).trans (add_le_add (half_bound l3 rfl) le_rfl)
  have sp := sum_le_sum (fun t ht => point ht)
  rw [sum_add_distrib, sum_const, nsmul_eq_mul] at sp
  have small_sum : ∑ t ∈ Ico A T, major t < ε/2 := by
    have a := hV A (Nat.le_max_left ..)
    have b := hV T ((Nat.le_max_left ..).trans ha)
    rw [Real.dist_eq,abs_lt] at a b
    rw [sum_Ico_eq_sub _ ha]
    linarith
  have cardT : ((Ico A T).card:ℝ) ≤ (N:ℝ)^(23/50:ℝ) :=
    (by exact_mod_cast (show (Ico A T).card ≤ T by simp) : ((Ico A T).card:ℝ) ≤ T).trans (cutoff_bound N)
  have err := mul_le_mul_of_nonneg_right cardT (by positivity : 0≤C*(N:ℝ)^(-(12/25:ℝ)))
  have combine : (N:ℝ)^(23/50:ℝ)*(C*(N:ℝ)^(-(12/25:ℝ))) = C*(N:ℝ)^(-(1/50:ℝ)) := by
    rw [mul_left_comm,←Real.rpow_add npos]; norm_num
  rw [combine] at err
  linarith

end SquarefreeSieve

theorem OMA.solution : OMA.R_oeis_a399381_R1.H2 := SquarefreeSieve.averaged_tail
