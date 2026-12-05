import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3
import Mathlib

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R3.H2.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R3.H2
-- Credit: @csjune

/-!
# Repeated-prime mass and the ordinary supplier graph

The ten specified ordinary prime powers leave a fixed rational factor in the unitary
abundancy product. The least additional ordinary prime can use only unconsumed ordinary
primes and repeated primes in its shift. An injective charge bounds the reciprocal sum
over all remaining ordinary primes by the contributions of its terminal primes.

The resulting finite search gives reciprocal mass at least 1/4,000,000,000 for the repeated
primes when a repeated prime supplies 19423, and at least 1/1,000,000,000,000 without that
supplier assumption. The two starting states use a common kernel-checked recurrence.
The second estimate is the statement proposed in the adjacent PR #90229.

In the repeated-donor case there are at most 7,629,944 repeated primes, and the least one
is at most 30,519,776,000,000,000. The two remaining hypotheses ask for a bound on terminal
primes whose shifts avoid the three available core primes and a bound on the length of a
shortest supplier path from a terminal. Terminals and path lengths together bound the total
number of prime factors, so fixed-cardinality finiteness bounds the binary exponent.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3_H2_R1

open Finset

namespace SimpleForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (smooth_recip one_sub_sum_mul_prod_le)

private lemma sum_subset {A B : Finset ℕ} (sub : A⊆B) (f : ℕ → ℚ)
    (pos : ∀ x∈B, 0≤f x) : ∑ x∈A, f x ≤ ∑ x∈B, f x :=
  sum_le_sum_of_subset_of_nonneg sub (fun x hx _ => pos x hx)

/-- Charge each nonterminal vertex to one child. Injectivity is the
single occurrence of every exterior simple prime on the right-hand side. -/
theorem charge {E L : Finset ℕ} (sub : L⊆E) (ge : ∀ x∈E, 2≤x)
    (child : ∀ x∈E\L, ∃ y∈E, 2*y≤x+1 ∧ y∣x+1)
    (unique : ∀ x∈E, ∀ x'∈E, ∀ y∈E, y∣x+1 → y∣x'+1 → x=x') :
    ∑ x∈E, 1/((x:ℚ)-1) ≤ 2 * ∑ x∈L, 1/((x:ℚ)-1) := by
  classical
  let R := E\L
  let w := fun x : ℕ => (1:ℚ)/((x:ℚ)-1)
  choose! g hg halve edge using child
  have inj : Set.InjOn g R := by
    intro x hx y hy eq
    have ey := edge y hy
    rw [← eq] at ey
    exact unique x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1 _ (hg x hx) (edge x hx) ey
  have paid (x : ℕ) (hx : x∈R) : 2 * w x ≤ w (g x) := by
    have gx : (2:ℚ) ≤ g x := by exact_mod_cast ge _ (hg x hx)
    have xx : (2:ℚ) ≤ x := by exact_mod_cast ge _ (mem_sdiff.mp hx).1
    have scale : (2:ℚ)*(g x) ≤ x+1 := by exact_mod_cast halve x hx
    dsimp only [w]
    field_simp [show 0<(x:ℚ)-1 by linarith, show 0<(g x:ℚ)-1 by linarith]
    linarith
  have all : 2 * (∑ x∈R,w x) ≤ ∑ x∈E,w x := by
    calc
      _ = ∑ x∈R,2*w x := mul_sum ..
      _ ≤ ∑ x∈R,w (g x) := sum_le_sum paid
      _ = ∑ y∈R.image g,w y := (sum_image (f:=w) inj).symm
      _ ≤ _ := sum_subset (by intro z hz; obtain ⟨x,hx,rfl⟩ := mem_image.mp hz; exact hg x hx) w
        (fun y hy => by
          have hyq : (2:ℚ) ≤ y := by exact_mod_cast ge y hy
          exact div_nonneg zero_le_one (by linarith))
  have split : (∑ x∈R,w x) + (∑ x∈L,w x) = ∑ x∈E,w x := sum_sdiff sub
  change ∑ x∈E,w x ≤ 2 * ∑ x∈L,w x
  linarith

/-- In a set with p' ≥ 2p+1 at each successive value, the sum over
all p is at most twice the first possible weight. -/
theorem sparse_sum (Q : Finset ℕ) (a : ℕ) (ha : 2≤a) (floor : ∀ p∈Q, a≤p)
    (gap : ∀ p∈Q, ∀ r∈Q, p<r → 2*p+1 ≤ r) :
    ∑ p∈Q, 1/((p:ℚ)-1) ≤ 2/((a:ℚ)-1) := by
  classical
  induction Q using Finset.strongInductionOn generalizing a with
  | _ Q ih =>
    by_cases ne : Q.Nonempty
    · let p := Q.min' ne
      have hp : p∈Q := min'_mem Q ne
      have low := floor p hp
      have pp : (2:ℚ) ≤ p := by exact_mod_cast ha.trans low
      have aa : (2:ℚ) ≤ a := by exact_mod_cast ha
      have app : (a:ℚ) ≤ p := by exact_mod_cast low
      have rest := ih (Q.erase p) (erase_ssubset hp) (2*p+1) (by omega)
        (fun r hr => gap p hp r (mem_of_mem_erase hr)
          (lt_of_le_of_ne (min'_le Q r (mem_of_mem_erase hr)) (mem_erase.mp hr).1.symm))
        (fun x hx y hy hxy => gap x (mem_of_mem_erase hx) y (mem_of_mem_erase hy) hxy)
      rw [← add_sum_erase Q (fun q : ℕ => 1/((q:ℚ)-1)) hp]
      push_cast at rest
      have scale : 2/(2*(p:ℚ)+1-1) ≤ 1/((p:ℚ)-1) := by
        apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
        linarith
      have bound : 2/((p:ℚ)-1) ≤ 2/((a:ℚ)-1) :=
        div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
      calc
        _ ≤ 1/((p:ℚ)-1)+1/((p:ℚ)-1) := add_le_add (le_refl _) (rest.trans scale)
        _ = 2/((p:ℚ)-1) := by ring
        _ ≤ _ := bound
    · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
      have aq : (2:ℚ) ≤ a := by exact_mod_cast ha
      exact div_nonneg (by norm_num) (by linarith)

/-- Odd parts shared by several leaves give a doubling sequence. -/
theorem same_odd_part {D p r : ℕ} (dp : ∃ i : ℕ, p+1=2^i*D)
    (dr : ∃ j : ℕ, r+1=2^j*D) (lt : p<r) : 2*p+1≤r := by
  obtain ⟨i,hi⟩ := dp
  obtain ⟨j,hj⟩ := dr
  have ij : i<j := by
    by_contra! le
    have le' := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0<2) le)
    omega
  have le := Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega))
  rw [pow_succ, Nat.mul_right_comm, ← hi, ← hj] at le
  omega

/-- Union bound for the complement product in the finite Euler product. -/
theorem one_sub_sum_le_prod {S : Finset ℕ} {v : ℕ → ℚ} (hv : ∀ z∈S, 0≤v z ∧ v z≤1) :
    1 - (∑ z∈S,v z) ≤ ∏ z∈S,(1-v z) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    have px := hv x (mem_insert_self ..)
    have rest := ih fun z hz => hv z (mem_insert_of_mem hz)
    have total : 0≤∑z∈S,v z := sum_nonneg fun z hz => (hv z (mem_insert_of_mem hz)).1
    rw [prod_insert hx,sum_insert hx]
    have scaled := mul_le_mul_of_nonneg_left rest (sub_nonneg.mpr px.2)
    nlinarith only [scaled,mul_nonneg px.1 total]

/-- Bound the reciprocal mass of a finite set of nontrivial integers
supported on S by H/(1-H), with H the sum of the reciprocal primes. -/
theorem supported_sum {S U : Finset ℕ} (pr : ∀ z∈S, z.Prime)
    (good : ∀ u∈U, 1<u ∧ ∀ r, r.Prime → r∣u → r∈S)
    (H : ℚ) (sumH : ∑ z∈S, 1/(z:ℚ) ≤ H) (lt : H<1) :
    ∑ u∈U, 1/(u:ℚ) ≤ H/(1-H) := by
  have n1 : 1∉U := fun h => (lt_irrefl 1) (good 1 h).1
  have tot := smooth_recip S pr (insert 1 U) (by
    intro u hu
    rcases mem_insert.mp hu with rfl | h
    · exact ⟨one_ne_zero,fun q qp q1 => (qp.not_dvd_one q1).elim⟩
    · exact ⟨by have := (good u h).1; omega,(good u h).2⟩)
  rw [sum_insert n1] at tot
  norm_num only [Nat.cast_one,div_one] at tot
  have zp (z) (hz : z∈S) : (1:ℚ)<z := by exact_mod_cast (pr z hz).one_lt
  have lower : 1-H ≤ ∏ z∈S,(1-1/(z:ℚ)) :=
    (sub_le_sub_left sumH 1).trans (one_sub_sum_le_prod fun z hz =>
      ⟨by positivity,(div_le_one (by have := zp z hz; linarith)).mpr (zp z hz).le⟩)
  have inverseProd : (∏ z∈S, ((z:ℚ)/(z-1))) = (∏ z∈S,(1-1/(z:ℚ)))⁻¹ := by
    rw [← Finset.prod_inv_distrib]
    apply prod_congr rfl
    intro z hz
    have vz := zp z hz
    field_simp [ne_of_gt (by linarith : (0:ℚ)<z),ne_of_gt (by linarith : 0<(z:ℚ)-1)]
  rw [inverseProd] at tot
  have cap : (∏ z∈S,(1-1/(z:ℚ)))⁻¹ ≤ (1-H)⁻¹ :=
    inv_anti₀ (sub_pos.mpr lt) lower
  have bound := tot.trans cap
  rw [le_div_iff₀ (sub_pos.mpr lt)]
  have scaled := mul_le_mul_of_nonneg_right bound (sub_nonneg.mpr lt.le)
  rw [inv_mul_cancel₀ (ne_of_gt (sub_pos.mpr lt))] at scaled
  linarith
private theorem leaf_sum {L B S : Finset ℕ} {T : ℕ} (t2 : 2≤T)
    (pr : ∀ x∈L, x.Prime ∧ x≠2) (floor : ∀ x∈L, T≤x)
    (anchors : ∀ x∈L, ∀ y∈L, ∀ b∈B, b∣x+1 → b∣y+1 → x=y)
    (sup : ∀ x∈L, ∀ r : ℕ, r.Prime → r≠2 → r∣x+1 → r∈B ∨ r∈S)
    (ps : ∀ q∈S, q.Prime) {H : ℚ} (harm : ∑ z∈S,1/(z:ℚ) ≤ H) (h1 : H<1) :
    ∑ l∈L, 1/((l:ℚ)-1) ≤ (2+B.card)/((T:ℚ)-1) + 2*H/(1-H) := by
  classical
  let w (x : ℕ) := (1:ℚ)/((x:ℚ)-1)
  let U (x : ℕ) := (x+1)/2^((x+1).factorization 2)
  let A := L.filter fun x => ∃ b∈B, b∣x+1
  let V := L\A
  let M := V.filter fun x => U x=1
  let G := V\M
  have aL : A⊆L := filter_subset _ _
  have vL : V⊆L := sdiff_subset
  have mV : M⊆V := filter_subset _ _
  have gV : G⊆V := sdiff_subset
  have tq : (2:ℚ)≤T := by exact_mod_cast t2
  have charged : ∀ x∈A, ∃ b∈B,b∣x+1 := fun _ hx => (mem_filter.mp hx).2
  choose! donor member edges using charged
  have inj : Set.InjOn donor A := by
    intro x hx y hy eq
    have ey := edges y hy
    rw [←eq] at ey
    exact anchors x (aL hx) y (aL hy) _ (member x hx) (edges x hx) ey
  have count := card_le_card_of_injOn donor (fun x hx => member x hx) inj
  have weighted : ∑ x∈A,w x ≤ (B.card:ℚ)/((T:ℚ)-1) := by
    calc
      _ ≤ ∑ _x∈A, (1:ℚ)/((T:ℚ)-1) := sum_le_sum fun x hx => by
        have xx : (T:ℚ)≤x := by exact_mod_cast floor x (aL hx)
        exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
      _ = (A.card:ℚ)/((T:ℚ)-1) := by simp [nsmul_eq_mul,div_eq_mul_inv]
      _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast count) (by linarith)
  have exactPart (x : ℕ) : x+1=2^((x+1).factorization 2)*U x :=
    (Nat.ordProj_mul_ordCompl_eq_self (x+1) 2).symm
  have msparsity : ∑ x∈M,w x ≤ 2/((T:ℚ)-1) := by
    apply sparse_sum M T t2 (fun x hx => floor x (vL (mV hx)))
    intro x hx y hy hlt
    apply same_odd_part (D:=1) _ _ hlt
    · exact ⟨_,by simpa only [(mem_filter.mp hx).2] using exactPart x⟩
    · exact ⟨_,by simpa only [(mem_filter.mp hy).2] using exactPart y⟩
  have prop (x : ℕ) (hx : x∈G) : 1<U x ∧ ∀ r : ℕ, r.Prime → r∣U x → r∈S := by
    have hV := gV hx
    have hL := vL hV
    have un : U x≠1 := fun eq => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hV,eq⟩)
    have up : 0<U x := Nat.ordCompl_pos 2 (Nat.succ_ne_zero _)
    refine ⟨by omega,?_⟩
    intro r rp d
    have n2 := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero x)
    have r2 : r≠2 := by rintro rfl; exact n2 d
    have nx : r∣x+1 := d.trans (Nat.ordCompl_dvd (x+1) 2)
    exact (sup x hL r rp r2 nx).resolve_left (fun b => (mem_sdiff.mp hV).2
      (mem_filter.mpr ⟨hL,r,b,nx⟩))
  let W := G.image U
  have smooth : ∀ u∈W,1<u ∧ ∀ r, r.Prime → r∣u → r∈S := by
    intro u hu
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    exact prop x hx
  have fsum (u : ℕ) (hu : u∈W) : ∑ x∈G.filter (fun x => U x=u),w x ≤ 2/(u:ℚ) := by
    let D := G.filter fun x => U x=u
    have u2 := (smooth u hu).1
    have uq : (2:ℚ)≤u := by exact_mod_cast u2
    have floor2 (x) (hx : x∈D) : 2*u-1 ≤ x := by
      have hg := (mem_filter.mp hx).1
      have prime := pr x (vL (gV hg))
      have even := even_iff_two_dvd.mp (prime.1.odd_of_ne_two prime.2).add_one
      have e := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero x) even
      have pow2 : 2 ≤ 2^((x+1).factorization 2) := Nat.pow_le_pow_right (by decide : 0<2) e
      have eq := exactPart x
      rw [(mem_filter.mp hx).2] at eq
      have lower := Nat.mul_le_mul_right u pow2
      omega
    have spread (x) (hx : x∈D) (y) (hy : y∈D) (lt : x<y) : 2*x+1≤y := by
      apply same_odd_part (D:=u) _ _ lt
      · exact ⟨_,by simpa only [(mem_filter.mp hx).2] using exactPart x⟩
      · exact ⟨_,by simpa only [(mem_filter.mp hy).2] using exactPart y⟩
    have low := sparse_sum D (2*u-1) (by omega) floor2 spread
    change (∑ x∈D,1/((x:ℚ)-1)) ≤ 2/(u:ℚ)
    refine low.trans ?_
    rw [Nat.cast_sub (by omega : 1≤2*u),Nat.cast_mul,Nat.cast_two,Nat.cast_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by linarith) (by linarith)
  have smoothCap := supported_sum ps smooth H harm h1
  have gweight : ∑ x∈G,w x ≤ 2*H/(1-H) := by
    calc
      _ = ∑ u∈W, ∑ x∈G.filter (fun x => U x=u),w x :=
        (sum_fiberwise_of_maps_to (g:=U) (t:=W) (fun x hx => mem_image_of_mem _ hx) w).symm
      _ ≤ ∑ u∈W, 2/(u:ℚ) := sum_le_sum fsum
      _ = 2 * (∑ u∈W,1/(u:ℚ)) := by rw [mul_sum]; apply sum_congr rfl; intro u _; ring
      _ ≤ 2*(H/(1-H)) := mul_le_mul_of_nonneg_left smoothCap (by norm_num)
      _ = _ := by ring
  have partA : (∑ x∈V,w x) + ∑ x∈A,w x = ∑ x∈L,w x := sum_sdiff aL
  have partM : (∑ x∈G,w x) + ∑ x∈M,w x = ∑ x∈V,w x := sum_sdiff mV
  change ∑ x∈L,w x ≤ _
  rw [add_div]
  linarith

/-- Uniform mass bound for an exterior simple-prime forest beyond T. -/
theorem exterior_mass {E B S : Finset ℕ} {T : ℕ} (t2 : 2≤T)
    (pr : ∀ x∈E, x.Prime ∧ x≠2) (floor : ∀ x∈E, T≤x)
    (unique : ∀ x∈E, ∀ y∈E, ∀ b∈E∪B, b∣x+1 → b∣y+1 → x=y)
    (sup : ∀ x∈E, ∀ r : ℕ, r.Prime → r≠2 → r∣x+1 → r∈E ∨ r∈B ∨ r∈S)
    (ps : ∀ q∈S, q.Prime) {H : ℚ} (harm : ∑ z∈S,1/(z:ℚ) ≤ H) (h1 : H<1) :
    ∑ x∈E,1/(x:ℚ) ≤ (4+2*B.card)/((T:ℚ)-1) + 4*H/(1-H) := by
  classical
  let L := E.filter fun x => ∀ y∈E, ¬y∣x+1
  have sub : L⊆E := filter_subset _ _
  have adjacent (x : ℕ) (hx : x ∈ E\L) : ∃ y∈E, 2*y≤x+1 ∧ y∣x+1 := by
    have ex := (mem_sdiff.mp hx).1
    have nl := (mem_sdiff.mp hx).2
    have st : ¬ ∀ y∈E, ¬y∣x+1 := fun h => nl (mem_filter.mpr ⟨ex,h⟩)
    push Not at st
    obtain ⟨y,hy,div⟩ := st
    obtain ⟨k,hk⟩ := ((pr x ex).1.odd_of_ne_two (pr x ex).2).add_one
    have eq : x+1=2*k := by omega
    have cop := Nat.coprime_two_right.mpr ((pr y hy).1.odd_of_ne_two (pr y hy).2)
    have ky : y∣k := cop.dvd_of_dvd_mul_left (eq ▸ div)
    have xp := (pr x ex).1.two_le
    have small := Nat.le_of_dvd (show 0<k by omega) ky
    exact ⟨y,hy,by omega,div⟩
  have bound := charge sub (fun x hx => (pr x hx).1.two_le) adjacent
    (fun x hx y hy q hq => unique x hx y hy q (mem_union_left _ hq))
  have leaves := leaf_sum t2 (fun x hx => pr x (sub hx)) (fun x hx => floor x (sub hx))
    (fun x hx y hy b hb => unique x (sub hx) y (sub hy) b (mem_union_right _ hb))
    (fun x hx r rp r2 dv => (sup x (sub hx) r rp r2 dv).resolve_left
      (fun re => (mem_filter.mp hx).2 r re dv)) ps harm h1
  have narrow : ∑ x∈E,1/(x:ℚ) ≤ ∑ x∈E,1/((x:ℚ)-1) := by
    apply sum_le_sum
    intro x hx
    have low : (2:ℚ) ≤ x := by exact_mod_cast (pr x hx).1.two_le
    exact div_le_div_of_nonneg_left zero_le_one (by linarith) (by linarith)
  have scaled := mul_le_mul_of_nonneg_left leaves (by norm_num : (0:ℚ)≤2)
  calc
    _ ≤ _ := narrow.trans (bound.trans scaled)
    _ = _ := by ring

end SimpleForest

namespace DonorPeriod

/-- Distinct ordinary prime powers cannot both supply the same simple
odd prime in the exact unitary product. -/
theorem exclusive {n l x y : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (lp : l.Prime)
    (l2 : l≠2) (sq : ¬l^2∣n) (hx : x∈n.primeFactors) (hy : y∈n.primeFactors)
    (ne : x≠y) (hit : l∣1+y^n.factorization y) : ¬l∣1+x^n.factorization x := by
  intro second
  let F := fun p : ℕ => 1+p^n.factorization p
  have sub : ({x,y}:Finset ℕ) ⊆ n.primeFactors := insert_subset hx (singleton_subset_iff.mpr hy)
  have part := prod_dvd_prod_of_subset {x,y} n.primeFactors F sub
  have both : F x * F y ∣ 2*n := by
    simpa only [prod_insert (by simpa using ne : x∉({y}:Finset ℕ)),prod_singleton,
      F,OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn] using part
  have double : l*l∣F x * F y := mul_dvd_mul second hit
  have cop := ((Nat.coprime_primes lp Nat.prime_two).mpr l2).pow_left 2
  exact sq (cop.dvd_of_dvd_mul_left ((pow_two l ▸ double).trans both))

end DonorPeriod

namespace OrdinaryPrimeTree
open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
/-- If every feasible state admits an ordinary prime with the indicated shift and a feasible
successor, then neither of the stated initial states is feasible. The recurrence inspects all
sublists of the unused primes and uses proper divisors only to discard composite candidates. -/
theorem finite_tree (K : ℕ) (B₀ : List ℕ)
    (choice : (K=4000000000 ∧ B₀=[223,3967,8191]) ∨ (K=1000000000000 ∧ B₀=[223,3967,8191,19423]))
    (live : ℕ → ℕ → ℕ → List ℕ → Prop)
    (full : ∀ (a v l : ℕ) (B : List ℕ), 2*v≤a → ¬live a v l B)
    (step : ∀ (a v l : ℕ) (B : List ℕ) (T : ℕ), 2≤T → T≤K →
      (a:ℚ)/(v:ℚ)*((1+1/(2:ℚ)^64)/(1-(1/(K:ℚ))^2)) <
        2*(1-((4+2*(B.length:ℚ))/((T:ℚ)-1)+4*(1/(K:ℚ))/(1-1/(K:ℚ)))) →
      live a v l B → ∃ p : ℕ, p.Prime ∧ l<p ∧ p≤T ∧ p%3=1 ∧
        (∃ D : List ℕ, D.Sublist B ∧ ∃ j : ℕ, 2^j*D.prod=p+1) ∧
        live (a*(p+1)) (v*p) p (p :: B.filter (fun q => (p+1)%q≠0))) :
    ¬live 281474976710656 140740892133313 41347 B₀ := by
  let scale (v : ℕ) := 2 * 2^64 * v * (K^2-1)
  let cost (a : ℕ) := a * (2^64+1) * K^2 * (K-1)
  let load (v : ℕ) (B : List ℕ) := (4+2*B.length) * scale v * (K-1)
  let cutoff (a v l : ℕ) (B : List ℕ) := max (l+1) (load v B / (scale v*(K-5)-cost a) + 2)
  let sieve : List ℕ :=
    [5,7,11,13,17,19,23,29,31,37,41,43,47,59,71,79,89,97,107,113,137,
      211,223,229,233,281,1447,1531,2239,2693,3041,4021,9241,19379,20897,33601]
  let candidates (B : List ℕ) (l T : ℕ) := B.sublists.flatMap fun D =>
    if T+1<D.prod then [] else
    ((List.range 41).map fun j => 2^j*D.prod-1).filter fun p =>
      decide (l<p ∧ p≤T ∧ p%3=1) && sieve.all fun q => q==p || decide (p%q≠0)
  let guard (a v T : ℕ) (B : List ℕ) := decide (2≤T ∧ T≤K ∧
    a/(v:ℚ)*((1+1/(2:ℚ)^64)/(1-(1/(K:ℚ))^2)) <
      2*(1-((4+2*(B.length:ℚ))/((T:ℚ)-1)+4*(1/(K:ℚ))/(1-1/(K:ℚ)))))
  let scan := Nat.rec (motive:=fun _ => ℕ → ℕ → ℕ → List ℕ → Bool)
    (fun a v _ _ => decide (2*v≤a)) (fun _ rec a v l B =>
      let T := cutoff a v l B
      if 2*v≤a then true else guard a v T B && (candidates B l T).all fun p =>
        rec (a*(p+1)) (v*p) p (p::B.filter (fun q => (p+1)%q≠0)))
  have replay (f a v l : ℕ) (B : List ℕ) (checked : scan f a v l B=true) : ¬live a v l B := by
    induction f generalizing a v l B with
    | zero => exact full a v l B (of_decide_eq_true checked)
    | succ f ih =>
      by_cases done' : 2*v≤a
      · exact full a v l B done'
      · let T := cutoff a v l B
        have ok : guard a v T B=true ∧ (candidates B l T).all (fun p => scan f (a*(p+1)) (v*p)
            p (p :: B.filter (fun q => (p+1)%q≠0))) = true :=
          Bool.and_eq_true_iff.mp (by simpa only [scan,if_neg done',T] using checked)
        obtain ⟨t2,tk,strict⟩ := of_decide_eq_true ok.1
        intro h
        obtain ⟨p,pp,lp,pt,p3,⟨D,sub,j,eq⟩,child⟩ := step a v l B T t2 tk strict h
        have kk : K≤1000000000000 := choice.elim (fun h => by omega) (fun h => by omega)
        have dp : 0<D.prod := by
          apply Nat.pos_of_ne_zero
          intro zero
          rw [zero,Nat.mul_zero] at eq
          omega
        have bound : 2^j ≤ p+1 := eq ▸ Nat.le_mul_of_pos_right _ dp
        have jj : j<41 := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by
          change 2^j<2199023255552
          omega)
        have dt : ¬T+1<D.prod := by
          have exp : 0<2^j := by positivity
          have dlow : D.prod ≤ p+1 := eq ▸ Nat.le_mul_of_pos_left _ exp
          omega
        have filtered : (sieve.all fun q => q==p || decide (p%q≠0))=true := by
          apply List.all_eq_true.mpr
          intro q hq
          have qge : ∀ q∈sieve, 2≤q := by decide
          by_cases e : q=p
          · simp [e]
          · have nd : ¬q∣p := fun d => ((Nat.dvd_prime pp).mp d).elim
              (fun h => by have := qge q hq; omega) e
            simp [show p%q≠0 from fun h => nd (Nat.dvd_of_mod_eq_zero h)]
        have member : p∈candidates B l T := by
          apply List.mem_flatMap.mpr
          refine ⟨D,List.mem_sublists.mpr sub,?_⟩
          simp only [if_neg dt,List.mem_filter,Bool.and_eq_true_iff,decide_eq_true_eq]
          exact ⟨List.mem_map.mpr ⟨j,List.mem_range.mpr jj,by rw [eq]; omega⟩,⟨lp,pt,p3⟩,filtered⟩
        exact ih _ _ _ _ (List.all_eq_true.mp ok.2 p member) child
  apply replay 15
  rcases choice with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  all_goals
    clear replay step full live
    decide +revert +kernel

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (one_sub_sum_mul_prod_le one_le_prod_one_add)

/-- A small repeated-prime mass gives a feasible successor at each cutoff. -/
theorem exclude_small_mass {K : ℕ} {B₀ : List ℕ}
    (choice : (K=4000000000 ∧ B₀=[223,3967,8191]) ∨ (K=1000000000000 ∧ B₀=[223,3967,8191,19423]))
    {S E : Finset ℕ} (ps : ∀ z∈S,z.Prime) (tiny : ∑ z∈S,1/(z:ℚ)<1/(K:ℚ))
    (nd : B₀.Nodup) (ord : ∀ b∈B₀,b≤41347)
    (pr : ∀ x∈E,x.Prime ∧ x≠2 ∧ x%3=1 ∧ 41347<x)
    (un : ∀ x∈E,∀ y∈E,∀ r∈E∪B₀.toFinset,r∣x+1 → r∣y+1 → x=y)
    (sq : ∀ x∈E,∀ r∈E∪B₀.toFinset,¬r^2∣x+1)
    (sup : ∀ x∈E,∀ r : ℕ,r.Prime → r≠2 → r∣x+1 → r∈E ∨ r∈B₀ ∨ r∈S)
    (lo : (281474976710656:ℚ)/140740892133313*(∏ x∈E,(1+1/(x:ℚ)))<2)
    (hi : 2≤(281474976710656:ℚ)/140740892133313*
      ((1+1/(2:ℚ)^64)/(1-(1/(K:ℚ))^2))*(∏ x∈E,(1+1/(x:ℚ)))) : False := by
  classical
  let H := 1/(K:ℚ)
  let R := (1+1/(2:ℚ)^64)/(1-H^2)
  let mass (T : ℕ) (B : List ℕ) : ℚ := (4+2*(B.length:ℚ))/((T:ℚ)-1)+4*H/(1-H)
  let live (a v l : ℕ) (B : List ℕ) := ∃ E : Finset ℕ, 0<v ∧ B.Nodup ∧
    (∀ b∈B,b≤l) ∧ (∀ x∈E,x.Prime ∧ x≠2 ∧ x%3=1 ∧ l<x) ∧
    (∀ x∈E,∀ y∈E,∀ r∈E∪B.toFinset,r∣x+1 → r∣y+1 → x=y) ∧
    (∀ x∈E,∀ r∈E∪B.toFinset,¬r^2∣x+1) ∧
    (∀ x∈E,∀ r : ℕ,r.Prime → r≠2 → r∣x+1 → r∈E ∨ r∈B ∨ r∈S) ∧
    (a/(v:ℚ)*(∏ x∈E,(1+1/(x:ℚ)))<2) ∧ (2≤a/(v:ℚ)*R*(∏ x∈E,(1+1/(x:ℚ))))
  have first : live 281474976710656 140740892133313 41347 B₀ :=
    ⟨E,by decide,nd,ord,pr,un,sq,sup,lo,hi⟩
  have kpos : (1:ℚ)<K := by rcases choice with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> norm_num
  have h1 : H<1 := (div_lt_one (by linarith)).mpr kpos
  have far (z : ℕ) (hz : z∈S) : K<z := by
    have zpos : (0:ℚ)<z := by exact_mod_cast (ps z hz).pos
    have one := single_le_sum (f:=fun z : ℕ => 1/(z:ℚ)) (fun _ _ => by positivity) hz
    have cross := (div_lt_div_iff₀ zpos (by linarith : (0:ℚ)<K)).mp (one.trans_lt tiny)
    exact_mod_cast (by linarith : (K:ℚ)<z)
  apply finite_tree K B₀ choice live _ _ first
  · rintro a v l B cap ⟨E,den,distinct,orderB,primes,unique,square,support,below,above⟩
    have dv : (0:ℚ)<v := by exact_mod_cast den
    have lower : (2:ℚ)≤(a:ℚ)/v := (le_div_iff₀ dv).mpr (by exact_mod_cast cap)
    have rest := one_le_prod_one_add E (fun x : ℕ => 1/(x:ℚ)) (fun _ _ => by positivity)
    have cmp := mul_le_mul_of_nonneg_left rest (le_trans (by norm_num) lower)
    linarith [below]
  · rintro a v l B T t2 tk sep ⟨E,den,distinct,orderB,primes,unique,square,support,below,above⟩
    -- If every exterior prime exceeds the cutoff, its total abundance is too small.
    have findSmall : ∃ x∈E,x≤T := by
      by_contra! large
      have tail := SimpleForest.exterior_mass (B:=B.toFinset) t2
        (fun x hx => ⟨(primes x hx).1,(primes x hx).2.1⟩)
        (fun x hx => (large x hx).le) unique
        (fun x hx r rp r2 d => by simpa using support x hx r rp r2 d) ps tiny.le h1
      rw [List.toFinset_card_of_nodup distinct] at tail
      change ∑ x∈E,1/(x:ℚ) ≤ mass T B at tail
      let P := ∏ x∈E,(1+1/(x:ℚ))
      have p0 : 0<P := prod_pos (fun _ _ => by positivity)
      have prod := one_sub_sum_mul_prod_le E (fun x : ℕ => 1/(x:ℚ)) (fun _ _ => by positivity)
      have bound : (1-mass T B)*P≤1 :=
        (mul_le_mul_of_nonneg_right (sub_le_sub_left tail 1) p0.le).trans prod
      change a/(v:ℚ)*R < 2*(1-mass T B) at sep
      have bad := mul_lt_mul_of_pos_right sep p0
      have good : 2≤a/(v:ℚ)*R*P := above
      nlinarith only [bad,good,bound]
    obtain ⟨x,hx,xt⟩ := findSmall
    let m := E.min' ⟨x,hx⟩
    have hm : m∈E := min'_mem _ _
    have least : ∀ y∈E,m≤y := fun y hy => min'_le _ y hy
    have mt := (least x hx).trans xt
    obtain ⟨mp,m2,m3,lm⟩ := primes m hm
    refine ⟨m,mp,lm,mt,m3,?_,?_⟩
    · -- The odd part of the smallest shift is a squarefree product of available primes.
      let j := (m+1).factorization 2
      let u := (m+1)/2^j
      have up : 0<u := Nat.ordCompl_pos 2 (Nat.succ_ne_zero m)
      have eq : 2^j*u=m+1 := Nat.ordProj_mul_ordCompl_eq_self (m+1) 2
      have du : u∣m+1 := Nat.ordCompl_dvd (m+1) 2
      have odd : ¬2∣u := Nat.not_dvd_ordCompl Nat.prime_two (Nat.succ_ne_zero m)
      have je : 0<j := Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero m)
        (even_iff_two_dvd.mp (mp.odd_of_ne_two m2).add_one)
      have tw : 2≤2^j := Nat.pow_le_pow_right (by decide : 0<2) je
      have ul : u < m := by have h := Nat.mul_le_mul_right u tw; have := mp.two_le; omega
      have covered (r : ℕ) (hr : r∈u.primeFactors) : r∈B := by
        obtain ⟨rp,dr,_⟩ := Nat.mem_primeFactors.mp hr
        have r2 : r≠2 := by rintro rfl; exact odd dr
        have ru := Nat.le_of_dvd up dr
        rcases support m hm r rp r2 (dr.trans du) with ext | anchor | repeat'
        · have := least r ext; omega
        · exact anchor
        · have := far r repeat'; omega
      have sf : Squarefree u := Nat.squarefree_iff_prime_squarefree.mpr (by
        intro r rp dd
        have dr : r∣u := (dvd_mul_right r r).trans dd
        have hb := covered r (Nat.mem_primeFactors.mpr ⟨rp,dr,up.ne'⟩)
        exact square m hm r (mem_union_right _ (List.mem_toFinset.mpr hb))
          (by simpa [pow_two] using dd.trans du))
      let D := B.filter fun r => decide (r∈u.primeFactors)
      have sub : D.Sublist B := List.filter_sublist
      have dset : D.toFinset=u.primeFactors := by
        ext r
        simp only [D,List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
        exact ⟨And.right,fun hr => ⟨covered r hr,hr⟩⟩
      have dprod : D.prod=u := by
        have eqp := List.prod_toFinset (fun x : ℕ => x) (distinct.sublist sub)
        simpa [dset,Nat.prod_primeFactors_of_squarefree sf] using eqp.symm
      exact ⟨D,sub,j,by simpa only [dprod] using eq⟩
    · -- Remove the selected prime and spend its shift factors.
      let C := m :: B.filter (fun q => (m+1)%q≠0)
      let F := E.erase m
      have fe : F⊆E := erase_subset _ _
      have inC (r : ℕ) : r∈C ↔ r=m ∨ r∈B ∧ ¬r∣m+1 := by
        simp only [C,List.mem_cons,List.mem_filter,decide_eq_true_eq,Nat.dvd_iff_mod_eq_zero]
      have old : F ∪ C.toFinset ⊆ E ∪ B.toFinset := by
        intro r hr
        rcases mem_union.mp hr with hf | hc
        · exact mem_union_left _ (fe hf)
        · rcases (inC r).mp (List.mem_toFinset.mp hc) with eq | h
          · exact mem_union_left _ (eq ▸ hm)
          · exact mem_union_right _ (List.mem_toFinset.mpr h.1)
      have vq : (0:ℚ)<v := by exact_mod_cast den
      have mq : (0:ℚ) < m := by exact_mod_cast mp.pos
      have eqprod : (1+1/(m:ℚ))*(∏ x∈F,(1+1/(x:ℚ)))=∏ x∈E,(1+1/(x:ℚ)) :=
        mul_prod_erase E (fun x : ℕ => 1+1/(x:ℚ)) hm
      have eqr : ((a*(m+1):ℕ):ℚ)/(v*m:ℕ)=(a/(v:ℚ))*(1+1/(m:ℚ)) := by
        push_cast
        field_simp
      refine ⟨F,Nat.mul_pos den mp.pos,?_,?_,?_,?_,?_,?_,?_,?_⟩
      · apply List.Nodup.cons _ (distinct.filter _)
        intro h
        have := orderB m (List.mem_filter.mp h).1
        omega
      · intro b hb
        rcases (inC b).mp hb with rfl | ⟨hb,_⟩
        · exact le_rfl
        · exact (orderB _ hb).trans lm.le
      · intro x hx
        obtain ⟨px,nx,rx,_⟩ := primes x (fe hx)
        exact ⟨px,nx,rx,lt_of_le_of_ne (least x (fe hx)) (mem_erase.mp hx).1.symm⟩
      · intro x hx y hy r hr
        exact unique x (fe hx) y (fe hy) r (old hr)
      · intro x hx r hr
        exact square x (fe hx) r (old hr)
      · intro x hx r rp r2 d
        rcases support x (fe hx) r rp r2 d with re | rb | rs
        · by_cases eq : r=m
          · exact Or.inr (Or.inl ((inC _).mpr (Or.inl eq)))
          · exact Or.inl (mem_erase.mpr ⟨eq,re⟩)
        · have unused : ¬r∣m+1 := fun dm => (mem_erase.mp hx).1
            (unique x (fe hx) m hm r (mem_union_right _ (List.mem_toFinset.mpr rb)) d dm)
          exact Or.inr (Or.inl ((inC _).mpr (Or.inr ⟨rb,unused⟩)))
        · exact Or.inr (Or.inr rs)
      · rw [eqr,mul_assoc,eqprod]
        exact below
      · rw [eqr,show ∀ A D P : ℚ,A*D*R*P=A*R*(D*P) by intros; ring,eqprod]
        exact above

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7 (setup7 one_sub_sum_mul_prod_le)

lemma far_repeat {K : ℕ} (kp : 0<K) {S : Finset ℕ} (ps : ∀ z∈S,z.Prime) (tiny : ∑ z∈S,1/(z:ℚ)<1/(K:ℚ)) :
    ∀ z∈S,K<z := by
  intro z hz
  have hz0 : (0:ℚ)<z := by exact_mod_cast (ps z hz).pos
  have sub := single_le_sum (f:=fun z : ℕ => 1/(z:ℚ)) (fun z _ => by positivity) hz
  have kq : (0:ℚ)<K := by exact_mod_cast kp
  have h := (div_lt_div_iff₀ hz0 kq).mp (sub.trans_lt tiny)
  exact_mod_cast (by linarith : (K:ℚ)<z)

/-- Isolate the ten ordinary factors and bound the repeated and binary abundancies. -/
theorem component_bounds {K : ℕ} (kl : 4000000000≤K) {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h64 : 64≤padicValNat 2 n) (fixed : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n)
    (tiny : ∑ z∈S,1/(z:ℚ)<1/(K:ℚ)) :
    let P := ∏ x∈(((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)),(1+1/(x:ℚ))
    (281474976710656:ℚ)/140740892133313*P<2 ∧
    2≤(281474976710656:ℚ)/140740892133313*((1+1/(2:ℚ)^64)/(1-(1/(K:ℚ))^2))*P := by
  classical
  let H := 1/(K:ℚ)
  let R := (1+1/(2:ℚ)^64)/(1-H^2)
  have kq : (1:ℚ)<K := by exact_mod_cast (by omega : 1<K)
  have half : H<1 := (div_lt_one (by linarith)).mpr kq
  have h0 : 0≤H := by dsimp [H]; positivity
  have hsquare : 0<1-H^2 := by nlinarith [mul_pos (by linarith : 0<1-H) (by linarith : 0<1+H)]
  have ps (z : ℕ) (hz : z∈S) := ((support z).mp hz).1
  have far := far_repeat (by omega : 0<K) ps tiny
  have hz2 : 2∣n := by
    by_contra nd
    have val := padicValNat.eq_zero_of_not_dvd nd
    omega
  obtain ⟨k,j,P,pprime,kfact,kj,repeatRatio,balance,memP⟩ := setup7 hn support hz2
  have k0 : k≠0 := by
    rintro rfl
    exact ((support 2).mp (kfact 2 Nat.prime_two (dvd_zero _))).2.1 rfl
  have kq : (0:ℚ)<k := by exact_mod_cast Nat.pos_of_ne_zero k0
  have rlow : 1≤(j:ℚ)/k := (le_div_iff₀ kq).mpr (by simpa using (show (k:ℚ)≤j by exact_mod_cast kj))
  have single (z : ℕ) (hz : z∈S) : 1/(z:ℚ)≤H :=
    (single_le_sum (f:=fun z : ℕ => 1/(z:ℚ)) (fun _ _ => by positivity) hz).trans tiny.le
  have sqsum : ∑ z∈S,1/(z:ℚ)^2 ≤ H^2 := calc
    _ ≤ ∑ z∈S,H*(1/(z:ℚ)) := sum_le_sum (fun z hz => by
      simpa [div_pow,pow_two] using mul_le_mul_of_nonneg_right (single z hz) (show 0≤1/(z:ℚ) by positivity))
    _ = H*∑ z∈S,1/(z:ℚ) := (mul_sum ..).symm
    _ ≤ _ := by simpa only [pow_two,H] using mul_le_mul_of_nonneg_left tiny.le h0
  have rr : (j:ℚ)/k ≤ 1/(1-H^2) := by
    apply repeatRatio.trans
    apply (le_div_iff₀ hsquare).mpr
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (sub_le_sub_left sqsum 1) (prod_nonneg fun _ _ => by positivity)).trans
      (one_sub_sum_mul_prod_le S (fun z : ℕ => 1/(z:ℚ)^2) (fun _ _ => by positivity))
  let e := padicValNat 2 n
  let A : ℚ := 2^e
  have ba : (0:ℚ)<A := by dsimp [A]; positivity
  have pprod : 0 < ∏ p∈P,(p:ℚ) := prod_pos fun p hp => by exact_mod_cast (pprime p hp).1.pos
  have vals : (∏ p∈P,(1+1/(p:ℚ))) = (∏ p∈P,((p:ℚ)+1))/(∏ p∈P,(p:ℚ)) := by
    rw [←prod_div_distrib]
    apply prod_congr rfl
    intro p hp
    have pp : (0:ℚ)<p := by exact_mod_cast (pprime p hp).1.pos
    field_simp
  have qb : (A+1)*(j:ℚ)*(∏ p∈P,((p:ℚ)+1)) =
      2*A*(k:ℚ)*(∏ p∈P,(p:ℚ)) := by
    dsimp [A,e]
    rw [mul_comm (2:ℚ) (2^padicValNat 2 n),←pow_succ]
    have bc := congrArg (fun x : ℕ => (x:ℚ)) balance
    push_cast at bc
    exact bc
  have exactProduct : (1+1/A)*((j:ℚ)/k)*(∏ p∈P,(1+1/(p:ℚ)))=2 := by
    rw [vals]
    field_simp
    linarith only [qb]
  have order : (2:ℚ)^64≤A := pow_le_pow_right₀ (by norm_num) h64
  have upperBin : 1+1/A ≤ 1+1/(2:ℚ)^64 :=
    add_le_add_right (div_le_div_of_nonneg_left zero_le_one (by norm_num) order) 1
  have rat : (1+1/A)*((j:ℚ)/k) ≤ R := by
    simpa only [R,div_eq_mul_inv,one_mul] using
      mul_le_mul upperBin rr (by positivity : 0≤(j:ℚ)/k) (by positivity)
  have gt : 1 < (1+1/A)*((j:ℚ)/k) := calc
    _ < 1+1/A := by linarith [show 0<1/A by positivity]
    _ = (1+1/A)*1 := (mul_one _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left rlow (by positivity)
  have members : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p.Prime ∧ p≠2 ∧ p≤19423 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  have incl : ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)⊆P := by
    intro p hp
    obtain ⟨pp,p2,sz⟩ := members p hp
    exact (memP p).mpr ⟨pp,p2,fixed p hp,fun hs => by have := far p hs; omega⟩
  have decomp : P\({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) = (((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) := by
    ext p
    simp only [mem_sdiff,mem_erase]
    constructor
    · rintro ⟨hp,hc⟩
      obtain ⟨pp,p2,pn,ns⟩ := (memP p).mp hp
      exact ⟨⟨⟨p2,Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩⟩,ns⟩,hc⟩
    · rintro ⟨⟨⟨p2,hp⟩,ns⟩,hc⟩
      exact ⟨(memP p).mpr ⟨Nat.prime_of_mem_primeFactors hp,p2,Nat.dvd_of_mem_primeFactors hp,ns⟩,hc⟩
  have coreVal : (∏ x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),(1+1/(x:ℚ)))=(281474976710656:ℚ)/140740892133313 := by norm_num [ Finset.prod_insert]
  have sep := prod_sdiff (f:=fun x : ℕ => 1+1/(x:ℚ)) incl
  rw [decomp,coreVal,mul_comm] at sep
  change (281474976710656:ℚ)/140740892133313 * _ < 2 ∧ 2 ≤ (281474976710656:ℚ)/140740892133313 * R * _
  have pp : 0 < ∏ x∈P,(1+1/(x:ℚ)) := prod_pos fun _ _ => by positivity
  constructor
  · rw [sep,←exactProduct]
    simpa only [one_mul] using mul_lt_mul_of_pos_right gt pp
  · rw [show ∀ A Y : ℚ, A*R*Y=R*(A*Y) by intros; ring,sep,←exactProduct]
    exact mul_le_mul_of_nonneg_right rat pp.le


theorem ordinary {n p : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (pp : p.Prime) (pn : p∣n)
    (sq : ¬p^2∣n) : n.factorization p=1 := by
  have lo := pp.factorization_pos_of_dvd hn.2.ne' pn
  have hi : ¬2≤n.factorization p := fun h => sq ((pp.pow_dvd_iff_le_factorization hn.2.ne').mpr h)
  omega

theorem core_facts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (fixed : ∀p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n)
    (large : ∀ z∈S,25000≤z) {x : ℕ} (hx : x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) :
    x∈n.primeFactors ∧ x≠2 ∧ ¬x^2∣n ∧ n.factorization x=1 ∧ x≤41347 := by
  have table : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p.Prime ∧ p≠2 ∧ p≤19423 := by
    intro p hp
    simp only [mem_insert,mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num
  obtain ⟨pp,p2,low⟩ := table x hx
  have pn := fixed x hx
  have sq : ¬x^2∣n := fun d => by have := large x ((support x).mpr ⟨pp,p2,d⟩); omega
  exact ⟨Nat.mem_primeFactors.mpr ⟨pp,pn,hn.2.ne'⟩,p2,sq,ordinary hn pp pn sq,by omega⟩

theorem exterior_facts {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) {x : ℕ} (hx : x∈(((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))) :
    x∈n.primeFactors ∧ x≠2 ∧ ¬x^2∣n ∧ n.factorization x=1 ∧ x∉({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
  obtain ⟨pre,notCore⟩ := mem_sdiff.mp hx
  obtain ⟨ex2,notS⟩ := mem_sdiff.mp pre
  obtain ⟨x2,mem⟩ := mem_erase.mp ex2
  have px := Nat.prime_of_mem_primeFactors mem
  have sq : ¬x^2∣n := fun d => notS ((support x).mpr ⟨px,x2,d⟩)
  exact ⟨mem,x2,sq,ordinary hn px (Nat.dvd_of_mem_primeFactors mem) sq,notCore⟩

/-- The six other initial primes already have a supplier among the ten fixed components. -/
theorem available_four {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) (fixed : ∀p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n)
    (large : ∀ z∈S,25000≤z) {x r : ℕ} (hx : x∈(((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))) (hr : r∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (d : r∣x+1) : r∈([223,3967,8191,19423]:List ℕ) := by
  obtain ⟨xp,_,_,ex,xc⟩ := exterior_facts hn support hx
  obtain ⟨rp,r2,rs,_,_⟩ := core_facts hn support fixed large hr
  have block (y : ℕ) (hy : y∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) (edge : r∣1+y) : False := by
    obtain ⟨yp,_,_,ey,_⟩ := core_facts hn support fixed large hy
    have ne : x≠y := fun h => xc (h ▸ hy)
    exact DonorPeriod.exclusive hn (Nat.prime_of_mem_primeFactors rp) r2 rs xp yp ne
      (by simpa only [ey,pow_one] using edge) (by simpa only [ex,pow_one,Nat.add_comm 1] using d)
  simp only [mem_insert,mem_singleton] at hr
  rcases hr with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (block 5 (by decide +kernel) (by decide)).elim
  · exact (block 19 (by decide +kernel) (by decide)).elim
  · exact (block 223 (by decide +kernel) (by decide)).elim
  · exact (block 607 (by decide +kernel) (by decide)).elim
  · exact (block 3967 (by decide +kernel) (by decide)).elim
  · decide
  · exact (block 19423 (by decide +kernel) (by decide)).elim
  · decide
  · decide
  · decide

/-- Divisibility in the unitary product gives the closure and unique-supplier properties. -/
theorem impossible_core {K : ℕ} {n : ℕ} {S : Finset ℕ} {B : List ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h64 : 64≤padicValNat 2 n) (fixed : ∀p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n)
    (known : ∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (choice : (K=4000000000 ∧ B=[223,3967,8191]) ∨ (K=1000000000000 ∧ B=[223,3967,8191,19423]))
    (tiny : ∑ z∈S,1/(z:ℚ)<1/(K:ℚ)) (nd : B.Nodup) (bc : ∀b∈B,b∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) (b3 : 3∉B)
    (free : ∀ x∈(((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)),∀r∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),r∣x+1 → r∈B) :
    False := by
  classical
  let E := (((n.primeFactors.erase 2) \ S) \ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
  have kl : 4000000000≤K := choice.elim (fun h => by omega) (fun h => by omega)
  have far := far_repeat (by omega : 0<K) (fun z hz => ((support z).mp hz).1) tiny
  have large (z) (hz : z∈S) : 25000≤z := by have h := far z hz; omega
  have ext (x) (hx : x∈E) := exterior_facts hn support hx
  have old (x) (hx : x∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) := core_facts hn support fixed large hx
  have family (r : ℕ) (hr : r∈E∪B.toFinset) : r∈n.primeFactors ∧ r≠2 ∧ ¬r^2∣n := by
    rcases mem_union.mp hr with ex | anchor
    · obtain ⟨m,h,s,_,_⟩ := ext r ex; exact ⟨m,h,s⟩
    · obtain ⟨m,h,s,_,_⟩ := old r (bc _ (List.mem_toFinset.mp anchor)); exact ⟨m,h,s⟩
  have shifts (x : ℕ) (hx : x∈E) : x+1∣2*n := by
    obtain ⟨pf,_,_,one,_⟩ := ext x hx
    have h := Finset.dvd_prod_of_mem (fun p : ℕ => 1+p^n.factorization p) pf
    simpa only [one,pow_one,prod_eq_two_mul hn,Nat.add_comm 1 x] using h
  obtain ⟨below,above⟩ := component_bounds kl hn support h64 fixed tiny
  apply exclude_small_mass (E:=E) choice (fun z hz => ((support z).mp hz).1) tiny nd
    (fun b hb => (old _ (bc b hb)).2.2.2.2) _ _ _ _ below above
  · intro x hx
    obtain ⟨pf,x2,sq,_,xc⟩ := ext x hx
    have xp := Nat.prime_of_mem_primeFactors pf
    have low : 41347<x := by
      by_contra! small
      exact (mem_insert.mp (known x xp (Nat.dvd_of_mem_primeFactors pf) sq (by omega))).elim x2 xc
    have div3 : ¬3∣x := fun d => by
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three xp).mp d
      omega
    have shift3 : ¬3∣x+1 := fun d => b3 (free x hx 3 (by decide +kernel) d)
    exact ⟨xp,x2,by omega,low⟩
  · intro x hx y hy r hr dx dy
    obtain ⟨xm,_,_,ex,_⟩ := ext x hx
    obtain ⟨ym,_,_,ey,_⟩ := ext y hy
    obtain ⟨rm,r2,sq⟩ := family r hr
    by_contra ne
    exact DonorPeriod.exclusive hn (Nat.prime_of_mem_primeFactors rm) r2 sq xm ym ne
      (by simpa only [ey,pow_one,Nat.add_comm 1] using dy) (by simpa only [ex,pow_one,Nat.add_comm 1] using dx)
  · intro x hx r hr dd
    obtain ⟨rm,r2,sq⟩ := family r hr
    have cop := ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors rm) Nat.prime_two).mpr r2).pow_left 2
    exact sq (cop.dvd_of_dvd_mul_left (dd.trans (shifts x hx)))
  · intro x hx r rp r2 d
    have rn := ((Nat.coprime_primes rp Nat.prime_two).mpr r2).dvd_of_dvd_mul_left (d.trans (shifts x hx))
    by_cases rc : r∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)
    · exact Or.inr (Or.inl (free x hx r rc d))
    by_cases rs : r∈S
    · exact Or.inr (Or.inr rs)
    exact Or.inl (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_erase.mpr ⟨r2,
      Nat.mem_primeFactors.mpr ⟨rp,rn,hn.2.ne'⟩⟩,rs⟩,rc⟩)

/-- A repeated supplier for 19423 spends a fourth ordinary prime before the search starts. -/
theorem harmonic_floor {K : ℕ} {B : List ℕ}
    (choice : (K=4000000000 ∧ B=[223,3967,8191]) ∨ (K=1000000000000 ∧ B=[223,3967,8191,19423]))
    {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (support : ∀ p, p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n)
    (h64 : 64≤padicValNat 2 n) (fixed : ∀p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n)
    (known : ∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ))
    (donor : K=4000000000 → ∃ p∈S,19423∣p^n.factorization p+1) :
    1/(K:ℚ) ≤ ∑ z∈S,1/(z:ℚ) := by
  classical
  by_contra! tiny
  have ps (z) (hz : z∈S) := ((support z).mp hz).1
  have kl : 4000000000≤K := choice.elim (fun h => by omega) (fun h => by omega)
  have far := far_repeat (by omega : 0<K) ps tiny
  have large (z) (hz : z∈S) : 25000≤z := by have h := far z hz; omega
  have nd : B.Nodup := by rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide +kernel
  have bc : ∀ b∈B,b∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
    intro b hb
    rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl <;> decide +kernel
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
      rcases hb with rfl|rfl|rfl|rfl <;> decide +kernel
  have b3 : 3∉B := by rcases choice with ⟨_,rfl⟩|⟨_,rfl⟩ <;> decide +kernel
  apply impossible_core hn support h64 fixed known choice tiny nd bc b3
  intro x hx r hr d
  have f := available_four hn support fixed large hx hr d
  rcases choice with ⟨narrow,rfl⟩|⟨_,rfl⟩
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at f ⊢
    rcases f with h|h|h|rfl
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · obtain ⟨p,hp,edge⟩ := donor narrow
      obtain ⟨pp,_,p2⟩ := (support p).mp hp
      have pm := Nat.mem_primeFactors.mpr ⟨pp,(dvd_pow_self p (by decide : 2≠0)).trans p2,hn.2.ne'⟩
      obtain ⟨xm,_,sq,ex,_⟩ := exterior_facts hn support hx
      have ne : x≠p := by rintro rfl; exact sq p2
      obtain ⟨rm,r2,rs,_,_⟩ := core_facts hn support fixed large hr
      exact (DonorPeriod.exclusive hn (Nat.prime_of_mem_primeFactors rm) r2 rs xm pm ne
        (by simpa only [Nat.add_comm 1] using edge) (by simpa only [ex,pow_one,Nat.add_comm 1] using d)).elim
  · exact f

/-- The four-anchor bound gives the full first hypothesis of the adjacent reduction. -/
theorem four_anchor_bound :
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ∀ S : Finset ℕ,
    (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → 64 ≤ padicValNat 2 n →
    (∀ p ∈ ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ), p ∣ n) →
    (∀ q : ℕ, q.Prime → q ∣ n → ¬ q ^ 2 ∣ n → q < 41348 →
      q ∈ ({2,3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) →
    (1:ℚ)/1000000000000 ≤ ∑ z ∈ S, (1 / (z : ℚ)) := by
  intro n hn S supp h64 fixed known
  exact harmonic_floor (K:=1000000000000) (B:=[223,3967,8191,19423]) (Or.inr ⟨rfl,rfl⟩)
    hn supp h64 fixed known (fun h => by omega)

end OrdinaryPrimeTree

open OrdinaryPrimeTree
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.Erdos1052C19 (one_add_sum_le_prod)

/-- The admissible-product estimate used in the adjacent four-anchor reduction, PR #90229. -/
private theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith


theorem bounded_pair {S : Finset ℕ} (hne : S.Nonempty)
    (sizes : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (mass : (1:ℚ)/4000000000 ≤ ∑ z ∈ S, (1 / (z : ℚ))) :
    S.card ≤ 7629944 ∧ S.min' hne ≤ 30519776000000000 := by
  have cap := sum_inv_le_of_adm sizes thin
  have raw := (mul_le_mul_of_nonneg_left mass (by positivity : (0:ℚ) ≤ (S.card:ℚ)+3)).trans cap
  have count : S.card ≤ 7629944 := by
    by_contra! h
    have too : 7629945 ≤ S.card := by omega
    have tooQ : (7629945 : ℚ) ≤ S.card := by exact_mod_cast too
    linarith
  let p := S.min' hne
  have pm : p ∈ S := Finset.min'_mem S hne
  have positive : (0:ℚ) < p := by
    have hn := (sizes p pm).1
    exact_mod_cast (show 0 < p by omega)
  have total : (∑ z ∈ S, (1 / (z : ℚ))) ≤ (S.card:ℚ) / (p:ℚ) := calc
    _ ≤ ∑ _z ∈ S, (1 / (p:ℚ)) := Finset.sum_le_sum fun z hz =>
      one_div_le_one_div_of_le positive (by exact_mod_cast (Finset.min'_le S z hz))
    _ = _ := by simp [div_eq_mul_inv]
  have mult := (le_div_iff₀ positive).mp (mass.trans total)
  have countQ : (S.card:ℚ) ≤ 7629944 := by exact_mod_cast count
  have upper : (p:ℚ) ≤ 30519776000000000 := by linarith
  exact ⟨count, by exact_mod_cast upper⟩

/-- The starting terminal and the number of steps identify each vertex.
A terminal may have several different paths ending at it, but the uniqueness
of its immediate supplier determines every step in the reverse direction. -/
theorem count_by_terminal {E Z : Finset ℕ} {D : ℕ}
    (unique : ∀ x∈E, ∀ y∈E, ∀ r∈E, r∣x+1 → r∣y+1 → x=y)
    (reach : ∀ x∈E, ∃ z∈Z, ∃ k≤D, ∃ u : ℕ → ℕ, u 0=z ∧ u k=x ∧
      ∀ i<k, u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1) :
    E.card ≤ Z.card*(D+1) := by
  classical
  choose! root hr depth hd chain start finish edges using reach
  let label (x : ℕ) := (root x,depth x)
  have into (x : ℕ) (hx : x∈E) : label x∈Z ×ˢ range (D+1) :=
    mem_product.mpr ⟨hr x hx,mem_range.mpr (Nat.lt_succ_of_le (hd x hx))⟩
  have inj : Set.InjOn label E := by
    intro x hx y hy eq
    have sameRoot := congrArg Prod.fst eq
    have sameDepth := congrArg Prod.snd eq
    change root x=root y at sameRoot
    change depth x=depth y at sameDepth
    have same (i : ℕ) (le : i≤depth x) : chain x i=chain y i := by
      induction i with
      | zero => exact (start x hx).trans (sameRoot.trans (start y hy).symm)
      | succ i ih =>
        have lt : i<depth x := le
        obtain ⟨r,xc,dx⟩ := edges x hx i lt
        obtain ⟨_,yc,dy⟩ := edges y hy i (sameDepth ▸ lt)
        rw [←ih lt.le] at dy
        exact unique _ xc _ yc _ r dx dy
    exact (finish x hx).symm.trans ((same _ le_rfl).trans (sameDepth.symm ▸ finish y hy))
  simpa using card_le_card_of_injOn label into inj

/-- Distinct terminals that use an available core prime consume distinct primes. -/
theorem count_anchored {E Z B : Finset ℕ} (sub : Z⊆E)
    (unique : ∀ x∈E, ∀ y∈E, ∀ r∈B, r∣x+1 → r∣y+1 → x=y) :
    Z.card ≤ (Z.filter (fun x => ∀ b∈B, ¬b∣x+1)).card + B.card := by
  classical
  let U := Z.filter (fun x => ∀ b∈B, ¬b∣x+1)
  let W := Z\U
  have us : U⊆Z := filter_subset _ _
  have use (x : ℕ) (hx : x∈W) : ∃ b∈B,b∣x+1 := by
    by_contra! no
    exact (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,no⟩)
  choose! target ht edge using use
  have inj : Set.InjOn target W := by
    intro x hx y hy eq
    have dy := edge y hy
    rw [←eq] at dy
    exact unique x (sub (mem_sdiff.mp hx).1) y (sub (mem_sdiff.mp hy).1) _
      (ht x hx) (edge x hx) dy
  have cap := card_le_card_of_injOn target (fun x hx => ht x hx) inj
  have part : W.card+U.card=Z.card := card_sdiff_add_card_eq_card us
  change Z.card≤U.card+B.card
  omega

/-- Fixed-cardinality finiteness converts a bound on the exterior and repeated
prime counts into a single bound on the binary exponent. -/
theorem exponent_from_count (M : ℕ) : ∃ A : ℕ, ∀ n : ℕ,
    Erdos1052.IsUnitaryPerfect n → n.primeFactors.card≤M → padicValNat 2 n≤A := by
  have finite := (Set.finite_Iic M).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A,upper⟩ := (finite.image (padicValNat 2)).bddAbove
  refine ⟨A,fun n hn bound => upper ?_⟩
  apply Set.mem_image_of_mem
  exact Set.mem_iUnion₂.mpr ⟨n.primeFactors.card,bound,hn,rfl⟩

/-- For a fixed least repeated prime, bound the number of terminal ordinary primes whose
shift uses none of the three available core primes. -/
def H1 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,25000≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (n.factorization z)) ∧
    (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000 ∧ ¬7933∣n ∧ ¬16381∣n ∧
    (∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n) ∧ (∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) ∧
    (∃ t u z k : ℕ,6≤t ∧ Odd u ∧ a=2^t*u ∧ z∈S ∧ Even (n.factorization z) ∧
      z%3=2 ∧ z∣Nat.fermatNumber t ∧ z=k*2^(t+2)+1) ∧
    (∃ p∈S,p%3=1 ∧ Odd (n.factorization p) ∧ 19423∣p^n.factorization p+1 ∧
      ∃ z∈S,z≠p ∧ z%3=2 ∧ Even (n.factorization z))
  ∀ w : Fin 30519776000000001, ∃ N : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    valid n S → S.card≤7629944 → (w:ℕ)∈S → (∀ z∈S,(w:ℕ)≤z) →
    let E := n.primeFactors.filter (fun x => 41347<x ∧ ¬x^2∣n)
    let Z := E.filter (fun x => ∀ r∈E,¬r∣x+1)
    (Z.filter (fun x => ∀ b∈({223,3967,8191}:Finset ℕ),¬b∣x+1)).card≤N

/-- For a fixed least repeated prime, every exterior prime can be reached from a terminal
in a uniformly bounded number of ordinary supplier steps. -/
def H2 : Prop :=
  let valid (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,25000≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (n.factorization z)) ∧
    (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000 ∧ ¬7933∣n ∧ ¬16381∣n ∧
    (∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n) ∧ (∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) ∧
    (∃ t u z k : ℕ,6≤t ∧ Odd u ∧ a=2^t*u ∧ z∈S ∧ Even (n.factorization z) ∧
      z%3=2 ∧ z∣Nat.fermatNumber t ∧ z=k*2^(t+2)+1) ∧
    (∃ p∈S,p%3=1 ∧ Odd (n.factorization p) ∧ 19423∣p^n.factorization p+1 ∧
      ∃ z∈S,z≠p ∧ z%3=2 ∧ Even (n.factorization z))
  ∀ w : Fin 30519776000000001, ∃ N : ℕ, ∀ (n : ℕ) (S : Finset ℕ),
    valid n S → S.card≤7629944 → (w:ℕ)∈S → (∀ z∈S,(w:ℕ)≤z) →
    let E := n.primeFactors.filter (fun x => 41347<x ∧ ¬x^2∣n)
    let Z := E.filter (fun x => ∀ r∈E,¬r∣x+1)
    ∀ x∈E,∃ z∈Z,∃ k≤N,∃ u : ℕ → ℕ,u 0=z ∧ u k=x ∧
      ∀ i<k,u i∈E ∧ u (i+1)∈E ∧ u i∣u (i+1)+1

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3.H2 := by
  classical
  intro leaves depth
  choose L hL using leaves
  choose D hD using depth
  let L₀ := Finset.univ.sup L
  let D₀ := Finset.univ.sup D
  obtain ⟨A,hA⟩ := exponent_from_count (41348+7629944+(L₀+3)*(D₀+1))
  refine ⟨A,?_⟩
  intro n hn nonsq S supp sizes thin four three five seven nineteen supersets sixteen residue
    thirtyone p223 p607 p3967 h48 thin5 large p8191 no7933 no16381 p19423 cut fermat pair
  have a64 : 64≤padicValNat 2 n := by
    obtain ⟨t,u,z,k,ht,hu,he,_⟩ := fermat
    calc
      64 = 2^6 := by decide
      _ ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
      _ ≤ 2^t*u := Nat.le_mul_of_pos_right _ hu.pos
      _ = _ := he.symm
  have fixed : ∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n := by
    intro p hp
    simp only [Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption
  have known : ∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) :=
    fun q pq qn sq lt => by simpa only [Finset.mem_insert,Finset.mem_singleton] using cut q pq qn sq lt
  have donor := pair
  obtain ⟨p,hp,_,_,hit,_⟩ := donor
  have mass := harmonic_floor (K:=4000000000) (B:=[223,3967,8191]) (Or.inl ⟨rfl,rfl⟩)
    hn supp a64 fixed known (fun _ => ⟨p,hp,hit⟩)
  have ne : S.Nonempty := ⟨p,hp⟩
  obtain ⟨ns,minBound⟩ := bounded_pair ne sizes thin mass
  let w : Fin 30519776000000001 := ⟨S.min' ne,Nat.lt_succ_of_le minBound⟩
  have wmem : (w:ℕ)∈S := min'_mem S ne
  have wlow (z) (hz : z∈S) : (w:ℕ)≤z := min'_le _ z hz
  let E := n.primeFactors.filter (fun x => 41347<x ∧ ¬x^2∣n)
  let Z := E.filter (fun x => ∀ r∈E,¬r∣x+1)
  let B : Finset ℕ := {223,3967,8191}
  let V (n : ℕ) (S : Finset ℕ) : Prop :=
    let a := padicValNat 2 n
    let thin (N : Finset ℕ) := ∏ z∈N,(((z:ℚ)+1)/((z:ℚ)-2-N.card)) ≤ 2101/2097
    Erdos1052.IsUnitaryPerfect n ∧ ¬Squarefree (n/2^a) ∧
    (∀ p,p∈S ↔ p.Prime ∧ p≠2 ∧ p^2∣n) ∧ (∀ z∈S,25000≤z ∧ S.card+3≤z) ∧ thin S ∧
    (∀ N : Finset ℕ,S⊆N → (∀ z∈N,z.Prime ∧ 128≤z ∧ N.card+3≤z) → thin N →
      (∃ z∈N,z∣2^a+1 ∧ z%3=2) ∧ ∀ z∈N,z%3=2 → Even (n.factorization z)) ∧
    (∏ z∈S,(1+5/(z:ℚ)))≤5001/5000 ∧ ¬7933∣n ∧ ¬16381∣n ∧
    (∀ p∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ),p∣n) ∧ (∀ q : ℕ,q.Prime → q∣n → ¬q^2∣n → q<41348 → q∈insert 2 ({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ)) ∧
    (∃ t u z k : ℕ,6≤t ∧ Odd u ∧ a=2^t*u ∧ z∈S ∧ Even (n.factorization z) ∧
      z%3=2 ∧ z∣Nat.fermatNumber t ∧ z=k*2^(t+2)+1) ∧
    (∃ p∈S,p%3=1 ∧ Odd (n.factorization p) ∧ 19423∣p^n.factorization p+1 ∧
      ∃ z∈S,z≠p ∧ z%3=2 ∧ Even (n.factorization z))
  have good : V n S := ⟨hn,nonsq,supp,fun z hz => ⟨large z hz,(sizes z hz).2⟩,thin,
    supersets,thin5,no7933,no16381,fixed,known,fermat,pair⟩
  have terminals := hL w n S good ns wmem wlow
  have paths := hD w n S good ns wmem wlow
  have dataE (x) (hx : x∈E) : x∈n.primeFactors ∧ x≠2 ∧ ¬x^2∣n ∧ n.factorization x=1 := by
    obtain ⟨xm,xlow,xsq⟩ := mem_filter.mp hx
    have xp := Nat.prime_of_mem_primeFactors xm
    exact ⟨xm,Nat.ne_of_gt ((by decide : 2<41347).trans xlow),xsq,ordinary hn xp (Nat.dvd_of_mem_primeFactors xm) xsq⟩
  have dataB (b) (hb : b∈B) : b∈n.primeFactors ∧ b≠2 ∧ ¬b^2∣n := by
    have hc : b∈({3,5,7,19,31,223,607,3967,8191,19423} : Finset ℕ) := by
      simp only [B,mem_insert,mem_singleton] at hb
      rcases hb with rfl|rfl|rfl <;> decide +kernel
    obtain ⟨m,n2,sq,_,_⟩ := core_facts hn supp fixed large hc
    exact ⟨m,n2,sq⟩
  have unique (x) (hx : x∈E) (y) (hy : y∈E) (r : ℕ)
      (pr : r∈n.primeFactors ∧ r≠2 ∧ ¬r^2∣n) (dx : r∣x+1) (dy : r∣y+1) : x=y := by
    obtain ⟨xm,_,_,ex⟩ := dataE x hx
    obtain ⟨ym,_,_,ey⟩ := dataE y hy
    by_contra neq
    exact DonorPeriod.exclusive hn (Nat.prime_of_mem_primeFactors pr.1) pr.2.1 pr.2.2 xm ym neq
      (by simpa only [ey,pow_one,Nat.add_comm 1] using dy) (by simpa only [ex,pow_one,Nat.add_comm 1] using dx)
  have zc := count_anchored (E:=E) (Z:=Z) (B:=B) (filter_subset _ _)
    (fun x hx y hy b hb => unique x hx y hy b (dataB b hb))
  have bc : B.card=3 := by decide +kernel
  have zbound : Z.card≤L₀+3 := by
    have lsup : L w≤L₀ := le_sup (f:=L) (mem_univ w)
    change (Z.filter (fun x => ∀ b∈B,¬b∣x+1)).card≤L w at terminals
    rw [bc] at zc
    exact zc.trans (Nat.add_le_add_right (terminals.trans lsup) 3)
  have ecount := count_by_terminal (E:=E) (Z:=Z) (D:=D w)
    (fun x hx y hy r hr => unique x hx y hy r ⟨(dataE r hr).1,(dataE r hr).2.1,(dataE r hr).2.2.1⟩) paths
  have dsup : D w≤D₀ := le_sup (f:=D) (mem_univ w)
  have cap := ecount.trans (Nat.mul_le_mul zbound (Nat.add_le_add_right dsup 1))
  have covers : n.primeFactors ⊆ (range 41348 ∪ S) ∪ E := by
    intro r hr
    by_cases small : r<41348
    · exact mem_union_left _ (mem_union_left _ (mem_range.mpr small))
    have big : 41348≤r := Nat.le_of_not_lt small
    by_cases sq : r^2∣n
    · exact mem_union_left _ (mem_union_right _ ((supp r).mpr ⟨Nat.prime_of_mem_primeFactors hr,Nat.ne_of_gt (lt_of_lt_of_le (by decide : 2<41348) big),sq⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hr,big,sq⟩)
  apply hA n hn
  have cc := (card_le_card covers).trans (card_union_le _ _)
  have cl := card_union_le (range 41348) S
  rw [card_range] at cl
  exact cc.trans (Nat.add_le_add (cl.trans (Nat.add_le_add_left ns 41348)) cap)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R3_H2_R1
