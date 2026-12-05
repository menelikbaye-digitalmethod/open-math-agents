import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1
import Mathlib

/-!
# Odd prime and pure dyadic indices of the variable 43-supplier balance

A proper divisor of the exponent with odd coindex carries a smaller balanced
support. We reconstruct this allocation using the canonical forest and
valuation theorems of PR 48327 and the scalar estimates of PR 59806. The
lower-support method for this equation appears in the companion to PR 70151.

For mixed even exponents, the complementary support has purely binary
balance. Its first Mersenne prime would have to start a successor chain
at a shift of at least eight times that prime. Discounting that chain
contradicts the weight required of the complement. The remaining uniform
bounds here concern odd primes and powers of two.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R2
/- A small component after removing 11 and 43 can spend at most one
factor of 3 and one factor of 43. We use @adammcarter's canonical path
and tail inequalities. On paths through 191, the next parent is at least
2673, which permits a smaller cap at 191. -/

namespace OneCharge
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1
  (exists_child path_bound two_mul_le B_step B_anti one_add_le_B tail_bound mersenne_small)

private theorem factors_of_endpoint {n : ℕ} (nz : n ≠ 0)
    (support : ∀ r ∈ n.primeFactors, r ∈ ({2,3,43} : Finset ℕ)) :
    n = 2 ^ n.factorization 2 * 3 ^ n.factorization 3 * 43 ^ n.factorization 43 := by
  calc
    n = ∏ r ∈ n.primeFactors, r ^ n.factorization r := (Nat.prod_factorization_pow_eq_self nz).symm
    _ = ∏ r ∈ ({2,3,43} : Finset ℕ), r ^ n.factorization r := by
      apply prod_subset support
      intro r _ hr
      simp only [← Nat.support_factorization, Finsupp.mem_support_iff, not_not] at hr
      simp [hr]
    _ = _ := by norm_num [mul_assoc]

private theorem charged_lower {p i f : ℕ} (large : 129 ≤ p) (skip257 : p ≠ 257)
    (hf : f ≤ 1) (shape : p+1 = 2^i * 3 * 43^f) : p = 191 ∨ 335 ≤ p := by
  by_contra! h
  have lim : i < 7 := by
    by_contra! ge
    have pw : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) ge
    have le := Nat.le_mul_of_pos_right (2^i*3) (show 0<43^f by positivity)
    omega
  interval_cases f <;> interval_cases i <;> norm_num at shape <;> omega

private theorem only_43_lower {p i : ℕ} (hp : p.Prime) (large : 129 ≤ p)
    (shape : p+1 = 2^i * 43) : 5503 ≤ p := by
  by_contra! small
  have lim : i < 7 := by
    by_contra! ge
    have pw : 128 ≤ 2^i := Nat.pow_le_pow_right (by decide : 0<2) ge
    omega
  have finite : p=171 ∨ p=343 ∨ p=687 ∨ p=1375 ∨ p=2751 := by
    interval_cases i <;> norm_num at shape <;> omega
  rcases finite with rfl|rfl|rfl|rfl|rfl <;> norm_num at hp

private theorem after_191 {p : ℕ} (prime : p.Prime) (edge : 191 ∣ p+1) : 2673 ≤ p := by
  obtain ⟨k, hk⟩ := edge
  by_contra! sm
  have ke : k < 14 := by omega
  have checked : ∀ j : Fin 14, ¬ Nat.Prime (191*j.val-1) := by decide +kernel
  exact checked ⟨k,ke⟩ (by simpa only [show 191*k-1=p by omega] using prime)

theorem mass_gap {S : Finset ℕ} (prime : ∀ p ∈ S, p.Prime) (absent : 257 ∉ S)
    (child : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ≠ 43 → ∀ p ∈ S, c ∣ p+1 → c ∈ S)
    (unique : ∀ c, c.Prime → c ≠ 2 → c ≠ 3 → c ≠ 43 →
      ∀ p ∈ S, ∀ r ∈ S, c ∣ p+1 → c ∣ r+1 → p=r)
    (b3 : (∑ p∈S,(p+1).factorization 3)≤1) (b43 : (∑ p∈S,(p+1).factorization 43)≤1)
    (upper : (∏ p∈S,(1+1/(p:ℚ)))<128/127) :
    (∏ p∈S,(1+1/(p:ℚ)))≤708739072/703912125 := by
  classical
  let B (p : ℕ) := ((p:ℚ)+1)/((p:ℚ)-1)
  let cap (p : ℕ) := if p=191 then (503/500:ℚ) else B p
  have large (p : ℕ) (hp : p∈S) : 129 ≤ p := by
    have below : 1+1/(p:ℚ) ≤ ∏ q∈S,(1+1/(q:ℚ)) := by
      simpa only [prod_singleton] using (prod_le_prod_of_subset_of_one_le (f:=fun q : ℕ => 1+1/(q:ℚ))
        (singleton_subset_iff.mpr hp) (fun _ _ => by positivity)
        (fun _ _ _ => le_add_of_nonneg_right (by positivity)))
    have lt := below.trans_lt upper
    have pos : (0:ℚ)<p := by exact_mod_cast (prime p hp).pos
    have frac : (1:ℚ)/p < 1/127 := by linarith
    have gt := (div_lt_div_iff₀ pos (by norm_num : (0:ℚ)<127)).mp frac
    have gt' : 127 < p := by exact_mod_cast (by linarith : (127:ℚ)<p)
    have ne : p ≠ 128 := fun he => (by decide : ¬Nat.Prime 128) (he ▸ prime p hp)
    omega
  have caps (p : ℕ) (hp : p∈S) : 1+1/(p:ℚ) ≤ cap p ∧ cap p ≤ B p := by
    by_cases eq : p=191
    · subst p; norm_num [cap,B]
    · simp only [cap,if_neg eq]
      exact ⟨one_add_le_B (prime p hp).two_le,le_rfl⟩
  let special : Finset ℕ := {3,43}
  obtain ⟨g, hg⟩ := exists_child special
  have info (p : ℕ) (hp : p∈S) (edge : g p ∈ S) :
      (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ≠ 43 := by
    have n1 : g p ≠ 1 := by have := large _ edge; omega
    simpa [special] using (hg p).2.2.1 n1
  let L := S.filter (fun p => g p ∉ S)
  have forest : (∏ p∈S,(1+1/(p:ℚ))) ≤ ∏ p∈L,cap p := by
    apply path_bound g cap S.card S rfl (fun p hp => (prime p hp).pos)
    · intro p hp edge
      have x := info p hp edge
      have double := two_mul_le x.1 x.2.1 (prime p hp) (by have := large p hp; omega) (hg p).1
      have := large p hp
      omega
    · intro p hp r hr edge eq
      have x := info p hp edge
      exact unique _ x.1 x.2.1 x.2.2.1 x.2.2.2 p hp r hr (hg p).1 (eq ▸ (hg r).1)
    · exact fun p hp => (caps p hp).1
    · intro p hp edge
      have x := info p hp edge
      have first := mul_le_mul_of_nonneg_left (caps p hp).2 (show (0:ℚ)≤1+1/(g p:ℚ) by positivity)
      by_cases eq : g p=191
      · have low := after_191 (prime p hp) (eq ▸ (hg p).1)
        have bound := (B_anti (by decide : 2 ≤ 2673) low)
        rw [eq] at first ⊢
        exact first.trans ((mul_le_mul_of_nonneg_left bound (by norm_num : (0:ℚ)≤1+1/191)).trans
          (by norm_num [cap]))
      · simp only [cap,if_neg eq]
        exact first.trans (B_step x.1.two_le (two_mul_le x.1 x.2.1 (prime p hp)
          (by have := large p hp; omega) (hg p).1))
  let a (p : ℕ) := (p+1).factorization 3
  let b (p : ℕ) := (p+1).factorization 43
  have sub : L ⊆ S := filter_subset _ _
  have endpoint (p : ℕ) (hp : p∈L) :
      ∃ i : ℕ, p+1=2^i*3^(a p)*43^(b p) := by
    obtain ⟨mem,last⟩ := mem_filter.mp hp
    have eq : g p=1 := by
      by_contra ne
      obtain ⟨gp,g2,gn⟩ := (hg p).2.2.1 ne
      simp only [special,mem_insert,mem_singleton,not_or] at gn
      exact last (child _ gp g2 gn.1 gn.2 p mem (hg p).1)
    refine ⟨_,factors_of_endpoint (by omega) ?_⟩
    intro r hr
    have facts := Nat.mem_primeFactors.mp hr
    by_cases two : r=2
    · simp [two]
    · have incl := (hg p).2.1 eq r facts.1 two facts.2.1
      simpa [special,two] using incl
  have one3 (p : ℕ) (hp : p∈L) : a p ≤ 1 :=
    (single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (sub hp)).trans b3
  have one43 (p : ℕ) (hp : p∈L) : b p ≤ 1 :=
    (single_le_sum (f:=b) (fun _ _ => Nat.zero_le _) (sub hp)).trans b43
  let free (p:ℕ) := a p=0 ∧ b p=0
  let M := L.filter free
  have free_shape (p : ℕ) (hp : p∈M) : ∃ i : ℕ, p+1=2^i := by
    obtain ⟨lp,aa,bb⟩ := mem_filter.mp hp
    obtain ⟨i,eq⟩ := endpoint p lp
    exact ⟨i,by simpa [aa,bb] using eq⟩
  have free_cap : (∏ p∈M,B p) ≤ (8192/8188:ℚ) := by
    apply (tail_bound M.card M 8191 rfl (by decide) ?_ ?_).trans (by norm_num)
    · intro p hp
      have mem := sub (mem_filter.mp hp).1
      have bound := large p mem
      by_contra! bad
      obtain ⟨k,hk⟩ := free_shape p hp
      rcases mersenne_small (prime p mem) hk bad with h|h|h|h <;> omega
    · intro p hp r hr lt
      obtain ⟨i,hi⟩ := free_shape p hp
      obtain ⟨j,hj⟩ := free_shape r hr
      have ij := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^i<2^j)
      have powle := Nat.pow_le_pow_right (by decide : 0<2) (show i+1≤j by omega)
      rw [pow_succ] at powle
      omega
  have charged (p : ℕ) (hp : p∈L) :
      cap p ≤ (if free p then B p else 1) * (503/500:ℚ)^(a p) * (5504/5502:ℚ)^(b p) := by
    have mem := sub hp
    have pp := prime p mem
    have low := large p mem
    have aa := one3 p hp
    have bb := one43 p hp
    obtain ⟨i,shape⟩ := endpoint p hp
    have strong := (caps p mem).2
    by_cases az : a p = 0
    · by_cases bz : b p = 0
      · simpa [free,az,bz] using strong
      · have bo : b p=1 := by omega
        have lo := only_43_lower pp low (by simpa [az,bo] using shape)
        simpa [free,az,bo] using
          strong.trans ((B_anti (by decide : 2≤5503) lo).trans (by norm_num : _ ≤ (5504/5502:ℚ)))
    · have ao : a p=1 := by omega
      have cases := charged_lower low (fun eq => absent (eq ▸ mem)) bb (by simpa [ao] using shape)
      have limit : cap p ≤ 503/500 := by
        rcases cases with eq|lo
        · simp [cap,eq]
        · exact strong.trans ((B_anti (by decide : 2≤335) lo).trans (by norm_num))
      have off : ¬free p := fun h => az h.1
      rw [if_neg off, one_mul, ao, pow_one]
      exact limit.trans (le_mul_of_one_le_right (by norm_num : (0:ℚ)≤503/500)
        (one_le_pow₀ (by norm_num : (1:ℚ) ≤ 5504/5502)))
  have group : (∏ p∈L, (if free p then B p else 1) * (503/500:ℚ)^(a p) * (5504/5502:ℚ)^(b p))
      = (∏ p∈M,B p)*(503/500:ℚ)^(∑p∈L,a p)*(5504/5502:ℚ)^(∑p∈L,b p) := by
    simp only [prod_mul_distrib,prod_pow_eq_pow_sum,M,prod_filter]
  have bound3 : ∑p∈L,a p ≤ 1 := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans b3
  have bound43 : ∑p∈L,b p ≤ 1 := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)).trans b43
  have overall := forest.trans (prod_le_prod (fun p hp => (show (0:ℚ)≤1+1/(p:ℚ) by positivity).trans (caps p (sub hp)).1) charged)
  rw [group] at overall
  apply overall.trans
  calc _ ≤ (8192/8188:ℚ)*(503/500)^1*(5504/5502)^1 := by
             gcongr <;> first | exact free_cap | norm_num
       _ = _ := by norm_num

end OneCharge

/- Scalar allocation of the nine ternary factors between two dyadic components.
The Y-side estimate is from @RGerhardt-Pressmind's accepted PR #59806
(commit d60e5e674c20959b952bba8669f7a6ae289f2800, lines 2101–2153).
The X-side uses the elementary finite dyadic interval argument below. -/
namespace EighthScalar

set_option maxRecDepth 32768 in
set_option maxHeartbeats 4000000 in
private theorem phaseY_core {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (129:ℚ)/128<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have kmin : 16384≤K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0<H := by dsimp [H]; positivity
  have ltKH : K<H := pow_lt_pow_right₀ (by norm_num : (1:ℚ)<2) more
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have posXY : 0<X*Y := mul_pos (by linarith) (by linarith)
  have cap : 16384*(X*Y)<19683 := by
    by_contra! no
    have t := mul_le_mul_of_nonneg_right no hpos.le
    nlinarith only [t,total,posXY]
  have xc : X<11/10 := by
    have t := mul_le_mul_of_nonneg_left minY (by linarith : 0≤X)
    linarith
  have lo : (2:ℚ)^u < 2^i*3^j := by
    change K<_
    rw [←first]
    nlinarith only [oneX,mul_nonneg (show 0≤K by linarith) (sub_nonneg.mpr oneX)]
  have hi : 8*((2:ℚ)^i*3^j)<9*2^u := by
    change _<9*K
    rw [←first]
    have t := mul_lt_mul_of_pos_left xc (show 0<K+1 by linarith)
    linarith
  obtain ⟨seven,exponent⟩ := ThirteenPhase.dyadic_interval hj (by exact_mod_cast lo) (by exact_mod_cast hi)
  have pk : K=2^i*2048 := by
    dsimp only [K]
    rw [←exponent,pow_add]
    norm_num
  rw [seven] at first
  norm_num at first
  have one : 2048*(K+1)*X=2187*K := by linarith
  have same : 8*K*(H+1)*Y=9*H*(K+1) := by
    have t := congrArg (fun r : ℚ => r*(K+1)) total
    have s := congrArg (fun r : ℚ => 8*(H+1)*Y*r) one
    nlinarith only [t,s]
  have yl : 9/8<Y := by
    by_contra! small
    have t := mul_le_mul_of_nonneg_left small (show 0≤8*K*(H+1) by positivity)
    nlinarith only [t,same,ltKH]
  have yu : 8*K*Y<9*(K+1) := by
    by_contra! high
    have t := mul_le_mul_of_nonneg_right high (show 0≤H+1 by linarith)
    nlinarith only [t,same,kmin]
  have limit := mul_nonneg (sub_nonneg.mpr kmin) (show 0≤8*Y-9 by linarith)
  exact ⟨seven,by linarith,by nlinarith only [limit,yu]⟩

theorem phaseY {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (oneX : 1≤X) (minY : 48/43≤Y) :
    j=7 ∧ (708739072:ℚ)/703912125<Y*(43/48) ∧ Y*(43/48)<128/127 := by
  obtain ⟨seven,low,high⟩ := phaseY_core hu more hj first total oneX minY
  exact ⟨seven, lt_trans (by norm_num) low, high⟩

private theorem upper_dyadic {u i j : ℕ} (hj : j≤9)
    (lo : 10*2^u < 9*(2^i*3^j)) (hi : 100*(2^i*3^j) < 121*2^u) :
    (j=9 ∧ i+14=u) ∨ (j=2 ∧ i+3=u) := by
  have ui : i ≤ u := by
    by_contra! bad
    have big : 2^(u+1) ≤ 2^i := Nat.pow_le_pow_right (by decide) bad
    have grow : 2^i ≤ 2^i*3^j := Nat.le_mul_of_pos_right _ (by positivity)
    rw [pow_succ] at big
    omega
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ui
  rw [pow_add] at lo hi
  have low : 10*2^k < 9*3^j := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    nlinarith only [lo]
  have high : 100*3^j < 121*2^k := by
    apply Nat.lt_of_mul_lt_mul_left (a:=2^i)
    nlinarith only [hi]
  have ksmall : k<15 := by
    by_contra! many
    have pw : 2^15 ≤ 2^k := Nat.pow_le_pow_right (by decide) many
    have pj : 3^j ≤ 3^9 := Nat.pow_le_pow_right (by decide) hj
    omega
  have possibilities : ∀ b : Fin 15, ∀ e : Fin 10,
      10*2^b.val < 9*3^e.val → 100*3^e.val < 121*2^b.val →
      (e.val=9 ∧ b.val=14) ∨ (e.val=2 ∧ b.val=3) := by decide +kernel
  rcases possibilities ⟨k,ksmall⟩ ⟨j,by omega⟩ low high with ⟨e,b⟩ | ⟨e,b⟩
  · exact Or.inl ⟨e, by simp_all⟩
  · exact Or.inr ⟨e, by simp_all⟩

theorem phaseX {u a i j : ℕ} {X Y : ℚ} (hu : 14≤u) (_more : u<a) (hj : j≤9)
    (first : ((2:ℚ)^u+1)*X=2^i*3^j)
    (total : (2:ℚ)^14*(2^a+1)*X*Y=3^9*2^a) (minX : 48/43≤X) (oneY : 1≤Y) :
    (j=9 ∧ i+14=u) ∨
    (j=2 ∧ (708739072:ℚ)/703912125<X*(43/48) ∧ X*(43/48)<128/127) := by
  let K : ℚ := 2^u
  let H : ℚ := 2^a
  have hmin : 16384 ≤ K := pow_le_pow_right₀ (by norm_num : (1:ℚ)≤2) hu
  have hpos : 0 < H := by dsimp [H]; positivity
  change (K+1)*X=2^i*3^j at first
  change (2:ℚ)^14*(H+1)*X*Y=3^9*H at total
  norm_num at total
  have xpos : 0 < X := by linarith
  have ypos : 0 < Y := by linarith
  have capXY : 16384*(X*Y)<19683 := by
    by_contra! high
    have bad := mul_le_mul_of_nonneg_right high hpos.le
    nlinarith only [bad,total,mul_pos xpos ypos]
  have capX : X < 1203/1000 := by
    have low := mul_le_mul_of_nonneg_left oneY xpos.le
    linarith
  have low : (10:ℚ)*2^u < 9*(2^i*3^j) := by
    change 10*K < _
    rw [← first]
    have lower := mul_le_mul_of_nonneg_left minX (show 0 ≤ K+1 by linarith)
    linarith
  have high : (100:ℚ)*(2^i*3^j) < 121*2^u := by
    change _ < 121*K
    rw [← first]
    have upper := mul_lt_mul_of_pos_left capX (show 0 < K+1 by linarith)
    linarith
  rcases upper_dyadic hj (by exact_mod_cast low) (by exact_mod_cast high) with done | ⟨two,exp⟩
  · exact Or.inl done
  right
  have pw : K=(2:ℚ)^i*8 := by
    dsimp only [K]
    rw [←exp,pow_add]
    norm_num
  rw [two] at first
  norm_num at first
  have identity : 8*((K+1)*X)=9*K := by linarith
  have lb : (281:ℚ)/250 < X := by
    by_contra! small
    have bad := mul_le_mul_of_nonneg_left small (show 0 ≤ K+1 by linarith)
    linarith
  have ub : X < (9:ℚ)/8 := by
    by_contra! big
    have bad := mul_le_mul_of_nonneg_left big (show 0 ≤ K+1 by linarith)
    linarith
  exact ⟨two, by linarith, by linarith⟩

end EighthScalar

/- Source allocation for the raw variable-supplier balance. We work on the
augmented support throughout, so both exponents have identical coefficients.
The canonical allocation and valuation lemmas come from project reduction
48327. The lower-source method was described in the companion to PR 70151. -/
namespace EighthAllocation
open Finset

theorem restore {a q : ℕ} {V : Finset ℕ} (hq : q.Prime) (large : 1031 ≤ q)
    (div : 43 ∣ q+1)
    (pr : ∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581} : Finset ℕ) ∧ p≠q)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V,(p+1)) = 2^(a+1)*(3^8*q)*(∏ p ∈ V,p)) :
    let T := insert 43 (insert 11 (insert q V))
    (∀ p ∈ T, p.Prime ∧ p≠2 ∧ p≠3) ∧ 257 ∉ T ∧ 43 ∈ T ∧
      (2^a+1)*2^14*(∏ p ∈ T,(p+1)) = 2^a*3^9*(∏ p ∈ T,p) := by
  classical
  have forbidden {p : ℕ} (hp : p∈V) := (pr p hp).2.1
  have off {p : ℕ} (h : p ∈ ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581} : Finset ℕ)) : p∉V :=
    fun hp => forbidden hp h
  have nq : q∉V := fun h => (pr q h).2.2 rfl
  have n11 : 11∉insert q V := by
    simp only [mem_insert, not_or]
    exact ⟨by omega, off (by decide)⟩
  have n43 : 43∉insert 11 (insert q V) := by
    simp only [mem_insert, not_or]
    exact ⟨by decide, by omega, off (by decide)⟩
  refine ⟨?_, ?_, mem_insert_self _ _, ?_⟩
  · intro p hp
    simp only [mem_insert] at hp
    rcases hp with rfl|rfl|rfl|pv
    · decide
    · decide
    · exact ⟨hq, by omega, by omega⟩
    · exact ⟨(pr p pv).1, fun e => off (p:=2) (by decide) (e ▸ pv),
          fun e => off (p:=3) (by decide) (e ▸ pv)⟩
  · simp only [mem_insert, not_or]
    exact ⟨by decide, by decide, by omega, off (by decide)⟩
  · simp only [prod_insert n43, prod_insert n11, prod_insert nq]
    rw [← Nat.div_mul_cancel div]
    rw [pow_succ] at bal
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2)
    linear_combination 1419 * bal

theorem remove_pair {S : Finset ℕ} (h43 : 43∈S) (h11 : 11∈S) :
    (∏ p ∈ S, (1+1/(p:ℚ))) * (43/48) =
      ∏ p ∈ (S.erase 43).erase 11, (1+1/(p:ℚ)) := by
  have e11 : 11∈S.erase 43 := mem_erase.mpr ⟨by decide,h11⟩
  calc
    _ = ((1+1/(43:ℚ)) * ((1+1/(11:ℚ)) *
      ∏ p ∈ (S.erase 43).erase 11, (1+1/(p:ℚ)))) * (43/48) := by
        rw [← mul_prod_erase S (fun p:ℕ => 1+1/(p:ℚ)) h43,
            ← mul_prod_erase (S.erase 43) (fun p:ℕ => 1+1/(p:ℚ)) e11]
        norm_num
    _ = _ := by ring

theorem component_data {S : Finset ℕ} {D i j : ℕ}
    (pr : ∀ p∈S, p.Prime ∧ p≠2 ∧ p≠3) (balance : D*(∏ p∈S,(p+1))=2^i*3^j*(∏ p∈S,p))
    (h43 : 43∈S) (spent : j=2) :
    let F := (S.erase 43).erase 11
    (∀ c, c.Prime → c≠2 → c≠3 → c≠43 → ∀ p∈F, c∣p+1 → c∈F) ∧
    (∀ c, c.Prime → c≠2 → c≠3 → c≠43 → ∀ p∈F, ∀ r∈F, c∣p+1 → c∣r+1 → p=r) ∧
    (∑ p∈F, (p+1).factorization 3) ≤ 1 ∧ (∑ p∈F, (p+1).factorization 43) ≤ 1 := by
  classical
  let F := (S.erase 43).erase 11
  have incl : F ⊆ S := (erase_subset _ _).trans (erase_subset _ _)
  have fp (p : ℕ) (hp : p∈S) := (pr p hp).1
  have rules := @ThirteenEleven.forest_facts S D i j fp balance
  have r11 := rules (c:=11) (by decide) (by decide) (by decide)
  have h11 := r11.1 43 h43 (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c cp c2 c3 c43 p hp e
    have h := (rules cp c2 c3).1 p (incl hp) e
    have ne : c≠11 := by
      rintro rfl
      have same := r11.2.1 p (incl hp) 43 h43 e (by decide)
      exact (mem_erase.mp (mem_erase.mp hp).2).1 same
    exact mem_erase.mpr ⟨ne, mem_erase.mpr ⟨c43,h⟩⟩
  · exact fun c hc c2 c3 _ p hp r hr => (rules hc c2 c3).2.1 p (incl hp) r (incl hr)
  · have v := ThirteenEleven.pool_valuation fp balance 3
    have n3 : 3∉S := fun hs => (pr 3 hs).2.2 rfl
    simp [n3,spent] at v
    have sub : F ⊆ S.erase 11 := by
      intro p hp
      exact mem_erase.mpr ⟨(mem_erase.mp hp).1,incl hp⟩
    have bound := sum_le_sum_of_subset (f:=fun p:ℕ => (p+1).factorization 3) sub
    have step := sum_erase_add S (fun p:ℕ => (p+1).factorization 3) h11
    have val : (11+1:ℕ).factorization 3 = 1 := by decide +kernel
    rw [val] at step
    change (∑ p∈F, (p+1).factorization 3) ≤ 1
    omega
  · have v := ThirteenEleven.pool_valuation fp balance 43
    norm_num [h43] at v
    have bound := sum_le_sum_of_subset (f:=fun p:ℕ => (p+1).factorization 43) incl
    change (∑ p∈F, (p+1).factorization 43) ≤ 1
    omega

end EighthAllocation

/- The component carrying 43 also carries 11. Its weight after removing
both primes rules out a ternary exponent of two in either component. -/
namespace EighthAllocation
open Finset

theorem allocate_at {a u t : ℕ} {T : Finset ℕ} (hu : 14≤u) (less : u<a)
    (shape : a=u*t) (odd : Odd t) (pr : ∀ p∈T, p.Prime ∧ p≠2 ∧ p≠3)
    (pay : 43∈T)
    (glob : (2^a+1)*2^14*(∏ p∈T,(p+1))=2^a*3^9*(∏ p∈T,p))
    (exclude : ∀ {Z : Finset ℕ} {D i : ℕ}, Z⊆T → 43∈Z →
      D*(∏ p∈Z,(p+1))=2^i*3^2*(∏ p∈Z,p) →
      ¬ ((708739072:ℚ)/703912125 < (∏ p∈Z,(1+1/(p:ℚ)))*(43/48) ∧
        (∏ p∈Z,(1+1/(p:ℚ)))*(43/48) < 128/127)) :
    ∃ W⊆T, (2^u+1)*2^14*(∏ p∈W,(p+1))=2^u*3^9*(∏ p∈W,p) := by
  classical
  have divisor : 2^u+1 ∣ 2^a+1 := by
    rw [shape,pow_mul]
    simpa only [one_pow] using odd.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D, hD⟩ := divisor
  have full : (2^u+1)*D*(∏ p∈T,(p+1))=2^(a-14)*3^9*(∏ p∈T,p) := by
    rw [← hD]
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0<2^14)
    have shift : 2^a = 2^14*2^(a-14) := by rw [← pow_add]; congr 1; omega
    calc
      _ = (2^a+1)*2^14*(∏ p∈T,(p+1)) := by ring
      _ = _ := by rw [glob]; nth_rw 1 [shift]; ring
  obtain ⟨X, inc, i,j,k,l, bx, bys, _, sum⟩ := ThirteenEleven.allocation pr full
  let wt := fun S : Finset ℕ => ∏ p∈S,(1+1/(p:ℚ))
  have s1 := ThirteenPhase.scalar (fun p h => (pr p (inc h)).1.pos) bx
  have st := ThirteenPhase.scalar (fun p h => (pr p h).1.pos) glob
  push_cast at s1 st
  have first : ((2:ℚ)^u+1)*wt X=2^i*3^j := s1
  have total : (2:ℚ)^14*(2^a+1)*wt X*wt (T\X)=3^9*2^a := by
    calc
      _ = ((2:ℚ)^a+1)*2^14*(wt X*wt (T\X)) := by ring
      _ = _ := by rw [ThirteenPhase.wt_sdiff inc]; linarith
  have min_weight {Z : Finset ℕ} {C b e : ℕ} (sub : Z⊆T) (h : 43∈Z)
      (bal : C*(∏ p∈Z,(p+1))=2^b*3^e*(∏ p∈Z,p)) : 48/43 ≤ wt Z := by
    have eleven := (ThirteenEleven.forest_facts (fun p hp => (pr p (sub hp)).1)
      bal (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 h (by decide)
    have stripped := remove_pair h eleven
    change wt Z*(43/48)=wt _ at stripped
    have one : 1≤wt ((Z.erase 43).erase 11) := ThirteenPhase.weight_one_le _
    linarith
  have yes : 43∈X := by
    by_contra no
    have other : 43∈T\X := mem_sdiff.mpr ⟨pay,no⟩
    have sub : T\X ⊆ T := sdiff_subset
    obtain ⟨j7,lo,hi⟩ := EighthScalar.phaseY hu less (by omega) first total
      (ThirteenPhase.weight_one_le X) (min_weight sub other bys)
    have l2 : l=2 := by omega
    exact exclude sub other (l2 ▸ bys) ⟨lo,hi⟩
  obtain good|⟨j2,lo,hi⟩ := EighthScalar.phaseX hu less (by omega) first total
    (min_weight inc yes bx) (ThirteenPhase.weight_one_le _)
  · obtain ⟨j9,iu⟩ := good
    refine ⟨X,inc,?_⟩
    have two : 2^u=2^14*2^i := by rw [← pow_add, ← iu]; congr 1; omega
    rw [two]
    rw [j9] at bx
    calc
      _ = 2^14*((2^u+1)*(∏ p∈X,(p+1))) := by rw [two]; ring
      _ = _ := by rw [bx]; ring
  · exact (exclude inc yes (j2 ▸ bx) ⟨lo,hi⟩).elim

end EighthAllocation

/- Restate the lower-source theorem with the normalized coefficients shared
by the full support and its lower-index subcollection. -/
namespace EighthAllocation
open Finset

theorem lower_source {a u t : ℕ} {T : Finset ℕ} (hu : 14≤u) (less : u<a)
    (shape : a=u*t) (odd : Odd t) (pr : ∀ p∈T, p.Prime ∧ p≠2 ∧ p≠3)
    (n257 : 257∉T) (h43 : 43∈T)
    (glob : (2^a+1)*2^14*(∏ p∈T,(p+1))=2^a*3^9*(∏ p∈T,p)) :
    ∃ W⊆T, (2^u+1)*2^14*(∏ p∈W,(p+1))=2^u*3^9*(∏ p∈W,p) := by
  apply allocate_at hu less shape odd pr h43 glob
  intro Z D i sub pay bz window
  have good (p : ℕ) (h : p∈Z) := pr p (sub h)
  have eleven := (ThirteenEleven.forest_facts (fun p h => (good p h).1)
    bz (by decide : Nat.Prime 11) (by decide) (by decide)).1 43 pay (by decide)
  rw [remove_pair pay eleven] at window
  obtain ⟨closed,unique,b3,b43⟩ := component_data good bz pay rfl
  have incl : (Z.erase 43).erase 11 ⊆ T :=
    ((erase_subset _ _).trans (erase_subset _ _)).trans sub
  exact (not_lt_of_ge (OneCharge.mass_gap (fun p h => (pr p (incl h)).1)
    (fun h => n257 (incl h)) closed unique b3 b43 window.2)) window.1

end EighthAllocation

/-
## Comparing nested balances

The forest inequality `master_gen` and its geometric bound come from
@adammcarter’s canonical reduction `Erdos1052.erdos_1052.R1.H2.R1.H1.R1`.
The first-leaf argument extends the fixed-exponent work of @Rexarrior
and @VestigeClub. The three geometric-tail lemmas below are adapted
from @Rexarrior’s proof in PR #50968.

Dividing the two balances leaves a ratio supported on the difference of
their prime sets. The ratio forces the Mersenne prime at the first
possible exponent. When the lower exponent is 6 modulo 10, every parent
of that prime has successor at least eight times as large. The sharper
forest bound then contradicts the required ratio.
-/

namespace NeutralQuotient
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (master_gen one_add_le_B geom_bound)

theorem weighted_caps {D v : ℕ} {P : Finset ℕ} (pos : 0 < D)
    (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : D*(∏ p∈P,(p+1))=2^v*(∏ p∈P,p)) (β : ℕ → ℚ)
    (bounds : ∀ p∈P, 1+1/(p:ℚ) ≤ β p ∧ β p ≤ ((p:ℚ)+1)/((p:ℚ)-1))
    (step : ∀ p∈P, ∀ c∈P, c ∣ p+1 → β c ≠ ((c:ℚ)+1)/((c:ℚ)-1) →
      (1+1/(c:ℚ))*β p ≤ β c) :
    ∃ L⊆P, (∀ p∈L, ∃ k, p+1=2^k) ∧
      (2:ℚ)^v / D ≤ ∏ p∈L, β p := by
  have E : (2^(0:ℕ)+1)*D*(∏p∈P,(p+1))=2^(0+1:ℕ)*2^v*(∏p∈P,p) := by
    norm_num only [pow_zero, pow_one, Nat.reduceAdd]; simpa only [mul_assoc] using congrArg (2*·) bal
  have allowed (c : ℕ) (h : c.Prime) (d : c∣2^v) : c∈({2}:Finset ℕ) :=
    mem_singleton.mpr ((Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow d))
  obtain ⟨L,sub,leaf,cap⟩ := master_gen (m:=0) (K':=D) pr allowed (by positivity) E
    β bounds (fun p hp c hc hd _ h => step p hp c hc hd h)
  refine ⟨L,sub,fun p hp => ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd (Nat.succ_ne_zero p)
    (fun {c} hc dvd => by by_contra h; exact h (mem_singleton.mp (leaf p hp c hc h dvd)))⟩,?_⟩
  have hD : (0:ℚ)<D := by exact_mod_cast pos
  push_cast at cap
  norm_num only [pow_zero,div_one,reduceCtorEq] at cap
  rw [div_le_iff₀ hD]
  have nz : (0:ℚ)<2^v := by positivity
  field_simp at cap
  nlinarith only [cap]

private theorem leaf_caps {D v : ℕ} {P : Finset ℕ} (pos : 0 < D)
    (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (bal : D*(∏ p∈P,(p+1))=2^v*(∏ p∈P,p)) :
    ∃ L⊆P, (∀ p∈L, ∃ k, p+1=2^k) ∧
      (2:ℚ)^v / D ≤ ∏ p∈L, (((p:ℚ)+1)/((p:ℚ)-1)) :=
  weighted_caps pos pr bal _ (fun p hp => ⟨one_add_le_B (pr p hp).1.two_le,le_rfl⟩)
    (fun _ _ _ _ _ h => False.elim (h rfl))

theorem tail {L : Finset ℕ} {v : ℕ} (big : 4≤v)
    (shape : ∀ p∈L, ∃ j : ℕ, p+1=v*4^j) :
    (∏p∈L, (((p:ℚ)+1)/((p:ℚ)-1))) ≤ (v:ℚ)/((v:ℚ)-3) := by
  classical
  choose idx ix using (fun p : L => shape p.val p.property)
  let J := L.attach.image idx
  have inject : Function.Injective idx := by
    intro p q eq
    apply Subtype.ext
    have x := ix p
    have y := ix q
    rw [eq] at x
    omega
  have e (p : L) : ((p.val:ℚ)+1) = (v:ℚ)*4^(idx p) := by exact_mod_cast ix p
  calc (∏p∈L, (((p:ℚ)+1)/((p:ℚ)-1))) = ∏p∈L.attach,
      ((v:ℚ)*4^(idx p))/((v:ℚ)*4^(idx p)-2) := by
        rw [←prod_attach L]; apply prod_congr rfl; intro p _; rw [←e]; congr 1; ring
    _ = ∏j∈J, ((v:ℚ)*4^j)/((v:ℚ)*4^j-2) := by dsimp only [J]; rw [prod_image inject.injOn]
    _ ≤ _ := by
      convert geom_bound (z:=4) (c:=2) (v:=v) (by decide) J.card J 0 rfl (by simpa using big)
        (fun _ _ => Nat.zero_le _) using 1 <;> norm_num

/-- A neutral correction above the dyadic scale `2^u` forces exactly its first
possible Mersenne leaf. This works for *both* parities of `u`. -/
theorem forced_mersenne {u v D : ℕ} {P : Finset ℕ} (hu : 4≤u) (hv : 3≤v)
    (pr : ∀ p∈P, p.Prime ∧ p≠2) (big : ∀ p∈P, 2^u < p)
    (src : (2^u+1)*D=2^u*2^v+1) (bal : D*(∏ p∈P,(p+1))=2^v*(∏ p∈P,p)) :
    2^(u+1)-1∈P ∧ (2^(u+1)-1).Prime ∧ (u+1).Prime ∧ Even u := by
  have dp : 0 < D := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at src
  obtain ⟨L,sub,leaves,cap⟩ := leaf_caps dp pr bal
  have mem : 2^(u+1)-1∈P := by
    by_contra no
    let b := u+2+(u+1)%2
    let Z := 2^b
    have u2 : u+2≤b := by dsimp [b]; omega
    have Zmin : 4*2^u≤Z := by
      have := Nat.pow_le_pow_right (by decide : 0<2) u2
      simpa only [pow_add, Nat.reducePow, Nat.mul_comm (2^u) 4] using this
    have y : 16≤2^u := Nat.pow_le_pow_right (by decide : 0<2) hu
    have shapes (p : ℕ) (hp : p∈L) : ∃ j, p+1=Z*4^j := by
      obtain ⟨k,hk⟩ := leaves p hp
      have pbig := big p (sub hp)
      have kge : u<k := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^u<2^k)
      have kp : k.Prime := Nat.Prime.of_mersenne (by
        change (2^k-1).Prime
        rw [←hk, Nat.add_sub_cancel]; exact (pr p (sub hp)).1)
      have ko := kp.odd_of_ne_two (by omega)
      have kn : k≠u+1 := fun h => no (show 2^(u+1)-1∈P by rw [←h,←hk,Nat.add_sub_cancel]; exact sub hp)
      have idx : k=b+2*((k-b)/2) := by dsimp [b]; have := Nat.odd_iff.mp ko; omega
      refine ⟨(k-b)/2,?_⟩
      calc p+1=2^k := hk
           _ = 2^(b+2*((k-b)/2)) := congrArg (2^·) idx
           _ = Z*4^((k-b)/2) := by rw [pow_add,pow_mul]; rfl
    have cap' := cap.trans (tail (v:=Z) (by omega) shapes)
    have zz : (4:ℚ)*2^u ≤ Z := by exact_mod_cast Zmin
    have yy : (16:ℚ)≤2^u := by exact_mod_cast y
    have vv : (8:ℚ)≤2^v := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hv : 8≤2^v)
    have dpos : (0:ℚ)<D := by exact_mod_cast dp
    have frac := (div_le_div_iff₀ dpos (by linarith : (0:ℚ)<Z-3)).mp cap'
    have sc : ((2:ℚ)^u+1)*D=2^u*2^v+1 := by exact_mod_cast src
    have contradiction := mul_le_mul_of_nonneg_right frac (show (0:ℚ)≤2^u+1 by positivity)
    have low := mul_le_mul_of_nonneg_right zz (show (0:ℚ)≤2^v-1 by linarith)
    have low2 := mul_nonneg (sub_nonneg.mpr vv) (show (0:ℚ)≤2^u-3 by linarith)
    nlinarith only [contradiction,low,low2,yy,congrArg (fun x : ℚ => x*(Z:ℚ)) sc]
  have prime := (pr _ mem).1
  have index := Nat.Prime.of_mersenne (p:=u+1) prime
  have odd := index.odd_of_ne_two (by omega)
  exact ⟨mem,prime,index,even_iff_two_dvd.mpr (by have := Nat.odd_iff.mp odd; omega)⟩

/-- The positive ratio of every individual component already forces the
strict lower bound on its prime. -/
theorem size_from_balance {Y W D : ℕ} {P : Finset ℕ} (yp : 0 < Y)
    (pr : ∀ p∈P, 0 < p) (src : (Y+1)*D=Y*W+1)
    (bal : D*(∏p∈P,(p+1))=W*(∏p∈P,p)) : ∀ p∈P, Y < p := by
  have dw : D ≤ W := by
    by_contra! h
    have z := Nat.mul_le_mul_left (Y+1) h
    nlinarith only [z,src,yp]
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le dw
  intro p hp
  have pos : 0 < ∏s∈P.erase p,s := Finset.prod_pos (fun s hs => pr s (mem_of_mem_erase hs))
  have prod : (∏s∈P.erase p,s) ≤ ∏s∈P.erase p,(s+1) := prod_le_prod' (fun s _ => Nat.le_succ s)
  have loc : D*(p+1) ≤ W*p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    calc D*(p+1)*(∏s∈P.erase p,s) ≤ D*(p+1)*(∏s∈P.erase p,(s+1)) := Nat.mul_le_mul_left _ prod
      _ = W*p*(∏s∈P.erase p,s) := by
        rw [Nat.mul_assoc, mul_prod_erase _ (fun s : ℕ => s+1) hp,
          Nat.mul_assoc, mul_prod_erase _ (fun s : ℕ => s) hp, bal]
  by_contra! small
  have grow := Nat.mul_le_mul_right j small
  rw [hj] at src loc
  nlinarith only [grow,src,loc]

/-- Strip two balances having the same fixed numerator and denominator.
The new nodes form a neutral component independently of the fixed constants. -/
theorem difference {u v A B D : ℕ} {P W : Finset ℕ} (sub : W⊆P)
    (posA : 0<A) (src : (2^u+1)*D=2^u*2^v+1)
    (hi : (2^u*2^v+1)*A*(∏p∈P,(p+1))=(2^u*2^v)*B*(∏p∈P,p))
    (lo : (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) :
    D*(∏p∈P\W,(p+1))=2^v*(∏p∈P\W,p) := by
  let T := P\W
  have left : (∏p∈T,(p+1))*(∏p∈W,(p+1))=(∏p∈P,(p+1)) := prod_sdiff sub
  have right : (∏p∈T,p)*(∏p∈W,p)=(∏p∈P,p) := prod_sdiff sub
  have pos : 0 < (2^u+1)*A*(∏p∈W,(p+1)) := by positivity
  apply Nat.eq_of_mul_eq_mul_left pos
  change ((2^u+1)*A*(∏p∈W,(p+1)))*(D*(∏p∈T,(p+1))) = ((2^u+1)*A*(∏p∈W,(p+1)))*(2^v*(∏p∈T,p))
  calc _ = ((2^u+1)*D)*A*((∏p∈T,(p+1))*(∏p∈W,(p+1))) := by ring
       _ = (2^u*2^v)*B*((∏p∈T,p)*(∏p∈W,p)) := by rw [src,left,hi,right]
       _ = (2^u*B*(∏p∈W,p))*(2^v*(∏p∈T,p)) := by ring
       _ = _ := by rw [lo]

theorem nested_forces_mersenne {u v A B D : ℕ} {P W : Finset ℕ} (sub : W⊆P)
    (posA : 0 < A) (hu : 4≤u) (hv : 3≤v) (pr : ∀ p∈P, p.Prime ∧ p≠2)
    (src : (2^u+1)*D=2^u*2^v+1)
    (hi : (2^u*2^v+1)*A*(∏p∈P,(p+1))=(2^u*2^v)*B*(∏p∈P,p))
    (lo : (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) :
    2^(u+1)-1∈P\W ∧ (2^(u+1)-1).Prime ∧ (u+1).Prime ∧ Even u := by
  have bal := difference sub posA src hi lo
  have primes (p : ℕ) (hp : p∈P\W) := pr p (mem_sdiff.mp hp).1
  have big := size_from_balance (by positivity) (fun p hp => (primes p hp).1.pos) src bal
  exact forced_mersenne hu hv primes big src bal

private theorem eleven_one_sub_sum_le_prod {Q : Finset ℕ} (f : ℕ → ℚ)
    (h0 : ∀ q ∈ Q, 0 ≤ f q) (h1 : ∀ q ∈ Q, f q ≤ 1) :
    1 - (∑ q ∈ Q, f q) ≤ ∏ q ∈ Q, (1 - f q) := by
  classical
  induction Q using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [sum_insert hq, prod_insert hq]
    have ih' := ih (fun j hj => h0 j (mem_insert_of_mem hj)) (fun j hj => h1 j (mem_insert_of_mem hj))
    have hs : (0 : ℚ) ≤ ∑ j ∈ T, f j := sum_nonneg (fun j hj => h0 j (mem_insert_of_mem hj))
    have hq0 := h0 q (mem_insert_self _ _)
    have hq1 := h1 q (mem_insert_self _ _)
    calc
      _ ≤ (1 - f q) * (1 - ∑ j ∈ T, f j) := by nlinarith [mul_nonneg hq0 hs]
      _ ≤ _ := mul_le_mul_of_nonneg_left ih' (sub_nonneg.mpr hq1)

private theorem eleven_geometric_quarter_le (J : Finset ℕ) :
    ∑ j ∈ J, (1 / 4 : ℚ) ^ j ≤ 4 / 3 := by
  have hsum (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℚ) ^ j =
      (4 / 3 : ℚ) * (1 - (1 / 4 : ℚ) ^ n) := by
    induction n with
    | zero => norm_num
    | succ n ih => rw [sum_range_succ, ih, pow_succ]; ring
  have hsub : J ⊆ range (J.sup id + 1) := fun j hj =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hj))
  calc
    _ ≤ ∑ j ∈ range (J.sup id + 1), (1 / 4 : ℚ) ^ j :=
      sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ ≤ _ := by rw [hsum]; linarith [show (0 : ℚ) ≤ (1 / 4 : ℚ) ^ (J.sup id + 1) by positivity]

private theorem eleven_tail_caps {L : ℕ} {Q : Finset ℕ} (hL : 6 ≤ L)
    (hQ : ∀ q ∈ Q, 2 ≤ q)
    (hshape : ∀ q ∈ Q, ∃ j, q + 1 = 2 ^ (L + 3 + 2 * j)) :
    ∏ q ∈ Q, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      1 + (42 / 125 : ℚ) / (2 : ℚ) ^ L := by
  classical
  let Y : ℚ := 2 ^ L
  have hY : 64 ≤ Y := by
    calc (64 : ℚ) = 2 ^ (6 : ℕ) := by norm_num
         _ ≤ Y := pow_le_pow_right₀ (by norm_num) hL
  have hYpos : 0 < Y := by linarith
  let idx (q : {q // q ∈ Q}) := Classical.choose (hshape q.1 q.2)
  have hidx (q : {q // q ∈ Q}) : q.1 + 1 = 2 ^ (L + 3 + 2 * idx q) :=
    Classical.choose_spec (hshape q.1 q.2)
  have hinj : Function.Injective idx := by
    intro p q h
    apply Subtype.ext
    have hp := hidx p
    rw [h] at hp
    exact Nat.add_right_cancel (hp.trans (hidx q).symm)
  let J := Q.attach.image idx
  have hsum : (∑ q ∈ Q, (2 : ℚ) / ((q : ℚ) + 1)) ≤ 1 / (3 * Y) := by
    calc
      _ = ∑ q ∈ Q.attach, (2 : ℚ) / ((q.1 : ℚ) + 1) :=
        (sum_attach Q (fun q : ℕ => (2 : ℚ) / ((q : ℚ) + 1))).symm
      _ = ∑ q ∈ Q.attach, (1 / (4 * Y)) * (1 / 4 : ℚ) ^ idx q := by
        apply sum_congr rfl
        intro q _
        have hq : (q.1 : ℚ) + 1 = (2 : ℚ) ^ (L + 3 + 2 * idx q) := by exact_mod_cast hidx q
        rw [hq, pow_add, pow_add, pow_mul, div_pow, one_pow]
        norm_num
        dsimp only [Y]
        field_simp; ring
      _ = ∑ j ∈ J, (1 / (4 * Y)) * (1 / 4 : ℚ) ^ j := by
        rw [show J = Q.attach.image idx from rfl, sum_image hinj.injOn]
      _ = (1 / (4 * Y)) * ∑ j ∈ J, (1 / 4 : ℚ) ^ j := by rw [mul_sum]
      _ ≤ (1 / (4 * Y)) * (4 / 3) := mul_le_mul_of_nonneg_left (eleven_geometric_quarter_le J)
        (by positivity)
      _ = _ := by field_simp
  have hden q (hq : q ∈ Q) : (2 : ℚ) ≤ q := by exact_mod_cast hQ q hq
  have hprod := eleven_one_sub_sum_le_prod (Q := Q) (fun q => (2 : ℚ) / ((q : ℚ) + 1))
    (fun _ _ => by positivity)
    (fun q hq => (div_le_iff₀ (by positivity)).mpr (by linarith [hden q hq]))
  have hbase : (0 : ℚ) < 1 - 1 / (3 * Y) := by
    have hb : (1 : ℚ) / (3 * Y) < 1 := (div_lt_iff₀ (by positivity)).mpr (by linarith)
    linarith
  have hprod' : 1 - 1 / (3 * Y) ≤ ∏ q ∈ Q, (1 - 2 / ((q : ℚ) + 1)) :=
    (sub_le_sub_left hsum 1).trans hprod
  calc
    _ = 1 / (∏ q ∈ Q, (1 - 2 / ((q : ℚ) + 1))) := by
      rw [one_div, ← prod_inv_distrib]
      apply prod_congr rfl
      intro q hq
      have hpos := hden q hq
      have he : 1 - 2 / ((q : ℚ) + 1) = ((q : ℚ) - 1) / ((q : ℚ) + 1) := by
        field_simp; ring
      rw [he, inv_div]
    _ ≤ 1 / (1 - 1 / (3 * Y)) := one_div_le_one_div_of_le hbase hprod'
    _ = 1 + 1 / (3 * Y - 1) := by
      have ht : 1 - 1 / (3 * Y) = (3 * Y - 1) / (3 * Y) := by field_simp
      rw [ht, one_div, inv_div]
      have hpos : (0 : ℚ) < 3 * Y - 1 := by linarith
      field_simp; ring
    _ ≤ _ := by
      apply add_le_add_right
      rw [div_le_div_iff₀ (by linarith : (0 : ℚ) < 3 * Y - 1) hYpos]
      linarith

private theorem eight_step {P : Finset ℕ} {m p : ℕ} (pr : p.Prime) (hp : p∈P)
    (po : p%2=1) (mo : m%2=1) (m3 : m%3=1) (big : 3<p)
    (skip : 2*m-1∉P) (no3 : ¬3∣p+1) (hit : m∣p+1) : 8*m ≤ p+1 := by
  obtain ⟨k,hk⟩ := hit
  have even : 2∣k := (Nat.prime_two.dvd_mul.mp (show 2∣m*k by rw [←hk]; omega)).resolve_left (by omega)
  have bound : 8≤k := by
    by_contra! h
    interval_cases k <;> simp_all only [Nat.mul_zero,Nat.mul_one, Nat.reduceDvd, not_true_eq_false]
    all_goals first | omega | skip
    all_goals first | exact skip (by convert hp using 1; omega) | skip
    have div : 3∣p := by omega
    exact (by omega : p≠3) ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp div).symm
  rw [hk, Nat.mul_comm 8 m]; exact Nat.mul_le_mul_left m bound

theorem blocked_neutral {u v D : ℕ} {P : Finset ℕ} (hu : 6≤u) (hv : 6≤v)
    (h10 : u%10=6) (pr : ∀ p∈P,p.Prime ∧ p≠2) (src : (2^u+1)*D=2^u*2^v+1)
    (bal : D*(∏p∈P,(p+1))=2^v*(∏p∈P,p)) : False := by
  classical
  let y := 2^u
  let m := 2^(u+1)-1
  have natural : 64≤y := Nat.pow_le_pow_right (by decide : 0<2) hu
  have den : m+1=2*y := by dsimp [m,y]; rw [pow_succ]; omega
  have large := size_from_balance (by positivity) (fun p hp => (pr p hp).1.pos) src bal
  have dp : 0 < D := by by_contra! z; simp [Nat.eq_zero_of_le_zero z] at src
  have hforced := forced_mersenne (by omega : 4≤u) (by omega : 3≤v) pr large src bal
  have me : m∈P := hforced.1
  have mo := Nat.odd_iff.mp ((pr m me).1.odd_of_ne_two (pr m me).2)
  have m3 : m%3=1 := by
    obtain ⟨k,hk⟩ := hforced.2.2.2
    have yy : y%3=1 := by dsimp [y]; rw [hk,pow_add,←mul_pow,Nat.pow_mod]; norm_num
    omega
  have bad : 2*m-1∉P := by
    intro mem
    have per : 2^u ≡ 2^(u%10) [MOD 11] := calc
      2^u = 2^(u%10)*(2^10)^(u/10) := by rw [←pow_mul,←pow_add,Nat.mod_add_div]
      _ ≡ 2^(u%10)*1^(u/10) [MOD 11] := Nat.ModEq.mul_left _ ((by decide : 2^10≡1 [MOD 11]).pow _)
      _ = _ := by simp
    change y%11 = (2^(u%10))%11 at per
    rw [h10] at per
    norm_num at per
    have dvd : 11∣2*m-1 := by omega
    have eq := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 11) (pr _ mem).1).mp dvd
    omega
  have no3 (p : ℕ) (hp : p∈P) : ¬3∣p+1 := by
    intro hd
    have h := hd.trans ((dvd_prod_of_mem (fun s : ℕ => s+1) hp).mul_left D)
    rw [bal] at h
    rcases Nat.prime_three.dvd_mul.mp h with pow|prod
    · exact (by decide : ¬3∣2) (Nat.prime_three.dvd_of_dvd_pow pow)
    · obtain ⟨q,hq,dq⟩ := (Nat.prime_three.prime.dvd_finsetProd_iff _).mp prod
      have eq := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (pr q hq).1).mp dq
      have gt : y<q := large q hq
      omega
  let beta (s : ℕ) : ℚ := if s=m then 4*((s:ℚ)+1)/(4*(s:ℚ)-1) else ((s:ℚ)+1)/((s:ℚ)-1)
  have bounds (p : ℕ) (hp : p∈P) : 1+1/(p:ℚ) ≤ beta p ∧ beta p ≤ ((p:ℚ)+1)/((p:ℚ)-1) := by
    by_cases h : p=m
    · have hq : (2:ℚ)≤p := by exact_mod_cast (pr p hp).1.two_le
      simp only [beta,if_pos h]
      constructor
      · rw [le_div_iff₀ (by linarith)]; field_simp; nlinarith only [hq]
      · rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith only [hq]
    · simp only [beta,if_neg h]; exact ⟨OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1.one_add_le_B (pr p hp).1.two_le,le_rfl⟩
  have step (p : ℕ) (hp : p∈P) (c : ℕ) (hc : c∈P) (ed : c∣p+1)
      (reduced : beta c≠((c:ℚ)+1)/((c:ℚ)-1)) : (1+1/(c:ℚ))*beta p ≤ beta c := by
    have ce : c=m := by by_contra ne; exact reduced (if_neg ne)
    subst c
    have hpodd := Nat.odd_iff.mp ((pr p hp).1.odd_of_ne_two (pr p hp).2)
    have pg : y<p := large p hp
    have eight := eight_step (pr p hp).1 hp hpodd mo m3 (by omega) bad (no3 p hp) ed
    have t : (8:ℚ)*m ≤ (p:ℚ)+1 := by exact_mod_cast eight
    have pm : (2:ℚ) ≤ m := by exact_mod_cast (pr m me).1.two_le
    have pp : (2:ℚ)≤p := by exact_mod_cast (pr p hp).1.two_le
    calc _ ≤ (1+1/(m:ℚ))*(((p:ℚ)+1)/((p:ℚ)-1)) := mul_le_mul_of_nonneg_left (bounds p hp).2 (by positivity)
         _ ≤ (1+1/(m:ℚ))*(4*(m:ℚ)/(4*(m:ℚ)-1)) := by
           apply mul_le_mul_of_nonneg_left _ (by positivity)
           rw [div_le_div_iff₀ (by linarith) (by linarith)]
           nlinarith only [t]
         _ = _ := by simp only [beta,if_pos rfl]; field_simp
  obtain ⟨L,sub,leaves,cap⟩ := weighted_caps dp pr bal beta bounds step
  let R := L.erase m
  have shape (p : ℕ) (hp : p∈R) : ∃ j, p+1=2^(u+3+2*j) := by
    obtain ⟨ne,mem⟩ := mem_erase.mp hp
    obtain ⟨k,hk⟩ := leaves p mem
    have gt := large p (sub mem)
    have high := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (by omega : 2^u<2^k)
    have kp : k.Prime := Nat.Prime.of_mersenne (by change (2^k-1).Prime; rw [←hk,Nat.add_sub_cancel]; exact (pr p (sub mem)).1)
    have ko := Nat.odd_iff.mp (kp.odd_of_ne_two (by omega))
    have kn : k≠u+1 := by intro e; apply ne; dsimp [m]; rw [←e,←hk,Nat.add_sub_cancel]
    have eq : k=u+3+2*((k-(u+3))/2) := by omega
    exact ⟨_,hk.trans (congrArg (2^·) eq)⟩
  have tail := eleven_tail_caps hu (fun p (hp : p∈R) => (pr p (sub (mem_of_mem_erase hp))).1.two_le) shape
  have rest : (∏p∈R,beta p) ≤ 1+(42/125:ℚ)/(2:ℚ)^u := by
    convert tail using 1; apply prod_congr rfl; intro p hp; exact if_neg (ne_of_mem_erase hp)
  have cap2 : (2:ℚ)^v / D ≤ beta m*(1+(42/125:ℚ)/(2:ℚ)^u) := by
    apply cap.trans
    by_cases contained : m∈L
    · rw [←mul_prod_erase L beta contained]
      exact mul_le_mul_of_nonneg_left rest ((show (0:ℚ)≤1+1/(m:ℚ) by positivity).trans (bounds m me).1)
    · have eq : R=L := erase_eq_of_notMem contained
      rw [eq] at rest
      exact rest.trans (le_mul_of_one_le_left (by positivity) ((le_add_of_nonneg_right (by positivity : (0:ℚ)≤1/(m:ℚ))).trans (bounds m me).1))
  have yq : (64:ℚ)≤2^u := by exact_mod_cast natural
  have vv : (64:ℚ)≤2^v := by exact_mod_cast (Nat.pow_le_pow_right (by decide : 0<2) hv : 64≤2^v)
  have dpos : (0:ℚ)<D := by exact_mod_cast dp
  have mq : (m:ℚ)+1=2*(2:ℚ)^u := by exact_mod_cast den
  have value : beta m=8*(2:ℚ)^u/(8*(2:ℚ)^u-5) := by dsimp [beta]; rw [if_pos rfl]; congr 1 <;> linarith
  rw [value] at cap2
  have sc : ((2:ℚ)^u+1)*D=2^u*2^v+1 := by exact_mod_cast src
  have clear : (2:ℚ)^v*(125*(8*2^u-5)) ≤ D*(8*(125*2^u+42)) := by
    field_simp [dpos,show (0:ℚ)<8*(2:ℚ)^u-5 by linarith] at cap2
    nlinarith only [cap2]
  have derived := mul_le_mul_of_nonneg_right clear (show (0:ℚ)≤2^u+1 by positivity)
  have sc' := congrArg (fun z : ℚ => z*(8*(125*(2:ℚ)^u+42))) sc
  have low := mul_nonneg (sub_nonneg.mpr vv) (show (0:ℚ)≤39*(2:ℚ)^u-625 by linarith)
  nlinarith only [derived,sc',low,yq]

theorem nested_blocked {u v A B D : ℕ} {P W : Finset ℕ} (sub : W⊆P) (posA : 0<A)
    (hu : 6≤u) (hv : 6≤v) (h10 : u%10=6) (pr : ∀ p∈P,p.Prime ∧ p≠2)
    (src : (2^u+1)*D=2^u*2^v+1)
    (hi : (2^u*2^v+1)*A*(∏p∈P,(p+1))=(2^u*2^v)*B*(∏p∈P,p))
    (lo : (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) : False :=
  blocked_neutral hu hv h10 (fun p hp => pr p (mem_sdiff.mp hp).1) src (difference sub posA src hi lo)

end NeutralQuotient

/- Classify the residual indices from exact descent and neutral components. -/
namespace EighthClassification
open Finset

private theorem power_mod_ten {s : ℕ} (pos : 0 < s) (four : 4 ∣ s) : 2^s % 10 = 6 := by
  obtain ⟨k, rfl⟩ := four
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by intro eq; simp [eq] at pos)
  clear pos
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 4 * (k+1+1) = 4*(k+1)+4 by omega, pow_add, Nat.mul_mod, ih]
    decide

/-- Any proper lower exponent with an odd coindex forces a prime successor
and even parity, while its residue excludes the first blocked neutral leaf. -/
theorem lower_restrictions {a u t A B : ℕ} {V : Finset ℕ}
    (pos : 0 < A) (hu : 14 ≤ u) (less : u<a) (shape : a=u*t) (ot : Odd t)
    (pr : ∀ p∈V, p.Prime ∧ p≠2)
    (bal : (2^a+1)*A*(∏ p∈V,(p+1))=2^a*B*(∏ p∈V,p))
    (lower : ∃ W⊆V, (2^u+1)*A*(∏ p∈W,(p+1))=2^u*B*(∏ p∈W,p)) :
    (u+1).Prime ∧ Even u ∧ u%10≠6 := by
  let v := a-u
  have many : 2 ≤ t := by
    by_contra! bad
    interval_cases t <;> simp_all
  have double : u*2 ≤ a := shape ▸ Nat.mul_le_mul_left u many
  have hv : 6≤v := by dsimp [v]; omega
  have uv : a=u+v := by dsimp [v]; omega
  have powa : 2^a=2^u*2^v := by rw [←pow_add, ←uv]
  have divides : 2^u+1 ∣ 2^a+1 := by
    rw [shape,pow_mul]
    simpa only [one_pow] using ot.nat_add_dvd_pow_add_pow (2^u) 1
  obtain ⟨D,hD⟩ := divides
  obtain ⟨W,sub,lo⟩ := lower
  rw [powa] at hD bal
  have f := NeutralQuotient.nested_forces_mersenne sub pos (by omega : 4≤u) (by omega : 3≤v)
    pr hD.symm bal lo
  exact ⟨f.2.2.1, f.2.2.2, fun rem => NeutralQuotient.nested_blocked sub pos
    (by omega) hv rem pr hD.symm bal lo⟩

/-- Elimination of every mixed even exponent uses only the prime successor
at its dyadic divisor, a standard Fermat factorization and the blocked residue. -/
theorem mixed_impossible {a s t A B : ℕ} {V : Finset ℕ} (hs : 20 ≤ s)
    (ot : Odd t) (many : 1<t) (shape : a=2^s*t) (pos : 0<A)
    (pr : ∀p∈V,p.Prime ∧ p≠2)
    (bal : (2^a+1)*A*(∏p∈V,(p+1))=2^a*B*(∏p∈V,p))
    (lower : ∀ u t : ℕ, 14≤u → u<a → a=u*t → Odd t →
      ∃ W⊆V, (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) : False := by
  have hu : 16 ≤ 2^s := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 4 ≤ s)
  have double : 2^s*2 ≤ a := shape ▸ Nat.mul_le_mul_left (2^s) many
  have lim : 2^s<a := by omega
  obtain ⟨fp,_,avoid⟩ := lower_restrictions pos (by omega : 14≤2^s) lim shape ot pr
    bal (lower (2^s) t (by omega) lim shape ot)
  obtain ⟨h,sh⟩ := Nat.pow_of_pow_add_prime (by decide : 1<2) (by omega : s≠0) fp
  have hh : 2 ≤ h := by
    by_contra! small
    have cap : 2^h ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  exact avoid (power_mod_ten (by omega) (sh ▸ (pow_dvd_pow 2 hh : 2^2 ∣ 2^h)))

theorem even_pure {a A B : ℕ} {V : Finset ℕ} (apos : 0 < a) (deep : 1048576 ∣ a) (pos : 0 < A)
    (pr : ∀p∈V,p.Prime ∧ p≠2)
    (bal : (2^a+1)*A*(∏p∈V,(p+1))=2^a*B*(∏p∈V,p))
    (lower : ∀ u t : ℕ, 14≤u → u<a → a=u*t → Odd t →
      ∃ W⊆V, (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) :
    ∃ s : ℕ, 20 ≤ s ∧ a = 2^s := by
  obtain ⟨s,t,ot,shape⟩ := Nat.exists_eq_two_pow_mul_odd apos.ne'
  have hs : 20 ≤ s := by
    by_contra! small
    have next : 2^(s+1) ∣ a := (pow_dvd_pow (2:ℕ) (by omega : s+1 ≤ 20)).trans deep
    rw [pow_succ,shape] at next
    have even : 2 ∣ t := Nat.dvd_of_mul_dvd_mul_left (Nat.two_pow_pos s) next
    obtain ⟨i,hi⟩ := ot
    omega
  by_cases one : t=1
  · exact ⟨s,hs,by simpa only [one,mul_one] using shape⟩
  · have many : 1<t := by obtain ⟨i,hi⟩ := ot; omega
    exact (mixed_impossible hs ot many shape pos pr bal lower).elim

/-- A composite odd exponent either has a lower odd index at least fourteen,
or both of its nontrivial factors fit in a six-by-six table. -/
theorem odd_prime {a A B : ℕ} {V : Finset ℕ} (floor : 16 ≤ a) (oa : Odd a)
    (sieve : ∀ d ∈ ({9,11,13,15,21,25,35} : Finset ℕ), a % (2*d) ≠ d)
    (seed : ¬43 ∣ 2^a+1) (pos : 0 < A) (pr : ∀p∈V,p.Prime ∧ p≠2)
    (bal : (2^a+1)*A*(∏p∈V,(p+1))=2^a*B*(∏p∈V,p))
    (lower : ∀ u t : ℕ, 14≤u → u<a → a=u*t → Odd t →
      ∃ W⊆V, (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p)) : a.Prime := by
  have small (u t : ℕ) (shape : a=u*t) (up : u<a) (ot : Odd t) (ou : Odd u) : u<14 := by
    by_contra! large
    have f := lower_restrictions pos large up shape ot pr bal (lower u t large up shape ot)
    obtain ⟨x,hx⟩ := f.2.1
    obtain ⟨y,hy⟩ := ou
    omega
  apply Nat.prime_def_lt'.2
  refine ⟨by omega, ?_⟩
  rintro u hu less ⟨t, shape⟩
  have ot : Odd u ∧ Odd t := by simpa only [shape, Nat.odd_mul] using oa
  have ht : 2 ≤ t := by
    by_contra! small
    interval_cases t <;> simp_all
  have double : t*2 ≤ a := by rw [shape,mul_comm u t]; exact Nat.mul_le_mul_left t hu
  have tl : t<a := by omega
  have ub := small u t shape less ot.2 ot.1
  have tb := small t u (shape.trans (Nat.mul_comm _ _)) tl ot.1 ot.2
  have finite : ∀ i j : Fin 14, 2 ≤ i.val → 2 ≤ j.val → i.val%2=1 → j.val%2=1 →
      let n := i.val*j.val
      16 ≤ n → n%18≠9 → n%22≠11 → n%26≠13 → n%30≠15 →
      n%42≠21 → n%50≠25 → n%70≠35 → n=49 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  have sq := finite ⟨u,ub⟩ ⟨t,tb⟩ hu ht (Nat.odd_iff.mp ot.1) (Nat.odd_iff.mp ot.2)
  change 16 ≤ u*t → _ at sq
  rw [← shape] at sq
  have eq := sq floor (sieve 9 (by decide)) (sieve 11 (by decide)) (sieve 13 (by decide))
    (sieve 15 (by decide)) (sieve 21 (by decide)) (sieve 25 (by decide)) (sieve 35 (by decide))
  exact seed (eq ▸ (by decide : 43 ∣ 2^49+1))

/-- A raw balance and its exact proper-coindex subbalances classify all H4
indices using only seven inherited residue tests and the binary seed exclusion. -/
theorem raw_classification {a q : ℕ} {V : Finset ℕ} (floor : 16 ≤ a) (size : 1031 ≤ q)
    (phase : Odd a ∨ 1048576 ∣ a)
    (sieve : ∀ d ∈ ({9,11,13,15,21,25,35} : Finset ℕ), a % (2*d) ≠ d)
    (seed : ¬43 ∣ 2^a+1) (pr : ∀p∈V,p.Prime ∧ p≠2)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1)) = 2^(a+1)*(3^8*q)*(∏p∈V,p))
    (sub : ∀ u t : ℕ, 14≤u → u<a → a=u*t → Odd t → ∃W⊆V,
      (2^u+1)*2^19*((q+1)/43)*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)) :
    a.Prime ∨ ∃ s : ℕ, 20 ≤ s ∧ a = 2^s := by
  let A := 2^19*((q+1)/43)
  let B := 2*(3^8*q)
  have pos : 0 < A := by
    have h : 0 < (q+1)/43 := Nat.div_pos (by omega) (by decide)
    dsimp [A]
    positivity
  have normalize (u : ℕ) (W : Finset ℕ)
      (eq : (2^u+1)*2^19*((q+1)/43)*(∏p∈W,(p+1))=2^(u+1)*(3^8*q)*(∏p∈W,p)) :
      (2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p) := by
    rw [pow_succ (2:ℕ) u] at eq
    dsimp [A,B]
    convert eq using 1 <;> ring
  have lower (u t : ℕ) (hu : 14≤u) (less : u<a) (shape : a=u*t) (ot : Odd t) :
      ∃W⊆V,(2^u+1)*A*(∏p∈W,(p+1))=2^u*B*(∏p∈W,p) := by
    obtain ⟨W,sw,eq⟩ := sub u t hu less shape ot
    exact ⟨W,sw,normalize u W eq⟩
  rcases phase with odd | deep
  · exact Or.inl (odd_prime floor odd sieve seed pos pr (normalize a V bal) lower)
  · exact Or.inr (even_pure (by omega) deep pos pr (normalize a V bal) lower)

end EighthClassification

/- A weighted Graham forest in which every vertex can pay for its own valuation. -/
namespace EighthForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1

/-- Each selected edge uses a different child's excess weight. -/
theorem discounted_path (P : Finset ℕ) (g : ℕ → ℕ) (b w : ℕ → ℚ)
    (pos : ∀ p ∈ P, 0 < w p) (capacity : ∀ p ∈ P, w p ≤ b p)
    (unique : ∀ p ∈ P, ∀ t ∈ P, g p ∈ P → g p = g t → p = t)
    (step : ∀ p ∈ P, g p ∈ P → w (g p)*b p ≤ b (g p)) :
    (∏ p ∈ P, w p) ≤ ∏ p ∈ P.filter (fun p => g p ∉ P), b p := by
  classical
  let I := P.filter (fun p => g p ∈ P)
  let L := P.filter (fun p => g p ∉ P)
  let h (p : ℕ) := b p / w p
  have hone (p : ℕ) (hp : p ∈ P) : 1 ≤ h p := (one_le_div (pos p hp)).mpr (capacity p hp)
  have sI : I ⊆ P := filter_subset .. 
  have gi (p : ℕ) (hp : p ∈ I) : g p ∈ P := (mem_filter.mp hp).2
  have subs : I.image g ⊆ P := by
    intro u hu
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact gi p hp
  have inj : Set.InjOn g (I : Set ℕ) := fun p hp t ht e => unique p (sI hp) t (sI ht) (gi p hp) e
  have wpos : 0 < ∏ p ∈ P, w p := prod_pos pos
  have comp : (∏ p ∈ I, b p) ≤ ∏ p ∈ P, h p := by
    calc
      _ ≤ ∏ p ∈ I, h (g p) := by
        apply prod_le_prod (fun p hp => (pos p (sI hp)).le.trans (capacity p (sI hp)))
        intro p hp
        exact (le_div_iff₀ (pos _ (gi p hp))).mpr (by simpa only [mul_comm] using step p (sI hp) (gi p hp))
      _ = ∏ p ∈ I.image g, h p := (prod_image inj).symm
      _ ≤ _ := prod_le_prod_of_subset_of_one_le subs
        (fun i hi => le_trans (by norm_num) (hone i (subs hi))) (fun i hi _ => hone i hi)
  rw [show (∏ p ∈ P, h p) = (∏ p ∈ P, b p)/(∏ p ∈ P, w p) from prod_div_distrib b w] at comp
  have split : (∏ p ∈ P, b p) = (∏ p ∈ I, b p)*(∏ p ∈ L, b p) :=
    (prod_filter_mul_prod_filter_not P (fun p => g p ∈ P) b).symm
  rw [split] at comp
  have pi : 0 < ∏ p ∈ I, b p := prod_pos fun p hp => (pos p (sI hp)).trans_le (capacity p (sI hp))
  exact le_of_mul_le_mul_left ((le_div_iff₀ wpos).mp comp) pi

/-- The least ordinary child turns the squarefree unitary balance into a costed forest. -/
theorem discounted_master {a K K' : ℕ} {N P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (hK : ∀ c : ℕ, c.Prime → c ∣ K → c ∈ N)
    (balance : (2^a+1)*K'*(∏ p ∈ P,(p+1)) = 2^(a+1)*K*(∏ p ∈ P,p))
    (w b : ℕ → ℚ) (pos : ∀ p ∈ P, 0 < w p) (capacity : ∀ p ∈ P, w p ≤ b p)
    (step : ∀ p ∈ P, ∀ c ∈ P, c ∣ p+1 →
      (∀ r : ℕ, r.Prime → r ≠ 2 → r ∉ N → r ∣ p+1 → c ≤ r) → w c*b p ≤ b c) :
    ∃ L ⊆ P, (∀ p ∈ L, ∀ r, r.Prime → r ≠ 2 → r ∣ p+1 → r ∈ N) ∧
      (∏ p ∈ P, w p) ≤ ∏ p ∈ L, b p := by
  classical
  obtain ⟨inside, _, uniq, _, _, _, _, _⟩ := facts hP hK balance
  obtain ⟨g,hg⟩ := exists_child N
  have gone (p : ℕ) (hit : g p ∈ P) : g p ≠ 1 := (hP _ hit).1.ne_one
  refine ⟨P.filter (fun p => g p ∉ P),filter_subset ..,?_,discounted_path P g b w pos capacity ?_ ?_⟩
  · intro p hp
    obtain ⟨hm,missing⟩ := mem_filter.mp hp
    by_cases he : g p = 1
    · exact (hg p).2.1 he
    · have c := (hg p).2.2.1 he
      exact (missing (inside _ c.1 c.2.1 c.2.2 p hm (hg p).1)).elim
  · intro p hp t ht hit he
    have c := (hg p).2.2.1 (gone p hit)
    exact uniq _ c.1 c.2.1 c.2.2 p hp t ht (hg p).1 (he ▸ (hg t).1)
  · intro p hp hit
    exact step p hp (g p) hit (hg p).1 (hg p).2.2.2

end EighthForest

namespace EighthForest
open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (B_anti B_step one_add_le_B step_ge two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (mersenne_bound zleaf_form)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 20000000 in
theorem joint {a supplier : ℕ} {R : Finset ℕ} (ha : 16 ≤ a)
    (hqs : supplier = 1031 ∨ 2063 ≤ supplier) (h43 : 43 ∣ supplier+1)
    (primes : ∀ p ∈ R, p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17} : Finset ℕ))
    (unique : ∀ p ∈ R, 43 ∣ p+1 → p = supplier)
    (balance : (2^a+1)*2^19*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^8*43)*(∏ p ∈ R, p))
    (budget : (∑ p ∈ R, (p+1).factorization 3) ≤ 8) :
    23 ∈ R ∨ 31 ∈ R ∨ (53 ∈ R ∧ 71 ∈ R) := by
  classical
  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/(p-1)
  let shift (p : ℕ) : ℚ := 1+1/(p:ℚ)
  let weight (p : ℕ) : ℚ :=
    if p = 47 then 102283156/100000000 else
    if p = 53 then 102619792/100000000 else
    if p = 71 then 101776557/100000000 else
    if p = 107 then 100955169/100000000 else
    if p = 127 then 100804725/100000000 else
    if p = 191 then 100535050/100000000 else
    if p = 211 then 100718047/100000000 else
    if p = 281 then 100447456/100000000 else
    if p = 283 then 100361959/100000000 else
    if p = 383 then 100392419/100000000 else
    if p = 421 then 100242729/100000000 else
    if p = 751 then 100150307/100000000 else
    if p = 1123 then 100090995/100000000 else
    if p = 6007 then 100017012/100000000 else ratio p
  let special : Finset ℕ := {47,53,71,107,127,191,211,281,283,383,421,751,1123,6007}
  let rate : ℚ := 10031/10000
  let cost (p : ℕ) := (p+1).factorization 3
  let net (p : ℕ) := weight p / rate^(cost p)
  let pay (p : ℕ) := shift p / rate^(cost p)
  let cheap (p : ℕ) : ℕ := if 27 ∣ p+1 then 3 else if 9 ∣ p+1 then 2 else if 3 ∣ p+1 then 1 else 0
  let bonus (p : ℕ) : ℚ :=
    if p=47 then 101968/100000 else if p=53 ∨ p=71 then 101672/100000 else
    if p=107 then 100023/100000 else if p=191 then 100225/100000 else
    if p=383 then 100083/100000 else 1
  let totalBonus : ℚ := (101968/100000)*(101672/100000)*(100023/100000)*(100225/100000)*(100083/100000)
  have rate_ge : 1 ≤ rate := by norm_num [rate]
  have rtpos : 0 < rate := by norm_num [rate]
  have ratepow (j : ℕ) : 1 ≤ rate^j := one_le_pow₀ rate_ge
  have cheap_le (p : ℕ) : cheap p ≤ cost p := by
    unfold cheap cost
    split_ifs with h27 h9 h3
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h27
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp h9
    · exact (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (by simpa)
    · omega
  have hprime (p : ℕ) (hp : p ∈ R) : p.Prime ∧ p ≠ 2 := ⟨(primes p hp).1,(primes p hp).2.1⟩
  have generic {c : ℕ} (hc : c ∉ special) : weight c = ratio c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨h47,h53,h71,h107,h127,h191,h211,h281,h283,h383,h421,h751,h1123,h6007⟩ := hc
    simp [weight, h47, h53, h71, h107, h127, h191, h211, h281, h283, h383, h421, h751, h1123, h6007]
  have wb {p : ℕ} (hp : p.Prime) : shift p ≤ weight p ∧ weight p ≤ ratio p := by
    by_cases hc : p ∈ special
    · simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals norm_num [weight, ratio, shift]
    · rw [generic hc]
      exact ⟨one_add_le_B hp.two_le, le_rfl⟩
  have wpos {p : ℕ} (hp : p.Prime) : 0 < weight p := lt_of_lt_of_le (by dsimp [shift]; positivity) (wb hp).1
  have netpos {p : ℕ} (hp : p.Prime) : 0 < net p := div_pos (wpos hp) (pow_pos rtpos _)
  have net_le {p : ℕ} (hp : p.Prime) : net p ≤ weight p := div_le_self (wpos hp).le (ratepow _)
  have cut {c : ℕ} (hc : c ∈ special) : 2 ≤ 96*c ∧ shift c * ratio (96*c) ≤ weight c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals norm_num [weight, shift, ratio]
  let divisors : Finset ℕ := {5,7,11,13,17,19,23,29,31,37,41}
  let factors : Finset ℕ := {2,3,5,7,11,13,17,19,29,31,41,67,359}
  have div_info : ∀ r ∈ divisors, r.Prime ∧ r ≠ 2 ∧ r ≠ 3 ∧ r ≠ 43 ∧ r < 47 := by
    dsimp [divisors]; decide +kernel
  have fac_info : ∀ r ∈ factors, 1 < r := by dsimp [factors]; decide +kernel
  have lower_c : ∀ c ∈ special, 47 ≤ c := by dsimp [special]; decide +kernel
  have near {c : ℕ} (hc : c ∈ special) : ∀ i : Fin 97, let p := c*i.val-1
      (∀ r ∈ divisors, ¬ r ∣ i.val) → (∀ r ∈ factors, r < p → ¬ r ∣ p) →
      shift c * (weight p / rate^(cheap p)) ≤ weight c := by
    simp only [special, Finset.mem_insert, Finset.mem_singleton] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals dsimp [divisors,factors,weight,cheap,shift,rate,ratio]; decide +kernel
  obtain ⟨L, sub, leaf, mass⟩ := discounted_master (N := {3,43}) hprime (fun p hp hd => by
    rcases hp.dvd_mul.mp hd with h3 | h43
    · have hv := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp (hp.dvd_of_dvd_pow h3)
      simp [hv]
    · have hv := (Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 43)).mp h43
      simp [hv]) balance pay net
    (fun p _ => div_pos (by dsimp [shift]; positivity) (pow_pos rtpos _))
    (fun p hp => div_le_div_of_nonneg_right (wb (hprime p hp).1).1 (pow_pos rtpos _).le) (by
      intro p hp c hc hd least
      have pp := (hprime p hp).1
      have cp := (hprime c hc).1
      have raw : shift c * net p ≤ weight c := by
        by_cases sc : c ∈ special
        · obtain ⟨h2,bnd⟩ := cut sc
          by_cases high : 96*c ≤ p
          · exact step_ge h2 high ((net_le pp).trans (wb pp).2) bnd
          obtain ⟨i,hi⟩ := hd
          have si : i < 97 := by
            by_contra! large
            have := Nat.mul_le_mul_left c large
            have := cp.pos
            omega
          have eq : c*i-1 = p := by omega
          have bv := near sc ⟨i,si⟩
          dsimp only at bv
          rw [eq] at bv
          have exactB := bv (fun r hr dv => by
            obtain ⟨pr,h2,h3,h43,lt⟩ := div_info r hr
            have := least r pr h2 (by simp [h3,h43]) (hi ▸ dvd_mul_of_dvd_right dv c)
            have := lower_c c sc
            omega) (fun r hr lt dv => by
              rcases (Nat.dvd_prime pp).mp dv with e | e
              · have := fac_info r hr
                omega
              · omega)
          exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (wpos pp).le (pow_pos rtpos _)
            (pow_le_pow_right₀ rate_ge (cheap_le p))) (by dsimp [shift]; positivity)).trans exactB
        · rw [generic sc]
          exact (mul_le_mul_of_nonneg_left ((net_le pp).trans (wb pp).2) (by dsimp [shift]; positivity)).trans
            (B_step cp.two_le (two_mul_le cp (hprime c hc).2 pp (hprime p hp).2 hd))
      calc pay c * net p = (shift c * net p) / rate^(cost c) := by dsimp [pay]; ring
           _ ≤ net c := div_le_div_of_nonneg_right raw (pow_pos rtpos _).le)
  by_cases k23 : 23 ∈ R
  · exact Or.inl k23
  by_cases k31 : 31 ∈ R
  · exact Or.inr (Or.inl k31)
  apply Or.inr ∘ Or.inr
  by_contra! missing
  have only : 53 ∉ R ∨ 71 ∉ R := by by_cases h : 53 ∈ R <;> tauto
  have small_leaf : ∀ k : Fin 10, ∀ j : Fin 7, 0 < k.val → 0 < j.val →
      let p := 2^k.val*3^j.val-1
      p < 651 → p.Prime → p ∉ ({5,11,17,23} : Finset ℕ) → weight p / rate^j.val ≤ bonus p := by
    dsimp [weight, rate, ratio, bonus]
    decide +kernel
  have bonus_one (p : ℕ) : 1 ≤ bonus p := by dsimp [bonus]; split_ifs <;> norm_num
  have smooth {p k j : ℕ} (hp : p ∈ R) (hk : 1 ≤ k) (hj : 1 ≤ j) (eq : p+1=2^k*3^j) :
      net p ≤ bonus p := by
    have pp := (hprime p hp).1
    have jle : j ≤ cost p :=
      (Nat.prime_three.pow_dvd_iff_le_factorization (by omega)).mp (eq ▸ dvd_mul_left _ _)
    apply (div_le_div_of_nonneg_left (wpos pp).le (pow_pos rtpos _) (pow_le_pow_right₀ rate_ge jle)).trans
    by_cases low : p < 651
    · have k' : k < 10 := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 2) h
        have := Nat.le_mul_of_pos_right (2^k) (by positivity : 0 < 3^j)
        omega
      have j' : j < 7 := by
        by_contra! h
        have := Nat.pow_le_pow_right (by decide : 0 < 3) h
        have := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^k)
        omega
      have avoid := (primes p hp).2.2
      have ban : p ∉ ({5,11,17,23} : Finset ℕ) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at avoid ⊢
        exact ⟨avoid.2.1,avoid.2.2.2.1,avoid.2.2.2.2,fun e => k23 (e ▸ hp)⟩
      have h := small_leaf ⟨k,k'⟩ ⟨j,j'⟩ hk hj
      simpa only [←eq, Nat.add_sub_cancel] using h
        (by simpa only [←eq, Nat.add_sub_cancel] using low)
        (by simpa only [←eq, Nat.add_sub_cancel] using pp)
        (by simpa only [←eq, Nat.add_sub_cancel] using ban)
    · apply (show weight p / rate^j ≤ 1 from (div_le_one (pow_pos rtpos _)).mpr ?_).trans (bonus_one p)
      have bound := (wb pp).2.trans ((B_anti (by decide : 2 ≤ 651) (by omega : 651 ≤ p)).trans (by norm_num [rate] : ((651:ℚ)+1)/(651-1) ≤ rate))
      exact bound.trans (by simpa only [pow_one] using pow_le_pow_right₀ rate_ge hj)
  have bonuses (S : Finset ℕ) (ss : S ⊆ R) : (∏ p ∈ S, bonus p) ≤ totalBonus := by
    let T : Finset ℕ := {47,53,71,107,191,383}
    have keep : (∏ q ∈ S ∩ T, bonus q) = ∏ q ∈ S, bonus q := by
      refine Finset.prod_subset Finset.inter_subset_left ?_
      intro q hS hnot
      have outside : q ∉ T := fun h => hnot (Finset.mem_inter.mpr ⟨hS,h⟩)
      simp only [T, Finset.mem_insert, Finset.mem_singleton, not_or] at outside
      obtain ⟨a,b,c,d,e,f⟩ := outside
      simp [bonus,a,b,c,d,e,f]
    rw [← keep]
    have cmp (x : ℕ) (hx : x ∉ R) : (∏ p ∈ S ∩ T, bonus p) ≤ ∏ p ∈ T.erase x, bonus p :=
      Finset.prod_le_prod_of_subset_of_one_le (fun z h => Finset.mem_erase.mpr
        ⟨fun eq => hx (eq ▸ ss (Finset.mem_inter.mp h).1),(Finset.mem_inter.mp h).2⟩)
        (fun z _ => le_trans (by norm_num) (bonus_one z)) (fun z _ _ => bonus_one z)
    rcases only with h | h
    · apply (cmp 53 h).trans
      rw [show T.erase 53 = ({47,71,107,191,383}:Finset ℕ) from by decide +kernel]
      norm_num [totalBonus, bonus, Finset.prod_insert]
    · apply (cmp 71 h).trans
      rw [show T.erase 71 = ({47,53,107,191,383}:Finset ℕ) from by decide +kernel]
      norm_num [totalBonus, bonus, Finset.prod_insert]
  let W := L.erase supplier
  have wsub : W ⊆ L := Finset.erase_subset _ _
  have wleaf (p : ℕ) (hp : p ∈ W) (r : ℕ) (hr : r.Prime) (h2 : r ≠ 2) (hd : r ∣ p+1) :
      r ∈ ({3} : Finset ℕ) := by
    have hrs := leaf p (wsub hp) r hr h2 hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hrs ⊢
    rcases hrs with h | rfl
    · exact h
    · exact ((Finset.mem_erase.mp hp).1 (unique p (sub (wsub hp)) hd)).elim
  let M := W.filter (fun p => ∃ j : ℕ, p+1 = 2^j)
  let U := W.filter (fun p => ¬∃ j : ℕ, p+1 = 2^j)
  have ms : M ⊆ R := (Finset.filter_subset ..).trans (wsub.trans sub)
  have us : U ⊆ R := (Finset.filter_subset ..).trans (wsub.trans sub)
  let mw (p : ℕ) : ℚ := if p ∈ ({3,7,31} : Finset ℕ) then 1 else weight p
  have mval {p : ℕ} (hp : p ∈ M) : mw p = weight p := by
    have hr := ms hp
    have exc := (primes p hr).2.2
    have hn31 : p ≠ 31 := fun e => k31 (e ▸ hr)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at exc
    simp [mw, exc.1, exc.2.2.1, hn31]
  have mers : (∏ p ∈ M, net p) ≤ (100804725/100000000)*(2048/2047) := by
    have b := mersenne_bound mw M
      (fun p hp => (hprime p (ms hp)).1) (fun p hp => (Finset.mem_filter.mp hp).2)
      (fun p hp => by rw [mval hp]; exact ⟨wpos (hprime p (ms hp)).1,(wb (hprime p (ms hp)).1).2⟩)
      (by norm_num [mw, weight, ratio])
    apply (Finset.prod_le_prod (fun p hp => (netpos (hprime p (ms hp)).1).le)
      (fun p hp => (net_le (hprime p (ms hp)).1).trans_eq (mval hp).symm)).trans
    norm_num [mw, weight, ratio] at b ⊢
    exact b
  have oddleaves : (∏ p ∈ U, net p) ≤ totalBonus := by
    apply (Finset.prod_le_prod (fun p hp => (netpos (hprime p (us hp)).1).le) ?_).trans (bonuses U us)
    intro p hp
    obtain ⟨hm,notPower⟩ := Finset.mem_filter.mp hp
    obtain ⟨k,j,hk,hj,eq⟩ := zleaf_form Nat.prime_three (by decide)
      (hprime p (us hp)).1 (hprime p (us hp)).2 (wleaf p hm) notPower
    exact smooth (us hp) hk hj eq
  have supplier_weight (hs : supplier ∈ R) : net supplier ≤ (3182/3180 : ℚ) := by
    have pp := (hprime supplier hs).1
    by_cases big : 3181 ≤ supplier
    · exact ((net_le pp).trans (wb pp).2).trans ((B_anti (by decide : 2 ≤ 3181) big).trans_eq (by norm_num))
    have dv3 : 3 ∣ supplier+1 := by
      rcases hqs with h | h
      · rw [h]; decide
      obtain ⟨k,hk⟩ := h43
      have klt : k < 75 := by omega
      have eq : 43*k-1 = supplier := by omega
      have check : ∀ i : Fin 75, let p := 43*i.val-1
          2063 ≤ p → p < 3181 → p.Prime → 3 ∣ p+1 := by decide +kernel
      simpa only [eq] using check ⟨k,klt⟩ (by simpa only [eq] using h)
        (by simpa only [eq] using (Nat.lt_of_not_ge big)) (by simpa only [eq] using pp)
    have one : 1 ≤ cost supplier := Nat.prime_three.factorization_pos_of_dvd (by omega) dv3
    have mul := (div_le_div_of_nonneg_left (wpos pp).le (pow_pos rtpos 1)
      (pow_le_pow_right₀ rate_ge one))
    apply mul.trans
    rw [pow_one]
    apply (div_le_div_of_nonneg_right ((wb pp).2.trans (B_anti (by decide : 2 ≤ 1031) (show 1031 ≤ supplier by omega))) rtpos.le).trans
    norm_num [rate]
  have wpW : 0 ≤ ∏ p ∈ W, net p := Finset.prod_nonneg fun p hp => (netpos (hprime p (sub (wsub hp))).1).le
  have qcap : (∏ p ∈ L, net p) ≤ (3182/3180:ℚ)*(∏ p ∈ W, net p) := by
    by_cases hs : supplier ∈ L
    · rw [← Finset.mul_prod_erase L net hs]
      exact mul_le_mul_of_nonneg_right (supplier_weight (sub hs)) wpW
    · have heq : W = L := Finset.erase_eq_of_notMem hs
      rw [← heq]
      exact le_mul_of_one_le_left wpW (by norm_num)
  rw [← Finset.prod_filter_mul_prod_filter_not W (fun p => ∃ j : ℕ, p+1 = 2^j) net] at qcap
  have wbound := mul_le_mul mers oddleaves
    (Finset.prod_nonneg (fun p hp => (netpos (hprime p (us hp)).1).le)) (by norm_num)
  have all := mass.trans (qcap.trans (mul_le_mul_of_nonneg_left wbound (by norm_num)))
  change (∏ p ∈ R, shift p / rate^(cost p)) ≤ _ at all
  rw [Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum] at all
  have gain := ((div_le_iff₀ (pow_pos rtpos _)).mp all).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ rate_ge budget) (by norm_num [totalBonus]))
  have den : (∏ p ∈ R,(p:ℚ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp => by
    exact_mod_cast (hprime p hp).1.ne_zero
  have ratio_id : (∏ p ∈ R,shift p) = (∏ p ∈ R,((p:ℚ)+1))/(∏ p ∈ R,(p:ℚ)) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have nz : (p:ℚ) ≠ 0 := by exact_mod_cast (hprime p hp).1.ne_zero
    dsimp [shift]
    field_simp
  have eq := congrArg (Nat.cast : ℕ → ℚ) balance
  push_cast at eq
  have identity : (2^a+1:ℚ)*2^19*(∏ p ∈ R,shift p) = 2^(a+1)*(3^8*43) := by
    rw [ratio_id,←mul_div_assoc]
    apply (div_eq_iff den).mpr
    norm_num at eq ⊢
    exact eq
  have A : (2:ℚ)^16 ≤ 2^a := pow_le_pow_right₀ (by norm_num) ha
  have impossible := mul_le_mul_of_nonneg_left gain (by positivity : (0:ℚ) ≤ (2^a+1)*2^19)
  rw [identity, pow_succ] at impossible
  norm_num [totalBonus, rate] at impossible A
  linarith
/-- Applies the forest certificate directly to the variable-supplier equation. -/
theorem joint_from_balance {a q : ℕ} {V : Finset ℕ} (prime : q.Prime)
    (size : q = 1031 ∨ 2063 ≤ q) (divides : 43 ∣ q+1) (floor : 16 ≤ a)
    (pr : ∀ p ∈ V, p.Prime ∧ p ∉ ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p ≠ q)
    (eqn : (2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V, (p+1)) = 2^(a+1)*(3^8*q)*(∏ p ∈ V, p))
    (clean : ∀ p ∈ V, ¬ 11 ∣ p+1 ∧ ¬ 43 ∣ p+1) :
    23 ∈ V ∨ 31 ∈ V ∨ (53 ∈ V ∧ 71 ∈ V) := by
  classical
  let R := insert q V
  have low : 1031 ≤ q := by omega
  have fresh : q ∉ V := fun h => (pr q h).2.2 rfl
  have good (p : ℕ) (hp : p ∈ R) :
      p.Prime ∧ p ≠ 2 ∧ p ∉ ({3,5,7,11,17} : Finset ℕ) := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · refine ⟨prime, by omega, ?_⟩
      simp only [mem_insert, mem_singleton, not_or]
      omega
    · have b := (pr p h).2.1
      simp only [mem_insert, mem_singleton, not_or] at b ⊢
      exact ⟨(pr p h).1,b.1,b.2.1,b.2.2.1,b.2.2.2.1,b.2.2.2.2.1,b.2.2.2.2.2.2.1⟩
  have bal : (2^a+1)*2^19*(∏ p ∈ R, (p+1)) = 2^(a+1)*(3^8*43)*(∏ p ∈ R, p) := by
    simp only [R, Finset.prod_insert fresh]
    have hdiv := Nat.div_mul_cancel divides
    calc
      _ = ((2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V, (p+1)))*43 := by nth_rw 1 [← hdiv]; ring
      _ = _ := by rw [eqn]; ring
  have budget : (∑ p ∈ R, (p+1).factorization 3) ≤ 8 := by
    have dn : (∏ p ∈ R,(p+1)) ∣ 2^(a+1)*(3^8*43)*∏ p ∈ R,p := bal ▸ dvd_mul_left _ _
    have pn (p : ℕ) (hp : p ∈ R) := (good p hp).1.ne_zero
    have nonzero : (∏ p ∈ R, p) ≠ 0 := Finset.prod_ne_zero_iff.mpr pn
    have posadd (p : ℕ) (_ : p ∈ R) : p+1 ≠ 0 := by omega
    have v := (Nat.factorization_le_iff_dvd (Finset.prod_ne_zero_iff.mpr posadd) (by positivity)).mpr dn 3
    have zero (p : ℕ) (hp : p ∈ R) : p.factorization 3 = 0 :=
      Nat.factorization_eq_zero_of_not_dvd (fun h => (good p hp).2.2 (by
        have e := (Nat.prime_dvd_prime_iff_eq Nat.prime_three (good p hp).1).mp h
        simp [← e]))
    have two : (2^(a+1)).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd
      (fun h => (by decide : ¬ 3 ∣ 2) (Nat.prime_three.dvd_of_dvd_pow h))
    have kz : (43:ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    rw [Nat.factorization_prod_apply posadd, Nat.factorization_mul (by positivity) nonzero,
      Nat.factorization_mul (by positivity) (by positivity), Nat.factorization_mul (by decide) (by decide),
      Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_prod_apply pn,
      Nat.factorization_pow_self Nat.prime_three, two, kz, Finset.sum_eq_zero zero] at v
    simpa using v
  have choice := joint floor size divides good (fun p hp h => by
    rcases Finset.mem_insert.mp hp with hq | hv
    · exact hq
    · exact ((clean p hv).2 h).elim) bal budget
  simp only [R, Finset.mem_insert] at choice
  have q23 : 23 ≠ q := by omega
  have q31 : 31 ≠ q := by omega
  have q53 : 53 ≠ q := by omega
  have q71 : 71 ≠ q := by omega
  simpa only [q23,q31,q53,q71,false_or] using choice

end EighthForest

/- A branch within two divisions by two of a deep binary prime. -/
namespace DeepSplit
open Finset

theorem prime_eight {r a : ℕ} (hr : r.Prime) (hr2 : r≠2) (four : 4∣a)
    (seed : r∣2^a+1) : r%8=1 := by
  let : Fact r.Prime := ⟨hr⟩
  obtain ⟨b,rfl⟩ := four
  let x := (2 : ZMod r)^b
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr seed
  push_cast at hz
  have minus : x^4 = -1 := by
    dsimp [x]
    rw [←pow_mul,mul_comm b 4]
    linear_combination hz
  have notOne : (-1 : ZMod r) ≠ 1 := by
    intro eq
    have two : ((2:ℕ):ZMod r)=0 := by push_cast; linear_combination -eq
    exact hr2 ((Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff ..).mp two))
  have ord : orderOf x = 2^3 := by
    apply orderOf_eq_prime_pow
    · change x^4 ≠ 1
      rwa [minus]
    · change x^8=1
      rw [show 8=4*2 by decide,pow_mul,minus]; norm_num
  have xn : x≠0 := by
    intro eq
    rw [eq,zero_pow (by decide : 4≠0)] at minus
    exact (neg_ne_zero.mpr (one_ne_zero : (1 : ZMod r)≠0)) minus.symm
  have dvd := ZMod.orderOf_dvd_card_sub_one xn
  rw [ord] at dvd
  have := hr.two_le
  change 8 ∣ r-1 at dvd
  omega

/-- A product equal to two modulo five and composed of primes in the
    classes one, two, and three must use one from the last two classes. -/
theorem root {N : ℕ} (res : N%5=2) (no4 : ∀ p ∈ N.primeFactors, p%5≠4) :
    ∃ r ∈ N.primeFactors, r%5=2 ∨ r%5=3 := by
  by_contra! none
  have nz : N≠0 := by omega
  have pieces (p : ℕ) (hp : p∈N.primeFactors) : p^(N.factorization p) ≡ 1 [MOD 5] := by
    have zero : p%5≠0 := by
      intro bad
      have := (Nat.dvd_of_mod_eq_zero bad).trans (Nat.dvd_of_mem_primeFactors hp)
      omega
    have hnot := none p hp
    have ban := no4 p hp
    have one : p ≡ 1 [MOD 5] := (show p%5=1 by omega)
    simpa using one.pow (N.factorization p)
  have all := Nat.ModEq.prod_one pieces
  rw [←Nat.prod_primeFactors_pow_factorization nz] at all
  change N%5=1 at all
  omega

/-- Only 3, 43, and supported odd primes may divide a shifted component. -/
theorem support {a : ℕ} {U : Finset ℕ} (pr : ∀ r ∈ U, r.Prime)
    {p : ℕ} (pp : p.Prime) (p2 : p≠2) (p3 : p≠3) (p43 : p≠43)
    (dvd : p∣2^(a+1)*(3^8*43)*(∏ z ∈ U,z)) : p∈U := by
  rcases pp.dvd_mul.mp dvd with old | ordinary
  · rcases pp.dvd_mul.mp old with two | both
    · exact (p2 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_two).mp (pp.dvd_of_dvd_pow two))).elim
    · rcases pp.dvd_mul.mp both with three | end43
      · exact (p3 ((Nat.prime_dvd_prime_iff_eq pp Nat.prime_three).mp (pp.dvd_of_dvd_pow three))).elim
      · exact (p43 ((Nat.prime_dvd_prime_iff_eq pp (by decide)).mp end43)).elim
  · obtain ⟨z,hz,hdiv⟩ := pp.prime.exists_mem_finset_dvd ordinary
    exact ((Nat.prime_dvd_prime_iff_eq pp (pr z hz)).mp hdiv).symm ▸ hz

/-- In an exponent divisible by four, at least one root of the binary term
    has a composite odd half-shift within its first two successive shifts. -/
theorem near_root {a : ℕ} {U : Finset ℕ} (four : 4∣a) (large : 16≤a)
    (pr : ∀ p ∈ U, p.Prime ∧ 19<p ∧ p≠43)
    (no5 : ∀ p ∈ U, p≠5)
    (bal : (2^a+1)*2^19*(∏ p ∈ U,(p+1))=2^(a+1)*(3^8*43)*(∏ p ∈ U,p)) :
    ∃ r ∈ U, r ∣ 2^a+1 ∧ r%8=1 ∧ (r%5=2 ∨ r%5=3) ∧
      ∃ s ∈ U, (s=r ∨ (2*s=r+1 ∧ s%5=2)) ∧ s%4=1 ∧
        Odd ((s+1)/2) ∧ 1<(s+1)/2 ∧ ¬((s+1)/2).Prime := by
  classical
  have step {p c : ℕ} (pm : p∈U) (cp : c.Prime) (c2 : c≠2) (c3 : c≠3)
      (c43 : c≠43) (hd : c∣p+1) : c∈U := by
    apply support (fun z hz => (pr z hz).1) cp c2 c3 c43
    rw [←bal]
    exact (hd.trans (Finset.dvd_prod_of_mem (fun z => z+1) pm)).trans (dvd_mul_left ..)
  have shift5 {p : ℕ} (pm : p∈U) : p%5≠4 := by
    intro bad
    exact no5 _ (step pm Nat.prime_five (by decide) (by decide) (by decide) (by omega)) rfl
  have seedMem {p : ℕ} (hp : p∈(2^a+1).primeFactors) : p∈U := by
    obtain ⟨prime,dv,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨k,hk⟩ := four
    have p2 : p≠2 := by
      rintro rfl
      exact (by decide : ¬2∣1) ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a≠0))).mp dv)
    have off (l : ℕ) (pl : l.Prime) (nl : l≠2) (not1 : l%8≠1) : ¬l∣2^a+1 :=
      fun h => not1 (prime_eight pl nl ⟨k,hk⟩ h)
    apply support (fun z hz => (pr z hz).1) prime p2
      (fun h => off 3 (by decide) (by decide) (by decide) (h ▸ dv))
      (fun h => off 43 (by decide) (by decide) (by decide) (h ▸ dv))
    rw [←bal]
    exact dv.trans ((dvd_mul_right ..).trans (dvd_mul_right ..))
  have res : (2^a+1)%5=2 := by
    obtain ⟨k,rfl⟩ := four
    rw [pow_mul]
    have h : (2^4:ℕ) ≡ 1 [MOD 5] := by decide
    change (2^4)^k+1 ≡ 2 [MOD 5]
    simpa using (h.pow k).add_right 1
  obtain ⟨r,hm,rc⟩ := root res (fun _ hp => shift5 (seedMem hp))
  have rm := seedMem hm
  have rp := (pr r rm).1
  have big := (pr r rm).2.1
  have rd := Nat.dvd_of_mem_primeFactors hm
  have r8 := prime_eight rp (by omega) four rd
  refine ⟨r,rm,rd,r8,rc,?_⟩
  let b := (r+1)/2
  by_cases idem : b.Prime
  · have eq : 2*b=r+1 := by dsimp [b]; omega
    have bmem := step rm idem (by omega) (by omega)
      (by intro eb; rcases rc with h|h <;> omega) (by rw [←eq]; exact dvd_mul_left ..)
    have b5 := shift5 bmem
    have val : b%5=2 := by rcases rc with h|h <;> omega
    have mod4 : b%4=1 := by omega
    refine ⟨b,bmem,Or.inr ⟨eq,val⟩,mod4,Nat.odd_iff.mpr (by omega),by omega,?_⟩
    intro next
    let c := (b+1)/2
    have ec : 2*c=b+1 := by dsimp [c]; omega
    have cm := step (c:=c) bmem next (by omega) (by omega) (by omega)
      (ec ▸ dvd_mul_left c 2)
    exact shift5 cm (by omega)
  · exact ⟨r,rm,Or.inl rfl,by omega,Nat.odd_iff.mpr (by omega),by omega,idem⟩

end DeepSplit

/- Effective denominator bounds for the normalized 43-supplier balance. -/

namespace EighthCardinality

open scoped BigOperators

private lemma gap (S : Finset ℕ) (m : ℕ) (hm : 0 < m)
    (low : ∀ d ∈ S, m ≤ d) :
    ∏ d ∈ S, (1+1/(d:ℚ)) ≤ 1 + ((2 : ℚ) ^ S.card - 1) / m := by
  classical
  have hm' : (1 : ℚ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℚ) < m := by positivity
  induction S using Finset.induction_on with
  | empty => simp
  | @insert d S hd ih =>
    have hdm : (m : ℚ) ≤ d := by exact_mod_cast low d (Finset.mem_insert_self _ _)
    have h1 : (1+1/(d:ℚ)) ≤ 1 + 1 / (m : ℚ) := by
      try dsimp only
      gcongr
    have h2 := ih (fun x hx => low x (Finset.mem_insert_of_mem hx))
    have hpow : (1 : ℚ) ≤ 2 ^ S.card := one_le_pow₀ (by norm_num)
    rw [Finset.prod_insert hd, Finset.card_insert_of_notMem hd, pow_succ]
    calc
      _ ≤ (1 + 1 / (m : ℚ)) * (1 + ((2 : ℚ) ^ S.card - 1) / m) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg (fun x _ => by positivity))
          (by positivity)
      _ ≤ _ := by
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hpow) (sub_nonneg.mpr hm')]

theorem denominator_le (b k A B : ℕ) (S : Finset ℕ) (size : S.card = k)
    (hB : 0 < B) (hBb : B ≤ 2 ^ b) (positive : ∀ d ∈ S, 0 < d)
    (bal : (B : ℚ) * ∏ d ∈ S, (1+1/(d:ℚ)) = A) :
    ∀ d ∈ S, d ≤ 2 ^ (2^(k-1)*(b+k)) := by
  classical
  induction k generalizing b A B S with
  | zero => simp_all
  | succ k ih =>
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m := S.min' hne
    have hmem : m ∈ S := S.min'_mem hne
    have hm : 0 < m := positive m hmem
    have hm0 : (0 : ℚ) < m := by positivity
    have hB0 : (0 : ℚ) < B := by positivity
    have hlt : 1 < ∏ d ∈ S, (1+1/(d:ℚ)) := by
      have one : (1 : ℚ) ≤ ∏ d ∈ S.erase m, (1+1/(d:ℚ)) := by
        simpa using Finset.prod_le_prod (s := S.erase m) (f := fun _ => (1 : ℚ))
          (g := fun d:ℕ => 1+1/(d:ℚ)) (fun _ _ => by norm_num) (fun d _ => by
            try dsimp only
            have : (0 : ℚ) ≤ 1 / d := by positivity
            linarith)
      have hsm : 1 < (1+1/(m:ℚ)) := by
        try dsimp only
        have : (0 : ℚ) < 1 / m := by positivity
        linarith
      rw [← Finset.mul_prod_erase S (fun d:ℕ => 1+1/(d:ℚ)) hmem]
      exact hsm.trans_le (le_mul_of_one_le_right (by linarith) one)
    have hAB : B < A := by
      exact_mod_cast (show (B : ℚ) < A by nlinarith [mul_pos hB0 (sub_pos.mpr hlt)])
    have hg := gap S m hm (fun d hd => S.min'_le d hd)
    rw [size] at hg
    have hp : (∏ d ∈ S, (1+1/(d:ℚ))) * m ≤ (m : ℚ) + 2 ^ (k + 1) - 1 := by
      have h := mul_le_mul_of_nonneg_right hg hm0.le
      field_simp at h
      linarith
    have hm1 : m ≤ B * 2 ^ (k + 1) := by
      have hh := mul_le_mul_of_nonneg_left hp hB0.le
      have hab : (B : ℚ) + 1 ≤ A := by exact_mod_cast hAB
      have hh' := mul_le_mul_of_nonneg_right hab hm0.le
      have heq : (B : ℚ) * ((∏ d ∈ S, (1+1/(d:ℚ))) * m) = A * m := by rw [← mul_assoc, bal]
      rw [heq] at hh
      exact_mod_cast (show (m : ℚ) ≤ B * 2 ^ (k + 1) by linarith)
    have hm2 : m ≤ 2 ^ (b + k + 1) := by
      simpa only [Nat.add_assoc, Nat.add_comm k 1, Nat.add_left_comm, pow_add] using
        hm1.trans (Nat.mul_le_mul_right _ hBb)
    have newB : B * (m + 1) ≤ 2 ^ (2 * b + k + 2) := by
      have hpow : 0 < 2 ^ (b + k + 1) := Nat.two_pow_pos _
      have hm3 : m + 1 ≤ 2 ^ (b + k + 1 + 1) := by rw [pow_succ]; omega
      have he : 2 * b + k + 2 = b + (b + k + 1 + 1) := by omega
      rw [he, pow_add]
      exact Nat.mul_le_mul hBb hm3
    have newBal : (↑(B * (m + 1)) : ℚ) * ∏ d ∈ S.erase m, (1+1/(d:ℚ)) = ↑(A * m) := by
      push_cast
      rw [← bal, ← Finset.mul_prod_erase S (fun d:ℕ => 1+1/(d:ℚ)) hmem]
      try dsimp only
      field_simp
    have hs : (S.erase m).card = k := by rw [Finset.card_erase_of_mem hmem, size]; simp
    have rest := ih (2 * b + k + 2) (A * m) (B * (m + 1)) (S.erase m) hs
      (by positivity) newB (fun d hd => positive d (Finset.mem_of_mem_erase hd)) newBal
    intro d hd
    by_cases he : d = m
    · subst d
      apply hm2.trans (Nat.pow_le_pow_right (by decide) _)
      simp only [Nat.add_sub_cancel]
      simpa [Nat.add_assoc] using Nat.le_mul_of_pos_left (b+k+1) (Nat.two_pow_pos k)
    · have hm' : d ∈ S.erase m := Finset.mem_erase.mpr ⟨he,hd⟩
      have kp : 0<k := hs ▸ Finset.card_pos.mpr ⟨d,hm'⟩
      have exp : 2^(k-1)*(2*b+k+2+k)=2^k*(b+(k+1)) := by
        obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero kp.ne'
        rw [show l.succ-1 = l by omega, pow_succ]
        ring
      simpa only [Nat.add_sub_cancel, exp] using rest d hm'

/-- The actual H4 balance bounds the seed exponent uniformly for a given
number of ordinary primes, even when the supplier and all primes vary. -/
theorem exponent_bounds {a q : ℕ} {V : Finset ℕ} (ha : 2 ≤ a) (hq : q.Prime)
    (h43 : 43 ∣ q + 1) (pr : ∀ p ∈ V, p.Prime ∧ p ≠ q)
    (bal : (2^a+1)*2^19*((q+1)/43)*(∏ p ∈ V, (p+1)) =
      2^(a+1)*(3^8*q)*(∏ p ∈ V, p)) :
    a ≤ 2 ^ (V.card + 1) * (V.card + 20) ∧
      ((23 ∈ V ∨ 31 ∈ V ∨ 47 ∈ V) → a ≤ 2 ^ V.card * (V.card + 25)) := by
  classical
  have hqV : q ∉ V := fun h => (pr q h).2 rfl
  have hpow : 4 ≤ 2 ^ a := (Nat.pow_le_pow_right (by decide) ha : 2 ^ 2 ≤ 2 ^ a)
  have composite : ¬(2 ^ a).Prime := by
    intro h
    have hd : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    rcases (Nat.dvd_prime h).mp hd with h1 | h1 <;> omega
  have hs : 2 ^ a ∉ insert q V := by
    intro h
    rcases Finset.mem_insert.mp h with eq | mem
    · exact composite (eq ▸ hq)
    · exact composite (pr _ mem).1
  let S := insert (2 ^ a) (insert q V)
  have hcard : S.card = V.card + 2 := by simp [S, hs, hqV]
  have posS : ∀ d ∈ S, 0 < d := by
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hd
    · positivity
    rcases Finset.mem_insert.mp hd with rfl | hd
    · exact hq.pos
    · exact (pr _ hd).1.pos
  have eq43 := Nat.div_mul_cancel h43
  have standard : 2 ^ 18 * (∏ d ∈ S, (d + 1)) = 282123 * ∏ d ∈ S, d := by
    apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
    simp only [S, Finset.prod_insert hs, Finset.prod_insert hqV]
    calc
      _ = 2 ^ 19 * (2 ^ a + 1) * (((q + 1) / 43) * 43) * (∏ p ∈ V, (p + 1)) := by
        rw [eq43]
        ring
      _ = ((2 ^ a + 1) * 2 ^ 19 * ((q + 1) / 43) * (∏ p ∈ V, (p + 1))) * 43 := by ring
      _ = _ := by rw [bal, pow_succ]; ring
  have prodpos : (∏ d ∈ S, d) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun d hd => (posS d hd).ne')
  have shiftprod : ∏ d ∈ S, (1+1/(d:ℚ)) = (↑(∏ d ∈ S, (d + 1)) : ℚ) / ↑(∏ d ∈ S, d) := by
    push_cast
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro d hd
    have hn : (d : ℚ) ≠ 0 := by exact_mod_cast (posS d hd).ne'
    try dsimp only
    field_simp
  have stdQ : (↑(2 ^ 18 : ℕ) : ℚ) * ∏ d ∈ S, (1+1/(d:ℚ)) = 282123 := by
    rw [shiftprod]
    have hn : (↑(∏ d ∈ S, d) : ℚ) ≠ 0 := by exact_mod_cast prodpos
    field_simp
    exact_mod_cast (standard.trans (Nat.mul_comm _ _))
  have h := denominator_le 18 (V.card + 2) 282123 (2 ^ 18) S hcard
    (by decide) (le_refl _) posS stdQ (2 ^ a) (Finset.mem_insert_self _ _)
  have hh := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h
  constructor
  · simpa [ Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hh
  intro mark
  obtain ⟨p, hp, hsmall⟩ : ∃ p ∈ V, p ≤ 47 := by
    rcases mark with h | h | h
    · exact ⟨23, h, by decide⟩
    · exact ⟨31, h, by decide⟩
    · exact ⟨47, h, le_rfl⟩
  have ps : p ∈ S := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hp)
  have sne : 2 ^ a ≠ p := fun he => composite (he ▸ (pr _ hp).1)
  have newsize : (S.erase p).card = V.card + 1 := by
    rw [Finset.card_erase_of_mem ps, hcard]
    omega
  have pd : (p : ℚ) ≠ 0 := by exact_mod_cast (pr p hp).1.ne_zero
  have newBal : (↑(2 ^ 18 * (p + 1) : ℕ) : ℚ) * ∏ d ∈ S.erase p, (1+1/(d:ℚ)) =
      ↑(282123 * p : ℕ) := by
    push_cast
    norm_num at stdQ ⊢
    rw [← stdQ, ← Finset.mul_prod_erase S (fun d:ℕ => 1+(d:ℚ)⁻¹) ps]
    try dsimp only
    field_simp
  have cap : 2 ^ 18 * (p + 1) ≤ 2 ^ 24 := by norm_num; omega
  have hmarked := denominator_le 24 (V.card + 1) (282123 * p) (2 ^ 18 * (p + 1))
    (S.erase p) newsize (by positivity) cap (fun d hd => posS d (Finset.mem_of_mem_erase hd))
    newBal (2 ^ a) (Finset.mem_erase.mpr ⟨sne, Finset.mem_insert_self _ _⟩)
  have hhmarked := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hmarked
  simpa [ Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hhmarked

theorem fifteen_of_deep {a k : ℕ} (deep : 1048576 ≤ a)
    (h : a ≤ 2 ^ k * (k + 25)) : 15 ≤ k := by
  by_contra! hsmall
  have hp : 2 ^ k ≤ 2 ^ 14 := Nat.pow_le_pow_right (by decide) (by omega)
  have hh := Nat.mul_le_mul hp (show k + 25 ≤ 39 by omega)
  norm_num at hh
  omega

end EighthCardinality

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R2

open Finset

private theorem deep_witness {a q : ℕ} {V : Finset ℕ} (four : 4 ∣ a) (large : 16 ≤ a)
    (hq : q.Prime) (size : 1031 ≤ q) (h43 : 43 ∣ q+1)
    (pr : ∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q)
    (eqn : (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p)) :
    (∃ r ∈ insert q V, r ∣ 2^a+1 ∧ r%8=1 ∧ (r%5=2 ∨ r%5=3) ∧
      ∃ x ∈ insert q V, (x=r ∨ (2*x=r+1 ∧ x%5=2)) ∧ x%4=1 ∧
      Odd ((x+1)/2) ∧ 1<(x+1)/2 ∧ ¬((x+1)/2).Prime) := by
  have fresh : q∉V := fun h => (pr q h).2.2 rfl
  have factors (p : ℕ) (hp : p∈insert q V) : p.Prime ∧ 19<p ∧ p≠43 := by
    rcases mem_insert.mp hp with rfl | hv
    · exact ⟨hq, by omega, by omega⟩
    have prime := (pr p hv).1
    have off := (pr p hv).2.1
    have finite : ∀ i : Fin 20, i.val.Prime →
        i.val ∈ ({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) := by decide +kernel
    refine ⟨prime, ?_, ?_⟩
    · by_contra! small
      exact off (finite ⟨p, by omega⟩ prime)
    · rintro rfl
      exact off (by decide)
  have res : (2^a+1)*2^19*(∏p∈insert q V,(p+1)) = 2^(a+1)*(3^8*43)*(∏p∈insert q V,p) := by
    rw [prod_insert fresh,prod_insert fresh]
    calc _ = (2^a+1)*2^19*(43*((q+1)/43))*(∏p∈V,(p+1)) := by
              rw [Nat.mul_div_cancel' h43]
              ring
         _ = 43*((2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))) := by ring
         _ = _ := by rw [eqn]; ring
  exact DeepSplit.near_root four large factors (fun p hp => by have := (factors p hp).2.1; omega) res

/-- Bound positive odd prime indices of the raw supplier balance. -/
def H1 : Prop :=
  ∃ M : ℕ, ∀ (a q : ℕ) (V : Finset ℕ), q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (Odd a ∧ a.Prime) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ (47∈V ∧ 53∈V ∧ 71∈V)) →
    a ≤ 2^V.card*(V.card+25) → a≤M

/-- Bound pure binary indices with the certified prime-divisor and half-shift witnesses. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ (a q : ℕ) (V : Finset ℕ), q.Prime → (q=1031 ∨ 2063≤q) → 43∣q+1 → ¬43∣(q+1)/43 → ¬11∣q+1 →
    16≤a →
    (∀ d∈((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)), a%(2*d)≠d) →
    (∃ s : ℕ, 20 ≤ s ∧ a = 2^s) →
    (∀p∈V,p.Prime ∧ p∉({2,3,5,7,11,13,17,19,43,103,257,617,773,398581}:Finset ℕ) ∧ p≠q) →
    (¬11∣2^a+1 ∧ ¬43∣2^a+1) →
    (2^a+1)*2^19*((q+1)/43)*(∏p∈V,(p+1))=2^(a+1)*(3^8*q)*(∏p∈V,p) →
    (∀p∈V,¬11∣p+1 ∧ ¬43∣p+1) → (23∈V ∨ 31∈V ∨ (47∈V ∧ 53∈V ∧ 71∈V)) →
    15 ≤ V.card → a ≤ 2^V.card*(V.card+25) →
    (∃ r ∈ insert q V, r ∣ 2^a+1 ∧ r%8=1 ∧ (r%5=2 ∨ r%5=3) ∧
      ∃ x ∈ insert q V, (x=r ∨ (2*x=r+1 ∧ x%5=2)) ∧ x%4=1 ∧
      Odd ((x+1)/2) ∧ 1<(x+1)/2 ∧ ¬((x+1)/2).Prime) → a≤M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1.H4 := by
  rintro ⟨M, oddCase⟩ ⟨N, evenCase⟩
  refine ⟨max M N, ?_⟩
  intro a q V hq size div once no11 floor sieve phase pr seed bal shifts initial
  have sizeQ : 1031 ≤ q := by omega
  obtain ⟨hp,h257,pay,eq⟩ := EighthAllocation.restore hq sizeQ div pr bal
  let T := insert 43 (insert 11 (insert q V))
  have good (p : ℕ) (mem : p∈T) : p.Prime ∧ p≠2 := ⟨(hp p mem).1,(hp p mem).2.1⟩
  have transfer (u t : ℕ) (hu : 14≤u) (less : u<a) (shape : a=u*t) (ot : Odd t) :
      ∃W⊆T,(2^u+1)*2^14*(∏p∈W,(p+1))=2^u*3^9*(∏p∈W,p) :=
    EighthAllocation.lower_source hu less shape ot hp h257 pay eq
  have marks : 23∈V ∨ 31∈V ∨ (47∈V ∧ 53∈V ∧ 71∈V) := by
    have joint := EighthForest.joint_from_balance hq size div floor pr bal shifts
    tauto
  have limit := (EighthCardinality.exponent_bounds (by omega : 2 ≤ a) hq div
    (fun p h => ⟨(pr p h).1,(pr p h).2.2⟩) bal).2 initial
  rcases phase with odd | deep
  · have inc : ({9,11,13,15,21,25,35} : Finset ℕ) ⊆ ((({10,12,14,18,20,22,24,25,26,27,28,29,32,33,34,35,37,38,39,45,46,48,51,52,55,56,57,59,62,63,64,65,67,68,69,74,76,77,80,82,83,85,86,91,94,95,97,106,112,115,116,118,119,121,122,123,124,131,133,134,141,142,143,146,147,149,152,155,157} : Finset ℕ)∪({2,4,16} : Finset ℕ))∪({9,11,13,15,17,19,21,41,73,88,89,107,113,136,137,159,173,181,200,213,227,232,233,237,239,241,248,263,271,283,293,296,301,305,309,311,327,329,331,337,344,367,373,381,395,397} : Finset ℕ)) := by decide +kernel
    have pp := EighthClassification.odd_prime floor odd (fun d m => sieve d (inc m)) seed.2
      (by decide : 0 < 2^14) good eq transfer
    exact (oddCase a q V hq size div once no11 floor sieve ⟨odd,pp⟩ pr seed bal shifts marks limit).trans
      (le_max_left _ _)
  · obtain ⟨s,hs,shape⟩ := EighthClassification.even_pure (by omega) deep
      (by decide : 0 < 2^14) good eq transfer
    have four : 4 ∣ a := shape ▸ (pow_dvd_pow 2 (by omega : 2 ≤ s) : 2^2 ∣ 2^s)
    have count := EighthCardinality.fifteen_of_deep (Nat.le_of_dvd (by omega : 0<a) deep) limit
    exact (evenCase a q V hq size div once no11 floor sieve ⟨s,hs,shape⟩ pr seed bal shifts marks count limit
      (deep_witness four floor hq sizeQ div pr bal)).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H1_R1_H1_R1_H4_R2
